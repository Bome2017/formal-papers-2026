module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung Park, Sangjin Lee, Kyunghyun Baek,
   "Dual channel multi-product formulas", arXiv:2602.01713v1, https://arxiv.org/abs/2602.01713v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2602_01713.LogExpansion
public import Papers.arxiv_2602_01713.Vandermonde

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Probability.Moments.Covariance

/-!
# Conventional MPF and Dual-Channel MPF Theorems

This module proves the main operator-level, Heisenberg-picture, expectation-value-level,
and sampling-variance theorems of Seung Park, Sangjin Lee, and Kyunghyun Baek,
*"Dual channel multi-product formulas"* (`arXiv:2602.01713`, Sections 2–3 and
Appendices A–B).

## Main definitions

* `heisenbergErrorCoeff`: the `s^P`-operator coefficient in the Taylor expansion of
  `V(t)† O V(t) - U(t)† O U(t)` (Appendices A.2 and B.2).

## Main results

* **Operator level**:
  * `conventional_mpf_regular`: `∑ c_i T^{n_i}(t/n_i) = U(t) + O(t^(α + K))`
    (Section 2, Eqs. `eq:mpf_basic`, `eq:mitigation-power`; Appendix A.1).
  * `conventional_mpf_symmetric`: `∑ c_i T^{n_i}(t/n_i) = U(t) + O(t^(α + 2K - 1))`
    for symmetric even-order PFs (Section 2, Eq. `eq:mitigation-power`; Appendix A.1,
    Eq. `eq:evenvander`).
  * `dcmpf_operator_odd`:
    `(1/2) ∑ c_i (T^{n_i}(t/n_i) + T̄^{n_i}(t/n_i)) = U(t) + O(t^(α + 2K))` for odd `α`
    (Section 3, Eq. `eq:mpf_dual_basic`; Appendix B.1).
  * `dcmpf_operator_even`: complementary sharp bound `O(t^(α + 2K - 1))` for even `α`.
* **Heisenberg-picture and expectation-value level**:
  * `conventional_mpf_heisenberg_regular`, `conventional_mpf_heisenberg_symmetric`,
    `dcmpf_heisenberg_odd`, `dcmpf_heisenberg_even`: C*-algebraic Heisenberg-picture
    `V† O V` cancellation.
  * `conventional_mpf_expectation_regular`, `conventional_mpf_expectation_symmetric`
    (Section 2, Eq. `eq:mpf_extra`; Appendix A.2, Eq. `eq:mpf_expec`).
  * `dcmpf_expectation_odd` (Section 3, Eq. `eq:mpf_dual_extra`; Appendix B.2), and
    `dcmpf_expectation_even`.
* **Variance and shot-cost scaling**:
  * `dcmpf_variance_eq`: exact variance formula
    `Var[(1/2) ∑ c_i (X_i + Y_i)] = (1/4) ∑ c_i^2 (Var[X_i] + Var[Y_i])`
    (Section 3, lines 151–155).
  * `dcmpf_variance_eq_mpf_of_equal_shots`: equal variance under equal total shot budget
    (Section 3, line 156).
  * `dcmpf_shot_cost_ratio`: exact algebraic shot-cost ratio scaling `∝ t^(-2K)`
    (Section 3, lines 157–160).
-/

public section

open Filter Topology Asymptotics Finset MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

noncomputable section

namespace Papers.arxiv_2602_01713

/-! ### Operator-level MPF and DCMPF theorems -/

section OperatorLevel

variable {A : Type*} [CStarAlgebra A]

private lemma mpfOperator_analyticAt {K α : ℕ} {H : A} {T : ℝ → A}
    (hT : IsProductFormula H α T) (c : Fin K → ℝ) (n : Fin K → ℕ) :
    AnalyticAt ℝ (mpfOperator T c n) 0 := by
  have heq : mpfOperator T c n = fun t ↦ ∑ i : Fin K, c i • foldedPF T (n i) t := by
    ext t; exact mpfOperator_eq T c n t
  rw [heq]
  have h := Finset.analyticAt_sum (Finset.univ : Finset (Fin K)) fun i _ ↦
    (foldedPF_analyticAt hT (n i)).const_smul (c := c i)
  convert h using 1
  ext t
  simp

private lemma dcmpfOperator_analyticAt {K α : ℕ} {H : A} (hH : IsSelfAdjoint H)
    {T : ℝ → A} (hT : IsProductFormula H α T) (c : Fin K → ℝ) (n : Fin K → ℕ) :
    AnalyticAt ℝ (dcmpfOperator T c n) 0 := by
  have heq : dcmpfOperator T c n =
      fun t ↦ (1 / 2 : ℝ) • ∑ i : Fin K,
        c i • (foldedPF T (n i) t + foldedPF (dualChannel T) (n i) t) := by
    ext t; exact dcmpfOperator_eq T c n t
  rw [heq]
  have hsum := Finset.analyticAt_sum (Finset.univ : Finset (Fin K)) fun i _ ↦
    ((foldedPF_analyticAt hT (n i)).add (foldedPF_analyticAt (hT.dualChannel hH) (n i))).const_smul
      (c := c i)
  have hsum' : AnalyticAt ℝ
      (fun t ↦ ∑ i : Fin K, c i • (foldedPF T (n i) t + foldedPF (dualChannel T) (n i) t)) 0 := by
    convert hsum using 1
    ext t
    simp
  exact hsum'.const_smul

private lemma pos_of_sum_eq_one {K : ℕ} {c : Fin K → ℝ} (hc : ∑ i : Fin K, c i = 1) : 1 ≤ K := by
  by_contra h
  have hK0 : K = 0 := by omega
  subst hK0
  simp at hc

private lemma pfCoeff_add' {f g : ℝ → A} (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) (q : ℕ) :
    pfCoeff (fun t ↦ f t + g t) q = pfCoeff f q + pfCoeff g q := by
  have h := pfCoeff_finset_sum (Finset.univ : Finset (Fin 2))
    (f := fun i t ↦ if i = 0 then f t else g t)
    (fun i _ ↦ by
      fin_cases i
      · simpa using hf
      · simpa using hg) q
  simpa [Fin.sum_univ_two] using h

/-- Shared cancellation lemma for conventional operator-level MPFs. -/
private lemma mpf_operator_isBigO_of_cancel {K α m : ℕ} (hα : 1 ≤ α) {H : A}
    {T : ℝ → A} (hT : IsProductFormula H α T) {c : Fin K → ℝ} {n : Fin K → ℕ}
    (hn : ∀ i, 1 ≤ n i) (hsum : ∑ i : Fin K, c i = 1)
    (hcancel : ∀ q < m, ∀ p ∈ Finset.Ico α q,
      (∑ i : Fin K, c i * ((n i : ℝ)⁻¹) ^ p) • errorCoeffD (logCoeff T) q p = 0) :
    (fun t : ℝ ↦ mpfOperator T c n t - timeEvolution H t) =O[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ t ^ m := by
  have hmpf_an := mpfOperator_analyticAt hT c n
  have hdiff_an : AnalyticAt ℝ (fun t : ℝ ↦ mpfOperator T c n t - timeEvolution H t) 0 :=
    hmpf_an.sub (timeEvolution_analyticAt H 0)
  refine (isBigO_pow_iff_pfCoeff_eq_zero hdiff_an m).mpr fun q hq ↦ ?_
  rw [pfCoeff_sub hmpf_an (timeEvolution_analyticAt H 0) q]
  have heq : mpfOperator T c n = fun t ↦ ∑ i : Fin K, c i • foldedPF T (n i) t := by
    ext t; exact mpfOperator_eq T c n t
  rw [heq, pfCoeff_finset_sum Finset.univ (f := fun i t ↦ c i • foldedPF T (n i) t)
    (fun i _ ↦ analyticAt_const.smul (foldedPF_analyticAt hT (n i))) q]
  have hterm : ∀ i : Fin K,
      pfCoeff (fun t ↦ c i • foldedPF T (n i) t) q = c i • pfCoeff (foldedPF T (n i)) q :=
    fun i ↦ pfCoeff_const_smul (foldedPF_analyticAt hT (n i)) (c i) q
  simp_rw [hterm]
  rcases q with _ | q
  · simp_rw [foldedPF_pfCoeff_zero hT]
    rw [← Finset.sum_smul, hsum, one_smul, pfCoeff_timeEvolution]
    simp
  · simp_rw [foldedPF_pfCoeff_eq hα hT (hn _) (Nat.succ_pos q), smul_add, Finset.sum_add_distrib,
      ← Finset.sum_smul, hsum, one_smul, add_sub_cancel_left]
    simp_rw [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [← Finset.sum_smul]
    exact hcancel (q + 1) hq p hp

/-- Shared cancellation lemma for operator-level dual-channel MPFs. -/
private lemma dcmpf_operator_isBigO_of_cancel {K α m : ℕ} (hα : 1 ≤ α) {H : A}
    (hH : IsSelfAdjoint H) {T : ℝ → A} (hT : IsProductFormula H α T)
    {c : Fin K → ℝ} {n : Fin K → ℕ} (hn : ∀ i, 1 ≤ n i) (hsum : ∑ i : Fin K, c i = 1)
    (hcancel : ∀ q < m, ∀ p ∈ Finset.Ico α q, Even p →
      ∑ i : Fin K, c i * ((n i : ℝ)⁻¹) ^ p = 0) :
    (fun t : ℝ ↦ dcmpfOperator T c n t - timeEvolution H t) =O[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ t ^ m := by
  have hdc_an := dcmpfOperator_analyticAt hH hT c n
  have hdiff_an : AnalyticAt ℝ (fun t : ℝ ↦ dcmpfOperator T c n t - timeEvolution H t) 0 :=
    hdc_an.sub (timeEvolution_analyticAt H 0)
  refine (isBigO_pow_iff_pfCoeff_eq_zero hdiff_an m).mpr fun q hq ↦ ?_
  rw [pfCoeff_sub hdc_an (timeEvolution_analyticAt H 0) q]
  have heq : dcmpfOperator T c n =
      fun t ↦ ∑ i : Fin K,
        c i • ((1 / 2 : ℝ) • (foldedPF T (n i) t + foldedPF (dualChannel T) (n i) t)) := by
    ext t
    rw [dcmpfOperator_eq, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by rw [smul_comm]
  have havg_an : ∀ i : Fin K,
      AnalyticAt ℝ (fun t ↦ (1 / 2 : ℝ) • (foldedPF T (n i) t + foldedPF (dualChannel T) (n i) t))
        0 := fun i ↦
    analyticAt_const.smul
      ((foldedPF_analyticAt hT (n i)).add (foldedPF_analyticAt (hT.dualChannel hH) (n i)))
  rw [heq, pfCoeff_finset_sum Finset.univ
    (f := fun i t ↦ c i • ((1 / 2 : ℝ) • (foldedPF T (n i) t + foldedPF (dualChannel T) (n i) t)))
    (fun i _ ↦ analyticAt_const.smul (havg_an i)) q]
  have hterm : ∀ i : Fin K,
      pfCoeff (fun t ↦ c i • ((1 / 2 : ℝ) •
          (foldedPF T (n i) t + foldedPF (dualChannel T) (n i) t))) q =
        c i • pfCoeff (fun t ↦ (1 / 2 : ℝ) •
          (foldedPF T (n i) t + foldedPF (dualChannel T) (n i) t)) q :=
    fun i ↦ pfCoeff_const_smul (havg_an i) (c i) q
  simp_rw [hterm]
  rcases q with _ | q
  · have havg0 : ∀ i : Fin K,
        pfCoeff (fun t ↦ (1 / 2 : ℝ) •
          (foldedPF T (n i) t + foldedPF (dualChannel T) (n i) t)) 0 = 1 := by
      intro i
      have h1 := foldedPF_analyticAt hT (n i)
      have h2 := foldedPF_analyticAt (hT.dualChannel hH) (n i)
      have h12 : AnalyticAt ℝ
          (fun t ↦ foldedPF T (n i) t + foldedPF (dualChannel T) (n i) t) 0 := h1.add h2
      rw [pfCoeff_const_smul h12, pfCoeff_add' h1 h2,
        foldedPF_pfCoeff_zero hT, foldedPF_pfCoeff_zero (hT.dualChannel hH),
        ← two_smul ℝ (1 : A), smul_smul]
      norm_num
    simp_rw [havg0]
    rw [← Finset.sum_smul, hsum, one_smul, pfCoeff_timeEvolution]
    simp
  · simp_rw [avg_foldedPF_pfCoeff_eq hα hH hT (hn _) (Nat.succ_pos q), smul_add,
      Finset.sum_add_distrib, ← Finset.sum_smul, hsum, one_smul, add_sub_cancel_left]
    simp_rw [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rcases Nat.even_or_odd p with hp_even | hp_odd
    · rw [← Finset.sum_smul]
      have hfactor : ∑ i : Fin K, c i * ((1 + (-1 : ℝ) ^ p) / 2 * ((n i : ℝ)⁻¹) ^ p) =
          ((1 + (-1 : ℝ) ^ p) / 2) * ∑ i : Fin K, c i * ((n i : ℝ)⁻¹) ^ p := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hfactor, hcancel (q + 1) hq p hp hp_even, mul_zero, zero_smul]
    · have hodd_zero : (1 + (-1 : ℝ) ^ p) / 2 = 0 := by
        rw [hp_odd.neg_one_pow]; norm_num
      simp [hodd_zero]

/-- **Conventional regular MPF (operator level, Eq. `eq:mpf_basic`, `eq:mitigation-power`)**:
for an `α`-th order unitary analytic PF (`α ≥ 1`) and coefficients solving the regular
Vandermonde system, `∑_{i=1}^K c_i T^{n_i}(t / n_i) = U(t) + O(t^(α + K))`. -/
theorem conventional_mpf_regular {K α : ℕ} (hα : 1 ≤ α) {H : A}
    {T : ℝ → A} (hT : IsProductFormula H α T)
    {c : Fin K → ℝ} {n : Fin K → ℕ} (hn : ∀ i, 1 ≤ n i)
    (hV : SatisfiesRegularVandermonde α c n) :
    (fun t : ℝ ↦ mpfOperator T c n t - timeEvolution H t) =O[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ t ^ (α + K) := by
  have hK : 1 ≤ K := pos_of_sum_eq_one hV.sum_eq_one
  refine mpf_operator_isBigO_of_cancel hα hT hn hV.sum_eq_one fun q hq p hp ↦ ?_
  have hp_mem := Finset.mem_Ico.mp hp
  have hvan : ∑ i : Fin K, c i * ((n i : ℝ)⁻¹) ^ p = 0 := by
    have hp_eq : p = α + (p - α) := by omega
    rw [hp_eq]
    exact hV.vanish (p - α) (by omega)
  rw [hvan, zero_smul]

/-- **Conventional symmetric MPF (operator level, Eq. `eq:mpf_basic`, `eq:mitigation-power`,
`eq:evenvander`)**: for a symmetric even-order PF `T` of order `α ≥ 2` and coefficients
solving the symmetric Vandermonde system,
`∑_{i=1}^K c_i T^{n_i}(t / n_i) = U(t) + O(t^(α + 2K - 1))`. -/
theorem conventional_mpf_symmetric {K α : ℕ} (hα : 1 ≤ α) (hα_even : Even α) {H : A}
    {T : ℝ → A} (hT : IsProductFormula H α T) (hSym : IsSymmetricPF T)
    {c : Fin K → ℝ} {n : Fin K → ℕ} (hn : ∀ i, 1 ≤ n i)
    (hV : SatisfiesSymmetricVandermonde α c n) :
    (fun t : ℝ ↦ mpfOperator T c n t - timeEvolution H t) =O[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ t ^ (α + 2 * K - 1) := by
  have hK : 1 ≤ K := pos_of_sum_eq_one hV.sum_eq_one
  refine mpf_operator_isBigO_of_cancel hα hT hn hV.sum_eq_one fun q hq p hp ↦ ?_
  have hp_mem := Finset.mem_Ico.mp hp
  rcases Nat.even_or_odd p with hp_even | hp_odd
  · rcases hα_even with ⟨a, rfl⟩
    rcases hp_even with ⟨b, rfl⟩
    have hvan : ∑ i : Fin K, c i * ((n i : ℝ)⁻¹) ^ (b + b) = 0 := by
      have hpeq : b + b = (a + a) + 2 * (b - a) := by omega
      rw [hpeq]
      exact hV.vanish (b - a) (by omega)
    rw [hvan, zero_smul]
  · have hD0 : errorCoeffD (logCoeff T) q p = 0 :=
      errorCoeffD_odd_eq_zero (fun k hk ↦ logCoeff_even_eq_zero_of_isSymmetric hT hSym hk) hp_odd
    rw [hD0, smul_zero]

/-- **Dual-channel MPF for odd order `α` (operator level, Section 3 Eq. `eq:mpf_dual_basic`,
Appendix B.1)**: for an odd-order PF `T` and coefficients solving the dual Vandermonde
system `eq:vander_dual`,
`(1/2) ∑_{i=1}^K c_i (T^{n_i}(t / n_i) + T̄^{n_i}(t / n_i)) = U(t) + O(t^(α + 2K))`. -/
theorem dcmpf_operator_odd {K α : ℕ} (hα_odd : Odd α) {H : A} (hH : IsSelfAdjoint H)
    {T : ℝ → A} (hT : IsProductFormula H α T)
    {c : Fin K → ℝ} {n : Fin K → ℕ} (hn : ∀ i, 1 ≤ n i)
    (hV : SatisfiesDualVandermonde α c n) :
    (fun t : ℝ ↦ dcmpfOperator T c n t - timeEvolution H t) =O[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ t ^ (α + 2 * K) := by
  have hα : 1 ≤ α := by rcases hα_odd with ⟨m, rfl⟩; omega
  have hK : 1 ≤ K := pos_of_sum_eq_one hV.sum_eq_one
  refine dcmpf_operator_isBigO_of_cancel hα hH hT hn hV.sum_eq_one fun q hq p hp hp_even ↦ ?_
  have hp_mem := Finset.mem_Ico.mp hp
  rcases hα_odd with ⟨a, rfl⟩
  rcases hp_even with ⟨b, rfl⟩
  have hpeq : b + b = (2 * a + 1) + 1 + 2 * (b - a - 1) := by omega
  rw [hpeq]
  exact hV.vanish (b - a - 1) (by omega)

/-- **Dual-channel MPF for even order `α` (sharp companion)**: for an even-order regular PF
`T` (`α ≥ 2`) and coefficients solving the symmetric Vandermonde system for order `α`,
`(1/2) ∑_{i=1}^K c_i (T^{n_i}(t / n_i) + T̄^{n_i}(t / n_i)) = U(t) + O(t^(α + 2K - 1))`. -/
theorem dcmpf_operator_even {K α : ℕ} (hα : 1 ≤ α) (hα_even : Even α) {H : A}
    (hH : IsSelfAdjoint H) {T : ℝ → A} (hT : IsProductFormula H α T)
    {c : Fin K → ℝ} {n : Fin K → ℕ} (hn : ∀ i, 1 ≤ n i)
    (hV : SatisfiesSymmetricVandermonde α c n) :
    (fun t : ℝ ↦ dcmpfOperator T c n t - timeEvolution H t) =O[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ t ^ (α + 2 * K - 1) := by
  have hK : 1 ≤ K := pos_of_sum_eq_one hV.sum_eq_one
  refine dcmpf_operator_isBigO_of_cancel hα hH hT hn hV.sum_eq_one fun q hq p hp hp_even ↦ ?_
  have hp_mem := Finset.mem_Ico.mp hp
  rcases hα_even with ⟨a, rfl⟩
  rcases hp_even with ⟨b, rfl⟩
  have hpeq : b + b = (a + a) + 2 * (b - a) := by omega
  rw [hpeq]
  exact hV.vanish (b - a) (by omega)

end OperatorLevel

/-! ### Heisenberg-picture (`V† O V`) and expectation-value MPF / DCMPF theorems -/

section HeisenbergAndExpectation

variable {A : Type*} [CStarAlgebra A]

/-- The `s^P`-operator coefficient in the `t^r` Taylor coefficient of
`V(t)† O V(t) - U(t)† O U(t)` (Appendices A.2 and B.2). -/
def heisenbergErrorCoeff (H O : A) (L : ℕ → A) (α r P : ℕ) : A :=
  ∑ x ∈ Finset.antidiagonal r,
    ((if P ∈ Finset.Ico α x.2 then
        star (pfCoeff (timeEvolution H) x.1) * O * errorCoeffD L x.2 P
      else 0) +
     (if P ∈ Finset.Ico α x.1 then
        star (errorCoeffD L x.1 P) * O * pfCoeff (timeEvolution H) x.2
      else 0) +
     ∑ p₁ ∈ Finset.Ico α x.1, ∑ p₂ ∈ Finset.Ico α x.2,
       if p₁ + p₂ = P then star (errorCoeffD L x.1 p₁) * O * errorCoeffD L x.2 p₂ else 0)

/-- If every odd-`p` operator `D_{q, p}` vanishes (as for symmetric PFs), then every odd-`P`
Heisenberg error operator `heisenbergErrorCoeff H O L α r P` also vanishes. -/
theorem heisenbergErrorCoeff_odd_eq_zero (H O : A) {L : ℕ → A}
    (hDodd : ∀ q p, Odd p → errorCoeffD L q p = 0) {α r P : ℕ} (hP : Odd P) :
    heisenbergErrorCoeff H O L α r P = 0 := by
  unfold heisenbergErrorCoeff
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  have h1 : (if P ∈ Finset.Ico α x.2 then
      star (pfCoeff (timeEvolution H) x.1) * O * errorCoeffD L x.2 P else 0) = 0 := by
    split_ifs <;> simp [hDodd _ _ hP]
  have h2 : (if P ∈ Finset.Ico α x.1 then
      star (errorCoeffD L x.1 P) * O * pfCoeff (timeEvolution H) x.2 else 0) = 0 := by
    split_ifs <;> simp [hDodd _ _ hP]
  have h3 : (∑ p₁ ∈ Finset.Ico α x.1, ∑ p₂ ∈ Finset.Ico α x.2,
      if p₁ + p₂ = P then star (errorCoeffD L x.1 p₁) * O * errorCoeffD L x.2 p₂ else 0) = 0 := by
    refine Finset.sum_eq_zero fun p₁ _ ↦ Finset.sum_eq_zero fun p₂ _ ↦ ?_
    split_ifs with hsum
    · -- Since `p₁ + p₂ = P` is odd, either `p₁` is odd or `p₂` is odd.
      rcases Nat.even_or_odd p₁ with h1e | h1o
      · have h2o : Odd p₂ := by
          rcases h1e with ⟨a, rfl⟩
          rcases hP with ⟨c, hc⟩
          exact ⟨c - a, by omega⟩
        simp [hDodd _ _ h2o]
      · simp [hDodd _ _ h1o]
    · rfl
  rw [h1, h2, h3, add_zero, add_zero]

/-- Analyticity of `t ↦ star (V t) * O * V t` at `0` for real-analytic `V`. -/
private lemma heisenberg_analyticAt {V : ℝ → A} (hV : AnalyticAt ℝ V 0) (O : A) :
    AnalyticAt ℝ (fun t : ℝ ↦ star (V t) * O * V t) 0 := by
  have hstar_an : AnalyticAt ℝ (fun t : ℝ ↦ star (V t)) 0 := by
    have hstar : AnalyticAt ℝ (fun x : A ↦ star x) (V 0) := by
      have hL : (⇑(starL' ℝ : A ≃L[ℝ] A).toContinuousLinearMap) = (star : A → A) := rfl
      rw [← hL]
      exact (starL' ℝ : A ≃L[ℝ] A).toContinuousLinearMap.analyticAt (V 0)
    exact AnalyticAt.comp (g := fun x : A ↦ star x) (f := V) hstar hV
  exact (hstar_an.mul analyticAt_const).mul hV

/-- Master Heisenberg-picture Taylor coefficient expansion for any real-analytic `V` whose
Taylor coefficients satisfy `pfCoeff V q = U_q + ∑ p ∈ Ico α q, s ^ p • D_{q, p}` for all `q`. -/
private theorem pfCoeff_heisenberg_eq_sum {H O : A} {L : ℕ → A} {α : ℕ}
    {V : ℝ → A} (hV : AnalyticAt ℝ V 0) {s : ℝ}
    (hV_coeff : ∀ q : ℕ, pfCoeff V q =
      pfCoeff (timeEvolution H) q + ∑ p ∈ Finset.Ico α q, s ^ p • errorCoeffD L q p)
    (r : ℕ) :
    pfCoeff (fun t : ℝ ↦ star (V t) * O * V t) r =
      pfCoeff (fun t : ℝ ↦ star (timeEvolution H t) * O * timeEvolution H t) r +
        ∑ P ∈ Finset.Ico α r, s ^ P • heisenbergErrorCoeff H O L α r P := by
  have hstar_an : AnalyticAt ℝ (fun t : ℝ ↦ star (V t)) 0 := by
    have hstar : AnalyticAt ℝ (fun x : A ↦ star x) (V 0) := by
      have hL : (⇑(starL' ℝ : A ≃L[ℝ] A).toContinuousLinearMap) = (star : A → A) := rfl
      rw [← hL]
      exact (starL' ℝ : A ≃L[ℝ] A).toContinuousLinearMap.analyticAt (V 0)
    exact AnalyticAt.comp (g := fun x : A ↦ star x) (f := V) hstar hV
  have hUstar_an : AnalyticAt ℝ (fun t : ℝ ↦ star (timeEvolution H t)) 0 := by
    have hstar : AnalyticAt ℝ (fun x : A ↦ star x) (timeEvolution H 0) := by
      have hL : (⇑(starL' ℝ : A ≃L[ℝ] A).toContinuousLinearMap) = (star : A → A) := rfl
      rw [← hL]
      exact (starL' ℝ : A ≃L[ℝ] A).toContinuousLinearMap.analyticAt (timeEvolution H 0)
    exact AnalyticAt.comp (g := fun x : A ↦ star x) (f := timeEvolution H) hstar
      (timeEvolution_analyticAt H 0)
  have hVO_coeff : ∀ q : ℕ, pfCoeff (fun t ↦ star (V t) * O) q = star (pfCoeff V q) * O := by
    intro q
    let R : A →L[ℝ] A := ContinuousLinearMap.mul ℝ A |>.flip O
    have h1 : (fun t ↦ star (V t) * O) = fun t ↦ R (star (V t)) := by ext t; simp [R]
    have hstarV : pfCoeff (fun t ↦ star (V t)) q = star (pfCoeff V q) :=
      pfCoeff_clm_comp (starL' ℝ : A ≃L[ℝ] A).toContinuousLinearMap hV q
    rw [h1, pfCoeff_clm_comp R hstar_an q, hstarV]
    rfl
  have hUO_coeff : ∀ q : ℕ,
      pfCoeff (fun t ↦ star (timeEvolution H t) * O) q =
        star (pfCoeff (timeEvolution H) q) * O := by
    intro q
    let R : A →L[ℝ] A := ContinuousLinearMap.mul ℝ A |>.flip O
    have h1 : (fun t ↦ star (timeEvolution H t) * O) = fun t ↦ R (star (timeEvolution H t)) := by
      ext t; simp [R]
    have hstarU : pfCoeff (fun t ↦ star (timeEvolution H t)) q =
        star (pfCoeff (timeEvolution H) q) :=
      pfCoeff_clm_comp (starL' ℝ : A ≃L[ℝ] A).toContinuousLinearMap (timeEvolution_analyticAt H 0) q
    rw [h1, pfCoeff_clm_comp R hUstar_an q, hstarU]
    rfl
  have hVO_an : AnalyticAt ℝ (fun t ↦ star (V t) * O) 0 := hstar_an.mul analyticAt_const
  have hUO_an : AnalyticAt ℝ (fun t ↦ star (timeEvolution H t) * O) 0 :=
    hUstar_an.mul analyticAt_const
  rw [pfCoeff_mul hVO_an hV r, pfCoeff_mul hUO_an (timeEvolution_analyticAt H 0) r]
  simp_rw [hVO_coeff, hUO_coeff]
  -- Expand each summand `star (V_{x.1}) * O * V_{x.2}` into the exact term plus `P ∈ Ico α r`.
  have hterm : ∀ x ∈ Finset.antidiagonal r,
      star (pfCoeff V x.1) * O * pfCoeff V x.2 =
        star (pfCoeff (timeEvolution H) x.1) * O * pfCoeff (timeEvolution H) x.2 +
        ∑ P ∈ Finset.Ico α r, s ^ P •
          ((if P ∈ Finset.Ico α x.2 then
              star (pfCoeff (timeEvolution H) x.1) * O * errorCoeffD L x.2 P
            else 0) +
           (if P ∈ Finset.Ico α x.1 then
              star (errorCoeffD L x.1 P) * O * pfCoeff (timeEvolution H) x.2
            else 0) +
           ∑ p₁ ∈ Finset.Ico α x.1, ∑ p₂ ∈ Finset.Ico α x.2,
             if p₁ + p₂ = P then star (errorCoeffD L x.1 p₁) * O * errorCoeffD L x.2 p₂
             else 0) := by
    intro x hx
    have hx_sum : x.1 + x.2 = r := Finset.mem_antidiagonal.mp hx
    rw [hV_coeff x.1, hV_coeff x.2, star_add, star_sum]
    simp_rw [star_smul, star_trivial]
    -- Expand `(U₁† + E₁†) * O * (U₂ + E₂)`.
    set U₁ := star (pfCoeff (timeEvolution H) x.1)
    set U₂ := pfCoeff (timeEvolution H) x.2
    set E₁ := ∑ p₁ ∈ Finset.Ico α x.1, s ^ p₁ • star (errorCoeffD L x.1 p₁)
    set E₂ := ∑ p₂ ∈ Finset.Ico α x.2, s ^ p₂ • errorCoeffD L x.2 p₂
    have hexpand : (U₁ + E₁) * O * (U₂ + E₂) =
        U₁ * O * U₂ + (U₁ * O * E₂ + E₁ * O * U₂ + E₁ * O * E₂) := by
      noncomm_ring
    rw [hexpand]
    congr 1
    -- Express each of the three error parts as a sum over `P ∈ Ico α r`.
    have hpart1 : U₁ * O * E₂ =
        ∑ P ∈ Finset.Ico α r, s ^ P •
          (if P ∈ Finset.Ico α x.2 then U₁ * O * errorCoeffD L x.2 P else 0) := by
      rw [Finset.mul_sum]
      have hsub : Finset.Ico α x.2 ⊆ Finset.Ico α r := Finset.Ico_subset_Ico_right (by omega)
      calc ∑ p₂ ∈ Finset.Ico α x.2, U₁ * O * (s ^ p₂ • errorCoeffD L x.2 p₂)
          = ∑ p₂ ∈ Finset.Ico α x.2, s ^ p₂ • (U₁ * O * errorCoeffD L x.2 p₂) := by
            refine Finset.sum_congr rfl fun p₂ _ ↦ by rw [mul_smul_comm]
        _ = ∑ P ∈ Finset.Ico α r,
              if P ∈ Finset.Ico α x.2 then s ^ P • (U₁ * O * errorCoeffD L x.2 P) else 0 :=
            (Finset.sum_subset_zero_on_sdiff hsub
              (fun P hP ↦ by
                have hnot : P ∉ Finset.Ico α x.2 := (Finset.mem_sdiff.mp hP).2
                simp [hnot])
              (fun P hP ↦ by simp [hP]))
        _ = ∑ P ∈ Finset.Ico α r, s ^ P •
              (if P ∈ Finset.Ico α x.2 then U₁ * O * errorCoeffD L x.2 P else 0) := by
            refine Finset.sum_congr rfl fun P _ ↦ by split_ifs <;> simp
    have hpart2 : E₁ * O * U₂ =
        ∑ P ∈ Finset.Ico α r, s ^ P •
          (if P ∈ Finset.Ico α x.1 then star (errorCoeffD L x.1 P) * O * U₂ else 0) := by
      rw [Finset.sum_mul, Finset.sum_mul]
      have hsub : Finset.Ico α x.1 ⊆ Finset.Ico α r := Finset.Ico_subset_Ico_right (by omega)
      calc ∑ p₁ ∈ Finset.Ico α x.1, s ^ p₁ • star (errorCoeffD L x.1 p₁) * O * U₂
          = ∑ p₁ ∈ Finset.Ico α x.1, s ^ p₁ • (star (errorCoeffD L x.1 p₁) * O * U₂) := by
            refine Finset.sum_congr rfl fun p₁ _ ↦ by rw [smul_mul_assoc, smul_mul_assoc]
        _ = ∑ P ∈ Finset.Ico α r,
              if P ∈ Finset.Ico α x.1 then s ^ P • (star (errorCoeffD L x.1 P) * O * U₂) else 0 :=
            (Finset.sum_subset_zero_on_sdiff hsub
              (fun P hP ↦ by
                have hnot : P ∉ Finset.Ico α x.1 := (Finset.mem_sdiff.mp hP).2
                simp [hnot])
              (fun P hP ↦ by simp [hP]))
        _ = ∑ P ∈ Finset.Ico α r, s ^ P •
              (if P ∈ Finset.Ico α x.1 then star (errorCoeffD L x.1 P) * O * U₂ else 0) := by
            refine Finset.sum_congr rfl fun P _ ↦ by split_ifs <;> simp
    have hpart3 : E₁ * O * E₂ =
        ∑ P ∈ Finset.Ico α r, s ^ P •
          (∑ p₁ ∈ Finset.Ico α x.1, ∑ p₂ ∈ Finset.Ico α x.2,
            if p₁ + p₂ = P then star (errorCoeffD L x.1 p₁) * O * errorCoeffD L x.2 p₂ else 0) := by
      rw [Finset.sum_mul, Finset.sum_mul]
      have hlhs :
          ∑ p₁ ∈ Finset.Ico α x.1, s ^ p₁ • star (errorCoeffD L x.1 p₁) * O * E₂ =
          ∑ p₁ ∈ Finset.Ico α x.1, ∑ p₂ ∈ Finset.Ico α x.2,
            s ^ (p₁ + p₂) • (star (errorCoeffD L x.1 p₁) * O * errorCoeffD L x.2 p₂) := by
        refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
        dsimp only [E₂]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p₂ _ ↦ ?_
        rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_add]
      rw [hlhs]
      -- Swap `∑ P` inside `∑ p₁ ∑ p₂`.
      have hrhs :
          ∑ P ∈ Finset.Ico α r, s ^ P •
            (∑ p₁ ∈ Finset.Ico α x.1, ∑ p₂ ∈ Finset.Ico α x.2,
              if p₁ + p₂ = P then star (errorCoeffD L x.1 p₁) * O * errorCoeffD L x.2 p₂
              else 0) =
          ∑ p₁ ∈ Finset.Ico α x.1, ∑ p₂ ∈ Finset.Ico α x.2,
            ∑ P ∈ Finset.Ico α r,
              if p₁ + p₂ = P then s ^ P • (star (errorCoeffD L x.1 p₁) * O * errorCoeffD L x.2 p₂)
              else 0 := by
        simp_rw [Finset.smul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p₂ _ ↦ ?_
        refine Finset.sum_congr rfl fun P _ ↦ by split_ifs <;> simp
      rw [hrhs]
      refine Finset.sum_congr rfl fun p₁ hp₁ ↦ Finset.sum_congr rfl fun p₂ hp₂ ↦ ?_
      have h1m := Finset.mem_Ico.mp hp₁
      have h2m := Finset.mem_Ico.mp hp₂
      have hmemP : p₁ + p₂ ∈ Finset.Ico α r := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      rw [Finset.sum_eq_single (p₁ + p₂)]
      · simp
      · intro P _ hne
        have hne' : p₁ + p₂ ≠ P := hne.symm
        simp [hne']
      · intro hnot
        exact absurd hmemP hnot
    rw [hpart1, hpart2, hpart3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun P _ ↦ by rw [smul_add, smul_add]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  rw [heisenbergErrorCoeff, Finset.smul_sum]

/-- Helper giving `pfCoeff (foldedPF T n) q = U_q + ∑ p ∈ Ico α q, (n⁻¹)^p • D_{q, p}`
uniformly for ALL `q : ℕ` (including `q = 0`). -/
private lemma foldedPF_pfCoeff_all {H : A} {α : ℕ} (hα : 1 ≤ α) {T : ℝ → A}
    (hT : IsProductFormula H α T) {n : ℕ} (hn : 1 ≤ n) (q : ℕ) :
    pfCoeff (foldedPF T n) q =
      pfCoeff (timeEvolution H) q +
        ∑ p ∈ Finset.Ico α q, ((n : ℝ)⁻¹) ^ p • errorCoeffD (logCoeff T) q p := by
  rcases q with _ | q
  · rw [foldedPF_pfCoeff_zero hT, pfCoeff_timeEvolution, Finset.Ico_eq_empty (by omega)]
    simp
  · exact foldedPF_pfCoeff_eq hα hT hn (Nat.succ_pos q)

/-- Helper giving `pfCoeff (foldedPF (dualChannel T) n) q` uniformly for ALL `q : ℕ`. -/
private lemma foldedPF_dualChannel_pfCoeff_all {H : A} {α : ℕ} (hα : 1 ≤ α) (hH : IsSelfAdjoint H)
    {T : ℝ → A} (hT : IsProductFormula H α T) {n : ℕ} (hn : 1 ≤ n) (q : ℕ) :
    pfCoeff (foldedPF (dualChannel T) n) q =
      pfCoeff (timeEvolution H) q +
        ∑ p ∈ Finset.Ico α q, (-(n : ℝ)⁻¹) ^ p • errorCoeffD (logCoeff T) q p := by
  rcases q with _ | q
  · rw [foldedPF_pfCoeff_zero (hT.dualChannel hH), pfCoeff_timeEvolution,
      Finset.Ico_eq_empty (by omega)]
    simp
  · exact foldedPF_dualChannel_pfCoeff_eq hα hT hn (Nat.succ_pos q)

/-- Shared cancellation lemma for conventional MPFs in the Heisenberg picture. -/
private lemma mpf_heisenberg_isBigO_of_cancel {K α m : ℕ} (hα : 1 ≤ α) {H : A} (O : A)
    {T : ℝ → A} (hT : IsProductFormula H α T) {c : Fin K → ℝ} {n : Fin K → ℕ}
    (hn : ∀ i, 1 ≤ n i) (hsum : ∑ i : Fin K, c i = 1)
    (hcancel : ∀ r < m, ∀ P ∈ Finset.Ico α r,
      (∑ i : Fin K, c i * ((n i : ℝ)⁻¹) ^ P) • heisenbergErrorCoeff H O (logCoeff T) α r P = 0) :
    (fun t : ℝ ↦
        (∑ i : Fin K, c i • (star (foldedPF T (n i) t) * O * foldedPF T (n i) t)) -
          star (timeEvolution H t) * O * timeEvolution H t) =O[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ t ^ m := by
  have hterm_an : ∀ i : Fin K,
      AnalyticAt ℝ (fun t : ℝ ↦ c i • (star (foldedPF T (n i) t) * O * foldedPF T (n i) t)) 0 :=
    fun i ↦ (heisenberg_analyticAt (foldedPF_analyticAt hT (n i)) O).const_smul
  have hsum_an : AnalyticAt ℝ
      (fun t : ℝ ↦ ∑ i : Fin K, c i • (star (foldedPF T (n i) t) * O * foldedPF T (n i) t)) 0 := by
    have h := Finset.analyticAt_sum (Finset.univ : Finset (Fin K)) fun i _ ↦ hterm_an i
    convert h using 1; ext t; simp
  have hU_an := heisenberg_analyticAt (timeEvolution_analyticAt H 0) O
  have hdiff_an : AnalyticAt ℝ
      (fun t : ℝ ↦
        (∑ i : Fin K, c i • (star (foldedPF T (n i) t) * O * foldedPF T (n i) t)) -
          star (timeEvolution H t) * O * timeEvolution H t) 0 := hsum_an.sub hU_an
  refine (isBigO_pow_iff_pfCoeff_eq_zero hdiff_an m).mpr fun r hr ↦ ?_
  rw [pfCoeff_sub hsum_an hU_an r, pfCoeff_finset_sum Finset.univ (fun i _ ↦ hterm_an i) r]
  have hsmul : ∀ i : Fin K,
      pfCoeff (fun t ↦ c i • (star (foldedPF T (n i) t) * O * foldedPF T (n i) t)) r =
        c i • pfCoeff (fun t ↦ star (foldedPF T (n i) t) * O * foldedPF T (n i) t) r :=
    fun i ↦ pfCoeff_const_smul (heisenberg_analyticAt (foldedPF_analyticAt hT (n i)) O) (c i) r
  simp_rw [hsmul, pfCoeff_heisenberg_eq_sum (foldedPF_analyticAt hT _)
    (foldedPF_pfCoeff_all hα hT (hn _)) r, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul,
    hsum, one_smul, add_sub_cancel_left]
  simp_rw [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun P hP ↦ ?_
  rw [← Finset.sum_smul]
  exact hcancel r hr P hP

/-- Shared cancellation lemma for dual-channel MPFs in the Heisenberg picture. -/
private lemma dcmpf_heisenberg_isBigO_of_cancel {K α m : ℕ} (hα : 1 ≤ α) {H : A}
    (hH : IsSelfAdjoint H) (O : A) {T : ℝ → A} (hT : IsProductFormula H α T)
    {c : Fin K → ℝ} {n : Fin K → ℕ} (hn : ∀ i, 1 ≤ n i) (hsum : ∑ i : Fin K, c i = 1)
    (hcancel : ∀ r < m, ∀ P ∈ Finset.Ico α r, Even P → ∑ i : Fin K, c i * ((n i : ℝ)⁻¹) ^ P = 0) :
    (fun t : ℝ ↦
        (1 / 2 : ℝ) • ∑ i : Fin K, c i •
          (star (foldedPF T (n i) t) * O * foldedPF T (n i) t +
            star (foldedPF (dualChannel T) (n i) t) * O * foldedPF (dualChannel T) (n i) t) -
          star (timeEvolution H t) * O * timeEvolution H t) =O[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ t ^ m := by
  have hTbar := hT.dualChannel hH
  have h1_an : ∀ i : Fin K,
      AnalyticAt ℝ (fun t : ℝ ↦ star (foldedPF T (n i) t) * O * foldedPF T (n i) t) 0 :=
    fun i ↦ heisenberg_analyticAt (foldedPF_analyticAt hT (n i)) O
  have h2_an : ∀ i : Fin K,
      AnalyticAt ℝ (fun t : ℝ ↦
        star (foldedPF (dualChannel T) (n i) t) * O * foldedPF (dualChannel T) (n i) t) 0 :=
    fun i ↦ heisenberg_analyticAt (foldedPF_analyticAt hTbar (n i)) O
  have hterm_an : ∀ i : Fin K,
      AnalyticAt ℝ (fun t : ℝ ↦
        c i • ((1 / 2 : ℝ) •
          (star (foldedPF T (n i) t) * O * foldedPF T (n i) t +
            star (foldedPF (dualChannel T) (n i) t) * O * foldedPF (dualChannel T) (n i) t))) 0 :=
    fun i ↦ ((h1_an i).add (h2_an i)).const_smul.const_smul
  have hsum_eq :
      (fun t : ℝ ↦
        (1 / 2 : ℝ) • ∑ i : Fin K, c i •
          (star (foldedPF T (n i) t) * O * foldedPF T (n i) t +
            star (foldedPF (dualChannel T) (n i) t) * O * foldedPF (dualChannel T) (n i) t)) =
      fun t : ℝ ↦ ∑ i : Fin K, c i • ((1 / 2 : ℝ) •
          (star (foldedPF T (n i) t) * O * foldedPF T (n i) t +
            star (foldedPF (dualChannel T) (n i) t) * O * foldedPF (dualChannel T) (n i) t)) := by
    ext t
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by rw [smul_comm]
  have hsum_an : AnalyticAt ℝ
      (fun t : ℝ ↦
        (1 / 2 : ℝ) • ∑ i : Fin K, c i •
          (star (foldedPF T (n i) t) * O * foldedPF T (n i) t +
            star (foldedPF (dualChannel T) (n i) t) * O * foldedPF (dualChannel T) (n i) t)) 0 := by
    rw [hsum_eq]
    have h := Finset.analyticAt_sum (Finset.univ : Finset (Fin K)) fun i _ ↦ hterm_an i
    convert h using 1; ext t; simp
  have hU_an := heisenberg_analyticAt (timeEvolution_analyticAt H 0) O
  have hdiff_an : AnalyticAt ℝ
      (fun t : ℝ ↦
        (1 / 2 : ℝ) • ∑ i : Fin K, c i •
          (star (foldedPF T (n i) t) * O * foldedPF T (n i) t +
            star (foldedPF (dualChannel T) (n i) t) * O * foldedPF (dualChannel T) (n i) t) -
          star (timeEvolution H t) * O * timeEvolution H t) 0 := hsum_an.sub hU_an
  refine (isBigO_pow_iff_pfCoeff_eq_zero hdiff_an m).mpr fun r hr ↦ ?_
  rw [pfCoeff_sub hsum_an hU_an r, hsum_eq,
    pfCoeff_finset_sum Finset.univ (fun i _ ↦ hterm_an i) r]
  have havg_coeff : ∀ i : Fin K,
      pfCoeff (fun t : ℝ ↦ c i • ((1 / 2 : ℝ) •
          (star (foldedPF T (n i) t) * O * foldedPF T (n i) t +
            star (foldedPF (dualChannel T) (n i) t) * O * foldedPF (dualChannel T) (n i) t))) r =
        c i • (pfCoeff (fun t : ℝ ↦ star (timeEvolution H t) * O * timeEvolution H t) r +
          ∑ P ∈ Finset.Ico α r,
            (((1 + (-1 : ℝ) ^ P) / 2) * ((n i : ℝ)⁻¹) ^ P) •
              heisenbergErrorCoeff H O (logCoeff T) α r P) := by
    intro i
    have hadd_an : AnalyticAt ℝ
        (fun t : ℝ ↦ star (foldedPF T (n i) t) * O * foldedPF T (n i) t +
          star (foldedPF (dualChannel T) (n i) t) * O * foldedPF (dualChannel T) (n i) t) 0 :=
      (h1_an i).add (h2_an i)
    have h12_an : AnalyticAt ℝ
        (fun t : ℝ ↦ (1 / 2 : ℝ) • (star (foldedPF T (n i) t) * O * foldedPF T (n i) t +
          star (foldedPF (dualChannel T) (n i) t) * O * foldedPF (dualChannel T) (n i) t)) 0 :=
      analyticAt_const.smul hadd_an
    rw [pfCoeff_const_smul h12_an (c i) r, pfCoeff_const_smul hadd_an (1 / 2 : ℝ) r]
    congr 1
    rw [pfCoeff_add' (h1_an i) (h2_an i) r,
      pfCoeff_heisenberg_eq_sum (foldedPF_analyticAt hT (n i))
        (foldedPF_pfCoeff_all hα hT (hn i)) r,
      pfCoeff_heisenberg_eq_sum (foldedPF_analyticAt hTbar (n i))
        (foldedPF_dualChannel_pfCoeff_all hα hH hT (hn i)) r]
    have hadd :
        (pfCoeff (fun t ↦ star (timeEvolution H t) * O * timeEvolution H t) r +
            ∑ P ∈ Finset.Ico α r, ((n i : ℝ)⁻¹) ^ P •
              heisenbergErrorCoeff H O (logCoeff T) α r P) +
          (pfCoeff (fun t ↦ star (timeEvolution H t) * O * timeEvolution H t) r +
            ∑ P ∈ Finset.Ico α r, (-(n i : ℝ)⁻¹) ^ P •
              heisenbergErrorCoeff H O (logCoeff T) α r P) =
        (2 : ℝ) • pfCoeff (fun t ↦ star (timeEvolution H t) * O * timeEvolution H t) r +
          ∑ P ∈ Finset.Ico α r,
            ((1 + (-1 : ℝ) ^ P) * ((n i : ℝ)⁻¹) ^ P) •
              heisenbergErrorCoeff H O (logCoeff T) α r P := by
      rw [two_smul, add_add_add_comm, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun P _ ↦ ?_
      rw [← add_smul, neg_eq_neg_one_mul, mul_pow]
      congr 1
      ring
    rw [hadd, smul_add, smul_smul, Finset.smul_sum]
    have h12 : (1 / 2 : ℝ) * 2 = 1 := by norm_num
    rw [h12, one_smul]
    congr 1
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    rw [smul_smul]
    congr 1
    ring
  simp_rw [havg_coeff, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hsum,
    one_smul, add_sub_cancel_left]
  simp_rw [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun P hP ↦ ?_
  rcases Nat.even_or_odd P with hPe | hPo
  · rw [← Finset.sum_smul]
    have hfactor : ∑ i : Fin K, c i * ((1 + (-1 : ℝ) ^ P) / 2 * ((n i : ℝ)⁻¹) ^ P) =
        ((1 + (-1 : ℝ) ^ P) / 2) * ∑ i : Fin K, c i * ((n i : ℝ)⁻¹) ^ P := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hfactor, hcancel r hr P hP hPe, mul_zero, zero_smul]
  · have hodd_zero : (1 + (-1 : ℝ) ^ P) / 2 = 0 := by
      rw [hPo.neg_one_pow]; norm_num
    simp [hodd_zero]

/-- **Conventional regular MPF (Heisenberg picture, Appendix A.2)**:
`∑ c_i (T^{n_i}(t/n_i))† O T^{n_i}(t/n_i) = U(t)† O U(t) + O(t^(α + K))`. -/
theorem conventional_mpf_heisenberg_regular {K α : ℕ} (hα : 1 ≤ α) {H : A} (O : A)
    {T : ℝ → A} (hT : IsProductFormula H α T)
    {c : Fin K → ℝ} {n : Fin K → ℕ} (hn : ∀ i, 1 ≤ n i)
    (hV : SatisfiesRegularVandermonde α c n) :
    (fun t : ℝ ↦
        (∑ i : Fin K, c i • (star (foldedPF T (n i) t) * O * foldedPF T (n i) t)) -
          star (timeEvolution H t) * O * timeEvolution H t) =O[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ t ^ (α + K) := by
  have hK : 1 ≤ K := pos_of_sum_eq_one hV.sum_eq_one
  refine mpf_heisenberg_isBigO_of_cancel hα O hT hn hV.sum_eq_one fun r hr P hP ↦ ?_
  have hPm := Finset.mem_Ico.mp hP
  have hvan : ∑ i : Fin K, c i * ((n i : ℝ)⁻¹) ^ P = 0 := by
    have hPeq : P = α + (P - α) := by omega
    rw [hPeq]
    exact hV.vanish (P - α) (by omega)
  rw [hvan, zero_smul]

/-- **Conventional symmetric MPF (Heisenberg picture, Appendix A.2)**:
for symmetric even-order `T`, `∑ c_i (T^{n_i})† O T^{n_i} = U† O U + O(t^(α + 2K - 1))`. -/
theorem conventional_mpf_heisenberg_symmetric {K α : ℕ} (hα : 1 ≤ α) (hα_even : Even α)
    {H : A} (O : A) {T : ℝ → A} (hT : IsProductFormula H α T) (hSym : IsSymmetricPF T)
    {c : Fin K → ℝ} {n : Fin K → ℕ} (hn : ∀ i, 1 ≤ n i)
    (hV : SatisfiesSymmetricVandermonde α c n) :
    (fun t : ℝ ↦
        (∑ i : Fin K, c i • (star (foldedPF T (n i) t) * O * foldedPF T (n i) t)) -
          star (timeEvolution H t) * O * timeEvolution H t) =O[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ t ^ (α + 2 * K - 1) := by
  have hK : 1 ≤ K := pos_of_sum_eq_one hV.sum_eq_one
  refine mpf_heisenberg_isBigO_of_cancel hα O hT hn hV.sum_eq_one fun r hr P hP ↦ ?_
  have hPm := Finset.mem_Ico.mp hP
  rcases Nat.even_or_odd P with hPe | hPo
  · rcases hα_even with ⟨a, rfl⟩
    rcases hPe with ⟨b, rfl⟩
    have hvan : ∑ i : Fin K, c i * ((n i : ℝ)⁻¹) ^ (b + b) = 0 := by
      have hPeq : b + b = (a + a) + 2 * (b - a) := by omega
      rw [hPeq]
      exact hV.vanish (b - a) (by omega)
    rw [hvan, zero_smul]
  · have hH0 : heisenbergErrorCoeff H O (logCoeff T) α r P = 0 :=
      heisenbergErrorCoeff_odd_eq_zero H O
        (fun q p hp ↦ errorCoeffD_odd_eq_zero
          (fun k hk ↦ logCoeff_even_eq_zero_of_isSymmetric hT hSym hk) hp) hPo
    rw [hH0, smul_zero]

/-- **Dual-channel MPF for odd order `α` (Heisenberg picture, Appendix B.2)**:
`(1/2) ∑ c_i ((T^{n_i})† O T^{n_i} + (T̄^{n_i})† O T̄^{n_i}) = U† O U + O(t^(α + 2K))`. -/
theorem dcmpf_heisenberg_odd {K α : ℕ} (hα_odd : Odd α) {H : A} (hH : IsSelfAdjoint H) (O : A)
    {T : ℝ → A} (hT : IsProductFormula H α T)
    {c : Fin K → ℝ} {n : Fin K → ℕ} (hn : ∀ i, 1 ≤ n i)
    (hV : SatisfiesDualVandermonde α c n) :
    (fun t : ℝ ↦
        (1 / 2 : ℝ) • ∑ i : Fin K, c i •
          (star (foldedPF T (n i) t) * O * foldedPF T (n i) t +
            star (foldedPF (dualChannel T) (n i) t) * O * foldedPF (dualChannel T) (n i) t) -
          star (timeEvolution H t) * O * timeEvolution H t) =O[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ t ^ (α + 2 * K) := by
  have hα : 1 ≤ α := by rcases hα_odd with ⟨m, rfl⟩; omega
  have hK : 1 ≤ K := pos_of_sum_eq_one hV.sum_eq_one
  refine dcmpf_heisenberg_isBigO_of_cancel hα hH O hT hn hV.sum_eq_one fun r hr P hP hPe ↦ ?_
  have hPm := Finset.mem_Ico.mp hP
  rcases hα_odd with ⟨a, rfl⟩
  rcases hPe with ⟨b, rfl⟩
  have hPeq : b + b = (2 * a + 1) + 1 + 2 * (b - a - 1) := by omega
  rw [hPeq]
  exact hV.vanish (b - a - 1) (by omega)

/-- **Dual-channel MPF for even order `α` (Heisenberg picture, sharp companion)**:
gives `O(t^(α + 2K - 1))` under `SatisfiesSymmetricVandermonde α c n`. -/
theorem dcmpf_heisenberg_even {K α : ℕ} (hα : 1 ≤ α) (hα_even : Even α) {H : A}
    (hH : IsSelfAdjoint H) (O : A) {T : ℝ → A} (hT : IsProductFormula H α T)
    {c : Fin K → ℝ} {n : Fin K → ℕ} (hn : ∀ i, 1 ≤ n i)
    (hV : SatisfiesSymmetricVandermonde α c n) :
    (fun t : ℝ ↦
        (1 / 2 : ℝ) • ∑ i : Fin K, c i •
          (star (foldedPF T (n i) t) * O * foldedPF T (n i) t +
            star (foldedPF (dualChannel T) (n i) t) * O * foldedPF (dualChannel T) (n i) t) -
          star (timeEvolution H t) * O * timeEvolution H t) =O[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ t ^ (α + 2 * K - 1) := by
  have hK : 1 ≤ K := pos_of_sum_eq_one hV.sum_eq_one
  refine dcmpf_heisenberg_isBigO_of_cancel hα hH O hT hn hV.sum_eq_one fun r hr P hP hPe ↦ ?_
  have hPm := Finset.mem_Ico.mp hP
  rcases hα_even with ⟨a, rfl⟩
  rcases hPe with ⟨b, rfl⟩
  have hPeq : b + b = (a + a) + 2 * (b - a) := by omega
  rw [hPeq]
  exact hV.vanish (b - a) (by omega)

/-! ### Hilbert-space expectation-value theorems (Eqs. `eq:mpf_extra` and `eq:mpf_dual_extra`) -/

section HilbertExpectation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- Applying `V ↦ ⟨ψ, V ψ⟩` preserves `O(t^m)` bounds. -/
private lemma isBigO_expectation_of_isBigO {f : ℝ → E →L[ℂ] E} {m : ℕ} (ψ : E)
    (hf : f =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ m) :
    (fun t : ℝ ↦ ⟪ψ, f t ψ⟫_ℂ) =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ m := by
  have hbound : (fun t : ℝ ↦ ⟪ψ, f t ψ⟫_ℂ) =O[𝓝 (0 : ℝ)] f := by
    refine IsBigO.of_bound (‖ψ‖ * ‖ψ‖) ?_
    filter_upwards with t
    calc ‖⟪ψ, f t ψ⟫_ℂ‖ ≤ ‖ψ‖ * ‖f t ψ‖ := norm_inner_le_norm ψ (f t ψ)
      _ ≤ ‖ψ‖ * (‖f t‖ * ‖ψ‖) := mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _)
          (norm_nonneg ψ)
      _ = ‖ψ‖ * ‖ψ‖ * ‖f t‖ := by ring
  exact hbound.trans hf

omit [CompleteSpace E] in
private lemma inner_real_smul_right (ψ x : E) (r : ℝ) :
    ⟪ψ, r • x⟫_ℂ = (r : ℂ) * ⟪ψ, x⟫_ℂ := by
  rw [← Complex.coe_smul, inner_smul_right]

/-- **Conventional regular MPF (expectation value level, Section 2 Eq. `eq:mpf_extra`,
Appendix A.2 Eq. `eq:mpf_expec`)**:
`⟨O(t)⟩_MPF = ⟨O(t)⟩_U + O(t^(α + K))`. -/
theorem conventional_mpf_expectation_regular {K α : ℕ} (hα : 1 ≤ α)
    {H : E →L[ℂ] E} (O : E →L[ℂ] E) (ψ : E) {T : ℝ → E →L[ℂ] E}
    (hT : IsProductFormula H α T) {c : Fin K → ℝ} {n : Fin K → ℕ}
    (hn : ∀ i, 1 ≤ n i) (hV : SatisfiesRegularVandermonde α c n) :
    (fun t : ℝ ↦ mpfExpectation ψ O T c n t - expectationVal ψ O (timeEvolution H t))
      =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ (α + K) := by
  have h := isBigO_expectation_of_isBigO ψ (conventional_mpf_heisenberg_regular hα O hT hn hV)
  convert h using 1
  ext t
  simp only [mpfExpectation_eq, expectationVal_eq, sub_apply, sum_apply, smul_apply,
    inner_sub_right, inner_sum, inner_real_smul_right]

/-- **Conventional symmetric MPF (expectation value level, Section 2 Eq. `eq:mpf_extra`,
Appendix A.2)**: for symmetric even-order `T`,
`⟨O(t)⟩_MPF = ⟨O(t)⟩_U + O(t^(α + 2K - 1))`. -/
theorem conventional_mpf_expectation_symmetric {K α : ℕ} (hα : 1 ≤ α) (hα_even : Even α)
    {H : E →L[ℂ] E} (O : E →L[ℂ] E) (ψ : E) {T : ℝ → E →L[ℂ] E}
    (hT : IsProductFormula H α T) (hSym : IsSymmetricPF T)
    {c : Fin K → ℝ} {n : Fin K → ℕ} (hn : ∀ i, 1 ≤ n i)
    (hV : SatisfiesSymmetricVandermonde α c n) :
    (fun t : ℝ ↦ mpfExpectation ψ O T c n t - expectationVal ψ O (timeEvolution H t))
      =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ (α + 2 * K - 1) := by
  have h := isBigO_expectation_of_isBigO ψ
    (conventional_mpf_heisenberg_symmetric hα hα_even O hT hSym hn hV)
  convert h using 1
  ext t
  simp only [mpfExpectation_eq, expectationVal_eq, sub_apply, sum_apply, smul_apply,
    inner_sub_right, inner_sum, inner_real_smul_right]

/-- **Dual-channel MPF for odd order `α` (expectation value level, Section 3
Eq. `eq:mpf_dual_extra`, Appendix B.2)**:
`⟨O(t)⟩_DCMPF = ⟨O(t)⟩_U + O(t^(α + 2K))`. -/
theorem dcmpf_expectation_odd {K α : ℕ} (hα_odd : Odd α)
    {H : E →L[ℂ] E} (hH : IsSelfAdjoint H) (O : E →L[ℂ] E) (ψ : E)
    {T : ℝ → E →L[ℂ] E} (hT : IsProductFormula H α T)
    {c : Fin K → ℝ} {n : Fin K → ℕ} (hn : ∀ i, 1 ≤ n i)
    (hV : SatisfiesDualVandermonde α c n) :
    (fun t : ℝ ↦ dcmpfExpectation ψ O T c n t - expectationVal ψ O (timeEvolution H t))
      =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ (α + 2 * K) := by
  have h := isBigO_expectation_of_isBigO ψ (dcmpf_heisenberg_odd hα_odd hH O hT hn hV)
  convert h using 1
  ext t
  simp only [dcmpfExpectation_eq, expectationVal_eq, sub_apply, smul_apply, sum_apply, add_apply,
    inner_sub_right, inner_real_smul_right, inner_sum, inner_add_right]
  push_cast
  rfl

/-- **Dual-channel MPF for even order `α` (expectation value level, sharp companion)**:
`⟨O(t)⟩_DCMPF = ⟨O(t)⟩_U + O(t^(α + 2K - 1))`. -/
theorem dcmpf_expectation_even {K α : ℕ} (hα : 1 ≤ α) (hα_even : Even α)
    {H : E →L[ℂ] E} (hH : IsSelfAdjoint H) (O : E →L[ℂ] E) (ψ : E)
    {T : ℝ → E →L[ℂ] E} (hT : IsProductFormula H α T)
    {c : Fin K → ℝ} {n : Fin K → ℕ} (hn : ∀ i, 1 ≤ n i)
    (hV : SatisfiesSymmetricVandermonde α c n) :
    (fun t : ℝ ↦ dcmpfExpectation ψ O T c n t - expectationVal ψ O (timeEvolution H t))
      =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ (α + 2 * K - 1) := by
  have h := isBigO_expectation_of_isBigO ψ (dcmpf_heisenberg_even hα hα_even hH O hT hn hV)
  convert h using 1
  ext t
  simp only [dcmpfExpectation_eq, expectationVal_eq, sub_apply, smul_apply, sum_apply, add_apply,
    inner_sub_right, inner_real_smul_right, inner_sum, inner_add_right]
  push_cast
  rfl

end HilbertExpectation

end HeisenbergAndExpectation

/-! ### Variance and shot-cost ratio (Section 3, lines 151–160) -/

section VarianceAndShotCost

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Variance of the DCMPF estimator (Section 3, lines 152–155)**: for jointly independent
square-integrable circuit estimators `X_i` (channel `T^{n_i}`) and `Y_i` (channel `T̄^{n_i}`),
`Var[(1/2) ∑ c_i (X_i + Y_i)] = (1/4) ∑ c_i^2 (Var[X_i] + Var[Y_i])`. -/
theorem dcmpf_variance_eq {K : ℕ} (c : Fin K → ℝ) (X Y : Fin K → Ω → ℝ)
    (hX : ∀ i, MemLp (X i) 2 μ) (hY : ∀ i, MemLp (Y i) 2 μ)
    (hindep : iIndepFun (fun p : Fin K × Bool ↦ if p.2 then Y p.1 else X p.1) μ) :
    Var[fun ω ↦ (1 / 2 : ℝ) * ∑ i : Fin K, c i * (X i ω + Y i ω); μ] =
      (1 / 4 : ℝ) * ∑ i : Fin K, (c i) ^ 2 * (Var[X i; μ] + Var[Y i; μ]) := by
  let Z : Fin K × Bool → Ω → ℝ := fun p ω ↦ c p.1 * (if p.2 then Y p.1 ω else X p.1 ω)
  have hZ_mem : ∀ p : Fin K × Bool, MemLp (Z p) 2 μ := by
    intro ⟨i, b⟩
    cases b
    · exact (hX i).const_mul (c i)
    · exact (hY i).const_mul (c i)
  have hsum_eq : (fun ω ↦ ∑ i : Fin K, c i * (X i ω + Y i ω)) =
      fun ω ↦ ∑ p : Fin K × Bool, Z p ω := by
    ext ω
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Z, mul_add, add_comm]
  rw [ProbabilityTheory.variance_const_mul, hsum_eq, ProbabilityTheory.variance_fun_sum hZ_mem]
  have hhalf_sq : ((1 / 2 : ℝ) ^ 2) = 1 / 4 := by norm_num
  rw [hhalf_sq]
  congr 1
  -- All off-diagonal covariances vanish by independence!
  have hoff : ∀ p q : Fin K × Bool, p ≠ q → cov[Z p, Z q; μ] = 0 := by
    intro ⟨i, b⟩ ⟨j, b'⟩ hpq
    have hind : IndepFun (if b then Y i else X i) (if b' then Y j else X j) μ :=
      hindep.indepFun hpq
    have hZ_ind : IndepFun (Z (i, b)) (Z (j, b')) μ := by
      have hm1 : Measurable (fun x : ℝ ↦ c i * x) := measurable_const.mul measurable_id
      have hm2 : Measurable (fun x : ℝ ↦ c j * x) := measurable_const.mul measurable_id
      have h1 : Z (i, b) = (fun x : ℝ ↦ c i * x) ∘ (if b then Y i else X i) := by
        ext ω; cases b <;> rfl
      have h2 : Z (j, b') = (fun x : ℝ ↦ c j * x) ∘ (if b' then Y j else X j) := by
        ext ω; cases b' <;> rfl
      rw [h1, h2]
      exact hind.comp hm1 hm2
    exact hZ_ind.covariance_eq_zero (hZ_mem (i, b)) (hZ_mem (j, b'))
  have hdiag : ∑ p : Fin K × Bool, ∑ q : Fin K × Bool, cov[Z p, Z q; μ] =
      ∑ p : Fin K × Bool, Var[Z p; μ] := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_eq_single p]
    · exact ProbabilityTheory.covariance_self (hZ_mem p).aestronglyMeasurable.aemeasurable
    · intro q _ hqp
      exact hoff p q hqp.symm
    · intro hnot
      exact absurd (Finset.mem_univ p) hnot
  rw [hdiag, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Fintype.sum_bool, Z, Bool.false_eq_true, ↓reduceIte,
    ProbabilityTheory.variance_const_mul]
  ring

/-- **Equal variance under equal total shot budget (Section 3, line 156)**: splitting the same
total shot count across the `2K` DCMPF channels doubles each per-channel variance relative to
a `K`-channel conventional MPF (`Var[X_i] = Var[Y_i] = 2 Var[W_i]`), yielding the exact same
total estimator variance `∑ c_i^2 Var[W_i]`. -/
theorem dcmpf_variance_eq_mpf_of_equal_shots {K : ℕ} (c : Fin K → ℝ)
    (X Y W : Fin K → Ω → ℝ)
    (hX : ∀ i, MemLp (X i) 2 μ) (hY : ∀ i, MemLp (Y i) 2 μ) (hW : ∀ i, MemLp (W i) 2 μ)
    (hindepXY : iIndepFun (fun p : Fin K × Bool ↦ if p.2 then Y p.1 else X p.1) μ)
    (hindepW : iIndepFun W μ)
    (hvarX : ∀ i, Var[X i; μ] = 2 * Var[W i; μ])
    (hvarY : ∀ i, Var[Y i; μ] = 2 * Var[W i; μ]) :
    Var[fun ω ↦ (1 / 2 : ℝ) * ∑ i : Fin K, c i * (X i ω + Y i ω); μ] =
      Var[fun ω ↦ ∑ i : Fin K, c i * W i ω; μ] := by
  rw [dcmpf_variance_eq c X Y hX hY hindepXY]
  have hW_scaled : ∀ i : Fin K, MemLp (fun ω ↦ c i * W i ω) 2 μ := fun i ↦
    (hW i).const_mul (c i)
  rw [ProbabilityTheory.variance_fun_sum hW_scaled]
  have hmpf_var :
      ∑ i : Fin K, ∑ j : Fin K, cov[fun ω ↦ c i * W i ω, fun ω ↦ c j * W j ω; μ] =
        ∑ i : Fin K, (c i) ^ 2 * Var[W i; μ] := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · rw [ProbabilityTheory.covariance_self (hW_scaled i).aestronglyMeasurable.aemeasurable,
        ProbabilityTheory.variance_const_mul]
    · intro j _ hji
      have hm1 : Measurable (fun x : ℝ ↦ c i * x) := measurable_const.mul measurable_id
      have hm2 : Measurable (fun x : ℝ ↦ c j * x) := measurable_const.mul measurable_id
      have hind : IndepFun (fun ω ↦ c i * W i ω) (fun ω ↦ c j * W j ω) μ :=
        (hindepW.indepFun hji.symm).comp hm1 hm2
      exact hind.covariance_eq_zero (hW_scaled i) (hW_scaled j)
    · intro hnot
      exact absurd (Finset.mem_univ i) hnot
  rw [hmpf_var, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hvarX i, hvarY i]
  ring

/-- **Shot-cost ratio scaling (Section 3, lines 157–160)**: when `ε_DCMPF = C_1 t^(α + 2K)`
and `ε_MPF = C_2 t^(α + K)` with nonzero prefactors and `t ≠ 0`, the ratio
`(v_DCMPF / ε_DCMPF^2) / (v_MPF / ε_MPF^2)` scales exactly as `t^(-2K)`. -/
theorem dcmpf_shot_cost_ratio {α K : ℕ} {vDC vMPF C₁ C₂ t : ℝ}
    (hvMPF : vMPF ≠ 0) (hC₁ : C₁ ≠ 0) (hC₂ : C₂ ≠ 0) (ht : t ≠ 0) :
    (vDC / (C₁ * t ^ (α + 2 * K)) ^ 2) / (vMPF / (C₂ * t ^ (α + K)) ^ 2) =
      (vDC / vMPF) * (C₂ / C₁) ^ 2 * (t ^ (2 * K))⁻¹ := by
  have ht1 : t ^ (α + 2 * K) ≠ 0 := pow_ne_zero _ ht
  have ht2 : t ^ (α + K) ≠ 0 := pow_ne_zero _ ht
  have ht3 : t ^ (2 * K) ≠ 0 := pow_ne_zero _ ht
  have hpow : (t ^ (α + 2 * K)) ^ 2 = (t ^ (α + K)) ^ 2 * t ^ (2 * K) := by
    rw [← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    ring
  rw [mul_pow, mul_pow, hpow]
  field_simp [hvMPF, hC₁, hC₂, ht2, ht3]

end VarianceAndShotCost

end Papers.arxiv_2602_01713

end
