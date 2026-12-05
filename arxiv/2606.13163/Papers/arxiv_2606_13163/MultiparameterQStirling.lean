module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Violetta E. Piperigou and Malvina G. Vamvakari,
"A Class of Multiparameter Signless Stirling Numbers of the First Kind and their q-Analogues",
arXiv:2606.13163 (EPTCS 445, 2026, pp. 158-163, doi:10.4204/EPTCS.445.19),
https://arxiv.org/abs/2606.13163.
Original paper copyright (c) 2026 V. E. Piperigou & M.G. Vamvakari, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements, definitions, and proofs translated and formalized in
Lean 4; no endorsement by or affiliation with the original authors is implied.
See Papers/arxiv-2606.13163/README.md.
-/

public import Papers.arxiv_2606_13163.ChainTrials
public import Papers.arxiv_2606_13163.QNumbers

/-!
# Multiparameter Signless $q$-Stirling Numbers of the First Kind and $q$-Stirling Distributions

This module formalizes the multiparameter signless and signed noncentral $q$-Stirling numbers of
the first kind and their two probabilistic derivations via sequential independent Bernoulli trials
with chain-composite failures from Piperigou and Vamvakari (`arXiv:2606.13163`).

In the first $q$-probability model ($0 < q < 1$, $r_j \ge 0$), trial `i` ($0$-indexed) at stage
`j` succeeds with probability $1 / [r_j + i + 1]_q$, and the joint probability mass function of
the stage success-count vector $(X_0, \ldots, X_{k - 1})$ is proportional to the multiparameter
signless noncentral $q$-Stirling number $|s_q(n, x_1, \ldots, x_k; r_1, \ldots, r_k)|$ divided by
$\prod_{j = 1}^k [r_j + N_j]_{N_j, q}$, where $N_j = n - \sum_{\nu < j} x_\nu$ is the number of
remaining trials entering stage `j`.

In the second $q$-probability model ($0 < q < 1$, $r_j \ge 0$), trial `i` ($0$-indexed) at stage
`j` succeeds with geometric probability $q^{r_j + i}$, and the joint probability mass function
evaluates in terms of the base-inverted numbers $|s_{q^{-1}}(n, x_1, \ldots, x_k; r_1, \ldots,
r_k)|$ and their signed counterparts $s_{q^{-1}}(n, x_1, \ldots, x_k; r_1, \ldots, r_k)$.

## Main declarations

* `QAnalogue.multiparamQStirlingFirst`: multiparameter signless noncentral $q$-Stirling numbers
  of the first kind $|s_q(n, x_1, \ldots, x_k; r_1, \ldots, r_k)|$, together with stage-product
  factorization (`QAnalogue.multiparamQStirlingFirst_eq_prod_noncentralQStirlingFirst`),
  positivity, univariate $k = 1$ specialization (`QAnalogue.multiparamQStirlingFirst_fin_one`),
  and $q \to 1$ convergence (`QAnalogue.tendsto_multiparamQStirlingFirst_one`).
* `QAnalogue.multiparamSignedQStirlingFirst`: signed multiparameter noncentral $q$-Stirling
  numbers of the first kind $s_q(n, x_1, \ldots, x_k; r_1, \ldots, r_k)$ and conversion identities
  `QAnalogue.multiparamQStirlingFirst_eq_signed` and
  `QAnalogue.multiparamQStirlingFirst_inv_eq_signed`.
* `ProbabilityTheory.qChainProbFirst`, `ProbabilityTheory.chainTrialMeasure_qChainProbFirst_pmf`,
  `ProbabilityTheory.chainTrialMeasure_qChainProbFirst_pmf_sum`, and
  `ProbabilityTheory.iIndepFun.measureReal_qChainProbFirst_eq`: the first chain-composite
  $q$-Bernoulli model and its joint probability mass function.
* `ProbabilityTheory.qChainProbSecond`, `ProbabilityTheory.chainTrialMeasure_qChainProbSecond_pmf`,
  `ProbabilityTheory.chainTrialMeasure_qChainProbSecond_pmf_signed`, and
  `ProbabilityTheory.iIndepFun.measureReal_qChainProbSecond_eq`: the second chain-composite
  $q$-Bernoulli model and its joint probability mass function.
* `ProbabilityTheory.multiparamQStirlingFirst_inv_signed_exponent_counterexample` and
  `ProbabilityTheory.multiparamQStirling_intended_domain_witness`: concrete verification of the
  exponent in the base-inverted sign conversion under all standing assumptions, and a multi-stage
  ($k = 2$) non-degenerate witness for both $q$-probability models.

## Source correspondence

Source paper: V. E. Piperigou and M. G. Vamvakari, *A Class of Multiparameter Signless Stirling
Numbers of the First Kind and their $q$-Analogues* (`arXiv:2606.13163`, EPTCS 445, 2026),
Section 2.3 (`GASCOM2026_7_PIPERVAMV.tex`, lines 236–380):

* Equation (1) (lines 250–258) and stage-event independence factorization
  (lines 270–278): `ProbabilityTheory.qChainProbFirst`, `ProbabilityTheory.coe_qChainProbFirst`,
  `ProbabilityTheory.one_sub_coe_qChainProbFirst`,
  `ProbabilityTheory.chainTrialMeasure_qChainProbFirst_iInter_stage_events`.
* Theorem 5 (lines 280–295): `ProbabilityTheory.chainTrialMeasure_qChainProbFirst_pmf_sum`,
  `ProbabilityTheory.chainTrialMeasure_qChainProbFirst_pmf`,
  `ProbabilityTheory.iIndepFun.measureReal_qChainProbFirst_eq`,
  `ProbabilityTheory.sum_multiparamQStirlingFirst_div_qDescFactorial_eq_one`.
* Definition 6 (lines 297–312): `QAnalogue.multiparamQStirlingFirst`,
  `QAnalogue.multiparamQStirlingFirst_eq_pow_totalFailures_mul_sum`,
  `QAnalogue.multiparamQStirlingFirst_eq_prod_noncentralQStirlingFirst`,
  `QAnalogue.multiparamQStirlingFirst_nonneg`, `QAnalogue.multiparamQStirlingFirst_pos`,
  `QAnalogue.multiparamQStirlingFirst_one_left`,
  `QAnalogue.tendsto_multiparamQStirlingFirst_one`.
* Remark 7, Equation (2) (lines 315–327): `QAnalogue.multiparamQStirlingFirst_fin_one_eq_sum`,
  `QAnalogue.multiparamQStirlingFirst_fin_one`.
* Remark 8 (lines 329–345): `QAnalogue.multiparamSignedQStirlingFirst`,
  `QAnalogue.multiparamSignedQStirlingFirst_eq_pow_mul_sum`,
  `QAnalogue.multiparamQStirlingFirst_eq_signed`,
  `QAnalogue.multiparamQStirlingFirst_inv_eq_signed`.
* Theorem 9, Equation (3) (lines 348–379):
  `ProbabilityTheory.qChainProbSecond`, `ProbabilityTheory.coe_qChainProbSecond`,
  `ProbabilityTheory.one_sub_coe_qChainProbSecond`,
  `ProbabilityTheory.chainTrialMeasure_qChainProbSecond_pmf`,
  `ProbabilityTheory.chainTrialMeasure_qChainProbSecond_pmf_signed`,
  `ProbabilityTheory.iIndepFun.measureReal_qChainProbSecond_eq`,
  `ProbabilityTheory.sum_qChainProbSecond_pmf_eq_one`.
-/

@[expose] public section

open scoped BigOperators ProbabilityTheory unitInterval
open _root_.ProbabilityTheory

namespace Papers.arxiv_2606_13163

/-! ### Multiparameter signless and signed noncentral $q$-Stirling numbers of the first kind -/

namespace QAnalogue

/-- Multiparameter signless noncentral $q$-Stirling numbers of the first kind
$|s_q(n, x_1, \ldots, x_k; r_1, \ldots, r_k)|$, defined by
$q^{n k - \sum_{j = 1}^k (k - j + 1) x_j}$ times the multiple sum of
$\prod_{j = 1}^k \prod_{m \in M_j} [r_j + m]_q$ over tuples of failure-index subsets
$M_j \subseteq \{0, \ldots, N_j - 1\}$ of size $n - \sum_{\nu \le j} x_\nu$. -/
noncomputable def multiparamQStirlingFirst {k : ℕ}
    (q : ℝ) (n : ℕ) (x : Fin k → ℕ) (r : Fin k → ℝ) : ℝ :=
  q ^ (n * k - ∑ j : Fin k, (k - j.1) * x j) *
    ∑ M ∈ Fintype.piFinset (fun j : Fin k ↦
        (Finset.range (Combinatorics.remainingTrials n x j)).powersetCard
          (Combinatorics.stageFailures n x j)),
      ∏ j : Fin k, ∏ m ∈ M j, qReal q (r j + (m : ℝ))

/-- Explicit unfolding of `QAnalogue.multiparamQStirlingFirst`. -/
lemma multiparamQStirlingFirst_def {k : ℕ}
    (q : ℝ) (n : ℕ) (x : Fin k → ℕ) (r : Fin k → ℝ) :
    multiparamQStirlingFirst q n x r =
      q ^ (n * k - ∑ j : Fin k, (k - j.1) * x j) *
        ∑ M ∈ Fintype.piFinset (fun j : Fin k ↦
            (Finset.range (Combinatorics.remainingTrials n x j)).powersetCard
              (Combinatorics.stageFailures n x j)),
          ∏ j : Fin k, ∏ m ∈ M j, qReal q (r j + (m : ℝ)) :=
  rfl

/-- For $\sum_j x_j \le n$, the leading $q$-power exponent in
`QAnalogue.multiparamQStirlingFirst` equals `Combinatorics.totalFailures n x`. -/
theorem multiparamQStirlingFirst_eq_pow_totalFailures_mul_sum {k : ℕ}
    (q : ℝ) {n : ℕ} {x : Fin k → ℕ} (hx : ∑ j, x j ≤ n) (r : Fin k → ℝ) :
    multiparamQStirlingFirst q n x r =
      q ^ (Combinatorics.totalFailures n x) *
        ∑ M ∈ Fintype.piFinset (fun j : Fin k ↦
            (Finset.range (Combinatorics.remainingTrials n x j)).powersetCard
              (Combinatorics.stageFailures n x j)),
          ∏ j : Fin k, ∏ m ∈ M j, qReal q (r j + (m : ℝ)) := by
  rw [multiparamQStirlingFirst_def, ← Combinatorics.totalFailures_eq_mul_sub_sum hx]

/-- Factorization of the multiparameter signless noncentral $q$-Stirling number of the first kind
into the product of univariate signless noncentral $q$-Stirling numbers across stages when
$\sum_j x_j \le n$. -/
theorem multiparamQStirlingFirst_eq_prod_noncentralQStirlingFirst {k : ℕ}
    (q : ℝ) {n : ℕ} {x : Fin k → ℕ} (hx : ∑ j, x j ≤ n) (r : Fin k → ℝ) :
    multiparamQStirlingFirst q n x r =
      ∏ j : Fin k,
        noncentralQStirlingFirst q (r j) (Combinatorics.remainingTrials n x j) (x j) := by
  have hsum := (Finset.prod_univ_sum
    (t := fun j : Fin k ↦
      (Finset.range (Combinatorics.remainingTrials n x j)).powersetCard
        (Combinatorics.stageFailures n x j))
    (f := fun (j : Fin k) (S : Finset ℕ) ↦ ∏ m ∈ S, qReal q (r j + (m : ℝ)))).symm
  rw [multiparamQStirlingFirst_eq_pow_totalFailures_mul_sum q hx r,
    Combinatorics.totalFailures_def, ← Finset.prod_pow_eq_pow_sum, hsum,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [noncentralQStirlingFirst_eq_pow_mul_sum_powersetCard q (r j)
      (Combinatorics.le_remainingTrials_of_sum_le hx j),
    Combinatorics.remainingTrials_sub_eq_stageFailures]

private lemma qReal_nonneg_of_pos {q x : ℝ} (hq : 0 < q) (hx : 0 ≤ x) :
    0 ≤ qReal q x := by
  rcases lt_trichotomy q 1 with hq1 | rfl | hq1
  · exact qReal_nonneg hq hq1 hx
  · simpa only [qReal_one_left] using hx
  · have hqi0 : 0 < q⁻¹ := inv_pos.mpr hq
    have hqi1 : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq1
    have hinv := qReal_inv_left hqi0 x
    rw [inv_inv] at hinv
    rw [hinv]
    exact mul_nonneg (Real.rpow_nonneg hqi0.le _) (qReal_nonneg hqi0 hqi1 hx)

private lemma qReal_pos_of_pos {q x : ℝ} (hq : 0 < q) (hx : 0 < x) :
    0 < qReal q x := by
  rcases lt_trichotomy q 1 with hq1 | rfl | hq1
  · exact qReal_pos hq hq1 hx
  · simpa only [qReal_one_left] using hx
  · have hqi0 : 0 < q⁻¹ := inv_pos.mpr hq
    have hqi1 : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq1
    have hinv := qReal_inv_left hqi0 x
    rw [inv_inv] at hinv
    rw [hinv]
    exact mul_pos (Real.rpow_pos_of_pos hqi0 _) (qReal_pos hqi0 hqi1 hx)

private lemma mem_piFinset_Ico_stageFailures {k : ℕ} {n : ℕ} {x : Fin k → ℕ}
    (hx : ∑ j, x j ≤ n) (hpos : ∀ j, 1 ≤ x j) :
    (fun j : Fin k ↦ Finset.Ico 1 (Combinatorics.stageFailures n x j + 1)) ∈
      Fintype.piFinset (fun j : Fin k ↦
        (Finset.range (Combinatorics.remainingTrials n x j)).powersetCard
          (Combinatorics.stageFailures n x j)) := by
  rw [Fintype.mem_piFinset]
  intro j
  rw [Finset.mem_powersetCard]
  refine ⟨fun m hm ↦ ?_, by simp⟩
  have hm' := Finset.mem_Ico.mp hm
  have hle : x j ≤ Combinatorics.remainingTrials n x j :=
    Combinatorics.le_remainingTrials_of_sum_le hx j
  have hsub : Combinatorics.remainingTrials n x j - x j = Combinatorics.stageFailures n x j :=
    Combinatorics.remainingTrials_sub_eq_stageFailures n x j
  have h1 : 1 ≤ x j := hpos j
  exact Finset.mem_range.mpr (by omega)

private lemma multiparamQStirlingFirst_pos_of_pos {k : ℕ} {q : ℝ} (hq : 0 < q)
    {n : ℕ} {x : Fin k → ℕ} (hx : ∑ j, x j ≤ n) (hpos : ∀ j, 1 ≤ x j)
    {r : Fin k → ℝ} (hr : ∀ j, 0 ≤ r j) :
    0 < multiparamQStirlingFirst q n x r := by
  rw [multiparamQStirlingFirst_def]
  refine mul_pos (pow_pos hq _) (Finset.sum_pos'
    (fun M _ ↦ Finset.prod_nonneg fun j _ ↦ Finset.prod_nonneg fun m _ ↦
      qReal_nonneg_of_pos hq (add_nonneg (hr j) (Nat.cast_nonneg m)))
    ⟨_, mem_piFinset_Ico_stageFailures hx hpos,
      Finset.prod_pos fun j _ ↦ Finset.prod_pos fun m hm ↦ ?_⟩)
  have hm_pos : (0 : ℝ) < (m : ℝ) :=
    Nat.cast_pos.mpr (Nat.lt_of_lt_of_le zero_lt_one (Finset.mem_Ico.mp hm).1)
  exact qReal_pos_of_pos hq (add_pos_of_nonneg_of_pos (hr j) hm_pos)

/-- Nonnegativity of `QAnalogue.multiparamQStirlingFirst` for $0 < q < 1$ and $r_j \ge 0$. -/
theorem multiparamQStirlingFirst_nonneg {k : ℕ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (n : ℕ) (x : Fin k → ℕ) {r : Fin k → ℝ} (hr : ∀ j, 0 ≤ r j) :
    0 ≤ multiparamQStirlingFirst q n x r := by
  rw [multiparamQStirlingFirst_def]
  refine mul_nonneg (pow_nonneg hq0.le _) (Finset.sum_nonneg fun M _ ↦ ?_)
  exact Finset.prod_nonneg fun j _ ↦ Finset.prod_nonneg fun m _ ↦
    qReal_nonneg hq0 hq1 (add_nonneg (hr j) (Nat.cast_nonneg m))

/-- Strict positivity of `QAnalogue.multiparamQStirlingFirst` for $0 < q < 1$, $\sum_j x_j \le n$,
$x_j \ge 1$, and $r_j \ge 0$. -/
theorem multiparamQStirlingFirst_pos {k : ℕ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {n : ℕ} {x : Fin k → ℕ} (hx : ∑ j, x j ≤ n) (hpos : ∀ j, 1 ≤ x j)
    {r : Fin k → ℝ} (hr : ∀ j, 0 ≤ r j) :
    0 < multiparamQStirlingFirst q n x r := by
  rw [multiparamQStirlingFirst_def]
  refine mul_pos (pow_pos hq0 _) (Finset.sum_pos'
    (fun M _ ↦ Finset.prod_nonneg fun j _ ↦ Finset.prod_nonneg fun m _ ↦
      qReal_nonneg hq0 hq1 (add_nonneg (hr j) (Nat.cast_nonneg m)))
    ⟨_, mem_piFinset_Ico_stageFailures hx hpos,
      Finset.prod_pos fun j _ ↦ Finset.prod_pos fun m hm ↦ ?_⟩)
  have hm_pos : (0 : ℝ) < (m : ℝ) :=
    Nat.cast_pos.mpr (Nat.lt_of_lt_of_le zero_lt_one (Finset.mem_Ico.mp hm).1)
  exact qReal_pos hq0 hq1 (add_pos_of_nonneg_of_pos (hr j) hm_pos)

/-- Specialization of `QAnalogue.multiparamQStirlingFirst` at $q = 1$ to the product of classical
univariate signless noncentral Stirling numbers of the first kind across stages. -/
@[simp, grind =]
theorem multiparamQStirlingFirst_one_left {k : ℕ} {n : ℕ} {x : Fin k → ℕ}
    (hx : ∑ j, x j ≤ n) (r : Fin k → ℝ) :
    multiparamQStirlingFirst 1 n x r =
      ∏ j : Fin k,
        Combinatorics.noncentralStirlingFirst
          (r j) (Combinatorics.remainingTrials n x j) (x j) := by
  rw [multiparamQStirlingFirst_eq_prod_noncentralQStirlingFirst 1 hx r]
  simp only [noncentralQStirlingFirst_one_left]

/-- As $q \to 1$, `QAnalogue.multiparamQStirlingFirst` converges to the product of classical
univariate signless noncentral Stirling numbers of the first kind across stages. -/
theorem tendsto_multiparamQStirlingFirst_one {k : ℕ} {n : ℕ} {x : Fin k → ℕ}
    (hx : ∑ j, x j ≤ n) (r : Fin k → ℝ) :
    Filter.Tendsto (fun q : ℝ ↦ multiparamQStirlingFirst q n x r) (nhds 1)
      (nhds (∏ j : Fin k,
        Combinatorics.noncentralStirlingFirst (r j)
          (Combinatorics.remainingTrials n x j) (x j))) := by
  have heq : (fun q : ℝ ↦ multiparamQStirlingFirst q n x r) =
      fun q : ℝ ↦ ∏ j : Fin k,
        noncentralQStirlingFirst q (r j) (Combinatorics.remainingTrials n x j) (x j) := by
    funext q
    exact multiparamQStirlingFirst_eq_prod_noncentralQStirlingFirst q hx r
  rw [heq]
  exact tendsto_finsetProd Finset.univ fun j _ ↦
    tendsto_noncentralQStirlingFirst_one (r j) (Combinatorics.remainingTrials n x j) (x j)

/-- Single-stage ($k = 1$) combination-sum formula for `QAnalogue.multiparamQStirlingFirst`:
$|s_q(n, x_0; r_0)| = q^{n - x_0} \sum_{M \in \binom{\{0, \ldots, n - 1\}}{n - x_0}}
\prod_{m \in M} [r_0 + m]_q$. -/
theorem multiparamQStirlingFirst_fin_one_eq_sum (q : ℝ) (n : ℕ)
    (x : Fin 1 → ℕ) (r : Fin 1 → ℝ) :
    multiparamQStirlingFirst q n x r =
      q ^ (n - x 0) *
        ∑ M ∈ (Finset.range n).powersetCard (n - x 0),
          ∏ m ∈ M, qReal q (r 0 + (m : ℝ)) := by
  rw [multiparamQStirlingFirst_def]
  have hexp : n * 1 - ∑ j : Fin 1, (1 - j.1) * x j = n - x 0 := by
    rw [Fin.sum_univ_one]
    simp
  rw [hexp]
  congr 1
  refine Finset.sum_bij (fun M _ ↦ M 0)
    (fun M hM ↦ ?_)
    (fun M₁ _ M₂ _ h ↦ ?_)
    (fun S hS ↦ ⟨fun _ ↦ S, ?_, rfl⟩)
    (fun M _ ↦ ?_)
  · have hM0 := (Fintype.mem_piFinset.mp hM) 0
    simpa only [Combinatorics.remainingTrials_fin_one, Combinatorics.stageFailures_fin_one]
      using hM0
  · funext j
    rw [Fin.eq_zero j]
    exact h
  · rw [Fintype.mem_piFinset]
    intro j
    simpa only [Combinatorics.remainingTrials_fin_one, Combinatorics.stageFailures_fin_one]
      using hS
  · exact Fin.prod_univ_one _

/-- For $k = 1$ and $x_0 \le n$, `QAnalogue.multiparamQStirlingFirst` coincides with the classical
univariate signless noncentral $q$-Stirling number `QAnalogue.noncentralQStirlingFirst`. -/
theorem multiparamQStirlingFirst_fin_one (q : ℝ) {n : ℕ}
    (x : Fin 1 → ℕ) (r : Fin 1 → ℝ) (hx : x 0 ≤ n) :
    multiparamQStirlingFirst q n x r = noncentralQStirlingFirst q (r 0) n (x 0) := by
  rw [multiparamQStirlingFirst_fin_one_eq_sum,
    noncentralQStirlingFirst_eq_pow_mul_sum_powersetCard q (r 0) hx]

/-- Signed multiparameter noncentral $q$-Stirling numbers of the first kind
$s_q(n, x_1, \ldots, x_k; r_1, \ldots, r_k)$, defined by summing
$\prod_{j = 1}^k [-1]_q^{n - \sum_{\nu \le j} x_\nu} \prod_{m \in M_j} [r_j + m]_q$ over tuples of
failure-index subsets $M_j \subseteq \{0, \ldots, N_j - 1\}$ of size
$n - \sum_{\nu \le j} x_\nu$. -/
noncomputable def multiparamSignedQStirlingFirst {k : ℕ}
    (q : ℝ) (n : ℕ) (x : Fin k → ℕ) (r : Fin k → ℝ) : ℝ :=
  ∑ M ∈ Fintype.piFinset (fun j : Fin k ↦
      (Finset.range (Combinatorics.remainingTrials n x j)).powersetCard
        (Combinatorics.stageFailures n x j)),
    ∏ j : Fin k,
      (qReal q (-1)) ^ (Combinatorics.stageFailures n x j) *
        ∏ m ∈ M j, qReal q (r j + (m : ℝ))

/-- Explicit unfolding of `QAnalogue.multiparamSignedQStirlingFirst`. -/
lemma multiparamSignedQStirlingFirst_def {k : ℕ}
    (q : ℝ) (n : ℕ) (x : Fin k → ℕ) (r : Fin k → ℝ) :
    multiparamSignedQStirlingFirst q n x r =
      ∑ M ∈ Fintype.piFinset (fun j : Fin k ↦
          (Finset.range (Combinatorics.remainingTrials n x j)).powersetCard
            (Combinatorics.stageFailures n x j)),
        ∏ j : Fin k,
          (qReal q (-1)) ^ (Combinatorics.stageFailures n x j) *
            ∏ m ∈ M j, qReal q (r j + (m : ℝ)) :=
  rfl

/-- Factorization pulling $[-1]_q^{\sum_j (n - \sum_{\nu \le j} x_\nu)}$ out of the multiple sum
defining `QAnalogue.multiparamSignedQStirlingFirst`. -/
theorem multiparamSignedQStirlingFirst_eq_pow_mul_sum {k : ℕ}
    (q : ℝ) (n : ℕ) (x : Fin k → ℕ) (r : Fin k → ℝ) :
    multiparamSignedQStirlingFirst q n x r =
      (qReal q (-1)) ^ (Combinatorics.totalFailures n x) *
        ∑ M ∈ Fintype.piFinset (fun j : Fin k ↦
            (Finset.range (Combinatorics.remainingTrials n x j)).powersetCard
              (Combinatorics.stageFailures n x j)),
          ∏ j : Fin k, ∏ m ∈ M j, qReal q (r j + (m : ℝ)) := by
  rw [multiparamSignedQStirlingFirst_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Combinatorics.totalFailures_def]

/-- Sign-conversion identity between signless and signed multiparameter noncentral $q$-Stirling
numbers of the first kind for $q > 0$ and $\sum_j x_j \le n$:
$|s_q| = (-1)^F q^{2 F} s_q$, where $F$ is the total failure count across stages. -/
theorem multiparamQStirlingFirst_eq_signed {k : ℕ} {q : ℝ} (hq : 0 < q)
    {n : ℕ} {x : Fin k → ℕ} (hx : ∑ j, x j ≤ n) (r : Fin k → ℝ) :
    multiparamQStirlingFirst q n x r =
      (-1 : ℝ) ^ (Combinatorics.totalFailures n x) *
        q ^ (2 * Combinatorics.totalFailures n x) *
        multiparamSignedQStirlingFirst q n x r := by
  rw [multiparamQStirlingFirst_eq_pow_totalFailures_mul_sum q hx r,
    multiparamSignedQStirlingFirst_eq_pow_mul_sum, qReal_neg_one hq]
  set F := Combinatorics.totalFailures n x
  have hcoeff :
      (-1 : ℝ) ^ F * q ^ (2 * F) * (-q⁻¹) ^ F = q ^ F := by
    have hneg : (-q⁻¹) ^ F = (-1 : ℝ) ^ F * (q⁻¹) ^ F := by
      rw [← mul_pow]
      ring_nf
    have hsign : (-1 : ℝ) ^ F * (-1 : ℝ) ^ F = 1 := by
      rw [← mul_pow]
      norm_num
    have hqne : q ^ F ≠ 0 := pow_ne_zero F hq.ne'
    calc
      (-1 : ℝ) ^ F * q ^ (2 * F) * (-q⁻¹) ^ F
        = ((-1 : ℝ) ^ F * (-1 : ℝ) ^ F) * ((q ^ F * q ^ F) * (q ^ F)⁻¹) := by
            rw [hneg, two_mul, pow_add, inv_pow]
            ring
      _ = q ^ F := by
            rw [hsign, one_mul, mul_inv_cancel_right₀ hqne]
  rw [← mul_assoc, hcoeff]

/-- Base-inverted sign-conversion identity for $q > 0$ and $\sum_j x_j \le n$:
$|s_{q^{-1}}| = (-1)^F q^{-2 F} s_{q^{-1}}$, where $F$ is the total failure count across stages. -/
theorem multiparamQStirlingFirst_inv_eq_signed {k : ℕ} {q : ℝ} (hq : 0 < q)
    {n : ℕ} {x : Fin k → ℕ} (hx : ∑ j, x j ≤ n) (r : Fin k → ℝ) :
    multiparamQStirlingFirst q⁻¹ n x r =
      (-1 : ℝ) ^ (Combinatorics.totalFailures n x) *
        q ^ (-(2 * (Combinatorics.totalFailures n x : ℤ))) *
        multiparamSignedQStirlingFirst q⁻¹ n x r := by
  rw [multiparamQStirlingFirst_eq_signed (inv_pos.mpr hq) hx r]
  congr 2
  set F := Combinatorics.totalFailures n x
  rw [inv_pow, ← zpow_natCast, ← zpow_neg]
  push_cast
  rfl

end QAnalogue

/-! ### Chain-composite $q$-probability models and multivariate $q$-Stirling distributions -/

namespace ProbabilityTheory

open MeasureTheory

noncomputable section

/-- Success probability array for the first chain-composite $q$-Bernoulli model ($0 < q < 1$,
$r_j \ge 0$), assigning probability $1 / [r_j + i + 1]_q$ to $0$-indexed trial `i` at stage `j`. -/
def qChainProbFirst {k : ℕ} (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (r : Fin k → ℝ) (hr : ∀ j, 0 ≤ r j) : Fin k → ℕ → unitInterval :=
  fun j i ↦
    ⟨1 / QAnalogue.qReal q (r j + (i : ℝ) + 1), by
      have h1 : 1 ≤ QAnalogue.qReal q (r j + (i : ℝ) + 1) :=
        QAnalogue.one_le_qReal hq0 hq1 (by linarith [hr j, Nat.cast_nonneg (α := ℝ) i])
      exact ⟨div_nonneg zero_le_one (zero_le_one.trans h1), div_le_self zero_le_one h1⟩⟩

/-- Explicit unfolding of `ProbabilityTheory.qChainProbFirst`. -/
lemma qChainProbFirst_def {k : ℕ} (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (r : Fin k → ℝ) (hr : ∀ j, 0 ≤ r j) (j : Fin k) (i : ℕ) :
    (qChainProbFirst q hq0 hq1 r hr j i : ℝ) = 1 / QAnalogue.qReal q (r j + (i : ℝ) + 1) :=
  rfl

/-- Real coercion of `ProbabilityTheory.qChainProbFirst` at stage `j` and $0$-indexed trial `i`:
$p_{j, i} = 1 / [r_j + i + 1]_q$. -/
@[simp, grind =]
theorem coe_qChainProbFirst {k : ℕ} (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (r : Fin k → ℝ) (hr : ∀ j, 0 ≤ r j) (j : Fin k) (i : ℕ) :
    (qChainProbFirst q hq0 hq1 r hr j i : ℝ) = 1 / QAnalogue.qReal q (r j + (i : ℝ) + 1) :=
  rfl

/-- Complementary failure probability at stage `j` and $0$-indexed trial `i` in the first
$q$-Bernoulli model: $1 - p_{j, i} = q [r_j + i]_q / [r_j + i + 1]_q$. -/
theorem one_sub_coe_qChainProbFirst {k : ℕ} (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (r : Fin k → ℝ) (hr : ∀ j, 0 ≤ r j) (j : Fin k) (i : ℕ) :
    1 - (qChainProbFirst q hq0 hq1 r hr j i : ℝ) =
      q * QAnalogue.qReal q (r j + (i : ℝ)) / QAnalogue.qReal q (r j + (i : ℝ) + 1) := by
  rw [coe_qChainProbFirst]
  exact QAnalogue.one_sub_one_div_qReal_add_one hq0 hq1 (add_nonneg (hr j) (Nat.cast_nonneg i))

/-- Product factorization of the probability of any joint specification of stage success sets `S j`
within the active trial windows `0, ..., remainingTrials n x j - 1` under the first $q$-Bernoulli
model. -/
theorem chainTrialMeasure_qChainProbFirst_iInter_stage_events {k n : ℕ}
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {r : Fin k → ℝ} (hr : ∀ j, 0 ≤ r j)
    (x : Fin k → ℕ)
    (S : ∀ j : Fin k, Finset (Fin (Combinatorics.remainingTrials n x j))) :
    (chainTrialMeasure (n := n) (qChainProbFirst q hq0 hq1 r hr)).real
      (⋂ j : Fin k,
        (⋂ i ∈ S j,
          chainTrialEvent j ⟨i.1, lt_of_lt_of_le i.2 (Combinatorics.remainingTrials_le n x j)⟩) ∩
        (⋂ i ∈ (S j)ᶜ,
          (chainTrialEvent j
            ⟨i.1, lt_of_lt_of_le i.2 (Combinatorics.remainingTrials_le n x j)⟩)ᶜ)) =
      ∏ j : Fin k,
        (∏ i ∈ S j, (1 / QAnalogue.qReal q (r j + (i.1 : ℝ) + 1))) *
          (∏ i ∈ (S j)ᶜ,
            (q * QAnalogue.qReal q (r j + (i.1 : ℝ)) /
              QAnalogue.qReal q (r j + (i.1 : ℝ) + 1))) := by
  rw [chainTrialMeasure_real_iInter_stage_events]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  congr 1
  exact Finset.prod_congr rfl fun i _ ↦ one_sub_coe_qChainProbFirst q hq0 hq1 r hr j i.1

/-- Joint probability mass function of `chainSuccessCount n` under the first chain-composite
$q$-Bernoulli model, expressed in terms of `QAnalogue.multiparamQStirlingFirst` and stage
$q$-falling factorials for $\sum_j x_j \le n$. -/
theorem chainTrialMeasure_qChainProbFirst_pmf {k n : ℕ}
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {r : Fin k → ℝ} (hr : ∀ j, 0 ≤ r j)
    {x : Fin k → ℕ} (hx : ∑ j, x j ≤ n) :
    (chainTrialMeasure (qChainProbFirst q hq0 hq1 r hr)).real
      {ω | chainSuccessCount n ω = x} =
      QAnalogue.multiparamQStirlingFirst q n x r /
        ∏ j : Fin k,
          QAnalogue.qDescFactorial q
            (r j + (Combinatorics.remainingTrials n x j : ℝ))
            (Combinatorics.remainingTrials n x j) := by
  rw [chainTrialMeasure_real_chainSuccessCount_eq_prod_sum_failures _ hx,
    QAnalogue.multiparamQStirlingFirst_eq_prod_noncentralQStirlingFirst q hx r,
    ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  set N := Combinatorics.remainingTrials n x j
  set F := Combinatorics.stageFailures n x j
  have hterm : ∀ T ∈ (Finset.range N).powersetCard F,
      (∏ i ∈ Finset.range N \ T, (qChainProbFirst q hq0 hq1 r hr j i : ℝ)) *
        (∏ i ∈ T, (1 - (qChainProbFirst q hq0 hq1 r hr j i : ℝ))) =
        (q ^ F * ∏ m ∈ T, QAnalogue.qReal q (r j + (m : ℝ))) /
          QAnalogue.qDescFactorial q (r j + (N : ℝ)) N := by
    intro T hT
    have hTsub : T ⊆ Finset.range N := (Finset.mem_powersetCard.mp hT).1
    have hTcard : T.card = F := (Finset.mem_powersetCard.mp hT).2
    have h1 : ∏ i ∈ Finset.range N \ T, (qChainProbFirst q hq0 hq1 r hr j i : ℝ) =
        1 / ∏ i ∈ Finset.range N \ T, QAnalogue.qReal q (r j + (i : ℝ) + 1) := by
      simp only [coe_qChainProbFirst]
      rw [Finset.prod_div_distrib, Finset.prod_const_one]
    have h2 : ∏ i ∈ T, (1 - (qChainProbFirst q hq0 hq1 r hr j i : ℝ)) =
        (q ^ F * ∏ m ∈ T, QAnalogue.qReal q (r j + (m : ℝ))) /
          ∏ i ∈ T, QAnalogue.qReal q (r j + (i : ℝ) + 1) := by
      have heq : ∏ i ∈ T, (1 - (qChainProbFirst q hq0 hq1 r hr j i : ℝ)) =
          ∏ i ∈ T, (q * QAnalogue.qReal q (r j + (i : ℝ)) /
            QAnalogue.qReal q (r j + (i : ℝ) + 1)) :=
        Finset.prod_congr rfl fun i _ ↦ one_sub_coe_qChainProbFirst q hq0 hq1 r hr j i
      rw [heq, Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const, hTcard]
    rw [h1, h2, div_mul_div_comm, one_mul, Finset.prod_sdiff hTsub,
      ← QAnalogue.qDescFactorial_add_nat]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, ← Finset.mul_sum,
    QAnalogue.noncentralQStirlingFirst_eq_pow_mul_sum_powersetCard q (r j)
      (Combinatorics.le_remainingTrials_of_sum_le hx j),
    Combinatorics.remainingTrials_sub_eq_stageFailures]

/-- Joint probability mass function of `chainSuccessCount n` under the first chain-composite
$q$-Bernoulli model, written directly in expanded multiple-sum form for $\sum_j x_j \le n$. -/
theorem chainTrialMeasure_qChainProbFirst_pmf_sum {k n : ℕ}
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {r : Fin k → ℝ} (hr : ∀ j, 0 ≤ r j)
    {x : Fin k → ℕ} (hx : ∑ j, x j ≤ n) :
    (chainTrialMeasure (qChainProbFirst q hq0 hq1 r hr)).real
      {ω | chainSuccessCount n ω = x} =
      (q ^ (n * k - ∑ j : Fin k, (k - j.1) * x j) /
        ∏ j : Fin k,
          QAnalogue.qDescFactorial q
            (r j + (Combinatorics.remainingTrials n x j : ℝ))
            (Combinatorics.remainingTrials n x j)) *
        ∑ M ∈ Fintype.piFinset (fun j : Fin k ↦
            (Finset.range (Combinatorics.remainingTrials n x j)).powersetCard
              (Combinatorics.stageFailures n x j)),
          ∏ j : Fin k, ∏ m ∈ M j, QAnalogue.qReal q (r j + (m : ℝ)) := by
  rw [chainTrialMeasure_qChainProbFirst_pmf hq0 hq1 hr hx, QAnalogue.multiparamQStirlingFirst_def,
    mul_div_right_comm]

/-- On any probability space carrying mutually independent Bernoulli trials `B j i` with success
probabilities $1 / [r_j + i + 1]_q$ ($0 < q < 1$, $r_j \ge 0$), the sequential chain-composite
success-count vector has joint probability mass function given by
`QAnalogue.multiparamQStirlingFirst` divided by the product of stage $q$-falling factorials. -/
theorem iIndepFun.measureReal_qChainProbFirst_eq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {k n : ℕ}
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {r : Fin k → ℝ} (hr : ∀ j, 0 ≤ r j)
    {B : Fin k → Fin n → Ω → Bool}
    (hindep : iIndepFun (fun (ji : Fin k × Fin n) ↦ B ji.1 ji.2) μ)
    (hmeas : ∀ j i, Measurable (B j i))
    (hprob : ∀ j i,
      μ.real {ω | B j i ω = true} = 1 / QAnalogue.qReal q (r j + (i.1 : ℝ) + 1))
    {x : Fin k → ℕ} (hx : ∑ j, x j ≤ n) :
    μ.real {ω | chainSuccessCount n (fun j i ↦ B j i ω) = x} =
      QAnalogue.multiparamQStirlingFirst q n x r /
        ∏ j : Fin k,
          QAnalogue.qDescFactorial q
            (r j + (Combinatorics.remainingTrials n x j : ℝ))
            (Combinatorics.remainingTrials n x j) := by
  rw [iIndepFun.measureReal_chainSuccessCount_eq hindep hmeas (p := qChainProbFirst q hq0 hq1 r hr)
      (fun j i ↦ by rw [coe_qChainProbFirst]; exact hprob j i) x,
    chainTrialMeasure_qChainProbFirst_pmf hq0 hq1 hr hx]

/-- Normalization of the first multivariate $q$-Stirling probability mass function over the count
simplex $\sum_j x_j \le n$. -/
theorem sum_multiparamQStirlingFirst_div_qDescFactorial_eq_one {k n : ℕ}
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {r : Fin k → ℝ} (hr : ∀ j, 0 ≤ r j) :
    ∑ x ∈ Finset.univ.filter (fun x : Fin k → Fin (n + 1) ↦ ∑ j, (x j : ℕ) ≤ n),
      (QAnalogue.multiparamQStirlingFirst q n (fun j ↦ (x j : ℕ)) r /
        ∏ j : Fin k,
          QAnalogue.qDescFactorial q
            (r j + (Combinatorics.remainingTrials n (fun ν ↦ (x ν : ℕ)) j : ℝ))
            (Combinatorics.remainingTrials n (fun ν ↦ (x ν : ℕ)) j)) = 1 := by
  have hcongr :
      ∑ x ∈ Finset.univ.filter (fun x : Fin k → Fin (n + 1) ↦ ∑ j, (x j : ℕ) ≤ n),
        (QAnalogue.multiparamQStirlingFirst q n (fun j ↦ (x j : ℕ)) r /
          ∏ j : Fin k,
            QAnalogue.qDescFactorial q
              (r j + (Combinatorics.remainingTrials n (fun ν ↦ (x ν : ℕ)) j : ℝ))
              (Combinatorics.remainingTrials n (fun ν ↦ (x ν : ℕ)) j)) =
      ∑ x ∈ Finset.univ.filter (fun x : Fin k → Fin (n + 1) ↦ ∑ j, (x j : ℕ) ≤ n),
        (chainTrialMeasure (n := n) (qChainProbFirst q hq0 hq1 r hr)).real
          {ω | chainSuccessCount n ω = fun j ↦ (x j : ℕ)} :=
    Finset.sum_congr rfl fun x hx ↦
      (chainTrialMeasure_qChainProbFirst_pmf hq0 hq1 hr (Finset.mem_filter.mp hx).2).symm
  rw [hcongr, sum_chainTrialMeasure_real_chainSuccessCount]

/-! ### Second $q$-probability model -/

/-- Success probability array for the second chain-composite $q$-Bernoulli model ($0 < q < 1$,
$r_j \ge 0$), assigning geometric probability $q^{r_j + i}$ to $0$-indexed trial `i` at stage
`j`. -/
def qChainProbSecond {k : ℕ} (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (r : Fin k → ℝ) (hr : ∀ j, 0 ≤ r j) : Fin k → ℕ → unitInterval :=
  fun j i ↦
    ⟨q ^ (r j + (i : ℝ)),
      ⟨Real.rpow_nonneg hq0.le _,
        Real.rpow_le_one hq0.le hq1.le (add_nonneg (hr j) (Nat.cast_nonneg i))⟩⟩

/-- Explicit unfolding of `ProbabilityTheory.qChainProbSecond`. -/
lemma qChainProbSecond_def {k : ℕ} (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (r : Fin k → ℝ) (hr : ∀ j, 0 ≤ r j) (j : Fin k) (i : ℕ) :
    (qChainProbSecond q hq0 hq1 r hr j i : ℝ) = q ^ (r j + (i : ℝ)) :=
  rfl

/-- Real coercion of `ProbabilityTheory.qChainProbSecond` at stage `j` and $0$-indexed trial `i`:
$p_{j, i} = q^{r_j + i}$. -/
@[simp, grind =]
theorem coe_qChainProbSecond {k : ℕ} (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (r : Fin k → ℝ) (hr : ∀ j, 0 ≤ r j) (j : Fin k) (i : ℕ) :
    (qChainProbSecond q hq0 hq1 r hr j i : ℝ) = q ^ (r j + (i : ℝ)) :=
  rfl

/-- Complementary failure probability factorization at stage `j` and $0$-indexed trial `i` in the
second $q$-Bernoulli model:
$1 - q^{r_j + i} = q^{r_j + i} (q^{-1} (1 - q) [r_j + i]_{q^{-1}})$. -/
theorem one_sub_coe_qChainProbSecond {k : ℕ} (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (r : Fin k → ℝ) (hr : ∀ j, 0 ≤ r j) (j : Fin k) (i : ℕ) :
    1 - (qChainProbSecond q hq0 hq1 r hr j i : ℝ) =
      q ^ (r j + (i : ℝ)) * (q⁻¹ * (1 - q) * QAnalogue.qReal q⁻¹ (r j + (i : ℝ))) := by
  rw [coe_qChainProbSecond]
  exact QAnalogue.one_sub_rpow_eq_rpow_mul_qReal_inv hq0 hq1 (r j + (i : ℝ))

private lemma prod_range_rpow_add {q : ℝ} (hq : 0 < q) (r : ℝ) (M : ℕ) :
    ∏ m ∈ Finset.range M, q ^ (r + (m : ℝ)) = q ^ ((M.choose 2 : ℝ) + (M : ℝ) * r) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.prod_range_succ, ih, ← Real.rpow_add hq]
    congr 1
    have hchoose : (M + 1).choose 2 = M + M.choose 2 := by
      simpa using Nat.choose_succ_succ M 1
    rw [hchoose]
    push_cast
    ring

private lemma prod_rpow_eq_rpow_sum {ι : Type*} (s : Finset ι) {q : ℝ} (hq : 0 < q)
    (f : ι → ℝ) :
    (∏ i ∈ s, q ^ (f i)) = q ^ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, ← Real.rpow_add hq]

/-- Joint probability mass function of `chainSuccessCount n` under the second chain-composite
$q$-Bernoulli model ($0 < q < 1$, $r_j \ge 0$) in terms of base-inverted multiparameter signless
noncentral $q$-Stirling numbers $|s_{q^{-1}}(n, x; r)|$ for $\sum_j x_j \le n$. -/
theorem chainTrialMeasure_qChainProbSecond_pmf {k n : ℕ}
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {r : Fin k → ℝ} (hr : ∀ j, 0 ≤ r j)
    {x : Fin k → ℕ} (hx : ∑ j, x j ≤ n) :
    (chainTrialMeasure (qChainProbSecond q hq0 hq1 r hr)).real
      {ω | chainSuccessCount n ω = x} =
      q ^ (∑ j : Fin k,
        (((Combinatorics.remainingTrials n x j).choose 2 : ℝ) +
          (Combinatorics.remainingTrials n x j : ℝ) * r j)) *
        (1 - q) ^ (Combinatorics.totalFailures n x) *
        QAnalogue.multiparamQStirlingFirst q⁻¹ n x r := by
  rw [chainTrialMeasure_real_chainSuccessCount_eq_prod_sum_failures _ hx,
    QAnalogue.multiparamQStirlingFirst_eq_prod_noncentralQStirlingFirst q⁻¹ hx r,
    ← prod_rpow_eq_rpow_sum Finset.univ hq0, Combinatorics.totalFailures_def,
    ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  set N := Combinatorics.remainingTrials n x j
  set F := Combinatorics.stageFailures n x j
  have hterm : ∀ T ∈ (Finset.range N).powersetCard F,
      (∏ i ∈ Finset.range N \ T, (qChainProbSecond q hq0 hq1 r hr j i : ℝ)) *
        (∏ i ∈ T, (1 - (qChainProbSecond q hq0 hq1 r hr j i : ℝ))) =
        q ^ ((N.choose 2 : ℝ) + (N : ℝ) * r j) * (1 - q) ^ F *
          ((q⁻¹) ^ F * ∏ m ∈ T, QAnalogue.qReal q⁻¹ (r j + (m : ℝ))) := by
    intro T hT
    have hTsub : T ⊆ Finset.range N := (Finset.mem_powersetCard.mp hT).1
    have hTcard : T.card = F := (Finset.mem_powersetCard.mp hT).2
    have h1 : ∏ i ∈ Finset.range N \ T, (qChainProbSecond q hq0 hq1 r hr j i : ℝ) =
        ∏ i ∈ Finset.range N \ T, q ^ (r j + (i : ℝ)) := by
      simp only [coe_qChainProbSecond]
    have h2 : ∏ i ∈ T, (1 - (qChainProbSecond q hq0 hq1 r hr j i : ℝ)) =
        (∏ i ∈ T, q ^ (r j + (i : ℝ))) *
          ((q⁻¹) ^ F * (1 - q) ^ F * ∏ m ∈ T, QAnalogue.qReal q⁻¹ (r j + (m : ℝ))) := by
      have heq : ∏ i ∈ T, (1 - (qChainProbSecond q hq0 hq1 r hr j i : ℝ)) =
          ∏ i ∈ T, (q ^ (r j + (i : ℝ)) *
            (q⁻¹ * (1 - q) * QAnalogue.qReal q⁻¹ (r j + (i : ℝ)))) :=
        Finset.prod_congr rfl fun i _ ↦ one_sub_coe_qChainProbSecond q hq0 hq1 r hr j i
      rw [heq, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
        Finset.prod_const, Finset.prod_const, hTcard]
    rw [h1, h2, ← mul_assoc, Finset.prod_sdiff hTsub, prod_range_rpow_add hq0 (r j) N]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Finset.mul_sum,
    QAnalogue.noncentralQStirlingFirst_eq_pow_mul_sum_powersetCard q⁻¹ (r j)
      (Combinatorics.le_remainingTrials_of_sum_le hx j),
    Combinatorics.remainingTrials_sub_eq_stageFailures]

/-- Joint probability mass function of `chainSuccessCount n` under the second chain-composite
$q$-Bernoulli model expressed in terms of the signed multiparameter noncentral $q$-Stirling numbers
$s_{q^{-1}}(n, x; r)$ for $\sum_j x_j \le n$. -/
theorem chainTrialMeasure_qChainProbSecond_pmf_signed {k n : ℕ}
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {r : Fin k → ℝ} (hr : ∀ j, 0 ≤ r j)
    {x : Fin k → ℕ} (hx : ∑ j, x j ≤ n) :
    (chainTrialMeasure (qChainProbSecond q hq0 hq1 r hr)).real
      {ω | chainSuccessCount n ω = x} =
      q ^ (∑ j : Fin k,
        (((Combinatorics.remainingTrials n x j).choose 2 : ℝ) +
          (Combinatorics.remainingTrials n x j : ℝ) * r j)) *
        (1 - q) ^ (Combinatorics.totalFailures n x) *
        ((-1 : ℝ) ^ (Combinatorics.totalFailures n x) *
          q ^ (-(2 * (Combinatorics.totalFailures n x : ℤ))) *
          QAnalogue.multiparamSignedQStirlingFirst q⁻¹ n x r) := by
  rw [chainTrialMeasure_qChainProbSecond_pmf hq0 hq1 hr hx,
    QAnalogue.multiparamQStirlingFirst_inv_eq_signed hq0 hx r]

/-- On any probability space carrying mutually independent Bernoulli trials `B j i` with geometric
success probabilities $q^{r_j + i}$ ($0 < q < 1$, $r_j \ge 0$), the sequential chain-composite
success-count vector has joint probability mass function given by the base-inverted multiparameter
signless noncentral $q$-Stirling formula. -/
theorem iIndepFun.measureReal_qChainProbSecond_eq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {k n : ℕ}
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {r : Fin k → ℝ} (hr : ∀ j, 0 ≤ r j)
    {B : Fin k → Fin n → Ω → Bool}
    (hindep : iIndepFun (fun (ji : Fin k × Fin n) ↦ B ji.1 ji.2) μ)
    (hmeas : ∀ j i, Measurable (B j i))
    (hprob : ∀ j i, μ.real {ω | B j i ω = true} = q ^ (r j + (i.1 : ℝ)))
    {x : Fin k → ℕ} (hx : ∑ j, x j ≤ n) :
    μ.real {ω | chainSuccessCount n (fun j i ↦ B j i ω) = x} =
      q ^ (∑ j : Fin k,
        (((Combinatorics.remainingTrials n x j).choose 2 : ℝ) +
          (Combinatorics.remainingTrials n x j : ℝ) * r j)) *
        (1 - q) ^ (Combinatorics.totalFailures n x) *
        QAnalogue.multiparamQStirlingFirst q⁻¹ n x r := by
  rw [iIndepFun.measureReal_chainSuccessCount_eq hindep hmeas (p := qChainProbSecond q hq0 hq1 r hr)
      (fun j i ↦ by rw [coe_qChainProbSecond]; exact hprob j i) x,
    chainTrialMeasure_qChainProbSecond_pmf hq0 hq1 hr hx]

/-- Normalization of the second multivariate $q$-Stirling probability mass function over the count
simplex $\sum_j x_j \le n$. -/
theorem sum_qChainProbSecond_pmf_eq_one {k n : ℕ}
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {r : Fin k → ℝ} (hr : ∀ j, 0 ≤ r j) :
    ∑ x ∈ Finset.univ.filter (fun x : Fin k → Fin (n + 1) ↦ ∑ j, (x j : ℕ) ≤ n),
      (q ^ (∑ j : Fin k,
        (((Combinatorics.remainingTrials n (fun ν ↦ (x ν : ℕ)) j).choose 2 : ℝ) +
          (Combinatorics.remainingTrials n (fun ν ↦ (x ν : ℕ)) j : ℝ) * r j)) *
        (1 - q) ^ (Combinatorics.totalFailures n (fun ν ↦ (x ν : ℕ))) *
        QAnalogue.multiparamQStirlingFirst q⁻¹ n (fun ν ↦ (x ν : ℕ)) r) = 1 := by
  have hcongr :
      ∑ x ∈ Finset.univ.filter (fun x : Fin k → Fin (n + 1) ↦ ∑ j, (x j : ℕ) ≤ n),
        (q ^ (∑ j : Fin k,
          (((Combinatorics.remainingTrials n (fun ν ↦ (x ν : ℕ)) j).choose 2 : ℝ) +
            (Combinatorics.remainingTrials n (fun ν ↦ (x ν : ℕ)) j : ℝ) * r j)) *
          (1 - q) ^ (Combinatorics.totalFailures n (fun ν ↦ (x ν : ℕ))) *
          QAnalogue.multiparamQStirlingFirst q⁻¹ n (fun ν ↦ (x ν : ℕ)) r) =
      ∑ x ∈ Finset.univ.filter (fun x : Fin k → Fin (n + 1) ↦ ∑ j, (x j : ℕ) ≤ n),
        (chainTrialMeasure (n := n) (qChainProbSecond q hq0 hq1 r hr)).real
          {ω | chainSuccessCount n ω = fun j ↦ (x j : ℕ)} :=
    Finset.sum_congr rfl fun x hx ↦
      (chainTrialMeasure_qChainProbSecond_pmf hq0 hq1 hr (Finset.mem_filter.mp hx).2).symm
  rw [hcongr, sum_chainTrialMeasure_real_chainSuccessCount]

/-! ### Concrete verification and intended-domain witnesses -/

/-- Concrete evaluation at $k = 1, n = 2, x = (1), r = (1), q = 1 / 3$ satisfying all domain
constraints ($1 \le k$, $1 \le x_j \le n$, $\sum_j x_j \le n$, $r_j \ge 0$, $0 < q < 1$):
$|s_{q^{-1}}(2, 1; 1)| = 15$ and $s_{q^{-1}}(2, 1; 1) = -5 / 3$, whereas the un-doubled expression
$(-1)^F q^{-F} s_{q^{-1}}(2, 1; 1)$ evaluates to $5 \ne 15$ and yields $10 / 81$ instead of the
true probability $10 / 27$ under the second $q$-Bernoulli model. -/
theorem multiparamQStirlingFirst_inv_signed_exponent_counterexample :
    let q : ℝ := 1 / 3
    let x : Fin 1 → ℕ := ![1]
    let r : Fin 1 → ℝ := ![1]
    let hq0 : 0 < q := by norm_num
    let hq1 : q < 1 := by norm_num
    let hr : ∀ j : Fin 1, 0 ≤ r j := fun j ↦ by fin_cases j; norm_num [r]
    (∀ j : Fin 1, 1 ≤ x j ∧ x j ≤ 2) ∧
    (∑ j : Fin 1, x j ≤ 2) ∧
    QAnalogue.multiparamQStirlingFirst q⁻¹ 2 x r = 15 ∧
    QAnalogue.multiparamSignedQStirlingFirst q⁻¹ 2 x r = -5 / 3 ∧
    (-1 : ℝ) ^ (Combinatorics.totalFailures 2 x) *
        q ^ (-(Combinatorics.totalFailures 2 x : ℤ)) *
        QAnalogue.multiparamSignedQStirlingFirst q⁻¹ 2 x r = 5 ∧
    QAnalogue.multiparamQStirlingFirst q⁻¹ 2 x r ≠
      (-1 : ℝ) ^ (Combinatorics.totalFailures 2 x) *
        q ^ (-(Combinatorics.totalFailures 2 x : ℤ)) *
        QAnalogue.multiparamSignedQStirlingFirst q⁻¹ 2 x r ∧
    (chainTrialMeasure (qChainProbSecond q hq0 hq1 r hr)).real
        {ω | chainSuccessCount 2 ω = x} = 10 / 27 ∧
    q ^ (∑ j : Fin 1,
        (((Combinatorics.remainingTrials 2 x j).choose 2 : ℝ) +
          (Combinatorics.remainingTrials 2 x j : ℝ) * r j)) *
      (1 - q) ^ (Combinatorics.totalFailures 2 x) *
      ((-1 : ℝ) ^ (Combinatorics.totalFailures 2 x) *
        q ^ (-(Combinatorics.totalFailures 2 x : ℤ)) *
        QAnalogue.multiparamSignedQStirlingFirst q⁻¹ 2 x r) = 10 / 81 ∧
    (chainTrialMeasure (qChainProbSecond q hq0 hq1 r hr)).real
        {ω | chainSuccessCount 2 ω = x} ≠
      q ^ (∑ j : Fin 1,
          (((Combinatorics.remainingTrials 2 x j).choose 2 : ℝ) +
            (Combinatorics.remainingTrials 2 x j : ℝ) * r j)) *
        (1 - q) ^ (Combinatorics.totalFailures 2 x) *
        ((-1 : ℝ) ^ (Combinatorics.totalFailures 2 x) *
          q ^ (-(Combinatorics.totalFailures 2 x : ℤ)) *
          QAnalogue.multiparamSignedQStirlingFirst q⁻¹ 2 x r) := by
  dsimp only
  have hx_sum : ∑ j : Fin 1, (![1] : Fin 1 → ℕ) j ≤ 2 := by simp
  have hF : Combinatorics.totalFailures 2 (![1] : Fin 1 → ℕ) = 1 := by
    rw [Combinatorics.totalFailures_fin_one]
    simp
  have hqReal2 : QAnalogue.qReal 3 2 = 4 := by
    rw [QAnalogue.qReal_of_ne_one (by norm_num)]
    norm_num
  have hstirling :
      QAnalogue.multiparamQStirlingFirst (1 / 3 : ℝ)⁻¹ 2 (![1] : Fin 1 → ℕ)
        (![1] : Fin 1 → ℝ) = 15 := by
    rw [QAnalogue.multiparamQStirlingFirst_fin_one _ _ _ (by simp)]
    simp only [Matrix.cons_val_zero]
    rw [QAnalogue.noncentralQStirlingFirst_succ_succ (1 / 3 : ℝ)⁻¹ 1 1 0,
      QAnalogue.noncentralQStirlingFirst_self, QAnalogue.noncentralQStirlingFirst_succ_zero,
      QAnalogue.noncentralQStirlingFirst_zero_zero]
    norm_num [QAnalogue.qReal_one_right, hqReal2]
  have hsigned :
      QAnalogue.multiparamSignedQStirlingFirst (1 / 3 : ℝ)⁻¹ 2 (![1] : Fin 1 → ℕ)
        (![1] : Fin 1 → ℝ) = -5 / 3 := by
    have hrel := QAnalogue.multiparamQStirlingFirst_inv_eq_signed
      (q := (1 / 3 : ℝ)) (by norm_num) hx_sum (![1] : Fin 1 → ℝ)
    rw [hstirling, hF] at hrel
    norm_num at hrel
    linarith
  have hundoubled :
      (-1 : ℝ) ^ (Combinatorics.totalFailures 2 (![1] : Fin 1 → ℕ)) *
        (1 / 3 : ℝ) ^ (-(Combinatorics.totalFailures 2 (![1] : Fin 1 → ℕ) : ℤ)) *
        QAnalogue.multiparamSignedQStirlingFirst (1 / 3 : ℝ)⁻¹ 2 (![1] : Fin 1 → ℕ)
          (![1] : Fin 1 → ℝ) = 5 := by
    rw [hF, hsigned]
    norm_num
  have hexp_sum :
      ∑ j : Fin 1,
        (((Combinatorics.remainingTrials 2 (![1] : Fin 1 → ℕ) j).choose 2 : ℝ) +
          (Combinatorics.remainingTrials 2 (![1] : Fin 1 → ℕ) j : ℝ) *
            (![1] : Fin 1 → ℝ) j) = 3 := by
    rw [Fin.sum_univ_one, Combinatorics.remainingTrials_fin_one]
    norm_num
  have hpmf :
      (chainTrialMeasure (qChainProbSecond (1 / 3 : ℝ) (by norm_num) (by norm_num)
        (![1] : Fin 1 → ℝ) (fun j ↦ by fin_cases j; norm_num))).real
        {ω | chainSuccessCount 2 ω = (![1] : Fin 1 → ℕ)} = 10 / 27 := by
    rw [chainTrialMeasure_qChainProbSecond_pmf _ _ _ hx_sum, hexp_sum, hF, hstirling]
    norm_num
  have hwrong_pmf :
      (1 / 3 : ℝ) ^ (∑ j : Fin 1,
        (((Combinatorics.remainingTrials 2 (![1] : Fin 1 → ℕ) j).choose 2 : ℝ) +
          (Combinatorics.remainingTrials 2 (![1] : Fin 1 → ℕ) j : ℝ) *
            (![1] : Fin 1 → ℝ) j)) *
        (1 - (1 / 3 : ℝ)) ^ (Combinatorics.totalFailures 2 (![1] : Fin 1 → ℕ)) *
        ((-1 : ℝ) ^ (Combinatorics.totalFailures 2 (![1] : Fin 1 → ℕ)) *
          (1 / 3 : ℝ) ^ (-(Combinatorics.totalFailures 2 (![1] : Fin 1 → ℕ) : ℤ)) *
          QAnalogue.multiparamSignedQStirlingFirst (1 / 3 : ℝ)⁻¹ 2 (![1] : Fin 1 → ℕ)
            (![1] : Fin 1 → ℝ)) = 10 / 81 := by
    rw [hundoubled, hexp_sum, hF]
    norm_num
  refine ⟨?_, hx_sum, hstirling, hsigned, hundoubled, ?_, hpmf, hwrong_pmf, ?_⟩
  · intro j
    fin_cases j; simp
  · rw [hstirling, hundoubled]
    norm_num
  · rw [hpmf, hwrong_pmf]
    norm_num

/-- Non-degenerate multi-stage ($k = 2$) witness ($n = 3$, $x = (1, 1)$, $r = (1, 2)$, $q = 1 / 2$)
simultaneously instantiating all domain hypotheses and positivity properties of both
chain-composite $q$-Bernoulli distributions and the signless/signed multiparameter $q$-Stirling
identities. -/
theorem multiparamQStirling_intended_domain_witness :
    let q : ℝ := 1 / 2
    let x : Fin 2 → ℕ := ![1, 1]
    let r : Fin 2 → ℝ := ![1, 2]
    let hq0 : 0 < q := by norm_num
    let hq1 : q < 1 := by norm_num
    let hr : ∀ j : Fin 2, 0 ≤ r j := fun j ↦ by fin_cases j <;> norm_num [r]
    (∀ j : Fin 2, 1 ≤ x j ∧ x j ≤ 3) ∧
    (∑ j : Fin 2, x j ≤ 3) ∧
    0 < QAnalogue.multiparamQStirlingFirst q 3 x r ∧
    0 < (chainTrialMeasure (qChainProbFirst q hq0 hq1 r hr)).real
        {ω | chainSuccessCount 3 ω = x} ∧
    0 < (chainTrialMeasure (qChainProbSecond q hq0 hq1 r hr)).real
        {ω | chainSuccessCount 3 ω = x} ∧
    QAnalogue.multiparamSignedQStirlingFirst q 3 x r ≠ 0 ∧
    QAnalogue.multiparamSignedQStirlingFirst q⁻¹ 3 x r ≠ 0 := by
  dsimp only
  have hx_bounds : ∀ j : Fin 2, 1 ≤ (![1, 1] : Fin 2 → ℕ) j ∧ (![1, 1] : Fin 2 → ℕ) j ≤ 3 := by
    intro j
    fin_cases j <;> simp
  have hx_pos : ∀ j : Fin 2, 1 ≤ (![1, 1] : Fin 2 → ℕ) j := fun j ↦ (hx_bounds j).1
  have hx_sum : ∑ j : Fin 2, (![1, 1] : Fin 2 → ℕ) j ≤ 3 := by
    simp [Fin.sum_univ_two]
  have hr : ∀ j : Fin 2, 0 ≤ (![1, 2] : Fin 2 → ℝ) j := by
    intro j
    fin_cases j <;> norm_num
  have hq0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hq1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hstirling_pos :
      0 < QAnalogue.multiparamQStirlingFirst (1 / 2 : ℝ) 3 (![1, 1] : Fin 2 → ℕ)
        (![1, 2] : Fin 2 → ℝ) :=
    QAnalogue.multiparamQStirlingFirst_pos hq0 hq1 hx_sum hx_pos hr
  have hstirling_inv_pos :
      0 < QAnalogue.multiparamQStirlingFirst (1 / 2 : ℝ)⁻¹ 3 (![1, 1] : Fin 2 → ℕ)
        (![1, 2] : Fin 2 → ℝ) :=
    QAnalogue.multiparamQStirlingFirst_pos_of_pos (inv_pos.mpr hq0) hx_sum hx_pos hr
  have hpmf1_pos :
      0 < (chainTrialMeasure (qChainProbFirst (1 / 2 : ℝ) hq0 hq1 (![1, 2] : Fin 2 → ℝ) hr)).real
        {ω | chainSuccessCount 3 ω = (![1, 1] : Fin 2 → ℕ)} := by
    rw [chainTrialMeasure_qChainProbFirst_pmf hq0 hq1 hr hx_sum]
    refine div_pos hstirling_pos (Finset.prod_pos fun j _ ↦ ?_)
    exact QAnalogue.qDescFactorial_add_nat_pos hq0 hq1 (hr j) _
  have hpmf2_pos :
      0 < (chainTrialMeasure (qChainProbSecond (1 / 2 : ℝ) hq0 hq1 (![1, 2] : Fin 2 → ℝ) hr)).real
        {ω | chainSuccessCount 3 ω = (![1, 1] : Fin 2 → ℕ)} := by
    rw [chainTrialMeasure_qChainProbSecond_pmf hq0 hq1 hr hx_sum]
    exact mul_pos (mul_pos (Real.rpow_pos_of_pos hq0 _) (pow_pos (sub_pos.mpr hq1) _))
      hstirling_inv_pos
  have hsigned_ne :
      QAnalogue.multiparamSignedQStirlingFirst (1 / 2 : ℝ) 3 (![1, 1] : Fin 2 → ℕ)
        (![1, 2] : Fin 2 → ℝ) ≠ 0 := by
    intro h0
    have hrel := QAnalogue.multiparamQStirlingFirst_eq_signed hq0 hx_sum (![1, 2] : Fin 2 → ℝ)
    rw [h0, mul_zero] at hrel
    linarith
  have hsigned_inv_ne :
      QAnalogue.multiparamSignedQStirlingFirst (1 / 2 : ℝ)⁻¹ 3 (![1, 1] : Fin 2 → ℕ)
        (![1, 2] : Fin 2 → ℝ) ≠ 0 := by
    intro h0
    have hrel := QAnalogue.multiparamQStirlingFirst_inv_eq_signed hq0 hx_sum (![1, 2] : Fin 2 → ℝ)
    rw [h0, mul_zero] at hrel
    linarith
  exact ⟨hx_bounds, hx_sum, hstirling_pos, hpmf1_pos, hpmf2_pos, hsigned_ne, hsigned_inv_ne⟩

end

end ProbabilityTheory

end Papers.arxiv_2606_13163
