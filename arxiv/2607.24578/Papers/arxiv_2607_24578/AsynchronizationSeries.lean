module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Abedi, Ahmed Badawy, Amr Mohamed,
   "Communication Security via Temporal Dependency", arXiv:2607.24578,
   https://arxiv.org/abs/2607.24578. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2607.24578/README.md.
-/

public import Papers.arxiv_2607_24578.BobDecodingTime
public import Papers.arxiv_2607_24578.IntentionalInterference
public import Papers.arxiv_2607_24578.RankFunctions
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.Normed.Ring.InfiniteSum

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Conditional Asynchronization Bounds, Joint PMF Normalization, and Rank-Hitting First Moment

Formalizes the conditional asynchronization probability bounds and endpoint values (Section IV,
Theorem 2, `\label{eq:theorem_Pasy_cond_exact_G}`), the geometric tail bound and unit
normalization of Bob's joint full-rank decoding-time PMF `bobJointRankPmf` (Section IV,
Theorems 1–2, `\label{eq:theorem_fBM_G}`), and the exact coupon-collector rank-hitting series and
first-moment identity $\sum_{M \ge N} M \cdot \Psi(M - 1, N, N - 1) / 2 = N + \delta_N$
(Section IV, Corollary 1, `\label{Theorem:T_asy}`, `\label{eq:T_asy}`) of Mohsen Abedi, Ahmed
Badawy, and Amr Mohamed, *Communication Security via Temporal Dependency* (`arXiv:2607.24578v1`),
proved under standard Lean axioms. Endpoint evaluations, Bernoulli-coupling antitonicity, joint
continuity, and scaling-factor discrepancy witnesses for `asyncProbExact` and `asyncProbPaper`
live in
`Papers.arxiv-2607.24578.AsynchronizationAnalysis`.

## Main declarations

* `condAsyncProb_nonneg`, `condAsyncProb_le_one`, `one_sub_pow_le_condAsyncProb`,
  `condAsyncProb_zero`, `condAsyncProb_one`, `condAsyncProb_pos`: sharp $[0, 1]$ bounds,
  zero-reception lower bound $(1 - P_{\mathrm{E}})^{T'}$, endpoint evaluations at
  $P_{\mathrm{E}} \in \{0, 1\}$, and strict positivity on $[0, 1)$ for `condAsyncProb`.
* `sum_bobJointRankPmf_le_geom`, `hasSum_bobJointRankPmf`: geometric tail bound and exact unit
  normalization $\sum_{T=0}^\infty \sum_{M=N}^T f_{\mathrm{B}, M}^{\mathrm{exact}}(T, M) = 1$
  of `bobJointRankPmf`.
* `rankProbDiagStep`, `rankProbDiagStep_def`, `rankProbDiagStep_nonneg`, `rankProbDiagStep_of_lt`,
  `rankProbDiagStep_of_le`, `rankProbPsi_succ_left_zero`, `rankProbPsi_succ_left_succ`:
  diagonal full-rank hitting step and matrix-rank transition recurrences.
* `summable_rankProbPsi`, `tsum_rankProbPsi_lt`, `hasSum_one_sub_rankProbPsi_diag`,
  `summable_one_sub_rankProbPsi_diag`, `hasSum_rankProbPsi_diag_one`,
  `one_sub_rankProbPsi_diag_eq_tsum`, `hasSum_mul_rankProbPsi_diag`: non-full-rank occupancy
  sums $\frac{2^N}{2^N - 2^r}$, tail sum $\sum_H (1 - \Psi(H, N, N)) = N + \delta_N$, unit
  diagonal hitting normalization, and first-moment identity
  $\sum_{M \ge N} M \cdot \Psi(M - 1, N, N - 1) \cdot \frac{1}{2} = N + \delta_N$.

## Source correspondence

* Section IV, Theorem 2 (`\label{Lemma:P_async}`, `\label{eq:theorem_Pasy_exact_G}`,
  `\label{eq:theorem_fBM_G}`, `\label{eq:theorem_Pasy_cond_exact_G}`):
  `condAsyncProb_nonneg`, `condAsyncProb_le_one`, `one_sub_pow_le_condAsyncProb`,
  `condAsyncProb_zero`, `condAsyncProb_one`, `condAsyncProb_pos`, `sum_bobJointRankPmf_le_geom`,
  `hasSum_bobJointRankPmf`.
* Section IV, Corollary 1 (`\label{Theorem:T_asy}`, `\label{eq:T_asy}`) & Appendix B
  (`\label{Appendix:rank_r_with_m_rows}`): `rankProbDiagStep`, `rankProbPsi_succ_left_zero`,
  `rankProbPsi_succ_left_succ`, `summable_rankProbPsi`, `tsum_rankProbPsi_lt`,
  `hasSum_one_sub_rankProbPsi_diag`, `summable_one_sub_rankProbPsi_diag`,
  `hasSum_rankProbPsi_diag_one`, `one_sub_rankProbPsi_diag_eq_tsum`,
  `hasSum_mul_rankProbPsi_diag`.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_24578

open Finset Filter Matrix
open scoped BigOperators Topology

/-! ### 1. Conditional Asynchronization Bounds and Boundary Evaluations -/

section CondAsyncBounds

private lemma binomTerm_nonneg {p : ℝ} (hp : p ∈ Set.Icc 0 1) (n k : ℕ) :
    0 ≤ (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) := by
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp.2
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp.1 k)) (pow_nonneg h1p (n - k))

private lemma bernoulliFactor_nonneg {p : ℝ} (hp : p ∈ Set.Icc 0 1) (z : ℕ) :
    0 ≤ p ^ z * (1 - p) ^ (1 - z) := by
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp.2
  exact mul_nonneg (pow_nonneg hp.1 z) (pow_nonneg h1p (1 - z))

private lemma tendsto_finset_prod_atTop {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (g : ι → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun n ↦ ∏ i ∈ s, f i n) atTop (𝓝 (∏ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_finset_sum_atTop {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (g : ι → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma finset_prod_le_prod_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi))
      (le_trans (hf0 a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))

private lemma two_pow_sub_one_pos {N : ℕ} (hN : 1 ≤ N) : (0 : ℝ) < (2 : ℝ) ^ N - 1 := by
  have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ N := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hN
  linarith

private lemma stateAvoidFrac_nonneg {N r' : ℕ} (hN : 1 ≤ N) (hr' : r' ≤ N) :
    0 ≤ ((2 : ℝ) ^ N - (2 : ℝ) ^ r') / ((2 : ℝ) ^ N - 1) := by
  have hpow : (2 : ℝ) ^ r' ≤ (2 : ℝ) ^ N := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hr'
  exact div_nonneg (sub_nonneg.mpr hpow) (two_pow_sub_one_pos hN).le

private lemma stateAvoidFrac_le_one {N : ℕ} (hN : 1 ≤ N) (r' : ℕ) :
    ((2 : ℝ) ^ N - (2 : ℝ) ^ r') / ((2 : ℝ) ^ N - 1) ≤ 1 := by
  rw [div_le_one (two_pow_sub_one_pos hN)]
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ r' := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  linarith

private lemma sum_binom_eq_one (n : ℕ) (p : ℝ) :
    ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) = 1 := by
  have h := add_pow p (1 - p) n
  rw [add_sub_cancel, one_pow] at h
  calc
    ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)
      = ∑ k ∈ Finset.range (n + 1), p ^ k * (1 - p) ^ (n - k) * (n.choose k : ℝ) := by
          refine Finset.sum_congr rfl fun k _ ↦ by ring
    _ = 1 := h.symm

private lemma sum_rankProbPsi_Icc_le_one {N : ℕ} (hN : 1 ≤ N) (kExtra rSub : ℕ) :
    ∑ r' ∈ Finset.Icc rSub (N - 1), rankProbPsi kExtra (N - rSub) (r' - rSub) ≤ 1 := by
  by_cases hr : N ≤ rSub
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    exact zero_le_one
  · have hsub : Finset.Icc rSub (N - 1) ⊆ Finset.Icc rSub N :=
      Finset.Icc_subset_Icc_right (by omega)
    calc
      ∑ r' ∈ Finset.Icc rSub (N - 1), rankProbPsi kExtra (N - rSub) (r' - rSub)
        ≤ ∑ r' ∈ Finset.Icc rSub N, rankProbPsi kExtra (N - rSub) (r' - rSub) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub
            fun _ _ _ ↦ rankProbPsi_nonneg _ _ _
      _ = ∑ j ∈ Finset.range (N - rSub + 1), rankProbPsi kExtra (N - rSub) j := by
          refine Finset.sum_bij (fun r' _ ↦ r' - rSub)
            (fun r' hr' ↦ Finset.mem_range.mpr (by
              have := Finset.mem_Icc.mp hr'
              omega))
            (fun r₁ hr₁ r₂ hr₂ hEq ↦ by
              have h1 := (Finset.mem_Icc.mp hr₁).1
              have h2 := (Finset.mem_Icc.mp hr₂).1
              omega)
            (fun j hj ↦ ⟨rSub + j, Finset.mem_Icc.mpr ⟨Nat.le_add_right _ _, by
              have := Finset.mem_range.mp hj
              omega⟩, Nat.add_sub_cancel_left _ _⟩)
            (fun _ _ ↦ rfl)
      _ = 1 := sum_rankProbPsi_range_succ kExtra (N - rSub)

/-- Nonnegativity of `condAsyncProb N pE T' M` for $1 \le N$ and $P_{\mathrm{E}} \in [0, 1]$. -/
theorem condAsyncProb_nonneg {N : ℕ} (hN : 1 ≤ N) {pE : ℝ} (hpE : pE ∈ Set.Icc 0 1)
    (T' M : ℕ) :
    0 ≤ condAsyncProb N pE T' M := by
  rw [condAsyncProb_def]
  refine Finset.sum_nonneg fun z _ ↦ mul_nonneg (bernoulliFactor_nonneg hpE z) ?_
  refine Finset.sum_nonneg fun kPre _ ↦ mul_nonneg (binomTerm_nonneg hpE (M - 1) kPre) ?_
  refine Finset.sum_nonneg fun rPre _ ↦ mul_nonneg (submatrixRankTheta_nonneg _ _ _ _ _) ?_
  refine Finset.sum_nonneg fun kExtra _ ↦ mul_nonneg (binomTerm_nonneg hpE (T' - M) kExtra) ?_
  refine Finset.sum_nonneg fun r' hr' ↦ ?_
  have hr'N : r' ≤ N := le_trans (Finset.mem_Icc.mp hr').2 (Nat.sub_le N 1)
  exact mul_nonneg (rankProbPsi_nonneg _ _ _) (stateAvoidFrac_nonneg hN hr'N)

/-- Upper bound `condAsyncProb N pE T' M ≤ 1` for $1 \le N$, $N \le M$, and
$P_{\mathrm{E}} \in [0, 1]$. -/
theorem condAsyncProb_le_one {N T' M : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M)
    {pE : ℝ} (hpE : pE ∈ Set.Icc 0 1) :
    condAsyncProb N pE T' M ≤ 1 := by
  rw [condAsyncProb_def]
  have h_r' : ∀ (rPre z kExtra : ℕ),
      (∑ r' ∈ Finset.Icc (rPre + z) (N - 1),
        rankProbPsi kExtra (N - (rPre + z)) (r' - (rPre + z)) *
          (((2 : ℝ) ^ N - (2 : ℝ) ^ r') / ((2 : ℝ) ^ N - 1))) ≤ 1 := by
    intro rPre z kExtra
    calc
      (∑ r' ∈ Finset.Icc (rPre + z) (N - 1),
          rankProbPsi kExtra (N - (rPre + z)) (r' - (rPre + z)) *
            (((2 : ℝ) ^ N - (2 : ℝ) ^ r') / ((2 : ℝ) ^ N - 1)))
        ≤ ∑ r' ∈ Finset.Icc (rPre + z) (N - 1),
            rankProbPsi kExtra (N - (rPre + z)) (r' - (rPre + z)) * 1 :=
          Finset.sum_le_sum fun r' _ ↦
            mul_le_mul_of_nonneg_left (stateAvoidFrac_le_one hN r') (rankProbPsi_nonneg _ _ _)
      _ ≤ 1 := by
          simp_rw [mul_one]
          exact sum_rankProbPsi_Icc_le_one hN kExtra (rPre + z)
  have h_kExtra : ∀ (rPre z : ℕ),
      (∑ kExtra ∈ Finset.range (T' - M + 1),
        ((T' - M).choose kExtra : ℝ) * pE ^ kExtra * (1 - pE) ^ (T' - M - kExtra) *
          ∑ r' ∈ Finset.Icc (rPre + z) (N - 1),
            rankProbPsi kExtra (N - (rPre + z)) (r' - (rPre + z)) *
              (((2 : ℝ) ^ N - (2 : ℝ) ^ r') / ((2 : ℝ) ^ N - 1))) ≤ 1 := by
    intro rPre z
    calc
      _ ≤ ∑ kExtra ∈ Finset.range (T' - M + 1),
            ((T' - M).choose kExtra : ℝ) * pE ^ kExtra * (1 - pE) ^ (T' - M - kExtra) * 1 :=
          Finset.sum_le_sum fun kExtra _ ↦
            mul_le_mul_of_nonneg_left (h_r' rPre z kExtra) (binomTerm_nonneg hpE (T' - M) kExtra)
      _ = 1 := by
          simp_rw [mul_one]
          exact sum_binom_eq_one (T' - M) pE
  have h_rPre : ∀ (kPre : ℕ), kPre ∈ Finset.range M → ∀ (z : ℕ),
      (∑ rPre ∈ Finset.range (min kPre (N - 1) + 1),
        submatrixRankTheta (M - 1) N (N - 1) kPre rPre *
          ∑ kExtra ∈ Finset.range (T' - M + 1),
            ((T' - M).choose kExtra : ℝ) * pE ^ kExtra * (1 - pE) ^ (T' - M - kExtra) *
              ∑ r' ∈ Finset.Icc (rPre + z) (N - 1),
                rankProbPsi kExtra (N - (rPre + z)) (r' - (rPre + z)) *
                  (((2 : ℝ) ^ N - (2 : ℝ) ^ r') / ((2 : ℝ) ^ N - 1))) ≤ 1 := by
    intro kPre hkPre z
    have hkM : kPre ≤ M - 1 := by
      have := Finset.mem_range.mp hkPre
      omega
    calc
      _ ≤ ∑ rPre ∈ Finset.range (min kPre (N - 1) + 1),
            submatrixRankTheta (M - 1) N (N - 1) kPre rPre * 1 :=
          Finset.sum_le_sum fun rPre _ ↦
            mul_le_mul_of_nonneg_left (h_kExtra rPre z) (submatrixRankTheta_nonneg _ _ _ _ _)
      _ = 1 := by
          simp_rw [mul_one]
          exact sum_submatrixRankTheta_eq_one hkM (by omega) (by omega)
  have h_kPre : ∀ (z : ℕ),
      (∑ kPre ∈ Finset.range M,
        ((M - 1).choose kPre : ℝ) * pE ^ kPre * (1 - pE) ^ (M - 1 - kPre) *
          ∑ rPre ∈ Finset.range (min kPre (N - 1) + 1),
            submatrixRankTheta (M - 1) N (N - 1) kPre rPre *
              ∑ kExtra ∈ Finset.range (T' - M + 1),
                ((T' - M).choose kExtra : ℝ) * pE ^ kExtra * (1 - pE) ^ (T' - M - kExtra) *
                  ∑ r' ∈ Finset.Icc (rPre + z) (N - 1),
                    rankProbPsi kExtra (N - (rPre + z)) (r' - (rPre + z)) *
                      (((2 : ℝ) ^ N - (2 : ℝ) ^ r') / ((2 : ℝ) ^ N - 1))) ≤ 1 := by
    intro z
    have hM_eq : M = (M - 1) + 1 := by omega
    calc
      _ ≤ ∑ kPre ∈ Finset.range M,
            ((M - 1).choose kPre : ℝ) * pE ^ kPre * (1 - pE) ^ (M - 1 - kPre) * 1 :=
          Finset.sum_le_sum fun kPre hkPre ↦
            mul_le_mul_of_nonneg_left (h_rPre kPre hkPre z) (binomTerm_nonneg hpE (M - 1) kPre)
      _ = 1 := by
          simp_rw [mul_one]
          rw [hM_eq]
          exact sum_binom_eq_one (M - 1) pE
  calc
    _ ≤ ∑ z ∈ Finset.range 2, pE ^ z * (1 - pE) ^ (1 - z) * 1 :=
        Finset.sum_le_sum fun z _ ↦
          mul_le_mul_of_nonneg_left (h_kPre z) (bernoulliFactor_nonneg hpE z)
    _ = 1 := by
        simp [Finset.sum_range_succ]

/-- Lower bound $(1 - P_{\mathrm{E}})^{T'} \le \mathrm{condAsyncProb}(N, P_{\mathrm{E}}, T', M)$
for $1 \le N$, $N \le M \le T'$, and $P_{\mathrm{E}} \in [0, 1]$ (from the zero-reception term
$z = k_{\mathrm{pre}} = k_{\mathrm{extra}} = 0$). -/
theorem one_sub_pow_le_condAsyncProb {N T' M : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M) (hMT : M ≤ T')
    {pE : ℝ} (hpE : pE ∈ Set.Icc 0 1) :
    (1 - pE) ^ T' ≤ condAsyncProb N pE T' M := by
  have h1pE : 0 ≤ 1 - pE := sub_nonneg.mpr hpE.2
  rw [condAsyncProb_def]
  have h_r'0 : (1 : ℝ) ≤ ∑ r' ∈ Finset.Icc 0 (N - 1),
      rankProbPsi 0 (N - 0) (r' - 0) *
        (((2 : ℝ) ^ N - (2 : ℝ) ^ r') / ((2 : ℝ) ^ N - 1)) := by
    have hle := Finset.single_le_sum
      (f := fun r' ↦ rankProbPsi 0 (N - 0) (r' - 0) *
        (((2 : ℝ) ^ N - (2 : ℝ) ^ r') / ((2 : ℝ) ^ N - 1)))
      (fun r' hr' ↦ mul_nonneg (rankProbPsi_nonneg _ _ _)
        (stateAvoidFrac_nonneg hN (le_trans (Finset.mem_Icc.mp hr').2 (Nat.sub_le N 1))))
      (Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩)
    have hval : rankProbPsi 0 (N - 0) (0 - 0) *
        (((2 : ℝ) ^ N - (2 : ℝ) ^ (0 : ℕ)) / ((2 : ℝ) ^ N - 1)) = 1 := by
      simp [div_self (two_pow_sub_one_pos hN).ne']
    rwa [hval] at hle
  have h_kExtra0 : (1 - pE) ^ (T' - M) ≤ ∑ kExtra ∈ Finset.range (T' - M + 1),
      ((T' - M).choose kExtra : ℝ) * pE ^ kExtra * (1 - pE) ^ (T' - M - kExtra) *
        ∑ r' ∈ Finset.Icc (0 + 0) (N - 1),
          rankProbPsi kExtra (N - (0 + 0)) (r' - (0 + 0)) *
            (((2 : ℝ) ^ N - (2 : ℝ) ^ r') / ((2 : ℝ) ^ N - 1)) := by
    have hle := Finset.single_le_sum
      (s := Finset.range (T' - M + 1))
      (f := fun kExtra ↦
        ((T' - M).choose kExtra : ℝ) * pE ^ kExtra * (1 - pE) ^ (T' - M - kExtra) *
          ∑ r' ∈ Finset.Icc (0 + 0) (N - 1),
            rankProbPsi kExtra (N - (0 + 0)) (r' - (0 + 0)) *
              (((2 : ℝ) ^ N - (2 : ℝ) ^ r') / ((2 : ℝ) ^ N - 1)))
      (fun kExtra _ ↦ mul_nonneg (binomTerm_nonneg hpE (T' - M) kExtra)
        (Finset.sum_nonneg fun r' hr' ↦
          mul_nonneg (rankProbPsi_nonneg _ _ _)
            (stateAvoidFrac_nonneg hN (le_trans (Finset.mem_Icc.mp hr').2 (Nat.sub_le N 1)))))
      (Finset.mem_range.mpr (Nat.zero_lt_succ (T' - M)))
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_mul,
      Nat.sub_zero, add_zero] at hle ⊢
    exact (le_mul_of_one_le_right (pow_nonneg h1pE _) h_r'0).trans hle
  have h_theta0 : submatrixRankTheta (M - 1) N (N - 1) 0 0 = 1 := by
    rw [submatrixRankTheta_of_le _ _ _ (Nat.zero_le _)]
    simp only [rankCountPhi_zero_right, Nat.sub_zero, mul_zero, pow_zero, one_mul]
    exact div_self (rankCountPhi_pos (by omega) (by omega)).ne'
  have h_rPre0 : (1 - pE) ^ (T' - M) ≤ ∑ rPre ∈ Finset.range (min 0 (N - 1) + 1),
      submatrixRankTheta (M - 1) N (N - 1) 0 rPre *
        ∑ kExtra ∈ Finset.range (T' - M + 1),
          ((T' - M).choose kExtra : ℝ) * pE ^ kExtra * (1 - pE) ^ (T' - M - kExtra) *
            ∑ r' ∈ Finset.Icc (rPre + 0) (N - 1),
              rankProbPsi kExtra (N - (rPre + 0)) (r' - (rPre + 0)) *
                (((2 : ℝ) ^ N - (2 : ℝ) ^ r') / ((2 : ℝ) ^ N - 1)) := by
    simp only [Nat.zero_min, zero_add, Finset.range_one, Finset.sum_singleton, h_theta0, one_mul]
    exact h_kExtra0
  have h_kPre0 : (1 - pE) ^ (M - 1) * (1 - pE) ^ (T' - M) ≤ ∑ kPre ∈ Finset.range M,
      ((M - 1).choose kPre : ℝ) * pE ^ kPre * (1 - pE) ^ (M - 1 - kPre) *
        ∑ rPre ∈ Finset.range (min kPre (N - 1) + 1),
          submatrixRankTheta (M - 1) N (N - 1) kPre rPre *
            ∑ kExtra ∈ Finset.range (T' - M + 1),
              ((T' - M).choose kExtra : ℝ) * pE ^ kExtra * (1 - pE) ^ (T' - M - kExtra) *
                ∑ r' ∈ Finset.Icc (rPre + 0) (N - 1),
                  rankProbPsi kExtra (N - (rPre + 0)) (r' - (rPre + 0)) *
                    (((2 : ℝ) ^ N - (2 : ℝ) ^ r') / ((2 : ℝ) ^ N - 1)) := by
    have hle := Finset.single_le_sum
      (s := Finset.range M)
      (f := fun kPre ↦
        ((M - 1).choose kPre : ℝ) * pE ^ kPre * (1 - pE) ^ (M - 1 - kPre) *
          ∑ rPre ∈ Finset.range (min kPre (N - 1) + 1),
            submatrixRankTheta (M - 1) N (N - 1) kPre rPre *
              ∑ kExtra ∈ Finset.range (T' - M + 1),
                ((T' - M).choose kExtra : ℝ) * pE ^ kExtra * (1 - pE) ^ (T' - M - kExtra) *
                  ∑ r' ∈ Finset.Icc (rPre + 0) (N - 1),
                    rankProbPsi kExtra (N - (rPre + 0)) (r' - (rPre + 0)) *
                      (((2 : ℝ) ^ N - (2 : ℝ) ^ r') / ((2 : ℝ) ^ N - 1)))
      (fun kPre _ ↦ mul_nonneg (binomTerm_nonneg hpE (M - 1) kPre) (Finset.sum_nonneg fun rPre _ ↦
        mul_nonneg (submatrixRankTheta_nonneg _ _ _ _ _) (Finset.sum_nonneg fun kExtra _ ↦
          mul_nonneg (binomTerm_nonneg hpE (T' - M) kExtra) (Finset.sum_nonneg fun r' hr' ↦
            mul_nonneg (rankProbPsi_nonneg _ _ _)
              (stateAvoidFrac_nonneg hN (le_trans (Finset.mem_Icc.mp hr').2 (Nat.sub_le N 1)))))))
      (Finset.mem_range.mpr (by omega : 0 < M))
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_mul,
      Nat.sub_zero] at hle ⊢
    exact (mul_le_mul_of_nonneg_left h_rPre0 (pow_nonneg h1pE _)).trans hle
  have h_z0 := Finset.single_le_sum
    (s := Finset.range 2)
    (f := fun z ↦ pE ^ z * (1 - pE) ^ (1 - z) *
      ∑ kPre ∈ Finset.range M,
        ((M - 1).choose kPre : ℝ) * pE ^ kPre * (1 - pE) ^ (M - 1 - kPre) *
          ∑ rPre ∈ Finset.range (min kPre (N - 1) + 1),
            submatrixRankTheta (M - 1) N (N - 1) kPre rPre *
              ∑ kExtra ∈ Finset.range (T' - M + 1),
                ((T' - M).choose kExtra : ℝ) * pE ^ kExtra * (1 - pE) ^ (T' - M - kExtra) *
                  ∑ r' ∈ Finset.Icc (rPre + z) (N - 1),
                    rankProbPsi kExtra (N - (rPre + z)) (r' - (rPre + z)) *
                      (((2 : ℝ) ^ N - (2 : ℝ) ^ r') / ((2 : ℝ) ^ N - 1)))
    (fun z _ ↦ mul_nonneg (bernoulliFactor_nonneg hpE z) (Finset.sum_nonneg fun kPre _ ↦
      mul_nonneg (binomTerm_nonneg hpE (M - 1) kPre) (Finset.sum_nonneg fun rPre _ ↦
        mul_nonneg (submatrixRankTheta_nonneg _ _ _ _ _) (Finset.sum_nonneg fun kExtra _ ↦
          mul_nonneg (binomTerm_nonneg hpE (T' - M) kExtra) (Finset.sum_nonneg fun r' hr' ↦
            mul_nonneg (rankProbPsi_nonneg _ _ _)
              (stateAvoidFrac_nonneg hN (le_trans (Finset.mem_Icc.mp hr').2 (Nat.sub_le N 1))))))))
    (Finset.mem_range.mpr (by omega : 0 < 2))
  simp only [pow_zero, Nat.sub_zero, pow_one, one_mul] at h_z0
  have hexp : (1 - pE) ^ T' = (1 - pE) * ((1 - pE) ^ (M - 1) * (1 - pE) ^ (T' - M)) := by
    rw [← pow_add, ← pow_succ']
    congr 1
    omega
  rw [hexp]
  exact (mul_le_mul_of_nonneg_left h_kPre0 h1pE).trans h_z0

/-- At $P_{\mathrm{E}} = 0$, `condAsyncProb N 0 T' M = 1` for $1 \le N$ and $N \le M \le T'$. -/
theorem condAsyncProb_zero {N T' M : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M) (hMT : M ≤ T') :
    condAsyncProb N 0 T' M = 1 := by
  refine le_antisymm (condAsyncProb_le_one hN hNM ⟨le_rfl, zero_le_one⟩) ?_
  simpa using one_sub_pow_le_condAsyncProb hN hNM hMT ⟨le_rfl, zero_le_one⟩

/-- At $P_{\mathrm{E}} = 1$, `condAsyncProb N 1 T' M = 0` for $1 \le N$. -/
theorem condAsyncProb_one {N T' M : ℕ} (hN : 1 ≤ N) :
    condAsyncProb N 1 T' M = 0 := by
  rw [condAsyncProb_def]
  refine Finset.sum_eq_zero fun z hz ↦ ?_
  by_cases hz1 : z = 1
  · subst hz1
    simp only [pow_one, Nat.sub_self, pow_zero, mul_one, one_mul]
    refine Finset.sum_eq_zero fun kPre hkPre ↦ ?_
    have hkM : kPre < M := Finset.mem_range.mp hkPre
    by_cases hk1 : kPre = M - 1
    · subst hk1
      simp only [Nat.sub_self, pow_zero, mul_one]
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun rPre hrPre ↦ ?_)
      have hrPre_le : rPre ≤ N - 1 := by
        have := Finset.mem_range.mp hrPre
        omega
      by_cases hrN : rPre = N - 1
      · subst hrN
        have hemp : Finset.Icc (N - 1 + 1) (N - 1) = ∅ := Finset.Icc_eq_empty (by omega)
        simp only [hemp, Finset.sum_empty, mul_zero, Finset.sum_const_zero]
      · have htheta0 : submatrixRankTheta (M - 1) N (N - 1) (M - 1) rPre = 0 := by
          rw [submatrixRankTheta_of_le _ _ _ hrPre_le]
          have hphi0 : rankCountPhi ((M - 1) - (M - 1)) (N - rPre) ((N - 1) - rPre) = 0 := by
            rw [Nat.sub_self]
            exact rankCountPhi_eq_zero_of_lt_left (by omega)
          simp only [hphi0, mul_zero, zero_div]
        simp only [htheta0, zero_mul]
    · have hpow0 : ((1 : ℝ) - 1) ^ (M - 1 - kPre) = 0 := by
        rw [sub_self]
        exact zero_pow (by omega)
      rw [hpow0]
      ring
  · have hz_lt : z < 2 := Finset.mem_range.mp hz
    have hpow0 : ((1 : ℝ) - 1) ^ (1 - z) = 0 := by
      rw [sub_self]
      exact zero_pow (by omega)
    rw [hpow0]
    ring

/-- Strict positivity $0 < \mathrm{condAsyncProb}(N, P_{\mathrm{E}}, T', M)$ for $1 \le N$,
$N \le M \le T'$, and $P_{\mathrm{E}} \in [0, 1)$. -/
theorem condAsyncProb_pos {N T' M : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M) (hMT : M ≤ T')
    {pE : ℝ} (hpE : pE ∈ Set.Ico 0 1) :
    0 < condAsyncProb N pE T' M :=
  lt_of_lt_of_le (pow_pos (sub_pos.mpr hpE.2) T')
    (one_sub_pow_le_condAsyncProb hN hNM hMT ⟨hpE.1, hpE.2.le⟩)

end CondAsyncBounds

/-! ### 2. Unconditional Series Bounds, Normalization, and Deterministic ACK Delay -/

section UnconditionalSeriesBounds

private lemma bobJointRankPmf_nonneg_of_Icc {N T M : ℕ} {pB : ℝ} (hpB : pB ∈ Set.Icc 0 1) :
    0 ≤ bobJointRankPmf N pB T M := by
  have h1pB : 0 ≤ 1 - pB := sub_nonneg.mpr hpB.2
  rw [bobJointRankPmf_def]
  exact mul_nonneg (mul_nonneg (rankProbPsi_nonneg _ _ _)
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hpB.1 _)) (pow_nonneg h1pB _)))
    (div_nonneg hpB.1 (by norm_num))

private lemma rankCountPhi_sub_one_le {N M : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M) :
    rankCountPhi (M - 1) N (N - 1) ≤ ((2 : ℝ) ^ N - 1) * (2 : ℝ) ^ ((M - 1) * (N - 1)) := by
  rw [rankCountPhi_def, Finset.prod_mul_distrib, mul_div_assoc]
  have hfirst : (∏ i ∈ Finset.range (N - 1), ((2 : ℝ) ^ (M - 1) - (2 : ℝ) ^ i)) ≤
      (2 : ℝ) ^ ((M - 1) * (N - 1)) := by
    calc
      (∏ i ∈ Finset.range (N - 1), ((2 : ℝ) ^ (M - 1) - (2 : ℝ) ^ i))
        ≤ ∏ _i ∈ Finset.range (N - 1), (2 : ℝ) ^ (M - 1) := by
          refine finset_prod_le_prod_nonneg (Finset.range (N - 1)) _ _ (fun i hi ↦ ?_)
            (fun i _ ↦ sub_le_self _ (by positivity))
          have hi' : i < N - 1 := Finset.mem_range.mp hi
          exact sub_nonneg.mpr (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega))
      _ = (2 : ℝ) ^ ((M - 1) * (N - 1)) := by
          rw [Finset.prod_const, Finset.card_range, ← pow_mul]
  have hquot :
      ((∏ i ∈ Finset.range (N - 1), ((2 : ℝ) ^ N - (2 : ℝ) ^ i)) /
        (∏ i ∈ Finset.range (N - 1), ((2 : ℝ) ^ (N - 1) - (2 : ℝ) ^ i))) =
      (2 : ℝ) ^ N - 1 := by
    rcases Nat.eq_or_lt_of_le hN with rfl | hN2
    · simp
      norm_num
    · have hN1_eq : N - 1 = (N - 2) + 1 := by omega
      have hden_pos : (0 : ℝ) <
          ∏ i ∈ Finset.range (N - 1), ((2 : ℝ) ^ (N - 1) - (2 : ℝ) ^ i) := by
        refine Finset.prod_pos fun i hi ↦ sub_pos.mpr ?_
        exact pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) (Finset.mem_range.mp hi)
      rw [div_eq_iff hden_pos.ne']
      conv_lhs => rw [hN1_eq, Finset.prod_range_succ']
      conv_rhs => rw [hN1_eq, Finset.prod_range_succ]
      simp only [pow_zero]
      have hshift :
          (∏ j ∈ Finset.range (N - 2), ((2 : ℝ) ^ N - (2 : ℝ) ^ (j + 1))) =
            (2 : ℝ) ^ (N - 2) *
              ∏ j ∈ Finset.range (N - 2), ((2 : ℝ) ^ (N - 1) - (2 : ℝ) ^ j) := by
        have hterm : ∀ j : ℕ,
            (2 : ℝ) ^ N - (2 : ℝ) ^ (j + 1) = 2 * ((2 : ℝ) ^ (N - 1) - (2 : ℝ) ^ j) := by
          intro j
          have h2N : (2 : ℝ) ^ N = 2 * (2 : ℝ) ^ (N - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel hN, pow_succ']
          rw [h2N, pow_succ']
          ring
        simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
      have hlast : (2 : ℝ) ^ (N - 2 + 1) - (2 : ℝ) ^ (N - 2) = (2 : ℝ) ^ (N - 2) := by
        rw [pow_succ']
        ring
      have h2N1 : (2 : ℝ) ^ (N - 1) = (2 : ℝ) ^ (N - 2 + 1) := by
        rw [hN1_eq]
      rw [hshift, hlast]
      simp_rw [h2N1]
      ring
  rw [hquot, mul_comm]
  exact mul_le_mul_of_nonneg_left hfirst (two_pow_sub_one_pos hN).le

private lemma rankProbPsi_sub_one_le_geom {N M : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M) :
    rankProbPsi (M - 1) N (N - 1) ≤ (2 : ℝ) ^ N * (1 / 2 : ℝ) ^ (M - 1) := by
  rw [rankProbPsi_def]
  have hmul_exp : (M - 1) * N = (M - 1) * (N - 1) + (M - 1) := by
    calc (M - 1) * N = (M - 1) * ((N - 1) + 1) := by rw [Nat.sub_add_cancel hN]
      _ = (M - 1) * (N - 1) + (M - 1) := by ring
  calc
    ((2 : ℝ) ^ ((M - 1) * N))⁻¹ * rankCountPhi (M - 1) N (N - 1)
      ≤ ((2 : ℝ) ^ ((M - 1) * N))⁻¹ *
          (((2 : ℝ) ^ N - 1) * (2 : ℝ) ^ ((M - 1) * (N - 1))) :=
        mul_le_mul_of_nonneg_left (rankCountPhi_sub_one_le hN hNM) (by positivity)
    _ = ((2 : ℝ) ^ N - 1) * ((2 : ℝ) ^ (M - 1))⁻¹ := by
        rw [hmul_exp, pow_add, mul_inv]
        have hne : (2 : ℝ) ^ ((M - 1) * (N - 1)) ≠ 0 := by positivity
        field_simp [hne]
    _ ≤ (2 : ℝ) ^ N * (1 / 2 : ℝ) ^ (M - 1) := by
        rw [one_div, inv_pow]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- Geometric tail bound on Bob's slot-$T$ full-rank marginal: for $1 \le N$, $N \le T$, and
$P_{\mathrm{B}} \in [0, 1]$,
$\sum_{M=N}^T f_{\mathrm{B}, M}^{\mathrm{exact}}(T, M) \le 2^N (1 - P_{\mathrm{B}} / 2)^{T - 1}$. -/
theorem sum_bobJointRankPmf_le_geom {N T : ℕ} (hN : 1 ≤ N) (hNT : N ≤ T)
    {pB : ℝ} (hpB : pB ∈ Set.Icc 0 1) :
    (∑ M ∈ Finset.Icc N T, bobJointRankPmf N pB T M) ≤ (2 : ℝ) ^ N * (1 - pB / 2) ^ (T - 1) := by
  have h1pB : 0 ≤ 1 - pB := sub_nonneg.mpr hpB.2
  have hpB_half_le : pB / 2 ≤ 1 := by linarith [hpB.2]
  have hterm : ∀ M ∈ Finset.Icc N T,
      bobJointRankPmf N pB T M ≤
        (2 : ℝ) ^ N * (((T - 1).choose (M - 1) : ℝ) *
          (pB / 2) ^ (M - 1) * (1 - pB) ^ ((T - 1) - (M - 1))) := by
    intro M hM
    rcases Finset.mem_Icc.mp hM with ⟨hNM, hMT⟩
    rw [bobJointRankPmf_def]
    have hpsi := rankProbPsi_sub_one_le_geom hN hNM
    have hsub : T - M = (T - 1) - (M - 1) := by omega
    have hbin_nn : 0 ≤ ((T - 1).choose (M - 1) : ℝ) * pB ^ (M - 1) * (1 - pB) ^ (T - M) := by
      rw [hsub]
      exact binomTerm_nonneg hpB (T - 1) (M - 1)
    calc
      rankProbPsi (M - 1) N (N - 1) *
          (((T - 1).choose (M - 1) : ℝ) * pB ^ (M - 1) * (1 - pB) ^ (T - M)) * (pB / 2)
        ≤ ((2 : ℝ) ^ N * (1 / 2 : ℝ) ^ (M - 1)) *
            (((T - 1).choose (M - 1) : ℝ) * pB ^ (M - 1) * (1 - pB) ^ (T - M)) * 1 := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right hpsi hbin_nn) hpB_half_le
            (div_nonneg hpB.1 (by norm_num)) (by positivity)
      _ = (2 : ℝ) ^ N * (((T - 1).choose (M - 1) : ℝ) *
            (pB / 2) ^ (M - 1) * (1 - pB) ^ ((T - 1) - (M - 1))) := by
          rw [hsub, div_eq_mul_inv, mul_pow, one_pow]
          ring
  calc
    (∑ M ∈ Finset.Icc N T, bobJointRankPmf N pB T M)
      ≤ ∑ M ∈ Finset.Icc N T,
          (2 : ℝ) ^ N * (((T - 1).choose (M - 1) : ℝ) *
            (pB / 2) ^ (M - 1) * (1 - pB) ^ ((T - 1) - (M - 1))) :=
        Finset.sum_le_sum hterm
    _ = (2 : ℝ) ^ N * ∑ M ∈ Finset.Icc N T,
          (((T - 1).choose (M - 1) : ℝ) *
            (pB / 2) ^ (M - 1) * (1 - pB) ^ ((T - 1) - (M - 1))) := by
        rw [← Finset.mul_sum]
    _ ≤ (2 : ℝ) ^ N * ∑ k ∈ Finset.range ((T - 1) + 1),
          (((T - 1).choose k : ℝ) * (pB / 2) ^ k * (1 - pB) ^ ((T - 1) - k)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hinj : Set.InjOn (fun M : ℕ ↦ M - 1) (Finset.Icc N T) := by
          intro M₁ hM₁ M₂ hM₂ hEq
          dsimp only at hEq
          have h1 := (Finset.mem_Icc.mp hM₁).1
          have h2 := (Finset.mem_Icc.mp hM₂).1
          omega
        have hsub_img : (Finset.Icc N T).image (fun M ↦ M - 1) ⊆ Finset.range ((T - 1) + 1) := by
          intro k hk
          rcases Finset.mem_image.mp hk with ⟨M, hM, rfl⟩
          have := Finset.mem_Icc.mp hM
          exact Finset.mem_range.mpr (by omega)
        rw [← Finset.sum_image
          (f := fun k ↦ ((T - 1).choose k : ℝ) * (pB / 2) ^ k * (1 - pB) ^ ((T - 1) - k))
          (g := fun M : ℕ ↦ M - 1) hinj]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub_img fun k _ _ ↦
          mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
            (pow_nonneg (div_nonneg hpB.1 (by norm_num)) k)) (pow_nonneg h1pB _)
    _ = (2 : ℝ) ^ N * (1 - pB / 2) ^ (T - 1) := by
        congr 1
        have h := add_pow (pB / 2) (1 - pB) (T - 1)
        have hsum : pB / 2 + (1 - pB) = 1 - pB / 2 := by ring
        rw [hsum] at h
        calc
          ∑ k ∈ Finset.range ((T - 1) + 1),
              (((T - 1).choose k : ℝ) * (pB / 2) ^ k * (1 - pB) ^ ((T - 1) - k))
            = ∑ k ∈ Finset.range ((T - 1) + 1),
                ((pB / 2) ^ k * (1 - pB) ^ ((T - 1) - k) * ((T - 1).choose k : ℝ)) := by
              refine Finset.sum_congr rfl fun k _ ↦ by ring
          _ = (1 - pB / 2) ^ (T - 1) := h.symm

private lemma rankCountPhi_eq_rankCount (m n r : ℕ) :
    rankCountPhi m n r = (Matrix.rankCount 2 m n r : ℝ) := by
  rw [rankCountPhi_def, Matrix.rankCount_cast_eq_prod_div (by norm_num : 1 ≤ 2) m n r,
    Finset.prod_div_distrib]
  · simp
  · intro i hi
    exact ne_of_gt (pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) hi)

private lemma rankProbPsi_succ_diag {N : ℕ} (hN : 1 ≤ N) (M : ℕ) :
    rankProbPsi (M + 1) N N = rankProbPsi M N N + rankProbPsi M N (N - 1) * (1 / 2) := by
  have hrec := Matrix.rankCount_succ_left_succ 2 M N (N - 1)
  rw [Nat.sub_add_cancel hN] at hrec
  have hle_pow : 2 ^ (N - 1) ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le N 1)
  have hrecR : (Matrix.rankCount 2 (M + 1) N N : ℝ) =
      (2 : ℝ) ^ N * (Matrix.rankCount 2 M N N : ℝ) +
        ((2 : ℝ) ^ N - (2 : ℝ) ^ (N - 1)) * (Matrix.rankCount 2 M N (N - 1) : ℝ) := by
    have hcast : ((Matrix.rankCount 2 (M + 1) N N : ℕ) : ℝ) =
        ((2 ^ N * Matrix.rankCount 2 M N N +
          (2 ^ N - 2 ^ (N - 1)) * Matrix.rankCount 2 M N (N - 1) : ℕ) : ℝ) :=
      congrArg Nat.cast hrec
    push_cast [Nat.cast_sub hle_pow] at hcast
    exact hcast
  rw [rankProbPsi_def, rankProbPsi_def, rankProbPsi_def,
    rankCountPhi_eq_rankCount, rankCountPhi_eq_rankCount, rankCountPhi_eq_rankCount, hrecR]
  have h2N : (2 : ℝ) ^ N = 2 * (2 : ℝ) ^ (N - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hN, pow_succ']
  have hexp : (M + 1) * N = N + M * N := by ring
  rw [hexp, pow_add, mul_inv, h2N]
  have hne1 : (2 : ℝ) ^ (N - 1) ≠ 0 := by positivity
  have hne2 : (2 : ℝ) ^ (M * N) ≠ 0 := by positivity
  field_simp [hne1, hne2]
  ring

private lemma sum_rankProbPsi_diag_Icc {N H : ℕ} (hN : 1 ≤ N) (hNH : N ≤ H) :
    (∑ M ∈ Finset.Icc N H, rankProbPsi (M - 1) N (N - 1) * (1 / 2)) = rankProbPsi H N N := by
  have hshift :
      (∑ M ∈ Finset.Icc N H, rankProbPsi (M - 1) N (N - 1) * (1 / 2)) =
        ∑ k ∈ Finset.Ico (N - 1) H, (rankProbPsi (k + 1) N N - rankProbPsi k N N) := by
    refine Finset.sum_bij (fun M _ ↦ M - 1)
      (fun M hM ↦ Finset.mem_Ico.mpr (by
        have := Finset.mem_Icc.mp hM
        omega))
      (fun M₁ hM₁ M₂ hM₂ hEq ↦ by
        have h1 := (Finset.mem_Icc.mp hM₁).1
        have h2 := (Finset.mem_Icc.mp hM₂).1
        omega)
      (fun k hk ↦ ⟨k + 1, Finset.mem_Icc.mpr (by
        have := Finset.mem_Ico.mp hk
        omega), Nat.add_sub_cancel k 1⟩)
      (fun M _ ↦ by
        rw [rankProbPsi_succ_diag hN (M - 1)]
        ring)
  have h0 : rankProbPsi (N - 1) N N = 0 := by
    rw [rankProbPsi_def, rankCountPhi_eq_zero_of_lt_left (by omega : N - 1 < N), mul_zero]
  rw [hshift, Finset.sum_Ico_sub (fun k ↦ rankProbPsi k N N) (by omega), h0, sub_zero]

private lemma tendsto_rankProbPsi_diag (N : ℕ) :
    Tendsto (fun H : ℕ ↦ rankProbPsi H N N) atTop (𝓝 1) := by
  have heq : ∀ H : ℕ, N ≤ H →
      rankProbPsi H N N = ∏ i ∈ Finset.range N, (1 - (2 : ℝ) ^ i * ((1 / 2 : ℝ) ^ H)) := by
    intro H hNH
    rw [rankProbPsi_def, rankCountPhi_def, ← Finset.prod_div_distrib]
    have hmul :
        (∏ i ∈ Finset.range N, (((2 : ℝ) ^ H - (2 : ℝ) ^ i) * ((2 : ℝ) ^ N - (2 : ℝ) ^ i) /
          ((2 : ℝ) ^ N - (2 : ℝ) ^ i))) =
        ∏ i ∈ Finset.range N, ((2 : ℝ) ^ H - (2 : ℝ) ^ i) := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hne : (2 : ℝ) ^ N - (2 : ℝ) ^ i ≠ 0 :=
        (sub_pos.mpr (pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2)
          (Finset.mem_range.mp hi))).ne'
      exact mul_div_cancel_right₀ _ hne
    have hpow_prod : ((2 : ℝ) ^ (H * N))⁻¹ = ∏ _i ∈ Finset.range N, ((2 : ℝ) ^ H)⁻¹ := by
      rw [Finset.prod_const, Finset.card_range, inv_pow, ← pow_mul]
    rw [hmul, hpow_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [one_div, inv_pow, mul_sub, inv_mul_cancel₀ (by positivity), mul_comm ((2 : ℝ) ^ H)⁻¹]
  have hlim : Tendsto (fun H : ℕ ↦
      ∏ i ∈ Finset.range N, (1 - (2 : ℝ) ^ i * ((1 / 2 : ℝ) ^ H))) atTop (𝓝 1) := by
    have hprod := tendsto_finset_prod_atTop (Finset.range N)
      (fun i (H : ℕ) ↦ 1 - (2 : ℝ) ^ i * ((1 / 2 : ℝ) ^ H))
      (fun _ ↦ (1 : ℝ))
      fun i _ ↦ by
        have h1 : Tendsto (fun H : ℕ ↦ 1 - (2 : ℝ) ^ i * ((1 / 2 : ℝ) ^ H)) atTop
            (𝓝 (1 - (2 : ℝ) ^ i * 0)) :=
          tendsto_const_nhds.sub (tendsto_const_nhds.mul
            (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)))
        simpa using h1
    simpa using hprod
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop N] with H hNH
  exact (heq H hNH).symm

private lemma binom_prefix_diff {H m : ℕ} (hmH : m + 1 ≤ H) (pB : ℝ) :
    (∑ k ∈ Finset.range (m + 1), (H.choose k : ℝ) * pB ^ k * (1 - pB) ^ (H - k)) -
      (∑ k ∈ Finset.range (m + 1), ((H + 1).choose k : ℝ) * pB ^ k * (1 - pB) ^ (H + 1 - k)) =
    (H.choose m : ℝ) * pB ^ m * (1 - pB) ^ (H - m) * pB := by
  induction m with
  | zero =>
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero]
    rw [pow_succ (1 - pB) H]
    ring
  | succ m' ih =>
    rw [Finset.sum_range_succ (n := m' + 1), Finset.sum_range_succ (n := m' + 1)]
    have hm'H : m' + 1 ≤ H := Nat.le_of_succ_le hmH
    have hchoose : (((H + 1).choose (m' + 1) : ℕ) : ℝ) =
        (H.choose (m' + 1) : ℝ) + (H.choose m' : ℝ) := by
      have hc : (H + 1).choose (m' + 1) = H.choose (m' + 1) + H.choose m' := by
        rw [Nat.choose_succ_succ, Nat.add_comm]
      exact_mod_cast hc
    have hsub : H + 1 - (m' + 1) = H - m' := by omega
    have hsub2 : H - m' = (H - (m' + 1)) + 1 := by omega
    have hih := ih hm'H
    rw [hchoose, hsub]
    calc
      ((∑ k ∈ Finset.range (m' + 1), (H.choose k : ℝ) * pB ^ k * (1 - pB) ^ (H - k)) +
          (H.choose (m' + 1) : ℝ) * pB ^ (m' + 1) * (1 - pB) ^ (H - (m' + 1))) -
        ((∑ k ∈ Finset.range (m' + 1),
            ((H + 1).choose k : ℝ) * pB ^ k * (1 - pB) ^ (H + 1 - k)) +
          ((H.choose (m' + 1) : ℝ) + (H.choose m' : ℝ)) * pB ^ (m' + 1) *
            (1 - pB) ^ (H - m'))
        = ((∑ k ∈ Finset.range (m' + 1), (H.choose k : ℝ) * pB ^ k * (1 - pB) ^ (H - k)) -
            (∑ k ∈ Finset.range (m' + 1),
              ((H + 1).choose k : ℝ) * pB ^ k * (1 - pB) ^ (H + 1 - k))) +
          (H.choose (m' + 1) : ℝ) * pB ^ (m' + 1) * (1 - pB) ^ (H - (m' + 1)) -
          ((H.choose (m' + 1) : ℝ) + (H.choose m' : ℝ)) * pB ^ (m' + 1) *
            (1 - pB) ^ (H - m') := by ring
      _ = (H.choose m' : ℝ) * pB ^ m' * (1 - pB) ^ (H - m') * pB +
            (H.choose (m' + 1) : ℝ) * pB ^ (m' + 1) * (1 - pB) ^ (H - (m' + 1)) -
            ((H.choose (m' + 1) : ℝ) + (H.choose m' : ℝ)) * pB ^ (m' + 1) *
              (1 - pB) ^ (H - m') := by rw [hih]
      _ = (H.choose (m' + 1) : ℝ) * pB ^ (m' + 1) * (1 - pB) ^ (H - (m' + 1)) * pB := by
            rw [pow_succ pB m', hsub2, pow_succ (1 - pB) (H - (m' + 1))]
            ring

private lemma sum_negBinom_Icc {M H : ℕ} (hM : 1 ≤ M) (hMH : M ≤ H) (pB : ℝ) :
    (∑ T ∈ Finset.Icc M H,
        ((T - 1).choose (M - 1) : ℝ) * pB ^ (M - 1) * (1 - pB) ^ (T - M) * pB) =
      1 - ∑ k ∈ Finset.range M, (H.choose k : ℝ) * pB ^ k * (1 - pB) ^ (H - k) := by
  induction H, hMH using Nat.le_induction with
  | base =>
    rw [Finset.Icc_self, Finset.sum_singleton]
    have hbin : ∑ k ∈ Finset.range (M + 1),
        (M.choose k : ℝ) * pB ^ k * (1 - pB) ^ (M - k) = 1 := sum_binom_eq_one M pB
    rw [Finset.sum_range_succ] at hbin
    simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, mul_one, one_mul] at hbin ⊢
    have hpB_eq : pB ^ (M - 1) * pB = pB ^ M := by
      conv_rhs => rw [← Nat.sub_add_cancel hM, pow_succ]
    linarith [hpB_eq]
  | succ H hMH ih =>
    have hIcc : Finset.Icc M (H + 1) = insert (H + 1) (Finset.Icc M H) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert (by simp), ih]
    have hM_eq : (M - 1) + 1 = M := Nat.sub_add_cancel hM
    have hMH' : (M - 1) + 1 ≤ H := by omega
    have hdiff := binom_prefix_diff hMH' pB
    rw [hM_eq] at hdiff
    have hsub : H - (M - 1) = H + 1 - M := by omega
    rw [hsub] at hdiff
    simp only [Nat.add_sub_cancel]
    linarith

private lemma tendsto_binom_prefix_zero (M₀ : ℕ) {pB : ℝ} (hpB : pB ∈ Set.Ioc 0 1) :
    Tendsto (fun H : ℕ ↦ ∑ k ∈ Finset.range M₀,
        (H.choose k : ℝ) * pB ^ k * (1 - pB) ^ (H - k)) atTop (𝓝 0) := by
  have hzero : (0 : ℝ) = ∑ _k ∈ Finset.range M₀, (0 : ℝ) := by simp
  rw [hzero]
  refine tendsto_finset_sum_atTop (Finset.range M₀)
    (fun k (H : ℕ) ↦ (H.choose k : ℝ) * pB ^ k * (1 - pB) ^ (H - k))
    (fun _ ↦ (0 : ℝ)) fun k _ ↦ ?_
  by_cases hpB1 : pB = 1
  · subst hpB1
    refine tendsto_atTop_of_eventually_const (i₀ := k + 1) fun H hH ↦ ?_
    have hsub : H - k ≠ 0 := by omega
    simp [sub_self, zero_pow hsub]
  · have hpB_lt : pB < 1 := lt_of_le_of_ne hpB.2 hpB1
    have h1pB_pos : 0 < 1 - pB := sub_pos.mpr hpB_lt
    have h1pB_lt : 1 - pB < 1 := by linarith [hpB.1]
    have habs : |1 - pB| < 1 := by
      rw [abs_of_pos h1pB_pos]
      exact h1pB_lt
    have hdom : Tendsto (fun H : ℕ ↦
        (pB ^ k * ((1 - pB) ^ k)⁻¹) * ((H : ℝ) ^ k * (1 - pB) ^ H)) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul
        (tendsto_pow_const_mul_const_pow_of_abs_lt_one k habs)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom ?_ ?_
    · filter_upwards with H
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hpB.1.le _))
        (pow_nonneg h1pB_pos.le _)
    · filter_upwards [Filter.eventually_ge_atTop k] with H hkH
      have hchoose : (H.choose k : ℝ) ≤ (H : ℝ) ^ k := by
        exact_mod_cast Nat.choose_le_pow H k
      have hpow_split : (1 - pB) ^ (H - k) = ((1 - pB) ^ k)⁻¹ * (1 - pB) ^ H := by
        have hmul : (1 - pB) ^ k * (1 - pB) ^ (H - k) = (1 - pB) ^ H := by
          rw [← pow_add, Nat.add_sub_of_le hkH]
        rw [← hmul, inv_mul_cancel_left₀ (pow_ne_zero k h1pB_pos.ne')]
      rw [hpow_split]
      calc (H.choose k : ℝ) * pB ^ k * (((1 - pB) ^ k)⁻¹ * (1 - pB) ^ H)
          = (H.choose k : ℝ) * (pB ^ k * ((1 - pB) ^ k)⁻¹ * (1 - pB) ^ H) := by ring
        _ ≤ (H : ℝ) ^ k * (pB ^ k * ((1 - pB) ^ k)⁻¹ * (1 - pB) ^ H) := by
            refine mul_le_mul_of_nonneg_right hchoose ?_
            exact mul_nonneg (mul_nonneg (pow_nonneg hpB.1.le _)
              (inv_nonneg.mpr (pow_nonneg h1pB_pos.le _))) (pow_nonneg h1pB_pos.le _)
        _ = (pB ^ k * ((1 - pB) ^ k)⁻¹) * ((H : ℝ) ^ k * (1 - pB) ^ H) := by ring

private lemma partialSum_bobJointRankPmf {N H : ℕ} (hN : 1 ≤ N) (hNH : N ≤ H) (pB : ℝ) :
    (∑ T ∈ Finset.range (H + 1), ∑ M ∈ Finset.Icc N T, bobJointRankPmf N pB T M) =
      rankProbPsi H N N -
        ∑ M ∈ Finset.Icc N H, (rankProbPsi (M - 1) N (N - 1) * (1 / 2)) *
          ∑ k ∈ Finset.range M, (H.choose k : ℝ) * pB ^ k * (1 - pB) ^ (H - k) := by
  have hrange :
      (∑ T ∈ Finset.range (H + 1), ∑ M ∈ Finset.Icc N T, bobJointRankPmf N pB T M) =
        ∑ T ∈ Finset.Icc N H, ∑ M ∈ Finset.Icc N T, bobJointRankPmf N pB T M := by
    have hsub : Finset.Icc N H ⊆ Finset.range (H + 1) := by
      intro T hT
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hT).2)
    rw [← Finset.sum_subset hsub]
    intro T hT hTnot
    have hTN : T < N := by
      simp only [Finset.mem_range, Finset.mem_Icc, not_and_or, not_le] at hT hTnot
      omega
    rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
  rw [hrange]
  have hswap :
      (∑ T ∈ Finset.Icc N H, ∑ M ∈ Finset.Icc N T, bobJointRankPmf N pB T M) =
        ∑ M ∈ Finset.Icc N H, ∑ T ∈ Finset.Icc M H, bobJointRankPmf N pB T M := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun x _ ↦ ⟨x.2, x.1⟩)
      (fun x hx ↦ by
        simp only [Finset.mem_sigma, Finset.mem_Icc] at hx ⊢
        omega)
      (fun x₁ _ x₂ _ hEq ↦ by
        cases x₁; cases x₂
        simp only [Sigma.mk.injEq] at hEq
        obtain ⟨rfl, rfl⟩ := hEq
        rfl)
      (fun y hy ↦ ⟨⟨y.2, y.1⟩, by
        simp only [Finset.mem_sigma, Finset.mem_Icc] at hy ⊢
        omega, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hswap]
  have hinner : ∀ M ∈ Finset.Icc N H,
      (∑ T ∈ Finset.Icc M H, bobJointRankPmf N pB T M) =
        (rankProbPsi (M - 1) N (N - 1) * (1 / 2)) *
          (1 - ∑ k ∈ Finset.range M, (H.choose k : ℝ) * pB ^ k * (1 - pB) ^ (H - k)) := by
    intro M hM
    obtain ⟨hNM, hMH⟩ := Finset.mem_Icc.mp hM
    have hM1 : 1 ≤ M := le_trans hN hNM
    calc
      ∑ T ∈ Finset.Icc M H, bobJointRankPmf N pB T M
        = ∑ T ∈ Finset.Icc M H, (rankProbPsi (M - 1) N (N - 1) * (1 / 2)) *
            (((T - 1).choose (M - 1) : ℝ) * pB ^ (M - 1) * (1 - pB) ^ (T - M) * pB) := by
          refine Finset.sum_congr rfl fun T _ ↦ ?_
          rw [bobJointRankPmf_def]
          ring
      _ = (rankProbPsi (M - 1) N (N - 1) * (1 / 2)) *
            ∑ T ∈ Finset.Icc M H,
              (((T - 1).choose (M - 1) : ℝ) * pB ^ (M - 1) * (1 - pB) ^ (T - M) * pB) := by
          rw [← Finset.mul_sum]
      _ = (rankProbPsi (M - 1) N (N - 1) * (1 / 2)) *
            (1 - ∑ k ∈ Finset.range M, (H.choose k : ℝ) * pB ^ k * (1 - pB) ^ (H - k)) := by
          rw [sum_negBinom_Icc hM1 hMH pB]
  rw [Finset.sum_congr rfl hinner]
  simp_rw [mul_sub, mul_one]
  rw [Finset.sum_sub_distrib, sum_rankProbPsi_diag_Icc hN hNH]

/-- Exact probability normalization of Bob's joint full-rank decoding-time PMF for $1 \le N$ and
$P_{\mathrm{B}} \in (0, 1]$:
$\sum_{T=0}^\infty \sum_{M=N}^T f_{\mathrm{B}, M}^{\mathrm{exact}}(T, M) = 1$. -/
theorem hasSum_bobJointRankPmf {N : ℕ} (hN : 1 ≤ N) {pB : ℝ} (hpB : pB ∈ Set.Ioc 0 1) :
    HasSum (fun T : ℕ ↦ ∑ M ∈ Finset.Icc N T, bobJointRankPmf N pB T M) 1 := by
  have hpB_Icc : pB ∈ Set.Icc 0 1 := ⟨hpB.1.le, hpB.2⟩
  refine (hasSum_iff_tendsto_nat_of_nonneg (fun T ↦ Finset.sum_nonneg fun M _ ↦
    bobJointRankPmf_nonneg_of_Icc hpB_Icc) 1).mpr ?_
  rw [← tendsto_add_atTop_iff_nat 1]
  have hrem_tendsto : Tendsto (fun H : ℕ ↦
      ∑ M ∈ Finset.Icc N H, (rankProbPsi (M - 1) N (N - 1) * (1 / 2)) *
        ∑ k ∈ Finset.range M, (H.choose k : ℝ) * pB ^ k * (1 - pB) ^ (H - k)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hdiag := Metric.tendsto_atTop.mp (tendsto_rankProbPsi_diag N) (ε / 2) (half_pos hε)
    rcases hdiag with ⟨M₁, hM₁⟩
    let M₀ := max N M₁
    have hbin := Metric.tendsto_atTop.mp (tendsto_binom_prefix_zero M₀ hpB) (ε / 2) (half_pos hε)
    rcases hbin with ⟨H₁, hH₁⟩
    refine ⟨max M₀ H₁, fun H hH ↦ ?_⟩
    have hM₀H : M₀ ≤ H := le_trans (le_max_left _ _) hH
    have hNM₀ : N ≤ M₀ := le_max_left _ _
    have hNH : N ≤ H := le_trans hNM₀ hM₀H
    have hM₁M₀ : M₁ ≤ M₀ := le_max_right _ _
    have hsplit : Finset.Icc N H = Finset.Icc N M₀ ∪ Finset.Ioc M₀ H := by
      ext M
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
      omega
    have hdisj : Disjoint (Finset.Icc N M₀) (Finset.Ioc M₀ H) := by
      rw [Finset.disjoint_left]
      intro M hM1 hM2
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at hM1 hM2
      omega
    have hrem_nonneg : 0 ≤ ∑ M ∈ Finset.Icc N H, (rankProbPsi (M - 1) N (N - 1) * (1 / 2)) *
        ∑ k ∈ Finset.range M, (H.choose k : ℝ) * pB ^ k * (1 - pB) ^ (H - k) := by
      refine Finset.sum_nonneg fun M _ ↦ mul_nonneg
        (by positivity [rankProbPsi_nonneg (M - 1) N (N - 1)])
        (Finset.sum_nonneg fun k _ ↦ binomTerm_nonneg hpB_Icc H k)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hrem_nonneg, hsplit, Finset.sum_union hdisj]
    have hpart1 :
        (∑ M ∈ Finset.Icc N M₀, (rankProbPsi (M - 1) N (N - 1) * (1 / 2)) *
          ∑ k ∈ Finset.range M, (H.choose k : ℝ) * pB ^ k * (1 - pB) ^ (H - k)) < ε / 2 := by
      have hle1 :
          (∑ M ∈ Finset.Icc N M₀, (rankProbPsi (M - 1) N (N - 1) * (1 / 2)) *
            ∑ k ∈ Finset.range M, (H.choose k : ℝ) * pB ^ k * (1 - pB) ^ (H - k)) ≤
          (∑ M ∈ Finset.Icc N M₀, rankProbPsi (M - 1) N (N - 1) * (1 / 2)) *
            ∑ k ∈ Finset.range M₀, (H.choose k : ℝ) * pB ^ k * (1 - pB) ^ (H - k) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun M hM ↦ ?_
        refine mul_le_mul_of_nonneg_left ?_
          (by positivity [rankProbPsi_nonneg (M - 1) N (N - 1)])
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (Finset.mem_Icc.mp hM).2)
          (fun k _ _ ↦ binomTerm_nonneg hpB_Icc H k)
      have hsum_le1 : ∑ M ∈ Finset.Icc N M₀, rankProbPsi (M - 1) N (N - 1) * (1 / 2) ≤ 1 := by
        rw [sum_rankProbPsi_diag_Icc hN hNM₀]
        exact rankProbPsi_le_one M₀ N N
      have hbin_nonneg : 0 ≤ ∑ k ∈ Finset.range M₀,
          (H.choose k : ℝ) * pB ^ k * (1 - pB) ^ (H - k) :=
        Finset.sum_nonneg fun k _ ↦ binomTerm_nonneg hpB_Icc H k
      have hbin_lt := hH₁ H (le_trans (le_max_right _ _) hH)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hbin_nonneg] at hbin_lt
      exact (hle1.trans (mul_le_of_le_one_left hbin_nonneg hsum_le1)).trans_lt hbin_lt
    have hpart2 :
        (∑ M ∈ Finset.Ioc M₀ H, (rankProbPsi (M - 1) N (N - 1) * (1 / 2)) *
          ∑ k ∈ Finset.range M, (H.choose k : ℝ) * pB ^ k * (1 - pB) ^ (H - k)) < ε / 2 := by
      have hle2 :
          (∑ M ∈ Finset.Ioc M₀ H, (rankProbPsi (M - 1) N (N - 1) * (1 / 2)) *
            ∑ k ∈ Finset.range M, (H.choose k : ℝ) * pB ^ k * (1 - pB) ^ (H - k)) ≤
          ∑ M ∈ Finset.Ioc M₀ H, rankProbPsi (M - 1) N (N - 1) * (1 / 2) := by
        refine Finset.sum_le_sum fun M _ ↦ ?_
        refine mul_le_of_le_one_right (by positivity [rankProbPsi_nonneg (M - 1) N (N - 1)]) ?_
        calc
          ∑ k ∈ Finset.range M, (H.choose k : ℝ) * pB ^ k * (1 - pB) ^ (H - k)
            ≤ ∑ k ∈ Finset.range (H + 1), (H.choose k : ℝ) * pB ^ k * (1 - pB) ^ (H - k) :=
              Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.range_mono (by
                  have := (Finset.mem_Ioc.mp ‹_›).2
                  omega))
                (fun k _ _ ↦ binomTerm_nonneg hpB_Icc H k)
          _ = 1 := sum_binom_eq_one H pB
      have hdiff_eq :
          (∑ M ∈ Finset.Ioc M₀ H, rankProbPsi (M - 1) N (N - 1) * (1 / 2)) =
            rankProbPsi H N N - rankProbPsi M₀ N N := by
        have h1 := sum_rankProbPsi_diag_Icc hN hNH
        have h2 := sum_rankProbPsi_diag_Icc hN hNM₀
        have hsplit2 : Finset.Icc N H = Finset.Icc N M₀ ∪ Finset.Ioc M₀ H := hsplit
        rw [hsplit2, Finset.sum_union hdisj, h2] at h1
        linarith
      have hdiag_lt := hM₁ M₀ hM₁M₀
      rw [Real.dist_eq, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr (rankProbPsi_le_one M₀ N N))] at hdiag_lt
      have hpsiH : rankProbPsi H N N ≤ 1 := rankProbPsi_le_one H N N
      linarith
    linarith
  have hsub_tendsto : Tendsto (fun H : ℕ ↦ rankProbPsi H N N -
      ∑ M ∈ Finset.Icc N H, (rankProbPsi (M - 1) N (N - 1) * (1 / 2)) *
        ∑ k ∈ Finset.range M, (H.choose k : ℝ) * pB ^ k * (1 - pB) ^ (H - k)) atTop (𝓝 1) := by
    simpa using (tendsto_rankProbPsi_diag N).sub hrem_tendsto
  refine hsub_tendsto.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop N] with H hNH
  exact (partialSum_bobJointRankPmf hN hNH pB).symm

end UnconditionalSeriesBounds

/-! ### 3. Rank-Hitting Series and First-Moment Coupon-Collector Identity -/

section RankHittingExpectation

open scoped ENNReal

/-- Single-step full-rank hitting probability $\Psi(M - 1, N, N - 1) \cdot \frac{1}{2}$ at
packet reception $M \ge N$ (and $0$ for $M < N$). -/
def rankProbDiagStep (N M : ℕ) : ℝ :=
  if N ≤ M then rankProbPsi (M - 1) N (N - 1) * (1 / 2) else 0

/-- Definitional unfolding of `rankProbDiagStep`. -/
theorem rankProbDiagStep_def (N M : ℕ) :
    rankProbDiagStep N M =
      if N ≤ M then rankProbPsi (M - 1) N (N - 1) * (1 / 2) else 0 := (rfl)

/-- Nonnegativity of `rankProbDiagStep N M` for all $N, M \in \mathbb{N}$. -/
theorem rankProbDiagStep_nonneg (N M : ℕ) : 0 ≤ rankProbDiagStep N M := by
  rw [rankProbDiagStep_def]
  split_ifs
  · exact mul_nonneg (rankProbPsi_nonneg _ _ _) (by norm_num)
  · exact le_rfl

/-- Vanishing of `rankProbDiagStep N M` for $M < N$. -/
@[simp, grind =] theorem rankProbDiagStep_of_lt {N M : ℕ} (h : M < N) :
    rankProbDiagStep N M = 0 := by
  simp [rankProbDiagStep_def, Nat.not_le.mpr h]

/-- Evaluation of `rankProbDiagStep N M` for $N \le M$. -/
@[simp, grind =] theorem rankProbDiagStep_of_le {N M : ℕ} (h : N ≤ M) :
    rankProbDiagStep N M = rankProbPsi (M - 1) N (N - 1) * (1 / 2) := by
  simp [rankProbDiagStep_def, h]

/-- Matrix-rank step recurrence at rank $0$:
$\Psi(H + 1, N, 0) = 2^{-N} \Psi(H, N, 0)$. -/
theorem rankProbPsi_succ_left_zero (H N : ℕ) :
    rankProbPsi (H + 1) N 0 = ((2 : ℝ) ^ N)⁻¹ * rankProbPsi H N 0 := by
  rw [rankProbPsi_def, rankProbPsi_def, rankCountPhi_eq_rankCount, rankCountPhi_eq_rankCount,
    Matrix.rankCount_succ_left_zero, Matrix.rankCount_zero_rank, Nat.cast_one, mul_one, mul_one,
    Nat.add_mul, Nat.one_mul, pow_add, mul_inv, mul_comm ((2 : ℝ) ^ (H * N))⁻¹]

/-- Matrix-rank step recurrence at rank $k + 1$:
$\Psi(H + 1, N, k + 1) = \frac{2^{k+1}}{2^N} \Psi(H, N, k + 1) +
\frac{2^N - 2^k}{2^N} \Psi(H, N, k)$. -/
theorem rankProbPsi_succ_left_succ (H N k : ℕ) :
    rankProbPsi (H + 1) N (k + 1) =
      ((2 : ℝ) ^ (k + 1) / (2 : ℝ) ^ N) * rankProbPsi H N (k + 1) +
        (((2 : ℝ) ^ N - (2 : ℝ) ^ k) / (2 : ℝ) ^ N) * rankProbPsi H N k := by
  by_cases hk : k ≤ N
  · have hle : 2 ^ k ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) hk
    have hrec := Matrix.rankCount_succ_left_succ 2 H N k
    have hrecR : (Matrix.rankCount 2 (H + 1) N (k + 1) : ℝ) =
        (2 : ℝ) ^ (k + 1) * (Matrix.rankCount 2 H N (k + 1) : ℝ) +
          ((2 : ℝ) ^ N - (2 : ℝ) ^ k) * (Matrix.rankCount 2 H N k : ℝ) := by
      have hcast : ((Matrix.rankCount 2 (H + 1) N (k + 1) : ℕ) : ℝ) =
          ((2 ^ (k + 1) * Matrix.rankCount 2 H N (k + 1) +
            (2 ^ N - 2 ^ k) * Matrix.rankCount 2 H N k : ℕ) : ℝ) :=
        congrArg Nat.cast hrec
      push_cast [Nat.cast_sub hle] at hcast
      exact hcast
    rw [rankProbPsi_def, rankProbPsi_def, rankProbPsi_def, rankCountPhi_eq_rankCount,
      rankCountPhi_eq_rankCount, rankCountPhi_eq_rankCount, hrecR, Nat.add_mul, Nat.one_mul,
      pow_add, mul_inv]
    have hne1 : (2 : ℝ) ^ N ≠ 0 := by positivity
    have hne2 : (2 : ℝ) ^ (H * N) ≠ 0 := by positivity
    field_simp [hne1, hne2]
  · have hNk : N < k := Nat.lt_of_not_ge hk
    have hNk1 : N < k + 1 := Nat.lt_succ_of_lt hNk
    simp [rankProbPsi_def, rankCountPhi_eq_zero_of_lt_right hNk1,
      rankCountPhi_eq_zero_of_lt_right hNk]

private lemma sum_rankProbPsi_telescoping_zero (N Hmax : ℕ) :
    (1 - ((2 : ℝ) ^ N)⁻¹) * (∑ H ∈ Finset.range Hmax, rankProbPsi H N 0) +
      rankProbPsi Hmax N 0 = 1 := by
  have h1 := Finset.sum_range_succ' (fun H ↦ rankProbPsi H N 0) Hmax
  have h2 := Finset.sum_range_succ (fun H ↦ rankProbPsi H N 0) Hmax
  have hrec :
      (∑ H ∈ Finset.range Hmax, rankProbPsi (H + 1) N 0) =
        ((2 : ℝ) ^ N)⁻¹ * ∑ H ∈ Finset.range Hmax, rankProbPsi H N 0 := by
    simp_rw [rankProbPsi_succ_left_zero, ← Finset.mul_sum]
  rw [hrec, rankProbPsi_zero_left_zero] at h1
  linarith

private lemma sum_rankProbPsi_telescoping_succ (N k Hmax : ℕ) :
    (1 - (2 : ℝ) ^ (k + 1) / (2 : ℝ) ^ N) *
        (∑ H ∈ Finset.range Hmax, rankProbPsi H N (k + 1)) +
      rankProbPsi Hmax N (k + 1) =
    (1 - (2 : ℝ) ^ k / (2 : ℝ) ^ N) * ∑ H ∈ Finset.range Hmax, rankProbPsi H N k := by
  have h0 : rankProbPsi 0 N (k + 1) = 0 := by
    rw [rankProbPsi_def, rankCountPhi_eq_zero_of_lt_left (Nat.succ_pos k), mul_zero]
  have h1 := Finset.sum_range_succ' (fun H ↦ rankProbPsi H N (k + 1)) Hmax
  have h2 := Finset.sum_range_succ (fun H ↦ rankProbPsi H N (k + 1)) Hmax
  have hrec :
      (∑ H ∈ Finset.range Hmax, rankProbPsi (H + 1) N (k + 1)) =
        ((2 : ℝ) ^ (k + 1) / (2 : ℝ) ^ N) *
          (∑ H ∈ Finset.range Hmax, rankProbPsi H N (k + 1)) +
        (((2 : ℝ) ^ N - (2 : ℝ) ^ k) / (2 : ℝ) ^ N) *
          (∑ H ∈ Finset.range Hmax, rankProbPsi H N k) := by
    simp_rw [rankProbPsi_succ_left_succ, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hcoef : ((2 : ℝ) ^ N - (2 : ℝ) ^ k) / (2 : ℝ) ^ N = 1 - (2 : ℝ) ^ k / (2 : ℝ) ^ N := by
    rw [sub_div, div_self (by positivity)]
  rw [h0, add_zero, hrec, hcoef] at h1
  linarith

private lemma summable_and_tsum_rankProbPsi_lt (N r : ℕ) (hr : r < N) :
    Summable (fun H : ℕ ↦ rankProbPsi H N r) ∧
      (1 - (2 : ℝ) ^ r / (2 : ℝ) ^ N) * (∑' H : ℕ, rankProbPsi H N r) = 1 := by
  induction r with
  | zero =>
    have hN : 1 ≤ N := hr
    have hpow : (1 : ℝ) < (2 : ℝ) ^ N := by
      have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ N := by
        simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hN
      linarith
    have hc_pos : 0 < 1 - ((2 : ℝ) ^ N)⁻¹ := by
      have : ((2 : ℝ) ^ N)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hpow
      linarith
    have hbound : ∀ Hmax : ℕ,
        ∑ H ∈ Finset.range Hmax, rankProbPsi H N 0 ≤ 1 / (1 - ((2 : ℝ) ^ N)⁻¹) := by
      intro Hmax
      have htel := sum_rankProbPsi_telescoping_zero N Hmax
      refine (le_div_iff₀ hc_pos).mpr ?_
      linarith [rankProbPsi_nonneg Hmax N 0]
    have hs : Summable (fun H : ℕ ↦ rankProbPsi H N 0) :=
      summable_of_sum_range_le (fun H ↦ rankProbPsi_nonneg H N 0) hbound
    have hlim :
        Tendsto (fun Hmax : ℕ ↦
            (1 - ((2 : ℝ) ^ N)⁻¹) * (∑ H ∈ Finset.range Hmax, rankProbPsi H N 0) +
              rankProbPsi Hmax N 0)
          atTop (𝓝 ((1 - ((2 : ℝ) ^ N)⁻¹) * (∑' H : ℕ, rankProbPsi H N 0) + 0)) :=
      (tendsto_const_nhds.mul hs.hasSum.tendsto_sum_nat).add hs.tendsto_atTop_zero
    have heq : (1 - ((2 : ℝ) ^ N)⁻¹) * (∑' H : ℕ, rankProbPsi H N 0) + 0 = 1 :=
      tendsto_nhds_unique (hlim.congr fun Hmax ↦ sum_rankProbPsi_telescoping_zero N Hmax)
        tendsto_const_nhds
    refine ⟨hs, ?_⟩
    simpa [one_div] using heq
  | succ k ih =>
    obtain ⟨hs_k, heq_k⟩ := ih (Nat.lt_of_succ_lt hr)
    have hpow_lt : (2 : ℝ) ^ (k + 1) < (2 : ℝ) ^ N :=
      pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) hr
    have hc_pos : 0 < 1 - (2 : ℝ) ^ (k + 1) / (2 : ℝ) ^ N := by
      have hdiv_lt : (2 : ℝ) ^ (k + 1) / (2 : ℝ) ^ N < 1 :=
        (div_lt_one (by positivity)).mpr hpow_lt
      linarith
    have hk_le : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ N :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.lt_of_succ_lt hr).le
    have hck_nonneg : 0 ≤ 1 - (2 : ℝ) ^ k / (2 : ℝ) ^ N := by
      have hdiv_le : (2 : ℝ) ^ k / (2 : ℝ) ^ N ≤ 1 := (div_le_one (by positivity)).mpr hk_le
      linarith
    have hbound : ∀ Hmax : ℕ,
        ∑ H ∈ Finset.range Hmax, rankProbPsi H N (k + 1) ≤
          1 / (1 - (2 : ℝ) ^ (k + 1) / (2 : ℝ) ^ N) := by
      intro Hmax
      have htel := sum_rankProbPsi_telescoping_succ N k Hmax
      have hsum_le : ∑ H ∈ Finset.range Hmax, rankProbPsi H N k ≤
          ∑' H : ℕ, rankProbPsi H N k :=
        hs_k.sum_le_tsum (Finset.range Hmax) fun H _ ↦ rankProbPsi_nonneg H N k
      have hrhs_le : (1 - (2 : ℝ) ^ k / (2 : ℝ) ^ N) *
          (∑ H ∈ Finset.range Hmax, rankProbPsi H N k) ≤ 1 := by
        calc
          (1 - (2 : ℝ) ^ k / (2 : ℝ) ^ N) * (∑ H ∈ Finset.range Hmax, rankProbPsi H N k)
            ≤ (1 - (2 : ℝ) ^ k / (2 : ℝ) ^ N) * (∑' H : ℕ, rankProbPsi H N k) :=
              mul_le_mul_of_nonneg_left hsum_le hck_nonneg
          _ = 1 := heq_k
      refine (le_div_iff₀ hc_pos).mpr ?_
      linarith [rankProbPsi_nonneg Hmax N (k + 1)]
    have hs : Summable (fun H : ℕ ↦ rankProbPsi H N (k + 1)) :=
      summable_of_sum_range_le (fun H ↦ rankProbPsi_nonneg H N (k + 1)) hbound
    have hlimL :
        Tendsto (fun Hmax : ℕ ↦
            (1 - (2 : ℝ) ^ (k + 1) / (2 : ℝ) ^ N) *
                (∑ H ∈ Finset.range Hmax, rankProbPsi H N (k + 1)) +
              rankProbPsi Hmax N (k + 1))
          atTop
          (𝓝 ((1 - (2 : ℝ) ^ (k + 1) / (2 : ℝ) ^ N) *
            (∑' H : ℕ, rankProbPsi H N (k + 1)) + 0)) :=
      (tendsto_const_nhds.mul hs.hasSum.tendsto_sum_nat).add hs.tendsto_atTop_zero
    have hlimR :
        Tendsto (fun Hmax : ℕ ↦
            (1 - (2 : ℝ) ^ k / (2 : ℝ) ^ N) * ∑ H ∈ Finset.range Hmax, rankProbPsi H N k)
          atTop (𝓝 1) := by
      have h :
          Tendsto (fun Hmax : ℕ ↦
              (1 - (2 : ℝ) ^ k / (2 : ℝ) ^ N) * ∑ H ∈ Finset.range Hmax, rankProbPsi H N k)
            atTop (𝓝 ((1 - (2 : ℝ) ^ k / (2 : ℝ) ^ N) * ∑' H : ℕ, rankProbPsi H N k)) :=
        tendsto_const_nhds.mul hs_k.hasSum.tendsto_sum_nat
      rwa [heq_k] at h
    have heq := tendsto_nhds_unique
      (hlimL.congr fun Hmax ↦ sum_rankProbPsi_telescoping_succ N k Hmax) hlimR
    refine ⟨hs, ?_⟩
    linarith

/-- Summability of the non-full-rank occupancy series $\sum_{H=0}^\infty \Psi(H, N, r)$
for every $r < N$. -/
theorem summable_rankProbPsi {N r : ℕ} (hr : r < N) :
    Summable (fun H : ℕ ↦ rankProbPsi H N r) :=
  (summable_and_tsum_rankProbPsi_lt N r hr).1

/-- Exact non-full-rank occupancy sum
$\sum_{H=0}^\infty \Psi(H, N, r) = \frac{2^N}{2^N - 2^r}$ for every $r < N$. -/
theorem tsum_rankProbPsi_lt {N r : ℕ} (hr : r < N) :
    ∑' H : ℕ, rankProbPsi H N r = (2 : ℝ) ^ N / ((2 : ℝ) ^ N - (2 : ℝ) ^ r) := by
  have heq := (summable_and_tsum_rankProbPsi_lt N r hr).2
  have hden : (2 : ℝ) ^ N - (2 : ℝ) ^ r ≠ 0 :=
    (sub_pos.mpr (pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) hr)).ne'
  have hc : 1 - (2 : ℝ) ^ r / (2 : ℝ) ^ N ≠ 0 := by
    rw [one_sub_div (by positivity)]
    exact div_ne_zero hden (by positivity)
  rw [← mul_right_inj' hc, heq, one_sub_div (by positivity)]
  field_simp [hden]

/-- Exact coupon-collector tail series identity
$\sum_{H=0}^\infty (1 - \Psi(H, N, N)) = N + \delta_N$ for every $N \in \mathbb{N}$. -/
theorem hasSum_one_sub_rankProbPsi_diag (N : ℕ) :
    HasSum (fun H : ℕ ↦ 1 - rankProbPsi H N N) ((N : ℝ) + erdosBorweinPartial N) := by
  have hterm : ∀ r ∈ Finset.range N,
      HasSum (fun H : ℕ ↦ rankProbPsi H N r) (1 + 1 / ((2 : ℝ) ^ (N - r) - 1)) := by
    intro r hr
    have hrN : r < N := Finset.mem_range.mp hr
    have hs := (summable_rankProbPsi hrN).hasSum
    rw [tsum_rankProbPsi_lt hrN] at hs
    have hsplit : (2 : ℝ) ^ N / ((2 : ℝ) ^ N - (2 : ℝ) ^ r) =
        1 + 1 / ((2 : ℝ) ^ (N - r) - 1) := by
      have h2N : (2 : ℝ) ^ N = (2 : ℝ) ^ (N - r) * (2 : ℝ) ^ r := by
        rw [← pow_add, Nat.sub_add_cancel hrN.le]
      have hsub_pos : (0 : ℝ) < (2 : ℝ) ^ (N - r) - 1 := by
        have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (N - r) := by
          simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 1 ≤ N - r)
        linarith
      rw [h2N]
      field_simp [hsub_pos.ne']
      ring
    rwa [hsplit] at hs
  have hsum := hasSum_sum hterm
  have hfun : ∀ H : ℕ, (1 - rankProbPsi H N N) = ∑ r ∈ Finset.range N, rankProbPsi H N r := by
    intro H
    have htot := sum_rankProbPsi_range_succ H N
    rw [Finset.sum_range_succ] at htot
    linarith
  have hval : (∑ r ∈ Finset.range N, (1 + 1 / ((2 : ℝ) ^ (N - r) - 1))) =
      (N : ℝ) + erdosBorweinPartial N := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      erdosBorweinPartial_def]
    congr 1
    refine Finset.sum_bij (fun r _ ↦ N - r)
      (fun r hr ↦ Finset.mem_Icc.mpr (by
        have := Finset.mem_range.mp hr
        omega))
      (fun r₁ hr₁ r₂ hr₂ hEq ↦ by
        have h1 := Finset.mem_range.mp hr₁
        have h2 := Finset.mem_range.mp hr₂
        omega)
      (fun k hk ↦ ⟨N - k, Finset.mem_range.mpr (by
        have := Finset.mem_Icc.mp hk
        omega), by
        have := Finset.mem_Icc.mp hk
        omega⟩)
      (fun _ _ ↦ rfl)
  rw [hval] at hsum
  exact hsum.congr_fun hfun

/-- Summability of the non-full-rank tail $H \mapsto 1 - \Psi(H, N, N)$ for every
$N \in \mathbb{N}$. -/
theorem summable_one_sub_rankProbPsi_diag (N : ℕ) :
    Summable (fun H : ℕ ↦ 1 - rankProbPsi H N N) :=
  (hasSum_one_sub_rankProbPsi_diag N).summable

private lemma sum_rankProbDiagStep_range_succ {N : ℕ} (hN : 1 ≤ N) (H : ℕ) :
    ∑ M ∈ Finset.range (H + 1), rankProbDiagStep N M = rankProbPsi H N N := by
  by_cases hNH : N ≤ H
  · have hsub : Finset.Icc N H ⊆ Finset.range (H + 1) := by
      intro M hM
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hM).2)
    have hsum :
        (∑ M ∈ Finset.range (H + 1), rankProbDiagStep N M) =
          ∑ M ∈ Finset.Icc N H, rankProbDiagStep N M := by
      rw [← Finset.sum_subset hsub]
      intro M hM hnot
      have hMN : M < N := by
        simp only [Finset.mem_range, Finset.mem_Icc, not_and_or, not_le] at hM hnot
        omega
      exact rankProbDiagStep_of_lt hMN
    rw [hsum]
    calc
      ∑ M ∈ Finset.Icc N H, rankProbDiagStep N M
        = ∑ M ∈ Finset.Icc N H, rankProbPsi (M - 1) N (N - 1) * (1 / 2) := by
          refine Finset.sum_congr rfl fun M hM ↦ ?_
          exact rankProbDiagStep_of_le (Finset.mem_Icc.mp hM).1
      _ = rankProbPsi H N N := sum_rankProbPsi_diag_Icc hN hNH
  · have hHN : H < N := Nat.lt_of_not_ge hNH
    have h0 : ∑ M ∈ Finset.range (H + 1), rankProbDiagStep N M = 0 := by
      refine Finset.sum_eq_zero fun M hM ↦ ?_
      exact rankProbDiagStep_of_lt
        (lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hM)) hHN)
    rw [h0, rankProbPsi_def, rankCountPhi_eq_zero_of_lt_left hHN, mul_zero]

/-- Unit normalization $\sum_{M=N}^\infty \Psi(M - 1, N, N - 1) \cdot \frac{1}{2} = 1$ for
every $1 \le N$. -/
theorem hasSum_rankProbPsi_diag_one {N : ℕ} (hN : 1 ≤ N) :
    HasSum (fun M : ℕ ↦ if N ≤ M then rankProbPsi (M - 1) N (N - 1) * (1 / 2) else 0) 1 := by
  have hstep : HasSum (rankProbDiagStep N) 1 := by
    refine (hasSum_iff_tendsto_nat_of_nonneg (rankProbDiagStep_nonneg N) 1).mpr ?_
    rw [← tendsto_add_atTop_iff_nat 1]
    exact (tendsto_rankProbPsi_diag N).congr fun H ↦ (sum_rankProbDiagStep_range_succ hN H).symm
  exact hstep.congr_fun fun M ↦ (rankProbDiagStep_def N M).symm

/-- Tail identity
$1 - \Psi(H, N, N) = \sum_{M = H + 1}^\infty \mathbf{1}_{N \le M} \Psi(M - 1, N, N - 1) / 2$
for every $1 \le N$ and $H \in \mathbb{N}$. -/
theorem one_sub_rankProbPsi_diag_eq_tsum {N : ℕ} (hN : 1 ≤ N) (H : ℕ) :
    1 - rankProbPsi H N N =
      ∑' M : ℕ, if H < M then (if N ≤ M then rankProbPsi (M - 1) N (N - 1) * (1 / 2) else 0)
        else 0 := by
  have hstep : HasSum (rankProbDiagStep N) 1 :=
    (hasSum_rankProbPsi_diag_one hN).congr_fun fun M ↦ rankProbDiagStep_def N M
  have hle_part : Summable (fun M : ℕ ↦ if M ≤ H then rankProbDiagStep N M else 0) :=
    (hasSum_sum_of_ne_finset_zero (s := Finset.range (H + 1)) fun M hM ↦ by
      have hMH : ¬ M ≤ H := by
        rw [Finset.mem_range, Nat.lt_succ_iff] at hM
        exact hM
      simp [hMH]).summable
  have hgt_part : Summable (fun M : ℕ ↦ if H < M then rankProbDiagStep N M else 0) :=
    Summable.of_nonneg_of_le
      (fun M ↦ by by_cases h : H < M <;> simp [h, rankProbDiagStep_nonneg N M])
      (fun M ↦ by by_cases h : H < M <;> simp [h, rankProbDiagStep_nonneg N M])
      hstep.summable
  have hsplit : (fun M : ℕ ↦ rankProbDiagStep N M) =
      fun M ↦ (if M ≤ H then rankProbDiagStep N M else 0) +
        (if H < M then rankProbDiagStep N M else 0) := by
    ext M
    by_cases hMH : M ≤ H
    · have hnot : ¬ H < M := Nat.not_lt.mpr hMH
      simp [hMH, hnot]
    · have hlt : H < M := Nat.lt_of_not_ge hMH
      simp [hMH, hlt]
  have hsum_add :
      (∑' M : ℕ, rankProbDiagStep N M) =
        (∑' M : ℕ, if M ≤ H then rankProbDiagStep N M else 0) +
          ∑' M : ℕ, if H < M then rankProbDiagStep N M else 0 := by
    rw [hsplit]
    exact hle_part.tsum_add hgt_part
  have hfin_eq : (∑' M : ℕ, if M ≤ H then rankProbDiagStep N M else 0) = rankProbPsi H N N := by
    rw [← sum_rankProbDiagStep_range_succ hN H]
    rw [tsum_eq_sum (s := Finset.range (H + 1)) fun M hM ↦ by
      rw [Finset.mem_range, Nat.lt_succ_iff] at hM
      simp [hM]]
    refine Finset.sum_congr rfl fun M hM ↦ ?_
    have hMH : M ≤ H := Nat.lt_succ_iff.mp (Finset.mem_range.mp hM)
    simp [hMH]
  rw [hstep.tsum_eq, hfin_eq] at hsum_add
  have heq_step :
      1 - rankProbPsi H N N = ∑' M : ℕ, if H < M then rankProbDiagStep N M else 0 := by
    linarith
  simpa [rankProbDiagStep_def] using heq_step

/-- Exact first-moment coupon-collector identity for Bob's full-rank matrix hitting time:
$\sum_{M = N}^\infty M \cdot \Psi(M - 1, N, N - 1) \cdot \frac{1}{2} = N + \delta_N$
for every $1 \le N$. -/
theorem hasSum_mul_rankProbPsi_diag {N : ℕ} (hN : 1 ≤ N) :
    HasSum
      (fun M : ℕ ↦
        if N ≤ M then (M : ℝ) * (rankProbPsi (M - 1) N (N - 1) * (1 / 2)) else 0)
      ((N : ℝ) + erdosBorweinPartial N) := by
  let a : ℕ → ℕ → ℝ≥0∞ :=
    fun H M ↦ if H < M then ENNReal.ofReal (rankProbDiagStep N M) else 0
  have hstep : HasSum (rankProbDiagStep N) 1 :=
    (hasSum_rankProbPsi_diag_one hN).congr_fun fun M ↦ rankProbDiagStep_def N M
  have h_row_summable :
      ∀ H : ℕ, Summable (fun M : ℕ ↦ if H < M then rankProbDiagStep N M else 0) := fun H ↦
    Summable.of_nonneg_of_le
      (fun M ↦ by by_cases h : H < M <;> simp [h, rankProbDiagStep_nonneg N M])
      (fun M ↦ by by_cases h : H < M <;> simp [h, rankProbDiagStep_nonneg N M])
      hstep.summable
  have h_row : ∀ H : ℕ, ∑' M : ℕ, a H M = ENNReal.ofReal (1 - rankProbPsi H N N) := by
    intro H
    have ha_eq : (fun M : ℕ ↦ a H M) =
        fun M ↦ ENNReal.ofReal (if H < M then rankProbDiagStep N M else 0) := by
      ext M
      dsimp only [a]
      split_ifs
      · rfl
      · exact ENNReal.ofReal_zero.symm
    rw [ha_eq, ← ENNReal.ofReal_tsum_of_nonneg (fun M ↦ by
        split_ifs
        · exact rankProbDiagStep_nonneg N M
        · exact le_rfl) (h_row_summable H)]
    congr 1
    simpa [rankProbDiagStep_def] using (one_sub_rankProbPsi_diag_eq_tsum hN H).symm
  have h_lhs :
      ∑' H : ℕ, ∑' M : ℕ, a H M = ENNReal.ofReal ((N : ℝ) + erdosBorweinPartial N) := by
    simp_rw [h_row]
    have hsum_H := hasSum_one_sub_rankProbPsi_diag N
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun H ↦ sub_nonneg.mpr (rankProbPsi_le_one H N N)) hsum_H.summable, hsum_H.tsum_eq]
  have h_col :
      ∀ M : ℕ, ∑' H : ℕ, a H M = ENNReal.ofReal ((M : ℝ) * rankProbDiagStep N M) := by
    intro M
    have hsum :
        ∑' H : ℕ, a H M = ∑ H ∈ Finset.range M, ENNReal.ofReal (rankProbDiagStep N M) := by
      rw [tsum_eq_sum (s := Finset.range M) fun H hH ↦ by
        have hnot : ¬ H < M := by
          rw [Finset.mem_range] at hH
          exact hH
        simp [a, hnot]]
      refine Finset.sum_congr rfl fun H hH ↦ ?_
      simp [a, Finset.mem_range.mp hH]
    rw [hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ENNReal.ofReal_mul (Nat.cast_nonneg M), ENNReal.ofReal_natCast]
  have h_rhs :
      ∑' M : ℕ, ENNReal.ofReal ((M : ℝ) * rankProbDiagStep N M) =
        ENNReal.ofReal ((N : ℝ) + erdosBorweinPartial N) := by
    simp_rw [← h_col]
    rw [← tsum_comm]
    exact h_lhs
  have hg_nonneg : ∀ M : ℕ, 0 ≤ (M : ℝ) * rankProbDiagStep N M := fun M ↦
    mul_nonneg (Nat.cast_nonneg M) (rankProbDiagStep_nonneg N M)
  have hS_nonneg : 0 ≤ (N : ℝ) + erdosBorweinPartial N :=
    add_nonneg (Nat.cast_nonneg N) (erdosBorweinPartial_nonneg N)
  have hbound : ∀ K : ℕ,
      ∑ M ∈ Finset.range K, (M : ℝ) * rankProbDiagStep N M ≤ (N : ℝ) + erdosBorweinPartial N := by
    intro K
    rw [← ENNReal.ofReal_le_ofReal_iff hS_nonneg,
      ENNReal.ofReal_sum_of_nonneg fun M _ ↦ hg_nonneg M, ← h_rhs]
    exact sum_le_tsum (Finset.range K)
  have hs_mul : Summable (fun M : ℕ ↦ (M : ℝ) * rankProbDiagStep N M) :=
    summable_of_sum_range_le hg_nonneg hbound
  have htsum_eq :
      ∑' M : ℕ, (M : ℝ) * rankProbDiagStep N M = (N : ℝ) + erdosBorweinPartial N := by
    rw [← ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg hg_nonneg) hS_nonneg,
      ENNReal.ofReal_tsum_of_nonneg hg_nonneg hs_mul]
    exact h_rhs
  have hhas : HasSum (fun M : ℕ ↦ (M : ℝ) * rankProbDiagStep N M)
      ((N : ℝ) + erdosBorweinPartial N) := by
    rw [← htsum_eq]
    exact hs_mul.hasSum
  refine hhas.congr_fun fun M ↦ ?_
  rw [rankProbDiagStep_def]
  split_ifs <;> simp

end RankHittingExpectation

end Papers.arxiv_2607_24578

end

