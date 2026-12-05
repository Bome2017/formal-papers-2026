module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sangjin Lee, Sangkook Choi, "qSHIFT: An
   Adaptive Sampling Protocol for Higher-Order Quantum Simulation", arXiv:2604.26263,
   https://arxiv.org/abs/2604.26263. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2604_26263.Trotter

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quasi-Probability Sampling, qSHIFT Variance, and Sampling Complexity

Formalizes Section 3 quasi-probability sampling (`main.tex:188–195`), Section 5 sampling
complexity (`main.tex:259–267`, Table 1 `main.tex:297–299`), and Appendix B.2 variance analysis
(`main.tex:529–542, 586–621`) of Sangjin Lee and Sangkook Choi, *"qSHIFT: An Adaptive Sampling
Protocol for Higher-Order Quantum Simulation"* (`arXiv:2604.26263`).

## Main definitions

* `Papers.arxiv_2604_26263.quasiProbEstimatorVariance`: variance of the quasi-probability
  estimator `Z(p) · sign(p_i) · f_i` under `q_i = |p_i| / Z(p)`.
* `Papers.arxiv_2604_26263.qshiftQuasiProbVariance`: measurement-outcome variance of a
  quasi-probability quantum circuit ensemble (`main.tex:590`).

## Main results

* `Papers.arxiv_2604_26263.quasiProbDist_nonneg`, `sum_quasiProbDist_eq_one`,
  `quasiProb_unbiased`, `quasiProb_split_pos_neg`: exact unbiasedness and positivity of the
  quasi-probability scheme (`main.tex:188–195, 530–542`).
* `Papers.arxiv_2604_26263.qshiftQuasiProbVariance_asymptotic_general`:
  `Var(⟨Q⟩_qSHIFT) = (Z(p)^2 - 1) ⟨Q⟩^2 + O(|t|)` (`main.tex:612`).
* `Papers.arxiv_2604_26263.qshiftQuasiProbVariance_eq_one_le`,
  `qshiftQuasiProbVariance_eq_one_isBigO`: when `Z(p) = 1`, both `O(t^0)` and `O(t^1)` terms
  cancel identically, yielding an explicit `O((λ M t)^2)` bound (`main.tex:264, 619`).
* `Papers.arxiv_2604_26263.qshift_variance_zero_totalOp_pos_witness`: concrete `Z(p) = 1`
  witness with `H = (1/2) X + (1/2)(-X) = 0` (`‖H‖ = 0`) whose variance is strictly positive
  (`= 4 t^2 + O(|t|^3)`), demonstrating that the sharp variance scale is `λ max_i ‖H_i‖` rather
  than `‖H‖` (`main.tex:264, 619`).
* `Papers.arxiv_2604_26263.finiteVariance_iid_mean`, `sampleCount_sufficient_for_mse`: exact
  `M`-shot MSE identity `Var(μ̂_M) = Var / M` and sampling complexity threshold `M ≥ Var / ε^2`
  (`main.tex:261–266, 616–620`).
-/

public section

namespace Papers.arxiv_2604_26263

open scoped BigOperators Topology

/-! ### Quasi-probability sampling distribution and exact unbiasedness -/

theorem quasiProbDist_nonneg {ι : Type*} [Fintype ι] (p : ι → ℝ) (i : ι) :
    0 ≤ quasiProbDist p i := by
  rw [quasiProbDist_eq]
  exact div_nonneg (abs_nonneg (p i)) (quasiProbNorm_nonneg p)

theorem sum_quasiProbDist_eq_one {ι : Type*} [Fintype ι] {p : ι → ℝ} (hsum : ∑ i, p i = 1) :
    ∑ i : ι, quasiProbDist p i = 1 := by
  have hZpos : 0 < quasiProbNorm p := lt_of_lt_of_le zero_lt_one (one_le_quasiProbNorm hsum)
  simp only [quasiProbDist_eq, ← Finset.sum_div, ← quasiProbNorm_eq]
  exact div_self (ne_of_gt hZpos)

/-- Exact unbiasedness of the quasi-probability estimator (`main.tex:189–192, 532–534`):
`∑_i q_i · (Z(p) · sign(p_i) · f_i) = ∑_i p_i · f_i`. -/
theorem quasiProb_unbiased {ι : Type*} [Fintype ι] {p : ι → ℝ} (hsum : ∑ i, p i = 1)
    (f : ι → ℝ) :
    ∑ i : ι, quasiProbDist p i * (quasiProbNorm p * quasiProbSign (p i) * f i) =
      ∑ i : ι, p i * f i := by
  have hZne : quasiProbNorm p ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le zero_lt_one (one_le_quasiProbNorm hsum))
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [quasiProbDist_eq]
  calc
    |p i| / quasiProbNorm p * (quasiProbNorm p * quasiProbSign (p i) * f i)
        = (|p i| * quasiProbSign (p i)) * f i * (quasiProbNorm p / quasiProbNorm p) := by ring
    _ = p i * f i := by rw [abs_mul_quasiProbSign, div_self hZne, mul_one]

/-- Complex-valued unbiasedness of quasi-probability sampling (`main.tex:191, 534`). -/
theorem quasiProb_unbiased_complex {ι : Type*} [Fintype ι] {p : ι → ℝ} (hsum : ∑ i, p i = 1)
    (f : ι → ℂ) :
    ∑ i : ι, (quasiProbDist p i : ℂ) *
        (((quasiProbNorm p * quasiProbSign (p i) : ℝ) : ℂ) * f i) =
      ∑ i : ι, (p i : ℂ) * f i := by
  have hZne : quasiProbNorm p ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le zero_lt_one (one_le_quasiProbNorm hsum))
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← mul_assoc, ← Complex.ofReal_mul]
  congr 1
  have hreal : quasiProbDist p i * (quasiProbNorm p * quasiProbSign (p i)) = p i := by
    rw [quasiProbDist_eq]
    calc
      |p i| / quasiProbNorm p * (quasiProbNorm p * quasiProbSign (p i))
          = (|p i| * quasiProbSign (p i)) * (quasiProbNorm p / quasiProbNorm p) := by ring
      _ = p i := by rw [abs_mul_quasiProbSign, div_self hZne, mul_one]
  exact_mod_cast hreal

/-- Positive/negative decomposition identity (`main.tex:190, 533`):
`∑_i p_i f_i = ∑_{p_i > 0} |p_i| f_i - ∑_{p_i < 0} |p_i| f_i`. -/
theorem quasiProb_split_pos_neg {ι : Type*} [Fintype ι] (p f : ι → ℝ) :
    ∑ i : ι, p i * f i =
      (∑ i ∈ Finset.univ.filter (fun i ↦ 0 < p i), |p i| * f i) -
        (∑ i ∈ Finset.univ.filter (fun i ↦ p i < 0), |p i| * f i) := by
  classical
  have hterm : ∀ i : ι, p i * f i =
      (if 0 < p i then |p i| * f i else 0) - (if p i < 0 then |p i| * f i else 0) := by
    intro i
    rcases lt_trichotomy 0 (p i) with h | h | h
    · have hnot : ¬ (p i < 0) := not_lt.mpr (le_of_lt h)
      simp [h, hnot, abs_of_pos h]
    · simp [← h]
    · have hnot : ¬ (0 < p i) := not_lt.mpr (le_of_lt h)
      simp [h, hnot, abs_of_neg h]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_filter]

/-! ### Quasi-probability estimator variance (`main.tex:586–621`) -/

/-- Variance of the quasi-probability estimator `Z(p) · sign(p_i) · f_i` under `q_i = |p_i| / Z(p)`
(`main.tex:590`). -/
noncomputable def quasiProbEstimatorVariance {ι : Type*} [Fintype ι] (p f : ι → ℝ) : ℝ :=
  finiteVariance (quasiProbDist p) (fun i ↦ quasiProbNorm p * quasiProbSign (p i) * f i)

/-- Exact algebraic form of the quasi-probability estimator variance (`main.tex:590–596`):
`Var_q(Z · sign(p) · f) = Z(p)^2 · ∑_i q_i f_i^2 - (∑_i p_i f_i)^2`. -/
theorem quasiProbEstimatorVariance_eq {ι : Type*} [Fintype ι] {p : ι → ℝ}
    (hsum : ∑ i, p i = 1) (f : ι → ℝ) :
    quasiProbEstimatorVariance p f =
      quasiProbNorm p ^ 2 * (∑ i : ι, quasiProbDist p i * (f i) ^ 2) -
        (∑ i : ι, p i * f i) ^ 2 := by
  rw [quasiProbEstimatorVariance, finiteVariance_eq, quasiProb_unbiased hsum f]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hpi : p i = 0
  · simp [quasiProbDist_eq, hpi]
  · have hsq : quasiProbSign (p i) ^ 2 = 1 := quasiProbSign_sq hpi
    calc
      quasiProbDist p i * (quasiProbNorm p * quasiProbSign (p i) * f i) ^ 2
          = quasiProbNorm p ^ 2 * (quasiProbDist p i * f i ^ 2) * quasiProbSign (p i) ^ 2 := by
        ring
      _ = quasiProbNorm p ^ 2 * (quasiProbDist p i * f i ^ 2) := by rw [hsq, mul_one]

/-- When `Z(p) = 1` (all weights nonnegative), the quasi-probability estimator variance reduces
identically to the ordinary ensemble variance `finiteVariance p f`. -/
theorem quasiProbEstimatorVariance_of_norm_eq_one {ι : Type*} [Fintype ι] {p : ι → ℝ}
    (hsum : ∑ i, p i = 1) (hZ : quasiProbNorm p = 1) (f : ι → ℝ) :
    quasiProbEstimatorVariance p f = finiteVariance p f := by
  have hnn : ∀ i, 0 ≤ p i := (quasiProbNorm_eq_one_iff hsum).mp hZ
  rw [quasiProbEstimatorVariance_eq hsum f, hZ, one_pow, one_mul, finiteVariance_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [quasiProbDist_eq, hZ, div_one, abs_of_nonneg (hnn i)]

/-- Measurement-outcome variance of a quasi-probability quantum circuit ensemble
`{ (p_i, seqs_i) }` (`main.tex:590`). -/
noncomputable def qshiftQuasiProbVariance {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {L : ℕ} {ι : Type*} [Fintype ι]
    (H : HamiltonianSum (E →L[ℂ] E) L) (N : ℕ) (t : ℝ) (Q : E →L[ℂ] E) (ψ : E)
    (p : ι → ℝ) (seqs : ι → List (Fin L)) : ℝ :=
  quasiProbEstimatorVariance p
    (fun i ↦ (expectVal ψ (heisenbergConj (H.seqOp N t (seqs i)) Q)).re)

/-- Zeroth-order Heisenberg conjugation deviation bound for any list of pool unitaries:
`‖heisenbergConj (H.seqOp N t s) Q - Q‖ ≤
(2 M λ |t| |s| / N) · exp(2 M λ |t| |s| / N) · ‖Q‖`. -/
theorem norm_heisenbergConj_seqOp_sub_le {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [StarRing A] [CStarRing A] [ContinuousStar A] [CompleteSpace A] [StarModule ℂ A]
    {L : ℕ} (H : HamiltonianSum A L) (N : ℕ) (t : ℝ) (s : List (Fin L)) (Q : A) :
    ‖heisenbergConj (H.seqOp N t s) Q - Q‖ ≤
      (2 * H.maxTermNorm * (H.totalWeight * |t| / (N : ℝ)) * (s.length : ℝ)) *
        Real.exp (2 * H.maxTermNorm * (H.totalWeight * |t| / (N : ℝ)) * (s.length : ℝ)) * ‖Q‖ := by
  set α : ℝ := 2 * H.maxTermNorm * (H.totalWeight * |t| / (N : ℝ))
  have hM0 := H.maxTermNorm_nonneg
  have hlam0 := H.totalWeight_nonneg
  have hα : 0 ≤ α := by positivity
  induction s generalizing Q with
  | nil => simp
  | cons i s ih =>
    have hUs : H.seqOp N t s ∈ unitary A := by
      have hmem : ∀ (u : List (Fin L)), H.seqOp N t u ∈ unitary A := by
        intro u; induction u with
        | nil => rw [H.seqOp_nil]; exact one_mem _
        | cons j u ihu =>
          rw [H.seqOp_cons, H.poolOp_eq]
          exact mul_mem (expUnitaryOp_mem_unitary (H.terms_selfAdjoint j) _) ihu
      exact hmem s
    have hstep : ‖heisenbergConj (H.poolOp N t i) Q - Q‖ ≤ α * Real.exp α * ‖Q‖ := by
      rw [H.poolOp_eq, heisenbergConj_expUnitaryOp_eq_exp_ad (H.terms_selfAdjoint i)]
      set Y : A →L[ℂ] A := (Complex.I * ((t * H.totalWeight / (N : ℝ) : ℝ) : ℂ)) • adCLM (H.terms i)
      have hY : ‖Y‖ ≤ α := by
        rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_div, abs_mul, abs_of_nonneg hlam0, Nat.abs_cast]
        calc
          |t| * H.totalWeight / (N : ℝ) * ‖adCLM (H.terms i)‖
              ≤ |t| * H.totalWeight / (N : ℝ) * (2 * ‖H.terms i‖) :=
            mul_le_mul_of_nonneg_left (norm_adCLM_le _) (by positivity)
          _ ≤ |t| * H.totalWeight / (N : ℝ) * (2 * H.maxTermNorm) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (H.norm_term_le_maxTermNorm i) (by positivity))
              (by positivity)
          _ = α := by simp only [α]; ring
      have hsub_eq : NormedSpace.exp Y Q - Q =
          (NormedSpace.exp Y - ∑ n ∈ Finset.range 1, ((n.factorial : ℂ)⁻¹) • Y ^ n) Q := by simp
      rw [hsub_eq]
      calc
        ‖(NormedSpace.exp Y - ∑ n ∈ Finset.range 1, ((n.factorial : ℂ)⁻¹) • Y ^ n) Q‖
            ≤ ‖NormedSpace.exp Y - ∑ n ∈ Finset.range 1, ((n.factorial : ℂ)⁻¹) • Y ^ n‖ * ‖Q‖ :=
          ContinuousLinearMap.le_opNorm _ Q
        _ ≤ (‖Y‖ ^ 1 / ((1 : ℕ).factorial : ℝ) * Real.exp ‖Y‖) * ‖Q‖ :=
          mul_le_mul_of_nonneg_right (norm_exp_sub_partialSum_le Y (by omega)) (norm_nonneg Q)
        _ ≤ α * Real.exp α * ‖Q‖ := by
          simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg Q)
          exact mul_le_mul hY (Real.exp_le_exp.mpr hY) (Real.exp_nonneg _) hα
    have htri : heisenbergConj (H.seqOp N t (i :: s)) Q - Q =
        heisenbergConj (H.seqOp N t s) (heisenbergConj (H.poolOp N t i) Q - Q) +
          (heisenbergConj (H.seqOp N t s) Q - Q) := by
      rw [H.seqOp_cons, heisenbergConj_mul, heisenbergConj_sub]
      abel
    rw [List.length_cons, Nat.cast_add, Nat.cast_one]
    calc
      ‖heisenbergConj (H.seqOp N t (i :: s)) Q - Q‖
          ≤ ‖heisenbergConj (H.seqOp N t s) (heisenbergConj (H.poolOp N t i) Q - Q)‖ +
            ‖heisenbergConj (H.seqOp N t s) Q - Q‖ := by rw [htri]; exact norm_add_le _ _
      _ ≤ ‖heisenbergConj (H.poolOp N t i) Q - Q‖ +
            α * (s.length : ℝ) * Real.exp (α * (s.length : ℝ)) * ‖Q‖ :=
        add_le_add (norm_heisenbergConj_le_of_mem_unitary hUs _) (ih Q)
      _ ≤ α * Real.exp α * ‖Q‖ + α * (s.length : ℝ) * Real.exp (α * (s.length : ℝ)) * ‖Q‖ :=
        add_le_add hstep (le_refl _)
      _ ≤ α * Real.exp (α * ((s.length : ℝ) + 1)) * ‖Q‖ +
            α * (s.length : ℝ) * Real.exp (α * ((s.length : ℝ) + 1)) * ‖Q‖ := by
        refine add_le_add ?_ ?_
        · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (by nlinarith)) hα) (norm_nonneg Q)
        · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)) (norm_nonneg Q)
      _ = α * ((s.length : ℝ) + 1) * Real.exp (α * ((s.length : ℝ) + 1)) * ‖Q‖ := by ring

/-- **General qSHIFT Variance Asymptotic Theorem (`Z(p) ≥ 1`, Appendix B.2 `main.tex:612`)**:
for any quasi-probability ensemble `(p, seqs)` with `∑ p_i = 1` and bounded sequence lengths
`|seqs i| ≤ N`,
`Var(⟨Q⟩_qSHIFT) = (Z(p)^2 - 1) · (Re ⟨ψ | Q | ψ⟩)^2 + O(|t|)` as `t → 0`. -/
theorem qshiftQuasiProbVariance_asymptotic_general {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {L : ℕ} {ι : Type*} [Fintype ι]
    (H : HamiltonianSum (E →L[ℂ] E) L) {N : ℕ} (hN : 1 ≤ N) (Q : E →L[ℂ] E) (ψ : E)
    {p : ι → ℝ} (hsum : ∑ i, p i = 1) (seqs : ι → List (Fin L))
    (hlen : ∀ i, (seqs i).length ≤ N) :
    (fun t : ℝ ↦ qshiftQuasiProbVariance H N t Q ψ p seqs -
        (quasiProbNorm p ^ 2 - 1) * (expectVal ψ Q).re ^ 2) =O[𝓝 (0 : ℝ)] (fun t : ℝ ↦ |t|) := by
  set M : ℝ := H.maxTermNorm
  set lam : ℝ := H.totalWeight
  have hM0 : 0 ≤ M := H.maxTermNorm_nonneg
  have hlam0 : 0 ≤ lam := H.totalWeight_nonneg
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  set q0 : ℝ := (expectVal ψ Q).re
  set C₁ : ℝ := 2 * M * lam * Real.exp (2 * M * lam) * ‖Q‖ * ‖ψ‖ ^ 2
  set Z : ℝ := quasiProbNorm p
  have hZ_nn : 0 ≤ Z := quasiProbNorm_nonneg p
  set K : ℝ := (Z ^ 2 + Z ^ 2) * (2 * |q0| * C₁ + C₁ ^ 2)
  have hqsum : ∑ i : ι, quasiProbDist p i = 1 := sum_quasiProbDist_eq_one hsum
  have hqnn : ∀ i, 0 ≤ quasiProbDist p i := quasiProbDist_nonneg p
  refine Asymptotics.IsBigO.of_bound K ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with t ht
  have ht1 : |t| ≤ 1 := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht; exact le_of_lt ht
  set δ : ι → ℝ := fun i ↦
    (expectVal ψ (heisenbergConj (H.seqOp N t (seqs i)) Q)).re - q0
  have hδ_le : ∀ i : ι, |δ i| ≤ C₁ * |t| := by
    intro i
    have hlen_le : ((seqs i).length : ℝ) / (N : ℝ) ≤ 1 := by
      rw [div_le_one hN_pos]; exact_mod_cast hlen i
    have hbase := norm_heisenbergConj_seqOp_sub_le H N t (seqs i) Q
    have hprod_le : 2 * M * (lam * |t| / (N : ℝ)) * ((seqs i).length : ℝ) ≤ 2 * M * lam * |t| := by
      have : 2 * M * (lam * |t| / (N : ℝ)) * ((seqs i).length : ℝ) =
          (2 * M * lam * |t|) * (((seqs i).length : ℝ) / (N : ℝ)) := by ring
      rw [this]
      have h0 : 0 ≤ 2 * M * lam * |t| := by positivity
      calc
        (2 * M * lam * |t|) * (((seqs i).length : ℝ) / (N : ℝ))
            ≤ (2 * M * lam * |t|) * 1 := mul_le_mul_of_nonneg_left hlen_le h0
        _ = 2 * M * lam * |t| := mul_one _
    have h1_le : 2 * M * lam * |t| ≤ 2 * M * lam := by
      have : 0 ≤ 2 * M * lam := by positivity
      nlinarith
    calc
      |δ i| = |(expectVal ψ (heisenbergConj (H.seqOp N t (seqs i)) Q - Q)).re| := by
        simp only [δ, q0, expectVal_sub, Complex.sub_re]
      _ ≤ ‖expectVal ψ (heisenbergConj (H.seqOp N t (seqs i)) Q - Q)‖ :=
        Complex.abs_re_le_norm _
      _ ≤ ‖heisenbergConj (H.seqOp N t (seqs i)) Q - Q‖ * ‖ψ‖ ^ 2 := norm_expectVal_le ψ _
      _ ≤ ((2 * M * (lam * |t| / (N : ℝ)) * ((seqs i).length : ℝ)) *
            Real.exp (2 * M * (lam * |t| / (N : ℝ)) * ((seqs i).length : ℝ)) * ‖Q‖) * ‖ψ‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hbase (sq_nonneg _)
      _ ≤ ((2 * M * lam * |t|) * Real.exp (2 * M * lam) * ‖Q‖) * ‖ψ‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (norm_nonneg Q))
          (sq_nonneg _)
        exact mul_le_mul hprod_le (Real.exp_le_exp.mpr (le_trans hprod_le h1_le))
          (Real.exp_nonneg _) (by positivity)
      _ = C₁ * |t| := by simp only [C₁]; ring
  have h1st : |∑ i : ι, quasiProbDist p i * ((q0 + δ i) ^ 2 - q0 ^ 2)| ≤
      (2 * |q0| * C₁ + C₁ ^ 2) * |t| := by
    have ht2 : |t| ^ 2 ≤ |t| := by nlinarith [abs_nonneg t]
    calc
      |∑ i : ι, quasiProbDist p i * ((q0 + δ i) ^ 2 - q0 ^ 2)|
          ≤ ∑ i : ι, |quasiProbDist p i * ((q0 + δ i) ^ 2 - q0 ^ 2)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : ι, quasiProbDist p i * |2 * q0 * δ i + (δ i) ^ 2| := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (hqnn i)]
        congr 2; ring
      _ ≤ ∑ i : ι, quasiProbDist p i * ((2 * |q0| * C₁ + C₁ ^ 2) * |t|) := by
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hqnn i)
        calc
          |2 * q0 * δ i + (δ i) ^ 2| ≤ |2 * q0 * δ i| + |(δ i) ^ 2| := abs_add_le _ _
          _ = 2 * |q0| * |δ i| + |δ i| ^ 2 := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow]
          _ ≤ 2 * |q0| * (C₁ * |t|) + (C₁ * |t|) ^ 2 :=
            add_le_add (mul_le_mul_of_nonneg_left (hδ_le i) (by positivity))
              (pow_le_pow_left₀ (abs_nonneg _) (hδ_le i) 2)
          _ = 2 * |q0| * C₁ * |t| + C₁ ^ 2 * |t| ^ 2 := by ring
          _ ≤ 2 * |q0| * C₁ * |t| + C₁ ^ 2 * |t| :=
            add_le_add (le_refl _) (mul_le_mul_of_nonneg_left ht2 (by positivity))
          _ = (2 * |q0| * C₁ + C₁ ^ 2) * |t| := by ring
      _ = (2 * |q0| * C₁ + C₁ ^ 2) * |t| := by rw [← Finset.sum_mul, hqsum, one_mul]
  have h2nd : |(∑ i : ι, p i * (q0 + δ i)) ^ 2 - q0 ^ 2| ≤
      Z ^ 2 * (2 * |q0| * C₁ + C₁ ^ 2) * |t| := by
    set Sδ : ℝ := ∑ i : ι, p i * δ i
    have hS_eq : ∑ i : ι, p i * (q0 + δ i) = q0 + Sδ := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum, one_mul, Sδ]
    have hS_le : |Sδ| ≤ Z * (C₁ * |t|) := by
      calc
        |∑ i : ι, p i * δ i| ≤ ∑ i : ι, |p i * δ i| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : ι, |p i| * |δ i| := by
          refine Finset.sum_congr rfl fun i _ ↦ abs_mul _ _
        _ ≤ ∑ i : ι, |p i| * (C₁ * |t|) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hδ_le i) (abs_nonneg _)
        _ = Z * (C₁ * |t|) := by rw [← Finset.sum_mul, ← quasiProbNorm_eq]
    have h1Z : 1 ≤ Z := one_le_quasiProbNorm hsum
    have hZ_le_Z2 : Z ≤ Z ^ 2 := by nlinarith
    have ht2 : |t| ^ 2 ≤ |t| := by nlinarith [abs_nonneg t]
    rw [hS_eq]
    calc
      |(q0 + Sδ) ^ 2 - q0 ^ 2| = |2 * q0 * Sδ + Sδ ^ 2| := by congr 1; ring
      _ ≤ |2 * q0 * Sδ| + |Sδ ^ 2| := abs_add_le _ _
      _ = 2 * |q0| * |Sδ| + |Sδ| ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow]
      _ ≤ 2 * |q0| * (Z * (C₁ * |t|)) + (Z * (C₁ * |t|)) ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_left hS_le (by positivity))
          (pow_le_pow_left₀ (abs_nonneg _) hS_le 2)
      _ = 2 * |q0| * C₁ * Z * |t| + Z ^ 2 * C₁ ^ 2 * |t| ^ 2 := by ring
      _ ≤ 2 * |q0| * C₁ * Z ^ 2 * |t| + Z ^ 2 * C₁ ^ 2 * |t| :=
        add_le_add
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hZ_le_Z2 (by positivity))
            (abs_nonneg t))
          (mul_le_mul_of_nonneg_left ht2 (by positivity))
      _ = Z ^ 2 * (2 * |q0| * C₁ + C₁ ^ 2) * |t| := by ring
  have hvar_diff :
      qshiftQuasiProbVariance H N t Q ψ p seqs - (Z ^ 2 - 1) * q0 ^ 2 =
        Z ^ 2 * (∑ i : ι, quasiProbDist p i * ((q0 + δ i) ^ 2 - q0 ^ 2)) -
          ((∑ i : ι, p i * (q0 + δ i)) ^ 2 - q0 ^ 2) := by
    rw [qshiftQuasiProbVariance, quasiProbEstimatorVariance_eq hsum]
    have hfun : ∀ i : ι, (expectVal ψ (heisenbergConj (H.seqOp N t (seqs i)) Q)).re = q0 + δ i :=
      fun i ↦ by simp only [δ]; ring
    simp_rw [hfun, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hqsum, one_mul]
    ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs, hvar_diff]
  calc
    |Z ^ 2 * (∑ i : ι, quasiProbDist p i * ((q0 + δ i) ^ 2 - q0 ^ 2)) -
        ((∑ i : ι, p i * (q0 + δ i)) ^ 2 - q0 ^ 2)|
        ≤ |Z ^ 2 * (∑ i : ι, quasiProbDist p i * ((q0 + δ i) ^ 2 - q0 ^ 2))| +
          |(∑ i : ι, p i * (q0 + δ i)) ^ 2 - q0 ^ 2| := abs_sub _ _
    _ = Z ^ 2 * |∑ i : ι, quasiProbDist p i * ((q0 + δ i) ^ 2 - q0 ^ 2)| +
          |(∑ i : ι, p i * (q0 + δ i)) ^ 2 - q0 ^ 2| := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg Z)]
    _ ≤ Z ^ 2 * ((2 * |q0| * C₁ + C₁ ^ 2) * |t|) +
          Z ^ 2 * (2 * |q0| * C₁ + C₁ ^ 2) * |t| :=
      add_le_add (mul_le_mul_of_nonneg_left h1st (sq_nonneg Z)) h2nd
    _ = K * |t| := by simp only [K]; ring

/-- **Explicit Non-Asymptotic `Z(p) = 1` Variance Bound (Section 5 & Appendix B.2,
`main.tex:264, 619`)**:
when `Z(p) = 1` (all weights `p_i ≥ 0`), BOTH the `O(t^0)` AND `O(t^1)` terms cancel identically,
yielding the sharp `O((λ M t)^2)` bound:
`Var(⟨Q⟩_qSHIFT) ≤ (2 M λ |t| exp(2 M λ |t|) ‖Q‖ ‖ψ‖^2)^2`. -/
theorem qshiftQuasiProbVariance_eq_one_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {L : ℕ} {ι : Type*} [Fintype ι]
    (H : HamiltonianSum (E →L[ℂ] E) L) {N : ℕ} (hN : 1 ≤ N) (t : ℝ) (Q : E →L[ℂ] E) (ψ : E)
    {p : ι → ℝ} (hsum : ∑ i, p i = 1) (hZ : quasiProbNorm p = 1)
    (seqs : ι → List (Fin L)) (hlen : ∀ i, (seqs i).length ≤ N) :
    qshiftQuasiProbVariance H N t Q ψ p seqs ≤
      (2 * H.maxTermNorm * H.totalWeight * |t| *
        Real.exp (2 * H.maxTermNorm * H.totalWeight * |t|) * ‖Q‖ * ‖ψ‖ ^ 2) ^ 2 := by
  have hnn : ∀ i, 0 ≤ p i := (quasiProbNorm_eq_one_iff hsum).mp hZ
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  set M : ℝ := H.maxTermNorm
  set lam : ℝ := H.totalWeight
  have hM0 : 0 ≤ M := H.maxTermNorm_nonneg
  have hlam0 : 0 ≤ lam := H.totalWeight_nonneg
  set B : ℝ := 2 * M * lam * |t| * Real.exp (2 * M * lam * |t|) * ‖Q‖ * ‖ψ‖ ^ 2
  set q0 : ℝ := (expectVal ψ Q).re
  set δ : ι → ℝ := fun i ↦
    (expectVal ψ (heisenbergConj (H.seqOp N t (seqs i)) Q)).re - q0
  have hδ_le : ∀ i : ι, |δ i| ≤ B := by
    intro i
    have hlen_le : ((seqs i).length : ℝ) / (N : ℝ) ≤ 1 := by
      rw [div_le_one hN_pos]; exact_mod_cast hlen i
    have hprod_le : 2 * M * (lam * |t| / (N : ℝ)) * ((seqs i).length : ℝ) ≤ 2 * M * lam * |t| := by
      have : 2 * M * (lam * |t| / (N : ℝ)) * ((seqs i).length : ℝ) =
          (2 * M * lam * |t|) * (((seqs i).length : ℝ) / (N : ℝ)) := by ring
      rw [this]
      have h0 : 0 ≤ 2 * M * lam * |t| := by positivity
      calc
        (2 * M * lam * |t|) * (((seqs i).length : ℝ) / (N : ℝ))
            ≤ (2 * M * lam * |t|) * 1 := mul_le_mul_of_nonneg_left hlen_le h0
        _ = 2 * M * lam * |t| := mul_one _
    have hbase := norm_heisenbergConj_seqOp_sub_le H N t (seqs i) Q
    calc
      |δ i| = |(expectVal ψ (heisenbergConj (H.seqOp N t (seqs i)) Q - Q)).re| := by
        simp only [δ, q0, expectVal_sub, Complex.sub_re]
      _ ≤ ‖expectVal ψ (heisenbergConj (H.seqOp N t (seqs i)) Q - Q)‖ :=
        Complex.abs_re_le_norm _
      _ ≤ ‖heisenbergConj (H.seqOp N t (seqs i)) Q - Q‖ * ‖ψ‖ ^ 2 := norm_expectVal_le ψ _
      _ ≤ ((2 * M * (lam * |t| / (N : ℝ)) * ((seqs i).length : ℝ)) *
            Real.exp (2 * M * (lam * |t| / (N : ℝ)) * ((seqs i).length : ℝ)) * ‖Q‖) * ‖ψ‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hbase (sq_nonneg _)
      _ ≤ B := by
        simp only [B]
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (norm_nonneg Q))
          (sq_nonneg _)
        exact mul_le_mul hprod_le (Real.exp_le_exp.mpr hprod_le) (Real.exp_nonneg _) (by positivity)
  rw [qshiftQuasiProbVariance, quasiProbEstimatorVariance_of_norm_eq_one hsum hZ]
  have hshift : (fun i : ι ↦ (expectVal ψ (heisenbergConj (H.seqOp N t (seqs i)) Q)).re) =
      fun i ↦ δ i + q0 := by
    funext i; simp only [δ]; ring
  rw [hshift, finiteVariance_add_const hsum, finiteVariance_eq]
  have hsq_nn : 0 ≤ (∑ i : ι, p i * δ i) ^ 2 := sq_nonneg _
  calc
    ∑ i : ι, p i * (δ i) ^ 2 - (∑ i : ι, p i * δ i) ^ 2
        ≤ ∑ i : ι, p i * (δ i) ^ 2 := sub_le_self _ hsq_nn
    _ ≤ ∑ i : ι, p i * B ^ 2 := by
      refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hnn i)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hδ_le i) 2
    _ = B ^ 2 := by rw [← Finset.sum_mul, hsum, one_mul]

/-- Asymptotic `O(t^2)` variance scaling when `Z(p) = 1` (`main.tex:264, 619`). -/
theorem qshiftQuasiProbVariance_eq_one_isBigO {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {L : ℕ} {ι : Type*} [Fintype ι]
    (H : HamiltonianSum (E →L[ℂ] E) L) {N : ℕ} (hN : 1 ≤ N) (Q : E →L[ℂ] E) (ψ : E)
    {p : ι → ℝ} (hsum : ∑ i, p i = 1) (hZ : quasiProbNorm p = 1)
    (seqs : ι → List (Fin L)) (hlen : ∀ i, (seqs i).length ≤ N) :
    (fun t : ℝ ↦ qshiftQuasiProbVariance H N t Q ψ p seqs) =O[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t ^ 2) := by
  have hnn : ∀ i, 0 ≤ p i := (quasiProbNorm_eq_one_iff hsum).mp hZ
  set C : ℝ := (2 * H.maxTermNorm * H.totalWeight *
    Real.exp (2 * H.maxTermNorm * H.totalWeight) * ‖Q‖ * ‖ψ‖ ^ 2) ^ 2
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with t ht
  have ht1 : |t| ≤ 1 := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht; exact le_of_lt ht
  have hM0 := H.maxTermNorm_nonneg
  have hlam0 := H.totalWeight_nonneg
  have hv_nn : 0 ≤ qshiftQuasiProbVariance H N t Q ψ p seqs := by
    rw [qshiftQuasiProbVariance, quasiProbEstimatorVariance_of_norm_eq_one hsum hZ]
    exact finiteVariance_nonneg hnn hsum _
  rw [Real.norm_eq_abs, abs_of_nonneg hv_nn, Real.norm_eq_abs, abs_sq]
  calc
    qshiftQuasiProbVariance H N t Q ψ p seqs
        ≤ (2 * H.maxTermNorm * H.totalWeight * |t| *
            Real.exp (2 * H.maxTermNorm * H.totalWeight * |t|) * ‖Q‖ * ‖ψ‖ ^ 2) ^ 2 :=
      qshiftQuasiProbVariance_eq_one_le H hN t Q ψ hsum hZ seqs hlen
    _ = (2 * H.maxTermNorm * H.totalWeight *
          Real.exp (2 * H.maxTermNorm * H.totalWeight * |t|) * ‖Q‖ * ‖ψ‖ ^ 2) ^ 2 * t ^ 2 := by
      rw [← sq_abs t]; ring
    _ ≤ C * t ^ 2 := by
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg t)
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      have hexp : Real.exp (2 * H.maxTermNorm * H.totalWeight * |t|) ≤
          Real.exp (2 * H.maxTermNorm * H.totalWeight) :=
        Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hM0 hlam0])
      gcongr

/-! ### Exact `M`-shot sampling complexity (`main.tex:261–266, 616–620`) -/

/-- Exact variance (= MSE for an unbiased estimator) of the empirical mean of `M ≥ 1` i.i.d. draws
from any finite probability distribution `q : ι → ℝ`:
`Var(M⁻¹ ∑_{k=1}^M f(s_k)) = Var_q(f) / M`. -/
theorem finiteVariance_iid_mean {ι : Type*} [Fintype ι] {q : ι → ℝ} (hq : ∑ i, q i = 1)
    {M : ℕ} (hM : 1 ≤ M) (f : ι → ℝ) :
    finiteVariance (fun s : Fin M → ι ↦ ∏ k : Fin M, q (s k))
        (fun s ↦ (M : ℝ)⁻¹ * ∑ k : Fin M, f (s k)) =
      finiteVariance q f / (M : ℝ) := by
  have hsum_prod : ∑ s : Fin M → ι, ∏ k : Fin M, q (s k) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : Fin M) (i : ι) ↦ q i)]
    simp [hq]
  set pM : (Fin M → ι) → ℝ := fun s ↦ ∏ k : Fin M, q (s k)
  have hsc : finiteVariance pM (fun s ↦ (M : ℝ)⁻¹ * ∑ k : Fin M, f (s k)) =
      ((M : ℝ)⁻¹) ^ 2 * finiteVariance pM (fun s ↦ ∑ k : Fin M, f (s k)) := by
    simp only [finiteVariance_eq, mul_pow]
    have h1 : ∑ s, pM s * (((M : ℝ)⁻¹) ^ 2 * (∑ k : Fin M, f (s k)) ^ 2) =
        ((M : ℝ)⁻¹) ^ 2 * ∑ s, pM s * (∑ k : Fin M, f (s k)) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    have h2 : ∑ s, pM s * ((M : ℝ)⁻¹ * ∑ k : Fin M, f (s k)) =
        (M : ℝ)⁻¹ * ∑ s, pM s * ∑ k : Fin M, f (s k) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h1, h2]
    ring
  have hiid : finiteVariance pM (fun s ↦ ∑ k : Fin M, f (s k)) = (M : ℝ) * finiteVariance q f := by
    set μ : ℝ := finiteExpect q f
    set g₀ : ι → ℝ := fun i ↦ f i - μ
    have hg₀_mean : ∑ i : ι, q i * g₀ i = 0 := by
      simp only [g₀, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hq, one_mul, μ,
        finiteExpect_eq, sub_self]
    have hfun : (fun s : Fin M → ι ↦ ∑ k : Fin M, f (s k)) =
        fun s ↦ (∑ k : Fin M, g₀ (s k)) + (M : ℝ) * μ := by
      funext s
      simp only [g₀, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      ring
    rw [hfun, finiteVariance_add_const hsum_prod, finiteVariance_eq]
    have hmean0 : ∑ s : Fin M → ι, pM s * ∑ k : Fin M, g₀ (s k) = 0 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun k₀ _ ↦ ?_
      have hfact : ∑ s : Fin M → ι, pM s * g₀ (s k₀) =
          ∏ k : Fin M, ∑ i : ι, if k = k₀ then q i * g₀ i else q i := by
        rw [Fintype.prod_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        have hsplit : ∀ k : Fin M,
            (if k = k₀ then q (s k) * g₀ (s k) else q (s k)) =
              q (s k) * (if k = k₀ then g₀ (s k) else 1) := by
          intro k; split_ifs <;> ring
        simp_rw [hsplit, Finset.prod_mul_distrib]
        simp [pM]
      rw [hfact]
      refine Finset.prod_eq_zero (Finset.mem_univ k₀) ?_
      simp [hg₀_mean]
    rw [hmean0, sq, zero_mul, sub_zero]
    have hsq : ∑ s : Fin M → ι, pM s * (∑ k : Fin M, g₀ (s k)) ^ 2 =
        ∑ k₁ : Fin M, ∑ k₂ : Fin M, ∑ s : Fin M → ι, pM s * (g₀ (s k₁) * g₀ (s k₂)) := by
      simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
      rw [Finset.sum_comm]
    rw [hsq]
    have hterm : ∀ k₁ k₂ : Fin M,
        ∑ s : Fin M → ι, pM s * (g₀ (s k₁) * g₀ (s k₂)) =
          if k₁ = k₂ then ∑ i : ι, q i * (g₀ i) ^ 2 else 0 := by
      intro k₁ k₂
      by_cases heq : k₁ = k₂
      · subst heq
        simp only [↓reduceIte]
        have hfact : ∑ s : Fin M → ι, pM s * (g₀ (s k₁) * g₀ (s k₁)) =
            ∏ k : Fin M, ∑ i : ι, if k = k₁ then q i * (g₀ i) ^ 2 else q i := by
          rw [Fintype.prod_sum]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          have hsplit : ∀ k : Fin M,
              (if k = k₁ then q (s k) * (g₀ (s k)) ^ 2 else q (s k)) =
                q (s k) * (if k = k₁ then (g₀ (s k)) ^ 2 else 1) := by
            intro k; split_ifs <;> ring
          simp_rw [hsplit, Finset.prod_mul_distrib]
          simp [pM, sq]
        rw [hfact, Finset.prod_eq_single k₁]
        · simp
        · intro k _ hk; simp [hk, hq]
        · intro h; exact absurd (Finset.mem_univ k₁) h
      · simp only [heq, ↓reduceIte]
        have hfact : ∑ s : Fin M → ι, pM s * (g₀ (s k₁) * g₀ (s k₂)) =
            ∏ k : Fin M, ∑ i : ι,
              if k = k₁ then q i * g₀ i else if k = k₂ then q i * g₀ i else q i := by
          rw [Fintype.prod_sum]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          have hsplit : ∀ k : Fin M,
              (if k = k₁ then q (s k) * g₀ (s k)
                else if k = k₂ then q (s k) * g₀ (s k) else q (s k)) =
                q (s k) * (if k = k₁ then g₀ (s k) else 1) *
                  (if k = k₂ then g₀ (s k) else 1) := by
            intro k
            by_cases h1 : k = k₁
            · subst h1
              simp [heq]
            · by_cases h2 : k = k₂
              · subst h2
                simp [Ne.symm heq]
              · simp [h1, h2]
          simp_rw [hsplit, Finset.prod_mul_distrib]
          simp [pM, mul_assoc]
        rw [hfact]
        refine Finset.prod_eq_zero (Finset.mem_univ k₁) ?_
        simp [hg₀_mean]
    simp_rw [hterm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [finiteVariance_eq_expect_sq_sub hq f]
  have hMne : (M : ℝ) ≠ 0 := by positivity
  rw [hsc, hiid]
  field_simp [hMne]

/-- **Sampling Complexity Threshold Theorem (Section 5 & Appendix B.2, `main.tex:261–266, 616`)**:
`M ≥ 1` i.i.d. samples achieve mean-squared error `≤ ε^2` if and only if
`M ≥ Var / ε^2`. -/
theorem sampleCount_sufficient_for_mse {ι : Type*} [Fintype ι] {q : ι → ℝ} (hq : ∑ i, q i = 1)
    {M : ℕ} (hM : 1 ≤ M) (f : ι → ℝ) {ε : ℝ} (hε : 0 < ε) :
    finiteVariance (fun s : Fin M → ι ↦ ∏ k : Fin M, q (s k))
        (fun s ↦ (M : ℝ)⁻¹ * ∑ k : Fin M, f (s k)) ≤ ε ^ 2 ↔
      finiteVariance q f / ε ^ 2 ≤ (M : ℝ) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  rw [finiteVariance_iid_mean hq hM f, div_le_iff₀ hMpos, div_le_iff₀ hε2, mul_comm]

/-! ### Formalization-note witness for Section 5 / Appendix B.2 (`‖H‖` vs `λ max_i ‖H_i‖`) -/

/-- Concrete `Z(p) = 1` witness for Section 5 & Appendix B.2 (`main.tex:264, 619`):
for `H = (1/2) X + (1/2) (-X)` (`L = 2`, `N = 1`, `λ = 1`, `p = (1/2, 1/2)`, `Z(p) = 1`),
`Q = Z`, and `|ψ⟩ = (|0⟩ + i |1⟩)/√2`, the total Hamiltonian vanishes identically (`H.totalOp = 0`,
so `‖H.totalOp‖ = 0`), yet the `Z(p) = 1` variance `qshiftQuasiProbVariance` is NOT `O(‖H‖^2 t^2)`
— in fact `qshiftQuasiProbVariance H 1 t Q ψ p (fun i ↦ [i]) = 4 t^2 + O(|t|^3)` is strictly
positive for all sufficiently small `t ≠ 0`. -/
theorem qshift_variance_zero_totalOp_pos_witness :
    ∃ (H : HamiltonianSum (EuclideanSpace ℂ Bool →L[ℂ] EuclideanSpace ℂ Bool) 2)
      (Q : EuclideanSpace ℂ Bool →L[ℂ] EuclideanSpace ℂ Bool)
      (ψ : EuclideanSpace ℂ Bool)
      (p : Fin 2 → ℝ),
      ‖ψ‖ = 1 ∧ IsSelfAdjoint Q ∧ H.totalOp = 0 ∧ H.totalWeight = 1 ∧
      (∑ i, p i = 1) ∧ quasiProbNorm p = 1 ∧
      ¬ ((fun t : ℝ ↦ qshiftQuasiProbVariance H 1 t Q ψ p (fun i ↦ [i])) =O[𝓝 (0 : ℝ)]
        (fun t : ℝ ↦ ‖H.totalOp‖ ^ 2 * t ^ 2)) := by
  let H : HamiltonianSum (EuclideanSpace ℂ Bool →L[ℂ] EuclideanSpace ℂ Bool) 2 :=
    { weights := fun _ ↦ 1 / 2
      weights_pos := fun _ ↦ by norm_num
      terms := fun i ↦ if i = 0 then qubitPauliX else -qubitPauliX
      terms_selfAdjoint := fun i ↦ by
        fin_cases i
        · simpa using qubitPauliX_isSelfAdjoint
        · simp [IsSelfAdjoint, qubitPauliX_isSelfAdjoint.star_eq] }
  let ψ : EuclideanSpace ℂ Bool :=
    WithLp.toLp 2 (fun b : Bool ↦ if b then Complex.I / Real.sqrt 2 else 1 / Real.sqrt 2)
  let p : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have hψ : ‖ψ‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ b : Bool, ‖ψ.ofLp b‖ ^ 2 = 1 := by
      simp only [Fintype.sum_bool, ψ, ↓reduceIte, Bool.false_eq_true, norm_div,
        Complex.norm_I, norm_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg 2), div_pow, one_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [hsum, Real.sqrt_one]
  have hH0 : H.totalOp = 0 := by
    simp [H, HamiltonianSum.totalOp_eq, Fin.sum_univ_two]
  have hlam : H.totalWeight = 1 := by
    simp [H, HamiltonianSum.totalWeight_eq]
  have hpsum : ∑ i : Fin 2, p i = 1 := by simp [p]
  have hpZ : quasiProbNorm p = 1 := by
    rw [quasiProbNorm_eq_one_iff hpsum]
    intro i; simp [p]
  refine ⟨H, qubitPauliZ, ψ, p, hψ, qubitPauliZ_isSelfAdjoint, hH0, hlam, hpsum, hpZ, ?_⟩
  -- If it were `O(‖0‖^2 t^2) = O(0)`, then `var(t) = 0` for all sufficiently small `t`.
  -- Yet `⟨ψ | e^{i t X} Z e^{-i t X} | ψ⟩ = 2 t + O(t^2)` while
  -- `⟨ψ | e^{-i t X} Z e^{i t X} | ψ⟩ = -2 t + O(t^2)`,
  -- so their difference is `4 t + O(t^2) ≠ 0`, forcing `var(t) > 0`!
  intro hO
  rw [hH0, norm_zero, zero_pow (by norm_num : 2 ≠ 0)] at hO
  simp only [zero_mul] at hO
  rw [Asymptotics.isBigO_iff] at hO
  obtain ⟨C, hC⟩ := hO
  rw [Metric.eventually_nhds_iff] at hC
  obtain ⟨δ, hδ_pos, hδ⟩ := hC
  have hXZ_inner : expectVal ψ (nestedCommutator qubitPauliX qubitPauliZ 1) = -2 * Complex.I := by
    rw [expectVal_eq, nestedCommutator_one, PiLp.inner_apply, Fintype.sum_bool]
    simp only [sub_apply, mul_apply_eq_comp, PiLp.sub_apply,
      qubitPauliX_apply, qubitPauliZ_apply, ψ, Bool.not_true, Bool.not_false,
      ↓reduceIte, Bool.false_eq_true, RCLike.inner_apply, map_div₀, Complex.conj_I, map_one,
      Complex.conj_ofReal]
    have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))
    field_simp [hne]
    rw [hsq]
    ring
  have hQ0 : (expectVal ψ qubitPauliZ).re = 0 := by
    rw [expectVal_eq, PiLp.inner_apply, Fintype.sum_bool]
    simp only [qubitPauliZ_apply, ψ, ↓reduceIte, Bool.false_eq_true, RCLike.inner_apply, map_div₀,
      Complex.conj_I, map_one, Complex.conj_ofReal]
    have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))
    have hval : (-1 * (Complex.I / ((Real.sqrt 2 : ℝ) : ℂ)) *
        (-Complex.I / ((Real.sqrt 2 : ℝ) : ℂ)) +
        1 * (1 / ((Real.sqrt 2 : ℝ) : ℂ)) * (1 / ((Real.sqrt 2 : ℝ) : ℂ))) = 0 := by
      field_simp [hne]
      rw [Complex.I_sq]
      ring
    rw [hval, Complex.zero_re]
  -- Compute linear approximation of `f_0(t) - f_1(t) = 4 t + O(t^2)`
  set M₀ : ℝ := (2 * ‖qubitPauliX‖) ^ 2 / 2 * Real.exp (2 * ‖qubitPauliX‖) * ‖qubitPauliZ‖
  have hrem : ∀ (s : ℝ), |s| ≤ 1 →
      |(expectVal ψ (heisenbergConj (expUnitaryOp qubitPauliX s) qubitPauliZ)).re - 2 * s| ≤
        M₀ * s ^ 2 := by
    intro s hs1
    rw [heisenbergConj_expUnitaryOp_eq_exp_ad qubitPauliX_isSelfAdjoint]
    set Y := (Complex.I * (s : ℂ)) • adCLM qubitPauliX
    have hY : ‖Y‖ ≤ 2 * ‖qubitPauliX‖ * |s| := by
      rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      calc
        |s| * ‖adCLM qubitPauliX‖ ≤ |s| * (2 * ‖qubitPauliX‖) :=
          mul_le_mul_of_nonneg_left (norm_adCLM_le _) (abs_nonneg s)
        _ = 2 * ‖qubitPauliX‖ * |s| := by ring
    have h2sum : (∑ n ∈ Finset.range 2, ((n.factorial : ℂ)⁻¹) • Y ^ n) qubitPauliZ =
        qubitPauliZ + (Complex.I * (s : ℂ)) • nestedCommutator qubitPauliX qubitPauliZ 1 := by
      simp [Finset.sum_range_succ, Y]
    have hlin : (expectVal ψ (qubitPauliZ + (Complex.I * (s : ℂ)) •
        nestedCommutator qubitPauliX qubitPauliZ 1)).re = 2 * s := by
      rw [expectVal_add, expectVal_smul, Complex.add_re, hQ0, zero_add, hXZ_inner]
      have : Complex.I * (s : ℂ) * (-2 * Complex.I) = ((2 * s : ℝ) : ℂ) := by
        calc
          Complex.I * (s : ℂ) * (-2 * Complex.I) = -2 * (Complex.I * Complex.I) * (s : ℂ) := by ring
          _ = -2 * (-1) * (s : ℂ) := by rw [Complex.I_mul_I]
          _ = ((2 * s : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.ofReal_re]
    calc
      |(expectVal ψ (NormedSpace.exp Y qubitPauliZ)).re - 2 * s|
          = |(expectVal ψ ((NormedSpace.exp Y -
              ∑ n ∈ Finset.range 2, ((n.factorial : ℂ)⁻¹) • Y ^ n) qubitPauliZ)).re| := by
        rw [← hlin, ← Complex.sub_re, ← expectVal_sub, sub_apply, h2sum]
      _ ≤ ‖expectVal ψ ((NormedSpace.exp Y -
            ∑ n ∈ Finset.range 2, ((n.factorial : ℂ)⁻¹) • Y ^ n) qubitPauliZ)‖ :=
        Complex.abs_re_le_norm _
      _ ≤ ‖(NormedSpace.exp Y -
            ∑ n ∈ Finset.range 2, ((n.factorial : ℂ)⁻¹) • Y ^ n) qubitPauliZ‖ * ‖ψ‖ ^ 2 :=
        norm_expectVal_le ψ _
      _ ≤ (‖NormedSpace.exp Y - ∑ n ∈ Finset.range 2, ((n.factorial : ℂ)⁻¹) • Y ^ n‖ *
            ‖qubitPauliZ‖) * 1 := by
        rw [hψ, one_pow]
        exact mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (by norm_num)
      _ ≤ (‖Y‖ ^ 2 / ((2 : ℕ).factorial : ℝ) * Real.exp ‖Y‖) * ‖qubitPauliZ‖ := by
        rw [mul_one]
        exact mul_le_mul_of_nonneg_right (norm_exp_sub_partialSum_le Y (by omega)) (norm_nonneg _)
      _ ≤ M₀ * s ^ 2 := by
        have hfac : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num
        rw [hfac]
        have hY_sq : ‖Y‖ ^ 2 ≤ (2 * ‖qubitPauliX‖) ^ 2 * s ^ 2 := by
          calc
            ‖Y‖ ^ 2 ≤ (2 * ‖qubitPauliX‖ * |s|) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hY 2
            _ = (2 * ‖qubitPauliX‖) ^ 2 * s ^ 2 := by rw [mul_pow, sq_abs]
        have hY_exp : Real.exp ‖Y‖ ≤ Real.exp (2 * ‖qubitPauliX‖) :=
          Real.exp_le_exp.mpr (le_trans hY (by nlinarith [norm_nonneg qubitPauliX]))
        have h0 : 0 ≤ (2 * ‖qubitPauliX‖) ^ 2 * s ^ 2 / 2 := by positivity
        calc
          ‖Y‖ ^ 2 / 2 * Real.exp ‖Y‖ * ‖qubitPauliZ‖
              ≤ ((2 * ‖qubitPauliX‖) ^ 2 * s ^ 2 / 2) * Real.exp (2 * ‖qubitPauliX‖) *
                ‖qubitPauliZ‖ := by
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            exact mul_le_mul (div_le_div_of_nonneg_right hY_sq (by positivity)) hY_exp
              (Real.exp_nonneg _) h0
          _ = M₀ * s ^ 2 := by simp only [M₀]; ring
  set t : ℝ := min (min (δ / 2) (1 / 2)) (1 / (M₀ + 1))
  have ht_pos : 0 < t := lt_min (lt_min (by positivity) (by norm_num)) (by positivity)
  have ht_lt_δ : dist t 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_left _ _)) (by linarith)
  have ht1 : |t| ≤ 1 := by
    rw [abs_of_pos ht_pos]
    exact le_trans (le_trans (min_le_left _ _) (min_le_right _ _)) (by norm_num)
  have ht_bound : t ≤ 1 / (M₀ + 1) := min_le_right _ _
  have hzero : qshiftQuasiProbVariance H 1 t qubitPauliZ ψ p (fun i ↦ [i]) = 0 := by
    have hle := hδ ht_lt_δ
    simp only [Real.norm_eq_abs, abs_zero, mul_zero] at hle
    exact abs_nonpos_iff.mp hle
  -- Evaluate variance on the 2-element uniform distribution: `((f 0 - f 1) / 2)^2 = 0 → f 0 = f 1`
  have hvar_eq :
      qshiftQuasiProbVariance H 1 t qubitPauliZ ψ p (fun i ↦ [i]) =
        (((expectVal ψ (heisenbergConj (expUnitaryOp qubitPauliX t) qubitPauliZ)).re -
          (expectVal ψ (heisenbergConj (expUnitaryOp qubitPauliX (-t)) qubitPauliZ)).re) / 2) ^
          2 := by
    rw [qshiftQuasiProbVariance, quasiProbEstimatorVariance_of_norm_eq_one hpsum hpZ,
      finiteVariance_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    have h0 : H.seqOp 1 t [0] = expUnitaryOp qubitPauliX t := by
      rw [HamiltonianSum.seqOp_eq, List.map_singleton, List.prod_singleton,
        HamiltonianSum.poolOp_eq, hlam]
      simp [H]
    have h1_conj : heisenbergConj (H.seqOp 1 t [1]) qubitPauliZ =
        heisenbergConj (expUnitaryOp qubitPauliX (-t)) qubitPauliZ := by
      have h1 : H.seqOp 1 t [1] = expUnitaryOp (-qubitPauliX) t := by
        rw [HamiltonianSum.seqOp_eq, List.map_singleton, List.prod_singleton,
          HamiltonianSum.poolOp_eq, hlam]
        simp [H]
      have hneg_sa : IsSelfAdjoint (-qubitPauliX) := by
        simp [IsSelfAdjoint, qubitPauliX_isSelfAdjoint.star_eq]
      rw [h1, heisenbergConj_expUnitaryOp_eq_exp_ad hneg_sa,
        heisenbergConj_expUnitaryOp_eq_exp_ad qubitPauliX_isSelfAdjoint]
      congr 2
      apply ContinuousLinearMap.ext
      intro b
      simp only [smul_apply, neg_apply, adCLM_apply, Complex.ofReal_neg,
        mul_neg, neg_smul, neg_mul]
      rw [← smul_neg]
      congr 1
      abel
    rw [h0, h1_conj]
    simp only [p]
    ring
  rw [hvar_eq] at hzero
  have hfeq : (expectVal ψ (heisenbergConj (expUnitaryOp qubitPauliX t) qubitPauliZ)).re =
      (expectVal ψ (heisenbergConj (expUnitaryOp qubitPauliX (-t)) qubitPauliZ)).re := by
    have hsq0 : ((expectVal ψ (heisenbergConj (expUnitaryOp qubitPauliX t) qubitPauliZ)).re -
        (expectVal ψ (heisenbergConj (expUnitaryOp qubitPauliX (-t)) qubitPauliZ)).re) / 2 = 0 :=
      sq_eq_zero_iff.mp hzero
    linarith
  have hr1 := hrem t ht1
  have hr2 := hrem (-t) (by simpa [abs_neg] using ht1)
  rw [← hfeq] at hr2
  have h4t : 4 * t ≤ 2 * M₀ * t ^ 2 := by
    have htri := abs_sub_le (2 * t)
      (expectVal ψ (heisenbergConj (expUnitaryOp qubitPauliX t) qubitPauliZ)).re (2 * (-t))
    rw [abs_sub_comm (2 * t)
      (expectVal ψ (heisenbergConj (expUnitaryOp qubitPauliX t) qubitPauliZ)).re] at htri
    have h4 : |2 * t - 2 * (-t)| = 4 * t := by
      rw [show 2 * t - 2 * (-t) = 4 * t by ring, abs_of_pos (by linarith)]
    rw [h4] at htri
    have hneg_sq : (-t) ^ 2 = t ^ 2 := by ring
    rw [hneg_sq] at hr2
    linarith
  have hdiv : 2 ≤ M₀ * t := by nlinarith
  have hprod : (M₀ + 1) * t ≤ 1 := by
    have hpos : 0 < M₀ + 1 := by positivity
    have := mul_le_mul_of_nonneg_left ht_bound (le_of_lt hpos)
    rwa [mul_one_div_cancel (ne_of_gt hpos)] at this
  nlinarith

end Papers.arxiv_2604_26263
