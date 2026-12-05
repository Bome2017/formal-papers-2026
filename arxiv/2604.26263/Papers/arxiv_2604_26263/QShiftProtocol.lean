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
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2604_26263.QShiftAlgebra
public import Papers.arxiv_2604_26263.QShiftLift
public import Papers.arxiv_2604_26263.Trotter

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The `(N, r)`-qSHIFT Protocol: Error Bounds, Parity Scaling, `r = 2` System & Gate Complexity

Formalizes Section 3 (The qSHIFT protocol), Algorithm 1, Section 5 / Table 1 gate complexity and
the `r → ∞` no-fast-forwarding limit, and Appendix B.1 of Sangjin Lee and Sangkook Choi,
*"qSHIFT: An Adaptive Sampling Protocol for Higher-Order Quantum Simulation"*
(`arXiv:2604.26263`, `main.tex:139–210, 254–361, 475–584`).

## Main definitions

* `Papers.arxiv_2604_26263.qshiftRoundEnsembleOp`: single adaptive qSHIFT round ensemble operator
  (`main.tex:151, 326`).
* `Papers.arxiv_2604_26263.qshiftMultiRoundEnsembleOp`: `k`-round adaptive `(k * r, r)`-qSHIFT
  ensemble operator (`main.tex:199, 525`).
* `Papers.arxiv_2604_26263.qshiftGenRoundEnsembleOp`: generalized unequal-round adaptive qSHIFT
  protocol for arbitrary round sizes `rs` summing to `N` (`main.tex:209`).
* `Papers.arxiv_2604_26263.histOrderedPairCount`: ordered pair count in reversed history needed
  for the exact `(N, r = 2)` closed-form quasi-probabilities.

## Main results

* `Papers.arxiv_2604_26263.qshiftRoundEnsembleOp_taylor_match`: exact order-by-order Taylor
  matching for `q = 0, 1, …, r` (Algorithm 1, `main.tex:326–340`).
* `Papers.arxiv_2604_26263.qshiftRoundEnsembleOp_error_le`,
  `qshiftMultiRoundEnsembleOp_error_le`, `qshiftMultiRoundEnsembleOp_expectVal_error_isBigO`:
  explicit non-asymptotic and asymptotic `O(|t|^{r+1})` error bounds (`main.tex:205, 527`).
* `Papers.arxiv_2604_26263.qshiftGenRoundEnsembleOp_error_le`: explicit `O(|t|^{r_top + 1})`
  error bound for the generalized unequal-round protocol (`main.tex:209`).
* `Papers.arxiv_2604_26263.qshiftMultiRoundEnsembleOp_leading_error_even`,
  `qshiftMultiRoundEnsembleOp_leading_error_odd`,
  `qshift_r2_uniform_N_cube_counterexample`: exact `N`-scaling parity law (`Θ((λ t)^{r+1}/N^r)`
  for even `r`, `O((λ t)^{r+1}/N^{r+1})` for odd `r` and `O(|t|^{r+2})` for even `k`) and concrete
  `r = 2` witness refuting a uniform `O((λ t)^3 / N^3)` bound (`main.tex:205, 297`).
* `Papers.arxiv_2604_26263.qshift_r2_row_col_sum`, `qshift_r2_offdiag`, `qshift_r2_diag`,
  `qshift_r2_paper_eq179_counterexample`: proof of Eq. (178), exact repaired closed-form `(N, 2)`
  solution, and concrete witness refuting literal Eq. (179) (`main.tex:178–179`).
* `Papers.arxiv_2604_26263.qshift_gate_complexity_sufficient`,
  `qshift_gate_complexity_tendsto_linear`: Table 1 gate complexity `O((λ t)^{1+1/r} / ε^{1/r})`
  and optimal `O(λ t)` limit as `r → ∞` (`main.tex:257, 271, 297`).
-/

public section

namespace Papers.arxiv_2604_26263

open scoped BigOperators Topology

/-! ### Single-round, multi-round, and generalized unequal-round qSHIFT operators -/

/-- Single adaptive qSHIFT round ensemble operator conditioned on prior outer-to-inner history
`hist`: `∑_{\vec{s} ∈ [L]^r} p_{\vec{s}} (V_{hist} V_{\vec{s}})† Q (V_{hist} V_{\vec{s}})`
(`main.tex:151, 326`). -/
noncomputable def qshiftRoundEnsembleOp {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [Star A]
    {L : ℕ} (H : HamiltonianSum A L) (N r : ℕ) (hist : List (Fin L)) (t : ℝ) (Q : A) : A :=
  ∑ s : Fin r → Fin L,
    (qshiftQuasiProb H.probWeight r hist s : ℂ) •
      heisenbergConj (H.outerSeqOp N t (List.ofFn s ++ hist)) Q

/-- Multi-round adaptive `(N = k * r, r)`-qSHIFT ensemble operator across `k` adaptive rounds of
size `r` (`main.tex:199, 525`). -/
noncomputable def qshiftMultiRoundEnsembleOp {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [Star A]
    {L : ℕ} (H : HamiltonianSum A L) (r k : ℕ) (t : ℝ) (Q : A) : A :=
  ∑ seqs : Fin k → Fin r → Fin L,
    (qshiftMultiRoundWeight H.probWeight r k seqs : ℂ) •
      heisenbergConj (H.outerSeqOp (k * r) t (concatRounds seqs)) Q

/-- Generalized unequal-round adaptive qSHIFT operator (`main.tex:209`): given any normalized prior
history ensemble `{(w_α, hist_α)}` of total length `N - r`, applies a final adaptive round of size
`r` conditioned on each `hist_α`. -/
noncomputable def qshiftGenRoundEnsembleOp {A ι : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [Star A] [Fintype ι] {L : ℕ} (H : HamiltonianSum A L) (N r : ℕ)
    (w : ι → ℝ) (hists : ι → List (Fin L)) (t : ℝ) (Q : A) : A :=
  ∑ α : ι, (w α : ℂ) • qshiftRoundEnsembleOp H N r (hists α) t Q

/-- Exact order-by-order Taylor matching (Algorithm 1, `main.tex:326–340`): for every `q ≤ r`,
the degree-`q` homogeneous term of `qshiftRoundEnsembleOp` matches the degree-`q` term of ideal
time evolution `exp(i ((r + |hist|) t / N) H) Q exp(-i ((r + |hist|) t / N) H)`. -/
theorem qshiftRoundEnsembleOp_taylor_match {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [Star A] {L : ℕ} [NeZero L] (H : HamiltonianSum A L) (r : ℕ) (hist : List (Fin L))
    {q : ℕ} (hq : q ≤ r) :
    ∑ s : Fin r → Fin L,
        (qshiftQuasiProb H.probWeight r hist s : ℂ) •
          evalFPSDeg H.terms (expSeq (List.ofFn s ++ hist)) q =
      evalFPSDeg H.terms (expTarget (((r + hist.length : ℕ) : ℝ) • H.probWeight)) q := by
  have hmatch := qshiftRoundFPS_matches_up_to (r := r) H.sum_probWeight hist
  have hdeg : evalFPSDeg H.terms (fpsMul (qshiftRoundFPS H.probWeight r hist) (expSeq hist)) q =
      evalFPSDeg H.terms (expTarget (((r + hist.length : ℕ) : ℝ) • H.probWeight)) q :=
    evalFPSDeg_congr H.terms fun w hw ↦ hmatch w (by omega)
  rw [← hdeg, qshiftRoundFPS_eq, fpsMul_finset_sum_left, evalFPSDeg_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [fpsMul_smul_left, evalFPSDeg_smul, expSeq_append]

/-- **Explicit Single-Round qSHIFT Error Bound** (Section 3 & Appendix B.1,
`main.tex:156, 511–520`): for any complete normed `ℂ`-algebra `A`, `L ≥ 1`, `N ≥ 1`, round size
`r`, and arbitrary prior history `hist`, the error after one adaptive round is explicitly bounded
by `O(|t|^{r+1})`. -/
theorem qshiftRoundEnsembleOp_error_le {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [StarRing A] [ContinuousStar A] [CompleteSpace A] [StarModule ℂ A] {L : ℕ} [NeZero L]
    (H : HamiltonianSum A L) {N : ℕ} (hN : 1 ≤ N) (r : ℕ) (hist : List (Fin L)) (t : ℝ)
    (Q : A) :
    ‖qshiftRoundEnsembleOp H N r hist t Q -
        heisenbergConj
          (expUnitaryOp H.totalOp (((r + hist.length : ℕ) : ℝ) * t / (N : ℝ))) Q‖ ≤
      (quasiProbNorm (qshiftQuasiProb H.probWeight r hist) + 1) *
        (2 * H.maxTermNorm *
          (((r + hist.length : ℕ) : ℝ) * H.totalWeight * |t| / (N : ℝ))) ^ (r + 1) /
          ((r + 1).factorial : ℝ) *
        Real.exp (2 * H.maxTermNorm *
          (((r + hist.length : ℕ) : ℝ) * H.totalWeight * |t| / (N : ℝ))) * ‖Q‖ := by
  set τ : ℝ := t * H.totalWeight / (N : ℝ)
  set m : ℕ := r + hist.length
  set P : A →L[ℂ] A := ∑ d ∈ Finset.range (r + 1),
    ((Complex.I * (τ : ℂ)) ^ d) • evalFPSDeg H.terms (expTarget ((m : ℝ) • H.probWeight)) d
  have hP_eq :
      ∑ s : Fin r → Fin L, (qshiftQuasiProb H.probWeight r hist s : ℂ) •
          (∑ d ∈ Finset.range (r + 1),
            ((Complex.I * (τ : ℂ)) ^ d) •
              evalFPSDeg H.terms (expSeq (List.ofFn s ++ hist)) d) Q = P Q := by
    dsimp only [P]
    simp_rw [FunLike.coe_sum, Finset.sum_apply, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd_le : d ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
    have hsm : ∀ s : Fin r → Fin L,
        (qshiftQuasiProb H.probWeight r hist s : ℂ) •
            (((Complex.I * (τ : ℂ)) ^ d) •
              evalFPSDeg H.terms (expSeq (List.ofFn s ++ hist)) d) Q =
          ((Complex.I * (τ : ℂ)) ^ d) •
            (((qshiftQuasiProb H.probWeight r hist s : ℂ) •
              evalFPSDeg H.terms (expSeq (List.ofFn s ++ hist)) d) Q) := by
      intro s; rw [smul_apply, smul_apply, smul_comm]
    simp_rw [hsm, ← Finset.smul_sum]
    have hsum_apply :
        ∑ s : Fin r → Fin L,
            ((qshiftQuasiProb H.probWeight r hist s : ℂ) •
              evalFPSDeg H.terms (expSeq (List.ofFn s ++ hist)) d) Q =
          (∑ s : Fin r → Fin L, (qshiftQuasiProb H.probWeight r hist s : ℂ) •
            evalFPSDeg H.terms (expSeq (List.ofFn s ++ hist)) d) Q := by
      simp
    rw [hsum_apply, qshiftRoundEnsembleOp_taylor_match H r hist hd_le]
    simp [m, smul_apply]
  have hM0 : 0 ≤ H.maxTermNorm := H.maxTermNorm_nonneg
  have hlam0 : 0 ≤ H.totalWeight := H.totalWeight_nonneg
  set R : ℝ := 2 * H.maxTermNorm * ((m : ℝ) * H.totalWeight * |t| / (N : ℝ))
  have hτ_eq : ∀ s : Fin r → Fin L,
      2 * H.maxTermNorm * |τ| * (((List.ofFn s ++ hist).length : ℕ) : ℝ) = R := by
    intro s
    simp only [τ, R, m, List.length_append, List.length_ofFn, abs_div, abs_mul,
      abs_of_nonneg hlam0, Nat.abs_cast]
    ring
  have h1 : ‖qshiftRoundEnsembleOp H N r hist t Q - P Q‖ ≤
      quasiProbNorm (qshiftQuasiProb H.probWeight r hist) *
        (R ^ (r + 1) / ((r + 1).factorial : ℝ) * Real.exp R * ‖Q‖) := by
    rw [qshiftRoundEnsembleOp, ← hP_eq, ← Finset.sum_sub_distrib]
    calc
      ‖∑ s : Fin r → Fin L,
          ((qshiftQuasiProb H.probWeight r hist s : ℂ) •
              heisenbergConj (H.outerSeqOp N t (List.ofFn s ++ hist)) Q -
            (qshiftQuasiProb H.probWeight r hist s : ℂ) •
              (∑ d ∈ Finset.range (r + 1),
                ((Complex.I * (τ : ℂ)) ^ d) •
                  evalFPSDeg H.terms (expSeq (List.ofFn s ++ hist)) d) Q)‖
          ≤ ∑ s : Fin r → Fin L,
            ‖(qshiftQuasiProb H.probWeight r hist s : ℂ) •
              (heisenbergConj (H.outerSeqOp N t (List.ofFn s ++ hist)) Q -
                (∑ d ∈ Finset.range (r + 1),
                  ((Complex.I * (τ : ℂ)) ^ d) •
                    evalFPSDeg H.terms (expSeq (List.ofFn s ++ hist)) d) Q)‖ := by
        simp_rw [← smul_sub]
        exact norm_sum_le _ _
      _ ≤ ∑ s : Fin r → Fin L,
            |qshiftQuasiProb H.probWeight r hist s| *
              (R ^ (r + 1) / ((r + 1).factorial : ℝ) * Real.exp R * ‖Q‖) := by
        refine Finset.sum_le_sum fun s _ ↦ ?_
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [heisenbergConj_outerSeqOp_eq_seqConjCLM, ← sub_apply]
        calc
          ‖(seqConjCLM H.terms (List.ofFn s ++ hist) τ -
              ∑ d ∈ Finset.range (r + 1), ((Complex.I * (τ : ℂ)) ^ d) •
                evalFPSDeg H.terms (expSeq (List.ofFn s ++ hist)) d) Q‖
              ≤ ‖seqConjCLM H.terms (List.ofFn s ++ hist) τ -
                  ∑ d ∈ Finset.range (r + 1), ((Complex.I * (τ : ℂ)) ^ d) •
                    evalFPSDeg H.terms (expSeq (List.ofFn s ++ hist)) d‖ * ‖Q‖ :=
            ContinuousLinearMap.le_opNorm _ Q
          _ ≤ (R ^ (r + 1) / ((r + 1).factorial : ℝ) * Real.exp R) * ‖Q‖ := by
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg Q)
            have hbd := norm_seqConjCLM_sub_partialSum_le H.terms H.norm_term_le_maxTermNorm hM0
              (List.ofFn s ++ hist) τ (m := r + 1)
            rwa [hτ_eq s] at hbd
      _ = quasiProbNorm (qshiftQuasiProb H.probWeight r hist) *
            (R ^ (r + 1) / ((r + 1).factorial : ℝ) * Real.exp R * ‖Q‖) := by
        rw [← Finset.sum_mul, quasiProbNorm_eq]
  have h2 : ‖heisenbergConj (expUnitaryOp H.totalOp ((m : ℝ) * t / (N : ℝ))) Q - P Q‖ ≤
      R ^ (r + 1) / ((r + 1).factorial : ℝ) * Real.exp R * ‖Q‖ :=
    norm_ideal_sub_partialSum_le H hN m t Q (Nat.succ_pos r)
  have htri : qshiftRoundEnsembleOp H N r hist t Q -
      heisenbergConj (expUnitaryOp H.totalOp ((m : ℝ) * t / (N : ℝ))) Q =
      (qshiftRoundEnsembleOp H N r hist t Q - P Q) -
        (heisenbergConj (expUnitaryOp H.totalOp ((m : ℝ) * t / (N : ℝ))) Q - P Q) := by abel
  calc
    ‖qshiftRoundEnsembleOp H N r hist t Q -
        heisenbergConj (expUnitaryOp H.totalOp ((m : ℝ) * t / (N : ℝ))) Q‖
        ≤ ‖qshiftRoundEnsembleOp H N r hist t Q - P Q‖ +
          ‖heisenbergConj (expUnitaryOp H.totalOp ((m : ℝ) * t / (N : ℝ))) Q - P Q‖ := by
      rw [htri]; exact norm_sub_le _ _
    _ ≤ quasiProbNorm (qshiftQuasiProb H.probWeight r hist) *
          (R ^ (r + 1) / ((r + 1).factorial : ℝ) * Real.exp R * ‖Q‖) +
        R ^ (r + 1) / ((r + 1).factorial : ℝ) * Real.exp R * ‖Q‖ := add_le_add h1 h2
    _ = (quasiProbNorm (qshiftQuasiProb H.probWeight r hist) + 1) *
          R ^ (r + 1) / ((r + 1).factorial : ℝ) * Real.exp R * ‖Q‖ := by ring

/-- **Explicit Generalized Unequal-Round qSHIFT Error Bound (`main.tex:209`)**:
for any prior history ensemble `{(w_α, hists_α)}` with `∑ w_α = 1` and uniform length
`r + |hists_α| = N`, running a final adaptive round of size `r` achieves explicit `O(|t|^{r+1})`
accuracy. -/
theorem qshiftGenRoundEnsembleOp_error_le {A ι : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [StarRing A] [ContinuousStar A] [CompleteSpace A] [StarModule ℂ A] [Fintype ι]
    {L : ℕ} [NeZero L] (H : HamiltonianSum A L) {N r : ℕ} (hN : 1 ≤ N)
    {w : ι → ℝ} (hw : ∑ α, w α = 1) (hists : ι → List (Fin L))
    (hlen : ∀ α, r + (hists α).length = N) (t : ℝ) (Q : A) :
    ‖qshiftGenRoundEnsembleOp H N r w hists t Q - heisenbergConj (expUnitaryOp H.totalOp t) Q‖ ≤
      (∑ α : ι, |w α| * (quasiProbNorm (qshiftQuasiProb H.probWeight r (hists α)) + 1)) *
        (2 * H.maxTermNorm * H.totalWeight * |t|) ^ (r + 1) / ((r + 1).factorial : ℝ) *
        Real.exp (2 * H.maxTermNorm * H.totalWeight * |t|) * ‖Q‖ := by
  have hNne : (N : ℝ) ≠ 0 := by positivity
  have hsumC : (∑ α : ι, (w α : ℂ)) = 1 := by exact_mod_cast hw
  have hdiff :
      qshiftGenRoundEnsembleOp H N r w hists t Q - heisenbergConj (expUnitaryOp H.totalOp t) Q =
        ∑ α : ι, (w α : ℂ) •
          (qshiftRoundEnsembleOp H N r (hists α) t Q -
            heisenbergConj (expUnitaryOp H.totalOp t) Q) := by
    simp only [qshiftGenRoundEnsembleOp, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
      hsumC, one_smul]
  rw [hdiff]
  calc
    ‖∑ α : ι, (w α : ℂ) •
        (qshiftRoundEnsembleOp H N r (hists α) t Q -
          heisenbergConj (expUnitaryOp H.totalOp t) Q)‖
        ≤ ∑ α : ι, ‖(w α : ℂ) •
          (qshiftRoundEnsembleOp H N r (hists α) t Q -
            heisenbergConj (expUnitaryOp H.totalOp t) Q)‖ := norm_sum_le _ _
    _ ≤ ∑ α : ι, |w α| *
          ((quasiProbNorm (qshiftQuasiProb H.probWeight r (hists α)) + 1) *
            (2 * H.maxTermNorm * H.totalWeight * |t|) ^ (r + 1) / ((r + 1).factorial : ℝ) *
            Real.exp (2 * H.maxTermNorm * H.totalWeight * |t|) * ‖Q‖) := by
      refine Finset.sum_le_sum fun α _ ↦ ?_
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have hbd := qshiftRoundEnsembleOp_error_le H hN r (hists α) t Q
      rw [hlen α] at hbd
      have ht_simp : (N : ℝ) * t / (N : ℝ) = t := by field_simp [hNne]
      have hR_simp : (N : ℝ) * H.totalWeight * |t| / (N : ℝ) = H.totalWeight * |t| := by
        field_simp [hNne]
      rw [ht_simp, hR_simp] at hbd
      simpa only [mul_assoc] using hbd
    _ = (∑ α : ι, |w α| * (quasiProbNorm (qshiftQuasiProb H.probWeight r (hists α)) + 1)) *
          (2 * H.maxTermNorm * H.totalWeight * |t|) ^ (r + 1) / ((r + 1).factorial : ℝ) *
          Real.exp (2 * H.maxTermNorm * H.totalWeight * |t|) * ‖Q‖ := by
      have hfac : ∀ α : ι,
          |w α| * ((quasiProbNorm (qshiftQuasiProb H.probWeight r (hists α)) + 1) *
            (2 * H.maxTermNorm * H.totalWeight * |t|) ^ (r + 1) / ((r + 1).factorial : ℝ) *
            Real.exp (2 * H.maxTermNorm * H.totalWeight * |t|) * ‖Q‖) =
          (|w α| * (quasiProbNorm (qshiftQuasiProb H.probWeight r (hists α)) + 1)) *
            ((2 * H.maxTermNorm * H.totalWeight * |t|) ^ (r + 1) / ((r + 1).factorial : ℝ) *
            Real.exp (2 * H.maxTermNorm * H.totalWeight * |t|) * ‖Q‖) := fun α ↦ by ring
      simp_rw [hfac, ← Finset.sum_mul]
      ring

/-- **Explicit Multi-Round Adaptive `(k * r, r)`-qSHIFT Error Bound** (`main.tex:205, 527`):
for any complete normed `ℂ`-algebra `A`, `L ≥ 1`, `r ≥ 1`, `k ≥ 1` (`N = k * r`),
`‖qshiftMultiRoundEnsembleOp H r k t Q - U(t)† Q U(t)‖ ≤
(Z_k + 1) * (2 M λ |t|)^{r+1} / (r+1)! · exp(2 M λ |t|) · ‖Q‖`. -/
theorem qshiftMultiRoundEnsembleOp_error_le {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [StarRing A] [ContinuousStar A] [CompleteSpace A] [StarModule ℂ A] {L : ℕ} [NeZero L]
    (H : HamiltonianSum A L) {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) (t : ℝ) (Q : A) :
    ‖qshiftMultiRoundEnsembleOp H r k t Q - heisenbergConj (expUnitaryOp H.totalOp t) Q‖ ≤
      (quasiProbNorm (qshiftMultiRoundWeight H.probWeight r k) + 1) *
        (2 * H.maxTermNorm * H.totalWeight * |t|) ^ (r + 1) / ((r + 1).factorial : ℝ) *
        Real.exp (2 * H.maxTermNorm * H.totalWeight * |t|) * ‖Q‖ := by
  set N : ℕ := k * r
  have hN : 1 ≤ N := Nat.mul_pos hk hr
  have hNne : (N : ℝ) ≠ 0 := by positivity
  set τ : ℝ := t * H.totalWeight / (N : ℝ)
  set P : A →L[ℂ] A := ∑ d ∈ Finset.range (r + 1),
    ((Complex.I * (τ : ℂ)) ^ d) • evalFPSDeg H.terms (expTarget ((N : ℝ) • H.probWeight)) d
  have hP_eq :
      ∑ seqs : Fin k → Fin r → Fin L, (qshiftMultiRoundWeight H.probWeight r k seqs : ℂ) •
          (∑ d ∈ Finset.range (r + 1),
            ((Complex.I * (τ : ℂ)) ^ d) •
              evalFPSDeg H.terms (expSeq (concatRounds seqs)) d) Q = P Q := by
    dsimp only [P]
    simp_rw [FunLike.coe_sum, Finset.sum_apply, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd_le : d ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
    have hsm : ∀ seqs : Fin k → Fin r → Fin L,
        (qshiftMultiRoundWeight H.probWeight r k seqs : ℂ) •
            (((Complex.I * (τ : ℂ)) ^ d) •
              evalFPSDeg H.terms (expSeq (concatRounds seqs)) d) Q =
          ((Complex.I * (τ : ℂ)) ^ d) •
            (((qshiftMultiRoundWeight H.probWeight r k seqs : ℂ) •
              evalFPSDeg H.terms (expSeq (concatRounds seqs)) d) Q) := by
      intro seqs; rw [smul_apply, smul_apply, smul_comm]
    simp_rw [hsm, ← Finset.smul_sum]
    have hsum_apply :
        ∑ seqs : Fin k → Fin r → Fin L,
            ((qshiftMultiRoundWeight H.probWeight r k seqs : ℂ) •
              evalFPSDeg H.terms (expSeq (concatRounds seqs)) d) Q =
          evalFPSDeg H.terms (qshiftMultiRoundFPS H.probWeight r k) d Q := by
      rw [qshiftMultiRoundFPS_eq, evalFPSDeg_sum]
      simp [evalFPSDeg_smul]
    rw [hsum_apply]
    have hdeg : evalFPSDeg H.terms (qshiftMultiRoundFPS H.probWeight r k) d =
        evalFPSDeg H.terms (expTarget ((N : ℝ) • H.probWeight)) d :=
      evalFPSDeg_congr H.terms fun w hw ↦
        qshiftMultiRoundFPS_matches_up_to H.sum_probWeight hk w (by omega)
    rw [hdeg]
    simp [smul_apply]
  have hM0 : 0 ≤ H.maxTermNorm := H.maxTermNorm_nonneg
  have hlam0 : 0 ≤ H.totalWeight := H.totalWeight_nonneg
  set R : ℝ := 2 * H.maxTermNorm * H.totalWeight * |t|
  have hτ_eq : ∀ seqs : Fin k → Fin r → Fin L,
      2 * H.maxTermNorm * |τ| * (((concatRounds seqs).length : ℕ) : ℝ) = R := by
    intro seqs
    rw [concatRounds_length]
    simp only [τ, R, N, abs_div, abs_mul, abs_of_nonneg hlam0, Nat.abs_cast]
    have hkr : ((k * r : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hkr]
  have h1 : ‖qshiftMultiRoundEnsembleOp H r k t Q - P Q‖ ≤
      quasiProbNorm (qshiftMultiRoundWeight H.probWeight r k) *
        (R ^ (r + 1) / ((r + 1).factorial : ℝ) * Real.exp R * ‖Q‖) := by
    rw [qshiftMultiRoundEnsembleOp, ← hP_eq, ← Finset.sum_sub_distrib]
    calc
      ‖∑ seqs : Fin k → Fin r → Fin L,
          ((qshiftMultiRoundWeight H.probWeight r k seqs : ℂ) •
              heisenbergConj (H.outerSeqOp N t (concatRounds seqs)) Q -
            (qshiftMultiRoundWeight H.probWeight r k seqs : ℂ) •
              (∑ d ∈ Finset.range (r + 1),
                ((Complex.I * (τ : ℂ)) ^ d) •
                  evalFPSDeg H.terms (expSeq (concatRounds seqs)) d) Q)‖
          ≤ ∑ seqs : Fin k → Fin r → Fin L,
            ‖(qshiftMultiRoundWeight H.probWeight r k seqs : ℂ) •
              (heisenbergConj (H.outerSeqOp N t (concatRounds seqs)) Q -
                (∑ d ∈ Finset.range (r + 1),
                  ((Complex.I * (τ : ℂ)) ^ d) •
                    evalFPSDeg H.terms (expSeq (concatRounds seqs)) d) Q)‖ := by
        simp_rw [← smul_sub]
        exact norm_sum_le _ _
      _ ≤ ∑ seqs : Fin k → Fin r → Fin L,
            |qshiftMultiRoundWeight H.probWeight r k seqs| *
              (R ^ (r + 1) / ((r + 1).factorial : ℝ) * Real.exp R * ‖Q‖) := by
        refine Finset.sum_le_sum fun seqs _ ↦ ?_
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [heisenbergConj_outerSeqOp_eq_seqConjCLM, ← sub_apply]
        calc
          ‖(seqConjCLM H.terms (concatRounds seqs) τ -
              ∑ d ∈ Finset.range (r + 1), ((Complex.I * (τ : ℂ)) ^ d) •
                evalFPSDeg H.terms (expSeq (concatRounds seqs)) d) Q‖
              ≤ ‖seqConjCLM H.terms (concatRounds seqs) τ -
                  ∑ d ∈ Finset.range (r + 1), ((Complex.I * (τ : ℂ)) ^ d) •
                    evalFPSDeg H.terms (expSeq (concatRounds seqs)) d‖ * ‖Q‖ :=
            ContinuousLinearMap.le_opNorm _ Q
          _ ≤ (R ^ (r + 1) / ((r + 1).factorial : ℝ) * Real.exp R) * ‖Q‖ := by
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg Q)
            have hbd := norm_seqConjCLM_sub_partialSum_le H.terms H.norm_term_le_maxTermNorm hM0
              (concatRounds seqs) τ (m := r + 1)
            rwa [hτ_eq seqs] at hbd
      _ = quasiProbNorm (qshiftMultiRoundWeight H.probWeight r k) *
            (R ^ (r + 1) / ((r + 1).factorial : ℝ) * Real.exp R * ‖Q‖) := by
        rw [← Finset.sum_mul, quasiProbNorm_eq]
  have h2 : ‖heisenbergConj (expUnitaryOp H.totalOp t) Q - P Q‖ ≤
      R ^ (r + 1) / ((r + 1).factorial : ℝ) * Real.exp R * ‖Q‖ := by
    have hbd := norm_ideal_sub_partialSum_le H hN N t Q (Nat.succ_pos r)
    have ht_simp : (N : ℝ) * t / (N : ℝ) = t := by field_simp [hNne]
    have hR_simp : (N : ℝ) * H.totalWeight * |t| / (N : ℝ) = H.totalWeight * |t| := by
      field_simp [hNne]
    rw [ht_simp, hR_simp] at hbd
    simpa only [R, mul_assoc] using hbd
  have htri : qshiftMultiRoundEnsembleOp H r k t Q - heisenbergConj (expUnitaryOp H.totalOp t) Q =
      (qshiftMultiRoundEnsembleOp H r k t Q - P Q) -
        (heisenbergConj (expUnitaryOp H.totalOp t) Q - P Q) := by abel
  calc
    ‖qshiftMultiRoundEnsembleOp H r k t Q - heisenbergConj (expUnitaryOp H.totalOp t) Q‖
        ≤ ‖qshiftMultiRoundEnsembleOp H r k t Q - P Q‖ +
          ‖heisenbergConj (expUnitaryOp H.totalOp t) Q - P Q‖ := by
      rw [htri]; exact norm_sub_le _ _
    _ ≤ quasiProbNorm (qshiftMultiRoundWeight H.probWeight r k) *
          (R ^ (r + 1) / ((r + 1).factorial : ℝ) * Real.exp R * ‖Q‖) +
        R ^ (r + 1) / ((r + 1).factorial : ℝ) * Real.exp R * ‖Q‖ := add_le_add h1 h2
    _ = (quasiProbNorm (qshiftMultiRoundWeight H.probWeight r k) + 1) *
          R ^ (r + 1) / ((r + 1).factorial : ℝ) * Real.exp R * ‖Q‖ := by ring

/-- Asymptotic expectation-value error `⟨Q(t)⟩_U - ⟨Q(t)⟩_qSHIFT = O(|t|^{r+1})` as `t → 0`
(`main.tex:205, 251, 527`). -/
theorem qshiftMultiRoundEnsembleOp_expectVal_error_isBigO {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {L : ℕ} [NeZero L]
    (H : HamiltonianSum (E →L[ℂ] E) L) {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k)
    (Q : E →L[ℂ] E) (ψ : E) :
    (fun t : ℝ ↦ expectVal ψ (heisenbergConj (expUnitaryOp H.totalOp t) Q) -
        expectVal ψ (qshiftMultiRoundEnsembleOp H r k t Q)) =O[𝓝 (0 : ℝ)]
      (fun t : ℝ ↦ |t| ^ (r + 1)) := by
  have hM0 : 0 ≤ H.maxTermNorm := H.maxTermNorm_nonneg
  have hlam0 : 0 ≤ H.totalWeight := H.totalWeight_nonneg
  have hZ0 : 0 ≤ quasiProbNorm (qshiftMultiRoundWeight H.probWeight r k) := quasiProbNorm_nonneg _
  set C : ℝ := (quasiProbNorm (qshiftMultiRoundWeight H.probWeight r k) + 1) *
    (2 * H.maxTermNorm * H.totalWeight) ^ (r + 1) / ((r + 1).factorial : ℝ) *
    Real.exp (2 * H.maxTermNorm * H.totalWeight) * ‖Q‖ * ‖ψ‖ ^ 2
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with t ht
  have ht1 : |t| ≤ 1 := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht; exact le_of_lt ht
  rw [← expectVal_sub, ← neg_sub, expectVal_neg, norm_neg, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg (abs_nonneg t) _)]
  calc
    ‖expectVal ψ (qshiftMultiRoundEnsembleOp H r k t Q -
        heisenbergConj (expUnitaryOp H.totalOp t) Q)‖
        ≤ ‖qshiftMultiRoundEnsembleOp H r k t Q -
            heisenbergConj (expUnitaryOp H.totalOp t) Q‖ * ‖ψ‖ ^ 2 := norm_expectVal_le ψ _
    _ ≤ ((quasiProbNorm (qshiftMultiRoundWeight H.probWeight r k) + 1) *
          (2 * H.maxTermNorm * H.totalWeight * |t|) ^ (r + 1) / ((r + 1).factorial : ℝ) *
          Real.exp (2 * H.maxTermNorm * H.totalWeight * |t|) * ‖Q‖) * ‖ψ‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (qshiftMultiRoundEnsembleOp_error_le H hr hk t Q) (sq_nonneg _)
    _ ≤ C * |t| ^ (r + 1) := by
      have hpow : (2 * H.maxTermNorm * H.totalWeight * |t|) ^ (r + 1) =
          (2 * H.maxTermNorm * H.totalWeight) ^ (r + 1) * |t| ^ (r + 1) := mul_pow _ _ _
      rw [hpow]
      have hexp : Real.exp (2 * H.maxTermNorm * H.totalWeight * |t|) ≤
          Real.exp (2 * H.maxTermNorm * H.totalWeight) :=
        Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hM0 hlam0])
      calc
        (quasiProbNorm (qshiftMultiRoundWeight H.probWeight r k) + 1) *
            ((2 * H.maxTermNorm * H.totalWeight) ^ (r + 1) * |t| ^ (r + 1)) /
            ((r + 1).factorial : ℝ) *
            Real.exp (2 * H.maxTermNorm * H.totalWeight * |t|) * ‖Q‖ * ‖ψ‖ ^ 2
            = ((quasiProbNorm (qshiftMultiRoundWeight H.probWeight r k) + 1) *
                (2 * H.maxTermNorm * H.totalWeight) ^ (r + 1) / ((r + 1).factorial : ℝ) *
                Real.exp (2 * H.maxTermNorm * H.totalWeight * |t|) * ‖Q‖ * ‖ψ‖ ^ 2) *
              |t| ^ (r + 1) := by ring
        _ ≤ C * |t| ^ (r + 1) := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (abs_nonneg t) _)
          simp only [C]
          gcongr

/-! ### Exact leading `t^{r+1}` error coefficient, `N`-scaling parity & Eq. (205) witness -/

private theorem qshiftMultiRoundEnsembleOp_leading_error_raw {A : Type*} [NormedRing A]
    [NormedAlgebra ℂ A] [StarRing A] [ContinuousStar A] [CompleteSpace A] [StarModule ℂ A]
    {L : ℕ} [NeZero L] (H : HamiltonianSum A L) {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) (Q : A) :
    (fun t : ℝ ↦ (qshiftMultiRoundEnsembleOp H r k t Q -
        heisenbergConj (expUnitaryOp H.totalOp t) Q) -
        ((Complex.I * ((t * H.totalWeight / ((k * r : ℕ) : ℝ) : ℝ) : ℂ)) ^ (r + 1)) •
          evalFPSDeg H.terms
            (qshiftMultiRoundFPS H.probWeight r k - expTarget (((k * r : ℕ) : ℝ) • H.probWeight))
            (r + 1) Q) =O[𝓝 (0 : ℝ)] (fun t : ℝ ↦ |t| ^ (r + 2)) := by
  set N : ℕ := k * r
  have hN : 1 ≤ N := Nat.mul_pos hk hr
  have hNne : (N : ℝ) ≠ 0 := by positivity
  have hM0 : 0 ≤ H.maxTermNorm := H.maxTermNorm_nonneg
  have hlam0 : 0 ≤ H.totalWeight := H.totalWeight_nonneg
  have hZ0 : 0 ≤ quasiProbNorm (qshiftMultiRoundWeight H.probWeight r k) := quasiProbNorm_nonneg _
  set C : ℝ := (quasiProbNorm (qshiftMultiRoundWeight H.probWeight r k) + 1) *
    (2 * H.maxTermNorm * H.totalWeight) ^ (r + 2) / ((r + 2).factorial : ℝ) *
    Real.exp (2 * H.maxTermNorm * H.totalWeight) * ‖Q‖
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with t ht
  have ht1 : |t| ≤ 1 := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht; exact le_of_lt ht
  set τ : ℝ := t * H.totalWeight / (N : ℝ)
  set P_q : A →L[ℂ] A := ∑ d ∈ Finset.range (r + 2),
    ((Complex.I * (τ : ℂ)) ^ d) • evalFPSDeg H.terms (qshiftMultiRoundFPS H.probWeight r k) d
  set P_id : A →L[ℂ] A := ∑ d ∈ Finset.range (r + 2),
    ((Complex.I * (τ : ℂ)) ^ d) • evalFPSDeg H.terms (expTarget ((N : ℝ) • H.probWeight)) d
  have hP_diff : P_q Q - P_id Q =
      ((Complex.I * (τ : ℂ)) ^ (r + 1)) •
        evalFPSDeg H.terms
          (qshiftMultiRoundFPS H.probWeight r k - expTarget ((N : ℝ) • H.probWeight))
          (r + 1) Q := by
    rw [← sub_apply]
    have hPq_s : P_q = (∑ d ∈ Finset.range (r + 1), ((Complex.I * (τ : ℂ)) ^ d) •
          evalFPSDeg H.terms (qshiftMultiRoundFPS H.probWeight r k) d) +
        ((Complex.I * (τ : ℂ)) ^ (r + 1)) •
          evalFPSDeg H.terms (qshiftMultiRoundFPS H.probWeight r k) (r + 1) :=
      Finset.sum_range_succ _ _
    have hPid_s : P_id = (∑ d ∈ Finset.range (r + 1), ((Complex.I * (τ : ℂ)) ^ d) •
          evalFPSDeg H.terms (expTarget ((N : ℝ) • H.probWeight)) d) +
        ((Complex.I * (τ : ℂ)) ^ (r + 1)) •
          evalFPSDeg H.terms (expTarget ((N : ℝ) • H.probWeight)) (r + 1) :=
      Finset.sum_range_succ _ _
    have hmatch : ∑ d ∈ Finset.range (r + 1), ((Complex.I * (τ : ℂ)) ^ d) •
          evalFPSDeg H.terms (qshiftMultiRoundFPS H.probWeight r k) d =
        ∑ d ∈ Finset.range (r + 1), ((Complex.I * (τ : ℂ)) ^ d) •
          evalFPSDeg H.terms (expTarget ((N : ℝ) • H.probWeight)) d := by
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hd_le : d ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
      congr 1
      exact evalFPSDeg_congr H.terms fun w hw ↦
        qshiftMultiRoundFPS_matches_up_to H.sum_probWeight hk w (by omega)
    rw [hPq_s, hPid_s, hmatch, add_sub_add_left_eq_sub, ← smul_sub, ← evalFPSDeg_sub, smul_apply]
  have hPq_sum :
      ∑ seqs : Fin k → Fin r → Fin L, (qshiftMultiRoundWeight H.probWeight r k seqs : ℂ) •
          (∑ d ∈ Finset.range (r + 2),
            ((Complex.I * (τ : ℂ)) ^ d) •
              evalFPSDeg H.terms (expSeq (concatRounds seqs)) d) Q = P_q Q := by
    dsimp only [P_q]
    simp_rw [FunLike.coe_sum, Finset.sum_apply, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    have hsm : ∀ seqs : Fin k → Fin r → Fin L,
        (qshiftMultiRoundWeight H.probWeight r k seqs : ℂ) •
            (((Complex.I * (τ : ℂ)) ^ d) •
              evalFPSDeg H.terms (expSeq (concatRounds seqs)) d) Q =
          ((Complex.I * (τ : ℂ)) ^ d) •
            (((qshiftMultiRoundWeight H.probWeight r k seqs : ℂ) •
              evalFPSDeg H.terms (expSeq (concatRounds seqs)) d) Q) := by
      intro seqs; rw [smul_apply, smul_apply, smul_comm]
    simp_rw [hsm, ← Finset.smul_sum]
    rw [qshiftMultiRoundFPS_eq, evalFPSDeg_sum]
    simp [evalFPSDeg_smul, smul_apply]
  set R : ℝ := 2 * H.maxTermNorm * H.totalWeight * |t|
  have hτ_eq : ∀ seqs : Fin k → Fin r → Fin L,
      2 * H.maxTermNorm * |τ| * (((concatRounds seqs).length : ℕ) : ℝ) = R := by
    intro seqs
    rw [concatRounds_length]
    simp only [τ, R, N, abs_div, abs_mul, abs_of_nonneg hlam0, Nat.abs_cast]
    field_simp [hNne]
  have h1 : ‖qshiftMultiRoundEnsembleOp H r k t Q - P_q Q‖ ≤
      quasiProbNorm (qshiftMultiRoundWeight H.probWeight r k) *
        (R ^ (r + 2) / ((r + 2).factorial : ℝ) * Real.exp R * ‖Q‖) := by
    rw [qshiftMultiRoundEnsembleOp, ← hPq_sum, ← Finset.sum_sub_distrib]
    calc
      ‖∑ seqs : Fin k → Fin r → Fin L,
          ((qshiftMultiRoundWeight H.probWeight r k seqs : ℂ) •
              heisenbergConj (H.outerSeqOp N t (concatRounds seqs)) Q -
            (qshiftMultiRoundWeight H.probWeight r k seqs : ℂ) •
              (∑ d ∈ Finset.range (r + 2),
                ((Complex.I * (τ : ℂ)) ^ d) •
                  evalFPSDeg H.terms (expSeq (concatRounds seqs)) d) Q)‖
          ≤ ∑ seqs : Fin k → Fin r → Fin L,
            ‖(qshiftMultiRoundWeight H.probWeight r k seqs : ℂ) •
              (heisenbergConj (H.outerSeqOp N t (concatRounds seqs)) Q -
                (∑ d ∈ Finset.range (r + 2),
                  ((Complex.I * (τ : ℂ)) ^ d) •
                    evalFPSDeg H.terms (expSeq (concatRounds seqs)) d) Q)‖ := by
        simp_rw [← smul_sub]
        exact norm_sum_le _ _
      _ ≤ ∑ seqs : Fin k → Fin r → Fin L,
            |qshiftMultiRoundWeight H.probWeight r k seqs| *
              (R ^ (r + 2) / ((r + 2).factorial : ℝ) * Real.exp R * ‖Q‖) := by
        refine Finset.sum_le_sum fun seqs _ ↦ ?_
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [heisenbergConj_outerSeqOp_eq_seqConjCLM, ← sub_apply]
        calc
          ‖(seqConjCLM H.terms (concatRounds seqs) τ -
              ∑ d ∈ Finset.range (r + 2), ((Complex.I * (τ : ℂ)) ^ d) •
                evalFPSDeg H.terms (expSeq (concatRounds seqs)) d) Q‖
              ≤ ‖seqConjCLM H.terms (concatRounds seqs) τ -
                  ∑ d ∈ Finset.range (r + 2), ((Complex.I * (τ : ℂ)) ^ d) •
                    evalFPSDeg H.terms (expSeq (concatRounds seqs)) d‖ * ‖Q‖ :=
            ContinuousLinearMap.le_opNorm _ Q
          _ ≤ (R ^ (r + 2) / ((r + 2).factorial : ℝ) * Real.exp R) * ‖Q‖ := by
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg Q)
            have hbd := norm_seqConjCLM_sub_partialSum_le H.terms H.norm_term_le_maxTermNorm hM0
              (concatRounds seqs) τ (m := r + 2)
            rwa [hτ_eq seqs] at hbd
      _ = quasiProbNorm (qshiftMultiRoundWeight H.probWeight r k) *
            (R ^ (r + 2) / ((r + 2).factorial : ℝ) * Real.exp R * ‖Q‖) := by
        rw [← Finset.sum_mul, quasiProbNorm_eq]
  have h2 : ‖heisenbergConj (expUnitaryOp H.totalOp t) Q - P_id Q‖ ≤
      R ^ (r + 2) / ((r + 2).factorial : ℝ) * Real.exp R * ‖Q‖ := by
    have hbd := norm_ideal_sub_partialSum_le H hN N t Q (by omega : 1 ≤ r + 2)
    have ht_simp : (N : ℝ) * t / (N : ℝ) = t := by field_simp [hNne]
    have hR_simp : (N : ℝ) * H.totalWeight * |t| / (N : ℝ) = H.totalWeight * |t| := by
      field_simp [hNne]
    rw [ht_simp, hR_simp] at hbd
    simpa only [R, mul_assoc] using hbd
  have htri : (qshiftMultiRoundEnsembleOp H r k t Q - heisenbergConj (expUnitaryOp H.totalOp t) Q) -
      (P_q Q - P_id Q) =
      (qshiftMultiRoundEnsembleOp H r k t Q - P_q Q) -
        (heisenbergConj (expUnitaryOp H.totalOp t) Q - P_id Q) := by abel
  rw [← hP_diff, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg t) _)]
  calc
    ‖(qshiftMultiRoundEnsembleOp H r k t Q - heisenbergConj (expUnitaryOp H.totalOp t) Q) -
        (P_q Q - P_id Q)‖
        ≤ ‖qshiftMultiRoundEnsembleOp H r k t Q - P_q Q‖ +
          ‖heisenbergConj (expUnitaryOp H.totalOp t) Q - P_id Q‖ := by
      rw [htri]; exact norm_sub_le _ _
    _ ≤ quasiProbNorm (qshiftMultiRoundWeight H.probWeight r k) *
          (R ^ (r + 2) / ((r + 2).factorial : ℝ) * Real.exp R * ‖Q‖) +
        R ^ (r + 2) / ((r + 2).factorial : ℝ) * Real.exp R * ‖Q‖ := add_le_add h1 h2
    _ = (quasiProbNorm (qshiftMultiRoundWeight H.probWeight r k) + 1) *
          R ^ (r + 2) / ((r + 2).factorial : ℝ) * Real.exp R * ‖Q‖ := by ring
    _ ≤ C * |t| ^ (r + 2) := by
      have hpow : R ^ (r + 2) = (2 * H.maxTermNorm * H.totalWeight) ^ (r + 2) * |t| ^ (r + 2) :=
        mul_pow _ _ _
      rw [hpow]
      have hexp : Real.exp R ≤ Real.exp (2 * H.maxTermNorm * H.totalWeight) :=
        Real.exp_le_exp.mpr (by simp only [R]; nlinarith [mul_nonneg hM0 hlam0])
      calc
        (quasiProbNorm (qshiftMultiRoundWeight H.probWeight r k) + 1) *
            ((2 * H.maxTermNorm * H.totalWeight) ^ (r + 2) * |t| ^ (r + 2)) /
            ((r + 2).factorial : ℝ) * Real.exp R * ‖Q‖
            = ((quasiProbNorm (qshiftMultiRoundWeight H.probWeight r k) + 1) *
                (2 * H.maxTermNorm * H.totalWeight) ^ (r + 2) / ((r + 2).factorial : ℝ) *
                Real.exp R * ‖Q‖) * |t| ^ (r + 2) := by ring
        _ ≤ C * |t| ^ (r + 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (abs_nonneg t) _)
          simp only [C]
          gcongr

/-- **Exact Leading Error Parity Theorem (Even `r`)**:
for even `r ≥ 2` (e.g. `r = 2`) and `k ≥ 1` (`N = k * r`), the leading `t^{r+1}` error of
`(N, r)`-qSHIFT equals
`((r : ℂ)⁻¹ * (Complex.I * λ * t)^{r+1} / N^r) • δ₁(H, Q) + O(|t|^{r+2})`,
matching **Table 1** (`main.tex:297`) with `Θ((λ t)^{r+1} / N^r)` scaling. -/
theorem qshiftMultiRoundEnsembleOp_leading_error_even {A : Type*} [NormedRing A]
    [NormedAlgebra ℂ A] [StarRing A] [ContinuousStar A] [CompleteSpace A] [StarModule ℂ A]
    {L : ℕ} [NeZero L] (H : HamiltonianSum A L) {r k : ℕ} (heven : Even r) (hr : 1 ≤ r)
    (hk : 1 ≤ k) (Q : A) :
    (fun t : ℝ ↦ (qshiftMultiRoundEnsembleOp H r k t Q -
        heisenbergConj (expUnitaryOp H.totalOp t) Q) -
        ((r : ℂ)⁻¹ * (Complex.I * (H.totalWeight : ℂ) * (t : ℂ)) ^ (r + 1) /
          (((k * r : ℕ) : ℂ) ^ r)) •
          evalFPSDeg H.terms
            (qshiftRoundFPS H.probWeight r [] - expTarget ((r : ℝ) • H.probWeight))
            (r + 1) Q) =O[𝓝 (0 : ℝ)] (fun t : ℝ ↦ |t| ^ (r + 2)) := by
  have hraw := qshiftMultiRoundEnsembleOp_leading_error_raw H hr hk Q
  have hdeg : evalFPSDeg H.terms
      (qshiftMultiRoundFPS H.probWeight r k - expTarget (((k * r : ℕ) : ℝ) • H.probWeight))
      (r + 1) =
      (k : ℂ) • evalFPSDeg H.terms
        (qshiftRoundFPS H.probWeight r [] - expTarget ((r : ℝ) • H.probWeight)) (r + 1) := by
    rw [show (k : ℂ) = ((k : ℝ) : ℂ) by norm_cast, ← evalFPSDeg_smul]
    refine evalFPSDeg_congr H.terms fun w hw ↦ ?_
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have h1 := qshiftMultiRoundFPS_err_even heven H.sum_probWeight k w hw
    rwa [qshiftMultiRoundFPS_one, one_mul] at h1
  have hrC : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNne : (((k * r : ℕ) : ℂ)) ≠ 0 := by
    rw [Nat.cast_mul]; exact mul_ne_zero hkC hrC
  refine hraw.congr' (Filter.Eventually.of_forall fun t ↦ ?_)
    (Filter.Eventually.of_forall fun _ ↦ rfl)
  dsimp only
  rw [hdeg, smul_apply, smul_smul]
  congr 2
  push_cast
  have hpow : (Complex.I * ((t : ℂ) * (H.totalWeight : ℂ) / ((k : ℂ) * (r : ℂ)))) ^ (r + 1) *
      (k : ℂ) =
      (r : ℂ)⁻¹ * (Complex.I * (H.totalWeight : ℂ) * (t : ℂ)) ^ (r + 1) /
        ((k : ℂ) * (r : ℂ)) ^ r := by
    rw [show Complex.I * ((t : ℂ) * (H.totalWeight : ℂ) / ((k : ℂ) * (r : ℂ))) =
        (Complex.I * (H.totalWeight : ℂ) * (t : ℂ)) / ((k : ℂ) * (r : ℂ)) by ring,
      div_pow, pow_succ]
    field_simp [hrC, hkC]
    rw [pow_succ]
    ring
  exact hpow

/-- **Exact Leading Error Parity Theorem (Odd `r`)**:
for odd `r` (e.g. `r = 1, 3`) and `k ≥ 1` (`N = k * r`):
- for **even `k`**, the `t^{r+1}` error vanishes identically and the total error is `O(|t|^{r+2})`;
- for **odd `k`**, the leading `t^{r+1}` error equals
  `((Complex.I * λ * t)^{r+1} / N^{r+1}) • δ₁(H, Q) + O(|t|^{r+2})`. -/
theorem qshiftMultiRoundEnsembleOp_leading_error_odd {A : Type*} [NormedRing A]
    [NormedAlgebra ℂ A] [StarRing A] [ContinuousStar A] [CompleteSpace A] [StarModule ℂ A]
    {L : ℕ} [NeZero L] (H : HamiltonianSum A L) {r k : ℕ} (hodd : Odd r) (hr : 1 ≤ r)
    (hk : 1 ≤ k) (Q : A) :
    (fun t : ℝ ↦ (qshiftMultiRoundEnsembleOp H r k t Q -
        heisenbergConj (expUnitaryOp H.totalOp t) Q) -
        (if k % 2 = 1 then
          ((Complex.I * (H.totalWeight : ℂ) * (t : ℂ)) ^ (r + 1) /
            (((k * r : ℕ) : ℂ) ^ (r + 1))) •
            evalFPSDeg H.terms
              (qshiftRoundFPS H.probWeight r [] - expTarget ((r : ℝ) • H.probWeight))
              (r + 1) Q
        else 0)) =O[𝓝 (0 : ℝ)] (fun t : ℝ ↦ |t| ^ (r + 2)) := by
  have hraw := qshiftMultiRoundEnsembleOp_leading_error_raw H hr hk Q
  have hdeg : evalFPSDeg H.terms
      (qshiftMultiRoundFPS H.probWeight r k - expTarget (((k * r : ℕ) : ℝ) • H.probWeight))
      (r + 1) =
      if k % 2 = 1 then
        evalFPSDeg H.terms
          (qshiftRoundFPS H.probWeight r [] - expTarget ((r : ℝ) • H.probWeight)) (r + 1)
      else 0 := by
    split_ifs with hmod
    · refine evalFPSDeg_congr H.terms fun w hw ↦ ?_
      have h1 := qshiftMultiRoundFPS_err_odd hodd H.sum_probWeight k w hw
      simpa [hmod, qshiftMultiRoundFPS_one, one_mul] using h1
    · rw [← evalFPSDeg_zero H.terms (r + 1)]
      refine evalFPSDeg_congr H.terms fun w hw ↦ ?_
      have h1 := qshiftMultiRoundFPS_err_odd hodd H.sum_probWeight k w hw
      simpa [hmod] using h1
  refine hraw.congr' (Filter.Eventually.of_forall fun t ↦ ?_)
    (Filter.Eventually.of_forall fun _ ↦ rfl)
  dsimp only
  rw [hdeg]
  split_ifs
  · congr 2
    rw [show Complex.I * (((t * H.totalWeight / ((k * r : ℕ) : ℝ) : ℝ) : ℂ)) =
        (Complex.I * (H.totalWeight : ℂ) * (t : ℂ)) / ((k * r : ℕ) : ℂ) by push_cast; ring,
      div_pow]
  · simp

/-! ### Section 3 Eq. (178)–(179): `(N, r = 2)` linear system, exact repair & counterexample -/

/-- Number of ordered pairs `(a, b)` with `a < b` in `hist.reverse` having `(hist.reverse)[a] = i`
and `(hist.reverse)[b] = j` (equivalently, `j` appears before `i` in `hist`). -/
def histOrderedPairCount {L : ℕ} : List (Fin L) → Fin L → Fin L → ℕ
  | [], _, _ => 0
  | a :: t, i, j =>
    histOrderedPairCount t i j + if a = j then t.count i else 0

@[simp]
theorem histOrderedPairCount_nil {L : ℕ} (i j : Fin L) :
    histOrderedPairCount ([] : List (Fin L)) i j = 0 := by
  rfl

theorem histOrderedPairCount_cons {L : ℕ} (a : Fin L) (t : List (Fin L)) (i j : Fin L) :
    histOrderedPairCount (a :: t) i j =
      histOrderedPairCount t i j + if a = j then t.count i else 0 := by
  rfl

private theorem expNegSeq_singleton {L : ℕ} (a : Fin L) : expNegSeq [a] = expNegGen a := by
  have h1 : expSeq [a] = expGen a := by rw [expSeq_cons, expSeq_nil, fpsMul_one_right]
  calc
    expNegSeq [a] = fpsMul fpsOne (expNegSeq [a]) := (fpsMul_one_left _).symm
    _ = fpsMul (fpsMul (expNegGen a) (expGen a)) (expNegSeq [a]) := by rw [fpsMul_expNegGen_expGen]
    _ = fpsMul (expNegGen a) (fpsMul (expSeq [a]) (expNegSeq [a])) := by rw [fpsMul_assoc, h1]
    _ = expNegGen a := by rw [fpsMul_expSeq_expNegSeq, fpsMul_one_right]

private theorem expNegSeq_apply_nil {L : ℕ} (hist : List (Fin L)) : expNegSeq hist [] = 1 := by
  have h := congr_fun (fpsMul_expSeq_expNegSeq hist) []
  simp only [fpsMul_apply, List.length_nil, Nat.zero_add, Finset.sum_range_one, List.take_nil,
    List.drop_nil, expSeq_apply_nil, one_mul, fpsOne_nil] at h
  exact h

private theorem expNegGen_apply_nil {L : ℕ} (a : Fin L) : expNegGen a [] = 1 := by
  rw [← expNegSeq_singleton, expNegSeq_apply_nil]

private theorem expNegGen_apply_len1 {L : ℕ} (a i : Fin L) :
    expNegGen a [i] = if i = a then -1 else 0 := by
  have h := congr_fun (fpsMul_expGen_expNegGen a) [i]
  rw [fpsMul_apply, show ([i] : List (Fin L)).length = 1 from rfl, Finset.sum_range_succ,
    Finset.sum_range_one] at h
  simp only [List.take_zero, List.drop_zero, List.take_succ_cons, List.drop_succ_cons,
    expGen_apply, List.all_nil, List.all_cons, Bool.and_true, beq_iff_eq, ↓reduceIte,
    List.length_nil, List.length_singleton, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one,
    inv_one, one_mul, expNegGen_apply_nil, mul_one, fpsOne_cons] at h
  by_cases hia : i = a <;> simp only [hia, ↓reduceIte] at h ⊢ <;> linarith

private theorem expNegGen_apply_len2 {L : ℕ} (a i j : Fin L) :
    expNegGen a [i, j] = if i = a ∧ j = a then 1 / 2 else 0 := by
  have h := congr_fun (fpsMul_expGen_expNegGen a) [i, j]
  rw [fpsMul_apply, show ([i, j] : List (Fin L)).length = 2 from rfl, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one] at h
  simp only [List.take_zero, List.drop_zero, List.take_succ_cons, List.drop_succ_cons,
    expGen_apply, List.all_nil, List.all_cons, Bool.and_true, Bool.and_eq_true, beq_iff_eq,
    ↓reduceIte, List.length_nil, List.length_cons, Nat.factorial_zero, Nat.cast_one, inv_one,
    one_mul, expNegGen_apply_nil, mul_one, expNegGen_apply_len1, fpsOne_cons] at h
  by_cases hia : i = a <;> by_cases hja : j = a <;>
    simp only [hia, hja, and_self, and_false, false_and, ↓reduceIte] at h ⊢ <;> linarith

private theorem expNegSeq_apply_len1 {L : ℕ} (hist : List (Fin L)) (i : Fin L) :
    expNegSeq hist [i] = -(hist.count i : ℝ) := by
  induction hist with
  | nil => simp [expNegSeq_nil]
  | cons a t ih =>
    have hcons : expNegSeq (a :: t) = fpsMul (expNegSeq t) (expNegGen a) := by
      rw [show a :: t = [a] ++ t from rfl, expNegSeq_append, expNegSeq_singleton]
    rw [hcons, fpsMul_apply, show ([i] : List (Fin L)).length = 1 from rfl, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [List.take_zero, List.drop_zero, List.take_succ_cons, List.drop_succ_cons,
      expNegSeq_apply_nil, one_mul, ih, expNegGen_apply_nil, mul_one, expNegGen_apply_len1,
      List.count_cons, beq_iff_eq]
    by_cases hia : i = a
    · subst hia; simp
    · have hai : a ≠ i := Ne.symm hia
      simp [hia, hai]

private theorem expNegSeq_apply_len2_ne {L : ℕ} (hist : List (Fin L)) {i j : Fin L} (hij : i ≠ j) :
    expNegSeq hist [i, j] = (histOrderedPairCount hist i j : ℝ) := by
  induction hist with
  | nil => simp [expNegSeq_nil, histOrderedPairCount]
  | cons a t ih =>
    have hcons : expNegSeq (a :: t) = fpsMul (expNegSeq t) (expNegGen a) := by
      rw [show a :: t = [a] ++ t from rfl, expNegSeq_append, expNegSeq_singleton]
    rw [hcons, fpsMul_apply, show ([i, j] : List (Fin L)).length = 2 from rfl,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have hnot : ¬ (i = a ∧ j = a) := fun ⟨h1, h2⟩ ↦ hij (h1.trans h2.symm)
    simp only [List.take_zero, List.drop_zero, List.take_succ_cons, List.drop_succ_cons,
      expNegGen_apply_len2, hnot, ↓reduceIte, mul_zero, zero_add, expNegGen_apply_len1,
      expNegGen_apply_nil, mul_one, expNegSeq_apply_len1, ih, histOrderedPairCount, Nat.cast_add]
    by_cases hja : j = a
    · subst hja; simp; ring
    · have haj : a ≠ j := Ne.symm hja
      simp [hja, haj]

private theorem expNegSeq_apply_len2_eq {L : ℕ} (hist : List (Fin L)) (i : Fin L) :
    expNegSeq hist [i, i] = ((hist.count i : ℝ) ^ 2) / 2 := by
  induction hist with
  | nil => simp [expNegSeq_nil]
  | cons a t ih =>
    have hcons : expNegSeq (a :: t) = fpsMul (expNegSeq t) (expNegGen a) := by
      rw [show a :: t = [a] ++ t from rfl, expNegSeq_append, expNegSeq_singleton]
    rw [hcons, fpsMul_apply, show ([i, i] : List (Fin L)).length = 2 from rfl,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [List.take_zero, List.drop_zero, List.take_succ_cons, List.drop_succ_cons,
      expNegSeq_apply_nil, one_mul, expNegGen_apply_len2, and_self, expNegGen_apply_len1,
      expNegGen_apply_nil, mul_one, expNegSeq_apply_len1, ih, List.count_cons, beq_iff_eq]
    by_cases hia : i = a
    · subst hia; simp; ring
    · have hai : a ≠ i := Ne.symm hia
      simp [hia, hai]

private theorem expSeq_apply_len1 {L : ℕ} (s : List (Fin L)) (i : Fin L) :
    expSeq s [i] = (s.count i : ℝ) := by
  induction s with
  | nil => simp
  | cons a t ih =>
    rw [expSeq_cons, fpsMul_apply, show ([i] : List (Fin L)).length = 1 from rfl,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp only [List.take_zero, List.drop_zero, List.take_succ_cons, List.drop_succ_cons,
      expGen_apply, List.all_nil, List.all_cons, Bool.and_true, beq_iff_eq, ↓reduceIte,
      List.length_nil, List.length_singleton, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one,
      inv_one, one_mul, expSeq_apply_nil, mul_one, ih, List.count_cons]
    by_cases hia : i = a
    · subst hia; simp
    · have hai : a ≠ i := Ne.symm hia
      simp [hia, hai]

/-- **Section 3 Eq. (178) (`main.tex:178`)**:
for `(N, r = 2)`-qSHIFT with arbitrary `L`, normalized weights `y`, and arbitrary prior history
`hist` (`m = 2 + |hist|`), the row+column sums satisfy
`∑_j (p_{ij} + p_{ji}) = m * y_i - #_{V_i}`. -/
theorem qshift_r2_row_col_sum {L : ℕ} {y : Fin L → ℝ} (hy : ∑ i : Fin L, y i = 1)
    (hist : List (Fin L)) (i : Fin L) :
    ∑ j : Fin L, (qshiftQuasiProb y 2 hist ![i, j] + qshiftQuasiProb y 2 hist ![j, i]) =
      ((2 + hist.length : ℕ) : ℝ) * y i - (hist.count i : ℝ) := by
  have h1 := qshiftRoundFPS_matches_up_to (r := 2) hy hist [i]
    (by simp : ([i] : List (Fin L)).length ≤ 2)
  rw [fpsMul_apply, show ([i] : List (Fin L)).length = 1 from rfl, Finset.sum_range_succ,
    Finset.sum_range_one] at h1
  simp only [List.take_zero, List.drop_zero, List.take_succ_cons, List.drop_succ_cons,
    qshiftRoundFPS_eq, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, expSeq_apply_nil, mul_one,
    qshiftQuasiProb_sum_eq_one hy hist, expSeq_apply_len1, expTarget_apply, List.length_singleton,
    Nat.factorial_one, Nat.cast_one, inv_one, List.map_singleton, List.prod_singleton, one_mul]
    at h1
  have hsum2 :
      ∑ s : Fin 2 → Fin L, qshiftQuasiProb y 2 hist s * ((List.ofFn s).count i : ℝ) =
        ∑ j : Fin L, (qshiftQuasiProb y 2 hist ![i, j] + qshiftQuasiProb y 2 hist ![j, i]) := by
    have hsplit : ∑ s : Fin 2 → Fin L, qshiftQuasiProb y 2 hist s * ((List.ofFn s).count i : ℝ) =
        ∑ a : Fin L, ∑ b : Fin L,
          qshiftQuasiProb y 2 hist ![a, b] * (([a, b] : List (Fin L)).count i : ℝ) := by
      rw [← Finset.sum_product']
      refine Finset.sum_nbij'
        (fun s : Fin 2 → Fin L ↦ (s 0, s 1))
        (fun p : Fin L × Fin L ↦ ![p.1, p.2])
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun s _ ↦ by funext j; fin_cases j <;> rfl)
        (fun p _ ↦ by ext <;> rfl)
        (fun s _ ↦ ?_)
      have hof : List.ofFn s = [s 0, s 1] := by
        simp [List.ofFn_succ]
      have hfun : ![s 0, s 1] = s := by funext j; fin_cases j <;> rfl
      rw [hof, hfun]
    rw [hsplit]
    have hcnt : ∀ a b : Fin L,
        (([a, b] : List (Fin L)).count i : ℝ) =
          (if a = i then 1 else 0) + (if b = i then 1 else 0) := by
      intro a b
      simp only [List.count_cons, List.count_nil, beq_iff_eq]
      by_cases ha : a = i <;> by_cases hb : b = i <;> simp [ha, hb]
      norm_num
    simp_rw [hcnt, mul_add, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single i]
      · simp
      · intro a _ hai; simp [hai]
      · intro h; exact absurd (Finset.mem_univ i) h
    · rw [Finset.sum_comm]
      rw [Finset.sum_eq_single i]
      · simp
      · intro b _ hbi; simp [hbi]
      · intro h; exact absurd (Finset.mem_univ i) h
  rw [hsum2] at h1
  linarith

private theorem substDiag_cLog_len2_ne {L : ℕ} (F : NoncommFPS L) {i j : Fin L} (hij : i ≠ j) :
    substDiag cLog F [i, j] = F [i, j] := by
  rw [substDiag_apply]
  have hlen : ([i, j] : List (Fin L)).length = 2 := rfl
  rw [hlen, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have h0 : ∑ u : Fin 0 → Fin L, F (List.ofFn u) * substWord cLog (List.ofFn u) [i, j] = 0 := by
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    simp [List.ofFn_zero, substWord_nil]
  have h1 : ∑ u : Fin 1 → Fin L, F (List.ofFn u) * substWord cLog (List.ofFn u) [i, j] = 0 := by
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    have hof : List.ofFn u = [u 0] := by simp [List.ofFn_succ]
    rw [hof, substWord_cons, substWord_nil, fpsMul_one_right, fpsSeriesGen_apply]
    have hnot : ([i, j] : List (Fin L)).all (· == u 0) = false := by
      cases h : ([i, j] : List (Fin L)).all (· == u 0) with
      | false => rfl
      | true =>
        exfalso
        simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at h
        exact hij (h.1.trans h.2.symm)
    simp [hnot]
  rw [h0, h1, zero_add, zero_add, Finset.sum_eq_single ![i, j]]
  · have hof : List.ofFn (![i, j] : Fin 2 → Fin L) = [i, j] := by simp [List.ofFn_succ]
    rw [hof, substWord_eq_of_length_eq cLog_zero [i, j] [i, j] rfl]
    simp [cLog_succ]
  · intro u _ hu
    rw [substWord_eq_of_length_eq cLog_zero (List.ofFn u) [i, j] (by simp)]
    have hne : [i, j] ≠ List.ofFn u := by
      intro h
      rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero] at h
      rcases List.cons.inj h with ⟨h0, h1⟩
      rcases List.cons.inj h1 with ⟨h1', _⟩
      apply hu; funext k; fin_cases k
      · exact h0.symm
      · exact h1'.symm
    simp only [hne, ↓reduceIte, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem substDiag_cLog_len2_eq {L : ℕ} (F : NoncommFPS L) (i : Fin L) :
    substDiag cLog F [i, i] = F [i, i] - F [i] / 2 := by
  rw [substDiag_apply]
  have hlen : ([i, i] : List (Fin L)).length = 2 := rfl
  rw [hlen, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have h0 : ∑ u : Fin 0 → Fin L, F (List.ofFn u) * substWord cLog (List.ofFn u) [i, i] = 0 := by
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    simp [List.ofFn_zero, substWord_nil]
  have h1 : ∑ u : Fin 1 → Fin L, F (List.ofFn u) * substWord cLog (List.ofFn u) [i, i] =
      -(F [i] / 2) := by
    rw [Finset.sum_eq_single (fun _ : Fin 1 ↦ i)]
    · have hof : List.ofFn (fun _ : Fin 1 ↦ i) = [i] := by simp [List.ofFn_succ]
      rw [hof, substWord_cons, substWord_nil, fpsMul_one_right, fpsSeriesGen_apply]
      have hall : ([i, i] : List (Fin L)).all (· == i) = true := by simp
      simp only [hall, ↓reduceIte, List.length_cons, cLog_succ]
      norm_num; ring
    · intro u _ hu
      have hof : List.ofFn u = [u 0] := by simp [List.ofFn_succ]
      have hne : i ≠ u 0 := by
        intro h; apply hu; funext k; fin_cases k; exact h.symm
      rw [hof, substWord_cons, substWord_nil, fpsMul_one_right, fpsSeriesGen_apply]
      have hnot : ([i, i] : List (Fin L)).all (· == u 0) = false := by
        simp [hne]
      simp [hnot]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h2 : ∑ u : Fin 2 → Fin L, F (List.ofFn u) * substWord cLog (List.ofFn u) [i, i] =
      F [i, i] := by
    rw [Finset.sum_eq_single ![i, i]]
    · have hof : List.ofFn (![i, i] : Fin 2 → Fin L) = [i, i] := by simp [List.ofFn_succ]
      rw [hof, substWord_eq_of_length_eq cLog_zero [i, i] [i, i] rfl]
      simp [cLog_succ]
    · intro u _ hu
      rw [substWord_eq_of_length_eq cLog_zero (List.ofFn u) [i, i] (by simp)]
      have hne : [i, i] ≠ List.ofFn u := by
        intro h
        rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero] at h
        rcases List.cons.inj h with ⟨h0, h1⟩
        rcases List.cons.inj h1 with ⟨h1', _⟩
        apply hu; funext k; fin_cases k
        · exact h0.symm
        · exact h1'.symm
      simp only [hne, ↓reduceIte, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h0, h1, h2]
  ring

/-- **Repaired Section 3 Eq. (179) — Off-Diagonal `(N, r = 2)` Closed Form**:
for ANY `L`, weights `y`, arbitrary history `hist` (`m = 2 + |hist|`), and `i ≠ j`:
`p_{ij} = (1/2) m^2 y_i y_j - m y_i #_{V_j} + histOrderedPairCount hist i j`. -/
theorem qshift_r2_offdiag {L : ℕ} (y : Fin L → ℝ) (hist : List (Fin L))
    {i j : Fin L} (hij : i ≠ j) :
    qshiftQuasiProb y 2 hist ![i, j] =
      (((2 + hist.length : ℕ) : ℝ) ^ 2 * y i * y j) / 2 -
        ((2 + hist.length : ℕ) : ℝ) * y i * (hist.count j : ℝ) +
        (histOrderedPairCount hist i j : ℝ) := by
  have hof : List.ofFn (![i, j] : Fin 2 → Fin L) = [i, j] := by simp [List.ofFn_succ]
  rw [qshiftQuasiProb_eq, hof, substDiag_cLog_len2_ne _ hij, fpsMul_apply]
  have hlen : ([i, j] : List (Fin L)).length = 2 := rfl
  rw [hlen, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have h0 : expNegSeq hist [] = 1 := by
    have := congr_fun (fpsMul_expSeq_expNegSeq hist) []
    simp only [fpsMul_apply, List.length_nil, Nat.zero_add, Finset.sum_range_one,
      List.take_nil, List.drop_nil, expSeq_apply_nil, one_mul, fpsOne_nil] at this
    exact this
  simp only [List.take_zero, List.drop_zero, List.take_succ_cons, List.drop_succ_cons,
    expNegSeq_apply_len2_ne hist hij, expTarget_apply, List.length_nil, List.length_cons,
    List.map_cons, List.prod_cons, List.map_nil, List.prod_nil, mul_one, Pi.smul_apply,
    smul_eq_mul, expNegSeq_apply_len1, h0]
  norm_num
  ring

/-- **Repaired Section 3 Eq. (179) — Diagonal `(N, r = 2)` Closed Form**:
for ANY `L`, weights `y`, arbitrary history `hist` (`m = 2 + |hist|`), and `i : Fin L`:
`p_{ii} = (m y_i - #_{V_i})^2 / 2 - (m y_i - #_{V_i}) / 2`. -/
theorem qshift_r2_diag {L : ℕ} (y : Fin L → ℝ) (hist : List (Fin L)) (i : Fin L) :
    qshiftQuasiProb y 2 hist ![i, i] =
      ((((2 + hist.length : ℕ) : ℝ) * y i - (hist.count i : ℝ)) ^ 2 -
        (((2 + hist.length : ℕ) : ℝ) * y i - (hist.count i : ℝ))) / 2 := by
  have hof : List.ofFn (![i, i] : Fin 2 → Fin L) = [i, i] := by simp [List.ofFn_succ]
  rw [qshiftQuasiProb_eq, hof, substDiag_cLog_len2_eq, fpsMul_apply, fpsMul_apply]
  have hlen2 : ([i, i] : List (Fin L)).length = 2 := rfl
  have hlen1 : ([i] : List (Fin L)).length = 1 := rfl
  rw [hlen2, hlen1, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    Finset.sum_range_succ, Finset.sum_range_one]
  have h0 : expNegSeq hist [] = 1 := by
    have := congr_fun (fpsMul_expSeq_expNegSeq hist) []
    simp only [fpsMul_apply, List.length_nil, Nat.zero_add, Finset.sum_range_one,
      List.take_nil, List.drop_nil, expSeq_apply_nil, one_mul, fpsOne_nil] at this
    exact this
  simp only [List.take_zero, List.drop_zero, List.take_succ_cons, List.drop_succ_cons,
    expNegSeq_apply_len2_eq hist i, expTarget_apply, List.length_nil, List.length_cons,
    List.map_cons, List.prod_cons, List.map_nil, List.prod_nil, mul_one, Pi.smul_apply,
    smul_eq_mul, expNegSeq_apply_len1, h0]
  norm_num
  ring

/-- Concrete witness refuting literal Section 3 Eq. (179) (`main.tex:179`):
for `L = 2`, `y = (1/2, 1/2)`, `hist = [0]` (`m = 3`), the unique `(N = 3, r = 2)` solution has
`p_{1, 0} = -3/8` (matching Appendix C.3 Eq. 724), whereas literal Eq. (179)
`(1/2) m^2 y_1 y_0 + (1/2) m y_1 #_{V_0}` evaluates to `15/8 ≠ -3/8`. -/
theorem qshift_r2_paper_eq179_counterexample :
    let y : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let hist : List (Fin 2) := [0]
    let m : ℝ := (2 + hist.length : ℕ)
    qshiftQuasiProb y 2 hist ![1, 0] = -(3 / 8) ∧
      (1 / 2 : ℝ) * m ^ 2 * y 1 * y 0 + (1 / 2 : ℝ) * m * y 1 * (hist.count 0 : ℝ) = 15 / 8 ∧
      qshiftQuasiProb y 2 hist ![1, 0] ≠
        (1 / 2 : ℝ) * m ^ 2 * y 1 * y 0 + (1 / 2 : ℝ) * m * y 1 * (hist.count 0 : ℝ) := by
  intro y hist m
  have htrue : qshiftQuasiProb y 2 hist ![1, 0] = -(3 / 8) := by
    rw [qshift_r2_offdiag y hist (by decide : (1 : Fin 2) ≠ 0)]
    norm_num [y, hist, histOrderedPairCount]
  have hlit : (1 / 2 : ℝ) * m ^ 2 * y 1 * y 0 + (1 / 2 : ℝ) * m * y 1 * (hist.count 0 : ℝ) =
      15 / 8 := by
    norm_num [y, hist, m]
  exact ⟨htrue, hlit, by linarith⟩

/-- Concrete single-qubit witness refuting uniform `O((λ t)^3 / N^3)` scaling in `N` for even
`r = 2` (Section 3 Eq. (205), `main.tex:205`):
for `H = (3/10) X + (7/10) Z` (`L = 2`, `λ = 1`), `Q = Z`, and `|ψ⟩ = (|0⟩ + i |1⟩)/√2`,
the exact single-round degree-3 discrepancy operator `δ₁` satisfies
`⟨ψ | evalFPSDeg H.terms δ₁ 3 Q | ψ⟩ ≠ 0`; by `qshiftMultiRoundEnsembleOp_leading_error_even`,
the leading `t^3` error coefficient of `(2 k, 2)`-qSHIFT scales strictly as `c / (2 k)^2` with
`c ≠ 0` (matching Table 1 `main.tex:297`), so no constant `C` satisfies
`‖leadingCoeff k‖ ≤ C / (2 k)^3` for all `k ≥ 1`. -/
theorem qshift_r2_uniform_N_cube_counterexample :
    ∃ (H : HamiltonianSum (EuclideanSpace ℂ Bool →L[ℂ] EuclideanSpace ℂ Bool) 2)
      (Q : EuclideanSpace ℂ Bool →L[ℂ] EuclideanSpace ℂ Bool)
      (ψ : EuclideanSpace ℂ Bool),
      ‖ψ‖ = 1 ∧ IsSelfAdjoint Q ∧ H.totalWeight = 1 ∧
      let c₁ : ℂ := expectVal ψ
        (evalFPSDeg H.terms
          (qshiftRoundFPS H.probWeight 2 [] - expTarget ((2 : ℝ) • H.probWeight)) 3 Q)
      c₁ ≠ 0 ∧
      ¬ (∃ C : ℝ, ∀ k : ℕ, 1 ≤ k →
        ‖((2 : ℂ)⁻¹ * (Complex.I * (H.totalWeight : ℂ)) ^ 3 / (((k * 2 : ℕ) : ℂ) ^ 2)) * c₁‖ ≤
          C / (((k * 2 : ℕ) : ℝ) ^ 3)) := by
  let H : HamiltonianSum (EuclideanSpace ℂ Bool →L[ℂ] EuclideanSpace ℂ Bool) 2 :=
    { weights := fun i ↦ if i = 0 then 3 / 10 else 7 / 10
      weights_pos := fun i ↦ by fin_cases i <;> norm_num
      terms := fun i ↦ if i = 0 then qubitPauliX else qubitPauliZ
      terms_selfAdjoint := fun i ↦ by
        fin_cases i
        · simpa using qubitPauliX_isSelfAdjoint
        · simpa using qubitPauliZ_isSelfAdjoint }
  let ψ : EuclideanSpace ℂ Bool :=
    WithLp.toLp 2 (fun b : Bool ↦ if b then Complex.I / Real.sqrt 2 else 1 / Real.sqrt 2)
  have hψ : ‖ψ‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ b : Bool, ‖ψ.ofLp b‖ ^ 2 = 1 := by
      simp only [Fintype.sum_bool, ψ, ↓reduceIte, Bool.false_eq_true, norm_div,
        Complex.norm_I, norm_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg 2), div_pow, one_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [hsum, Real.sqrt_one]
  have hlam : H.totalWeight = 1 := by
    simp [H, HamiltonianSum.totalWeight_eq]; norm_num
  have hprob0 : H.probWeight 0 = 3 / 10 := by
    rw [HamiltonianSum.probWeight_eq, hlam]; simp [H]
  have hprob1 : H.probWeight 1 = 7 / 10 := by
    rw [HamiltonianSum.probWeight_eq, hlam]; simp [H]
  -- Evaluate the 3-letter adjoint words applied to `Z`:
  -- `[Z, Z] = 0`, `[X, Z]` commutes with nothing, `[X, [X, Z]] = 4 Z`, `[Z, [X, Z]] = -4 X`,
  -- `[X, [X, [X, Z]]] = 4 [X, Z]`, `[Z, [Z, [X, Z]]] = -4 [Z, X] = 4 [X, Z]`,
  -- and all words ending in `Z` annihilate `Z`!
  have hZZ : adCLM qubitPauliZ qubitPauliZ = 0 := by simp [adCLM_apply]
  have hXXZ : adCLM qubitPauliX (adCLM qubitPauliX qubitPauliZ) = (4 : ℂ) • qubitPauliZ := by
    ext v b
    simp only [adCLM_apply, sub_apply, mul_apply_eq_comp, smul_apply, PiLp.sub_apply,
      PiLp.smul_apply, qubitPauliX_apply, qubitPauliZ_apply, smul_eq_mul]
    cases b <;> simp <;> ring
  have hZXZ : adCLM qubitPauliZ (adCLM qubitPauliX qubitPauliZ) = -(4 : ℂ) • qubitPauliX := by
    ext v b
    simp only [adCLM_apply, sub_apply, mul_apply_eq_comp, neg_smul, neg_apply, smul_apply,
      PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, qubitPauliX_apply, qubitPauliZ_apply,
      smul_eq_mul]
    cases b <;> simp <;> ring
  have hXZ_inner : expectVal ψ (adCLM qubitPauliX qubitPauliZ) = -2 * Complex.I := by
    rw [expectVal_eq, PiLp.inner_apply, Fintype.sum_bool]
    simp only [adCLM_apply, sub_apply, mul_apply_eq_comp, PiLp.sub_apply,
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
  have hXXXZ : evalWordCLM H.terms [0, 0, 0] qubitPauliZ =
      (4 : ℂ) • adCLM qubitPauliX qubitPauliZ := by
    simp only [evalWordCLM_cons, evalWordCLM_nil, mul_one, mul_apply_eq_comp, H, ↓reduceIte,
      hXXZ, map_smul]
  have hZXXZ : evalWordCLM H.terms [1, 0, 0] qubitPauliZ = 0 := by
    simp only [evalWordCLM_cons, evalWordCLM_nil, mul_one, mul_apply_eq_comp, H,
      Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte, hXXZ, map_smul, hZZ, smul_zero]
  have hXZXZ : evalWordCLM H.terms [0, 1, 0] qubitPauliZ = 0 := by
    have hXX : adCLM qubitPauliX qubitPauliX = 0 := by simp [adCLM_apply]
    simp only [evalWordCLM_cons, evalWordCLM_nil, mul_one, mul_apply_eq_comp, H,
      Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte, hZXZ, neg_smul, map_neg, map_smul,
      hXX, smul_zero, neg_zero]
  have hZZXZ : evalWordCLM H.terms [1, 1, 0] qubitPauliZ =
      (4 : ℂ) • adCLM qubitPauliX qubitPauliZ := by
    have hZX_eq : adCLM qubitPauliZ qubitPauliX = -adCLM qubitPauliX qubitPauliZ := by
      simp only [adCLM_apply]; abel
    simp only [evalWordCLM_cons, evalWordCLM_nil, mul_one, mul_apply_eq_comp, H,
      Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte, hZXZ, neg_smul, map_neg, map_smul,
      hZX_eq, smul_neg, neg_neg]
  have hEnd1 : ∀ a b : Fin 2, evalWordCLM H.terms [a, b, 1] qubitPauliZ = 0 := by
    intro a b
    simp only [evalWordCLM_cons, evalWordCLM_nil, mul_one, mul_apply_eq_comp, H,
      Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte, hZZ, map_zero]
  -- Compute `δ₁([0, 0, 0])` and `δ₁([1, 1, 0])` explicitly!
  set δ₁ : NoncommFPS 2 := qshiftRoundFPS H.probWeight 2 [] - expTarget ((2 : ℝ) • H.probWeight)
  have hp00 : qshiftQuasiProb H.probWeight 2 [] ![0, 0] = -(3 / 25) := by
    rw [qshift_r2_diag H.probWeight [] 0]; simp [hprob0]; norm_num
  have hp11 : qshiftQuasiProb H.probWeight 2 [] ![1, 1] = 7 / 25 := by
    rw [qshift_r2_diag H.probWeight [] 1]; simp [hprob1]; norm_num
  have hp01 : qshiftQuasiProb H.probWeight 2 [] ![0, 1] = 21 / 50 := by
    rw [qshift_r2_offdiag H.probWeight [] (by decide : (0 : Fin 2) ≠ 1)]
    simp [hprob0, hprob1, histOrderedPairCount]; norm_num
  have hp10 : qshiftQuasiProb H.probWeight 2 [] ![1, 0] = 21 / 50 := by
    rw [qshift_r2_offdiag H.probWeight [] (by decide : (1 : Fin 2) ≠ 0)]
    simp [hprob0, hprob1, histOrderedPairCount]; norm_num
  have hexp_eval : ∀ (a b : Fin 2) (w : List (Fin 2)),
      expSeq [a, b] w =
        ∑ k ∈ Finset.range (w.length + 1),
          (if (w.take k).all (· == a) then ((w.take k).length.factorial : ℝ)⁻¹ else 0) *
          (if (w.drop k).all (· == b) then ((w.drop k).length.factorial : ℝ)⁻¹ else 0) := by
    intro a b w
    rw [expSeq_cons, expSeq_cons, expSeq_nil, fpsMul_one_right, fpsMul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ by rw [expGen_apply, expGen_apply]
  have hδ_000 : δ₁ [0, 0, 0] = -(7 / 125) := by
    have hsplit : qshiftRoundFPS H.probWeight 2 [] [0, 0, 0] =
        qshiftQuasiProb H.probWeight 2 [] ![0, 0] * expSeq ([(0 : Fin 2), 0]) [0, 0, 0] +
        qshiftQuasiProb H.probWeight 2 [] ![0, 1] * expSeq ([(0 : Fin 2), 1]) [0, 0, 0] +
        qshiftQuasiProb H.probWeight 2 [] ![1, 0] * expSeq ([(1 : Fin 2), 0]) [0, 0, 0] +
        qshiftQuasiProb H.probWeight 2 [] ![1, 1] * expSeq ([(1 : Fin 2), 1]) [0, 0, 0] := by
      simp only [qshiftRoundFPS_eq, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have hbij : ∑ s : Fin 2 → Fin 2, qshiftQuasiProb H.probWeight 2 [] s *
            expSeq (List.ofFn s) [0, 0, 0] =
          ∑ p : Fin 2 × Fin 2, qshiftQuasiProb H.probWeight 2 [] ![p.1, p.2] *
            expSeq [p.1, p.2] [0, 0, 0] := by
        refine Finset.sum_nbij' (fun s ↦ (s 0, s 1)) (fun p ↦ ![p.1, p.2])
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
          (fun s _ ↦ by funext j; fin_cases j <;> rfl)
          (fun p _ ↦ by ext <;> rfl)
          (fun s _ ↦ by
            have hof : List.ofFn s = [s 0, s 1] := by simp [List.ofFn_succ]
            have hfun : ![s 0, s 1] = s := by funext j; fin_cases j <;> rfl
            rw [hof, hfun])
      rw [hbij, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      ring
    simp only [δ₁, Pi.sub_apply, hsplit, hp00, hp01, hp10, hp11, hexp_eval, expTarget_apply,
      List.length_cons, List.length_nil, Finset.sum_range_succ,
      List.take_zero, List.drop_zero, List.take_succ_cons, List.drop_succ_cons, List.all_nil,
      List.all_cons, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Pi.smul_apply,
      smul_eq_mul, hprob0]
    norm_num
  have hδ_110 : δ₁ [1, 1, 0] = 7 / 500 := by
    have hsplit : qshiftRoundFPS H.probWeight 2 [] [1, 1, 0] =
        qshiftQuasiProb H.probWeight 2 [] ![0, 0] * expSeq ([(0 : Fin 2), 0]) [1, 1, 0] +
        qshiftQuasiProb H.probWeight 2 [] ![0, 1] * expSeq ([(0 : Fin 2), 1]) [1, 1, 0] +
        qshiftQuasiProb H.probWeight 2 [] ![1, 0] * expSeq ([(1 : Fin 2), 0]) [1, 1, 0] +
        qshiftQuasiProb H.probWeight 2 [] ![1, 1] * expSeq ([(1 : Fin 2), 1]) [1, 1, 0] := by
      simp only [qshiftRoundFPS_eq, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have hbij : ∑ s : Fin 2 → Fin 2, qshiftQuasiProb H.probWeight 2 [] s *
            expSeq (List.ofFn s) [1, 1, 0] =
          ∑ p : Fin 2 × Fin 2, qshiftQuasiProb H.probWeight 2 [] ![p.1, p.2] *
            expSeq [p.1, p.2] [1, 1, 0] := by
        refine Finset.sum_nbij' (fun s ↦ (s 0, s 1)) (fun p ↦ ![p.1, p.2])
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
          (fun s _ ↦ by funext j; fin_cases j <;> rfl)
          (fun p _ ↦ by ext <;> rfl)
          (fun s _ ↦ by
            have hof : List.ofFn s = [s 0, s 1] := by simp [List.ofFn_succ]
            have hfun : ![s 0, s 1] = s := by funext j; fin_cases j <;> rfl
            rw [hof, hfun])
      rw [hbij, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      ring
    simp only [δ₁, Pi.sub_apply, hsplit, hp00, hp01, hp10, hp11, hexp_eval, expTarget_apply,
      List.length_cons, List.length_nil, Finset.sum_range_succ,
      List.take_zero, List.drop_zero, List.take_succ_cons, List.drop_succ_cons, List.all_nil,
      List.all_cons, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Pi.smul_apply,
      smul_eq_mul, hprob0, hprob1]
    norm_num
  have heval_δ₁ : evalFPSDeg H.terms δ₁ 3 qubitPauliZ =
      ((4 * (δ₁ [0, 0, 0] + δ₁ [1, 1, 0]) : ℝ) : ℂ) • adCLM qubitPauliX qubitPauliZ := by
    rw [evalFPSDeg_eq, FunLike.coe_sum, Finset.sum_apply]
    have hbij : ∑ w : Fin 3 → Fin 2, ((δ₁ (List.ofFn w) : ℂ) • evalWordCLM H.terms (List.ofFn w))
          qubitPauliZ =
        ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2,
          (δ₁ [a, b, c] : ℂ) • evalWordCLM H.terms [a, b, c] qubitPauliZ := by
      have h1 : ∑ w : Fin 3 → Fin 2, ((δ₁ (List.ofFn w) : ℂ) • evalWordCLM H.terms (List.ofFn w))
            qubitPauliZ =
          ∑ p : (Fin 2 × Fin 2) × Fin 2,
            (δ₁ [p.1.1, p.1.2, p.2] : ℂ) • evalWordCLM H.terms [p.1.1, p.1.2, p.2] qubitPauliZ := by
        refine Finset.sum_nbij' (fun w ↦ ((w 0, w 1), w 2)) (fun p ↦ ![p.1.1, p.1.2, p.2])
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
          (fun w _ ↦ by funext j; fin_cases j <;> rfl)
          (fun p _ ↦ by ext <;> rfl)
          (fun w _ ↦ by
            simp [smul_apply])
      rw [h1, Fintype.sum_prod_type, Fintype.sum_prod_type]
    rw [hbij]
    simp only [Fin.sum_univ_two, hEnd1, hXXXZ, hZXXZ, hXZXZ, hZZXZ, smul_zero, add_zero, zero_add,
      smul_smul, ← add_smul]
    congr 1; push_cast; ring
  have hc1_eq : expectVal ψ (evalFPSDeg H.terms δ₁ 3 qubitPauliZ) = (42 / 125 : ℂ) * Complex.I := by
    rw [heval_δ₁, expectVal_smul, hXZ_inner, hδ_000, hδ_110]
    push_cast; ring
  have hc1_ne : expectVal ψ (evalFPSDeg H.terms δ₁ 3 qubitPauliZ) ≠ 0 := by
    rw [hc1_eq]
    refine mul_ne_zero (by norm_num) Complex.I_ne_zero
  refine ⟨H, qubitPauliZ, ψ, hψ, qubitPauliZ_isSelfAdjoint, hlam, hc1_ne, ?_⟩
  rintro ⟨C, hC⟩
  have hnorm_c1 : ‖expectVal ψ (evalFPSDeg H.terms δ₁ 3 qubitPauliZ)‖ = 42 / 125 := by
    rw [hc1_eq, norm_mul, Complex.norm_I, mul_one]
    norm_num
  -- For any `k ≥ 1`, LHS = `(21 / 125) / (2k)^2`, RHS = `C / (2k)^3`, so `2k ≤ (125/21) * C`!
  set k : ℕ := Nat.floor (max C 0 * 10) + 1
  have hk1 : 1 ≤ k := Nat.succ_pos _
  have hbound := hC k hk1
  have hlhs :
      ‖((2 : ℂ)⁻¹ * (Complex.I * (H.totalWeight : ℂ)) ^ 3 / (((k * 2 : ℕ) : ℂ) ^ 2)) *
          expectVal ψ (evalFPSDeg H.terms δ₁ 3 qubitPauliZ)‖ =
        (21 / 125 : ℝ) / (((k * 2 : ℕ) : ℝ) ^ 2) := by
    rw [hlam, Complex.ofReal_one, mul_one, norm_mul, hnorm_c1, norm_div, norm_mul, norm_inv,
      norm_pow, norm_pow, Complex.norm_I, one_pow, mul_one, Complex.norm_ofNat,
      Complex.norm_natCast]
    ring
  rw [hlhs] at hbound
  have h2k_pos : (0 : ℝ) < ((k * 2 : ℕ) : ℝ) := by positivity
  have h2k_sq_pos : (0 : ℝ) < ((k * 2 : ℕ) : ℝ) ^ 2 := by positivity
  have h2k_cb_pos : (0 : ℝ) < ((k * 2 : ℕ) : ℝ) ^ 3 := by positivity
  have hmul : (21 / 125 : ℝ) * ((k * 2 : ℕ) : ℝ) ≤ C := by
    have h1 := (div_le_div_iff₀ h2k_sq_pos h2k_cb_pos).mp hbound
    have h2 : (21 / 125 : ℝ) * ((k * 2 : ℕ) : ℝ) ^ 3 =
        ((21 / 125 : ℝ) * ((k * 2 : ℕ) : ℝ)) * ((k * 2 : ℕ) : ℝ) ^ 2 := by ring
    rw [h2] at h1
    exact le_of_mul_le_mul_right h1 h2k_sq_pos
  have hk_gt : max C 0 * 10 < (k : ℝ) := by
    simp only [k]
    push_cast
    exact Nat.lt_floor_add_one _
  have hC_le : C ≤ max C 0 := le_max_left C 0
  have hC0 : 0 ≤ max C 0 := le_max_right C 0
  push_cast at hmul
  nlinarith

/-! ### Table 1 & Section 5: Gate complexity & `r → ∞` no-fast-forwarding limit -/

/-- **Table 1 Gate Complexity Sufficiency (`main.tex:257, 297`)**:
given an error bound `err ≤ C * (λ t)^{1 + r} / N^r` (`C > 0`, `λ t ≥ 0`, `r ≥ 1`), choosing
`N ≥ (C / ε)^{1/r} * (λ t)^{1 + 1/r}` guarantees `err ≤ ε`. -/
theorem qshift_gate_complexity_sufficient {C lam t ε N : ℝ} {r : ℕ} (hr : 1 ≤ r)
    (hC : 0 < C) (hlamt : 0 ≤ lam * t) (hε : 0 < ε) (hN_pos : 0 < N)
    (hN : (C / ε) ^ (1 / (r : ℝ)) * (lam * t) ^ (1 + 1 / (r : ℝ)) ≤ N) :
    C * (lam * t) ^ (r + 1) / N ^ r ≤ ε := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hr_ne : (r : ℝ) ≠ 0 := ne_of_gt hr_pos
  have hpow_le : ((C / ε) ^ (1 / (r : ℝ)) * (lam * t) ^ (1 + 1 / (r : ℝ))) ^ (r : ℝ) ≤
      N ^ (r : ℝ) :=
    Real.rpow_le_rpow (by positivity) hN (le_of_lt hr_pos)
  rw [Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul (by positivity), ← Real.rpow_mul hlamt] at hpow_le
  have h1 : (1 / (r : ℝ)) * (r : ℝ) = 1 := one_div_mul_cancel hr_ne
  have h2 : (1 + 1 / (r : ℝ)) * (r : ℝ) = ((r + 1 : ℕ) : ℝ) := by
    push_cast; field_simp [hr_ne]
  rw [h1, h2, Real.rpow_one, Real.rpow_natCast, Real.rpow_natCast] at hpow_le
  rw [div_le_iff₀ (pow_pos hN_pos r)]
  have hmul : C / ε * (lam * t) ^ (r + 1) * ε ≤ N ^ r * ε :=
    mul_le_mul_of_nonneg_right hpow_le (le_of_lt hε)
  have hsimp : C / ε * (lam * t) ^ (r + 1) * ε = C * (lam * t) ^ (r + 1) := by
    field_simp [ne_of_gt hε]
  linarith

/-- **Section 5 No-Fast-Forwarding Limit (`main.tex:271`)**:
for any `λ t > 0` and target precision `ε > 0`, the Table 1 qSHIFT gate complexity
`(λ t)^{1 + 1/r} / ε^{1/r}` converges to the optimal linear scaling `λ t` as `r → ∞`. -/
theorem qshift_gate_complexity_tendsto_linear {lam t ε : ℝ} (hlamt : 0 < lam * t) (hε : 0 < ε) :
    Filter.Tendsto
      (fun r : ℕ ↦ (lam * t) ^ (1 + 1 / (r : ℝ)) / ε ^ (1 / (r : ℝ)))
      Filter.atTop (𝓝 (lam * t)) := by
  have hinv : Filter.Tendsto (fun r : ℕ ↦ (1 : ℝ) / (r : ℝ)) Filter.atTop (𝓝 (0 : ℝ)) := by
    simpa only [one_div, Function.comp_def] using
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hnum : Filter.Tendsto (fun r : ℕ ↦ (lam * t) ^ (1 + 1 / (r : ℝ)))
      Filter.atTop (𝓝 ((lam * t) ^ (1 + (0 : ℝ)))) :=
    (ContinuousAt.rpow continuousAt_const continuousAt_id (Or.inl (ne_of_gt hlamt))).tendsto.comp
      (tendsto_const_nhds.add hinv)
  have hden : Filter.Tendsto (fun r : ℕ ↦ ε ^ (1 / (r : ℝ))) Filter.atTop (𝓝 (ε ^ (0 : ℝ))) :=
    (ContinuousAt.rpow continuousAt_const continuousAt_id (Or.inl (ne_of_gt hε))).tendsto.comp
      hinv
  have hdiv : Filter.Tendsto
      (fun r : ℕ ↦ (lam * t) ^ (1 + 1 / (r : ℝ)) / ε ^ (1 / (r : ℝ)))
      Filter.atTop (𝓝 ((lam * t) ^ (1 + (0 : ℝ)) / ε ^ (0 : ℝ))) :=
    hnum.div hden (by simp)
  simpa only [add_zero, Real.rpow_one, Real.rpow_zero, div_one] using hdiv

end Papers.arxiv_2604_26263
