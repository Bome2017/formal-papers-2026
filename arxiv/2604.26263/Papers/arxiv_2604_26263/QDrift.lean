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
# qDRIFT Error Bound and Circuit-Ensemble Variance Analysis

Formalizes Section 2.2 (qDRIFT) and Appendix A (Details of qDRIFT calculations) of Sangjin Lee
and Sangkook Choi, *"qSHIFT: An Adaptive Sampling Protocol for Higher-Order Quantum Simulation"*
(`arXiv:2604.26263`, `main.tex:98–137, 376–474`).

## Main definitions

* `Papers.arxiv_2604_26263.qdriftStepChannel`: single-step qDRIFT quantum channel in the
  Heisenberg picture.
* `Papers.arxiv_2604_26263.qdriftEnsembleOp`: `N`-step qDRIFT ensemble average operator
  (`main.tex:117, 405`).
* `Papers.arxiv_2604_26263.qdriftVariance`: circuit-ensemble variance of measurement outcomes
  from `N`-qDRIFT (`main.tex:443`).

## Main results

* `Papers.arxiv_2604_26263.qdriftEnsembleOp_eq_iterate`: exact channel-iteration equivalence.
* `Papers.arxiv_2604_26263.qdrift_error_le`, `qdrift_expectVal_error_le`,
  `qdrift_expectVal_error_isBigO`: explicit non-asymptotic `O(λ^2 t^2 / N)` qDRIFT error bound
  (`main.tex:129, 436`).
* `Papers.arxiv_2604_26263.finiteVariance_iid_sum` and `qdriftVariance_asymptotic_expansion`:
  exact `O(t^2)` variance expansion showing cancellation of `O(t^0)` and `O(t^1)` terms and exact
  leading coefficient `(λ^2 / N) * Var(Re(i ⟨[H_j, Q]⟩))` (`main.tex:467–469`).
* `Papers.arxiv_2604_26263.qdrift_variance_leading_coeff_scales_inv_N`: concrete single-qubit
  witness showing the leading variance coefficient scales as `Θ(λ^2 t^2 / N)` rather than
  `O((λ t / N)^2)` (`main.tex:133, 294, 472`).
-/

public section

namespace Papers.arxiv_2604_26263

open scoped BigOperators Topology

/-! ### Section 2.2 & Appendix A.1: qDRIFT mechanism and `O(λ^2 t^2 / N)` error bound -/

/-- Single-step qDRIFT quantum channel in the Heisenberg picture:
`ℰ(Q) = ∑_i (h_i / λ) V_i(t)† Q V_i(t)` (`main.tex:111–117`). -/
noncomputable def qdriftStepChannel {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [Star A] {L : ℕ}
    (H : HamiltonianSum A L) (N : ℕ) (t : ℝ) (Q : A) : A :=
  ∑ i : Fin L, (H.probWeight i : ℂ) • heisenbergConj (H.poolOp N t i) Q

/-- `N`-step qDRIFT ensemble average operator
`∑_{\vec{s}} p_{\vec{s}} V_{\vec{s}}(t)† Q V_{\vec{s}}(t)` (`main.tex:117, 405`). -/
noncomputable def qdriftEnsembleOp {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [Star A] {L : ℕ}
    (H : HamiltonianSum A L) (N : ℕ) (t : ℝ) (Q : A) : A :=
  ∑ s : Fin N → Fin L,
    ((∏ k : Fin N, H.probWeight (s k)) : ℂ) • heisenbergConj (H.seqOp N t (List.ofFn s)) Q

private theorem qdriftStepChannel_sum {A ι : Type*} [NormedRing A] [NormedAlgebra ℂ A] [Star A]
    {L : ℕ} (H : HamiltonianSum A L) (N : ℕ) (t : ℝ) (s : Finset ι) (f : ι → A) :
    qdriftStepChannel H N t (∑ i ∈ s, f i) = ∑ i ∈ s, qdriftStepChannel H N t (f i) := by
  simp only [qdriftStepChannel, heisenbergConj_sum, Finset.smul_sum]
  exact Finset.sum_comm

private theorem qdriftStepChannel_smul {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [Star A]
    {L : ℕ} (H : HamiltonianSum A L) (N : ℕ) (t : ℝ) (c : ℂ) (Q : A) :
    qdriftStepChannel H N t (c • Q) = c • qdriftStepChannel H N t Q := by
  simp only [qdriftStepChannel, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [heisenbergConj_smul, smul_comm]

/-- Exact channel-iteration equivalence: `N`-step qDRIFT applies the single-step channel
`qdriftStepChannel` `N` times sequentially. -/
theorem qdriftEnsembleOp_eq_iterate {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [StarMul A]
    {L : ℕ} (H : HamiltonianSum A L) (N : ℕ) (t : ℝ) (Q : A) :
    qdriftEnsembleOp H N t Q = (qdriftStepChannel H N t)^[N] Q := by
  -- Prove for general step count `m` with fixed pool scale `N`
  suffices ∀ m : ℕ,
      (∑ s : Fin m → Fin L, ((∏ k : Fin m, H.probWeight (s k)) : ℂ) •
        heisenbergConj (H.seqOp N t (List.ofFn s)) Q) = (qdriftStepChannel H N t)^[m] Q from
    this N
  intro m
  induction m with
  | zero =>
    simp [List.ofFn_zero]
  | succ m ih =>
    rw [Function.iterate_succ_apply', ← ih, qdriftStepChannel_sum]
    have hsplit :
        ∑ s : Fin (m + 1) → Fin L,
            ((∏ k : Fin (m + 1), H.probWeight (s k)) : ℂ) •
              heisenbergConj (H.seqOp N t (List.ofFn s)) Q =
          ∑ prev : Fin m → Fin L, ∑ last : Fin L,
            ((∏ k : Fin m, H.probWeight (prev k)) : ℂ) •
              ((H.probWeight last : ℂ) •
                heisenbergConj (H.poolOp N t last)
                  (heisenbergConj (H.seqOp N t (List.ofFn prev)) Q)) := by
      rw [← Finset.sum_product']
      refine Finset.sum_nbij'
        (fun s ↦ (fun j : Fin m ↦ s j.castSucc, s (Fin.last m)))
        (fun p ↦ Fin.snoc p.1 p.2)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun s _ ↦ by
          funext j
          refine Fin.lastCases ?_ ?_ j <;> simp)
        (fun p _ ↦ by ext j <;> simp)
        (fun s _ ↦ ?_)
      have hprod : (∏ k : Fin (m + 1), (H.probWeight (s k) : ℂ)) =
          (∏ k : Fin m, (H.probWeight (s k.castSucc) : ℂ)) * (H.probWeight (s (Fin.last m)) : ℂ) :=
        Fin.prod_univ_castSucc _
      have hof : List.ofFn s = List.ofFn (fun j : Fin m ↦ s j.castSucc) ++ [s (Fin.last m)] := by
        refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
        simp only [List.length_ofFn] at hi
        by_cases him : i < m
        · rw [List.getElem_ofFn, List.getElem_append_left (by simp [him]), List.getElem_ofFn]
          rfl
        · have hieq : i = m := by omega
          subst hieq
          rw [List.getElem_ofFn, List.getElem_append_right (by simp)]
          simp
          rfl
      dsimp only
      rw [hprod, hof, H.seqOp_append, H.seqOp_cons, H.seqOp_nil, mul_one,
        heisenbergConj_mul, mul_smul]
    rw [hsplit]
    refine Finset.sum_congr rfl fun prev _ ↦ ?_
    rw [qdriftStepChannel_smul, qdriftStepChannel, Finset.smul_sum]

/-- Single-step qDRIFT channel is a contraction on any C*-algebra. -/
theorem norm_qdriftStepChannel_le {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [StarRing A]
    [CStarRing A] [ContinuousStar A] [CompleteSpace A] [StarModule ℂ A] {L : ℕ} [NeZero L]
    (H : HamiltonianSum A L) (N : ℕ) (t : ℝ) (Q : A) :
    ‖qdriftStepChannel H N t Q‖ ≤ ‖Q‖ := by
  calc
    ‖∑ i : Fin L, (H.probWeight i : ℂ) • heisenbergConj (H.poolOp N t i) Q‖
        ≤ ∑ i : Fin L, ‖(H.probWeight i : ℂ) • heisenbergConj (H.poolOp N t i) Q‖ :=
      norm_sum_le _ _
    _ = ∑ i : Fin L, H.probWeight i * ‖heisenbergConj (H.poolOp N t i) Q‖ := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (H.probWeight_nonneg i)]
    _ ≤ ∑ i : Fin L, H.probWeight i * ‖Q‖ := by
      refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (H.probWeight_nonneg i)
      rw [H.poolOp_eq]
      exact norm_heisenbergConj_le_of_mem_unitary
        (expUnitaryOp_mem_unitary (H.terms_selfAdjoint i) _) Q
    _ = ‖Q‖ := by rw [← Finset.sum_mul, H.sum_probWeight, one_mul]

/-- Single-step qDRIFT operator error bound:
`‖ℰ(Q) - e^{i (t/N) H} Q e^{-i (t/N) H}‖ ≤ (2 M λ |t| / N)^2 exp(2 M λ |t| / N) ‖Q‖`. -/
theorem qdrift_step_error_le {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [StarRing A]
    [ContinuousStar A] [CompleteSpace A] [StarModule ℂ A] {L : ℕ} [NeZero L]
    (H : HamiltonianSum A L) {N : ℕ} (hN : 1 ≤ N) (t : ℝ) (Q : A) :
    ‖qdriftStepChannel H N t Q - heisenbergConj (expUnitaryOp H.totalOp (t / (N : ℝ))) Q‖ ≤
      (2 * H.maxTermNorm * (H.totalWeight * |t| / (N : ℝ))) ^ 2 *
        Real.exp (2 * H.maxTermNorm * (H.totalWeight * |t| / (N : ℝ))) * ‖Q‖ := by
  set τ : ℝ := t * H.totalWeight / (N : ℝ)
  set α : ℝ := 2 * H.maxTermNorm * (H.totalWeight * |t| / (N : ℝ))
  have hM0 : 0 ≤ H.maxTermNorm := H.maxTermNorm_nonneg
  have hlam0 : 0 ≤ H.totalWeight := H.totalWeight_nonneg
  have hα : 0 ≤ α := by positivity
  have hτ_abs : |τ| = H.totalWeight * |t| / (N : ℝ) := by
    simp only [τ, abs_div, abs_mul, abs_of_pos H.totalWeight_pos, Nat.abs_cast]
    ring
  have hN_ne : ((N : ℝ)) ≠ 0 := by positivity
  have hlam_ne : H.totalWeight ≠ 0 := ne_of_gt H.totalWeight_pos
  -- First-order Taylor linearization shared by qDRIFT step and ideal step
  set L1 : A := Q + (Complex.I * ((t / (N : ℝ) : ℝ) : ℂ)) • nestedCommutator H.totalOp Q 1
  have hqdrift_L1 : ‖qdriftStepChannel H N t Q - L1‖ ≤ α ^ 2 / 2 * Real.exp α * ‖Q‖ := by
    have hL1_sum : L1 = ∑ i : Fin L, (H.probWeight i : ℂ) •
        (Q + (Complex.I * (τ : ℂ)) • nestedCommutator (H.terms i) Q 1) := by
      dsimp only [L1]
      simp only [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul]
      have hsum1 : (∑ i : Fin L, (H.probWeight i : ℂ)) = 1 := by
        exact_mod_cast H.sum_probWeight
      rw [hsum1, one_smul]
      congr 1
      have hcomm : nestedCommutator H.totalOp Q 1 =
          ∑ i : Fin L, (H.weights i : ℂ) • nestedCommutator (H.terms i) Q 1 := by
        simp only [HamiltonianSum.totalOp_eq, nestedCommutator_one, Finset.sum_mul, Finset.mul_sum,
          ← Finset.sum_sub_distrib, smul_mul_assoc, mul_smul_comm, ← smul_sub]
      rw [hcomm, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_smul, smul_smul]
      congr 1
      simp only [HamiltonianSum.probWeight_eq, τ]
      push_cast
      have hlamC : (H.totalWeight : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam_ne
      have hNC : ((N : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hN_ne
      field_simp [hlamC, hNC]
    rw [qdriftStepChannel, hL1_sum, ← Finset.sum_sub_distrib]
    calc
      ‖∑ i : Fin L, ((H.probWeight i : ℂ) • heisenbergConj (H.poolOp N t i) Q -
          (H.probWeight i : ℂ) • (Q + (Complex.I * (τ : ℂ)) • nestedCommutator (H.terms i) Q 1))‖
          ≤ ∑ i : Fin L, ‖(H.probWeight i : ℂ) • (heisenbergConj (H.poolOp N t i) Q -
            (Q + (Complex.I * (τ : ℂ)) • nestedCommutator (H.terms i) Q 1))‖ := by
        simp_rw [← smul_sub]
        exact norm_sum_le _ _
      _ ≤ ∑ i : Fin L, H.probWeight i * (α ^ 2 / 2 * Real.exp α * ‖Q‖) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (H.probWeight_nonneg i)]
        refine mul_le_mul_of_nonneg_left ?_ (H.probWeight_nonneg i)
        rw [HamiltonianSum.poolOp_eq, heisenbergConj_expUnitaryOp_eq_exp_ad (H.terms_selfAdjoint i)]
        set X : A →L[ℂ] A := (Complex.I * (τ : ℂ)) • adCLM (H.terms i)
        have hX : ‖X‖ ≤ α := by
          rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
            hτ_abs]
          calc
            H.totalWeight * |t| / (N : ℝ) * ‖adCLM (H.terms i)‖
                ≤ H.totalWeight * |t| / (N : ℝ) * (2 * ‖H.terms i‖) :=
              mul_le_mul_of_nonneg_left (norm_adCLM_le _) (by positivity)
            _ ≤ H.totalWeight * |t| / (N : ℝ) * (2 * H.maxTermNorm) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (H.norm_term_le_maxTermNorm i) (by positivity))
                (by positivity)
            _ = α := by ring
        have h2sum : (∑ n ∈ Finset.range 2, ((n.factorial : ℂ)⁻¹) • X ^ n) Q =
            Q + (Complex.I * (τ : ℂ)) • nestedCommutator (H.terms i) Q 1 := by
          simp [Finset.sum_range_succ, X]
        rw [← h2sum, ← sub_apply]
        calc
          ‖(NormedSpace.exp X - ∑ n ∈ Finset.range 2, ((n.factorial : ℂ)⁻¹) • X ^ n) Q‖
              ≤ ‖NormedSpace.exp X - ∑ n ∈ Finset.range 2, ((n.factorial : ℂ)⁻¹) • X ^ n‖ * ‖Q‖ :=
            ContinuousLinearMap.le_opNorm _ Q
          _ ≤ (‖X‖ ^ 2 / ((2 : ℕ).factorial : ℝ) * Real.exp ‖X‖) * ‖Q‖ :=
            mul_le_mul_of_nonneg_right (norm_exp_sub_partialSum_le X (by omega)) (norm_nonneg Q)
          _ ≤ α ^ 2 / 2 * Real.exp α * ‖Q‖ := by
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg Q)
            have hfac : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num
            rw [hfac]
            exact mul_le_mul (div_le_div_of_nonneg_right
              (pow_le_pow_left₀ (norm_nonneg X) hX 2) (by positivity))
              (Real.exp_le_exp.mpr hX) (Real.exp_nonneg _) (by positivity)
      _ = α ^ 2 / 2 * Real.exp α * ‖Q‖ := by rw [← Finset.sum_mul, H.sum_probWeight, one_mul]
  have hideal_L1 : ‖heisenbergConj (expUnitaryOp H.totalOp (t / (N : ℝ))) Q - L1‖ ≤
      α ^ 2 / 2 * Real.exp α * ‖Q‖ := by
    rw [heisenbergConj_expUnitaryOp_eq_exp_ad H.totalOp_isSelfAdjoint]
    set Y : A →L[ℂ] A := (Complex.I * ((t / (N : ℝ) : ℝ) : ℂ)) • adCLM H.totalOp
    have hnorm_H : ‖H.totalOp‖ ≤ H.totalWeight * H.maxTermNorm := by
      rw [H.totalOp_eq]
      calc
        ‖∑ i : Fin L, (H.weights i : ℂ) • H.terms i‖
            ≤ ∑ i : Fin L, ‖(H.weights i : ℂ) • H.terms i‖ := norm_sum_le _ _
        _ = ∑ i : Fin L, H.weights i * ‖H.terms i‖ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (H.weights_pos i)]
        _ ≤ ∑ i : Fin L, H.weights i * H.maxTermNorm :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (H.norm_term_le_maxTermNorm i) (le_of_lt (H.weights_pos i))
        _ = H.totalWeight * H.maxTermNorm := by rw [← Finset.sum_mul, H.totalWeight_eq]
    have hY : ‖Y‖ ≤ α := by
      rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_div, Nat.abs_cast]
      calc
        |t| / (N : ℝ) * ‖adCLM H.totalOp‖ ≤ |t| / (N : ℝ) * (2 * ‖H.totalOp‖) :=
          mul_le_mul_of_nonneg_left (norm_adCLM_le _) (by positivity)
        _ ≤ |t| / (N : ℝ) * (2 * (H.totalWeight * H.maxTermNorm)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hnorm_H (by positivity)) (by positivity)
        _ = α := by ring
    have h2sum : (∑ n ∈ Finset.range 2, ((n.factorial : ℂ)⁻¹) • Y ^ n) Q = L1 := by
      simp [Finset.sum_range_succ, Y, L1]
    rw [← h2sum, ← sub_apply]
    calc
      ‖(NormedSpace.exp Y - ∑ n ∈ Finset.range 2, ((n.factorial : ℂ)⁻¹) • Y ^ n) Q‖
          ≤ ‖NormedSpace.exp Y - ∑ n ∈ Finset.range 2, ((n.factorial : ℂ)⁻¹) • Y ^ n‖ * ‖Q‖ :=
        ContinuousLinearMap.le_opNorm _ Q
      _ ≤ (‖Y‖ ^ 2 / ((2 : ℕ).factorial : ℝ) * Real.exp ‖Y‖) * ‖Q‖ :=
        mul_le_mul_of_nonneg_right (norm_exp_sub_partialSum_le Y (by omega)) (norm_nonneg Q)
      _ ≤ α ^ 2 / 2 * Real.exp α * ‖Q‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg Q)
        have hfac : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num
        rw [hfac]
        exact mul_le_mul (div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg Y) hY 2) (by positivity))
          (Real.exp_le_exp.mpr hY) (Real.exp_nonneg _) (by positivity)
  have htri : qdriftStepChannel H N t Q - heisenbergConj (expUnitaryOp H.totalOp (t / (N : ℝ))) Q =
      (qdriftStepChannel H N t Q - L1) -
        (heisenbergConj (expUnitaryOp H.totalOp (t / (N : ℝ))) Q - L1) := by abel
  calc
    ‖qdriftStepChannel H N t Q - heisenbergConj (expUnitaryOp H.totalOp (t / (N : ℝ))) Q‖
        ≤ ‖qdriftStepChannel H N t Q - L1‖ +
          ‖heisenbergConj (expUnitaryOp H.totalOp (t / (N : ℝ))) Q - L1‖ := by
      rw [htri]; exact norm_sub_le _ _
    _ ≤ α ^ 2 / 2 * Real.exp α * ‖Q‖ + α ^ 2 / 2 * Real.exp α * ‖Q‖ :=
      add_le_add hqdrift_L1 hideal_L1
    _ = α ^ 2 * Real.exp α * ‖Q‖ := by ring

/-- **Main qDRIFT Error Bound** (`main.tex:129, 436`):
for any C*-algebra `A` (in particular `E →L[ℂ] E` on a Hilbert space), any `L ≥ 1`, `N ≥ 1`,
time `t : ℝ`, and observable `Q : A`,
`‖qdriftEnsembleOp H N t Q - U(t)† Q U(t)‖ ≤ (4 M^2 (λ |t|)^2 / N) exp(2 M λ |t| / N) ‖Q‖`. -/
theorem qdrift_error_le {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [StarRing A] [CStarRing A]
    [ContinuousStar A] [CompleteSpace A] [StarModule ℂ A] {L : ℕ} [NeZero L]
    (H : HamiltonianSum A L) {N : ℕ} (hN : 1 ≤ N) (t : ℝ) (Q : A) :
    ‖qdriftEnsembleOp H N t Q - heisenbergConj (expUnitaryOp H.totalOp t) Q‖ ≤
      4 * H.maxTermNorm ^ 2 * (H.totalWeight * |t|) ^ 2 / (N : ℝ) *
        Real.exp (2 * H.maxTermNorm * (H.totalWeight * |t| / (N : ℝ))) * ‖Q‖ := by
  set E : A → A := qdriftStepChannel H N t
  set U : A → A := fun B ↦ heisenbergConj (expUnitaryOp H.totalOp (t / (N : ℝ))) B
  set δ : ℝ := (2 * H.maxTermNorm * (H.totalWeight * |t| / (N : ℝ))) ^ 2 *
    Real.exp (2 * H.maxTermNorm * (H.totalWeight * |t| / (N : ℝ)))
  have hU_iter : ∀ m : ℕ, ∀ B : A,
      U^[m] B = heisenbergConj (expUnitaryOp H.totalOp ((m : ℝ) * (t / (N : ℝ)))) B := by
    intro m
    induction m with
    | zero => intro B; simp
    | succ m ih =>
      intro B
      rw [Function.iterate_succ_apply', ih]
      dsimp only [U]
      rw [← heisenbergConj_mul, ← expUnitaryOp_add]
      congr 2
      push_cast
      ring
  have hN_ne : (N : ℝ) ≠ 0 := by positivity
  have hideal : heisenbergConj (expUnitaryOp H.totalOp t) Q = U^[N] Q := by
    rw [hU_iter N Q]
    congr 2
    field_simp [hN_ne]
  rw [qdriftEnsembleOp_eq_iterate, hideal]
  -- Telescoping contraction bound: `‖E^[m] B - U^[m] B‖ ≤ m * δ * ‖B‖`
  have htele : ∀ m : ℕ, ∀ B : A, ‖E^[m] B - U^[m] B‖ ≤ (m : ℝ) * δ * ‖B‖ := by
    intro m
    induction m with
    | zero => intro B; simp
    | succ m ih =>
      intro B
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hsub : E (E^[m] B) - U (U^[m] B) =
          E (E^[m] B - U^[m] B) + (E (U^[m] B) - U (U^[m] B)) := by
        have hEsub : E (E^[m] B - U^[m] B) = E (E^[m] B) - E (U^[m] B) := by
          simp only [E, qdriftStepChannel, heisenbergConj_sub, smul_sub, Finset.sum_sub_distrib]
        rw [hEsub]
        abel
      have hU_norm : ‖U^[m] B‖ ≤ ‖B‖ := by
        rw [hU_iter m B]
        exact norm_heisenbergConj_le_of_mem_unitary
          (expUnitaryOp_mem_unitary H.totalOp_isSelfAdjoint _) B
      calc
        ‖E (E^[m] B) - U (U^[m] B)‖
            ≤ ‖E (E^[m] B - U^[m] B)‖ + ‖E (U^[m] B) - U (U^[m] B)‖ := by
          rw [hsub]; exact norm_add_le _ _
        _ ≤ ‖E^[m] B - U^[m] B‖ + δ * ‖U^[m] B‖ :=
          add_le_add (norm_qdriftStepChannel_le H N t _) (qdrift_step_error_le H hN t _)
        _ ≤ (m : ℝ) * δ * ‖B‖ + δ * ‖B‖ :=
          add_le_add (ih B) (mul_le_mul_of_nonneg_left hU_norm (by positivity))
        _ = ((m + 1 : ℕ) : ℝ) * δ * ‖B‖ := by push_cast; ring
  have hres := htele N Q
  have halg : (N : ℝ) * δ * ‖Q‖ =
      4 * H.maxTermNorm ^ 2 * (H.totalWeight * |t|) ^ 2 / (N : ℝ) *
        Real.exp (2 * H.maxTermNorm * (H.totalWeight * |t| / (N : ℝ))) * ‖Q‖ := by
    simp only [δ]
    field_simp [hN_ne]
    ring
  rwa [halg] at hres

/-- Expectation-value qDRIFT error bound (`main.tex:129`):
`‖⟨Q(t)⟩_U - ⟨Q(t)⟩_qDRIFT‖ ≤ (4 M^2 (λ |t|)^2 / N) exp(2 M λ |t| / N) ‖Q‖ ‖ψ‖^2`. -/
theorem qdrift_expectVal_error_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {L : ℕ} [NeZero L] (H : HamiltonianSum (E →L[ℂ] E) L)
    {N : ℕ} (hN : 1 ≤ N) (t : ℝ) (Q : E →L[ℂ] E) (ψ : E) :
    ‖expectVal ψ (heisenbergConj (expUnitaryOp H.totalOp t) Q) -
        expectVal ψ (qdriftEnsembleOp H N t Q)‖ ≤
      4 * H.maxTermNorm ^ 2 * (H.totalWeight * |t|) ^ 2 / (N : ℝ) *
        Real.exp (2 * H.maxTermNorm * (H.totalWeight * |t| / (N : ℝ))) * ‖Q‖ * ‖ψ‖ ^ 2 := by
  rw [← expectVal_sub, ← neg_sub, expectVal_neg, norm_neg]
  calc
    ‖expectVal ψ (qdriftEnsembleOp H N t Q - heisenbergConj (expUnitaryOp H.totalOp t) Q)‖
        ≤ ‖qdriftEnsembleOp H N t Q - heisenbergConj (expUnitaryOp H.totalOp t) Q‖ * ‖ψ‖ ^ 2 :=
      norm_expectVal_le ψ _
    _ ≤ _ := mul_le_mul_of_nonneg_right (qdrift_error_le H hN t Q) (sq_nonneg _)

/-- Asymptotic qDRIFT error scaling `⟨Q(t)⟩_U - ⟨Q(t)⟩_qDRIFT = O(t^2)` as `t → 0`
(`main.tex:129, 436`). -/
theorem qdrift_expectVal_error_isBigO {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {L : ℕ} [NeZero L] (H : HamiltonianSum (E →L[ℂ] E) L)
    {N : ℕ} (hN : 1 ≤ N) (Q : E →L[ℂ] E) (ψ : E) :
    (fun t : ℝ ↦ expectVal ψ (heisenbergConj (expUnitaryOp H.totalOp t) Q) -
        expectVal ψ (qdriftEnsembleOp H N t Q)) =O[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t ^ 2) := by
  set C : ℝ := 4 * H.maxTermNorm ^ 2 * H.totalWeight ^ 2 / (N : ℝ) *
    Real.exp (2 * H.maxTermNorm * (H.totalWeight * 1 / (N : ℝ))) * ‖Q‖ * ‖ψ‖ ^ 2
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with t ht
  have ht1 : |t| ≤ 1 := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    exact le_of_lt ht
  have hexp_le : Real.exp (2 * H.maxTermNorm * (H.totalWeight * |t| / (N : ℝ))) ≤
      Real.exp (2 * H.maxTermNorm * (H.totalWeight * 1 / (N : ℝ))) := by
    refine Real.exp_le_exp.mpr ?_
    have hM := H.maxTermNorm_nonneg
    have hlam := H.totalWeight_nonneg
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    gcongr
  calc
    ‖expectVal ψ (heisenbergConj (expUnitaryOp H.totalOp t) Q) -
        expectVal ψ (qdriftEnsembleOp H N t Q)‖
        ≤ 4 * H.maxTermNorm ^ 2 * (H.totalWeight * |t|) ^ 2 / (N : ℝ) *
            Real.exp (2 * H.maxTermNorm * (H.totalWeight * |t| / (N : ℝ))) * ‖Q‖ * ‖ψ‖ ^ 2 :=
      qdrift_expectVal_error_le H hN t Q ψ
    _ ≤ C * ‖t ^ 2‖ := by
      rw [Real.norm_eq_abs, abs_sq]
      have hnonneg : 0 ≤ 4 * H.maxTermNorm ^ 2 * H.totalWeight ^ 2 / (N : ℝ) := by positivity
      have h2 : (H.totalWeight * |t|) ^ 2 = H.totalWeight ^ 2 * t ^ 2 := by
        rw [mul_pow, sq_abs]
      rw [h2]
      calc
        4 * H.maxTermNorm ^ 2 * (H.totalWeight ^ 2 * t ^ 2) / (N : ℝ) *
            Real.exp (2 * H.maxTermNorm * (H.totalWeight * |t| / (N : ℝ))) * ‖Q‖ * ‖ψ‖ ^ 2
            = (4 * H.maxTermNorm ^ 2 * H.totalWeight ^ 2 / (N : ℝ) *
                Real.exp (2 * H.maxTermNorm * (H.totalWeight * |t| / (N : ℝ))) * ‖Q‖ * ‖ψ‖ ^ 2) *
              t ^ 2 := by ring
        _ ≤ C * t ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg t)
          simp only [C]
          gcongr

/-! ### Section 2.2 & Appendix A.2: qDRIFT variance -/

/-- Circuit-ensemble variance of measurement outcomes from `N`-qDRIFT (`main.tex:443`):
`Var(⟨Q⟩_qDRIFT) = ∑_{\vec{s}} p_{\vec{s}} ⟨ψ | V_{\vec{s}}† Q V_{\vec{s}} | ψ⟩^2 -
(∑_{\vec{s}} p_{\vec{s}} ⟨ψ | V_{\vec{s}}† Q V_{\vec{s}} | ψ⟩)^2`. -/
noncomputable def qdriftVariance {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {L : ℕ}
    (H : HamiltonianSum (E →L[ℂ] E) L) (N : ℕ) (t : ℝ) (Q : E →L[ℂ] E) (ψ : E) : ℝ :=
  finiteVariance (fun s : Fin N → Fin L ↦ ∏ k : Fin N, H.probWeight (s k))
    (fun s ↦ (expectVal ψ (heisenbergConj (H.seqOp N t (List.ofFn s)) Q)).re)

/-- Exact variance of an i.i.d. sum of `N` copies of `g : Fin L → ℝ`:
`Var(∑_{k=1}^N g(s_k)) = N * Var(g)` (the key identity governing Appendix A.2, `main.tex:468`). -/
theorem finiteVariance_iid_sum {L : ℕ} (p : Fin L → ℝ) (hp : ∑ i : Fin L, p i = 1)
    (N : ℕ) (g : Fin L → ℝ) :
    finiteVariance (fun s : Fin N → Fin L ↦ ∏ k : Fin N, p (s k))
        (fun s ↦ ∑ k : Fin N, g (s k)) =
      (N : ℝ) * finiteVariance p g := by
  have hsum_prod : ∀ m : ℕ, ∑ s : Fin m → Fin L, ∏ k : Fin m, p (s k) = 1 := by
    intro m
    rw [← Fintype.prod_sum (fun (_ : Fin m) (i : Fin L) ↦ p i)]
    simp [hp]
  set μ : ℝ := finiteExpect p g
  set g₀ : Fin L → ℝ := fun i ↦ g i - μ
  have hg₀_mean : ∑ i : Fin L, p i * g₀ i = 0 := by
    simp only [g₀, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp, one_mul, μ,
      finiteExpect_eq, sub_self]
  have hshift :
      finiteVariance (fun s : Fin N → Fin L ↦ ∏ k : Fin N, p (s k))
          (fun s ↦ ∑ k : Fin N, g (s k)) =
        finiteVariance (fun s : Fin N → Fin L ↦ ∏ k : Fin N, p (s k))
          (fun s ↦ ∑ k : Fin N, g₀ (s k)) := by
    have hfun : (fun s : Fin N → Fin L ↦ ∑ k : Fin N, g (s k)) =
        fun s ↦ (∑ k : Fin N, g₀ (s k)) + (N : ℝ) * μ := by
      funext s
      simp only [g₀, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      ring
    rw [hfun, finiteVariance_add_const (hsum_prod N)]
  rw [hshift, finiteVariance_eq]
  -- Mean of `∑ g₀(s_k)` is 0
  have hmean0 : ∑ s : Fin N → Fin L, (∏ k : Fin N, p (s k)) * ∑ k : Fin N, g₀ (s k) = 0 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k₀ _ ↦ ?_
    have hfact :
        ∑ s : Fin N → Fin L, (∏ k : Fin N, p (s k)) * g₀ (s k₀) =
          ∏ k : Fin N, ∑ i : Fin L, if k = k₀ then p i * g₀ i else p i := by
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have : (∏ k : Fin N, if k = k₀ then p (s k) * g₀ (s k) else p (s k)) =
          (∏ k : Fin N, p (s k)) * g₀ (s k₀) := by
        have hsplit : ∀ k : Fin N,
            (if k = k₀ then p (s k) * g₀ (s k) else p (s k)) =
              p (s k) * (if k = k₀ then g₀ (s k) else 1) := by
          intro k; split_ifs <;> ring
        simp_rw [hsplit, Finset.prod_mul_distrib]
        simp
      exact this.symm
    rw [hfact]
    refine Finset.prod_eq_zero (Finset.mem_univ k₀) ?_
    simp [hg₀_mean]
  rw [hmean0, sq, zero_mul, sub_zero]
  -- Second moment: cross terms `k₁ ≠ k₂` vanish, diagonal `k₁ = k₂` gives `N * ∑ p_i g₀(i)^2`
  have hsq :
      ∑ s : Fin N → Fin L, (∏ k : Fin N, p (s k)) * (∑ k : Fin N, g₀ (s k)) ^ 2 =
        ∑ k₁ : Fin N, ∑ k₂ : Fin N,
          ∑ s : Fin N → Fin L, (∏ k : Fin N, p (s k)) * (g₀ (s k₁) * g₀ (s k₂)) := by
    simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    rw [Finset.sum_comm]
  rw [hsq]
  have hterm : ∀ k₁ k₂ : Fin N,
      ∑ s : Fin N → Fin L, (∏ k : Fin N, p (s k)) * (g₀ (s k₁) * g₀ (s k₂)) =
        if k₁ = k₂ then ∑ i : Fin L, p i * (g₀ i) ^ 2 else 0 := by
    intro k₁ k₂
    by_cases heq : k₁ = k₂
    · subst heq
      simp only [↓reduceIte]
      have hfact :
          ∑ s : Fin N → Fin L, (∏ k : Fin N, p (s k)) * (g₀ (s k₁) * g₀ (s k₁)) =
            ∏ k : Fin N, ∑ i : Fin L, if k = k₁ then p i * (g₀ i) ^ 2 else p i := by
        rw [Fintype.prod_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        have hsplit : ∀ k : Fin N,
            (if k = k₁ then p (s k) * (g₀ (s k)) ^ 2 else p (s k)) =
              p (s k) * (if k = k₁ then (g₀ (s k)) ^ 2 else 1) := by
          intro k; split_ifs <;> ring
        simp_rw [hsplit, Finset.prod_mul_distrib]
        simp [sq]
      rw [hfact]
      rw [Finset.prod_eq_single k₁]
      · simp
      · intro k _ hk; simp [hk, hp]
      · intro h; exact absurd (Finset.mem_univ k₁) h
    · simp only [heq, ↓reduceIte]
      have hfact :
          ∑ s : Fin N → Fin L, (∏ k : Fin N, p (s k)) * (g₀ (s k₁) * g₀ (s k₂)) =
            ∏ k : Fin N, ∑ i : Fin L,
              if k = k₁ then p i * g₀ i else if k = k₂ then p i * g₀ i else p i := by
        rw [Fintype.prod_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        have hsplit : ∀ k : Fin N,
            (if k = k₁ then p (s k) * g₀ (s k)
              else if k = k₂ then p (s k) * g₀ (s k) else p (s k)) =
              p (s k) * (if k = k₁ then g₀ (s k) else 1) * (if k = k₂ then g₀ (s k) else 1) := by
          intro k
          by_cases h1 : k = k₁
          · subst h1
            simp [heq]
          · by_cases h2 : k = k₂
            · subst h2
              simp [Ne.symm heq]
            · simp [h1, h2]
        simp_rw [hsplit, Finset.prod_mul_distrib]
        simp [mul_assoc]
      rw [hfact]
      refine Finset.prod_eq_zero (Finset.mem_univ k₁) ?_
      simp [hg₀_mean]
  simp_rw [hterm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [finiteVariance_eq_expect_sq_sub hp g]

/-- Exact leading `O(t^2)` variance expansion for `N`-qDRIFT (Appendix A.2, `main.tex:447–469`):
the `O(t^0)` and `O(t^1)` terms cancel identically, and the `O(t^2)` remainder equals
`(t^2 λ^2 / N) * Var_p(Re(i ⟨[H_j, Q]⟩)) + O(t^3)`. -/
theorem qdriftVariance_asymptotic_expansion {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {L : ℕ} [NeZero L]
    (H : HamiltonianSum (E →L[ℂ] E) L) {N : ℕ} (hN : 1 ≤ N) (Q : E →L[ℂ] E) (ψ : E) :
    (fun t : ℝ ↦ qdriftVariance H N t Q ψ -
        (t * H.totalWeight) ^ 2 / (N : ℝ) *
          finiteVariance H.probWeight
            (fun i ↦ (Complex.I * expectVal ψ (nestedCommutator (H.terms i) Q 1)).re)) =O[𝓝 (0 : ℝ)]
      (fun t : ℝ ↦ |t| ^ 3) := by
  set pN : (Fin N → Fin L) → ℝ := fun s ↦ ∏ k : Fin N, H.probWeight (s k)
  have hpN_nn : ∀ s, 0 ≤ pN s := fun s ↦
    Finset.prod_nonneg fun k _ ↦ H.probWeight_nonneg (s k)
  have hpN_sum : ∑ s : Fin N → Fin L, pN s = 1 := by
    rw [← Fintype.prod_sum (fun (_ : Fin N) (i : Fin L) ↦ H.probWeight i)]
    simp [H.sum_probWeight]
  set g : Fin L → ℝ := fun i ↦ (Complex.I * expectVal ψ (nestedCommutator (H.terms i) Q 1)).re
  set q0 : ℝ := (expectVal ψ Q).re
  -- For each sequence `s`, `X_s(t) = q0 + (t λ / N) ∑_k g(s_k) + R_s(t)` with `|R_s(t)| ≤ C_R t^2`!
  set M : ℝ := H.maxTermNorm
  set lamH : ℝ := H.totalWeight
  have hM0 : 0 ≤ M := H.maxTermNorm_nonneg
  have hlam0 : 0 ≤ lamH := H.totalWeight_nonneg
  have hN_ne : (N : ℝ) ≠ 0 := by positivity
  have hrem_bound : ∀ t : ℝ, |t| ≤ 1 → ∀ s : Fin N → Fin L,
      |(expectVal ψ (heisenbergConj (H.seqOp N t (List.ofFn s)) Q)).re -
          (q0 + (t * lamH / (N : ℝ)) * ∑ k : Fin N, g (s k))| ≤
        (2 * M * lamH) ^ 2 / 2 * Real.exp (2 * M * lamH) * ‖Q‖ * ‖ψ‖ ^ 2 * t ^ 2 := by
    intro t ht1 s
    set l : List (ℝ × (E →L[ℂ] E)) :=
      (List.ofFn s).map (fun i ↦ (lamH / (N : ℝ), H.terms i))
    have hl_sa : ∀ p ∈ l, IsSelfAdjoint p.2 := by
      intro p hp
      rcases List.mem_map.mp hp with ⟨i, _, rfl⟩
      exact H.terms_selfAdjoint i
    have hl_prod : (l.map (fun p ↦ expUnitaryOp p.2 (p.1 * t))).prod =
        H.seqOp N t (List.ofFn s) := by
      simp only [l, List.map_map, HamiltonianSum.seqOp_eq, Function.comp_def]
      congr 1
      refine List.map_congr_left fun i _ ↦ ?_
      rw [HamiltonianSum.poolOp_eq]
      congr 1; ring
    have hl_sum : (l.map (fun p ↦ (p.1 : ℂ) • p.2)).sum =
        ((lamH / (N : ℝ) : ℝ) : ℂ) • ∑ k : Fin N, H.terms (s k) := by
      have hmap : l.map (fun p ↦ (p.1 : ℂ) • p.2) =
          List.ofFn (fun k : Fin N ↦ ((lamH / (N : ℝ) : ℝ) : ℂ) • H.terms (s k)) := by
        simp only [l, List.map_ofFn, Function.comp_def]
      rw [hmap, List.sum_ofFn, ← Finset.smul_sum]
    have hl_norm_sum : (l.map (fun p ↦ |p.1| * ‖p.2‖)).sum ≤ M * lamH := by
      have hmap : l.map (fun p ↦ |p.1| * ‖p.2‖) =
          List.ofFn (fun k : Fin N ↦ |lamH / (N : ℝ)| * ‖H.terms (s k)‖) := by
        simp only [l, List.map_ofFn, Function.comp_def]
      rw [hmap, List.sum_ofFn]
      calc
        ∑ k : Fin N, |lamH / (N : ℝ)| * ‖H.terms (s k)‖
            ≤ ∑ _k : Fin N, (lamH / (N : ℝ)) * M := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left (H.norm_term_le_maxTermNorm (s k)) (by positivity)
        _ = M * lamH := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hN_ne]
    have hbase := heisenbergConj_list_expUnitaryOp_firstOrder l hl_sa t Q
    rw [hl_prod, hl_sum] at hbase
    have hlin_re :
        (expectVal ψ (Q + (Complex.I * (t : ℂ)) •
            nestedCommutator (((lamH / (N : ℝ) : ℝ) : ℂ) • ∑ k : Fin N, H.terms (s k)) Q 1)).re =
          q0 + (t * lamH / (N : ℝ)) * ∑ k : Fin N, g (s k) := by
      rw [expectVal_add, expectVal_smul, nestedCommutator_smul_left, pow_one, expectVal_smul]
      have hcomm_sum : nestedCommutator (∑ k : Fin N, H.terms (s k)) Q 1 =
          ∑ k : Fin N, nestedCommutator (H.terms (s k)) Q 1 := by
        simp only [nestedCommutator_one, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      rw [hcomm_sum, expectVal_sum, Complex.add_re]
      congr 1
      have hre_mul :
          (Complex.I * (t : ℂ) * (((lamH / (N : ℝ) : ℝ) : ℂ) *
              ∑ k : Fin N, expectVal ψ (nestedCommutator (H.terms (s k)) Q 1))).re =
            (t * lamH / (N : ℝ)) * ∑ k : Fin N, g (s k) := by
        have h1 : Complex.I * (t : ℂ) * (((lamH / (N : ℝ) : ℝ) : ℂ) *
            ∑ k : Fin N, expectVal ψ (nestedCommutator (H.terms (s k)) Q 1)) =
            ((t * lamH / (N : ℝ) : ℝ) : ℂ) *
              ∑ k : Fin N, (Complex.I * expectVal ψ (nestedCommutator (H.terms (s k)) Q 1)) := by
          rw [← Finset.mul_sum]
          push_cast
          ring
        rw [h1, Complex.re_ofReal_mul, Complex.re_sum]
      exact hre_mul
    calc
      |(expectVal ψ (heisenbergConj (H.seqOp N t (List.ofFn s)) Q)).re -
          (q0 + (t * lamH / (N : ℝ)) * ∑ k : Fin N, g (s k))|
          = |(expectVal ψ (heisenbergConj (H.seqOp N t (List.ofFn s)) Q -
              (Q + (Complex.I * (t : ℂ)) • nestedCommutator
                (((lamH / (N : ℝ) : ℝ) : ℂ) • ∑ k : Fin N, H.terms (s k)) Q 1))).re| := by
        rw [← hlin_re, ← Complex.sub_re, expectVal_sub]
      _ ≤ ‖expectVal ψ (heisenbergConj (H.seqOp N t (List.ofFn s)) Q -
            (Q + (Complex.I * (t : ℂ)) •
              nestedCommutator (((lamH / (N : ℝ) : ℝ) : ℂ) • ∑ k : Fin N, H.terms (s k)) Q 1))‖ :=
        Complex.abs_re_le_norm _
      _ ≤ ‖heisenbergConj (H.seqOp N t (List.ofFn s)) Q -
            (Q + (Complex.I * (t : ℂ)) •
              nestedCommutator (((lamH / (N : ℝ) : ℝ) : ℂ) • ∑ k : Fin N, H.terms (s k)) Q 1)‖ *
            ‖ψ‖ ^ 2 := norm_expectVal_le ψ _
      _ ≤ ((2 * |t| * (l.map (fun p ↦ |p.1| * ‖p.2‖)).sum) ^ 2 / 2 *
            Real.exp (2 * |t| * (l.map (fun p ↦ |p.1| * ‖p.2‖)).sum) * ‖Q‖) * ‖ψ‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hbase (sq_nonneg _)
      _ ≤ (2 * M * lamH) ^ 2 / 2 * Real.exp (2 * M * lamH) * ‖Q‖ * ‖ψ‖ ^ 2 * t ^ 2 := by
        have hsum_nn : 0 ≤ (l.map (fun p ↦ |p.1| * ‖p.2‖)).sum :=
          List.sum_nonneg fun x hx ↦ by rcases List.mem_map.mp hx with ⟨q, _, rfl⟩; positivity
        have h1 : 2 * |t| * (l.map (fun p ↦ |p.1| * ‖p.2‖)).sum ≤ 2 * |t| * (M * lamH) :=
          mul_le_mul_of_nonneg_left hl_norm_sum (by positivity)
        have h2 : 2 * |t| * (M * lamH) ≤ 2 * M * lamH := by
          have : 0 ≤ 2 * (M * lamH) := by positivity
          nlinarith
        have hsq :
            (2 * |t| * (l.map (fun p ↦ |p.1| * ‖p.2‖)).sum) ^ 2 ≤ (2 * M * lamH) ^ 2 * t ^ 2 := by
          calc
            (2 * |t| * (l.map (fun p ↦ |p.1| * ‖p.2‖)).sum) ^ 2
                ≤ (2 * |t| * (M * lamH)) ^ 2 :=
              pow_le_pow_left₀ (by positivity) h1 2
            _ = (2 * M * lamH) ^ 2 * t ^ 2 := by rw [mul_pow, mul_pow, sq_abs]; ring
        have hexp : Real.exp (2 * |t| * (l.map (fun p ↦ |p.1| * ‖p.2‖)).sum) ≤
            Real.exp (2 * M * lamH) := Real.exp_le_exp.mpr (le_trans h1 h2)
        have hQψ : 0 ≤ ‖Q‖ * ‖ψ‖ ^ 2 := by positivity
        calc
          (2 * |t| * (l.map (fun p ↦ |p.1| * ‖p.2‖)).sum) ^ 2 / 2 *
              Real.exp (2 * |t| * (l.map (fun p ↦ |p.1| * ‖p.2‖)).sum) * ‖Q‖ * ‖ψ‖ ^ 2
              ≤ ((2 * M * lamH) ^ 2 * t ^ 2 / 2) * Real.exp (2 * M * lamH) * ‖Q‖ * ‖ψ‖ ^ 2 := by
            have h0 : 0 ≤ (2 * M * lamH) ^ 2 * t ^ 2 / 2 := by positivity
            gcongr
          _ = (2 * M * lamH) ^ 2 / 2 * Real.exp (2 * M * lamH) * ‖Q‖ * ‖ψ‖ ^ 2 * t ^ 2 := by ring
  set C_R : ℝ := (2 * M * lamH) ^ 2 / 2 * Real.exp (2 * M * lamH) * ‖Q‖ * ‖ψ‖ ^ 2
  set C_g : ℝ := 2 * M * ‖Q‖ * ‖ψ‖ ^ 2
  have hg_le : ∀ i : Fin L, |g i| ≤ C_g := by
    intro i
    calc
      |g i| ≤ ‖Complex.I * expectVal ψ (nestedCommutator (H.terms i) Q 1)‖ :=
        Complex.abs_re_le_norm _
      _ = ‖expectVal ψ (nestedCommutator (H.terms i) Q 1)‖ := by
        rw [norm_mul, Complex.norm_I, one_mul]
      _ ≤ ‖nestedCommutator (H.terms i) Q 1‖ * ‖ψ‖ ^ 2 := norm_expectVal_le ψ _
      _ ≤ ((2 * ‖H.terms i‖) ^ 1 * ‖Q‖) * ‖ψ‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (norm_nestedCommutator_le _ _ 1) (sq_nonneg _)
      _ ≤ ((2 * M) * ‖Q‖) * ‖ψ‖ ^ 2 := by
        rw [pow_one]
        gcongr
        exact H.norm_term_le_maxTermNorm i
      _ = C_g := by ring
  set C_tot : ℝ := 4 * (lamH * C_g) * C_R + 2 * C_R ^ 2
  refine Asymptotics.IsBigO.of_bound C_tot ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with t ht
  have ht1 : |t| ≤ 1 := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht; exact le_of_lt ht
  set a : (Fin N → Fin L) → ℝ := fun s ↦ (t * lamH / (N : ℝ)) * ∑ k : Fin N, g (s k)
  set b : (Fin N → Fin L) → ℝ := fun s ↦
    (expectVal ψ (heisenbergConj (H.seqOp N t (List.ofFn s)) Q)).re - (q0 + a s)
  have hvar_a : finiteVariance pN a =
      (t * lamH) ^ 2 / (N : ℝ) * finiteVariance H.probWeight g := by
    have hsc : ∀ c : ℝ, ∀ f : (Fin N → Fin L) → ℝ,
        finiteVariance pN (fun s ↦ c * f s) = c ^ 2 * finiteVariance pN f := by
      intro c f
      simp only [finiteVariance_eq, mul_pow]
      have h1 : ∑ s, pN s * (c ^ 2 * f s ^ 2) = c ^ 2 * ∑ s, pN s * f s ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      have h2 : ∑ s, pN s * (c * f s) = c * ∑ s, pN s * f s := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [h1, h2]
      ring
    rw [hsc, finiteVariance_iid_sum H.probWeight H.sum_probWeight N g]
    field_simp [hN_ne]
  have hvar_shift : qdriftVariance H N t Q ψ = finiteVariance pN (fun s ↦ a s + b s) := by
    have hfun : (fun s : Fin N → Fin L ↦
        (expectVal ψ (heisenbergConj (H.seqOp N t (List.ofFn s)) Q)).re) =
        fun s ↦ (a s + b s) + q0 := by
      funext s; simp only [b]; ring
    rw [qdriftVariance, hfun, finiteVariance_add_const hpN_sum]
  rw [hvar_shift, ← hvar_a]
  have ha_bd : ∀ s, |a s| ≤ lamH * C_g * |t| := by
    intro s
    calc
      |a s| = |t| * lamH / (N : ℝ) * |∑ k : Fin N, g (s k)| := by
        simp only [a, abs_mul, abs_div, abs_of_nonneg hlam0, Nat.abs_cast]
      _ ≤ |t| * lamH / (N : ℝ) * ((N : ℝ) * C_g) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc
          |∑ k : Fin N, g (s k)| ≤ ∑ k : Fin N, |g (s k)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _k : Fin N, C_g := Finset.sum_le_sum fun k _ ↦ hg_le (s k)
          _ = (N : ℝ) * C_g := by simp
      _ = lamH * C_g * |t| := by field_simp [hN_ne]
  have hb_bd : ∀ s, |b s| ≤ C_R * |t| ^ 2 := by
    intro s
    simpa [sq_abs] using hrem_bound t ht1 s
  have hdiff_eq : finiteVariance pN (fun s ↦ a s + b s) - finiteVariance pN a =
      (2 * ∑ s, pN s * (a s * b s) - 2 * (∑ s, pN s * a s) * (∑ s, pN s * b s)) +
        (∑ s, pN s * (b s) ^ 2 - (∑ s, pN s * b s) ^ 2) := by
    simp only [finiteVariance_eq]
    have h1 : ∑ s, pN s * (a s + b s) ^ 2 =
        (∑ s, pN s * a s ^ 2) + 2 * (∑ s, pN s * (a s * b s)) + (∑ s, pN s * b s ^ 2) := by
      have : ∀ s, pN s * (a s + b s) ^ 2 =
          pN s * a s ^ 2 + 2 * (pN s * (a s * b s)) + pN s * b s ^ 2 := fun s ↦ by ring
      simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h2 : ∑ s, pN s * (a s + b s) = (∑ s, pN s * a s) + (∑ s, pN s * b s) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
    rw [h1, h2]
    ring
  have hEa : |∑ s, pN s * a s| ≤ lamH * C_g * |t| := by
    calc
      |∑ s, pN s * a s| ≤ ∑ s, |pN s * a s| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ s, pN s * |a s| := by
        refine Finset.sum_congr rfl fun s _ ↦ by rw [abs_mul, abs_of_nonneg (hpN_nn s)]
      _ ≤ ∑ s, pN s * (lamH * C_g * |t|) :=
        Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (ha_bd s) (hpN_nn s)
      _ = lamH * C_g * |t| := by rw [← Finset.sum_mul, hpN_sum, one_mul]
  have hEb : |∑ s, pN s * b s| ≤ C_R * |t| ^ 2 := by
    calc
      |∑ s, pN s * b s| ≤ ∑ s, |pN s * b s| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ s, pN s * |b s| := by
        refine Finset.sum_congr rfl fun s _ ↦ by rw [abs_mul, abs_of_nonneg (hpN_nn s)]
      _ ≤ ∑ s, pN s * (C_R * |t| ^ 2) :=
        Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hb_bd s) (hpN_nn s)
      _ = C_R * |t| ^ 2 := by rw [← Finset.sum_mul, hpN_sum, one_mul]
  have hEab : |∑ s, pN s * (a s * b s)| ≤ (lamH * C_g * |t|) * (C_R * |t| ^ 2) := by
    calc
      |∑ s, pN s * (a s * b s)| ≤ ∑ s, |pN s * (a s * b s)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ s, pN s * (|a s| * |b s|) := by
        refine Finset.sum_congr rfl fun s _ ↦ by
          rw [abs_mul, abs_mul, abs_of_nonneg (hpN_nn s)]
      _ ≤ ∑ s, pN s * ((lamH * C_g * |t|) * (C_R * |t| ^ 2)) :=
        Finset.sum_le_sum fun s _ ↦
          mul_le_mul_of_nonneg_left (mul_le_mul (ha_bd s) (hb_bd s) (abs_nonneg _) (by positivity))
            (hpN_nn s)
      _ = (lamH * C_g * |t|) * (C_R * |t| ^ 2) := by rw [← Finset.sum_mul, hpN_sum, one_mul]
  have hEb2 : |∑ s, pN s * (b s) ^ 2| ≤ (C_R * |t| ^ 2) ^ 2 := by
    calc
      |∑ s, pN s * (b s) ^ 2| ≤ ∑ s, |pN s * (b s) ^ 2| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ s, pN s * |b s| ^ 2 := by
        refine Finset.sum_congr rfl fun s _ ↦ by
          rw [abs_mul, abs_of_nonneg (hpN_nn s), abs_pow]
      _ ≤ ∑ s, pN s * (C_R * |t| ^ 2) ^ 2 :=
        Finset.sum_le_sum fun s _ ↦
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hb_bd s) 2) (hpN_nn s)
      _ = (C_R * |t| ^ 2) ^ 2 := by rw [← Finset.sum_mul, hpN_sum, one_mul]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ |t| ^ 3), hdiff_eq]
  have ht4 : |t| ^ 4 ≤ |t| ^ 3 := by
    have h0 : 0 ≤ |t| ^ 3 := by positivity
    calc
      |t| ^ 4 = |t| ^ 3 * |t| := by ring
      _ ≤ |t| ^ 3 * 1 := mul_le_mul_of_nonneg_left ht1 h0
      _ = |t| ^ 3 := mul_one _
  calc
    |(2 * ∑ s, pN s * (a s * b s) - 2 * (∑ s, pN s * a s) * (∑ s, pN s * b s)) +
        (∑ s, pN s * (b s) ^ 2 - (∑ s, pN s * b s) ^ 2)|
        ≤ |2 * ∑ s, pN s * (a s * b s)| + |2 * (∑ s, pN s * a s) * (∑ s, pN s * b s)| +
          (|∑ s, pN s * (b s) ^ 2| + |(∑ s, pN s * b s) ^ 2|) := by
      refine le_trans (abs_add_le _ _) (add_le_add (abs_sub _ _) (abs_sub _ _))
    _ ≤ 2 * ((lamH * C_g * |t|) * (C_R * |t| ^ 2)) + 2 * ((lamH * C_g * |t|) * (C_R * |t| ^ 2)) +
          ((C_R * |t| ^ 2) ^ 2 + (C_R * |t| ^ 2) ^ 2) := by
      refine add_le_add (add_le_add ?_ ?_) (add_le_add hEb2 ?_)
      · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact mul_le_mul_of_nonneg_left hEab (by positivity)
      · rw [mul_assoc, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul hEa hEb (abs_nonneg _) (by positivity)) (by positivity)
      · rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) hEb 2
    _ = 4 * (lamH * C_g) * C_R * |t| ^ 3 + 2 * C_R ^ 2 * |t| ^ 4 := by ring
    _ ≤ 4 * (lamH * C_g) * C_R * |t| ^ 3 + 2 * C_R ^ 2 * |t| ^ 3 := by
      refine add_le_add (le_refl _) (mul_le_mul_of_nonneg_left ht4 (by positivity))
    _ = C_tot * |t| ^ 3 := by ring


/-! ### Appendix A.2 `1/N` vs `1/N^2` variance witness -/

/-- Concrete single-qubit witness for Appendix A.2 (`main.tex:133, 294, 472`):
for `H = (1/2) X + (1/2) (-X)` (`λ = 1`), `Q = Z`, and `|ψ⟩ = (|0⟩ + i |1⟩)/√2`,
the leading `t^2` coefficient `(λ^2 / N) * Var_p(Re(i ⟨[H_j, Q]⟩))` of `qdriftVariance`
equals `4 / N` (scaling as `Θ(1 / N)` rather than `O(1 / N^2)`). -/
theorem qdrift_variance_leading_coeff_scales_inv_N :
    ∃ (H : HamiltonianSum (EuclideanSpace ℂ Bool →L[ℂ] EuclideanSpace ℂ Bool) 2)
      (Q : EuclideanSpace ℂ Bool →L[ℂ] EuclideanSpace ℂ Bool)
      (ψ : EuclideanSpace ℂ Bool),
      ‖ψ‖ = 1 ∧ IsSelfAdjoint Q ∧ H.totalWeight = 1 ∧
      ∀ N : ℕ, 1 ≤ N →
        (H.totalWeight) ^ 2 / (N : ℝ) *
          finiteVariance H.probWeight
            (fun i ↦ (Complex.I * expectVal ψ (nestedCommutator (H.terms i) Q 1)).re) =
          4 / (N : ℝ) := by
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
  refine ⟨H, qubitPauliZ, ψ, ?_, qubitPauliZ_isSelfAdjoint, ?_, ?_⟩
  · rw [EuclideanSpace.norm_eq]
    have hsum : ∑ b : Bool, ‖ψ.ofLp b‖ ^ 2 = 1 := by
      simp only [Fintype.sum_bool, ψ, ↓reduceIte, Bool.false_eq_true, norm_div,
        Complex.norm_I, norm_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg 2), div_pow, one_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [hsum, Real.sqrt_one]
  · simp [H, HamiltonianSum.totalWeight_eq]
  · intro N _
    have hlam : H.totalWeight = 1 := by simp [H, HamiltonianSum.totalWeight_eq]
    have hprob : ∀ i : Fin 2, H.probWeight i = 1 / 2 := fun i ↦ by
      rw [HamiltonianSum.probWeight_eq, hlam]
      simp [H]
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
    have hg0 : (Complex.I * expectVal ψ (nestedCommutator (H.terms 0) qubitPauliZ 1)).re = 2 := by
      simp only [H, ↓reduceIte, hXZ_inner]
      have : Complex.I * (-2 * Complex.I) = 2 := by
        calc
          Complex.I * (-2 * Complex.I) = -2 * (Complex.I * Complex.I) := by ring
          _ = -2 * (-1) := by rw [Complex.I_mul_I]
          _ = 2 := by ring
      rw [this]
      norm_num
    have hg1 : (Complex.I * expectVal ψ (nestedCommutator (H.terms 1) qubitPauliZ 1)).re = -2 := by
      have hneg : nestedCommutator (-qubitPauliX) qubitPauliZ 1 =
          -nestedCommutator qubitPauliX qubitPauliZ 1 := by
        simp only [nestedCommutator_one, neg_mul, mul_neg]; abel
      simp only [H, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte, hneg, expectVal_neg,
        hXZ_inner]
      have : Complex.I * -(-2 * Complex.I) = -2 := by
        calc
          Complex.I * -(-2 * Complex.I) = 2 * (Complex.I * Complex.I) := by ring
          _ = 2 * (-1) := by rw [Complex.I_mul_I]
          _ = -2 := by ring
      rw [this]
      norm_num
    rw [hlam, one_pow, finiteVariance_eq, Fin.sum_univ_two, Fin.sum_univ_two, hprob 0, hprob 1,
      hg0, hg1]
    ring

end Papers.arxiv_2604_26263
