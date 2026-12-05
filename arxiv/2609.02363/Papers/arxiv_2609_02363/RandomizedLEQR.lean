module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yeongjun Jang, "On the Invariance of
   Risk-Sensitive LQR Gain Under Input Randomization", arXiv:2609.02363,
   https://arxiv.org/abs/2609.02363. Original paper copyright (c) 2026 Yeongjun Jang, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2609_02363.Defs
public import Papers.arxiv_2609_02363.Policies

/-!
# Invariance of the Risk-Sensitive LQR Optimal Gain Under Input Randomization (`arXiv:2609.02363`)

Formal verification of the main optimality and gain-invariance theorem for finite-horizon
input-randomized risk-sensitive LQR (LEQR), covering both the risk-averse ($\theta > 0$) and
risk-seeking ($\theta < 0$) regimes via a two-layer Tonelli and shifted-Gaussian exponential
quadratic hybrid-cost telescoping argument.

## Main declarations

* **Hybrid cost & single-step telescoping**: `leqrRandHybridCost`, `leqrRandHybridCost_def`,
  `leqrRandHybridCost_self`, `leqrRandHybridCost_terminal`,
  `lintegral_exp_leqrRandHybridCost_succ`.
* **Optimality & gain invariance**:
  `isAdmissibleRandLEQRPolicy_leqrRandOptimalFeedbackPolicy`,
  `leqrRandPolicyCost_leqrRandOptimalFeedbackPolicy`, `le_leqrRandPolicyCost_of_isAdmissible`,
  `leqrRandCostToGo_eq`, `leqrRandPolicyCost_eq_leqrRandCostToGo_iff_ae`,
  `leqrRandOptimalFeedbackPolicy_eq_gain`, `leqrRandPolicyCost_leqrRandOptimalFeedbackPolicy_eq`,
  `leqrRandOptimalCost_eq`.
* **Unconditional risk-seeking corollaries ($\theta < 0$)**: `leqrRandCostToGo_eq_of_neg`,
  `leqrRandOptimalCost_eq_of_neg`.

## Source correspondence

From `main.tex`:

* `\label{eq:LEQR2}`:
  `leqrRandCostToGo_eq`, `leqrRandOptimalCost_eq`.
* `\label{thm:invariance}` and `\label{eq:barPsi}`--`\label{eq:barPsi3}`:
  `leqrRandHybridCost`, `lintegral_exp_leqrRandHybridCost_succ`,
  `isAdmissibleRandLEQRPolicy_leqrRandOptimalFeedbackPolicy`,
  `leqrRandPolicyCost_leqrRandOptimalFeedbackPolicy`, `le_leqrRandPolicyCost_of_isAdmissible`,
  `leqrRandCostToGo_eq`, `leqrRandPolicyCost_eq_leqrRandCostToGo_iff_ae`,
  `leqrRandOptimalFeedbackPolicy_eq_gain`,
  `leqrRandPolicyCost_leqrRandOptimalFeedbackPolicy_eq`, `leqrRandOptimalCost_eq`,
  `leqrRandCostToGo_eq_of_neg`, `leqrRandOptimalCost_eq_of_neg`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2609_02363

section Helpers

private lemma measurable_quadForm {n : Type*} [Fintype n] [DecidableEq n]
    {Ω : Type*} [MeasurableSpace Ω] (M : Matrix n n ℝ) {f : Ω → EuclideanSpace ℝ n}
    (hf : Measurable f) : Measurable fun ω ↦ ⟪f ω, M.toEuclideanLin (f ω)⟫ :=
  ((continuous_id.inner
    (LinearMap.continuous_of_finiteDimensional M.toEuclideanLin)).measurable).comp hf

private lemma inv_sqrt_eq_exp_mul_log {d θ : ℝ} (hd : 0 < d) (hθ : θ ≠ 0) :
    (Real.sqrt d)⁻¹ = Real.exp (θ * (-(1 / (2 * θ)) * Real.log d)) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hd.le, Real.rpow_def_of_pos hd]
  congr 1
  field_simp

private lemma leqrRandNoise_update_congr {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m]
    (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ) {N : ℕ} (t : ℕ) (x : EuclideanSpace ℝ n)
    {pol : ℕ → ((Fin N → EuclideanSpace ℝ n) × (Fin N → EuclideanSpace ℝ m)) →
      EuclideanSpace ℝ m} (hpol : IsCausalRandLEQRPolicy N pol)
    {k : ℕ} (hkN : k < N)
    (ω : (Fin N → EuclideanSpace ℝ n) × (Fin N → EuclideanSpace ℝ m))
    (w_k : EuclideanSpace ℝ n) (e_k : EuclideanSpace ℝ m) :
    let s : Fin N := ⟨k, hkN⟩
    let ω' := (Function.update ω.1 s w_k, Function.update ω.2 s e_k)
    (∀ j ≤ k, leqrRandPolicyTraj A B t x pol ω' j = leqrRandPolicyTraj A B t x pol ω j) ∧
      (∀ j ≤ k, pol j ω' = pol j ω) ∧
      (∀ j < k, extendFinSeq ω'.2 j = extendFinSeq ω.2 j ∧
        extendFinSeq ω'.1 j = extendFinSeq ω.1 j) ∧
      extendFinSeq ω'.2 k = e_k ∧ extendFinSeq ω'.1 k = w_k := by
  intro s ω'
  have hlt : ∀ j : Fin N, j.1 < k → ω'.1 j = ω.1 j ∧ ω'.2 j = ω.2 j := by
    intro j hj
    have hne : j ≠ s := fun h ↦ (Nat.ne_of_lt hj) (congrArg Fin.val h)
    exact ⟨Function.update_of_ne hne w_k ω.1, Function.update_of_ne hne e_k ω.2⟩
  refine ⟨fun j hjk ↦ ?_, fun j hjk ↦ ?_, fun j hjk ↦ ?_, ?_, ?_⟩
  · exact (measurable_and_congr_leqrRandPolicyTraj A B t x hpol).2 j
      (le_trans hjk hkN.le) ω' ω fun i hi ↦ hlt i (lt_of_lt_of_le hi hjk)
  · exact hpol.2 j (lt_of_le_of_lt hjk hkN) ω' ω fun i hi ↦ hlt i (lt_of_lt_of_le hi hjk)
  · have hjN : j < N := lt_trans hjk hkN
    rw [extendFinSeq_of_lt ω'.2 hjN, extendFinSeq_of_lt ω.2 hjN,
      extendFinSeq_of_lt ω'.1 hjN, extendFinSeq_of_lt ω.1 hjN]
    exact ⟨(hlt ⟨j, hjN⟩ hjk).2, (hlt ⟨j, hjN⟩ hjk).1⟩
  · rw [extendFinSeq_of_lt ω'.2 hkN]
    exact Function.update_self s e_k ω.2
  · rw [extendFinSeq_of_lt ω'.1 hkN]
    exact Function.update_self s w_k ω.1

end Helpers

section HybridCost

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Hybrid finite-horizon cost $\bar{H}_k(\omega)$ combining realized stage costs on `[t, k)` with
the Riccati quadratic value-to-go $\langle x_k(\omega), P_k x_k(\omega)\rangle + \bar{\eta}_k$
at intermediate time `k`. -/
@[expose] def leqrRandHybridCost (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (W : ℕ → Matrix n n ℝ)
    (SigmaE : ℕ → Matrix m m ℝ) (N : ℕ) (θ : ℝ) (t : ℕ) (x : EuclideanSpace ℝ n)
    (pol : ℕ → ((Fin N → EuclideanSpace ℝ n) × (Fin N → EuclideanSpace ℝ m)) →
      EuclideanSpace ℝ m)
    (k : ℕ) (ω : (Fin N → EuclideanSpace ℝ n) × (Fin N → EuclideanSpace ℝ m)) : ℝ :=
  (∑ j ∈ Finset.Ico t k,
    (⟪leqrRandPolicyTraj A B t x pol ω j,
        (Q j).toEuclideanLin (leqrRandPolicyTraj A B t x pol ω j)⟫ +
      ⟪pol j ω + extendFinSeq ω.2 j,
        (R j).toEuclideanLin (pol j ω + extendFinSeq ω.2 j)⟫)) +
    ⟪leqrRandPolicyTraj A B t x pol ω k,
      (leqrRiccatiP A B Q R W N θ k).toEuclideanLin (leqrRandPolicyTraj A B t x pol ω k)⟫ +
    leqrRandEta A B Q R W SigmaE N θ k

/-- Definitional expansion of `leqrRandHybridCost`. -/
theorem leqrRandHybridCost_def (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (W : ℕ → Matrix n n ℝ)
    (SigmaE : ℕ → Matrix m m ℝ) (N : ℕ) (θ : ℝ) (t : ℕ) (x : EuclideanSpace ℝ n)
    (pol : ℕ → ((Fin N → EuclideanSpace ℝ n) × (Fin N → EuclideanSpace ℝ m)) →
      EuclideanSpace ℝ m)
    (k : ℕ) (ω : (Fin N → EuclideanSpace ℝ n) × (Fin N → EuclideanSpace ℝ m)) :
    leqrRandHybridCost A B Q R W SigmaE N θ t x pol k ω =
      (∑ j ∈ Finset.Ico t k,
        (⟪leqrRandPolicyTraj A B t x pol ω j,
            (Q j).toEuclideanLin (leqrRandPolicyTraj A B t x pol ω j)⟫ +
          ⟪pol j ω + extendFinSeq ω.2 j,
            (R j).toEuclideanLin (pol j ω + extendFinSeq ω.2 j)⟫)) +
        ⟪leqrRandPolicyTraj A B t x pol ω k,
          (leqrRiccatiP A B Q R W N θ k).toEuclideanLin (leqrRandPolicyTraj A B t x pol ω k)⟫ +
        leqrRandEta A B Q R W SigmaE N θ k := rfl

/-- At initial time `k = t`, `leqrRandHybridCost` equals the deterministic Riccati
quadratic value `⟪x, (leqrRiccatiP A B Q R W N θ t).toEuclideanLin x⟫ + leqrRandEta ... t`. -/
theorem leqrRandHybridCost_self (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (W : ℕ → Matrix n n ℝ)
    (SigmaE : ℕ → Matrix m m ℝ) (N : ℕ) (θ : ℝ) (t : ℕ) (x : EuclideanSpace ℝ n)
    (pol : ℕ → ((Fin N → EuclideanSpace ℝ n) × (Fin N → EuclideanSpace ℝ m)) →
      EuclideanSpace ℝ m)
    (ω : (Fin N → EuclideanSpace ℝ n) × (Fin N → EuclideanSpace ℝ m)) :
    leqrRandHybridCost A B Q R W SigmaE N θ t x pol t ω =
      ⟪x, (leqrRiccatiP A B Q R W N θ t).toEuclideanLin x⟫ +
        leqrRandEta A B Q R W SigmaE N θ t := by
  rw [leqrRandHybridCost_def, Finset.Ico_self, Finset.sum_empty, zero_add,
    leqrRandPolicyTraj_self]

/-- At terminal time `k = N`, `leqrRandHybridCost` coincides with the realized
finite-horizon quadratic cost `leqrQuadCost`. -/
theorem leqrRandHybridCost_terminal (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (W : ℕ → Matrix n n ℝ)
    (SigmaE : ℕ → Matrix m m ℝ) (N : ℕ) (θ : ℝ) (t : ℕ) (x : EuclideanSpace ℝ n)
    (pol : ℕ → ((Fin N → EuclideanSpace ℝ n) × (Fin N → EuclideanSpace ℝ m)) →
      EuclideanSpace ℝ m)
    (ω : (Fin N → EuclideanSpace ℝ n) × (Fin N → EuclideanSpace ℝ m)) :
    leqrRandHybridCost A B Q R W SigmaE N θ t x pol N ω =
      leqrQuadCost Q R t N (leqrRandPolicyTraj A B t x pol ω)
        (fun j ↦ pol j ω + extendFinSeq ω.2 j) := by
  rw [leqrRandHybridCost_def, leqrRiccatiP_terminal, leqrRandEta_terminal, add_zero,
    leqrQuadCost_def, add_comm]

private lemma measurable_leqrRandHybridCost (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (W : ℕ → Matrix n n ℝ)
    (SigmaE : ℕ → Matrix m m ℝ) (N : ℕ) (θ : ℝ) (t : ℕ) (x : EuclideanSpace ℝ n)
    {pol : ℕ → ((Fin N → EuclideanSpace ℝ n) × (Fin N → EuclideanSpace ℝ m)) →
      EuclideanSpace ℝ m} (hpol : IsCausalRandLEQRPolicy N pol)
    {k : ℕ} (hk : k ≤ N) :
    Measurable fun ω ↦ leqrRandHybridCost A B Q R W SigmaE N θ t x pol k ω := by
  have hx := (measurable_and_congr_leqrRandPolicyTraj A B t x hpol).1
  simp only [leqrRandHybridCost_def]
  refine ((Finset.measurable_sum (Finset.Ico t k) fun j hj ↦ ?_).add
    (measurable_quadForm (leqrRiccatiP A B Q R W N θ k) (hx k hk))).add measurable_const
  rw [Finset.mem_Ico] at hj
  have hjN : j < N := lt_of_lt_of_le hj.2 hk
  exact (measurable_quadForm (Q j) (hx j hjN.le)).add
    (measurable_quadForm (R j)
      ((hpol.1 j hjN).add ((measurable_extendFinSeq j).comp measurable_snd)))

/-- **Two-layer Tonelli and Gaussian-quadratic hybrid-cost telescoping lemma**: for any causal
nominal policy `pol` and step `t ≤ k < N`, disintegrating step `k` into inner process noise
$w_k \sim \mathcal{N}(0, W_k)$ and middle input noise $e_k \sim \mathcal{N}(0, \Sigma_k)$ reduces
the exponential moment of `leqrRandHybridCost ... (k + 1)` to that of
`leqrRandHybridCost ... k` plus the strictly positive-definite control residual quadratic form in
$\widetilde{G}_k$. -/
theorem lintegral_exp_leqrRandHybridCost_succ
    {A : ℕ → Matrix n n ℝ} {B : ℕ → Matrix n m ℝ} {Q : ℕ → Matrix n n ℝ}
    {R : ℕ → Matrix m m ℝ} {W : ℕ → Matrix n n ℝ} {SigmaE : ℕ → Matrix m m ℝ}
    {N : ℕ} {θ : ℝ} (hθ : θ ≠ 0)
    (hQ : ∀ j ≤ N, (Q j).PosSemidef) (hR : ∀ j < N, (R j).PosDef)
    (hW : ∀ j < N, (W j).PosDef) (hSigma : ∀ j < N, (SigmaE j).PosDef)
    (hS : IsLEQRFeasible A B Q R W N θ) (hXi : IsRandLEQRFeasible A B Q R W SigmaE N θ)
    {t : ℕ} (x : EuclideanSpace ℝ n)
    {pol : ℕ → ((Fin N → EuclideanSpace ℝ n) × (Fin N → EuclideanSpace ℝ m)) →
      EuclideanSpace ℝ m} (hpol : IsCausalRandLEQRPolicy N pol)
    {k : ℕ} (htk : t ≤ k) (hkN : k < N) :
    ∫⁻ ω, ENNReal.ofReal
        (Real.exp (θ * leqrRandHybridCost A B Q R W SigmaE N θ t x pol (k + 1) ω))
        ∂(leqrRandNoiseMeasure N W SigmaE) =
      ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * (leqrRandHybridCost A B Q R W SigmaE N θ t x pol k ω +
          ⟪pol k ω - (leqrGain A B Q R W N θ k).toEuclideanLin
              (leqrRandPolicyTraj A B t x pol ω k),
            (leqrRandGtilde A B Q R W SigmaE N θ k).toEuclideanLin
              (pol k ω - (leqrGain A B Q R W N θ k).toEuclideanLin
                (leqrRandPolicyTraj A B t x pol ω k))⟫)))
        ∂(leqrRandNoiseMeasure N W SigmaE) := by
  have hWD := isLEQRWellDefined_and_posSemidef_of_isLEQRFeasible hQ hR hW hS
  have hPnext : (leqrRiccatiP A B Q R W N θ (k + 1)).PosSemidef := hWD.2.1 (k + 1) hkN
  have hPtil : (leqrRiccatiPtilde A B Q R W N θ k).PosSemidef := hWD.2.2.1 k hkN
  have hH : (leqrRiccatiHtilde A B Q R W N θ k).PosDef := hWD.2.2.2 k hkN
  have hdSW : 0 < (leqrRiccatiS A B Q R W N θ k * W k).det := (hWD.1 k hkN).2.2
  have hdXi : 0 < (leqrRandXi A B Q R W SigmaE N θ k * SigmaE k).det :=
    det_leqrPrecisionPencil_mul_pos (hSigma k hkN) (hXi k hkN)
  have hF : Measurable fun ω ↦ ENNReal.ofReal
      (Real.exp (θ * leqrRandHybridCost A B Q R W SigmaE N θ t x pol (k + 1) ω)) :=
    ENNReal.continuous_ofReal.measurable.comp
      (Real.continuous_exp.measurable.comp
        (measurable_const.mul (measurable_leqrRandHybridCost A B Q R W SigmaE N θ t x hpol hkN)))
  let s : Fin N := ⟨k, hkN⟩
  rw [lintegral_leqrRandNoiseMeasure_update N W SigmaE s hF]
  refine lintegral_congr fun ω ↦ ?_
  let prefixSum := ∑ j ∈ Finset.Ico t k,
    (⟪leqrRandPolicyTraj A B t x pol ω j,
        (Q j).toEuclideanLin (leqrRandPolicyTraj A B t x pol ω j)⟫ +
      ⟪pol j ω + extendFinSeq ω.2 j,
        (R j).toEuclideanLin (pol j ω + extendFinSeq ω.2 j)⟫)
  let xk := leqrRandPolicyTraj A B t x pol ω k
  let rk := pol k ω - (leqrGain A B Q R W N θ k).toEuclideanLin xk
  have h_inner : ∀ e_k : EuclideanSpace ℝ m,
      ∫⁻ w_k, ENNReal.ofReal (Real.exp (θ * leqrRandHybridCost A B Q R W SigmaE N θ t x pol
          (k + 1) (Function.update ω.1 s w_k, Function.update ω.2 s e_k)))
          ∂(multivariateGaussian 0 (W s)) =
        ENNReal.ofReal (Real.exp (θ * (prefixSum +
            ⟪xk, (leqrRiccatiP A B Q R W N θ k).toEuclideanLin xk⟫ +
            leqrRandEta A B Q R W SigmaE N θ (k + 1))) /
            Real.sqrt ((leqrRiccatiS A B Q R W N θ k * W k).det)) *
          ENNReal.ofReal (Real.exp (θ * ⟪rk + e_k,
            (leqrRiccatiHtilde A B Q R W N θ k).toEuclideanLin (rk + e_k)⟫)) := by
    intro e_k
    let z := (A k).toEuclideanLin xk + (B k).toEuclideanLin (pol k ω + e_k)
    have h_step : ∀ w_k : EuclideanSpace ℝ n,
        ENNReal.ofReal (Real.exp (θ * leqrRandHybridCost A B Q R W SigmaE N θ t x pol (k + 1)
            (Function.update ω.1 s w_k, Function.update ω.2 s e_k))) =
          ENNReal.ofReal (Real.exp (θ * (prefixSum +
              (⟪xk, (Q k).toEuclideanLin xk⟫ +
                ⟪pol k ω + e_k, (R k).toEuclideanLin (pol k ω + e_k)⟫) +
              leqrRandEta A B Q R W SigmaE N θ (k + 1)))) *
            ENNReal.ofReal (Real.exp (θ * ⟪z + w_k,
              (leqrRiccatiP A B Q R W N θ (k + 1)).toEuclideanLin (z + w_k)⟫)) := by
      intro w_k
      obtain ⟨hx_c, hpol_c, hext_c, hek_c, hwk_c⟩ :=
        leqrRandNoise_update_congr A B t x hpol hkN ω w_k e_k
      have hsum_c :
          ∑ j ∈ Finset.Ico t k,
            (⟪leqrRandPolicyTraj A B t x pol
                (Function.update ω.1 s w_k, Function.update ω.2 s e_k) j,
                (Q j).toEuclideanLin (leqrRandPolicyTraj A B t x pol
                  (Function.update ω.1 s w_k, Function.update ω.2 s e_k) j)⟫ +
              ⟪pol j (Function.update ω.1 s w_k, Function.update ω.2 s e_k) +
                  extendFinSeq (Function.update ω.2 s e_k) j,
                (R j).toEuclideanLin (pol j
                    (Function.update ω.1 s w_k, Function.update ω.2 s e_k) +
                  extendFinSeq (Function.update ω.2 s e_k) j)⟫) =
            prefixSum := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_Ico] at hj
        rw [hx_c j hj.2.le, hpol_c j hj.2.le, (hext_c j hj.2).1]
      have hxnext :
          leqrRandPolicyTraj A B t x pol
              (Function.update ω.1 s w_k, Function.update ω.2 s e_k) (k + 1) =
            z + w_k := by
        rw [leqrRandPolicyTraj_succ_of_ge A B htk, leqrStep_def, hx_c k le_rfl, hpol_c k le_rfl,
          hek_c, hwk_c]
      rw [leqrRandHybridCost_def, Finset.sum_Ico_succ_top htk, hsum_c, hx_c k le_rfl,
        hpol_c k le_rfl, hek_c, hxnext, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2
      ring
    simp_rw [h_step]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hS_pos : (leqrPrecisionPencil (W k) (leqrRiccatiP A B Q R W N θ (k + 1)) θ).PosDef := by
      rw [← leqrRiccatiS_eq_leqrPrecisionPencil]
      exact hS k hkN
    have hg : ∫⁻ w_k, ENNReal.ofReal (Real.exp (θ * ⟪z + w_k,
        (leqrRiccatiP A B Q R W N θ (k + 1)).toEuclideanLin (z + w_k)⟫))
        ∂(multivariateGaussian 0 (W s)) =
      ENNReal.ofReal (Real.exp (θ * ⟪z, (leqrRiccatiPtilde A B Q R W N θ k).toEuclideanLin z⟫) /
        Real.sqrt ((leqrRiccatiS A B Q R W N θ k * W k).det)) := by
      simpa only [← leqrRiccatiPtilde_eq_leqrTiltedMatrix, ← leqrRiccatiS_eq_leqrPrecisionPencil]
        using gaussInt_lintegral hPnext (hW k hkN) hS_pos z
    rw [hg, ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_div_assoc', ← Real.exp_add]
    have hsq := leqr_step_completion_of_squares A B Q R W hkN (hR k hkN) hPtil xk (pol k ω + e_k)
    have hru : pol k ω + e_k - (leqrGain A B Q R W N θ k).toEuclideanLin xk = rk + e_k := by
      dsimp only [rk]
      exact add_sub_right_comm _ _ _
    have hexp_eq :
        θ * (prefixSum + (⟪xk, (Q k).toEuclideanLin xk⟫ +
            ⟪pol k ω + e_k, (R k).toEuclideanLin (pol k ω + e_k)⟫) +
            leqrRandEta A B Q R W SigmaE N θ (k + 1)) +
          θ * ⟪z, (leqrRiccatiPtilde A B Q R W N θ k).toEuclideanLin z⟫ =
          θ * (prefixSum + ⟪xk, (leqrRiccatiP A B Q R W N θ k).toEuclideanLin xk⟫ +
            leqrRandEta A B Q R W SigmaE N θ (k + 1)) +
          θ * ⟪rk + e_k, (leqrRiccatiHtilde A B Q R W N θ k).toEuclideanLin (rk + e_k)⟫ := by
      dsimp only [z]
      rw [← mul_add]
      have hsum : prefixSum + (⟪xk, (Q k).toEuclideanLin xk⟫ +
            ⟪pol k ω + e_k, (R k).toEuclideanLin (pol k ω + e_k)⟫) +
            leqrRandEta A B Q R W SigmaE N θ (k + 1) +
            ⟪(A k).toEuclideanLin xk + (B k).toEuclideanLin (pol k ω + e_k),
              (leqrRiccatiPtilde A B Q R W N θ k).toEuclideanLin
                ((A k).toEuclideanLin xk + (B k).toEuclideanLin (pol k ω + e_k))⟫ =
          prefixSum + ⟪xk, (leqrRiccatiP A B Q R W N θ k).toEuclideanLin xk⟫ +
            leqrRandEta A B Q R W SigmaE N θ (k + 1) +
            ⟪rk + e_k, (leqrRiccatiHtilde A B Q R W N θ k).toEuclideanLin (rk + e_k)⟫ := by
        linear_combination hsq + congrArg (fun v ↦
          ⟪v, (leqrRiccatiHtilde A B Q R W N θ k).toEuclideanLin v⟫) hru
      rw [hsum, mul_add]
    rw [hexp_eq, Real.exp_add, mul_div_right_comm,
      ENNReal.ofReal_mul (div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _))]
  simp_rw [h_inner]
  change ∫⁻ e_k, _ * _ ∂(multivariateGaussian 0 (SigmaE k)) = _
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hXi_pos : (leqrPrecisionPencil (SigmaE k)
      (leqrRiccatiHtilde A B Q R W N θ k) θ).PosDef := by
    rw [← leqrRandXi_eq_leqrPrecisionPencil]
    exact hXi k hkN
  have hg2 := gaussInt_lintegral hH.posSemidef (hSigma k hkN) hXi_pos rk
  rw [hg2, ← leqrRandGtilde_eq_leqrTiltedMatrix, ← leqrRandXi_eq_leqrPrecisionPencil,
    ← ENNReal.ofReal_mul (div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _))]
  congr 1
  rw [div_mul_div_comm, ← Real.exp_add, ← Real.sqrt_mul hdSW.le, div_eq_mul_inv,
    inv_sqrt_eq_exp_mul_log (mul_pos hdSW hdXi) hθ, ← Real.exp_add, leqrRandHybridCost_def,
    leqrRandEta_of_lt A B Q R W SigmaE hkN θ]
  congr 1
  dsimp only [prefixSum, xk, rk]
  ring

end HybridCost

section MainTheorem

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

private lemma lintegral_exp_leqrRandHybridCost_le_of_le
    {A : ℕ → Matrix n n ℝ} {B : ℕ → Matrix n m ℝ} {Q : ℕ → Matrix n n ℝ}
    {R : ℕ → Matrix m m ℝ} {W : ℕ → Matrix n n ℝ} {SigmaE : ℕ → Matrix m m ℝ}
    {N : ℕ} {θ : ℝ} (hθ : θ ≠ 0)
    (hQ : ∀ j ≤ N, (Q j).PosSemidef) (hR : ∀ j < N, (R j).PosDef)
    (hW : ∀ j < N, (W j).PosDef) (hSigma : ∀ j < N, (SigmaE j).PosDef)
    (hS : IsLEQRFeasible A B Q R W N θ) (hXi : IsRandLEQRFeasible A B Q R W SigmaE N θ)
    {t : ℕ} (x : EuclideanSpace ℝ n)
    {pol : ℕ → ((Fin N → EuclideanSpace ℝ n) × (Fin N → EuclideanSpace ℝ m)) →
      EuclideanSpace ℝ m} (hpol : IsCausalRandLEQRPolicy N pol)
    {a b : ℕ} (hta : t ≤ a) (hab : a ≤ b) (hbN : b ≤ N) :
    (0 < θ →
      ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * leqrRandHybridCost A B Q R W SigmaE N θ t x pol a ω))
          ∂(leqrRandNoiseMeasure N W SigmaE) ≤
        ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * leqrRandHybridCost A B Q R W SigmaE N θ t x pol b ω))
          ∂(leqrRandNoiseMeasure N W SigmaE)) ∧
    (θ < 0 →
      ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * leqrRandHybridCost A B Q R W SigmaE N θ t x pol b ω))
          ∂(leqrRandNoiseMeasure N W SigmaE) ≤
        ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * leqrRandHybridCost A B Q R W SigmaE N θ t x pol a ω))
          ∂(leqrRandNoiseMeasure N W SigmaE)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  have hsteps : ∀ d, a + d ≤ N →
      (0 < θ →
        ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * leqrRandHybridCost A B Q R W SigmaE N θ t x pol a ω))
            ∂(leqrRandNoiseMeasure N W SigmaE) ≤
          ∫⁻ ω, ENNReal.ofReal
              (Real.exp (θ * leqrRandHybridCost A B Q R W SigmaE N θ t x pol (a + d) ω))
              ∂(leqrRandNoiseMeasure N W SigmaE)) ∧
      (θ < 0 →
        ∫⁻ ω, ENNReal.ofReal
              (Real.exp (θ * leqrRandHybridCost A B Q R W SigmaE N θ t x pol (a + d) ω))
              ∂(leqrRandNoiseMeasure N W SigmaE) ≤
          ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * leqrRandHybridCost A B Q R W SigmaE N θ t x pol a ω))
              ∂(leqrRandNoiseMeasure N W SigmaE)) := by
    intro d
    induction d with
    | zero => intro _; exact ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
    | succ d ih =>
      intro hdN'
      have ih' := ih (by omega)
      have htd : t ≤ a + d := by omega
      have hdN : a + d < N := by omega
      have hG := posDef_leqrRandGtilde_of_feasible hQ hR hW hSigma hS hXi hdN
      have htele := lintegral_exp_leqrRandHybridCost_succ hθ hQ hR hW hSigma hS hXi x hpol htd hdN
      have hq_nonneg : ∀ ω, 0 ≤ ⟪pol (a + d) ω - (leqrGain A B Q R W N θ (a + d)).toEuclideanLin
            (leqrRandPolicyTraj A B t x pol ω (a + d)),
          (leqrRandGtilde A B Q R W SigmaE N θ (a + d)).toEuclideanLin
            (pol (a + d) ω - (leqrGain A B Q R W N θ (a + d)).toEuclideanLin
              (leqrRandPolicyTraj A B t x pol ω (a + d)))⟫ :=
        fun ω ↦ inner_toEuclideanLin_nonneg hG.posSemidef _
      refine ⟨fun hpos ↦ ?_, fun hneg ↦ ?_⟩
      · refine (ih'.1 hpos).trans ?_
        rw [← add_assoc, htele]
        refine lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
        nlinarith [hq_nonneg ω]
      · refine le_trans ?_ (ih'.2 hneg)
        rw [← add_assoc, htele]
        refine lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
        nlinarith [hq_nonneg ω]
  exact hsteps d hbN

private lemma lintegral_exp_leqrRandHybridCost_eq_of_ae
    {A : ℕ → Matrix n n ℝ} {B : ℕ → Matrix n m ℝ} {Q : ℕ → Matrix n n ℝ}
    {R : ℕ → Matrix m m ℝ} {W : ℕ → Matrix n n ℝ} {SigmaE : ℕ → Matrix m m ℝ}
    {N : ℕ} {θ : ℝ} (hθ : θ ≠ 0)
    (hQ : ∀ j ≤ N, (Q j).PosSemidef) (hR : ∀ j < N, (R j).PosDef)
    (hW : ∀ j < N, (W j).PosDef) (hSigma : ∀ j < N, (SigmaE j).PosDef)
    (hS : IsLEQRFeasible A B Q R W N θ) (hXi : IsRandLEQRFeasible A B Q R W SigmaE N θ)
    {t : ℕ} (ht : t ≤ N) (x : EuclideanSpace ℝ n)
    {pol : ℕ → ((Fin N → EuclideanSpace ℝ n) × (Fin N → EuclideanSpace ℝ m)) →
      EuclideanSpace ℝ m} (hpol : IsCausalRandLEQRPolicy N pol)
    (h_ae : ∀ k, t ≤ k → k < N → ∀ᵐ ω ∂(leqrRandNoiseMeasure N W SigmaE),
      pol k ω = (leqrGain A B Q R W N θ k).toEuclideanLin (leqrRandPolicyTraj A B t x pol ω k)) :
    leqrRandExpMomentENNReal A B Q R W SigmaE N θ t x pol =
      ENNReal.ofReal (Real.exp (θ *
        (⟪x, (leqrRiccatiP A B Q R W N θ t).toEuclideanLin x⟫ +
          leqrRandEta A B Q R W SigmaE N θ t))) := by
  have hsteps : ∀ d, t + d ≤ N →
      ∫⁻ ω, ENNReal.ofReal
          (Real.exp (θ * leqrRandHybridCost A B Q R W SigmaE N θ t x pol (t + d) ω))
          ∂(leqrRandNoiseMeasure N W SigmaE) =
        ∫⁻ ω, ENNReal.ofReal
          (Real.exp (θ * leqrRandHybridCost A B Q R W SigmaE N θ t x pol t ω))
          ∂(leqrRandNoiseMeasure N W SigmaE) := by
    intro d; induction d with
    | zero => intro _; rw [Nat.add_zero]
    | succ d ih =>
      intro hdN
      have htd : t ≤ t + d := Nat.le_add_right t d
      have hdlt : t + d < N := by omega
      rw [← add_assoc,
        lintegral_exp_leqrRandHybridCost_succ hθ hQ hR hW hSigma hS hXi x hpol htd hdlt]
      have hcongr : (fun ω ↦ ENNReal.ofReal (Real.exp (θ *
            (leqrRandHybridCost A B Q R W SigmaE N θ t x pol (t + d) ω +
              ⟪pol (t + d) ω - (leqrGain A B Q R W N θ (t + d)).toEuclideanLin
                  (leqrRandPolicyTraj A B t x pol ω (t + d)),
                (leqrRandGtilde A B Q R W SigmaE N θ (t + d)).toEuclideanLin
                  (pol (t + d) ω - (leqrGain A B Q R W N θ (t + d)).toEuclideanLin
                    (leqrRandPolicyTraj A B t x pol ω (t + d)))⟫))))
          =ᵐ[leqrRandNoiseMeasure N W SigmaE]
          fun ω ↦ ENNReal.ofReal (Real.exp (θ *
            leqrRandHybridCost A B Q R W SigmaE N θ t x pol (t + d) ω)) := by
        filter_upwards [h_ae (t + d) htd hdlt] with ω hω
        simp only [hω, sub_self, map_zero, inner_zero_right, add_zero]
      rw [lintegral_congr_ae hcongr, ih hdlt.le]
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le ht
  have hN := hsteps d hd.symm.le
  rw [← hd] at hN
  simp_rw [leqrRandHybridCost_terminal] at hN
  rw [← leqrRandExpMomentENNReal_def] at hN
  rw [hN]
  simp_rw [leqrRandHybridCost_self]
  rw [lintegral_const, measure_univ, mul_one]

private lemma integral_exp_leqrRandPolicyCost_pos {A : ℕ → Matrix n n ℝ} {B : ℕ → Matrix n m ℝ}
    {Q : ℕ → Matrix n n ℝ} {R : ℕ → Matrix m m ℝ} {W : ℕ → Matrix n n ℝ}
    {SigmaE : ℕ → Matrix m m ℝ} {N : ℕ} {θ : ℝ} {t : ℕ} {x : EuclideanSpace ℝ n}
    {pol : ℕ → ((Fin N → EuclideanSpace ℝ n) × (Fin N → EuclideanSpace ℝ m)) →
      EuclideanSpace ℝ m}
    (hadm : IsAdmissibleRandLEQRPolicy A B Q R W SigmaE N θ t x pol) :
    0 < ∫ ω, Real.exp (θ * leqrQuadCost Q R t N (leqrRandPolicyTraj A B t x pol ω)
      (fun k ↦ pol k ω + extendFinSeq ω.2 k)) ∂(leqrRandNoiseMeasure N W SigmaE) := by
  rw [integral_pos_iff_support_of_nonneg (fun _ ↦ (Real.exp_pos _).le) hadm.2]
  have hsupp : Function.support (fun ω ↦ Real.exp (θ * leqrQuadCost Q R t N
      (leqrRandPolicyTraj A B t x pol ω) (fun k ↦ pol k ω + extendFinSeq ω.2 k))) = Set.univ :=
    Set.eq_univ_of_forall fun _ ↦ Real.exp_ne_zero _
  rw [hsupp, measure_univ]
  exact one_pos

private lemma leqrRandPolicyCost_eq_of_expMomentENNReal_eq
    {A : ℕ → Matrix n n ℝ} {B : ℕ → Matrix n m ℝ} {Q : ℕ → Matrix n n ℝ}
    {R : ℕ → Matrix m m ℝ} {W : ℕ → Matrix n n ℝ} {SigmaE : ℕ → Matrix m m ℝ}
    {N : ℕ} {θ : ℝ} (hθ : θ ≠ 0) {t : ℕ} {x : EuclideanSpace ℝ n}
    {pol : ℕ → ((Fin N → EuclideanSpace ℝ n) × (Fin N → EuclideanSpace ℝ m)) →
      EuclideanSpace ℝ m}
    (hadm : IsAdmissibleRandLEQRPolicy A B Q R W SigmaE N θ t x pol) {c : ℝ}
    (hmom : leqrRandExpMomentENNReal A B Q R W SigmaE N θ t x pol =
      ENNReal.ofReal (Real.exp (θ * c))) :
    leqrRandPolicyCost A B Q R W SigmaE N θ t x pol = c := by
  have hint_eq : ENNReal.ofReal (∫ ω, Real.exp (θ * leqrQuadCost Q R t N
        (leqrRandPolicyTraj A B t x pol ω) (fun k ↦ pol k ω + extendFinSeq ω.2 k))
        ∂(leqrRandNoiseMeasure N W SigmaE)) =
      ENNReal.ofReal (Real.exp (θ * c)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hadm.2 (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
      ← leqrRandExpMomentENNReal_def, hmom]
  have hval : ∫ ω, Real.exp (θ * leqrQuadCost Q R t N (leqrRandPolicyTraj A B t x pol ω)
        (fun k ↦ pol k ω + extendFinSeq ω.2 k)) ∂(leqrRandNoiseMeasure N W SigmaE) =
      Real.exp (θ * c) := by
    have hto := congrArg ENNReal.toReal hint_eq
    rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ (Real.exp_pos _).le),
      ENNReal.toReal_ofReal (Real.exp_pos _).le] at hto
  rw [leqrRandPolicyCost_def, hval, Real.log_exp]
  field_simp

/-- Under standing positivity and joint feasibility (`IsLEQRFeasible` and `IsRandLEQRFeasible`),
the standard LEQR linear feedback policy `leqrRandOptimalFeedbackPolicy A B Q R W N θ t x` is
admissible for the input-randomized LEQR problem at any `t ≤ N`. -/
theorem isAdmissibleRandLEQRPolicy_leqrRandOptimalFeedbackPolicy
    {A : ℕ → Matrix n n ℝ} {B : ℕ → Matrix n m ℝ} {Q : ℕ → Matrix n n ℝ}
    {R : ℕ → Matrix m m ℝ} {W : ℕ → Matrix n n ℝ} {SigmaE : ℕ → Matrix m m ℝ}
    {N : ℕ} {θ : ℝ} (hθ : θ ≠ 0)
    (hQ : ∀ k ≤ N, (Q k).PosSemidef) (hR : ∀ k < N, (R k).PosDef)
    (hW : ∀ k < N, (W k).PosDef) (hSigma : ∀ k < N, (SigmaE k).PosDef)
    (hS : IsLEQRFeasible A B Q R W N θ) (hXi : IsRandLEQRFeasible A B Q R W SigmaE N θ)
    {t : ℕ} (ht : t ≤ N) (x : EuclideanSpace ℝ n) :
    IsAdmissibleRandLEQRPolicy A B Q R W SigmaE N θ t x
      (leqrRandOptimalFeedbackPolicy A B Q R W N θ t x) := by
  have hpol := isCausalRandLEQRPolicy_leqrRandOptimalFeedbackPolicy A B Q R W N θ t x
  rw [isAdmissibleRandLEQRPolicy_iff_leqrRandExpMomentENNReal_lt_top hpol,
    lintegral_exp_leqrRandHybridCost_eq_of_ae hθ hQ hR hW hSigma hS hXi ht x hpol
      fun k _ _ ↦ ae_of_all _ fun ω ↦ by
        rw [leqrRandOptimalFeedbackPolicy_def, leqrRandLinearFeedbackPolicy_eq_gain_mul_traj]]
  exact ENNReal.ofReal_lt_top

/-- Under standing positivity and joint feasibility, the input-randomized risk-sensitive cost of
`leqrRandOptimalFeedbackPolicy A B Q R W N θ t x` equals
$\langle x, P_t x\rangle + \bar{\eta}_t$ for every `t ≤ N`. -/
theorem leqrRandPolicyCost_leqrRandOptimalFeedbackPolicy
    {A : ℕ → Matrix n n ℝ} {B : ℕ → Matrix n m ℝ} {Q : ℕ → Matrix n n ℝ}
    {R : ℕ → Matrix m m ℝ} {W : ℕ → Matrix n n ℝ} {SigmaE : ℕ → Matrix m m ℝ}
    {N : ℕ} {θ : ℝ} (hθ : θ ≠ 0)
    (hQ : ∀ k ≤ N, (Q k).PosSemidef) (hR : ∀ k < N, (R k).PosDef)
    (hW : ∀ k < N, (W k).PosDef) (hSigma : ∀ k < N, (SigmaE k).PosDef)
    (hS : IsLEQRFeasible A B Q R W N θ) (hXi : IsRandLEQRFeasible A B Q R W SigmaE N θ)
    {t : ℕ} (ht : t ≤ N) (x : EuclideanSpace ℝ n) :
    leqrRandPolicyCost A B Q R W SigmaE N θ t x
        (leqrRandOptimalFeedbackPolicy A B Q R W N θ t x) =
      ⟪x, (leqrRiccatiP A B Q R W N θ t).toEuclideanLin x⟫ +
        leqrRandEta A B Q R W SigmaE N θ t := by
  have hadm :=
    isAdmissibleRandLEQRPolicy_leqrRandOptimalFeedbackPolicy hθ hQ hR hW hSigma hS hXi ht x
  refine leqrRandPolicyCost_eq_of_expMomentENNReal_eq hθ hadm ?_
  exact lintegral_exp_leqrRandHybridCost_eq_of_ae hθ hQ hR hW hSigma hS hXi ht x hadm.1
    fun k _ _ ↦ ae_of_all _ fun ω ↦ by
      rw [leqrRandOptimalFeedbackPolicy_def, leqrRandLinearFeedbackPolicy_eq_gain_mul_traj]

/-- **Cost lower bound for admissible causal nominal policies**: for both $\theta > 0$ and
$\theta < 0$, every admissible causal nominal policy `pol` has input-randomized LEQR cost at least
$\langle x, P_t x\rangle + \bar{\eta}_t$ at `t ≤ N`. -/
theorem le_leqrRandPolicyCost_of_isAdmissible
    {A : ℕ → Matrix n n ℝ} {B : ℕ → Matrix n m ℝ} {Q : ℕ → Matrix n n ℝ}
    {R : ℕ → Matrix m m ℝ} {W : ℕ → Matrix n n ℝ} {SigmaE : ℕ → Matrix m m ℝ}
    {N : ℕ} {θ : ℝ} (hθ : θ ≠ 0)
    (hQ : ∀ k ≤ N, (Q k).PosSemidef) (hR : ∀ k < N, (R k).PosDef)
    (hW : ∀ k < N, (W k).PosDef) (hSigma : ∀ k < N, (SigmaE k).PosDef)
    (hS : IsLEQRFeasible A B Q R W N θ) (hXi : IsRandLEQRFeasible A B Q R W SigmaE N θ)
    {t : ℕ} (ht : t ≤ N) {x : EuclideanSpace ℝ n}
    {pol : ℕ → ((Fin N → EuclideanSpace ℝ n) × (Fin N → EuclideanSpace ℝ m)) →
      EuclideanSpace ℝ m}
    (hadm : IsAdmissibleRandLEQRPolicy A B Q R W SigmaE N θ t x pol) :
    ⟪x, (leqrRiccatiP A B Q R W N θ t).toEuclideanLin x⟫ +
        leqrRandEta A B Q R W SigmaE N θ t ≤
      leqrRandPolicyCost A B Q R W SigmaE N θ t x pol := by
  let V := ⟪x, (leqrRiccatiP A B Q R W N θ t).toEuclideanLin x⟫ +
    leqrRandEta A B Q R W SigmaE N θ t
  let M := ∫ ω, Real.exp (θ * leqrQuadCost Q R t N (leqrRandPolicyTraj A B t x pol ω)
    (fun k ↦ pol k ω + extendFinSeq ω.2 k)) ∂(leqrRandNoiseMeasure N W SigmaE)
  have hM_pos : 0 < M := integral_exp_leqrRandPolicyCost_pos hadm
  have hM_enn : ENNReal.ofReal M =
      ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * leqrRandHybridCost A B Q R W SigmaE N θ t x pol N ω))
        ∂(leqrRandNoiseMeasure N W SigmaE) := by
    simp_rw [leqrRandHybridCost_terminal]
    exact ofReal_integral_eq_lintegral_ofReal hadm.2 (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
  have hV_enn : ENNReal.ofReal (Real.exp (θ * V)) =
      ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * leqrRandHybridCost A B Q R W SigmaE N θ t x pol t ω))
        ∂(leqrRandNoiseMeasure N W SigmaE) := by
    simp_rw [leqrRandHybridCost_self]
    rw [lintegral_const, measure_univ, mul_one]
  have hmono := lintegral_exp_leqrRandHybridCost_le_of_le hθ hQ hR hW hSigma hS hXi x hadm.1
    le_rfl ht le_rfl
  rw [leqrRandPolicyCost_def]
  change V ≤ (1 / θ) * Real.log M
  rcases lt_or_gt_of_ne hθ with hneg | hpos
  · have hle_enn : ENNReal.ofReal M ≤ ENNReal.ofReal (Real.exp (θ * V)) := by
      rw [hM_enn, hV_enn]; exact hmono.2 hneg
    have hle : M ≤ Real.exp (θ * V) :=
      (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).mp hle_enn
    have hlog : Real.log M ≤ θ * V := by
      simpa only [Real.log_exp] using Real.log_le_log hM_pos hle
    have hdiv : (1 / θ) * (θ * V) ≤ (1 / θ) * Real.log M :=
      mul_le_mul_of_nonpos_left hlog (div_nonpos_of_nonneg_of_nonpos zero_le_one hneg.le)
    rwa [show (1 / θ) * (θ * V) = V by field_simp] at hdiv
  · have hle_enn : ENNReal.ofReal (Real.exp (θ * V)) ≤ ENNReal.ofReal M := by
      rw [hM_enn, hV_enn]; exact hmono.1 hpos
    have hle : Real.exp (θ * V) ≤ M :=
      (ENNReal.ofReal_le_ofReal_iff hM_pos.le).mp hle_enn
    have hlog : θ * V ≤ Real.log M := by
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hle
    have hdiv : (1 / θ) * (θ * V) ≤ (1 / θ) * Real.log M :=
      mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ (1 / θ))
    rwa [show (1 / θ) * (θ * V) = V by field_simp] at hdiv

/-- **Input-randomized LEQR value function**: for every `t ≤ N` and `x`, under standing
positivity and joint feasibility, the optimal cost-to-go $\bar{V}_t(x)$ equals
$\langle x, P_t x\rangle + \bar{\eta}_t$. -/
theorem leqrRandCostToGo_eq
    {A : ℕ → Matrix n n ℝ} {B : ℕ → Matrix n m ℝ} {Q : ℕ → Matrix n n ℝ}
    {R : ℕ → Matrix m m ℝ} {W : ℕ → Matrix n n ℝ} {SigmaE : ℕ → Matrix m m ℝ}
    {N : ℕ} {θ : ℝ} (hθ : θ ≠ 0)
    (hQ : ∀ k ≤ N, (Q k).PosSemidef) (hR : ∀ k < N, (R k).PosDef)
    (hW : ∀ k < N, (W k).PosDef) (hSigma : ∀ k < N, (SigmaE k).PosDef)
    (hS : IsLEQRFeasible A B Q R W N θ) (hXi : IsRandLEQRFeasible A B Q R W SigmaE N θ)
    {t : ℕ} (ht : t ≤ N) (x : EuclideanSpace ℝ n) :
    leqrRandCostToGo A B Q R W SigmaE N θ t x =
      ⟪x, (leqrRiccatiP A B Q R W N θ t).toEuclideanLin x⟫ +
        leqrRandEta A B Q R W SigmaE N θ t := by
  rw [leqrRandCostToGo_def]
  refine IsLeast.csInf_eq ⟨⟨leqrRandOptimalFeedbackPolicy A B Q R W N θ t x,
      isAdmissibleRandLEQRPolicy_leqrRandOptimalFeedbackPolicy hθ hQ hR hW hSigma hS hXi ht x,
      (leqrRandPolicyCost_leqrRandOptimalFeedbackPolicy hθ hQ hR hW hSigma hS hXi ht x).symm⟩,
    ?_⟩
  rintro J ⟨pol, hadm, rfl⟩
  exact le_leqrRandPolicyCost_of_isAdmissible hθ hQ hR hW hSigma hS hXi ht hadm

/-- **Almost-everywhere uniqueness of optimal nominal control**: an admissible causal nominal
policy `pol` attains the optimal cost-to-go `leqrRandCostToGo A B Q R W SigmaE N θ t x` if and
only if for every step `t ≤ k < N`, `pol k ω = (leqrGain A B Q R W N θ k).toEuclideanLin (x_k ω)`
almost surely under `leqrRandNoiseMeasure N W SigmaE`. -/
theorem leqrRandPolicyCost_eq_leqrRandCostToGo_iff_ae
    {A : ℕ → Matrix n n ℝ} {B : ℕ → Matrix n m ℝ} {Q : ℕ → Matrix n n ℝ}
    {R : ℕ → Matrix m m ℝ} {W : ℕ → Matrix n n ℝ} {SigmaE : ℕ → Matrix m m ℝ}
    {N : ℕ} {θ : ℝ} (hθ : θ ≠ 0)
    (hQ : ∀ k ≤ N, (Q k).PosSemidef) (hR : ∀ k < N, (R k).PosDef)
    (hW : ∀ k < N, (W k).PosDef) (hSigma : ∀ k < N, (SigmaE k).PosDef)
    (hS : IsLEQRFeasible A B Q R W N θ) (hXi : IsRandLEQRFeasible A B Q R W SigmaE N θ)
    {t : ℕ} (ht : t ≤ N) {x : EuclideanSpace ℝ n}
    {pol : ℕ → ((Fin N → EuclideanSpace ℝ n) × (Fin N → EuclideanSpace ℝ m)) →
      EuclideanSpace ℝ m}
    (hadm : IsAdmissibleRandLEQRPolicy A B Q R W SigmaE N θ t x pol) :
    leqrRandPolicyCost A B Q R W SigmaE N θ t x pol =
        leqrRandCostToGo A B Q R W SigmaE N θ t x ↔
      ∀ k, t ≤ k → k < N → ∀ᵐ ω ∂(leqrRandNoiseMeasure N W SigmaE),
        pol k ω = (leqrGain A B Q R W N θ k).toEuclideanLin
          (leqrRandPolicyTraj A B t x pol ω k) := by
  rw [leqrRandCostToGo_eq hθ hQ hR hW hSigma hS hXi ht x]
  let V := ⟪x, (leqrRiccatiP A B Q R W N θ t).toEuclideanLin x⟫ +
    leqrRandEta A B Q R W SigmaE N θ t
  refine ⟨fun hcost k htk hkN ↦ ?_, fun h_ae ↦ ?_⟩
  · let M := ∫ ω, Real.exp (θ * leqrQuadCost Q R t N (leqrRandPolicyTraj A B t x pol ω)
      (fun j ↦ pol j ω + extendFinSeq ω.2 j)) ∂(leqrRandNoiseMeasure N W SigmaE)
    have hM_pos : 0 < M := integral_exp_leqrRandPolicyCost_pos hadm
    have hlogM : Real.log M = θ * V := by
      have hcost' : (1 / θ) * Real.log M = V := by
        simpa only [leqrRandPolicyCost_def] using hcost
      calc Real.log M = θ * ((1 / θ) * Real.log M) := by field_simp
        _ = θ * V := by rw [hcost']
    have hM_eq : M = Real.exp (θ * V) := by rw [← hlogM, Real.exp_log hM_pos]
    let I : ℕ → ℝ≥0∞ := fun r ↦ ∫⁻ ω, ENNReal.ofReal
      (Real.exp (θ * leqrRandHybridCost A B Q R W SigmaE N θ t x pol r ω))
      ∂(leqrRandNoiseMeasure N W SigmaE)
    have hIt : I t = ENNReal.ofReal (Real.exp (θ * V)) := by
      dsimp only [I]; simp_rw [leqrRandHybridCost_self]
      rw [lintegral_const, measure_univ, mul_one]
    have hIN : I N = ENNReal.ofReal (Real.exp (θ * V)) := by
      dsimp only [I]; simp_rw [leqrRandHybridCost_terminal]
      rw [← ofReal_integral_eq_lintegral_ofReal hadm.2 (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
      exact congrArg ENNReal.ofReal hM_eq
    let f : ((Fin N → EuclideanSpace ℝ n) × (Fin N → EuclideanSpace ℝ m)) → ℝ≥0∞ :=
      fun ω ↦ ENNReal.ofReal (Real.exp (θ * leqrRandHybridCost A B Q R W SigmaE N θ t x pol k ω))
    let q : ((Fin N → EuclideanSpace ℝ n) × (Fin N → EuclideanSpace ℝ m)) → ℝ :=
      fun ω ↦ ⟪pol k ω - (leqrGain A B Q R W N θ k).toEuclideanLin
          (leqrRandPolicyTraj A B t x pol ω k),
        (leqrRandGtilde A B Q R W SigmaE N θ k).toEuclideanLin
          (pol k ω - (leqrGain A B Q R W N θ k).toEuclideanLin
            (leqrRandPolicyTraj A B t x pol ω k))⟫
    let g : ((Fin N → EuclideanSpace ℝ n) × (Fin N → EuclideanSpace ℝ m)) → ℝ≥0∞ :=
      fun ω ↦ ENNReal.ofReal (Real.exp (θ *
        (leqrRandHybridCost A B Q R W SigmaE N θ t x pol k ω + q ω)))
    have hG := posDef_leqrRandGtilde_of_feasible hQ hR hW hSigma hS hXi hkN
    have hq_nonneg : ∀ ω, 0 ≤ q ω := fun ω ↦ inner_toEuclideanLin_nonneg hG.posSemidef _
    have htele : ∫⁻ ω, g ω ∂(leqrRandNoiseMeasure N W SigmaE) = I (k + 1) :=
      (lintegral_exp_leqrRandHybridCost_succ hθ hQ hR hW hSigma hS hXi x hadm.1 htk hkN).symm
    have hm1 := lintegral_exp_leqrRandHybridCost_le_of_le hθ hQ hR hW hSigma hS hXi x hadm.1
      le_rfl htk hkN.le
    have hm2 := lintegral_exp_leqrRandHybridCost_le_of_le hθ hQ hR hW hSigma hS hXi x hadm.1
      htk (Nat.le_succ k) hkN
    have hm3 := lintegral_exp_leqrRandHybridCost_le_of_le hθ hQ hR hW hSigma hS hXi x hadm.1
      (by omega : t ≤ k + 1) hkN le_rfl
    have hf_meas : Measurable f := ENNReal.continuous_ofReal.measurable.comp
      (Real.continuous_exp.measurable.comp
        (measurable_const.mul
          (measurable_leqrRandHybridCost A B Q R W SigmaE N θ t x hadm.1 hkN.le)))
    have hg_meas : Measurable g := by
      have hx := (measurable_and_congr_leqrRandPolicyTraj A B t x hadm.1).1 k hkN.le
      have hres : Measurable fun ω ↦ pol k ω - (leqrGain A B Q R W N θ k).toEuclideanLin
          (leqrRandPolicyTraj A B t x pol ω k) :=
        (hadm.1.1 k hkN).sub
          ((LinearMap.continuous_of_finiteDimensional
            (leqrGain A B Q R W N θ k).toEuclideanLin).measurable.comp hx)
      exact ENNReal.continuous_ofReal.measurable.comp
        (Real.continuous_exp.measurable.comp (measurable_const.mul
          ((measurable_leqrRandHybridCost A B Q R W SigmaE N θ t x hadm.1 hkN.le).add
            (measurable_quadForm (leqrRandGtilde A B Q R W SigmaE N θ k) hres))))
    have hae_fg : f =ᵐ[leqrRandNoiseMeasure N W SigmaE] g := by
      rcases lt_or_gt_of_ne hθ with hneg | hpos
      · have hle_I : I (k + 1) ≤ I k := hm2.2 hneg
        have hI_eq : I k = I (k + 1) := by
          have h1 : I k ≤ I t := hm1.2 hneg
          have h2 : I N ≤ I (k + 1) := hm3.2 hneg
          rw [hIt] at h1; rw [hIN] at h2
          exact le_antisymm (h1.trans h2) hle_I
        have h_le : g ≤ᵐ[leqrRandNoiseMeasure N W SigmaE] f := ae_of_all _ fun ω ↦
          ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith [hq_nonneg ω]))
        have h_ne_top : ∫⁻ ω, g ω ∂(leqrRandNoiseMeasure N W SigmaE) ≠ ⊤ := by
          rw [htele, ← hI_eq]
          have h1 : I k ≤ I t := hm1.2 hneg
          rw [hIt] at h1
          exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1
        have h_int_le : ∫⁻ ω, f ω ∂(leqrRandNoiseMeasure N W SigmaE) ≤
            ∫⁻ ω, g ω ∂(leqrRandNoiseMeasure N W SigmaE) := by
          change I k ≤ _; rw [htele, hI_eq]
        exact (ae_eq_of_ae_le_of_lintegral_le h_le h_ne_top hf_meas.aemeasurable h_int_le).symm
      · have hle_I : I k ≤ I (k + 1) := hm2.1 hpos
        have hI_eq : I (k + 1) = I k := by
          have h1 : I t ≤ I k := hm1.1 hpos
          have h2 : I (k + 1) ≤ I N := hm3.1 hpos
          rw [hIt] at h1; rw [hIN] at h2
          exact le_antisymm (h2.trans h1) hle_I
        have h_le : f ≤ᵐ[leqrRandNoiseMeasure N W SigmaE] g := ae_of_all _ fun ω ↦
          ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith [hq_nonneg ω]))
        have h_ne_top : ∫⁻ ω, f ω ∂(leqrRandNoiseMeasure N W SigmaE) ≠ ⊤ := by
          change I k ≠ ⊤
          have h2 : I k ≤ I N := hle_I.trans (hm3.1 hpos)
          rw [hIN] at h2
          exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top h2
        have h_int_le : ∫⁻ ω, g ω ∂(leqrRandNoiseMeasure N W SigmaE) ≤
            ∫⁻ ω, f ω ∂(leqrRandNoiseMeasure N W SigmaE) := by
          change _ ≤ I k; rw [htele, hI_eq]
        exact ae_eq_of_ae_le_of_lintegral_le h_le h_ne_top hg_meas.aemeasurable h_int_le
    filter_upwards [hae_fg] with ω hω
    have hto := congrArg ENNReal.toReal hω
    dsimp only [f, g] at hto
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le,
      ENNReal.toReal_ofReal (Real.exp_pos _).le] at hto
    have hexp := mul_left_cancel₀ hθ (Real.exp_injective hto)
    have hq0 : q ω = 0 := by linarith
    exact sub_eq_zero.mp ((inner_toEuclideanLin_eq_zero_iff hG _).mp hq0)
  · refine leqrRandPolicyCost_eq_of_expMomentENNReal_eq hθ hadm ?_
    exact lintegral_exp_leqrRandHybridCost_eq_of_ae hθ hQ hR hW hSigma hS hXi ht x hadm.1 h_ae

/-- **Gain-invariance formula for the optimal nominal feedback policy**: at every step `k` and
noise realization `ω`, `leqrRandOptimalFeedbackPolicy` applies the standard LEQR feedback gain
`leqrGain A B Q R W N θ k` (independent of the input-noise covariance `SigmaE`). -/
theorem leqrRandOptimalFeedbackPolicy_eq_gain
    (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ) (Q : ℕ → Matrix n n ℝ)
    (R : ℕ → Matrix m m ℝ) (W : ℕ → Matrix n n ℝ) (N : ℕ) (θ : ℝ) (t : ℕ)
    (x : EuclideanSpace ℝ n) (k : ℕ)
    (ω : (Fin N → EuclideanSpace ℝ n) × (Fin N → EuclideanSpace ℝ m)) :
    leqrRandOptimalFeedbackPolicy A B Q R W N θ t x k ω =
      (leqrGain A B Q R W N θ k).toEuclideanLin
        (leqrRandPolicyTraj A B t x (leqrRandOptimalFeedbackPolicy A B Q R W N θ t x) ω k) := by
  rw [leqrRandOptimalFeedbackPolicy_def, leqrRandLinearFeedbackPolicy_eq_gain_mul_traj]

/-- **Optimality of the standard LEQR feedback policy under input randomization**: for every
`t ≤ N`, the covariance-independent nominal feedback policy `leqrRandOptimalFeedbackPolicy`
attains the input-randomized cost-to-go `leqrRandCostToGo A B Q R W SigmaE N θ t x`. -/
theorem leqrRandPolicyCost_leqrRandOptimalFeedbackPolicy_eq
    {A : ℕ → Matrix n n ℝ} {B : ℕ → Matrix n m ℝ} {Q : ℕ → Matrix n n ℝ}
    {R : ℕ → Matrix m m ℝ} {W : ℕ → Matrix n n ℝ} {SigmaE : ℕ → Matrix m m ℝ}
    {N : ℕ} {θ : ℝ} (hθ : θ ≠ 0)
    (hQ : ∀ k ≤ N, (Q k).PosSemidef) (hR : ∀ k < N, (R k).PosDef)
    (hW : ∀ k < N, (W k).PosDef) (hSigma : ∀ k < N, (SigmaE k).PosDef)
    (hS : IsLEQRFeasible A B Q R W N θ) (hXi : IsRandLEQRFeasible A B Q R W SigmaE N θ)
    {t : ℕ} (ht : t ≤ N) (x : EuclideanSpace ℝ n) :
    leqrRandPolicyCost A B Q R W SigmaE N θ t x
        (leqrRandOptimalFeedbackPolicy A B Q R W N θ t x) =
      leqrRandCostToGo A B Q R W SigmaE N θ t x := by
  rw [leqrRandPolicyCost_leqrRandOptimalFeedbackPolicy hθ hQ hR hW hSigma hS hXi ht x,
    leqrRandCostToGo_eq hθ hQ hR hW hSigma hS hXi ht x]

/-- **Optimal finite-horizon cost under input randomization**:
$\bar{J}^* = \langle x^{\mathrm{ini}}, P_0 x^{\mathrm{ini}}\rangle + \bar{\eta}_0$. -/
theorem leqrRandOptimalCost_eq
    {A : ℕ → Matrix n n ℝ} {B : ℕ → Matrix n m ℝ} {Q : ℕ → Matrix n n ℝ}
    {R : ℕ → Matrix m m ℝ} {W : ℕ → Matrix n n ℝ} {SigmaE : ℕ → Matrix m m ℝ}
    {N : ℕ} {θ : ℝ} (hθ : θ ≠ 0)
    (hQ : ∀ k ≤ N, (Q k).PosSemidef) (hR : ∀ k < N, (R k).PosDef)
    (hW : ∀ k < N, (W k).PosDef) (hSigma : ∀ k < N, (SigmaE k).PosDef)
    (hS : IsLEQRFeasible A B Q R W N θ) (hXi : IsRandLEQRFeasible A B Q R W SigmaE N θ)
    (x_ini : EuclideanSpace ℝ n) :
    leqrRandOptimalCost A B Q R W SigmaE N θ x_ini =
      ⟪x_ini, (leqrRiccatiP A B Q R W N θ 0).toEuclideanLin x_ini⟫ +
        leqrRandEta A B Q R W SigmaE N θ 0 := by
  rw [leqrRandOptimalCost_def]
  exact leqrRandCostToGo_eq hθ hQ hR hW hSigma hS hXi (Nat.zero_le N) x_ini

/-- **Unconditional risk-seeking cost-to-go formula ($\theta < 0$)**: whenever $\theta < 0$ and
standing weight/covariance positivity holds, both feasibility conditions hold automatically and
$\bar{V}_t(x) = \langle x, P_t x\rangle + \bar{\eta}_t$ for all `t ≤ N`. -/
theorem leqrRandCostToGo_eq_of_neg
    (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ) {Q : ℕ → Matrix n n ℝ}
    {R : ℕ → Matrix m m ℝ} {W : ℕ → Matrix n n ℝ} {SigmaE : ℕ → Matrix m m ℝ}
    {N : ℕ} {θ : ℝ} (hθ : θ < 0)
    (hQ : ∀ k ≤ N, (Q k).PosSemidef) (hR : ∀ k < N, (R k).PosDef)
    (hW : ∀ k < N, (W k).PosDef) (hSigma : ∀ k < N, (SigmaE k).PosDef)
    {t : ℕ} (ht : t ≤ N) (x : EuclideanSpace ℝ n) :
    leqrRandCostToGo A B Q R W SigmaE N θ t x =
      ⟪x, (leqrRiccatiP A B Q R W N θ t).toEuclideanLin x⟫ +
        leqrRandEta A B Q R W SigmaE N θ t :=
  leqrRandCostToGo_eq hθ.ne hQ hR hW hSigma (isLEQRFeasible_of_neg hQ hR hW hθ)
    (isRandLEQRFeasible_of_neg hQ hR hW hSigma hθ) ht x

/-- **Unconditional risk-seeking optimal cost formula ($\theta < 0$)**:
$\bar{J}^* = \langle x^{\mathrm{ini}}, P_0 x^{\mathrm{ini}}\rangle + \bar{\eta}_0$. -/
theorem leqrRandOptimalCost_eq_of_neg
    (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ) {Q : ℕ → Matrix n n ℝ}
    {R : ℕ → Matrix m m ℝ} {W : ℕ → Matrix n n ℝ} {SigmaE : ℕ → Matrix m m ℝ}
    {N : ℕ} {θ : ℝ} (hθ : θ < 0)
    (hQ : ∀ k ≤ N, (Q k).PosSemidef) (hR : ∀ k < N, (R k).PosDef)
    (hW : ∀ k < N, (W k).PosDef) (hSigma : ∀ k < N, (SigmaE k).PosDef)
    (x_ini : EuclideanSpace ℝ n) :
    leqrRandOptimalCost A B Q R W SigmaE N θ x_ini =
      ⟪x_ini, (leqrRiccatiP A B Q R W N θ 0).toEuclideanLin x_ini⟫ +
        leqrRandEta A B Q R W SigmaE N θ 0 :=
  leqrRandOptimalCost_eq hθ.ne hQ hR hW hSigma (isLEQRFeasible_of_neg hQ hR hW hθ)
    (isRandLEQRFeasible_of_neg hQ hR hW hSigma hθ) x_ini

end MainTheorem

end Papers.arxiv_2609_02363
