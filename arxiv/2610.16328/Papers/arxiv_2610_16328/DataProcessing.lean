module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhirun Zheng, Yiqin Deng, Phone Lin,
   Yuguang Fang, "More Interactions Make Communications More Efficient: A Directed Information
   Bottleneck Approach to Task-Oriented Communication", arXiv:2610.16328 (v1),
   https://arxiv.org/abs/2610.16328. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_16328.Defs

/-!
# Directed Information Matrix Decompositions and Data Processing Inequality

Formalizes Section III-B and Appendix A of `arXiv:2610.16328v1`:
- Definition 1 (`def:directed_information`) and its conditional entropy representation (Eq. 8).
- Remark 1 (`remark:directed_advantage`): information matrix decompositions of mutual information
  and directed information (Eqs. 10–11), equality under no causal feedback, and comparison with
  mutual information and instantaneous conditional mutual information.
- Theorem 1 (`them:data_inequality`, Appendix A `app:theorem_1`): causal data processing inequality
  chain for directed information and time-averaged information flow (Eqs. 14–16).
- Remark 2 (`rem:beta_DIB`): channel capacity decomposition into semantic relevance, redundant
  information, and residual channel capacity (Eq. 17), and trade-off monotonicity in $\beta$.

## Main declarations

- `directedInfo_eq_sum_condEntropy`, `mutualInfo_eq_directedInfo_add_reverse`,
  `mutualInfo_eq_directedInfo_of_noCausalFeedback`, `directedInfo_eq_diag_add_upper`,
  `sum_instantaneous_condMutualInfo_le_directedInfo`.
- `condMutualInfo_txPrefix_rx_eq_curr`, `condMutualInfo_tx_rx_le_mutualInfo`,
  `directedInfo_src_rx_le_sum_condMutualInfo`, `directedInfo_target_rx_le_src_rx`.
- `directedInfo_dataProcessing_chain`, `avg_directedInfo_dataProcessing_chain`.
- `channelCapacity_decomposition`, `dib_beta_tradeoff_monotone`.

## Source correspondence

In `Semantic_Communication_for_Streaming.tex` (`arXiv:2610.16328v1`):
- Definition 1 (`\label{def:directed_information}`) & Eq. (8) (`\label{eq:directed_mu}`):
  `directedInfo_eq_sum_condEntropy`.
- Remark 1 (`\label{remark:directed_advantage}`, Eqs. (9)–(11)):
  `mutualInfo_eq_directedInfo_add_reverse`, `mutualInfo_eq_directedInfo_of_noCausalFeedback`,
  `directedInfo_eq_diag_add_upper`, `sum_instantaneous_condMutualInfo_le_directedInfo`.
- Theorem 1 (`\label{them:data_inequality}`, Eqs. (14)–(16)) & Appendix A (`\label{app:theorem_1}`):
  `condMutualInfo_txPrefix_rx_eq_curr`, `condMutualInfo_tx_rx_le_mutualInfo`,
  `directedInfo_src_rx_le_sum_condMutualInfo`, `directedInfo_target_rx_le_src_rx`,
  `directedInfo_dataProcessing_chain`, `avg_directedInfo_dataProcessing_chain`.
- Remark 2 (`\label{rem:beta_DIB}`, Eq. (17)):
  `channelCapacity_decomposition`, `dib_beta_tradeoff_monotone`.

## Formalization notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory

namespace Papers.arxiv_2610_16328

section InformationMatrixAndRemark1

variable {Ω X Z : Type*} [MeasurableSpace Ω]
  [Fintype X] [Fintype Z]
  [MeasurableSpace X] [MeasurableSingletonClass X]
  [MeasurableSpace Z] [MeasurableSingletonClass Z]

/-- Conditional entropy representation of directed information (Eq. 8):
$I(X^n \to Z^n) = \sum_{k=0}^{n-1} (H(Z_k \mid Z^k) - H(Z_k \mid X^{k+1}, Z^k))$. -/
theorem directedInfo_eq_sum_condEntropy
    {X_seq : ℕ → Ω → X} {Z_seq : ℕ → Ω → Z} {n : ℕ} {P : Measure Ω}
    [IsProbabilityMeasure P]
    (hX : ∀ i < n, AEMeasurable (X_seq i) P)
    (hZ : ∀ i < n, AEMeasurable (Z_seq i) P) :
    directedInfoRVReal X_seq Z_seq n P =
      ∑ k ∈ Finset.range n,
        (condEntropyRVReal (Z_seq k) (prefixTuple Z_seq k) P -
          condEntropyRVReal (Z_seq k)
            (fun ω ↦ (prefixTuple X_seq (k + 1) ω, prefixTuple Z_seq k ω)) P) :=
  directedInfoRVReal_eq_sum_condEntropy hX hZ

/-- Conservation decomposition of joint mutual information (Remark 1, Eq. 10):
$I(X^n; Z^n) = I(X^n \to Z^n) + \sum_{j=0}^{n-1} I(Z^j; X_j \mid X^j)$. -/
theorem mutualInfo_eq_directedInfo_add_reverse
    {X_seq : ℕ → Ω → X} {Z_seq : ℕ → Ω → Z} {n : ℕ} {P : Measure Ω}
    [IsProbabilityMeasure P]
    (hX : ∀ i < n, AEMeasurable (X_seq i) P)
    (hZ : ∀ i < n, AEMeasurable (Z_seq i) P) :
    (mutualInfoRV (prefixTuple X_seq n) (prefixTuple Z_seq n) P).toReal =
      directedInfoRVReal X_seq Z_seq n P +
        ∑ j ∈ Finset.range n,
          condMutualInfoRVReal (prefixTuple Z_seq j) (X_seq j) (prefixTuple X_seq j) P :=
  toReal_mutualInfoRV_prefix_eq_directedInfo_add_reverse hX hZ

/-- When no causal feedback exists from past encodings $Z^j$ to $X_j$, directed information
coincides with joint mutual information: $I(X^n; Z^n) = I(X^n \to Z^n)$. -/
theorem mutualInfo_eq_directedInfo_of_noCausalFeedback
    {X_seq : ℕ → Ω → X} {Z_seq : ℕ → Ω → Z} {n : ℕ} {P : Measure Ω}
    [IsProbabilityMeasure P]
    (hX : ∀ i < n, AEMeasurable (X_seq i) P)
    (hZ : ∀ i < n, AEMeasurable (Z_seq i) P)
    (hfb : HasNoCausalFeedback X_seq Z_seq n P) :
    (mutualInfoRV (prefixTuple X_seq n) (prefixTuple Z_seq n) P).toReal =
      directedInfoRVReal X_seq Z_seq n P := by
  rw [hasNoCausalFeedback_iff] at hfb
  rw [mutualInfo_eq_directedInfo_add_reverse hX hZ,
    Finset.sum_eq_zero fun j hj ↦ hfb j (Finset.mem_range.1 hj), add_zero]

/-- Diagonal plus strictly upper-triangular information matrix decomposition of directed
information (Remark 1, Eq. 11):
$I(X^n \to Z^n) =
  \sum_{j=0}^{n-1} I_{j,j}^{X,Z} + \sum_{k=0}^{n-1} \sum_{j=0}^{k-1} I_{j,k}^{X,Z}$. -/
theorem directedInfo_eq_diag_add_upper
    {X_seq : ℕ → Ω → X} {Z_seq : ℕ → Ω → Z} {n : ℕ} {P : Measure Ω}
    [IsProbabilityMeasure P]
    (hX : ∀ i < n, AEMeasurable (X_seq i) P)
    (hZ : ∀ i < n, AEMeasurable (Z_seq i) P) :
    directedInfoRVReal X_seq Z_seq n P =
      (∑ j ∈ Finset.range n, infoMatrixEntry X_seq Z_seq j j P) +
        ∑ k ∈ Finset.range n, ∑ j ∈ Finset.range k, infoMatrixEntry X_seq Z_seq j k P :=
  directedInfoRVReal_eq_diag_add_upper hX hZ

/-- Instantaneous conditional mutual information underestimates directed information
(Remark 1): $\sum_{j=0}^{n-1} I(X_j; Z_j \mid X^j, Z^j) \le I(X^n \to Z^n) \le I(X^n; Z^n)$. -/
theorem sum_instantaneous_condMutualInfo_le_directedInfo
    {X_seq : ℕ → Ω → X} {Z_seq : ℕ → Ω → Z} {n : ℕ} {P : Measure Ω}
    [IsProbabilityMeasure P]
    (hX : ∀ i < n, AEMeasurable (X_seq i) P)
    (hZ : ∀ i < n, AEMeasurable (Z_seq i) P) :
    (∑ j ∈ Finset.range n, infoMatrixEntry X_seq Z_seq j j P) ≤
      directedInfoRVReal X_seq Z_seq n P ∧
      directedInfoRVReal X_seq Z_seq n P ≤
        (mutualInfoRV (prefixTuple X_seq n) (prefixTuple Z_seq n) P).toReal :=
  ⟨sum_diag_infoMatrix_le_directedInfoRVReal hX hZ,
    directedInfoRVReal_le_toReal_mutualInfoRV hX hZ⟩

end InformationMatrixAndRemark1

section DataProcessingTheorem1

variable {Ω Y X Z Zhat : Type*} [MeasurableSpace Ω]
  [Fintype Y] [Fintype X] [Fintype Z] [Fintype Zhat]
  [MeasurableSpace Y] [MeasurableSingletonClass Y]
  [MeasurableSpace X] [MeasurableSingletonClass X]
  [MeasurableSpace Z] [MeasurableSingletonClass Z]
  [MeasurableSpace Zhat] [MeasurableSingletonClass Zhat]

omit [MeasurableSingletonClass Y] [MeasurableSingletonClass X] in
/-- Appendix A, Eq. (40): Under the memoryless channel conditional independence
$I(Z^k; \widehat{Z}_k \mid Z_k, \widehat{Z}^k) = 0$, conditioning on $\widehat{Z}^k$ reduces
$I(Z^{k+1}; \widehat{Z}_k \mid \widehat{Z}^k)$ to $I(Z_k; \widehat{Z}_k \mid \widehat{Z}^k)$. -/
theorem condMutualInfo_txPrefix_rx_eq_curr
    {Y_seq : ℕ → Ω → Y} {X_seq : ℕ → Ω → X}
    {Z_seq : ℕ → Ω → Z} {Zhat_seq : ℕ → Ω → Zhat}
    {n k : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hZ : ∀ i < n, AEMeasurable (Z_seq i) P)
    (hZhat : ∀ i < n, AEMeasurable (Zhat_seq i) P)
    (hchain : IsCausalCommChain Y_seq X_seq Z_seq Zhat_seq n P)
    (hk : k < n) :
    condMutualInfoRVReal (prefixTuple Z_seq (k + 1)) (Zhat_seq k) (prefixTuple Zhat_seq k) P =
      condMutualInfoRVReal (Z_seq k) (Zhat_seq k) (prefixTuple Zhat_seq k) P := by
  have hZk := hZ k hk
  have hZpref := aemeasurable_prefixTuple (k := k) fun i hi ↦ hZ i (by omega)
  have hZk1pref := aemeasurable_prefixTuple (k := k + 1) fun i hi ↦ hZ i (by omega)
  have hZhatk := hZhat k hk
  have hZhatpref := aemeasurable_prefixTuple (k := k) fun i hi ↦ hZhat i (by omega)
  have hchainRule :
      condMutualInfoRVReal (prefixTuple Z_seq (k + 1)) (Zhat_seq k) (prefixTuple Zhat_seq k) P -
        condMutualInfoRVReal (Z_seq k) (Zhat_seq k) (prefixTuple Zhat_seq k) P =
      condMutualInfoRVReal (prefixTuple Z_seq k) (Zhat_seq k)
        (fun ω ↦ (Z_seq k ω, prefixTuple Zhat_seq k ω)) P := by
    rw [condMutualInfoRVReal_comm hZk1pref hZhatk hZhatpref,
      condMutualInfoRVReal_comm hZk hZhatk hZhatpref,
      condMutualInfoRVReal_comm hZpref hZhatk (hZk.prodMk hZhatpref),
      condMutualInfoRVReal_eq_cond_sub hZhatk hZk1pref hZhatpref,
      condMutualInfoRVReal_eq_cond_sub hZhatk hZk hZhatpref,
      condMutualInfoRVReal_eq_cond_sub hZhatk hZpref (hZk.prodMk hZhatpref)]
    have heq : condEntropyRVReal (Zhat_seq k)
        (fun ω ↦ (prefixTuple Z_seq (k + 1) ω, prefixTuple Zhat_seq k ω)) P =
        condEntropyRVReal (Zhat_seq k)
          (fun ω ↦ (prefixTuple Z_seq k ω, (Z_seq k ω, prefixTuple Zhat_seq k ω))) P := by
      let e : (Fin (k + 1) → Z) × (Fin k → Zhat) ≃ᵐ
          (Fin k → Z) × (Z × (Fin k → Zhat)) :=
        ((prefixTupleSuccEquiv Z k).prodCongr (MeasurableEquiv.refl _)).trans
          (((MeasurableEquiv.prodComm).prodCongr (MeasurableEquiv.refl _)).trans
            MeasurableEquiv.prodAssoc)
      change condEntropyRVReal (Zhat_seq k)
        (fun ω ↦ (prefixTuple Z_seq (k + 1) ω, prefixTuple Zhat_seq k ω)) P =
        condEntropyRVReal (Zhat_seq k)
          (e ∘ fun ω ↦ (prefixTuple Z_seq (k + 1) ω, prefixTuple Zhat_seq k ω)) P
      exact (condEntropyRVReal_comp_equiv_right e hZhatk (hZk1pref.prodMk hZhatpref)).symm
    rw [heq]; ring
  linarith [hchain.past_tx_indep_rx_given_curr_tx k hk]

omit [MeasurableSingletonClass Y] [MeasurableSingletonClass X] in
/-- Appendix A, Eq. (43): Conditioning on $\widehat{Z}^k$ cannot increase mutual information
across a memoryless physical channel:
$I(\widehat{Z}_k; Z_k \mid \widehat{Z}^k) \le I(\widehat{Z}_k; Z_k)$. -/
theorem condMutualInfo_tx_rx_le_mutualInfo
    {Y_seq : ℕ → Ω → Y} {X_seq : ℕ → Ω → X}
    {Z_seq : ℕ → Ω → Z} {Zhat_seq : ℕ → Ω → Zhat}
    {n k : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hZ : ∀ i < n, AEMeasurable (Z_seq i) P)
    (hZhat : ∀ i < n, AEMeasurable (Zhat_seq i) P)
    (hchain : IsCausalCommChain Y_seq X_seq Z_seq Zhat_seq n P)
    (hk : k < n) :
    condMutualInfoRVReal (Zhat_seq k) (Z_seq k) (prefixTuple Zhat_seq k) P ≤
      (mutualInfoRV (Zhat_seq k) (Z_seq k) P).toReal := by
  have hZk := hZ k hk
  have hZhatk := hZhat k hk
  have hZhatpref : AEMeasurable (prefixTuple Zhat_seq k) P :=
    aemeasurable_prefixTuple (k := k) fun i hi ↦ hZhat i (by omega)
  have hmem : condEntropyRVReal (Zhat_seq k) (fun ω ↦ (Z_seq k ω, prefixTuple Zhat_seq k ω)) P =
      condEntropyRVReal (Zhat_seq k) (Z_seq k) P := by
    have h0 := hchain.past_rx_indep_rx_given_curr_tx k hk
    rw [condMutualInfoRVReal_comm hZhatpref hZhatk hZk,
      condMutualInfoRVReal_eq_cond_sub hZhatk hZhatpref hZk] at h0
    have hswap : condEntropyRVReal (Zhat_seq k)
        (fun ω ↦ (Z_seq k ω, prefixTuple Zhat_seq k ω)) P =
        condEntropyRVReal (Zhat_seq k)
          (fun ω ↦ (prefixTuple Zhat_seq k ω, Z_seq k ω)) P := by
      change condEntropyRVReal (Zhat_seq k)
        (fun ω ↦ (Z_seq k ω, prefixTuple Zhat_seq k ω)) P =
        condEntropyRVReal (Zhat_seq k)
          (MeasurableEquiv.prodComm ∘ fun ω ↦ (Z_seq k ω, prefixTuple Zhat_seq k ω)) P
      exact (condEntropyRVReal_comp_equiv_right MeasurableEquiv.prodComm hZhatk
        (hZk.prodMk hZhatpref)).symm
    rw [hswap]; linarith
  rw [condMutualInfoRVReal_eq_cond_sub hZhatk hZk hZhatpref, hmem,
    toReal_mutualInfoRV_eq_sub_condEntropyRVReal hZhatk hZk]
  exact sub_le_sub_right (condEntropyRVReal_le_shannonEntropyRVReal hZhatk hZhatpref) _

omit [MeasurableSingletonClass Y] in
/-- Appendix A, Eq. (42): Directed information from source $X^n$ to received sequence
$\widehat{Z}^n$ is bounded above by the sum of single-step conditional mutual informations:
$I(X^n \to \widehat{Z}^n) \le \sum_{k=0}^{n-1} I(\widehat{Z}_k; Z_k \mid \widehat{Z}^k)$. -/
theorem directedInfo_src_rx_le_sum_condMutualInfo
    {Y_seq : ℕ → Ω → Y} {X_seq : ℕ → Ω → X}
    {Z_seq : ℕ → Ω → Z} {Zhat_seq : ℕ → Ω → Zhat}
    {n : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ i < n, AEMeasurable (X_seq i) P)
    (hZ : ∀ i < n, AEMeasurable (Z_seq i) P)
    (hZhat : ∀ i < n, AEMeasurable (Zhat_seq i) P)
    (hchain : IsCausalCommChain Y_seq X_seq Z_seq Zhat_seq n P) :
    directedInfoRVReal X_seq Zhat_seq n P ≤
      ∑ k ∈ Finset.range n,
        condMutualInfoRVReal (Zhat_seq k) (Z_seq k) (prefixTuple Zhat_seq k) P := by
  have h1 : directedInfoRVReal X_seq Zhat_seq n P ≤ directedInfoRVReal Z_seq Zhat_seq n P :=
    directedInfoRVReal_dataProcessing_le hX hZ hZhat hchain.src_indep_rx_given_tx
  refine h1.trans_eq ?_
  rw [directedInfoRVReal_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  rw [condMutualInfo_txPrefix_rx_eq_curr hZ hZhat hchain hk,
    condMutualInfoRVReal_comm (hZ k hk) (hZhat k hk)
      (aemeasurable_prefixTuple fun i hi ↦ hZhat i (by omega))]

omit [MeasurableSingletonClass Z] in
/-- Appendix A, Eq. (46): Directed information from target sequence $Y^n$ to received
sequence $\widehat{Z}^n$ is bounded above by $I(X^n \to \widehat{Z}^n)$:
$I(Y^n \to \widehat{Z}^n) \le I(X^n \to \widehat{Z}^n)$. -/
theorem directedInfo_target_rx_le_src_rx
    {Y_seq : ℕ → Ω → Y} {X_seq : ℕ → Ω → X}
    {Z_seq : ℕ → Ω → Z} {Zhat_seq : ℕ → Ω → Zhat}
    {n : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : ∀ i < n, AEMeasurable (Y_seq i) P)
    (hX : ∀ i < n, AEMeasurable (X_seq i) P)
    (hZhat : ∀ i < n, AEMeasurable (Zhat_seq i) P)
    (hchain : IsCausalCommChain Y_seq X_seq Z_seq Zhat_seq n P) :
    directedInfoRVReal Y_seq Zhat_seq n P ≤ directedInfoRVReal X_seq Zhat_seq n P :=
  directedInfoRVReal_dataProcessing_le hY hX hZhat hchain.target_indep_rx_given_src

/-- **Theorem 1 (Data Processing Inequality for Directed Information, Eq. 14)**:
Along the causal communication chain $Y^n \to X^n \to Z^n \to \widehat{Z}^n$ over a channel
with per-step capacity bound $C \ge \max_{k < n} I(\widehat{Z}_k; Z_k)$,
$$I(Y^n \to \widehat{Z}^n) \le I(X^n \to \widehat{Z}^n) \le
  \sum_{k=0}^{n-1} I(\widehat{Z}_k; Z_k \mid \widehat{Z}^k) \le
  \sum_{k=0}^{n-1} I(\widehat{Z}_k; Z_k) \le n \cdot C.$$ -/
theorem directedInfo_dataProcessing_chain
    {Y_seq : ℕ → Ω → Y} {X_seq : ℕ → Ω → X}
    {Z_seq : ℕ → Ω → Z} {Zhat_seq : ℕ → Ω → Zhat}
    {n : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : ∀ i < n, AEMeasurable (Y_seq i) P)
    (hX : ∀ i < n, AEMeasurable (X_seq i) P)
    (hZ : ∀ i < n, AEMeasurable (Z_seq i) P)
    (hZhat : ∀ i < n, AEMeasurable (Zhat_seq i) P)
    (hchain : IsCausalCommChain Y_seq X_seq Z_seq Zhat_seq n P)
    {C : ℝ} (hcap : ∀ k < n, (mutualInfoRV (Zhat_seq k) (Z_seq k) P).toReal ≤ C) :
    directedInfoRVReal Y_seq Zhat_seq n P ≤ directedInfoRVReal X_seq Zhat_seq n P ∧
      directedInfoRVReal X_seq Zhat_seq n P ≤
        (∑ k ∈ Finset.range n,
          condMutualInfoRVReal (Zhat_seq k) (Z_seq k) (prefixTuple Zhat_seq k) P) ∧
      (∑ k ∈ Finset.range n,
        condMutualInfoRVReal (Zhat_seq k) (Z_seq k) (prefixTuple Zhat_seq k) P) ≤
        (∑ k ∈ Finset.range n, (mutualInfoRV (Zhat_seq k) (Z_seq k) P).toReal) ∧
      (∑ k ∈ Finset.range n, (mutualInfoRV (Zhat_seq k) (Z_seq k) P).toReal) ≤
        (n : ℝ) * C := by
  refine ⟨directedInfo_target_rx_le_src_rx hY hX hZhat hchain,
    directedInfo_src_rx_le_sum_condMutualInfo hX hZ hZhat hchain, ?_, ?_⟩
  · refine Finset.sum_le_sum fun k hk ↦ ?_
    exact condMutualInfo_tx_rx_le_mutualInfo hZ hZhat hchain (Finset.mem_range.1 hk)
  · calc
      (∑ k ∈ Finset.range n, (mutualInfoRV (Zhat_seq k) (Z_seq k) P).toReal)
          ≤ ∑ _k ∈ Finset.range n, C :=
            Finset.sum_le_sum fun k hk ↦ hcap k (Finset.mem_range.1 hk)
      _ = (n : ℝ) * C := by simp

/-- **Theorem 1 (Average Information Flow Inequality, Eq. 16)**:
For $n \ge 1$, dividing Eq. (14) by $n$ yields
$$\frac{1}{n} I(Y^n \to \widehat{Z}^n) \le \frac{1}{n} I(X^n \to \widehat{Z}^n) \le
  \max_{k < n} I(\widehat{Z}_k; Z_k) \le C.$$ -/
theorem avg_directedInfo_dataProcessing_chain
    {Y_seq : ℕ → Ω → Y} {X_seq : ℕ → Ω → X}
    {Z_seq : ℕ → Ω → Z} {Zhat_seq : ℕ → Ω → Zhat}
    {n : ℕ} (hn : 0 < n) {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : ∀ i < n, AEMeasurable (Y_seq i) P)
    (hX : ∀ i < n, AEMeasurable (X_seq i) P)
    (hZ : ∀ i < n, AEMeasurable (Z_seq i) P)
    (hZhat : ∀ i < n, AEMeasurable (Zhat_seq i) P)
    (hchain : IsCausalCommChain Y_seq X_seq Z_seq Zhat_seq n P)
    {C : ℝ} (hcap : ∀ k < n, (mutualInfoRV (Zhat_seq k) (Z_seq k) P).toReal ≤ C) :
    let maxStepMI :=
      (Finset.range n).sup' (Finset.nonempty_range_iff.2 hn.ne')
        (fun k ↦ (mutualInfoRV (Zhat_seq k) (Z_seq k) P).toReal)
    directedInfoRVReal Y_seq Zhat_seq n P / (n : ℝ) ≤
        directedInfoRVReal X_seq Zhat_seq n P / (n : ℝ) ∧
      directedInfoRVReal X_seq Zhat_seq n P / (n : ℝ) ≤ maxStepMI ∧
      maxStepMI ≤ C := by
  intro maxStepMI
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  obtain ⟨h1, h2, h3, _⟩ :=
    directedInfo_dataProcessing_chain hY hX hZ hZhat hchain hcap
  have hsum_le_max :
      (∑ k ∈ Finset.range n, (mutualInfoRV (Zhat_seq k) (Z_seq k) P).toReal) ≤
        (n : ℝ) * maxStepMI := by
    calc
      (∑ k ∈ Finset.range n, (mutualInfoRV (Zhat_seq k) (Z_seq k) P).toReal)
          ≤ ∑ _k ∈ Finset.range n, maxStepMI :=
            Finset.sum_le_sum fun k hk ↦ Finset.le_sup'
              (fun i ↦ (mutualInfoRV (Zhat_seq i) (Z_seq i) P).toReal) hk
      _ = (n : ℝ) * maxStepMI := by simp
  refine ⟨div_le_div_of_nonneg_right h1 hn_pos.le, ?_, ?_⟩
  · rw [div_le_iff₀ hn_pos, mul_comm]
    exact (h2.trans h3).trans hsum_le_max
  · exact (Finset.sup'_le_iff _ _).2 fun k hk ↦ hcap k (Finset.mem_range.1 hk)

end DataProcessingTheorem1

section CapacityDecompositionAndBetaRemark2

variable {Ω Y X Z Zhat : Type*} [MeasurableSpace Ω]
  [Fintype Y] [Fintype X] [Fintype Z] [Fintype Zhat]
  [MeasurableSpace Y] [MeasurableSingletonClass Y]
  [MeasurableSpace X] [MeasurableSingletonClass X]
  [MeasurableSpace Z] [MeasurableSingletonClass Z]
  [MeasurableSpace Zhat] [MeasurableSingletonClass Zhat]

/-- **Remark 2 (Channel Capacity Decomposition, Eq. 17)**:
Total channel capacity $n \cdot C$ decomposes into semantic relevance
$I(Y^n \to \widehat{Z}^n)$, task-irrelevant redundant information
$I(X^n \to \widehat{Z}^n) - I(Y^n \to \widehat{Z}^n)$, and residual channel capacity
$n \cdot C - I(X^n \to \widehat{Z}^n)$, with all three components nonnegative under Theorem 1. -/
theorem channelCapacity_decomposition
    {Y_seq : ℕ → Ω → Y} {X_seq : ℕ → Ω → X}
    {Z_seq : ℕ → Ω → Z} {Zhat_seq : ℕ → Ω → Zhat}
    {n : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : ∀ i < n, AEMeasurable (Y_seq i) P)
    (hX : ∀ i < n, AEMeasurable (X_seq i) P)
    (hZ : ∀ i < n, AEMeasurable (Z_seq i) P)
    (hZhat : ∀ i < n, AEMeasurable (Zhat_seq i) P)
    (hchain : IsCausalCommChain Y_seq X_seq Z_seq Zhat_seq n P)
    {C : ℝ} (hcap : ∀ k < n, (mutualInfoRV (Zhat_seq k) (Z_seq k) P).toReal ≤ C) :
    (n : ℝ) * C =
      directedInfoRVReal Y_seq Zhat_seq n P +
        (directedInfoRVReal X_seq Zhat_seq n P - directedInfoRVReal Y_seq Zhat_seq n P) +
        ((n : ℝ) * C - directedInfoRVReal X_seq Zhat_seq n P) ∧
      0 ≤ directedInfoRVReal Y_seq Zhat_seq n P ∧
      0 ≤ directedInfoRVReal X_seq Zhat_seq n P - directedInfoRVReal Y_seq Zhat_seq n P ∧
      0 ≤ (n : ℝ) * C - directedInfoRVReal X_seq Zhat_seq n P := by
  obtain ⟨h1, h2, h3, h4⟩ :=
    directedInfo_dataProcessing_chain hY hX hZ hZhat hchain hcap
  refine ⟨by ring, directedInfoRVReal_nonneg hY hZhat, sub_nonneg.2 h1, ?_⟩
  linarith

omit [MeasurableSingletonClass Y] [MeasurableSingletonClass X]
  [MeasurableSingletonClass Zhat] in
/-- **Remark 2 (Penalty Parameter $\beta$ Trade-Off Monotonicity)**:
If $\beta_1 < \beta_2$ and $\widehat{Z}^{(1)}, \widehat{Z}^{(2)} \in \mathcal{F}$ maximize the
DIB objective $I(Y^n \to \widehat{Z}^n) - \beta I(X^n \to \widehat{Z}^n)$ at $\beta_1$ and
$\beta_2$ respectively, then increasing $\beta$ reduces both compression cost
$I(X^n \to \widehat{Z}^{(2)}) \le I(X^n \to \widehat{Z}^{(1)})$ and semantic relevance
$I(Y^n \to \widehat{Z}^{(2)}) \le I(Y^n \to \widehat{Z}^{(1)})$. -/
theorem dib_beta_tradeoff_monotone
    {Y_seq : ℕ → Ω → Y} {X_seq : ℕ → Ω → X}
    {Zhat₁ Zhat₂ : ℕ → Ω → Zhat}
    {n : ℕ} {P : Measure Ω} {β₁ β₂ : ℝ}
    (hβ₁ : 0 < β₁) (hβ : β₁ < β₂)
    (hopt₁ : dibObjective Y_seq X_seq Zhat₁ n β₁ P ≤ dibObjective Y_seq X_seq Zhat₂ n β₁ P)
    (hopt₂ : dibObjective Y_seq X_seq Zhat₂ n β₂ P ≤ dibObjective Y_seq X_seq Zhat₁ n β₂ P) :
    directedInfoRVReal X_seq Zhat₂ n P ≤ directedInfoRVReal X_seq Zhat₁ n P ∧
      directedInfoRVReal Y_seq Zhat₂ n P ≤ directedInfoRVReal Y_seq Zhat₁ n P := by
  rw [dibObjective_def, dibObjective_def] at hopt₁ hopt₂
  have hcomp : directedInfoRVReal X_seq Zhat₂ n P ≤ directedInfoRVReal X_seq Zhat₁ n P := by
    nlinarith
  have hrel : directedInfoRVReal Y_seq Zhat₂ n P ≤ directedInfoRVReal Y_seq Zhat₁ n P := by
    nlinarith
  exact ⟨hcomp, hrel⟩

end CapacityDecompositionAndBetaRemark2

end Papers.arxiv_2610_16328
