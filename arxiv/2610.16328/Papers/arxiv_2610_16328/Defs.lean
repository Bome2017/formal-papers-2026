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

public import PaperLib.InformationTheory.Entropy.DirectedInformation
public import Mathlib.Data.Matrix.Basic

/-!
# Definitions for the Directed Information Bottleneck (DIB) Framework

Core definitions for the task-oriented streaming communication system of `arXiv:2610.16328v1`:
causally conditioned sequence distributions, causal communication Markov chain structure, the
Directed Information Bottleneck (DIB) objective, its variational upper bound objective (VDIB),
its Monte Carlo empirical estimator, and the deterministic linear state-space memory updates.

## Main declarations

- `causalCondProd`, `causalCondProd_def`, `causalCondProd_zero`, `causalCondProd_succ`.
- `jointCausalProd`, `jointCausalProd_def`, `jointCausalProd_zero`, `jointCausalProd_succ`.
- `IsCausalCommChain`, `HasNoCausalFeedback`, `hasNoCausalFeedback_iff`.
- `dibObjective`, `dibObjective_def`, `dibNormalizedReward`, `dibNormalizedReward_def`.
- `vdibObjective`, `vdibObjective_def`, `vdibMonteCarloEstimator`, `vdibMonteCarloEstimator_def`.
- `ssmMemoryUpdate`, `ssmMemoryUpdate_zero`, `ssmMemoryUpdate_succ`, `ssmOutput`, `ssmOutput_def`.

## Source correspondence

In `Semantic_Communication_for_Streaming.tex` (`arXiv:2610.16328v1`):
- Eq. (4) & Eq. (6) (Section III-A): `causalCondProd`, `jointCausalProd`.
- Fig. 2 (`\label{fig:relationship}`, Section III-B): `IsCausalCommChain`, `HasNoCausalFeedback`.
- Eq. (12) (`\label{eq:DIB}`) & Theorem 2 (`\label{them:bound_DIB}`): `dibNormalizedReward`,
  `dibObjective`.
- Eq. (18) (`\label{eq:VDIB}`) & Eq. (24) (`\label{eq:Monte_Carlo_sampling}`): `vdibObjective`,
  `vdibMonteCarloEstimator`.
- Eqs. (26)–(27) (`\label{eq:mamba_memory_updata}`, `\label{eq:mamba_temporal_sematic_updata}`) and
  Eqs. (32)–(33) (`\label{eq:mamba_decoder_mmemory}`, `\label{eq:mamba_decoder}`):
  `ssmMemoryUpdate`, `ssmOutput`.

## Formalization notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory

namespace Papers.arxiv_2610_16328

section CausalConditioning

variable {α β : Type*}

/-- Causally conditioned sequence product
$P(z^n \| x^n) = \prod_{k=0}^{n-1} P(z_k \mid z^k, x^{k+1})$ over horizon `n`. -/
@[expose] def causalCondProd
    (q : ∀ k : ℕ, (Fin k → β) → (Fin (k + 1) → α) → β → ℝ)
    (n : ℕ) (z : Fin n → β) (x : Fin n → α) : ℝ :=
  ∏ k : Fin n,
    q k.1
      (fun i : Fin k.1 ↦ z ⟨i.1, lt_trans i.2 k.2⟩)
      (fun i : Fin (k.1 + 1) ↦ x ⟨i.1, Nat.lt_of_lt_of_le i.2 k.2⟩)
      (z k)

/-- Definitional unfolding of `causalCondProd`. -/
lemma causalCondProd_def
    (q : ∀ k : ℕ, (Fin k → β) → (Fin (k + 1) → α) → β → ℝ)
    (n : ℕ) (z : Fin n → β) (x : Fin n → α) :
    causalCondProd q n z x =
      ∏ k : Fin n,
        q k.1
          (fun i : Fin k.1 ↦ z ⟨i.1, lt_trans i.2 k.2⟩)
          (fun i : Fin (k.1 + 1) ↦ x ⟨i.1, Nat.lt_of_lt_of_le i.2 k.2⟩)
          (z k) := rfl

/-- Over horizon `0`, the empty causally conditioned product equals `1`. -/
@[simp, grind =] theorem causalCondProd_zero
    (q : ∀ k : ℕ, (Fin k → β) → (Fin (k + 1) → α) → β → ℝ)
    (z : Fin 0 → β) (x : Fin 0 → α) :
    causalCondProd q 0 z x = 1 := by
  simp [causalCondProd_def]

/-- Inductive step for `causalCondProd` at horizon `n + 1`. -/
theorem causalCondProd_succ
    (q : ∀ k : ℕ, (Fin k → β) → (Fin (k + 1) → α) → β → ℝ)
    (n : ℕ) (z : Fin (n + 1) → β) (x : Fin (n + 1) → α) :
    causalCondProd q (n + 1) z x =
      causalCondProd q n (fun i : Fin n ↦ z i.castSucc) (fun i : Fin n ↦ x i.castSucc) *
        q n (fun i : Fin n ↦ z i.castSucc) x (z (Fin.last n)) := by
  rw [causalCondProd_def, causalCondProd_def, Fin.prod_univ_castSucc]
  congr 1

/-- Temporally correlated joint sequence product
$P(x^n, y^n) = \prod_{k=0}^{n-1} P(x_k, y_k \mid x^k, y^k)$ over horizon `n`. -/
@[expose] def jointCausalProd
    (p : ∀ k : ℕ, (Fin k → α) → (Fin k → β) → α → β → ℝ)
    (n : ℕ) (x : Fin n → α) (y : Fin n → β) : ℝ :=
  ∏ k : Fin n,
    p k.1
      (fun i : Fin k.1 ↦ x ⟨i.1, lt_trans i.2 k.2⟩)
      (fun i : Fin k.1 ↦ y ⟨i.1, lt_trans i.2 k.2⟩)
      (x k) (y k)

/-- Definitional unfolding of `jointCausalProd`. -/
lemma jointCausalProd_def
    (p : ∀ k : ℕ, (Fin k → α) → (Fin k → β) → α → β → ℝ)
    (n : ℕ) (x : Fin n → α) (y : Fin n → β) :
    jointCausalProd p n x y =
      ∏ k : Fin n,
        p k.1
          (fun i : Fin k.1 ↦ x ⟨i.1, lt_trans i.2 k.2⟩)
          (fun i : Fin k.1 ↦ y ⟨i.1, lt_trans i.2 k.2⟩)
          (x k) (y k) := rfl

/-- Over horizon `0`, the empty joint causal product equals `1`. -/
@[simp, grind =] theorem jointCausalProd_zero
    (p : ∀ k : ℕ, (Fin k → α) → (Fin k → β) → α → β → ℝ)
    (x : Fin 0 → α) (y : Fin 0 → β) :
    jointCausalProd p 0 x y = 1 := by
  simp [jointCausalProd_def]

/-- Inductive step for `jointCausalProd` at horizon `n + 1`. -/
theorem jointCausalProd_succ
    (p : ∀ k : ℕ, (Fin k → α) → (Fin k → β) → α → β → ℝ)
    (n : ℕ) (x : Fin (n + 1) → α) (y : Fin (n + 1) → β) :
    jointCausalProd p (n + 1) x y =
      jointCausalProd p n (fun i : Fin n ↦ x i.castSucc) (fun i : Fin n ↦ y i.castSucc) *
        p n (fun i : Fin n ↦ x i.castSucc) (fun i : Fin n ↦ y i.castSucc)
          (x (Fin.last n)) (y (Fin.last n)) := by
  rw [jointCausalProd_def, jointCausalProd_def, Fin.prod_univ_castSucc]
  congr 1

end CausalConditioning

section CausalMarkovChain

variable {Ω Y X Z Zhat : Type*} [MeasurableSpace Ω]
  [Fintype Y] [Fintype X] [Fintype Z] [Fintype Zhat]
  [MeasurableSpace Y] [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace Zhat]

/-- Causal communication chain conditions along $Y^n \to X^n \to Z^n \to \widehat{Z}^n$:
1. $I(Y^{k+1}; \widehat{Z}_k \mid X^{k+1}, \widehat{Z}^k) = 0$ (target sequence is screened off
   from the current received representation given the causal source history and past received
   representations),
2. $I(X^{k+1}; \widehat{Z}_k \mid Z^{k+1}, \widehat{Z}^k) = 0$ (source history is screened off
   from the current received representation given the causal transmitted representations and
   past received representations),
3. $I(Z^k; \widehat{Z}_k \mid Z_k, \widehat{Z}^k) = 0$ and
   $I(\widehat{Z}^k; \widehat{Z}_k \mid Z_k) = 0$
   (memoryless physical channel transition $P(\widehat{z}_k \mid z_k)$). -/
structure IsCausalCommChain
    (Y_seq : ℕ → Ω → Y) (X_seq : ℕ → Ω → X)
    (Z_seq : ℕ → Ω → Z) (Zhat_seq : ℕ → Ω → Zhat)
    (n : ℕ) (P : Measure Ω) : Prop where
  target_indep_rx_given_src : ∀ k < n,
    condMutualInfoRVReal (prefixTuple Y_seq (k + 1)) (Zhat_seq k)
      (fun ω ↦ (prefixTuple X_seq (k + 1) ω, prefixTuple Zhat_seq k ω)) P = 0
  src_indep_rx_given_tx : ∀ k < n,
    condMutualInfoRVReal (prefixTuple X_seq (k + 1)) (Zhat_seq k)
      (fun ω ↦ (prefixTuple Z_seq (k + 1) ω, prefixTuple Zhat_seq k ω)) P = 0
  past_tx_indep_rx_given_curr_tx : ∀ k < n,
    condMutualInfoRVReal (prefixTuple Z_seq k) (Zhat_seq k)
      (fun ω ↦ (Z_seq k ω, prefixTuple Zhat_seq k ω)) P = 0
  past_rx_indep_rx_given_curr_tx : ∀ k < n,
    condMutualInfoRVReal (prefixTuple Zhat_seq k) (Zhat_seq k) (Z_seq k) P = 0

/-- Absence of causal feedback from past encodings $Z^j$ to current source sample $X_j$:
$\sum_{j=0}^{n-1} I(Z^j; X_j \mid X^j) = 0$. -/
def HasNoCausalFeedback
    (X_seq : ℕ → Ω → X) (Z_seq : ℕ → Ω → Z) (n : ℕ) (P : Measure Ω) : Prop :=
  ∀ j < n, condMutualInfoRVReal (prefixTuple Z_seq j) (X_seq j) (prefixTuple X_seq j) P = 0

/-- Definitional characterization of `HasNoCausalFeedback`. -/
lemma hasNoCausalFeedback_iff
    (X_seq : ℕ → Ω → X) (Z_seq : ℕ → Ω → Z) (n : ℕ) (P : Measure Ω) :
    HasNoCausalFeedback X_seq Z_seq n P ↔
      ∀ j < n,
        condMutualInfoRVReal (prefixTuple Z_seq j) (X_seq j) (prefixTuple X_seq j) P = 0 :=
  Iff.rfl

/-- Directed Information Bottleneck (DIB) minimization objective
$\mathcal{L}_{\mathrm{DIB}} = -I(Y^n \to \widehat{Z}^n) + \beta I(X^n \to \widehat{Z}^n)$. -/
@[expose] def dibObjective
    (Y_seq : ℕ → Ω → Y) (X_seq : ℕ → Ω → X) (Zhat_seq : ℕ → Ω → Zhat)
    (n : ℕ) (β : ℝ) (P : Measure Ω) : ℝ :=
  -directedInfoRVReal Y_seq Zhat_seq n P + β * directedInfoRVReal X_seq Zhat_seq n P

/-- Definitional unfolding of `dibObjective`. -/
lemma dibObjective_def
    (Y_seq : ℕ → Ω → Y) (X_seq : ℕ → Ω → X) (Zhat_seq : ℕ → Ω → Zhat)
    (n : ℕ) (β : ℝ) (P : Measure Ω) :
    dibObjective Y_seq X_seq Zhat_seq n β P =
      -directedInfoRVReal Y_seq Zhat_seq n P + β * directedInfoRVReal X_seq Zhat_seq n P := rfl

/-- Time-normalized Directed Information Bottleneck maximization reward
$\frac{1}{n}\bigl[I(Y^n \to \widehat{Z}^n) - \beta I(X^n \to \widehat{Z}^n)\bigr]$. -/
@[expose] def dibNormalizedReward
    (Y_seq : ℕ → Ω → Y) (X_seq : ℕ → Ω → X) (Zhat_seq : ℕ → Ω → Zhat)
    (n : ℕ) (β : ℝ) (P : Measure Ω) : ℝ :=
  (directedInfoRVReal Y_seq Zhat_seq n P - β * directedInfoRVReal X_seq Zhat_seq n P) / (n : ℝ)

/-- Definitional unfolding of `dibNormalizedReward`. -/
lemma dibNormalizedReward_def
    (Y_seq : ℕ → Ω → Y) (X_seq : ℕ → Ω → X) (Zhat_seq : ℕ → Ω → Zhat)
    (n : ℕ) (β : ℝ) (P : Measure Ω) :
    dibNormalizedReward Y_seq X_seq Zhat_seq n β P =
      (directedInfoRVReal Y_seq Zhat_seq n P - β * directedInfoRVReal X_seq Zhat_seq n P) /
        (n : ℝ) := rfl

end CausalMarkovChain

section VariationalObjectives

/-- Variational Directed Information Bottleneck (VDIB) upper-bound objective
$\mathcal{L}_{\mathrm{VDIB}} = \sum_{k=0}^{n-1}
  \Bigl(\mathbb{E}[-\log \mathcal{B}_\phi(Y_k \mid \widehat{Z}^{k+1})] +
  \beta\, \mathbb{E}\Bigl[\log \frac{\mathcal{A}_\theta(\widehat{Z}_k \mid X^{k+1}, \widehat{Z}^k)}
  {r_\psi(\widehat{Z}_k \mid \widehat{Z}^k)}\Bigr]\Bigr)$. -/
@[expose] def vdibObjective {Ω Y X Zhat : Type*} [MeasurableSpace Ω]
    (Y_seq : ℕ → Ω → Y) (X_seq : ℕ → Ω → X) (Zhat_seq : ℕ → Ω → Zhat)
    (encA : ∀ k : ℕ, (Fin (k + 1) → X) → (Fin k → Zhat) → Zhat → ℝ)
    (decB : ∀ k : ℕ, (Fin (k + 1) → Zhat) → Y → ℝ)
    (priorR : ∀ k : ℕ, (Fin k → Zhat) → Zhat → ℝ)
    (n : ℕ) (β : ℝ) (P : Measure Ω) : ℝ :=
  ∑ k ∈ Finset.range n,
    (∫ ω, -Real.log (decB k (prefixTuple Zhat_seq (k + 1) ω) (Y_seq k ω)) ∂P +
      β * ∫ ω, Real.log
        (encA k (prefixTuple X_seq (k + 1) ω) (prefixTuple Zhat_seq k ω) (Zhat_seq k ω) /
          priorR k (prefixTuple Zhat_seq k ω) (Zhat_seq k ω)) ∂P)

/-- Definitional unfolding of `vdibObjective`. -/
lemma vdibObjective_def {Ω Y X Zhat : Type*} [MeasurableSpace Ω]
    (Y_seq : ℕ → Ω → Y) (X_seq : ℕ → Ω → X) (Zhat_seq : ℕ → Ω → Zhat)
    (encA : ∀ k : ℕ, (Fin (k + 1) → X) → (Fin k → Zhat) → Zhat → ℝ)
    (decB : ∀ k : ℕ, (Fin (k + 1) → Zhat) → Y → ℝ)
    (priorR : ∀ k : ℕ, (Fin k → Zhat) → Zhat → ℝ)
    (n : ℕ) (β : ℝ) (P : Measure Ω) :
    vdibObjective Y_seq X_seq Zhat_seq encA decB priorR n β P =
      ∑ k ∈ Finset.range n,
        (∫ ω, -Real.log (decB k (prefixTuple Zhat_seq (k + 1) ω) (Y_seq k ω)) ∂P +
          β * ∫ ω, Real.log
            (encA k (prefixTuple X_seq (k + 1) ω) (prefixTuple Zhat_seq k ω) (Zhat_seq k ω) /
              priorR k (prefixTuple Zhat_seq k ω) (Zhat_seq k ω)) ∂P) := rfl

/-- Monte Carlo empirical estimator of $\mathcal{L}_{\mathrm{VDIB}}$ over `N` data-target
sequences and `M` channel-encoding samples per sequence. -/
@[expose] def vdibMonteCarloEstimator {Y X Zhat : Type*} {N M : ℕ}
    (xSample : Fin N → ℕ → X) (ySample : Fin N → ℕ → Y)
    (zhatSample : Fin N → Fin M → ℕ → Zhat)
    (encA : ∀ k : ℕ, (Fin (k + 1) → X) → (Fin k → Zhat) → Zhat → ℝ)
    (decB : ∀ k : ℕ, (Fin (k + 1) → Zhat) → Y → ℝ)
    (priorR : ∀ k : ℕ, (Fin k → Zhat) → Zhat → ℝ)
    (n : ℕ) (β : ℝ) : ℝ :=
  ((N : ℝ) * (M : ℝ))⁻¹ *
    ∑ k ∈ Finset.range n, ∑ i : Fin N, ∑ j : Fin M,
      (-Real.log (decB k (fun t : Fin (k + 1) ↦ zhatSample i j t.1) (ySample i k)) +
        β * Real.log
          (encA k (fun t : Fin (k + 1) ↦ xSample i t.1)
            (fun t : Fin k ↦ zhatSample i j t.1) (zhatSample i j k) /
            priorR k (fun t : Fin k ↦ zhatSample i j t.1) (zhatSample i j k)))

/-- Definitional unfolding of `vdibMonteCarloEstimator`. -/
lemma vdibMonteCarloEstimator_def {Y X Zhat : Type*} {N M : ℕ}
    (xSample : Fin N → ℕ → X) (ySample : Fin N → ℕ → Y)
    (zhatSample : Fin N → Fin M → ℕ → Zhat)
    (encA : ∀ k : ℕ, (Fin (k + 1) → X) → (Fin k → Zhat) → Zhat → ℝ)
    (decB : ∀ k : ℕ, (Fin (k + 1) → Zhat) → Y → ℝ)
    (priorR : ∀ k : ℕ, (Fin k → Zhat) → Zhat → ℝ)
    (n : ℕ) (β : ℝ) :
    vdibMonteCarloEstimator xSample ySample zhatSample encA decB priorR n β =
      ((N : ℝ) * (M : ℝ))⁻¹ *
        ∑ k ∈ Finset.range n, ∑ i : Fin N, ∑ j : Fin M,
          (-Real.log (decB k (fun t : Fin (k + 1) ↦ zhatSample i j t.1) (ySample i k)) +
            β * Real.log
              (encA k (fun t : Fin (k + 1) ↦ xSample i t.1)
                (fun t : Fin k ↦ zhatSample i j t.1) (zhatSample i j k) /
                priorR k (fun t : Fin k ↦ zhatSample i j t.1) (zhatSample i j k))) := rfl

end VariationalObjectives

section StateSpaceRecurrence

variable {d m p : ℕ}

/-- Linear state-space memory recurrence $m_0 = 0$, $m_{k+1} = A m_k + B u_k$ used by the
Mamba-based temporal encoder and decoder. -/
@[expose] def ssmMemoryUpdate
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin m) ℝ)
    (u : ℕ → Fin m → ℝ) : ℕ → (Fin d → ℝ)
  | 0 => 0
  | k + 1 => A.mulVec (ssmMemoryUpdate A B u k) + B.mulVec (u k)

/-- Initial semantic memory vanishes: `ssmMemoryUpdate A B u 0 = 0`. -/
@[simp, grind =] theorem ssmMemoryUpdate_zero
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin m) ℝ)
    (u : ℕ → Fin m → ℝ) :
    ssmMemoryUpdate A B u 0 = 0 := rfl

/-- Step recurrence for `ssmMemoryUpdate`. -/
@[simp, grind =] theorem ssmMemoryUpdate_succ
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin m) ℝ)
    (u : ℕ → Fin m → ℝ) (k : ℕ) :
    ssmMemoryUpdate A B u (k + 1) =
      A.mulVec (ssmMemoryUpdate A B u k) + B.mulVec (u k) := rfl

/-- Linear state-space readout $\Delta s_k = C m_{k+1}$ (or $\widehat{y}_k = C_r m_{k+1}^r$). -/
@[expose] def ssmOutput
    (C : Matrix (Fin p) (Fin d) ℝ) (mSeq : ℕ → Fin d → ℝ) (k : ℕ) : Fin p → ℝ :=
  C.mulVec (mSeq (k + 1))

/-- Definitional unfolding of `ssmOutput`. -/
lemma ssmOutput_def
    (C : Matrix (Fin p) (Fin d) ℝ) (mSeq : ℕ → Fin d → ℝ) (k : ℕ) :
    ssmOutput C mSeq k = C.mulVec (mSeq (k + 1)) := rfl

end StateSpaceRecurrence

end Papers.arxiv_2610_16328
