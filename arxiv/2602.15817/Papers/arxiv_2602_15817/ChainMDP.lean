module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oswin So, Eric Yang Yu, Songyuan Zhang,
   Matthew Cleaveland, Mitchell Black, Chuchu Fan, "Solving Parameter-Robust Avoid Problems with
   Unknown Feasibility using Reinforcement Learning", arXiv:2602.15817 (v1),
   https://arxiv.org/abs/2602.15817. Original paper copyright (c) 2026 the author(s) and
   (c) 2025 Massachusetts Institute of Technology (see camera.tex),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors or copyright holders is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Chain MDP REINFORCE Analysis and Multi-Chain Variance Reduction

Formalizes the single-chain and multi-chain Markov decision process analysis from Appendix B
(`subtex/chains.tex`, `\label{app:chain_example}`) and Figures
`complex/single_chain/single_chain_main.pdf`, `complex/multi_chain/multi_chain_main.pdf`, and
`f/reinforce_variance.pdf` of `arXiv:2602.15817v1`, under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2602.15817».ChainAction`, `Papers.«arxiv-2602.15817».chainPolicyProb`,
  `Papers.«arxiv-2602.15817».chainStepReward`: binary actions, policy probabilities, and step
  rewards of the $H$-state chain MDP.
- `Papers.«arxiv-2602.15817».chainStopProb`, `Papers.«arxiv-2602.15817».chainStopPMF`:
  stopping-time distribution on `Fin H` as a canonical Mathlib `PMF`.
- `Papers.«arxiv-2602.15817».scoreRight`, `Papers.«arxiv-2602.15817».scoreLeft`,
  `Papers.«arxiv-2602.15817».chainReturnToGo`, `Papers.«arxiv-2602.15817».chainGradRaw`,
  `Papers.«arxiv-2602.15817».chainGradClosed`,
  `Papers.«arxiv-2602.15817».chainGradRaw_eq_closedForm`: score functions, discounted
  returns-to-go, trajectory REINFORCE gradient sum, and its closed geometric-series evaluation.
- `Papers.«arxiv-2602.15817».chainValue`, `Papers.«arxiv-2602.15817».chainGradMean`,
  `Papers.«arxiv-2602.15817».chainGradMean_two`,
  `Papers.«arxiv-2602.15817».chainGradMean_gamma_one`,
  `Papers.«arxiv-2602.15817».chainGradDiscounted`,
  `Papers.«arxiv-2602.15817».chainGradDiscounted_mean_eq_deriv`: value function, expected
  REINFORCE gradient, unbiasedness at $H = 2$ and $\gamma = 1$, and exact policy gradient theorem.
- `Papers.«arxiv-2602.15817».chainGradVar`, `Papers.«arxiv-2602.15817».chainGradVarTruncated`,
  `Papers.«arxiv-2602.15817».chainGradVar_sub_truncated_eq`,
  `Papers.«arxiv-2602.15817».exists_chainGradVar_ne_truncated`: true gradient variance, truncated
  variance formula, exact discrepancy identity, and explicit counterexample.
- `Papers.«arxiv-2602.15817».multiChainUniformPMF`, `Papers.«arxiv-2602.15817».multiChainVarPMF`,
  `Papers.«arxiv-2602.15817».multiChainAlloc`, `Papers.«arxiv-2602.15817».multiChainVar_equalized`,
  `Papers.«arxiv-2602.15817».multiChainVar_lt_worst`,
  `Papers.«arxiv-2602.15817».multiChainWitness_reduction`: multi-chain variance-proportional
  sampling, budget conservation, variance equalization, strict worst-case variance reduction, and
  concrete witness for $P = 2$, $H = [2, 4]$, $\pi = 1/2$, $\gamma = 99/100$.

## Source correspondence

- `subtex/chains.tex` (`\label{app:chain_example}`):
  - Single-chain MDP, stopping distribution, and Figure `\label{fig:app:single_chain}`:
    `ChainAction`, `chainStopProb`, `sum_chainStopProb`, `chainStopPMF`.
  - Score terms, returns-to-go, and trajectory gradient $g(T)$:
    `scoreRight`, `scoreLeft`, `chainReturnToGo`, `chainGradRaw`, `chainGradClosed`,
    `chainGradRaw_eq_closedForm`.
  - Expectation $\mathbb{E}[g(T)]$, variance, and Figure `\label{fig:app:reinforce_variance}`:
    `chainGradMean`, `chainGradMean_eq_sum_closed`, `chainGradMean_two`, `chainGradVar`,
    `chainGradVar_pos`, `chainGradVar_two_half_ninetyNine`.
  - Multi-chain MDP and Figure `\label{fig:app:multi_chain}`:
    `multiChainUniformPMF`, `multiChainVarPMF`, `multiChainAlloc`, `sum_multiChainAlloc`,
    `multiChainVar_equalized`, `multiChainVar_le_worst`, `multiChainVar_lt_worst`,
    `multiChainWitness_reduction`.

## Formalization notes

- In `arXiv:2602.15817v1` (`subtex/chains.tex`, `\label{app:chain_example}`), the variance
  equation sums only over $1 \le t \le H - 1$ and omits the $t = H$ terminal-state event
  $T = H$ (which has probability $\pi^{H-1}$ and gradient $g(H) = 0$). The true variance exceeds
  the truncated sum by $\pi^{H-1} (\mathbb{E}[g(T)])^2$ (`chainGradVar_sub_truncated_eq`). At
  $H = 2, \pi = 1/2, \gamma = 99/100$, the true variance is $1$ (matching Figure
  `f/reinforce_variance.pdf`), whereas the truncated formula gives $1/2$
  (`exists_chainGradVar_ne_truncated`).
- Typographic notes in `subtex/chains.tex` of `arXiv:2602.15817v1`: the score identities write
  $\phi$ for $\pi$; the caption/prose for Figure `f/reinforce_variance.pdf` states that variance
  increases with $H$ for $\pi = 0.5, \gamma = 0.99$, whereas it dips from $1$ at $H = 2$ to
  $39603/40000$ at $H = 3$ before increasing (`chainGradVar_three_lt_two`,
  `chainGradVar_two_lt_four`); and Figure `complex/multi_chain/multi_chain_main.pdf` prints
  terminal state subscript $H_1$ across all $P$ chains rather than $H_i$.
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2602_15817

/-! ### Single-Chain MDP Actions, Rewards, and Stopping-Time Distribution -/

/-- Binary actions at non-terminal states of the chain MDP: `left` ($a_L$) terminates with reward
$-1$, and `right` ($a_R$) advances with reward $0$. -/
inductive ChainAction : Type
  | left
  | right
  deriving DecidableEq

/-- Stochastic policy probability $\pi(a \mid s_i)$ taking `right` with probability $\pi$ and
`left` with probability $1 - \pi$. -/
noncomputable def chainPolicyProb (π : ℝ) : ChainAction → ℝ
  | .left => 1 - π
  | .right => π

lemma chainPolicyProb_def (π : ℝ) (a : ChainAction) :
    chainPolicyProb π a = match a with | .left => 1 - π | .right => π := rfl

@[simp, grind =] lemma chainPolicyProb_left (π : ℝ) : chainPolicyProb π .left = 1 - π := rfl
@[simp, grind =] lemma chainPolicyProb_right (π : ℝ) : chainPolicyProb π .right = π := rfl

/-- The two action probabilities sum to $1$. -/
lemma chainPolicyProb_add (π : ℝ) :
    chainPolicyProb π .left + chainPolicyProb π .right = 1 := by simp [chainPolicyProb]

/-- One-step reward of the $H$-state chain MDP at state `s : Fin H` and action `a`. -/
noncomputable def chainStepReward (H : ℕ) (s : Fin H) (a : ChainAction) : ℝ :=
  if s.val + 1 < H then match a with | .left => -1 | .right => 0 else 0

lemma chainStepReward_def (H : ℕ) (s : Fin H) (a : ChainAction) :
    chainStepReward H s a =
      if s.val + 1 < H then (match a with | .left => -1 | .right => 0) else 0 := rfl

/-- Stopping-time probability $P(T = t.\mathrm{val} + 1)$ on `Fin H`: $\pi^{t}(1 - \pi)$ when
$t.\mathrm{val} + 1 < H$ and $\pi^{H - 1}$ when $t.\mathrm{val} + 1 = H$. -/
noncomputable def chainStopProb (H : ℕ) (π : ℝ) (t : Fin H) : ℝ :=
  if t.val + 1 < H then π ^ t.val * (1 - π) else π ^ (H - 1)

lemma chainStopProb_def (H : ℕ) (π : ℝ) (t : Fin H) :
    chainStopProb H π t =
      if t.val + 1 < H then π ^ t.val * (1 - π) else π ^ (H - 1) := rfl

/-- Stopping probability at an action-$a_L$ termination step $t.\mathrm{val} + 1 < H$. -/
lemma chainStopProb_lt {H : ℕ} {π : ℝ} {t : Fin H} (ht : t.val + 1 < H) :
    chainStopProb H π t = π ^ t.val * (1 - π) := by simp [chainStopProb_def, ht]

/-- Stopping probability at the terminal step $t.\mathrm{val} + 1 = H$. -/
lemma chainStopProb_last {H : ℕ} {π : ℝ} {t : Fin H} (ht : t.val + 1 = H) :
    chainStopProb H π t = π ^ (H - 1) := by simp [chainStopProb_def, ht]

/-- Stopping probabilities are nonnegative for $\pi \in [0, 1]$. -/
lemma chainStopProb_nonneg (H : ℕ) (π : ℝ) (hπ₀ : 0 ≤ π) (hπ₁ : π ≤ 1) (t : Fin H) :
    0 ≤ chainStopProb H π t := by
  rw [chainStopProb_def]; split_ifs
  · exact mul_nonneg (pow_nonneg hπ₀ _) (sub_nonneg.mpr hπ₁)
  · exact pow_nonneg hπ₀ _

/-- Stopping probabilities are strictly positive for $\pi \in (0, 1)$. -/
lemma chainStopProb_pos (H : ℕ) (π : ℝ) (hπ₀ : 0 < π) (hπ₁ : π < 1) (t : Fin H) :
    0 < chainStopProb H π t := by
  rw [chainStopProb_def]; split_ifs
  · exact mul_pos (pow_pos hπ₀ _) (sub_pos.mpr hπ₁)
  · exact pow_pos hπ₀ _

/-- For every horizon $H \ge 1$ and $\pi \in \mathbb{R}$, `chainStopProb` sums to $1$. -/
theorem sum_chainStopProb (H : ℕ) (π : ℝ) (hH : 1 ≤ H) :
    ∑ t : Fin H, chainStopProb H π t = 1 := by
  cases H with
  | zero => omega
  | succ m =>
    rw [Fin.sum_univ_castSucc]
    have hcast : ∀ i : Fin m,
        chainStopProb (m + 1) π i.castSucc = π ^ i.val - π ^ (i.val + 1) := by
      intro i; rw [chainStopProb_lt (by simp [Fin.val_castSucc])]; simp [Fin.val_castSucc]; ring
    have hlast : chainStopProb (m + 1) π (Fin.last m) = π ^ m := by
      rw [chainStopProb_last (by simp)]; simp
    simp_rw [hcast, hlast]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ π ^ k - π ^ (k + 1)) m,
      Finset.sum_range_sub' (fun k ↦ π ^ k) m]
    simp

/-- Canonical Mathlib `PMF (Fin H)` for the stopping-time distribution $T$ on $\{1, \dots, H\}$.
-/
noncomputable def chainStopPMF (H : ℕ) (π : ℝ) (hH : 1 ≤ H) (hπ₀ : 0 ≤ π) (hπ₁ : π ≤ 1) :
    PMF (Fin H) :=
  PMF.ofFintype (fun t : Fin H ↦ ENNReal.ofReal (chainStopProb H π t)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun t _ ↦ chainStopProb_nonneg H π hπ₀ hπ₁ t),
      sum_chainStopProb H π hH, ENNReal.ofReal_one]

lemma chainStopPMF_apply (H : ℕ) (π : ℝ) (hH : 1 ≤ H) (hπ₀ : 0 ≤ π) (hπ₁ : π ≤ 1)
    (t : Fin H) :
    chainStopPMF H π hH hπ₀ hπ₁ t = ENNReal.ofReal (chainStopProb H π t) := rfl

/-- Real-valued probability mass `(chainStopPMF ... t).toReal` equals `chainStopProb H π t`. -/
@[simp, grind =]
theorem toReal_chainStopPMF (H : ℕ) (π : ℝ) (hH : 1 ≤ H) (hπ₀ : 0 ≤ π) (hπ₁ : π ≤ 1)
    (t : Fin H) :
    (chainStopPMF H π hH hπ₀ hπ₁ t).toReal = chainStopProb H π t := by
  rw [chainStopPMF_apply, ENNReal.toReal_ofReal (chainStopProb_nonneg H π hπ₀ hπ₁ t)]

/-- Every stopping time $t \in \mathrm{Fin}\,H$ has strictly positive mass when $\pi \in (0, 1)$.
-/
theorem chainStopPMF_pos (H : ℕ) (π : ℝ) (hH : 1 ≤ H) (hπ₀ : 0 < π) (hπ₁ : π < 1)
    (t : Fin H) :
    0 < chainStopPMF H π hH hπ₀.le hπ₁.le t := by
  rw [chainStopPMF_apply, ENNReal.ofReal_pos]; exact chainStopProb_pos H π hπ₀ hπ₁ t

private lemma sum_fin_chainStopPMF (H : ℕ) (π : ℝ) (hH : 1 ≤ H) (hπ₀ : 0 ≤ π) (hπ₁ : π ≤ 1)
    (f : Fin H → ℝ) :
    ∑ t : Fin H, (chainStopPMF H π hH hπ₀ hπ₁ t).toReal * f t =
      (∑ i : Fin (H - 1), π ^ i.val * (1 - π) * f ⟨i.val, by omega⟩) +
        π ^ (H - 1) * f ⟨H - 1, by omega⟩ := by
  cases H with
  | zero => omega
  | succ m =>
    rw [Fin.sum_univ_castSucc]
    have hcast : ∀ i : Fin m,
        (chainStopPMF (m + 1) π hH hπ₀ hπ₁ i.castSucc).toReal * f i.castSucc =
          π ^ i.val * (1 - π) * f ⟨i.val, by omega⟩ := by
      intro i; rw [toReal_chainStopPMF, chainStopProb_lt (by simp [Fin.val_castSucc])]; rfl
    have hlast :
        (chainStopPMF (m + 1) π hH hπ₀ hπ₁ (Fin.last m)).toReal * f (Fin.last m) =
          π ^ m * f ⟨m, by omega⟩ := by
      rw [toReal_chainStopPMF, chainStopProb_last (by simp)]; rfl
    simp_rw [hcast, hlast]; rfl

/-! ### Score Functions, Return-to-Go, and Trajectory REINFORCE Gradient -/

/-- Score function $\nabla_\pi \log \pi(a_R) = 1 / \pi$ for action `right`. -/
noncomputable def scoreRight (π : ℝ) : ℝ := 1 / π

lemma scoreRight_def (π : ℝ) : scoreRight π = 1 / π := rfl

/-- Score function $\nabla_\pi \log \pi(a_L) = -1 / (1 - \pi)$ for action `left`. -/
noncomputable def scoreLeft (π : ℝ) : ℝ := -1 / (1 - π)

lemma scoreLeft_def (π : ℝ) : scoreLeft π = -1 / (1 - π) := rfl

private lemma hasDerivAt_one_sub (π : ℝ) : HasDerivAt (fun p : ℝ ↦ 1 - p) (-1) π := by
  simpa using (hasDerivAt_id π).const_sub (1 : ℝ)

/-- Derivative verification: $\frac{\mathrm{d}}{\mathrm{d}\pi} \log \pi(a_R) = 1 / \pi$ for
$\pi > 0$. -/
theorem hasDerivAt_log_chainPolicyProb_right {π : ℝ} (hπ : 0 < π) :
    HasDerivAt (fun p ↦ Real.log (chainPolicyProb p .right)) (scoreRight π) π := by
  simpa [chainPolicyProb_right, scoreRight_def] using Real.hasDerivAt_log hπ.ne'

/-- Derivative verification: $\frac{\mathrm{d}}{\mathrm{d}\pi} \log \pi(a_L) = -1 / (1 - \pi)$
for $\pi < 1$. -/
theorem hasDerivAt_log_chainPolicyProb_left {π : ℝ} (hπ : π < 1) :
    HasDerivAt (fun p ↦ Real.log (chainPolicyProb p .left)) (scoreLeft π) π := by
  have hlog := HasDerivAt.log (hasDerivAt_one_sub π) (sub_ne_zero.mpr hπ.ne')
  simp only [chainPolicyProb_left]
  convert hlog using 1
  rw [scoreLeft_def]

/-- Discounted return-to-go $R_{\ge k+1}$ at $0$-indexed step `k` conditioned on stopping time
`T : Fin H`: $-\gamma^{T.\mathrm{val} - k}$ for $k < T.\mathrm{val}$, $-1$ for $k = T.\mathrm{val}$
(when $T.\mathrm{val} + 1 < H$), and $0$ otherwise. -/
noncomputable def chainReturnToGo (H : ℕ) (γ : ℝ) (T : Fin H) (k : ℕ) : ℝ :=
  if T.val + 1 < H then
    if k < T.val then -(γ ^ (T.val - k)) else if k = T.val then -1 else 0
  else 0

lemma chainReturnToGo_def (H : ℕ) (γ : ℝ) (T : Fin H) (k : ℕ) :
    chainReturnToGo H γ T k =
      if T.val + 1 < H then
        if k < T.val then -(γ ^ (T.val - k)) else if k = T.val then -1 else 0
      else 0 := rfl

/-- For any active step `k ≤ T.val` when $T.\mathrm{val} + 1 < H$, `chainReturnToGo` equals the
$\gamma$-discounted sum of step rewards `chainStepReward`. -/
theorem chainReturnToGo_eq_discounted_sum {H : ℕ} (γ : ℝ) {T : Fin H}
    (hT : T.val + 1 < H) {k : ℕ} (hk : k ≤ T.val) :
    chainReturnToGo H γ T k =
      ∑ j ∈ Finset.Icc k T.val,
        γ ^ (j - k) *
          (if hj : j < T.val then chainStepReward H ⟨j, by omega⟩ .right
           else chainStepReward H T .left) := by
  have hsplit : Finset.Icc k T.val = insert T.val (Finset.Ico k T.val) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  have hzero : ∀ j ∈ Finset.Ico k T.val,
      γ ^ (j - k) *
        (if hj : j < T.val then chainStepReward H ⟨j, by omega⟩ .right
         else chainStepReward H T .left) = 0 := by
    intro j hj; have hjlt : j < T.val := (Finset.mem_Ico.mp hj).2
    simp [hjlt, chainStepReward_def, show j + 1 < H by omega]
  rw [Finset.sum_eq_zero hzero, add_zero]
  simp only [lt_irrefl, ↓reduceDIte, chainStepReward_def, hT, ↓reduceIte, chainReturnToGo_def]
  rcases eq_or_lt_of_le hk with hkeq | hklt
  · simp [hkeq]
  · simp [hklt]

/-- Trajectory REINFORCE gradient $g(T)$ computed from the score sum
$\sum_{k=0}^{T.\mathrm{val}} \nabla_\pi \log \pi(a_k \mid s_k) R_{\ge k+1}$ for
$T.\mathrm{val} + 1 < H$, and $0$ at $T.\mathrm{val} + 1 = H$. -/
noncomputable def chainGradRaw (H : ℕ) (π γ : ℝ) (T : Fin H) : ℝ :=
  if T.val + 1 < H then
    ∑ k ∈ Finset.range (T.val + 1),
      (if k < T.val then scoreRight π else scoreLeft π) * chainReturnToGo H γ T k
  else 0

lemma chainGradRaw_def (H : ℕ) (π γ : ℝ) (T : Fin H) :
    chainGradRaw H π γ T =
      if T.val + 1 < H then
        ∑ k ∈ Finset.range (T.val + 1),
          (if k < T.val then scoreRight π else scoreLeft π) * chainReturnToGo H γ T k
      else 0 := rfl

/-- Closed-form REINFORCE gradient formula for stopping time $t \in \{1, \dots, H - 1\}$ when
$\gamma \neq 1$. -/
noncomputable def chainGradClosed (π γ : ℝ) (t : ℕ) : ℝ :=
  -(1 / π) * ((γ - γ ^ t) / (1 - γ)) + 1 / (1 - π)

lemma chainGradClosed_def (π γ : ℝ) (t : ℕ) :
    chainGradClosed π γ t = -(1 / π) * ((γ - γ ^ t) / (1 - γ)) + 1 / (1 - π) := rfl

@[simp, grind =]
lemma chainGradClosed_one (π γ : ℝ) : chainGradClosed π γ 1 = 1 / (1 - π) := by
  simp [chainGradClosed_def]

private lemma one_sub_mul_geom_sum (γ : ℝ) (n : ℕ) :
    (1 - γ) * ∑ k ∈ Finset.range n, γ ^ k = 1 - γ ^ n := by
  rw [Finset.mul_sum]
  have hterm : ∀ k ∈ Finset.range n, (1 - γ) * γ ^ k = γ ^ k - γ ^ (k + 1) := by
    intro k _; rw [pow_succ']; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub' (fun k ↦ γ ^ k) n]; simp

private lemma sum_range_pow_sub (γ : ℝ) (n : ℕ) (hγ : γ ≠ 1) :
    ∑ k ∈ Finset.range n, γ ^ (n - k) = (γ - γ ^ (n + 1)) / (1 - γ) := by
  have hcongr : ∑ k ∈ Finset.range n, γ ^ (n - k) =
      ∑ k ∈ Finset.range n, γ ^ (n - 1 - k + 1) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [show n - 1 - k + 1 = n - k by have := Finset.mem_range.mp hk; omega]
  rw [hcongr, Finset.sum_range_reflect (fun j ↦ γ ^ (j + 1)) n]
  have hfactor : ∑ k ∈ Finset.range n, γ ^ (k + 1) = γ * ∑ k ∈ Finset.range n, γ ^ k := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ']
  rw [hfactor]
  apply eq_div_of_mul_eq (sub_ne_zero.mpr hγ.symm)
  calc
    γ * (∑ k ∈ Finset.range n, γ ^ k) * (1 - γ)
        = γ * ((1 - γ) * ∑ k ∈ Finset.range n, γ ^ k) := by ring
    _ = γ * (1 - γ ^ n) := by rw [one_sub_mul_geom_sum]
    _ = γ - γ ^ (n + 1) := by rw [pow_succ]; ring

/-- Closed-form evaluation of `chainGradRaw`: for $T.\mathrm{val} + 1 < H$ and $\gamma \neq 1$,
`chainGradRaw H π γ T` equals `-(1 / π) * ((γ - γ ^ (T.val + 1)) / (1 - γ)) + 1 / (1 - π)`
(reducing to $1 / (1 - \pi)$ at $T = 0$); at $T.\mathrm{val} + 1 = H$ it equals $0$. -/
theorem chainGradRaw_eq_closedForm (H : ℕ) (π γ : ℝ) (T : Fin H) (hγ : γ ≠ 1) :
    chainGradRaw H π γ T =
      if T.val + 1 < H then chainGradClosed π γ (T.val + 1) else 0 := by
  rw [chainGradRaw_def]
  split_ifs with hT
  · rw [Finset.sum_range_succ]
    have hhead : ∑ k ∈ Finset.range T.val,
        (if k < T.val then scoreRight π else scoreLeft π) * chainReturnToGo H γ T k =
        -(1 / π) * ∑ k ∈ Finset.range T.val, γ ^ (T.val - k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp [Finset.mem_range.mp hk, chainReturnToGo_def, hT, scoreRight_def]
    have htail :
        (if T.val < T.val then scoreRight π else scoreLeft π) *
          chainReturnToGo H γ T T.val = 1 / (1 - π) := by
      simp [chainReturnToGo_def, hT, scoreLeft_def]; ring
    rw [hhead, htail, sum_range_pow_sub γ T.val hγ, chainGradClosed_def]
  · rfl

/-- Specialization of `chainGradRaw_eq_closedForm` when $T.\mathrm{val} + 1 < H$. -/
theorem chainGradRaw_eq_closedForm_lt {H : ℕ} (π γ : ℝ) {T : Fin H}
    (hT : T.val + 1 < H) (hγ : γ ≠ 1) :
    chainGradRaw H π γ T = chainGradClosed π γ (T.val + 1) := by
  rw [chainGradRaw_eq_closedForm H π γ T hγ]; simp [hT]

/-- At stopping time $T = 0$ (immediate action $a_L$ at $s_1$, for $H \ge 2$), `chainGradRaw`
equals $1 / (1 - \pi)$ for every $\gamma \in \mathbb{R}$. -/
@[simp, grind =]
theorem chainGradRaw_zero (H : ℕ) (π γ : ℝ) (hH : 2 ≤ H) :
    chainGradRaw H π γ ⟨0, by omega⟩ = 1 / (1 - π) := by
  rw [chainGradRaw_def]; simp [chainReturnToGo_def, show 1 < H by omega, scoreLeft_def]; ring

/-- At terminal stopping time $T = H - 1$ ($T.\mathrm{val} + 1 = H$), `chainGradRaw` vanishes. -/
@[simp, grind =]
theorem chainGradRaw_last (H : ℕ) (π γ : ℝ) (hH : 1 ≤ H) :
    chainGradRaw H π γ ⟨H - 1, by omega⟩ = 0 := by
  rw [chainGradRaw_def]; simp [show ¬ ((H - 1) + 1 < H) by omega]

/-! ### Value Function, Expected Gradient, Unbiasedness, and Exact Policy Gradient -/

/-- Discounted expected value $V^\pi(s_1) = -\sum_{t=0}^{H-2} \pi^t (1 - \pi) \gamma^t$. -/
noncomputable def chainValue (H : ℕ) (π γ : ℝ) : ℝ :=
  ∑ t ∈ Finset.range (H - 1), π ^ t * (1 - π) * (-γ ^ t)

lemma chainValue_def (H : ℕ) (π γ : ℝ) :
    chainValue H π γ = ∑ t ∈ Finset.range (H - 1), π ^ t * (1 - π) * (-γ ^ t) := rfl

/-- `chainValue` equals the expectation of $R_{\ge 1}$ under `chainStopPMF`. -/
theorem chainValue_eq_expectation (H : ℕ) (π γ : ℝ) (hH : 2 ≤ H) (hπ₀ : 0 ≤ π)
    (hπ₁ : π ≤ 1) :
    chainValue H π γ =
      ∑ T : Fin H,
        (chainStopPMF H π (by omega) hπ₀ hπ₁ T).toReal * chainReturnToGo H γ T 0 := by
  rw [sum_fin_chainStopPMF]
  have hlast : π ^ (H - 1) * chainReturnToGo H γ ⟨H - 1, by omega⟩ 0 = 0 := by
    simp [chainReturnToGo_def, show ¬ ((H - 1) + 1 < H) by omega]
  have hcast : ∀ i : Fin (H - 1),
      π ^ i.val * (1 - π) * chainReturnToGo H γ ⟨i.val, by omega⟩ 0 =
        π ^ i.val * (1 - π) * (-γ ^ i.val) := by
    intro i; have hi : i.val + 1 < H := by omega
    rw [chainReturnToGo_def]; simp only [hi, ↓reduceIte]
    rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
    · simp [hi0]
    · simp [hipos]
  simp_rw [hlast, add_zero, hcast]
  rw [Fin.sum_univ_eq_sum_range (fun t ↦ π ^ t * (1 - π) * (-γ ^ t)) (H - 1), chainValue_def]

/-- Exact derivative $\frac{\mathrm{d}}{\mathrm{d}\pi} V^\pi(s_1)$ for any $H \in \mathbb{N}$. -/
theorem hasDerivAt_chainValue (H : ℕ) (π γ : ℝ) :
    HasDerivAt (fun p ↦ chainValue H p γ)
      (∑ t ∈ Finset.range (H - 1),
        γ ^ t * (π ^ t - (t : ℝ) * π ^ (t - 1) * (1 - π))) π := by
  have hterm : ∀ t ∈ Finset.range (H - 1),
      HasDerivAt (fun p ↦ p ^ t * (1 - p) * (-γ ^ t))
        (γ ^ t * (π ^ t - (t : ℝ) * π ^ (t - 1) * (1 - π))) π := by
    intro t _
    convert ((hasDerivAt_pow t π).mul (hasDerivAt_one_sub π)).mul_const (-γ ^ t) using 1; ring
  simpa [chainValue_def] using HasDerivAt.fun_sum (u := Finset.range (H - 1))
    (A := fun t p ↦ p ^ t * (1 - p) * (-γ ^ t))
    (A' := fun t ↦ γ ^ t * (π ^ t - (t : ℝ) * π ^ (t - 1) * (1 - π))) hterm

/-- Expected single-trajectory REINFORCE gradient $\mathbb{E}_{T}[g(T)]$ over `chainStopPMF`. -/
noncomputable def chainGradMean (H : ℕ) (π γ : ℝ)
    (hH : 2 ≤ H) (hπ₀ : 0 < π) (hπ₁ : π < 1) : ℝ :=
  ∑ t : Fin H,
    (chainStopPMF H π (by omega) hπ₀.le hπ₁.le t).toReal * chainGradRaw H π γ t

lemma chainGradMean_def (H : ℕ) (π γ : ℝ)
    (hH : 2 ≤ H) (hπ₀ : 0 < π) (hπ₁ : π < 1) :
    chainGradMean H π γ hH hπ₀ hπ₁ =
      ∑ t : Fin H,
        (chainStopPMF H π (by omega) hπ₀.le hπ₁.le t).toReal * chainGradRaw H π γ t := rfl

/-- Since $g(H) = 0$ at the terminal state, `chainGradMean` reduces to `Fin (H - 1)`. -/
theorem chainGradMean_eq_sum_fin_raw (H : ℕ) (π γ : ℝ)
    (hH : 2 ≤ H) (hπ₀ : 0 < π) (hπ₁ : π < 1) :
    chainGradMean H π γ hH hπ₀ hπ₁ =
      ∑ t : Fin (H - 1),
        π ^ t.val * (1 - π) * chainGradRaw H π γ ⟨t.val, by omega⟩ := by
  rw [chainGradMean_def, sum_fin_chainStopPMF, chainGradRaw_last H π γ (by omega), mul_zero,
    add_zero]

/-- Expected gradient equals the closed-form expectation over $t = 1, \dots, H - 1$ when
$\gamma \neq 1$. -/
theorem chainGradMean_eq_sum_closed (H : ℕ) (π γ : ℝ)
    (hH : 2 ≤ H) (hπ₀ : 0 < π) (hπ₁ : π < 1) (hγ : γ ≠ 1) :
    chainGradMean H π γ hH hπ₀ hπ₁ =
      ∑ t ∈ Finset.range (H - 1), π ^ t * (1 - π) * chainGradClosed π γ (t + 1) := by
  rw [chainGradMean_eq_sum_fin_raw H π γ hH hπ₀ hπ₁]
  have hcast : ∀ t : Fin (H - 1),
      π ^ t.val * (1 - π) * chainGradRaw H π γ ⟨t.val, by omega⟩ =
        π ^ t.val * (1 - π) * chainGradClosed π γ (t.val + 1) :=
    fun t ↦ by rw [chainGradRaw_eq_closedForm_lt π γ (by dsimp; omega) hγ]
  simp_rw [hcast]
  exact Fin.sum_univ_eq_sum_range (fun t ↦ π ^ t * (1 - π) * chainGradClosed π γ (t + 1)) (H - 1)

/-- Closed-form expression for `chainGradMean` for every $H \ge 2$, $\pi \in (0, 1)$, and
$\gamma \neq 1$. -/
theorem chainGradMean_eq_closedForm (H : ℕ) (π γ : ℝ)
    (hH : 2 ≤ H) (hπ₀ : 0 < π) (hπ₁ : π < 1) (hγ : γ ≠ 1) :
    chainGradMean H π γ hH hπ₀ hπ₁ =
      ∑ k ∈ Finset.range (H - 1), π ^ k -
        ((1 - π) / (1 - γ)) *
          (γ * ∑ j ∈ Finset.range (H - 2), π ^ j -
            γ ^ 2 * ∑ j ∈ Finset.range (H - 2), (π * γ) ^ j) := by
  rw [chainGradMean_eq_sum_closed H π γ hH hπ₀ hπ₁ hγ]
  have h1π : 1 - π ≠ 0 := sub_ne_zero.mpr hπ₁.ne'
  have hsplit : ∀ t ∈ Finset.range (H - 1),
      π ^ t * (1 - π) * chainGradClosed π γ (t + 1) =
        π ^ t + π ^ t * (1 - π) * (-(1 / π) * ((γ - γ ^ (t + 1)) / (1 - γ))) := by
    intro t _; rw [chainGradClosed_def]
    calc π ^ t * (1 - π) * (-(1 / π) * ((γ - γ ^ (t + 1)) / (1 - γ)) + 1 / (1 - π))
        = π ^ t * ((1 - π) * (1 / (1 - π))) +
            π ^ t * (1 - π) * (-(1 / π) * ((γ - γ ^ (t + 1)) / (1 - γ))) := by ring
      _ = π ^ t + π ^ t * (1 - π) * (-(1 / π) * ((γ - γ ^ (t + 1)) / (1 - γ))) := by
            rw [mul_one_div_cancel h1π, mul_one]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  have htail : ∑ t ∈ Finset.range (H - 1),
        π ^ t * (1 - π) * (-(1 / π) * ((γ - γ ^ (t + 1)) / (1 - γ))) =
      -((1 - π) / (1 - γ)) *
        (γ * ∑ j ∈ Finset.range (H - 2), π ^ j -
          γ ^ 2 * ∑ j ∈ Finset.range (H - 2), (π * γ) ^ j) := by
    rw [show H - 1 = (H - 2) + 1 by omega, Finset.sum_range_succ']
    simp only [pow_zero, one_mul, zero_add, pow_one, sub_self, zero_div, mul_zero, add_zero]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    calc π ^ (j + 1) * (1 - π) * (-(1 / π) * ((γ - γ ^ (j + 1 + 1)) / (1 - γ)))
        = -((1 - π) / (1 - γ)) * (π ^ j * (π * (1 / π)) * (γ - γ ^ (j + 2))) := by
          rw [pow_succ]; ring
      _ = -((1 - π) / (1 - γ)) * (γ * π ^ j - γ ^ 2 * (π * γ) ^ j) := by
          rw [mul_one_div_cancel hπ₀.ne', mul_pow, pow_add γ j 2]; ring
  rw [htail]; ring

/-- At horizon $H = 2$, `chainGradMean` equals $1$ for every $\pi \in (0, 1)$ and $\gamma$. -/
@[simp, grind =]
theorem chainGradMean_two (π γ : ℝ) (hπ₀ : 0 < π) (hπ₁ : π < 1) :
    chainGradMean 2 π γ (by omega) hπ₀ hπ₁ = 1 := by
  rw [chainGradMean_eq_sum_fin_raw 2 π γ (by omega) hπ₀ hπ₁, Fin.sum_univ_one]
  change π ^ 0 * (1 - π) * chainGradRaw 2 π γ ⟨0, by omega⟩ = 1
  rw [chainGradRaw_zero 2 π γ (by omega), pow_zero, one_mul]
  exact mul_one_div_cancel (sub_ne_zero.mpr hπ₁.ne')

/-- At horizon $H = 2$, `chainGradRaw` is unbiased for $\frac{\mathrm{d}}{\mathrm{d}\pi}
V^\pi(s_1)$ for every $\pi \in (0, 1)$ and $\gamma \in \mathbb{R}$. -/
theorem chainGradMean_two_eq_deriv (π γ : ℝ) (hπ₀ : 0 < π) (hπ₁ : π < 1) :
    HasDerivAt (fun p ↦ chainValue 2 p γ)
      (chainGradMean 2 π γ (by omega) hπ₀ hπ₁) π := by
  rw [chainGradMean_two π γ hπ₀ hπ₁]; simpa using hasDerivAt_chainValue 2 π γ

/-- For $\gamma = 1$, `chainGradMean H π 1` equals $(H - 1) \pi^{H - 2}$ for every $H \ge 2$. -/
theorem chainGradMean_gamma_one (H : ℕ) (π : ℝ)
    (hH : 2 ≤ H) (hπ₀ : 0 < π) (hπ₁ : π < 1) :
    chainGradMean H π 1 hH hπ₀ hπ₁ = (H - 1 : ℝ) * π ^ (H - 2) := by
  rw [chainGradMean_eq_sum_fin_raw H π 1 hH hπ₀ hπ₁]
  have h1π : 1 - π ≠ 0 := sub_ne_zero.mpr hπ₁.ne'
  have hπne : π ≠ 0 := hπ₀.ne'
  let F : ℕ → ℝ := fun k ↦ if k = 0 then 0 else (k : ℝ) * π ^ (k - 1)
  have htele : ∀ t : Fin (H - 1),
      π ^ t.val * (1 - π) * chainGradRaw H π 1 ⟨t.val, by omega⟩ = F (t.val + 1) - F t.val := by
    intro t; have hlt : t.val + 1 < H := by omega
    have hgrad : chainGradRaw H π 1 ⟨t.val, by omega⟩ = -(t.val : ℝ) / π + 1 / (1 - π) := by
      rw [chainGradRaw_def]; simp only [hlt, ↓reduceIte, Finset.sum_range_succ]
      have hhead : ∑ k ∈ Finset.range t.val,
          (if k < t.val then scoreRight π else scoreLeft π) *
            chainReturnToGo H 1 ⟨t.val, by omega⟩ k = -(t.val : ℝ) / π := by
        have hcongr : ∀ k ∈ Finset.range t.val,
            (if k < t.val then scoreRight π else scoreLeft π) *
              chainReturnToGo H 1 ⟨t.val, by omega⟩ k = -(1 / π) := fun k hk ↦ by
          simp [Finset.mem_range.mp hk, chainReturnToGo_def, hlt, scoreRight_def]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      rw [hhead]; simp [chainReturnToGo_def, hlt, scoreLeft_def]; ring
    rw [hgrad]
    rcases Nat.eq_zero_or_pos t.val with ht0 | htpos
    · simp only [ht0, pow_zero, one_mul, Nat.cast_zero, neg_zero, zero_div, zero_add, F,
        one_ne_zero, ↓reduceIte, Nat.cast_one, tsub_self, mul_one, sub_zero]
      exact mul_one_div_cancel h1π
    · have hpow : π ^ t.val = π ^ (t.val - 1) * π := by
        conv_lhs => rw [← Nat.sub_add_cancel htpos, pow_succ]
      simp only [F, show t.val + 1 ≠ 0 by omega, ↓reduceIte, htpos.ne',
        Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      field_simp [h1π, hπne]; rw [hpow]; ring
  simp_rw [htele]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ F (k + 1) - F k) (H - 1),
    Finset.sum_range_sub F (H - 1)]
  simp only [F, show H - 1 ≠ 0 by omega, ↓reduceIte, sub_zero]
  rw [Nat.cast_sub (by omega), Nat.cast_one, show (H - 1) - 1 = H - 2 by omega]

/-- Unbiasedness of `chainGradRaw` for $\gamma = 1$ at every horizon $H \ge 2$. -/
theorem chainGradMean_gamma_one_eq_deriv (H : ℕ) (π : ℝ)
    (hH : 2 ≤ H) (hπ₀ : 0 < π) (hπ₁ : π < 1) :
    HasDerivAt (fun p ↦ chainValue H p 1)
      (chainGradMean H π 1 hH hπ₀ hπ₁) π := by
  rw [chainGradMean_gamma_one H π hH hπ₀ hπ₁]
  have hval : (fun p ↦ chainValue H p 1) = fun p ↦ p ^ (H - 1) - 1 := by
    ext p; rw [chainValue_def]
    have hcongr : ∀ t ∈ Finset.range (H - 1),
        p ^ t * (1 - p) * (-1 ^ t) = p ^ (t + 1) - p ^ t := fun t _ ↦ by
      rw [one_pow, pow_succ']; ring
    rw [Finset.sum_congr rfl hcongr, Finset.sum_range_sub (fun k ↦ p ^ k) (H - 1)]; simp
  rw [hval]
  convert (hasDerivAt_pow (H - 1) π).sub (hasDerivAt_const π (1 : ℝ)) using 1
  rw [Nat.cast_sub (by omega), Nat.cast_one, show (H - 1) - 1 = H - 2 by omega]; ring

/-- Discount-weighted policy gradient estimator
$\sum_{k=0}^{T.\mathrm{val}} \gamma^k \nabla_\pi \log \pi(a_k \mid s_k) R_{\ge k+1}$ for
$T.\mathrm{val} + 1 < H$ and $0$ at $T.\mathrm{val} + 1 = H$. -/
noncomputable def chainGradDiscounted (H : ℕ) (π γ : ℝ) (T : Fin H) : ℝ :=
  if T.val + 1 < H then
    ∑ k ∈ Finset.range (T.val + 1),
      γ ^ k * (if k < T.val then scoreRight π else scoreLeft π) * chainReturnToGo H γ T k
  else 0

lemma chainGradDiscounted_def (H : ℕ) (π γ : ℝ) (T : Fin H) :
    chainGradDiscounted H π γ T =
      if T.val + 1 < H then
        ∑ k ∈ Finset.range (T.val + 1),
          γ ^ k * (if k < T.val then scoreRight π else scoreLeft π) * chainReturnToGo H γ T k
      else 0 := rfl

/-- Exact policy-gradient theorem: the expectation of `chainGradDiscounted` under `chainStopPMF`
equals $\frac{\mathrm{d}}{\mathrm{d}\pi} V^\pi(s_1)$ for all $H \ge 2$, $\pi \in (0, 1)$, and
$\gamma \in \mathbb{R}$. -/
theorem chainGradDiscounted_mean_eq_deriv (H : ℕ) (π γ : ℝ)
    (hH : 2 ≤ H) (hπ₀ : 0 < π) (hπ₁ : π < 1) :
    HasDerivAt (fun p ↦ chainValue H p γ)
      (∑ T : Fin H,
        (chainStopPMF H π (by omega) hπ₀.le hπ₁.le T).toReal *
          chainGradDiscounted H π γ T) π := by
  rw [sum_fin_chainStopPMF]
  have hlast : π ^ (H - 1) * chainGradDiscounted H π γ ⟨H - 1, by omega⟩ = 0 := by
    simp [chainGradDiscounted, show ¬ ((H - 1) + 1 < H) by omega]
  have h1π : 1 - π ≠ 0 := sub_ne_zero.mpr hπ₁.ne'
  have hπne : π ≠ 0 := hπ₀.ne'
  have hcast : ∀ i : Fin (H - 1),
      π ^ i.val * (1 - π) * chainGradDiscounted H π γ ⟨i.val, by omega⟩ =
        γ ^ i.val * (π ^ i.val - (i.val : ℝ) * π ^ (i.val - 1) * (1 - π)) := by
    intro i; have hi : i.val + 1 < H := by omega
    rw [chainGradDiscounted]; simp only [hi, ↓reduceIte, Finset.sum_range_succ]
    have hhead : ∑ k ∈ Finset.range i.val,
        γ ^ k * (if k < i.val then scoreRight π else scoreLeft π) *
          chainReturnToGo H γ ⟨i.val, by omega⟩ k = -(i.val : ℝ) * γ ^ i.val / π := by
      have hcongr : ∀ k ∈ Finset.range i.val,
          γ ^ k * (if k < i.val then scoreRight π else scoreLeft π) *
            chainReturnToGo H γ ⟨i.val, by omega⟩ k = -(γ ^ i.val / π) := by
        intro k hk; have hklt : k < i.val := Finset.mem_range.mp hk
        simp only [hklt, ↓reduceIte, chainReturnToGo_def, hi, scoreRight_def]
        have hpow : γ ^ k * γ ^ (i.val - k) = γ ^ i.val := by
          rw [← pow_add, Nat.add_sub_cancel' hklt.le]
        calc γ ^ k * (1 / π) * -(γ ^ (i.val - k)) = -((γ ^ k * γ ^ (i.val - k)) / π) := by ring
          _ = -(γ ^ i.val / π) := by rw [hpow]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    rw [hhead]; simp only [lt_irrefl, ↓reduceIte, chainReturnToGo_def, hi, scoreLeft_def]
    rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
    · simp only [hi0, pow_zero, one_mul, Nat.cast_zero, neg_zero, zero_mul, zero_div, zero_add,
        tsub_zero]
      field_simp [h1π]
    · have hpow : π ^ i.val = π ^ (i.val - 1) * π := by
        conv_lhs => rw [← Nat.sub_add_cancel hipos, pow_succ]
      field_simp [h1π, hπne]; rw [hpow]; ring
  simp_rw [hlast, add_zero, hcast]
  rw [Fin.sum_univ_eq_sum_range
    (fun t ↦ γ ^ t * (π ^ t - (t : ℝ) * π ^ (t - 1) * (1 - π))) (H - 1)]
  exact hasDerivAt_chainValue H π γ

/-! ### True Variance, Truncated Variance, Discrepancy, and Counterexample -/

/-- True variance $\mathrm{Var}_{T}[g(T)]$ over all $t \in \mathrm{Fin}\,H$ (including $T = H$).
-/
noncomputable def chainGradVar (H : ℕ) (π γ : ℝ)
    (hH : 2 ≤ H) (hπ₀ : 0 < π) (hπ₁ : π < 1) : ℝ :=
  ∑ t : Fin H,
    (chainStopPMF H π (by omega) hπ₀.le hπ₁.le t).toReal *
      (chainGradRaw H π γ t - chainGradMean H π γ hH hπ₀ hπ₁) ^ 2

lemma chainGradVar_def (H : ℕ) (π γ : ℝ)
    (hH : 2 ≤ H) (hπ₀ : 0 < π) (hπ₁ : π < 1) :
    chainGradVar H π γ hH hπ₀ hπ₁ =
      ∑ t : Fin H,
        (chainStopPMF H π (by omega) hπ₀.le hπ₁.le t).toReal *
          (chainGradRaw H π γ t - chainGradMean H π γ hH hπ₀ hπ₁) ^ 2 := rfl

/-- The truncated variance formula summing only over $1 \le t \le H - 1$ and omitting the $T = H$
terminal-state event. -/
noncomputable def chainGradVarTruncated (H : ℕ) (π γ : ℝ)
    (hH : 2 ≤ H) (hπ₀ : 0 < π) (hπ₁ : π < 1) : ℝ :=
  ∑ t ∈ Finset.Ico 1 H,
    π ^ (t - 1) * (1 - π) *
      (chainGradClosed π γ t - chainGradMean H π γ hH hπ₀ hπ₁) ^ 2

lemma chainGradVarTruncated_def (H : ℕ) (π γ : ℝ)
    (hH : 2 ≤ H) (hπ₀ : 0 < π) (hπ₁ : π < 1) :
    chainGradVarTruncated H π γ hH hπ₀ hπ₁ =
      ∑ t ∈ Finset.Ico 1 H,
        π ^ (t - 1) * (1 - π) *
          (chainGradClosed π γ t - chainGradMean H π γ hH hπ₀ hπ₁) ^ 2 := rfl

/-- Exact discrepancy between the true REINFORCE gradient variance and the truncated formula
for every $H \ge 2$, $\pi \in (0, 1)$, and $\gamma \neq 1$:
$\mathrm{Var}[g(T)] - \mathrm{Var}_{\mathrm{trunc}}[g(T)] = \pi^{H-1} (\mathbb{E}[g(T)])^2$. -/
theorem chainGradVar_sub_truncated_eq (H : ℕ) (π γ : ℝ)
    (hH : 2 ≤ H) (hπ₀ : 0 < π) (hπ₁ : π < 1) (hγ : γ ≠ 1) :
    chainGradVar H π γ hH hπ₀ hπ₁ - chainGradVarTruncated H π γ hH hπ₀ hπ₁ =
      π ^ (H - 1) * (chainGradMean H π γ hH hπ₀ hπ₁) ^ 2 := by
  rw [chainGradVar_def, sum_fin_chainStopPMF, chainGradRaw_last H π γ (by omega), zero_sub,
    neg_sq]
  have hcast : ∀ i : Fin (H - 1),
      π ^ i.val * (1 - π) *
        (chainGradRaw H π γ ⟨i.val, by omega⟩ - chainGradMean H π γ hH hπ₀ hπ₁) ^ 2 =
      π ^ i.val * (1 - π) *
        (chainGradClosed π γ (i.val + 1) - chainGradMean H π γ hH hπ₀ hπ₁) ^ 2 :=
    fun i ↦ by rw [chainGradRaw_eq_closedForm_lt π γ (by dsimp; omega) hγ]
  simp_rw [hcast]
  rw [Fin.sum_univ_eq_sum_range
    (fun j ↦ π ^ j * (1 - π) *
      (chainGradClosed π γ (j + 1) - chainGradMean H π γ hH hπ₀ hπ₁) ^ 2) (H - 1)]
  have htrunc : chainGradVarTruncated H π γ hH hπ₀ hπ₁ =
      ∑ j ∈ Finset.range (H - 1),
        π ^ j * (1 - π) *
          (chainGradClosed π γ (j + 1) - chainGradMean H π γ hH hπ₀ hπ₁) ^ 2 := by
    rw [chainGradVarTruncated_def, Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel_left]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [add_comm 1 j]
  rw [htrunc]; simp

/-- The true variance `chainGradVar` is strictly positive for every $H \ge 2$, $\pi \in (0, 1)$,
and $\gamma \in \mathbb{R}$. -/
theorem chainGradVar_pos (H : ℕ) (π γ : ℝ)
    (hH : 2 ≤ H) (hπ₀ : 0 < π) (hπ₁ : π < 1) :
    0 < chainGradVar H π γ hH hπ₀ hπ₁ := by
  let t0 : Fin H := ⟨0, by omega⟩
  let t1 : Fin H := ⟨H - 1, by omega⟩
  have hne : t0 ≠ t1 := by intro h; have := congrArg Fin.val h; dsimp [t0, t1] at this; omega
  have hnonneg : ∀ t : Fin H,
      0 ≤ (chainStopPMF H π (by omega) hπ₀.le hπ₁.le t).toReal *
        (chainGradRaw H π γ t - chainGradMean H π γ hH hπ₀ hπ₁) ^ 2 :=
    fun t ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  have hle :
      (∑ t ∈ ({t0, t1} : Finset (Fin H)),
        (chainStopPMF H π (by omega) hπ₀.le hπ₁.le t).toReal *
          (chainGradRaw H π γ t - chainGradMean H π γ hH hπ₀ hπ₁) ^ 2) ≤
      chainGradVar H π γ hH hπ₀ hπ₁ := by
    rw [chainGradVar_def]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun t _ _ ↦ hnonneg t
  rw [Finset.sum_pair hne] at hle
  have ht0 : 0 < (chainStopPMF H π (by omega) hπ₀.le hπ₁.le t0).toReal := by
    rw [toReal_chainStopPMF]; exact chainStopProb_pos H π hπ₀ hπ₁ t0
  have ht1 : 0 < (chainStopPMF H π (by omega) hπ₀.le hπ₁.le t1).toReal := by
    rw [toReal_chainStopPMF]; exact chainStopProb_pos H π hπ₀ hπ₁ t1
  have hdiff : chainGradRaw H π γ t0 ≠ chainGradRaw H π γ t1 := by
    rw [chainGradRaw_zero H π γ hH, chainGradRaw_last H π γ (by omega)]
    exact one_div_ne_zero (sub_ne_zero.mpr hπ₁.ne')
  by_cases h0 : chainGradRaw H π γ t0 = chainGradMean H π γ hH hπ₀ hπ₁
  · have h1ne : chainGradRaw H π γ t1 - chainGradMean H π γ hH hπ₀ hπ₁ ≠ 0 := by
      intro heq; apply hdiff; linarith
    have hpos1 := mul_pos ht1 (sq_pos_of_ne_zero h1ne); have hnn0 := hnonneg t0; linarith
  · have hpos0 := mul_pos ht0 (sq_pos_of_ne_zero (sub_ne_zero.mpr h0))
    have hnn1 := hnonneg t1; linarith

/-- At horizon $H = 2$, `chainGradVar` equals $\pi / (1 - \pi)$ for every $\pi \in (0, 1)$ and
$\gamma \in \mathbb{R}$. -/
theorem chainGradVar_two (π γ : ℝ) (hπ₀ : 0 < π) (hπ₁ : π < 1) :
    chainGradVar 2 π γ (by omega) hπ₀ hπ₁ = π / (1 - π) := by
  have h0 : (0 : Fin 2) = ⟨0, by omega⟩ := rfl
  have h1 : (1 : Fin 2) = ⟨2 - 1, by omega⟩ := rfl
  rw [chainGradVar_def, Fin.sum_univ_two, toReal_chainStopPMF, toReal_chainStopPMF,
    chainStopProb_lt (by decide), chainStopProb_last (by decide), h0, h1,
    chainGradRaw_zero 2 π γ (by omega), chainGradRaw_last 2 π γ (by omega), chainGradMean_two]
  simp only [pow_zero, one_mul, zero_sub, neg_sq, one_pow, mul_one]
  field_simp [sub_ne_zero.mpr hπ₁.ne']; ring

/-- At horizon $H = 2$, `chainGradVarTruncated` equals $\pi^2 / (1 - \pi)$. -/
theorem chainGradVarTruncated_two (π γ : ℝ) (hπ₀ : 0 < π) (hπ₁ : π < 1) :
    chainGradVarTruncated 2 π γ (by omega) hπ₀ hπ₁ = π ^ 2 / (1 - π) := by
  rw [chainGradVarTruncated_def, show Finset.Ico 1 2 = ({1} : Finset ℕ) by decide,
    Finset.sum_singleton, chainGradClosed_one, chainGradMean_two]
  field_simp [sub_ne_zero.mpr hπ₁.ne']; ring

/-- At horizon $H = 2$, the true and truncated variances are distinct for every $\pi \in (0, 1)$
and $\gamma \in \mathbb{R}$. -/
theorem chainGradVar_two_ne_truncated (π γ : ℝ) (hπ₀ : 0 < π) (hπ₁ : π < 1) :
    chainGradVar 2 π γ (by omega) hπ₀ hπ₁ ≠
      chainGradVarTruncated 2 π γ (by omega) hπ₀ hπ₁ := by
  rw [chainGradVar_two, chainGradVarTruncated_two]
  intro heq
  have h1π : 1 - π ≠ 0 := sub_ne_zero.mpr hπ₁.ne'
  have hmul := congrArg (· * (1 - π)) heq
  simp only [div_mul_cancel₀ _ h1π] at hmul
  nlinarith

/-- At $H = 2$, $\pi = 1/2$, $\gamma = 99/100$, the true variance equals $1$. -/
theorem chainGradVar_two_half_ninetyNine :
    chainGradVar 2 (1 / 2) (99 / 100) (by omega) (by norm_num) (by norm_num) = 1 := by
  rw [chainGradVar_two]; norm_num

/-- At $H = 2$, $\pi = 1/2$, $\gamma = 99/100$, the truncated variance equals $1/2$. -/
theorem chainGradVarTruncated_two_half_ninetyNine :
    chainGradVarTruncated 2 (1 / 2) (99 / 100) (by omega) (by norm_num) (by norm_num) = 1 / 2 := by
  rw [chainGradVarTruncated_two]; norm_num

/-- Compiled-source erratum witness: there exist valid parameters $(H, \pi, \gamma)$ with
$H \ge 2$, $\pi \in (0, 1)$, and $\gamma \neq 1$ such that
`chainGradVar H π γ ≠ chainGradVarTruncated H π γ`. -/
theorem exists_chainGradVar_ne_truncated :
    ∃ (H : ℕ) (π γ : ℝ) (hH : 2 ≤ H) (hπ₀ : 0 < π) (hπ₁ : π < 1),
      γ ≠ 1 ∧
      chainGradVar H π γ hH hπ₀ hπ₁ ≠ chainGradVarTruncated H π γ hH hπ₀ hπ₁ := by
  refine ⟨2, 1 / 2, 99 / 100, by omega, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [chainGradVar_two_half_ninetyNine, chainGradVarTruncated_two_half_ninetyNine]; norm_num

/-- Exact rational evaluation of `chainGradVar` at $H = 3, \pi = 1/2, \gamma = 99/100$. -/
theorem chainGradVar_three_half_ninetyNine :
    chainGradVar 3 (1 / 2) (99 / 100) (by omega) (by norm_num) (by norm_num) = 39603 / 40000 := by
  have hmean :
      chainGradMean 3 (1 / 2) (99 / 100) (by omega) (by norm_num) (by norm_num) = 201 / 200 := by
    rw [chainGradMean_eq_sum_closed _ _ _ _ _ _ (by norm_num)]
    simp [Finset.sum_range_succ, chainGradClosed_def]; norm_num
  rw [chainGradVar_def, Fin.sum_univ_three]
  simp only [toReal_chainStopPMF, chainStopProb_def]
  simp only [chainGradRaw_eq_closedForm _ _ _ _ (by norm_num : (99 / 100 : ℝ) ≠ 1), hmean]
  simp [chainGradClosed_def]; norm_num

/-- Non-monotonicity of the variance curve at $H = 2 \to 3$ for $\pi = 1/2, \gamma = 99/100$. -/
theorem chainGradVar_three_lt_two :
    chainGradVar 3 (1 / 2) (99 / 100) (by omega) (by norm_num) (by norm_num) <
      chainGradVar 2 (1 / 2) (99 / 100) (by omega) (by norm_num) (by norm_num) := by
  rw [chainGradVar_three_half_ninetyNine, chainGradVar_two_half_ninetyNine]; norm_num

/-- Exact rational evaluation of `chainGradVar` at $H = 4, \pi = 1/2, \gamma = 99/100$. -/
theorem chainGradVar_four_half_ninetyNine :
    chainGradVar 4 (1 / 2) (99 / 100) (by omega) (by norm_num) (by norm_num) =
      3022846207 / 1600000000 := by
  have hmean : chainGradMean 4 (1 / 2) (99 / 100) (by omega) (by norm_num) (by norm_num) =
      30499 / 40000 := by
    rw [chainGradMean_eq_sum_closed _ _ _ _ _ _ (by norm_num)]
    simp [Finset.sum_range_succ, chainGradClosed_def]; norm_num
  rw [chainGradVar_def, Fin.sum_univ_four]
  simp only [toReal_chainStopPMF, chainStopProb_def]
  simp only [chainGradRaw_eq_closedForm _ _ _ _ (by norm_num : (99 / 100 : ℝ) ≠ 1), hmean]
  simp [chainGradClosed_def]; norm_num

/-- Variance strictly increases from $H = 2$ to $H = 4$ at $\pi = 1/2, \gamma = 99/100$. -/
theorem chainGradVar_two_lt_four :
    chainGradVar 2 (1 / 2) (99 / 100) (by omega) (by norm_num) (by norm_num) <
      chainGradVar 4 (1 / 2) (99 / 100) (by omega) (by norm_num) (by norm_num) := by
  rw [chainGradVar_two_half_ninetyNine, chainGradVar_four_half_ninetyNine]; norm_num

/-! ### Multi-Chain MDP Variance-Proportional Sampling and Variance Reduction -/

/-- Uniform chain-selection `PMF` over $P \ge 1$ chains (`Fin P`). -/
noncomputable def multiChainUniformPMF (P : ℕ) (hP : 1 ≤ P) : PMF (Fin P) :=
  PMF.ofFintype (fun _ : Fin P ↦ ENNReal.ofReal (1 / (P : ℝ))) <| by
    have hP0 : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsum : ∑ _ : Fin P, (1 / (P : ℝ)) = 1 := by simp [mul_inv_cancel₀ hP0]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity), hsum, ENNReal.ofReal_one]

lemma multiChainUniformPMF_apply (P : ℕ) (hP : 1 ≤ P) (i : Fin P) :
    multiChainUniformPMF P hP i = ENNReal.ofReal (1 / (P : ℝ)) := rfl

/-- Real-valued probability mass `(multiChainUniformPMF P hP i).toReal` equals $1 / P$. -/
@[simp, grind =]
theorem toReal_multiChainUniformPMF (P : ℕ) (hP : 1 ≤ P) (i : Fin P) :
    (multiChainUniformPMF P hP i).toReal = 1 / (P : ℝ) := by
  rw [multiChainUniformPMF_apply, ENNReal.toReal_ofReal (by positivity)]

/-- Variance-proportional sampling probability $p_i = V_i / \sum_{j=1}^P V_j$. -/
noncomputable def multiChainVarProb (P : ℕ) (V : Fin P → ℝ) (i : Fin P) : ℝ :=
  V i / ∑ j : Fin P, V j

lemma multiChainVarProb_def (P : ℕ) (V : Fin P → ℝ) (i : Fin P) :
    multiChainVarProb P V i = V i / ∑ j : Fin P, V j := rfl

private lemma sum_chainVar_pos (P : ℕ) (V : Fin P → ℝ) (hP : 1 ≤ P) (hV : ∀ j, 0 < V j) :
    0 < ∑ j : Fin P, V j :=
  Finset.sum_pos (fun j _ ↦ hV j) (Finset.univ_nonempty_iff.mpr ⟨⟨0, hP⟩⟩)

/-- Variance-proportional probabilities are strictly positive when every chain has $V_j > 0$. -/
lemma multiChainVarProb_pos (P : ℕ) (V : Fin P → ℝ) (hP : 1 ≤ P) (hV : ∀ j, 0 < V j)
    (i : Fin P) :
    0 < multiChainVarProb P V i := div_pos (hV i) (sum_chainVar_pos P V hP hV)

/-- Variance-proportional probabilities sum to $1$ over `Fin P`. -/
theorem sum_multiChainVarProb (P : ℕ) (V : Fin P → ℝ) (hP : 1 ≤ P) (hV : ∀ j, 0 < V j) :
    ∑ i : Fin P, multiChainVarProb P V i = 1 := by
  simp_rw [multiChainVarProb_def, ← Finset.sum_div]
  exact div_self (sum_chainVar_pos P V hP hV).ne'

/-- Canonical Mathlib `PMF (Fin P)` selecting chain $i$ proportional to $V_i$. -/
noncomputable def multiChainVarPMF (P : ℕ) (V : Fin P → ℝ) (hP : 1 ≤ P) (hV : ∀ j, 0 < V j) :
    PMF (Fin P) :=
  PMF.ofFintype (fun i : Fin P ↦ ENNReal.ofReal (multiChainVarProb P V i)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ (multiChainVarProb_pos P V hP hV i).le),
      sum_multiChainVarProb P V hP hV, ENNReal.ofReal_one]

lemma multiChainVarPMF_apply (P : ℕ) (V : Fin P → ℝ) (hP : 1 ≤ P) (hV : ∀ j, 0 < V j)
    (i : Fin P) :
    multiChainVarPMF P V hP hV i = ENNReal.ofReal (multiChainVarProb P V i) := rfl

/-- Real-valued probability mass `(multiChainVarPMF P V hP hV i).toReal` equals
`multiChainVarProb P V i`. -/
@[simp, grind =]
theorem toReal_multiChainVarPMF (P : ℕ) (V : Fin P → ℝ) (hP : 1 ≤ P) (hV : ∀ j, 0 < V j)
    (i : Fin P) :
    (multiChainVarPMF P V hP hV i).toReal = multiChainVarProb P V i := by
  rw [multiChainVarPMF_apply, ENNReal.toReal_ofReal (multiChainVarProb_pos P V hP hV i).le]

/-- Allocated sample count $N_i = p_i \cdot (P \cdot N)$ under variance-proportional sampling. -/
noncomputable def multiChainAlloc (P : ℕ) (V : Fin P → ℝ) (N : ℝ) (i : Fin P) : ℝ :=
  multiChainVarProb P V i * ((P : ℝ) * N)

lemma multiChainAlloc_def (P : ℕ) (V : Fin P → ℝ) (N : ℝ) (i : Fin P) :
    multiChainAlloc P V N i = multiChainVarProb P V i * ((P : ℝ) * N) := rfl

/-- Expressing `multiChainAlloc` via `(multiChainVarPMF P V hP hV i).toReal`. -/
lemma multiChainAlloc_eq_toReal_pmf (P : ℕ) (V : Fin P → ℝ) (N : ℝ) (hP : 1 ≤ P)
    (hV : ∀ j, 0 < V j) (i : Fin P) :
    multiChainAlloc P V N i = (multiChainVarPMF P V hP hV i).toReal * ((P : ℝ) * N) := by
  rw [multiChainAlloc_def, toReal_multiChainVarPMF]

/-- Allocated sample counts conserve the total sample budget $P N$. -/
theorem sum_multiChainAlloc (P : ℕ) (V : Fin P → ℝ) (N : ℝ) (hP : 1 ≤ P) (hV : ∀ j, 0 < V j) :
    ∑ i : Fin P, multiChainAlloc P V N i = (P : ℝ) * N := by
  simp_rw [multiChainAlloc_def, ← Finset.sum_mul]; rw [sum_multiChainVarProb P V hP hV, one_mul]

/-- Allocated sample counts are strictly positive whenever $P \ge 1$, all $V_j > 0$, and $N > 0$.
-/
lemma multiChainAlloc_pos (P : ℕ) (V : Fin P → ℝ) (N : ℝ) (hP : 1 ≤ P) (hV : ∀ j, 0 < V j)
    (hN : 0 < N) (i : Fin P) :
    0 < multiChainAlloc P V N i :=
  mul_pos (multiChainVarProb_pos P V hP hV i) (mul_pos (Nat.cast_pos.mpr hP) hN)

/-- Variance equalization: under variance-proportional allocation $N_i$, every chain attains
the exact same estimator variance $((\sum_j V_j) / P) / N$. -/
theorem multiChainVar_equalized (P : ℕ) (V : Fin P → ℝ) (N : ℝ) (hP : 1 ≤ P)
    (hV : ∀ j, 0 < V j) (hN : 0 < N) (i : Fin P) :
    V i / multiChainAlloc P V N i = ((∑ j : Fin P, V j) / (P : ℝ)) / N := by
  rw [multiChainAlloc_def, multiChainVarProb_def]
  have hVi : V i ≠ 0 := (hV i).ne'
  have hsum : ∑ j : Fin P, V j ≠ 0 := (sum_chainVar_pos P V hP hV).ne'
  have hP0 : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hVi, hsum, hP0, hN.ne']

/-- Weak worst-case variance reduction: the equalized variance never exceeds $(\max_j V_j) / N$.
-/
theorem multiChainVar_le_worst (P : ℕ) (V : Fin P → ℝ) (N : ℝ) (hP : 1 ≤ P) (hN : 0 < N) :
    ((∑ j : Fin P, V j) / (P : ℝ)) / N ≤
      (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hP⟩⟩) V) / N := by
  have hne : (Finset.univ : Finset (Fin P)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hP⟩⟩
  have hsum : ∑ j : Fin P, V j ≤ (P : ℝ) * Finset.univ.sup' hne V := by
    calc
      ∑ j : Fin P, V j ≤ ∑ _j : Fin P, Finset.univ.sup' hne V :=
        Finset.sum_le_sum fun j _ ↦ Finset.le_sup' V (Finset.mem_univ j)
      _ = (P : ℝ) * Finset.univ.sup' hne V := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hdiv : (∑ j : Fin P, V j) / (P : ℝ) ≤ Finset.univ.sup' hne V :=
    (div_le_iff₀ (Nat.cast_pos.mpr hP)).mpr (by simpa [mul_comm] using hsum)
  exact div_le_div_of_nonneg_right hdiv hN.le

/-- Strict worst-case variance reduction: whenever $\exists i, j,\, V_i \neq V_j$, the equalized
variance is strictly smaller than $(\max_j V_j) / N$. -/
theorem multiChainVar_lt_worst (P : ℕ) (V : Fin P → ℝ) (N : ℝ) (hP : 1 ≤ P) (hN : 0 < N)
    (hneq : ∃ i j : Fin P, V i ≠ V j) :
    ((∑ j : Fin P, V j) / (P : ℝ)) / N <
      (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hP⟩⟩) V) / N := by
  have hne : (Finset.univ : Finset (Fin P)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hP⟩⟩
  let m : ℝ := Finset.univ.sup' hne V
  obtain ⟨i, j, hij⟩ := hneq
  have hle : ∀ k : Fin P, V k ≤ m := fun k ↦ Finset.le_sup' V (Finset.mem_univ k)
  have hex : ∃ k ∈ (Finset.univ : Finset (Fin P)), V k < m := by
    by_cases him : V i = m
    · exact ⟨j, Finset.mem_univ j, lt_of_le_of_ne (hle j) fun hjm ↦ hij (him.trans hjm.symm)⟩
    · exact ⟨i, Finset.mem_univ i, lt_of_le_of_ne (hle i) him⟩
  have hsum : ∑ k : Fin P, V k < (P : ℝ) * m :=
    (Finset.sum_lt_sum (fun k _ ↦ hle k) hex).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])
  have hdiv : (∑ k : Fin P, V k) / (P : ℝ) < m :=
    (div_lt_iff₀ (Nat.cast_pos.mpr hP)).mpr (by simpa [mul_comm] using hsum)
  exact div_lt_div_of_pos_right hdiv hN

/-- Multi-chain MDP variance equalization and reduction instantiated with `chainGradVar`. -/
theorem multiChainGradVar_reduction (P : ℕ) (H : Fin P → ℕ) (π : Fin P → ℝ) (γ N : ℝ)
    (hP : 1 ≤ P) (hH : ∀ i, 2 ≤ H i) (hπ₀ : ∀ i, 0 < π i) (hπ₁ : ∀ i, π i < 1)
    (hN : 0 < N) :
    let V : Fin P → ℝ := fun i ↦ chainGradVar (H i) (π i) γ (hH i) (hπ₀ i) (hπ₁ i)
    (∑ i : Fin P, multiChainAlloc P V N i = (P : ℝ) * N) ∧
    (∀ i : Fin P, V i / multiChainAlloc P V N i = ((∑ j : Fin P, V j) / (P : ℝ)) / N) ∧
    (((∑ j : Fin P, V j) / (P : ℝ)) / N ≤
      (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hP⟩⟩) V) / N) := by
  intro V
  have hV : ∀ i, 0 < V i := fun i ↦ chainGradVar_pos (H i) (π i) γ (hH i) (hπ₀ i) (hπ₁ i)
  exact ⟨sum_multiChainAlloc P V N hP hV,
    fun i ↦ multiChainVar_equalized P V N hP hV hN i, multiChainVar_le_worst P V N hP hN⟩

/-- Concrete $2$-chain horizon vector $[2, 4]$ for the multi-chain witness. -/
def multiChainWitnessH : Fin 2 → ℕ := ![2, 4]

lemma multiChainWitnessH_def : multiChainWitnessH = ![2, 4] := rfl

/-- Every horizon in `multiChainWitnessH` is at least $2$. -/
lemma multiChainWitnessH_ge_two (i : Fin 2) : 2 ≤ multiChainWitnessH i := by
  fin_cases i <;> decide

/-- Single-chain REINFORCE variances for $H = [2, 4]$, $\pi = 1/2$, $\gamma = 99/100$. -/
noncomputable def multiChainWitnessVar (i : Fin 2) : ℝ :=
  chainGradVar (multiChainWitnessH i) (1 / 2) (99 / 100)
    (multiChainWitnessH_ge_two i) (by norm_num) (by norm_num)

lemma multiChainWitnessVar_def (i : Fin 2) :
    multiChainWitnessVar i =
      chainGradVar (multiChainWitnessH i) (1 / 2) (99 / 100)
        (multiChainWitnessH_ge_two i) (by norm_num) (by norm_num) := rfl

/-- Chain $0$ ($H = 2$) of the $2$-chain witness has variance $1$. -/
@[simp]
theorem multiChainWitnessVar_zero : multiChainWitnessVar 0 = 1 := by
  simpa [multiChainWitnessVar, multiChainWitnessH] using chainGradVar_two_half_ninetyNine

/-- Chain $1$ ($H = 4$) of the $2$-chain witness has variance $3022846207 / 1600000000$. -/
@[simp]
theorem multiChainWitnessVar_one : multiChainWitnessVar 1 = 3022846207 / 1600000000 := by
  simpa [multiChainWitnessVar, multiChainWitnessH] using chainGradVar_four_half_ninetyNine

/-- Both chains in the concrete witness have strictly positive variances. -/
lemma multiChainWitnessVar_pos (i : Fin 2) : 0 < multiChainWitnessVar i := by
  fin_cases i
  · dsimp; rw [multiChainWitnessVar_zero]; norm_num
  · dsimp; rw [multiChainWitnessVar_one]; norm_num

/-- Concrete multi-chain witness theorem ($P = 2$, $H = [2, 4]$, $\pi = 1/2$, $\gamma = 99/100$,
$N > 0$): variance-proportional allocation preserves total budget $2 N$, equalizes both chains to
$(4622846207 / 3200000000) / N$, and strictly beats the uniform worst-case variance. -/
theorem multiChainWitness_reduction (N : ℝ) (hN : 0 < N) :
    (∑ i : Fin 2, multiChainAlloc 2 multiChainWitnessVar N i = 2 * N) ∧
    (∀ i : Fin 2,
      multiChainWitnessVar i / multiChainAlloc 2 multiChainWitnessVar N i =
        (4622846207 / 3200000000) / N) ∧
    ((4622846207 / 3200000000) / N <
      (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by decide⟩⟩)
        multiChainWitnessVar) / N) := by
  have hP : (1 : ℕ) ≤ 2 := by omega
  have havg : (∑ j : Fin 2, multiChainWitnessVar j) / ((2 : ℕ) : ℝ) =
      4622846207 / 3200000000 := by
    rw [Fin.sum_univ_two, multiChainWitnessVar_zero, multiChainWitnessVar_one]; norm_num
  have hneq : ∃ i j : Fin 2, multiChainWitnessVar i ≠ multiChainWitnessVar j :=
    ⟨0, 1, by rw [multiChainWitnessVar_zero, multiChainWitnessVar_one]; norm_num⟩
  refine ⟨by simpa using sum_multiChainAlloc 2 multiChainWitnessVar N hP multiChainWitnessVar_pos,
    fun i ↦ ?_, ?_⟩
  · have heq := multiChainVar_equalized 2 multiChainWitnessVar N hP multiChainWitnessVar_pos hN i
    rw [havg] at heq; exact heq
  · have hlt := multiChainVar_lt_worst 2 multiChainWitnessVar N hP hN hneq
    rw [havg] at hlt; exact hlt

end Papers.arxiv_2602_15817
