module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgy Sofronov, Joanna Rymaszewska,
   Krzysztof J. Szajowski, "Holistic Decision-Making in Stopping Problems: Emphasizing
   Psychological Aspects", arXiv:2604.25696, https://arxiv.org/abs/2604.25696v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Harmonic.Bounds

import Mathlib.Tactic.FieldSimp

/-!
# Best-Choice Stopping Problem with Success Reward and Failure/No-Choice Penalties

Formalizes Section 2.2.1 of Georgy Sofronov, Joanna Rymaszewska, and
Krzysztof J. Szajowski, *Holistic Decision-Making in Stopping Problems: Emphasizing Psychological
Aspects* (`arXiv:2604.25696v1`).

## Main declarations

- `Papers.arxiv_2604_25696.tailHarmonic`: the tail harmonic sum $H_{k, N} = \sum_{j=k}^{N-1} 1/j$,
  connected to Mathlib's `harmonic`.
- `Papers.arxiv_2604_25696.candTransProb`, `Papers.arxiv_2604_25696.candStopProb`: transition
  probabilities of the candidate Markov chain on $\{1, \ldots, N\} \cup \{\partial\}$.
- `Papers.arxiv_2604_25696.immediateReward`, `Papers.arxiv_2604_25696.stopReward`,
  `Papers.arxiv_2604_25696.candContinueOp`, `Papers.arxiv_2604_25696.candBellmanOp`,
  `Papers.arxiv_2604_25696.penaltyBellmanValue`: the expected reward function and backward
  Bellman dynamic programming equations with success reward $\alpha$, wrong-choice penalty $\beta$,
  and no-choice penalty $\gamma$.
- `Papers.arxiv_2604_25696.optimalThreshold`, `Papers.arxiv_2604_25696.IsOptimalThreshold`,
  `Papers.arxiv_2604_25696.oneDMNIBCP_solution`: existence and uniqueness of the threshold
  $k^\star$ characterized by
  $H_{k^\star - 1, N} \ge (\alpha + \gamma)/(\alpha + \beta) > H_{k^\star, N}$
  and the closed-form value function solution.
- `Papers.arxiv_2604_25696.mepv_formula_discrepancy_counterexample`: finite-$N$ verification
  illustrating the typo in Eq. (6).

## Source correspondence

- `\eqref{reward1}` (`KSzGSJR_Matrix28iv2026arxiv.tex`, lines 246–252):
  `immediateReward`, `stopReward`.
- `\eqref{optrewardeq}` (`KSzGSJR_Matrix28iv2026arxiv.tex`, lines 255–261):
  `candContinueOp`, `candBellmanOp`, `penaltyBellmanValue`.
- `\eqref{Hkn}` (`KSzGSJR_Matrix28iv2026arxiv.tex`, lines 264–266): `tailHarmonic`.
- Theorem `OneDMNIBCP` / `\eqref{MEPV}` (`KSzGSJR_Matrix28iv2026arxiv.tex`, lines 267–277):
  `optimalThreshold`, `IsOptimalThreshold`, `oneDMNIBCP_solution`.

## Formalization Notes

- Equation (6) (`\label{MEPV}`, `KSzGSJR_Matrix28iv2026arxiv.tex:271`) writes
  $\frac{k^\star - 1}{N}((\alpha + \beta)H_{k^\star, N} + \beta) - \beta$ for $k < k^\star$,
  omitting $-\gamma$ inside the parentheses (which is restored in Corollary `MEKSzOSCorr`, line 292)
  and shifting the subscript of $H_{k^\star - 1, N}$ to $H_{k^\star, N}$. Theorem
  `oneDMNIBCP_solution` proves the exact backward-induction formula
  $\frac{k^\star - 1}{N}((\alpha + \beta)H_{k^\star - 1, N} + \beta - \gamma) - \beta$, and
  `mepv_formula_discrepancy_counterexample` demonstrates the discrepancy at $N = 3$,
  $\alpha = \beta = \gamma = 1$.
-/

@[expose] public section

noncomputable section

open Finset
open scoped BigOperators

namespace Papers.arxiv_2604_25696

section HarmonicAndTransitions

/-- The tail harmonic sum $H_{k, N} = \sum_{j=k}^{N-1} \frac{1}{j}$ (`\eqref{Hkn}`). -/
def tailHarmonic (k N : ℕ) : ℝ :=
  ∑ j ∈ Finset.Ico k N, (1 : ℝ) / (j : ℝ)

/-- Definitional unfolding of `tailHarmonic`. -/
lemma tailHarmonic_def (k N : ℕ) :
    tailHarmonic k N = ∑ j ∈ Finset.Ico k N, (1 : ℝ) / (j : ℝ) := rfl

/-- `tailHarmonic N N = 0`. -/
@[simp]
lemma tailHarmonic_self (N : ℕ) : tailHarmonic N N = 0 := by
  simp [tailHarmonic]

/-- `tailHarmonic k N = 0` whenever `N ≤ k`. -/
lemma tailHarmonic_of_le {k N : ℕ} (h : N ≤ k) : tailHarmonic k N = 0 := by
  simp [tailHarmonic, Finset.Ico_eq_empty_of_le h]

/-- Peeling off the first term of `tailHarmonic k N` for `k < N`. -/
lemma tailHarmonic_succ_left {k N : ℕ} (hkN : k < N) :
    tailHarmonic k N = 1 / (k : ℝ) + tailHarmonic (k + 1) N := by
  simp only [tailHarmonic]
  exact Finset.sum_eq_sum_Ico_succ_bot hkN (fun j => (1 : ℝ) / (j : ℝ))

/-- Relating `tailHarmonic (k - 1) N` to `tailHarmonic k N` for `2 ≤ k ≤ N`. -/
lemma tailHarmonic_pred {k N : ℕ} (hk : 2 ≤ k) (hkN : k ≤ N) :
    tailHarmonic (k - 1) N = 1 / ((k - 1 : ℕ) : ℝ) + tailHarmonic k N := by
  have h1 : k - 1 < N := by omega
  have h2 : k - 1 + 1 = k := by omega
  rw [tailHarmonic_succ_left h1, h2]

/-- `tailHarmonic k N` is always nonnegative. -/
lemma tailHarmonic_nonneg (k N : ℕ) : 0 ≤ tailHarmonic k N := by
  refine Finset.sum_nonneg fun j _ => ?_
  positivity

/-- For `1 ≤ k < N`, `tailHarmonic k N` is strictly positive. -/
lemma tailHarmonic_pos {k N : ℕ} (hk : 1 ≤ k) (hkN : k < N) : 0 < tailHarmonic k N := by
  rw [tailHarmonic_succ_left hkN]
  have h1 : (0 : ℝ) < 1 / (k : ℝ) := by positivity
  linarith [tailHarmonic_nonneg (k + 1) N]

/-- On `Set.Icc 1 N`, `k ↦ tailHarmonic k N` is strictly antitone. -/
lemma tailHarmonic_strictAntiOn (N : ℕ) :
    StrictAntiOn (fun k => tailHarmonic k N) (Set.Icc 1 N) := by
  intro a ha b hb hab
  have ha1 : 1 ≤ a := ha.1
  have hbN : b ≤ N := hb.2
  simp only [tailHarmonic]
  have hsplit : Finset.Ico a N = Finset.Ico a b ∪ Finset.Ico b N :=
    (Finset.Ico_union_Ico_eq_Ico hab.le hbN).symm
  have hdisj : Disjoint (Finset.Ico a b) (Finset.Ico b N) :=
    Finset.Ico_disjoint_Ico_consecutive a b N
  rw [hsplit, Finset.sum_union hdisj]
  have hpos : 0 < ∑ j ∈ Finset.Ico a b, (1 : ℝ) / (j : ℝ) := by
    have hmem : a ∈ Finset.Ico a b := Finset.mem_Ico.mpr ⟨le_rfl, hab⟩
    refine Finset.sum_pos' (fun j _ => by positivity) ⟨a, hmem, by positivity⟩
  linarith

/-- Expresses `tailHarmonic k N` as the difference of Mathlib's `harmonic` numbers for
`1 ≤ k ≤ N`. -/
lemma tailHarmonic_eq_harmonic_sub {k N : ℕ} (hk : 1 ≤ k) (hkN : k ≤ N) :
    tailHarmonic k N = (harmonic (N - 1) : ℝ) - (harmonic (k - 1) : ℝ) := by
  have hhar : ∀ m : ℕ, (harmonic m : ℝ) = ∑ j ∈ Finset.Ico 1 (m + 1), (1 : ℝ) / (j : ℝ) := by
    intro m
    rw [harmonic, Finset.range_eq_Ico,
      Finset.sum_Ico_add' (fun j : ℕ => ((j : ℚ)⁻¹)) 0 m (c := 1)]
    simp [Finset.Ico_add_one_right_eq_Icc]
  have hN1 : N - 1 + 1 = N := by omega
  have hk1 : k - 1 + 1 = k := by omega
  rw [hhar (N - 1), hhar (k - 1), hN1, hk1, tailHarmonic]
  have hsplit : Finset.Ico 1 N = Finset.Ico 1 k ∪ Finset.Ico k N :=
    (Finset.Ico_union_Ico_eq_Ico hk hkN).symm
  have hdisj : Disjoint (Finset.Ico 1 k) (Finset.Ico k N) :=
    Finset.Ico_disjoint_Ico_consecutive 1 k N
  rw [hsplit, Finset.sum_union hdisj]
  ring

/-- One-step transition probability $p(k \to j) = \frac{k}{j(j-1)}$ from candidate $k$ to the
next candidate $j > k$. -/
def candTransProb (k j : ℕ) : ℝ :=
  (k : ℝ) / ((j : ℝ) * ((j : ℝ) - 1))

/-- Probability $p(k \to \partial) = \frac{k}{N}$ that no candidate appears after candidate $k$. -/
def candStopProb (k N : ℕ) : ℝ :=
  (k : ℝ) / (N : ℝ)

/-- `candTransProb k j` is nonnegative for all `k j : ℕ`. -/
lemma candTransProb_nonneg (k j : ℕ) : 0 ≤ candTransProb k j := by
  unfold candTransProb
  rcases j with _ | _ | j
  · simp
  · simp
  · have hsub : ((j + 2 : ℕ) : ℝ) - 1 = (j : ℝ) + 1 := by push_cast; ring
    rw [hsub]
    positivity

/-- Telescoping sum $\sum_{j=k+1}^m \frac{k}{j(j-1)} = 1 - \frac{k}{m}$ for $1 \le k \le m$. -/
lemma sum_candTransProb {k m : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) :
    ∑ j ∈ Finset.Icc (k + 1) m, candTransProb k j = 1 - (k : ℝ) / (m : ℝ) := by
  induction m, hkm using Nat.le_induction with
  | base =>
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hemp : Finset.Icc (k + 1) k = ∅ := Finset.Icc_eq_empty_of_lt (Nat.lt_succ_self k)
    rw [hemp, Finset.sum_empty, div_self hk0, sub_self]
  | succ m hkm ih =>
    rw [Finset.sum_Icc_succ_top (by omega : k + 1 ≤ m + 1), ih]
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hm_sub : ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) := by push_cast; ring
    unfold candTransProb
    rw [hm_sub]
    field_simp [hm0, hm1]
    push_cast
    ring

/-- The candidate transition probabilities out of state `k` sum to `1`:
$\sum_{j=k+1}^N p(k \to j) + p(k \to \partial) = 1$. -/
lemma sum_candTransProb_add_stop {k N : ℕ} (hk : 1 ≤ k) (hkN : k ≤ N) :
    (∑ j ∈ Finset.Icc (k + 1) N, candTransProb k j) + candStopProb k N = 1 := by
  rw [sum_candTransProb hk hkN, candStopProb]
  ring

/-- Weighted candidate transition sum $\sum_{j=k+1}^N \frac{k}{j(j-1)} j = k H_{k, N}$. -/
lemma sum_candTransProb_mul_self (k N : ℕ) :
    ∑ j ∈ Finset.Icc (k + 1) N, candTransProb k j * (j : ℝ) = (k : ℝ) * tailHarmonic k N := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [candTransProb]
  · have hterm : ∀ j ∈ Finset.Icc (k + 1) N,
        candTransProb k j * (j : ℝ) = (k : ℝ) * ((1 : ℝ) / ((j - 1 : ℕ) : ℝ)) := by
      intro j hj
      have hj1 : k + 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hj_ne : j ≠ 0 := by omega
      have hjm1_ne : j - 1 ≠ 0 := by omega
      have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj_ne
      have hjm1 : ((j - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hjm1_ne
      have hcast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]
      unfold candTransProb
      rw [← hcast]
      field_simp [hj0, hjm1]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, tailHarmonic]
    congr 1
    refine Finset.sum_nbij (fun j => j - 1) ?_ ?_ ?_ ?_
    · intro j hj
      rcases Finset.mem_Icc.mp hj with ⟨(h1 : k + 1 ≤ j), (h2 : j ≤ N)⟩
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · intro j₁ hj₁ j₂ hj₂ heq
      have h1 : k + 1 ≤ j₁ := (Finset.mem_Icc.mp hj₁).1
      have h2 : k + 1 ≤ j₂ := (Finset.mem_Icc.mp hj₂).1
      dsimp only at heq
      omega
    · intro i hi
      rcases Finset.mem_Ico.mp hi with ⟨(h1 : k ≤ i), (h2 : i < N)⟩
      refine ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simp⟩
    · intro j _
      rfl

end HarmonicAndTransitions

section BellmanEquationAndThreshold

/-- Immediate expected payoff $g(s)$ (`\eqref{reward1}`) on the state space
$\{1, \ldots, N\} \cup \{\partial\}$ modeled as `Option (Fin N)`:
`some i` represents candidate index $k = i + 1 \in \{1, \ldots, N\}$ with payoff
$(\alpha + \beta)\frac{k}{N} - \beta$, and `none` represents $\partial$ with payoff $-\gamma$. -/
def immediateReward (α β γ : ℝ) (N : ℕ) : Option (Fin N) → ℝ
  | some i => (α + β) * ((i.1 + 1 : ℕ) : ℝ) / (N : ℝ) - β
  | none => -γ

/-- Immediate stopping payoff $g(k) = (\alpha + \beta)\frac{k}{N} - \beta$ at candidate state
$k \in \{1, \ldots, N\}$. -/
def stopReward (α β : ℝ) (N k : ℕ) : ℝ :=
  (α + β) * (k : ℝ) / (N : ℝ) - β

/-- Continuation value $\sum_{j=k+1}^N \frac{k}{j(j-1)}(\gamma + V(j)) - \gamma$ from candidate
state $k$ (`\eqref{optrewardeq}`). -/
def candContinueOp (γ : ℝ) (N : ℕ) (V : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc (k + 1) N, candTransProb k j * (γ + V j) - γ

/-- Bellman optimality operator
$\max\{g(k), \sum_{j=k+1}^N \frac{k}{j(j-1)}(\gamma + V(j)) - \gamma\}$
for candidate state $k$ (`\eqref{optrewardeq}`). -/
def candBellmanOp (α β γ : ℝ) (N : ℕ) (V : ℕ → ℝ) (k : ℕ) : ℝ :=
  max (stopReward α β N k) (candContinueOp γ N V k)

/-- Auxiliary backward recursion computing the value function up to $d$ steps below $N$. -/
def penaltyBellmanAux (α β γ : ℝ) (N : ℕ) : ℕ → ℕ → ℝ
  | 0, k => stopReward α β N k
  | d + 1, k =>
    if N - k ≤ d then penaltyBellmanAux α β γ N d k
    else candBellmanOp α β γ N (fun j => penaltyBellmanAux α β γ N d j) k

private lemma penaltyBellmanAux_congr_depth (α β γ : ℝ) (N : ℕ) :
    ∀ d₁ d₂ k, d₁ ≤ d₂ → N - k ≤ d₁ →
      penaltyBellmanAux α β γ N d₂ k = penaltyBellmanAux α β γ N d₁ k := by
  intro d₁ d₂ k h12 hk
  induction d₂, h12 using Nat.le_induction with
  | base => rfl
  | succ d hle ih =>
    simp only [penaltyBellmanAux, ite_eq_left (hk.trans hle)]
    exact ih

/-- The backward dynamic programming solution $V(k)$ of `\eqref{optrewardeq}` with terminal
condition $V(N) = \alpha$. -/
def penaltyBellmanValue (α β γ : ℝ) (N k : ℕ) : ℝ :=
  penaltyBellmanAux α β γ N (N - k) k

/-- Terminal value $V(N) = \alpha$ for $N \ge 1$. -/
@[simp]
lemma penaltyBellmanValue_self (α β γ : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    penaltyBellmanValue α β γ N N = α := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [penaltyBellmanValue, Nat.sub_self, penaltyBellmanAux, stopReward]
  field_simp [hN0]
  ring

/-- For $k < N$, `penaltyBellmanValue` satisfies the dynamic programming equation
`\eqref{optrewardeq}`. -/
lemma penaltyBellmanValue_eq_candBellmanOp (α β γ : ℝ) {N k : ℕ} (hkN : k < N) :
    penaltyBellmanValue α β γ N k =
      candBellmanOp α β γ N (penaltyBellmanValue α β γ N) k := by
  have hsub : N - k = (N - (k + 1)) + 1 := by omega
  have hnot : ¬ (N - k ≤ N - (k + 1)) := by omega
  simp only [penaltyBellmanValue]
  conv_lhs => rw [hsub]
  simp only [penaltyBellmanAux, ite_eq_right hnot, candBellmanOp, candContinueOp]
  congr 2
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj_ge : k + 1 ≤ j := (Finset.mem_Icc.mp hj).1
  rw [penaltyBellmanAux_congr_depth α β γ N (N - j) (N - (k + 1)) j (by omega) le_rfl]
  rfl

/-- Exact evaluation of `candContinueOp` when $V(j) = (\alpha + \beta)\frac{j}{N} - \beta$ for
all $j \in \{k + 1, \ldots, N\}$. -/
lemma candContinueOp_stopReward {α β γ : ℝ} {N k : ℕ} (hk : 1 ≤ k) (hkN : k ≤ N)
    {V : ℕ → ℝ} (hV : ∀ j ∈ Finset.Icc (k + 1) N, V j = stopReward α β N j) :
    candContinueOp γ N V k =
      ((k : ℝ) / (N : ℝ)) * ((α + β) * tailHarmonic k N + β - γ) - β := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum_eq :
      ∑ j ∈ Finset.Icc (k + 1) N, candTransProb k j * (γ + V j) =
        ((α + β) / (N : ℝ)) * (∑ j ∈ Finset.Icc (k + 1) N, candTransProb k j * (j : ℝ)) +
          (γ - β) * (∑ j ∈ Finset.Icc (k + 1) N, candTransProb k j) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hV j hj, stopReward]
    ring
  unfold candContinueOp
  rw [hsum_eq, sum_candTransProb_mul_self k N, sum_candTransProb hk hkN]
  field_simp [hN0]
  ring

/-- Difference between continuing against `stopReward` and stopping immediately at state $k$. -/
lemma candContinueOp_stopReward_sub {α β γ : ℝ} {N k : ℕ} (hk : 1 ≤ k) (hkN : k ≤ N)
    {V : ℕ → ℝ} (hV : ∀ j ∈ Finset.Icc (k + 1) N, V j = stopReward α β N j) :
    candContinueOp γ N V k - stopReward α β N k =
      ((k : ℝ) / (N : ℝ)) * ((α + β) * tailHarmonic k N - (α + γ)) := by
  rw [candContinueOp_stopReward hk hkN hV, stopReward]
  ring

/-- Predicate characterizing an interior optimal threshold $k^\star \in \{2, \ldots, N\}$ in
Theorem `OneDMNIBCP`:
$H_{k^\star - 1, N} \ge \frac{\alpha + \gamma}{\alpha + \beta} > H_{k^\star, N}$. -/
def IsOptimalThreshold (α β γ : ℝ) (N kStar : ℕ) : Prop :=
  2 ≤ kStar ∧ kStar ≤ N ∧
    tailHarmonic kStar N < (α + γ) / (α + β) ∧
    (α + γ) / (α + β) ≤ tailHarmonic (kStar - 1) N

@[simp]
lemma isOptimalThreshold_iff (α β γ : ℝ) (N kStar : ℕ) :
    IsOptimalThreshold α β γ N kStar ↔
      2 ≤ kStar ∧ kStar ≤ N ∧
        tailHarmonic kStar N < (α + γ) / (α + β) ∧
        (α + γ) / (α + β) ≤ tailHarmonic (kStar - 1) N :=
  Iff.rfl

/-- Canonical optimal stopping threshold $k^\star$: the smallest $k \in \{1, \ldots, N\}$ with
$H_{k, N} < \frac{\alpha + \gamma}{\alpha + \beta}$, or $N + 1$ when no such $k$ exists. -/
def optimalThreshold (α β γ : ℝ) (N : ℕ) : ℕ := by
  classical
  let S := (Finset.Icc 1 N).filter (fun k => tailHarmonic k N < (α + γ) / (α + β))
  exact if hS : S.Nonempty then S.min' hS else N + 1

/-- For $k \in \{1, \ldots, N\}$, $k \ge k^\star(\alpha, \beta, \gamma, N)$ if and only if
$H_{k, N} < \frac{\alpha + \gamma}{\alpha + \beta}$. -/
lemma optimalThreshold_le_iff {α β γ : ℝ} {N k : ℕ} (hk : 1 ≤ k) (hkN : k ≤ N) :
    optimalThreshold α β γ N ≤ k ↔ tailHarmonic k N < (α + γ) / (α + β) := by
  classical
  set S := (Finset.Icc 1 N).filter (fun j => tailHarmonic j N < (α + γ) / (α + β))
  constructor
  · intro hkk
    by_cases hS : S.Nonempty
    · have hmin : S.min' hS ≤ k := by
        simpa [optimalThreshold, S, dite_eq_left hS] using hkk
      have hmem : S.min' hS ∈ S := Finset.min'_mem S hS
      rcases Finset.mem_filter.mp hmem with ⟨hIcc, hlt⟩
      have h1 : 1 ≤ S.min' hS := (Finset.mem_Icc.mp hIcc).1
      have hanti := (tailHarmonic_strictAntiOn N).antitoneOn ⟨h1, hmin.trans hkN⟩ ⟨hk, hkN⟩ hmin
      exact lt_of_le_of_lt hanti hlt
    · have heq : optimalThreshold α β γ N = N + 1 := by
        simp [optimalThreshold, S, hS]
      omega
  · intro hlt
    have hk_mem : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk, hkN⟩, hlt⟩
    have hS : S.Nonempty := ⟨k, hk_mem⟩
    have heq : optimalThreshold α β γ N = S.min' hS := by
      dsimp only [optimalThreshold]
      exact dite_eq_left hS
    rw [heq]
    exact Finset.min'_le S k hk_mem

/-- Uniqueness of any integer $k^\star$ satisfying `IsOptimalThreshold α β γ N kStar`. -/
lemma isOptimalThreshold_unique {α β γ : ℝ} {N k₁ k₂ : ℕ}
    (h₁ : IsOptimalThreshold α β γ N k₁) (h₂ : IsOptimalThreshold α β γ N k₂) :
    k₁ = k₂ := by
  have hk1_ge := h₁.1
  have hk1_le := h₁.2.1
  have hk2_ge := h₂.1
  have hk2_le := h₂.2.1
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : k₁ ≤ k₂ - 1 := by omega
    have hanti := (tailHarmonic_strictAntiOn N).antitoneOn
      ⟨by omega, hk1_le⟩ ⟨by omega, by omega⟩ hle
    linarith [h₁.2.2.1, h₂.2.2.2]
  · have hle : k₂ ≤ k₁ - 1 := by omega
    have hanti := (tailHarmonic_strictAntiOn N).antitoneOn
      ⟨by omega, hk2_le⟩ ⟨by omega, by omega⟩ hle
    linarith [h₂.2.2.1, h₁.2.2.2]

/-- In the interior regime $0 < \frac{\alpha + \gamma}{\alpha + \beta} \le H_{1, N}$,
`optimalThreshold α β γ N` is the unique threshold satisfying `IsOptimalThreshold`. -/
lemma optimalThreshold_isOptimalThreshold {α β γ : ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hpos : 0 < (α + γ) / (α + β)) (hle1 : (α + γ) / (α + β) ≤ tailHarmonic 1 N) :
    IsOptimalThreshold α β γ N (optimalThreshold α β γ N) := by
  classical
  set S := (Finset.Icc 1 N).filter (fun k => tailHarmonic k N < (α + γ) / (α + β))
  have hN_mem : N ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_Icc, tailHarmonic_self]
    exact ⟨⟨hN, le_rfl⟩, hpos⟩
  have hS : S.Nonempty := ⟨N, hN_mem⟩
  have hk_eq : optimalThreshold α β γ N = S.min' hS := by
    simp [optimalThreshold, S, hS]
  rw [hk_eq]
  have hmin_mem := Finset.mem_filter.mp (Finset.min'_mem S hS)
  have h1_le : 1 ≤ S.min' hS := (Finset.mem_Icc.mp hmin_mem.1).1
  have hle_N : S.min' hS ≤ N := (Finset.mem_Icc.mp hmin_mem.1).2
  have hne1 : S.min' hS ≠ 1 := by
    intro h1
    rw [h1] at hmin_mem
    linarith [hmin_mem.2]
  have h2_le : 2 ≤ S.min' hS := by omega
  have h1_pred : 1 ≤ S.min' hS - 1 :=
    Nat.le_sub_one_of_lt (Nat.lt_of_le_of_ne h1_le (Ne.symm hne1))
  have hle_pred : S.min' hS - 1 ≤ N := (Nat.sub_le _ _).trans hle_N
  have hnot_pred : S.min' hS - 1 ∉ S := fun hmem =>
    Nat.not_lt_of_ge (Finset.min'_le S _ hmem)
      (Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one h1_le) Nat.zero_lt_one)
  simp only [S, Finset.mem_filter, Finset.mem_Icc, not_and, not_lt] at hnot_pred
  refine ⟨h2_le, hle_N, hmin_mem.2, hnot_pred ⟨h1_pred, hle_pred⟩⟩

/-- When $\frac{\alpha + \gamma}{\alpha + \beta} > H_{1, N}$, `optimalThreshold α β γ N = 1`
(immediate stopping is optimal). -/
lemma optimalThreshold_eq_one {α β γ : ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hgt1 : tailHarmonic 1 N < (α + γ) / (α + β)) :
    optimalThreshold α β γ N = 1 := by
  classical
  set S := (Finset.Icc 1 N).filter (fun k => tailHarmonic k N < (α + γ) / (α + β))
  have h1_mem : 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hN⟩, hgt1⟩
  have hS : S.Nonempty := ⟨1, h1_mem⟩
  have hk_eq : optimalThreshold α β γ N = S.min' hS := by
    simp [optimalThreshold, S, hS]
  rw [hk_eq]
  refine le_antisymm (Finset.min'_le S 1 h1_mem) ?_
  exact (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.min'_mem S hS)).1).1

/-- When $\frac{\alpha + \gamma}{\alpha + \beta} \le 0$, `optimalThreshold α β γ N = N + 1`
(never stopping at a candidate is optimal). -/
lemma optimalThreshold_eq_succ {α β γ : ℝ} {N : ℕ}
    (hle0 : (α + γ) / (α + β) ≤ 0) :
    optimalThreshold α β γ N = N + 1 := by
  classical
  set S := (Finset.Icc 1 N).filter (fun k => tailHarmonic k N < (α + γ) / (α + β))
  have hemp : ¬ S.Nonempty := by
    rintro ⟨k, hk⟩
    have hlt := (Finset.mem_filter.mp hk).2
    linarith [tailHarmonic_nonneg k N]
  simp [optimalThreshold, S, hemp]

/-- The canonical optimal threshold `optimalThreshold α β γ N` is always at least `1` when
$N \ge 1$. -/
lemma optimalThreshold_ge_one (α β γ : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    1 ≤ optimalThreshold α β γ N := by
  classical
  simp only [optimalThreshold]
  split_ifs with hS
  · exact (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.min'_mem _ hS)).1).1
  · omega

/-- Every candidate state $k \in \{k^\star, \ldots, N\}$ satisfies
$H_{k, N} < \frac{\alpha + \gamma}{\alpha + \beta}$. -/
lemma tailHarmonic_lt_of_ge_optimalThreshold {α β γ : ℝ} {N k : ℕ} (hN : 1 ≤ N)
    (hkk : optimalThreshold α β γ N ≤ k) (hkN : k ≤ N) :
    tailHarmonic k N < (α + γ) / (α + β) := by
  by_cases hgt1 : tailHarmonic 1 N < (α + γ) / (α + β)
  · have hk1 : 1 ≤ k := (optimalThreshold_ge_one α β γ hN).trans hkk
    have hanti := (tailHarmonic_strictAntiOn N).antitoneOn
      ⟨le_rfl, hN⟩ ⟨hk1, hkN⟩ hk1
    linarith
  · push Not at hgt1
    by_cases hpos : 0 < (α + γ) / (α + β)
    · have hopt := optimalThreshold_isOptimalThreshold hN hpos hgt1
      have hkStar_ge := hopt.1
      have hanti := (tailHarmonic_strictAntiOn N).antitoneOn
        ⟨by omega, by omega⟩ ⟨by omega, hkN⟩ hkk
      linarith [hopt.2.2.1]
    · have heq := optimalThreshold_eq_succ (N := N) (le_of_not_gt hpos)
      omega

private lemma oneDMNIBCP_upper {α β γ : ℝ} (hαβ : 0 < α + β) {N : ℕ} (hN : 1 ≤ N) :
    ∀ d k, N - k ≤ d → optimalThreshold α β γ N ≤ k → k ≤ N →
      penaltyBellmanValue α β γ N k = stopReward α β N k ∧
      candContinueOp γ N (penaltyBellmanValue α β γ N) k ≤ stopReward α β N k
  | 0, k, hd, hkk, hkN => by
    have hk_eq : k = N := by omega
    rw [hk_eq]
    have hval : penaltyBellmanValue α β γ N N = stopReward α β N N := by
      simp [penaltyBellmanValue, penaltyBellmanAux]
    refine ⟨hval, ?_⟩
    have hcont := candContinueOp_stopReward_sub (α := α) (β := β) (γ := γ) hN le_rfl
      (V := penaltyBellmanValue α β γ N) (fun j hj => by
        have h1 : N + 1 ≤ j := (Finset.mem_Icc.mp hj).1
        have h2 : j ≤ N := (Finset.mem_Icc.mp hj).2
        omega)
    have htail := tailHarmonic_lt_of_ge_optimalThreshold hN hkk hkN
    rw [hk_eq] at htail
    have hneg : (α + β) * tailHarmonic N N - (α + γ) < 0 := by
      have := (lt_div_iff₀ hαβ).mp htail
      linarith
    have hpos_ratio : (0 : ℝ) < (N : ℝ) / (N : ℝ) := by positivity
    nlinarith
  | d + 1, k, hd, hkk, hkN => by
    rcases eq_or_lt_of_le hkN with rfl | hk_lt_N
    · exact oneDMNIBCP_upper hαβ hN 0 k (by omega) hkk le_rfl
    · have hk1 : 1 ≤ k := (optimalThreshold_ge_one α β γ hN).trans hkk
      have hV_above : ∀ j ∈ Finset.Icc (k + 1) N,
          penaltyBellmanValue α β γ N j = stopReward α β N j := by
        intro j hj
        have h1 : k + 1 ≤ j := (Finset.mem_Icc.mp hj).1
        have h2 : j ≤ N := (Finset.mem_Icc.mp hj).2
        exact (oneDMNIBCP_upper hαβ hN d j (by omega)
          (hkk.trans (Nat.le_of_succ_le h1)) h2).1
      have hdiff := candContinueOp_stopReward_sub (α := α) (β := β) (γ := γ) hk1 hkN hV_above
      have htail := tailHarmonic_lt_of_ge_optimalThreshold hN hkk hkN
      have hneg : (α + β) * tailHarmonic k N - (α + γ) < 0 := by
        have := (lt_div_iff₀ hαβ).mp htail
        linarith
      have hpos_ratio : (0 : ℝ) < (k : ℝ) / (N : ℝ) := by positivity
      have hle : candContinueOp γ N (penaltyBellmanValue α β γ N) k ≤ stopReward α β N k := by
        nlinarith
      refine ⟨?_, hle⟩
      rw [penaltyBellmanValue_eq_candBellmanOp α β γ hk_lt_N, candBellmanOp]
      exact max_eq_left hle

private lemma oneDMNIBCP_lower_aux {α β γ : ℝ} (hαβ : 0 < α + β) {N kStar : ℕ} (hN : 1 ≤ N)
    (hopt : IsOptimalThreshold α β γ N kStar)
    (hV_above : ∀ j ∈ Finset.Icc kStar N,
      penaltyBellmanValue α β γ N j = stopReward α β N j) :
    ∀ m k, kStar - 1 - k ≤ m → 1 ≤ k → k ≤ kStar - 1 →
      penaltyBellmanValue α β γ N k =
        (((kStar - 1 : ℕ) : ℝ) / (N : ℝ)) *
          ((α + β) * tailHarmonic (kStar - 1) N + β - γ) - β ∧
      stopReward α β N k ≤ candContinueOp γ N (penaltyBellmanValue α β γ N) k := by
  have hkStar_ge2 : 2 ≤ kStar := hopt.1
  have hkStar_leN : kStar ≤ N := hopt.2.1
  have hnonneg : 0 ≤ (α + β) * tailHarmonic (kStar - 1) N - (α + γ) := by
    have := (div_le_iff₀ hαβ).mp hopt.2.2.2
    linarith
  intro m
  induction m with
  | zero =>
    intro k hm hk_ge1 hk_le
    have hk_eq : k = kStar - 1 := by omega
    rw [hk_eq]
    have hk_lt_N : kStar - 1 < N := by omega
    have hsucc : kStar - 1 + 1 = kStar := by omega
    have hV_succ : ∀ j ∈ Finset.Icc (kStar - 1 + 1) N,
        penaltyBellmanValue α β γ N j = stopReward α β N j := by
      rw [hsucc]
      exact hV_above
    have hcont_eq := candContinueOp_stopReward (α := α) (β := β) (γ := γ)
      (by omega : 1 ≤ kStar - 1) hk_lt_N.le hV_succ
    have hdiff := candContinueOp_stopReward_sub (α := α) (β := β) (γ := γ)
      (by omega : 1 ≤ kStar - 1) hk_lt_N.le hV_succ
    have hpos_ratio : (0 : ℝ) < ((kStar - 1 : ℕ) : ℝ) / (N : ℝ) :=
      div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
    have hle_stop : stopReward α β N (kStar - 1) ≤
        candContinueOp γ N (penaltyBellmanValue α β γ N) (kStar - 1) := by
      nlinarith
    refine ⟨?_, hle_stop⟩
    rw [penaltyBellmanValue_eq_candBellmanOp α β γ hk_lt_N, candBellmanOp,
      max_eq_right hle_stop, hcont_eq]
  | succ m ih =>
    intro k hm hk_ge1 hk_le
    rcases eq_or_lt_of_le hk_le with rfl | hk_lt_pred
    · exact ih (kStar - 1) (by omega) hk_ge1 le_rfl
    · have hk_lt_N : k < N := by omega
      have hsplit : Finset.Icc (k + 1) N =
          Finset.Icc (k + 1) (kStar - 1) ∪ Finset.Icc kStar N := by
        ext j
        simp only [Finset.mem_Icc, Finset.mem_union]
        omega
      have hdisj : Disjoint (Finset.Icc (k + 1) (kStar - 1)) (Finset.Icc kStar N) := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        have := (Finset.mem_Icc.mp hj1).2
        have := (Finset.mem_Icc.mp hj2).1
        omega
      set Vstar : ℝ :=
        (((kStar - 1 : ℕ) : ℝ) / (N : ℝ)) *
          ((α + β) * tailHarmonic (kStar - 1) N + β - γ) - β
      have hpart1 : ∑ j ∈ Finset.Icc (k + 1) (kStar - 1),
          candTransProb k j * (γ + penaltyBellmanValue α β γ N j) =
          (1 - (k : ℝ) / ((kStar - 1 : ℕ) : ℝ)) * (γ + Vstar) := by
        have hcongr : ∀ j ∈ Finset.Icc (k + 1) (kStar - 1),
            candTransProb k j * (γ + penaltyBellmanValue α β γ N j) =
              candTransProb k j * (γ + Vstar) := by
          intro j hj
          have h1 : k + 1 ≤ j := (Finset.mem_Icc.mp hj).1
          have h2 : j ≤ kStar - 1 := (Finset.mem_Icc.mp hj).2
          rw [(ih j (by omega) (by omega) h2).1]
        rw [Finset.sum_congr rfl hcongr, ← Finset.sum_mul,
          sum_candTransProb hk_ge1 hk_lt_pred.le]
      have hpart2 : ∑ j ∈ Finset.Icc kStar N,
          candTransProb k j * (γ + penaltyBellmanValue α β γ N j) =
          ((k : ℝ) / ((kStar - 1 : ℕ) : ℝ)) * (γ + Vstar) := by
        have hpred1 : kStar - 1 + 1 = kStar := by omega
        have hcongr : ∀ j ∈ Finset.Icc kStar N,
            candTransProb k j * (γ + penaltyBellmanValue α β γ N j) =
              ((k : ℝ) / ((kStar - 1 : ℕ) : ℝ)) *
                (candTransProb (kStar - 1) j * (γ + stopReward α β N j)) := by
          intro j hj
          rw [hV_above j hj]
          have hkm1_0 : ((kStar - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          unfold candTransProb
          field_simp [hkm1_0]
        have hbase_cont :
            ∑ j ∈ Finset.Icc kStar N, candTransProb (kStar - 1) j * (γ + stopReward α β N j) =
              γ + Vstar := by
          have h1 := candContinueOp_stopReward (α := α) (β := β) (γ := γ)
            (by omega : 1 ≤ kStar - 1) (by omega : kStar - 1 ≤ N)
            (V := stopReward α β N) (fun _ _ => rfl)
          unfold candContinueOp at h1
          rw [hpred1] at h1
          linarith
        rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum, hbase_cont]
      have hcont_eq : candContinueOp γ N (penaltyBellmanValue α β γ N) k = Vstar := by
        unfold candContinueOp
        rw [hsplit, Finset.sum_union hdisj, hpart1, hpart2]
        ring
      have hstop_lt : stopReward α β N k < candContinueOp γ N (penaltyBellmanValue α β γ N) k := by
        rw [hcont_eq]
        dsimp only [stopReward, Vstar]
        have hk_lt_cast : (k : ℝ) < ((kStar - 1 : ℕ) : ℝ) := Nat.cast_lt.mpr hk_lt_pred
        have hN0 : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
        have htail_pos : 0 < (α + β) * tailHarmonic (kStar - 1) N + β - γ := by linarith
        have hmul : (α + β) * (k : ℝ) <
            ((kStar - 1 : ℕ) : ℝ) * ((α + β) * tailHarmonic (kStar - 1) N + β - γ) := by
          nlinarith
        rw [div_mul_eq_mul_div]
        exact sub_lt_sub_right (div_lt_div_of_pos_right hmul hN0) β
      refine ⟨?_, hstop_lt.le⟩
      rw [penaltyBellmanValue_eq_candBellmanOp α β γ hk_lt_N, candBellmanOp,
        max_eq_right hstop_lt.le, hcont_eq]

/-- **Theorem `OneDMNIBCP`** (`KSzGSJR_Matrix28iv2026arxiv.tex`, lines 267–277):
Exact backward dynamic programming solution of `\eqref{optrewardeq}` for the best-choice stopping
problem with success reward $\alpha$, wrong-choice penalty $\beta$, and no-choice penalty $\gamma$
($\alpha + \beta > 0$, $N \ge 1$). Letting
$k^\star = \mathrm{optimalThreshold}\ \alpha\ \beta\ \gamma\ N$:
1. For every candidate state $k \in \{k^\star, \ldots, N\}$, stopping is optimal and
   $V(k) = (\alpha + \beta)\frac{k}{N} - \beta$.
2. When $k^\star \le N$, for every candidate state $k \in \{1, \ldots, k^\star - 1\}$, continuing
   is strictly optimal and
   $V(k) = \frac{k^\star - 1}{N}
   \big((\alpha + \beta) H_{k^\star - 1, N} + \beta - \gamma\big) - \beta$. -/
theorem oneDMNIBCP_solution {α β γ : ℝ} (hαβ : 0 < α + β) {N : ℕ} (hN : 1 ≤ N) :
    let kStar := optimalThreshold α β γ N
    (∀ k, kStar ≤ k → k ≤ N →
      penaltyBellmanValue α β γ N k = stopReward α β N k ∧
      candContinueOp γ N (penaltyBellmanValue α β γ N) k ≤ stopReward α β N k) ∧
    (kStar ≤ N → ∀ k, 1 ≤ k → k < kStar →
      penaltyBellmanValue α β γ N k =
        (((kStar - 1 : ℕ) : ℝ) / (N : ℝ)) *
          ((α + β) * tailHarmonic (kStar - 1) N + β - γ) - β ∧
      stopReward α β N k ≤ candContinueOp γ N (penaltyBellmanValue α β γ N) k) := by
  intro kStar
  refine ⟨fun k hkk hkN => oneDMNIBCP_upper hαβ hN (N - k) k le_rfl hkk hkN, ?_⟩
  intro hkStar_le N_k hk1 hlt
  by_cases hgt1 : tailHarmonic 1 N < (α + γ) / (α + β)
  · have heq1 := optimalThreshold_eq_one hN hgt1
    change kStar = 1 at heq1
    omega
  push Not at hgt1
  by_cases hpos : 0 < (α + γ) / (α + β)
  swap
  · have heq := optimalThreshold_eq_succ (N := N) (le_of_not_gt hpos)
    change kStar = N + 1 at heq
    omega
  have hopt := optimalThreshold_isOptimalThreshold hN hpos hgt1
  have hV_above : ∀ j ∈ Finset.Icc (optimalThreshold α β γ N) N,
      penaltyBellmanValue α β γ N j = stopReward α β N j := by
    intro j hj
    have h1 : optimalThreshold α β γ N ≤ j := (Finset.mem_Icc.mp hj).1
    have h2 : j ≤ N := (Finset.mem_Icc.mp hj).2
    exact (oneDMNIBCP_upper hαβ hN (N - j) j le_rfl h1 h2).1
  exact oneDMNIBCP_lower_aux hαβ hN hopt hV_above (kStar - 1 - N_k) N_k le_rfl hk1 (by omega)

end BellmanEquationAndThreshold

section ErrataCounterexample

/-- **Counterexample to Eq. (6)** (`\label{MEPV}`, `KSzGSJR_Matrix28iv2026arxiv.tex:271`):
For $N = 3$ and $\alpha = \beta = \gamma = 1$, $H_{1,3} = 3/2 \ge 1 > 1/2 = H_{2,3}$, so
$k^\star = 2$. The backward dynamic programming solution of `\eqref{optrewardeq}` gives
$V(1) = \frac{1}{3}\big(2 \cdot \frac{3}{2} + 1 - 1\big) - 1 = 0$, whereas the expression printed
in Eq. (6) evaluates to $\frac{2 - 1}{3}\big((1 + 1) H_{2, 3} + 1\big) - 1 = -\frac{1}{3} \ne 0$. -/
theorem mepv_formula_discrepancy_counterexample :
    optimalThreshold 1 1 1 3 = 2 ∧
    penaltyBellmanValue 1 1 1 3 1 = 0 ∧
    (((2 - 1 : ℕ) : ℝ) / (3 : ℝ)) * ((1 + 1) * tailHarmonic 2 3 + 1) - 1 = -(1 / 3 : ℝ) ∧
    penaltyBellmanValue 1 1 1 3 1 ≠
      (((2 - 1 : ℕ) : ℝ) / (3 : ℝ)) * ((1 + 1) * tailHarmonic 2 3 + 1) - 1 := by
  have h13 : tailHarmonic 1 3 = (3 / 2 : ℝ) := by
    rw [tailHarmonic_succ_left (by omega : 1 < 3), tailHarmonic_succ_left (by omega : 2 < 3),
      tailHarmonic_self]
    norm_num
  have h23 : tailHarmonic 2 3 = (1 / 2 : ℝ) := by
    rw [tailHarmonic_succ_left (by omega : 2 < 3), tailHarmonic_self]
    norm_num
  have hopt : IsOptimalThreshold 1 1 1 3 2 := by
    refine ⟨le_rfl, by omega, ?_, ?_⟩ <;> norm_num [h13, h23]
  have hkStar : optimalThreshold 1 1 1 3 = 2 := by
    refine isOptimalThreshold_unique ?_ hopt
    refine optimalThreshold_isOptimalThreshold (by omega) (by norm_num) ?_
    norm_num [h13]
  have hsol := (oneDMNIBCP_solution (α := 1) (β := 1) (γ := 1)
    (by norm_num : (0 : ℝ) < 1 + 1) (by omega : 1 ≤ 3)).2
  rw [hkStar] at hsol
  have hV1 : penaltyBellmanValue 1 1 1 3 1 = 0 := by
    have h := (hsol (by omega : 2 ≤ 3) 1 le_rfl (by omega : 1 < 2)).1
    norm_num [h13] at h
    exact h
  have hprinted : (((2 - 1 : ℕ) : ℝ) / (3 : ℝ)) * ((1 + 1) * tailHarmonic 2 3 + 1) - 1 =
      -(1 / 3 : ℝ) := by
    norm_num [h23]
  refine ⟨hkStar, hV1, hprinted, ?_⟩
  rw [hV1, hprinted]
  norm_num

end ErrataCounterexample

end Papers.arxiv_2604_25696
