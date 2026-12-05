module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Park Junhu, Youngsoo Ha, Myungjoo Kang,
   "Continuum dynamics from quantised interaction rules", arXiv:2604.06947,
   https://arxiv.org/abs/2604.06947. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_06947.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Data.Fintype.Card
import Mathlib.Basic.Real.Basic

/-!
# Discrete Shannon Entropy and Bistochastic Level Mixing

Formalization of the Supplementary Information of Park, Ha, and Kang (`arXiv:2604.06947`):
empirical level distributions, discrete Shannon entropy functional,
log-count / effective-level-count identity, empirical level-transition
matrix, bistochasticity row-sum defect, weak and strict Shannon entropy increase under doubly
stochastic level mixing, and one-step entropy production rate.

## Main declarations

- `Papers.arxiv_2604_06947.levelCount`, `Papers.arxiv_2604_06947.levelProb`,
  `Papers.arxiv_2604_06947.discreteLevelEntropy`,
  `Papers.arxiv_2604_06947.effectiveLevelCount`,
  `Papers.arxiv_2604_06947.discreteEntropyRate`.
- `Papers.arxiv_2604_06947.discreteLevelEntropy_uniform`,
  `Papers.arxiv_2604_06947.discreteLevelEntropy_eq_log_effectiveLevelCount`.
- `Papers.arxiv_2604_06947.transitionCount`,
  `Papers.arxiv_2604_06947.levelTransitionMatrix`,
  `Papers.arxiv_2604_06947.levelTransitionMatrix_col_sum_eq_one`,
  `Papers.arxiv_2604_06947.levelProb_succ_eq_mul`,
  `Papers.arxiv_2604_06947.rowSumDefect`,
  `Papers.arxiv_2604_06947.rowSumDefect_eq_zero_iff`.
- `Papers.arxiv_2604_06947.discreteLevelEntropy_mono_of_doublyStochastic`,
  `Papers.arxiv_2604_06947.discreteLevelEntropy_strict_mono_of_doublyStochastic`,
  `Papers.arxiv_2604_06947.discreteLevelEntropy_mono_of_levelTransitionMatrix`,
  `Papers.arxiv_2604_06947.discreteLevelEntropy_strict_mono_of_levelTransitionMatrix`.

## Source correspondence

- `main.tex` (`arXiv:2604.06947`, Supplementary Information):
  - `\label{eq:pk_definition}`, `\label{eq:discrete_entropy}`: `levelCount`, `levelProb`,
    `discreteLevelEntropy`.
  - `\label{prop:log_count}`, `\label{eq:neff}`: `effectiveLevelCount`,
    `discreteLevelEntropy_uniform`, `discreteLevelEntropy_eq_log_effectiveLevelCount`.
  - `\label{def:level_transition}`,
    `\label{rem:doubly_stochastic_condition}`: `transitionCount`, `levelTransitionMatrix`,
    `levelTransitionMatrix_col_sum_eq_one`, `levelProb_succ_eq_mul`, `rowSumDefect`,
    `rowSumDefect_eq_zero_iff`.
  - `\label{thm:entropy_increase}`, `\label{eq:entropy_strict}`:
    `discreteLevelEntropy_mono_of_doublyStochastic`,
    `discreteLevelEntropy_strict_mono_of_doublyStochastic`,
    `discreteLevelEntropy_mono_of_levelTransitionMatrix`,
    `discreteLevelEntropy_strict_mono_of_levelTransitionMatrix`.
  - `\label{def:entropy_rate}`, `\label{eq:entropy_rate}`: `discreteEntropyRate`.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2604_06947

open scoped BigOperators

variable {N : ℕ} [NeZero N]

/-! ### 1. Discrete Entropy Functional and Log-Count Structure (Proposition S1) -/

section DiscreteEntropyFunctional

/-- Number of grid cells $c_k = \#\{i \in \mathbb{Z}/N\mathbb{Z} \mid q_i = k\}$ occupying
quantised level $k$. -/
def levelCount (q : ZMod N → ℤ) (k : ℤ) : ℕ :=
  (Finset.univ.filter (fun i : ZMod N ↦ q i = k)).card

theorem levelCount_def (q : ZMod N → ℤ) (k : ℤ) :
    levelCount q k = (Finset.univ.filter (fun i : ZMod N ↦ q i = k)).card := rfl

/-- Empirical level probability $p_k = c_k / N$. -/
noncomputable def levelProb (q : ZMod N → ℤ) (k : ℤ) : ℝ :=
  (levelCount q k : ℝ) / (N : ℝ)

theorem levelProb_def (q : ZMod N → ℤ) (k : ℤ) :
    levelProb q k = (levelCount q k : ℝ) / (N : ℝ) := rfl

theorem levelProb_nonneg (q : ZMod N → ℤ) (k : ℤ) :
    0 ≤ levelProb q k :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem levelCount_eq_zero_of_notMem_image (q : ZMod N → ℤ) {k : ℤ}
    (hk : k ∉ Finset.univ.image q) : levelCount q k = 0 := by
  rw [levelCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _ hi
  exact hk (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)

theorem levelProb_eq_zero_of_notMem_image (q : ZMod N → ℤ) {k : ℤ}
    (hk : k ∉ Finset.univ.image q) : levelProb q k = 0 := by
  simp [levelProb_def, levelCount_eq_zero_of_notMem_image q hk]

/-- Discrete Shannon entropy $S(q) = -\sum_k p_k \log p_k = \sum_{k \in \mathrm{im}(q)}
\mathrm{negMulLog}(p_k)$ of the empirical level distribution. -/
noncomputable def discreteLevelEntropy (q : ZMod N → ℤ) : ℝ :=
  ∑ k ∈ Finset.univ.image q, Real.negMulLog (levelProb q k)

theorem discreteLevelEntropy_def (q : ZMod N → ℤ) :
    discreteLevelEntropy q = ∑ k ∈ Finset.univ.image q, Real.negMulLog (levelProb q k) := rfl

/-- Summing `Real.negMulLog (levelProb q k)` over any finite superset $K \supseteq \mathrm{im}(q)$
gives `discreteLevelEntropy q`, since $\mathrm{negMulLog}(0) = 0$. -/
theorem discreteLevelEntropy_eq_sum_superset (q : ZMod N → ℤ) {K : Finset ℤ}
    (hK : Finset.univ.image q ⊆ K) :
    discreteLevelEntropy q = ∑ k ∈ K, Real.negMulLog (levelProb q k) := by
  rw [discreteLevelEntropy_def]
  refine Finset.sum_subset hK fun k _ hk ↦ ?_
  rw [levelProb_eq_zero_of_notMem_image q hk, Real.negMulLog_zero]

/-- Effective number of occupied levels $N_{\mathrm{eff}}(q) = \exp(S(q))$. -/
noncomputable def effectiveLevelCount (q : ZMod N → ℤ) : ℝ :=
  Real.exp (discreteLevelEntropy q)

theorem effectiveLevelCount_def (q : ZMod N → ℤ) :
    effectiveLevelCount q = Real.exp (discreteLevelEntropy q) := rfl

/-- **Proposition S1 (i)**: If $p$ is uniform ($p_k = 1/m$) on $m > 0$ occupied levels, then
$S(q) = \log m$. -/
theorem discreteLevelEntropy_uniform (q : ZMod N → ℤ) {m : ℕ} (hm : 0 < m)
    (hcard : (Finset.univ.image q).card = m)
    (hunif : ∀ k ∈ Finset.univ.image q, levelProb q k = 1 / (m : ℝ)) :
    discreteLevelEntropy q = Real.log (m : ℝ) := by
  rw [discreteLevelEntropy_def]
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  calc
    ∑ k ∈ Finset.univ.image q, Real.negMulLog (levelProb q k)
      = ∑ _k ∈ Finset.univ.image q, Real.negMulLog (1 / (m : ℝ)) :=
        Finset.sum_congr rfl fun k hk ↦ by rw [hunif k hk]
    _ = (m : ℝ) * Real.negMulLog (1 / (m : ℝ)) := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul]
    _ = (m : ℝ) * (-(1 / (m : ℝ)) * Real.log (1 / (m : ℝ))) := by rw [Real.negMulLog]
    _ = -Real.log (1 / (m : ℝ)) := by field_simp [hm0]
    _ = Real.log (m : ℝ) := by rw [one_div, Real.log_inv, neg_neg]

/-- **Proposition S1 (ii)**: $S(q) = \log N_{\mathrm{eff}}(q)$ by construction. -/
theorem discreteLevelEntropy_eq_log_effectiveLevelCount (q : ZMod N → ℤ) :
    discreteLevelEntropy q = Real.log (effectiveLevelCount q) := by
  rw [effectiveLevelCount_def, Real.log_exp]

/-- One-step discrete entropy production rate $\dot{S}^{n+1/2} = (S^{n+1} - S^n)/\Delta t$. -/
noncomputable def discreteEntropyRate (dt : ℝ) (q qNext : ZMod N → ℤ) : ℝ :=
  (discreteLevelEntropy qNext - discreteLevelEntropy q) / dt

theorem discreteEntropyRate_def (dt : ℝ) (q qNext : ZMod N → ℤ) :
    discreteEntropyRate dt q qNext = (discreteLevelEntropy qNext - discreteLevelEntropy q) / dt :=
  rfl

end DiscreteEntropyFunctional

/-! ### 2. Definition S2: Empirical Level-Transition Matrix -/

section LevelTransitionMatrix

/-- One-step transition count $N_{k'k} = \#\{i \mid q_i^n = k \text{ and } q_i^{n+1} = k'\}$. -/
def transitionCount (q qNext : ZMod N → ℤ) (k' k : ℤ) : ℕ :=
  (Finset.univ.filter (fun i : ZMod N ↦ q i = k ∧ qNext i = k')).card

theorem transitionCount_def (q qNext : ZMod N → ℤ) (k' k : ℤ) :
    transitionCount q qNext k' k =
      (Finset.univ.filter (fun i : ZMod N ↦ q i = k ∧ qNext i = k')).card := rfl

/-- Empirical level-transition matrix $M_{k'k} = N_{k'k} / c_k$ when $c_k > 0$, and $0$ when
$c_k = 0$. -/
noncomputable def levelTransitionMatrix (q qNext : ZMod N → ℤ) (k' k : ℤ) : ℝ :=
  if 0 < levelCount q k then (transitionCount q qNext k' k : ℝ) / (levelCount q k : ℝ) else 0

theorem levelTransitionMatrix_def (q qNext : ZMod N → ℤ) (k' k : ℤ) :
    levelTransitionMatrix q qNext k' k =
      if 0 < levelCount q k then (transitionCount q qNext k' k : ℝ) / (levelCount q k : ℝ)
      else 0 := rfl

theorem levelTransitionMatrix_nonneg (q qNext : ZMod N → ℤ) (k' k : ℤ) :
    0 ≤ levelTransitionMatrix q qNext k' k := by
  rw [levelTransitionMatrix_def]
  split_ifs
  · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · exact le_rfl

/-- Partition identity $\sum_{k' \in \mathrm{im}(q^{n+1})} N_{k'k} = c_k$. -/
theorem sum_transitionCount_left (q qNext : ZMod N → ℤ) (k : ℤ) :
    ∑ k' ∈ Finset.univ.image qNext, transitionCount q qNext k' k = levelCount q k := by
  simp only [transitionCount_def, levelCount_def]
  rw [← Finset.card_biUnion]
  · congr 1
    ext i
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_filter]
    constructor
    · rintro ⟨k', ⟨_, _⟩, hq, _⟩; exact hq
    · intro hq; exact ⟨qNext i, ⟨i, rfl⟩, hq, rfl⟩
  · intro k₁ _ k₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_filter]
    intro i _ h1 h2
    exact hne (h1.2.symm.trans h2.2)

/-- Partition identity $\sum_{k \in \mathrm{im}(q^n)} N_{k'k} = c_{k'}^{n+1}$. -/
theorem sum_transitionCount_right (q qNext : ZMod N → ℤ) (k' : ℤ) :
    ∑ k ∈ Finset.univ.image q, transitionCount q qNext k' k = levelCount qNext k' := by
  simp only [transitionCount_def, levelCount_def]
  rw [← Finset.card_biUnion]
  · congr 1
    ext i
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_filter]
    constructor
    · rintro ⟨k, ⟨_, _⟩, _, hq'⟩; exact hq'
    · intro hq'; exact ⟨q i, ⟨i, rfl⟩, rfl, hq'⟩
  · intro k₁ _ k₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_filter]
    intro i _ h1 h2
    exact hne (h1.1.symm.trans h2.1)

/-- **Definition S2 (Column stochasticity on occupied levels)**:
Whenever $c_k^n > 0$, $\sum_{k' \in \mathrm{im}(q^{n+1})} M_{k'k}^n = 1$. -/
theorem levelTransitionMatrix_col_sum_eq_one (q qNext : ZMod N → ℤ) {k : ℤ}
    (hk : 0 < levelCount q k) :
    ∑ k' ∈ Finset.univ.image qNext, levelTransitionMatrix q qNext k' k = 1 := by
  simp only [levelTransitionMatrix_def, hk, ↓reduceIte, ← Finset.sum_div]
  have hsum : ∑ k' ∈ Finset.univ.image qNext, (transitionCount q qNext k' k : ℝ) =
      (levelCount q k : ℝ) := by
    exact_mod_cast sum_transitionCount_left q qNext k
  rw [hsum]
  exact div_self (Nat.cast_ne_zero.mpr hk.ne')

/-- **Definition S2 (Exact Markov pushforward $p^{n+1} = M^n p^n$)**:
For every level $k'$, $p_{k'}^{n+1} = \sum_{k \in \mathrm{im}(q^n)} M_{k'k}^n p_k^n$. -/
theorem levelProb_succ_eq_mul (q qNext : ZMod N → ℤ) (k' : ℤ) :
    levelProb qNext k' =
      ∑ k ∈ Finset.univ.image q, levelTransitionMatrix q qNext k' k * levelProb q k := by
  rw [levelProb_def, ← sum_transitionCount_right q qNext k', Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [levelTransitionMatrix_def, levelProb_def]
  split_ifs with hk
  · have hck : (levelCount q k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    field_simp [hck]
  · have hck0 : levelCount q k = 0 := Nat.eq_zero_of_not_pos hk
    have htc0 : transitionCount q qNext k' k = 0 := by
      rw [← Nat.le_zero, ← hck0]
      exact Finset.card_le_card (fun i hi ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2.1⟩)
    simp [hck0, htc0]

/-- Row-sum bistochasticity defect
$\rho^n = \max_{k' \in K} \left|\sum_{k \in K} M_{k'k}^n - 1\right|$ on a nonempty finite set of
levels $K$. -/
noncomputable def rowSumDefect (q qNext : ZMod N → ℤ) (K : Finset ℤ) (hK : K.Nonempty) : ℝ :=
  K.sup' hK fun k' ↦ |∑ k ∈ K, levelTransitionMatrix q qNext k' k - 1|

theorem rowSumDefect_def (q qNext : ZMod N → ℤ) (K : Finset ℤ) (hK : K.Nonempty) :
    rowSumDefect q qNext K hK =
      K.sup' hK fun k' ↦ |∑ k ∈ K, levelTransitionMatrix q qNext k' k - 1| := rfl

theorem rowSumDefect_nonneg (q qNext : ZMod N → ℤ) (K : Finset ℤ) (hK : K.Nonempty) :
    0 ≤ rowSumDefect q qNext K hK := by
  obtain ⟨k', hk'⟩ := hK
  exact le_trans (abs_nonneg _) (Finset.le_sup' (f := fun j ↦
    |∑ k ∈ K, levelTransitionMatrix q qNext j k - 1|) hk')

theorem rowSumDefect_eq_zero_iff (q qNext : ZMod N → ℤ) (K : Finset ℤ) (hK : K.Nonempty) :
    rowSumDefect q qNext K hK = 0 ↔
      ∀ k' ∈ K, ∑ k ∈ K, levelTransitionMatrix q qNext k' k = 1 := by
  rw [rowSumDefect_def]
  constructor
  · intro h0 k' hk'
    have hle : |∑ k ∈ K, levelTransitionMatrix q qNext k' k - 1| ≤ 0 :=
      h0 ▸ Finset.le_sup' (f := fun j ↦ |∑ k ∈ K, levelTransitionMatrix q qNext j k - 1|) hk'
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)
  · intro hall
    refine le_antisymm ?_ (rowSumDefect_nonneg q qNext K hK)
    rw [Finset.sup'_le_iff]
    intro k' hk'
    simp [hall k' hk']

end LevelTransitionMatrix

/-! ### 3. Theorem S5: Discrete Entropy Increase under Bistochastic Level Mixing -/

section EntropyIncrease

/-- **Theorem S5 (Weak entropy increase under doubly stochastic level mixing)**:
If $M$ is doubly stochastic on a finite superset $K$ of the occupied levels of $q^n$ and $q^{n+1}$
and maps $p^n$ to $p^{n+1}$, then $S(q^{n+1}) \ge S(q^n)$. -/
theorem discreteLevelEntropy_mono_of_doublyStochastic (q qNext : ZMod N → ℤ)
    (K : Finset ℤ) (hK : Finset.univ.image q ⊆ K) (hKNext : Finset.univ.image qNext ⊆ K)
    (M : ℤ → ℤ → ℝ) (hM_nonneg : ∀ k' ∈ K, ∀ k ∈ K, 0 ≤ M k' k)
    (hM_col : ∀ k ∈ K, ∑ k' ∈ K, M k' k = 1)
    (hM_row : ∀ k' ∈ K, ∑ k ∈ K, M k' k = 1)
    (hstep : ∀ k' ∈ K, levelProb qNext k' = ∑ k ∈ K, M k' k * levelProb q k) :
    discreteLevelEntropy q ≤ discreteLevelEntropy qNext := by
  rw [discreteLevelEntropy_eq_sum_superset q hK, discreteLevelEntropy_eq_sum_superset qNext hKNext]
  have hjensen : ∀ k' ∈ K,
      ∑ k ∈ K, M k' k * Real.negMulLog (levelProb q k) ≤
        Real.negMulLog (levelProb qNext k') := by
    intro k' hk'
    rw [hstep k' hk']
    exact Real.concaveOn_negMulLog.le_map_sum
      (fun k hk ↦ hM_nonneg k' hk' k hk) (hM_row k' hk')
      (fun k _ ↦ Set.mem_Ici.mpr (levelProb_nonneg q k))
  calc
    ∑ k ∈ K, Real.negMulLog (levelProb q k)
      = ∑ k ∈ K, (∑ k' ∈ K, M k' k) * Real.negMulLog (levelProb q k) := by
        refine Finset.sum_congr rfl fun k hk ↦ by rw [hM_col k hk, one_mul]
    _ = ∑ k ∈ K, ∑ k' ∈ K, M k' k * Real.negMulLog (levelProb q k) := by
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_mul K (fun k' ↦ M k' k) _
    _ = ∑ k' ∈ K, ∑ k ∈ K, M k' k * Real.negMulLog (levelProb q k) := Finset.sum_comm
    _ ≤ ∑ k' ∈ K, Real.negMulLog (levelProb qNext k') := Finset.sum_le_sum hjensen

/-- **Theorem S5 (Strict entropy increase when $p^{n+1}$ is not a permutation of $p^n$)**:
Under the hypotheses of `discreteLevelEntropy_mono_of_doublyStochastic`, if $p^{n+1}$ is not a
permutation of $p^n$ on $K$, then $S(q^{n+1}) > S(q^n)$. -/
theorem discreteLevelEntropy_strict_mono_of_doublyStochastic (q qNext : ZMod N → ℤ)
    (K : Finset ℤ) (hK : Finset.univ.image q ⊆ K) (hKNext : Finset.univ.image qNext ⊆ K)
    (M : ℤ → ℤ → ℝ) (hM_nonneg : ∀ k' ∈ K, ∀ k ∈ K, 0 ≤ M k' k)
    (hM_col : ∀ k ∈ K, ∑ k' ∈ K, M k' k = 1)
    (hM_row : ∀ k' ∈ K, ∑ k ∈ K, M k' k = 1)
    (hstep : ∀ k' ∈ K, levelProb qNext k' = ∑ k ∈ K, M k' k * levelProb q k)
    (hnot_perm : ¬ ∃ σ : Equiv.Perm K, ∀ k : K, levelProb qNext (σ k) = levelProb q k) :
    discreteLevelEntropy q < discreteLevelEntropy qNext := by
  have hle := discreteLevelEntropy_mono_of_doublyStochastic q qNext K hK hKNext M
    hM_nonneg hM_col hM_row hstep
  refine lt_of_le_of_ne hle ?_
  intro heq
  rw [discreteLevelEntropy_eq_sum_superset q hK,
    discreteLevelEntropy_eq_sum_superset qNext hKNext] at heq
  have hjensen : ∀ k' ∈ K,
      ∑ k ∈ K, M k' k * Real.negMulLog (levelProb q k) ≤
        Real.negMulLog (levelProb qNext k') := by
    intro k' hk'
    rw [hstep k' hk']
    exact Real.concaveOn_negMulLog.le_map_sum
      (fun k hk ↦ hM_nonneg k' hk' k hk) (hM_row k' hk')
      (fun k _ ↦ Set.mem_Ici.mpr (levelProb_nonneg q k))
  have hsum_eq :
      ∑ k' ∈ K, ∑ k ∈ K, M k' k * Real.negMulLog (levelProb q k) =
        ∑ k' ∈ K, Real.negMulLog (levelProb qNext k') := by
    calc
      ∑ k' ∈ K, ∑ k ∈ K, M k' k * Real.negMulLog (levelProb q k)
        = ∑ k ∈ K, ∑ k' ∈ K, M k' k * Real.negMulLog (levelProb q k) := Finset.sum_comm
      _ = ∑ k ∈ K, (∑ k' ∈ K, M k' k) * Real.negMulLog (levelProb q k) := by
          refine Finset.sum_congr rfl fun k _ ↦ (Finset.sum_mul K (fun k' ↦ M k' k) _).symm
      _ = ∑ k ∈ K, Real.negMulLog (levelProb q k) := by
          refine Finset.sum_congr rfl fun k hk ↦ by rw [hM_col k hk, one_mul]
      _ = ∑ k' ∈ K, Real.negMulLog (levelProb qNext k') := heq
  have hpoint_eq : ∀ k' ∈ K,
      ∑ k ∈ K, M k' k * Real.negMulLog (levelProb q k) =
        Real.negMulLog (levelProb qNext k') :=
    (Finset.sum_eq_sum_iff_of_le hjensen).mp hsum_eq
  -- Strict concavity forces p_k = p'_{k'} whenever M_{k'k} > 0
  have hsupp_eq : ∀ k' ∈ K, ∀ k ∈ K, 0 < M k' k → levelProb q k = levelProb qNext k' := by
    intro k' hk' k hk hMpos
    let K₀ : Finset ℤ := K.filter (fun j ↦ 0 < M k' j)
    have hK₀_sub : K₀ ⊆ K := Finset.filter_subset _ K
    have hrow₀ : ∑ j ∈ K₀, M k' j = 1 := by
      rw [← hM_row k' hk']
      exact Finset.sum_subset hK₀_sub fun j hj hj₀ ↦ by
        have hle0 : M k' j ≤ 0 := by
          simpa [K₀, Finset.mem_filter, hj] using hj₀
        exact le_antisymm hle0 (hM_nonneg k' hk' j hj)
    have hstep₀ : levelProb qNext k' = ∑ j ∈ K₀, M k' j * levelProb q j := by
      rw [hstep k' hk']
      symm
      exact Finset.sum_subset hK₀_sub fun j hj hj₀ ↦ by
        have hle0 : M k' j ≤ 0 := by
          simpa [K₀, Finset.mem_filter, hj] using hj₀
        rw [le_antisymm hle0 (hM_nonneg k' hk' j hj), zero_mul]
    have h1 :
        Real.negMulLog (∑ j ∈ K₀, M k' j • levelProb q j) =
          ∑ j ∈ K₀, M k' j • Real.negMulLog (levelProb q j) := by
      simp only [smul_eq_mul, ← hstep₀]
      symm
      calc
        ∑ j ∈ K₀, M k' j * Real.negMulLog (levelProb q j)
          = ∑ j ∈ K, M k' j * Real.negMulLog (levelProb q j) := by
            exact Finset.sum_subset hK₀_sub fun j hj hj₀ ↦ by
              have hle0 : M k' j ≤ 0 := by
                simpa [K₀, Finset.mem_filter, hj] using hj₀
              rw [le_antisymm hle0 (hM_nonneg k' hk' j hj), zero_mul]
        _ = Real.negMulLog (levelProb qNext k') := hpoint_eq k' hk'
    have hconst := (Real.strictConcaveOn_negMulLog.map_sum_eq_iff
      (fun j hj ↦ (Finset.mem_filter.mp hj).2) hrow₀
      (fun j _ ↦ Set.mem_Ici.mpr (levelProb_nonneg q j))).mp h1
    rw [hstep₀]
    exact hconst k (Finset.mem_filter.mpr ⟨hk, hMpos⟩)
  -- Hence every level value v has equal fiber cardinalities in K under p and pNext
  have hfiber_le : ∀ v : ℝ,
      (K.filter (fun k ↦ levelProb q k = v)).card ≤
        (K.filter (fun k' ↦ levelProb qNext k' = v)).card := by
    intro v
    set A := K.filter (fun k ↦ levelProb q k = v)
    set B := K.filter (fun k' ↦ levelProb qNext k' = v)
    have hA_sub : A ⊆ K := Finset.filter_subset _ K
    have hB_sub : B ⊆ K := Finset.filter_subset _ K
    have hcardA : (A.card : ℝ) = ∑ k ∈ A, ∑ k' ∈ K, M k' k := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp [hM_col k (hA_sub hk)]
    have hzero_off : ∀ k ∈ A, ∀ k' ∈ K, k' ∉ B → M k' k = 0 := by
      intro k hk k' hk' hk'B
      by_contra hne
      have hpos : 0 < M k' k := lt_of_le_of_ne (hM_nonneg k' hk' k (hA_sub hk)) (Ne.symm hne)
      have heq_v : levelProb qNext k' = v :=
        (hsupp_eq k' hk' k (hA_sub hk) hpos).symm.trans (Finset.mem_filter.mp hk).2
      exact hk'B (Finset.mem_filter.mpr ⟨hk', heq_v⟩)
    have hA_eq_AB : ∑ k ∈ A, ∑ k' ∈ K, M k' k = ∑ k ∈ A, ∑ k' ∈ B, M k' k := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      symm
      exact Finset.sum_subset hB_sub fun k' hk' hk'B ↦ hzero_off k hk k' hk' hk'B
    have hAB_le_KB : ∑ k ∈ A, ∑ k' ∈ B, M k' k ≤ ∑ k ∈ K, ∑ k' ∈ B, M k' k := by
      rw [Finset.sum_comm, Finset.sum_comm (s := K)]
      refine Finset.sum_le_sum fun k' hk' ↦ ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg hA_sub fun k hk _ ↦
        hM_nonneg k' (hB_sub hk') k hk
    have hKB_eq_B : ∑ k ∈ K, ∑ k' ∈ B, M k' k = (B.card : ℝ) := by
      rw [Finset.sum_comm, Finset.card_eq_sum_ones, Nat.cast_sum]
      refine Finset.sum_congr rfl fun k' hk' ↦ ?_
      simp [hM_row k' (hB_sub hk')]
    have hreal : (A.card : ℝ) ≤ (B.card : ℝ) := by linarith
    exact Nat.cast_le.mp hreal
  have hfiber_eq : ∀ v : ℝ,
      (K.filter (fun k ↦ levelProb q k = v)).card =
        (K.filter (fun k' ↦ levelProb qNext k' = v)).card := by
    intro v
    by_contra hne
    have hlt : (K.filter (fun k ↦ levelProb q k = v)).card <
        (K.filter (fun k' ↦ levelProb qNext k' = v)).card :=
      lt_of_le_of_ne (hfiber_le v) hne
    let V : Finset ℝ := (K.image (levelProb q)) ∪ (K.image (levelProb qNext))
    have hvV : v ∈ V := by
      by_cases hvA : (K.filter (fun k ↦ levelProb q k = v)).Nonempty
      · obtain ⟨k, hk⟩ := hvA
        exact Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨k, (Finset.mem_filter.mp hk).1, (Finset.mem_filter.mp hk).2⟩)
      · rw [Finset.not_nonempty_iff_eq_empty] at hvA
        have hposB : 0 < (K.filter (fun k' ↦ levelProb qNext k' = v)).card := by
          rw [hvA, Finset.card_empty] at hlt; exact hlt
        obtain ⟨k', hk'⟩ := Finset.card_pos.mp hposB
        exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨k', (Finset.mem_filter.mp hk').1, (Finset.mem_filter.mp hk').2⟩)
    have hsumA : ∑ w ∈ V, (K.filter (fun k ↦ levelProb q k = w)).card = K.card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext k; simp only [Finset.mem_biUnion, Finset.mem_filter]
        exact ⟨fun ⟨_, _, hk, _⟩ ↦ hk, fun hk ↦
          ⟨levelProb q k, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hk), hk, rfl⟩⟩
      · intro w₁ _ w₂ _ hw
        dsimp only [Function.onFun]
        rw [Finset.disjoint_filter]; intro k _ h1 h2; exact hw (h1.symm.trans h2)
    have hsumB : ∑ w ∈ V, (K.filter (fun k' ↦ levelProb qNext k' = w)).card = K.card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext k'; simp only [Finset.mem_biUnion, Finset.mem_filter]
        exact ⟨fun ⟨_, _, hk', _⟩ ↦ hk', fun hk' ↦
          ⟨levelProb qNext k', Finset.mem_union_right _ (Finset.mem_image_of_mem _ hk'), hk', rfl⟩⟩
      · intro w₁ _ w₂ _ hw
        dsimp only [Function.onFun]
        rw [Finset.disjoint_filter]; intro k' _ h1 h2; exact hw (h1.symm.trans h2)
    have hstrict := Finset.sum_lt_sum (fun w _ ↦ hfiber_le w) ⟨v, hvV, hlt⟩
    omega
  -- Build a bijection σ : K ≃ K preserving levelProb via fiber equivalences
  have hsubtype_fiber : ∀ v : ℝ,
      Fintype.card { k : K // levelProb q k.1 = v } =
        Fintype.card { k' : K // levelProb qNext k'.1 = v } := by
    intro v
    have h1 : Fintype.card { k : K // levelProb q k.1 = v } =
        (K.filter (fun k ↦ levelProb q k = v)).card := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr ⟨fun x ↦ ⟨x.1.1, Finset.mem_filter.mpr ⟨x.1.2, x.2⟩⟩,
        fun y ↦ ⟨⟨y.1, (Finset.mem_filter.mp y.2).1⟩, (Finset.mem_filter.mp y.2).2⟩,
        fun x ↦ by ext; rfl, fun y ↦ by ext; rfl⟩
    have h2 : Fintype.card { k' : K // levelProb qNext k'.1 = v } =
        (K.filter (fun k' ↦ levelProb qNext k' = v)).card := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr ⟨fun x ↦ ⟨x.1.1, Finset.mem_filter.mpr ⟨x.1.2, x.2⟩⟩,
        fun y ↦ ⟨⟨y.1, (Finset.mem_filter.mp y.2).1⟩, (Finset.mem_filter.mp y.2).2⟩,
        fun x ↦ by ext; rfl, fun y ↦ by ext; rfl⟩
    rw [h1, h2, hfiber_eq v]
  let e : K ≃ K :=
    (Equiv.sigmaFiberEquiv (fun k : K ↦ levelProb q k.1)).symm.trans
      ((Equiv.sigmaCongrRight fun v ↦ Fintype.equivOfCardEq (hsubtype_fiber v)).trans
        (Equiv.sigmaFiberEquiv (fun k' : K ↦ levelProb qNext k'.1)))
  refine hnot_perm ⟨e, fun k ↦ ?_⟩
  have h1 : (Equiv.sigmaFiberEquiv (fun x : K ↦ levelProb q x.1)).symm k =
      ⟨levelProb q k.1, ⟨k, rfl⟩⟩ := rfl
  simp only [e, Equiv.trans_apply, h1, Equiv.sigmaCongrRight_apply,
    Equiv.sigmaFiberEquiv_apply]
  exact ((Fintype.equivOfCardEq (hsubtype_fiber (levelProb q k.1))) ⟨k, rfl⟩).2

/-- **Theorem S5 specialized directly to the empirical level-transition matrix $M^n$**:
restricting $M^n$ to the finite support union
$K = \mathrm{im}(q^n) \cup \mathrm{im}(q^{n+1})$ (matching the paper's proof), if $M^n$ is
doubly stochastic on $K$, then $S(q^{n+1}) \ge S(q^n)$. -/
theorem discreteLevelEntropy_mono_of_levelTransitionMatrix (q qNext : ZMod N → ℤ)
    (hcol : ∀ k ∈ Finset.univ.image q ∪ Finset.univ.image qNext,
      ∑ k' ∈ Finset.univ.image q ∪ Finset.univ.image qNext,
        levelTransitionMatrix q qNext k' k = 1)
    (hrow : ∀ k' ∈ Finset.univ.image q ∪ Finset.univ.image qNext,
      ∑ k ∈ Finset.univ.image q ∪ Finset.univ.image qNext,
        levelTransitionMatrix q qNext k' k = 1) :
    discreteLevelEntropy q ≤ discreteLevelEntropy qNext := by
  let K := Finset.univ.image q ∪ Finset.univ.image qNext
  refine discreteLevelEntropy_mono_of_doublyStochastic q qNext K
    Finset.subset_union_left Finset.subset_union_right (levelTransitionMatrix q qNext)
    (fun k' _ k _ ↦ levelTransitionMatrix_nonneg q qNext k' k)
    hcol hrow (fun k' _ ↦ ?_)
  rw [levelProb_succ_eq_mul q qNext k']
  refine Finset.sum_subset Finset.subset_union_left fun k _ hk ↦ ?_
  rw [levelProb_eq_zero_of_notMem_image q hk, mul_zero]

/-- **Theorem S5 (Strict increase) specialized directly to $M^n$**:
if $M^n$ is doubly stochastic on the finite support union
$K = \mathrm{im}(q^n) \cup \mathrm{im}(q^{n+1})$ and $p^{n+1}$ is not a permutation of $p^n$ on
$K$, then $S(q^{n+1}) > S(q^n)$. -/
theorem discreteLevelEntropy_strict_mono_of_levelTransitionMatrix (q qNext : ZMod N → ℤ)
    (hcol : ∀ k ∈ Finset.univ.image q ∪ Finset.univ.image qNext,
      ∑ k' ∈ Finset.univ.image q ∪ Finset.univ.image qNext,
        levelTransitionMatrix q qNext k' k = 1)
    (hrow : ∀ k' ∈ Finset.univ.image q ∪ Finset.univ.image qNext,
      ∑ k ∈ Finset.univ.image q ∪ Finset.univ.image qNext,
        levelTransitionMatrix q qNext k' k = 1)
    (hnot_perm : ¬ ∃ σ : Equiv.Perm (↑(Finset.univ.image q ∪ Finset.univ.image qNext) : Set ℤ),
      ∀ k : (↑(Finset.univ.image q ∪ Finset.univ.image qNext) : Set ℤ),
        levelProb qNext (σ k) = levelProb q k) :
    discreteLevelEntropy q < discreteLevelEntropy qNext := by
  let K := Finset.univ.image q ∪ Finset.univ.image qNext
  refine discreteLevelEntropy_strict_mono_of_doublyStochastic q qNext K
    Finset.subset_union_left Finset.subset_union_right (levelTransitionMatrix q qNext)
    (fun k' _ k _ ↦ levelTransitionMatrix_nonneg q qNext k' k)
    hcol hrow (fun k' _ ↦ ?_) hnot_perm
  rw [levelProb_succ_eq_mul q qNext k']
  refine Finset.sum_subset Finset.subset_union_left fun k _ hk ↦ ?_
  rw [levelProb_eq_zero_of_notMem_image q hk, mul_zero]

/-- Non-vacuity witness for Theorem S5
(`discreteLevelEntropy_strict_mono_of_levelTransitionMatrix`):
on `ZMod 6`, transitioning from $q = (0, 0, 0, 0, 1, 1)$ ($p = (2/3, 1/3)$) to
$q' = (0, 0, 1, 1, 0, 1)$ ($p' = (1/2, 1/2)$) induces the exact doubly stochastic level-transition
matrix $M = \begin{pmatrix} 1/2 & 1/2 \\ 1/2 & 1/2 \end{pmatrix}$ on $\{0, 1\}$ with
$S(q) < S(q')$. -/
theorem discreteLevelEntropy_strict_mono_witness :
    let q : ZMod 6 → ℤ := fun i ↦ if i.val < 4 then 0 else 1
    let qNext : ZMod 6 → ℤ := fun i ↦ if i.val = 0 ∨ i.val = 1 ∨ i.val = 4 then 0 else 1
    discreteLevelEntropy q < discreteLevelEntropy qNext := by
  dsimp only
  set q : ZMod 6 → ℤ := fun i ↦ if i.val < 4 then 0 else 1
  set qNext : ZMod 6 → ℤ := fun i ↦ if i.val = 0 ∨ i.val = 1 ∨ i.val = 4 then 0 else 1
  have himg : Finset.univ.image q = ({0, 1} : Finset ℤ) := by decide
  have himgNext : Finset.univ.image qNext = ({0, 1} : Finset ℤ) := by decide
  have hK : Finset.univ.image q ∪ Finset.univ.image qNext = ({0, 1} : Finset ℤ) := by
    rw [himg, himgNext]; decide
  have hc0 : levelCount q 0 = 4 := by decide
  have hc1 : levelCount q 1 = 2 := by decide
  have ht00 : transitionCount q qNext 0 0 = 2 := by decide
  have ht10 : transitionCount q qNext 1 0 = 2 := by decide
  have ht01 : transitionCount q qNext 0 1 = 1 := by decide
  have ht11 : transitionCount q qNext 1 1 = 1 := by decide
  have hM00 : levelTransitionMatrix q qNext 0 0 = 1 / 2 := by
    rw [levelTransitionMatrix_def, hc0, ht00]; norm_num
  have hM10 : levelTransitionMatrix q qNext 1 0 = 1 / 2 := by
    rw [levelTransitionMatrix_def, hc0, ht10]; norm_num
  have hM01 : levelTransitionMatrix q qNext 0 1 = 1 / 2 := by
    rw [levelTransitionMatrix_def, hc1, ht01]; norm_num
  have hM11 : levelTransitionMatrix q qNext 1 1 = 1 / 2 := by
    rw [levelTransitionMatrix_def, hc1, ht11]; norm_num
  have hp0 : levelProb q 0 = 2 / 3 := by rw [levelProb_def, hc0]; norm_num
  have hp1 : levelProb q 1 = 1 / 3 := by rw [levelProb_def, hc1]; norm_num
  have hp'0 : levelProb qNext 0 = 1 / 2 := by
    have : levelCount qNext 0 = 3 := by decide
    rw [levelProb_def, this]; norm_num
  have hp'1 : levelProb qNext 1 = 1 / 2 := by
    have : levelCount qNext 1 = 3 := by decide
    rw [levelProb_def, this]; norm_num
  have hsum01 : ∀ g : ℤ → ℝ, ∑ k ∈ ({0, 1} : Finset ℤ), g k = g 0 + g 1 := fun g ↦ by
    rw [Finset.sum_insert (by decide), Finset.sum_singleton]
  refine discreteLevelEntropy_strict_mono_of_levelTransitionMatrix q qNext ?_ ?_ ?_
  · intro k hk
    rw [hK] at hk ⊢
    rw [hsum01]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> norm_num [hM00, hM10, hM01, hM11]
  · intro k' hk'
    rw [hK] at hk' ⊢
    rw [hsum01]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk'
    rcases hk' with rfl | rfl <;> norm_num [hM00, hM10, hM01, hM11]
  · rintro ⟨σ, hσ⟩
    have hmem0 : (0 : ℤ) ∈ Finset.univ.image q ∪ Finset.univ.image qNext := by
      rw [hK]; decide
    have h0 := hσ ⟨0, hmem0⟩
    have hval : (σ ⟨0, hmem0⟩).1 ∈ ({0, 1} : Finset ℤ) := by
      rw [← hK]
      exact (σ ⟨0, hmem0⟩).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hval
    rcases hval with hv | hv <;> simp [hv, hp0, hp'0, hp'1] at h0 <;> norm_num at h0

end EntropyIncrease

end Papers.arxiv_2604_06947
