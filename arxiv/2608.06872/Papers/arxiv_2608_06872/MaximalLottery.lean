module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moses Charikar, Prasanna Ramakrishnan,
   Kangning Wang, "Pessimal Elections for Approximately Dominating Sets", arXiv:2608.06872 (v1),
   https://arxiv.org/abs/2608.06872v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.ZeroSum
public import Papers.arxiv_2608_06872.MainResults

/-!
# Maximal Lotteries on `Convexity.StdSimplex`, Minimax Existence, and Support Domination

This module formalizes the foundational maximal-lottery theory from Section 5
(`"Approximate maximal lotteries"`, lines 377–389) of Moses Charikar, Prasanna Ramakrishnan,
and Kangning Wang, *Pessimal Elections for Approximately Dominating Sets* (`arXiv:2608.06872v1`):

1. **Expected pairwise vote fractions and approximate maximal lotteries
   (`Election.expectedVoteFraction`, `Election.IsApproxMaximalLottery`,
   `Election.IsMaximalLottery`)**:
   Using `Convexity.StdSimplex ℝ C` as the canonical finite-support distribution space over
   candidates, `E.expectedVoteFraction D a = ∑ b, D.weights b * E.voteFraction a b` models
   $\mathbb{E}_{b \sim D}[\tfrac{1}{n}|a \succ b|]$. A lottery `D` is an
   $\varepsilon$-approximate maximal lottery if `E.expectedVoteFraction D a ≤ 1 / 2 + ε` for all
   `a : C`, and a maximal lottery when `ε = 0`.
2. **Minimax existence and support domination (`Election.exists_isMaximalLottery`,
   `Election.IsApproxMaximalLottery.isApproxDominatingSet_support`,
   `Election.IsMaximalLottery.isDominatingSet_support`,
   `exists_isApproxDominatingSet_of_exists_isApproxMaximalLottery`)**:
   - Every finite election with nonempty candidate set admits a maximal lottery `D*` via von
     Neumann's minimax theorem (`GameTheory.exists_isSaddlePointOn_matrixBilinearPayoff`).
   - The support of any $\varepsilon$-approximate maximal lottery is a
     $(\tfrac{1}{2} - \varepsilon)$-dominating set, and the support of any maximal lottery is a
     dominating set.
3. **Constant-factor optimality (`thm_apx_ml_optimality`) and Condorcet cycle witness
   (`condorcetThreeElection`, `exists_finThree_condorcet_maximalLottery_witness`)**:
   - In `pessimalElection ε` (`0 < ε`), every $\varepsilon$-approximate maximal lottery has support
     size at least `(1 + mainError ε) * (1 / (32 * π * ε ^ 2))`.
   - The 3-candidate cyclic Condorcet election `condorcetThreeElection` witnesses a maximal
     lottery with full support (`support.card = 3`) where no single candidate dominates.

## Main declarations

- `Papers.arxiv_2608_06872.Election.expectedVoteFraction`,
  `Papers.arxiv_2608_06872.Election.expectedVoteFraction_def`,
  `Papers.arxiv_2608_06872.Election.expectedVoteFraction_eq_sum_support`,
  `Papers.arxiv_2608_06872.Election.expectedVoteFraction_single`,
  `Papers.arxiv_2608_06872.Election.expectedVoteFraction_nonneg`,
  `Papers.arxiv_2608_06872.Election.expectedVoteFraction_le_one`
- `Papers.arxiv_2608_06872.Election.IsApproxMaximalLottery`,
  `Papers.arxiv_2608_06872.Election.IsMaximalLottery`,
  `Papers.arxiv_2608_06872.Election.IsApproxMaximalLottery.isApproxDominatingSet_support`,
  `Papers.arxiv_2608_06872.Election.IsMaximalLottery.isDominatingSet_support`,
  `Papers.arxiv_2608_06872.Election.exists_isMaximalLottery`,
  `Papers.arxiv_2608_06872.exists_isApproxDominatingSet_of_exists_isApproxMaximalLottery`
- `Papers.arxiv_2608_06872.thm_apx_ml_optimality`,
  `Papers.arxiv_2608_06872.condorcetThreeElection`,
  `Papers.arxiv_2608_06872.exists_finThree_condorcet_maximalLottery_witness`

## Source correspondence

- `main.tex` (`arXiv:2608.06872v1`), Section 5
  (lines 377–389):
  - Definitions & support domination (lines 377–380): `Election.expectedVoteFraction`,
    `Election.IsApproxMaximalLottery`, `Election.IsMaximalLottery`,
    `Election.exists_isMaximalLottery`,
    `Election.IsApproxMaximalLottery.isApproxDominatingSet_support`,
    `Election.IsMaximalLottery.isDominatingSet_support`.
  - Optimality against `thm:main` (lines 388–389): `thm_apx_ml_optimality`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_06872

/-! ### 1. Maximal Lotteries on `Convexity.StdSimplex`, Existence, and Support Domination -/

namespace Election

variable {C V : Type*} [Fintype C] [Fintype V]

/-- Expected pairwise vote fraction $\mathbb{E}_{b \sim D}[\tfrac{1}{n}|a \succ b|]$ of a
challenger candidate `a` against a random candidate `b` drawn from `D : Convexity.StdSimplex ℝ C`
(Section 5, line 383 of `arXiv:2608.06872v1`). -/
@[expose]
def expectedVoteFraction (E : Election C V) (D : Convexity.StdSimplex ℝ C) (a : C) : ℝ :=
  ∑ b : C, D.weights b * E.voteFraction a b

/-- Definitional unfolding of `Election.expectedVoteFraction`. -/
theorem expectedVoteFraction_def (E : Election C V) (D : Convexity.StdSimplex ℝ C) (a : C) :
    E.expectedVoteFraction D a = ∑ b : C, D.weights b * E.voteFraction a b :=
  rfl

/-- Evaluation of `Election.expectedVoteFraction` restricted to `D.weights.support`. -/
theorem expectedVoteFraction_eq_sum_support (E : Election C V) (D : Convexity.StdSimplex ℝ C)
    (a : C) :
    E.expectedVoteFraction D a = ∑ b ∈ D.weights.support, D.weights b * E.voteFraction a b := by
  rw [expectedVoteFraction_def]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun b _ hb ↦ ?_
  rw [Finsupp.notMem_support_iff.mp hb, zero_mul]

/-- Evaluating `Election.expectedVoteFraction` at a point-mass `Convexity.StdSimplex.single b`
recovers `E.voteFraction a b`. -/
@[simp, grind =]
theorem expectedVoteFraction_single (E : Election C V) (b a : C) :
    E.expectedVoteFraction (Convexity.StdSimplex.single b) a = E.voteFraction a b := by
  classical
  rw [expectedVoteFraction_def, Finset.sum_eq_single b]
  · simp
  · intro c _ hcb
    simp [hcb]
  · intro hb
    exact False.elim (hb (Finset.mem_univ b))

/-- `E.expectedVoteFraction D a` is nonnegative. -/
theorem expectedVoteFraction_nonneg (E : Election C V) (D : Convexity.StdSimplex ℝ C) (a : C) :
    0 ≤ E.expectedVoteFraction D a := by
  rw [expectedVoteFraction_def]
  exact Finset.sum_nonneg fun b _ ↦ mul_nonneg (D.weights_nonneg b) (E.voteFraction_nonneg a b)

/-- `E.expectedVoteFraction D a` is at most `1`. -/
theorem expectedVoteFraction_le_one (E : Election C V) (D : Convexity.StdSimplex ℝ C) (a : C) :
    E.expectedVoteFraction D a ≤ 1 := by
  rw [expectedVoteFraction_def]
  calc ∑ b : C, D.weights b * E.voteFraction a b
      ≤ ∑ b : C, D.weights b * 1 :=
        Finset.sum_le_sum fun b _ ↦
          mul_le_mul_of_nonneg_left (E.voteFraction_le_one a b) (D.weights_nonneg b)
    _ = ∑ b : C, D.weights b := by simp
    _ = 1 := D.total_of_fintype

/-- A distribution `D : Convexity.StdSimplex ℝ C` is an `ε`-approximate maximal lottery in `E` if
for every candidate `a : C`, $\mathbb{E}_{b \sim D}[\tfrac{1}{n}|a \succ b|] \le \frac{1}{2} +
\varepsilon$ (Section 5, lines 379–383 of `arXiv:2608.06872v1`). -/
@[expose]
def IsApproxMaximalLottery (E : Election C V) (ε : ℝ) (D : Convexity.StdSimplex ℝ C) : Prop :=
  ∀ a : C, E.expectedVoteFraction D a ≤ 1 / 2 + ε

/-- Definitional unfolding of `Election.IsApproxMaximalLottery`. -/
theorem isApproxMaximalLottery_def (E : Election C V) (ε : ℝ) (D : Convexity.StdSimplex ℝ C) :
    E.IsApproxMaximalLottery ε D = (∀ a : C, E.expectedVoteFraction D a ≤ 1 / 2 + ε) :=
  rfl

/-- Characterization of `Election.IsApproxMaximalLottery`. -/
@[simp, grind =]
theorem isApproxMaximalLottery_iff (E : Election C V) (ε : ℝ) (D : Convexity.StdSimplex ℝ C) :
    E.IsApproxMaximalLottery ε D ↔ ∀ a : C, E.expectedVoteFraction D a ≤ 1 / 2 + ε :=
  Iff.rfl

/-- Monotonicity of `IsApproxMaximalLottery` in `ε`. -/
theorem IsApproxMaximalLottery.mono_eps {E : Election C V} {ε₁ ε₂ : ℝ}
    {D : Convexity.StdSimplex ℝ C} (hD : E.IsApproxMaximalLottery ε₁ D) (hε : ε₁ ≤ ε₂) :
    E.IsApproxMaximalLottery ε₂ D := fun a ↦ (hD a).trans (by linarith)

/-- A maximal lottery in `E` is a `0`-approximate maximal lottery (`\mathbb{E}_{b \sim D}
[\tfrac{1}{n}|a \succ b|] \le \frac{1}{2}` for all `a : C`, Section 5, line 377). -/
@[expose]
def IsMaximalLottery (E : Election C V) (D : Convexity.StdSimplex ℝ C) : Prop :=
  E.IsApproxMaximalLottery 0 D

/-- Definitional unfolding of `Election.IsMaximalLottery`. -/
theorem isMaximalLottery_def (E : Election C V) (D : Convexity.StdSimplex ℝ C) :
    E.IsMaximalLottery D = E.IsApproxMaximalLottery 0 D :=
  rfl

/-- Characterization of `Election.IsMaximalLottery`. -/
@[simp, grind =]
theorem isMaximalLottery_iff (E : Election C V) (D : Convexity.StdSimplex ℝ C) :
    E.IsMaximalLottery D ↔ ∀ a : C, E.expectedVoteFraction D a ≤ 1 / 2 := by
  simp [IsMaximalLottery]

/-- Every maximal lottery is an `ε`-approximate maximal lottery for `0 ≤ ε`. -/
theorem IsMaximalLottery.toIsApproxMaximalLottery {E : Election C V}
    {D : Convexity.StdSimplex ℝ C} (hD : E.IsMaximalLottery D) {ε : ℝ} (hε : 0 ≤ ε) :
    E.IsApproxMaximalLottery ε D :=
  (isMaximalLottery_def E D ▸ hD).mono_eps hε

/-- **Support of an $\varepsilon$-approximate maximal lottery is $(\tfrac{1}{2} - \varepsilon)$-
dominating (Section 5, lines 379–380 of `arXiv:2608.06872v1`)**. -/
theorem IsApproxMaximalLottery.isApproxDominatingSet_support [Nonempty V] {E : Election C V}
    {ε : ℝ} {D : Convexity.StdSimplex ℝ C} (hD : E.IsApproxMaximalLottery ε D) :
    E.IsApproxDominatingSet ε D.weights.support := by
  classical
  rw [E.isApproxDominatingSet_iff_le_one_half_add]
  intro a ha
  by_contra hnone
  push Not at hnone
  have hsum_supp : ∑ b ∈ D.weights.support, D.weights b = 1 := by
    simpa [Finsupp.sum] using D.total
  have hlt :
      ∑ b ∈ D.weights.support, D.weights b * (1 / 2 + ε) <
        ∑ b ∈ D.weights.support, D.weights b * E.voteFraction a b := by
    refine Finset.sum_lt_sum_of_nonempty D.support_weights_nonempty fun b hb ↦ ?_
    have hb_pos : 0 < D.weights b :=
      lt_of_le_of_ne (D.weights_nonneg b) (Finsupp.mem_support_iff.mp hb).symm
    exact mul_lt_mul_of_pos_left (hnone b hb) hb_pos
  have hlhs : ∑ b ∈ D.weights.support, D.weights b * (1 / 2 + ε) = 1 / 2 + ε := by
    rw [← Finset.sum_mul, hsum_supp, one_mul]
  rw [hlhs, ← E.expectedVoteFraction_eq_sum_support D a] at hlt
  linarith [hD a]

/-- **Support of a maximal lottery is a dominating set (Section 5, line 379 of
`arXiv:2608.06872v1`)**. -/
theorem IsMaximalLottery.isDominatingSet_support [Nonempty V] {E : Election C V}
    {D : Convexity.StdSimplex ℝ C} (hD : E.IsMaximalLottery D) :
    E.IsDominatingSet D.weights.support :=
  (show E.IsApproxMaximalLottery 0 D from hD).isApproxDominatingSet_support

/-- **Existence of maximal lotteries via von Neumann's minimax theorem (Section 5, line 379 of
`arXiv:2608.06872v1`)**: every finite election over a nonempty candidate type `C` admits a maximal
lottery `D* : Convexity.StdSimplex ℝ C`. -/
theorem exists_isMaximalLottery [Nonempty C] (E : Election C V) :
    ∃ D : Convexity.StdSimplex ℝ C, E.IsMaximalLottery D := by
  let A : C → C → ℝ := fun b a ↦ E.voteFraction a b
  obtain ⟨p, q, hsaddle⟩ := GameTheory.exists_isSaddlePointOn_matrixBilinearPayoff A
  have hantisym : ∀ b a : C, A b a + A a b ≤ 1 := fun b a ↦ by
    by_cases hba : b = a
    · subst hba
      simp [A]
    · rcases isEmpty_or_nonempty V with hV | hV
      · simp [A, voteFraction_def]
      · exact (E.voteFraction_add_voteFraction_of_ne (Ne.symm hba)).le
  have hdiag : GameTheory.matrixBilinearPayoff A q q ≤ 1 / 2 := by
    have h2 :
        2 * GameTheory.matrixBilinearPayoff A q q =
          ∑ b : C, ∑ a : C, q.weights b * (A b a + A a b) * q.weights a := by
      have hcomm :
          GameTheory.matrixBilinearPayoff A q q =
            ∑ b : C, ∑ a : C, q.weights b * A a b * q.weights a := by
        rw [GameTheory.matrixBilinearPayoff_apply, Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
        ring
      calc 2 * GameTheory.matrixBilinearPayoff A q q
          = GameTheory.matrixBilinearPayoff A q q +
              GameTheory.matrixBilinearPayoff A q q := two_mul _
        _ = (∑ b : C, ∑ a : C, q.weights b * A b a * q.weights a) +
              (∑ b : C, ∑ a : C, q.weights b * A a b * q.weights a) :=
            congrArg₂ (· + ·) (GameTheory.matrixBilinearPayoff_apply A q q) hcomm
        _ = ∑ b : C, ∑ a : C, q.weights b * (A b a + A a b) * q.weights a := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            ring
    have hle1 : 2 * GameTheory.matrixBilinearPayoff A q q ≤ 1 := by
      rw [h2]
      calc ∑ b : C, ∑ a : C, q.weights b * (A b a + A a b) * q.weights a
          ≤ ∑ b : C, ∑ a : C, q.weights b * 1 * q.weights a := by
            refine Finset.sum_le_sum fun b _ ↦ Finset.sum_le_sum fun a _ ↦ ?_
            have hqb := q.weights_nonneg b
            have hqa := q.weights_nonneg a
            calc q.weights b * (A b a + A a b) * q.weights a
                = (q.weights b * q.weights a) * (A b a + A a b) := by ring
              _ ≤ (q.weights b * q.weights a) * 1 :=
                  mul_le_mul_of_nonneg_left (hantisym b a) (mul_nonneg hqb hqa)
              _ = q.weights b * 1 * q.weights a := by ring
        _ = (∑ b : C, q.weights b) * (∑ a : C, q.weights a) := by
            simp only [mul_one]
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun b _ ↦ (Finset.mul_sum _ _ _).symm
        _ = 1 := by simp [q.total_of_fintype]
    linarith
  refine ⟨p, ?_⟩
  rw [E.isMaximalLottery_iff]
  intro a
  have hsingle :
      E.expectedVoteFraction p a =
        GameTheory.matrixBilinearPayoff A p (Convexity.StdSimplex.single a) := by
    rw [E.expectedVoteFraction_def, GameTheory.matrixBilinearPayoff_single_right]
  rw [hsingle]
  exact (hsaddle q (Set.mem_univ _) (Convexity.StdSimplex.single a) (Set.mem_univ _)).trans hdiag

end Election

/-- Any bound on the support size of an $\varepsilon$-approximate maximal lottery yields the same
bound on the size of a $(\tfrac{1}{2} - \varepsilon)$-dominating set. -/
theorem exists_isApproxDominatingSet_of_exists_isApproxMaximalLottery
    {C V : Type*} [Fintype C] [Fintype V] [Nonempty V] {E : Election C V} {ε B : ℝ}
    (h : ∃ D : Convexity.StdSimplex ℝ C,
      (D.weights.support.card : ℝ) ≤ B ∧ E.IsApproxMaximalLottery ε D) :
    ∃ S : Finset C, (S.card : ℝ) ≤ B ∧ E.IsApproxDominatingSet ε S :=
  let ⟨D, hcard, hD⟩ := h
  ⟨D.weights.support, hcard, hD.isApproxDominatingSet_support⟩

/-! ### 2. Optimality of Approximate Maximal Lotteries and Condorcet Cycle Witness -/

/-- **Constant-factor optimality of Theorem 5.1 (Section 5, lines 388–389 of
`arXiv:2608.06872v1`)**:
In `pessimalElection ε` (`0 < ε`), every $\varepsilon$-approximate maximal lottery `D` has support
size at least `(1 + mainError ε) * (1 / (32 * π * ε ^ 2))` (`(1 + o(1)) / (32 * π * ε ^ 2)`). -/
theorem thm_apx_ml_optimality :
    ∀ ε : ℝ, 0 < ε →
      ∀ D : Convexity.StdSimplex ℝ (PessimalCandidate ε),
        (pessimalElection ε).IsApproxMaximalLottery ε D →
          (1 + mainError ε) * (1 / (32 * Real.pi * ε ^ 2)) ≤
            (D.weights.support.card : ℝ) :=
  fun ε hε _ hD ↦ thm_main.2 ε hε _ hD.isApproxDominatingSet_support

private def condorcetThreeScore (v c : Fin 3) : ℕ :=
  (2 - (c - v) : Fin 3).1

private lemma condorcetThreeScore_inj (v : Fin 3) :
    Function.Injective (condorcetThreeScore v) := by
  intro c₁ c₂ h
  dsimp [condorcetThreeScore] at h
  have hfin : (2 - (c₁ - v) : Fin 3) = 2 - (c₂ - v) := Fin.ext h
  fin_cases v <;> fin_cases c₁ <;> fin_cases c₂ <;> simp_all

/-- Linear preference order of voter `v : Fin 3` in the cyclic Condorcet 3-candidate election:
- Voter `0`: `0 ≻ 1 ≻ 2`,
- Voter `1`: `1 ≻ 2 ≻ 0`,
- Voter `2`: `2 ≻ 0 ≻ 1`. -/
@[instance_reducible]
private def condorcetThreeOrder (v : Fin 3) : LinearOrder (Fin 3) :=
  LinearOrder.lift' (condorcetThreeScore v) (condorcetThreeScore_inj v)

/-- The canonical 3-candidate, 3-voter cyclic Condorcet election. -/
def condorcetThreeElection : Election (Fin 3) (Fin 3) where
  pref := condorcetThreeOrder

/-- **Non-vacuous domain witness for maximal lotteries (Section 5, lines 377–380 of
`arXiv:2608.06872v1`)**:
On the nontrivial candidate space `Fin 3`, the uniform lottery `Convexity.StdSimplex.barycenter`
is a maximal lottery in `condorcetThreeElection` whose support spans all three candidates
(`support.card = 3`) and attains expected challenger vote share `1 / 3 < 1 / 2`, while no
single-candidate committee `{i}` is a dominating set. -/
theorem exists_finThree_condorcet_maximalLottery_witness :
    Nontrivial (Fin 3) ∧
      condorcetThreeElection.IsMaximalLottery Convexity.StdSimplex.barycenter ∧
      (Convexity.StdSimplex.barycenter (K := ℝ) (M := Fin 3)).weights.support.card =
        Fintype.card (Fin 3) ∧
      (∀ i : Fin 3, ¬ condorcetThreeElection.IsDominatingSet {i}) ∧
      (∀ a : Fin 3,
        condorcetThreeElection.expectedVoteFraction Convexity.StdSimplex.barycenter a = 1 / 3) := by
  have hpref : ∀ v a b : Fin 3,
      condorcetThreeElection.Prefers v a b ↔
        condorcetThreeScore v b < condorcetThreeScore v a := fun _ _ _ ↦ Iff.rfl
  have h01 : condorcetThreeElection.voteFraction 0 1 = 2 / 3 := by
    rw [Election.voteFraction_def, Election.prefCount_def]
    have hfilt : (Finset.univ.filter fun v : Fin 3 ↦ condorcetThreeElection.Prefers v 0 1) =
        {0, 2} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, hpref]
      fin_cases v <;> dsimp [condorcetThreeScore] <;> decide
    rw [hfilt, Finset.card_pair (by decide : (0 : Fin 3) ≠ 2), Fintype.card_fin]
    norm_num
  have h12 : condorcetThreeElection.voteFraction 1 2 = 2 / 3 := by
    rw [Election.voteFraction_def, Election.prefCount_def]
    have hfilt : (Finset.univ.filter fun v : Fin 3 ↦ condorcetThreeElection.Prefers v 1 2) =
        {0, 1} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, hpref]
      fin_cases v <;> dsimp [condorcetThreeScore] <;> decide
    rw [hfilt, Finset.card_pair (by decide : (0 : Fin 3) ≠ 1), Fintype.card_fin]
    norm_num
  have h20 : condorcetThreeElection.voteFraction 2 0 = 2 / 3 := by
    rw [Election.voteFraction_def, Election.prefCount_def]
    have hfilt : (Finset.univ.filter fun v : Fin 3 ↦ condorcetThreeElection.Prefers v 2 0) =
        {1, 2} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, hpref]
      fin_cases v <;> dsimp [condorcetThreeScore] <;> decide
    rw [hfilt, Finset.card_pair (by decide : (1 : Fin 3) ≠ 2), Fintype.card_fin]
    norm_num
  have h10 : condorcetThreeElection.voteFraction 1 0 = 1 / 3 := by
    have hsum := condorcetThreeElection.voteFraction_add_voteFraction_of_ne
      (by decide : (0 : Fin 3) ≠ 1)
    linarith [h01]
  have h21 : condorcetThreeElection.voteFraction 2 1 = 1 / 3 := by
    have hsum := condorcetThreeElection.voteFraction_add_voteFraction_of_ne
      (by decide : (1 : Fin 3) ≠ 2)
    linarith [h12]
  have h02 : condorcetThreeElection.voteFraction 0 2 = 1 / 3 := by
    have hsum := condorcetThreeElection.voteFraction_add_voteFraction_of_ne
      (by decide : (2 : Fin 3) ≠ 0)
    linarith [h20]
  have hexp : ∀ a : Fin 3,
      condorcetThreeElection.expectedVoteFraction Convexity.StdSimplex.barycenter a = 1 / 3 := by
    intro a
    rw [Election.expectedVoteFraction_def, Fin.sum_univ_three]
    simp only [Convexity.StdSimplex.weights_barycenter_apply, Fintype.card_fin, Nat.cast_ofNat]
    fin_cases a <;> dsimp <;> simp [h01, h02, h10, h12, h20, h21] <;> norm_num
  have hml : condorcetThreeElection.IsMaximalLottery Convexity.StdSimplex.barycenter := by
    rw [Election.isMaximalLottery_iff]
    intro a
    rw [hexp a]
    norm_num
  have hsupp :
      (Convexity.StdSimplex.barycenter (K := ℝ) (M := Fin 3)).weights.support.card =
        Fintype.card (Fin 3) := by
    have heq :
        (Convexity.StdSimplex.barycenter (K := ℝ) (M := Fin 3)).weights.support = Finset.univ := by
      ext c
      simp [Convexity.StdSimplex.weights_barycenter_apply]
    rw [heq, Finset.card_univ]
  have hnodom : ∀ i : Fin 3, ¬ condorcetThreeElection.IsDominatingSet {i} := by
    intro i hdom
    rw [Election.isDominatingSet_iff] at hdom
    fin_cases i <;> dsimp at hdom
    · obtain ⟨b, hb, hba⟩ := hdom 2 (by decide)
      rw [Finset.mem_singleton.mp hb, h02] at hba
      norm_num at hba
    · obtain ⟨b, hb, hba⟩ := hdom 0 (by decide)
      rw [Finset.mem_singleton.mp hb, h10] at hba
      norm_num at hba
    · obtain ⟨b, hb, hba⟩ := hdom 1 (by decide)
      rw [Finset.mem_singleton.mp hb, h21] at hba
      norm_num at hba
  exact ⟨inferInstance, hml, hsupp, hnodom, hexp⟩

end Papers.arxiv_2608_06872
