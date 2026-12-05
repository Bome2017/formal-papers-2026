module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Duchêne, Valentin Gledel, Miloš
   Stojaković, "Positional s-of-k games", arXiv:2603.05007 (v1),
   https://arxiv.org/abs/2603.05007v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Papers.arxiv_2603_05007.Basic
public import Papers.arxiv_2603_05007.GameMaps

/-!
# Section 2: General Results — Erdős–Selfridge Scoring Theorem and Probabilistic Pairing Bounds

This module formalizes Section 2 of Duchêne, Gledel, and Stojaković,
*"Positional $s$-of-$k$ games"* (`arXiv:2603.05007v1`):

1. **Theorem 1 (`\label{thm:ES}`, Erdős–Selfridge Theorem for scoring positional games)**:
   - Unconditional Breaker-first upper bound at threshold $s = k$:
     $2^k \cdot \mathrm{scoreBreakerFirst}(\mathcal{G}, k) \le |\mathcal{F}|$, i.e.,
     $\mathrm{scoreBreakerFirst}(\mathcal{G}, k) \le n 2^{-k}$.
   - Unconditional Maker-first lower bound at threshold $s = 1$:
     $(2^k - 1) \cdot |\mathcal{F}| \le 2^k \cdot \mathrm{SC}(\mathcal{G}, 1)$, i.e.,
     $\mathrm{SC}(\mathcal{G}, 1) \ge n(1 - 2^{-k})$.
   - Sharp Maker-first upper bound at threshold $s = k$ accounting for Maker's first move:
     $2^k \cdot \mathrm{SC}(\mathcal{G}, k) \le |\mathcal{F}| + \Delta(\mathcal{F})$, i.e.,
     $\mathrm{SC}(\mathcal{G}, k) \le (n + \Delta(\mathcal{F})) 2^{-k}$.
   - Explicit counterexample (`esMakerFirstCounterexample`) on a $2$-uniform hypergraph with
     $n = 2$ hyperedges and infinite bounded-degree family (`esMakerFirstBoundedCounterexample`)
     with $n = 4m + 2$ edges and $\Delta = 2$ showing that when Maker moves first,
     $\mathrm{SC}(\mathcal{G}_m, 2) = m + 1 > (4m + 2)/4 = n 2^{-k}$ if the first-move term
     $\Delta(\mathcal{F}) 2^{-k}$ is omitted (documented in `README.md#formalization-notes`).
2. **Theorem 2 (`\label{thm:upper_pairing}`, Probabilistic LP Upper Bound on $\mathrm{SC}_2$)**:
   - Binomial tail probabilities `binomTail` and `pairingWinProb`
     ($p_{s, i} = \mathbb{P}(\frac{k - i}{2} + \mathcal{B}(i, 1/2) \ge s)$).
   - The linear program (`IsPairingLPFeasible`, `pairingLPObjective`) over
     $i \in \{k - 2 \lfloor k / 2 \rfloor, \dots, k - 2, k\}$ with constraints
     $\sum_i m_i = 1$, $m_i \ge 0$, and $\sum_i i \cdot m_i \ge \frac{k(\ell - q)}{\ell}$.
   - Proof via double counting and fair-coin expectation over pairing transversals that for every
     $k$-uniform, $\ell$-regular positional game with maximum codegree at most $q$,
     $\mathrm{SC}_2(H, s) \le z \cdot n$ whenever $z$ upper-bounds the LP objective.
3. **Table 2**:
   - Explicit LP upper bounds for the triangular grid ($k = 3, \ell = 6, q = 2$), square grid
     ($k = 4, \ell = 4, q = 2$), rhombus grid ($k = 4, \ell = 12$, for both $q = 2$ and $q = 5$),
     and hexagonal grid ($k = 6, \ell = 3, q = 2$).
4. **Lemma 5 (`\label{lem:kodd}`, real-valued division form)**:
   - Real-valued corollary `lem_kodd_real_bounds` of `PositionalGame.lem_kodd_bounds`.
-/

@[expose] public section

namespace Papers.arxiv_2603_05007

open scoped BigOperators

private lemma ite_pos {α : Type*} {p : Prop} [Decidable p] (hp : p) (a b : α) :
    (if p then a else b) = a :=
  if h : p then by simp [h] else absurd hp h

private lemma ite_neg {α : Type*} {p : Prop} [Decidable p] (hp : ¬ p) (a b : α) :
    (if p then a else b) = b :=
  if h : p then absurd h hp else by simp [h]

/-! ## Section 2.1: Erdős–Selfridge Theorem for Scoring Positional Games (Theorem 1) -/

section ErdosSelfridge

variable {V : Type*} [DecidableEq V]

namespace PositionalGame

/-- The subset of winning sets of `G` that have not been touched by Breaker in state `(rem, M)`
(i.e. winning sets contained in `rem ∪ M`). -/
def esAliveSets (G : PositionalGame V) (rem M : Finset V) : Finset (Finset V) :=
  G.winningSets.filter (fun e ↦ e ⊆ rem ∪ M)

@[simp]
lemma mem_esAliveSets {G : PositionalGame V} {rem M e : Finset V} :
    e ∈ G.esAliveSets rem M ↔ e ∈ G.winningSets ∧ e ⊆ rem ∪ M :=
  Finset.mem_filter

/-- The integer-scaled Erdős–Selfridge potential $\Phi(\mathrm{rem}, M) =
\sum_{e \in \mathcal{F},\; e \subseteq \mathrm{rem} \cup M} 2^{k - |e \cap \mathrm{rem}|}$. -/
def esScaledPotential (G : PositionalGame V) (k : ℕ) (rem M : Finset V) : ℕ :=
  ∑ e ∈ G.esAliveSets rem M, 2 ^ (k - (e ∩ rem).card)

/-- The integer-scaled Erdős–Selfridge weight of a vertex `v` in state `(rem, M)`:
the sum of $2^{k - |e \cap \mathrm{rem}|}$ over all surviving winning sets $e$ containing `v`. -/
def esVertexWeight (G : PositionalGame V) (k : ℕ) (rem M : Finset V) (v : V) : ℕ :=
  ∑ e ∈ (G.esAliveSets rem M).filter (v ∈ ·), 2 ^ (k - (e ∩ rem).card)

/-- At the end of the game (`rem = ∅`), for a $k$-uniform game, the scaled Erdős–Selfridge
potential equals $2^k \cdot G.\mathrm{terminalScore}\ k\ M$. -/
private lemma esAliveSets_board_empty {G : PositionalGame V} :
    G.esAliveSets G.board ∅ = G.winningSets := by
  ext e; simp only [mem_esAliveSets, Finset.union_empty, and_iff_left_iff_imp]
  exact G.winningSets_subset_board e

lemma esScaledPotential_empty {G : PositionalGame V} {k : ℕ} (hUnif : G.IsUniform k)
    (M : Finset V) :
    G.esScaledPotential k ∅ M = 2 ^ k * G.terminalScore k M := by
  have hEq : G.esAliveSets ∅ M = G.goodWinningSets k M := by
    ext e
    simp only [mem_esAliveSets, Finset.empty_union, mem_goodWinningSets, and_congr_right_iff]
    intro he
    refine ⟨fun hSub ↦ by rw [Finset.inter_eq_left.mpr hSub, hUnif e he], fun hGe ↦ ?_⟩
    have hEqC : (e ∩ M).card = e.card :=
      le_antisymm (Finset.card_le_card Finset.inter_subset_left) (by rw [hUnif e he]; exact hGe)
    exact (Finset.eq_of_subset_of_card_le
      Finset.inter_subset_left hEqC.ge) ▸ Finset.inter_subset_right
  simp only [esScaledPotential, hEq, Finset.inter_empty, Finset.card_empty, Nat.sub_zero,
    Finset.sum_const, terminalScore_def, smul_eq_mul, mul_comm]

/-- When Breaker claims a vertex $b \in \mathrm{rem}$ with $b \notin M$, the scaled potential
drops by exactly `G.esVertexWeight k rem M b`. -/
lemma esScaledPotential_erase_add_weight (G : PositionalGame V) (k : ℕ) (rem M : Finset V)
    {b : V} (hbNotM : b ∉ M) :
    G.esScaledPotential k (rem.erase b) M + G.esVertexWeight k rem M b =
      G.esScaledPotential k rem M := by
  have hFilterNot : (G.esAliveSets rem M).filter (b ∉ ·) = G.esAliveSets (rem.erase b) M := by
    ext e; simp only [Finset.mem_filter, mem_esAliveSets]
    refine ⟨fun ⟨⟨he, hSub⟩, hbNotE⟩ ↦ ⟨he, fun x hx ↦ ?_⟩, fun ⟨he, hSub⟩ ↦
      ⟨⟨he, hSub.trans (Finset.union_subset_union_left (Finset.erase_subset b rem))⟩,
        fun hbE ↦ ?_⟩⟩
    · rcases Finset.mem_union.mp (hSub hx) with hxRem | hxM
      · exact Finset.mem_union_left M (Finset.mem_erase.mpr ⟨fun h ↦ hbNotE (h ▸ hx), hxRem⟩)
      · exact Finset.mem_union_right _ hxM
    · rcases Finset.mem_union.mp (hSub hbE) with hbEr | hbM
      · exact (Finset.mem_erase.mp hbEr).1 rfl
      · exact hbNotM hbM
  have hSameCard : ∀ e ∈ (G.esAliveSets rem M).filter (b ∉ ·),
      2 ^ (k - (e ∩ rem.erase b).card) = 2 ^ (k - (e ∩ rem).card) := fun e he ↦ by
    have hbNotE : b ∉ e := (Finset.mem_filter.mp he).2
    have hInter : e ∩ rem.erase b = e ∩ rem := by
      ext x; simp only [Finset.mem_inter, Finset.mem_erase]
      exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun h ↦ hbNotE (h ▸ h1), h2⟩⟩
    rw [hInter]
  unfold esScaledPotential esVertexWeight
  rw [← hFilterNot, Finset.sum_congr rfl hSameCard, add_comm,
    Finset.sum_filter_add_sum_filter_not]

/-- When Maker responds by claiming $m \in \mathrm{rem}.\mathrm{erase}\ b$ (with $b \notin M$) in
a $k$-uniform game, the scaled potential increases by at most `G.esVertexWeight k rem M m`. -/
lemma esScaledPotential_erase_insert_le {G : PositionalGame V} {k : ℕ} (hUnif : G.IsUniform k)
    (rem M : Finset V) {b m : V} (hbNotM : b ∉ M) (hm : m ∈ rem.erase b) :
    G.esScaledPotential k ((rem.erase b).erase m) (insert m M) ≤
      G.esScaledPotential k (rem.erase b) M + G.esVertexWeight k rem M m := by
  have hmEr := Finset.mem_erase.mp hm
  have hUnion : (rem.erase b).erase m ∪ insert m M = rem.erase b ∪ M := by
    ext x; simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_insert]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inl h1.2)
      (fun h2 ↦ h2.elim (fun hxm ↦ Or.inl (hxm ▸ hmEr)) Or.inr), fun h ↦ by
      by_cases hxm : x = m
      · exact Or.inr (Or.inl hxm)
      · exact h.elim (fun h1 ↦ Or.inl ⟨hxm, h1⟩) (fun h2 ↦ Or.inr (Or.inr h2))⟩
  have hAliveEq : G.esAliveSets ((rem.erase b).erase m) (insert m M) =
      G.esAliveSets (rem.erase b) M := by simp only [esAliveSets, hUnion]
  unfold esScaledPotential
  rw [hAliveEq, ← Finset.sum_filter_add_sum_filter_not (G.esAliveSets (rem.erase b) M) (m ∈ ·),
    ← Finset.sum_filter_add_sum_filter_not (G.esAliveSets (rem.erase b) M) (m ∈ ·)
      (fun e ↦ 2 ^ (k - (e ∩ rem.erase b).card))]
  have hNotMem : ∑ e ∈ (G.esAliveSets (rem.erase b) M).filter (m ∉ ·),
        2 ^ (k - (e ∩ (rem.erase b).erase m).card) =
      ∑ e ∈ (G.esAliveSets (rem.erase b) M).filter (m ∉ ·),
        2 ^ (k - (e ∩ rem.erase b).card) := Finset.sum_congr rfl fun e he ↦ by
    have hmNotE : m ∉ e := (Finset.mem_filter.mp he).2
    have hInter : e ∩ (rem.erase b).erase m = e ∩ rem.erase b := by
      ext x; simp only [Finset.mem_inter, Finset.mem_erase]
      exact ⟨fun ⟨h1, _, h2, h3⟩ ↦ ⟨h1, h2, h3⟩,
        fun ⟨h1, h2, h3⟩ ↦ ⟨h1, fun h ↦ hmNotE (h ▸ h1), h2, h3⟩⟩
    rw [hInter]
  have hMem : ∑ e ∈ (G.esAliveSets (rem.erase b) M).filter (m ∈ ·),
        2 ^ (k - (e ∩ (rem.erase b).erase m).card) ≤
      (∑ e ∈ (G.esAliveSets (rem.erase b) M).filter (m ∈ ·),
        2 ^ (k - (e ∩ rem.erase b).card)) + G.esVertexWeight k rem M m := by
    have hDouble : ∀ e ∈ (G.esAliveSets (rem.erase b) M).filter (m ∈ ·),
        2 ^ (k - (e ∩ (rem.erase b).erase m).card) =
          2 ^ (k - (e ∩ rem.erase b).card) + 2 ^ (k - (e ∩ rem.erase b).card) := fun e he ↦ by
      obtain ⟨heAlive, hmE⟩ := Finset.mem_filter.mp he
      obtain ⟨heWin, _⟩ := mem_esAliveSets.mp heAlive
      have hmInter : m ∈ e ∩ rem.erase b := Finset.mem_inter.mpr ⟨hmE, hm⟩
      have hEraseInter : e ∩ (rem.erase b).erase m = (e ∩ rem.erase b).erase m := by
        ext x; simp only [Finset.mem_inter, Finset.mem_erase]; tauto
      have hPos : 1 ≤ (e ∩ rem.erase b).card := Finset.card_pos.mpr ⟨m, hmInter⟩
      have hLeK : (e ∩ rem.erase b).card ≤ k :=
        (Finset.card_le_card Finset.inter_subset_left).trans_eq (hUnif e heWin)
      rw [show k - (e ∩ (rem.erase b).erase m).card = (k - (e ∩ rem.erase b).card) + 1 by
        rw [hEraseInter, Finset.card_erase_of_mem hmInter]; omega, Nat.pow_succ, Nat.mul_two]
    rw [Finset.sum_congr rfl hDouble, Finset.sum_add_distrib]
    refine Nat.add_le_add_left ?_ _; unfold esVertexWeight
    have hSub : (G.esAliveSets (rem.erase b) M).filter (m ∈ ·) ⊆
        (G.esAliveSets rem M).filter (m ∈ ·) := fun e he ↦ by
      obtain ⟨heAlive, hmE⟩ := Finset.mem_filter.mp he
      obtain ⟨heWin, hSubE⟩ := mem_esAliveSets.mp heAlive
      exact Finset.mem_filter.mpr ⟨mem_esAliveSets.mpr
        ⟨heWin, hSubE.trans (Finset.union_subset_union_left (Finset.erase_subset b rem))⟩, hmE⟩
    have hEqOnSub : ∀ e ∈ (G.esAliveSets (rem.erase b) M).filter (m ∈ ·),
        2 ^ (k - (e ∩ rem.erase b).card) = 2 ^ (k - (e ∩ rem).card) := fun e he ↦ by
      obtain ⟨_, hSubE⟩ := mem_esAliveSets.mp (Finset.mem_filter.mp he).1
      have hbNotE : b ∉ e := fun hbE ↦
        (Finset.mem_union.mp (hSubE hbE)).elim (fun h ↦ (Finset.mem_erase.mp h).1 rfl) hbNotM
      have hInter : e ∩ rem.erase b = e ∩ rem := by
        ext x; simp only [Finset.mem_inter, Finset.mem_erase]
        exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun h ↦ hbNotE (h ▸ h1), h2⟩⟩
      rw [hInter]
    rw [Finset.sum_congr rfl hEqOnSub]; exact Finset.sum_le_sum_of_subset hSub
  omega

/-- **Erdős–Selfridge Potential Inductive Bound**: from any state `(rem, M)` with
`Disjoint rem M` and Breaker to move first in a $k$-uniform game, Breaker can keep the final
scaled score bounded by `G.esScaledPotential k rem M`. -/
lemma mul_breakerScoreFrom_le_esScaledPotential {G : PositionalGame V} {k : ℕ}
    (hUnif : G.IsUniform k) :
    ∀ (n : ℕ) (rem M : Finset V), rem.card = n → Disjoint rem M →
      2 ^ k * G.breakerScoreFrom k rem M ≤ G.esScaledPotential k rem M := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro rem M hn hDisj
    by_cases hne : rem.Nonempty
    · rw [G.breakerScoreFrom_of_nonempty k hne M]
      obtain ⟨b, hb, hSup⟩ := Finset.exists_mem_eq_sup' hne (G.esVertexWeight k rem M)
      have hbNotM : b ∉ M := Finset.disjoint_left.mp hDisj hb
      have hDrop := G.esScaledPotential_erase_add_weight k rem M hbNotM
      refine (Nat.mul_le_mul_left (2 ^ k)
        (Finset.inf'_le (fun v ↦ G.makerScoreFrom k (rem.erase v) M) hb)).trans ?_
      by_cases hneEr : (rem.erase b).Nonempty
      · rw [G.makerScoreFrom_of_nonempty k hneEr M]
        obtain ⟨m, hm, hSupM⟩ := Finset.exists_mem_eq_sup' hneEr
          (fun v ↦ G.breakerScoreFrom k ((rem.erase b).erase v) (insert v M))
        rw [hSupM]
        have hCardLt : ((rem.erase b).erase m).card < n := by
          have := Finset.card_erase_lt_of_mem hm; have := Finset.card_erase_lt_of_mem hb; omega
        have hDisj' : Disjoint ((rem.erase b).erase m) (insert m M) :=
          Finset.disjoint_insert_right.mpr ⟨fun h ↦ (Finset.mem_erase.mp h).1 rfl,
            hDisj.mono_left ((Finset.erase_subset m _).trans (Finset.erase_subset b _))⟩
        have hIH := ih _ hCardLt ((rem.erase b).erase m) (insert m M) rfl hDisj'
        have hStep := G.esScaledPotential_erase_insert_le hUnif rem M hbNotM hm
        have hWtLe : G.esVertexWeight k rem M m ≤ G.esVertexWeight k rem M b := by
          rw [← hSup]
          exact Finset.le_sup' (G.esVertexWeight k rem M) (Finset.mem_of_mem_erase hm)
        omega
      · have hEmpEr : rem.erase b = ∅ := Finset.not_nonempty_iff_eq_empty.mp hneEr
        rw [hEmpEr, makerScoreFrom_empty, ← G.esScaledPotential_empty hUnif M]
        rw [hEmpEr] at hDrop; omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, breakerScoreFrom_empty,
        G.esScaledPotential_empty hUnif M]

/-- At the start of a $k$-uniform game (`rem = G.board, M = ∅`), the scaled Erdős–Selfridge
potential equals `G.numWinningSets`. -/
lemma esScaledPotential_board_empty {G : PositionalGame V} {k : ℕ} (hUnif : G.IsUniform k) :
    G.esScaledPotential k G.board ∅ = G.numWinningSets := by
  have hTerm : ∀ e ∈ G.winningSets, 2 ^ (k - (e ∩ G.board).card) = 1 := fun e he ↦ by
    rw [Finset.inter_eq_left.mpr (G.winningSets_subset_board e he), hUnif e he, Nat.sub_self,
      Nat.pow_zero]
  unfold esScaledPotential
  rw [esAliveSets_board_empty, Finset.sum_congr rfl hTerm, Finset.sum_const, smul_eq_mul, mul_one,
    numWinningSets_def]

/-- **Theorem 1 (Breaker-first form, natural-number scaling)**: in any $k$-uniform positional
game, $2^k \cdot \mathrm{scoreBreakerFirst}(\mathcal{G}, k) \le |\mathcal{F}|$. -/
theorem thm_ES_scoreBreakerFirst_nat {G : PositionalGame V} {k : ℕ} (hUnif : G.IsUniform k) :
    2 ^ k * G.scoreBreakerFirst k ≤ G.numWinningSets := by
  rw [scoreBreakerFirst_def, ← G.esScaledPotential_board_empty hUnif]
  exact G.mul_breakerScoreFrom_le_esScaledPotential hUnif G.board.card G.board ∅ rfl
    (Finset.disjoint_empty_right G.board)

/-- **Theorem 1 (Breaker-first form)**: in any $k$-uniform positional game,
$\mathrm{scoreBreakerFirst}(\mathcal{G}, k) \le |\mathcal{F}| \cdot 2^{-k}$. -/
theorem thm_ES_scoreBreakerFirst {G : PositionalGame V} {k : ℕ} (hUnif : G.IsUniform k) :
    (G.scoreBreakerFirst k : ℝ) ≤ (G.numWinningSets : ℝ) / (2 : ℝ) ^ k := by
  have hNat : ((2 ^ k * G.scoreBreakerFirst k : ℕ) : ℝ) ≤ (G.numWinningSets : ℝ) := by
    exact_mod_cast G.thm_ES_scoreBreakerFirst_nat hUnif
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)]; push_cast at hNat; linarith

/-- **Theorem 1 (`\label{thm:ES}`, $s = 1$ lower bound, natural-number scaling)**: in any
$k$-uniform positional game,
$(2^k - 1) \cdot |\mathcal{F}| \le 2^k \cdot \mathrm{SC}(\mathcal{G}, 1)$. -/
theorem thm_ES_score_one_nat {G : PositionalGame V} {k : ℕ} (hUnif : G.IsUniform k) :
    (2 ^ k - 1) * G.numWinningSets ≤ 2 ^ k * G.score 1 := by
  rcases k with _ | k
  · simp
  · have hDual := G.obs_one_exact_duality hUnif (by omega : 1 ≤ k + 1 + 1)
    rw [show k + 1 + 1 - 1 = k + 1 by omega] at hDual
    have hBF := G.thm_ES_scoreBreakerFirst_nat hUnif
    have hSub : 2 ^ (k + 1) * G.numWinningSets - G.numWinningSets =
        (2 ^ (k + 1) - 1) * G.numWinningSets := by rw [Nat.sub_mul, one_mul]
    rw [← hSub, ← hDual, Nat.mul_add]
    exact Nat.sub_le_of_le_add (by omega)

/-- **Theorem 1 (`\label{thm:ES}`, $s = 1$ lower bound)**: in any $k$-uniform positional game with
$n = |\mathcal{F}|$ winning sets, $\mathrm{SC}(\mathcal{G}, 1) \ge n(1 - 2^{-k})$. -/
theorem thm_ES_score_one {G : PositionalGame V} {k : ℕ} (hUnif : G.IsUniform k) :
    (G.numWinningSets : ℝ) * (1 - 1 / (2 : ℝ) ^ k) ≤ (G.score 1 : ℝ) := by
  have hNat : (((2 ^ k - 1) * G.numWinningSets : ℕ) : ℝ) ≤ ((2 ^ k * G.score 1 : ℕ) : ℝ) := by
    exact_mod_cast G.thm_ES_score_one_nat hUnif
  have hPowGe : (1 : ℕ) ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
  have hPowPos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  rw [Nat.cast_mul, Nat.cast_sub hPowGe, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hNat
  rw [show (G.numWinningSets : ℝ) * (1 - 1 / (2 : ℝ) ^ k) =
    ((2 : ℝ) ^ k - 1) * (G.numWinningSets : ℝ) / (2 : ℝ) ^ k by
      rw [sub_mul, one_mul, sub_div, mul_div_cancel_left₀ _ hPowPos.ne']; ring,
    div_le_iff₀ hPowPos]; linarith

/-- After Maker's first move $m_0 \in G.\mathrm{board}$ in a $k$-uniform game ($k \ge 1$), the
scaled Erdős–Selfridge potential is $|\mathcal{F}| + \mathrm{deg}(m_0)$. -/
lemma esScaledPotential_after_first_move {G : PositionalGame V} {k : ℕ} (hUnif : G.IsUniform k)
    (hk : 1 ≤ k) {m₀ : V} (hm₀ : m₀ ∈ G.board) :
    G.esScaledPotential k (G.board.erase m₀) {m₀} = G.numWinningSets + G.degree m₀ := by
  have hUnion : G.board.erase m₀ ∪ {m₀} = G.board := by
    ext x; simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_singleton]
    exact ⟨fun h ↦ h.elim And.right (fun hxm ↦ hxm ▸ hm₀),
      fun hx ↦ by_cases (fun hxm : x = m₀ ↦ Or.inr hxm) (fun hxm ↦ Or.inl ⟨hxm, hx⟩)⟩
  have hAlive : G.esAliveSets (G.board.erase m₀) {m₀} = G.winningSets := by
    ext e; simp only [mem_esAliveSets, hUnion, and_iff_left_iff_imp]
    exact G.winningSets_subset_board e
  unfold esScaledPotential
  rw [hAlive, ← Finset.sum_filter_add_sum_filter_not G.winningSets (m₀ ∈ ·)]
  have hIn : ∑ e ∈ G.winningSets.filter (m₀ ∈ ·),
      2 ^ (k - (e ∩ G.board.erase m₀).card) = 2 * G.degree m₀ := by
    have hEach : ∀ e ∈ G.winningSets.filter (m₀ ∈ ·),
        2 ^ (k - (e ∩ G.board.erase m₀).card) = 2 := fun e he ↦ by
      obtain ⟨heWin, hm₀E⟩ := Finset.mem_filter.mp he
      have hInter : e ∩ G.board.erase m₀ = e.erase m₀ := by
        ext x; simp only [Finset.mem_inter, Finset.mem_erase]
        exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩,
          fun ⟨h1, h2⟩ ↦ ⟨h2, h1, G.winningSets_subset_board e heWin h2⟩⟩
      rw [hInter, Finset.card_erase_of_mem hm₀E, hUnif e heWin, show k - (k - 1) = 1 by omega,
        Nat.pow_one]
    rw [Finset.sum_congr rfl hEach, Finset.sum_const, smul_eq_mul, mul_comm, degree_def,
      incWinningSets_def]
  have hNotIn : ∑ e ∈ G.winningSets.filter (m₀ ∉ ·),
      2 ^ (k - (e ∩ G.board.erase m₀).card) = G.numWinningSets - G.degree m₀ := by
    have hEach : ∀ e ∈ G.winningSets.filter (m₀ ∉ ·),
        2 ^ (k - (e ∩ G.board.erase m₀).card) = 1 := fun e he ↦ by
      obtain ⟨heWin, hm₀NotE⟩ := Finset.mem_filter.mp he
      have hInter : e ∩ G.board.erase m₀ = e := by
        ext x; simp only [Finset.mem_inter, Finset.mem_erase]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun hxm ↦ hm₀NotE (hxm ▸ h),
          G.winningSets_subset_board e heWin h⟩⟩
      rw [hInter, hUnif e heWin, Nat.sub_self, Nat.pow_zero]
    have hPart := Finset.sum_filter_add_sum_filter_not G.winningSets (m₀ ∈ ·) (fun _ ↦ (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at hPart
    rw [Finset.sum_congr rfl hEach, Finset.sum_const, smul_eq_mul, mul_one,
      degree_def, incWinningSets_def, numWinningSets_def] at *; omega
  have hDegLe : G.degree m₀ ≤ G.numWinningSets := by
    rw [degree_def, incWinningSets_def, numWinningSets_def]; exact Finset.card_filter_le _ _
  omega

/-- **Theorem 1 (`\label{thm:ES}`, sharp Maker-first upper bound at $s = k$, natural scaling)**:
in any $k$-uniform positional game,
$2^k \cdot \mathrm{SC}(\mathcal{G}, k) \le |\mathcal{F}| + \Delta(\mathcal{F})$. -/
theorem thm_ES_score_k_nat {G : PositionalGame V} {k : ℕ} (hUnif : G.IsUniform k) :
    2 ^ k * G.score k ≤ G.numWinningSets + G.maxDegree := by
  rcases k with _ | k
  · have := G.score_le_numWinningSets 0; omega
  · rw [score_def]
    by_cases hne : G.board.Nonempty
    · rw [G.makerScoreFrom_of_nonempty (k + 1) hne ∅]
      obtain ⟨m₀, hm₀, hSup⟩ := Finset.exists_mem_eq_sup' hne
        (fun v ↦ G.breakerScoreFrom (k + 1) (G.board.erase v) (insert v ∅))
      rw [hSup]
      have hPot := G.mul_breakerScoreFrom_le_esScaledPotential hUnif (G.board.erase m₀).card
        (G.board.erase m₀) {m₀} rfl
        (Finset.disjoint_singleton_right.mpr (Finset.notMem_erase m₀ G.board))
      rw [G.esScaledPotential_after_first_move hUnif (by omega) hm₀] at hPot
      exact hPot.trans (Nat.add_le_add_left (G.degree_le_maxDegree m₀) _)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, makerScoreFrom_empty]
      have hEmpWin : G.winningSets = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ by
        have hSub := G.winningSets_subset_board e he
        rw [Finset.not_nonempty_iff_eq_empty.mp hne] at hSub
        have hCard0 := Finset.card_eq_zero.mpr (Finset.subset_empty.mp hSub)
        have hCardK := hUnif e he; omega
      rw [terminalScore_def, goodWinningSets_def, hEmpWin]; simp

/-- **Theorem 1 (`\label{thm:ES}`, sharp Maker-first upper bound at $s = k$)**: in any
$k$-uniform game, $\mathrm{SC}(\mathcal{G}, k) \le (|\mathcal{F}| + \Delta(\mathcal{F})) 2^{-k}$. -/
theorem thm_ES_score_k {G : PositionalGame V} {k : ℕ} (hUnif : G.IsUniform k) :
    (G.score k : ℝ) ≤ ((G.numWinningSets : ℝ) + (G.maxDegree : ℝ)) / (2 : ℝ) ^ k := by
  have hNat : ((2 ^ k * G.score k : ℕ) : ℝ) ≤ ((G.numWinningSets + G.maxDegree : ℕ) : ℝ) := by
    exact_mod_cast G.thm_ES_score_k_nat hUnif
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)]; push_cast at hNat ⊢; linarith

end PositionalGame

/-! ### Errata Counterexample for Theorem 1 Maker-First without $+\Delta(\mathcal{F}) 2^{-k}$ -/

/-- The 2-uniform positional game on `Fin 3` with $n = 2$ hyperedges $\{0, 1\}$ and $\{0, 2\}$.
When Maker moves first, Maker claims vertex `0` on turn 1 and claims whichever of `1, 2` Breaker
does not claim on turn 2, scoring $\mathrm{SC}(\mathcal{G}, 2) = 1 > n 2^{-k} = 2 \cdot 2^{-2} =
1/2$. With the first-move term $\Delta(\mathcal{F}) 2^{-k} = 2 \cdot 2^{-2} = 1/2$, the sharp
bound $(n + \Delta(\mathcal{F})) 2^{-k} = 1$ holds with equality. -/
def esMakerFirstCounterexample : PositionalGame (Fin 3) where
  board := {0, 1, 2}
  winningSets := {{0, 1}, {0, 2}}
  winningSets_subset_board e he x hx := by
    rw [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> revert x <;> decide

/-- `esMakerFirstCounterexample` is $2$-uniform. -/
lemma esMakerFirstCounterexample_isUniform :
    esMakerFirstCounterexample.IsUniform 2 := fun _ he ↦ by
  rcases Finset.mem_insert.mp he with rfl | he2
  · decide
  · rw [Finset.mem_singleton.mp he2]; decide

/-- `esMakerFirstCounterexample` has $n = 2$ winning sets. -/
lemma esMakerFirstCounterexample_numWinningSets :
    esMakerFirstCounterexample.numWinningSets = 2 := by decide

/-- In `esMakerFirstCounterexample`, Maker scores $1$ full winning set when moving first at
threshold $s = k = 2$. -/
lemma esMakerFirstCounterexample_score : esMakerFirstCounterexample.score 2 = 1 := by decide

/-- Counterexample witness for `README.md#formalization-notes`: on `esMakerFirstCounterexample`
($k = 2, n = 2$),
Maker-first $\mathrm{SC}(\mathcal{G}, 2) = 1$ strictly exceeds $n 2^{-k} = 2 / 4 = 1/2$. -/
theorem esMakerFirstCounterexample_exceeds_unshifted_bound :
    ¬ ((esMakerFirstCounterexample.score 2 : ℝ) ≤
        (esMakerFirstCounterexample.numWinningSets : ℝ) / (2 : ℝ) ^ 2) := by
  rw [esMakerFirstCounterexample_score, esMakerFirstCounterexample_numWinningSets]; norm_num

/-! ### Infinite Bounded-Degree ($\Delta = 2$) Counterexample Family for Theorem 1 Maker-First -/

/-- A single $4$-cycle $C_4$ on `Fin 4` as a $2$-uniform, $2$-regular positional game with
$n = 4$ edges. Even when Breaker moves first, Maker guarantees at least $1$ full edge. -/
def cycleFourGame : PositionalGame (Fin 4) where
  board := Finset.univ
  winningSets := {{0, 1}, {1, 2}, {2, 3}, {3, 0}}
  winningSets_subset_board _ _ _ _ := Finset.mem_univ _

lemma cycleFourGame_isUniform : cycleFourGame.IsUniform 2 := fun e he ↦ by
  simp only [cycleFourGame, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl <;> decide

lemma cycleFourGame_scoreBreakerFirst : cycleFourGame.scoreBreakerFirst 2 = 1 := by decide

private lemma cycleFour_two_edges (k : Fin 4) :
    ∃ e₁ e₂ : Finset (Fin 4), ∀ e ∈ cycleFourGame.winningSets, k ∈ e → e = e₁ ∨ e = e₂ := by
  have hkCases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by revert k; decide
  rcases hkCases with rfl | rfl | rfl | rfl
  · exact ⟨{0, 1}, {3, 0}, by decide⟩
  · exact ⟨{0, 1}, {1, 2}, by decide⟩
  · exact ⟨{1, 2}, {2, 3}, by decide⟩
  · exact ⟨{2, 3}, {3, 0}, by decide⟩

/-- Embedding of the $i$-th disjoint copy of $C_4$ into $\{4i, 4i + 1, 4i + 2, 4i + 3\} \subset
\mathbb{N}$. -/
def c4ShiftEmb (i : ℕ) : Fin 4 ↪ ℕ where
  toFun k := 4 * i + k.val
  inj' _ _ h := Fin.ext (by dsimp at h; omega)

@[simp]
lemma c4ShiftEmb_apply (i : ℕ) (k : Fin 4) : c4ShiftEmb i k = 4 * i + k.val := rfl

/-- The $i$-th disjoint $C_4$ component game on $\{4i, 4i + 1, 4i + 2, 4i + 3\}$. -/
def c4CopyGame (i : ℕ) : PositionalGame ℕ := cycleFourGame.map (c4ShiftEmb i)

/-- Disjoint union of `m` copies of $C_4$ on vertices $\{0, \dots, 4m - 1\}$. -/
def c4UnionGame (m : ℕ) : PositionalGame ℕ where
  board := Finset.range (4 * m)
  winningSets := (Finset.range m).biUnion (fun i ↦ (c4CopyGame i).winningSets)
  winningSets_subset_board e he v hv := by
    obtain ⟨i, hi, hei⟩ := Finset.mem_biUnion.mp he; rw [Finset.mem_range] at hi
    have hvB := (c4CopyGame i).winningSets_subset_board e hei hv
    dsimp only [c4CopyGame] at hvB; rw [PositionalGame.map_board, Finset.mem_map] at hvB
    obtain ⟨k, _, rfl⟩ := hvB; have := k.isLt; rw [Finset.mem_range, c4ShiftEmb_apply]; omega

/-- Infinite bounded-degree ($\Delta = 2$) counterexample family showing that the
$\Delta(\mathcal{F}) 2^{-k}$ first-move term in Theorem 1 cannot be omitted
even when $\Delta = 2$ is constant: `m` disjoint copies of $C_4$ plus one disjoint $P_3$ cherry
on $\{4m, 4m + 1, 4m + 2\}$ have $n = 4m + 2$ edges, $\Delta = 2$, and
$\mathrm{SC}(\mathcal{G}_m, 2) = m + 1 > (4m + 2)/4$. -/
def esMakerFirstBoundedCounterexample (m : ℕ) : PositionalGame ℕ where
  board := Finset.range (4 * m + 3)
  winningSets := (c4UnionGame m).winningSets ∪ {{4 * m, 4 * m + 1}, {4 * m, 4 * m + 2}}
  winningSets_subset_board e he v hv := by
    rw [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with heC4 | rfl | rfl
    · have hvB := (c4UnionGame m).winningSets_subset_board e heC4 hv
      dsimp only [c4UnionGame] at hvB; rw [Finset.mem_range] at hvB ⊢; omega
    all_goals
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rw [Finset.mem_range]; rcases hv with rfl | rfl <;> omega

lemma esMakerFirstBoundedCounterexample_isUniform (m : ℕ) :
    (esMakerFirstBoundedCounterexample m).IsUniform 2 := fun e he ↦ by
  rw [esMakerFirstBoundedCounterexample, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton] at he
  rcases he with heC4 | rfl | rfl
  · obtain ⟨i, _, hei⟩ := Finset.mem_biUnion.mp heC4
    exact PositionalGame.isUniform_map (c4ShiftEmb i) cycleFourGame_isUniform e hei
  all_goals exact Finset.card_pair (by omega)

lemma esMakerFirstBoundedCounterexample_numWinningSets (m : ℕ) :
    (esMakerFirstBoundedCounterexample m).numWinningSets = 4 * m + 2 := by
  rw [PositionalGame.numWinningSets_def, esMakerFirstBoundedCounterexample]
  have hDisj : (Finset.range m : Set ℕ).PairwiseDisjoint (fun i ↦ (c4CopyGame i).winningSets) :=
    fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun e hei hej ↦ by
      dsimp only [c4CopyGame] at hei hej
      rw [PositionalGame.map_winningSets, Finset.mem_map] at hei hej
      obtain ⟨e₁, he₁, rfl⟩ := hei; obtain ⟨e₂, _, hEq⟩ := hej
      simp only [PositionalGame.finsetEmb_apply] at hEq ⊢
      obtain ⟨k₁, hk₁⟩ := Finset.card_pos.mp (by rw [cycleFourGame_isUniform e₁ he₁]; omega)
      have hMem : c4ShiftEmb i k₁ ∈ Finset.map (c4ShiftEmb j) e₂ :=
        hEq ▸ Finset.mem_map_of_mem _ hk₁
      obtain ⟨k₂, _, hEqK⟩ := Finset.mem_map.mp hMem
      have := k₁.isLt; have := k₂.isLt; simp only [c4ShiftEmb_apply] at hEqK; exact hij (by omega)
  have hC4Card : (c4UnionGame m).winningSets.card = 4 * m := by
    dsimp only [c4UnionGame]; rw [Finset.card_biUnion hDisj]
    have hEach : ∀ i ∈ Finset.range m, (c4CopyGame i).winningSets.card = 4 := fun i _ ↦ by
      rw [← PositionalGame.numWinningSets_def, c4CopyGame, PositionalGame.numWinningSets_map,
        PositionalGame.numWinningSets_def]; decide
    rw [Finset.sum_congr rfl hEach, Finset.sum_const, Finset.card_range, smul_eq_mul]; ring
  have hDisjCh : Disjoint (c4UnionGame m).winningSets {{4 * m, 4 * m + 1}, {4 * m, 4 * m + 2}} :=
    Finset.disjoint_left.mpr fun e heC4 heCh ↦ by
      have hSub := (c4UnionGame m).winningSets_subset_board e heC4
      simp only [Finset.mem_insert, Finset.mem_singleton] at heCh
      rcases heCh with rfl | rfl <;>
        · have hM := hSub (Finset.mem_insert_self (4 * m) _)
          dsimp only [c4UnionGame] at hM; rw [Finset.mem_range] at hM; omega
  have hNeCh : ({4 * m, 4 * m + 1} : Finset ℕ) ≠ {4 * m, 4 * m + 2} := fun hEq ↦ by
    have hM : 4 * m + 1 ∈ ({4 * m, 4 * m + 2} : Finset ℕ) :=
      hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hM; omega
  rw [Finset.card_union_of_disjoint hDisjCh, hC4Card, Finset.card_pair hNeCh]

lemma esMakerFirstBoundedCounterexample_maxDegree (m : ℕ) :
    (esMakerFirstBoundedCounterexample m).maxDegree = 2 := by
  have hDegLe : ∀ v, (esMakerFirstBoundedCounterexample m).degree v ≤ 2 := fun v ↦ by
    rw [PositionalGame.degree_def]
    by_cases hv : v < 4 * m
    · let i := v / 4; have hk : v % 4 < 4 := Nat.mod_lt v (by decide)
      obtain ⟨e₁, e₂, hTwo⟩ := cycleFour_two_edges ⟨v % 4, hk⟩
      have hSub : (esMakerFirstBoundedCounterexample m).incWinningSets v ⊆
          {PositionalGame.finsetEmb (c4ShiftEmb i) e₁,
           PositionalGame.finsetEmb (c4ShiftEmb i) e₂} := fun e he ↦ by
        rw [PositionalGame.mem_incWinningSets, esMakerFirstBoundedCounterexample,
          Finset.mem_union] at he
        rcases he with ⟨heC4 | heCh, hvE⟩
        · obtain ⟨j, _, hej⟩ := Finset.mem_biUnion.mp heC4
          dsimp only [c4CopyGame] at hej
          rw [PositionalGame.map_winningSets, Finset.mem_map] at hej
          obtain ⟨e₀, he₀, rfl⟩ := hej; rw [PositionalGame.finsetEmb_apply, Finset.mem_map] at hvE
          obtain ⟨k₀, hk₀, hEqK⟩ := hvE; simp only [c4ShiftEmb_apply] at hEqK
          have := k₀.isLt; have hj : j = i := by omega
          have hk₀Eq : k₀ = ⟨v % 4, hk⟩ := Fin.ext (by dsimp; omega)
          subst hj; rw [← hk₀Eq] at hTwo; rcases hTwo e₀ he₀ hk₀ with rfl | rfl <;> simp
        · exfalso; simp only [Finset.mem_insert, Finset.mem_singleton] at heCh hvE
          rcases heCh with h | h <;> rw [h] at hvE <;>
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hvE; omega
      exact (Finset.card_le_card hSub).trans Finset.card_le_two
    · have hSub : (esMakerFirstBoundedCounterexample m).incWinningSets v ⊆
          {{4 * m, 4 * m + 1}, {4 * m, 4 * m + 2}} := fun e he ↦ by
        rw [PositionalGame.mem_incWinningSets, esMakerFirstBoundedCounterexample,
          Finset.mem_union] at he
        rcases he.1 with heC4 | heCh
        · have hvB := (c4UnionGame m).winningSets_subset_board e heC4 he.2
          dsimp only [c4UnionGame] at hvB; rw [Finset.mem_range] at hvB; omega
        · exact heCh
      exact (Finset.card_le_card hSub).trans Finset.card_le_two
  have hAtCenter : 2 ≤ (esMakerFirstBoundedCounterexample m).degree (4 * m) := by
    rw [PositionalGame.degree_def]
    have hSub : {{4 * m, 4 * m + 1}, {4 * m, 4 * m + 2}} ⊆
        (esMakerFirstBoundedCounterexample m).incWinningSets (4 * m) := fun e he ↦ by
      rw [PositionalGame.mem_incWinningSets, esMakerFirstBoundedCounterexample, Finset.mem_union]
      refine ⟨Or.inr he, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;> exact Finset.mem_insert_self _ _
    have hNe : ({4 * m, 4 * m + 1} : Finset ℕ) ≠ {4 * m, 4 * m + 2} := fun hEq ↦ by
      have hM : 4 * m + 1 ∈ ({4 * m, 4 * m + 2} : Finset ℕ) :=
        hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hM; omega
    simpa [Finset.card_pair hNe] using Finset.card_le_card hSub
  have hMaxLe : (esMakerFirstBoundedCounterexample m).maxDegree ≤ 2 := by
    rw [PositionalGame.maxDegree_def]; exact Finset.sup_le fun v _ ↦ hDegLe v
  have hGe := hAtCenter.trans ((esMakerFirstBoundedCounterexample m).degree_le_maxDegree (4 * m))
  omega

private lemma c4UnionGame_scoreBreakerFirst (m : ℕ) :
    m ≤ (c4UnionGame m).scoreBreakerFirst 2 := by
  have hBoard : ∀ i ∈ Finset.range m, (c4CopyGame i).board ⊆ (c4UnionGame m).board :=
    fun i hi v hv ↦ by
      rw [Finset.mem_range] at hi; dsimp only [c4CopyGame] at hv
      rw [PositionalGame.map_board, Finset.mem_map] at hv
      obtain ⟨k, _, rfl⟩ := hv; have := k.isLt
      dsimp only [c4UnionGame]; rw [Finset.mem_range, c4ShiftEmb_apply]; omega
  have hBoardDisj : (Finset.range m : Set ℕ).PairwiseDisjoint (fun i ↦ (c4CopyGame i).board) :=
    fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun v hv1 hv2 ↦ by
      dsimp only [c4CopyGame] at hv1 hv2; rw [PositionalGame.map_board, Finset.mem_map] at hv1 hv2
      obtain ⟨k₁, _, rfl⟩ := hv1; obtain ⟨k₂, _, hEq⟩ := hv2
      simp only [c4ShiftEmb_apply] at hEq; have := k₁.isLt; have := k₂.isLt; exact hij (by omega)
  have hWinDisj : (Finset.range m : Set ℕ).PairwiseDisjoint
      (fun i ↦ (c4CopyGame i).winningSets) := fun i hi j hj hij ↦
    Finset.disjoint_left.mpr fun e hei hej ↦ by
      obtain ⟨v, hv⟩ := Finset.card_pos.mp
        (by rw [PositionalGame.isUniform_map _ cycleFourGame_isUniform e hei]; omega)
      exact Finset.disjoint_left.mp (hBoardDisj hi hj hij)
        ((c4CopyGame i).winningSets_subset_board e hei hv)
        ((c4CopyGame j).winningSets_subset_board e hej hv)
  have hSum := (c4UnionGame m).le_scoreBreakerFirst_of_disjoint_subgames
    (Finset.range m) c4CopyGame 2 hBoard hBoardDisj
    (fun i hi ↦ Finset.subset_biUnion_of_mem (fun k ↦ (c4CopyGame k).winningSets) hi) hWinDisj
  have hEach : ∀ i ∈ Finset.range m, 1 ≤ (c4CopyGame i).scoreBreakerFirst 2 := fun i _ ↦ by
    rw [c4CopyGame, PositionalGame.scoreBreakerFirst_map, cycleFourGame_scoreBreakerFirst]
  exact (by simp : m = ∑ _ ∈ Finset.range m, 1).trans_le ((Finset.sum_le_sum hEach).trans hSum)

private lemma inter_insert_of_mem {α : Type*} [DecidableEq α] {a : α} {M B : Finset α}
    (ha : a ∈ B) : insert a M ∩ B = insert a (M ∩ B) := by
  ext x; simp only [Finset.mem_inter, Finset.mem_insert]
  exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim Or.inl fun h3 ↦ Or.inr ⟨h3, h2⟩,
    fun h ↦ h.elim (fun h1 ↦ ⟨Or.inl h1, h1 ▸ ha⟩) fun ⟨h1, h2⟩ ↦ ⟨Or.inr h1, h2⟩⟩

private lemma inter_insert_of_notMem {α : Type*} [DecidableEq α] {a : α} {M B : Finset α}
    (ha : a ∉ B) : insert a M ∩ B = M ∩ B := by
  ext x; simp only [Finset.mem_inter, Finset.mem_insert]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.resolve_left fun hEq ↦ ha (hEq ▸ h2), h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨Or.inr h1, h2⟩⟩

private lemma c4Union_erase_inter (m : ℕ) {rem₁ : Finset ℕ}
    (hRem₁ : rem₁ ⊆ (c4UnionGame m).board) (M : Finset ℕ) (y : ℕ) :
    (c4UnionGame m).breakerScoreFrom 2 rem₁ (M ∩ (c4UnionGame m).board) ≤
      (c4UnionGame m).breakerScoreFrom 2 (rem₁.erase y)
        (insert y M ∩ (c4UnionGame m).board) := by
  by_cases hyB : y ∈ (c4UnionGame m).board
  · rw [inter_insert_of_mem hyB]
    exact (c4UnionGame m).breakerScoreFrom_le_breakerScoreFrom_erase_insert_any 2 _ _ y
  · rw [Finset.erase_eq_of_notMem fun h ↦ hyB (hRem₁ h), inter_insert_of_notMem hyB]

private lemma esBounded_aux (m : ℕ) :
    ∀ (n : ℕ) (rem M rem₁ : Finset ℕ), rem.card = n →
      rem₁ ⊆ rem → rem₁ ⊆ (c4UnionGame m).board →
      ((4 * m + 1 ∈ M ∨ 4 * m + 2 ∈ M) ∨ (4 * m + 1 ∈ rem ∧ 4 * m + 2 ∈ rem)) →
      4 * m ∈ M →
      (c4UnionGame m).breakerScoreFrom 2 rem₁ (M ∩ (c4UnionGame m).board) + 1 ≤
        (esMakerFirstBoundedCounterexample m).breakerScoreFrom 2 rem M := by
  have hTerm : ∀ M' : Finset ℕ, 4 * m ∈ M' → (4 * m + 1 ∈ M' ∨ 4 * m + 2 ∈ M') →
      (c4UnionGame m).terminalScore 2 (M' ∩ (c4UnionGame m).board) + 1 ≤
        (esMakerFirstBoundedCounterexample m).terminalScore 2 M' := fun M' hCenter hEnd ↦ by
    have hSub : (c4UnionGame m).goodWinningSets 2 (M' ∩ (c4UnionGame m).board) ⊆
        (esMakerFirstBoundedCounterexample m).goodWinningSets 2 M' := fun e he ↦ by
      rw [PositionalGame.mem_goodWinningSets] at he ⊢
      refine ⟨by rw [esMakerFirstBoundedCounterexample, Finset.mem_union]; exact Or.inl he.1,
        he.2.trans (Finset.card_le_card fun x hx ↦ Finset.mem_inter.mpr
          ⟨(Finset.mem_inter.mp hx).1, (Finset.mem_inter.mp (Finset.mem_inter.mp hx).2).1⟩)⟩
    let endV := if 4 * m + 1 ∈ M' then 4 * m + 1 else 4 * m + 2
    have hEndM' : endV ∈ M' := by
      dsimp only [endV]; split_ifs with h1 <;> [exact h1; exact hEnd.resolve_left h1]
    have he₀Mem : ({4 * m, endV} : Finset ℕ) ∈
        (esMakerFirstBoundedCounterexample m).goodWinningSets 2 M' := by
      rw [PositionalGame.mem_goodWinningSets, esMakerFirstBoundedCounterexample, Finset.mem_union]
      refine ⟨Or.inr (by dsimp only [endV]; split_ifs <;> simp), ?_⟩
      have hSubM : ({4 * m, endV} : Finset ℕ) ⊆ M' := fun z hz ↦ by
        rcases Finset.mem_insert.mp hz with rfl | hz' <;>
          [exact hCenter; exact (Finset.mem_singleton.mp hz') ▸ hEndM']
      rw [Finset.inter_eq_left.mpr hSubM,
        Finset.card_pair (by dsimp only [endV]; split_ifs <;> omega)]
    have he₀Not : ({4 * m, endV} : Finset ℕ) ∉
        (c4UnionGame m).goodWinningSets 2 (M' ∩ (c4UnionGame m).board) := fun he ↦ by
      have hM := (c4UnionGame m).winningSets_subset_board _
        (PositionalGame.mem_goodWinningSets.mp he).1 (Finset.mem_insert_self _ _)
      dsimp only [c4UnionGame] at hM; rw [Finset.mem_range] at hM; omega
    rw [PositionalGame.terminalScore_def, PositionalGame.terminalScore_def,
      ← Finset.card_insert_of_notMem he₀Not]
    exact Finset.card_le_card (Finset.insert_subset he₀Mem hSub)
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro rem M rem₁ hk hSub hSubB hState hCenter
    by_cases hne : rem.Nonempty
    · rw [(esMakerFirstBoundedCounterexample m).breakerScoreFrom_of_nonempty 2 hne M]
      refine Finset.le_inf' hne _ fun b hb ↦ ?_
      have hStepWith : ∀ y ∈ rem.erase b,
          (c4UnionGame m).breakerScoreFrom 2 rem₁ (M ∩ (c4UnionGame m).board) ≤
            (c4UnionGame m).breakerScoreFrom 2 ((rem₁.erase b).erase y)
              (insert y M ∩ (c4UnionGame m).board) →
          ((4 * m + 1 ∈ insert y M ∨ 4 * m + 2 ∈ insert y M) ∨
            (4 * m + 1 ∈ (rem.erase b).erase y ∧ 4 * m + 2 ∈ (rem.erase b).erase y)) →
          (c4UnionGame m).breakerScoreFrom 2 rem₁ (M ∩ (c4UnionGame m).board) + 1 ≤
            (esMakerFirstBoundedCounterexample m).makerScoreFrom 2 (rem.erase b) M :=
        fun y hy hC4Le hState' ↦ by
          have hCardLt : ((rem.erase b).erase y).card < n := by
            have := Finset.card_erase_lt_of_mem hy; have := Finset.card_erase_lt_of_mem hb; omega
          have hIH := ih _ hCardLt ((rem.erase b).erase y) (insert y M) ((rem₁.erase b).erase y)
            rfl (Finset.erase_subset_erase y (Finset.erase_subset_erase b hSub))
            ((Finset.erase_subset y _).trans ((Finset.erase_subset b _).trans hSubB))
            hState' (Finset.mem_insert_of_mem hCenter)
          exact (Nat.add_le_add_right hC4Le 1).trans (hIH.trans
            ((esMakerFirstBoundedCounterexample m).breakerScoreFrom_erase_insert_le_makerScoreFrom
              2 hy M))
      have hDropB : ¬ (b ∈ rem₁ ∧ (rem₁.erase b).Nonempty) →
          (c4UnionGame m).breakerScoreFrom 2 rem₁ (M ∩ (c4UnionGame m).board) ≤
            (c4UnionGame m).breakerScoreFrom 2 (rem₁.erase b) (M ∩ (c4UnionGame m).board) :=
        fun hNot ↦ by
          by_cases hb1 : b ∈ rem₁
          · have hEmp : rem₁.erase b = ∅ :=
              Finset.not_nonempty_iff_eq_empty.mp fun h ↦ hNot ⟨hb1, h⟩
            have hLe := (c4UnionGame m).breakerScoreFrom_le_makerScoreFrom_erase 2 hb1
              (M ∩ (c4UnionGame m).board)
            rw [hEmp, PositionalGame.makerScoreFrom_empty,
              ← PositionalGame.breakerScoreFrom_empty] at hLe; rwa [hEmp]
          · rw [Finset.erase_eq_of_notMem hb1]
      have hActStep : b ∈ rem₁ → (hne1 : (rem₁.erase b).Nonempty) →
          ∃ y ∈ rem₁.erase b,
            (c4UnionGame m).breakerScoreFrom 2 rem₁ (M ∩ (c4UnionGame m).board) ≤
              (c4UnionGame m).breakerScoreFrom 2 ((rem₁.erase b).erase y)
                (insert y M ∩ (c4UnionGame m).board) := fun hb1 hne1 ↦ by
        obtain ⟨y, hy1, hSup⟩ := Finset.exists_mem_eq_sup' hne1
          (fun u ↦ (c4UnionGame m).breakerScoreFrom 2 ((rem₁.erase b).erase u)
            (insert u (M ∩ (c4UnionGame m).board)))
        have hyB : y ∈ (c4UnionGame m).board := hSubB (Finset.mem_of_mem_erase hy1)
        have hLe := (c4UnionGame m).breakerScoreFrom_le_makerScoreFrom_erase 2 hb1
          (M ∩ (c4UnionGame m).board)
        rw [(c4UnionGame m).makerScoreFrom_of_nonempty 2 hne1 (M ∩ (c4UnionGame m).board),
          hSup, ← inter_insert_of_mem hyB] at hLe; exact ⟨y, hy1, hLe⟩
      rcases hState with hHit | ⟨haRem, hbRem⟩
      · have hHitIns : ∀ y : ℕ, 4 * m + 1 ∈ insert y M ∨ 4 * m + 2 ∈ insert y M := fun _ ↦
          hHit.elim (fun h ↦ Or.inl (Finset.mem_insert_of_mem h))
            (fun h ↦ Or.inr (Finset.mem_insert_of_mem h))
        by_cases hAct : b ∈ rem₁ ∧ (rem₁.erase b).Nonempty
        · obtain ⟨y, hy1, hC4Le⟩ := hActStep hAct.1 hAct.2
          exact hStepWith y (Finset.erase_subset_erase b hSub hy1) hC4Le (Or.inl (hHitIns y))
        · by_cases hneEr : (rem.erase b).Nonempty
          · obtain ⟨y, hy⟩ := hneEr
            exact hStepWith y hy ((hDropB hAct).trans (c4Union_erase_inter m
              ((Finset.erase_subset b _).trans hSubB) M y)) (Or.inl (hHitIns y))
          · have hEmpEr : rem.erase b = ∅ := Finset.not_nonempty_iff_eq_empty.mp hneEr
            have hEmp1 : rem₁.erase b = ∅ :=
              Finset.subset_empty.mp (hEmpEr ▸ Finset.erase_subset_erase b hSub)
            have hD := hDropB hAct; rw [hEmpEr, PositionalGame.makerScoreFrom_empty]
            rw [hEmp1, PositionalGame.breakerScoreFrom_empty] at hD
            exact (Nat.add_le_add_right hD 1).trans (hTerm M hCenter hHit)
      · by_cases hEnd : b = 4 * m + 1 ∨ b = 4 * m + 2
        · let y₀ := if b = 4 * m + 1 then 4 * m + 2 else 4 * m + 1
          have hyIn : y₀ ∈ rem.erase b := by
            dsimp only [y₀]; split_ifs <;>
              exact Finset.mem_erase.mpr ⟨by omega, by first | exact hbRem | exact haRem⟩
          have hbNot1 : b ∉ rem₁ := fun h ↦ by
            have hB := hSubB h; dsimp only [c4UnionGame] at hB; rw [Finset.mem_range] at hB
            rcases hEnd with rfl | rfl <;> omega
          have hDrop1 : (c4UnionGame m).breakerScoreFrom 2 rem₁ (M ∩ (c4UnionGame m).board) ≤
              (c4UnionGame m).breakerScoreFrom 2 (rem₁.erase b) (M ∩ (c4UnionGame m).board) := by
            rw [Finset.erase_eq_of_notMem hbNot1]
          exact hStepWith y₀ hyIn
            (hDrop1.trans (c4Union_erase_inter m ((Finset.erase_subset b _).trans hSubB) M _))
            (Or.inl (by dsimp only [y₀]; split_ifs <;> simp))
        · push Not at hEnd
          by_cases hAct : b ∈ rem₁ ∧ (rem₁.erase b).Nonempty
          · obtain ⟨y, hy1, hC4Le⟩ := hActStep hAct.1 hAct.2
            have hyB : y ∈ (c4UnionGame m).board := hSubB (Finset.mem_of_mem_erase hy1)
            dsimp only [c4UnionGame] at hyB; rw [Finset.mem_range] at hyB
            exact hStepWith y (Finset.erase_subset_erase b hSub hy1) hC4Le (Or.inr
              ⟨Finset.mem_erase.mpr ⟨by omega, Finset.mem_erase.mpr ⟨Ne.symm hEnd.1, haRem⟩⟩,
               Finset.mem_erase.mpr ⟨by omega, Finset.mem_erase.mpr ⟨Ne.symm hEnd.2, hbRem⟩⟩⟩)
          · have hyIn : 4 * m + 1 ∈ rem.erase b := Finset.mem_erase.mpr ⟨Ne.symm hEnd.1, haRem⟩
            exact hStepWith (4 * m + 1) hyIn ((hDropB hAct).trans (c4Union_erase_inter m
              ((Finset.erase_subset b _).trans hSubB) M _))
              (Or.inl (Or.inl (Finset.mem_insert_self _ _)))
    · have hEmp : rem = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      have hEmp1 : rem₁ = ∅ := Finset.subset_empty.mp (hEmp ▸ hSub)
      rw [hEmp, PositionalGame.breakerScoreFrom_empty,
        hEmp1, PositionalGame.breakerScoreFrom_empty]
      rcases hState with hHit | ⟨haRem, _⟩
      · exact hTerm M hCenter hHit
      · rw [hEmp] at haRem; exact absurd haRem (Finset.notMem_empty _)

theorem esMakerFirstBoundedCounterexample_score (m : ℕ) :
    (esMakerFirstBoundedCounterexample m).score 2 = m + 1 := by
  have hMem : 4 * m ∈ (esMakerFirstBoundedCounterexample m).board := by
    rw [esMakerFirstBoundedCounterexample, Finset.mem_range]; omega
  have hA : 4 * m + 1 ∈ (esMakerFirstBoundedCounterexample m).board.erase (4 * m) := by
    rw [Finset.mem_erase, esMakerFirstBoundedCounterexample, Finset.mem_range]; omega
  have hB : 4 * m + 2 ∈ (esMakerFirstBoundedCounterexample m).board.erase (4 * m) := by
    rw [Finset.mem_erase, esMakerFirstBoundedCounterexample, Finset.mem_range]; omega
  have hAux := esBounded_aux m ((esMakerFirstBoundedCounterexample m).board.erase (4 * m)).card
    ((esMakerFirstBoundedCounterexample m).board.erase (4 * m)) {4 * m} (c4UnionGame m).board rfl
    (fun v hv ↦ by
      dsimp only [c4UnionGame] at hv; rw [Finset.mem_range] at hv
      rw [Finset.mem_erase, esMakerFirstBoundedCounterexample, Finset.mem_range]; omega)
    (Finset.Subset.refl _) (Or.inr ⟨hA, hB⟩) (Finset.mem_singleton_self _)
  have hInter : ({4 * m} : Finset ℕ) ∩ (c4UnionGame m).board = ∅ :=
    Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_singleton_left.mpr (by
      dsimp only [c4UnionGame]; rw [Finset.mem_range]; omega))
  rw [hInter, ← PositionalGame.scoreBreakerFirst_def] at hAux
  have hGe : m + 1 ≤ (esMakerFirstBoundedCounterexample m).score 2 := by
    have h1 := c4UnionGame_scoreBreakerFirst m
    have h2 : (esMakerFirstBoundedCounterexample m).breakerScoreFrom 2
        ((esMakerFirstBoundedCounterexample m).board.erase (4 * m)) {4 * m} ≤
        (esMakerFirstBoundedCounterexample m).score 2 := by
      rw [PositionalGame.score_def]
      exact (esMakerFirstBoundedCounterexample m).breakerScoreFrom_erase_insert_le_makerScoreFrom
        2 hMem ∅
    omega
  have hUp := (esMakerFirstBoundedCounterexample m).thm_ES_score_k_nat
    (esMakerFirstBoundedCounterexample_isUniform m)
  rw [esMakerFirstBoundedCounterexample_numWinningSets,
    esMakerFirstBoundedCounterexample_maxDegree] at hUp; omega

/-- Counterexample family for `README.md#formalization-notes`: for every `m : ℕ`,
`esMakerFirstBoundedCounterexample m` is $2$-uniform with constant maximum degree $\Delta = 2$ and
$n = 4m + 2$ edges, yet Maker-first $\mathrm{SC}(\mathcal{G}_m, 2) = m + 1 > (4m + 2)/4 =
n 2^{-k}$. -/
theorem esMakerFirstBoundedCounterexample_exceeds_unshifted_bound (m : ℕ) :
    ¬ (((esMakerFirstBoundedCounterexample m).score 2 : ℝ) ≤
        ((esMakerFirstBoundedCounterexample m).numWinningSets : ℝ) / (2 : ℝ) ^ 2) := by
  rw [esMakerFirstBoundedCounterexample_score, esMakerFirstBoundedCounterexample_numWinningSets]
  push_cast; linarith

end ErdosSelfridge

/-! ## Section 2.2: Probabilistic LP Upper Bound on $\mathrm{SC}_2$ (Theorem 2 & Table 2) -/

section ProbabilisticPairingBound

/-- The binomial upper tail probability $\mathbb{P}(\mathcal{B}(t, 1/2) \ge c)$ for $t$ fair coin
flips to yield at least $c$ heads, defined by structural recursion along Pascal's identity. -/
noncomputable def binomTail : ℕ → ℕ → ℝ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | t + 1, c + 1 => (binomTail t c + binomTail t (c + 1)) / 2

@[simp] lemma binomTail_zero_right (t : ℕ) : binomTail t 0 = 1 := by cases t <;> rfl
lemma binomTail_zero_left (c : ℕ) : binomTail 0 c = if c = 0 then 1 else 0 := by cases c <;> rfl

/-- Pascal's recurrence for `binomTail`: for all $t, c \in \mathbb{N}$ (including $c = 0$ via
truncated subtraction $0 - 1 = 0$),
$\mathrm{binomTail}(t + 1, c) = \frac{1}{2}(\mathrm{binomTail}(t, c - 1) +
\mathrm{binomTail}(t, c))$. -/
lemma binomTail_succ (t c : ℕ) :
    binomTail (t + 1) c = (binomTail t (c - 1) + binomTail t c) / 2 := by
  cases c <;> [simp [binomTail_zero_right]; rfl]

/-- `binomTail t c` is non-negative. -/
lemma binomTail_nonneg (t c : ℕ) : 0 ≤ binomTail t c := by
  induction t generalizing c with
  | zero => rw [binomTail_zero_left]; split_ifs <;> norm_num
  | succ t ih => rw [binomTail_succ]; have := ih (c - 1); have := ih c; linarith

/-- `binomTail t c` is at most $1$. -/
lemma binomTail_le_one (t c : ℕ) : binomTail t c ≤ 1 := by
  induction t generalizing c with
  | zero => rw [binomTail_zero_left]; split_ifs <;> norm_num
  | succ t ih => rw [binomTail_succ]; have := ih (c - 1); have := ih c; linarith

/-- `binomTail t c` is anti-monotone in the threshold $c$:
$\mathrm{binomTail}(t, c + 1) \le \mathrm{binomTail}(t, c)$. -/
lemma binomTail_succ_le (t c : ℕ) : binomTail t (c + 1) ≤ binomTail t c := by
  induction t generalizing c with
  | zero => cases c <;> simp [binomTail]
  | succ t ih =>
    cases c with
    | zero => rw [binomTail_zero_right]; exact binomTail_le_one (t + 1) 1
    | succ c => simp only [binomTail]; have := ih c; have := ih (c + 1); linarith

/-- Anti-monotonicity of `binomTail` in its second argument. -/
lemma binomTail_anti (t : ℕ) {c₁ c₂ : ℕ} (h : c₁ ≤ c₂) : binomTail t c₂ ≤ binomTail t c₁ := by
  induction h with | refl => exact le_rfl | @step m _ ih => exact (binomTail_succ_le t m).trans ih

/-- Monotonicity of `binomTail` in the number of coin flips $t$:
$\mathrm{binomTail}(t, c) \le \mathrm{binomTail}(t + 1, c)$. -/
lemma binomTail_le_succ (t c : ℕ) : binomTail t c ≤ binomTail (t + 1) c := by
  rw [binomTail_succ]; have := binomTail_anti t (Nat.sub_le c 1); linarith

/-- Monotonicity of `binomTail` in its first argument. -/
lemma binomTail_mono {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) (c : ℕ) : binomTail t₁ c ≤ binomTail t₂ c := by
  induction h with | refl => exact le_rfl | @step m _ ih => exact ih.trans (binomTail_le_succ m c)

/-- Closed-form equivalence of `binomTail t c` with the explicit binomial distribution sum
$2^{-t} \sum_{j = c}^t \binom{t}{j}$. -/
lemma binomTail_eq_sum_choose (t c : ℕ) :
    binomTail t c =
      (∑ j ∈ (Finset.range (t + 1)).filter (c ≤ ·), (Nat.choose t j : ℝ)) / (2 : ℝ) ^ t := by
  induction t generalizing c with
  | zero =>
    rw [binomTail_zero_left]
    rcases c with _ | c
    · simp
    · have hEmp : (Finset.range 1).filter (c + 1 ≤ ·) = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
          simp only [Finset.mem_filter, Finset.mem_range] at hx; omega
      rw [hEmp]; simp
  | succ t ih =>
    cases c with
    | zero =>
      rw [binomTail_zero_right]
      have hFilter : (Finset.range (t + 1 + 1)).filter (0 ≤ ·) = Finset.range (t + 1 + 1) := by
        ext x; simp
      have hSum : (∑ j ∈ Finset.range (t + 1 + 1), ((t + 1).choose j : ℝ)) =
          (2 : ℝ) ^ (t + 1) := by exact_mod_cast Nat.sum_range_choose (t + 1)
      rw [hFilter, hSum, div_self (by positivity)]
    | succ c =>
      simp only [binomTail, ih c, ih (c + 1)]
      rw [show (2 : ℝ) ^ (t + 1) = (2 : ℝ) ^ t * 2 by ring, ← add_div, div_div]; congr 1
      have hSum1 : ∑ j ∈ (Finset.range (t + 1)).filter (c ≤ ·), (t.choose j : ℝ) =
          ∑ j ∈ (Finset.range (t + 1 + 1)).filter (c + 1 ≤ ·), (t.choose (j - 1) : ℝ) :=
        Finset.sum_bij (fun j _ ↦ j + 1)
          (fun j hj ↦ by simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢; omega)
          (fun _ _ _ _ h ↦ by omega)
          (fun j hj ↦ by
            simp only [Finset.mem_filter, Finset.mem_range] at hj
            exact ⟨j - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩,
              by omega⟩)
          (fun _ _ ↦ by simp)
      have hSum2 : ∑ j ∈ (Finset.range (t + 1)).filter (c + 1 ≤ ·), (t.choose j : ℝ) =
          ∑ j ∈ (Finset.range (t + 1 + 1)).filter (c + 1 ≤ ·), (t.choose j : ℝ) := by
        refine Finset.sum_subset (Finset.filter_subset_filter _ (Finset.range_mono (by omega))) ?_
        intro j hj hjNot; rw [Finset.mem_filter, Finset.mem_range] at hj hjNot
        have : j = t + 1 := by omega
        subst this; exact_mod_cast Nat.choose_eq_zero_of_lt (Nat.lt_succ_self t)
      rw [hSum1, hSum2, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      rcases j with _ | j <;> [exact absurd (Finset.mem_filter.mp hj).2 (by omega);
        simp only [Nat.add_sub_cancel, ← Nat.cast_add, Nat.choose_succ_succ]]

/-- The winning probability $p_{s, i} := \mathbb{P}(\frac{k - i}{2} + X_i \ge s)$ from Theorem
2, where $X_i \sim \mathcal{B}(i, 1/2)$. -/
noncomputable def pairingWinProb (k s i : ℕ) : ℝ := binomTail i (s - (k - i) / 2)

/-- Feasibility predicate for the linear program (\ref{eq:LP}) in Theorem 2: variables $m_i \ge
0$ for
$i \in \{k - 2\lfloor k/2 \rfloor, \dots, k - 2, k\}$ satisfying $\sum_i m_i = 1$ and
$\sum_i i \cdot m_i \ge \frac{k(\ell - q)}{\ell}$. -/
def IsPairingLPFeasible (k ℓ q : ℕ) (m : ℕ → ℝ) : Prop :=
  (∀ r ≤ k / 2, 0 ≤ m (k - 2 * r)) ∧
  (∑ r ∈ Finset.range (k / 2 + 1), m (k - 2 * r) = 1) ∧
  (((k * (ℓ - q) : ℕ) : ℝ) / (ℓ : ℝ) ≤
    ∑ r ∈ Finset.range (k / 2 + 1), ((k - 2 * r : ℕ) : ℝ) * m (k - 2 * r))

/-- Objective function $\sum_i p_{s, i} \cdot m_i$ of the linear program (\ref{eq:LP}) in
Theorem 2. -/
noncomputable def pairingLPObjective (k s : ℕ) (m : ℕ → ℝ) : ℝ :=
  ∑ r ∈ Finset.range (k / 2 + 1), pairingWinProb k s (k - 2 * r) * m (k - 2 * r)

variable {V : Type*} [DecidableEq V]

namespace PositionalGame

/-- The number of pairs of a family `F` that are completely contained in a winning set `e`. -/
def numInternalPairs (F : Finset (Finset V)) (e : Finset V) : ℕ := (F.filter (· ⊆ e)).card

/-- The number of pairs of a family `F` that intersect a winning set `e` in exactly $1$ vertex. -/
def numCrossingPairs (F : Finset (Finset V)) (e : Finset V) : ℕ :=
  (F.filter (fun p ↦ (p ∩ e).card = 1)).card

/-- In a $k$-uniform game, for any pairwise-disjoint family `F` of $2$-element sets and any
winning set $e \in \mathcal{F}$, twice the number of internal pairs plus the number of crossing
pairs is at most $k$. -/
lemma two_mul_numInternalPairs_add_numCrossingPairs_le {G : PositionalGame V} {k : ℕ}
    (hUnif : G.IsUniform k) {F : Finset (Finset V)} (hCard2 : ∀ p ∈ F, p.card = 2)
    (hDisj : (F : Set (Finset V)).PairwiseDisjoint id) {e : Finset V} (he : e ∈ G.winningSets) :
    2 * numInternalPairs F e + numCrossingPairs F e ≤ k := by
  have hSub : F.biUnion (fun p ↦ p ∩ e) ⊆ e := fun _ hx ↦ by
    obtain ⟨p, _, hxp⟩ := Finset.mem_biUnion.mp hx; exact (Finset.mem_inter.mp hxp).2
  have hDisjInter : (F : Set (Finset V)).PairwiseDisjoint (fun p ↦ p ∩ e) :=
    fun p hp q hq hpq ↦ (hDisj hp hq hpq).mono Finset.inter_subset_left Finset.inter_subset_left
  have hSumLe : ∑ p ∈ F, (p ∩ e).card ≤ k := by
    rw [← Finset.card_biUnion hDisjInter, ← hUnif e he]; exact Finset.card_le_card hSub
  refine le_trans ?_ hSumLe; unfold numInternalPairs numCrossingPairs
  have hInt : 2 * (F.filter (· ⊆ e)).card = ∑ p ∈ F.filter (· ⊆ e), (p ∩ e).card := by
    have hEq2 : ∀ p ∈ F.filter (· ⊆ e), (p ∩ e).card = 2 := fun p hp ↦ by
      obtain ⟨hpF, hpSub⟩ := Finset.mem_filter.mp hp
      rw [Finset.inter_eq_left.mpr hpSub, hCard2 p hpF]
    rw [Finset.sum_congr rfl hEq2, Finset.sum_const, smul_eq_mul, mul_comm]
  have hCross : (F.filter (fun p ↦ (p ∩ e).card = 1)).card =
      ∑ p ∈ F.filter (fun p ↦ (p ∩ e).card = 1), (p ∩ e).card := by
    rw [Finset.sum_congr rfl fun p hp ↦ (Finset.mem_filter.mp hp).2, Finset.sum_const,
      smul_eq_mul, mul_one]
  have hDisjFilt : Disjoint (F.filter (· ⊆ e)) (F.filter (fun p ↦ (p ∩ e).card = 1)) :=
    Finset.disjoint_filter.mpr fun p hp hSubP hCard1 ↦ by
      rw [Finset.inter_eq_left.mpr hSubP, hCard2 p hp] at hCard1; omega
  rw [hInt, hCross, ← Finset.sum_union hDisjFilt]
  exact Finset.sum_le_sum_of_subset
    (Finset.union_subset (Finset.filter_subset _ F) (Finset.filter_subset _ F))

/-- Fair-coin expectation inductive lemma for Theorem 2: for any subfamily
$F \subseteq P.\mathrm{pairs}$ and any base set $M_0$ disjoint from $\bigcup F$ that already hits
every pair in $P.\mathrm{pairs} \setminus F$, the guaranteed score of $P$ is at most the expected
number of good winning sets when one vertex is chosen uniformly and independently from each pair
in $F$. -/
private lemma pairingGuaranteedScore_le_sum_binomTail_aux (G : PositionalGame V) (s : ℕ)
    (P : Pairing G.board) :
    ∀ (F : Finset (Finset V)) (M₀ : Finset V),
      F ⊆ P.pairs → Disjoint M₀ (F.biUnion id) →
      (∀ p ∈ P.pairs, p ∉ F → (p ∩ M₀).Nonempty) →
      (G.pairingGuaranteedScore s P : ℝ) ≤
        ∑ e ∈ G.winningSets,
          binomTail (numCrossingPairs F e) (s - ((e ∩ M₀).card + numInternalPairs F e)) := by
  intro F; induction F using Finset.induction_on with
  | empty =>
    intro M₀ _ _ hHit
    refine (Nat.cast_le.mpr (G.pairingGuaranteedScore_le_terminalScore s P fun p hp ↦
      hHit p hp (Finset.notMem_empty p))).trans ?_
    rw [terminalScore_def, goodWinningSets_def, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    simp only [numCrossingPairs, numInternalPairs, Finset.filter_empty, Finset.card_empty,
      add_zero, binomTail_zero_left]
    split_ifs <;> first | omega | norm_num
  | @insert p F hpNotF ih =>
    intro M₀ hSubP hDisjM₀ hHit
    have hpP : p ∈ P.pairs := hSubP (Finset.mem_insert_self p F)
    have hSubF : F ⊆ P.pairs := (Finset.subset_insert p F).trans hSubP
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp (P.card_eq_two p hpP)
    have hpDisjF : Disjoint ({u, v} : Finset V) (F.biUnion id) := by
      rw [Finset.disjoint_biUnion_right]
      exact fun q hqF ↦ P.pairwiseDisjoint hpP (hSubF hqF) fun hEq ↦ hpNotF (hEq ▸ hqF)
    have hSubBi : F.biUnion id ⊆ (insert ({u, v} : Finset V) F).biUnion id :=
      Finset.biUnion_subset_biUnion_of_subset_left id (Finset.subset_insert _ F)
    have hNotM₀ : ∀ w ∈ ({u, v} : Finset V), w ∉ M₀ := fun w hw hwM ↦
      Finset.disjoint_left.mp hDisjM₀ hwM
        (Finset.mem_biUnion.mpr ⟨{u, v}, Finset.mem_insert_self _ F, hw⟩)
    have hDisjW : ∀ w ∈ ({u, v} : Finset V), Disjoint (insert w M₀) (F.biUnion id) := fun w hw ↦
      Finset.disjoint_insert_left.mpr
        ⟨Finset.disjoint_left.mp hpDisjF hw, hDisjM₀.mono_right hSubBi⟩
    have hHitW : ∀ w ∈ ({u, v} : Finset V), ∀ q ∈ P.pairs, q ∉ F →
        (q ∩ insert w M₀).Nonempty := fun w hw q hqP hqNotF ↦ by
      by_cases hqp : q = {u, v}
      · subst hqp; exact ⟨w, Finset.mem_inter.mpr ⟨hw, Finset.mem_insert_self w M₀⟩⟩
      · exact (hHit q hqP fun h ↦ (Finset.mem_insert.mp h).elim hqp hqNotF).mono
          (Finset.inter_subset_inter_left (Finset.subset_insert w M₀))
    have huMem : u ∈ ({u, v} : Finset V) := Finset.mem_insert_self u {v}
    have hvMem : v ∈ ({u, v} : Finset V) := Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
    have hAvg : (G.pairingGuaranteedScore s P : ℝ) ≤
        ∑ e ∈ G.winningSets,
          (binomTail (numCrossingPairs F e)
              (s - ((e ∩ insert u M₀).card + numInternalPairs F e)) +
            binomTail (numCrossingPairs F e)
              (s - ((e ∩ insert v M₀).card + numInternalPairs F e))) / 2 := by
      have hAdd := add_le_add (ih (insert u M₀) hSubF (hDisjW u huMem) (hHitW u huMem))
        (ih (insert v M₀) hSubF (hDisjW v hvMem) (hHitW v hvMem))
      rw [← Finset.sum_add_distrib] at hAdd
      simp only [div_eq_mul_inv, ← Finset.sum_mul]; linarith
    refine hAvg.trans (Finset.sum_le_sum fun e _ ↦ ?_)
    have hCardIns : ∀ w : V, w ∉ M₀ →
        (e ∩ insert w M₀).card = (e ∩ M₀).card + (if w ∈ e then 1 else 0) := fun w hwNotM ↦ by
      rw [Finset.inter_comm, Finset.inter_comm e M₀]
      by_cases hwe : w ∈ e
      · rw [inter_insert_of_mem hwe,
          Finset.card_insert_of_notMem fun h ↦ hwNotM (Finset.mem_inter.mp h).1, ite_pos hwe]
      · rw [inter_insert_of_notMem hwe, ite_neg hwe, add_zero]
    have hCrossOne : ∀ a b : V, ({u, v} : Finset V) = {a, b} → a ∈ e → b ∉ e →
        (binomTail (numCrossingPairs F e) (s - ((e ∩ M₀).card + 1 + numInternalPairs F e)) +
         binomTail (numCrossingPairs F e) (s - ((e ∩ M₀).card + 0 + numInternalPairs F e))) / 2 ≤
        binomTail (numCrossingPairs (insert {u, v} F) e)
          (s - ((e ∩ M₀).card + numInternalPairs (insert {u, v} F) e)) := by
      intro a b hPair ha hb
      have hNotSub : ¬ (({u, v} : Finset V) ⊆ e) :=
        fun h ↦ hb (h (hPair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)))
      have hCross1 : ({u, v} ∩ e).card = 1 := by
        have hEq : ({a, b} ∩ e : Finset V) = {a} := by
          ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun ⟨h1, h2⟩ ↦ h1.resolve_right fun hEq ↦ hb (hEq ▸ h2),
            fun h ↦ ⟨Or.inl h, h ▸ ha⟩⟩
        rw [hPair, hEq, Finset.card_singleton]
      have hInt : numInternalPairs (insert {u, v} F) e = numInternalPairs F e := by
        simp only [numInternalPairs, Finset.filter_insert, ite_neg hNotSub]
      have hCross : numCrossingPairs (insert {u, v} F) e = numCrossingPairs F e + 1 := by
        simp only [numCrossingPairs, Finset.filter_insert, ite_pos hCross1]
        exact Finset.card_insert_of_notMem fun h ↦ hpNotF (Finset.mem_filter.mp h).1
      rw [hInt, hCross, binomTail_succ, add_zero,
        show s - ((e ∩ M₀).card + 1 + numInternalPairs F e) =
          s - ((e ∩ M₀).card + numInternalPairs F e) - 1 by omega]
    rw [hCardIns u (hNotM₀ u huMem), hCardIns v (hNotM₀ v hvMem)]
    by_cases hue : u ∈ e <;> by_cases hve : v ∈ e
    · have hSubE : ({u, v} : Finset V) ⊆ e :=
        Finset.insert_subset hue (Finset.singleton_subset_iff.mpr hve)
      have hNotCross : ¬ (({u, v} ∩ e).card = 1) := by
        rw [Finset.inter_eq_left.mpr hSubE, Finset.card_pair huv]; omega
      have hIntIns : numInternalPairs (insert {u, v} F) e = numInternalPairs F e + 1 := by
        simp only [numInternalPairs, Finset.filter_insert, ite_pos hSubE]
        exact Finset.card_insert_of_notMem fun h ↦ hpNotF (Finset.mem_filter.mp h).1
      have hCrossIns : numCrossingPairs (insert {u, v} F) e = numCrossingPairs F e := by
        simp only [numCrossingPairs, Finset.filter_insert, ite_neg hNotCross]
      rw [ite_pos hue, ite_pos hve, hIntIns, hCrossIns,
        show (e ∩ M₀).card + 1 + numInternalPairs F e =
          (e ∩ M₀).card + (numInternalPairs F e + 1) by omega]; linarith
    · rw [ite_pos hue, ite_neg hve]; exact hCrossOne u v rfl hue hve
    · rw [ite_neg hue, ite_pos hve, add_comm (binomTail _ _)]
      exact hCrossOne v u (Finset.pair_comm u v) hve hue
    · have hNotSubE : ¬ (({u, v} : Finset V) ⊆ e) :=
        fun h ↦ hue (h (Finset.mem_insert_self u {v}))
      have hNotCross : ¬ (({u, v} ∩ e).card = 1) := by
        rw [Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_left.mpr fun x hx hxe ↦ by
          rcases Finset.mem_insert.mp hx with rfl | hx <;>
            [exact hue hxe; exact hve ((Finset.mem_singleton.mp hx) ▸ hxe)]), Finset.card_empty]
        omega
      simp only [numInternalPairs, numCrossingPairs, Finset.filter_insert,
        ite_neg hNotSubE, ite_neg hNotCross, ite_neg hue, ite_neg hve, add_zero]; linarith

/-- For any pairing `P : Pairing G.board` on a $k$-uniform game `G`, Maker's guaranteed score under
`P` is at most $\sum_{e \in \mathcal{F}} p_{s, k - 2 r(e)}$, where $r(e)$ is the number of pairs of
`P` contained in $e$. -/
lemma pairingGuaranteedScore_le_sum_pairingWinProb {G : PositionalGame V} {k : ℕ}
    (hUnif : G.IsUniform k) (s : ℕ) (P : Pairing G.board) :
    (G.pairingGuaranteedScore s P : ℝ) ≤
      ∑ e ∈ G.winningSets, pairingWinProb k s (k - 2 * numInternalPairs P.pairs e) := by
  have hAux := G.pairingGuaranteedScore_le_sum_binomTail_aux s P P.pairs ∅
    (Finset.Subset.refl _) (Finset.disjoint_empty_left _) (fun _ hp hpNot ↦ absurd hp hpNot)
  refine hAux.trans (Finset.sum_le_sum fun e he ↦ ?_)
  simp only [Finset.inter_empty, Finset.card_empty, zero_add, pairingWinProb]
  have hLe := G.two_mul_numInternalPairs_add_numCrossingPairs_le hUnif
    P.card_eq_two P.pairwiseDisjoint he
  rw [show (k - (k - 2 * numInternalPairs P.pairs e)) / 2 = numInternalPairs P.pairs e by omega]
  exact binomTail_mono (by omega) (s - numInternalPairs P.pairs e)

/-- Double-counting upper bound on the total number of internal pairs across all winning sets:
if `G` has maximum codegree at most `q`, then for any pairing `P : Pairing G.board`,
$2 \cdot \sum_{e \in \mathcal{F}} \mathrm{numInternalPairs}(P, e) \le q \cdot |G.\mathrm{board}|$.
-/
lemma two_mul_sum_numInternalPairs_le {G : PositionalGame V} {q : ℕ}
    (hCodeg : G.HasMaxCodegree q) (P : Pairing G.board) :
    2 * (∑ e ∈ G.winningSets, numInternalPairs P.pairs e) ≤ q * G.board.card := by
  have hSwap : ∑ e ∈ G.winningSets, numInternalPairs P.pairs e =
      ∑ p ∈ P.pairs, (G.winningSets.filter (p ⊆ ·)).card := by
    simp only [numInternalPairs, Finset.card_eq_sum_ones, Finset.sum_filter]
    exact Finset.sum_comm
  have hEachPair : ∀ p ∈ P.pairs, (G.winningSets.filter (p ⊆ ·)).card ≤ q := fun p hp ↦ by
    have hSubB := P.subset_board p hp
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp (P.card_eq_two p hp)
    have hEq : G.winningSets.filter ({u, v} ⊆ ·) = G.pairWinningSets u v := by
      ext e; simp only [Finset.mem_filter, mem_pairWinningSets, Finset.insert_subset_iff,
        Finset.singleton_subset_iff]
    rw [hEq, ← codegree_def]
    exact hCodeg u (hSubB (Finset.mem_insert_self u {v}))
      v (hSubB (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))) huv
  have hSumLe : ∑ e ∈ G.winningSets, numInternalPairs P.pairs e ≤ q * P.pairs.card := by
    rw [hSwap]; refine (Finset.sum_le_sum hEachPair).trans ?_; simp [mul_comm]
  have hTwoPairs : 2 * P.pairs.card ≤ G.board.card := by
    have hSub : P.pairs.biUnion id ⊆ G.board := fun _ hx ↦ by
      obtain ⟨p, hp, hxp⟩ := Finset.mem_biUnion.mp hx; exact P.subset_board p hp hxp
    have hCardBi : (P.pairs.biUnion id).card = 2 * P.pairs.card := by
      rw [Finset.card_biUnion P.pairwiseDisjoint,
        Finset.sum_congr rfl fun p hp ↦ show (id p).card = 2 from P.card_eq_two p hp,
        Finset.sum_const, smul_eq_mul, mul_comm]
    rw [← hCardBi]; exact Finset.card_le_card hSub
  nlinarith

/-- The empirical distribution $m_i = |M_i| / |\mathcal{F}|$ of winning sets with $i = k - 2 r$
vertices not paired within the winning set under a pairing `P`. -/
noncomputable def empiricalPairingDist (G : PositionalGame V) (k : ℕ) (P : Pairing G.board)
    (i : ℕ) : ℝ :=
  if k - 2 * ((k - i) / 2) = i ∧ (k - i) / 2 ≤ k / 2 then
    ((G.winningSets.filter (fun e ↦ numInternalPairs P.pairs e = (k - i) / 2)).card : ℝ) /
      (G.numWinningSets : ℝ)
  else 0

lemma empiricalPairingDist_of_le {G : PositionalGame V} {k r : ℕ} (P : Pairing G.board)
    (hr : r ≤ k / 2) :
    G.empiricalPairingDist k P (k - 2 * r) =
      ((G.winningSets.filter (fun e ↦ numInternalPairs P.pairs e = r)).card : ℝ) /
        (G.numWinningSets : ℝ) := by
  unfold empiricalPairingDist; rw [show (k - (k - 2 * r)) / 2 = r by omega, ite_pos ⟨rfl, hr⟩]

/-- Partition identity: every winning set $e \in \mathcal{F}$ of a $k$-uniform game has
$r(e) = \mathrm{numInternalPairs}(P, e) \le k / 2$. -/
lemma numInternalPairs_le_half {G : PositionalGame V} {k : ℕ} (hUnif : G.IsUniform k)
    (P : Pairing G.board) {e : Finset V} (he : e ∈ G.winningSets) :
    numInternalPairs P.pairs e ≤ k / 2 := by
  have := G.two_mul_numInternalPairs_add_numCrossingPairs_le hUnif
    P.card_eq_two P.pairwiseDisjoint he; omega

/-- Fiberwise sum over `r ∈ Finset.range (k / 2 + 1)` of any function
`f (numInternalPairs P.pairs e)` on `G.winningSets`. -/
lemma sum_winningSets_by_numInternalPairs {G : PositionalGame V} {k : ℕ} (hUnif : G.IsUniform k)
    (P : Pairing G.board) (f : ℕ → ℝ) :
    ∑ e ∈ G.winningSets, f (numInternalPairs P.pairs e) =
      ∑ r ∈ Finset.range (k / 2 + 1),
        f r * ((G.winningSets.filter (fun e ↦ numInternalPairs P.pairs e = r)).card : ℝ) := by
  have hMaps : ∀ e ∈ G.winningSets, numInternalPairs P.pairs e ∈ Finset.range (k / 2 + 1) :=
    fun e he ↦ Finset.mem_range.mpr (by have := G.numInternalPairs_le_half hUnif P he; omega)
  rw [← Finset.sum_fiberwise_of_maps_to hMaps]; refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_congr rfl fun e he ↦ congrArg f (Finset.mem_filter.mp he).2,
    Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- For any $k$-uniform, $\ell$-regular positional game `G` with $\ell > 0$, $|\mathcal{F}| > 0$,
and maximum codegree at most `q`, and any pairing `P : Pairing G.board`, the empirical
distribution `G.empiricalPairingDist k P` is feasible for the linear program (\ref{eq:LP}) of
Theorem 2. -/
lemma empiricalPairingDist_isPairingLPFeasible {G : PositionalGame V} {k ℓ q : ℕ}
    (hUnif : G.IsUniform k) (hReg : G.IsRegular ℓ) (hCodeg : G.HasMaxCodegree q)
    (hℓ : 0 < ℓ) (hn : 0 < G.numWinningSets) (P : Pairing G.board) :
    IsPairingLPFeasible k ℓ q (G.empiricalPairingDist k P) := by
  have hnPos : (0 : ℝ) < (G.numWinningSets : ℝ) := Nat.cast_pos.mpr hn
  have hℓPos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
  have hFiber : ∀ f : ℕ → ℝ, ∑ r ∈ Finset.range (k / 2 + 1),
      f r * G.empiricalPairingDist k P (k - 2 * r) =
      (∑ e ∈ G.winningSets, f (numInternalPairs P.pairs e)) / (G.numWinningSets : ℝ) := fun f ↦ by
    rw [G.sum_winningSets_by_numInternalPairs hUnif P f, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [G.empiricalPairingDist_of_le P (by rw [Finset.mem_range] at hr; omega), div_eq_mul_inv,
      mul_assoc]
  refine ⟨fun r hr ↦ by rw [G.empiricalPairingDist_of_le P hr]; positivity, ?_, ?_⟩
  · have hOne := hFiber (fun _ ↦ 1)
    simp only [one_mul, Finset.sum_const, nsmul_eq_mul, mul_one, ← numWinningSets_def] at hOne
    exact hOne.trans (div_self hnPos.ne')
  · rw [hFiber (fun r ↦ ((k - 2 * r : ℕ) : ℝ))]
    have hSumSub : (∑ e ∈ G.winningSets, (k - 2 * numInternalPairs P.pairs e)) +
        2 * (∑ e ∈ G.winningSets, numInternalPairs P.pairs e) = k * G.numWinningSets := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      have hAdd : ∀ e ∈ G.winningSets,
          k - 2 * numInternalPairs P.pairs e + 2 * numInternalPairs P.pairs e = k := fun e he ↦ by
        have := G.numInternalPairs_le_half hUnif P he; omega
      rw [Finset.sum_congr rfl hAdd, Finset.sum_const, smul_eq_mul, mul_comm, numWinningSets_def]
    have hMulTwoInt : ℓ * (2 * ∑ e ∈ G.winningSets, numInternalPairs P.pairs e) ≤
        q * (k * G.numWinningSets) :=
      (Nat.mul_le_mul_left ℓ (G.two_mul_sum_numInternalPairs_le hCodeg P)).trans_eq
        (by rw [← G.mul_card_board_eq_mul_numWinningSets hUnif hReg]; ring)
    have hNatSum : k * (ℓ - q) * G.numWinningSets ≤
        ℓ * (∑ e ∈ G.winningSets, (k - 2 * numInternalPairs P.pairs e)) := by
      have hSubMul : k * (ℓ - q) * G.numWinningSets =
          ℓ * (k * G.numWinningSets) - q * (k * G.numWinningSets) := by
        rw [Nat.mul_right_comm, Nat.mul_sub, Nat.mul_comm _ ℓ, Nat.mul_comm _ q]
      have hId : ℓ * (∑ e ∈ G.winningSets, (k - 2 * numInternalPairs P.pairs e)) +
          ℓ * (2 * ∑ e ∈ G.winningSets, numInternalPairs P.pairs e) =
          ℓ * (k * G.numWinningSets) := by rw [← Nat.mul_add, hSumSub]
      omega
    have hRealSum : (((k * (ℓ - q) : ℕ) : ℝ) * (G.numWinningSets : ℝ)) ≤
        (ℓ : ℝ) * (∑ e ∈ G.winningSets, ((k - 2 * numInternalPairs P.pairs e : ℕ) : ℝ)) := by
      exact_mod_cast hNatSum
    rw [div_le_div_iff₀ hℓPos hnPos]; linarith

/-- **Theorem 2**: let $G$ be a $k$-uniform, $\ell$-regular
positional game with $n = |\mathcal{F}|$ winning sets and maximum codegree at most $q$ (each pair
of distinct vertices belongs to at most $q$ winning sets). If $z \in \mathbb{R}$ is an upper bound
on the linear program (\ref{eq:LP}), then $\mathrm{SC}_2(G, s) \le z \cdot n$. -/
theorem thm_upper_pairing {G : PositionalGame V} {k ℓ q : ℕ}
    (hUnif : G.IsUniform k) (hReg : G.IsRegular ℓ) (hCodeg : G.HasMaxCodegree q)
    (hℓ : 0 < ℓ) (s : ℕ) {z : ℝ}
    (hLP : ∀ m : ℕ → ℝ, IsPairingLPFeasible k ℓ q m → pairingLPObjective k s m ≤ z) :
    (G.pairingScore s : ℝ) ≤ z * (G.numWinningSets : ℝ) := by
  by_cases hn : 0 < G.numWinningSets
  · obtain ⟨P, hP⟩ := G.exists_pairing_eq_pairingScore s; rw [← hP]
    have hObjLe := hLP _ (G.empiricalPairingDist_isPairingLPFeasible hUnif hReg hCodeg hℓ hn P)
    have hScoreLe := G.pairingGuaranteedScore_le_sum_pairingWinProb hUnif s P
    have hSumEq : ∑ e ∈ G.winningSets, pairingWinProb k s (k - 2 * numInternalPairs P.pairs e) =
        pairingLPObjective k s (G.empiricalPairingDist k P) * (G.numWinningSets : ℝ) := by
      rw [G.sum_winningSets_by_numInternalPairs hUnif P (fun r ↦ pairingWinProb k s (k - 2 * r)),
        pairingLPObjective, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [G.empiricalPairingDist_of_le P (by rw [Finset.mem_range] at hr; omega), mul_assoc,
        div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')]
    rw [hSumEq] at hScoreLe
    exact hScoreLe.trans (mul_le_mul_of_nonneg_right hObjLe (Nat.cast_nonneg _))
  · have hn0 : G.numWinningSets = 0 := by omega
    have hPS0 : G.pairingScore s = 0 := by
      have := G.obs_two_pairingScore_le s; have := G.score_le_numWinningSets s; omega
    simp [hn0, hPS0]

/-! ### Table 2: LP Evaluations for the Four Grid Families -/

private lemma table2_k3_bound {G : PositionalGame V} (s : ℕ) (p3 p1 z : ℝ)
    (hUnif : G.IsUniform 3) (hReg : G.IsRegular 6) (hCodeg : G.HasMaxCodegree 2)
    (hp3 : pairingWinProb 3 s 3 = p3 := by norm_num [pairingWinProb, binomTail])
    (hp1 : pairingWinProb 3 s 1 = p1 := by norm_num [pairingWinProb, binomTail])
    (h : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 → 2 ≤ 3 * a + b → p3 * a + p1 * b ≤ z) :
    (G.pairingScore s : ℝ) ≤ z * (G.numWinningSets : ℝ) :=
  G.thm_upper_pairing hUnif hReg hCodeg (by omega) s fun m ⟨hN, hS, hD⟩ ↦ by
    have hm0 := hN 0 (by omega); have hm1 := hN 1 (by omega); unfold pairingLPObjective
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hS hD ⊢
    norm_num [hp3, hp1] at hm0 hm1 hS hD ⊢; exact h _ _ hm0 hm1 hS hD

private lemma table2_k4_bound {G : PositionalGame V} (ℓ q s : ℕ) (p4 p2 p0 z : ℝ)
    (hUnif : G.IsUniform 4) (hReg : G.IsRegular ℓ) (hCodeg : G.HasMaxCodegree q) (hℓ : 0 < ℓ)
    (hp4 : pairingWinProb 4 s 4 = p4 := by norm_num [pairingWinProb, binomTail])
    (hp2 : pairingWinProb 4 s 2 = p2 := by norm_num [pairingWinProb, binomTail])
    (hp0 : pairingWinProb 4 s 0 = p0 := by norm_num [pairingWinProb, binomTail])
    (h : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → a + b + c = 1 →
      4 * ((ℓ - q : ℕ) : ℝ) / (ℓ : ℝ) ≤ 4 * a + 2 * b → p4 * a + p2 * b + p0 * c ≤ z) :
    (G.pairingScore s : ℝ) ≤ z * (G.numWinningSets : ℝ) :=
  G.thm_upper_pairing hUnif hReg hCodeg hℓ s fun m ⟨hN, hS, hD⟩ ↦ by
    have hm0 := hN 0 (by omega); have hm1 := hN 1 (by omega); have hm2 := hN 2 (by omega)
    unfold pairingLPObjective
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hS hD ⊢
    norm_num [hp4, hp2, hp0] at hm0 hm1 hm2 hS hD ⊢; exact h _ _ _ hm0 hm1 hm2 hS hD

private lemma table2_k6_bound {G : PositionalGame V} (s : ℕ) (p6 p4 p2 p0 z : ℝ)
    (hUnif : G.IsUniform 6) (hReg : G.IsRegular 3) (hCodeg : G.HasMaxCodegree 2)
    (hp6 : pairingWinProb 6 s 6 = p6 := by norm_num [pairingWinProb, binomTail])
    (hp4 : pairingWinProb 6 s 4 = p4 := by norm_num [pairingWinProb, binomTail])
    (hp2 : pairingWinProb 6 s 2 = p2 := by norm_num [pairingWinProb, binomTail])
    (hp0 : pairingWinProb 6 s 0 = p0 := by norm_num [pairingWinProb, binomTail])
    (h : ∀ a b c d : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d → a + b + c + d = 1 →
      2 ≤ 6 * a + 4 * b + 2 * c → p6 * a + p4 * b + p2 * c + p0 * d ≤ z) :
    (G.pairingScore s : ℝ) ≤ z * (G.numWinningSets : ℝ) :=
  G.thm_upper_pairing hUnif hReg hCodeg (by omega) s fun m ⟨hN, hS, hD⟩ ↦ by
    have hm0 := hN 0 (by omega); have hm1 := hN 1 (by omega)
    have hm2 := hN 2 (by omega); have hm3 := hN 3 (by omega); unfold pairingLPObjective
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hS hD ⊢
    norm_num [hp6, hp4, hp2, hp0] at hm0 hm1 hm2 hm3 hS hD ⊢; exact h _ _ _ _ hm0 hm1 hm2 hm3 hS hD

theorem table2_triangular_s1 {G : PositionalGame V} (hUnif : G.IsUniform 3)
    (hReg : G.IsRegular 6) (hCodeg : G.HasMaxCodegree 2) :
    (G.pairingScore 1 : ℝ) ≤ (15 / 16 : ℝ) * (G.numWinningSets : ℝ) :=
  table2_k3_bound 1 (7 / 8) 1 _ hUnif hReg hCodeg (h := fun _ _ _ _ _ _ ↦ by linarith)

/-- Triangular-grid LP upper bound ($k = 3, \ell = 6, q = 2$, $s = 2$):
$\mathrm{SC}_2(\mathcal{G}, 2) \le \frac{1}{2} n$. -/
theorem table2_triangular_s2 {G : PositionalGame V} (hUnif : G.IsUniform 3)
    (hReg : G.IsRegular 6) (hCodeg : G.HasMaxCodegree 2) :
    (G.pairingScore 2 : ℝ) ≤ (1 / 2 : ℝ) * (G.numWinningSets : ℝ) :=
  table2_k3_bound 2 (1 / 2) (1 / 2) _ hUnif hReg hCodeg (h := fun _ _ _ _ _ _ ↦ by linarith)

/-- Triangular-grid LP upper bound ($k = 3, \ell = 6, q = 2$, $s = 3$):
$\mathrm{SC}_2(\mathcal{G}, 3) \le \frac{1}{8} n$. -/
theorem table2_triangular_s3 {G : PositionalGame V} (hUnif : G.IsUniform 3)
    (hReg : G.IsRegular 6) (hCodeg : G.HasMaxCodegree 2) :
    (G.pairingScore 3 : ℝ) ≤ (1 / 8 : ℝ) * (G.numWinningSets : ℝ) :=
  table2_k3_bound 3 (1 / 8) 0 _ hUnif hReg hCodeg (h := fun _ _ _ _ _ _ ↦ by linarith)

/-- Square-grid LP upper bound ($k = 4, \ell = 4, q = 2$, $s = 1$):
$\mathrm{SC}_2(\mathcal{G}, 1) \le n$. -/
theorem table2_square_s1 {G : PositionalGame V} (hUnif : G.IsUniform 4)
    (hReg : G.IsRegular 4) (hCodeg : G.HasMaxCodegree 2) :
    (G.pairingScore 1 : ℝ) ≤ 1 * (G.numWinningSets : ℝ) :=
  table2_k4_bound 4 2 1 (15 / 16) 1 1 _ hUnif hReg hCodeg (by omega)
    (h := fun _ _ _ _ _ _ _ _ ↦ by linarith)

/-- Square-grid LP upper bound ($k = 4, \ell = 4, q = 2$, $s = 2$) under the true binomial
probability $p_{2, 4} = \mathbb{P}(\mathcal{B}(4, 1/2) \ge 2) = 11/16$:
the LP maximum of $m_0 + \frac{3}{4} m_2 + \frac{11}{16} m_4$ subject to $m_0 + m_2 + m_4 = 1$ and
$2 m_2 + 4 m_4 \ge 2$ is $\frac{27}{32}$ (attained at $m_0 = 1/2, m_4 = 1/2$), giving
$\mathrm{SC}_2(\mathcal{G}, 2) \le \frac{27}{32} n$. -/
theorem table2_square_s2 {G : PositionalGame V} (hUnif : G.IsUniform 4)
    (hReg : G.IsRegular 4) (hCodeg : G.HasMaxCodegree 2) :
    (G.pairingScore 2 : ℝ) ≤ (27 / 32 : ℝ) * (G.numWinningSets : ℝ) :=
  table2_k4_bound 4 2 2 (11 / 16) (3 / 4) 1 _ hUnif hReg hCodeg (by omega)
    (h := fun _ _ _ _ _ _ _ _ ↦ by linarith)

/-- Witness that $p_{2, 4} = \mathbb{P}(\mathcal{B}(4, 1/2) \ge 2)$ equals $\frac{11}{16}$ (not
$\frac{1}{2}$), and that the feasible LP point $(m_0, m_2, m_4) = (1/2, 0, 1/2)$ for
$(k, \ell, q) = (4, 4, 2)$ achieves objective value $\frac{27}{32} > \frac{3}{4}$. -/
theorem table2_square_s2_errata_witness :
    pairingWinProb 4 2 4 = 11 / 16 ∧
      ∃ m : ℕ → ℝ, IsPairingLPFeasible 4 4 2 m ∧
        pairingLPObjective 4 2 m = 27 / 32 ∧ (3 / 4 : ℝ) < pairingLPObjective 4 2 m := by
  refine ⟨by norm_num [pairingWinProb, binomTail],
    fun i ↦ if i = 4 then 1 / 2 else if i = 0 then 1 / 2 else 0, ?_, ?_, ?_⟩
  · refine ⟨fun r hr ↦ by rcases r with _ | _ | _ | r <;> [norm_num; norm_num; norm_num; omega],
      ?_, ?_⟩ <;> (simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        zero_add]; norm_num)
  all_goals
    simp only [pairingLPObjective, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add]; norm_num [pairingWinProb, binomTail]

/-- Square-grid LP upper bound ($k = 4, \ell = 4, q = 2$, $s = 3$):
$\mathrm{SC}_2(\mathcal{G}, 3) \le \frac{5}{16} n$. -/
theorem table2_square_s3 {G : PositionalGame V} (hUnif : G.IsUniform 4)
    (hReg : G.IsRegular 4) (hCodeg : G.HasMaxCodegree 2) :
    (G.pairingScore 3 : ℝ) ≤ (5 / 16 : ℝ) * (G.numWinningSets : ℝ) :=
  table2_k4_bound 4 2 3 (5 / 16) (1 / 4) 0 _ hUnif hReg hCodeg (by omega)
    (h := fun _ _ _ _ _ _ _ _ ↦ by linarith)

/-- Square-grid LP upper bound ($k = 4, \ell = 4, q = 2$, $s = 4$):
$\mathrm{SC}_2(\mathcal{G}, 4) \le \frac{1}{16} n$. -/
theorem table2_square_s4 {G : PositionalGame V} (hUnif : G.IsUniform 4)
    (hReg : G.IsRegular 4) (hCodeg : G.HasMaxCodegree 2) :
    (G.pairingScore 4 : ℝ) ≤ (1 / 16 : ℝ) * (G.numWinningSets : ℝ) :=
  table2_k4_bound 4 2 4 (1 / 16) 0 0 _ hUnif hReg hCodeg (by omega)
    (h := fun _ _ _ _ _ _ _ _ ↦ by linarith)

/-- LP upper bound for $(k, \ell, q) = (4, 12, 2)$, $s = 1$:
$\mathrm{SC}_2(\mathcal{G}, 1) \le \frac{23}{24} n$. -/
theorem table2_rhombus_s1 {G : PositionalGame V} (hUnif : G.IsUniform 4)
    (hReg : G.IsRegular 12) (hCodeg : G.HasMaxCodegree 2) :
    (G.pairingScore 1 : ℝ) ≤ (23 / 24 : ℝ) * (G.numWinningSets : ℝ) :=
  table2_k4_bound 12 2 1 (15 / 16) 1 1 _ hUnif hReg hCodeg (by omega)
    (h := fun _ _ _ _ _ _ _ hd ↦ by norm_num at hd; linarith)

/-- LP upper bound for $(k, \ell, q) = (4, 12, 2)$, $s = 2$:
$\mathrm{SC}_2(\mathcal{G}, 2) \le \frac{71}{96} n$ (attained at $m_0 = 1/6, m_4 = 5/6$ with
$p_{2, 4} = 11/16$). -/
theorem table2_rhombus_s2 {G : PositionalGame V} (hUnif : G.IsUniform 4)
    (hReg : G.IsRegular 12) (hCodeg : G.HasMaxCodegree 2) :
    (G.pairingScore 2 : ℝ) ≤ (71 / 96 : ℝ) * (G.numWinningSets : ℝ) :=
  table2_k4_bound 12 2 2 (11 / 16) (3 / 4) 1 _ hUnif hReg hCodeg (by omega)
    (h := fun _ _ _ _ _ _ _ hd ↦ by norm_num at hd; linarith)

/-- Rhombus-grid LP upper bound under the geometric maximum codegree $q = 5$
($k = 4, \ell = 12, q = 5$, $s = 1$): $\mathrm{SC}_2(\mathcal{G}, 1) \le \frac{95}{96} n$
(attained at $m_0 = 0, m_2 = 5/6, m_4 = 1/6$). -/
theorem table2_rhombus_q5_s1 {G : PositionalGame V} (hUnif : G.IsUniform 4)
    (hReg : G.IsRegular 12) (hCodeg : G.HasMaxCodegree 5) :
    (G.pairingScore 1 : ℝ) ≤ (95 / 96 : ℝ) * (G.numWinningSets : ℝ) :=
  table2_k4_bound 12 5 1 (15 / 16) 1 1 _ hUnif hReg hCodeg (by omega)
    (h := fun _ _ _ _ _ _ _ hd ↦ by norm_num at hd; linarith)

/-- Rhombus-grid LP upper bound under the geometric maximum codegree $q = 5$
($k = 4, \ell = 12, q = 5$, $s = 2$): $\mathrm{SC}_2(\mathcal{G}, 2) \le \frac{157}{192} n$. -/
theorem table2_rhombus_q5_s2 {G : PositionalGame V} (hUnif : G.IsUniform 4)
    (hReg : G.IsRegular 12) (hCodeg : G.HasMaxCodegree 5) :
    (G.pairingScore 2 : ℝ) ≤ (157 / 192 : ℝ) * (G.numWinningSets : ℝ) :=
  table2_k4_bound 12 5 2 (11 / 16) (3 / 4) 1 _ hUnif hReg hCodeg (by omega)
    (h := fun _ _ _ _ _ _ _ hd ↦ by norm_num at hd; linarith)

/-- Rhombus-grid LP upper bound ($k = 4, \ell = 12$, any $q$), $s = 3$:
$\mathrm{SC}_2(\mathcal{G}, 3) \le \frac{5}{16} n$. -/
theorem table2_rhombus_s3 {G : PositionalGame V} {q : ℕ} (hUnif : G.IsUniform 4)
    (hReg : G.IsRegular 12) (hCodeg : G.HasMaxCodegree q) :
    (G.pairingScore 3 : ℝ) ≤ (5 / 16 : ℝ) * (G.numWinningSets : ℝ) :=
  table2_k4_bound 12 q 3 (5 / 16) (1 / 4) 0 _ hUnif hReg hCodeg (by omega)
    (h := fun _ _ _ _ _ _ _ _ ↦ by linarith)

/-- Rhombus-grid LP upper bound ($k = 4, \ell = 12$, any $q$), $s = 4$:
$\mathrm{SC}_2(\mathcal{G}, 4) \le \frac{1}{16} n$. -/
theorem table2_rhombus_s4 {G : PositionalGame V} {q : ℕ} (hUnif : G.IsUniform 4)
    (hReg : G.IsRegular 12) (hCodeg : G.HasMaxCodegree q) :
    (G.pairingScore 4 : ℝ) ≤ (1 / 16 : ℝ) * (G.numWinningSets : ℝ) :=
  table2_k4_bound 12 q 4 (1 / 16) 0 0 _ hUnif hReg hCodeg (by omega)
    (h := fun _ _ _ _ _ _ _ _ ↦ by linarith)

/-- Hexagonal-grid LP upper bound ($k = 6, \ell = 3, q = 2$, $s = 1$):
$\mathrm{SC}_2(\mathcal{G}, 1) \le n$. -/
theorem table2_hexagonal_s1 {G : PositionalGame V} (hUnif : G.IsUniform 6)
    (hReg : G.IsRegular 3) (hCodeg : G.HasMaxCodegree 2) :
    (G.pairingScore 1 : ℝ) ≤ 1 * (G.numWinningSets : ℝ) :=
  table2_k6_bound 1 (63 / 64) 1 1 1 _ hUnif hReg hCodeg (h := fun _ _ _ _ _ _ _ _ _ _ ↦ by linarith)

/-- Hexagonal-grid LP upper bound ($k = 6, \ell = 3, q = 2$, $s = 2$):
$\mathrm{SC}_2(\mathcal{G}, 2) \le n$. -/
theorem table2_hexagonal_s2 {G : PositionalGame V} (hUnif : G.IsUniform 6)
    (hReg : G.IsRegular 3) (hCodeg : G.HasMaxCodegree 2) :
    (G.pairingScore 2 : ℝ) ≤ 1 * (G.numWinningSets : ℝ) :=
  table2_k6_bound 2 (57 / 64) (15 / 16) 1 1 _ hUnif hReg hCodeg
    (h := fun _ _ _ _ _ _ _ _ _ _ ↦ by linarith)

/-- Hexagonal-grid LP upper bound ($k = 6, \ell = 3, q = 2$, $s = 3$):
$\mathrm{SC}_2(\mathcal{G}, 3) \le \frac{85}{96} n$. -/
theorem table2_hexagonal_s3 {G : PositionalGame V} (hUnif : G.IsUniform 6)
    (hReg : G.IsRegular 3) (hCodeg : G.HasMaxCodegree 2) :
    (G.pairingScore 3 : ℝ) ≤ (85 / 96 : ℝ) * (G.numWinningSets : ℝ) :=
  table2_k6_bound 3 (21 / 32) (11 / 16) (3 / 4) 1 _ hUnif hReg hCodeg
    (h := fun _ _ _ _ _ _ _ _ _ _ ↦ by linarith)

/-- Hexagonal-grid LP upper bound ($k = 6, \ell = 3, q = 2$, $s = 4$):
$\mathrm{SC}_2(\mathcal{G}, 4) \le \frac{11}{32} n$. -/
theorem table2_hexagonal_s4 {G : PositionalGame V} (hUnif : G.IsUniform 6)
    (hReg : G.IsRegular 3) (hCodeg : G.HasMaxCodegree 2) :
    (G.pairingScore 4 : ℝ) ≤ (11 / 32 : ℝ) * (G.numWinningSets : ℝ) :=
  table2_k6_bound 4 (11 / 32) (5 / 16) (1 / 4) 0 _ hUnif hReg hCodeg
    (h := fun _ _ _ _ _ _ _ _ _ _ ↦ by linarith)

/-- Hexagonal-grid LP upper bound ($k = 6, \ell = 3, q = 2$, $s = 5$):
$\mathrm{SC}_2(\mathcal{G}, 5) \le \frac{7}{64} n$. -/
theorem table2_hexagonal_s5 {G : PositionalGame V} (hUnif : G.IsUniform 6)
    (hReg : G.IsRegular 3) (hCodeg : G.HasMaxCodegree 2) :
    (G.pairingScore 5 : ℝ) ≤ (7 / 64 : ℝ) * (G.numWinningSets : ℝ) :=
  table2_k6_bound 5 (7 / 64) (1 / 16) 0 0 _ hUnif hReg hCodeg
    (h := fun _ _ _ _ _ _ _ _ _ _ ↦ by linarith)

/-- Hexagonal-grid LP upper bound ($k = 6, \ell = 3, q = 2$, $s = 6$):
$\mathrm{SC}_2(\mathcal{G}, 6) \le \frac{1}{64} n$. -/
theorem table2_hexagonal_s6 {G : PositionalGame V} (hUnif : G.IsUniform 6)
    (hReg : G.IsRegular 3) (hCodeg : G.HasMaxCodegree 2) :
    (G.pairingScore 6 : ℝ) ≤ (1 / 64 : ℝ) * (G.numWinningSets : ℝ) :=
  table2_k6_bound 6 (1 / 64) 0 0 0 _ hUnif hReg hCodeg
    (h := fun _ _ _ _ _ _ _ _ _ _ ↦ by linarith)

/-! ## Section 2.3: Lemma 5 (`\label{lem:kodd}`, Real-Valued Division Form) -/

/-- **Lemma 5 (`\label{lem:kodd}`, real division form)**: for any $k$-uniform positional game with
odd $k$ and $s = (k + 1) / 2$,
$\frac{n}{2} \le \mathrm{SC}(\mathcal{G}, s) \le \frac{n + \Delta(\mathcal{F})}{2}$. -/
theorem lem_kodd_real_bounds {G : PositionalGame V} {k : ℕ} (hUnif : G.IsUniform k)
    (hOdd : Odd k) :
    (G.numWinningSets : ℝ) / 2 ≤ (G.score ((k + 1) / 2) : ℝ) ∧
      (G.score ((k + 1) / 2) : ℝ) ≤ ((G.numWinningSets : ℝ) + (G.maxDegree : ℝ)) / 2 := by
  obtain ⟨hLow, hUp⟩ := G.lem_kodd_bounds hUnif hOdd
  have hLowR : (G.numWinningSets : ℝ) ≤ 2 * (G.score ((k + 1) / 2) : ℝ) := by exact_mod_cast hLow
  have hUpR : 2 * (G.score ((k + 1) / 2) : ℝ) ≤ (G.numWinningSets : ℝ) + (G.maxDegree : ℝ) := by
    exact_mod_cast hUp
  constructor <;> linarith

end PositionalGame

end ProbabilisticPairingBound

end Papers.arxiv_2603_05007
