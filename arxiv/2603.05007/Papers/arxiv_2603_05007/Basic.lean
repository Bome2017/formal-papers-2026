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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Pairwise
public import Mathlib.Data.Finset.Powerset

/-!
# Positional $s$-of-$k$ Games: Core Framework, Duality, Strategy Stealing, and Pairing Strategies

This module formalizes the foundational definitions and general structural theorems for positional
$s$-of-$k$ games from Sections 1 and 2 of Duchêne, Gledel, and Stojaković (`arXiv:2603.05007v1`):

- `Papers.arxiv_2603_05007.PositionalGame`: finite positional game hypergraph $(V, \mathcal{F})$
  with board `board : Finset V` and winning family `winningSets : Finset (Finset V)`.
- Hypergraph invariants: `numWinningSets` ($n = |\mathcal{F}|$), `IsUniform` ($k$-uniformity),
  `degree`, `maxDegree` ($\Delta(\mathcal{F})$), `IsRegular` ($\ell$-regularity), `codegree`, and
  `HasMaxCodegree`.
- Terminal and optimal game scores: `IsGoodSet`, `IsBadSet`, `terminalScore`, minimax recursive
  value functions `makerScoreFrom` and `breakerScoreFrom`, the Maker-first optimal score `score`
  ($\mathrm{SC}(\mathcal{G}, s)$), and the Breaker-first optimal score `scoreBreakerFirst`.
- Milnor universe non-zugzwang / strategy-stealing monotonicity:
  `breakerScoreFrom_le_makerScoreFrom` and `scoreBreakerFirst_le_score`.
- Maker–Breaker role duality (`obs_one_exact_duality`, `obs_one_lower_bound`,
  `obs_one_upper_bound`, `obs_one_bounds`) corresponding to Observation 1:
  $|\mathcal{F}| - \mathrm{SC}(\mathcal{G}, k - s + 1) \le \mathrm{SC}(\mathcal{G}, s) \le
  |\mathcal{F}| - \mathrm{SC}(\mathcal{G}, k - s + 1) + \Delta(\mathcal{F})$.
- Symmetric odd-$k$ strategy-stealing theorem (`lem_kodd_bounds`, `lem_kodd_abs_sub_le`)
  corresponding to Lemma 5: for odd $k$ and $s = (k + 1) / 2$,
  $|\mathcal{F}| / 2 \le \mathrm{SC}(\mathcal{G}, s) \le (|\mathcal{F}| + \Delta(\mathcal{F})) / 2$.
- Pairing strategies (`Pairing`, `pairingGuaranteedScore`, `pairingScore` for
  $\mathrm{SC}_2(\mathcal{G}, s)$) and Observation 2 (`\label{obs:2}`, `obs_two_pairingScore_le`):
  $\mathrm{SC}_2(\mathcal{G}, s) \le \mathrm{SC}(\mathcal{G}, s)$.
- Hales–Jewett $r$-pair coverage criteria (`pairingScore_eq_numWinningSets_of_pairs_subset`,
  `score_eq_zero_of_pairs_subset`) and vertex-disjoint subgame superadditivity.

## Main declarations

- `Papers.arxiv_2603_05007.PositionalGame`, `Papers.arxiv_2603_05007.PositionalGame.score`,
  `Papers.arxiv_2603_05007.PositionalGame.scoreBreakerFirst`
- `Papers.arxiv_2603_05007.PositionalGame.obs_one_exact_duality`,
  `Papers.arxiv_2603_05007.PositionalGame.obs_one_bounds`
- `Papers.arxiv_2603_05007.PositionalGame.lem_kodd_bounds`,
  `Papers.arxiv_2603_05007.PositionalGame.lem_kodd_abs_sub_le`
- `Papers.arxiv_2603_05007.Pairing`,
  `Papers.arxiv_2603_05007.PositionalGame.pairingGuaranteedScore`,
  `Papers.arxiv_2603_05007.PositionalGame.pairingScore`,
  `Papers.arxiv_2603_05007.PositionalGame.obs_two_pairingScore_le`

## Source correspondence

- `main_journal.tex`:
  - Section 1.2 (`$s$-of-$k$ games`, lines 144–170): `\label{obs:1}`, `\label{obs:2}`.
  - Section 2 (`\label{sec:general}`, lines 320–333): `\label{lem:kodd}`.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2603_05007

section GameDefs

variable {V : Type*}

/-- A finite positional game hypergraph $(B, \mathcal{F})$ on ambient vertex type `V`, consisting of
a finite board `board : Finset V` and a finite family of winning sets
`winningSets : Finset (Finset V)` contained in `board`. -/
@[ext]
structure PositionalGame (V : Type*) where
  /-- The finite board of vertices that Maker and Breaker alternately claim. -/
  board : Finset V
  /-- The finite family $\mathcal{F}$ of winning sets (hyperedges). -/
  winningSets : Finset (Finset V)
  /-- Every winning set is a subset of the board. -/
  winningSets_subset_board : ∀ e ∈ winningSets, e ⊆ board

namespace PositionalGame

/-- Total number of winning sets $n = |\mathcal{F}|$. -/
def numWinningSets (G : PositionalGame V) : ℕ :=
  G.winningSets.card

/-- Definitional unfolding of `numWinningSets`. -/
lemma numWinningSets_def (G : PositionalGame V) :
    G.numWinningSets = G.winningSets.card := rfl

/-- A positional game is $k$-uniform if every winning set $e \in \mathcal{F}$ has cardinality
$k$. -/
def IsUniform (G : PositionalGame V) (k : ℕ) : Prop :=
  ∀ e ∈ G.winningSets, e.card = k

/-- Definitional unfolding of `IsUniform`. -/
@[simp, grind =]
lemma isUniform_iff (G : PositionalGame V) (k : ℕ) :
    G.IsUniform k ↔ ∀ e ∈ G.winningSets, e.card = k := Iff.rfl

variable [DecidableEq V]

/-- The subfamily of winning sets containing vertex `v`. -/
def incWinningSets (G : PositionalGame V) (v : V) : Finset (Finset V) :=
  G.winningSets.filter (v ∈ ·)

/-- Definitional unfolding of `incWinningSets`. -/
lemma incWinningSets_def (G : PositionalGame V) (v : V) :
    G.incWinningSets v = G.winningSets.filter (v ∈ ·) := rfl

@[simp, grind =]
lemma mem_incWinningSets {G : PositionalGame V} {v : V} {e : Finset V} :
    e ∈ G.incWinningSets v ↔ e ∈ G.winningSets ∧ v ∈ e :=
  Finset.mem_filter

/-- The vertex degree $d(v) = |\{e \in \mathcal{F} \mid v \in e\}|$ in a positional game. -/
def degree (G : PositionalGame V) (v : V) : ℕ :=
  (G.incWinningSets v).card

/-- Definitional unfolding of `degree`. -/
lemma degree_def (G : PositionalGame V) (v : V) :
    G.degree v = (G.incWinningSets v).card := rfl

/-- The maximum vertex degree $\Delta(\mathcal{F}) = \max_{v \in B} d(v)$ of a positional game. -/
def maxDegree (G : PositionalGame V) : ℕ :=
  G.board.sup G.degree

/-- Definitional unfolding of `maxDegree`. -/
lemma maxDegree_def (G : PositionalGame V) :
    G.maxDegree = G.board.sup G.degree := rfl

/-- The degree of every vertex vanishes outside `G.board`, and is at most `G.maxDegree`
everywhere. -/
lemma degree_le_maxDegree (G : PositionalGame V) (v : V) :
    G.degree v ≤ G.maxDegree := by
  by_cases hv : v ∈ G.board
  · exact Finset.le_sup hv
  · have hEmpty : G.incWinningSets v = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      rw [mem_incWinningSets] at he
      exact hv (G.winningSets_subset_board e he.1 he.2)
    rw [degree_def, hEmpty, Finset.card_empty]
    exact Nat.zero_le _

/-- A positional game is $\ell$-regular if every board vertex belongs to exactly $\ell$ winning
sets. -/
def IsRegular (G : PositionalGame V) (ℓ : ℕ) : Prop :=
  ∀ v ∈ G.board, G.degree v = ℓ

@[simp, grind =]
lemma isRegular_iff (G : PositionalGame V) (ℓ : ℕ) :
    G.IsRegular ℓ ↔ ∀ v ∈ G.board, G.degree v = ℓ := Iff.rfl

/-- The subfamily of winning sets containing both `u` and `v`. -/
def pairWinningSets (G : PositionalGame V) (u v : V) : Finset (Finset V) :=
  G.winningSets.filter (fun e ↦ u ∈ e ∧ v ∈ e)

/-- Definitional unfolding of `pairWinningSets`. -/
lemma pairWinningSets_def (G : PositionalGame V) (u v : V) :
    G.pairWinningSets u v = G.winningSets.filter (fun e ↦ u ∈ e ∧ v ∈ e) := rfl

@[simp, grind =]
lemma mem_pairWinningSets {G : PositionalGame V} {u v : V} {e : Finset V} :
    e ∈ G.pairWinningSets u v ↔ e ∈ G.winningSets ∧ u ∈ e ∧ v ∈ e :=
  Finset.mem_filter

/-- The codegree of two vertices `u` and `v`: the number of winning sets containing both. -/
def codegree (G : PositionalGame V) (u v : V) : ℕ :=
  (G.pairWinningSets u v).card

/-- Definitional unfolding of `codegree`. -/
lemma codegree_def (G : PositionalGame V) (u v : V) :
    G.codegree u v = (G.pairWinningSets u v).card := rfl

/-- A positional game has maximum codegree at most `q` if every pair of distinct board vertices is
contained in at most `q` winning sets. -/
def HasMaxCodegree (G : PositionalGame V) (q : ℕ) : Prop :=
  ∀ u ∈ G.board, ∀ v ∈ G.board, u ≠ v → G.codegree u v ≤ q

@[simp, grind =]
lemma hasMaxCodegree_iff (G : PositionalGame V) (q : ℕ) :
    G.HasMaxCodegree q ↔ ∀ u ∈ G.board, ∀ v ∈ G.board, u ≠ v → G.codegree u v ≤ q := Iff.rfl

/-- Double-counting identity for vertex degrees in a $k$-uniform positional game:
$\sum_{v \in B} d(v) = k \cdot |\mathcal{F}|$. -/
lemma sum_degree_eq_mul_numWinningSets {G : PositionalGame V} {k : ℕ} (hUnif : G.IsUniform k) :
    ∑ v ∈ G.board, G.degree v = k * G.numWinningSets := by
  simp only [degree_def, incWinningSets_def, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  have hInner : ∀ e ∈ G.winningSets,
      (∑ y ∈ G.board, if y ∈ e then 1 else 0) = k := by
    intro e he
    rw [← Finset.sum_filter]
    have hFilter : G.board.filter (· ∈ e) = e := by
      ext v
      simp only [Finset.mem_filter, and_iff_right_iff_imp]
      exact fun hv ↦ G.winningSets_subset_board e he hv
    simp [hFilter, hUnif e he]
  rw [Finset.sum_congr rfl hInner, Finset.sum_const, numWinningSets_def]
  exact Nat.mul_comm G.winningSets.card k

/-- In a $k$-uniform, $\ell$-regular positional game, $\ell \cdot |B| = k \cdot |\mathcal{F}|$. -/
lemma mul_card_board_eq_mul_numWinningSets {G : PositionalGame V} {k ℓ : ℕ}
    (hUnif : G.IsUniform k) (hReg : G.IsRegular ℓ) :
    ℓ * G.board.card = k * G.numWinningSets := by
  rw [← sum_degree_eq_mul_numWinningSets hUnif,
    Finset.sum_congr rfl fun v hv ↦ hReg v hv, Finset.sum_const]
  exact Nat.mul_comm ℓ G.board.card

/-! ### Good/Bad Winning Sets and Terminal Score -/

/-- A winning set `e` is *good* at threshold `s` for Maker's claimed set `M` if Maker claimed at
least `s` vertices of `e`. -/
def IsGoodSet (s : ℕ) (M e : Finset V) : Prop :=
  s ≤ (e ∩ M).card

@[simp, grind =]
lemma isGoodSet_iff (s : ℕ) (M e : Finset V) :
    IsGoodSet s M e ↔ s ≤ (e ∩ M).card := Iff.rfl

/-- A winning set `e` is *bad* at threshold `s` for Maker's claimed set `M` if Maker claimed
strictly fewer than `s` vertices of `e`. -/
def IsBadSet (s : ℕ) (M e : Finset V) : Prop :=
  (e ∩ M).card < s

@[simp, grind =]
lemma isBadSet_iff (s : ℕ) (M e : Finset V) :
    IsBadSet s M e ↔ (e ∩ M).card < s := Iff.rfl

@[grind =]
lemma not_isGoodSet_iff_isBadSet (s : ℕ) (M e : Finset V) :
    ¬ IsGoodSet s M e ↔ IsBadSet s M e := by
  simp

/-- The finset of winning sets scored by Maker's set `M` at threshold `s`. -/
def goodWinningSets (G : PositionalGame V) (s : ℕ) (M : Finset V) : Finset (Finset V) :=
  G.winningSets.filter (fun e ↦ s ≤ (e ∩ M).card)

/-- Definitional unfolding of `goodWinningSets`. -/
lemma goodWinningSets_def (G : PositionalGame V) (s : ℕ) (M : Finset V) :
    G.goodWinningSets s M = G.winningSets.filter (fun e ↦ s ≤ (e ∩ M).card) := rfl

@[simp, grind =]
lemma mem_goodWinningSets {G : PositionalGame V} {s : ℕ} {M e : Finset V} :
    e ∈ G.goodWinningSets s M ↔ e ∈ G.winningSets ∧ s ≤ (e ∩ M).card :=
  Finset.mem_filter

/-- The terminal score achieved by Maker's claimed vertex set `M` at threshold `s`: the number of
winning sets $e \in \mathcal{F}$ with $|e \cap M| \ge s$. -/
def terminalScore (G : PositionalGame V) (s : ℕ) (M : Finset V) : ℕ :=
  (G.goodWinningSets s M).card

/-- Definitional unfolding of `terminalScore`. -/
lemma terminalScore_def (G : PositionalGame V) (s : ℕ) (M : Finset V) :
    G.terminalScore s M = (G.goodWinningSets s M).card := rfl

/-- The terminal score is at most the total number of winning sets. -/
lemma terminalScore_le_numWinningSets (G : PositionalGame V) (s : ℕ) (M : Finset V) :
    G.terminalScore s M ≤ G.numWinningSets :=
  Finset.card_filter_le _ _

/-- Monotonicity of `terminalScore` in Maker's claimed vertex set `M`. -/
lemma terminalScore_mono (G : PositionalGame V) (s : ℕ) {M₁ M₂ : Finset V} (h : M₁ ⊆ M₂) :
    G.terminalScore s M₁ ≤ G.terminalScore s M₂ := by
  refine Finset.card_le_card fun e he ↦ ?_
  rw [mem_goodWinningSets] at he ⊢
  exact ⟨he.1, he.2.trans (Finset.card_le_card (Finset.inter_subset_inter_left h))⟩

/-- Antitonicity of `terminalScore` in the threshold `s`. -/
lemma terminalScore_anti_threshold (G : PositionalGame V) {s₁ s₂ : ℕ} (h : s₁ ≤ s₂)
    (M : Finset V) :
    G.terminalScore s₂ M ≤ G.terminalScore s₁ M := by
  refine Finset.card_le_card fun e he ↦ ?_
  rw [mem_goodWinningSets] at he ⊢
  exact ⟨he.1, h.trans he.2⟩

/-- Adding a single vertex `v` to Maker's set `M` increases `terminalScore` by at most
`G.degree v`. -/
lemma terminalScore_insert_le_add_degree (G : PositionalGame V) (s : ℕ) (M : Finset V) (v : V) :
    G.terminalScore s (insert v M) ≤ G.terminalScore s M + G.degree v := by
  have hSub : G.goodWinningSets s (insert v M) ⊆ G.goodWinningSets s M ∪ G.incWinningSets v := by
    intro e he
    rw [mem_goodWinningSets] at he
    rw [Finset.mem_union, mem_goodWinningSets, mem_incWinningSets]
    by_cases hve : v ∈ e
    · exact Or.inr ⟨he.1, hve⟩
    · left
      have hInter : e ∩ insert v M = e ∩ M := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_insert]
        exact ⟨fun ⟨hxe, hxvM⟩ ↦ ⟨hxe, hxvM.resolve_left (fun hxv ↦ hve (hxv ▸ hxe))⟩,
          fun ⟨hxe, hxM⟩ ↦ ⟨hxe, Or.inr hxM⟩⟩
      rw [hInter] at he
      exact he
  exact (Finset.card_le_card hSub).trans (Finset.card_union_le _ _)

/-- Adding a single vertex `v` to Maker's set `M` increases `terminalScore` by at most
`G.maxDegree`. -/
lemma terminalScore_insert_le_add_maxDegree (G : PositionalGame V) (s : ℕ) (M : Finset V) (v : V) :
    G.terminalScore s (insert v M) ≤ G.terminalScore s M + G.maxDegree :=
  (G.terminalScore_insert_le_add_degree s M v).trans
    (Nat.add_le_add_left (G.degree_le_maxDegree v) _)

/-- Exact complementation identity for terminal scores on a $k$-uniform game: for any $s \le k + 1$
and any terminal board partition $(M, B \setminus M)$, a winning set is bad for Maker at threshold
$s$ if and only if it is good for Breaker at threshold $k + 1 - s$. -/
lemma terminalScore_add_dual {G : PositionalGame V} {k s : ℕ} (hUnif : G.IsUniform k)
    (hs : s ≤ k + 1) (M : Finset V) :
    G.terminalScore s M + G.terminalScore (k + 1 - s) (G.board \ M) = G.numWinningSets := by
  have hEq : G.goodWinningSets (k + 1 - s) (G.board \ M) =
      G.winningSets.filter (fun e ↦ ¬ s ≤ (e ∩ M).card) := by
    ext e
    simp only [mem_goodWinningSets, Finset.mem_filter, and_congr_right_iff]
    intro he
    have heSub : e ⊆ G.board := G.winningSets_subset_board e he
    have hPart : e ∩ M ∪ e ∩ (G.board \ M) = e := by
      ext x
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      refine ⟨fun h ↦ h.elim And.left And.left, fun hxe ↦ ?_⟩
      by_cases hxM : x ∈ M
      · exact Or.inl ⟨hxe, hxM⟩
      · exact Or.inr ⟨hxe, heSub hxe, hxM⟩
    have hDisj : Disjoint (e ∩ M) (e ∩ (G.board \ M)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx2).2).2 (Finset.mem_inter.mp hx1).2
    have hCardSum : (e ∩ M).card + (e ∩ (G.board \ M)).card = k := by
      rw [← Finset.card_union_of_disjoint hDisj, hPart, hUnif e he]
    omega
  rw [terminalScore_def, terminalScore_def, hEq, goodWinningSets_def,
    Finset.card_filter_add_card_filter_not, numWinningSets_def]

end PositionalGame

end GameDefs

section MinimaxTree

variable {V : Type*} [DecidableEq V]

namespace PositionalGame

/-- Fuel-indexed minimax value function for an $s$-of-$k$ game: when `turn = true` (Maker's turn),
Maker maximizes over $v \in \mathrm{rem}$ and adds $v$ to $M$; when `turn = false` (Breaker's
turn), Breaker minimizes over $v \in \mathrm{rem}$ without adding $v$ to $M$. -/
def gameScoreAux (G : PositionalGame V) (s : ℕ) : ℕ → Bool → Finset V → Finset V → ℕ
  | 0, _, _, M => G.terminalScore s M
  | n + 1, true, rem, M =>
    if h : rem.Nonempty then
      rem.sup' h (fun v ↦ G.gameScoreAux s n false (rem.erase v) (insert v M))
    else
      G.terminalScore s M
  | n + 1, false, rem, M =>
    if h : rem.Nonempty then
      rem.inf' h (fun v ↦ G.gameScoreAux s n true (rem.erase v) M)
    else
      G.terminalScore s M

/-- Optimal score from state `(rem, M)` with Maker to move. -/
def makerScoreFrom (G : PositionalGame V) (s : ℕ) (rem M : Finset V) : ℕ :=
  G.gameScoreAux s rem.card true rem M

/-- Definitional unfolding of `makerScoreFrom`. -/
lemma makerScoreFrom_def (G : PositionalGame V) (s : ℕ) (rem M : Finset V) :
    G.makerScoreFrom s rem M = G.gameScoreAux s rem.card true rem M := rfl

/-- Optimal score from state `(rem, M)` with Breaker to move. -/
def breakerScoreFrom (G : PositionalGame V) (s : ℕ) (rem M : Finset V) : ℕ :=
  G.gameScoreAux s rem.card false rem M

/-- Definitional unfolding of `breakerScoreFrom`. -/
lemma breakerScoreFrom_def (G : PositionalGame V) (s : ℕ) (rem M : Finset V) :
    G.breakerScoreFrom s rem M = G.gameScoreAux s rem.card false rem M := rfl

/-- The optimal score $\mathrm{SC}(\mathcal{G}, s)$ of the $s$-of-$k$ game $\mathcal{G}$ when
Maker plays first. -/
def score (G : PositionalGame V) (s : ℕ) : ℕ :=
  G.makerScoreFrom s G.board ∅

/-- Definitional unfolding of `score`. -/
lemma score_def (G : PositionalGame V) (s : ℕ) :
    G.score s = G.makerScoreFrom s G.board ∅ := rfl

/-- The optimal score of the $s$-of-$k$ game $\mathcal{G}$ when Breaker plays first. -/
def scoreBreakerFirst (G : PositionalGame V) (s : ℕ) : ℕ :=
  G.breakerScoreFrom s G.board ∅

/-- Definitional unfolding of `scoreBreakerFirst`. -/
lemma scoreBreakerFirst_def (G : PositionalGame V) (s : ℕ) :
    G.scoreBreakerFirst s = G.breakerScoreFrom s G.board ∅ := rfl

@[simp, grind =]
lemma makerScoreFrom_empty (G : PositionalGame V) (s : ℕ) (M : Finset V) :
    G.makerScoreFrom s ∅ M = G.terminalScore s M := rfl

@[simp, grind =]
lemma breakerScoreFrom_empty (G : PositionalGame V) (s : ℕ) (M : Finset V) :
    G.breakerScoreFrom s ∅ M = G.terminalScore s M := rfl

/-- Recurrence equation for `makerScoreFrom` on a nonempty remaining board `rem`. -/
lemma makerScoreFrom_of_nonempty (G : PositionalGame V) (s : ℕ) {rem : Finset V}
    (h : rem.Nonempty) (M : Finset V) :
    G.makerScoreFrom s rem M =
      rem.sup' h (fun v ↦ G.breakerScoreFrom s (rem.erase v) (insert v M)) := by
  obtain ⟨v₀, hv₀⟩ := h.exists_mem
  have hCard : rem.card = (rem.erase v₀).card + 1 := (Finset.card_erase_add_one hv₀).symm
  rw [makerScoreFrom_def, hCard, gameScoreAux, dite_eq_left_of_eq_true (eq_true h)]
  refine Finset.sup'_congr h rfl fun v hv ↦ ?_
  have hEq : (rem.erase v₀).card = (rem.erase v).card := by
    have h1 := Finset.card_erase_add_one hv₀
    have h2 := Finset.card_erase_add_one hv
    omega
  rw [breakerScoreFrom_def, hEq]

/-- Recurrence equation for `breakerScoreFrom` on a nonempty remaining board `rem`. -/
lemma breakerScoreFrom_of_nonempty (G : PositionalGame V) (s : ℕ) {rem : Finset V}
    (h : rem.Nonempty) (M : Finset V) :
    G.breakerScoreFrom s rem M =
      rem.inf' h (fun v ↦ G.makerScoreFrom s (rem.erase v) M) := by
  obtain ⟨v₀, hv₀⟩ := h.exists_mem
  have hCard : rem.card = (rem.erase v₀).card + 1 := (Finset.card_erase_add_one hv₀).symm
  rw [breakerScoreFrom_def, hCard, gameScoreAux, dite_eq_left_of_eq_true (eq_true h)]
  refine Finset.inf'_congr h rfl fun v hv ↦ ?_
  have hEq : (rem.erase v₀).card = (rem.erase v).card := by
    have h1 := Finset.card_erase_add_one hv₀
    have h2 := Finset.card_erase_add_one hv
    omega
  rw [makerScoreFrom_def, hEq]

/-- Any legal Maker move $v \in \mathrm{rem}$ provides a lower bound on `makerScoreFrom`. -/
lemma breakerScoreFrom_erase_insert_le_makerScoreFrom (G : PositionalGame V) (s : ℕ)
    {rem : Finset V} {v : V} (hv : v ∈ rem) (M : Finset V) :
    G.breakerScoreFrom s (rem.erase v) (insert v M) ≤ G.makerScoreFrom s rem M := by
  rw [G.makerScoreFrom_of_nonempty s ⟨v, hv⟩ M]
  exact Finset.le_sup' (fun u ↦ G.breakerScoreFrom s (rem.erase u) (insert u M)) hv

/-- Any legal Breaker move $v \in \mathrm{rem}$ provides an upper bound on `breakerScoreFrom`. -/
lemma breakerScoreFrom_le_makerScoreFrom_erase (G : PositionalGame V) (s : ℕ)
    {rem : Finset V} {v : V} (hv : v ∈ rem) (M : Finset V) :
    G.breakerScoreFrom s rem M ≤ G.makerScoreFrom s (rem.erase v) M := by
  rw [G.breakerScoreFrom_of_nonempty s ⟨v, hv⟩ M]
  exact Finset.inf'_le (fun u ↦ G.makerScoreFrom s (rem.erase u) M) hv

/-- Monotonicity of `gameScoreAux` in Maker's claimed set `M`. -/
private lemma gameScoreAux_mono (G : PositionalGame V) (s : ℕ) :
    ∀ (n : ℕ) (turn : Bool) (rem : Finset V) {M₁ M₂ : Finset V},
      M₁ ⊆ M₂ → G.gameScoreAux s n turn rem M₁ ≤ G.gameScoreAux s n turn rem M₂
  | 0, _, _, _, _, hM => G.terminalScore_mono s hM
  | n + 1, true, rem, M₁, M₂, hM => by
    simp only [gameScoreAux]
    split_ifs with h
    · exact Finset.sup'_le h _ fun v hv ↦
        (G.gameScoreAux_mono s n false (rem.erase v) (Finset.insert_subset_insert v hM)).trans
          (Finset.le_sup' (fun u ↦ G.gameScoreAux s n false (rem.erase u) (insert u M₂)) hv)
    · exact G.terminalScore_mono s hM
  | n + 1, false, rem, M₁, M₂, hM => by
    simp only [gameScoreAux]
    split_ifs with h
    · exact Finset.le_inf' h _ fun v hv ↦
        (Finset.inf'_le (fun u ↦ G.gameScoreAux s n true (rem.erase u) M₁) hv).trans
          (G.gameScoreAux_mono s n true (rem.erase v) hM)
    · exact G.terminalScore_mono s hM

/-- Monotonicity of `makerScoreFrom` in Maker's claimed set `M`. -/
lemma makerScoreFrom_mono (G : PositionalGame V) (s : ℕ) (rem : Finset V)
    {M₁ M₂ : Finset V} (hM : M₁ ⊆ M₂) :
    G.makerScoreFrom s rem M₁ ≤ G.makerScoreFrom s rem M₂ :=
  G.gameScoreAux_mono s rem.card true rem hM

/-- Monotonicity of `breakerScoreFrom` in Maker's claimed set `M`. -/
lemma breakerScoreFrom_mono (G : PositionalGame V) (s : ℕ) (rem : Finset V)
    {M₁ M₂ : Finset V} (hM : M₁ ⊆ M₂) :
    G.breakerScoreFrom s rem M₁ ≤ G.breakerScoreFrom s rem M₂ :=
  G.gameScoreAux_mono s rem.card false rem hM

/-- Upper bound `gameScoreAux ≤ numWinningSets`. -/
private lemma gameScoreAux_le_numWinningSets (G : PositionalGame V) (s : ℕ) :
    ∀ (n : ℕ) (turn : Bool) (rem M : Finset V),
      G.gameScoreAux s n turn rem M ≤ G.numWinningSets
  | 0, _, _, M => G.terminalScore_le_numWinningSets s M
  | n + 1, true, rem, M => by
    simp only [gameScoreAux]
    split_ifs with h
    · exact Finset.sup'_le h _ fun v _ ↦ G.gameScoreAux_le_numWinningSets s n false _ _
    · exact G.terminalScore_le_numWinningSets s M
  | n + 1, false, rem, M => by
    simp only [gameScoreAux]
    split_ifs with h
    · obtain ⟨v, hv⟩ := h
      exact (Finset.inf'_le (fun u ↦ G.gameScoreAux s n true (rem.erase u) M) hv).trans
        (G.gameScoreAux_le_numWinningSets s n true _ _)
    · exact G.terminalScore_le_numWinningSets s M

/-- The optimal Maker-first score is at most the total number of winning sets. -/
lemma score_le_numWinningSets (G : PositionalGame V) (s : ℕ) :
    G.score s ≤ G.numWinningSets :=
  G.gameScoreAux_le_numWinningSets s G.board.card true G.board ∅

/-- The optimal Breaker-first score is at most the total number of winning sets. -/
lemma scoreBreakerFirst_le_numWinningSets (G : PositionalGame V) (s : ℕ) :
    G.scoreBreakerFirst s ≤ G.numWinningSets :=
  G.gameScoreAux_le_numWinningSets s G.board.card false G.board ∅

/-! ### Strategy Stealing and Non-Zugzwang (Milnor's Universe) -/

/-- **Extra-Stone Strategy-Stealing Principle**: in any state `(rem, M)` with Breaker to move,
transferring an unclaimed vertex $e \in \mathrm{rem}$ directly into Maker's set $M$ can only
increase Maker's guaranteed score under Breaker's move. -/
lemma breakerScoreFrom_le_breakerScoreFrom_erase_insert (G : PositionalGame V) (s : ℕ) :
    ∀ (rem : Finset V) {e : V} (_ : e ∈ rem) (M : Finset V),
      G.breakerScoreFrom s rem M ≤ G.breakerScoreFrom s (rem.erase e) (insert e M) := by
  intro rem
  induction hCard : rem.card using Nat.strong_induction_on generalizing rem with
  | _ k ih =>
    intro e he M
    by_cases hne : (rem.erase e).Nonempty
    · rw [G.breakerScoreFrom_of_nonempty s hne (insert e M)]
      refine Finset.le_inf' hne _ fun b hb ↦ ?_
      have hbRem : b ∈ rem := Finset.mem_of_mem_erase hb
      have hbe : b ≠ e := Finset.ne_of_mem_erase hb
      have hStep1 : G.breakerScoreFrom s rem M ≤ G.makerScoreFrom s (rem.erase b) M :=
        G.breakerScoreFrom_le_makerScoreFrom_erase s hbRem M
      have heInB : e ∈ rem.erase b := Finset.mem_erase.mpr ⟨hbe.symm, he⟩
      refine hStep1.trans ?_
      rw [G.makerScoreFrom_of_nonempty s ⟨e, heInB⟩ M]
      refine Finset.sup'_le ⟨e, heInB⟩ _ fun m hm ↦ ?_
      have hSwap : (rem.erase b).erase e = (rem.erase e).erase b := Finset.erase_right_comm
      by_cases hme : m = e
      · subst m
        rw [hSwap]
        by_cases hne' : ((rem.erase e).erase b).Nonempty
        · obtain ⟨e', he'⟩ := hne'
          have hCard' : ((rem.erase e).erase b).card < k := by
            have h1 := Finset.card_erase_lt_of_mem hb
            have h2 := Finset.card_erase_lt_of_mem he
            omega
          exact (ih ((rem.erase e).erase b).card hCard' ((rem.erase e).erase b) rfl he'
            (insert e M)).trans
            (G.breakerScoreFrom_erase_insert_le_makerScoreFrom s he' (insert e M))
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne']
          simp
      · have hmIn : m ∈ (rem.erase e).erase b := by
          rw [← hSwap]
          exact Finset.mem_erase.mpr ⟨hme, hm⟩
        have heInM : e ∈ (rem.erase b).erase m :=
          Finset.mem_erase.mpr ⟨Ne.symm hme, heInB⟩
        have hCard' : ((rem.erase b).erase m).card < k := by
          have h1 := Finset.card_erase_lt_of_mem hm
          have h2 := Finset.card_erase_lt_of_mem hbRem
          omega
        have hIH := ih ((rem.erase b).erase m).card hCard' ((rem.erase b).erase m) rfl
          heInM (insert m M)
        have hComm : ((rem.erase b).erase m).erase e = ((rem.erase e).erase b).erase m := by
          ext x
          simp only [Finset.mem_erase]
          tauto
        have hIns : insert e (insert m M) = insert m (insert e M) := Finset.insert_comm e m M
        rw [hComm, hIns] at hIH
        exact hIH.trans (G.breakerScoreFrom_erase_insert_le_makerScoreFrom s hmIn (insert e M))
    · have hEmpty : rem.erase e = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      have hSing : rem = {e} := by
        ext x
        simp only [Finset.mem_singleton]
        refine ⟨fun hx ↦ by_contra fun hxe ↦ ?_, fun hxe ↦ hxe ▸ he⟩
        have hxEr : x ∈ rem.erase e := Finset.mem_erase.mpr ⟨hxe, hx⟩
        rw [hEmpty] at hxEr
        exact Finset.notMem_empty x hxEr
      rw [hEmpty, breakerScoreFrom_empty, hSing,
        G.breakerScoreFrom_of_nonempty s (Finset.singleton_nonempty e) M,
        Finset.inf'_singleton, Finset.erase_singleton, makerScoreFrom_empty]
      exact G.terminalScore_mono s (Finset.subset_insert e M)

/-- **Milnor's Universe / Non-Zugzwang Inequality**: from any game position `(rem, M)`, it is
always at least as advantageous for Maker to move first as for Breaker to move first. -/
lemma breakerScoreFrom_le_makerScoreFrom (G : PositionalGame V) (s : ℕ) (rem M : Finset V) :
    G.breakerScoreFrom s rem M ≤ G.makerScoreFrom s rem M := by
  by_cases hne : rem.Nonempty
  · obtain ⟨e, he⟩ := hne
    exact (G.breakerScoreFrom_le_breakerScoreFrom_erase_insert s rem he M).trans
      (G.breakerScoreFrom_erase_insert_le_makerScoreFrom s he M)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

/-- Maker's optimal score when Maker moves first is at least Maker's optimal score when Breaker
moves first. -/
lemma scoreBreakerFirst_le_score (G : PositionalGame V) (s : ℕ) :
    G.scoreBreakerFirst s ≤ G.score s :=
  G.breakerScoreFrom_le_makerScoreFrom s G.board ∅

/-! ### Single-Vertex Sensitivity and Maker–Breaker Duality (Observation 1 and Lemma 5) -/

/-- Adding a single vertex `v` to Maker's claimed set `M` increases `gameScoreAux` by at most
`G.degree v`. -/
private lemma gameScoreAux_insert_le_add_degree (G : PositionalGame V) (s : ℕ) :
    ∀ (n : ℕ) (turn : Bool) (rem M : Finset V) (v : V),
      G.gameScoreAux s n turn rem (insert v M) ≤ G.gameScoreAux s n turn rem M + G.degree v
  | 0, _, _, M, v => G.terminalScore_insert_le_add_degree s M v
  | n + 1, true, rem, M, v => by
    simp only [gameScoreAux]
    split_ifs with h
    · refine Finset.sup'_le h _ fun u hu ↦ ?_
      rw [Finset.insert_comm u v M]
      exact (G.gameScoreAux_insert_le_add_degree s n false (rem.erase u) (insert u M) v).trans
        (Nat.add_le_add_right
          (Finset.le_sup' (fun w ↦ G.gameScoreAux s n false (rem.erase w) (insert w M)) hu) _)
    · exact G.terminalScore_insert_le_add_degree s M v
  | n + 1, false, rem, M, v => by
    simp only [gameScoreAux]
    split_ifs with h
    · obtain ⟨u, hu, hInf⟩ := Finset.exists_mem_eq_inf' h
        (fun w ↦ G.gameScoreAux s n true (rem.erase w) M)
      rw [hInf]
      exact (Finset.inf'_le (fun w ↦ G.gameScoreAux s n true (rem.erase w) (insert v M)) hu).trans
        (G.gameScoreAux_insert_le_add_degree s n true (rem.erase u) M v)
    · exact G.terminalScore_insert_le_add_degree s M v

/-- Adding a single vertex `v` to Maker's set `M` increases `breakerScoreFrom` by at most
`G.maxDegree`. -/
lemma breakerScoreFrom_insert_le_add_maxDegree (G : PositionalGame V) (s : ℕ) (rem M : Finset V)
    (v : V) :
    G.breakerScoreFrom s rem (insert v M) ≤ G.breakerScoreFrom s rem M + G.maxDegree :=
  (G.gameScoreAux_insert_le_add_degree s rem.card false rem M v).trans
    (Nat.add_le_add_left (G.degree_le_maxDegree v) _)

/-- Removing a single vertex `e` from `rem` without giving it to Maker can decrease
`makerScoreFrom` by at most `G.maxDegree`:
`makerScoreFrom G s rem M ≤ makerScoreFrom G s (rem.erase e) M + G.maxDegree`. -/
lemma makerScoreFrom_le_makerScoreFrom_erase_add_maxDegree (G : PositionalGame V) (s : ℕ) :
    ∀ (rem : Finset V) {e : V} (_ : e ∈ rem) (M : Finset V),
      G.makerScoreFrom s rem M ≤ G.makerScoreFrom s (rem.erase e) M + G.maxDegree := by
  intro rem
  induction hCard : rem.card using Nat.strong_induction_on generalizing rem with
  | _ k ih =>
    intro e he M
    rw [G.makerScoreFrom_of_nonempty s ⟨e, he⟩ M]
    refine Finset.sup'_le ⟨e, he⟩ _ fun m hm ↦ ?_
    by_cases hme : m = e
    · subst m
      exact (G.breakerScoreFrom_insert_le_add_maxDegree s (rem.erase e) M e).trans
        (Nat.add_le_add_right (G.breakerScoreFrom_le_makerScoreFrom s (rem.erase e) M) _)
    · have hmIn : m ∈ rem.erase e := Finset.mem_erase.mpr ⟨hme, hm⟩
      have hStep1 : G.breakerScoreFrom s ((rem.erase e).erase m) (insert m M) ≤
          G.makerScoreFrom s (rem.erase e) M :=
        G.breakerScoreFrom_erase_insert_le_makerScoreFrom s hmIn M
      refine le_trans ?_ (Nat.add_le_add_right hStep1 _)
      have hSwap : (rem.erase e).erase m = (rem.erase m).erase e := Finset.erase_right_comm
      rw [hSwap]
      have heIn' : e ∈ rem.erase m := Finset.mem_erase.mpr ⟨Ne.symm hme, he⟩
      by_cases hne' : ((rem.erase m).erase e).Nonempty
      · have hInfEx : ∃ b ∈ (rem.erase m).erase e,
            G.breakerScoreFrom s ((rem.erase m).erase e) (insert m M) =
              G.makerScoreFrom s (((rem.erase m).erase e).erase b) (insert m M) := by
          rw [G.breakerScoreFrom_of_nonempty s hne' (insert m M)]
          exact Finset.exists_mem_eq_inf' hne' _
        obtain ⟨b, hb, hEq⟩ := hInfEx
        rw [hEq]
        have hbRem' : b ∈ rem.erase m := Finset.mem_of_mem_erase hb
        have hbe : b ≠ e := Finset.ne_of_mem_erase hb
        have hStepB : G.breakerScoreFrom s (rem.erase m) (insert m M) ≤
            G.makerScoreFrom s ((rem.erase m).erase b) (insert m M) :=
          G.breakerScoreFrom_le_makerScoreFrom_erase s hbRem' (insert m M)
        refine hStepB.trans ?_
        have heInB : e ∈ (rem.erase m).erase b := Finset.mem_erase.mpr ⟨hbe.symm, heIn'⟩
        have hCard' : ((rem.erase m).erase b).card < k := by
          have h1 := Finset.card_erase_lt_of_mem hbRem'
          have h2 := Finset.card_erase_lt_of_mem hm
          omega
        have hIH := ih ((rem.erase m).erase b).card hCard' ((rem.erase m).erase b) rfl
          heInB (insert m M)
        have hComm : ((rem.erase m).erase b).erase e = ((rem.erase m).erase e).erase b :=
          Finset.erase_right_comm
        rwa [hComm] at hIH
      · have hEmpty : (rem.erase m).erase e = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne'
        have hStepE : G.breakerScoreFrom s (rem.erase m) (insert m M) ≤
            G.makerScoreFrom s ((rem.erase m).erase e) (insert m M) :=
          G.breakerScoreFrom_le_makerScoreFrom_erase s heIn' (insert m M)
        rw [hEmpty, makerScoreFrom_empty] at hStepE
        rw [hEmpty, breakerScoreFrom_empty]
        exact hStepE.trans (Nat.le_add_right _ _)

/-- **Breaker Strategy Stealing Bound**: playing first gives Maker an advantage of at most
$\Delta(\mathcal{F})$ over playing second:
$\mathrm{SC}(\mathcal{G}, s) \le \mathrm{scoreBreakerFirst}(\mathcal{G}, s) +
\Delta(\mathcal{F})$. -/
lemma score_le_scoreBreakerFirst_add_maxDegree (G : PositionalGame V) (s : ℕ) :
    G.score s ≤ G.scoreBreakerFirst s + G.maxDegree := by
  rw [score_def, scoreBreakerFirst_def]
  by_cases hne : G.board.Nonempty
  · have hInf : ∃ b ∈ G.board,
        G.breakerScoreFrom s G.board ∅ = G.makerScoreFrom s (G.board.erase b) ∅ := by
      rw [G.breakerScoreFrom_of_nonempty s hne ∅]
      exact Finset.exists_mem_eq_inf' hne _
    obtain ⟨b, hb, hEq⟩ := hInf
    rw [hEq]
    exact G.makerScoreFrom_le_makerScoreFrom_erase_add_maxDegree s G.board hb ∅
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

/-- Mutual Maker–Breaker complementation identity on remaining board `rem`: for any $k$-uniform
game, $s \le k + 1$, and disjoint sets `rem`, `M` in `G.board`, Maker's optimal score at threshold
`s` plus Breaker's optimal score (playing as Maker at dual threshold `k + 1 - s`) equals
`G.numWinningSets`. -/
private lemma scoreFrom_add_dual {G : PositionalGame V} {k s : ℕ} (hUnif : G.IsUniform k)
    (hs : s ≤ k + 1) :
    ∀ (n : ℕ) (rem M : Finset V),
      rem.card = n → rem ⊆ G.board → M ⊆ G.board \ rem →
        (G.makerScoreFrom s rem M +
          G.breakerScoreFrom (k + 1 - s) rem (G.board \ (rem ∪ M)) = G.numWinningSets) ∧
        (G.breakerScoreFrom s rem M +
          G.makerScoreFrom (k + 1 - s) rem (G.board \ (rem ∪ M)) = G.numWinningSets) := by
  intro n
  induction n with
  | zero =>
    intro rem M hCard _ _
    have hEmpty : rem = ∅ := Finset.card_eq_zero.mp hCard
    subst hEmpty
    simp only [makerScoreFrom_empty, breakerScoreFrom_empty, Finset.empty_union]
    exact ⟨G.terminalScore_add_dual hUnif hs M, G.terminalScore_add_dual hUnif hs M⟩
  | succ n ih =>
    intro rem M hCard hRemSub hMSub
    have hne : rem.Nonempty := Finset.card_pos.mp (by omega)
    constructor
    · rw [G.makerScoreFrom_of_nonempty s hne M,
        G.breakerScoreFrom_of_nonempty (k + 1 - s) hne (G.board \ (rem ∪ M))]
      have hPointwise : ∀ v ∈ rem,
          G.breakerScoreFrom s (rem.erase v) (insert v M) +
            G.makerScoreFrom (k + 1 - s) (rem.erase v) (G.board \ (rem ∪ M)) =
            G.numWinningSets := by
        intro v hv
        have hCard' : (rem.erase v).card = n := by
          have h1 := Finset.card_erase_add_one hv
          omega
        have hRem' : rem.erase v ⊆ G.board := (Finset.erase_subset v rem).trans hRemSub
        have hM' : insert v M ⊆ G.board \ rem.erase v := by
          intro x hx
          rw [Finset.mem_sdiff, Finset.mem_erase]
          rcases Finset.mem_insert.mp hx with rfl | hxM
          · exact ⟨hRemSub hv, fun h ↦ h.1 rfl⟩
          · have hxS := Finset.mem_sdiff.mp (hMSub hxM)
            exact ⟨hxS.1, fun h ↦ hxS.2 h.2⟩
        have hUnion : rem.erase v ∪ insert v M = rem ∪ M := by
          ext x
          simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_insert]
          exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inl h1.2)
            (fun h2 ↦ h2.elim (fun hxv ↦ Or.inl (hxv ▸ hv)) Or.inr),
            fun h ↦ by
              by_cases hxv : x = v
              · exact Or.inr (Or.inl hxv)
              · exact h.elim (fun h1 ↦ Or.inl ⟨hxv, h1⟩) (fun h2 ↦ Or.inr (Or.inr h2))⟩
        have hIH := (ih (rem.erase v) (insert v M) hCard' hRem' hM').2
        rwa [hUnion] at hIH
      obtain ⟨v₁, hv₁, hSup⟩ := Finset.exists_mem_eq_sup' hne
        (fun v ↦ G.breakerScoreFrom s (rem.erase v) (insert v M))
      obtain ⟨v₂, hv₂, hInf⟩ := Finset.exists_mem_eq_inf' hne
        (fun v ↦ G.makerScoreFrom (k + 1 - s) (rem.erase v) (G.board \ (rem ∪ M)))
      have h1 := hPointwise v₁ hv₁
      have h2 := hPointwise v₂ hv₂
      have hLe1 : G.makerScoreFrom (k + 1 - s) (rem.erase v₂) (G.board \ (rem ∪ M)) ≤
          G.makerScoreFrom (k + 1 - s) (rem.erase v₁) (G.board \ (rem ∪ M)) := by
        rw [← hInf]
        exact Finset.inf'_le (fun v ↦ G.makerScoreFrom (k + 1 - s) (rem.erase v)
          (G.board \ (rem ∪ M))) hv₁
      have hLe2 : G.breakerScoreFrom s (rem.erase v₂) (insert v₂ M) ≤
          G.breakerScoreFrom s (rem.erase v₁) (insert v₁ M) := by
        rw [← hSup]
        exact Finset.le_sup' (fun v ↦ G.breakerScoreFrom s (rem.erase v) (insert v M)) hv₂
      omega
    · rw [G.breakerScoreFrom_of_nonempty s hne M,
        G.makerScoreFrom_of_nonempty (k + 1 - s) hne (G.board \ (rem ∪ M))]
      have hPointwise : ∀ v ∈ rem,
          G.makerScoreFrom s (rem.erase v) M +
            G.breakerScoreFrom (k + 1 - s) (rem.erase v)
              (insert v (G.board \ (rem ∪ M))) = G.numWinningSets := by
        intro v hv
        have hCard' : (rem.erase v).card = n := by
          have h1 := Finset.card_erase_add_one hv
          omega
        have hRem' : rem.erase v ⊆ G.board := (Finset.erase_subset v rem).trans hRemSub
        have hM' : M ⊆ G.board \ rem.erase v :=
          hMSub.trans (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) (Finset.erase_subset v rem))
        have hInsEq : G.board \ (rem.erase v ∪ M) = insert v (G.board \ (rem ∪ M)) := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_erase, Finset.mem_insert]
          constructor
          · rintro ⟨hxB, hxNot⟩
            by_cases hxv : x = v
            · exact Or.inl hxv
            · exact Or.inr ⟨hxB, fun h ↦ hxNot (h.elim (fun hr ↦ Or.inl ⟨hxv, hr⟩) Or.inr)⟩
          · rintro (rfl | ⟨hxB, hxNot⟩)
            · refine ⟨hRemSub hv, fun h ↦ h.elim (fun h1 ↦ h1.1 rfl) fun hvM ↦ ?_⟩
              exact (Finset.mem_sdiff.mp (hMSub hvM)).2 hv
            · exact ⟨hxB, fun h ↦ hxNot (h.elim (fun h1 ↦ Or.inl h1.2) Or.inr)⟩
        have hIH := (ih (rem.erase v) M hCard' hRem' hM').1
        rwa [hInsEq] at hIH
      obtain ⟨v₁, hv₁, hInf⟩ := Finset.exists_mem_eq_inf' hne
        (fun v ↦ G.makerScoreFrom s (rem.erase v) M)
      obtain ⟨v₂, hv₂, hSup⟩ := Finset.exists_mem_eq_sup' hne
        (fun v ↦ G.breakerScoreFrom (k + 1 - s) (rem.erase v)
          (insert v (G.board \ (rem ∪ M))))
      have h1 := hPointwise v₁ hv₁
      have h2 := hPointwise v₂ hv₂
      have hLe1 : G.makerScoreFrom s (rem.erase v₁) M ≤
          G.makerScoreFrom s (rem.erase v₂) M := by
        rw [← hInf]
        exact Finset.inf'_le (fun v ↦ G.makerScoreFrom s (rem.erase v) M) hv₂
      have hLe2 : G.breakerScoreFrom (k + 1 - s) (rem.erase v₁)
            (insert v₁ (G.board \ (rem ∪ M))) ≤
          G.breakerScoreFrom (k + 1 - s) (rem.erase v₂)
            (insert v₂ (G.board \ (rem ∪ M))) := by
        rw [← hSup]
        exact Finset.le_sup' (fun v ↦ G.breakerScoreFrom (k + 1 - s) (rem.erase v)
          (insert v (G.board \ (rem ∪ M)))) hv₁
      omega

/-- **Exact Maker–Breaker Role Duality (Observation 1, exact form)**: in any $k$-uniform positional
game and for any $s \le k + 1$, Maker's optimal score when Maker moves first at threshold $s$ plus
Maker's optimal score when Breaker moves first at dual threshold $k + 1 - s$ equals $|\mathcal{F}|$:
$\mathrm{SC}(\mathcal{G}, s) + \mathrm{scoreBreakerFirst}(\mathcal{G}, k + 1 - s) =
|\mathcal{F}|$. -/
theorem obs_one_exact_duality {G : PositionalGame V} {k s : ℕ} (hUnif : G.IsUniform k)
    (hs : s ≤ k + 1) :
    G.score s + G.scoreBreakerFirst (k + 1 - s) = G.numWinningSets := by
  have h := (G.scoreFrom_add_dual hUnif hs G.board.card G.board ∅ rfl
    (Finset.Subset.refl _) (Finset.empty_subset _)).1
  simpa [score_def, scoreBreakerFirst_def] using h

/-- Symmetric form of `obs_one_exact_duality`:
$\mathrm{scoreBreakerFirst}(\mathcal{G}, s) + \mathrm{SC}(\mathcal{G}, k + 1 - s) =
|\mathcal{F}|$. -/
theorem obs_one_exact_duality_symm {G : PositionalGame V} {k s : ℕ} (hUnif : G.IsUniform k)
    (hs : s ≤ k + 1) :
    G.scoreBreakerFirst s + G.score (k + 1 - s) = G.numWinningSets := by
  have h := (G.scoreFrom_add_dual hUnif hs G.board.card G.board ∅ rfl
    (Finset.Subset.refl _) (Finset.empty_subset _)).2
  simpa [score_def, scoreBreakerFirst_def] using h

/-- **Observation 1 (Lower Bound)**: in any $k$-uniform positional game,
$|\mathcal{F}| \le \mathrm{SC}(\mathcal{G}, s) + \mathrm{SC}(\mathcal{G}, k + 1 - s)$, i.e.,
$|\mathcal{F}| - \mathrm{SC}(\mathcal{G}, k + 1 - s) \le \mathrm{SC}(\mathcal{G}, s)$. -/
theorem obs_one_lower_bound {G : PositionalGame V} {k s : ℕ} (hUnif : G.IsUniform k)
    (hs : s ≤ k + 1) :
    G.numWinningSets - G.score (k + 1 - s) ≤ G.score s := by
  have hDual := G.obs_one_exact_duality hUnif hs
  have hLe := G.scoreBreakerFirst_le_score (k + 1 - s)
  omega

/-- **Observation 1 (Upper Bound)**: in any $k$-uniform positional game,
$\mathrm{SC}(\mathcal{G}, s) \le |\mathcal{F}| - \mathrm{SC}(\mathcal{G}, k + 1 - s) +
\Delta(\mathcal{F})$. -/
theorem obs_one_upper_bound {G : PositionalGame V} {k s : ℕ} (hUnif : G.IsUniform k)
    (hs : s ≤ k + 1) :
    G.score s ≤ G.numWinningSets - G.score (k + 1 - s) + G.maxDegree := by
  have hDual := G.obs_one_exact_duality_symm hUnif hs
  have hStep := G.score_le_scoreBreakerFirst_add_maxDegree s
  omega

/-- **Observation 1**: two-sided quantitative duality bound
$|\mathcal{F}| - \mathrm{SC}(\mathcal{G}, k + 1 - s) \le \mathrm{SC}(\mathcal{G}, s) \le
|\mathcal{F}| - \mathrm{SC}(\mathcal{G}, k + 1 - s) + \Delta(\mathcal{F})$. -/
theorem obs_one_bounds {G : PositionalGame V} {k s : ℕ} (hUnif : G.IsUniform k)
    (hs : s ≤ k + 1) :
    G.numWinningSets - G.score (k + 1 - s) ≤ G.score s ∧
      G.score s ≤ G.numWinningSets - G.score (k + 1 - s) + G.maxDegree :=
  ⟨G.obs_one_lower_bound hUnif hs, G.obs_one_upper_bound hUnif hs⟩

/-- **Exact Second-Player Duality Upper Bound**: whenever Maker has a second-player (or pairing)
strategy guaranteeing at least `L` points at dual threshold `k + 1 - s`
(`L ≤ G.scoreBreakerFirst (k + 1 - s)`), Maker's score at threshold `s` is at most
`G.numWinningSets - L` (with zero $\Delta(\mathcal{F})$ error term). -/
theorem score_le_numWinningSets_sub_of_le_scoreBreakerFirst {G : PositionalGame V} {k s L : ℕ}
    (hUnif : G.IsUniform k) (hs : s ≤ k + 1) (hL : L ≤ G.scoreBreakerFirst (k + 1 - s)) :
    G.score s ≤ G.numWinningSets - L := by
  have hDual := G.obs_one_exact_duality hUnif hs
  omega

/-- **Lemma 5 (`\label{lem:kodd}`, finite quantitative form)**: for any $k$-uniform positional game
with odd $k$ and $s = (k + 1) / 2$,
$|\mathcal{F}| \le 2 \cdot \mathrm{SC}(\mathcal{G}, (k + 1) / 2) \le |\mathcal{F}| +
\Delta(\mathcal{F})$. -/
theorem lem_kodd_bounds {G : PositionalGame V} {k : ℕ} (hUnif : G.IsUniform k) (hOdd : Odd k) :
    G.numWinningSets ≤ 2 * G.score ((k + 1) / 2) ∧
      2 * G.score ((k + 1) / 2) ≤ G.numWinningSets + G.maxDegree := by
  rcases hOdd with ⟨m, rfl⟩
  have hHalf : (2 * m + 1 + 1) / 2 = m + 1 := by omega
  have hSub : 2 * m + 1 + 1 - (m + 1) = m + 1 := by omega
  have hs : m + 1 ≤ 2 * m + 1 + 1 := by omega
  have hLow := G.obs_one_lower_bound hUnif hs
  have hUp := G.obs_one_upper_bound hUnif hs
  have hLe := G.score_le_numWinningSets (m + 1)
  rw [hSub] at hLow hUp
  rw [hHalf]
  omega

/-- **Lemma 5 (`\label{lem:kodd}`, integer deviation form)**: for any $k$-uniform positional game
with odd $k$ and $s = (k + 1) / 2$,
$0 \le 2 \cdot \mathrm{SC}(\mathcal{G}, s) - |\mathcal{F}| \le \Delta(\mathcal{F})$. -/
theorem lem_kodd_abs_sub_le {G : PositionalGame V} {k : ℕ} (hUnif : G.IsUniform k) (hOdd : Odd k) :
    2 * G.score ((k + 1) / 2) - G.numWinningSets ≤ G.maxDegree := by
  have ⟨_, hUp⟩ := G.lem_kodd_bounds hUnif hOdd
  omega

end PositionalGame

end MinimaxTree


section PairingStrategies

variable {V : Type*} [DecidableEq V]

/-- A pairing strategy $\mathcal{P}$ on a finite board `B : Finset V`, consisting of a collection
of pairwise-disjoint $2$-element subsets of `B`. -/
@[ext]
structure Pairing (B : Finset V) where
  /-- The finset of vertex pairs in the pairing. -/
  pairs : Finset (Finset V)
  /-- Every pair is contained in the board `B`. -/
  subset_board : ∀ p ∈ pairs, p ⊆ B
  /-- Every pair has cardinality `2`. -/
  card_eq_two : ∀ p ∈ pairs, p.card = 2
  /-- Distinct pairs in the pairing are disjoint. -/
  pairwiseDisjoint : (pairs : Set (Finset V)).PairwiseDisjoint id

namespace Pairing

variable {B : Finset V}

/-- The empty pairing with no pairs. -/
def empty (B : Finset V) : Pairing B where
  pairs := ∅
  subset_board _ hp := absurd hp (Finset.notMem_empty _)
  card_eq_two _ hp := absurd hp (Finset.notMem_empty _)
  pairwiseDisjoint _ hp := absurd hp (Finset.notMem_empty _)

/-- A subset `M : Finset V` is a transversal of `P : Pairing B` if `M` contains at least one
vertex from every pair $p \in P$. -/
def IsTransversal (P : Pairing B) (M : Finset V) : Prop :=
  ∀ p ∈ P.pairs, (p ∩ M).Nonempty

@[simp, grind =]
lemma isTransversal_iff (P : Pairing B) (M : Finset V) :
    P.IsTransversal M ↔ ∀ p ∈ P.pairs, (p ∩ M).Nonempty := Iff.rfl

instance instDecidablePredIsTransversal (P : Pairing B) : DecidablePred P.IsTransversal :=
  fun M ↦ inferInstanceAs (Decidable (∀ p ∈ P.pairs, (p ∩ M).Nonempty))

/-- The board `B` itself is always a transversal of any pairing `P : Pairing B`. -/
lemma isTransversal_board (P : Pairing B) : P.IsTransversal B := by
  intro p hp
  rw [Finset.inter_eq_left.mpr (P.subset_board p hp)]
  exact Finset.card_pos.mp (by rw [P.card_eq_two p hp]; omega)

/-- If `M` is a transversal of `P` and `M ⊆ M'`, then `M'` is also a transversal of `P`. -/
lemma IsTransversal.mono {P : Pairing B} {M M' : Finset V} (h : P.IsTransversal M)
    (hSub : M ⊆ M') : P.IsTransversal M' := fun p hp ↦
  (h p hp).mono (Finset.inter_subset_inter_left hSub)

/-- If `M` is a transversal of `P`, then `M ∩ B` is also a transversal of `P`. -/
lemma IsTransversal.inter_board {P : Pairing B} {M : Finset V} (h : P.IsTransversal M) :
    P.IsTransversal (M ∩ B) := by
  intro p hp
  have hEq : p ∩ (M ∩ B) = p ∩ M := by
    ext x
    simp only [Finset.mem_inter]
    exact ⟨fun ⟨hxp, hxM, _⟩ ↦ ⟨hxp, hxM⟩,
      fun ⟨hxp, hxM⟩ ↦ ⟨hxp, hxM, P.subset_board p hp hxp⟩⟩
  rw [hEq]
  exact h p hp

/-- The finset of all board subsets `M ⊆ B` that are transversals of `P`. -/
def transversals (P : Pairing B) : Finset (Finset V) :=
  B.powerset.filter P.IsTransversal

/-- Definitional unfolding of `transversals`. -/
lemma transversals_def (P : Pairing B) :
    P.transversals = B.powerset.filter P.IsTransversal := rfl

@[simp, grind =]
lemma mem_transversals {P : Pairing B} {M : Finset V} :
    M ∈ P.transversals ↔ M ⊆ B ∧ P.IsTransversal M := by
  rw [transversals_def, Finset.mem_filter, Finset.mem_powerset]

/-- `P.transversals` is always nonempty because `B ∈ P.transversals`. -/
lemma transversals_nonempty (P : Pairing B) : P.transversals.Nonempty :=
  ⟨B, mem_transversals.mpr ⟨Finset.Subset.refl _, P.isTransversal_board⟩⟩

/-- Decidable predicate characterizing valid pair families on board `B`. -/
def IsValidPairFamily (B : Finset V) (F : Finset (Finset V)) : Prop :=
  (∀ p ∈ F, p ⊆ B) ∧ (∀ p ∈ F, p.card = 2) ∧ (F : Set (Finset V)).PairwiseDisjoint id

instance instDecidablePredIsValidPairFamily (B : Finset V) :
    DecidablePred (IsValidPairFamily B) := fun F ↦
  have : Decidable ((F : Set (Finset V)).PairwiseDisjoint id) :=
    decidable_of_iff (∀ p ∈ F, ∀ q ∈ F, p ≠ q → Disjoint p q)
      ⟨fun h _ hp _ hq hpq ↦ h _ hp _ hq hpq, fun h _ hp _ hq hpq ↦ h hp hq hpq⟩
  inferInstanceAs (Decidable ((∀ p ∈ F, p ⊆ B) ∧ (∀ p ∈ F, p.card = 2) ∧
    (F : Set (Finset V)).PairwiseDisjoint id))

/-- The finite set of all valid pair families on board `B`. -/
def validPairFamilies (B : Finset V) : Finset (Finset (Finset V)) :=
  B.powerset.powerset.filter (IsValidPairFamily B)

@[simp]
lemma mem_validPairFamilies {F : Finset (Finset V)} :
    F ∈ validPairFamilies B ↔ IsValidPairFamily B F := by
  simp only [validPairFamilies, Finset.mem_filter, Finset.mem_powerset, IsValidPairFamily]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun p hp ↦ Finset.mem_powerset.mpr (h.1 p hp), h⟩⟩

/-- `validPairFamilies B` is nonempty since `∅` is a valid pair family. -/
lemma validPairFamilies_nonempty (B : Finset V) : (validPairFamilies B).Nonempty :=
  ⟨∅, mem_validPairFamilies.mpr ⟨fun _ hp ↦ absurd hp (Finset.notMem_empty _),
    fun _ hp ↦ absurd hp (Finset.notMem_empty _),
    fun _ hp ↦ absurd hp (Finset.notMem_empty _)⟩⟩

/-- Construct a `Pairing B` from a member of `validPairFamilies B`. -/
def ofMemValidPairFamilies {F : Finset (Finset V)} (hF : F ∈ validPairFamilies B) :
    Pairing B where
  pairs := F
  subset_board := (mem_validPairFamilies.mp hF).1
  card_eq_two := (mem_validPairFamilies.mp hF).2.1
  pairwiseDisjoint := (mem_validPairFamilies.mp hF).2.2

/-- Every `P : Pairing B` has `P.pairs ∈ validPairFamilies B`. -/
lemma pairs_mem_validPairFamilies (P : Pairing B) : P.pairs ∈ validPairFamilies B :=
  mem_validPairFamilies.mpr ⟨P.subset_board, P.card_eq_two, P.pairwiseDisjoint⟩

end Pairing

namespace PositionalGame

/-- The score guaranteed to Maker by a specific pairing strategy `P : Pairing G.board` at
threshold `s`: the minimum of `G.terminalScore s M` over all transversals `M` of `P`. -/
def pairingGuaranteedScore (G : PositionalGame V) (s : ℕ) (P : Pairing G.board) : ℕ :=
  P.transversals.inf' P.transversals_nonempty (G.terminalScore s)

/-- Definitional unfolding of `pairingGuaranteedScore`. -/
lemma pairingGuaranteedScore_def (G : PositionalGame V) (s : ℕ) (P : Pairing G.board) :
    G.pairingGuaranteedScore s P =
      P.transversals.inf' P.transversals_nonempty (G.terminalScore s) := rfl

/-- Any transversal `M` of `P` has `G.pairingGuaranteedScore s P ≤ G.terminalScore s M`. -/
lemma pairingGuaranteedScore_le_terminalScore (G : PositionalGame V) (s : ℕ)
    (P : Pairing G.board) {M : Finset V} (hM : P.IsTransversal M) :
    G.pairingGuaranteedScore s P ≤ G.terminalScore s M := by
  have hMem : M ∩ G.board ∈ P.transversals :=
    Pairing.mem_transversals.mpr ⟨Finset.inter_subset_right, hM.inter_board⟩
  exact (Finset.inf'_le (G.terminalScore s) hMem).trans
    (G.terminalScore_mono s Finset.inter_subset_left)

/-- Lower-bound introduction rule for `pairingGuaranteedScore`: if `c ≤ G.terminalScore s M` for
every transversal `M ⊆ G.board` of `P`, then `c ≤ G.pairingGuaranteedScore s P`. -/
lemma le_pairingGuaranteedScore (G : PositionalGame V) (s : ℕ) (P : Pairing G.board) {c : ℕ}
    (h : ∀ M ⊆ G.board, P.IsTransversal M → c ≤ G.terminalScore s M) :
    c ≤ G.pairingGuaranteedScore s P := by
  rw [pairingGuaranteedScore_def]
  refine Finset.le_inf' P.transversals_nonempty _ fun M hM ↦ ?_
  rw [Pairing.mem_transversals] at hM
  exact h M hM.1 hM.2

/-- The optimal pairing score $\mathrm{SC}_2(\mathcal{G}, s)$ of the $s$-of-$k$ game $\mathcal{G}$
when Maker is restricted to a pairing strategy. -/
def pairingScore (G : PositionalGame V) (s : ℕ) : ℕ :=
  (Pairing.validPairFamilies G.board).sup' (Pairing.validPairFamilies_nonempty G.board)
    (fun F ↦ if hF : F ∈ Pairing.validPairFamilies G.board then
      G.pairingGuaranteedScore s (Pairing.ofMemValidPairFamilies hF)
    else 0)

/-- Definitional unfolding of `pairingScore`. -/
lemma pairingScore_def (G : PositionalGame V) (s : ℕ) :
    G.pairingScore s =
      (Pairing.validPairFamilies G.board).sup' (Pairing.validPairFamilies_nonempty G.board)
        (fun F ↦ if hF : F ∈ Pairing.validPairFamilies G.board then
          G.pairingGuaranteedScore s (Pairing.ofMemValidPairFamilies hF)
        else 0) := rfl

/-- There exists a pairing on `G.board` attaining `G.pairingScore s`. -/
lemma exists_pairing_eq_pairingScore (G : PositionalGame V) (s : ℕ) :
    ∃ P : Pairing G.board, G.pairingGuaranteedScore s P = G.pairingScore s := by
  obtain ⟨F, hF, hSup⟩ := Finset.exists_mem_eq_sup'
    (Pairing.validPairFamilies_nonempty G.board)
    (fun F ↦ if hF : F ∈ Pairing.validPairFamilies G.board then
      G.pairingGuaranteedScore s (Pairing.ofMemValidPairFamilies hF)
    else 0)
  exact ⟨Pairing.ofMemValidPairFamilies hF, by
    rw [pairingScore_def, hSup, dite_eq_left_of_eq_true (eq_true hF)]⟩

/-- Every pairing `P : Pairing G.board` provides a lower bound on `G.pairingScore s`. -/
lemma pairingGuaranteedScore_le_pairingScore (G : PositionalGame V) (s : ℕ)
    (P : Pairing G.board) :
    G.pairingGuaranteedScore s P ≤ G.pairingScore s := by
  have hMem := P.pairs_mem_validPairFamilies
  have hLe := Finset.le_sup'
    (f := fun F ↦ if hF : F ∈ Pairing.validPairFamilies G.board then
      G.pairingGuaranteedScore s (Pairing.ofMemValidPairFamilies hF)
    else 0) hMem
  have hEq : Pairing.ofMemValidPairFamilies hMem = P := by
    ext x; rfl
  rw [dite_eq_left_of_eq_true (eq_true hMem), hEq] at hLe
  exact hLe

/-- Lower-bound criterion for $\mathrm{SC}_2(\mathcal{G}, s)$: exhibiting a pairing `P` such that
every transversal `M ⊆ G.board` of `P` scores at least `c` winning sets proves
`c ≤ G.pairingScore s`. -/
lemma le_pairingScore_of_pairing (G : PositionalGame V) (s : ℕ) (P : Pairing G.board) {c : ℕ}
    (h : ∀ M ⊆ G.board, P.IsTransversal M → c ≤ G.terminalScore s M) :
    c ≤ G.pairingScore s :=
  (G.le_pairingGuaranteedScore s P h).trans (G.pairingGuaranteedScore_le_pairingScore s P)

/-- Upper-bound criterion for $\mathrm{SC}_2(\mathcal{G}, s)$: if every pairing `P` on `G.board`
has `G.pairingGuaranteedScore s P ≤ c`, then `G.pairingScore s ≤ c`. -/
lemma pairingScore_le_of_forall_pairing (G : PositionalGame V) (s : ℕ) {c : ℕ}
    (h : ∀ P : Pairing G.board, G.pairingGuaranteedScore s P ≤ c) :
    G.pairingScore s ≤ c := by
  rw [pairingScore]
  refine Finset.sup'_le _ _ fun F hF ↦ ?_
  rw [dite_eq_left_of_eq_true (eq_true hF)]
  exact h (Pairing.ofMemValidPairFamilies hF)

/-! ### Observation 2: $\mathrm{SC}_2(\mathcal{G}, s) \le \mathrm{SC}(\mathcal{G}, s)$ -/

/-- Inductive pairing response lemma: if `Q` is a pairwise-disjoint family of $2$-element subsets of
`rem`, and every pair $p \in P$ either already intersects `M` or belongs to `Q`, then even when
Breaker moves first on `rem`, Maker can respond along `Q` to guarantee a final set containing a
transversal of `P`. -/
private lemma pairingGuaranteedScore_le_breakerScoreFrom_aux (G : PositionalGame V) (s : ℕ)
    (P : Pairing G.board) :
    ∀ (k : ℕ) (rem M : Finset V) (Q : Finset (Finset V)),
      rem.card = k →
      (∀ q ∈ Q, q ⊆ rem) →
      (∀ q ∈ Q, q.card = 2) →
      (Q : Set (Finset V)).PairwiseDisjoint id →
      (∀ p ∈ P.pairs, (p ∩ M).Nonempty ∨ p ∈ Q) →
      G.pairingGuaranteedScore s P ≤ G.breakerScoreFrom s rem M := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro rem M Q hk hQSub hQCard hQDisj hCov
    by_cases hne : rem.Nonempty
    · rw [G.breakerScoreFrom_of_nonempty s hne M]
      refine Finset.le_inf' hne _ fun b hb ↦ ?_
      have hStep : ∀ m ∈ rem.erase b,
          (∀ q ∈ Q, b ∈ q → m ∈ q) →
          G.pairingGuaranteedScore s P ≤
            G.breakerScoreFrom s ((rem.erase b).erase m) (insert m M) := by
        intro m hm hHitM
        let Q' := Q.filter (fun q ↦ b ∉ q ∧ m ∉ q)
        have hQ'Sub : ∀ q ∈ Q', q ⊆ (rem.erase b).erase m := by
          intro q hq x hx
          obtain ⟨hqQ, hbq, hmq⟩ := Finset.mem_filter.mp hq
          have hxRem := hQSub q hqQ hx
          have hxb : x ≠ b := fun hEq ↦ hbq (hEq ▸ hx)
          have hxm : x ≠ m := fun hEq ↦ hmq (hEq ▸ hx)
          exact Finset.mem_erase.mpr ⟨hxm, Finset.mem_erase.mpr ⟨hxb, hxRem⟩⟩
        have hQ'Card : ∀ q ∈ Q', q.card = 2 := fun q hq ↦ hQCard q (Finset.mem_filter.mp hq).1
        have hQ'Disj : (Q' : Set (Finset V)).PairwiseDisjoint id :=
          hQDisj.subset (Finset.coe_subset.mpr (Finset.filter_subset _ _))
        have hCov' : ∀ p ∈ P.pairs, (p ∩ insert m M).Nonempty ∨ p ∈ Q' := by
          intro p hp
          rcases hCov p hp with hHit | hpQ
          · exact Or.inl (hHit.mono (Finset.inter_subset_inter_left (Finset.subset_insert m M)))
          · by_cases hmp : m ∈ p
            · exact Or.inl ⟨m, Finset.mem_inter.mpr ⟨hmp, Finset.mem_insert_self m M⟩⟩
            · by_cases hbp : b ∈ p
              · exact Or.inl ⟨m, Finset.mem_inter.mpr ⟨hHitM p hpQ hbp,
                  Finset.mem_insert_self m M⟩⟩
              · exact Or.inr (Finset.mem_filter.mpr ⟨hpQ, hbp, hmp⟩)
        have hCardLt : ((rem.erase b).erase m).card < k := by
          have h1 := Finset.card_erase_lt_of_mem hm
          have h2 := Finset.card_erase_lt_of_mem hb
          omega
        exact ih _ hCardLt ((rem.erase b).erase m) (insert m M) Q' rfl
          hQ'Sub hQ'Card hQ'Disj hCov'
      by_cases hHit : ∃ q₀ ∈ Q, b ∈ q₀
      · obtain ⟨q₀, hq₀Q, hbq₀⟩ := hHit
        have hCard2 := hQCard q₀ hq₀Q
        have hErPos : 0 < (q₀.erase b).card := by
          rw [Finset.card_erase_of_mem hbq₀, hCard2]; omega
        obtain ⟨m, hmEr⟩ := Finset.card_pos.mp hErPos
        obtain ⟨hmb, hmq₀⟩ := Finset.mem_erase.mp hmEr
        have hmIn : m ∈ rem.erase b :=
          Finset.mem_erase.mpr ⟨hmb, hQSub q₀ hq₀Q hmq₀⟩
        refine (hStep m hmIn fun q hq hbq ↦ ?_).trans
          (G.breakerScoreFrom_erase_insert_le_makerScoreFrom s hmIn M)
        have hEq : q = q₀ := by_contra fun hNe ↦
          Finset.disjoint_left.mp (hQDisj hq hq₀Q hNe) hbq hbq₀
        exact hEq ▸ hmq₀
      · push Not at hHit
        by_cases hneEr : (rem.erase b).Nonempty
        · obtain ⟨m, hmIn⟩ := hneEr
          exact (hStep m hmIn fun q hq hbq ↦ absurd hbq (hHit q hq)).trans
            (G.breakerScoreFrom_erase_insert_le_makerScoreFrom s hmIn M)
        · have hEmptyEr : rem.erase b = ∅ := Finset.not_nonempty_iff_eq_empty.mp hneEr
          rw [hEmptyEr, makerScoreFrom_empty]
          refine G.pairingGuaranteedScore_le_terminalScore s P fun p hp ↦ ?_
          rcases hCov p hp with hM | hpQ
          · exact hM
          · exfalso
            have hCard2 := hQCard p hpQ
            have hSubSing : p ⊆ {b} := fun x hx ↦ by
              by_cases hxb : x = b
              · exact Finset.mem_singleton.mpr hxb
              · have hxEr : x ∈ rem.erase b := Finset.mem_erase.mpr ⟨hxb, hQSub p hpQ hx⟩
                rw [hEmptyEr] at hxEr
                exact absurd hxEr (Finset.notMem_empty x)
            have hLe1 := (Finset.card_le_card hSubSing).trans (Finset.card_singleton b).le
            omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, breakerScoreFrom_empty]
      refine G.pairingGuaranteedScore_le_terminalScore s P fun p hp ↦ ?_
      rcases hCov p hp with hM | hpQ
      · exact hM
      · exfalso
        have hSubEmpty : p ⊆ ∅ := by
          simpa [Finset.not_nonempty_iff_eq_empty.mp hne] using hQSub p hpQ
        have hCard0 := Finset.card_eq_zero.mpr (Finset.subset_empty.mp hSubEmpty)
        have hCard2 := hQCard p hpQ
        omega

/-- Every pairing `P : Pairing G.board` guarantees Maker at least `G.pairingGuaranteedScore s P`
even when Breaker plays first. -/
theorem pairingGuaranteedScore_le_scoreBreakerFirst (G : PositionalGame V) (s : ℕ)
    (P : Pairing G.board) :
    G.pairingGuaranteedScore s P ≤ G.scoreBreakerFirst s :=
  G.pairingGuaranteedScore_le_breakerScoreFrom_aux s P G.board.card G.board ∅ P.pairs rfl
    P.subset_board P.card_eq_two P.pairwiseDisjoint (fun _ hp ↦ Or.inr hp)

/-- The optimal pairing score $\mathrm{SC}_2(\mathcal{G}, s)$ is at most Maker's optimal score when
Breaker plays first. -/
theorem pairingScore_le_scoreBreakerFirst (G : PositionalGame V) (s : ℕ) :
    G.pairingScore s ≤ G.scoreBreakerFirst s :=
  G.pairingScore_le_of_forall_pairing s (G.pairingGuaranteedScore_le_scoreBreakerFirst s)

/-- **Observation 2**:
$\mathrm{SC}_2(\mathcal{G}, s) \le \mathrm{SC}(\mathcal{G}, s)$. -/
theorem obs_two_pairingScore_le (G : PositionalGame V) (s : ℕ) :
    G.pairingScore s ≤ G.score s :=
  (G.pairingScore_le_scoreBreakerFirst s).trans (G.scoreBreakerFirst_le_score s)

/-! ### General Hales–Jewett $r$-Pair Exact Score Criteria (Observations 6 and 15) -/

/-- If a pairing `P` places at least `r` pairs inside every winning set $e \in \mathcal{F}$, then
every transversal of `P` intersects every winning set in at least `r` vertices. -/
lemma card_inter_ge_of_pairs_subset {B : Finset V} (P : Pairing B) {e M : Finset V}
    (hM : P.IsTransversal M) {r : ℕ} (hr : r ≤ (P.pairs.filter (· ⊆ e)).card) :
    r ≤ (e ∩ M).card := by
  have hSub : (P.pairs.filter (· ⊆ e)).biUnion (fun p ↦ p ∩ M) ⊆ e ∩ M := by
    intro x hx
    rw [Finset.mem_biUnion] at hx
    obtain ⟨p, hp, hxp⟩ := hx
    rw [Finset.mem_filter] at hp
    rw [Finset.mem_inter] at hxp ⊢
    exact ⟨hp.2 hxp.1, hxp.2⟩
  have hDisj : (P.pairs.filter (· ⊆ e) : Set (Finset V)).PairwiseDisjoint (fun p ↦ p ∩ M) := by
    intro p hp q hq hpq
    have hpP := (Finset.mem_filter.mp hp).1
    have hqP := (Finset.mem_filter.mp hq).1
    exact (P.pairwiseDisjoint hpP hqP hpq).mono Finset.inter_subset_left Finset.inter_subset_left
  refine le_trans ?_ (Finset.card_le_card hSub)
  rw [Finset.card_biUnion hDisj]
  have hOne : (P.pairs.filter (· ⊆ e)).card ≤ ∑ p ∈ P.pairs with p ⊆ e, (p ∩ M).card := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun p hp ↦ Finset.card_pos.mpr (hM p (Finset.mem_filter.mp hp).1)
  exact hr.trans hOne

/-- **General Hales–Jewett $r$-Pair Full-Score Criterion**: if `P : Pairing G.board` places at least
`r` pairs inside every winning set $e \in \mathcal{F}$, then for every $s \le r$,
$\mathrm{SC}_2(\mathcal{G}, s) = \mathrm{SC}(\mathcal{G}, s) = |\mathcal{F}|$. -/
theorem pairingScore_eq_numWinningSets_of_pairs_subset (G : PositionalGame V) (P : Pairing G.board)
    {r s : ℕ} (hs : s ≤ r)
    (hCov : ∀ e ∈ G.winningSets, r ≤ (P.pairs.filter (· ⊆ e)).card) :
    G.pairingScore s = G.numWinningSets ∧ G.score s = G.numWinningSets := by
  have hLow : G.numWinningSets ≤ G.pairingScore s := by
    refine G.le_pairingScore_of_pairing s P fun M _ hM ↦ ?_
    have hAll : G.goodWinningSets s M = G.winningSets := by
      ext e
      simp only [mem_goodWinningSets, and_iff_left_iff_imp]
      intro he
      exact hs.trans (card_inter_ge_of_pairs_subset P hM (hCov e he))
    rw [terminalScore_def, hAll, numWinningSets_def]
  have hLe1 := G.obs_two_pairingScore_le s
  have hLe2 := G.score_le_numWinningSets s
  exact ⟨by omega, by omega⟩

/-- **General Hales–Jewett $r$-Pair Zero-Score Criterion**: in a $k$-uniform game, if
`P : Pairing G.board` places at least `r` pairs ($1 \le r \le k$) inside every winning set
$e \in \mathcal{F}$, then for every threshold $s$ with $k + 1 - r \le s \le k$,
$\mathrm{SC}(\mathcal{G}, s) = \mathrm{SC}_2(\mathcal{G}, s) = 0$. -/
theorem score_eq_zero_of_pairs_subset {G : PositionalGame V} {k r s : ℕ}
    (hUnif : G.IsUniform k) (P : Pairing G.board) (hks : k + 1 - r ≤ s) (hsk : s ≤ k)
    (hCov : ∀ e ∈ G.winningSets, r ≤ (P.pairs.filter (· ⊆ e)).card) :
    G.score s = 0 ∧ G.pairingScore s = 0 := by
  have hDualLe : k + 1 - s ≤ r := by omega
  have hDualFull : G.numWinningSets ≤ G.scoreBreakerFirst (k + 1 - s) := by
    refine le_trans ?_ (G.pairingScore_le_scoreBreakerFirst (k + 1 - s))
    exact (G.pairingScore_eq_numWinningSets_of_pairs_subset P hDualLe hCov).1.symm.le
  have hDualEq := G.obs_one_exact_duality hUnif (by omega : s ≤ k + 1)
  have hSc0 : G.score s = 0 := by omega
  have hP0 : G.pairingScore s = 0 := by
    have := G.obs_two_pairingScore_le s
    omega
  exact ⟨hSc0, hP0⟩

/-! ### Vertex-Disjoint Subgame Superadditivity (Tiling Lower Bounds) -/

/-- For any vertex `m : V` (whether `m ∈ rem` or `m ∉ rem`), removing `m` from `rem` and adding
`m` to Maker's set `M` never decreases `breakerScoreFrom`. -/
lemma breakerScoreFrom_le_breakerScoreFrom_erase_insert_any (G : PositionalGame V) (s : ℕ)
    (rem M : Finset V) (m : V) :
    G.breakerScoreFrom s rem M ≤ G.breakerScoreFrom s (rem.erase m) (insert m M) := by
  by_cases hm : m ∈ rem
  · exact G.breakerScoreFrom_le_breakerScoreFrom_erase_insert s rem hm M
  · rw [Finset.erase_eq_of_notMem hm]
    exact G.breakerScoreFrom_mono s rem (Finset.subset_insert m M)

/-- Terminal score superadditivity across subgames with pairwise disjoint winning-set families. -/
lemma sum_terminalScore_le_of_disjoint_winningSets {ι : Type*}
    (G : PositionalGame V) (I : Finset ι) (sub : ι → PositionalGame V) (s : ℕ) (M : Finset V)
    (hWin : ∀ i ∈ I, (sub i).winningSets ⊆ G.winningSets)
    (hWinDisj : (I : Set ι).PairwiseDisjoint (fun i ↦ (sub i).winningSets)) :
    ∑ i ∈ I, (sub i).terminalScore s M ≤ G.terminalScore s M := by
  classical
  have hSub : I.biUnion (fun i ↦ (sub i).goodWinningSets s M) ⊆ G.goodWinningSets s M := by
    intro e he
    rw [Finset.mem_biUnion] at he
    obtain ⟨i, hi, hei⟩ := he
    rw [mem_goodWinningSets] at hei ⊢
    exact ⟨hWin i hi hei.1, hei.2⟩
  have hDisj : (I : Set ι).PairwiseDisjoint (fun i ↦ (sub i).goodWinningSets s M) := by
    intro i hi j hj hij
    exact (hWinDisj hi hj hij).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  simp only [terminalScore_def]
  rw [← Finset.card_biUnion hDisj]
  exact Finset.card_le_card hSub

/-- Inductive superadditivity of `breakerScoreFrom` across subgames with pairwise disjoint
remaining boards and pairwise disjoint winning sets. -/
private lemma sum_breakerScoreFrom_le_of_disjoint_aux {ι : Type*}
    (G : PositionalGame V) (I : Finset ι) (sub : ι → PositionalGame V) (s : ℕ)
    (hWin : ∀ i ∈ I, (sub i).winningSets ⊆ G.winningSets)
    (hWinDisj : (I : Set ι).PairwiseDisjoint (fun i ↦ (sub i).winningSets)) :
    ∀ (k : ℕ) (rem M : Finset V) (remSub : ι → Finset V),
      rem.card = k →
      (∀ i ∈ I, remSub i ⊆ rem) →
      (I : Set ι).PairwiseDisjoint remSub →
      ∑ i ∈ I, (sub i).breakerScoreFrom s (remSub i) M ≤ G.breakerScoreFrom s rem M := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro rem M remSub hk hSub hDisj
    by_cases hne : rem.Nonempty
    · rw [G.breakerScoreFrom_of_nonempty s hne M]
      refine Finset.le_inf' hne _ fun b hb ↦ ?_
      have hStepWithMove : ∀ m ∈ rem.erase b,
          (∑ i ∈ I, (sub i).breakerScoreFrom s (((remSub i).erase b).erase m) (insert m M)) ≤
            G.makerScoreFrom s (rem.erase b) M := by
        intro m hm
        have hCardLt : ((rem.erase b).erase m).card < k := by
          have h1 := Finset.card_erase_lt_of_mem hm
          have h2 := Finset.card_erase_lt_of_mem hb
          omega
        have hSub' : ∀ i ∈ I, ((remSub i).erase b).erase m ⊆ (rem.erase b).erase m :=
          fun i hi ↦ Finset.erase_subset_erase m (Finset.erase_subset_erase b (hSub i hi))
        have hDisj' : (I : Set ι).PairwiseDisjoint (fun i ↦ ((remSub i).erase b).erase m) :=
          fun i hi j hj hij ↦ (hDisj hi hj hij).mono
            ((Finset.erase_subset m _).trans (Finset.erase_subset b _))
            ((Finset.erase_subset m _).trans (Finset.erase_subset b _))
        exact (ih _ hCardLt ((rem.erase b).erase m) (insert m M)
          (fun i ↦ ((remSub i).erase b).erase m) rfl hSub' hDisj').trans
          (G.breakerScoreFrom_erase_insert_le_makerScoreFrom s hm M)
      by_cases hAct : ∃ i₀ ∈ I, b ∈ remSub i₀ ∧ ((remSub i₀).erase b).Nonempty
      · obtain ⟨i₀, hi₀, hbi₀, hne₀⟩ := hAct
        have hStep₀ : (sub i₀).breakerScoreFrom s (remSub i₀) M ≤
            (sub i₀).makerScoreFrom s ((remSub i₀).erase b) M :=
          (sub i₀).breakerScoreFrom_le_makerScoreFrom_erase s hbi₀ M
        obtain ⟨m, hm₀, hSup₀⟩ := Finset.exists_mem_eq_sup' hne₀
          (fun u ↦ (sub i₀).breakerScoreFrom s (((remSub i₀).erase b).erase u) (insert u M))
        rw [(sub i₀).makerScoreFrom_of_nonempty s hne₀ M, hSup₀] at hStep₀
        have hmIn : m ∈ rem.erase b := Finset.erase_subset_erase b (hSub i₀ hi₀) hm₀
        refine le_trans (Finset.sum_le_sum fun i hi ↦ ?_) (hStepWithMove m hmIn)
        by_cases hii₀ : i = i₀
        · exact hii₀ ▸ hStep₀
        · have hbNot : b ∉ remSub i :=
            Finset.disjoint_left.mp (hDisj hi₀ hi (Ne.symm hii₀)) hbi₀
          rw [Finset.erase_eq_of_notMem hbNot]
          exact (sub i).breakerScoreFrom_le_breakerScoreFrom_erase_insert_any s (remSub i) M m
      · push Not at hAct
        have hEachErase : ∀ i ∈ I,
            (sub i).breakerScoreFrom s (remSub i) M ≤
              (sub i).breakerScoreFrom s ((remSub i).erase b) M := by
          intro i hi
          by_cases hbi : b ∈ remSub i
          · have hEmp : (remSub i).erase b = ∅ := hAct i hi hbi
            have hStep := (sub i).breakerScoreFrom_le_makerScoreFrom_erase s hbi M
            rw [hEmp, makerScoreFrom_empty] at hStep
            rwa [hEmp, breakerScoreFrom_empty]
          · rw [Finset.erase_eq_of_notMem hbi]
        by_cases hneEr : (rem.erase b).Nonempty
        · obtain ⟨m, hm⟩ := hneEr
          refine le_trans (Finset.sum_le_sum fun i hi ↦ ?_) (hStepWithMove m hm)
          exact (hEachErase i hi).trans
            ((sub i).breakerScoreFrom_le_breakerScoreFrom_erase_insert_any s
              ((remSub i).erase b) M m)
        · have hEmpEr : rem.erase b = ∅ := Finset.not_nonempty_iff_eq_empty.mp hneEr
          rw [hEmpEr, makerScoreFrom_empty]
          refine le_trans (Finset.sum_le_sum fun i hi ↦ ?_)
            (G.sum_terminalScore_le_of_disjoint_winningSets I sub s M hWin hWinDisj)
          have hSubEmp : (remSub i).erase b ⊆ ∅ :=
            hEmpEr ▸ Finset.erase_subset_erase b (hSub i hi)
          have hEmpI : (remSub i).erase b = ∅ := Finset.subset_empty.mp hSubEmp
          have h1 := hEachErase i hi
          rwa [hEmpI, breakerScoreFrom_empty] at h1
    · have hEmp : rem = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      rw [hEmp, breakerScoreFrom_empty]
      refine le_trans (Finset.sum_le_sum fun i hi ↦ ?_)
        (G.sum_terminalScore_le_of_disjoint_winningSets I sub s M hWin hWinDisj)
      have hEmpI : remSub i = ∅ := Finset.subset_empty.mp (hEmp ▸ hSub i hi)
      rw [hEmpI, breakerScoreFrom_empty]

/-- **Vertex-Disjoint Subgame Superadditivity for General Second-Player Strategies**: if `(sub i)`
($i \in I$) is a finite family of subgames of `G` with pairwise disjoint boards and pairwise
disjoint winning-set families, then Maker can play her optimal second-player strategy independently
on each component subgame to guarantee
$\sum_{i \in I} \mathrm{scoreBreakerFirst}(\mathrm{sub}_i, s) \le \mathrm{scoreBreakerFirst}(G, s)$.
-/
theorem le_scoreBreakerFirst_of_disjoint_subgames {ι : Type*}
    (G : PositionalGame V) (I : Finset ι) (sub : ι → PositionalGame V) (s : ℕ)
    (hBoard : ∀ i ∈ I, (sub i).board ⊆ G.board)
    (hBoardDisj : (I : Set ι).PairwiseDisjoint (fun i ↦ (sub i).board))
    (hWin : ∀ i ∈ I, (sub i).winningSets ⊆ G.winningSets)
    (hWinDisj : (I : Set ι).PairwiseDisjoint (fun i ↦ (sub i).winningSets)) :
    ∑ i ∈ I, (sub i).scoreBreakerFirst s ≤ G.scoreBreakerFirst s :=
  G.sum_breakerScoreFrom_le_of_disjoint_aux I sub s hWin hWinDisj
    G.board.card G.board ∅ (fun i ↦ (sub i).board) rfl hBoard hBoardDisj

/-- **Vertex-Disjoint Subgame Superadditivity for Pairing Strategies**: if `(sub i)` ($i \in I$) is
a finite family of subgames of `G` with pairwise disjoint boards and pairwise disjoint winning-set
families, and `P : ∀ i, Pairing (sub i).board` is a family of pairings on the component boards,
then their disjoint union forms a single pairing on `G.board` guaranteeing at least the sum of the
component guaranteed scores. -/
theorem sum_pairingGuaranteedScore_le_pairingScore {ι : Type*}
    (G : PositionalGame V) (I : Finset ι) (sub : ι → PositionalGame V) (s : ℕ)
    (P : ∀ i, Pairing (sub i).board)
    (hBoard : ∀ i ∈ I, (sub i).board ⊆ G.board)
    (hBoardDisj : (I : Set ι).PairwiseDisjoint (fun i ↦ (sub i).board))
    (hWin : ∀ i ∈ I, (sub i).winningSets ⊆ G.winningSets)
    (hWinDisj : (I : Set ι).PairwiseDisjoint (fun i ↦ (sub i).winningSets)) :
    ∑ i ∈ I, (sub i).pairingGuaranteedScore s (P i) ≤ G.pairingScore s := by
  classical
  let PUnion : Pairing G.board :=
    { pairs := I.biUnion (fun i ↦ (P i).pairs)
      subset_board := fun p hp ↦ by
        obtain ⟨i, hi, hpi⟩ := Finset.mem_biUnion.mp hp
        exact ((P i).subset_board p hpi).trans (hBoard i hi)
      card_eq_two := fun p hp ↦ by
        obtain ⟨i, _, hpi⟩ := Finset.mem_biUnion.mp hp
        exact (P i).card_eq_two p hpi
      pairwiseDisjoint := fun p hp q hq hpq ↦ by
        obtain ⟨i, hi, hpi⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hp)
        obtain ⟨j, hj, hqj⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hq)
        by_cases hij : i = j
        · subst hij
          exact (P i).pairwiseDisjoint hpi hqj hpq
        · exact (hBoardDisj hi hj hij).mono
            ((P i).subset_board p hpi) ((P j).subset_board q hqj) }
  refine G.le_pairingScore_of_pairing s PUnion fun M _ hM ↦ ?_
  refine le_trans (Finset.sum_le_sum fun i hi ↦ ?_)
    (G.sum_terminalScore_le_of_disjoint_winningSets I sub s M hWin hWinDisj)
  refine (sub i).pairingGuaranteedScore_le_terminalScore s (P i) fun p hpi ↦ ?_
  exact hM p (Finset.mem_biUnion.mpr ⟨i, hi, hpi⟩)

end PositionalGame

end PairingStrategies

end Papers.arxiv_2603_05007
