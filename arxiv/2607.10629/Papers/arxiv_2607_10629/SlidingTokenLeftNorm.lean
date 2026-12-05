module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziad Ismaili Alaoui, "Independent Set
   Reconfiguration via Dilworth Decompositions", arXiv:2607.10629 (v2),
   https://arxiv.org/abs/2607.10629v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_10629.SlidingToken

/-!
# Sliding Token Order Indexing, Weight-Improvement Witnesses, and Left-Normalisation

This module formalizes the token-order indexing API, weight-rank characterizations, Lemma 10
(`lem:weight-improvement`), leftmost destination selectors, and two-chain left-normalisation from
Section 4 ("On Sliding Token") of Ziad Ismaili Alaoui, *Independent Set Reconfiguration via
Dilworth Decompositions* (`arXiv:2607.10629v2`), in Lean with standard Lean axioms:

1. **Canonical token indexing `tokenAt`**:
   The $m$-th token `D.tokenAt I m hm` ($0 \le m < |I|$) in the no-overtaking linear token order
   $a_1, \ldots, a_{|A|}, b_{|B|}, \ldots, b_1$, its chain membership predicates ($m < \nabla_I(A)$
   for chain $A$ and $m \ge \nabla_I(A)$ for chain $B$), identification of the rightmost token
   $r_A(I)$ of $A$ with index $\nabla_I(A) - 1$ and the rightmost token $r_B(I)$ of $B$ with index
   $\nabla_I(A)$, and explicit update laws under single-token slides.
2. **Weight-rank characterizations, rank potential $\Phi(I)$, and Lemma 10**:
   Chain-wise characterizations of `weightRank u ≤ weightRank v` and `weightRank u < weightRank v`,
   the additive rank potential $\Phi(I) = \sum_{v \in I} \mathrm{weightRank}(v) \le |I| \cdot |V|$,
   and Lemma 10 (`st.tex:102`, `exists_token_improvement_of_configWeight_lt`).
3. **Leftmost reachable destinations and two-chain left-normalisation**:
   Leftmost destination selectors `leftmostA` ($\min_{\preceq_A}(M \cap A)$) and `leftmostB`
   ($\min_{\preceq_B}(M \cap B)$), single-chain left-normalisation steps `leftNormaliseChainA` and
   `leftNormaliseChainB`, and iterated two-chain left-normalisation `leftNormaliseST`, reaching a
   simultaneous fixed point of both chains while preserving independence, cardinality, and chain
   token counts.

## Source correspondence

- `st.tex:3-7` — single-token reachable set $M_I(v)$, rightmost occupied vertices, and two-chain
  left-normalisation $L(I)$ (`leftNormaliseST`).
- `st.tex:42` — natural linear token order $a_1, \ldots, a_{|A|}, b_{|B|}, \ldots, b_1$ without
  overtaking (`tokenAt`).
- `st.tex:102` — Lemma 10 (`\label{lem:weight-improvement}`,
  `exists_token_improvement_of_configWeight_lt`).
- `st.tex:132` — additive rank potential $\Phi(S) = \sum_{v \in S} \rho(v)$ (`rankPotential`).
-/

@[expose] public section

namespace Papers.arxiv_2607_10629

variable {V : Type*}

/-- On any loopless simple graph `G`, neighborhood domination $u \preceq v$
($\Gamma(u) \subseteq \Gamma[v]$) implies strict neighborhood domination $u \prec v$
($\Gamma(u) \subset \Gamma[v]$). -/
theorem Dominates.strictlyDominates {G : SimpleGraph V} {u v : V}
    (hdom : Dominates G u v) : StrictlyDominates G u v := by
  rw [strictlyDominates_iff]
  refine ⟨hdom, fun hsub ↦ ?_⟩
  have hvu : G.Adj u v := hsub (Set.mem_insert v (G.neighborSet v))
  have huu : G.Adj u u := hsub (Set.mem_insert_of_mem v hvu.symm)
  exact G.loopless.irrefl u huu

namespace Dilworth2Decomposition

variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} (D : Dilworth2Decomposition G)

/-! ### 1. Chain Order Helpers and Canonical Token Indexing `tokenAt` -/

theorem ne_of_ltA {u v : V} (h : D.ltA u v) : u ≠ v :=
  fun heq ↦ Nat.lt_irrefl _ (heq ▸ h)

theorem ne_of_ltB {u v : V} (h : D.ltB u v) : u ≠ v :=
  fun heq ↦ Nat.lt_irrefl _ (heq ▸ h)

theorem leA_of_ltA {u v : V} (h : D.ltA u v) : D.leA u v :=
  Nat.le_of_lt h

theorem leB_of_ltB {u v : V} (h : D.ltB u v) : D.leB u v :=
  Nat.le_of_lt h

theorem leA_refl (u : V) : D.leA u u := le_refl _

theorem leB_refl (u : V) : D.leB u u := le_refl _

theorem leA_trans {u v w : V} (huv : D.leA u v) (hvw : D.leA v w) : D.leA u w :=
  le_trans huv hvw

theorem leB_trans {u v w : V} (huv : D.leB u v) (hvw : D.leB v w) : D.leB u w :=
  le_trans huv hvw

theorem leA_antisymm {u v : V} (hu : u ∈ D.setA) (hv : v ∈ D.setA)
    (huv : D.leA u v) (hvu : D.leA v u) : u = v :=
  (D.indexA_inj hu hv).mp (le_antisymm huv hvu)

theorem leB_antisymm {u v : V} (hu : u ∈ D.setB) (hv : v ∈ D.setB)
    (huv : D.leB u v) (hvu : D.leB v u) : u = v :=
  (D.indexB_inj hu hv).mp (le_antisymm huv hvu)

theorem strictlyDominates_of_ltA {u v : V} (hu : u ∈ D.setA) (hv : v ∈ D.setA) (h : D.ltA u v) :
    StrictlyDominates G u v :=
  (D.dominates_of_leA hu hv (D.leA_of_ltA h)).strictlyDominates

theorem strictlyDominates_of_ltB {u v : V} (hu : u ∈ D.setB) (hv : v ∈ D.setB) (h : D.ltB u v) :
    StrictlyDominates G u v :=
  (D.dominates_of_leB hu hv (D.leB_of_ltB h)).strictlyDominates

theorem countA_le_card (I : Finset V) : D.countA I ≤ I.card := by
  rw [← D.countA_add_countB I]
  exact Nat.le_add_right _ _

/-- The vertex occupied by the $m$-th token ($0 \le m < |I|$) of configuration `I` in the
no-overtaking linear token order $a_1, \ldots, a_{|A|}, b_{|B|}, \ldots, b_1$. -/
def tokenAt (I : Finset V) (m : ℕ) (hm : m < I.card) : V :=
  (D.sortedTokens I)[m]'(by rw [D.length_sortedTokens]; exact hm)

theorem tokenAt_def (I : Finset V) (m : ℕ) (hm : m < I.card) :
    D.tokenAt I m hm = (D.sortedTokens I)[m]'(by rw [D.length_sortedTokens]; exact hm) := rfl

theorem tokenAt_mem {I : Finset V} {m : ℕ} (hm : m < I.card) :
    D.tokenAt I m hm ∈ I :=
  D.getElem_sortedTokens_mem hm

theorem tokenAt_mem_setA_iff {I : Finset V} {m : ℕ} (hm : m < I.card) :
    D.tokenAt I m hm ∈ D.setA ↔ m < D.countA I :=
  D.getElem_sortedTokens_mem_setA_iff hm

theorem tokenAt_mem_setB_iff {I : Finset V} {m : ℕ} (hm : m < I.card) :
    D.tokenAt I m hm ∈ D.setB ↔ D.countA I ≤ m :=
  D.getElem_sortedTokens_mem_setB_iff hm

theorem tokenAt_inj {I : Finset V} {m₁ m₂ : ℕ} (hm₁ : m₁ < I.card) (hm₂ : m₂ < I.card) :
    D.tokenAt I m₁ hm₁ = D.tokenAt I m₂ hm₂ ↔ m₁ = m₂ :=
  (D.nodup_sortedTokens I).getElem_inj_iff

theorem mem_iff_exists_tokenAt {I : Finset V} {v : V} :
    v ∈ I ↔ ∃ (m : ℕ) (hm : m < I.card), D.tokenAt I m hm = v := by
  rw [← D.mem_sortedTokens, List.mem_iff_getElem]
  constructor
  · rintro ⟨m, hm, rfl⟩
    exact ⟨m, by rwa [← D.length_sortedTokens], rfl⟩
  · rintro ⟨m, hm, rfl⟩
    exact ⟨m, by rwa [D.length_sortedTokens], rfl⟩

theorem eq_of_forall_tokenAt_eq {I J : Finset V} (hcard : I.card = J.card)
    (h : ∀ (m : ℕ) (hm : m < I.card), D.tokenAt I m hm = D.tokenAt J m (hcard ▸ hm)) :
    I = J := by
  rw [← D.sortedTokens_eq_iff]
  refine List.ext_getElem (by simp [hcard]) (fun m hmI hmJ ↦ ?_)
  have hm : m < I.card := by rwa [← D.length_sortedTokens]
  exact h m hm

/-- When `0 < D.countA I`, the token at index `D.countA I - 1` is the unique rightmost token
$r_A(I)$ of chain $A$. -/
theorem isRightmostA_tokenAt {I : Finset V} (hA : 0 < D.countA I) :
    D.IsRightmostA I
      (D.tokenAt I (D.countA I - 1)
        (lt_of_lt_of_le (Nat.sub_lt hA Nat.one_pos) (D.countA_le_card I))) := by
  set m := D.countA I - 1
  have hm : m < I.card := lt_of_lt_of_le (Nat.sub_lt hA Nat.one_pos) (D.countA_le_card I)
  have hm_ltA : m < D.countA I := Nat.sub_lt hA Nat.one_pos
  have huI : D.tokenAt I m hm ∈ I := D.tokenAt_mem hm
  have huA : D.tokenAt I m hm ∈ D.setA := (D.tokenAt_mem_setA_iff hm).mpr hm_ltA
  rw [isRightmostA_iff]
  refine ⟨Finset.mem_inter.mpr ⟨huI, huA⟩, fun w hw ↦ ?_⟩
  have hw_mem : w ∈ D.sortedTokensA I := D.mem_sortedTokensA.mpr hw
  rcases List.mem_iff_getElem.mp hw_mem with ⟨i, hi, rfl⟩
  have hi_ltA : i < D.countA I := by rwa [← D.length_sortedTokensA]
  have hm_lenA : m < (D.sortedTokensA I).length := by rwa [D.length_sortedTokensA]
  have hget_m : D.tokenAt I m hm = (D.sortedTokensA I)[m]'hm_lenA := by
    rw [tokenAt_def]
    have hsplit : (D.sortedTokens I)[m]'(by rw [D.length_sortedTokens]; exact hm) =
        (D.sortedTokensA I ++ D.sortedTokensBRev I)[m]'(by
          rw [← D.sortedTokens_eq_append, D.length_sortedTokens]; exact hm) := by
      congr 1; exact D.sortedTokens_eq_append I
    rw [hsplit, List.getElem_append_left hm_lenA]
  rw [hget_m]
  have him : i ≤ m := by omega
  rcases eq_or_lt_of_le him with rfl | hlt
  · exact D.leA_refl _
  · exact D.leA_of_ltA (List.pairwise_iff_getElem.mp (D.pairwise_sortedTokensA I) i m
      hi hm_lenA hlt)

/-- When `D.countA I < I.card`, the token at index `D.countA I` is the unique rightmost token
$r_B(I)$ of chain $B$. -/
theorem isRightmostB_tokenAt {I : Finset V} (hB : D.countA I < I.card) :
    D.IsRightmostB I (D.tokenAt I (D.countA I) hB) := by
  set m := D.countA I
  have huI : D.tokenAt I m hB ∈ I := D.tokenAt_mem hB
  have huB : D.tokenAt I m hB ∈ D.setB := (D.tokenAt_mem_setB_iff hB).mpr (le_refl m)
  rw [isRightmostB_iff]
  refine ⟨Finset.mem_inter.mpr ⟨huI, huB⟩, fun w hw ↦ ?_⟩
  have hw_mem : w ∈ D.sortedTokensBRev I := D.mem_sortedTokensBRev.mpr hw
  rcases List.mem_iff_getElem.mp hw_mem with ⟨i, hi, rfl⟩
  have h0 : 0 < (D.sortedTokensBRev I).length := lt_of_le_of_lt (Nat.zero_le i) hi
  have hget_m : D.tokenAt I m hB = (D.sortedTokensBRev I)[0]'h0 := by
    rw [tokenAt_def]
    have hsplit : (D.sortedTokens I)[m]'(by rw [D.length_sortedTokens]; exact hB) =
        (D.sortedTokensA I ++ D.sortedTokensBRev I)[m]'(by
          rw [← D.sortedTokens_eq_append, D.length_sortedTokens]; exact hB) := by
      congr 1; exact D.sortedTokens_eq_append I
    have hleA : (D.sortedTokensA I).length ≤ m := by simp [m]
    rw [hsplit, List.getElem_append_right hleA]
    congr 1
    simp [m]
  rw [hget_m]
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · exact D.leB_refl _
  · exact D.leB_of_ltB (List.pairwise_iff_getElem.mp (D.pairwise_sortedTokensBRev I) 0 i
      h0 hi hpos)

/-- Replacing the $m$-th token `D.tokenAt I m hm` with a reachable destination
$v \in M_I(D.\mathrm{tokenAt}\, I\, m\, hm)$ updates `D.sortedTokens` by setting index $m$ to
$v$. -/
theorem sortedTokens_insert_erase_tokenAt {I : Finset V} {m : ℕ} (hm : m < I.card) {v : V}
    (hv : v ∈ reachableDestST G I (D.tokenAt I m hm)) :
    D.sortedTokens (insert v (I.erase (D.tokenAt I m hm))) =
      (D.sortedTokens I).set m v := by
  rcases D.sortedTokens_insert_erase_of_mem_reachableDestST hv with ⟨m', hm', hget, hset⟩
  have hmm' : m' = m := (D.tokenAt_inj hm' hm).mp hget
  subst hmm'
  exact hset

theorem tokenAt_congr {I₁ I₂ : Finset V} (hI : I₁ = I₂) {m₁ m₂ : ℕ} (hm : m₁ = m₂)
    (h₁ : m₁ < I₁.card) (h₂ : m₂ < I₂.card) :
    D.tokenAt I₁ m₁ h₁ = D.tokenAt I₂ m₂ h₂ := by
  subst hI hm; rfl

theorem tokenAt_insert_erase_self {I : Finset V} {m : ℕ} (hm : m < I.card) {v : V}
    (hv : v ∈ reachableDestST G I (D.tokenAt I m hm))
    (hm' : m < (insert v (I.erase (D.tokenAt I m hm))).card) :
    D.tokenAt (insert v (I.erase (D.tokenAt I m hm))) m hm' = v := by
  rw [tokenAt_def]
  simp [D.sortedTokens_insert_erase_tokenAt hm hv]

theorem tokenAt_insert_erase_ne {I : Finset V} {m i : ℕ} (hm : m < I.card) (hi : i < I.card)
    (hne : i ≠ m) {v : V} (hv : v ∈ reachableDestST G I (D.tokenAt I m hm))
    (hi' : i < (insert v (I.erase (D.tokenAt I m hm))).card) :
    D.tokenAt (insert v (I.erase (D.tokenAt I m hm))) i hi' = D.tokenAt I i hi := by
  rw [tokenAt_def]
  simp only [D.sortedTokens_insert_erase_tokenAt hm hv, List.getElem_set_ne hne.symm]
  rfl

theorem countA_insert_erase_of_mem_setA_of_mem_setA {I : Finset V} {u v : V}
    (huI : u ∈ I) (huA : u ∈ D.setA) (hv : v ∉ I.erase u) (hvA : v ∈ D.setA) :
    D.countA (insert v (I.erase u)) = D.countA I := by
  rw [countA_def, countA_def]
  have hset : insert v (I.erase u) ∩ D.setA = insert v ((I ∩ D.setA).erase u) := by
    ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim Or.inl (fun ⟨hxu, hxI⟩ ↦ Or.inr ⟨hxu, hxI, h2⟩),
      fun h ↦ h.elim (fun hxv ↦ ⟨Or.inl hxv, hxv ▸ hvA⟩)
        (fun ⟨hxu, hxI, hxA⟩ ↦ ⟨Or.inr ⟨hxu, hxI⟩, hxA⟩)⟩
  have hv_not : v ∉ (I ∩ D.setA).erase u := by
    intro hmem
    rcases Finset.mem_erase.mp hmem with ⟨hvu, hv_inter⟩
    exact hv (Finset.mem_erase.mpr ⟨hvu, (Finset.mem_inter.mp hv_inter).1⟩)
  rw [hset, Finset.card_insert_of_notMem hv_not,
    Finset.card_erase_add_one (Finset.mem_inter.mpr ⟨huI, huA⟩)]

theorem countA_insert_erase_of_mem_setA_of_mem_setB {I : Finset V} {u v : V}
    (huI : u ∈ I) (huA : u ∈ D.setA) (hvB : v ∈ D.setB) :
    D.countA (insert v (I.erase u)) = D.countA I - 1 := by
  rw [countA_def, countA_def]
  have hv_notA := D.not_mem_setA_of_mem_setB hvB
  have hset : insert v (I.erase u) ∩ D.setA = (I ∩ D.setA).erase u := by
    ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim (fun hxv ↦ (hv_notA (hxv ▸ h2)).elim)
      (fun ⟨hxu, hxI⟩ ↦ ⟨hxu, hxI, h2⟩),
      fun ⟨hxu, hxI, hxA⟩ ↦ ⟨Or.inr ⟨hxu, hxI⟩, hxA⟩⟩
  rw [hset, Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨huI, huA⟩)]

theorem countA_insert_erase_of_mem_setB_of_mem_setB {I : Finset V} {u v : V}
    (huB : u ∈ D.setB) (hvB : v ∈ D.setB) :
    D.countA (insert v (I.erase u)) = D.countA I := by
  rw [countA_def, countA_def]
  have hu_notA := D.not_mem_setA_of_mem_setB huB
  have hv_notA := D.not_mem_setA_of_mem_setB hvB
  have hset : insert v (I.erase u) ∩ D.setA = I ∩ D.setA := by
    ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim (fun hxv ↦ (hv_notA (hxv ▸ h2)).elim)
      (fun ⟨_, hxI⟩ ↦ ⟨hxI, h2⟩),
      fun ⟨hxI, hxA⟩ ↦ ⟨Or.inr ⟨fun hxu ↦ hu_notA (hxu ▸ hxA), hxI⟩, hxA⟩⟩
  rw [hset]

theorem countA_insert_erase_of_mem_setB_of_mem_setA {I : Finset V} {u v : V}
    (huB : u ∈ D.setB) (hv : v ∉ I.erase u) (hvA : v ∈ D.setA) :
    D.countA (insert v (I.erase u)) = D.countA I + 1 := by
  rw [countA_def, countA_def]
  have hu_notA := D.not_mem_setA_of_mem_setB huB
  have hset : insert v (I.erase u) ∩ D.setA = insert v (I ∩ D.setA) := by
    ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim Or.inl (fun ⟨_, hxI⟩ ↦ Or.inr ⟨hxI, h2⟩),
      fun h ↦ h.elim (fun hxv ↦ ⟨Or.inl hxv, hxv ▸ hvA⟩)
        (fun ⟨hxI, hxA⟩ ↦ ⟨Or.inr ⟨fun hxu ↦ hu_notA (hxu ▸ hxA), hxI⟩, hxA⟩)⟩
  have hv_not : v ∉ I ∩ D.setA := by
    intro hmem
    have hvI : v ∈ I := (Finset.mem_inter.mp hmem).1
    have hvu : v ≠ u := fun h ↦ hu_notA (h ▸ hvA)
    exact hv (Finset.mem_erase.mpr ⟨hvu, hvI⟩)
  rw [hset, Finset.card_insert_of_notMem hv_not]

/-! ### 2. Weight-Rank Characterizations, Rank Potential, and Lemma 10 -/

/-- Chain-wise characterization of non-decreasing weight rank `D.weightRank u ≤ D.weightRank v`:
if $u \in A$, then $v \in A$ and $v \preceq_A u$; if $u \in B$, then either $v \in A$, or
$v \in B$ and $v \preceq_B u$. -/
theorem weightRank_le_iff_cases {u v : V} :
    D.weightRank u ≤ D.weightRank v ↔
      (u ∈ D.setA → v ∈ D.setA ∧ D.leA v u) ∧
      (u ∈ D.setB → v ∈ D.setA ∨ (v ∈ D.setB ∧ D.leB v u)) := by
  rcases D.mem_setA_or_mem_setB u with huA | huB <;>
    rcases D.mem_setA_or_mem_setB v with hvA | hvB
  · have hu_notB := D.not_mem_setB_of_mem_setA huA
    have hu_lt := D.indexA_lt_length huA
    have hv_lt := D.indexA_lt_length hvA
    have hsum := D.card_setA_add_card_setB
    simp only [huA, hvA, hu_notB, D.weightRank_of_mem_setA huA, D.weightRank_of_mem_setA hvA,
      leA_iff, true_implies, true_and, IsEmpty.forall_iff, and_true]
    omega
  · have hu_notB := D.not_mem_setB_of_mem_setA huA
    have hv_notA := D.not_mem_setA_of_mem_setB hvB
    have hlt := D.weightRank_lt_of_mem_setB_of_mem_setA hvB huA
    simp only [huA, hv_notA, hu_notB, true_implies, false_and, IsEmpty.forall_iff, and_true,
      iff_false, not_le]
    exact hlt
  · have hu_notA := D.not_mem_setA_of_mem_setB huB
    have hlt := D.weightRank_lt_of_mem_setB_of_mem_setA huB hvA
    simp only [hu_notA, huB, hvA, IsEmpty.forall_iff, true_implies, true_or, and_self, iff_true]
    exact le_of_lt hlt
  · have hu_notA := D.not_mem_setA_of_mem_setB huB
    have hv_notA := D.not_mem_setA_of_mem_setB hvB
    have hu_lt := D.indexB_lt_length huB
    have hv_lt := D.indexB_lt_length hvB
    simp only [hu_notA, huB, hv_notA, hvB, D.weightRank_of_mem_setB huB,
      D.weightRank_of_mem_setB hvB, leB_iff, IsEmpty.forall_iff, true_implies, false_or, true_and]
    omega

/-- Chain-wise characterization of strictly increasing weight rank
`D.weightRank u < D.weightRank v`: either $u, v \in A$ with $v \prec_A u$, or $u, v \in B$ with
$v \prec_B u$, or $u \in B$ and $v \in A$. -/
theorem weightRank_lt_iff_cases {u v : V} :
    D.weightRank u < D.weightRank v ↔
      (u ∈ D.setA ∧ v ∈ D.setA ∧ D.ltA v u) ∨
      (u ∈ D.setB ∧ v ∈ D.setB ∧ D.ltB v u) ∨
      (u ∈ D.setB ∧ v ∈ D.setA) := by
  rcases D.mem_setA_or_mem_setB u with huA | huB <;>
    rcases D.mem_setA_or_mem_setB v with hvA | hvB
  · have hu_notB := D.not_mem_setB_of_mem_setA huA
    have hu_lt := D.indexA_lt_length huA
    have hv_lt := D.indexA_lt_length hvA
    have hsum := D.card_setA_add_card_setB
    simp only [huA, hvA, hu_notB, D.weightRank_of_mem_setA huA, D.weightRank_of_mem_setA hvA,
      ltA_iff, true_and, false_and, or_false]
    omega
  · have hu_notB := D.not_mem_setB_of_mem_setA huA
    have hv_notA := D.not_mem_setA_of_mem_setB hvB
    have hlt := D.weightRank_lt_of_mem_setB_of_mem_setA hvB huA
    simp only [huA, hv_notA, hu_notB, true_and, false_and, or_self, iff_false, not_lt]
    exact le_of_lt hlt
  · have hu_notA := D.not_mem_setA_of_mem_setB huB
    have hv_notB := D.not_mem_setB_of_mem_setA hvA
    have hlt := D.weightRank_lt_of_mem_setB_of_mem_setA huB hvA
    simp only [hu_notA, huB, hvA, hv_notB, false_and, true_and, or_true, iff_true]
    exact hlt
  · have hu_notA := D.not_mem_setA_of_mem_setB huB
    have hv_notA := D.not_mem_setA_of_mem_setB hvB
    have hu_lt := D.indexB_lt_length huB
    have hv_lt := D.indexB_lt_length hvB
    simp only [hu_notA, huB, hv_notA, hvB, D.weightRank_of_mem_setB huB,
      D.weightRank_of_mem_setB hvB, ltB_iff, false_and, true_and, false_or, or_false]
    omega

/-- The additive weight-rank potential $\Phi(I) = \sum_{v \in I} \mathrm{weightRank}(v)$, which is
bounded above by $|I| \cdot |V|$ and increases by at least $1$ on every non-terminal pass. -/
def rankPotential (I : Finset V) : ℕ := ∑ v ∈ I, D.weightRank v

theorem rankPotential_def (I : Finset V) : D.rankPotential I = ∑ v ∈ I, D.weightRank v := rfl

theorem rankPotential_le_card_mul_card_univ (I : Finset V) :
    D.rankPotential I ≤ I.card * Fintype.card V := by
  calc ∑ v ∈ I, D.weightRank v ≤ ∑ _v ∈ I, Fintype.card V :=
      Finset.sum_le_sum (fun v _ ↦ D.weightRank_le_card_univ v)
    _ = I.card * Fintype.card V := by simp

/-- For any configuration `I` and function `f : V → ℕ`, the sum $\sum_{v \in I} f(v)$ equals the
sum over token indices $m \in \mathrm{Fin}\, |I|$ of $f(D.\mathrm{tokenAt}\, I\, m.1\, m.2)$. -/
theorem sum_eq_sum_fin_tokenAt (I : Finset V) (f : V → ℕ) :
    ∑ v ∈ I, f v = ∑ m : Fin I.card, f (D.tokenAt I m.1 m.2) := by
  symm
  refine Finset.sum_bij (fun (m : Fin I.card) _ ↦ D.tokenAt I m.1 m.2)
    (fun m _ ↦ D.tokenAt_mem m.2)
    (fun m₁ _ m₂ _ h ↦ Fin.ext ((D.tokenAt_inj m₁.2 m₂.2).mp h))
    (fun v hv ↦ ?_) (fun _ _ ↦ rfl)
  rcases D.mem_iff_exists_tokenAt.mp hv with ⟨m, hm, rfl⟩
  exact ⟨⟨m, hm⟩, Finset.mem_univ _, rfl⟩

theorem configWeight_le_of_forall_weightRank_le {I J : Finset V} (hcard : I.card = J.card)
    (hle : ∀ (m : ℕ) (hm : m < I.card),
      D.weightRank (D.tokenAt I m hm) ≤ D.weightRank (D.tokenAt J m (hcard ▸ hm))) :
    D.configWeight I ≤ D.configWeight J := by
  rw [configWeight_def, configWeight_def, D.sum_eq_sum_fin_tokenAt I,
    D.sum_eq_sum_fin_tokenAt J]
  have heq : ∑ m : Fin J.card, D.vertexWeight (D.tokenAt J m.1 m.2) =
      ∑ m : Fin I.card, D.vertexWeight (D.tokenAt J m.1 (hcard ▸ m.2)) :=
    Fintype.sum_equiv (finCongr hcard.symm) _ _ (fun _ ↦ rfl)
  rw [heq]
  exact Finset.sum_le_sum (fun m _ ↦ D.vertexWeight_le_iff.mpr (hle m.1 m.2))

theorem rankPotential_le_of_forall_weightRank_le {I J : Finset V} (hcard : I.card = J.card)
    (hle : ∀ (m : ℕ) (hm : m < I.card),
      D.weightRank (D.tokenAt I m hm) ≤ D.weightRank (D.tokenAt J m (hcard ▸ hm))) :
    D.rankPotential I ≤ D.rankPotential J := by
  rw [rankPotential_def, rankPotential_def, D.sum_eq_sum_fin_tokenAt I,
    D.sum_eq_sum_fin_tokenAt J]
  have heq : ∑ m : Fin J.card, D.weightRank (D.tokenAt J m.1 m.2) =
      ∑ m : Fin I.card, D.weightRank (D.tokenAt J m.1 (hcard ▸ m.2)) :=
    Fintype.sum_equiv (finCongr hcard.symm) _ _ (fun _ ↦ rfl)
  rw [heq]
  exact Finset.sum_le_sum (fun m _ ↦ hle m.1 m.2)

theorem exists_weightRank_lt_of_forall_weightRank_le_of_ne {I J : Finset V}
    (hcard : I.card = J.card) (hne : I ≠ J)
    (hle : ∀ (m : ℕ) (hm : m < I.card),
      D.weightRank (D.tokenAt I m hm) ≤ D.weightRank (D.tokenAt J m (hcard ▸ hm))) :
    ∃ (m : ℕ) (hm : m < I.card),
      D.weightRank (D.tokenAt I m hm) < D.weightRank (D.tokenAt J m (hcard ▸ hm)) := by
  by_contra hnot
  push Not at hnot
  apply hne
  exact D.eq_of_forall_tokenAt_eq hcard
    (fun m hm ↦ D.weightRank_inj (le_antisymm (hle m hm) (hnot m hm)))

theorem rankPotential_lt_of_forall_weightRank_le_of_ne {I J : Finset V}
    (hcard : I.card = J.card) (hne : I ≠ J)
    (hle : ∀ (m : ℕ) (hm : m < I.card),
      D.weightRank (D.tokenAt I m hm) ≤ D.weightRank (D.tokenAt J m (hcard ▸ hm))) :
    D.rankPotential I < D.rankPotential J := by
  rcases D.exists_weightRank_lt_of_forall_weightRank_le_of_ne hcard hne hle with ⟨m₀, hm₀, hlt₀⟩
  rw [rankPotential_def, rankPotential_def, D.sum_eq_sum_fin_tokenAt I,
    D.sum_eq_sum_fin_tokenAt J]
  have heq : ∑ m : Fin J.card, D.weightRank (D.tokenAt J m.1 m.2) =
      ∑ m : Fin I.card, D.weightRank (D.tokenAt J m.1 (hcard ▸ m.2)) :=
    Fintype.sum_equiv (finCongr hcard.symm) _ _ (fun _ ↦ rfl)
  rw [heq]
  exact Finset.sum_lt_sum (fun m _ ↦ hle m.1 m.2) ⟨⟨m₀, hm₀⟩, Finset.mem_univ _, hlt₀⟩

theorem configWeight_lt_of_forall_weightRank_le_of_ne {I J : Finset V}
    (hcard : I.card = J.card) (hne : I ≠ J)
    (hle : ∀ (m : ℕ) (hm : m < I.card),
      D.weightRank (D.tokenAt I m hm) ≤ D.weightRank (D.tokenAt J m (hcard ▸ hm))) :
    D.configWeight I < D.configWeight J :=
  lt_of_le_of_ne (D.configWeight_le_of_forall_weightRank_le hcard hle)
    (fun heq ↦ hne (D.configWeight_inj heq))

/-- If $W(J) > W(I)$ for two configurations $I, J$ of the same cardinality, there exists a token
index $m < |I|$ whose position $v$ in $I$ and $u$ in $J$ satisfy $w(u) > w(v)$
(`D.weightRank v < D.weightRank u`). -/
theorem exists_weightRank_lt_of_configWeight_lt {I J : Finset V} (hcard : I.card = J.card)
    (hlt : D.configWeight I < D.configWeight J) :
    ∃ (m : ℕ) (hm : m < I.card),
      D.weightRank (D.tokenAt I m hm) < D.weightRank (D.tokenAt J m (hcard ▸ hm)) := by
  by_contra hnot
  push Not at hnot
  have hle : D.configWeight J ≤ D.configWeight I :=
    D.configWeight_le_of_forall_weightRank_le hcard.symm
      (fun m hm ↦ hnot m (hcard.symm ▸ hm))
  omega

/-- **Weight-Improvement Witness Lemma (`lem:weight-improvement`)**:
Let $I$ and $J$ be configurations of the same cardinality with $W(J) > W(I)$. Then there exists a
token index $m < |I|$ occupying $v = D.\mathrm{tokenAt}\, I\, m\, hm$ in $I$ and
$u = D.\mathrm{tokenAt}\, J\, m\, (hcard \triangleright hm)$ in $J$ such that at least one of the
following holds:
1. $u$ and $v$ lie in the same chain $X \in \{A, B\}$ with $u \prec v$ (both in chain order and in
   strict neighborhood domination $\Gamma(u) \subset \Gamma[v]$), or
2. $v \in B$ and $u \in A$. -/
theorem exists_token_improvement_of_configWeight_lt {I J : Finset V} (hcard : I.card = J.card)
    (hlt : D.configWeight I < D.configWeight J) :
    ∃ (m : ℕ) (hm : m < I.card),
      ((D.tokenAt I m hm ∈ D.setA ∧ D.tokenAt J m (hcard ▸ hm) ∈ D.setA ∧
          D.ltA (D.tokenAt J m (hcard ▸ hm)) (D.tokenAt I m hm) ∧
          StrictlyDominates G (D.tokenAt J m (hcard ▸ hm)) (D.tokenAt I m hm)) ∨
        (D.tokenAt I m hm ∈ D.setB ∧ D.tokenAt J m (hcard ▸ hm) ∈ D.setB ∧
          D.ltB (D.tokenAt J m (hcard ▸ hm)) (D.tokenAt I m hm) ∧
          StrictlyDominates G (D.tokenAt J m (hcard ▸ hm)) (D.tokenAt I m hm))) ∨
      (D.tokenAt I m hm ∈ D.setB ∧ D.tokenAt J m (hcard ▸ hm) ∈ D.setA) := by
  rcases D.exists_weightRank_lt_of_configWeight_lt hcard hlt with ⟨m, hm, hwr⟩
  refine ⟨m, hm, ?_⟩
  rcases D.weightRank_lt_iff_cases.mp hwr with ⟨hvA, huA, hltA⟩ | ⟨hvB, huB, hltB⟩ | ⟨hvB, huA⟩
  · exact Or.inl (Or.inl ⟨hvA, huA, hltA, D.strictlyDominates_of_ltA huA hvA hltA⟩)
  · exact Or.inl (Or.inr ⟨hvB, huB, hltB, D.strictlyDominates_of_ltB huB hvB hltB⟩)
  · exact Or.inr ⟨hvB, huA⟩

/-! ### 3. Leftmost Destinations in a Chain and Two-Chain Left-Normalisation -/

/-- The vertices of `M` in chain $B$, sorted left-to-right ($b_1 \prec \cdots \prec b_{|B|}$). -/
def sortedTokensB (M : Finset V) : List V := D.chainB.filter (· ∈ M)

@[simp] theorem mem_sortedTokensB {M : Finset V} {v : V} :
    v ∈ D.sortedTokensB M ↔ v ∈ D.tokensB M := by
  simp [sortedTokensB, tokensB_def, Finset.mem_inter, And.comm]

theorem pairwise_sortedTokensB (M : Finset V) : (D.sortedTokensB M).Pairwise D.ltB := by
  have hchain : D.chainB.Pairwise D.ltB := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [ltB_iff, D.indexB_getElem hi, D.indexB_getElem hj]
    exact hij
  exact hchain.filter _

/-- The leftmost vertex $\min_{\preceq_A}(M \cap A)$ of `M` in chain $A$, defaulting to `d` if
$M \cap A = \emptyset$. -/
def leftmostA (M : Finset V) (d : V) : V := ((D.sortedTokensA M).head?).getD d

/-- The leftmost vertex $\min_{\preceq_B}(M \cap B)$ of `M` in chain $B$, defaulting to `d` if
$M \cap B = \emptyset$. -/
def leftmostB (M : Finset V) (d : V) : V := ((D.sortedTokensB M).head?).getD d

theorem leftmostA_spec {M : Finset V} {d w₀ : V} (hw₀M : w₀ ∈ M) (hw₀A : w₀ ∈ D.setA) :
    D.leftmostA M d ∈ M ∧ D.leftmostA M d ∈ D.setA ∧
      ∀ w ∈ M, w ∈ D.setA → D.leA (D.leftmostA M d) w := by
  have hmem₀ : w₀ ∈ D.sortedTokensA M :=
    D.mem_sortedTokensA.mpr (Finset.mem_inter.mpr ⟨hw₀M, hw₀A⟩)
  cases hlist : D.sortedTokensA M with
  | nil => rw [hlist] at hmem₀; cases hmem₀
  | cons u rest =>
    have heq : D.leftmostA M d = u := by simp [leftmostA, hlist]
    rw [heq]
    have hu_mem : u ∈ D.sortedTokensA M := by rw [hlist]; exact List.mem_cons_self
    rcases Finset.mem_inter.mp (D.mem_sortedTokensA.mp hu_mem) with ⟨huM, huA⟩
    have hpair : (u :: rest).Pairwise D.ltA := hlist ▸ D.pairwise_sortedTokensA M
    rw [List.pairwise_cons] at hpair
    refine ⟨huM, huA, fun w hwM hwA ↦ ?_⟩
    have hw_list : w ∈ u :: rest :=
      hlist ▸ D.mem_sortedTokensA.mpr (Finset.mem_inter.mpr ⟨hwM, hwA⟩)
    rcases List.mem_cons.mp hw_list with rfl | hw_rest
    · exact D.leA_refl _
    · exact D.leA_of_ltA (hpair.1 w hw_rest)

theorem leftmostB_spec {M : Finset V} {d w₀ : V} (hw₀M : w₀ ∈ M) (hw₀B : w₀ ∈ D.setB) :
    D.leftmostB M d ∈ M ∧ D.leftmostB M d ∈ D.setB ∧
      ∀ w ∈ M, w ∈ D.setB → D.leB (D.leftmostB M d) w := by
  have hmem₀ : w₀ ∈ D.sortedTokensB M :=
    D.mem_sortedTokensB.mpr (Finset.mem_inter.mpr ⟨hw₀M, hw₀B⟩)
  cases hlist : D.sortedTokensB M with
  | nil => rw [hlist] at hmem₀; cases hmem₀
  | cons u rest =>
    have heq : D.leftmostB M d = u := by simp [leftmostB, hlist]
    rw [heq]
    have hu_mem : u ∈ D.sortedTokensB M := by rw [hlist]; exact List.mem_cons_self
    rcases Finset.mem_inter.mp (D.mem_sortedTokensB.mp hu_mem) with ⟨huM, huB⟩
    have hpair : (u :: rest).Pairwise D.ltB := hlist ▸ D.pairwise_sortedTokensB M
    rw [List.pairwise_cons] at hpair
    refine ⟨huM, huB, fun w hwM hwB ↦ ?_⟩
    have hw_list : w ∈ u :: rest :=
      hlist ▸ D.mem_sortedTokensB.mpr (Finset.mem_inter.mpr ⟨hwM, hwB⟩)
    rcases List.mem_cons.mp hw_list with rfl | hw_rest
    · exact D.leB_refl _
    · exact D.leB_of_ltB (hpair.1 w hw_rest)

/-- Single-step left-normalisation on chain $A$: moves the rightmost token $r_A(I)$ of chain $A$
(if `I` is independent and `0 < D.countA I`) to the leftmost vertex of $M_I(r_A(I)) \cap A$. -/
noncomputable def leftNormaliseChainA (I : Finset V) : Finset V :=
  have := Classical.dec (G.IsIndepSet (I : Set V) ∧ 0 < D.countA I)
  if h : G.IsIndepSet (I : Set V) ∧ 0 < D.countA I then
    let rA := D.tokenAt I (D.countA I - 1)
      (lt_of_lt_of_le (Nat.sub_lt h.2 Nat.one_pos) (D.countA_le_card I))
    insert (D.leftmostA (reachableDestST G I rA) rA) (I.erase rA)
  else I

/-- Single-step left-normalisation on chain $B$: moves the rightmost token $r_B(I)$ of chain $B$
(if `I` is independent and `D.countA I < I.card`) to the leftmost vertex of
$M_I(r_B(I)) \cap B$. -/
noncomputable def leftNormaliseChainB (I : Finset V) : Finset V :=
  have := Classical.dec (G.IsIndepSet (I : Set V) ∧ D.countA I < I.card)
  if h : G.IsIndepSet (I : Set V) ∧ D.countA I < I.card then
    let rB := D.tokenAt I (D.countA I) h.2
    insert (D.leftmostB (reachableDestST G I rB) rB) (I.erase rB)
  else I

theorem leftNormaliseChainA_of_not {I : Finset V}
    (h : ¬ (G.IsIndepSet (I : Set V) ∧ 0 < D.countA I)) : D.leftNormaliseChainA I = I := by
  unfold leftNormaliseChainA; simp only [h, ↓reduceDIte]

theorem leftNormaliseChainB_of_not {I : Finset V}
    (h : ¬ (G.IsIndepSet (I : Set V) ∧ D.countA I < I.card)) : D.leftNormaliseChainB I = I := by
  unfold leftNormaliseChainB; simp only [h, ↓reduceDIte]

theorem leftNormaliseChainA_of_pos {I : Finset V} (hI : G.IsIndepSet (I : Set V))
    (hA : 0 < D.countA I) :
    let hm : D.countA I - 1 < I.card :=
      lt_of_lt_of_le (Nat.sub_lt hA Nat.one_pos) (D.countA_le_card I)
    let rA := D.tokenAt I (D.countA I - 1) hm
    let u := D.leftmostA (reachableDestST G I rA) rA
    D.leftNormaliseChainA I = insert u (I.erase rA) ∧
      u ∈ reachableDestST G I rA ∧ u ∈ D.setA ∧
      (∀ w ∈ reachableDestST G I rA, w ∈ D.setA → D.leA u w) := by
  have hcond : G.IsIndepSet (I : Set V) ∧ 0 < D.countA I := ⟨hI, hA⟩
  have hdef : D.leftNormaliseChainA I =
      insert (D.leftmostA
        (reachableDestST G I
          (D.tokenAt I (D.countA I - 1)
            (lt_of_lt_of_le (Nat.sub_lt hA Nat.one_pos) (D.countA_le_card I))))
        (D.tokenAt I (D.countA I - 1)
          (lt_of_lt_of_le (Nat.sub_lt hA Nat.one_pos) (D.countA_le_card I))))
      (I.erase
        (D.tokenAt I (D.countA I - 1)
          (lt_of_lt_of_le (Nat.sub_lt hA Nat.one_pos) (D.countA_le_card I)))) := by
    unfold leftNormaliseChainA; split_ifs; rfl
  set hm : D.countA I - 1 < I.card :=
    lt_of_lt_of_le (Nat.sub_lt hA Nat.one_pos) (D.countA_le_card I)
  set rA := D.tokenAt I (D.countA I - 1) hm
  have hrA_I : rA ∈ I := D.tokenAt_mem hm
  have hrA_A : rA ∈ D.setA :=
    (D.tokenAt_mem_setA_iff hm).mpr (Nat.sub_lt hA Nat.one_pos)
  have hrA_M : rA ∈ reachableDestST G I rA := self_mem_reachableDestST hI hrA_I
  rcases D.leftmostA_spec (d := rA) hrA_M hrA_A with ⟨huM, huA, hmin⟩
  exact ⟨hdef, huM, huA, hmin⟩

theorem leftNormaliseChainB_of_lt {I : Finset V} (hI : G.IsIndepSet (I : Set V))
    (hB : D.countA I < I.card) :
    let rB := D.tokenAt I (D.countA I) hB
    let u := D.leftmostB (reachableDestST G I rB) rB
    D.leftNormaliseChainB I = insert u (I.erase rB) ∧
      u ∈ reachableDestST G I rB ∧ u ∈ D.setB ∧
      (∀ w ∈ reachableDestST G I rB, w ∈ D.setB → D.leB u w) := by
  have hcond : G.IsIndepSet (I : Set V) ∧ D.countA I < I.card := ⟨hI, hB⟩
  have hdef : D.leftNormaliseChainB I =
      insert (D.leftmostB (reachableDestST G I (D.tokenAt I (D.countA I) hB))
        (D.tokenAt I (D.countA I) hB))
      (I.erase (D.tokenAt I (D.countA I) hB)) := by
    unfold leftNormaliseChainB; split_ifs; rfl
  set rB := D.tokenAt I (D.countA I) hB
  have hrB_I : rB ∈ I := D.tokenAt_mem hB
  have hrB_B : rB ∈ D.setB := (D.tokenAt_mem_setB_iff hB).mpr (le_refl _)
  have hrB_M : rB ∈ reachableDestST G I rB := self_mem_reachableDestST hI hrB_I
  rcases D.leftmostB_spec (d := rB) hrB_M hrB_B with ⟨huM, huB, hmin⟩
  exact ⟨hdef, huM, huB, hmin⟩

theorem slidingTokenReachable_leftNormaliseChainA {I : Finset V} (hI : G.IsIndepSet (I : Set V)) :
    SlidingTokenReachable G I (D.leftNormaliseChainA I) := by
  by_cases hA : 0 < D.countA I
  · rcases D.leftNormaliseChainA_of_pos hI hA with ⟨hdef, huM, _, _⟩
    rw [hdef]; exact slidingTokenReachable_of_mem_reachableDestST huM
  · have hcond : ¬ (G.IsIndepSet (I : Set V) ∧ 0 < D.countA I) := fun h ↦ hA h.2
    have hdef : D.leftNormaliseChainA I = I := by
      unfold leftNormaliseChainA; simp only [hcond, ↓reduceDIte]
    rw [hdef]; exact SlidingTokenReachable.refl hI

theorem isIndepSet_leftNormaliseChainA {I : Finset V} (hI : G.IsIndepSet (I : Set V)) :
    G.IsIndepSet ((D.leftNormaliseChainA I : Finset V) : Set V) :=
  (D.slidingTokenReachable_leftNormaliseChainA hI).isIndepSet_right

@[simp] theorem card_leftNormaliseChainA (I : Finset V) :
    (D.leftNormaliseChainA I).card = I.card := by
  by_cases h : G.IsIndepSet (I : Set V) ∧ 0 < D.countA I
  · rcases D.leftNormaliseChainA_of_pos h.1 h.2 with ⟨hdef, huM, _, _⟩
    rw [hdef]; exact card_insert_erase_of_mem_reachableDestST huM
  · have hdef : D.leftNormaliseChainA I = I := by
      unfold leftNormaliseChainA; simp only [h, ↓reduceDIte]
    rw [hdef]

@[simp] theorem countA_leftNormaliseChainA (I : Finset V) :
    D.countA (D.leftNormaliseChainA I) = D.countA I := by
  by_cases h : G.IsIndepSet (I : Set V) ∧ 0 < D.countA I
  · rcases D.leftNormaliseChainA_of_pos h.1 h.2 with ⟨hdef, huM, huA, _⟩
    have hm : D.countA I - 1 < I.card :=
      lt_of_lt_of_le (Nat.sub_lt h.2 Nat.one_pos) (D.countA_le_card I)
    have hrA_A : D.tokenAt I (D.countA I - 1) hm ∈ D.setA :=
      (D.tokenAt_mem_setA_iff hm).mpr (Nat.sub_lt h.2 Nat.one_pos)
    rw [hdef]
    exact D.countA_insert_erase_of_mem_setA_of_mem_setA
      (mem_of_mem_reachableDestST huM) hrA_A (notMem_erase_of_mem_reachableDestST huM) huA
  · have hdef : D.leftNormaliseChainA I = I := by
      unfold leftNormaliseChainA; simp only [h, ↓reduceDIte]
    rw [hdef]

theorem slidingTokenReachable_leftNormaliseChainB {I : Finset V} (hI : G.IsIndepSet (I : Set V)) :
    SlidingTokenReachable G I (D.leftNormaliseChainB I) := by
  by_cases hB : D.countA I < I.card
  · rcases D.leftNormaliseChainB_of_lt hI hB with ⟨hdef, huM, _, _⟩
    rw [hdef]; exact slidingTokenReachable_of_mem_reachableDestST huM
  · have hcond : ¬ (G.IsIndepSet (I : Set V) ∧ D.countA I < I.card) := fun h ↦ hB h.2
    have hdef : D.leftNormaliseChainB I = I := by
      unfold leftNormaliseChainB; simp only [hcond, ↓reduceDIte]
    rw [hdef]; exact SlidingTokenReachable.refl hI

theorem isIndepSet_leftNormaliseChainB {I : Finset V} (hI : G.IsIndepSet (I : Set V)) :
    G.IsIndepSet ((D.leftNormaliseChainB I : Finset V) : Set V) :=
  (D.slidingTokenReachable_leftNormaliseChainB hI).isIndepSet_right

@[simp] theorem card_leftNormaliseChainB (I : Finset V) :
    (D.leftNormaliseChainB I).card = I.card := by
  by_cases h : G.IsIndepSet (I : Set V) ∧ D.countA I < I.card
  · rcases D.leftNormaliseChainB_of_lt h.1 h.2 with ⟨hdef, huM, _, _⟩
    rw [hdef]; exact card_insert_erase_of_mem_reachableDestST huM
  · have hdef : D.leftNormaliseChainB I = I := by
      unfold leftNormaliseChainB; simp only [h, ↓reduceDIte]
    rw [hdef]

@[simp] theorem countA_leftNormaliseChainB (I : Finset V) :
    D.countA (D.leftNormaliseChainB I) = D.countA I := by
  by_cases h : G.IsIndepSet (I : Set V) ∧ D.countA I < I.card
  · rcases D.leftNormaliseChainB_of_lt h.1 h.2 with ⟨hdef, _, huB, _⟩
    have hrB_B : D.tokenAt I (D.countA I) h.2 ∈ D.setB :=
      (D.tokenAt_mem_setB_iff h.2).mpr (le_refl _)
    rw [hdef]
    exact D.countA_insert_erase_of_mem_setB_of_mem_setB hrB_B huB
  · have hdef : D.leftNormaliseChainB I = I := by
      unfold leftNormaliseChainB; simp only [h, ↓reduceDIte]
    rw [hdef]

theorem tokenAt_leftNormaliseChainA_ne (I : Finset V) {i : ℕ} (hi : i < I.card)
    (hne : i ≠ D.countA I - 1 ∨ D.countA I = 0) :
    D.tokenAt (D.leftNormaliseChainA I) i (by rw [D.card_leftNormaliseChainA]; exact hi) =
      D.tokenAt I i hi := by
  by_cases h : G.IsIndepSet (I : Set V) ∧ 0 < D.countA I
  · rcases D.leftNormaliseChainA_of_pos h.1 h.2 with ⟨hdef, huM, _, _⟩
    have hne' : i ≠ D.countA I - 1 := hne.resolve_right (Nat.ne_of_gt h.2)
    have hm : D.countA I - 1 < I.card :=
      lt_of_lt_of_le (Nat.sub_lt h.2 Nat.one_pos) (D.countA_le_card I)
    have hi' : i < (insert
        (D.leftmostA (reachableDestST G I (D.tokenAt I (D.countA I - 1) hm))
          (D.tokenAt I (D.countA I - 1) hm))
        (I.erase (D.tokenAt I (D.countA I - 1) hm))).card := by
      rw [← hdef, D.card_leftNormaliseChainA]; exact hi
    have hstep := D.tokenAt_insert_erase_ne hm hi hne' huM hi'
    simpa [hdef] using hstep
  · have hdef : D.leftNormaliseChainA I = I := by
      unfold leftNormaliseChainA; simp only [h, ↓reduceDIte]
    simp [hdef]

theorem tokenAt_leftNormaliseChainA_self {I : Finset V} (hI : G.IsIndepSet (I : Set V))
    (hA : 0 < D.countA I) :
    let hm : D.countA I - 1 < I.card :=
      lt_of_lt_of_le (Nat.sub_lt hA Nat.one_pos) (D.countA_le_card I)
    let hm' : D.countA I - 1 < (D.leftNormaliseChainA I).card := by
      rw [D.card_leftNormaliseChainA]; exact hm
    let rA := D.tokenAt I (D.countA I - 1) hm
    let u := D.tokenAt (D.leftNormaliseChainA I) (D.countA I - 1) hm'
    u = D.leftmostA (reachableDestST G I rA) rA ∧
      u ∈ reachableDestST G I rA ∧ u ∈ D.setA ∧ D.leA u rA ∧
      reachableDestST G (D.leftNormaliseChainA I) u = reachableDestST G I rA ∧
      rA ∈ reachableDestST G (D.leftNormaliseChainA I) u ∧
      (∀ w ∈ reachableDestST G (D.leftNormaliseChainA I) u, w ∈ D.setA → D.leA u w) := by
  rcases D.leftNormaliseChainA_of_pos hI hA with ⟨hdef, huM, huA, hmin⟩
  set hm : D.countA I - 1 < I.card :=
    lt_of_lt_of_le (Nat.sub_lt hA Nat.one_pos) (D.countA_le_card I)
  set rA := D.tokenAt I (D.countA I - 1) hm
  have hm_ins : D.countA I - 1 <
      (insert (D.leftmostA (reachableDestST G I rA) rA) (I.erase rA)).card := by
    rw [← hdef, D.card_leftNormaliseChainA]; exact hm
  have hu_eq : D.tokenAt (D.leftNormaliseChainA I) (D.countA I - 1)
      (by rw [D.card_leftNormaliseChainA]; exact hm) =
      D.leftmostA (reachableDestST G I rA) rA := by
    have hstep := D.tokenAt_insert_erase_self hm huM hm_ins
    simpa [hdef] using hstep
  have hrA_M : rA ∈ reachableDestST G I rA :=
    self_mem_reachableDestST hI (D.tokenAt_mem hm)
  have hrA_A : rA ∈ D.setA :=
    (D.tokenAt_mem_setA_iff hm).mpr (Nat.sub_lt hA Nat.one_pos)
  have hle : D.leA (D.leftmostA (reachableDestST G I rA) rA) rA := hmin rA hrA_M hrA_A
  have hM_eq : reachableDestST G (D.leftNormaliseChainA I)
      (D.leftmostA (reachableDestST G I rA) rA) = reachableDestST G I rA := by
    rw [hdef, reachableDestST_insert_erase huM]
  refine ⟨hu_eq, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hu_eq]; exact huM
  · rw [hu_eq]; exact huA
  · rw [hu_eq]; exact hle
  · rw [hu_eq]; exact hM_eq
  · rw [hu_eq, hM_eq]; exact hrA_M
  · rw [hu_eq, hM_eq]; exact hmin

theorem tokenAt_leftNormaliseChainB_ne (I : Finset V) {i : ℕ} (hi : i < I.card)
    (hne : i ≠ D.countA I) :
    D.tokenAt (D.leftNormaliseChainB I) i (by rw [D.card_leftNormaliseChainB]; exact hi) =
      D.tokenAt I i hi := by
  by_cases h : G.IsIndepSet (I : Set V) ∧ D.countA I < I.card
  · rcases D.leftNormaliseChainB_of_lt h.1 h.2 with ⟨hdef, huM, _, _⟩
    have hi' : i < (insert
        (D.leftmostB (reachableDestST G I (D.tokenAt I (D.countA I) h.2))
          (D.tokenAt I (D.countA I) h.2))
        (I.erase (D.tokenAt I (D.countA I) h.2))).card := by
      rw [← hdef, D.card_leftNormaliseChainB]; exact hi
    have hstep := D.tokenAt_insert_erase_ne h.2 hi hne huM hi'
    simpa [hdef] using hstep
  · have hdef : D.leftNormaliseChainB I = I := by
      unfold leftNormaliseChainB; simp only [h, ↓reduceDIte]
    simp [hdef]

theorem tokenAt_leftNormaliseChainB_self {I : Finset V} (hI : G.IsIndepSet (I : Set V))
    (hB : D.countA I < I.card) :
    let hm' : D.countA I < (D.leftNormaliseChainB I).card := by
      rw [D.card_leftNormaliseChainB]; exact hB
    let rB := D.tokenAt I (D.countA I) hB
    let u := D.tokenAt (D.leftNormaliseChainB I) (D.countA I) hm'
    u = D.leftmostB (reachableDestST G I rB) rB ∧
      u ∈ reachableDestST G I rB ∧ u ∈ D.setB ∧ D.leB u rB ∧
      reachableDestST G (D.leftNormaliseChainB I) u = reachableDestST G I rB ∧
      rB ∈ reachableDestST G (D.leftNormaliseChainB I) u ∧
      (∀ w ∈ reachableDestST G (D.leftNormaliseChainB I) u, w ∈ D.setB → D.leB u w) := by
  rcases D.leftNormaliseChainB_of_lt hI hB with ⟨hdef, huM, huB, hmin⟩
  set rB := D.tokenAt I (D.countA I) hB
  have hm_ins : D.countA I <
      (insert (D.leftmostB (reachableDestST G I rB) rB) (I.erase rB)).card := by
    rw [← hdef, D.card_leftNormaliseChainB]; exact hB
  have hu_eq : D.tokenAt (D.leftNormaliseChainB I) (D.countA I)
      (by rw [D.card_leftNormaliseChainB]; exact hB) =
      D.leftmostB (reachableDestST G I rB) rB := by
    have hstep := D.tokenAt_insert_erase_self hB huM hm_ins
    simpa [hdef] using hstep
  have hrB_M : rB ∈ reachableDestST G I rB :=
    self_mem_reachableDestST hI (D.tokenAt_mem hB)
  have hrB_B : rB ∈ D.setB := (D.tokenAt_mem_setB_iff hB).mpr (le_refl _)
  have hle : D.leB (D.leftmostB (reachableDestST G I rB) rB) rB := hmin rB hrB_M hrB_B
  have hM_eq : reachableDestST G (D.leftNormaliseChainB I)
      (D.leftmostB (reachableDestST G I rB) rB) = reachableDestST G I rB := by
    rw [hdef, reachableDestST_insert_erase huM]
  refine ⟨hu_eq, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hu_eq]; exact huM
  · rw [hu_eq]; exact huB
  · rw [hu_eq]; exact hle
  · rw [hu_eq]; exact hM_eq
  · rw [hu_eq, hM_eq]; exact hrB_M
  · rw [hu_eq, hM_eq]; exact hmin

/-- One combined two-chain left-normalisation step: left-normalise chain $A$, then chain $B$. -/
noncomputable def leftNormaliseStep (I : Finset V) : Finset V :=
  D.leftNormaliseChainB (D.leftNormaliseChainA I)

theorem leftNormaliseStep_def (I : Finset V) :
    D.leftNormaliseStep I = D.leftNormaliseChainB (D.leftNormaliseChainA I) := rfl

theorem slidingTokenReachable_leftNormaliseStep {I : Finset V} (hI : G.IsIndepSet (I : Set V)) :
    SlidingTokenReachable G I (D.leftNormaliseStep I) :=
  (D.slidingTokenReachable_leftNormaliseChainA hI).trans
    (D.slidingTokenReachable_leftNormaliseChainB (D.isIndepSet_leftNormaliseChainA hI))

theorem isIndepSet_leftNormaliseStep {I : Finset V} (hI : G.IsIndepSet (I : Set V)) :
    G.IsIndepSet ((D.leftNormaliseStep I : Finset V) : Set V) :=
  (D.slidingTokenReachable_leftNormaliseStep hI).isIndepSet_right

@[simp] theorem card_leftNormaliseStep (I : Finset V) :
    (D.leftNormaliseStep I).card = I.card := by
  simp [leftNormaliseStep]

@[simp] theorem countA_leftNormaliseStep (I : Finset V) :
    D.countA (D.leftNormaliseStep I) = D.countA I := by
  simp [leftNormaliseStep]

@[simp] theorem countB_leftNormaliseStep (I : Finset V) :
    D.countB (D.leftNormaliseStep I) = D.countB I := by
  have h1 := D.countA_add_countB (D.leftNormaliseStep I)
  have h2 := D.countA_add_countB I
  rw [D.countA_leftNormaliseStep, D.card_leftNormaliseStep] at h1
  omega

theorem weightRank_le_leftNormaliseChainA (I : Finset V) (m : ℕ) (hm : m < I.card) :
    D.weightRank (D.tokenAt I m hm) ≤
      D.weightRank
        (D.tokenAt (D.leftNormaliseChainA I) m (by rw [D.card_leftNormaliseChainA]; exact hm)) := by
  by_cases h : G.IsIndepSet (I : Set V) ∧ 0 < D.countA I
  · by_cases hm_eq : m = D.countA I - 1
    · subst hm_eq
      have hself := D.tokenAt_leftNormaliseChainA_self h.1 h.2
      have hrA_A : D.tokenAt I (D.countA I - 1) hm ∈ D.setA :=
        (D.tokenAt_mem_setA_iff hm).mpr (Nat.sub_lt h.2 Nat.one_pos)
      exact D.weightRank_le_of_leA hself.2.2.1 hrA_A hself.2.2.2.1
    · rw [D.tokenAt_leftNormaliseChainA_ne I hm (Or.inl hm_eq)]
  · have hdef : D.leftNormaliseChainA I = I := by
      unfold leftNormaliseChainA; simp only [h, ↓reduceDIte]
    simp [hdef]

theorem weightRank_le_leftNormaliseChainB (I : Finset V) (m : ℕ) (hm : m < I.card) :
    D.weightRank (D.tokenAt I m hm) ≤
      D.weightRank
        (D.tokenAt (D.leftNormaliseChainB I) m (by rw [D.card_leftNormaliseChainB]; exact hm)) := by
  by_cases h : G.IsIndepSet (I : Set V) ∧ D.countA I < I.card
  · by_cases hm_eq : m = D.countA I
    · subst hm_eq
      have hself := D.tokenAt_leftNormaliseChainB_self h.1 h.2
      have hrB_B : D.tokenAt I (D.countA I) hm ∈ D.setB :=
        (D.tokenAt_mem_setB_iff hm).mpr (le_refl _)
      exact D.weightRank_le_of_leB hself.2.2.1 hrB_B hself.2.2.2.1
    · rw [D.tokenAt_leftNormaliseChainB_ne I hm hm_eq]
  · have hdef : D.leftNormaliseChainB I = I := by
      unfold leftNormaliseChainB; simp only [h, ↓reduceDIte]
    simp [hdef]

theorem weightRank_le_leftNormaliseStep (I : Finset V) (m : ℕ) (hm : m < I.card) :
    D.weightRank (D.tokenAt I m hm) ≤
      D.weightRank
        (D.tokenAt (D.leftNormaliseStep I) m (by rw [D.card_leftNormaliseStep]; exact hm)) :=
  le_trans (D.weightRank_le_leftNormaliseChainA I m hm)
    (D.weightRank_le_leftNormaliseChainB (D.leftNormaliseChainA I) m
      (by rw [D.card_leftNormaliseChainA]; exact hm))

theorem leftNormaliseStep_eq_self_iff (I : Finset V) :
    D.leftNormaliseStep I = I ↔
      D.leftNormaliseChainA I = I ∧ D.leftNormaliseChainB I = I := by
  refine ⟨fun h ↦ ?_, fun ⟨hA, hB⟩ ↦ by rw [leftNormaliseStep, hA, hB]⟩
  have hle1 : D.rankPotential I ≤ D.rankPotential (D.leftNormaliseChainA I) :=
    D.rankPotential_le_of_forall_weightRank_le (D.card_leftNormaliseChainA I).symm
      (D.weightRank_le_leftNormaliseChainA I)
  have hle2 : D.rankPotential (D.leftNormaliseChainA I) ≤
      D.rankPotential (D.leftNormaliseStep I) :=
    D.rankPotential_le_of_forall_weightRank_le
      (D.card_leftNormaliseChainB (D.leftNormaliseChainA I)).symm
      (D.weightRank_le_leftNormaliseChainB (D.leftNormaliseChainA I))
  have hA : D.leftNormaliseChainA I = I := by
    by_contra hne
    have hlt := D.rankPotential_lt_of_forall_weightRank_le_of_ne
      (D.card_leftNormaliseChainA I).symm (Ne.symm hne) (D.weightRank_le_leftNormaliseChainA I)
    rw [h] at hle2; omega
  exact ⟨hA, by rwa [leftNormaliseStep, hA] at h⟩

/-- Fuel-bounded iteration of `D.leftNormaliseStep` until fixed point. -/
noncomputable def leftNormaliseLoop : ℕ → Finset V → Finset V
  | 0, I => I
  | fuel + 1, I =>
    let I' := D.leftNormaliseStep I
    if I' = I then I else leftNormaliseLoop fuel I'

theorem leftNormaliseLoop_zero (I : Finset V) : D.leftNormaliseLoop 0 I = I := rfl

theorem leftNormaliseLoop_succ (fuel : ℕ) (I : Finset V) :
    D.leftNormaliseLoop (fuel + 1) I =
      let I' := D.leftNormaliseStep I
      if I' = I then I else D.leftNormaliseLoop fuel I' := rfl

/-- Two-chain left-normalisation operator: repeatedly applies `D.leftNormaliseStep` up to
`|I| * |V|` times until neither chain admits a further leftward slide of its rightmost token. -/
noncomputable def leftNormaliseST (I : Finset V) : Finset V :=
  D.leftNormaliseLoop (I.card * Fintype.card V) I

theorem leftNormaliseST_def (I : Finset V) :
    D.leftNormaliseST I = D.leftNormaliseLoop (I.card * Fintype.card V) I := rfl

theorem slidingTokenReachable_leftNormaliseLoop (fuel : ℕ) {I : Finset V}
    (hI : G.IsIndepSet (I : Set V)) :
    SlidingTokenReachable G I (D.leftNormaliseLoop fuel I) := by
  induction fuel generalizing I with
  | zero => exact SlidingTokenReachable.refl hI
  | succ fuel ih =>
    unfold leftNormaliseLoop; dsimp only; split_ifs with heq
    · exact SlidingTokenReachable.refl hI
    · exact (D.slidingTokenReachable_leftNormaliseStep hI).trans
        (ih (D.isIndepSet_leftNormaliseStep hI))

theorem isIndepSet_leftNormaliseLoop (fuel : ℕ) {I : Finset V}
    (hI : G.IsIndepSet (I : Set V)) :
    G.IsIndepSet ((D.leftNormaliseLoop fuel I : Finset V) : Set V) :=
  (D.slidingTokenReachable_leftNormaliseLoop fuel hI).isIndepSet_right

@[simp] theorem card_leftNormaliseLoop (fuel : ℕ) (I : Finset V) :
    (D.leftNormaliseLoop fuel I).card = I.card := by
  induction fuel generalizing I with
  | zero => rfl
  | succ fuel ih =>
    unfold leftNormaliseLoop; dsimp only; split_ifs with heq
    · rfl
    · rw [ih, D.card_leftNormaliseStep]

@[simp] theorem countA_leftNormaliseLoop (fuel : ℕ) (I : Finset V) :
    D.countA (D.leftNormaliseLoop fuel I) = D.countA I := by
  induction fuel generalizing I with
  | zero => rfl
  | succ fuel ih =>
    unfold leftNormaliseLoop; dsimp only; split_ifs with heq
    · rfl
    · rw [ih, D.countA_leftNormaliseStep]

@[simp] theorem countB_leftNormaliseLoop (fuel : ℕ) (I : Finset V) :
    D.countB (D.leftNormaliseLoop fuel I) = D.countB I := by
  have h1 := D.countA_add_countB (D.leftNormaliseLoop fuel I)
  have h2 := D.countA_add_countB I
  rw [D.countA_leftNormaliseLoop, D.card_leftNormaliseLoop] at h1
  omega

theorem leftNormaliseStep_leftNormaliseLoop_eq (fuel : ℕ) (I : Finset V)
    (hfuel : I.card * Fintype.card V - D.rankPotential I ≤ fuel) :
    D.leftNormaliseStep (D.leftNormaliseLoop fuel I) = D.leftNormaliseLoop fuel I := by
  induction fuel generalizing I with
  | zero =>
    unfold leftNormaliseLoop
    by_contra hne
    have hlt := D.rankPotential_lt_of_forall_weightRank_le_of_ne
      (D.card_leftNormaliseStep I).symm (Ne.symm hne) (D.weightRank_le_leftNormaliseStep I)
    have hbdd := D.rankPotential_le_card_mul_card_univ (D.leftNormaliseStep I)
    rw [D.card_leftNormaliseStep] at hbdd
    omega
  | succ fuel ih =>
    unfold leftNormaliseLoop; dsimp only; split_ifs with heq
    · exact heq
    · apply ih
      have hlt := D.rankPotential_lt_of_forall_weightRank_le_of_ne
        (D.card_leftNormaliseStep I).symm (Ne.symm heq) (D.weightRank_le_leftNormaliseStep I)
      have hbdd := D.rankPotential_le_card_mul_card_univ (D.leftNormaliseStep I)
      rw [D.card_leftNormaliseStep] at hbdd ⊢
      omega

theorem slidingTokenReachable_leftNormaliseST {I : Finset V} (hI : G.IsIndepSet (I : Set V)) :
    SlidingTokenReachable G I (D.leftNormaliseST I) :=
  D.slidingTokenReachable_leftNormaliseLoop _ hI

theorem isIndepSet_leftNormaliseST {I : Finset V} (hI : G.IsIndepSet (I : Set V)) :
    G.IsIndepSet ((D.leftNormaliseST I : Finset V) : Set V) :=
  D.isIndepSet_leftNormaliseLoop _ hI

@[simp] theorem card_leftNormaliseST (I : Finset V) :
    (D.leftNormaliseST I).card = I.card :=
  D.card_leftNormaliseLoop _ I

@[simp] theorem countA_leftNormaliseST (I : Finset V) :
    D.countA (D.leftNormaliseST I) = D.countA I :=
  D.countA_leftNormaliseLoop _ I

@[simp] theorem countB_leftNormaliseST (I : Finset V) :
    D.countB (D.leftNormaliseST I) = D.countB I :=
  D.countB_leftNormaliseLoop _ I

@[simp] theorem leftNormaliseStep_leftNormaliseST (I : Finset V) :
    D.leftNormaliseStep (D.leftNormaliseST I) = D.leftNormaliseST I :=
  D.leftNormaliseStep_leftNormaliseLoop_eq _ I (Nat.sub_le _ _)

@[simp] theorem leftNormaliseChainA_leftNormaliseST (I : Finset V) :
    D.leftNormaliseChainA (D.leftNormaliseST I) = D.leftNormaliseST I :=
  ((D.leftNormaliseStep_eq_self_iff _).mp (D.leftNormaliseStep_leftNormaliseST I)).1

@[simp] theorem leftNormaliseChainB_leftNormaliseST (I : Finset V) :
    D.leftNormaliseChainB (D.leftNormaliseST I) = D.leftNormaliseST I :=
  ((D.leftNormaliseStep_eq_self_iff _).mp (D.leftNormaliseStep_leftNormaliseST I)).2

@[simp] theorem leftNormaliseST_idem (I : Finset V) :
    D.leftNormaliseST (D.leftNormaliseST I) = D.leftNormaliseST I := by
  unfold leftNormaliseST
  have h : ∀ k (S : Finset V), D.leftNormaliseStep S = S → D.leftNormaliseLoop k S = S := by
    intro k; induction k with
    | zero => intro S _; rfl
    | succ k _ => intro S hS; unfold leftNormaliseLoop; simp only [hS, ↓reduceIte]
  exact h _ (D.leftNormaliseST I) (D.leftNormaliseStep_leftNormaliseST I)

theorem tokenAt_leftNormaliseStep_ne (I : Finset V) {i : ℕ} (hi : i < I.card)
    (hneA : i ≠ D.countA I - 1 ∨ D.countA I = 0) (hneB : i ≠ D.countA I) :
    D.tokenAt (D.leftNormaliseStep I) i (by rw [D.card_leftNormaliseStep]; exact hi) =
      D.tokenAt I i hi := by
  unfold leftNormaliseStep
  have h1 := D.tokenAt_leftNormaliseChainB_ne (D.leftNormaliseChainA I)
    (by rw [D.card_leftNormaliseChainA]; exact hi)
    (by rw [D.countA_leftNormaliseChainA]; exact hneB)
  exact h1.trans (D.tokenAt_leftNormaliseChainA_ne I hi hneA)

theorem tokenAt_leftNormaliseStep_chainA {I : Finset V} (hI : G.IsIndepSet (I : Set V))
    (hA : 0 < D.countA I) :
    let hm : D.countA I - 1 < I.card :=
      lt_of_lt_of_le (Nat.sub_lt hA Nat.one_pos) (D.countA_le_card I)
    let hm' : D.countA I - 1 < (D.leftNormaliseStep I).card := by
      rw [D.card_leftNormaliseStep]; exact hm
    let rA := D.tokenAt I (D.countA I - 1) hm
    let uA := D.tokenAt (D.leftNormaliseStep I) (D.countA I - 1) hm'
    D.leA uA rA ∧ rA ∈ reachableDestST G (D.leftNormaliseStep I) uA ∧
      reachableDestST G I rA ⊆ reachableDestST G (D.leftNormaliseStep I) uA := by
  set hm : D.countA I - 1 < I.card :=
    lt_of_lt_of_le (Nat.sub_lt hA Nat.one_pos) (D.countA_le_card I)
  set I₁ := D.leftNormaliseChainA I
  have hI₁ : G.IsIndepSet (I₁ : Set V) := D.isIndepSet_leftNormaliseChainA hI
  have hm₁ : D.countA I - 1 < I₁.card := by rw [D.card_leftNormaliseChainA]; exact hm
  have hneB : D.countA I - 1 ≠ D.countA I₁ := by rw [D.countA_leftNormaliseChainA]; omega
  have huA_eq : D.tokenAt (D.leftNormaliseStep I) (D.countA I - 1)
      (by rw [D.card_leftNormaliseStep]; exact hm) = D.tokenAt I₁ (D.countA I - 1) hm₁ :=
    D.tokenAt_leftNormaliseChainB_ne I₁ hm₁ hneB
  have hselfA := D.tokenAt_leftNormaliseChainA_self hI hA
  set uA := D.tokenAt I₁ (D.countA I - 1) hm₁
  set rA := D.tokenAt I (D.countA I - 1) hm
  have hsubB : reachableDestST G I₁ uA ⊆ reachableDestST G (D.leftNormaliseStep I) uA := by
    by_cases hB₁ : D.countA I₁ < I₁.card
    · rcases D.leftNormaliseChainB_of_lt hI₁ hB₁ with ⟨hdefB, huBM, huBB, hminB⟩
      set rB₁ := D.tokenAt I₁ (D.countA I₁) hB₁
      set uB₁ := D.leftmostB (reachableDestST G I₁ rB₁) rB₁
      have hrB₁_M : rB₁ ∈ reachableDestST G I₁ rB₁ :=
        self_mem_reachableDestST hI₁ (D.tokenAt_mem hB₁)
      have hrB₁_B : rB₁ ∈ D.setB := (D.tokenAt_mem_setB_iff hB₁).mpr (le_refl _)
      have hleB : D.leB uB₁ rB₁ := hminB rB₁ hrB₁_M hrB₁_B
      have huA_A : uA ∈ D.setA := hselfA.2.2.1
      have huA_I₁ : uA ∈ I₁ := D.tokenAt_mem hm₁
      have huA_ne_rB₁ : uA ≠ rB₁ := fun h ↦ D.not_mem_setB_of_mem_setA huA_A (h ▸ hrB₁_B)
      have huA_ne_uB₁ : uA ≠ uB₁ := fun h ↦ D.not_mem_setB_of_mem_setA huA_A (h ▸ huBB)
      have huA_S : uA ∈ D.leftNormaliseStep I := by
        change uA ∈ D.leftNormaliseChainB I₁
        rw [hdefB]; exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨huA_ne_rB₁, huA_I₁⟩)
      have hrev := symm_mem_reachableDestST huBM
      have hback : insert rB₁ ((D.leftNormaliseStep I).erase uB₁) = I₁ := by
        change insert rB₁ ((D.leftNormaliseChainB I₁).erase uB₁) = I₁
        rw [hdefB, Finset.erase_insert (notMem_erase_of_mem_reachableDestST huBM),
          Finset.insert_erase (D.tokenAt_mem hB₁)]
      conv_lhs => rw [← hback]
      exact D.reachableDestST_subset_of_leB (D.isIndepSet_leftNormaliseStep hI) huBB hrB₁_B hleB
        (by change rB₁ ∉ (D.leftNormaliseChainB I₁).erase uB₁; rw [hdefB]
            exact notMem_erase_of_mem_reachableDestST hrev)
        huA_S huA_ne_uB₁
    · have hcond : ¬ (G.IsIndepSet (I₁ : Set V) ∧ D.countA I₁ < I₁.card) := fun h ↦ hB₁ h.2
      have hdefB : D.leftNormaliseStep I = I₁ := by
        change D.leftNormaliseChainB I₁ = I₁
        unfold leftNormaliseChainB; simp only [hcond, ↓reduceDIte]
      rw [hdefB]
  have hsub : reachableDestST G I rA ⊆ reachableDestST G (D.leftNormaliseStep I) uA :=
    hselfA.2.2.2.2.1 ▸ hsubB
  refine ⟨?_, ?_, ?_⟩
  · rw [huA_eq]; exact hselfA.2.2.2.1
  · rw [huA_eq]; exact hsub (self_mem_reachableDestST hI (D.tokenAt_mem hm))
  · rw [huA_eq]; exact hsub

theorem tokenAt_leftNormaliseStep_chainB {I : Finset V} (hI : G.IsIndepSet (I : Set V))
    (hB : D.countA I < I.card) :
    let hm' : D.countA I < (D.leftNormaliseStep I).card := by
      rw [D.card_leftNormaliseStep]; exact hB
    let rB := D.tokenAt I (D.countA I) hB
    let uB := D.tokenAt (D.leftNormaliseStep I) (D.countA I) hm'
    D.leB uB rB ∧ rB ∈ reachableDestST G (D.leftNormaliseStep I) uB ∧
      reachableDestST G I rB ⊆ reachableDestST G (D.leftNormaliseStep I) uB := by
  set I₁ := D.leftNormaliseChainA I
  have hI₁ : G.IsIndepSet (I₁ : Set V) := D.isIndepSet_leftNormaliseChainA hI
  have hB₁ : D.countA I₁ < I₁.card := by
    rw [D.countA_leftNormaliseChainA, D.card_leftNormaliseChainA]; exact hB
  have hneA : D.countA I ≠ D.countA I - 1 ∨ D.countA I = 0 := by
    by_cases h0 : D.countA I = 0
    · exact Or.inr h0
    · exact Or.inl (by omega)
  have hrB_eq : D.tokenAt I₁ (D.countA I₁) hB₁ = D.tokenAt I (D.countA I) hB :=
    (D.tokenAt_congr rfl (D.countA_leftNormaliseChainA I) hB₁
      (by rw [D.card_leftNormaliseChainA]; exact hB)).trans
      (D.tokenAt_leftNormaliseChainA_ne I hB hneA)
  have hselfB := D.tokenAt_leftNormaliseChainB_self hI₁ hB₁
  set rB := D.tokenAt I (D.countA I) hB
  set uB := D.tokenAt (D.leftNormaliseStep I) (D.countA I)
    (by rw [D.card_leftNormaliseStep]; exact hB)
  have huB_eq : uB = D.tokenAt (D.leftNormaliseChainB I₁) (D.countA I₁)
      (by rw [D.card_leftNormaliseChainB]; exact hB₁) :=
    D.tokenAt_congr rfl (D.countA_leftNormaliseChainA I).symm _ _
  have hsubA : reachableDestST G I rB ⊆ reachableDestST G I₁ rB := by
    by_cases hA : 0 < D.countA I
    · rcases D.leftNormaliseChainA_of_pos hI hA with ⟨hdefA, huAM, huAA, hminA⟩
      set hm : D.countA I - 1 < I.card :=
        lt_of_lt_of_le (Nat.sub_lt hA Nat.one_pos) (D.countA_le_card I)
      set rA := D.tokenAt I (D.countA I - 1) hm
      set uA := D.leftmostA (reachableDestST G I rA) rA
      have hrA_M : rA ∈ reachableDestST G I rA :=
        self_mem_reachableDestST hI (D.tokenAt_mem hm)
      have hrA_A : rA ∈ D.setA :=
        (D.tokenAt_mem_setA_iff hm).mpr (Nat.sub_lt hA Nat.one_pos)
      have hleA : D.leA uA rA := hminA rA hrA_M hrA_A
      have hrB_B : rB ∈ D.setB := (D.tokenAt_mem_setB_iff hB).mpr (le_refl _)
      have hrB_I : rB ∈ I := D.tokenAt_mem hB
      have hrB_ne_rA : rB ≠ rA := fun h ↦ D.not_mem_setA_of_mem_setB hrB_B (h ▸ hrA_A)
      have hrB_ne_uA : rB ≠ uA := fun h ↦ D.not_mem_setA_of_mem_setB hrB_B (h ▸ huAA)
      have hrB_I₁ : rB ∈ I₁ := by
        change rB ∈ D.leftNormaliseChainA I
        rw [hdefA]; exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hrB_ne_rA, hrB_I⟩)
      have hrev := symm_mem_reachableDestST huAM
      have hback : insert rA (I₁.erase uA) = I := by
        change insert rA ((D.leftNormaliseChainA I).erase uA) = I
        rw [hdefA, Finset.erase_insert (notMem_erase_of_mem_reachableDestST huAM),
          Finset.insert_erase (D.tokenAt_mem hm)]
      conv_lhs => rw [← hback]
      exact D.reachableDestST_subset_of_leA hI₁ huAA hrA_A hleA
        (by change rA ∉ (D.leftNormaliseChainA I).erase uA; rw [hdefA]
            exact notMem_erase_of_mem_reachableDestST hrev)
        hrB_I₁ hrB_ne_uA
    · have hcond : ¬ (G.IsIndepSet (I : Set V) ∧ 0 < D.countA I) := fun h ↦ hA h.2
      have hdefA : I₁ = I := by
        unfold I₁ leftNormaliseChainA; simp only [hcond, ↓reduceDIte]
      rw [hdefA]
  have hM_eq : reachableDestST G (D.leftNormaliseStep I) uB = reachableDestST G I₁ rB := by
    change reachableDestST G (D.leftNormaliseChainB I₁) uB = _
    rw [huB_eq, hselfB.2.2.2.2.1, hrB_eq]
  have hsub : reachableDestST G I rB ⊆ reachableDestST G (D.leftNormaliseStep I) uB := by
    rw [hM_eq]; exact hsubA
  refine ⟨?_, hsub (self_mem_reachableDestST hI (D.tokenAt_mem hB)), hsub⟩
  change D.leB uB rB
  rw [huB_eq, ← hrB_eq]; exact hselfB.2.2.2.1

/-- Token-wise specification of `S = D.leftNormaliseST I`:
- tokens at indices $i \notin \{\nabla_I(A) - 1, \nabla_I(A)\}$ do not move,
- token $\nabla_I(A) - 1$ (if $\nabla_I(A) > 0$) moves weakly left in $A$ to the leftmost vertex of
  $M_S(r_A(S)) \cap A$ while preserving $M_I(r_A(I)) \subseteq M_S(r_A(S))$,
- token $\nabla_I(A)$ (if $\nabla_I(A) < |I|$) moves weakly left in $B$ to the leftmost vertex of
  $M_S(r_B(S)) \cap B$ while preserving $M_I(r_B(I)) \subseteq M_S(r_B(S))$. -/
theorem tokenAt_leftNormaliseST_ne (I : Finset V) {i : ℕ} (hi : i < I.card)
    (hneA : i ≠ D.countA I - 1 ∨ D.countA I = 0) (hneB : i ≠ D.countA I) :
    D.tokenAt (D.leftNormaliseST I) i (by rw [D.card_leftNormaliseST]; exact hi) =
      D.tokenAt I i hi := by
  have hloop : ∀ (fuel : ℕ) (X : Finset V) (hiX : i < X.card),
      (i ≠ D.countA X - 1 ∨ D.countA X = 0) → i ≠ D.countA X →
      D.tokenAt (D.leftNormaliseLoop fuel X) i (by rw [D.card_leftNormaliseLoop]; exact hiX) =
        D.tokenAt X i hiX := by
    intro fuel; induction fuel with
    | zero => intro X hiX _ _; rfl
    | succ fuel ih =>
      intro X hiX hA hB
      unfold leftNormaliseLoop; dsimp only; split_ifs with heq
      · rfl
      · have h1 := ih (D.leftNormaliseStep X) (by rw [D.card_leftNormaliseStep]; exact hiX)
          (by rw [D.countA_leftNormaliseStep]; exact hA)
          (by rw [D.countA_leftNormaliseStep]; exact hB)
        exact h1.trans (D.tokenAt_leftNormaliseStep_ne X hiX hA hB)
  exact hloop _ I hi hneA hneB

theorem tokenAt_leftNormaliseST_chainA {I : Finset V} (hI : G.IsIndepSet (I : Set V))
    (hA : 0 < D.countA I) :
    let hm : D.countA I - 1 < I.card :=
      lt_of_lt_of_le (Nat.sub_lt hA Nat.one_pos) (D.countA_le_card I)
    let hm' : D.countA I - 1 < (D.leftNormaliseST I).card := by
      rw [D.card_leftNormaliseST]; exact hm
    let rA := D.tokenAt I (D.countA I - 1) hm
    let uA := D.tokenAt (D.leftNormaliseST I) (D.countA I - 1) hm'
    D.leA uA rA ∧ rA ∈ reachableDestST G (D.leftNormaliseST I) uA ∧
      reachableDestST G I rA ⊆ reachableDestST G (D.leftNormaliseST I) uA ∧
      (∀ w ∈ reachableDestST G (D.leftNormaliseST I) uA, w ∈ D.setA → D.leA uA w) := by
  have hloop : ∀ (fuel : ℕ) (X : Finset V) (hX : G.IsIndepSet (X : Set V)) (hAX : 0 < D.countA X),
      let hmX : D.countA X - 1 < X.card :=
        lt_of_lt_of_le (Nat.sub_lt hAX Nat.one_pos) (D.countA_le_card X)
      let hmY : D.countA X - 1 < (D.leftNormaliseLoop fuel X).card := by
        rw [D.card_leftNormaliseLoop]; exact hmX
      let rA := D.tokenAt X (D.countA X - 1) hmX
      let uA := D.tokenAt (D.leftNormaliseLoop fuel X) (D.countA X - 1) hmY
      D.leA uA rA ∧ reachableDestST G X rA ⊆ reachableDestST G (D.leftNormaliseLoop fuel X) uA := by
    intro fuel; induction fuel with
    | zero =>
      intro X hX hAX
      exact ⟨D.leA_refl _, Finset.Subset.refl _⟩
    | succ fuel ih =>
      intro X hX hAX
      unfold leftNormaliseLoop; dsimp only; split_ifs with heq
      · exact ⟨D.leA_refl _, Finset.Subset.refl _⟩
      · set X₁ := D.leftNormaliseStep X
        have hX₁ : G.IsIndepSet (X₁ : Set V) := D.isIndepSet_leftNormaliseStep hX
        have hAX₁ : 0 < D.countA X₁ := by rw [D.countA_leftNormaliseStep]; exact hAX
        have hstep := D.tokenAt_leftNormaliseStep_chainA hX hAX
        have hrest := ih X₁ hX₁ hAX₁
        have hmX : D.countA X - 1 < X.card :=
          lt_of_lt_of_le (Nat.sub_lt hAX Nat.one_pos) (D.countA_le_card X)
        have hmX₁ : D.countA X - 1 < X₁.card := by rw [D.card_leftNormaliseStep]; exact hmX
        have htok₁ : D.tokenAt X₁ (D.countA X₁ - 1)
            (lt_of_lt_of_le (Nat.sub_lt hAX₁ Nat.one_pos) (D.countA_le_card X₁)) =
            D.tokenAt X₁ (D.countA X - 1) hmX₁ :=
          D.tokenAt_congr rfl (by rw [D.countA_leftNormaliseStep]) _ _
        have htokY : D.tokenAt (D.leftNormaliseLoop fuel X₁) (D.countA X₁ - 1)
            (by rw [D.card_leftNormaliseLoop]
                exact lt_of_lt_of_le (Nat.sub_lt hAX₁ Nat.one_pos) (D.countA_le_card X₁)) =
            D.tokenAt (D.leftNormaliseLoop fuel X₁) (D.countA X - 1)
              (by rw [D.card_leftNormaliseLoop]; exact hmX₁) :=
          D.tokenAt_congr rfl (by rw [D.countA_leftNormaliseStep]) _ _
        have hle2 : D.leA
            (D.tokenAt (D.leftNormaliseLoop fuel X₁) (D.countA X - 1)
              (by rw [D.card_leftNormaliseLoop]; exact hmX₁))
            (D.tokenAt X₁ (D.countA X - 1) hmX₁) := by
          rw [← htok₁, ← htokY]; exact hrest.1
        have hsub2 : reachableDestST G X₁ (D.tokenAt X₁ (D.countA X - 1) hmX₁) ⊆
            reachableDestST G (D.leftNormaliseLoop fuel X₁)
              (D.tokenAt (D.leftNormaliseLoop fuel X₁) (D.countA X - 1)
                (by rw [D.card_leftNormaliseLoop]; exact hmX₁)) := by
          rw [← htok₁, ← htokY]; exact hrest.2
        exact ⟨D.leA_trans hle2 hstep.1, hstep.2.2.trans hsub2⟩
  rcases hloop (I.card * Fintype.card V) I hI hA with ⟨hle, hsub⟩
  set hm : D.countA I - 1 < I.card :=
    lt_of_lt_of_le (Nat.sub_lt hA Nat.one_pos) (D.countA_le_card I)
  set S := D.leftNormaliseST I
  have hS : G.IsIndepSet (S : Set V) := D.isIndepSet_leftNormaliseST hI
  have hAS : 0 < D.countA S := by rw [D.countA_leftNormaliseST]; exact hA
  have hfpA : D.leftNormaliseChainA S = S := D.leftNormaliseChainA_leftNormaliseST I
  have hselfS := D.tokenAt_leftNormaliseChainA_self hS hAS
  have htokS : D.tokenAt (D.leftNormaliseChainA S) (D.countA S - 1)
      (by rw [D.card_leftNormaliseChainA]
          exact lt_of_lt_of_le (Nat.sub_lt hAS Nat.one_pos) (D.countA_le_card S)) =
      D.tokenAt S (D.countA I - 1) (by rw [D.card_leftNormaliseST]; exact hm) :=
    D.tokenAt_congr hfpA (by rw [D.countA_leftNormaliseST]) _ _
  have hmin : ∀ w ∈ reachableDestST G S
      (D.tokenAt S (D.countA I - 1) (by rw [D.card_leftNormaliseST]; exact hm)),
      w ∈ D.setA →
      D.leA (D.tokenAt S (D.countA I - 1) (by rw [D.card_leftNormaliseST]; exact hm)) w := by
    have h := hselfS.2.2.2.2.2.2
    rwa [htokS, hfpA] at h
  exact ⟨hle, hsub (self_mem_reachableDestST hI (D.tokenAt_mem hm)), hsub, hmin⟩

theorem tokenAt_leftNormaliseST_chainB {I : Finset V} (hI : G.IsIndepSet (I : Set V))
    (hB : D.countA I < I.card) :
    let hm' : D.countA I < (D.leftNormaliseST I).card := by
      rw [D.card_leftNormaliseST]; exact hB
    let rB := D.tokenAt I (D.countA I) hB
    let uB := D.tokenAt (D.leftNormaliseST I) (D.countA I) hm'
    D.leB uB rB ∧ rB ∈ reachableDestST G (D.leftNormaliseST I) uB ∧
      reachableDestST G I rB ⊆ reachableDestST G (D.leftNormaliseST I) uB ∧
      (∀ w ∈ reachableDestST G (D.leftNormaliseST I) uB, w ∈ D.setB → D.leB uB w) := by
  have hloop : ∀ (fuel : ℕ) (X : Finset V) (hX : G.IsIndepSet (X : Set V))
      (hBX : D.countA X < X.card),
      let hmY : D.countA X < (D.leftNormaliseLoop fuel X).card := by
        rw [D.card_leftNormaliseLoop]; exact hBX
      let rB := D.tokenAt X (D.countA X) hBX
      let uB := D.tokenAt (D.leftNormaliseLoop fuel X) (D.countA X) hmY
      D.leB uB rB ∧ reachableDestST G X rB ⊆ reachableDestST G (D.leftNormaliseLoop fuel X) uB := by
    intro fuel; induction fuel with
    | zero =>
      intro X hX hBX
      exact ⟨D.leB_refl _, Finset.Subset.refl _⟩
    | succ fuel ih =>
      intro X hX hBX
      unfold leftNormaliseLoop; dsimp only; split_ifs with heq
      · exact ⟨D.leB_refl _, Finset.Subset.refl _⟩
      · set X₁ := D.leftNormaliseStep X
        have hX₁ : G.IsIndepSet (X₁ : Set V) := D.isIndepSet_leftNormaliseStep hX
        have hBX₁ : D.countA X₁ < X₁.card := by
          rw [D.countA_leftNormaliseStep, D.card_leftNormaliseStep]; exact hBX
        have hstep := D.tokenAt_leftNormaliseStep_chainB hX hBX
        have hrest := ih X₁ hX₁ hBX₁
        have hmX₁ : D.countA X < X₁.card := by rw [D.card_leftNormaliseStep]; exact hBX
        have htok₁ : D.tokenAt X₁ (D.countA X₁) hBX₁ = D.tokenAt X₁ (D.countA X) hmX₁ :=
          D.tokenAt_congr rfl (by rw [D.countA_leftNormaliseStep]) _ _
        have htokY : D.tokenAt (D.leftNormaliseLoop fuel X₁) (D.countA X₁)
            (by rw [D.card_leftNormaliseLoop]; exact hBX₁) =
            D.tokenAt (D.leftNormaliseLoop fuel X₁) (D.countA X)
              (by rw [D.card_leftNormaliseLoop]; exact hmX₁) :=
          D.tokenAt_congr rfl (by rw [D.countA_leftNormaliseStep]) _ _
        have hle2 : D.leB
            (D.tokenAt (D.leftNormaliseLoop fuel X₁) (D.countA X)
              (by rw [D.card_leftNormaliseLoop]; exact hmX₁))
            (D.tokenAt X₁ (D.countA X) hmX₁) := by
          rw [← htok₁, ← htokY]; exact hrest.1
        have hsub2 : reachableDestST G X₁ (D.tokenAt X₁ (D.countA X) hmX₁) ⊆
            reachableDestST G (D.leftNormaliseLoop fuel X₁)
              (D.tokenAt (D.leftNormaliseLoop fuel X₁) (D.countA X)
                (by rw [D.card_leftNormaliseLoop]; exact hmX₁)) := by
          rw [← htok₁, ← htokY]; exact hrest.2
        exact ⟨D.leB_trans hle2 hstep.1, hstep.2.2.trans hsub2⟩
  rcases hloop (I.card * Fintype.card V) I hI hB with ⟨hle, hsub⟩
  set S := D.leftNormaliseST I
  have hS : G.IsIndepSet (S : Set V) := D.isIndepSet_leftNormaliseST hI
  have hBS : D.countA S < S.card := by
    rw [D.countA_leftNormaliseST, D.card_leftNormaliseST]; exact hB
  have hfpB : D.leftNormaliseChainB S = S := D.leftNormaliseChainB_leftNormaliseST I
  have hselfS := D.tokenAt_leftNormaliseChainB_self hS hBS
  have htokS : D.tokenAt (D.leftNormaliseChainB S) (D.countA S)
      (by rw [D.card_leftNormaliseChainB]; exact hBS) =
      D.tokenAt S (D.countA I) (by rw [D.card_leftNormaliseST]; exact hB) :=
    D.tokenAt_congr hfpB (by rw [D.countA_leftNormaliseST]) _ _
  have hmin : ∀ w ∈ reachableDestST G S
      (D.tokenAt S (D.countA I) (by rw [D.card_leftNormaliseST]; exact hB)),
      w ∈ D.setB →
      D.leB (D.tokenAt S (D.countA I) (by rw [D.card_leftNormaliseST]; exact hB)) w := by
    have h := hselfS.2.2.2.2.2.2
    rwa [htokS, hfpB] at h
  exact ⟨hle, hsub (self_mem_reachableDestST hI (D.tokenAt_mem hB)), hsub, hmin⟩

end Dilworth2Decomposition

end Papers.arxiv_2607_10629

end
