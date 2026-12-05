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

public import Papers.arxiv_2607_10629.Prelims

/-!
# Token Jumping on Threshold Signed and Dilworth-2 Graphs

This module formalizes Section 3 ("On Token Jumping", Dilworth-2 case) and Theorem 1 of Ziad
Ismaili Alaoui, *Independent Set Reconfiguration via Dilworth Decompositions*
(`arXiv:2607.10629v2`), in Lean with standard Lean axioms:

1. **Chain prefixes, leftward moves, and left-normalisation**:
   For a neighborhood-inclusion chain $L = (x_1, \ldots, x_{|L|})$, we define the prefix
   `chainPrefix L t` of its first $t$ vertices, leftward chain moves (`IsLeftwardChainMove`), the
   chain index sum potential $\sum_{w \in I \cap L} \mathrm{idxOf}_L(w)$ (`chainIndexSum`), and the
   left-normalisation operator $\mathrm{L}(I)$ (`Dilworth2Decomposition.leftNormaliseTJ`). We prove
   that a configuration admits no leftward move on $L$ if and only if $I \cap L$ occupies precisely
   the first $t = |I \cap L|$ vertices of $L$, that every leftward move preserves independence and
   strictly decreases the index sum potential, that every independent set $I$ reaches its unique
   left-normalisation $\mathrm{L}(I)$ in at most $|I|$ leftward moves, and that
   $\nabla_I(A) = \nabla_J(A)$ implies $\mathrm{L}(I) = \mathrm{L}(J)$
   (`leftNormaliseTJ_eq_of_countA_eq`).
2. **Greedy $B \to A$ transfers and Observation 1**:
   For a left-normalised independent set $I = \mathrm{L}(I)$ on a Dilworth-2 decomposition
   $V(G) = A \sqcup B$, we define the $B \to A$ transfer operator (`transferBToATJ`), the transfer
   admissibility predicate (`CanTransferBToATJ`), and the attempted transfer $T_{B \to A}(I)$
   (`attemptTransferBToATJ`). We prove Observation 1 (`leftNormaliseTJ_attemptTransferBToATJ` and
   `isIndepSet_insert_firstA_erase_lastB_of_mem_sdiff`) showing that $T_{B \to A}(I)$ preserves
   left-normalisation because the leftmost available destination in $A$ dominates every candidate
   valid destination in $A \setminus I$, and Lemma 2 (`canTransferBToATJ_of_reachable_of_countA_lt`
   and `attemptTransferBToATJ_ne_self_of_reachable_of_countA_lt`) showing that
   $T_{B \to A}(I) \ne I$ whenever a reachable configuration $J$ satisfies
   $\nabla_J(A) > \nabla_I(A)$.
3. **Canonical configurations, component-maximum theorem, and polynomial-time reachability**:
   We formalize the greedy canonicalisation procedure $\mathrm{can}(I)$ (`canonicalTJ`), prove
   Lemma 3 (`countA_canonicalTJ_eq_max'`, `countA_canonicalTJ_eq_sup`, `countA_canonicalTJ_eq_sSup`,
   and `canonicalTJ_eq_prefix_max`), establish the main characterization theorem
   $I \leftrightsquigarrow J \iff \mathrm{can}(I) = \mathrm{can}(J) \iff
   \nabla_{\mathrm{can}(I)}(A) = \nabla_{\mathrm{can}(J)}(A)$ for independent sets of equal
   cardinality (`tokenJumpingReachable_iff_canonicalTJ_eq` and
   `tokenJumpingReachable_iff_countA_canonicalTJ_eq`), provide a computable decision procedure
   (`decideTokenJumping`, `exists_decideTokenJumping_of_isThresholdSignedGraph`) with an explicit
   $O(k) \le O(n)$ step bound, and demonstrate the algorithm on the 12-vertex Figure 1 threshold
   signed graph (`figIntroGraph`).

## Source correspondence

- `tj.tex:5-7` — token count $\nabla_I(X) = |I \cap X|$, leftward moves, left-normalised
  configurations, and attempted inter-chain transfer $T_{B \to A}(I)$.
- `tj.tex:9-37` — canonical configuration $\mathrm{can}(I)$ and Algorithm 1
  (`\textsc{Token-Jumping-Reachability}`).
- `tj.tex:41-47` — Lemma 1: left-normalisation on a chain $X$
  with $\nabla_I(X) = t$ occupies precisely $x_1, \ldots, x_t$ and terminates via decreasing index
  sum.
- `tj.tex:49-55` — Observation 1: attempted transfer
  $T_{B \to A}(I)$ preserves left-normalisation when $I = \mathrm{L}(I)$.
- `tj.tex:59-62` — Corollary 1: $\nabla_I(A) = \nabla_J(A) \implies
  \mathrm{L}(I) = \mathrm{L}(J)$.
- `tj.tex:66-74` — Lemma 2: $T_{B \to A}(I) \ne I$ whenever $I =
  \mathrm{L}(I)$ and a reachable $J$ satisfies $\nabla_J(A) > \nabla_I(A)$.
- `tj.tex:76-84` — Lemma 3: Algorithm 1 computes $\mathrm{can}(I) =
  \bigcup_{i=1}^{m(I)} \{a_i\} \cup \bigcup_{i=1}^{k - m(I)} \{b_i\}$ maximizing $\nabla_J(A)$
  over $\mathcal{C}(I)$, and $I \leftrightsquigarrow J \iff \mathrm{can}(I) = \mathrm{can}(J)$.
- `intro.tex:62-65`, `tj.tex:88-90` — Theorem 1: polynomial-time ($O(nk)$)
  Token Jumping decision procedure on threshold signed / Dilworth-2 graphs.
-/

@[expose] public section

namespace Papers.arxiv_2607_10629

variable {V : Type*}

/-! ### 1. Chain Prefixes, Leftward Moves, and Left-Normalisation -/

/-- `TokenJumpingStepsWithin G n I J` states that `J` can be reached from `I` in at most `n`
`TokenJumpingStep` moves. -/
inductive TokenJumpingStepsWithin [DecidableEq V] (G : SimpleGraph V) :
    ℕ → Finset V → Finset V → Prop
  | refl (n : ℕ) (I : Finset V) : TokenJumpingStepsWithin G n I I
  | step {n : ℕ} {I J K : Finset V} (hstep : TokenJumpingStep G I J)
      (hrest : TokenJumpingStepsWithin G n J K) : TokenJumpingStepsWithin G (n + 1) I K

theorem TokenJumpingStepsWithin.mono [DecidableEq V] {G : SimpleGraph V} {m n : ℕ} {I J : Finset V}
    (h : TokenJumpingStepsWithin G m I J) (hmn : m ≤ n) : TokenJumpingStepsWithin G n I J := by
  induction h generalizing n with
  | refl _ I => exact .refl n I
  | @step m I J K hstep _ ih =>
    rcases n with _ | n
    · omega
    · exact .step hstep (ih (Nat.le_of_succ_le_succ hmn))

theorem TokenJumpingStepsWithin.trans [DecidableEq V] {G : SimpleGraph V} {m n : ℕ}
    {I J K : Finset V} (h₁ : TokenJumpingStepsWithin G m I J)
    (h₂ : TokenJumpingStepsWithin G n J K) : TokenJumpingStepsWithin G (m + n) I K := by
  induction h₁ with
  | refl m I => rw [Nat.add_comm]; exact h₂.mono (Nat.le_add_right n m)
  | @step m I J _ hstep _ ih => rw [Nat.succ_add]; exact .step hstep (ih h₂)

theorem TokenJumpingStepsWithin.tokenJumpingReachable [DecidableEq V] {G : SimpleGraph V} {n : ℕ}
    {I J : Finset V} (hI : G.IsIndepSet (I : Set V)) (h : TokenJumpingStepsWithin G n I J) :
    TokenJumpingReachable G I J := by
  induction h with
  | refl _ I => exact TokenJumpingReachable.refl hI
  | step hstep _ ih => exact hstep.tokenJumpingReachable.trans (ih hstep.isIndepSet_right)

/-- The prefix Finset `(L.take t).toFinset` of the first `t` vertices $(x_1, \ldots, x_t)$ of a
chain `L`. -/
def chainPrefix [DecidableEq V] (L : List V) (t : ℕ) : Finset V := (L.take t).toFinset
theorem chainPrefix_def [DecidableEq V] (L : List V) (t : ℕ) :
    chainPrefix L t = (L.take t).toFinset := rfl
@[simp, grind =] theorem mem_chainPrefix [DecidableEq V] {L : List V} {t : ℕ} {v : V} :
    v ∈ chainPrefix L t ↔ v ∈ L.take t := List.mem_toFinset
@[simp] theorem chainPrefix_zero [DecidableEq V] (L : List V) : chainPrefix L 0 = ∅ := rfl

theorem chainPrefix_subset_toFinset [DecidableEq V] (L : List V) (t : ℕ) :
    chainPrefix L t ⊆ L.toFinset :=
  fun _ hv ↦ List.mem_toFinset.mpr (List.mem_of_mem_take (mem_chainPrefix.mp hv))

@[simp] theorem chainPrefix_inter_toFinset [DecidableEq V] (L : List V) (t : ℕ) :
    chainPrefix L t ∩ L.toFinset = chainPrefix L t :=
  Finset.inter_eq_left.mpr (chainPrefix_subset_toFinset L t)

/-- If `L` has no duplicate vertices and `t ≤ L.length`, `chainPrefix L t` has cardinality `t`. -/
theorem card_chainPrefix_of_nodup [DecidableEq V] {L : List V} (hL : L.Nodup) {t : ℕ}
    (ht : t ≤ L.length) : (chainPrefix L t).card = t := by
  rw [chainPrefix, List.toFinset_card_of_nodup hL.take, List.length_take_of_le ht]

/-- In a duplicate-free chain `L`, a vertex `v ∈ L` belongs to `chainPrefix L t` if and only if its
0-based index `L.idxOf v` is strictly less than `t`. -/
theorem mem_chainPrefix_iff_idxOf_lt [DecidableEq V] {L : List V} (hL : L.Nodup) {t : ℕ} {v : V}
    (hv : v ∈ L.toFinset) : v ∈ chainPrefix L t ↔ L.idxOf v < t := by
  rw [mem_chainPrefix]; constructor
  · intro htake
    rcases List.mem_iff_getElem.mp htake with ⟨i, hi, hget⟩
    rw [List.getElem_take] at hget; rw [List.length_take] at hi
    have hiL : i < L.length := lt_of_lt_of_le hi (Nat.min_le_right t L.length)
    have hit : i < t := lt_of_lt_of_le hi (Nat.min_le_left t L.length)
    rwa [← hget, hL.idxOf_getElem i hiL]
  · intro hlt
    have hiL : L.idxOf v < L.length := List.idxOf_lt_length_of_mem (List.mem_toFinset.mp hv)
    have hit : L.idxOf v < (L.take t).length := by rw [List.length_take]; exact lt_min hlt hiL
    exact List.mem_iff_getElem.mpr ⟨L.idxOf v, hit, by rw [List.getElem_take, List.getElem_idxOf]⟩

theorem getElem_mem_chainPrefix [DecidableEq V] {L : List V} {i t : ℕ}
    (hi : i < L.length) (hit : i < t) : L[i] ∈ chainPrefix L t := by
  rw [mem_chainPrefix, List.mem_iff_getElem]
  exact ⟨i, by rw [List.length_take]; exact lt_min hit hi, by simp⟩

theorem getElem_notMem_chainPrefix_of_nodup [DecidableEq V] {L : List V} (hL : L.Nodup)
    {i t : ℕ} (hi : i < L.length) (hti : t ≤ i) : L[i] ∉ chainPrefix L t := by
  have hmem : L[i] ∈ L.toFinset := List.mem_toFinset.mpr (List.getElem_mem hi)
  rw [mem_chainPrefix_iff_idxOf_lt hL hmem, hL.idxOf_getElem i hi]; omega

theorem chainPrefix_succ_of_nodup [DecidableEq V] {L : List V} (hL : L.Nodup) {t : ℕ}
    (ht : t < L.length) : chainPrefix L (t + 1) = insert L[t] (chainPrefix L t) := by
  ext v; by_cases hv : v ∈ L.toFinset
  · rw [Finset.mem_insert, mem_chainPrefix_iff_idxOf_lt hL hv, mem_chainPrefix_iff_idxOf_lt hL hv]
    have hiL : L.idxOf v < L.length := List.idxOf_lt_length_of_mem (List.mem_toFinset.mp hv)
    constructor
    · intro hlt
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
      · exact Or.inr hlt'
      · left; rw [← List.getElem_idxOf hiL]; simp [heq]
    · rintro (rfl | hlt)
      · rw [hL.idxOf_getElem t ht]; exact Nat.lt_succ_self t
      · exact Nat.lt_succ_of_lt hlt
  · simp only [Finset.mem_insert]
    have hnot1 : v ∉ chainPrefix L (t + 1) := fun h ↦ hv (chainPrefix_subset_toFinset L (t + 1) h)
    have hnot2 : v ∉ chainPrefix L t := fun h ↦ hv (chainPrefix_subset_toFinset L t h)
    have hne : v ≠ L[t] := fun h ↦ hv (h ▸ List.mem_toFinset.mpr (List.getElem_mem ht))
    tauto

/-- A leftward move in a chain `L` replaces an occupied vertex `v ∈ I ∩ L` with an unoccupied
vertex `u ∈ L \ I` strictly to the left of `v` in `L` (`L.idxOf u < L.idxOf v`). -/
def IsLeftwardChainMove [DecidableEq V] (L : List V) (I J : Finset V) : Prop :=
  ∃ u ∈ L.toFinset, ∃ v ∈ L.toFinset,
    v ∈ I ∧ u ∉ I ∧ L.idxOf u < L.idxOf v ∧ J = insert u (I.erase v)
theorem isLeftwardChainMove_def [DecidableEq V] (L : List V) (I J : Finset V) :
    IsLeftwardChainMove L I J =
      (∃ u ∈ L.toFinset, ∃ v ∈ L.toFinset,
        v ∈ I ∧ u ∉ I ∧ L.idxOf u < L.idxOf v ∧ J = insert u (I.erase v)) := rfl
@[simp, grind =] theorem isLeftwardChainMove_iff [DecidableEq V] {L : List V} {I J : Finset V} :
    IsLeftwardChainMove L I J ↔
      ∃ u ∈ L.toFinset, ∃ v ∈ L.toFinset,
        v ∈ I ∧ u ∉ I ∧ L.idxOf u < L.idxOf v ∧ J = insert u (I.erase v) := Iff.rfl

/-- Every leftward move in a neighborhood-inclusion chain `L` preserves independence. -/
theorem IsLeftwardChainMove.isIndepSet [DecidableEq V] {G : SimpleGraph V} {L : List V}
    {I J : Finset V} (hL : IsNeighborhoodChain G L) (hI : G.IsIndepSet (I : Set V))
    (hmove : IsLeftwardChainMove L I J) : G.IsIndepSet (J : Set V) := by
  rcases hmove with ⟨u, huL, v, hvL, hvI, _, hlt, rfl⟩
  have hu_idx : L.idxOf u < L.length := List.idxOf_lt_length_of_mem (List.mem_toFinset.mp huL)
  have hv_idx : L.idxOf v < L.length := List.idxOf_lt_length_of_mem (List.mem_toFinset.mp hvL)
  have hdom : Dominates G u v := by
    have h := hL.vicinalLe_of_le
      (i := ⟨L.idxOf u, hu_idx⟩) (j := ⟨L.idxOf v, hv_idx⟩) (le_of_lt hlt)
    simp only [Fin.getElem_fin] at h
    rwa [List.getElem_idxOf hu_idx, List.getElem_idxOf hv_idx] at h
  exact IsIndepSet.insert_erase_of_dominates hI hvI hdom

/-- Every leftward move from an independent set `I` in a neighborhood-inclusion chain `L` is a valid
`TokenJumpingStep`. -/
theorem IsLeftwardChainMove.tokenJumpingStep [DecidableEq V] {G : SimpleGraph V} {L : List V}
    {I J : Finset V} (hL : IsNeighborhoodChain G L) (hI : G.IsIndepSet (I : Set V))
    (hmove : IsLeftwardChainMove L I J) : TokenJumpingStep G I J := by
  have hJ : G.IsIndepSet (J : Set V) := hmove.isIndepSet hL hI
  rcases hmove with ⟨u, _, v, _, hvI, huI, _, hJeq⟩
  exact ⟨hI, hJ, v, hvI, u, huI, hJeq⟩

theorem IsLeftwardChainMove.inter_toFinset_eq [DecidableEq V] {L : List V} {I J : Finset V}
    {u v : V} (huL : u ∈ L.toFinset) (hJ : J = insert u (I.erase v)) :
    J ∩ L.toFinset = insert u ((I ∩ L.toFinset).erase v) := by
  subst hJ; ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
  exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim Or.inl (fun ⟨hxv, hxI⟩ ↦ Or.inr ⟨hxv, hxI, h2⟩),
    fun h ↦ h.elim (fun hxu ↦ ⟨Or.inl hxu, hxu ▸ huL⟩)
      (fun ⟨hxv, hxI, hxL⟩ ↦ ⟨Or.inr ⟨hxv, hxI⟩, hxL⟩)⟩

/-- A leftward move in `L` preserves the number of tokens on `L`. -/
theorem IsLeftwardChainMove.card_inter_toFinset [DecidableEq V] {L : List V} {I J : Finset V}
    (hmove : IsLeftwardChainMove L I J) :
    (J ∩ L.toFinset).card = (I ∩ L.toFinset).card := by
  rcases hmove with ⟨u, huL, v, hvL, hvI, huI, _, hJ⟩
  rw [IsLeftwardChainMove.inter_toFinset_eq huL hJ]
  have hv_mem : v ∈ I ∩ L.toFinset := Finset.mem_inter.mpr ⟨hvI, hvL⟩
  have hu_notMem : u ∉ (I ∩ L.toFinset).erase v :=
    fun hmem ↦ huI (Finset.mem_inter.mp (Finset.mem_of_mem_erase hmem)).1
  rw [Finset.card_insert_of_notMem hu_notMem, Finset.card_erase_add_one hv_mem]

/-- A leftward move in `L` leaves all tokens outside `L` unchanged. -/
theorem IsLeftwardChainMove.sdiff_toFinset [DecidableEq V] {L : List V} {I J : Finset V}
    (hmove : IsLeftwardChainMove L I J) : J \ L.toFinset = I \ L.toFinset := by
  rcases hmove with ⟨u, huL, v, hvL, _, _, _, rfl⟩
  ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
  exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim (fun hxu ↦ (h2 (hxu ▸ huL)).elim) (fun ⟨_, hxI⟩ ↦ ⟨hxI, h2⟩),
    fun ⟨hxI, hxL⟩ ↦ ⟨Or.inr ⟨fun h ↦ hxL (h ▸ hvL), hxI⟩, hxL⟩⟩

/-- The sum of 0-based chain indices $\sum_{w \in I \cap L} \mathrm{idxOf}_L(w)$ of tokens of `I` on
`L`. -/
def chainIndexSum [DecidableEq V] (L : List V) (I : Finset V) : ℕ :=
  ∑ w ∈ I ∩ L.toFinset, L.idxOf w
theorem chainIndexSum_def [DecidableEq V] (L : List V) (I : Finset V) :
    chainIndexSum L I = ∑ w ∈ I ∩ L.toFinset, L.idxOf w := rfl

/-- Every leftward move in `L` strictly decreases `chainIndexSum L`. -/
theorem IsLeftwardChainMove.chainIndexSum_lt [DecidableEq V] {L : List V} {I J : Finset V}
    (hmove : IsLeftwardChainMove L I J) : chainIndexSum L J < chainIndexSum L I := by
  rcases hmove with ⟨u, huL, v, hvL, hvI, huI, hlt, hJ⟩
  unfold chainIndexSum; rw [IsLeftwardChainMove.inter_toFinset_eq huL hJ]
  have hv_mem : v ∈ I ∩ L.toFinset := Finset.mem_inter.mpr ⟨hvI, hvL⟩
  have hu_notMem : u ∉ (I ∩ L.toFinset).erase v :=
    fun hmem ↦ huI (Finset.mem_inter.mp (Finset.mem_of_mem_erase hmem)).1
  rw [Finset.sum_insert hu_notMem, ← Finset.add_sum_erase (I ∩ L.toFinset) _ hv_mem]; omega

/-- A configuration `I` is left-normalised on a chain `L` if no leftward move in `L` is possible
from `I`. -/
def IsChainLeftNormalised [DecidableEq V] (L : List V) (I : Finset V) : Prop :=
  ¬ ∃ J, IsLeftwardChainMove L I J
theorem isChainLeftNormalised_def [DecidableEq V] (L : List V) (I : Finset V) :
    IsChainLeftNormalised L I = ¬ ∃ J, IsLeftwardChainMove L I J := rfl
@[simp, grind =] theorem isChainLeftNormalised_iff [DecidableEq V] {L : List V} {I : Finset V} :
    IsChainLeftNormalised L I ↔ ¬ ∃ J, IsLeftwardChainMove L I J := Iff.rfl

/-- If `I ∩ L.toFinset` is not equal to `chainPrefix L (I ∩ L.toFinset).card`, there exists a
leftward move in `L` moving an occupied token outside `chainPrefix L t` to an unoccupied vertex
inside `chainPrefix L t`. -/
theorem exists_isLeftwardChainMove_of_ne_chainPrefix [DecidableEq V] {L : List V} (hL : L.Nodup)
    {I : Finset V} (hne : I ∩ L.toFinset ≠ chainPrefix L (I ∩ L.toFinset).card) :
    ∃ u ∈ chainPrefix L (I ∩ L.toFinset).card \ (I ∩ L.toFinset),
      ∃ v ∈ (I ∩ L.toFinset) \ chainPrefix L (I ∩ L.toFinset).card,
        IsLeftwardChainMove L I (insert u (I.erase v)) := by
  set t := (I ∩ L.toFinset).card
  have ht_le : t ≤ L.length := by
    rw [← List.toFinset_card_of_nodup hL]; exact Finset.card_le_card Finset.inter_subset_right
  have hcard : (chainPrefix L t).card = t := card_chainPrefix_of_nodup hL ht_le
  have hnot_sub1 : ¬ (I ∩ L.toFinset ⊆ chainPrefix L t) :=
    fun hsub ↦ hne (Finset.eq_of_subset_of_card_le hsub (by rw [hcard]))
  have hnot_sub2 : ¬ (chainPrefix L t ⊆ I ∩ L.toFinset) :=
    fun hsub ↦ hne (Finset.eq_of_subset_of_card_le hsub (by rw [hcard])).symm
  rcases Finset.not_subset.mp hnot_sub1 with ⟨v, hv_inter, hv_not_pref⟩
  rcases Finset.not_subset.mp hnot_sub2 with ⟨u, hu_pref, hu_not_inter⟩
  have hvI : v ∈ I := (Finset.mem_inter.mp hv_inter).1
  have hvL : v ∈ L.toFinset := (Finset.mem_inter.mp hv_inter).2
  have huL : u ∈ L.toFinset := chainPrefix_subset_toFinset L t hu_pref
  have huI : u ∉ I := fun h ↦ hu_not_inter (Finset.mem_inter.mpr ⟨h, huL⟩)
  have hu_lt : L.idxOf u < t := (mem_chainPrefix_iff_idxOf_lt hL huL).mp hu_pref
  have hv_ge : t ≤ L.idxOf v := by
    have hnot : ¬ L.idxOf v < t :=
      fun h ↦ hv_not_pref ((mem_chainPrefix_iff_idxOf_lt hL hvL).mpr h)
    omega
  refine ⟨u, Finset.mem_sdiff.mpr ⟨hu_pref, hu_not_inter⟩,
    v, Finset.mem_sdiff.mpr ⟨hv_inter, hv_not_pref⟩,
    u, huL, v, hvL, hvI, huI, lt_of_lt_of_le hu_lt hv_ge, rfl⟩

/-- **Left-Normalisation Characterization on a Chain**:
For any duplicate-free chain `L` and configuration `I` with $t = |I \cap L|$, no leftward move in
`L` is possible from `I` if and only if $I \cap L$ occupies precisely the first $t$ vertices
`chainPrefix L t` of `L`. -/
theorem not_exists_isLeftwardChainMove_iff [DecidableEq V] {L : List V} (hL : L.Nodup)
    (I : Finset V) :
    (¬ ∃ J, IsLeftwardChainMove L I J) ↔
      I ∩ L.toFinset = chainPrefix L (I ∩ L.toFinset).card := by
  constructor
  · intro hno; by_contra hne
    rcases exists_isLeftwardChainMove_of_ne_chainPrefix hL hne with ⟨u, _, v, _, hmove⟩
    exact hno ⟨insert u (I.erase v), hmove⟩
  · rintro heq ⟨J, u, huL, v, hvL, hvI, huI, hlt, _⟩
    have hv_pref : v ∈ chainPrefix L (I ∩ L.toFinset).card :=
      heq ▸ Finset.mem_inter.mpr ⟨hvI, hvL⟩
    have hv_idx : L.idxOf v < (I ∩ L.toFinset).card :=
      (mem_chainPrefix_iff_idxOf_lt hL hvL).mp hv_pref
    have hu_pref : u ∈ chainPrefix L (I ∩ L.toFinset).card :=
      (mem_chainPrefix_iff_idxOf_lt hL huL).mpr (lt_trans hlt hv_idx)
    rw [← heq] at hu_pref; exact huI (Finset.mem_inter.mp hu_pref).1

theorem isChainLeftNormalised_iff_inter_eq_chainPrefix [DecidableEq V] {L : List V} (hL : L.Nodup)
    (I : Finset V) :
    IsChainLeftNormalised L I ↔
      I ∩ L.toFinset = chainPrefix L (I ∩ L.toFinset).card :=
  not_exists_isLeftwardChainMove_iff hL I

/-- **Lemma 1 (`lem:left-normalisation`)**: Every terminal left-normalisation `J` reached from `I`
by any finite sequence of leftward moves in a duplicate-free chain `L` occupies precisely the first
`t = (I ∩ L.toFinset).card` vertices `chainPrefix L t` of `L`. -/
theorem inter_eq_chainPrefix_of_reflTransGen_isLeftwardChainMove_of_isChainLeftNormalised
    [DecidableEq V] {L : List V} (hL : L.Nodup) {I J : Finset V}
    (hseq : Relation.ReflTransGen (IsLeftwardChainMove L) I J)
    (hnorm : IsChainLeftNormalised L J) :
    J ∩ L.toFinset = chainPrefix L (I ∩ L.toFinset).card := by
  have hcard : (J ∩ L.toFinset).card = (I ∩ L.toFinset).card := by
    clear hnorm
    induction hseq with
    | refl => rfl
    | tail _ hmove ih => exact hmove.card_inter_toFinset.trans ih
  rw [← hcard]
  exact (isChainLeftNormalised_iff_inter_eq_chainPrefix hL J).mp hnorm

private theorem exists_leftwardChainMove_seq_aux [DecidableEq V] {G : SimpleGraph V} {L : List V}
    (hL : IsNeighborhoodChain G L) :
    ∀ (m : ℕ) (I : Finset V),
      ((I ∩ L.toFinset) \ chainPrefix L (I ∩ L.toFinset).card).card = m →
      G.IsIndepSet (I : Set V) →
      Relation.ReflTransGen (IsLeftwardChainMove L) I
        ((I \ L.toFinset) ∪ chainPrefix L (I ∩ L.toFinset).card) ∧
      TokenJumpingStepsWithin G m I
        ((I \ L.toFinset) ∪ chainPrefix L (I ∩ L.toFinset).card) := by
  intro m; induction m with
  | zero =>
    intro I hm _
    have heq : I ∩ L.toFinset = chainPrefix L (I ∩ L.toFinset).card := by
      have hsub : I ∩ L.toFinset ⊆ chainPrefix L (I ∩ L.toFinset).card :=
        Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hm)
      have ht_le : (I ∩ L.toFinset).card ≤ L.length := by
        rw [← List.toFinset_card_of_nodup hL.nodup]
        exact Finset.card_le_card Finset.inter_subset_right
      exact Finset.eq_of_subset_of_card_le hsub
        (by rw [card_chainPrefix_of_nodup hL.nodup ht_le])
    have hIeq : (I \ L.toFinset) ∪ chainPrefix L (I ∩ L.toFinset).card = I := by
      rw [← heq, Finset.sdiff_union_inter]
    rw [hIeq]; exact ⟨Relation.ReflTransGen.refl, .refl 0 I⟩
  | succ m ih =>
    intro I hm hI
    have hne : I ∩ L.toFinset ≠ chainPrefix L (I ∩ L.toFinset).card := by
      intro heq; nth_rw 1 [heq] at hm; rw [Finset.sdiff_self, Finset.card_empty] at hm; omega
    rcases exists_isLeftwardChainMove_of_ne_chainPrefix hL.nodup hne with
      ⟨u, hu_sdiff, v, hv_sdiff, hmove⟩
    set J := insert u (I.erase v)
    have hu_pref : u ∈ chainPrefix L (I ∩ L.toFinset).card := (Finset.mem_sdiff.mp hu_sdiff).1
    have huL : u ∈ L.toFinset := chainPrefix_subset_toFinset L _ hu_pref
    have hJ : G.IsIndepSet (J : Set V) := hmove.isIndepSet hL hI
    have hstep : TokenJumpingStep G I J := hmove.tokenJumpingStep hL hI
    have hsdiff : J \ L.toFinset = I \ L.toFinset := hmove.sdiff_toFinset
    have hcard : (J ∩ L.toFinset).card = (I ∩ L.toFinset).card := hmove.card_inter_toFinset
    have hJsdiff : (J ∩ L.toFinset) \ chainPrefix L (J ∩ L.toFinset).card =
        ((I ∩ L.toFinset) \ chainPrefix L (I ∩ L.toFinset).card).erase v := by
      rw [hcard, IsLeftwardChainMove.inter_toFinset_eq huL rfl]
      ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim (fun hxu ↦ (h2 (hxu ▸ hu_pref)).elim)
        (fun ⟨hxv, hx⟩ ↦ ⟨hxv, hx, h2⟩),
        fun ⟨hxv, hx, h2⟩ ↦ ⟨Or.inr ⟨hxv, hx⟩, h2⟩⟩
    have hmJ : ((J ∩ L.toFinset) \ chainPrefix L (J ∩ L.toFinset).card).card = m := by
      rw [hJsdiff]; have := Finset.card_erase_add_one hv_sdiff; omega
    rcases ih J hmJ hJ with ⟨hseqJ, hstepsJ⟩
    rw [hsdiff, hcard] at hseqJ hstepsJ
    exact ⟨Relation.ReflTransGen.head hmove hseqJ, .step hstep hstepsJ⟩

/-- Every independent set `I` can be transformed by a finite sequence of leftward moves in a
neighborhood-inclusion chain `L` into `(I \ L.toFinset) ∪ chainPrefix L (I ∩ L.toFinset).card`. -/
theorem exists_leftwardChainMove_seq_to_chainPrefix [DecidableEq V] {G : SimpleGraph V}
    {L : List V} (hL : IsNeighborhoodChain G L) {I : Finset V} (hI : G.IsIndepSet (I : Set V)) :
    Relation.ReflTransGen (IsLeftwardChainMove L) I
      ((I \ L.toFinset) ∪ chainPrefix L (I ∩ L.toFinset).card) :=
  (exists_leftwardChainMove_seq_aux hL _ I rfl hI).1

/-- Left-normalising an independent set `I` along a neighborhood-inclusion chain `L` takes at most
`(I ∩ L.toFinset).card` Token Jumping steps. -/
theorem tokenJumpingStepsWithin_sdiff_union_chainPrefix [DecidableEq V] {G : SimpleGraph V}
    {L : List V} (hL : IsNeighborhoodChain G L) {I : Finset V} (hI : G.IsIndepSet (I : Set V)) :
    TokenJumpingStepsWithin G (I ∩ L.toFinset).card I
      ((I \ L.toFinset) ∪ chainPrefix L (I ∩ L.toFinset).card) :=
  (exists_leftwardChainMove_seq_aux hL _ I rfl hI).2.mono
    (Finset.card_le_card Finset.sdiff_subset)

/-- Left-normalising an independent set `I` along a neighborhood-inclusion chain `L` yields a valid
`TokenJumpingReachable` target `(I \ L.toFinset) ∪ chainPrefix L (I ∩ L.toFinset).card`. -/
theorem tokenJumpingReachable_sdiff_union_chainPrefix [DecidableEq V] {G : SimpleGraph V}
    {L : List V} (hL : IsNeighborhoodChain G L) {I : Finset V} (hI : G.IsIndepSet (I : Set V)) :
    TokenJumpingReachable G I ((I \ L.toFinset) ∪ chainPrefix L (I ∩ L.toFinset).card) :=
  (tokenJumpingStepsWithin_sdiff_union_chainPrefix hL hI).tokenJumpingReachable hI

/-! #### 1.1 Left-Normalisation on a Dilworth-2 Decomposition -/

namespace Dilworth2Decomposition

variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} (D : Dilworth2Decomposition G)

/-- The prefix of the first `t` vertices of `D.chainA`. -/
def prefixA (t : ℕ) : Finset V := chainPrefix D.chainA t
/-- The prefix of the first `t` vertices of `D.chainB`. -/
def prefixB (t : ℕ) : Finset V := chainPrefix D.chainB t
theorem prefixA_def (t : ℕ) : D.prefixA t = chainPrefix D.chainA t := rfl
theorem prefixB_def (t : ℕ) : D.prefixB t = chainPrefix D.chainB t := rfl

theorem prefixA_subset_setA (t : ℕ) : D.prefixA t ⊆ D.setA :=
  chainPrefix_subset_toFinset D.chainA t
theorem prefixB_subset_setB (t : ℕ) : D.prefixB t ⊆ D.setB :=
  chainPrefix_subset_toFinset D.chainB t

@[simp] theorem prefixA_inter_setA (t : ℕ) : D.prefixA t ∩ D.setA = D.prefixA t :=
  Finset.inter_eq_left.mpr (D.prefixA_subset_setA t)
@[simp] theorem prefixB_inter_setB (t : ℕ) : D.prefixB t ∩ D.setB = D.prefixB t :=
  Finset.inter_eq_left.mpr (D.prefixB_subset_setB t)

theorem disjoint_prefixA_setB (t : ℕ) : Disjoint (D.prefixA t) D.setB :=
  D.disjoint_setA_setB.mono_left (D.prefixA_subset_setA t)
theorem disjoint_prefixB_setA (t : ℕ) : Disjoint (D.prefixB t) D.setA :=
  D.disjoint_setA_setB.symm.mono_left (D.prefixB_subset_setB t)
theorem disjoint_prefixA_prefixB (tA tB : ℕ) : Disjoint (D.prefixA tA) (D.prefixB tB) :=
  D.disjoint_setA_setB.mono (D.prefixA_subset_setA tA) (D.prefixB_subset_setB tB)

@[simp] theorem prefixA_inter_setB (t : ℕ) : D.prefixA t ∩ D.setB = ∅ :=
  Finset.disjoint_iff_inter_eq_empty.mp (D.disjoint_prefixA_setB t)
@[simp] theorem prefixB_inter_setA (t : ℕ) : D.prefixB t ∩ D.setA = ∅ :=
  Finset.disjoint_iff_inter_eq_empty.mp (D.disjoint_prefixB_setA t)

theorem card_prefixA {t : ℕ} (ht : t ≤ D.chainA.length) : (D.prefixA t).card = t :=
  card_chainPrefix_of_nodup D.nodupA ht
theorem card_prefixB {t : ℕ} (ht : t ≤ D.chainB.length) : (D.prefixB t).card = t :=
  card_chainPrefix_of_nodup D.nodupB ht

theorem mem_prefixA_iff {t : ℕ} {v : V} :
    v ∈ D.prefixA t ↔ v ∈ D.setA ∧ D.indexA v < t :=
  ⟨fun hv ↦ ⟨D.prefixA_subset_setA t hv,
      (mem_chainPrefix_iff_idxOf_lt D.nodupA (D.prefixA_subset_setA t hv)).mp hv⟩,
    fun ⟨hvA, hlt⟩ ↦ (mem_chainPrefix_iff_idxOf_lt D.nodupA hvA).mpr hlt⟩

theorem mem_prefixB_iff {t : ℕ} {v : V} :
    v ∈ D.prefixB t ↔ v ∈ D.setB ∧ D.indexB v < t :=
  ⟨fun hv ↦ ⟨D.prefixB_subset_setB t hv,
      (mem_chainPrefix_iff_idxOf_lt D.nodupB (D.prefixB_subset_setB t hv)).mp hv⟩,
    fun ⟨hvB, hlt⟩ ↦ (mem_chainPrefix_iff_idxOf_lt D.nodupB hvB).mpr hlt⟩

theorem countA_le_length (I : Finset V) : D.countA I ≤ D.chainA.length := by
  rw [← D.card_setA]; exact Finset.card_le_card Finset.inter_subset_right
theorem countB_le_length (I : Finset V) : D.countB I ≤ D.chainB.length := by
  rw [← D.card_setB]; exact Finset.card_le_card Finset.inter_subset_right

@[simp] theorem sdiff_setA_eq_tokensB (I : Finset V) : I \ D.setA = D.tokensB I := by
  ext v; simp [D.tokensB_def, D.mem_setB_iff_not_mem_setA]
@[simp] theorem sdiff_setB_eq_tokensA (I : Finset V) : I \ D.setB = D.tokensA I := by
  ext v; simp [D.tokensA_def, D.mem_setA_iff_not_mem_setB]

/-- A configuration `I` is left-normalised with respect to `D` if neither `D.chainA` nor `D.chainB`
admits a leftward move from `I`. -/
def IsLeftNormalisedTJ (I : Finset V) : Prop :=
  (¬ ∃ J, IsLeftwardChainMove D.chainA I J) ∧ (¬ ∃ J, IsLeftwardChainMove D.chainB I J)
theorem isLeftNormalisedTJ_def (I : Finset V) :
    D.IsLeftNormalisedTJ I =
      ((¬ ∃ J, IsLeftwardChainMove D.chainA I J) ∧
        (¬ ∃ J, IsLeftwardChainMove D.chainB I J)) := rfl
@[simp, grind =] theorem isLeftNormalisedTJ_iff {I : Finset V} :
    D.IsLeftNormalisedTJ I ↔
      (¬ ∃ J, IsLeftwardChainMove D.chainA I J) ∧
        (¬ ∃ J, IsLeftwardChainMove D.chainB I J) := Iff.rfl

/-- The explicit left-normalisation operator $\mathrm{L}(I)$, placing the $\nabla_I(A)$ tokens on
`A` at the first $\nabla_I(A)$ vertices of `D.chainA` and the $\nabla_I(B)$ tokens on `B` at the
first $\nabla_I(B)$ vertices of `D.chainB`. -/
def leftNormaliseTJ (I : Finset V) : Finset V :=
  D.prefixA (D.countA I) ∪ D.prefixB (D.countB I)
theorem leftNormaliseTJ_def (I : Finset V) :
    D.leftNormaliseTJ I = D.prefixA (D.countA I) ∪ D.prefixB (D.countB I) := rfl

theorem isLeftNormalisedTJ_iff_tokens_eq (I : Finset V) :
    D.IsLeftNormalisedTJ I ↔
      D.tokensA I = D.prefixA (D.countA I) ∧ D.tokensB I = D.prefixB (D.countB I) := by
  rw [IsLeftNormalisedTJ, not_exists_isLeftwardChainMove_iff D.nodupA,
    not_exists_isLeftwardChainMove_iff D.nodupB]; rfl

@[simp] theorem tokensA_leftNormaliseTJ (I : Finset V) :
    D.tokensA (D.leftNormaliseTJ I) = D.prefixA (D.countA I) := by
  simp [D.tokensA_def, leftNormaliseTJ, Finset.union_inter_distrib_right]

@[simp] theorem tokensB_leftNormaliseTJ (I : Finset V) :
    D.tokensB (D.leftNormaliseTJ I) = D.prefixB (D.countB I) := by
  simp [D.tokensB_def, leftNormaliseTJ, Finset.union_inter_distrib_right]

/-- A configuration `I` is left-normalised if and only if $I = \mathrm{L}(I)$. -/
theorem isLeftNormalisedTJ_iff_eq_leftNormaliseTJ (I : Finset V) :
    D.IsLeftNormalisedTJ I ↔ I = D.leftNormaliseTJ I := by
  rw [D.isLeftNormalisedTJ_iff_tokens_eq]; constructor
  · rintro ⟨hA, hB⟩; rw [leftNormaliseTJ, ← hA, ← hB, D.tokensA_union_tokensB]
  · intro hI
    exact ⟨(congr_arg D.tokensA hI).trans (D.tokensA_leftNormaliseTJ I),
      (congr_arg D.tokensB hI).trans (D.tokensB_leftNormaliseTJ I)⟩

@[simp] theorem countA_leftNormaliseTJ (I : Finset V) :
    D.countA (D.leftNormaliseTJ I) = D.countA I := by
  change (D.tokensA (D.leftNormaliseTJ I)).card = D.countA I
  rw [D.tokensA_leftNormaliseTJ, D.card_prefixA (D.countA_le_length I)]

@[simp] theorem countB_leftNormaliseTJ (I : Finset V) :
    D.countB (D.leftNormaliseTJ I) = D.countB I := by
  change (D.tokensB (D.leftNormaliseTJ I)).card = D.countB I
  rw [D.tokensB_leftNormaliseTJ, D.card_prefixB (D.countB_le_length I)]

@[simp] theorem card_leftNormaliseTJ (I : Finset V) :
    (D.leftNormaliseTJ I).card = I.card := by
  rw [← D.countA_add_countB (D.leftNormaliseTJ I), D.countA_leftNormaliseTJ,
    D.countB_leftNormaliseTJ, D.countA_add_countB]

@[simp] theorem leftNormaliseTJ_idem (I : Finset V) :
    D.leftNormaliseTJ (D.leftNormaliseTJ I) = D.leftNormaliseTJ I := by
  nth_rw 1 [leftNormaliseTJ]
  rw [D.countA_leftNormaliseTJ, D.countB_leftNormaliseTJ, ← leftNormaliseTJ]

theorem isLeftNormalisedTJ_leftNormaliseTJ (I : Finset V) :
    D.IsLeftNormalisedTJ (D.leftNormaliseTJ I) := by
  rw [D.isLeftNormalisedTJ_iff_eq_leftNormaliseTJ, D.leftNormaliseTJ_idem]

/-- Every independent set `I` reaches its left-normalisation $\mathrm{L}(I)$ in at most `I.card`
Token Jumping steps. -/
theorem tokenJumpingStepsWithin_leftNormaliseTJ {I : Finset V} (hI : G.IsIndepSet (I : Set V)) :
    TokenJumpingStepsWithin G I.card I (D.leftNormaliseTJ I) := by
  have h1 : TokenJumpingStepsWithin G (D.countA I) I ((I \ D.setA) ∪ D.prefixA (D.countA I)) :=
    tokenJumpingStepsWithin_sdiff_union_chainPrefix D.isNeighborhoodChain_chainA hI
  set I₁ := (I \ D.setA) ∪ D.prefixA (D.countA I)
  have hI₁ : G.IsIndepSet (I₁ : Set V) := (h1.tokenJumpingReachable hI).isIndepSet_right
  have h2 : TokenJumpingStepsWithin G (D.countB I₁) I₁ ((I₁ \ D.setB) ∪ D.prefixB (D.countB I₁)) :=
    tokenJumpingStepsWithin_sdiff_union_chainPrefix D.isNeighborhoodChain_chainB hI₁
  have hsdiff : I₁ \ D.setB = D.prefixA (D.countA I) := by
    rw [D.sdiff_setB_eq_tokensA]
    simp [I₁, D.tokensA_def, D.sdiff_setA_eq_tokensB, Finset.union_inter_distrib_right,
      D.tokensB_def, Finset.inter_assoc,
      Finset.disjoint_iff_inter_eq_empty.mp D.disjoint_setA_setB.symm]
  have hcountB : D.countB I₁ = D.countB I := by
    change (I₁ ∩ D.setB).card = (I ∩ D.setB).card
    have hinter : I₁ ∩ D.setB = I ∩ D.setB := by
      simp [I₁, D.sdiff_setA_eq_tokensB, Finset.union_inter_distrib_right, D.tokensB_def]
    rw [hinter]
  rw [hsdiff, hcountB] at h2; rw [← D.countA_add_countB I]; exact h1.trans h2

/-- Every independent set `I` reaches its left-normalisation $\mathrm{L}(I)$ under Token Jumping. -/
theorem tokenJumpingReachable_leftNormaliseTJ {I : Finset V} (hI : G.IsIndepSet (I : Set V)) :
    TokenJumpingReachable G I (D.leftNormaliseTJ I) :=
  (D.tokenJumpingStepsWithin_leftNormaliseTJ hI).tokenJumpingReachable hI

/-- Left-normalising an independent set preserves independence. -/
theorem isIndepSet_leftNormaliseTJ {I : Finset V} (hI : G.IsIndepSet (I : Set V)) :
    G.IsIndepSet (D.leftNormaliseTJ I : Set V) :=
  (D.tokenJumpingReachable_leftNormaliseTJ hI).isIndepSet_right

/-- **Uniqueness of Left-Normalised Configurations**:
Two left-normalised configurations of the same cardinality with the same number of tokens on chain
$A$ are identical. -/
theorem eq_of_isLeftNormalisedTJ {I J : Finset V} (hI : D.IsLeftNormalisedTJ I)
    (hJ : D.IsLeftNormalisedTJ J) (hcard : I.card = J.card)
    (hcountA : D.countA I = D.countA J) : I = J := by
  have hcountB : D.countB I = D.countB J := by
    have h1 := D.countA_add_countB I; have h2 := D.countA_add_countB J; omega
  rw [(D.isLeftNormalisedTJ_iff_eq_leftNormaliseTJ I).mp hI,
    (D.isLeftNormalisedTJ_iff_eq_leftNormaliseTJ J).mp hJ,
    leftNormaliseTJ, leftNormaliseTJ, hcountA, hcountB]

/-- **Corollary 1 (`cor:nabla-equal`)**:
For any configurations `I` and `J` of equal cardinality, $\nabla_I(A) = \nabla_J(A)$ implies
$\mathrm{L}(I) = \mathrm{L}(J)$. -/
theorem leftNormaliseTJ_eq_of_countA_eq {I J : Finset V}
    (hcard : I.card = J.card) (hcountA : D.countA I = D.countA J) :
    D.leftNormaliseTJ I = D.leftNormaliseTJ J := by
  apply D.eq_of_isLeftNormalisedTJ
    (D.isLeftNormalisedTJ_leftNormaliseTJ I) (D.isLeftNormalisedTJ_leftNormaliseTJ J)
  · rw [D.card_leftNormaliseTJ, D.card_leftNormaliseTJ, hcard]
  · rw [D.countA_leftNormaliseTJ, D.countA_leftNormaliseTJ, hcountA]

end Dilworth2Decomposition

/-- Left-normalising an independent set on a Dilworth-2 decomposition preserves independence. -/
theorem IsIndepSet.leftNormaliseTJ [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (D : Dilworth2Decomposition G) {I : Finset V} (hI : G.IsIndepSet (I : Set V)) :
    G.IsIndepSet (D.leftNormaliseTJ I : Set V) :=
  D.isIndepSet_leftNormaliseTJ hI

/-! ### 2. Greedy $B \to A$ Transfers and Greedy Progress Lemma -/

namespace Dilworth2Decomposition

variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} (D : Dilworth2Decomposition G)

/-- The result of transferring the rightmost token of `B` to the leftmost unoccupied vertex of `A`
in a left-normalised configuration `I`, occupying the first `D.countA I + 1` vertices of `A` and
the first `D.countB I - 1` vertices of `B`. -/
def transferBToATJ (I : Finset V) : Finset V :=
  D.prefixA (D.countA I + 1) ∪ D.prefixB (D.countB I - 1)
theorem transferBToATJ_def (I : Finset V) :
    D.transferBToATJ I = D.prefixA (D.countA I + 1) ∪ D.prefixB (D.countB I - 1) := rfl

@[simp] theorem tokensA_transferBToATJ (I : Finset V) :
    D.tokensA (D.transferBToATJ I) = D.prefixA (D.countA I + 1) := by
  simp [D.tokensA_def, transferBToATJ, Finset.union_inter_distrib_right]

@[simp] theorem tokensB_transferBToATJ (I : Finset V) :
    D.tokensB (D.transferBToATJ I) = D.prefixB (D.countB I - 1) := by
  simp [D.tokensB_def, transferBToATJ, Finset.union_inter_distrib_right]

theorem countA_transferBToATJ {I : Finset V} (hA : D.countA I < D.chainA.length) :
    D.countA (D.transferBToATJ I) = D.countA I + 1 := by
  change (D.tokensA (D.transferBToATJ I)).card = D.countA I + 1
  rw [D.tokensA_transferBToATJ, D.card_prefixA (Nat.succ_le_of_lt hA)]

@[simp] theorem countB_transferBToATJ (I : Finset V) :
    D.countB (D.transferBToATJ I) = D.countB I - 1 := by
  change (D.tokensB (D.transferBToATJ I)).card = D.countB I - 1
  have hB : D.countB I - 1 ≤ D.chainB.length :=
    le_trans (Nat.sub_le _ _) (D.countB_le_length I)
  rw [D.tokensB_transferBToATJ, D.card_prefixB hB]

theorem card_transferBToATJ {I : Finset V} (hB : 0 < D.countB I)
    (hA : D.countA I < D.chainA.length) : (D.transferBToATJ I).card = I.card := by
  rw [← D.countA_add_countB (D.transferBToATJ I), D.countA_transferBToATJ hA,
    D.countB_transferBToATJ]
  have hsum := D.countA_add_countB I; omega

theorem isLeftNormalisedTJ_transferBToATJ {I : Finset V} (hA : D.countA I < D.chainA.length) :
    D.IsLeftNormalisedTJ (D.transferBToATJ I) := by
  rw [D.isLeftNormalisedTJ_iff_tokens_eq, D.tokensA_transferBToATJ, D.tokensB_transferBToATJ,
    D.countA_transferBToATJ hA, D.countB_transferBToATJ]
  exact ⟨rfl, rfl⟩

/-- When `I` is left-normalised, `0 < D.countB I`, and `D.countA I < D.chainA.length`, the rightmost
occupied token of `B` is `D.chainB[D.countB I - 1]` and the leftmost unoccupied vertex of `A` is
`D.chainA[D.countA I]`, and `D.transferBToATJ I` is obtained from `I` by moving that token from `B`
to `A`. -/
theorem transferBToATJ_eq_insert_erase {I : Finset V} (hLN : D.IsLeftNormalisedTJ I)
    (hB : 0 < D.countB I) (hA : D.countA I < D.chainA.length) :
    have hb : D.countB I - 1 < D.chainB.length :=
      lt_of_lt_of_le (Nat.sub_lt hB Nat.one_pos) (D.countB_le_length I)
    D.chainB[D.countB I - 1]'hb ∈ I ∧
      D.chainA[D.countA I]'hA ∉ I ∧
      D.transferBToATJ I =
        insert (D.chainA[D.countA I]'hA) (I.erase (D.chainB[D.countB I - 1]'hb)) := by
  intro hb
  have hIeq : I = D.prefixA (D.countA I) ∪ D.prefixB (D.countB I) :=
    (D.isLeftNormalisedTJ_iff_eq_leftNormaliseTJ I).mp hLN
  set a := D.chainA[D.countA I]'hA; set b := D.chainB[D.countB I - 1]'hb
  have hprefA : D.prefixA (D.countA I + 1) = insert a (D.prefixA (D.countA I)) :=
    chainPrefix_succ_of_nodup D.nodupA hA
  have hprefB : D.prefixB (D.countB I) = insert b (D.prefixB (D.countB I - 1)) := by
    have hq : D.countB I = (D.countB I - 1) + 1 := (Nat.sub_add_cancel hB).symm
    conv_lhs => rw [hq]
    exact chainPrefix_succ_of_nodup D.nodupB hb
  have hb_not_prefB : b ∉ D.prefixB (D.countB I - 1) :=
    getElem_notMem_chainPrefix_of_nodup D.nodupB hb (le_refl _)
  have hb_mem_setB : b ∈ D.setB := List.mem_toFinset.mpr (List.getElem_mem hb)
  have hb_not_prefA : b ∉ D.prefixA (D.countA I) :=
    Finset.disjoint_right.mp (D.disjoint_prefixA_setB (D.countA I)) hb_mem_setB
  have ha_not_prefA : a ∉ D.prefixA (D.countA I) :=
    getElem_notMem_chainPrefix_of_nodup D.nodupA hA (le_refl _)
  have ha_mem_setA : a ∈ D.setA := List.mem_toFinset.mpr (List.getElem_mem hA)
  have ha_not_prefB : a ∉ D.prefixB (D.countB I) :=
    Finset.disjoint_right.mp (D.disjoint_prefixB_setA (D.countB I)) ha_mem_setA
  have hbI : b ∈ I := by
    rw [hIeq, hprefB, Finset.mem_union, Finset.mem_insert]; exact Or.inr (Or.inl rfl)
  have haI : a ∉ I := by
    rw [hIeq, Finset.mem_union]; push Not; exact ⟨ha_not_prefA, ha_not_prefB⟩
  refine ⟨hbI, haI, ?_⟩
  have herase : I.erase b = D.prefixA (D.countA I) ∪ D.prefixB (D.countB I - 1) := by
    conv_lhs => rw [hIeq, hprefB]
    ext x; simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_insert]
    exact ⟨fun ⟨hxb, h⟩ ↦ h.elim Or.inl (fun h2 ↦ h2.elim (fun h1 ↦ (hxb h1).elim) Or.inr),
      fun h ↦ h.elim (fun hxA ↦ ⟨fun h1 ↦ hb_not_prefA (h1 ▸ hxA), Or.inl hxA⟩)
        (fun hxB ↦ ⟨fun h1 ↦ hb_not_prefB (h1 ▸ hxB), Or.inr (Or.inr hxB)⟩)⟩
  rw [herase, transferBToATJ, hprefA, Finset.insert_union]

/-- The rightmost token of `B` can be transferred to the leftmost unoccupied vertex of `A` while
preserving independence. -/
def CanTransferBToATJ (I : Finset V) : Prop :=
  0 < D.countB I ∧ D.countA I < D.chainA.length ∧ G.IsIndepSet (D.transferBToATJ I : Set V)
theorem canTransferBToATJ_def (I : Finset V) :
    D.CanTransferBToATJ I =
      (0 < D.countB I ∧ D.countA I < D.chainA.length ∧
        G.IsIndepSet (D.transferBToATJ I : Set V)) := rfl
@[simp, grind =] theorem canTransferBToATJ_iff {I : Finset V} :
    D.CanTransferBToATJ I ↔
      0 < D.countB I ∧ D.countA I < D.chainA.length ∧
        G.IsIndepSet (D.transferBToATJ I : Set V) := Iff.rfl

instance instDecidableCanTransferBToATJ [DecidableRel G.Adj] (I : Finset V) :
    Decidable (D.CanTransferBToATJ I) :=
  inferInstanceAs
    (Decidable (0 < D.countB I ∧ D.countA I < D.chainA.length ∧
      G.IsIndepSet (D.transferBToATJ I : Set V)))

/-- If `I` is a left-normalised independent set and `D.CanTransferBToATJ I` holds, then
`D.transferBToATJ I` is reached from `I` by a single `TokenJumpingStep`. -/
theorem tokenJumpingStep_transferBToATJ {I : Finset V} (hI : G.IsIndepSet (I : Set V))
    (hLN : D.IsLeftNormalisedTJ I) (hcan : D.CanTransferBToATJ I) :
    TokenJumpingStep G I (D.transferBToATJ I) := by
  rcases hcan with ⟨hB, hA, hJ⟩
  have hb : D.countB I - 1 < D.chainB.length :=
    lt_of_lt_of_le (Nat.sub_lt hB Nat.one_pos) (D.countB_le_length I)
  rcases D.transferBToATJ_eq_insert_erase hLN hB hA with ⟨hbI, haI, hJeq⟩
  exact ⟨hI, hJ, D.chainB[D.countB I - 1]'hb, hbI, D.chainA[D.countA I]'hA, haI, hJeq⟩

theorem tokenJumpingReachable_transferBToATJ {I : Finset V} (hI : G.IsIndepSet (I : Set V))
    (hLN : D.IsLeftNormalisedTJ I) (hcan : D.CanTransferBToATJ I) :
    TokenJumpingReachable G I (D.transferBToATJ I) :=
  (D.tokenJumpingStep_transferBToATJ hI hLN hcan).tokenJumpingReachable

/-- A single `TokenJumpingStep` increases the number of tokens on chain $A$ by at most $1$. -/
theorem countA_le_succ_of_tokenJumpingStep {I J : Finset V} (h : TokenJumpingStep G I J) :
    D.countA J ≤ D.countA I + 1 := by
  rcases h with ⟨_, _, u, _, v, _, rfl⟩
  rw [D.countA_def, D.countA_def]
  have hsub : insert v (I.erase u) ∩ D.setA ⊆ insert v (I ∩ D.setA) := by
    intro x hx; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase] at hx ⊢
    rcases hx with ⟨rfl | ⟨_, hxI⟩, hxA⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨hxI, hxA⟩
  exact le_trans (Finset.card_le_card hsub) (Finset.card_insert_le v (I ∩ D.setA))

/-- Along any Token Jumping reconfiguration path from `I` to `J` with $\nabla_I(A) < \nabla_J(A)$,
there exists an intermediate reachable configuration $I_1$ with $\nabla_{I_1}(A) = \nabla_I(A) + 1$.
-/
theorem exists_reachable_countA_eq_succ {I J : Finset V}
    (hreach : TokenJumpingReachable G I J) (hlt : D.countA I < D.countA J) :
    ∃ I₁ : Finset V, TokenJumpingReachable G I I₁ ∧ D.countA I₁ = D.countA I + 1 := by
  rcases hreach with ⟨hI, hrel⟩
  induction hrel with
  | refl => omega
  | @tail B C hIB hBC ih =>
    by_cases hltB : D.countA I < D.countA B
    · exact ih hltB
    · have := D.countA_le_succ_of_tokenJumpingStep hBC
      exact ⟨C, ⟨hI, hIB.tail hBC⟩, by omega⟩

/-- **Greedy Transfer Lemma**:
Let `I` be a left-normalised independent set. If there exists an independent set `J` reachable from
`I` under Token Jumping with $\nabla_J(A) > \nabla_I(A)$, then the rightmost token of $B$ can be
transferred to the leftmost unoccupied vertex of $A$ while preserving independence. -/
theorem canTransferBToATJ_of_reachable_of_countA_lt {I J : Finset V}
    (hLN : D.IsLeftNormalisedTJ I) (hreach : TokenJumpingReachable G I J)
    (hlt : D.countA I < D.countA J) : D.CanTransferBToATJ I := by
  rcases D.exists_reachable_countA_eq_succ hreach hlt with ⟨I₁, hreach₁, hcountA₁⟩
  have hI₁ : G.IsIndepSet (I₁ : Set V) := hreach₁.isIndepSet_right
  have hcard₁ : I₁.card = I.card := hreach₁.card_eq.symm
  have hA : D.countA I < D.chainA.length := by have := D.countA_le_length I₁; omega
  have hsumI := D.countA_add_countB I; have hsumI₁ := D.countA_add_countB I₁
  have hB : 0 < D.countB I := by omega
  have hcountB₁ : D.countB I₁ = D.countB I - 1 := by omega
  have htrans := (D.transferBToATJ_eq_insert_erase hLN hB hA).2.2
  have hleft_eq : D.leftNormaliseTJ I₁ =
      insert (D.chainA[D.countA I]'hA)
        (I.erase (D.chainB[D.countB I - 1]'
          (lt_of_lt_of_le (Nat.sub_lt hB Nat.one_pos) (D.countB_le_length I)))) := by
    rw [← htrans, leftNormaliseTJ, hcountA₁, hcountB₁, transferBToATJ]
  have hindep : G.IsIndepSet (D.transferBToATJ I : Set V) := by
    rw [htrans, ← hleft_eq]; exact D.isIndepSet_leftNormaliseTJ hI₁
  exact ⟨hB, hA, hindep⟩

/-- Attempted greedy transfer $T_{B \to A}(I)$ (`tj.tex:7`): moves the rightmost token of `B` to the
leftmost unoccupied vertex of `A` if `D.CanTransferBToATJ I` holds, and leaves `I` unchanged
otherwise. -/
def attemptTransferBToATJ [DecidableRel G.Adj] (I : Finset V) : Finset V :=
  if D.CanTransferBToATJ I then D.transferBToATJ I else I
theorem attemptTransferBToATJ_def [DecidableRel G.Adj] (I : Finset V) :
    D.attemptTransferBToATJ I = if D.CanTransferBToATJ I then D.transferBToATJ I else I := rfl
theorem attemptTransferBToATJ_of_can [DecidableRel G.Adj] {I : Finset V}
    (h : D.CanTransferBToATJ I) : D.attemptTransferBToATJ I = D.transferBToATJ I := by
  unfold attemptTransferBToATJ; split_ifs; rfl
theorem attemptTransferBToATJ_of_not_can [DecidableRel G.Adj] {I : Finset V}
    (h : ¬ D.CanTransferBToATJ I) : D.attemptTransferBToATJ I = I := by
  unfold attemptTransferBToATJ; split_ifs; rfl
theorem attemptTransferBToATJ_ne_self_iff [DecidableRel G.Adj] (I : Finset V) :
    D.attemptTransferBToATJ I ≠ I ↔ D.CanTransferBToATJ I := by
  constructor
  · intro hne; by_contra hnot
    exact hne (D.attemptTransferBToATJ_of_not_can hnot)
  · intro hcan heq
    rw [D.attemptTransferBToATJ_of_can hcan] at heq
    have hcnt := congrArg D.countA heq
    rw [D.countA_transferBToATJ hcan.2.1] at hcnt
    omega

theorem isLeftNormalisedTJ_attemptTransferBToATJ [DecidableRel G.Adj] {I : Finset V}
    (hLN : D.IsLeftNormalisedTJ I) : D.IsLeftNormalisedTJ (D.attemptTransferBToATJ I) := by
  unfold attemptTransferBToATJ
  split_ifs with hcan
  · exact D.isLeftNormalisedTJ_transferBToATJ hcan.2.1
  · exact hLN

/-- **Observation 1 (`lem:transfer-pres-norm`)**:
If $I = \mathrm{L}(I)$ is left-normalised, then the attempted transfer $T_{B \to A}(I)$ is also
left-normalised: $\mathrm{L}(T_{B \to A}(I)) = T_{B \to A}(I)$. -/
theorem leftNormaliseTJ_attemptTransferBToATJ [DecidableRel G.Adj] {I : Finset V}
    (hLN : I = D.leftNormaliseTJ I) :
    D.leftNormaliseTJ (D.attemptTransferBToATJ I) = D.attemptTransferBToATJ I :=
  ((D.isLeftNormalisedTJ_iff_eq_leftNormaliseTJ _).mp
    (D.isLeftNormalisedTJ_attemptTransferBToATJ
      ((D.isLeftNormalisedTJ_iff_eq_leftNormaliseTJ I).mpr hLN))).symm

theorem countA_le_indexA_of_isLeftNormalisedTJ_of_mem_sdiff {I : Finset V}
    (hLN : D.IsLeftNormalisedTJ I) {v : V} (hv : v ∈ D.setA \ I) :
    D.countA I ≤ D.indexA v := by
  rcases Finset.mem_sdiff.mp hv with ⟨hvA, hvI⟩
  have htok : D.tokensA I = D.prefixA (D.countA I) :=
    ((D.isLeftNormalisedTJ_iff_tokens_eq I).mp hLN).1
  have hv_not_pref : v ∉ D.prefixA (D.countA I) := by
    rw [← htok, D.tokensA_def]; exact fun h ↦ hvI (Finset.mem_inter.mp h).1
  rw [D.mem_prefixA_iff] at hv_not_pref
  push Not at hv_not_pref
  exact hv_not_pref hvA

/-- **Observation 1 (`lem:transfer-pres-norm`, `tj.tex:54`)**:
If `I` is left-normalised, `0 < D.countB I`, `v ∈ D.setA \ I`, and moving the rightmost token
$b_{\nabla_I(B)}$ of `B` to `v` yields an independent set, then moving $b_{\nabla_I(B)}$ to the
leftmost unoccupied vertex $a_{\nabla_I(A)+1}$ of `A` also preserves independence. -/
theorem isIndepSet_insert_firstA_erase_lastB_of_mem_sdiff {I : Finset V}
    (hLN : D.IsLeftNormalisedTJ I) (hB : 0 < D.countB I) {v : V} (hv : v ∈ D.setA \ I)
    (hindep :
      let hb : D.countB I - 1 < D.chainB.length :=
        lt_of_lt_of_le (Nat.sub_lt hB Nat.one_pos) (D.countB_le_length I)
      G.IsIndepSet
        ((insert v (I.erase (D.chainB[D.countB I - 1]'hb)) : Finset V) : Set V)) :
    have hb : D.countB I - 1 < D.chainB.length :=
      lt_of_lt_of_le (Nat.sub_lt hB Nat.one_pos) (D.countB_le_length I)
    have hA : D.countA I < D.chainA.length :=
      (D.countA_le_indexA_of_isLeftNormalisedTJ_of_mem_sdiff hLN hv).trans_lt
        (D.indexA_lt_length (Finset.mem_sdiff.mp hv).1)
    G.IsIndepSet
      ((insert (D.chainA[D.countA I]'hA)
        (I.erase (D.chainB[D.countB I - 1]'hb)) : Finset V) : Set V) := by
  intro hb hA
  rcases Finset.mem_sdiff.mp hv with ⟨hvA, hvI⟩
  set b := D.chainB[D.countB I - 1]'hb
  set a := D.chainA[D.countA I]'hA
  have haA : a ∈ D.setA := List.mem_toFinset.mpr (List.getElem_mem hA)
  have hle : D.indexA a ≤ D.indexA v := by
    rw [D.indexA_getElem hA]
    exact D.countA_le_indexA_of_isLeftNormalisedTJ_of_mem_sdiff hLN hv
  have hdom : Dominates G a v := D.dominates_of_indexA_le haA hvA hle
  have hJ := IsIndepSet.insert_erase_of_dominates hindep (Finset.mem_insert_self v _) hdom
  have hv_notMem : v ∉ I.erase b := fun hmem ↦ hvI (Finset.mem_of_mem_erase hmem)
  rwa [Finset.erase_insert hv_notMem] at hJ

theorem canTransferBToATJ_of_insert_erase_mem_sdiff {I : Finset V}
    (hLN : D.IsLeftNormalisedTJ I) (hB : 0 < D.countB I) {v : V} (hv : v ∈ D.setA \ I)
    (hindep :
      let hb : D.countB I - 1 < D.chainB.length :=
        lt_of_lt_of_le (Nat.sub_lt hB Nat.one_pos) (D.countB_le_length I)
      G.IsIndepSet
        ((insert v (I.erase (D.chainB[D.countB I - 1]'hb)) : Finset V) : Set V)) :
    D.CanTransferBToATJ I := by
  have hA : D.countA I < D.chainA.length :=
    (D.countA_le_indexA_of_isLeftNormalisedTJ_of_mem_sdiff hLN hv).trans_lt
      (D.indexA_lt_length (Finset.mem_sdiff.mp hv).1)
  refine ⟨hB, hA, ?_⟩
  rw [(D.transferBToATJ_eq_insert_erase hLN hB hA).2.2]
  exact D.isIndepSet_insert_firstA_erase_lastB_of_mem_sdiff hLN hB hv hindep

/-- **Lemma 2 (`lem:greedy`)**:
If $I = \mathrm{L}(I)$ is left-normalised and there exists an independent set `J` reachable from `I`
under Token Jumping with $\nabla_J(A) > \nabla_I(A)$, then $T_{B \to A}(I) \ne I$. -/
theorem attemptTransferBToATJ_ne_self_of_reachable_of_countA_lt [DecidableRel G.Adj]
    {I J : Finset V} (hLN : I = D.leftNormaliseTJ I)
    (hreach : TokenJumpingReachable G I J) (hlt : D.countA I < D.countA J) :
    D.attemptTransferBToATJ I ≠ I :=
  (D.attemptTransferBToATJ_ne_self_iff I).mpr
    (D.canTransferBToATJ_of_reachable_of_countA_lt
      ((D.isLeftNormalisedTJ_iff_eq_leftNormaliseTJ I).mpr hLN) hreach hlt)

/-! ### 3. Algorithm 1, Canonical Configuration $\mathrm{can}(I)$, and Reachability -/

/-- Auxiliary greedy transfer loop for Token Jumping canonicalisation: repeatedly applies
`D.transferBToATJ` up to `fuel` times while `D.CanTransferBToATJ` holds. -/
def transferLoopTJ [DecidableRel G.Adj] : ℕ → Finset V → Finset V
  | 0, I => I
  | fuel + 1, I =>
    if D.CanTransferBToATJ I then transferLoopTJ fuel (D.transferBToATJ I) else I

@[simp] theorem transferLoopTJ_zero [DecidableRel G.Adj] (I : Finset V) :
    D.transferLoopTJ 0 I = I := rfl

theorem transferLoopTJ_succ [DecidableRel G.Adj] (fuel : ℕ) (I : Finset V) :
    D.transferLoopTJ (fuel + 1) I =
      if D.CanTransferBToATJ I then D.transferLoopTJ fuel (D.transferBToATJ I) else I := rfl

theorem transferLoopTJ_succ_of_canTransfer [DecidableRel G.Adj] (fuel : ℕ) {I : Finset V}
    (hcan : D.CanTransferBToATJ I) :
    D.transferLoopTJ (fuel + 1) I = D.transferLoopTJ fuel (D.transferBToATJ I) := by
  rw [transferLoopTJ_succ]; split_ifs; rfl

theorem transferLoopTJ_congr (inst₁ inst₂ : DecidableRel G.Adj) (fuel : ℕ) (I : Finset V) :
    @transferLoopTJ V _ _ G D inst₁ fuel I = @transferLoopTJ V _ _ G D inst₂ fuel I := by
  induction fuel generalizing I with
  | zero => rfl
  | succ fuel ih =>
    simp only [transferLoopTJ]; split_ifs with h
    · exact ih (D.transferBToATJ I)
    · rfl

theorem isLeftNormalisedTJ_transferLoopTJ [DecidableRel G.Adj] (fuel : ℕ) {I : Finset V}
    (hLN : D.IsLeftNormalisedTJ I) : D.IsLeftNormalisedTJ (D.transferLoopTJ fuel I) := by
  induction fuel generalizing I with
  | zero => exact hLN
  | succ fuel ih =>
    rw [transferLoopTJ_succ]; split_ifs with hcan
    · exact ih (D.isLeftNormalisedTJ_transferBToATJ hcan.2.1)
    · exact hLN

theorem card_transferLoopTJ [DecidableRel G.Adj] (fuel : ℕ) (I : Finset V) :
    (D.transferLoopTJ fuel I).card = I.card := by
  induction fuel generalizing I with
  | zero => rfl
  | succ fuel ih =>
    rw [transferLoopTJ_succ]; split_ifs with hcan
    · exact (ih (D.transferBToATJ I)).trans (D.card_transferBToATJ hcan.1 hcan.2.1)
    · rfl

theorem countA_le_countA_transferLoopTJ [DecidableRel G.Adj] (fuel : ℕ) (I : Finset V) :
    D.countA I ≤ D.countA (D.transferLoopTJ fuel I) := by
  induction fuel generalizing I with
  | zero => exact le_refl _
  | succ fuel ih =>
    rw [transferLoopTJ_succ]; split_ifs with hcan
    · have hstep : D.countA I ≤ D.countA (D.transferBToATJ I) := by
        rw [D.countA_transferBToATJ hcan.2.1]; exact Nat.le_succ _
      exact le_trans hstep (ih (D.transferBToATJ I))
    · exact le_refl _

theorem not_canTransferBToATJ_transferLoopTJ [DecidableRel G.Adj] (fuel : ℕ) {I : Finset V}
    (hfuel : D.countB I ≤ fuel) : ¬ D.CanTransferBToATJ (D.transferLoopTJ fuel I) := by
  induction fuel generalizing I with
  | zero => rw [transferLoopTJ_zero]; rintro ⟨hB, _, _⟩; omega
  | succ fuel ih =>
    rw [transferLoopTJ_succ]; split_ifs with hcan
    · apply ih; rw [D.countB_transferBToATJ]; have := hcan.1; omega
    · exact hcan

theorem tokenJumpingStepsWithin_transferLoopTJ [DecidableRel G.Adj] (fuel : ℕ) {I : Finset V}
    (hI : G.IsIndepSet (I : Set V)) (hLN : D.IsLeftNormalisedTJ I) :
    TokenJumpingStepsWithin G (D.countA (D.transferLoopTJ fuel I) - D.countA I)
      I (D.transferLoopTJ fuel I) := by
  induction fuel generalizing I with
  | zero => rw [transferLoopTJ_zero, Nat.sub_self]; exact .refl 0 I
  | succ fuel ih =>
    rw [transferLoopTJ_succ]; split_ifs with hcan
    · have hstep := D.tokenJumpingStep_transferBToATJ hI hLN hcan
      have hrest := ih hcan.2.2 (D.isLeftNormalisedTJ_transferBToATJ hcan.2.1)
      have hle := D.countA_le_countA_transferLoopTJ fuel (D.transferBToATJ I)
      have hcountA := D.countA_transferBToATJ hcan.2.1
      have hsub : D.countA (D.transferLoopTJ fuel (D.transferBToATJ I)) - D.countA I =
          (D.countA (D.transferLoopTJ fuel (D.transferBToATJ I)) -
            D.countA (D.transferBToATJ I)) + 1 := by omega
      rw [hsub]; exact .step hstep hrest
    · rw [Nat.sub_self]; exact .refl 0 I

theorem tokenJumpingReachable_transferLoopTJ [DecidableRel G.Adj] (fuel : ℕ) {I : Finset V}
    (hI : G.IsIndepSet (I : Set V)) (hLN : D.IsLeftNormalisedTJ I) :
    TokenJumpingReachable G I (D.transferLoopTJ fuel I) :=
  (D.tokenJumpingStepsWithin_transferLoopTJ fuel hI hLN).tokenJumpingReachable hI

/-- The canonical Token Jumping configuration $\mathrm{can}(I)$: left-normalise `I`, then
repeatedly transfer the rightmost token of `B` to the leftmost unoccupied vertex of `A` while
preserving independence. -/
noncomputable def canonicalTJ (I : Finset V) : Finset V :=
  have := Classical.decRel G.Adj
  D.transferLoopTJ (D.countB I) (D.leftNormaliseTJ I)

theorem canonicalTJ_eq_transferLoopTJ [DecidableRel G.Adj] (I : Finset V) :
    D.canonicalTJ I = D.transferLoopTJ (D.countB I) (D.leftNormaliseTJ I) :=
  D.transferLoopTJ_congr (Classical.decRel G.Adj) _ (D.countB I) (D.leftNormaliseTJ I)

/-- The canonical configuration $\mathrm{can}(I)$ is always left-normalised. -/
theorem isLeftNormalisedTJ_canonicalTJ (I : Finset V) :
    D.IsLeftNormalisedTJ (D.canonicalTJ I) := by
  classical
  rw [D.canonicalTJ_eq_transferLoopTJ]
  exact D.isLeftNormalisedTJ_transferLoopTJ (D.countB I) (D.isLeftNormalisedTJ_leftNormaliseTJ I)

/-- The canonical configuration $\mathrm{can}(I)$ has the same cardinality as `I`. -/
@[simp] theorem card_canonicalTJ (I : Finset V) : (D.canonicalTJ I).card = I.card := by
  classical
  rw [D.canonicalTJ_eq_transferLoopTJ, D.card_transferLoopTJ, D.card_leftNormaliseTJ]

/-- No further $B \to A$ transfer is possible from $\mathrm{can}(I)$. -/
theorem not_canTransferBToATJ_canonicalTJ (I : Finset V) :
    ¬ D.CanTransferBToATJ (D.canonicalTJ I) := by
  classical
  rw [D.canonicalTJ_eq_transferLoopTJ]
  apply D.not_canTransferBToATJ_transferLoopTJ
  rw [D.countB_leftNormaliseTJ]

/-- The canonical configuration $\mathrm{can}(I)$ has at least as many tokens on chain $A$ as `I`.
-/
theorem countA_le_countA_canonicalTJ (I : Finset V) :
    D.countA I ≤ D.countA (D.canonicalTJ I) := by
  classical
  rw [D.canonicalTJ_eq_transferLoopTJ]
  calc D.countA I = D.countA (D.leftNormaliseTJ I) := (D.countA_leftNormaliseTJ I).symm
    _ ≤ D.countA (D.transferLoopTJ (D.countB I) (D.leftNormaliseTJ I)) :=
        D.countA_le_countA_transferLoopTJ (D.countB I) (D.leftNormaliseTJ I)

/-- Every independent set `I` reaches its canonical configuration $\mathrm{can}(I)$ under Token
Jumping. -/
theorem tokenJumpingReachable_canonicalTJ {I : Finset V} (hI : G.IsIndepSet (I : Set V)) :
    TokenJumpingReachable G I (D.canonicalTJ I) := by
  classical
  rw [D.canonicalTJ_eq_transferLoopTJ]
  exact (D.tokenJumpingReachable_leftNormaliseTJ hI).trans
    (D.tokenJumpingReachable_transferLoopTJ (D.countB I)
      (D.isIndepSet_leftNormaliseTJ hI) (D.isLeftNormalisedTJ_leftNormaliseTJ I))

/-- If `I` is an independent set, its canonical configuration $\mathrm{can}(I)$ is an independent
set. -/
theorem isIndepSet_canonicalTJ {I : Finset V} (hI : G.IsIndepSet (I : Set V)) :
    G.IsIndepSet (D.canonicalTJ I : Set V) :=
  (D.tokenJumpingReachable_canonicalTJ hI).isIndepSet_right

/-- **Component-Maximum Bound for $\mathrm{can}(I)$**:
For any independent set `J` reachable from `I` under Token Jumping,
$\nabla_J(A) \le \nabla_{\mathrm{can}(I)}(A)$. -/
theorem countA_le_countA_canonicalTJ_of_reachable {I J : Finset V}
    (hIJ : TokenJumpingReachable G I J) : D.countA J ≤ D.countA (D.canonicalTJ I) := by
  by_contra hnot
  have hlt : D.countA (D.canonicalTJ I) < D.countA J := Nat.lt_of_not_le hnot
  have hreach : TokenJumpingReachable G (D.canonicalTJ I) J :=
    (D.tokenJumpingReachable_canonicalTJ hIJ.isIndepSet_left).symm.trans hIJ
  exact D.not_canTransferBToATJ_canonicalTJ I
    (D.canTransferBToATJ_of_reachable_of_countA_lt (D.isLeftNormalisedTJ_canonicalTJ I) hreach hlt)

/-- **Component-Maximum Lemma for $\mathrm{can}(I)$ (Finset `max'` form)**:
For every independent set `I`, $\nabla_{\mathrm{can}(I)}(A) = \max\{\nabla_J(A) : J
\leftrightsquigarrow I\}$. -/
theorem countA_canonicalTJ_eq_max' {I : Finset V} (hI : G.IsIndepSet (I : Set V)) :
    D.countA (D.canonicalTJ I) =
      ((tokenJumpingComponentFinset G I).image D.countA).max'
        ((tokenJumpingComponentFinset_nonempty hI).image D.countA) := by
  apply le_antisymm
  · apply Finset.le_max'
    exact Finset.mem_image.mpr
      ⟨D.canonicalTJ I,
        mem_tokenJumpingComponentFinset.mpr (D.tokenJumpingReachable_canonicalTJ hI), rfl⟩
  · apply Finset.max'_le; intro x hx
    rcases Finset.mem_image.mp hx with ⟨J, hJ, rfl⟩
    exact D.countA_le_countA_canonicalTJ_of_reachable (mem_tokenJumpingComponentFinset.mp hJ)

/-- Alias for `countA_canonicalTJ_eq_max'` expressing $\nabla_{\mathrm{can}(I)}(A)$ as the maximum
of $\nabla_J(A)$ over the finite reconfiguration component. -/
theorem countA_canonicalTJ_eq_sup {I : Finset V} (hI : G.IsIndepSet (I : Set V)) :
    D.countA (D.canonicalTJ I) =
      ((tokenJumpingComponentFinset G I).image D.countA).max'
        ((tokenJumpingComponentFinset_nonempty hI).image D.countA) :=
  D.countA_canonicalTJ_eq_max' hI

/-- **Component-Maximum Lemma for $\mathrm{can}(I)$ (`sSup` form)**:
For every independent set `I`, $\nabla_{\mathrm{can}(I)}(A) = \sup\{\nabla_J(A) : J \in
\mathcal{C}(I)\}$. -/
theorem countA_canonicalTJ_eq_sSup {I : Finset V} (hI : G.IsIndepSet (I : Set V)) :
    D.countA (D.canonicalTJ I) = sSup (D.countA '' tokenJumpingComponent G I) := by
  have hbdd : BddAbove (D.countA '' tokenJumpingComponent G I) := by
    refine ⟨D.chainA.length, ?_⟩; rintro x ⟨J, _, rfl⟩; exact D.countA_le_length J
  have hmem : D.countA (D.canonicalTJ I) ∈ D.countA '' tokenJumpingComponent G I :=
    ⟨D.canonicalTJ I, D.tokenJumpingReachable_canonicalTJ hI, rfl⟩
  apply le_antisymm (le_csSup hbdd hmem)
  apply csSup_le ⟨D.countA (D.canonicalTJ I), hmem⟩
  rintro x ⟨J, hJ, rfl⟩; exact D.countA_le_countA_canonicalTJ_of_reachable hJ

/-- **Lemma 3 (`lem:max`)**:
For every independent set `I`, $\mathrm{can}(I)$ equals the canonical prefix union
$\bigcup_{i=1}^{m(I)} \{a_i\} \cup \bigcup_{i=1}^{k - m(I)} \{b_i\}$, where
$m(I) = \max_{J \in \mathcal{C}(I)} \nabla_J(A)$. -/
theorem canonicalTJ_eq_prefix_max {I : Finset V} (hI : G.IsIndepSet (I : Set V)) :
    let m := ((tokenJumpingComponentFinset G I).image D.countA).max'
      ((tokenJumpingComponentFinset_nonempty hI).image D.countA)
    D.canonicalTJ I = D.prefixA m ∪ D.prefixB (I.card - m) := by
  intro m
  have hm : D.countA (D.canonicalTJ I) = m := D.countA_canonicalTJ_eq_max' hI
  have hB : D.countB (D.canonicalTJ I) = I.card - m := by
    have hsum := D.countA_add_countB (D.canonicalTJ I)
    rw [D.card_canonicalTJ, hm] at hsum; omega
  have hLN := (D.isLeftNormalisedTJ_iff_eq_leftNormaliseTJ (D.canonicalTJ I)).mp
    (D.isLeftNormalisedTJ_canonicalTJ I)
  nth_rw 1 [hLN]
  rw [leftNormaliseTJ, hm, hB]

/-- If `I` and `J` are reachable from one another under Token Jumping, their canonical
configurations place the same number of tokens on chain $A$. -/
theorem countA_canonicalTJ_eq_of_reachable {I J : Finset V}
    (hIJ : TokenJumpingReachable G I J) :
    D.countA (D.canonicalTJ I) = D.countA (D.canonicalTJ J) := by
  apply le_antisymm
  · exact D.countA_le_countA_canonicalTJ_of_reachable
      (hIJ.symm.trans (D.tokenJumpingReachable_canonicalTJ hIJ.isIndepSet_left))
  · exact D.countA_le_countA_canonicalTJ_of_reachable
      (hIJ.trans (D.tokenJumpingReachable_canonicalTJ hIJ.isIndepSet_right))

/-- **Main Token Jumping Reachability Characterization Theorem**:
For any independent sets `I` and `J` of the same cardinality,
$I \leftrightsquigarrow J \iff \mathrm{can}(I) = \mathrm{can}(J)$. -/
theorem tokenJumpingReachable_iff_canonicalTJ_eq {I J : Finset V}
    (hI : G.IsIndepSet (I : Set V)) (hJ : G.IsIndepSet (J : Set V))
    (hcard : I.card = J.card) :
    TokenJumpingReachable G I J ↔ D.canonicalTJ I = D.canonicalTJ J := by
  constructor
  · intro hIJ
    apply D.eq_of_isLeftNormalisedTJ
      (D.isLeftNormalisedTJ_canonicalTJ I) (D.isLeftNormalisedTJ_canonicalTJ J)
    · rw [D.card_canonicalTJ, D.card_canonicalTJ, hcard]
    · exact D.countA_canonicalTJ_eq_of_reachable hIJ
  · intro heq
    have h1 := D.tokenJumpingReachable_canonicalTJ hI
    have h2 := D.tokenJumpingReachable_canonicalTJ hJ
    rw [heq] at h1; exact h1.trans h2.symm

/-- **Token-Count Reachability Characterization Theorem**:
For any independent sets `I` and `J` of the same cardinality,
$I \leftrightsquigarrow J \iff \nabla_{\mathrm{can}(I)}(A) = \nabla_{\mathrm{can}(J)}(A)$. -/
theorem tokenJumpingReachable_iff_countA_canonicalTJ_eq {I J : Finset V}
    (hI : G.IsIndepSet (I : Set V)) (hJ : G.IsIndepSet (J : Set V))
    (hcard : I.card = J.card) :
    TokenJumpingReachable G I J ↔
      D.countA (D.canonicalTJ I) = D.countA (D.canonicalTJ J) := by
  rw [D.tokenJumpingReachable_iff_canonicalTJ_eq hI hJ hcard]
  refine ⟨fun heq ↦ by rw [heq], fun hcountA ↦ ?_⟩
  apply D.eq_of_isLeftNormalisedTJ
    (D.isLeftNormalisedTJ_canonicalTJ I) (D.isLeftNormalisedTJ_canonicalTJ J)
  · rw [D.card_canonicalTJ, D.card_canonicalTJ, hcard]
  · exact hcountA

/-! #### 3.1 Step-Count Bounds and Polynomial-Time Decision Procedure -/

/-- The number of $B \to A$ transfer steps performed during Token Jumping canonicalisation on `I`
is $\nabla_{\mathrm{can}(I)}(A) - \nabla_I(A)$, which is bounded above by $\nabla_I(B) \le |I|$. -/
noncomputable def transferStepsTJ (I : Finset V) : ℕ :=
  D.countA (D.canonicalTJ I) - D.countA I

theorem transferStepsTJ_le_countB (I : Finset V) :
    D.transferStepsTJ I ≤ D.countB I := by
  unfold transferStepsTJ
  have h1 := D.countA_add_countB I
  have h2 := D.countA_add_countB (D.canonicalTJ I)
  have h3 := D.card_canonicalTJ I; omega

theorem transferStepsTJ_le_card (I : Finset V) :
    D.transferStepsTJ I ≤ I.card := by
  have h1 := D.transferStepsTJ_le_countB I; have h2 := D.countA_add_countB I; omega

theorem transferStepsTJ_le_card_univ (I : Finset V) :
    D.transferStepsTJ I ≤ Fintype.card V :=
  le_trans (D.transferStepsTJ_le_card I) (Finset.card_le_univ I)

/-- Starting from `D.leftNormaliseTJ I`, `D.canonicalTJ I` is reached in `D.transferStepsTJ I`
`TokenJumpingStep` moves. -/
theorem tokenJumpingStepsWithin_leftNormaliseTJ_canonicalTJ {I : Finset V}
    (hI : G.IsIndepSet (I : Set V)) :
    TokenJumpingStepsWithin G (D.transferStepsTJ I) (D.leftNormaliseTJ I) (D.canonicalTJ I) := by
  classical
  unfold transferStepsTJ
  rw [D.canonicalTJ_eq_transferLoopTJ, ← D.countA_leftNormaliseTJ I]
  exact D.tokenJumpingStepsWithin_transferLoopTJ (D.countB I)
    (D.isIndepSet_leftNormaliseTJ hI) (D.isLeftNormalisedTJ_leftNormaliseTJ I)

/-- Starting from any independent set `I`, `D.canonicalTJ I` is reached in at most `2 * I.card`
total `TokenJumpingStep` moves (at most `I.card` leftward moves followed by at most `I.card`
inter-chain transfers). -/
theorem tokenJumpingStepsWithin_canonicalTJ {I : Finset V} (hI : G.IsIndepSet (I : Set V)) :
    TokenJumpingStepsWithin G (2 * I.card) I (D.canonicalTJ I) := by
  have h1 := D.tokenJumpingStepsWithin_leftNormaliseTJ hI
  have h2 := D.tokenJumpingStepsWithin_leftNormaliseTJ_canonicalTJ hI
  have hle : I.card + D.transferStepsTJ I ≤ 2 * I.card := by
    have := D.transferStepsTJ_le_card I; omega
  exact (h1.trans h2).mono hle

/-- Computable decision procedure for Token Jumping on a graph equipped with a Dilworth-2
decomposition: verifies that `I` and `J` are independent sets of the same cardinality and compares
their canonical configurations computed by `D.transferLoopTJ`. -/
def decideTokenJumping [DecidableRel G.Adj] (I J : Finset V) : Bool :=
  decide (G.IsIndepSet (I : Set V)) &&
  decide (G.IsIndepSet (J : Set V)) &&
  decide (I.card = J.card) &&
  decide (D.transferLoopTJ (D.countB I) (D.leftNormaliseTJ I) =
    D.transferLoopTJ (D.countB J) (D.leftNormaliseTJ J))

/-- **Correctness of `decideTokenJumping`**:
`D.decideTokenJumping I J = true` if and only if `I` and `J` are reachable from one another under
Token Jumping. -/
theorem decideTokenJumping_eq_true_iff [DecidableRel G.Adj] (I J : Finset V) :
    D.decideTokenJumping I J = true ↔ TokenJumpingReachable G I J := by
  simp only [decideTokenJumping, Bool.and_eq_true, decide_eq_true_eq, and_assoc,
    ← D.canonicalTJ_eq_transferLoopTJ]
  exact ⟨fun ⟨hI, hJ, hcard, hcan⟩ ↦
      (D.tokenJumpingReachable_iff_canonicalTJ_eq hI hJ hcard).mpr hcan,
    fun hIJ ↦ ⟨hIJ.isIndepSet_left, hIJ.isIndepSet_right, hIJ.card_eq,
      (D.tokenJumpingReachable_iff_canonicalTJ_eq
        hIJ.isIndepSet_left hIJ.isIndepSet_right hIJ.card_eq).mp hIJ⟩⟩

/-- Decidability of `TokenJumpingReachable G I J` via `decideTokenJumping`. -/
def decidableTokenJumpingReachable [DecidableRel G.Adj] (I J : Finset V) :
    Decidable (TokenJumpingReachable G I J) :=
  decidable_of_iff (D.decideTokenJumping I J = true) (D.decideTokenJumping_eq_true_iff I J)

end Dilworth2Decomposition

/-- **Polynomial-Time Token Jumping Decision Theorem on Dilworth-2 Graphs**:
For any Dilworth-2 graph `G`, there exists a Dilworth-2 decomposition `D` such that for all
configurations `I, J`, Token Jumping reachability $I \leftrightsquigarrow J$ is decided by
`D.decideTokenJumping I J` in at most `I.card` and `J.card` inter-chain transfer steps. -/
theorem exists_decideTokenJumping_of_isDilworth2Graph
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsDilworth2Graph G) :
    ∃ D : Dilworth2Decomposition G,
      ∀ I J : Finset V,
        (D.decideTokenJumping I J = true ↔ TokenJumpingReachable G I J) ∧
        D.transferStepsTJ I ≤ I.card ∧ D.transferStepsTJ J ≤ J.card := by
  rcases nonempty_dilworth2Decomposition_iff.mpr (isDilworth2Graph_iff.mp hG) with ⟨D⟩
  exact ⟨D, fun I J ↦ ⟨D.decideTokenJumping_eq_true_iff I J,
    D.transferStepsTJ_le_card I, D.transferStepsTJ_le_card J⟩⟩

/-- **Polynomial-Time Token Jumping Decision Theorem on Threshold Signed Graphs**:
For any threshold signed graph `G`, there exists a Dilworth-2 decomposition `D` such that for all
configurations `I, J`, Token Jumping reachability $I \leftrightsquigarrow J$ is decided by
`D.decideTokenJumping I J` in at most `I.card` and `J.card` inter-chain transfer steps. -/
theorem exists_decideTokenJumping_of_isThresholdSignedGraph
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsThresholdSignedGraph G) :
    ∃ D : Dilworth2Decomposition G,
      ∀ I J : Finset V,
        (D.decideTokenJumping I J = true ↔ TokenJumpingReachable G I J) ∧
        D.transferStepsTJ I ≤ I.card ∧ D.transferStepsTJ J ≤ J.card :=
  exists_decideTokenJumping_of_isDilworth2Graph hG.isDilworth2Graph

/-! ### 4. Concrete Benchmark on the 12-Vertex Figure 1 Graph -/

/-- First size-3 independent configuration $I = \{2, 7, 8\}$ on the 12-vertex Figure 1 graph
`figIntroGraph`, with weights $(2.1, -1.2, -1.8)$ ($1$ token on chain $A$, $2$ tokens on chain
$B$). -/
def figIntroConfigI : Finset (Fin 12) := {2, 7, 8}

/-- Second size-3 independent configuration $J = \{1, 3, 8\}$ on the 12-vertex Figure 1 graph
`figIntroGraph`, with weights $(1.6, 2.7, -1.8)$ ($2$ tokens on chain $A$, $1$ token on chain
$B$). -/
def figIntroConfigJ : Finset (Fin 12) := {1, 3, 8}

/-- Shared canonical size-3 configuration $\mathrm{can}(I) = \mathrm{can}(J) = \{0, 1, 2\}$ on
`figIntroGraph`, placing all $3$ tokens at the leftmost three vertices of chain $A$ with weights
$(0.8, 1.6, 2.1)$. -/
def figIntroCanonicalConfig : Finset (Fin 12) := {0, 1, 2}

theorem figIntroConfigI_ne_figIntroConfigJ : figIntroConfigI ≠ figIntroConfigJ := by decide

private theorem figIntroGraph_adj_iff (u v : Fin 12) :
    figIntroGraph.Adj u v ↔ u ≠ v ∧
      (|figIntroWeights u + figIntroWeights v| ≥ 9 / 2 ∨
        |figIntroWeights u - figIntroWeights v| ≥ 5) := Iff.rfl

private theorem figIntroWeights_eq :
    figIntroWeights =
      ![4 / 5, 8 / 5, 21 / 10, 27 / 10, 16 / 5, 4,
        -3 / 5, -6 / 5, -9 / 5, -12 / 5, -16 / 5, -4] := rfl

theorem isIndepSet_figIntroConfigI :
    figIntroGraph.IsIndepSet (figIntroConfigI : Set (Fin 12)) := by
  intro u hu v hv huv
  simp only [figIntroConfigI, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hu hv
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
    simp [figIntroGraph_adj_iff, figIntroWeights_eq] at huv ⊢ <;> norm_num

theorem isIndepSet_figIntroConfigJ :
    figIntroGraph.IsIndepSet (figIntroConfigJ : Set (Fin 12)) := by
  intro u hu v hv huv
  simp only [figIntroConfigJ, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hu hv
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
    simp [figIntroGraph_adj_iff, figIntroWeights_eq] at huv ⊢ <;> norm_num

theorem isIndepSet_figIntroCanonicalConfig :
    figIntroGraph.IsIndepSet (figIntroCanonicalConfig : Set (Fin 12)) := by
  intro u hu v hv huv
  simp only [figIntroCanonicalConfig, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hu hv
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
    simp [figIntroGraph_adj_iff, figIntroWeights_eq] at huv ⊢ <;> norm_num

theorem isIndepSet_figIntroMidConfig :
    figIntroGraph.IsIndepSet (({0, 1, 6} : Finset (Fin 12)) : Set (Fin 12)) := by
  intro u hu v hv huv
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hu hv
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
    simp [figIntroGraph_adj_iff, figIntroWeights_eq] at huv ⊢ <;> norm_num

/-- On `figIntroDecomposition`, `canonicalTJ` transforms `figIntroConfigI = {2, 7, 8}` via
left-normalisation `{0, 6, 7}` and two $B \to A$ transfers (`{0, 1, 6}`, then `{0, 1, 2}`) to
`figIntroCanonicalConfig = {0, 1, 2}`. -/
theorem canonicalTJ_figIntroConfigI :
    figIntroDecomposition.canonicalTJ figIntroConfigI = figIntroCanonicalConfig := by
  classical
  have hcountB : figIntroDecomposition.countB figIntroConfigI = 2 := by decide
  have hLN : figIntroDecomposition.leftNormaliseTJ figIntroConfigI = {0, 6, 7} := by decide
  have htrans1 : figIntroDecomposition.transferBToATJ {0, 6, 7} = {0, 1, 6} := by decide
  have htrans2 : figIntroDecomposition.transferBToATJ {0, 1, 6} = figIntroCanonicalConfig := by
    decide
  have hcan1 : figIntroDecomposition.CanTransferBToATJ {0, 6, 7} := by
    refine ⟨by decide, by decide, ?_⟩; rw [htrans1]; exact isIndepSet_figIntroMidConfig
  have hcan2 : figIntroDecomposition.CanTransferBToATJ {0, 1, 6} := by
    refine ⟨by decide, by decide, ?_⟩; rw [htrans2]; exact isIndepSet_figIntroCanonicalConfig
  rw [figIntroDecomposition.canonicalTJ_eq_transferLoopTJ, hcountB, hLN,
    figIntroDecomposition.transferLoopTJ_succ_of_canTransfer 1 hcan1, htrans1,
    figIntroDecomposition.transferLoopTJ_succ_of_canTransfer 0 hcan2, htrans2,
    figIntroDecomposition.transferLoopTJ_zero]

/-- On `figIntroDecomposition`, `canonicalTJ` transforms `figIntroConfigJ = {1, 3, 8}` via
left-normalisation `{0, 1, 6}` and one $B \to A$ transfer to
`figIntroCanonicalConfig = {0, 1, 2}`. -/
theorem canonicalTJ_figIntroConfigJ :
    figIntroDecomposition.canonicalTJ figIntroConfigJ = figIntroCanonicalConfig := by
  classical
  have hcountB : figIntroDecomposition.countB figIntroConfigJ = 1 := by decide
  have hLN : figIntroDecomposition.leftNormaliseTJ figIntroConfigJ = {0, 1, 6} := by decide
  have htrans : figIntroDecomposition.transferBToATJ {0, 1, 6} = figIntroCanonicalConfig := by
    decide
  have hcan : figIntroDecomposition.CanTransferBToATJ {0, 1, 6} := by
    refine ⟨by decide, by decide, ?_⟩; rw [htrans]; exact isIndepSet_figIntroCanonicalConfig
  rw [figIntroDecomposition.canonicalTJ_eq_transferLoopTJ, hcountB, hLN,
    figIntroDecomposition.transferLoopTJ_succ_of_canTransfer 0 hcan, htrans,
    figIntroDecomposition.transferLoopTJ_zero]

/-- The distinct size-3 independent sets `figIntroConfigI = {2, 7, 8}` and
`figIntroConfigJ = {1, 3, 8}` on the 12-vertex Figure 1 threshold signed graph `figIntroGraph`
share the canonical configuration `{0, 1, 2}` and are therefore reachable from one another under
Token Jumping. -/
theorem tokenJumpingReachable_figIntroConfigI_figIntroConfigJ :
    TokenJumpingReachable figIntroGraph figIntroConfigI figIntroConfigJ := by
  rw [figIntroDecomposition.tokenJumpingReachable_iff_canonicalTJ_eq
    isIndepSet_figIntroConfigI isIndepSet_figIntroConfigJ (by decide),
    canonicalTJ_figIntroConfigI, canonicalTJ_figIntroConfigJ]

end Papers.arxiv_2607_10629

end
