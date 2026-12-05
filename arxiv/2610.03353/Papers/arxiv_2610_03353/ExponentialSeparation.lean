module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Dawid E. Kędzierski, Piotr Krasoń,
"Compatible Bases and Actuator Scheduling", arXiv:2610.03353 (v2),
https://arxiv.org/abs/2610.03353. Original paper copyright (c) 2026 Dawid E. Kędzierski,
Piotr Krasoń, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2610_03353.DepthFirstSearch
public import Papers.arxiv_2610_03353.KroneckerFamily

/-!
# Exponential Search-Tree Separation and Computational Benchmarks

This module formalizes the exact depth-first search separation theorem, per-depth visited-node
profiles, future-rank pruning counts, dimension-$d$ scaling laws, and computational benchmark
reproductions from Sections 10, 11, and 13 of Dawid E. Kędzierski and Piotr Krasoń,
*"Compatible Bases and Actuator Scheduling"* (`arXiv:2610.03353v2`).

For every integer $m \ge 1$ and every field $L$, we analyze `Matrix.baselineSearch` and
`Matrix.modifiedSearch` on the $3m$-dimensional Kronecker-product reachability family
`Matrix.expSepBlocks L m` over horizon $N = 3$:
- **Preprocessing and candidate ordering**: since the trimming index is $k_0 = 1$ (1-based
  $k_0 = 2$) and every actuator column is nonzero in slots `2` and `1`, every representative family
  $i \in \mathrm{Fin}\,(3m)$ has admissible block list `[2, 1]` of cardinality $2$, so fail-first
  sorting preserves the canonical actuator order `List.finRange (3 * m)` (first all $m$ type-$1$
  actuators, then all $m$ type-$2$ actuators, and finally all $m$ type-$3$ actuators).
- **Exact search outcomes**: both `Matrix.baselineSearch` and `Matrix.modifiedSearch` find and
  return `some (Matrix.expSepScheduleGood m)`.
- **Baseline search depth profile and exponential node count**: the baseline search visits $1$ node
  at each depth $0 \le k \le m$, $2^{k - m}$ nodes at each depth $m < k \le 2m$, and $2^{3m - k}$
  nodes at each depth $2m < k \le 3m$, totaling
  $$N_{\mathrm{base}}(m) = 3 \cdot 2^m + m - 2 = 3 \cdot 2^{d / 3} + \frac{d}{3} - 2$$
  visited recursive nodes before finding its first compatible basis.
- **Hyperplane obstruction and linear reachability-aware search**: whenever a summand $V_r$ assigns
  both its type-$1$ and type-$2$ actuators to slot `2` (1-based block $3$), every selected or
  remaining candidate vector in blocks $\ge 1$ has vanishing third local coordinate in $V_r$,
  restricting the attainable level-$1$ span to dimension at most $3m - 1 < 3m = w_2$ and causing
  `Matrix.IsFutureFeasible` to reject the branch immediately. Consequently, `Matrix.modifiedSearch`
  visits $1$ node at every depth $0 \le k \le 3m$, records $m$ future-rank pruning events, and
  visits
  $$N_{\mathrm{future}}(m) = 3m + 1 = d + 1$$
  nodes in total.
- **Benchmark reproductions**: over every field $L$, we prove the exact visited-node and
  pruning-event table across $m = 1, \ldots, 8$ ($d = 3, 6, \ldots, 24$) and the exact $13$-entry
  per-depth visit profiles at $m = 4$.

## Main declarations

- `Matrix.candidateBlocks_expSepBlocks`, `Matrix.length_candidateList_expSepBlocks`,
  `Matrix.failFirstOrder_expSepBlocks`:
  trimmed candidate lists `[2, 1]` of length $2$ and preserved fail-first actuator order.
- `Matrix.finrank_futurePrune_expSepBlocks_le`,
  `Matrix.not_isFutureFeasible_expSepBlocks_of_type0_two_of_type1_two`:
  codimension-$1$ hyperplane obstruction ($2 + 3(m - 1) = 3m - 1 < 3m$) rejecting any slot-`2`
  assignment of a type-$2$ actuator once its summand's type-$1$ actuator is in slot `2`.
- `Matrix.baselineSearch_expSepBlocks`, `Matrix.modifiedSearch_expSepBlocks`:
  both algorithms return `some (Matrix.expSepScheduleGood m)`.
- `Matrix.baselineVisitedByDepth_expSepBlocks`, `Matrix.baselineVisitedByDepth_expSepBlocks_eq`,
  `Matrix.baselineVisitedByDepth_expSepBlocks_of_le`,
  `Matrix.baselineVisitedByDepth_expSepBlocks_of_gt_of_le`,
  `Matrix.baselineVisitedByDepth_expSepBlocks_of_gt_two_mul_of_le`,
  `Matrix.baselineVisitedNodes_expSepBlocks`, `Matrix.baselineVisitedNodes_expSepBlocks_of_one_le`:
  exact per-depth and total visited-node counts for baseline depth-first search.
- `Matrix.modifiedVisitedByDepth_expSepBlocks`, `Matrix.modifiedVisitedByDepth_expSepBlocks_eq`,
  `Matrix.modifiedVisitedNodes_expSepBlocks`, `Matrix.modifiedVisitedNodes_expSepBlocks_of_one_le`,
  `Matrix.modifiedPruningEvents_expSepBlocks`,
  `Matrix.modifiedPruningEvents_expSepBlocks_of_one_le`,
  `Matrix.modifiedVisitedNodes_lt_baselineVisitedNodes_expSepBlocks`:
  exact per-depth node counts, total visited nodes $3m + 1$, future-rank pruning count $m$, and
  strict node-count reduction for all $m \ge 1$.
- `Matrix.baselineVisitedNodes_expSepBlocks_dim_formula`,
  `Matrix.modifiedVisitedNodes_expSepBlocks_dim_formula`,
  `Matrix.expSepBlocks_table1_counts`,
  `Matrix.baselineVisitedByDepth_expSepBlocks_four`,
  `Matrix.modifiedVisitedByDepth_expSepBlocks_four`:
  dimension-$d$ formulas and exact Section 11 benchmark reproductions.

## Source correspondence

- Section 10 (`\label{sec:exponential-family}`, Proposition 10.1
  `\label{prop:exponential-separation}`, lines 1555–1738):
  - Candidate lists and fail-first ordering (lines 1550–1553, 1621–1650):
    `Matrix.candidateBlocks_expSepBlocks`, `Matrix.length_candidateList_expSepBlocks`,
    `Matrix.failFirstOrder_expSepBlocks`.
  - Baseline search outcome, piecewise depth profile $N_k$, and exponential total count
    $N_{\mathrm{base}}(m) = 3 \cdot 2^m + m - 2$ (lines 1579–1582, 1621–1687):
    `Matrix.baselineSearch_expSepBlocks`, `Matrix.baselineVisitedByDepth_expSepBlocks`,
    `Matrix.baselineVisitedByDepth_expSepBlocks_of_le`,
    `Matrix.baselineVisitedByDepth_expSepBlocks_of_gt_of_le`,
    `Matrix.baselineVisitedByDepth_expSepBlocks_of_gt_two_mul_of_le`,
    `Matrix.baselineVisitedByDepth_expSepBlocks_eq`,
    `Matrix.baselineVisitedNodes_expSepBlocks`,
    `Matrix.baselineVisitedNodes_expSepBlocks_of_one_le`.
  - Future-rank hyperplane obstruction $2 + 3(m - 1) = 3m - 1 < w_2 = 3m$, linear node count
    $N_{\mathrm{future}}(m) = 3m + 1$, and $m$ pruning events (lines 1583–1588, 1689–1713):
    `Matrix.finrank_futurePrune_expSepBlocks_le`,
    `Matrix.not_isFutureFeasible_expSepBlocks_of_type0_two_of_type1_two`,
    `Matrix.modifiedSearch_expSepBlocks`, `Matrix.modifiedVisitedByDepth_expSepBlocks`,
    `Matrix.modifiedVisitedByDepth_expSepBlocks_eq`,
    `Matrix.modifiedVisitedNodes_expSepBlocks`,
    `Matrix.modifiedVisitedNodes_expSepBlocks_of_one_le`,
    `Matrix.modifiedPruningEvents_expSepBlocks`,
    `Matrix.modifiedPruningEvents_expSepBlocks_of_one_le`,
    `Matrix.modifiedVisitedNodes_lt_baselineVisitedNodes_expSepBlocks`.
  - Dimension-$d$ formulas ($d = 3m$, lines 1729–1738) and Section 13 conclusion summary
    (lines 1834–1846):
    `Matrix.baselineVisitedNodes_expSepBlocks_dim_formula`,
    `Matrix.modifiedVisitedNodes_expSepBlocks_dim_formula`.
- Section 11 (`\label{sec:experiments}`, Table 1 `\label{tab:nodecounts}`, lines 1741–1790):
  - Benchmark counts for $m = 1, \ldots, 8$: `Matrix.expSepBlocks_table1_counts`.
  - Depth-profile benchmark at $m = 4$ (lines 1781–1789):
    `Matrix.baselineVisitedByDepth_expSepBlocks_four`,
    `Matrix.modifiedVisitedByDepth_expSepBlocks_four`.

-/

@[expose] public section

namespace Papers.arxiv_2610_03353

open Matrix

/-! ### Preprocessing and candidate ordering on the Kronecker family -/

section Preprocessing

/-- For `m ≠ 0`, every representative family `i : Fin (3 * m)` of `Matrix.expSepBlocks L m` has
admissible trimmed block list `[2, 1]` (1-based blocks $3$ and $2$). -/
@[simp, grind =]
theorem candidateBlocks_expSepBlocks (L : Type*) [Field L] (m : ℕ) [NeZero m]
    (i : Fin (3 * m)) :
    candidateBlocks (expSepBlocks L m) i = [2, 1] :=
  candidateBlocks_fin_three_of_trimLevel_eq_one
    (trimLevel_expSepBlocks L m)
    (col_expSepBlocks_two_ne_zero L i)
    (col_expSepBlocks_one_ne_zero L i)

/-- For `m ≠ 0`, every candidate list of `Matrix.expSepBlocks L m` has length `2`. -/
@[grind =]
theorem length_candidateList_expSepBlocks (L : Type*) [Field L] (m : ℕ) [NeZero m]
    (i : Fin (3 * m)) :
    (candidateList (expSepBlocks L m) i).length = 2 := by
  simp

/-- Because all $3m$ candidate lists of `Matrix.expSepBlocks L m` have uniform cardinality `2`,
fail-first sorting preserves the type-ordered actuator sequence `List.finRange (3 * m)`. -/
@[simp, grind =]
theorem failFirstOrder_expSepBlocks (L : Type*) [Field L] (m : ℕ) [NeZero m] :
    failFirstOrder (expSepBlocks L m) = List.finRange (3 * m) :=
  failFirstOrder_eq_finRange_of_const_length (c := 2) fun i ↦ by simp

end Preprocessing

/-! ### Hyperplane future-rank obstruction on the Kronecker family -/

section HyperplaneObstruction

private lemma apply_eq_zero_of_mem_span {L ι : Type*} [Semiring L] {S : Set (ι → L)} {p : ι}
    (hS : ∀ v ∈ S, v p = 0) {w : ι → L} (hw : w ∈ Submodule.span L S) :
    w p = 0 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
  · exact fun v hv ↦ hS v hv
  · rfl
  · intro x y _ _ hx hy
    simp [hx, hy]
  · intro c x _ hx
    simp [hx]

private lemma apply_eq_zero_of_mem_futureSet_expSepBlocks {L : Type*} [Field L] {m : ℕ}
    {σ : Fin (3 * m) → Option (Fin 3)} {r : Fin m}
    (h0 : σ (expSepTypeBlockEquiv m (0, r)) = some 2)
    (h1 : σ (expSepTypeBlockEquiv m (1, r)) = some 2)
    {v : Fin (3 * m) → L}
    (hv : v ∈ partialTailSet (expSepBlocks L m) σ 1 ∪
      futureTailCandidates (expSepBlocks L m) σ 1) :
    v (expSepBlockLocalEquiv m (r, 2)) = 0 := by
  have hcol : ∃ (q : Fin (3 * m)) (b : Fin 3),
      (σ q = some b ∨ σ q = none) ∧ (1 : Fin 3) ≤ b ∧ (expSepBlocks L m b).col q = v := by
    rcases hv with ⟨q, b, hσ, hb, rfl⟩ | ⟨q, b, hq, hb, _, _, rfl⟩
    · exact ⟨q, b, Or.inl hσ, hb, rfl⟩
    · exact ⟨q, b, Or.inr (mem_unassignedFamilies_iff.mp hq), hb, rfl⟩
  rcases hcol with ⟨q, b, hσq, hb, rfl⟩
  obtain ⟨⟨t, r'⟩, rfl⟩ := (expSepTypeBlockEquiv m).surjective q
  by_cases hrr : r = r'
  · subst hrr
    fin_cases t <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hσq ⊢
    · rcases hσq with hsome | hnone
      · rw [h0, Option.some.injEq] at hsome
        subst hsome
        rw [col_expSepBlocks_two_type0]
        simp
      · rw [h0] at hnone
        cases hnone
    · rcases hσq with hsome | hnone
      · rw [h1, Option.some.injEq] at hsome
        subst hsome
        rw [col_expSepBlocks_two_type1]
        simp
      · rw [h1] at hnone
        cases hnone
    · fin_cases b <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hb ⊢
      · exact absurd hb (by decide)
      · rw [col_expSepBlocks_one_type2]
        simp
      · rw [col_expSepBlocks_two_type2]
        simp
  · rw [col_expSepBlocks_typeBlock, expSepEmbed_apply_blockLocal]
    simp [hrr]

/-- Hyperplane rank bound at level `1` (1-based tail $W_2$): if partial selection `σ` assigns both
the type-$1$ and type-$2$ actuators of summand `r` to slot `2` (1-based block $3$), then every
selected or remaining candidate vector in slots `≥ 1` vanishes at the third local coordinate of
$V_r$, so the span of `partialTailSet (expSepBlocks L m) σ 1 ∪
futureTailCandidates (expSepBlocks L m) σ 1` has dimension at most `3 * m - 1`. -/
theorem finrank_futurePrune_expSepBlocks_le (L : Type*) [Field L] {m : ℕ}
    {σ : Fin (3 * m) → Option (Fin 3)} {r : Fin m}
    (h0 : σ (expSepTypeBlockEquiv m (0, r)) = some 2)
    (h1 : σ (expSepTypeBlockEquiv m (1, r)) = some 2) :
    Module.finrank L
        (Submodule.span L
          (partialTailSet (expSepBlocks L m) σ 1 ∪
            futureTailCandidates (expSepBlocks L m) σ 1)) ≤
      3 * m - 1 := by
  set W := Submodule.span L
    (partialTailSet (expSepBlocks L m) σ 1 ∪ futureTailCandidates (expSepBlocks L m) σ 1)
  have hle : Module.finrank L W ≤ 3 * m := by
    simpa [Module.finrank_fin_fun] using Submodule.finrank_le W
  have hm : 0 < m := r.pos
  by_contra hgt
  have heq : Module.finrank L W = Module.finrank L (Fin (3 * m) → L) := by
    rw [Module.finrank_fin_fun]
    omega
  have htop : W = ⊤ := Submodule.eq_top_of_finrank_eq heq
  have hmem : expSepBasisVec L r 2 ∈ W := by
    rw [htop]
    trivial
  have hzero : expSepBasisVec L r 2 (expSepBlockLocalEquiv m (r, 2)) = 0 :=
    apply_eq_zero_of_mem_span
      (fun _ hv ↦ apply_eq_zero_of_mem_futureSet_expSepBlocks h0 h1 hv) hmem
  simp at hzero

/-- Future-feasibility rejection on `Matrix.expSepBlocks L m`: any partial selection `σ` that
assigns both the type-$1$ and type-$2$ actuators of some summand `r : Fin m` to slot `2` (1-based
block $3$) fails `Matrix.IsFutureFeasible`. -/
theorem not_isFutureFeasible_expSepBlocks_of_type0_two_of_type1_two (L : Type*) [Field L] {m : ℕ}
    {σ : Fin (3 * m) → Option (Fin 3)} {r : Fin m}
    (h0 : σ (expSepTypeBlockEquiv m (0, r)) = some 2)
    (h1 : σ (expSepTypeBlockEquiv m (1, r)) = some 2) :
    ¬ IsFutureFeasible (expSepBlocks L m) σ := by
  have hm_pos : 0 < m := r.pos
  have : NeZero m := ⟨Nat.ne_of_gt hm_pos⟩
  intro hfeas
  have hge := hfeas.2 1 (by rw [trimLevel_expSepBlocks])
  rw [tailRankProfile_expSepBlocks] at hge
  simp only [Matrix.cons_val] at hge
  have hle := finrank_futurePrune_expSepBlocks_le L h0 h1
  omega

end HyperplaneObstruction

/-! ### Phase-decomposed search-tree trace for baseline and modified DFS -/

section SearchTreeTrace

private lemma isLocalStepAdmissible_of_extends_isCompatibleRepBasis
    {L : Type*} [Field L] {d n : ℕ} {B : Fin n → Matrix (Fin d) (Fin d) L}
    {σ : Fin d → Option (Fin n)} {j : Fin d → Fin n} {i : Fin d}
    (hext : ExtendsPartial σ j) (hc : IsCompatibleRepBasis B j) (hi : σ i = none) :
    IsLocalStepAdmissible B σ i (j i) := by
  rw [isLocalStepAdmissible_iff]
  refine ⟨?_, ?_⟩
  · rw [← card_eq_blockQuota_of_isCompatibleRepBasis hc (j i), partialBlockCount_def]
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨i, by simp, by simp [hi]⟩
    · exact fun x hx ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ x, hext x (j i) (Finset.mem_filter.mp hx).2⟩
  · intro hmem
    have hsub : partialSelectedSet B σ ⊆ repCol B j '' ({i}ᶜ : Set (Fin d)) := by
      rintro v hv
      rcases mem_partialSelectedSet_iff.mp hv with ⟨x, b, hσx, rfl⟩
      have hne : x ≠ i := by
        rintro rfl
        rw [hi] at hσx
        cases hσx
      exact ⟨x, hne, by rw [repCol_def, hext x b hσx]⟩
    exact (LinearIndependent.notMem_span_image hc.isRepBasis.linearIndependent
      (by simp : i ∉ ({i}ᶜ : Set (Fin d)))) (Submodule.span_mono hsub hmem)

private lemma partialBlockCount_lt_card_of_injective {d n : ℕ} {α : Type*} [Fintype α]
    {σ : Fin d → Option (Fin n)} {b : Fin n} {emb : α → Fin d} (hemb : Function.Injective emb)
    {x₀ : α} (hx₀ : σ (emb x₀) ≠ some b)
    (hsub : ∀ q : Fin d, σ q = some b → ∃ x : α, emb x = q) :
    partialBlockCount σ b < Fintype.card α := by
  rw [partialBlockCount_def, ← Finset.card_univ, ← Finset.card_image_of_injective _ hemb]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨emb x₀, Finset.mem_image_of_mem emb (Finset.mem_univ x₀), by simp [hx₀]⟩
  · intro q hq
    rcases hsub q (Finset.mem_filter.mp hq).2 with ⟨x, rfl⟩
    exact Finset.mem_image_of_mem emb (Finset.mem_univ x)

private lemma drop_finRange_cons {n k : ℕ} (hk : k < n) :
    (List.finRange n).drop k = ⟨k, hk⟩ :: (List.finRange n).drop (k + 1) := by
  have hlen : k < (List.finRange n).length := by simpa using hk
  rw [List.drop_eq_getElem_cons hlen]; simp

private lemma drop_finRange_phase0 {m s : ℕ} (hs : s < m) :
    (List.finRange (3 * m)).drop s =
      expSepTypeBlockEquiv m (0, ⟨s, hs⟩) :: (List.finRange (3 * m)).drop (s + 1) := by
  rw [drop_finRange_cons (by omega)]; congr 1; ext; simp

private lemma drop_finRange_phase1 {m s : ℕ} (hs : s < m) :
    (List.finRange (3 * m)).drop (m + s) =
      expSepTypeBlockEquiv m (1, ⟨s, hs⟩) :: (List.finRange (3 * m)).drop (m + (s + 1)) := by
  have hstep : m + s + 1 = m + (s + 1) := by omega
  rw [drop_finRange_cons (by omega), hstep]; congr 1; ext; simp

private lemma drop_finRange_phase2 {m s : ℕ} (hs : s < m) :
    (List.finRange (3 * m)).drop (2 * m + s) =
      expSepTypeBlockEquiv m (2, ⟨s, hs⟩) :: (List.finRange (3 * m)).drop (2 * m + (s + 1)) := by
  have hstep : 2 * m + s + 1 = 2 * m + (s + 1) := by omega
  rw [drop_finRange_cons (by omega), hstep]; congr 1

private def phase1State (m s : ℕ) : Fin (3 * m) → Option (Fin 3) :=
  fun i ↦ if i.val < s then some 2 else none

private def phase2ChoiceBlock (b : Bool) : Fin 3 :=
  if b then 2 else 1

private def phase2State (m s : ℕ) (β : ℕ → Bool) : Fin (3 * m) → Option (Fin 3) :=
  fun i ↦
    if i.val < m then some 2
    else if i.val < m + s then some (phase2ChoiceBlock (β (i.val - m)))
    else none

private def phase3State (m s : ℕ) (β : ℕ → Bool) : Fin (3 * m) → Option (Fin 3) :=
  fun i ↦
    if i.val < m then some 2
    else if i.val < 2 * m then some (phase2ChoiceBlock (β (i.val - m)))
    else if i.val < 2 * m + s then some 2
    else none

private lemma phase1State_zero (m : ℕ) : phase1State m 0 = fun _ ↦ none := by
  ext i; simp [phase1State]

private lemma phase1State_update {m s : ℕ} (hs : s < m) :
    Function.update (phase1State m s) (expSepTypeBlockEquiv m (0, ⟨s, hs⟩)) (some 2) =
      phase1State m (s + 1) := by
  ext q
  by_cases hq : q = expSepTypeBlockEquiv m (0, ⟨s, hs⟩)
  · subst hq; simp [phase1State]
  · have hval : q.val ≠ s := fun hv ↦ hq (Fin.ext (by simpa using hv))
    rw [Function.update_of_ne hq]; simp only [phase1State]; split_ifs <;> first | rfl | omega

private lemma extendsPartial_phase1State {m s : ℕ} (hs : s ≤ m) :
    ExtendsPartial (phase1State m s) (expSepScheduleGood m) := by
  rw [extendsPartial_iff]
  intro i b hi
  simp only [phase1State] at hi
  split_ifs at hi with hlt
  rw [Option.some.injEq] at hi; subst hi
  rw [expSepScheduleGood_apply]; simp [lt_of_lt_of_le hlt hs]

private lemma phase2State_zero (m : ℕ) (β : ℕ → Bool) :
    phase2State m 0 β = phase1State m m := by
  ext i; simp only [phase2State, phase1State, add_zero]; split_ifs <;> rfl

private lemma phase2State_update {m s : ℕ} (hs : s < m) (β : ℕ → Bool) (b : Bool) :
    Function.update (phase2State m s β) (expSepTypeBlockEquiv m (1, ⟨s, hs⟩))
        (some (phase2ChoiceBlock b)) =
      phase2State m (s + 1) (Function.update β s b) := by
  ext q
  by_cases hq : q = expSepTypeBlockEquiv m (1, ⟨s, hs⟩)
  · subst hq
    have hval : (expSepTypeBlockEquiv m (1, ⟨s, hs⟩)).val = m + s := by simp
    simp only [Function.update_self, phase2State, hval]; split_ifs <;> try omega
    simp
  · have hval : q.val ≠ m + s := fun hv ↦ hq (Fin.ext (by simpa using hv))
    rw [Function.update_of_ne hq]
    simp only [phase2State]
    by_cases h1 : q.val < m
    · simp [h1]
    · by_cases h2 : q.val < m + s
      · have h2' : q.val < m + (s + 1) := by omega
        have hne : q.val - m ≠ s := by omega
        simp [h1, h2, h2', Function.update_of_ne hne]
      · have h2' : ¬ q.val < m + (s + 1) := by omega
        simp [h1, h2, h2']

private lemma extendsPartial_phase2State_false {m s : ℕ} (hs : s ≤ m) :
    ExtendsPartial (phase2State m s (fun _ ↦ false)) (expSepScheduleGood m) := by
  rw [extendsPartial_iff]
  intro i b hi
  simp only [phase2State, phase2ChoiceBlock, Bool.false_eq_true, ↓reduceIte] at hi
  rw [expSepScheduleGood_apply]
  split_ifs at hi with h1 h2
  · rw [Option.some.injEq] at hi; subst hi; simp [h1]
  · rw [Option.some.injEq] at hi; subst hi
    have hlt2 : i.val < 2 * m := by omega
    simp [h1, hlt2]

private lemma phase3State_zero (m : ℕ) (β : ℕ → Bool) :
    phase3State m 0 β = phase2State m m β := by
  ext i; simp only [phase3State, phase2State, add_zero]; split_ifs <;> first | rfl | omega

private lemma phase3State_update {m s : ℕ} (hs : s < m) (β : ℕ → Bool) :
    Function.update (phase3State m s β) (expSepTypeBlockEquiv m (2, ⟨s, hs⟩)) (some 2) =
      phase3State m (s + 1) β := by
  ext q
  by_cases hq : q = expSepTypeBlockEquiv m (2, ⟨s, hs⟩)
  · subst hq
    have hval : (expSepTypeBlockEquiv m (2, ⟨s, hs⟩)).val = 2 * m + s := by simp
    simp only [Function.update_self, phase3State, hval]; split_ifs <;> first | rfl | omega
  · have hval : q.val ≠ 2 * m + s := fun hv ↦ hq (Fin.ext (by simpa using hv))
    rw [Function.update_of_ne hq]; simp only [phase3State]; split_ifs <;> first | rfl | omega

private lemma extendsPartial_phase3State_false (m s : ℕ) :
    ExtendsPartial (phase3State m s (fun _ ↦ false)) (expSepScheduleGood m) := by
  rw [extendsPartial_iff]
  intro i b hi
  simp only [phase3State, phase2ChoiceBlock, Bool.false_eq_true, ↓reduceIte] at hi
  rw [expSepScheduleGood_apply]
  split_ifs at hi with h1 h2 h3
  · rw [Option.some.injEq] at hi; subst hi; simp [h1]
  · rw [Option.some.injEq] at hi; subst hi; simp [h1, h2]
  · rw [Option.some.injEq] at hi; subst hi; simp [h1, h2]

private lemma phase3State_full_getD {m : ℕ} {β : ℕ → Bool} (hβ : ∀ r < m, β r = false)
    (dflt : Fin 3) :
    (fun i ↦ (phase3State m m β i).getD dflt) = expSepScheduleGood m := by
  ext i
  simp only [phase3State, phase2ChoiceBlock, expSepScheduleGood_apply]
  by_cases h1 : i.val < m
  · simp [h1]
  · by_cases h2 : i.val < 2 * m
    · simp [h1, h2, hβ (i.val - m) (by omega)]
    · have h3 : i.val < 2 * m + m := by have := i.isLt; omega
      simp [h1, h2, h3]

private lemma phase2State_type0 {m s : ℕ} (β : ℕ → Bool) (r : Fin m) :
    phase2State m s β (expSepTypeBlockEquiv m (0, r)) = some 2 := by simp [phase2State]

private lemma phase2State_type1 {m s : ℕ} (β : ℕ → Bool) (r : Fin m) :
    phase2State m s β (expSepTypeBlockEquiv m (1, r)) =
      if r.val < s then some (phase2ChoiceBlock (β r.val)) else none := by
  have hval : (expSepTypeBlockEquiv m (1, r)).val = m + r.val := by simp
  have h1 : ¬ m + r.val < m := by omega
  simp [phase2State, hval, h1]

private lemma phase2State_type2 {m s : ℕ} (hs : s ≤ m) (β : ℕ → Bool) (r : Fin m) :
    phase2State m s β (expSepTypeBlockEquiv m (2, r)) = none := by
  have hval : (expSepTypeBlockEquiv m (2, r)).val = 2 * m + r.val := by simp
  have h1 : ¬ 2 * m + r.val < m := by omega
  have h2 : ¬ 2 * m + r.val < m + s := by omega
  simp [phase2State, hval, h1, h2]

private lemma phase3State_type0 {m s : ℕ} (β : ℕ → Bool) (r : Fin m) :
    phase3State m s β (expSepTypeBlockEquiv m (0, r)) = some 2 := by simp [phase3State]

private lemma phase3State_type1 {m s : ℕ} (β : ℕ → Bool) (r : Fin m) :
    phase3State m s β (expSepTypeBlockEquiv m (1, r)) =
      some (phase2ChoiceBlock (β r.val)) := by
  have hval : (expSepTypeBlockEquiv m (1, r)).val = m + r.val := by simp
  have h1 : ¬ m + r.val < m := by omega
  have h2 : m + r.val < 2 * m := by omega
  simp [phase3State, hval, h1, h2]

private lemma phase3State_type2 {m s : ℕ} (β : ℕ → Bool) (r : Fin m) :
    phase3State m s β (expSepTypeBlockEquiv m (2, r)) =
      if r.val < s then some 2 else none := by
  have hval : (expSepTypeBlockEquiv m (2, r)).val = 2 * m + r.val := by simp
  have h1 : ¬ 2 * m + r.val < m := by omega
  have h2 : ¬ 2 * m + r.val < 2 * m := by omega
  simp [phase3State, hval, h1, h2]

private lemma isLocalStepAdmissible_phase2State (L : Type*) [Field L] {m s : ℕ} (hs : s < m)
    (β : ℕ → Bool) (b : Bool) :
    IsLocalStepAdmissible (expSepBlocks L m) (phase2State m s β)
      (expSepTypeBlockEquiv m (1, ⟨s, hs⟩)) (phase2ChoiceBlock b) := by
  rw [isLocalStepAdmissible_iff]
  refine ⟨?_, ?_⟩
  · cases b
    · change partialBlockCount (phase2State m s β) 1 < blockQuota (expSepBlocks L m) 1
      rw [blockQuota_expSepBlocks]; simp only [Matrix.cons_val]
      simpa using partialBlockCount_lt_card_of_injective
        (emb := fun x : Fin m ↦ expSepTypeBlockEquiv m (1, x))
        (fun x y h ↦ by simpa using (expSepTypeBlockEquiv m).injective h)
        (x₀ := ⟨s, hs⟩) (by simp [phase2State_type1]) fun q hq ↦ by
          obtain ⟨⟨t, r'⟩, rfl⟩ := (expSepTypeBlockEquiv m).surjective q
          fin_cases t <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hq ⊢
          · rw [phase2State_type0] at hq; cases hq
          · exact ⟨r', rfl⟩
          · rw [phase2State_type2 hs.le] at hq; cases hq
    · change partialBlockCount (phase2State m s β) 2 < blockQuota (expSepBlocks L m) 2
      rw [blockQuota_expSepBlocks]; simp only [Matrix.cons_val]
      simpa using partialBlockCount_lt_card_of_injective
        (emb := fun x : Fin (2 * m) ↦ (⟨x.val, by omega⟩ : Fin (3 * m)))
        (fun x y h ↦ Fin.ext (by simpa using congrArg Fin.val h))
        (x₀ := ⟨m + s, by omega⟩) (by simp [phase2State]) fun q hq ↦ by
          simp only [phase2State] at hq
          split_ifs at hq with h1 h2 <;> exact ⟨⟨q.val, by omega⟩, rfl⟩
  · have hvanish :
        ∀ v ∈ partialSelectedSet (expSepBlocks L m) (phase2State m s β),
          v (expSepBlockLocalEquiv m (⟨s, hs⟩, 1)) = 0 ∧
            v (expSepBlockLocalEquiv m (⟨s, hs⟩, 2)) = 0 := by
      rintro v ⟨q, bq, hσq, rfl⟩
      obtain ⟨⟨t, r'⟩, rfl⟩ := (expSepTypeBlockEquiv m).surjective q
      fin_cases t <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hσq ⊢
      · rw [phase2State_type0, Option.some.injEq] at hσq; subst hσq
        rw [col_expSepBlocks_two_type0]; simp
      · rw [phase2State_type1] at hσq; split_ifs at hσq with hlt
        have hrne : (⟨s, hs⟩ : Fin m) ≠ r' := fun hrr ↦ by
          have hv : s = r'.val := congrArg Fin.val hrr; omega
        rw [col_expSepBlocks_typeBlock]; simp [hrne]
      · rw [phase2State_type2 hs.le] at hσq; cases hσq
    intro hmem
    cases b
    · change (expSepBlocks L m 1).col (expSepTypeBlockEquiv m (1, ⟨s, hs⟩)) ∈ _ at hmem
      have hz := apply_eq_zero_of_mem_span (fun v hv ↦ (hvanish v hv).2) hmem
      rw [col_expSepBlocks_one_type1] at hz; simp at hz
    · change (expSepBlocks L m 2).col (expSepTypeBlockEquiv m (1, ⟨s, hs⟩)) ∈ _ at hmem
      have hz := apply_eq_zero_of_mem_span (fun v hv ↦ (hvanish v hv).1) hmem
      rw [col_expSepBlocks_two_type1] at hz; simp at hz

private lemma not_isLocalStepAdmissible_phase3State_one (L : Type*) [Field L] {m s : ℕ}
    (hs : s < m) (β : ℕ → Bool) :
    ¬ IsLocalStepAdmissible (expSepBlocks L m) (phase3State m s β)
      (expSepTypeBlockEquiv m (2, ⟨s, hs⟩)) 1 := by
  rw [isLocalStepAdmissible_iff]
  rintro ⟨_, hnot⟩
  exact hnot (by
    rw [col_expSepBlocks_one_type2]
    exact Submodule.subset_span
      ⟨expSepTypeBlockEquiv m (0, ⟨s, hs⟩), 2, phase3State_type0 β ⟨s, hs⟩,
        col_expSepBlocks_two_type0 L ⟨s, hs⟩⟩)

private lemma not_isLocalStepAdmissible_phase3State_two_of_true (L : Type*) [Field L] {m s : ℕ}
    (hs : s < m) {β : ℕ → Bool} (hβs : β s = true) :
    ¬ IsLocalStepAdmissible (expSepBlocks L m) (phase3State m s β)
      (expSepTypeBlockEquiv m (2, ⟨s, hs⟩)) 2 := by
  rw [isLocalStepAdmissible_iff]
  rintro ⟨_, hnot⟩
  apply hnot; rw [col_expSepBlocks_two_type2]
  refine add_mem
    (Submodule.subset_span
      ⟨expSepTypeBlockEquiv m (0, ⟨s, hs⟩), 2, phase3State_type0 β ⟨s, hs⟩,
        col_expSepBlocks_two_type0 L ⟨s, hs⟩⟩)
    (Submodule.subset_span
      ⟨expSepTypeBlockEquiv m (1, ⟨s, hs⟩), 2, ?_, col_expSepBlocks_two_type1 L ⟨s, hs⟩⟩)
  rw [phase3State_type1]; simp [phase2ChoiceBlock, hβs]

private lemma isLocalStepAdmissible_phase3State_two_of_forall_false (L : Type*) [Field L] {m s : ℕ}
    (hs : s < m) {β : ℕ → Bool} (hβ : ∀ r ≤ s, β r = false) :
    IsLocalStepAdmissible (expSepBlocks L m) (phase3State m s β)
      (expSepTypeBlockEquiv m (2, ⟨s, hs⟩)) 2 := by
  rw [isLocalStepAdmissible_iff]
  refine ⟨?_, ?_⟩
  · rw [blockQuota_expSepBlocks]; simp only [Matrix.cons_val]
    let emb : Fin m × Bool → Fin (3 * m) := fun p ↦
      if p.2 then
        if p.1.val ≤ s then expSepTypeBlockEquiv m (2, p.1) else expSepTypeBlockEquiv m (1, p.1)
      else expSepTypeBlockEquiv m (0, p.1)
    have hemb : Function.Injective emb := by
      rintro ⟨r₁, b₁⟩ ⟨r₂, b₂⟩ h
      have hsymm := congrArg (expSepTypeBlockEquiv m).symm h
      cases b₁ <;> cases b₂
      · simp only [emb, Bool.false_eq_true, ↓reduceIte, Equiv.symm_apply_apply,
          Prod.mk.injEq] at hsymm
        exact Prod.ext hsymm.2 rfl
      · simp only [emb, Bool.false_eq_true, ↓reduceIte] at hsymm
        split_ifs at hsymm <;> simp at hsymm
      · simp only [emb, Bool.false_eq_true, ↓reduceIte] at hsymm
        split_ifs at hsymm <;> simp at hsymm
      · simp only [emb, ↓reduceIte] at hsymm
        split_ifs at hsymm <;>
          · simp only [Equiv.symm_apply_apply, Prod.mk.injEq] at hsymm
            exact Prod.ext hsymm.2 rfl
    have hcard := partialBlockCount_lt_card_of_injective (σ := phase3State m s β) (b := 2) hemb
      (x₀ := (⟨s, hs⟩, true)) (by simp [emb, phase3State_type2]) fun q hq ↦ by
        obtain ⟨⟨t, r'⟩, rfl⟩ := (expSepTypeBlockEquiv m).surjective q
        fin_cases t <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hq ⊢
        · exact ⟨(r', false), rfl⟩
        · rw [phase3State_type1] at hq
          have hrgt : ¬ r'.val ≤ s := fun hrle ↦ by simp [phase2ChoiceBlock, hβ r'.val hrle] at hq
          exact ⟨(r', true), by simp [emb, hrgt]⟩
        · rw [phase3State_type2] at hq; split_ifs at hq with hlt'
          exact ⟨(r', true), by simp [emb, hlt'.le]⟩
    simpa [Nat.mul_comm] using hcard
  · have hvanish :
        ∀ v ∈ partialSelectedSet (expSepBlocks L m) (phase3State m s β),
          v (expSepBlockLocalEquiv m (⟨s, hs⟩, 1)) = 0 := by
      rintro v ⟨q, bq, hσq, rfl⟩
      obtain ⟨⟨t, r'⟩, rfl⟩ := (expSepTypeBlockEquiv m).surjective q
      by_cases hrr : (⟨s, hs⟩ : Fin m) = r'
      · subst hrr
        fin_cases t <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hσq ⊢
        · rw [phase3State_type0, Option.some.injEq] at hσq; subst hσq
          rw [col_expSepBlocks_two_type0]; simp
        · rw [phase3State_type1] at hσq
          simp only [phase2ChoiceBlock, hβ s le_rfl, Bool.false_eq_true, ↓reduceIte,
            Option.some.injEq] at hσq
          subst hσq; rw [col_expSepBlocks_one_type1]; simp
        · rw [phase3State_type2] at hσq; simp at hσq
      · rw [col_expSepBlocks_typeBlock, expSepEmbed_apply_blockLocal]; simp [hrr]
    intro hmem
    have hz := apply_eq_zero_of_mem_span hvanish hmem
    rw [col_expSepBlocks_two_type2] at hz; simp at hz

private lemma baselineDFS_phase3_all_false (L : Type*) [Field L] (m : ℕ) [NeZero m] :
    ∀ {q s : ℕ}, s + q = m → ∀ {β : ℕ → Bool}, (∀ r < m, β r = false) →
      baselineDFS (expSepBlocks L m) ((List.finRange (3 * m)).drop (2 * m + s))
          (phase3State m s β) =
        (some (expSepScheduleGood m), fun d ↦ if d ≤ q then 1 else 0)
  | 0, s, hsq, β, hβ => by
    have hs : s = m := by omega
    rw [hs, List.drop_eq_nil_of_le (by simp; omega), baselineDFS_nil, phase3State_full_getD hβ]
    ext d; · rfl
    dsimp only; split_ifs <;> omega
  | q + 1, s, hsq, β, hβ => by
    have hs : s < m := by omega
    have hadm2 := isLocalStepAdmissible_phase3State_two_of_forall_false L hs
      (β := β) fun r hr ↦ hβ r (by omega)
    have hrec := baselineDFS_phase3_all_false L m (q := q) (s := s + 1) (by omega) hβ
    rw [drop_finRange_phase2 hs,
      baselineDFS_cons_two_of_admissible_of_isSome (candidateBlocks_expSepBlocks L m _) hadm2
        (by rw [phase3State_update hs β, hrec]; rfl),
      phase3State_update hs β, hrec]
    ext d; · rfl
    cases d with | zero => simp | succ d' => dsimp only; split_ifs <;> omega

private lemma baselineDFS_phase3_first_true (L : Type*) [Field L] (m : ℕ) [NeZero m] :
    ∀ {q s r₀ : ℕ}, s + q = r₀ → r₀ < m → ∀ {β : ℕ → Bool},
      (∀ r < r₀, β r = false) → β r₀ = true →
      baselineDFS (expSepBlocks L m) ((List.finRange (3 * m)).drop (2 * m + s))
          (phase3State m s β) =
        (none, fun d ↦ if d ≤ q then 1 else 0)
  | 0, s, r₀, hsq, hr₀, β, _, htrue => by
    have hs : s = r₀ := by omega
    subst hs
    rw [drop_finRange_phase2 hr₀,
      baselineDFS_cons_two_of_not_admissible_of_not_admissible
        (candidateBlocks_expSepBlocks L m _)
        (not_isLocalStepAdmissible_phase3State_two_of_true L hr₀ htrue)
        (not_isLocalStepAdmissible_phase3State_one L hr₀ β)]
    ext d; · rfl
    dsimp only; split_ifs <;> omega
  | q + 1, s, r₀, hsq, hr₀, β, hfalse, htrue => by
    have hs : s < m := by omega
    have hadm2 := isLocalStepAdmissible_phase3State_two_of_forall_false L hs
      (β := β) fun r hr ↦ hfalse r (by omega)
    have hrec := baselineDFS_phase3_first_true L m (q := q) (s := s + 1) (r₀ := r₀)
      (by omega) hr₀ hfalse htrue
    rw [drop_finRange_phase2 hs,
      baselineDFS_cons_two_of_admissible_of_eq_none_of_not_admissible
        (candidateBlocks_expSepBlocks L m _) hadm2
        (by rw [phase3State_update hs β, hrec])
        (not_isLocalStepAdmissible_phase3State_one L hs β),
      phase3State_update hs β, hrec]
    ext d; · rfl
    cases d with | zero => simp | succ d' => dsimp only; split_ifs <;> omega

private lemma baselineDFS_phase2_after_true (L : Type*) [Field L] (m : ℕ) [NeZero m] :
    ∀ {q s r₀ : ℕ}, s + q = m → r₀ < s → ∀ {β : ℕ → Bool},
      (∀ r < r₀, β r = false) → β r₀ = true →
      baselineDFS (expSepBlocks L m) ((List.finRange (3 * m)).drop (m + s))
          (phase2State m s β) =
        (none, fun d ↦ if d ≤ q then 2 ^ d else if d ≤ q + r₀ then 2 ^ q else 0)
  | 0, s, r₀, hsq, hr₀, β, hfalse, htrue => by
    have hs : s = m := by omega
    rw [hs] at hr₀ ⊢
    have hm2 : m + m = 2 * m + 0 := by omega
    rw [hm2, ← phase3State_zero m β,
      baselineDFS_phase3_first_true L m (q := r₀) (s := 0) (r₀ := r₀) (by omega) hr₀ hfalse htrue]
    ext d; · rfl
    dsimp only
    by_cases hd0 : d = 0
    · subst hd0; simp
    · by_cases hdr : d ≤ r₀ <;> simp [hd0, hdr]
  | q + 1, s, r₀, hsq, hr₀, β, hfalse, htrue => by
    have hs : s < m := by omega
    have hupd2 : Function.update (phase2State m s β) (expSepTypeBlockEquiv m (1, ⟨s, hs⟩))
        (some 2) = phase2State m (s + 1) (Function.update β s true) := phase2State_update hs β true
    have hupd1 : Function.update (phase2State m s β) (expSepTypeBlockEquiv m (1, ⟨s, hs⟩))
        (some 1) = phase2State m (s + 1) (Function.update β s false) :=
      phase2State_update hs β false
    have hrec2 := baselineDFS_phase2_after_true L m (q := q) (s := s + 1) (r₀ := r₀)
      (by omega) (by omega) (β := Function.update β s true)
      (fun r hr ↦ by rw [Function.update_of_ne (by omega)]; exact hfalse r hr)
      (by rw [Function.update_of_ne (by omega)]; exact htrue)
    have hrec1 := baselineDFS_phase2_after_true L m (q := q) (s := s + 1) (r₀ := r₀)
      (by omega) (by omega) (β := Function.update β s false)
      (fun r hr ↦ by rw [Function.update_of_ne (by omega)]; exact hfalse r hr)
      (by rw [Function.update_of_ne (by omega)]; exact htrue)
    rw [drop_finRange_phase1 hs,
      baselineDFS_cons_two_of_admissible_of_eq_none_of_admissible
        (candidateBlocks_expSepBlocks L m _) (isLocalStepAdmissible_phase2State L hs β true)
        (by rw [hupd2, hrec2]) (isLocalStepAdmissible_phase2State L hs β false),
      hupd2, hupd1, hrec2, hrec1]
    ext d; · rfl
    cases d with
    | zero => simp
    | succ d' =>
      dsimp only
      by_cases h1 : d' ≤ q
      · have h1' : d' + 1 ≤ q + 1 := by omega
        simp only [h1, h1', ↓reduceIte, pow_succ]; omega
      · by_cases h2 : d' ≤ q + r₀
        · have h1' : ¬ d' + 1 ≤ q + 1 := by omega
          have h2' : d' + 1 ≤ q + 1 + r₀ := by omega
          simp only [h1, h1', h2, h2', ↓reduceIte, pow_succ]; omega
        · have h1' : ¬ d' + 1 ≤ q + 1 := by omega
          have h2' : ¬ d' + 1 ≤ q + 1 + r₀ := by omega
          simp [h1, h1', h2, h2']

private lemma baselineDFS_phase2_all_false (L : Type*) [Field L] (m : ℕ) [NeZero m] :
    ∀ {q s : ℕ}, s + q = m → ∀ {β : ℕ → Bool}, (∀ r < s, β r = false) →
      baselineDFS (expSepBlocks L m) ((List.finRange (3 * m)).drop (m + s))
          (phase2State m s β) =
        (some (expSepScheduleGood m), fun d ↦
          if d ≤ q then 2 ^ d
          else if d ≤ m then 2 ^ q
          else if d ≤ m + q then 2 ^ (m + q - d)
          else 0)
  | 0, s, hsq, β, hfalse => by
    have hs : s = m := by omega
    rw [hs] at hfalse ⊢
    have hm2 : m + m = 2 * m + 0 := by omega
    rw [hm2, ← phase3State_zero m β,
      baselineDFS_phase3_all_false L m (q := m) (s := 0) (by omega) hfalse]
    ext d; · rfl
    dsimp only
    by_cases hd0 : d = 0
    · subst hd0; simp
    · by_cases hdm : d ≤ m <;> simp [hd0, hdm]
  | q + 1, s, hsq, β, hfalse => by
    have hs : s < m := by omega
    have hupd2 : Function.update (phase2State m s β) (expSepTypeBlockEquiv m (1, ⟨s, hs⟩))
        (some 2) = phase2State m (s + 1) (Function.update β s true) := phase2State_update hs β true
    have hupd1 : Function.update (phase2State m s β) (expSepTypeBlockEquiv m (1, ⟨s, hs⟩))
        (some 1) = phase2State m (s + 1) (Function.update β s false) :=
      phase2State_update hs β false
    have hrec2 := baselineDFS_phase2_after_true L m (q := q) (s := s + 1) (r₀ := s)
      (by omega) (Nat.lt_succ_self s) (β := Function.update β s true)
      (fun r hr ↦ by rw [Function.update_of_ne (by omega)]; exact hfalse r hr)
      (Function.update_self s true β)
    have hrec1 := baselineDFS_phase2_all_false L m (q := q) (s := s + 1) (by omega)
      (β := Function.update β s false) fun r hr ↦ by
        by_cases hrs : r = s
        · subst hrs; exact Function.update_self r false β
        · rw [Function.update_of_ne hrs]; exact hfalse r (by omega)
    rw [drop_finRange_phase1 hs,
      baselineDFS_cons_two_of_admissible_of_eq_none_of_admissible
        (candidateBlocks_expSepBlocks L m _) (isLocalStepAdmissible_phase2State L hs β true)
        (by rw [hupd2, hrec2]) (isLocalStepAdmissible_phase2State L hs β false),
      hupd2, hupd1, hrec2, hrec1]
    ext d; · rfl
    cases d with
    | zero => simp
    | succ d' =>
      dsimp only
      by_cases h1 : d' ≤ q
      · have h1' : d' + 1 ≤ q + 1 := by omega
        simp only [h1, h1', ↓reduceIte, pow_succ]; omega
      · by_cases h2 : d' + 1 ≤ m
        · have h1' : ¬ d' + 1 ≤ q + 1 := by omega
          have h2a : d' ≤ q + s := by omega
          have h2b : d' ≤ m := by omega
          simp only [h1, h1', h2, h2a, h2b, ↓reduceIte, pow_succ]; omega
        · by_cases h3 : d' + 1 ≤ m + (q + 1)
          · have h1' : ¬ d' + 1 ≤ q + 1 := by omega
            have h2a : ¬ d' ≤ q + s := by omega
            simp only [h1, h1', h2, h2a, h3, ↓reduceIte, zero_add]
            by_cases hdm : d' ≤ m
            · have heq : m + (q + 1) - (d' + 1) = q := by omega
              simp [hdm, heq]
            · have h3' : d' ≤ m + q := by omega
              have heq : m + (q + 1) - (d' + 1) = m + q - d' := by omega
              simp [hdm, h3', heq]
          · have h1' : ¬ d' + 1 ≤ q + 1 := by omega
            have h2a : ¬ d' ≤ q + s := by omega
            have hdm : ¬ d' ≤ m := by omega
            have h3' : ¬ d' ≤ m + q := by omega
            simp [h1, h1', h2, h2a, hdm, h3, h3']

private lemma baselineDFS_phase1 (L : Type*) [Field L] (m : ℕ) [NeZero m] :
    ∀ {q s : ℕ}, s + q = m →
      baselineDFS (expSepBlocks L m) ((List.finRange (3 * m)).drop s) (phase1State m s) =
        (some (expSepScheduleGood m), fun k ↦
          if k ≤ q then 1
          else if k ≤ m + q then 2 ^ (k - q)
          else if k ≤ 2 * m + q then 2 ^ (2 * m + q - k)
          else 0)
  | 0, s, hsq => by
    have hs : s = m := by omega
    rw [hs, ← phase2State_zero m (fun _ ↦ false)]
    have hrec := baselineDFS_phase2_all_false L m (q := m) (s := 0) (by omega)
      (β := fun _ ↦ false) (fun _ h ↦ absurd h (Nat.not_lt_zero _))
    rw [Nat.add_zero] at hrec; rw [hrec]
    ext k; · rfl
    dsimp only
    have h2m : m + m = 2 * m := by omega
    by_cases hk0 : k ≤ 0
    · have hk : k = 0 := by omega
      subst hk; simp
    · by_cases hkm : k ≤ m <;> simp [hk0, hkm, h2m]
  | q + 1, s, hsq => by
    have hs : s < m := by omega
    have hadm2 : IsLocalStepAdmissible (expSepBlocks L m) (phase1State m s)
        (expSepTypeBlockEquiv m (0, ⟨s, hs⟩)) 2 := by
      simpa using isLocalStepAdmissible_of_extends_isCompatibleRepBasis
        (i := expSepTypeBlockEquiv m (0, ⟨s, hs⟩))
        (extendsPartial_phase1State hs.le) (isCompatibleRepBasis_expSepScheduleGood L m)
        (by simp [phase1State])
    have hrec := baselineDFS_phase1 L m (q := q) (s := s + 1) (by omega)
    rw [drop_finRange_phase0 hs,
      baselineDFS_cons_two_of_admissible_of_isSome (candidateBlocks_expSepBlocks L m _) hadm2
        (by rw [phase1State_update hs, hrec]; rfl),
      phase1State_update hs, hrec]
    ext k; · rfl
    cases k with
    | zero => simp
    | succ k' =>
      dsimp only
      have h1 : k' + 1 ≤ q + 1 ↔ k' ≤ q := by omega
      have h2 : k' + 1 ≤ m + (q + 1) ↔ k' ≤ m + q := by omega
      have h3 : k' + 1 ≤ 2 * m + (q + 1) ↔ k' ≤ 2 * m + q := by omega
      have hs1 : k' + 1 - (q + 1) = k' - q := by omega
      have hs2 : 2 * m + (q + 1) - (k' + 1) = 2 * m + q - k' := by omega
      simp [h1, h2, h3, hs1, hs2]

private lemma baselineDFS_root_expSepBlocks (L : Type*) [Field L] (m : ℕ) [NeZero m] :
    baselineDFS (expSepBlocks L m) (failFirstOrder (expSepBlocks L m)) (fun _ ↦ none) =
      (some (expSepScheduleGood m), fun k ↦
        if k ≤ m then 1
        else if k ≤ 2 * m then 2 ^ (k - m)
        else if k ≤ 3 * m then 2 ^ (3 * m - k)
        else 0) := by
  have h0 := baselineDFS_phase1 L m (q := m) (s := 0) (Nat.zero_add m)
  simp only [List.drop_zero, phase1State_zero] at h0
  rw [failFirstOrder_expSepBlocks, h0]
  have h2m : m + m = 2 * m := by omega
  have h3m : 2 * m + m = 3 * m := by omega
  simp [h2m, h3m]

private lemma modifiedDFS_phase3 (L : Type*) [Field L] (m : ℕ) [NeZero m] :
    ∀ {q s : ℕ}, s + q = m →
      modifiedDFS (expSepBlocks L m) ((List.finRange (3 * m)).drop (2 * m + s))
          (phase3State m s (fun _ ↦ false)) =
        (some (expSepScheduleGood m), (fun d ↦ if d ≤ q then 1 else 0), 0)
  | 0, s, hsq => by
    have hs : s = m := by omega
    rw [hs, List.drop_eq_nil_of_le (by simp; omega), modifiedDFS_nil,
      phase3State_full_getD (fun _ _ ↦ rfl)]
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    ext d; dsimp only; split_ifs <;> omega
  | q + 1, s, hsq => by
    have hs : s < m := by omega
    have hadm2 : IsLocalStepAdmissible (expSepBlocks L m) (phase3State m s (fun _ ↦ false))
        (expSepTypeBlockEquiv m (2, ⟨s, hs⟩)) 2 := by
      simpa using isLocalStepAdmissible_of_extends_isCompatibleRepBasis
        (i := expSepTypeBlockEquiv m (2, ⟨s, hs⟩))
        (extendsPartial_phase3State_false m s) (isCompatibleRepBasis_expSepScheduleGood L m)
        (by simp [phase3State_type2])
    have hfeas2 : IsFutureFeasible (expSepBlocks L m)
        (Function.update (phase3State m s (fun _ ↦ false))
          (expSepTypeBlockEquiv m (2, ⟨s, hs⟩)) (some 2)) := by
      rw [phase3State_update hs]
      exact isFutureFeasible_of_extends_isCompatibleRepBasis
        (extendsPartial_phase3State_false m (s + 1)) (isCompatibleRepBasis_expSepScheduleGood L m)
    have hrec := modifiedDFS_phase3 L m (q := q) (s := s + 1) (by omega)
    rw [drop_finRange_phase2 hs,
      modifiedDFS_cons_two_of_admissible_of_feasible_of_isSome
        (candidateBlocks_expSepBlocks L m _) hadm2 hfeas2
        (by rw [phase3State_update hs, hrec]; rfl),
      phase3State_update hs, hrec]
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    ext d; cases d with | zero => simp | succ d' => dsimp only; split_ifs <;> omega

private lemma modifiedDFS_phase2 (L : Type*) [Field L] (m : ℕ) [NeZero m] :
    ∀ {q s : ℕ}, s + q = m →
      modifiedDFS (expSepBlocks L m) ((List.finRange (3 * m)).drop (m + s))
          (phase2State m s (fun _ ↦ false)) =
        (some (expSepScheduleGood m), (fun d ↦ if d ≤ m + q then 1 else 0), q)
  | 0, s, hsq => by
    have hs : s = m := by omega
    have hm2 : m + m = 2 * m + 0 := by omega
    rw [hs, hm2, ← phase3State_zero m (fun _ ↦ false),
      modifiedDFS_phase3 L m (q := m) (s := 0) (by omega)]
    exact Prod.ext rfl (Prod.ext (by ext d; simp) rfl)
  | q + 1, s, hsq => by
    have hs : s < m := by omega
    have hnfeas2 : ¬ IsFutureFeasible (expSepBlocks L m)
        (Function.update (phase2State m s (fun _ ↦ false))
          (expSepTypeBlockEquiv m (1, ⟨s, hs⟩)) (some 2)) := by
      refine not_isFutureFeasible_expSepBlocks_of_type0_two_of_type1_two L (r := ⟨s, hs⟩) ?_
        (Function.update_self _ _ _)
      have hne : expSepTypeBlockEquiv m (0, ⟨s, hs⟩) ≠ expSepTypeBlockEquiv m (1, ⟨s, hs⟩) :=
        fun h ↦ by simpa using (expSepTypeBlockEquiv m).injective h
      rw [Function.update_of_ne hne, phase2State_type0]
    have hupd1 : Function.update (phase2State m s (fun _ ↦ false))
        (expSepTypeBlockEquiv m (1, ⟨s, hs⟩)) (some 1) =
        phase2State m (s + 1) (fun _ ↦ false) := by
      have hf : Function.update (fun _ : ℕ ↦ false) s false = fun _ ↦ false :=
        Function.update_eq_self_iff.mpr rfl
      simpa [phase2ChoiceBlock, hf] using phase2State_update hs (fun _ ↦ false) false
    have hfeas1 : IsFutureFeasible (expSepBlocks L m)
        (Function.update (phase2State m s (fun _ ↦ false))
          (expSepTypeBlockEquiv m (1, ⟨s, hs⟩)) (some 1)) := by
      rw [hupd1]
      exact isFutureFeasible_of_extends_isCompatibleRepBasis
        (extendsPartial_phase2State_false (by omega)) (isCompatibleRepBasis_expSepScheduleGood L m)
    have hrec := modifiedDFS_phase2 L m (q := q) (s := s + 1) (by omega)
    rw [drop_finRange_phase1 hs,
      modifiedDFS_cons_two_of_not_feasible_of_admissible_of_feasible
        (candidateBlocks_expSepBlocks L m _)
        (isLocalStepAdmissible_phase2State L hs (fun _ ↦ false) true) hnfeas2
        (isLocalStepAdmissible_phase2State L hs (fun _ ↦ false) false) hfeas1,
      hupd1, hrec]
    refine Prod.ext rfl (Prod.ext ?_ (by dsimp only; omega))
    ext d; cases d with | zero => simp | succ d' => dsimp only; split_ifs <;> omega

private lemma modifiedDFS_phase1 (L : Type*) [Field L] (m : ℕ) [NeZero m] :
    ∀ {q s : ℕ}, s + q = m →
      modifiedDFS (expSepBlocks L m) ((List.finRange (3 * m)).drop s) (phase1State m s) =
        (some (expSepScheduleGood m), (fun k ↦ if k ≤ 2 * m + q then 1 else 0), m)
  | 0, s, hsq => by
    have hs : s = m := by omega
    rw [hs, ← phase2State_zero m (fun _ ↦ false)]
    have hrec := modifiedDFS_phase2 L m (q := m) (s := 0) (by omega)
    rw [Nat.add_zero] at hrec; rw [hrec]
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    ext k; dsimp only; have h2 : k ≤ m + m ↔ k ≤ 2 * m + 0 := by omega
    simp [h2]
  | q + 1, s, hsq => by
    have hs : s < m := by omega
    have hadm2 : IsLocalStepAdmissible (expSepBlocks L m) (phase1State m s)
        (expSepTypeBlockEquiv m (0, ⟨s, hs⟩)) 2 := by
      simpa using isLocalStepAdmissible_of_extends_isCompatibleRepBasis
        (i := expSepTypeBlockEquiv m (0, ⟨s, hs⟩))
        (extendsPartial_phase1State hs.le) (isCompatibleRepBasis_expSepScheduleGood L m)
        (by simp [phase1State])
    have hfeas2 : IsFutureFeasible (expSepBlocks L m)
        (Function.update (phase1State m s)
          (expSepTypeBlockEquiv m (0, ⟨s, hs⟩)) (some 2)) := by
      rw [phase1State_update hs]
      exact isFutureFeasible_of_extends_isCompatibleRepBasis
        (extendsPartial_phase1State hs) (isCompatibleRepBasis_expSepScheduleGood L m)
    have hrec := modifiedDFS_phase1 L m (q := q) (s := s + 1) (by omega)
    rw [drop_finRange_phase0 hs,
      modifiedDFS_cons_two_of_admissible_of_feasible_of_isSome
        (candidateBlocks_expSepBlocks L m _) hadm2 hfeas2
        (by rw [phase1State_update hs, hrec]; rfl),
      phase1State_update hs, hrec]
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    ext k; cases k with | zero => simp | succ k' => dsimp only; split_ifs <;> omega

private lemma modifiedDFS_root_expSepBlocks (L : Type*) [Field L] (m : ℕ) [NeZero m] :
    modifiedDFS (expSepBlocks L m) (failFirstOrder (expSepBlocks L m)) (fun _ ↦ none) =
      (some (expSepScheduleGood m), (fun k ↦ if k ≤ 3 * m then 1 else 0), m) := by
  have h0 := modifiedDFS_phase1 L m (q := m) (s := 0) (Nat.zero_add m)
  simp only [List.drop_zero, phase1State_zero] at h0
  rw [failFirstOrder_expSepBlocks, h0]
  have h3m : 2 * m + m = 3 * m := by omega
  simp [h3m]

end SearchTreeTrace

/-! ### Exact search outcomes, depth profiles, visited nodes, and pruning counts -/

section ExponentialSeparation

/-- For `m ≠ 0`, `Matrix.baselineSearch` on `Matrix.expSepBlocks L m` finds and returns
`some (Matrix.expSepScheduleGood m)`. -/
theorem baselineSearch_expSepBlocks (L : Type*) [Field L] (m : ℕ) [NeZero m] :
    baselineSearch (expSepBlocks L m) = some (expSepScheduleGood m) := by
  rw [baselineSearch_def, baselineDFS_root_expSepBlocks]
  simp

/-- For `m ≠ 0`, `Matrix.modifiedSearch` with future-rank pruning on `Matrix.expSepBlocks L m`
finds and returns `some (Matrix.expSepScheduleGood m)`. -/
theorem modifiedSearch_expSepBlocks (L : Type*) [Field L] (m : ℕ) [NeZero m] :
    modifiedSearch (expSepBlocks L m) = some (expSepScheduleGood m) := by
  rw [modifiedSearch_eq_baselineSearch, baselineSearch_expSepBlocks]

/-- Complete per-depth visited-node profile of `Matrix.baselineSearch` on
`Matrix.expSepBlocks L m` across all depths `k : ℕ`: `1` for `0 ≤ k ≤ m`, `2 ^ (k - m)` for
`m < k ≤ 2 * m`, `2 ^ (3 * m - k)` for `2 * m < k ≤ 3 * m`, and `0` for `k > 3 * m`. -/
theorem baselineVisitedByDepth_expSepBlocks (L : Type*) [Field L] (m : ℕ) [NeZero m] (k : ℕ) :
    baselineVisitedByDepth (expSepBlocks L m) k =
      if k ≤ m then 1
      else if k ≤ 2 * m then 2 ^ (k - m)
      else if k ≤ 3 * m then 2 ^ (3 * m - k)
      else 0 := by
  rw [baselineVisitedByDepth_def, baselineDFS_root_expSepBlocks]

/-- Unified piecewise formula for `Matrix.baselineVisitedByDepth` on `Matrix.expSepBlocks L m`
across all tree depths `k ≤ 3 * m`. -/
theorem baselineVisitedByDepth_expSepBlocks_eq (L : Type*) [Field L] (m : ℕ) [NeZero m] {k : ℕ}
    (hk : k ≤ 3 * m) :
    baselineVisitedByDepth (expSepBlocks L m) k =
      if k ≤ m then 1 else if k ≤ 2 * m then 2 ^ (k - m) else 2 ^ (3 * m - k) := by
  rw [baselineVisitedByDepth_expSepBlocks]
  simp [hk]

/-- On the first phase `k ≤ m` (type-$1$ actuators), `Matrix.baselineSearch` visits `1` node at
depth `k`. -/
theorem baselineVisitedByDepth_expSepBlocks_of_le (L : Type*) [Field L] (m : ℕ) [NeZero m]
    {k : ℕ} (hk : k ≤ m) :
    baselineVisitedByDepth (expSepBlocks L m) k = 1 := by
  rw [baselineVisitedByDepth_expSepBlocks]
  simp [hk]

/-- On the second phase `m < k ≤ 2 * m` (type-$2$ actuators), `Matrix.baselineSearch` visits
`2 ^ (k - m)` nodes at depth `k`. -/
theorem baselineVisitedByDepth_expSepBlocks_of_gt_of_le (L : Type*) [Field L] (m : ℕ) [NeZero m]
    {k : ℕ} (hk1 : m < k) (hk2 : k ≤ 2 * m) :
    baselineVisitedByDepth (expSepBlocks L m) k = 2 ^ (k - m) := by
  rw [baselineVisitedByDepth_expSepBlocks]
  have hnot1 : ¬ k ≤ m := not_le_of_gt hk1
  simp [hnot1, hk2]

/-- On the third phase `2 * m < k ≤ 3 * m` (type-$3$ actuators), `Matrix.baselineSearch` visits
`2 ^ (3 * m - k)` nodes at depth `k`. -/
theorem baselineVisitedByDepth_expSepBlocks_of_gt_two_mul_of_le (L : Type*) [Field L] (m : ℕ)
    [NeZero m] {k : ℕ} (hk1 : 2 * m < k) (hk2 : k ≤ 3 * m) :
    baselineVisitedByDepth (expSepBlocks L m) k = 2 ^ (3 * m - k) := by
  rw [baselineVisitedByDepth_expSepBlocks]
  have hnot1 : ¬ k ≤ m := by omega
  have hnot2 : ¬ k ≤ 2 * m := not_le_of_gt hk1
  simp [hnot1, hnot2, hk2]

private lemma sum_two_pow_range_add_one (n : ℕ) :
    (∑ j ∈ Finset.range n, 2 ^ j) + 1 = 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

private lemma sum_two_pow_sub_range (n : ℕ) :
    (∑ j ∈ Finset.range n, 2 ^ (n - 1 - j)) = ∑ j ∈ Finset.range n, 2 ^ j := by
  have href := Finset.sum_range_reflect (fun j ↦ 2 ^ j) n
  simpa using href

/-- Total number of recursive nodes visited by `Matrix.baselineSearch` on `Matrix.expSepBlocks L m`
for `m ≠ 0`: $N_{\mathrm{base}}(m) = 3 \cdot 2^m + m - 2$. -/
theorem baselineVisitedNodes_expSepBlocks (L : Type*) [Field L] (m : ℕ) [NeZero m] :
    baselineVisitedNodes (expSepBlocks L m) = 3 * 2 ^ m + m - 2 := by
  rw [baselineVisitedNodes_def]
  have hsplit1 : 3 * m + 1 = (2 * m + 1) + m := by omega
  have hsplit2 : 2 * m + 1 = (m + 1) + m := by omega
  rw [hsplit1, Finset.sum_range_add, hsplit2, Finset.sum_range_add]
  have hs0 : (∑ k ∈ Finset.range (m + 1), baselineVisitedByDepth (expSepBlocks L m) k) =
      m + 1 := by
    have hcongr :
        ∀ k ∈ Finset.range (m + 1), baselineVisitedByDepth (expSepBlocks L m) k = 1 := by
      intro k hk
      exact baselineVisitedByDepth_expSepBlocks_of_le L m (by simp at hk; omega)
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  have hs1 :
      (∑ j ∈ Finset.range m, baselineVisitedByDepth (expSepBlocks L m) (m + 1 + j)) =
        2 * ∑ j ∈ Finset.range m, 2 ^ j := by
    have hcongr :
        ∀ j ∈ Finset.range m,
          baselineVisitedByDepth (expSepBlocks L m) (m + 1 + j) = 2 * 2 ^ j := by
      intro j hj
      simp only [Finset.mem_range] at hj
      rw [baselineVisitedByDepth_expSepBlocks_of_gt_of_le L m (by omega) (by omega)]
      have hexp : m + 1 + j - m = j + 1 := by omega
      rw [hexp, pow_succ']
    rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum]
  have hs2 :
      (∑ j ∈ Finset.range m, baselineVisitedByDepth (expSepBlocks L m) (2 * m + 1 + j)) =
        ∑ j ∈ Finset.range m, 2 ^ j := by
    have hcongr :
        ∀ j ∈ Finset.range m,
          baselineVisitedByDepth (expSepBlocks L m) (2 * m + 1 + j) = 2 ^ (m - 1 - j) := by
      intro j hj
      simp only [Finset.mem_range] at hj
      rw [baselineVisitedByDepth_expSepBlocks_of_gt_two_mul_of_le L m (by omega) (by omega)]
      have hexp : 3 * m - (2 * m + 1 + j) = m - 1 - j := by omega
      rw [hexp]
    rw [Finset.sum_congr rfl hcongr, sum_two_pow_sub_range]
  have hgeom := sum_two_pow_range_add_one m
  rw [← hsplit2, hs0, hs1, hs2]
  omega

/-- Explicit `1 ≤ m` formulation of `Matrix.baselineVisitedNodes_expSepBlocks`:
`baselineVisitedNodes (expSepBlocks L m) = 3 * 2 ^ m + m - 2`. -/
theorem baselineVisitedNodes_expSepBlocks_of_one_le (L : Type*) [Field L] {m : ℕ} (hm : 1 ≤ m) :
    baselineVisitedNodes (expSepBlocks L m) = 3 * 2 ^ m + m - 2 := by
  have : NeZero m := ⟨by omega⟩
  exact baselineVisitedNodes_expSepBlocks L m

/-- Complete per-depth visited-node profile of `Matrix.modifiedSearch` on
`Matrix.expSepBlocks L m` across all depths `k : ℕ`: `1` for `k ≤ 3 * m` and `0` for `k > 3 * m`. -/
theorem modifiedVisitedByDepth_expSepBlocks_eq (L : Type*) [Field L] (m : ℕ) [NeZero m] (k : ℕ) :
    modifiedVisitedByDepth (expSepBlocks L m) k = if k ≤ 3 * m then 1 else 0 := by
  rw [modifiedVisitedByDepth_def, modifiedDFS_root_expSepBlocks]

/-- At every tree depth `k ≤ 3 * m`, `Matrix.modifiedSearch` with future-rank pruning visits
exactly `1` node on `Matrix.expSepBlocks L m`. -/
theorem modifiedVisitedByDepth_expSepBlocks (L : Type*) [Field L] (m : ℕ) [NeZero m] {k : ℕ}
    (hk : k ≤ 3 * m) :
    modifiedVisitedByDepth (expSepBlocks L m) k = 1 := by
  rw [modifiedVisitedByDepth_expSepBlocks_eq]
  simp [hk]

/-- Total number of recursive nodes visited by `Matrix.modifiedSearch` on `Matrix.expSepBlocks L m`
for `m ≠ 0`: $N_{\mathrm{future}}(m) = 3m + 1$. -/
theorem modifiedVisitedNodes_expSepBlocks (L : Type*) [Field L] (m : ℕ) [NeZero m] :
    modifiedVisitedNodes (expSepBlocks L m) = 3 * m + 1 := by
  rw [modifiedVisitedNodes_def]
  have hcongr :
      ∀ k ∈ Finset.range (3 * m + 1), modifiedVisitedByDepth (expSepBlocks L m) k = 1 := by
    intro k hk
    exact modifiedVisitedByDepth_expSepBlocks L m (by simp at hk; omega)
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]

/-- Explicit `1 ≤ m` formulation of `Matrix.modifiedVisitedNodes_expSepBlocks`:
`modifiedVisitedNodes (expSepBlocks L m) = 3 * m + 1`. -/
theorem modifiedVisitedNodes_expSepBlocks_of_one_le (L : Type*) [Field L] {m : ℕ} (hm : 1 ≤ m) :
    modifiedVisitedNodes (expSepBlocks L m) = 3 * m + 1 := by
  have : NeZero m := ⟨by omega⟩
  exact modifiedVisitedNodes_expSepBlocks L m

/-- Total number of future-rank pruning events recorded by `Matrix.modifiedSearch` on
`Matrix.expSepBlocks L m` for `m ≠ 0`: exactly `m` pruning events (one at each type-$2$
actuator). -/
theorem modifiedPruningEvents_expSepBlocks (L : Type*) [Field L] (m : ℕ) [NeZero m] :
    modifiedPruningEvents (expSepBlocks L m) = m := by
  rw [modifiedPruningEvents_def, modifiedDFS_root_expSepBlocks]

/-- Explicit `1 ≤ m` formulation of `Matrix.modifiedPruningEvents_expSepBlocks`:
`modifiedPruningEvents (expSepBlocks L m) = m`. -/
theorem modifiedPruningEvents_expSepBlocks_of_one_le (L : Type*) [Field L] {m : ℕ} (hm : 1 ≤ m) :
    modifiedPruningEvents (expSepBlocks L m) = m := by
  have : NeZero m := ⟨by omega⟩
  exact modifiedPruningEvents_expSepBlocks L m

private lemma two_mul_add_three_lt_three_mul_two_pow :
    ∀ {m : ℕ}, 1 ≤ m → 2 * m + 3 < 3 * 2 ^ m
  | 0, hm => absurd hm (by decide)
  | 1, _ => by decide
  | m + 2, _ => by
    have ih := two_mul_add_three_lt_three_mul_two_pow (m := m + 1) (by omega)
    rw [pow_succ]
    omega

/-- For every `1 ≤ m`, future-rank pruning strictly reduces the total number of visited nodes on
`Matrix.expSepBlocks L m`:
`modifiedVisitedNodes (expSepBlocks L m) < baselineVisitedNodes (expSepBlocks L m)`. -/
theorem modifiedVisitedNodes_lt_baselineVisitedNodes_expSepBlocks (L : Type*) [Field L] {m : ℕ}
    (hm : 1 ≤ m) :
    modifiedVisitedNodes (expSepBlocks L m) < baselineVisitedNodes (expSepBlocks L m) := by
  rw [modifiedVisitedNodes_expSepBlocks_of_one_le L hm,
    baselineVisitedNodes_expSepBlocks_of_one_le L hm]
  have hlt := two_mul_add_three_lt_three_mul_two_pow hm
  omega

end ExponentialSeparation

/-! ### State-dimension scaling formulas and computational benchmark reproductions -/

section DimensionAndBenchmarks

/-- Dimension-$d$ scaling formula ($d = 3m$, $1 \le m$) for the baseline depth-first search on
`Matrix.expSepBlocks L m`:
$N_{\mathrm{base}}(d) = 3 \cdot 2^{d / 3} + d / 3 - 2$. -/
theorem baselineVisitedNodes_expSepBlocks_dim_formula (L : Type*) [Field L] {d m : ℕ}
    (hd : d = 3 * m) (hm : 1 ≤ m) :
    baselineVisitedNodes (expSepBlocks L m) = 3 * 2 ^ (d / 3) + d / 3 - 2 := by
  have hdiv : d / 3 = m := by omega
  rw [hdiv, baselineVisitedNodes_expSepBlocks_of_one_le L hm]

/-- Dimension-$d$ scaling formula ($d = 3m$, $1 \le m$) for the reachability-aware depth-first
search on `Matrix.expSepBlocks L m`: $N_{\mathrm{future}}(d) = d + 1$. -/
theorem modifiedVisitedNodes_expSepBlocks_dim_formula (L : Type*) [Field L] {d m : ℕ}
    (hd : d = 3 * m) (hm : 1 ≤ m) :
    modifiedVisitedNodes (expSepBlocks L m) = d + 1 := by
  rw [hd, modifiedVisitedNodes_expSepBlocks_of_one_le L hm]

/-- Exact reproduction over any field `L` of the benchmark visited-node and future-rank
pruning-event counts `(m, baselineVisitedNodes, modifiedVisitedNodes, modifiedPruningEvents)` on
`Matrix.expSepBlocks L m` across `m = 1, …, 8` ($d = 3, 6, \ldots, 24$). -/
theorem expSepBlocks_table1_counts (L : Type*) [Field L] :
    ([1, 2, 3, 4, 5, 6, 7, 8].map fun m ↦
      (m, baselineVisitedNodes (expSepBlocks L m),
        modifiedVisitedNodes (expSepBlocks L m),
        modifiedPruningEvents (expSepBlocks L m))) =
      [(1, 5, 4, 1),
       (2, 12, 7, 2),
       (3, 25, 10, 3),
       (4, 50, 13, 4),
       (5, 99, 16, 5),
       (6, 196, 19, 6),
       (7, 389, 22, 7),
       (8, 774, 25, 8)] := by
  simp only [List.map, baselineVisitedNodes_expSepBlocks, modifiedVisitedNodes_expSepBlocks,
    modifiedPruningEvents_expSepBlocks]
  decide

/-- Exact reproduction over any field `L` of the $13$-depth baseline visited-node profile at
`m = 4` ($d = 12$): `[1, 1, 1, 1, 1, 2, 4, 8, 16, 8, 4, 2, 1]`. -/
theorem baselineVisitedByDepth_expSepBlocks_four (L : Type*) [Field L] :
    (List.range 13).map (baselineVisitedByDepth (expSepBlocks L 4)) =
      [1, 1, 1, 1, 1, 2, 4, 8, 16, 8, 4, 2, 1] := by
  have hr : List.range 13 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] := by decide
  rw [hr]
  simp only [List.map, baselineVisitedByDepth_expSepBlocks]
  decide

/-- Exact reproduction over any field `L` of the $13$-depth reachability-aware visited-node profile
at `m = 4` ($d = 12$): one visited node at every depth `0, …, 12`. -/
theorem modifiedVisitedByDepth_expSepBlocks_four (L : Type*) [Field L] :
    (List.range 13).map (modifiedVisitedByDepth (expSepBlocks L 4)) = List.replicate 13 1 := by
  have hr : List.range 13 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] := by decide
  rw [hr]
  simp only [List.map, modifiedVisitedByDepth_expSepBlocks_eq]
  decide

end DimensionAndBenchmarks

end Papers.arxiv_2610_03353
