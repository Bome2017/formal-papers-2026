module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Humeyra Bodur, Frederik Walter, and Antonia Wachter-Zeh, "Probabilistic GC-Constraints for
Composite DNA", arXiv:2610.09998 (v1), https://arxiv.org/abs/2610.09998. Original paper copyright
(c) 2026 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2610_09998.PrefixCounting

/-!
# Multi-Type Arithmetic Indexing for the Probabilistic GC-Constraint

This module formalizes the recursive arithmetic interval partitioning, Algorithm A encoder/decoder
with constructive ceiling-inversion recovery, Equation (13) coding efficiency, and the complete
multi-type encoding trace of Example 21 in Section IV and Appendix C of H. Bodur, F. Walter, and
A. Wachter-Zeh, *"Probabilistic GC-Constraints for Composite DNA"* (`arXiv:2610.09998v1`):

1. **Recursive arithmetic interval partitioning**: `cumBranchCount`, `prefixLexOffset`,
   `prefixIntervalLower`, `prefixIntervalUpper`, `prefixInterval`, `codewordInterval`, interval
   partitioning (`prefixInterval_nil`, `prefixInterval_width_append_singleton`,
   `disjoint_prefixInterval_append_singleton`, `iUnion_prefixInterval_append_singleton`), and
   equal-length disjoint codeword intervals (`codewordInterval_width`, `disjoint_codewordInterval`).
2. **Natural binary code, Algorithm A encoder/decoder, and Equation (13) rate efficiency**:
   `nbcValue`, `nbcDecode`, `nbcEquiv`, `nbcTargetFraction`, `mtaiMessageLength`,
   `mtaiSelectSymbol`, `mtaiEncodePrefix`, `mtaiEncode`, `mtaiDecode`, soundness and round-trip
   recovery (`mtaiEncode_mem_validGlobalGCSeqs`, `mtaiDecode_mtaiEncode`, `mtaiEncode_injective`),
   constructive ceiling inversion (`ceil_prefixIntervalLower_mul_two_pow_eq_nbcValue`,
   `nbcDecode_ceil_prefixIntervalLower_mul_two_pow`), and rate efficiency (`mtaiEncoderRate`,
   `tendsto_mtaiEncoderRate_of_hasConstrainedCapacity`, `mtaiCodingEfficiency`).
3. **Worked numerical benchmark (Example 21, Appendix C & Figure 6)**: full
   three-step trace ($72 + 24 = 96$, $m = 6$, $\mathbf{b} = 001100$, $d = 12/64 = 18/96 = 0.1875$,
   Step 1 selecting $a_1 \in [0, 20/96)$, Step 2 pruning $\mathbf{t}_2$ and selecting
   $c_3 \in [18/96, 20/96)$, Step 3 isolating $a_1 c_3 b_1$ via $[18/96, 19/96)$).

## Source correspondence

* Section IV: Algorithm A (Multi-Type Arithmetic-Indexing Encoder), decoder
  inversion via $\mathrm{NBC}^{-1}$, and Equation (13) ($\eta_{\mathrm{enc}}$).
* Appendix C: Example 21 (Multi-Type Encoding Trace) and Figure 6.
-/

public section

namespace Papers.arxiv_2610_09998

open Filter

/-! ### 1. Recursive Arithmetic Interval Partitioning and Equal-Length Codeword Intervals -/

/-- The cumulative count of valid codewords extending $p ++ [b]$ over all composite symbols
$b \in \mathcal{A}_k$ strictly preceding $a$ in lexicographic order. -/
noncomputable def cumBranchCount (k n : ℕ) (α β ε : ℝ)
    (p : List (CompositeSymbol k)) (a : CompositeSymbol k) : ℕ :=
  ∑ b ∈ (compositeAlphabet k).filter (· < a), unifiedPrefixCount k n α β ε (p ++ [b])

/-- Definitional formula for `cumBranchCount`. -/
theorem cumBranchCount_def (k n : ℕ) (α β ε : ℝ)
    (p : List (CompositeSymbol k)) (a : CompositeSymbol k) :
    cumBranchCount k n α β ε p a =
      ∑ b ∈ (compositeAlphabet k).filter (· < a), unifiedPrefixCount k n α β ε (p ++ [b]) := by rfl

/-- For $a_1 < a_2$, the cumulative branch count at $a_1$ plus $N(p a_1)$ is at most the cumulative
branch count at $a_2$. -/
theorem cumBranchCount_add_le_of_lt (k n : ℕ) (α β ε : ℝ)
    (p : List (CompositeSymbol k)) {a₁ a₂ : CompositeSymbol k} (h : a₁ < a₂) :
    cumBranchCount k n α β ε p a₁ + unifiedPrefixCount k n α β ε (p ++ [a₁]) ≤
      cumBranchCount k n α β ε p a₂ := by
  rw [cumBranchCount_def, cumBranchCount_def, add_comm]
  rw [← Finset.sum_insert (f := fun b ↦ unifiedPrefixCount k n α β ε (p ++ [b]))
    (by simp : a₁ ∉ (compositeAlphabet k).filter (· < a₁))]
  refine Finset.sum_le_sum_of_subset fun b hb ↦ ?_
  simp only [Finset.mem_insert, Finset.mem_filter, mem_compositeAlphabet, true_and] at hb ⊢
  rcases hb with rfl | hba₁
  · exact h
  · exact hba₁.trans h

/-- For any prefix $p$ of length $|p| < n$ and any symbol $a \in \mathcal{A}_k$, the cumulative
branch count at $a$ plus $N(p a)$ is at most $N(p)$. -/
theorem cumBranchCount_add_le_unifiedPrefixCount (k n : ℕ) (α β ε : ℝ)
    {p : List (CompositeSymbol k)} (hℓ : p.length < n) (a : CompositeSymbol k) :
    cumBranchCount k n α β ε p a + unifiedPrefixCount k n α β ε (p ++ [a]) ≤
      unifiedPrefixCount k n α β ε p := by
  rw [cumBranchCount_def, unifiedPrefixCount_eq_sum_snoc k n α β ε hℓ, add_comm]
  rw [← Finset.sum_insert (f := fun b ↦ unifiedPrefixCount k n α β ε (p ++ [b]))
    (by simp : a ∉ (compositeAlphabet k).filter (· < a))]
  exact Finset.sum_le_sum_of_subset fun b _ ↦ mem_compositeAlphabet b

/-- The global lexicographic offset of a prefix $p \in \mathcal{A}_k^\ell$, accumulating the valid
codeword counts of all lexicographically earlier branches along $p$. -/
noncomputable def prefixLexOffset (k n : ℕ) (α β ε : ℝ) (p : List (CompositeSymbol k)) : ℕ :=
  ∑ j : Fin p.length, cumBranchCount k n α β ε (p.take j.1) (p[j.1])

/-- Definitional formula for `prefixLexOffset`. -/
theorem prefixLexOffset_def (k n : ℕ) (α β ε : ℝ) (p : List (CompositeSymbol k)) :
    prefixLexOffset k n α β ε p =
      ∑ j : Fin p.length, cumBranchCount k n α β ε (p.take j.1) (p[j.1]) := by rfl

/-- The empty prefix `[]` has lexicographic offset $0$. -/
@[simp]
theorem prefixLexOffset_nil (k n : ℕ) (α β ε : ℝ) : prefixLexOffset k n α β ε [] = 0 := by
  simp [prefixLexOffset_def]

/-- Appending a symbol $a$ increases the prefix lexicographic offset by
`cumBranchCount k n α β ε p a`. -/
@[simp]
theorem prefixLexOffset_append_singleton (k n : ℕ) (α β ε : ℝ)
    (p : List (CompositeSymbol k)) (a : CompositeSymbol k) :
    prefixLexOffset k n α β ε (p ++ [a]) =
      prefixLexOffset k n α β ε p + cumBranchCount k n α β ε p a := by
  rw [prefixLexOffset_def, prefixLexOffset_def]
  have hlen : (p ++ [a]).length = p.length + 1 := by simp
  rw [← Equiv.sum_comp (finCongr hlen.symm), Fin.sum_univ_castSucc]; congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    change cumBranchCount k n α β ε ((p ++ [a]).take j.1) ((p ++ [a])[j.1]'(by simp)) =
      cumBranchCount k n α β ε (p.take j.1) (p[j.1])
    rw [List.take_append_of_le_length (Nat.le_of_lt j.2), List.getElem_append_left j.2]
  · change cumBranchCount k n α β ε ((p ++ [a]).take p.length)
      ((p ++ [a])[p.length]'(by simp)) = cumBranchCount k n α β ε p a
    simp

/-- The lower count `prefixLexOffset p` increases monotonically as $p$ is extended. -/
theorem prefixLexOffset_le_append_singleton (k n : ℕ) (α β ε : ℝ)
    (p : List (CompositeSymbol k)) (a : CompositeSymbol k) :
    prefixLexOffset k n α β ε p ≤ prefixLexOffset k n α β ε (p ++ [a]) := by
  rw [prefixLexOffset_append_singleton]; exact Nat.le_add_right _ _

/-- For any prefix $p$ with $|p| < n$ and any symbol $a$, the upper count
`prefixLexOffset (p ++ [a]) + unifiedPrefixCount (p ++ [a])` is at most
`prefixLexOffset p + unifiedPrefixCount p`. -/
theorem prefixLexOffset_add_unifiedPrefixCount_append_singleton_le (k n : ℕ) (α β ε : ℝ)
    {p : List (CompositeSymbol k)} (hℓ : p.length < n) (a : CompositeSymbol k) :
    prefixLexOffset k n α β ε (p ++ [a]) + unifiedPrefixCount k n α β ε (p ++ [a]) ≤
      prefixLexOffset k n α β ε p + unifiedPrefixCount k n α β ε p := by
  rw [prefixLexOffset_append_singleton, add_assoc]
  exact Nat.add_le_add_left (cumBranchCount_add_le_unifiedPrefixCount k n α β ε hℓ a) _

/-- If $p_1$ is a prefix of $p_2$ and $|p_2| \le n$, then the integer interval
`[prefixLexOffset p₂, prefixLexOffset p₂ + unifiedPrefixCount p₂)` is contained in
`[prefixLexOffset p₁, prefixLexOffset p₁ + unifiedPrefixCount p₁)`. -/
theorem prefixLexOffset_bounds_of_isPrefix (k n : ℕ) (α β ε : ℝ)
    {p₁ p₂ : List (CompositeSymbol k)} (hp : p₁ <+: p₂) (hℓ : p₂.length ≤ n) :
    prefixLexOffset k n α β ε p₁ ≤ prefixLexOffset k n α β ε p₂ ∧
      prefixLexOffset k n α β ε p₂ + unifiedPrefixCount k n α β ε p₂ ≤
        prefixLexOffset k n α β ε p₁ + unifiedPrefixCount k n α β ε p₁ := by
  rcases hp with ⟨q, rfl⟩
  induction q using List.reverseRecOn with
  | nil => simp
  | append_singleton q a ih =>
    rw [← List.append_assoc] at hℓ ⊢
    have hℓ' : (p₁ ++ q).length < n := by
      simp only [List.length_append, List.length_singleton] at hℓ ⊢; omega
    obtain ⟨h₁, h₂⟩ := ih (Nat.le_of_lt hℓ')
    exact ⟨h₁.trans (prefixLexOffset_le_append_singleton k n α β ε (p₁ ++ q) a),
      (prefixLexOffset_add_unifiedPrefixCount_append_singleton_le k n α β ε hℓ' a).trans h₂⟩

/-- The lower endpoint $L(\tilde{\mathbf{S}}) \in [0, 1]$ of the interval $I(\tilde{\mathbf{S}})$
assigned to prefix $p$ by the multi-type arithmetic encoder. -/
noncomputable def prefixIntervalLower (k n : ℕ) (α β ε : ℝ) (p : List (CompositeSymbol k)) : ℝ :=
  (prefixLexOffset k n α β ε p : ℝ) / ((validGlobalGCSeqs k n α β ε).card : ℝ)

/-- Definitional formula for `prefixIntervalLower`. -/
theorem prefixIntervalLower_def (k n : ℕ) (α β ε : ℝ) (p : List (CompositeSymbol k)) :
    prefixIntervalLower k n α β ε p =
      (prefixLexOffset k n α β ε p : ℝ) / ((validGlobalGCSeqs k n α β ε).card : ℝ) := by rfl

/-- The upper endpoint $R(\tilde{\mathbf{S}}) \in [0, 1]$ of the interval $I(\tilde{\mathbf{S}})$
assigned to prefix $p$ by the multi-type arithmetic encoder. -/
noncomputable def prefixIntervalUpper (k n : ℕ) (α β ε : ℝ) (p : List (CompositeSymbol k)) : ℝ :=
  ((prefixLexOffset k n α β ε p + unifiedPrefixCount k n α β ε p : ℕ) : ℝ) /
    ((validGlobalGCSeqs k n α β ε).card : ℝ)

/-- Definitional formula for `prefixIntervalUpper`. -/
theorem prefixIntervalUpper_def (k n : ℕ) (α β ε : ℝ) (p : List (CompositeSymbol k)) :
    prefixIntervalUpper k n α β ε p =
      ((prefixLexOffset k n α β ε p + unifiedPrefixCount k n α β ε p : ℕ) : ℝ) /
        ((validGlobalGCSeqs k n α β ε).card : ℝ) := by rfl

/-- The half-open arithmetic sub-interval $I(\tilde{\mathbf{S}}) =
[L(\tilde{\mathbf{S}}), R(\tilde{\mathbf{S}})) \subseteq [0, 1)$ assigned to prefix $p$. -/
noncomputable def prefixInterval (k n : ℕ) (α β ε : ℝ) (p : List (CompositeSymbol k)) : Set ℝ :=
  Set.Ico (prefixIntervalLower k n α β ε p) (prefixIntervalUpper k n α β ε p)

/-- Definitional formula for `prefixInterval`. -/
theorem prefixInterval_def (k n : ℕ) (α β ε : ℝ) (p : List (CompositeSymbol k)) :
    prefixInterval k n α β ε p =
      Set.Ico (prefixIntervalLower k n α β ε p) (prefixIntervalUpper k n α β ε p) := by rfl

/-- The interval width $R(\tilde{\mathbf{S}}) - L(\tilde{\mathbf{S}})$ equals
$N(\tilde{\mathbf{S}}) / |\mathcal{V}_{\text{global-GC}}|$. -/
theorem prefixInterval_width (k n : ℕ) (α β ε : ℝ) (p : List (CompositeSymbol k)) :
    prefixIntervalUpper k n α β ε p - prefixIntervalLower k n α β ε p =
      (unifiedPrefixCount k n α β ε p : ℝ) / ((validGlobalGCSeqs k n α β ε).card : ℝ) := by
  rw [prefixIntervalUpper_def, prefixIntervalLower_def, Nat.cast_add, add_div, add_sub_cancel_left]

/-- Appending symbol $a$ scales the prefix interval width by the conditional branching probability
$P(a \mid p) = N(p a) / N(p)$. -/
theorem prefixInterval_width_append_singleton (k n : ℕ) (α β ε : ℝ)
    (p : List (CompositeSymbol k)) (a : CompositeSymbol k)
    (hpos : 0 < unifiedPrefixCount k n α β ε p) :
    prefixIntervalUpper k n α β ε (p ++ [a]) - prefixIntervalLower k n α β ε (p ++ [a]) =
      (prefixIntervalUpper k n α β ε p - prefixIntervalLower k n α β ε p) *
        branchingProb k n α β ε p a := by
  rw [prefixInterval_width, prefixInterval_width, branchingProb_def, mul_comm,
    div_mul_div_cancel₀ (Nat.cast_ne_zero.mpr hpos.ne')]

/-- At the root prefix `[]`, when $\mathcal{V}_{\text{global-GC}}$ is nonempty, the initial
interval is $[0, 1)$. -/
@[simp]
theorem prefixInterval_nil (k n : ℕ) (α β ε : ℝ)
    (hne : (validGlobalGCSeqs k n α β ε).Nonempty) :
    prefixInterval k n α β ε [] = Set.Ico 0 1 := by
  have hcard : ((validGlobalGCSeqs k n α β ε).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hne)
  rw [prefixInterval_def, prefixIntervalLower_def, prefixIntervalUpper_def,
    prefixLexOffset_nil, unifiedPrefixCount_nil, zero_add, Nat.cast_zero, zero_div, div_self hcard]

/-- If $p_1$ is a prefix of $p_2$ and $|p_2| \le n$, then $I(p_2) \subseteq I(p_1)$. -/
theorem prefixInterval_subset_of_isPrefix (k n : ℕ) (α β ε : ℝ)
    {p₁ p₂ : List (CompositeSymbol k)} (hp : p₁ <+: p₂) (hℓ : p₂.length ≤ n) :
    prefixInterval k n α β ε p₂ ⊆ prefixInterval k n α β ε p₁ := by
  obtain ⟨h₁, h₂⟩ := prefixLexOffset_bounds_of_isPrefix k n α β ε hp hℓ
  rw [prefixInterval_def, prefixInterval_def]
  exact Set.Ico_subset_Ico
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr h₁) (Nat.cast_nonneg _))
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr h₂) (Nat.cast_nonneg _))

/-- Every prefix $p$ of length $|p| \le n$ has interval $I(p) \subseteq [0, 1)$ when
$\mathcal{V}_{\text{global-GC}}$ is nonempty. -/
theorem prefixInterval_subset_Ico_zero_one (k n : ℕ) (α β ε : ℝ)
    (hne : (validGlobalGCSeqs k n α β ε).Nonempty)
    {p : List (CompositeSymbol k)} (hℓ : p.length ≤ n) :
    prefixInterval k n α β ε p ⊆ Set.Ico 0 1 := by
  rw [← prefixInterval_nil k n α β ε hne]
  exact prefixInterval_subset_of_isPrefix k n α β ε List.nil_prefix hℓ

/-- For distinct candidate symbols $a_1 \ne a_2$, the sub-intervals $I(p ++ [a_1])$ and
$I(p ++ [a_2])$ are disjoint. -/
theorem disjoint_prefixInterval_append_singleton (k n : ℕ) (α β ε : ℝ)
    (p : List (CompositeSymbol k)) {a₁ a₂ : CompositeSymbol k} (hne : a₁ ≠ a₂) :
    Disjoint (prefixInterval k n α β ε (p ++ [a₁]))
      (prefixInterval k n α β ε (p ++ [a₂])) := by
  have hle : ∀ {b₁ b₂ : CompositeSymbol k}, b₁ < b₂ →
      Disjoint (prefixInterval k n α β ε (p ++ [b₁]))
        (prefixInterval k n α β ε (p ++ [b₂])) := by
    intro b₁ b₂ hlt
    rw [prefixInterval_def, prefixInterval_def, Set.Ico_disjoint_Ico]
    have hUL : prefixIntervalUpper k n α β ε (p ++ [b₁]) ≤
        prefixIntervalLower k n α β ε (p ++ [b₂]) := by
      rw [prefixIntervalUpper_def, prefixIntervalLower_def, prefixLexOffset_append_singleton,
        prefixLexOffset_append_singleton, add_assoc]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr
        (Nat.add_le_add_left (cumBranchCount_add_le_of_lt k n α β ε p hlt) _)) (Nat.cast_nonneg _)
    exact (min_le_left _ _).trans (hUL.trans (le_max_right _ _))
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hle hlt
  · exact (hle hgt).symm

/-- For any real number $d \in I(p)$ with $|p| < n$, there exists a candidate symbol
$a \in \mathcal{A}_k$ such that $d \in I(p ++ [a])$. -/
theorem exists_mem_prefixInterval_append_singleton (k n : ℕ) (α β ε : ℝ)
    {p : List (CompositeSymbol k)} (hℓ : p.length < n) {d : ℝ}
    (hd : d ∈ prefixInterval k n α β ε p) :
    ∃ a ∈ compositeAlphabet k, d ∈ prefixInterval k n α β ε (p ++ [a]) := by
  rw [prefixInterval_def, Set.mem_Ico, prefixIntervalLower_def, prefixIntervalUpper_def] at hd
  have hNpos : 0 < ((validGlobalGCSeqs k n α β ε).card : ℝ) := by
    by_contra hle
    have h0 : ((validGlobalGCSeqs k n α β ε).card : ℝ) = 0 :=
      le_antisymm (not_lt.mp hle) (Nat.cast_nonneg _)
    rw [h0, div_zero, div_zero] at hd; exact lt_irrefl 0 (hd.1.trans_lt hd.2)
  rw [div_le_iff₀ hNpos, lt_div_iff₀ hNpos, Nat.cast_add] at hd
  let s := (compositeAlphabet k).filter fun a ↦
    d * ((validGlobalGCSeqs k n α β ε).card : ℝ) <
      ((prefixLexOffset k n α β ε (p ++ [a]) + unifiedPrefixCount k n α β ε (p ++ [a]) : ℕ) : ℝ)
  have hs : s.Nonempty := by
    let amax := (compositeAlphabet k).max' ⟨default, mem_compositeAlphabet default⟩
    refine ⟨amax, Finset.mem_filter.mpr ⟨mem_compositeAlphabet amax, ?_⟩⟩
    have hsum : cumBranchCount k n α β ε p amax + unifiedPrefixCount k n α β ε (p ++ [amax]) =
        unifiedPrefixCount k n α β ε p := by
      rw [cumBranchCount_def, unifiedPrefixCount_eq_sum_snoc k n α β ε hℓ, add_comm,
        ← Finset.sum_insert (f := fun b ↦ unifiedPrefixCount k n α β ε (p ++ [b])) (by simp)]
      congr 1; ext b
      simp only [Finset.mem_insert, Finset.mem_filter, mem_compositeAlphabet, true_and, iff_true]
      exact eq_or_lt_of_le ((compositeAlphabet k).le_max' b (mem_compositeAlphabet b))
    rw [prefixLexOffset_append_singleton, add_assoc, hsum, Nat.cast_add]; exact hd.2
  let astar := s.min' hs
  have hastar_mem := Finset.mem_filter.mp (s.min'_mem hs)
  refine ⟨astar, hastar_mem.1, ?_⟩
  rw [prefixInterval_def, Set.mem_Ico, prefixIntervalLower_def, prefixIntervalUpper_def,
    div_le_iff₀ hNpos, lt_div_iff₀ hNpos]
  refine ⟨?_, hastar_mem.2⟩
  let t := (compositeAlphabet k).filter (· < astar)
  by_cases ht : t.Nonempty
  · let aprev := t.max' ht
    have haprev_lt : aprev < astar := (Finset.mem_filter.mp (t.max'_mem ht)).2
    have haprev_not_s : aprev ∉ s := fun hmem ↦ not_le_of_gt haprev_lt (s.min'_le aprev hmem)
    simp only [s, Finset.mem_filter, mem_compositeAlphabet, true_and, not_lt] at haprev_not_s
    have hfilter_eq : (compositeAlphabet k).filter (· < astar) =
        insert aprev ((compositeAlphabet k).filter (· < aprev)) := by
      ext b; simp only [Finset.mem_filter, mem_compositeAlphabet, true_and, Finset.mem_insert]
      exact ⟨fun hb ↦ eq_or_lt_of_le (t.le_max' b (Finset.mem_filter.mpr
        ⟨mem_compositeAlphabet b, hb⟩)), fun h ↦ h.elim (· ▸ haprev_lt) (·.trans haprev_lt)⟩
    have hcum : cumBranchCount k n α β ε p astar =
        cumBranchCount k n α β ε p aprev + unifiedPrefixCount k n α β ε (p ++ [aprev]) := by
      rw [cumBranchCount_def, hfilter_eq, Finset.sum_insert (by simp), add_comm, cumBranchCount_def]
    rw [prefixLexOffset_append_singleton, hcum, ← add_assoc, ← prefixLexOffset_append_singleton]
    exact haprev_not_s
  · have hcum : cumBranchCount k n α β ε p astar = 0 := by
      rw [cumBranchCount_def]
      change ∑ b ∈ t, unifiedPrefixCount k n α β ε (p ++ [b]) = 0
      rw [Finset.not_nonempty_iff_eq_empty.mp ht, Finset.sum_empty]
    rw [prefixLexOffset_append_singleton, hcum, add_zero]; exact hd.1

/-- For any prefix $p$ with $|p| < n$, the union of the sub-intervals $I(p ++ [a])$ over
$a \in \mathcal{A}_k$ equals $I(p)$. -/
theorem iUnion_prefixInterval_append_singleton (k n : ℕ) (α β ε : ℝ)
    {p : List (CompositeSymbol k)} (hℓ : p.length < n) :
    (⋃ a ∈ compositeAlphabet k, prefixInterval k n α β ε (p ++ [a])) =
      prefixInterval k n α β ε p := by
  ext d; simp only [Set.mem_iUnion, mem_compositeAlphabet, exists_const]
  refine ⟨fun ⟨a, hd⟩ ↦ prefixInterval_subset_of_isPrefix k n α β ε (List.prefix_append p [a])
    (by simp; omega) hd, fun hd ↦ ?_⟩
  obtain ⟨a, _, ha⟩ := exists_mem_prefixInterval_append_singleton k n α β ε hℓ hd
  exact ⟨a, ha⟩

/-- The arithmetic sub-interval $I(\mathbf{S}) = I(\mathrm{List.ofFn}\,\mathbf{S})$ assigned to a
complete length-$n$ sequence $\mathbf{S} \in \mathcal{A}_k^n$. -/
noncomputable def codewordInterval (k n : ℕ) (α β ε : ℝ)
    (S : Fin n → CompositeSymbol k) : Set ℝ :=
  prefixInterval k n α β ε (List.ofFn S)

/-- Definitional formula for `codewordInterval`. -/
theorem codewordInterval_def (k n : ℕ) (α β ε : ℝ) (S : Fin n → CompositeSymbol k) :
    codewordInterval k n α β ε S = prefixInterval k n α β ε (List.ofFn S) := by rfl

/-- **Equal-Length Codeword Intervals**: Every valid codeword
$\mathbf{S} \in \mathcal{V}_{\text{global-GC}}$ is assigned a half-open interval $I(\mathbf{S})$ of
strictly equal width $1 / |\mathcal{V}_{\text{global-GC}}|$. -/
theorem codewordInterval_width {k n : ℕ} {α β ε : ℝ}
    {S : Fin n → CompositeSymbol k} (hS : S ∈ validGlobalGCSeqs k n α β ε) :
    prefixIntervalUpper k n α β ε (List.ofFn S) - prefixIntervalLower k n α β ε (List.ofFn S) =
      1 / ((validGlobalGCSeqs k n α β ε).card : ℝ) := by
  rw [prefixInterval_width, unifiedPrefixCount_ofFn_of_mem hS, Nat.cast_one]

/-- Every valid codeword $\mathbf{S} \in \mathcal{V}_{\text{global-GC}}$ has a nonempty interval
$I(\mathbf{S}) \subseteq [0, 1)$. -/
theorem codewordInterval_nonempty {k n : ℕ} {α β ε : ℝ}
    {S : Fin n → CompositeSymbol k} (hS : S ∈ validGlobalGCSeqs k n α β ε) :
    (codewordInterval k n α β ε S).Nonempty := by
  rw [codewordInterval_def, prefixInterval_def, Set.nonempty_Ico, ← sub_pos,
    codewordInterval_width hS]
  have hpos : 0 < (validGlobalGCSeqs k n α β ε).card := Finset.card_pos.mpr ⟨S, hS⟩
  positivity

/-- **Pairwise Disjointness of Codeword Intervals**: Distinct length-$n$ sequences
$\mathbf{S}_1 \ne \mathbf{S}_2$ are assigned disjoint sub-intervals $I(\mathbf{S}_1)$ and
$I(\mathbf{S}_2)$. -/
theorem disjoint_codewordInterval (k n : ℕ) (α β ε : ℝ)
    {S₁ S₂ : Fin n → CompositeSymbol k} (hne : S₁ ≠ S₂) :
    Disjoint (codewordInterval k n α β ε S₁) (codewordInterval k n α β ε S₂) := by
  have hex : ∃ j : Fin n, S₁ j ≠ S₂ j := by by_contra h; push Not at h; exact hne (funext h)
  let s := Finset.univ.filter fun j : Fin n ↦ S₁ j ≠ S₂ j
  have hs : s.Nonempty := let ⟨j, hj⟩ := hex; ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  let j₀ := s.min' hs
  have hj₀ : S₁ j₀ ≠ S₂ j₀ := (Finset.mem_filter.mp (s.min'_mem hs)).2
  have hprev : ∀ j : Fin n, j < j₀ → S₁ j = S₂ j := fun j hj ↦ by
    by_contra hne_j
    exact not_le_of_gt hj (s.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne_j⟩))
  let p := (List.ofFn S₁).take j₀.1
  have hp_len : p.length = j₀.1 := by simp [p, Nat.le_of_lt j₀.2]
  have hp_eq : (List.ofFn S₂).take j₀.1 = p := by
    refine List.ext_getElem (by simp [hp_len, Nat.le_of_lt j₀.2]) fun i _ hi₂ ↦ ?_
    have hi_lt : i < j₀.1 := by simpa [hp_len] using hi₂
    simp [p, (hprev ⟨i, hi_lt.trans j₀.2⟩ hi_lt).symm]
  have hp₁ : p ++ [S₁ j₀] <+: List.ofFn S₁ := by
    rw [isPrefix_append_singleton_ofFn_iff (by rw [hp_len]; exact j₀.2)]
    exact ⟨List.take_prefix j₀.1 (List.ofFn S₁), by congr 1; ext; exact hp_len⟩
  have hp₂ : p ++ [S₂ j₀] <+: List.ofFn S₂ := by
    rw [isPrefix_append_singleton_ofFn_iff (by rw [hp_len]; exact j₀.2)]
    exact ⟨hp_eq ▸ List.take_prefix j₀.1 (List.ofFn S₂), by congr 1; ext; exact hp_len⟩
  exact Disjoint.mono (prefixInterval_subset_of_isPrefix k n α β ε hp₁ (by simp))
    (prefixInterval_subset_of_isPrefix k n α β ε hp₂ (by simp))
    (disjoint_prefixInterval_append_singleton k n α β ε p hj₀)

/-! ### 2. Natural Binary Code ($\mathrm{NBC}$), Algorithm A Encoder/Decoder, and Rate Efficiency -/

/-- The natural binary code integer value
$\mathrm{NBC}(\mathbf{b}) = \sum_{j=0}^{m-1} b_j 2^{m - 1 - j}$ of an $m$-bit binary message
$\mathbf{b} : \mathrm{Fin}\,m \to \mathrm{Fin}\,2$. -/
@[expose] def nbcValue {m : ℕ} (b : Fin m → Fin 2) : ℕ :=
  ∑ j : Fin m, (b j).1 * 2 ^ (m - 1 - j.1)

/-- Definitional formula for `nbcValue`. -/
theorem nbcValue_def {m : ℕ} (b : Fin m → Fin 2) :
    nbcValue b = ∑ j : Fin m, (b j).1 * 2 ^ (m - 1 - j.1) := by rfl

/-- The empty $0$-bit message has natural binary code value $0$. -/
@[simp]
theorem nbcValue_zero (b : Fin 0 → Fin 2) : nbcValue b = 0 := by simp [nbcValue_def]

/-- Recurrence for `nbcValue` on an $(m+1)$-bit binary message. -/
theorem nbcValue_succ {m : ℕ} (b : Fin (m + 1) → Fin 2) :
    nbcValue b = 2 * nbcValue (b ∘ Fin.castSucc) + (b (Fin.last m)).1 := by
  rw [nbcValue_def, Fin.sum_univ_castSucc, nbcValue_def, Finset.mul_sum]; congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : j.1 < m := j.2
    have hexp : m + 1 - 1 - j.1 = (m - 1 - j.1) + 1 := by omega
    rw [Function.comp_apply, Fin.val_castSucc, hexp, pow_succ']; ring
  · simp

/-- The natural binary code value $\mathrm{NBC}(\mathbf{b})$ of any $m$-bit message is strictly
less than $2^m$. -/
theorem nbcValue_lt_two_pow {m : ℕ} (b : Fin m → Fin 2) : nbcValue b < 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [nbcValue_succ, pow_succ']
    have h1 := ih (b ∘ Fin.castSucc); have h2 := (b (Fin.last m)).2; omega

/-- The natural binary code map `nbcValue` is injective on $m$-bit messages. -/
theorem nbcValue_injective (m : ℕ) : Function.Injective (nbcValue (m := m)) := by
  induction m with
  | zero => intro b₁ b₂ _; funext j; exact Fin.elim0 j
  | succ m ih =>
    intro b₁ b₂ h; rw [nbcValue_succ, nbcValue_succ] at h
    have hlast₁ := (b₁ (Fin.last m)).2; have hlast₂ := (b₂ (Fin.last m)).2
    have hinit_eq := ih (by omega : nbcValue (b₁ ∘ Fin.castSucc) = nbcValue (b₂ ∘ Fin.castSucc))
    funext j; exact Fin.lastCases (by ext; omega) (fun i ↦ congrFun hinit_eq i) j

/-- Inverse natural binary code $\mathrm{NBC}^{-1}$, mapping $v \in \{0, \dots, 2^m - 1\}$ to its
$m$-bit binary representation `Fin m → Fin 2`. -/
@[expose] def nbcDecode : ∀ {m : ℕ}, Fin (2 ^ m) → (Fin m → Fin 2)
  | 0, _ => Fin.elim0
  | _ + 1, v =>
    Fin.lastCases ⟨v.1 % 2, Nat.mod_lt _ (by decide)⟩
      (nbcDecode ⟨v.1 / 2, by rw [Nat.div_lt_iff_lt_mul (by decide), ← pow_succ]; exact v.2⟩)

/-- Evaluating `nbcValue` on `nbcDecode v` recovers `v.1`. -/
@[simp]
theorem nbcValue_nbcDecode {m : ℕ} (v : Fin (2 ^ m)) : nbcValue (nbcDecode v) = v.1 := by
  induction m with
  | zero => have hv := v.2; simp only [nbcValue_zero]; omega
  | succ m ih =>
    have hlt : v.1 / 2 < 2 ^ m := by rw [Nat.div_lt_iff_lt_mul (by decide), ← pow_succ]; exact v.2
    rw [nbcDecode, nbcValue_succ]
    have hcast : Fin.lastCases (⟨v.1 % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2)
        (nbcDecode ⟨v.1 / 2, hlt⟩) ∘ Fin.castSucc = nbcDecode ⟨v.1 / 2, hlt⟩ := by funext j; simp
    rw [hcast, ih ⟨v.1 / 2, hlt⟩, Fin.lastCases_last]; exact Nat.div_add_mod v.1 2

/-- Canonical bijection between $m$-bit binary messages `Fin m → Fin 2` and `Fin (2 ^ m)` induced
by the natural binary code $\mathrm{NBC}$. -/
def nbcEquiv (m : ℕ) : (Fin m → Fin 2) ≃ Fin (2 ^ m) where
  toFun b := ⟨nbcValue b, nbcValue_lt_two_pow b⟩
  invFun := nbcDecode
  left_inv b := nbcValue_injective m (nbcValue_nbcDecode ⟨nbcValue b, nbcValue_lt_two_pow b⟩)
  right_inv v := Fin.ext (nbcValue_nbcDecode v)

@[simp]
theorem coe_nbcEquiv {m : ℕ} (b : Fin m → Fin 2) :
    ((nbcEquiv m b : Fin (2 ^ m)) : ℕ) = nbcValue b := by rfl

/-- The target fraction $d = \mathrm{NBC}(\mathbf{b}) / 2^m \in [0, 1)$ corresponding to an $m$-bit
binary message $\mathbf{b}$. -/
noncomputable def nbcTargetFraction {m : ℕ} (b : Fin m → Fin 2) : ℝ :=
  (nbcValue b : ℝ) / (2 : ℝ) ^ m

/-- Definitional formula for `nbcTargetFraction`. -/
theorem nbcTargetFraction_def {m : ℕ} (b : Fin m → Fin 2) :
    nbcTargetFraction b = (nbcValue b : ℝ) / (2 : ℝ) ^ m := by rfl

/-- The target fraction $d = \mathrm{NBC}(\mathbf{b}) / 2^m$ is nonnegative. -/
theorem nbcTargetFraction_nonneg {m : ℕ} (b : Fin m → Fin 2) : 0 ≤ nbcTargetFraction b := by
  rw [nbcTargetFraction_def]; positivity

/-- The target fraction $d = \mathrm{NBC}(\mathbf{b}) / 2^m$ is strictly less than $1$. -/
theorem nbcTargetFraction_lt_one {m : ℕ} (b : Fin m → Fin 2) : nbcTargetFraction b < 1 := by
  rw [nbcTargetFraction_def, div_lt_one (by positivity)]; exact_mod_cast nbcValue_lt_two_pow b

/-- The target fraction $d = \mathrm{NBC}(\mathbf{b}) / 2^m$ lies in $[0, 1)$. -/
theorem nbcTargetFraction_mem_Ico {m : ℕ} (b : Fin m → Fin 2) :
    nbcTargetFraction b ∈ Set.Ico (0 : ℝ) 1 :=
  ⟨nbcTargetFraction_nonneg b, nbcTargetFraction_lt_one b⟩

/-- The target fraction map `nbcTargetFraction` is injective on $m$-bit binary messages. -/
theorem nbcTargetFraction_injective (m : ℕ) :
    Function.Injective (nbcTargetFraction (m := m)) := by
  intro b₁ b₂ h; simp only [nbcTargetFraction_def] at h
  exact nbcValue_injective m (Nat.cast_injective ((div_left_inj₀ (by positivity)).mp h))

/-- The binary message length $m = \lfloor \log_2 |\mathcal{V}_{\text{global-GC}}| \rfloor$ of the
multi-type arithmetic-indexing encoder. -/
noncomputable def mtaiMessageLength (k n : ℕ) (α β ε : ℝ) : ℕ :=
  Nat.log 2 (validGlobalGCSeqs k n α β ε).card

/-- Definitional formula for `mtaiMessageLength`. -/
theorem mtaiMessageLength_def (k n : ℕ) (α β ε : ℝ) :
    mtaiMessageLength k n α β ε = Nat.log 2 (validGlobalGCSeqs k n α β ε).card := by rfl

/-- When $\mathcal{V}_{\text{global-GC}}$ is nonempty,
$2^m \le |\mathcal{V}_{\text{global-GC}}|$. -/
theorem two_pow_mtaiMessageLength_le (k n : ℕ) (α β ε : ℝ)
    (hne : (validGlobalGCSeqs k n α β ε).Nonempty) :
    2 ^ mtaiMessageLength k n α β ε ≤ (validGlobalGCSeqs k n α β ε).card :=
  Nat.pow_log_le_self 2 (Finset.card_ne_zero.mpr hne)

/-- The codebook cardinality satisfies $|\mathcal{V}_{\text{global-GC}}| < 2^{m + 1}$. -/
theorem card_validGlobalGCSeqs_lt_two_pow_succ (k n : ℕ) (α β ε : ℝ) :
    (validGlobalGCSeqs k n α β ε).card < 2 ^ (mtaiMessageLength k n α β ε + 1) :=
  Nat.lt_pow_succ_log_self (by decide) _

/-- When $\mathcal{V}_{\text{global-GC}}$ is nonempty,
$m \le \log_2 |\mathcal{V}_{\text{global-GC}}|$. -/
theorem cast_mtaiMessageLength_le_logb (k n : ℕ) (α β ε : ℝ)
    (hne : (validGlobalGCSeqs k n α β ε).Nonempty) :
    (mtaiMessageLength k n α β ε : ℝ) ≤
      Real.logb 2 ((validGlobalGCSeqs k n α β ε).card : ℝ) := by
  have hle : ((2 : ℝ) ^ mtaiMessageLength k n α β ε) ≤
      ((validGlobalGCSeqs k n α β ε).card : ℝ) := by
    exact_mod_cast two_pow_mtaiMessageLength_le k n α β ε hne
  simpa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using
    Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hle

/-- When $\mathcal{V}_{\text{global-GC}}$ is nonempty,
$\log_2 |\mathcal{V}_{\text{global-GC}}| < m + 1$. -/
theorem logb_lt_cast_mtaiMessageLength_add_one (k n : ℕ) (α β ε : ℝ)
    (hne : (validGlobalGCSeqs k n α β ε).Nonempty) :
    Real.logb 2 ((validGlobalGCSeqs k n α β ε).card : ℝ) <
      (mtaiMessageLength k n α β ε : ℝ) + 1 := by
  have hpos : 0 < ((validGlobalGCSeqs k n α β ε).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
  have hlt : ((validGlobalGCSeqs k n α β ε).card : ℝ) <
      ((2 : ℝ) ^ (mtaiMessageLength k n α β ε + 1)) := by
    exact_mod_cast card_validGlobalGCSeqs_lt_two_pow_succ k n α β ε
  have hlog := (Real.logb_lt_logb_iff (b := 2) (by norm_num) hpos (by positivity)).mpr hlt
  simpa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using hlog

/-- When $\mathcal{V}_{\text{global-GC}}$ is nonempty, `mtaiMessageLength` equals
$\lfloor \log_2 |\mathcal{V}_{\text{global-GC}}| \rfloor$. -/
theorem mtaiMessageLength_eq_floor_logb (k n : ℕ) (α β ε : ℝ)
    (hne : (validGlobalGCSeqs k n α β ε).Nonempty) :
    (mtaiMessageLength k n α β ε : ℤ) =
      ⌊Real.logb 2 ((validGlobalGCSeqs k n α β ε).card : ℝ)⌋ := by
  symm; rw [Int.floor_eq_iff]
  exact ⟨by exact_mod_cast cast_mtaiMessageLength_le_logb k n α β ε hne,
    by exact_mod_cast logb_lt_cast_mtaiMessageLength_add_one k n α β ε hne⟩

/-- Real-cast version of `mtaiMessageLength_eq_floor_logb`. -/
theorem cast_mtaiMessageLength_eq_floor_logb (k n : ℕ) (α β ε : ℝ)
    (hne : (validGlobalGCSeqs k n α β ε).Nonempty) :
    (mtaiMessageLength k n α β ε : ℝ) =
      (⌊Real.logb 2 ((validGlobalGCSeqs k n α β ε).card : ℝ)⌋ : ℝ) := by
  exact_mod_cast mtaiMessageLength_eq_floor_logb k n α β ε hne

/-- Single-step symbol selection in Algorithm A (line 8): given target fraction $d$ and
current prefix $p$, selects the unique symbol $a^* \in \mathcal{A}_k$ whose sub-interval
$I(p ++ [a^*])$ contains $d$. -/
noncomputable def mtaiSelectSymbol (k n : ℕ) (α β ε : ℝ) (d : ℝ)
    (p : List (CompositeSymbol k)) : CompositeSymbol k := by
  classical
  let s := (compositeAlphabet k).filter fun a ↦ d ∈ prefixInterval k n α β ε (p ++ [a])
  exact if hs : s.Nonempty then s.min' hs else default

/-- Definitional formula for `mtaiSelectSymbol`. -/
theorem mtaiSelectSymbol_def (k n : ℕ) (α β ε : ℝ) (d : ℝ) (p : List (CompositeSymbol k)) :
    mtaiSelectSymbol k n α β ε d p = by
      classical
      let s := (compositeAlphabet k).filter fun a ↦ d ∈ prefixInterval k n α β ε (p ++ [a])
      exact if hs : s.Nonempty then s.min' hs else default := by rfl

/-- If $d \in I(p)$ and $|p| < n$, then $d$ lies in the sub-interval
$I(p ++ [\mathrm{mtaiSelectSymbol}(d, p)])$ of the selected symbol. -/
theorem mem_prefixInterval_mtaiSelectSymbol (k n : ℕ) (α β ε : ℝ)
    {p : List (CompositeSymbol k)} (hℓ : p.length < n) {d : ℝ}
    (hd : d ∈ prefixInterval k n α β ε p) :
    d ∈ prefixInterval k n α β ε (p ++ [mtaiSelectSymbol k n α β ε d p]) := by
  classical
  obtain ⟨a, ha, hda⟩ := exists_mem_prefixInterval_append_singleton k n α β ε hℓ hd
  let s := (compositeAlphabet k).filter fun b ↦ d ∈ prefixInterval k n α β ε (p ++ [b])
  have hs : s.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨ha, hda⟩⟩
  have hsel : mtaiSelectSymbol k n α β ε d p = s.min' hs := by
    simp only [mtaiSelectSymbol_def, s, hs, ↓reduceDIte]
  rw [hsel]; exact (Finset.mem_filter.mp (s.min'_mem hs)).2

/-- Iterative prefix construction of Algorithm A (lines 3–10): builds the length-$t$ prefix by
repeatedly appending `mtaiSelectSymbol`. -/
noncomputable def mtaiEncodePrefix (k n : ℕ) (α β ε : ℝ) (d : ℝ) :
    ℕ → List (CompositeSymbol k)
  | 0 => []
  | t + 1 =>
    let p := mtaiEncodePrefix k n α β ε d t
    p ++ [mtaiSelectSymbol k n α β ε d p]

@[simp]
theorem mtaiEncodePrefix_zero (k n : ℕ) (α β ε : ℝ) (d : ℝ) :
    mtaiEncodePrefix k n α β ε d 0 = [] := by rfl

@[simp]
theorem mtaiEncodePrefix_succ (k n : ℕ) (α β ε : ℝ) (d : ℝ) (t : ℕ) :
    mtaiEncodePrefix k n α β ε d (t + 1) =
      mtaiEncodePrefix k n α β ε d t ++
        [mtaiSelectSymbol k n α β ε d (mtaiEncodePrefix k n α β ε d t)] := by rfl

/-- The $t$-step encoded prefix `mtaiEncodePrefix k n α β ε d t` has exact length $t$. -/
@[simp]
theorem length_mtaiEncodePrefix (k n : ℕ) (α β ε : ℝ) (d : ℝ) (t : ℕ) :
    (mtaiEncodePrefix k n α β ε d t).length = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [ih]

/-- For every step $t \le n$, when $\mathcal{V}_{\text{global-GC}}$ is nonempty and $d \in [0, 1)$,
the target fraction $d$ lies in the interval $I(\mathrm{mtaiEncodePrefix}(d, t))$. -/
theorem mem_prefixInterval_mtaiEncodePrefix (k n : ℕ) (α β ε : ℝ)
    (hne : (validGlobalGCSeqs k n α β ε).Nonempty)
    {d : ℝ} (hd : d ∈ Set.Ico (0 : ℝ) 1) {t : ℕ} (ht : t ≤ n) :
    d ∈ prefixInterval k n α β ε (mtaiEncodePrefix k n α β ε d t) := by
  induction t with
  | zero => simpa [prefixInterval_nil k n α β ε hne] using hd
  | succ t ih =>
    rw [mtaiEncodePrefix_succ]
    exact mem_prefixInterval_mtaiSelectSymbol k n α β ε
      (by rw [length_mtaiEncodePrefix]; exact Nat.lt_of_succ_le ht) (ih (Nat.le_of_succ_le ht))

/-- **Algorithm A (Multi-Type Arithmetic-Indexing Encoder)**: Maps an
$m$-bit binary message $\mathbf{b} : \mathrm{Fin}\,m \to \mathrm{Fin}\,2$ (where
$m = \lfloor \log_2 |\mathcal{V}_{\text{global-GC}}| \rfloor$) to a length-$n$ composite codeword
$\mathbf{c} \in \mathcal{A}_k^n$ via target fraction $d = \mathrm{NBC}(\mathbf{b}) / 2^m$. -/
noncomputable def mtaiEncode (k n : ℕ) (α β ε : ℝ)
    (b : Fin (mtaiMessageLength k n α β ε) → Fin 2) : Fin n → CompositeSymbol k :=
  fun j ↦ (mtaiEncodePrefix k n α β ε (nbcTargetFraction b) n)[j.1]'(by
    rw [length_mtaiEncodePrefix]; exact j.2)

/-- Definitional formula for `mtaiEncode`. -/
theorem mtaiEncode_def (k n : ℕ) (α β ε : ℝ)
    (b : Fin (mtaiMessageLength k n α β ε) → Fin 2) (j : Fin n) :
    mtaiEncode k n α β ε b j =
      (mtaiEncodePrefix k n α β ε (nbcTargetFraction b) n)[j.1]'(by
        rw [length_mtaiEncodePrefix]; exact j.2) := by rfl

/-- The symbol list `List.ofFn (mtaiEncode k n α β ε b)` equals the $n$-step encoded prefix
`mtaiEncodePrefix k n α β ε (nbcTargetFraction b) n`. -/
@[simp]
theorem ofFn_mtaiEncode (k n : ℕ) (α β ε : ℝ)
    (b : Fin (mtaiMessageLength k n α β ε) → Fin 2) :
    List.ofFn (mtaiEncode k n α β ε b) =
      mtaiEncodePrefix k n α β ε (nbcTargetFraction b) n := by
  refine List.ext_getElem (by simp) fun j _ _ ↦ ?_; simp [mtaiEncode_def]

/-- **Target-Fraction Containment**: For any binary message $\mathbf{b}$, when
$\mathcal{V}_{\text{global-GC}}$ is nonempty, the target fraction $d = \mathrm{NBC}(\mathbf{b}) /
2^m$ lies in the codeword interval $I(\mathrm{mtaiEncode}(\mathbf{b}))$. -/
theorem nbcTargetFraction_mem_codewordInterval_mtaiEncode (k n : ℕ) (α β ε : ℝ)
    (hne : (validGlobalGCSeqs k n α β ε).Nonempty)
    (b : Fin (mtaiMessageLength k n α β ε) → Fin 2) :
    nbcTargetFraction b ∈ codewordInterval k n α β ε (mtaiEncode k n α β ε b) := by
  rw [codewordInterval_def, ofFn_mtaiEncode]
  exact mem_prefixInterval_mtaiEncodePrefix k n α β ε hne (nbcTargetFraction_mem_Ico b) le_rfl

/-- **Encoder Validity**: For any binary message $\mathbf{b}$, when
$\mathcal{V}_{\text{global-GC}}$ is nonempty, the encoded sequence `mtaiEncode k n α β ε b` belongs
to $\mathcal{V}_{\text{global-GC}}$. -/
theorem mtaiEncode_mem_validGlobalGCSeqs (k n : ℕ) (α β ε : ℝ)
    (hne : (validGlobalGCSeqs k n α β ε).Nonempty)
    (b : Fin (mtaiMessageLength k n α β ε) → Fin 2) :
    mtaiEncode k n α β ε b ∈ validGlobalGCSeqs k n α β ε := by
  rw [← unifiedPrefixCount_ofFn_pos_iff]
  have hd := nbcTargetFraction_mem_codewordInterval_mtaiEncode k n α β ε hne b
  rw [codewordInterval_def, prefixInterval_def, Set.mem_Ico] at hd
  have hlt : 0 < (unifiedPrefixCount k n α β ε (List.ofFn (mtaiEncode k n α β ε b)) : ℝ) /
      ((validGlobalGCSeqs k n α β ε).card : ℝ) := by
    rw [← prefixInterval_width]; exact sub_pos.mpr (hd.1.trans_lt hd.2)
  exact Nat.cast_pos.mp (by
    by_contra hle
    have h0 : (unifiedPrefixCount k n α β ε (List.ofFn (mtaiEncode k n α β ε b)) : ℝ) = 0 :=
      le_antisymm (not_lt.mp hle) (Nat.cast_nonneg _)
    rw [h0, zero_div] at hlt; exact lt_irrefl 0 hlt)

/-- At most one $m$-bit binary message $\mathbf{b}$ can have its target fraction
$d = \mathrm{NBC}(\mathbf{b}) / 2^m$ inside the codeword interval $I(\mathbf{c})$ of a valid
codeword $\mathbf{c} \in \mathcal{V}_{\text{global-GC}}$. -/
theorem eq_of_nbcTargetFraction_mem_codewordInterval (k n : ℕ) (α β ε : ℝ)
    {c : Fin n → CompositeSymbol k} (hc : c ∈ validGlobalGCSeqs k n α β ε)
    {b₁ b₂ : Fin (mtaiMessageLength k n α β ε) → Fin 2}
    (hb₁ : nbcTargetFraction b₁ ∈ codewordInterval k n α β ε c)
    (hb₂ : nbcTargetFraction b₂ ∈ codewordInterval k n α β ε c) : b₁ = b₂ := by
  have h2le : ((2 : ℝ) ^ mtaiMessageLength k n α β ε) ≤
      ((validGlobalGCSeqs k n α β ε).card : ℝ) := by
    exact_mod_cast two_pow_mtaiMessageLength_le k n α β ε ⟨c, hc⟩
  have h2pos : 0 < ((2 : ℝ) ^ mtaiMessageLength k n α β ε) := by positivity
  have hwidth : prefixIntervalUpper k n α β ε (List.ofFn c) -
      prefixIntervalLower k n α β ε (List.ofFn c) ≤
      1 / ((2 : ℝ) ^ mtaiMessageLength k n α β ε) := by
    rw [codewordInterval_width hc]; exact one_div_le_one_div_of_le h2pos h2le
  rw [codewordInterval_def, prefixInterval_def, Set.mem_Ico] at hb₁ hb₂
  have hdiff₁ : nbcTargetFraction b₁ - nbcTargetFraction b₂ <
      1 / ((2 : ℝ) ^ mtaiMessageLength k n α β ε) := by linarith
  have hdiff₂ : nbcTargetFraction b₂ - nbcTargetFraction b₁ <
      1 / ((2 : ℝ) ^ mtaiMessageLength k n α β ε) := by linarith
  simp only [nbcTargetFraction_def, ← sub_div, div_lt_div_iff_of_pos_right h2pos] at hdiff₁ hdiff₂
  have hv₁ : (nbcValue b₁ : ℤ) - (nbcValue b₂ : ℤ) < 1 := by exact_mod_cast hdiff₁
  have hv₂ : (nbcValue b₂ : ℤ) - (nbcValue b₁ : ℤ) < 1 := by exact_mod_cast hdiff₂
  exact nbcValue_injective _ (by omega)

/-- **Multi-Type Arithmetic-Indexing Decoder**: Reconstructs the interval $I(\mathbf{c})$ of a
received codeword $\mathbf{c}$ and extracts the unique $m$-bit binary message $\mathbf{b}$ whose
target fraction $d = \mathrm{NBC}(\mathbf{b}) / 2^m$ lies in $I(\mathbf{c})$. -/
noncomputable def mtaiDecode (k n : ℕ) (α β ε : ℝ)
    (c : Fin n → CompositeSymbol k) : Fin (mtaiMessageLength k n α β ε) → Fin 2 := by
  classical
  exact if h : ∃ b : Fin (mtaiMessageLength k n α β ε) → Fin 2,
      nbcTargetFraction b ∈ codewordInterval k n α β ε c
    then Classical.choose h else fun _ ↦ 0

/-- Definitional formula for `mtaiDecode`. -/
theorem mtaiDecode_def (k n : ℕ) (α β ε : ℝ) (c : Fin n → CompositeSymbol k) :
    mtaiDecode k n α β ε c = by
      classical
      exact if h : ∃ b : Fin (mtaiMessageLength k n α β ε) → Fin 2,
          nbcTargetFraction b ∈ codewordInterval k n α β ε c
        then Classical.choose h else fun _ ↦ 0 := by rfl

/-- **Exact Round-Trip Recovery**: For any $m$-bit binary message $\mathbf{b}$, when
$\mathcal{V}_{\text{global-GC}}$ is nonempty, decoding `mtaiEncode k n α β ε b` recovers
$\mathbf{b}$. -/
@[simp]
theorem mtaiDecode_mtaiEncode (k n : ℕ) (α β ε : ℝ)
    (hne : (validGlobalGCSeqs k n α β ε).Nonempty)
    (b : Fin (mtaiMessageLength k n α β ε) → Fin 2) :
    mtaiDecode k n α β ε (mtaiEncode k n α β ε b) = b := by
  classical
  have hb := nbcTargetFraction_mem_codewordInterval_mtaiEncode k n α β ε hne b
  have hex : ∃ b' : Fin (mtaiMessageLength k n α β ε) → Fin 2,
      nbcTargetFraction b' ∈ codewordInterval k n α β ε (mtaiEncode k n α β ε b) := ⟨b, hb⟩
  simp only [mtaiDecode_def, hex, ↓reduceDIte]
  exact eq_of_nbcTargetFraction_mem_codewordInterval k n α β ε
    (mtaiEncode_mem_validGlobalGCSeqs k n α β ε hne b) (Classical.choose_spec hex) hb

/-- **Encoder Injectivity**: When $\mathcal{V}_{\text{global-GC}}$ is nonempty, the multi-type
arithmetic-indexing encoder `mtaiEncode k n α β ε` is injective on $m$-bit binary messages. -/
theorem mtaiEncode_injective (k n : ℕ) (α β ε : ℝ)
    (hne : (validGlobalGCSeqs k n α β ε).Nonempty) :
    Function.Injective (mtaiEncode k n α β ε) :=
  Function.LeftInverse.injective (mtaiDecode_mtaiEncode k n α β ε hne)

/-- **Constructive Ceiling Inversion**: For any $m$-bit binary message $\mathbf{b}$, when
$\mathcal{V}_{\text{global-GC}}$ is nonempty, extracting the unique data point inside the
reconstructed codeword interval $I(\mathrm{mtaiEncode}(\mathbf{b}))$ via
$\lceil L(\mathrm{mtaiEncode}(\mathbf{b})) \cdot 2^m \rceil$ recovers $\mathrm{NBC}(\mathbf{b})$. -/
theorem ceil_prefixIntervalLower_mul_two_pow_eq_nbcValue (k n : ℕ) (α β ε : ℝ)
    (hne : (validGlobalGCSeqs k n α β ε).Nonempty)
    (b : Fin (mtaiMessageLength k n α β ε) → Fin 2) :
    Nat.ceil (prefixIntervalLower k n α β ε (List.ofFn (mtaiEncode k n α β ε b)) *
      (2 : ℝ) ^ mtaiMessageLength k n α β ε) = nbcValue b := by
  let m := mtaiMessageLength k n α β ε
  let c := mtaiEncode k n α β ε b
  have hmem := nbcTargetFraction_mem_codewordInterval_mtaiEncode k n α β ε hne b
  rw [codewordInterval_def, prefixInterval_def, Set.mem_Ico, nbcTargetFraction_def] at hmem
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have h2le : (2 : ℝ) ^ m ≤ ((validGlobalGCSeqs k n α β ε).card : ℝ) := by
    exact_mod_cast two_pow_mtaiMessageLength_le k n α β ε hne
  have hwidth : prefixIntervalUpper k n α β ε (List.ofFn c) -
      prefixIntervalLower k n α β ε (List.ofFn c) ≤ 1 / (2 : ℝ) ^ m := by
    rw [codewordInterval_width (mtaiEncode_mem_validGlobalGCSeqs k n α β ε hne b)]
    exact one_div_le_one_div_of_le h2pos h2le
  have hle : prefixIntervalLower k n α β ε (List.ofFn c) * (2 : ℝ) ^ m ≤ (nbcValue b : ℝ) :=
    (le_div_iff₀ h2pos).mp hmem.1
  have hlt : (nbcValue b : ℝ) < prefixIntervalLower k n α β ε (List.ofFn c) * (2 : ℝ) ^ m + 1 := by
    have h1 : (nbcValue b : ℝ) / (2 : ℝ) ^ m <
        prefixIntervalLower k n α β ε (List.ofFn c) + 1 / (2 : ℝ) ^ m := by linarith
    have h2 := mul_lt_mul_of_pos_right h1 h2pos
    rwa [div_mul_cancel₀ _ h2pos.ne', add_mul, one_div_mul_cancel h2pos.ne'] at h2
  change Nat.ceil (prefixIntervalLower k n α β ε (List.ofFn c) * (2 : ℝ) ^ m) = nbcValue b
  by_cases hb0 : nbcValue b = 0
  · rw [hb0, Nat.ceil_eq_zero]; simpa [hb0] using hle
  · refine (Nat.ceil_eq_iff hb0).mpr ⟨?_, hle⟩
    have h1 : 1 ≤ nbcValue b := Nat.one_le_iff_ne_zero.mpr hb0
    rw [Nat.cast_sub h1, Nat.cast_one]
    linarith

/-- The ceiling-extracted integer index lies strictly below $2^m$. -/
theorem ceil_prefixIntervalLower_mul_two_pow_lt (k n : ℕ) (α β ε : ℝ)
    (hne : (validGlobalGCSeqs k n α β ε).Nonempty)
    (b : Fin (mtaiMessageLength k n α β ε) → Fin 2) :
    Nat.ceil (prefixIntervalLower k n α β ε (List.ofFn (mtaiEncode k n α β ε b)) *
      (2 : ℝ) ^ mtaiMessageLength k n α β ε) < 2 ^ mtaiMessageLength k n α β ε := by
  rw [ceil_prefixIntervalLower_mul_two_pow_eq_nbcValue k n α β ε hne b]
  exact nbcValue_lt_two_pow b

/-- **Constructive $\mathrm{NBC}^{-1}$ Decoding**: Applying `nbcDecode` to the ceiling-extracted
data point from $I(\mathrm{mtaiEncode}(\mathbf{b}))$ directly recovers $\mathbf{b}$. -/
theorem nbcDecode_ceil_prefixIntervalLower_mul_two_pow (k n : ℕ) (α β ε : ℝ)
    (hne : (validGlobalGCSeqs k n α β ε).Nonempty)
    (b : Fin (mtaiMessageLength k n α β ε) → Fin 2) :
    nbcDecode ⟨Nat.ceil (prefixIntervalLower k n α β ε
      (List.ofFn (mtaiEncode k n α β ε b)) * (2 : ℝ) ^ mtaiMessageLength k n α β ε),
      ceil_prefixIntervalLower_mul_two_pow_lt k n α β ε hne b⟩ = b := by
  have h : (⟨Nat.ceil (prefixIntervalLower k n α β ε
      (List.ofFn (mtaiEncode k n α β ε b)) * (2 : ℝ) ^ mtaiMessageLength k n α β ε),
      ceil_prefixIntervalLower_mul_two_pow_lt k n α β ε hne b⟩ :
      Fin (2 ^ mtaiMessageLength k n α β ε)) =
    ⟨nbcValue b, nbcValue_lt_two_pow b⟩ :=
    Fin.ext (ceil_prefixIntervalLower_mul_two_pow_eq_nbcValue k n α β ε hne b)
  rw [h]; exact (nbcEquiv (mtaiMessageLength k n α β ε)).left_inv b

/-- The unnormalized achieved information rate
$R_{\mathrm{enc}}(n) = \frac{1}{n} \lfloor \log_2 |\mathcal{V}_{\text{global-GC}}| \rfloor$
(in bits per composite symbol) of the multi-type arithmetic-indexing encoder. -/
noncomputable def mtaiEncoderRate (k n : ℕ) (α β ε : ℝ) : ℝ :=
  (mtaiMessageLength k n α β ε : ℝ) / (n : ℝ)

/-- Definitional formula for `mtaiEncoderRate`. -/
theorem mtaiEncoderRate_def (k n : ℕ) (α β ε : ℝ) :
    mtaiEncoderRate k n α β ε = (mtaiMessageLength k n α β ε : ℝ) / (n : ℝ) := by rfl

/-- When $\mathcal{V}_{\text{global-GC}}$ is nonempty, the encoder rate is at most the theoretical
finite-length rate $\frac{1}{n} \log_2 |\mathcal{V}_{\text{global-GC}}|$. -/
theorem mtaiEncoderRate_le_finiteLengthRate (k n : ℕ) (α β ε : ℝ)
    (hne : (validGlobalGCSeqs k n α β ε).Nonempty) :
    mtaiEncoderRate k n α β ε ≤
      Real.logb 2 ((validGlobalGCSeqs k n α β ε).card : ℝ) / (n : ℝ) := by
  rw [mtaiEncoderRate_def]
  exact div_le_div_of_nonneg_right (cast_mtaiMessageLength_le_logb k n α β ε hne)
    (Nat.cast_nonneg n)

/-- When $\mathcal{V}_{\text{global-GC}}$ is nonempty, the encoder rate differs from
$\frac{1}{n} \log_2 |\mathcal{V}_{\text{global-GC}}|$ by at most $1 / n$. -/
theorem finiteLengthRate_sub_mtaiEncoderRate_le (k n : ℕ) (α β ε : ℝ)
    (hne : (validGlobalGCSeqs k n α β ε).Nonempty) :
    Real.logb 2 ((validGlobalGCSeqs k n α β ε).card : ℝ) / (n : ℝ) -
      mtaiEncoderRate k n α β ε ≤ 1 / (n : ℝ) := by
  rw [mtaiEncoderRate_def, ← sub_div]
  exact div_le_div_of_nonneg_right
    (by linarith [logb_lt_cast_mtaiMessageLength_add_one k n α β ε hne]) (Nat.cast_nonneg n)

/-- **Asymptotic Capacity Achievement of MTAI**: Whenever the global probabilistic GC codebooks
have constrained capacity $C$ and are eventually nonempty, `mtaiEncoderRate k n α β ε` converges to
$C$ as $n \to \infty$. -/
theorem tendsto_mtaiEncoderRate_of_hasConstrainedCapacity (k : ℕ) (α β ε C : ℝ)
    (hcap : HasConstrainedCapacity (fun n ↦ validGlobalGCSeqs k n α β ε) C)
    (hne : ∀ᶠ n in Filter.atTop, (validGlobalGCSeqs k n α β ε).Nonempty) :
    Filter.Tendsto (fun n ↦ mtaiEncoderRate k n α β ε) Filter.atTop (nhds C) := by
  rw [hasConstrainedCapacity_iff] at hcap
  have hlow : Filter.Tendsto
      (fun n : ℕ ↦ Real.logb 2 ((validGlobalGCSeqs k n α β ε).card : ℝ) / (n : ℝ) - 1 / (n : ℝ))
      Filter.atTop (nhds C) := by simpa using hcap.sub tendsto_one_div_atTop_nhds_zero_nat
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hcap ?_ ?_
  · filter_upwards [hne] with n hn; linarith [finiteLengthRate_sub_mtaiEncoderRate_le k n α β ε hn]
  · filter_upwards [hne] with n hn; exact mtaiEncoderRate_le_finiteLengthRate k n α β ε hn

/-- **Equation (13) (Normalized Achieved Information Rate $\eta_{\mathrm{enc}}$)**: The fraction
of the unconstrained composite-symbol capacity $\log_2 |\mathcal{A}_k|$ achieved by the practical
multi-type arithmetic-indexing encoder at strand length $n$. -/
noncomputable def mtaiCodingEfficiency (k n : ℕ) (α β ε : ℝ) : ℝ :=
  (mtaiMessageLength k n α β ε : ℝ) / ((n : ℝ) * Real.logb 2 ((compositeAlphabet k).card : ℝ))

/-- Definitional formula for `mtaiCodingEfficiency`. -/
theorem mtaiCodingEfficiency_def (k n : ℕ) (α β ε : ℝ) :
    mtaiCodingEfficiency k n α β ε =
      (mtaiMessageLength k n α β ε : ℝ) /
        ((n : ℝ) * Real.logb 2 ((compositeAlphabet k).card : ℝ)) := by rfl

/-- **Equation (13) Floor-Logarithm Identity**: When $\mathcal{V}_{\text{global-GC}}$ is nonempty,
$\eta_{\mathrm{enc}} = \frac{\lfloor \log_2 |\mathcal{V}_{\text{global-GC}}| \rfloor}{n \log_2
|\mathcal{A}_k|}$. -/
theorem mtaiCodingEfficiency_eq_floor_logb_div (k n : ℕ) (α β ε : ℝ)
    (hne : (validGlobalGCSeqs k n α β ε).Nonempty) :
    mtaiCodingEfficiency k n α β ε =
      (⌊Real.logb 2 ((validGlobalGCSeqs k n α β ε).card : ℝ)⌋ : ℝ) /
        ((n : ℝ) * Real.logb 2 ((compositeAlphabet k).card : ℝ)) := by
  rw [mtaiCodingEfficiency_def, cast_mtaiMessageLength_eq_floor_logb k n α β ε hne]

/-- The coding efficiency $\eta_{\mathrm{enc}}$ equals `mtaiEncoderRate k n α β ε` divided by
$\log_2 |\mathcal{A}_k|$. -/
theorem mtaiCodingEfficiency_eq_mtaiEncoderRate_div (k n : ℕ) (α β ε : ℝ) :
    mtaiCodingEfficiency k n α β ε =
      mtaiEncoderRate k n α β ε / Real.logb 2 ((compositeAlphabet k).card : ℝ) := by
  rw [mtaiCodingEfficiency_def, mtaiEncoderRate_def, div_div]

/-! ### 3. Worked Numerical Benchmark: Multi-Type Encoding Trace (Example 21, Appendix C) -/

/-- The three probability-bin sizes $(2, 2, 3)$ in Example 21. -/
@[expose] def example21BinSizes : Fin 3 → ℕ := ![2, 2, 3]
/-- The first allowed composition type $\mathbf{t}_1 = (1, 1, 1)$ in Example 21. -/
@[expose] def example21Type1 : Fin 3 → ℕ := ![1, 1, 1]
/-- The second allowed composition type $\mathbf{t}_2 = (2, 1, 0)$ in Example 21. -/
@[expose] def example21Type2 : Fin 3 → ℕ := ![2, 1, 0]
/-- In Example 21, $|\mathcal{T}_{\mathbf{t}_1}| = 72$. -/
theorem example21_card_type1 :
    multinomialPrefixCount example21BinSizes 3 0 example21Type1 ![0, 0, 0] = 72 := by decide
/-- In Example 21, $|\mathcal{T}_{\mathbf{t}_2}| = 24$. -/
theorem example21_card_type2 :
    multinomialPrefixCount example21BinSizes 3 0 example21Type2 ![0, 0, 0] = 24 := by decide
/-- In Example 21, the total valid codebook size is $N(\emptyset) = 72 + 24 = 96$. -/
theorem example21_total_codewords :
    multinomialPrefixCount example21BinSizes 3 0 example21Type1 ![0, 0, 0] +
      multinomialPrefixCount example21BinSizes 3 0 example21Type2 ![0, 0, 0] = 96 := by decide
/-- In Example 21, the encoder maps $m = \lfloor \log_2 N(\emptyset) \rfloor = 6$ bits. -/
theorem example21_message_length :
    Nat.log 2 (multinomialPrefixCount example21BinSizes 3 0 example21Type1 ![0, 0, 0] +
      multinomialPrefixCount example21BinSizes 3 0 example21Type2 ![0, 0, 0]) = 6 := by decide
/-- The $6$-bit binary input message $\mathbf{b} = 001100$ in Example 21. -/
@[expose] def example21Message : Fin 6 → Fin 2 := ![0, 0, 1, 1, 0, 0]
/-- In Example 21, $\mathrm{NBC}(001100) = 12$. -/
theorem nbcValue_example21Message : nbcValue example21Message = 12 := by decide
/-- In Example 21, the target fraction of $\mathbf{b} = 001100$ is $d = 12 / 64$. -/
theorem nbcTargetFraction_example21Message : nbcTargetFraction example21Message = 12 / 64 := by
  rw [nbcTargetFraction_def, nbcValue_example21Message]; norm_num
/-- In Example 21, the target fraction satisfies $d = 12 / 64 = 18 / 96$. -/
theorem nbcTargetFraction_example21Message_eq_18_div_96 :
    nbcTargetFraction example21Message = 18 / 96 := by
  rw [nbcTargetFraction_example21Message]; norm_num
/-- In Example 21, the decimal representation of the target fraction is $d = 0.1875$. -/
theorem nbcTargetFraction_example21Message_decimal :
    nbcTargetFraction example21Message = 0.1875 := by
  rw [nbcTargetFraction_example21Message]; norm_num
/-- In Example 21 (Step 1), for $a_1 \in \mathcal{B}_0$, $N_{\mathbf{t}_1}(a_1) = 12$. -/
theorem example21_step1_type1 :
    multinomialPrefixCount example21BinSizes 3 1 example21Type1 ![1, 0, 0] = 12 := by decide
/-- In Example 21 (Step 1), for $a_1 \in \mathcal{B}_0$, $N_{\mathbf{t}_2}(a_1) = 8$. -/
theorem example21_step1_type2 :
    multinomialPrefixCount example21BinSizes 3 1 example21Type2 ![1, 0, 0] = 8 := by decide
/-- In Example 21 (Step 1), the total valid continuations after $a_1 \in \mathcal{B}_0$ are
$N(a_1) = 20$. -/
theorem example21_step1_total :
    multinomialPrefixCount example21BinSizes 3 1 example21Type1 ![1, 0, 0] +
      multinomialPrefixCount example21BinSizes 3 1 example21Type2 ![1, 0, 0] = 20 := by decide
/-- In Example 21 (Step 1), the target fraction $d = 18 / 96$ falls inside $[0, 20 / 96)$,
selecting $a_1$. -/
theorem example21_target_in_first_interval :
    nbcTargetFraction example21Message ∈ Set.Ico (0 : ℝ) (20 / 96) := by
  rw [nbcTargetFraction_example21Message_eq_18_div_96, Set.mem_Ico]; constructor <;> norm_num
/-- In Example 21 (Step 2, $s = a_1$), appending a symbol from $\mathcal{B}_0$ ($a_1, a_2$) yields
$N(a_1 a_j) = 0 + 2 = 2$ valid continuations. -/
theorem example21_step2_bin0_total :
    multinomialPrefixCount example21BinSizes 3 2 example21Type1 ![2, 0, 0] +
      multinomialPrefixCount example21BinSizes 3 2 example21Type2 ![2, 0, 0] = 2 := by decide
/-- In Example 21 (Step 2, $s = a_1$), appending a symbol from $\mathcal{B}_1$ ($b_1, b_2$) yields
$N(a_1 b_j) = 3 + 2 = 5$ valid continuations. -/
theorem example21_step2_bin1_total :
    multinomialPrefixCount example21BinSizes 3 2 example21Type1 ![1, 1, 0] +
      multinomialPrefixCount example21BinSizes 3 2 example21Type2 ![1, 1, 0] = 5 := by decide
/-- In Example 21 (Step 2, $s = a_1$), appending a symbol from $\mathcal{B}_2$ ($c_1, c_2, c_3$)
leaves $N_{\mathbf{t}_1}(a_1 c_j) = 2$ continuations in type $\mathbf{t}_1$. -/
theorem example21_step2_bin2_type1 :
    multinomialPrefixCount example21BinSizes 3 2 example21Type1 ![1, 0, 1] = 2 := by decide
/-- In Example 21 (Step 2, $s = a_1$), appending a symbol from $\mathcal{B}_2$ prunes type
$\mathbf{t}_2 = (2, 1, 0)$ since $c_2 = 1 > 0$: $N_{\mathbf{t}_2}(a_1 c_j) = 0$. -/
theorem example21_step2_bin2_type2_pruned :
    multinomialPrefixCount example21BinSizes 3 2 example21Type2 ![1, 0, 1] = 0 := by decide
/-- In Example 21 (Step 2, $s = a_1$), appending a symbol from $\mathcal{B}_2$ ($c_1, c_2, c_3$)
yields $N(a_1 c_j) = 2 + 0 = 2$ valid continuations. -/
theorem example21_step2_bin2_total :
    multinomialPrefixCount example21BinSizes 3 2 example21Type1 ![1, 0, 1] +
      multinomialPrefixCount example21BinSizes 3 2 example21Type2 ![1, 0, 1] = 2 := by decide
/-- In Example 21 (Step 2, $s = a_1$), the cumulative offset before $c_3$ is
$2 \cdot 2 + 2 \cdot 5 + 2 \cdot 2 = 18$ out of $20$, and $d = 18 / 96$ lies in $[18/96, 20/96)$,
selecting $c_3$. -/
theorem example21_step2_c3_interval :
    nbcTargetFraction example21Message ∈ Set.Ico (18 / 96 : ℝ) (20 / 96) := by
  rw [nbcTargetFraction_example21Message_eq_18_div_96, Set.mem_Ico]; constructor <;> norm_num
/-- In Example 21 (Step 3, $s = a_1 c_3$), appending a symbol from $\mathcal{B}_0$ yields $0$
continuations. -/
theorem example21_step3_bin0_zero :
    multinomialPrefixCount example21BinSizes 3 3 example21Type1 ![2, 0, 1] = 0 := by decide
/-- In Example 21 (Step 3, $s = a_1 c_3$), appending a symbol from $\mathcal{B}_1$ ($b_1, b_2$)
yields $N_{\mathbf{t}_1}(a_1 c_3 b_j) = 1$ valid codeword. -/
theorem example21_step3_bin1_type1 :
    multinomialPrefixCount example21BinSizes 3 3 example21Type1 ![1, 1, 1] = 1 := by decide
/-- In Example 21 (Step 3, $s = a_1 c_3$), appending a symbol from $\mathcal{B}_2$ yields $0$
continuations. -/
theorem example21_step3_bin2_zero :
    multinomialPrefixCount example21BinSizes 3 3 example21Type1 ![1, 0, 2] = 0 := by decide
/-- In Example 21 (Step 3, $s = a_1 c_3$), the target fraction $d = 18 / 96$ falls inside the
final interval $[18 / 96, 19 / 96)$, isolating codeword $a_1 c_3 b_1$. -/
theorem example21_step3_b1_interval :
    nbcTargetFraction example21Message ∈ Set.Ico (18 / 96 : ℝ) (19 / 96) := by
  rw [nbcTargetFraction_example21Message_eq_18_div_96, Set.mem_Ico]; constructor <;> norm_num

end Papers.arxiv_2610_09998
end
