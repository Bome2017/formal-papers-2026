module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Konstantinovsky, Gur Yaari,
   "Flashback: A Reversible Bilateral Run-Peeling Decomposition of Strings", arXiv:2604.26190,
   https://arxiv.org/abs/2604.26190. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_26190.Defs
public import Mathlib.Data.Multiset.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Basic

/-!
# Flashback: Correctness and Structural Invariants

This module formalizes Section 4 (`sec:correctness`) of Thomas Konstantinovsky and Gur Yaari,
*Flashback: A Reversible Bilateral Run-Peeling Decomposition of Strings* (`arXiv:2604.26190`).

## Main results

- `nest_peel`, `nest_decompose`, `reverse_decompose`: **Theorem 4.2 (Reversibility,
  `thm:reversibility`)** — `ℱ⁻¹(ℱ(s)) = s` for every string `s : List α`, including `s = []`
  (Remark 4.1, `rem:empty`).
- `isPeelDecomp_iff`, `isFlashbackDecomp_iff`, `existsUnique_isFlashbackDecomp`:
  **Theorem 4.3 (Uniqueness, `thm:uniqueness`)** — `ℱ(s)` is the unique sequence of bilateral
  tokens consistent with the decomposition rules.
- `activeSpans_adj_step`, `activeSpans_strictAnti_Ico`, `length_activeSpans`:
  **Proposition 4.4 (Nested spans, `prop:nesting`)** — the active spans `[lo_d, hi_d)` form a
  strictly decreasing chain with `lo_{d+1} = lo_d + ℓ_d` and `hi_{d+1} = hi_d - b_d`.
- `multiset_symbols_peel`, `multiset_symbols_decompose`, `sum_multiset_symbols_decompose`,
  `sum_length_symbols_decompose`: **Proposition 4.5 (Alphabet partition, `thm:alphabet`,
  `cor:total_symbol_length`)** — the token symbol strings form a multiset partition of `ŝ`, and
  `∑ |σ_d| = |s| + 2`.
- `decompose_first_of_ne_nil`, `isTerminal_iff_last_peel`, `isTerminal_iff_last_decompose`,
  `symbols_ne_nil_of_mem_decompose`: **Proposition 4.6 (Sentinel and terminal tokens,
  `prop:sentinel`, `lem:terminal`)** — for `|s| ≥ 1`, `τ_0 = (@$, 1)` is non-terminal, and a
  terminal token (`p = 0`) occurs iff the index is the last element of `ℱ(s)`.
-/

public section

namespace Papers.arxiv_2604_26190

/-! ### Theorem 4.2: Reversibility (`thm:reversibility`) -/

section Reversibility

variable {β : Type*} [DecidableEq β]

/-- Local reversibility: `nest (peel w) = w` for every string `w : List β`
(proof of Theorem 4.2, `thm:reversibility`). -/
theorem nest_peel (w : List β) : nest (peel w) = w := by
  induction hlen : w.length using Nat.strong_induction_on generalizing w with
  | ind n ih =>
    by_cases hw : w = []
    · subst hw; simp
    · by_cases hℓ : leadingRunLen w = w.length
      · rw [peel_of_leadingRunLen_eq hw hℓ, nest_singleton]
      · have hℓlt : leadingRunLen w < w.length :=
          Nat.lt_of_le_of_ne (leadingRunLen_le_length w) hℓ
        have hle := leadingRunLen_add_trailingRunLen_le hℓlt
        by_cases hsum : leadingRunLen w + trailingRunLen w = w.length
        · rw [peel_of_two_runs hℓlt hsum, nest_singleton]
        · have hlt3 : leadingRunLen w + trailingRunLen w < w.length := by omega
          rw [peel_of_three_or_more_runs hlt3]
          set mid := (w.drop (leadingRunLen w)).take
            (w.length - leadingRunLen w - trailingRunLen w) with hmid_def
          have hmid_ne : mid ≠ [] := by
            intro h
            have hl := congrArg List.length h
            simp only [hmid_def, List.length_take, List.length_drop, List.length_nil] at hl
            omega
          have hpeel_ne : peel mid ≠ [] := peel_ne_nil hmid_ne
          cases hpm : peel mid with
          | nil => exact absurd hpm hpeel_ne
          | cons τ' rest =>
            rw [nest_cons_cons, ← hpm]
            have hmid_lt : mid.length < n := by
              have hpos := leadingRunLen_pos hw
              simp only [hmid_def, List.length_take, List.length_drop]
              omega
            rw [ih mid.length hmid_lt mid rfl]
            have hfront : (⟨w.take (leadingRunLen w) ++ w.drop (w.length - trailingRunLen w),
                leadingRunLen w⟩ : BilateralToken β).front = w.take (leadingRunLen w) := by
              rw [BilateralToken.front_eq_take]
              rw [List.take_append_of_le_length
                (by simp [Nat.min_eq_left (leadingRunLen_le_length w)])]
              simp
            have hback : (⟨w.take (leadingRunLen w) ++ w.drop (w.length - trailingRunLen w),
                leadingRunLen w⟩ : BilateralToken β).back =
                w.drop (w.length - trailingRunLen w) := by
              rw [BilateralToken.back_eq_drop]
              rw [List.drop_append_of_le_length
                (by simp [Nat.min_eq_left (leadingRunLen_le_length w)])]
              simp
            rw [hfront, hback]
            exact take_append_middle_append_drop hℓlt

/-- Nesting `decompose s` recovers the sentinel-wrapped string `ŝ`. -/
theorem nest_decompose {α : Type*} [DecidableEq α] (s : List α) :
    nest (decompose s) = sentinelWrap s :=
  nest_peel (sentinelWrap s)

/-- **Theorem 4.2 (Reversibility, `thm:reversibility`)**:
`ℱ⁻¹(ℱ(s)) = s` for every string `s : List α` (including the empty string, Remark 4.1). -/
@[simp]
theorem reverse_decompose {α : Type*} [DecidableEq α] (s : List α) :
    reverse (decompose s) = s := by
  rw [reverse_eq_filterMap_stripSentinels_nest, nest_decompose, stripSentinels_sentinelWrap,
    SentinelChar.filterMap_toOption_map_sym]

/-- `decompose` is injective on `List α`. -/
theorem decompose_injective {α : Type*} [DecidableEq α] :
    Function.Injective (decompose (α := α)) :=
  Function.LeftInverse.injective reverse_decompose

end Reversibility

/-! ### Theorem 4.3: Uniqueness (`thm:uniqueness`) -/

section Uniqueness

variable {β : Type*} [DecidableEq β]

/-- `peel w` satisfies the relational specification `IsPeelDecomp w`. -/
theorem isPeelDecomp_peel (w : List β) : IsPeelDecomp w (peel w) := by
  induction hlen : w.length using Nat.strong_induction_on generalizing w with
  | ind n ih =>
    by_cases hw : w = []
    · subst hw; rw [peel_nil]; exact IsPeelDecomp.nil
    · by_cases hℓ : leadingRunLen w = w.length
      · rw [peel_of_leadingRunLen_eq hw hℓ]
        exact IsPeelDecomp.singleRun w hw hℓ
      · have hℓlt : leadingRunLen w < w.length :=
          Nat.lt_of_le_of_ne (leadingRunLen_le_length w) hℓ
        have hle := leadingRunLen_add_trailingRunLen_le hℓlt
        by_cases hsum : leadingRunLen w + trailingRunLen w = w.length
        · rw [peel_of_two_runs hℓlt hsum]
          have hsplit : w.take (leadingRunLen w) ++ w.drop (w.length - trailingRunLen w) = w := by
            have heq : w.length - trailingRunLen w = leadingRunLen w := by omega
            rw [heq, List.take_append_drop]
          have h2 := IsPeelDecomp.twoRuns w hℓlt (by omega)
          rwa [hsplit] at h2
        · have hlt3 : leadingRunLen w + trailingRunLen w < w.length := by omega
          rw [peel_of_three_or_more_runs hlt3]
          have hmid_lt :
              ((w.drop (leadingRunLen w)).take
                (w.length - leadingRunLen w - trailingRunLen w)).length < n := by
            have hpos := leadingRunLen_pos hw
            simp only [List.length_take, List.length_drop]
            omega
          exact IsPeelDecomp.step w hlt3 (ih _ hmid_lt _ rfl)

/-- Any token sequence satisfying `IsPeelDecomp w T` equals `peel w`. -/
theorem eq_peel_of_isPeelDecomp {w : List β} {T : List (BilateralToken β)}
    (h : IsPeelDecomp w T) : T = peel w := by
  induction h with
  | nil => rw [peel_nil]
  | singleRun w hw hℓ => rw [peel_of_leadingRunLen_eq hw hℓ]
  | twoRuns w hlt hcov =>
    have hle := leadingRunLen_add_trailingRunLen_le hlt
    have hsum : leadingRunLen w + trailingRunLen w = w.length := by omega
    rw [peel_of_two_runs hlt hsum]
    have hsplit : w.take (leadingRunLen w) ++ w.drop (w.length - trailingRunLen w) = w := by
      have heq : w.length - trailingRunLen w = leadingRunLen w := by omega
      rw [heq, List.take_append_drop]
    simp [hsplit]
  | step w hlt _ ih =>
    rw [peel_of_three_or_more_runs hlt, ih]

/-- Relational characterization of `peel`: `IsPeelDecomp w T ↔ T = peel w`. -/
theorem isPeelDecomp_iff {w : List β} {T : List (BilateralToken β)} :
    IsPeelDecomp w T ↔ T = peel w :=
  ⟨eq_peel_of_isPeelDecomp, fun h => h ▸ isPeelDecomp_peel w⟩

/-- **Theorem 4.3 (Uniqueness, `thm:uniqueness`)**: `IsFlashbackDecomp s T ↔ T = decompose s`. -/
theorem isFlashbackDecomp_iff {α : Type*} [DecidableEq α] {s : List α}
    {T : List (BilateralToken (SentinelChar α))} :
    IsFlashbackDecomp s T ↔ T = decompose s :=
  isPeelDecomp_iff

/-- **Theorem 4.3 (Uniqueness, existential form, `thm:uniqueness`)**: there is a unique
bilateral token sequence consistent with the Flashback decomposition rules for `s`. -/
theorem existsUnique_isFlashbackDecomp {α : Type*} [DecidableEq α] (s : List α) :
    ∃! T, IsFlashbackDecomp s T :=
  ⟨decompose s, isFlashbackDecomp_iff.mpr rfl, fun _ h => isFlashbackDecomp_iff.mp h⟩

end Uniqueness

/-! ### Proposition 4.4: Nested Spans (`prop:nesting`) -/

section Nesting

variable {β : Type*} [DecidableEq β]

/-- Every span emitted by `activeSpansAux w lo hi hhi` satisfies `lo < hi ≤ w.length`. -/
theorem activeSpansAux_valid (w : List β) (lo hi : ℕ) (hhi : hi ≤ w.length) :
    ∀ sp ∈ activeSpansAux w lo hi hhi, sp.lo < sp.hi ∧ sp.hi ≤ w.length := by
  induction hd : hi - lo using Nat.strong_induction_on generalizing lo hi with
  | ind d ih =>
    intro sp hsp
    by_cases hge : hi ≤ lo
    · rw [activeSpansAux_of_ge w hhi hge] at hsp
      simp at hsp
    · have hsub_len : (slice w lo hi).length = hi - lo := length_slice w hhi
      have hsub_ne : slice w lo hi ≠ [] := by
        intro h; rw [h] at hsub_len; simp at hsub_len; omega
      by_cases hℓ : leadingRunLen (slice w lo hi) = hi - lo
      · rw [activeSpansAux_of_single w hhi (by omega) hℓ, List.mem_singleton] at hsp
        subst hsp
        exact ⟨by dsimp; omega, hhi⟩
      · by_cases hmid : lo + leadingRunLen (slice w lo hi) ≥ hi - trailingRunLen (slice w lo hi)
        · rw [activeSpansAux_of_two w hhi (by omega) hℓ hmid, List.mem_singleton] at hsp
          subst hsp
          exact ⟨by dsimp; omega, hhi⟩
        · rw [activeSpansAux_of_step w hhi (by omega) hℓ (by omega), List.mem_cons] at hsp
          rcases hsp with rfl | htail
          · exact ⟨by dsimp; omega, hhi⟩
          · have hpos := leadingRunLen_pos hsub_ne
            exact ih _ (by omega) (lo + leadingRunLen (slice w lo hi))
              (hi - trailingRunLen (slice w lo hi)) (by omega) rfl sp htail

/-- Head span of `activeSpansAux` on a non-empty window `[lo, hi)` is `⟨lo, hi⟩`. -/
private theorem activeSpansAux_head (w : List β) {lo hi : ℕ} (hhi : hi ≤ w.length)
    (hlt : lo < hi) :
    ∃ rest, activeSpansAux w lo hi hhi = ⟨lo, hi⟩ :: rest := by
  by_cases hℓ : leadingRunLen (slice w lo hi) = hi - lo
  · exact ⟨[], activeSpansAux_of_single w hhi hlt hℓ⟩
  · by_cases hmid : lo + leadingRunLen (slice w lo hi) ≥ hi - trailingRunLen (slice w lo hi)
    · exact ⟨[], activeSpansAux_of_two w hhi hlt hℓ hmid⟩
    · exact ⟨_, activeSpansAux_of_step w hhi hlt hℓ (by omega)⟩

/-- Exact adjacent step transition for `activeSpansAux`: consecutive spans `sp_d`, `sp_{d+1}`
satisfy `sp_{d+1}.lo = sp_d.lo + ℓ_d`, `sp_{d+1}.hi = sp_d.hi - b_d`, with `ℓ_d ≥ 1` and
`b_d ≥ 1`, hence `sp_d.lo < sp_{d+1}.lo < sp_{d+1}.hi < sp_d.hi`. -/
theorem activeSpansAux_adj_step (w : List β) (lo hi : ℕ) (hhi : hi ≤ w.length)
    (d : ℕ) (hd : d + 1 < (activeSpansAux w lo hi hhi).length) :
    let sp0 := (activeSpansAux w lo hi hhi)[d]'(Nat.lt_of_succ_lt hd)
    let sp1 := (activeSpansAux w lo hi hhi)[d + 1]'hd
    sp1.lo = sp0.lo + leadingRunLen (slice w sp0.lo sp0.hi) ∧
    sp1.hi = sp0.hi - trailingRunLen (slice w sp0.lo sp0.hi) ∧
    sp0.lo < sp1.lo ∧ sp1.lo < sp1.hi ∧ sp1.hi < sp0.hi := by
  induction hdiff : hi - lo using Nat.strong_induction_on generalizing lo hi d with
  | ind m ih =>
    by_cases hge : hi ≤ lo
    · exfalso
      rw [activeSpansAux_of_ge w hhi hge] at hd
      simp at hd
    · have hsub_len : (slice w lo hi).length = hi - lo := length_slice w hhi
      have hsub_ne : slice w lo hi ≠ [] := by
        intro h; rw [h] at hsub_len; simp at hsub_len; omega
      by_cases hℓ : leadingRunLen (slice w lo hi) = hi - lo
      · exfalso
        rw [activeSpansAux_of_single w hhi (by omega) hℓ] at hd
        simp at hd
      · by_cases hmid : lo + leadingRunLen (slice w lo hi) ≥ hi - trailingRunLen (slice w lo hi)
        · exfalso
          rw [activeSpansAux_of_two w hhi (by omega) hℓ hmid] at hd
          simp at hd
        · have hposL := leadingRunLen_pos hsub_ne
          have hposR := trailingRunLen_pos hsub_ne
          have hunfold := activeSpansAux_of_step w hhi (by omega) hℓ (by omega)
          cases d with
          | zero =>
            obtain ⟨rest, hrest⟩ := activeSpansAux_head w
              (lo := lo + leadingRunLen (slice w lo hi))
              (hi := hi - trailingRunLen (slice w lo hi)) (by omega) (by omega)
            simp only [hunfold, hrest, List.getElem_cons_zero, List.getElem_cons_succ]
            exact ⟨trivial, trivial, by omega, by omega, by omega⟩
          | succ d' =>
            have hd' : d' + 1 < (activeSpansAux w (lo + leadingRunLen (slice w lo hi))
                (hi - trailingRunLen (slice w lo hi)) (by omega)).length := by
              rw [hunfold, List.length_cons] at hd
              omega
            have hrec := ih _ (by omega) (lo + leadingRunLen (slice w lo hi))
              (hi - trailingRunLen (slice w lo hi)) (by omega) d' hd' rfl
            simpa only [hunfold, List.getElem_cons_succ] using hrec

/-- **Proposition 4.4 (Nested spans — endpoint recurrences, `prop:nesting`)**:
consecutive active spans of `Flashback-Decompose(s)` satisfy `lo_{d+1} = lo_d + ℓ_d` and
`hi_{d+1} = hi_d - b_d` (`r_d`), with strict shrinkage on both ends. -/
theorem activeSpans_adj_step {α : Type*} [DecidableEq α] (s : List α) (d : ℕ)
    (hd : d + 1 < (activeSpans s).length) :
    let sp0 := (activeSpans s)[d]'(Nat.lt_of_succ_lt hd)
    let sp1 := (activeSpans s)[d + 1]'hd
    sp1.lo = sp0.lo + leadingRunLen (slice (sentinelWrap s) sp0.lo sp0.hi) ∧
    sp1.hi = sp0.hi - trailingRunLen (slice (sentinelWrap s) sp0.lo sp0.hi) ∧
    sp0.lo < sp1.lo ∧ sp1.lo < sp1.hi ∧ sp1.hi < sp0.hi := by
  simp only [activeSpans_eq] at hd ⊢
  exact activeSpansAux_adj_step (sentinelWrap s) 0 (sentinelWrap s).length (Nat.le_refl _) d hd

/-- **Proposition 4.4 (Nested spans — strict chain of half-open intervals, `prop:nesting`)**:
the half-open index sets `Finset.Ico sp_d.lo sp_d.hi` form a strictly decreasing chain:
for `d₁ < d₂ < (activeSpans s).length`, `[lo_{d₂}, hi_{d₂}) ⊂ [lo_{d₁}, hi_{d₁})`. -/
theorem activeSpans_strictAnti_Ico {α : Type*} [DecidableEq α] (s : List α)
    {d₁ d₂ : ℕ} (h12 : d₁ < d₂) (h2 : d₂ < (activeSpans s).length) :
    Finset.Ico ((activeSpans s)[d₂]'h2).lo ((activeSpans s)[d₂]'h2).hi ⊂
      Finset.Ico ((activeSpans s)[d₁]'(Nat.lt_trans h12 h2)).lo
        ((activeSpans s)[d₁]'(Nat.lt_trans h12 h2)).hi := by
  induction d₂ with
  | zero => omega
  | succ k ih =>
    have hstep := activeSpans_adj_step s k h2
    have hsub_step :
        Finset.Ico ((activeSpans s)[k + 1]'h2).lo ((activeSpans s)[k + 1]'h2).hi ⊂
          Finset.Ico ((activeSpans s)[k]'(Nat.lt_of_succ_lt h2)).lo
            ((activeSpans s)[k]'(Nat.lt_of_succ_lt h2)).hi := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨?_, ?_⟩
      · intro x hx
        rw [Finset.mem_Ico] at hx ⊢
        omega
      · intro heq
        have hmem : ((activeSpans s)[k]'(Nat.lt_of_succ_lt h2)).lo ∈
            Finset.Ico ((activeSpans s)[k]'(Nat.lt_of_succ_lt h2)).lo
              ((activeSpans s)[k]'(Nat.lt_of_succ_lt h2)).hi := by
          rw [Finset.mem_Ico]
          omega
        rw [← heq, Finset.mem_Ico] at hmem
        omega
    by_cases heq : d₁ = k
    · subst heq
      exact hsub_step
    · have hlt : d₁ < k := by omega
      exact hsub_step.trans (ih hlt (Nat.lt_of_succ_lt h2))

/-- The number of active spans equals the number of tokens emitted by `decompose s`. -/
theorem length_activeSpans {α : Type*} [DecidableEq α] (s : List α) :
    (activeSpans s).length = (decompose s).length := by
  rw [activeSpans_eq, length_activeSpansAux_eq_peelWindow, peelWindow_eq_peel,
    decompose_eq_peel_sentinelWrap, slice_zero_length]

end Nesting

/-! ### Proposition 4.5: Alphabet Partition and Total Symbol Length -/

section AlphabetPartition

variable {β : Type*} [DecidableEq β]

/-- The concatenated token symbol strings of `peel w` form a multiset partition of `w`. -/
theorem multiset_symbols_peel (w : List β) :
    ((peel w).flatMap BilateralToken.symbols : Multiset β) = (w : Multiset β) := by
  induction hlen : w.length using Nat.strong_induction_on generalizing w with
  | ind n ih =>
    by_cases hw : w = []
    · subst hw; simp
    · by_cases hℓ : leadingRunLen w = w.length
      · rw [peel_of_leadingRunLen_eq hw hℓ]
        simp
      · have hℓlt : leadingRunLen w < w.length :=
          Nat.lt_of_le_of_ne (leadingRunLen_le_length w) hℓ
        have hle := leadingRunLen_add_trailingRunLen_le hℓlt
        by_cases hsum : leadingRunLen w + trailingRunLen w = w.length
        · rw [peel_of_two_runs hℓlt hsum]
          simp
        · have hlt3 : leadingRunLen w + trailingRunLen w < w.length := by omega
          rw [peel_of_three_or_more_runs hlt3]
          set mid := (w.drop (leadingRunLen w)).take
            (w.length - leadingRunLen w - trailingRunLen w) with hmid_def
          have hmid_lt : mid.length < n := by
            have hpos := leadingRunLen_pos hw
            simp only [hmid_def, List.length_take, List.length_drop]
            omega
          have hrec := ih mid.length hmid_lt mid rfl
          have hsplit := take_append_middle_append_drop hℓlt
          rw [← hmid_def] at hsplit
          simp only [List.flatMap_cons, ← Multiset.coe_add]
          rw [hrec]
          conv_rhs => rw [← hsplit]
          simp only [← Multiset.coe_add]
          ac_rfl

/-- **Proposition 4.5 (Alphabet partition, `thm:alphabet`)**:
the token symbol strings of `decompose s` form a multiset partition of `ŝ`. -/
theorem multiset_symbols_decompose {α : Type*} [DecidableEq α] (s : List α) :
    ((decompose s).flatMap BilateralToken.symbols : Multiset (SentinelChar α)) =
      (sentinelWrap s : Multiset (SentinelChar α)) :=
  multiset_symbols_peel (sentinelWrap s)

/-- Multiset-sum form of Proposition 4.5 (`thm:alphabet`):
`∑_{d=0}^{k-1} (σ_d : Multiset _) = (ŝ : Multiset _)`. -/
theorem sum_multiset_symbols_decompose {α : Type*} [DecidableEq α] (s : List α) :
    ((decompose s).map fun τ => Multiset.ofList τ.symbols).sum =
      Multiset.ofList (sentinelWrap s) := by
  have hflat : ∀ (L : List (List (SentinelChar α))),
      (L.map Multiset.ofList).sum = Multiset.ofList L.flatten := by
    intro L
    induction L with
    | nil => rfl
    | cons l rest ih =>
      simp only [List.map_cons, List.sum_cons, List.flatten_cons, ih, Multiset.coe_add]
  have h1 := hflat ((decompose s).map BilateralToken.symbols)
  rw [List.map_map, ← List.flatMap_def] at h1
  exact h1.trans (multiset_symbols_decompose s)

/-- Total symbol length across all tokens of `peel w` equals `w.length`. -/
theorem sum_length_symbols_peel (w : List β) :
    ((peel w).map fun τ => τ.symbols.length).sum = w.length := by
  have h := congrArg Multiset.card (multiset_symbols_peel w)
  simpa [List.length_flatMap] using h

/-- **Proposition 4.5 (Total symbol length, `cor:total_symbol_length`)**:
`∑_{d=0}^{k-1} |σ_d| = |s| + 2`. -/
theorem sum_length_symbols_decompose {α : Type*} [DecidableEq α] (s : List α) :
    ((decompose s).map fun τ => τ.symbols.length).sum = s.length + 2 := by
  rw [decompose_eq_peel_sentinelWrap, sum_length_symbols_peel, length_sentinelWrap]

end AlphabetPartition

/-! ### Proposition 4.6: Sentinel and Terminal Tokens (`prop:sentinel`, `lem:terminal`) -/

section SentinelAndTerminal

variable {β : Type*} [DecidableEq β]

/-- Every token emitted by `peel w` has a non-empty symbol string. -/
theorem symbols_ne_nil_of_mem_peel {w : List β} {τ : BilateralToken β}
    (hτ : τ ∈ peel w) : τ.symbols ≠ [] := by
  induction hlen : w.length using Nat.strong_induction_on generalizing w with
  | ind n ih =>
    by_cases hw : w = []
    · subst hw; simp at hτ
    · by_cases hℓ : leadingRunLen w = w.length
      · rw [peel_of_leadingRunLen_eq hw hℓ, List.mem_singleton] at hτ
        subst hτ; exact hw
      · have hℓlt : leadingRunLen w < w.length :=
          Nat.lt_of_le_of_ne (leadingRunLen_le_length w) hℓ
        have hle := leadingRunLen_add_trailingRunLen_le hℓlt
        by_cases hsum : leadingRunLen w + trailingRunLen w = w.length
        · rw [peel_of_two_runs hℓlt hsum, List.mem_singleton] at hτ
          subst hτ; exact hw
        · have hlt3 : leadingRunLen w + trailingRunLen w < w.length := by omega
          rw [peel_of_three_or_more_runs hlt3, List.mem_cons] at hτ
          rcases hτ with rfl | htail
          · intro hemp
            have hl := congrArg List.length hemp
            have hpos := leadingRunLen_pos hw
            simp only [List.length_append, List.length_take, List.length_drop,
              List.length_nil] at hl
            omega
          · have hmid_lt :
                ((w.drop (leadingRunLen w)).take
                  (w.length - leadingRunLen w - trailingRunLen w)).length < n := by
              have hpos := leadingRunLen_pos hw
              simp only [List.length_take, List.length_drop]
              omega
            exact ih _ hmid_lt htail rfl

/-- Every token emitted by `decompose s` has a non-empty symbol string (`σ_d ∈ (Σ ∪ {@,$})^+`). -/
theorem symbols_ne_nil_of_mem_decompose {α : Type*} [DecidableEq α] {s : List α}
    {τ : BilateralToken (SentinelChar α)} (hτ : τ ∈ decompose s) : τ.symbols ≠ [] :=
  symbols_ne_nil_of_mem_peel hτ

/-- Every token emitted by `peel w` satisfies `τ.split ≤ τ.symbols.length`. -/
theorem split_le_symbols_length_of_mem_peel {w : List β} {τ : BilateralToken β}
    (hτ : τ ∈ peel w) : τ.split ≤ τ.symbols.length := by
  induction hlen : w.length using Nat.strong_induction_on generalizing w with
  | ind n ih =>
    by_cases hw : w = []
    · subst hw; simp at hτ
    · by_cases hℓ : leadingRunLen w = w.length
      · rw [peel_of_leadingRunLen_eq hw hℓ, List.mem_singleton] at hτ
        subst hτ; simp
      · have hℓlt : leadingRunLen w < w.length :=
          Nat.lt_of_le_of_ne (leadingRunLen_le_length w) hℓ
        have hle := leadingRunLen_add_trailingRunLen_le hℓlt
        by_cases hsum : leadingRunLen w + trailingRunLen w = w.length
        · rw [peel_of_two_runs hℓlt hsum, List.mem_singleton] at hτ
          subst hτ; simp
        · have hlt3 : leadingRunLen w + trailingRunLen w < w.length := by omega
          rw [peel_of_three_or_more_runs hlt3, List.mem_cons] at hτ
          rcases hτ with rfl | htail
          · simp only [List.length_append, List.length_take, List.length_drop]
            omega
          · have hmid_lt :
                ((w.drop (leadingRunLen w)).take
                  (w.length - leadingRunLen w - trailingRunLen w)).length < n := by
              have hpos := leadingRunLen_pos hw
              simp only [List.length_take, List.length_drop]
              omega
            exact ih _ hmid_lt htail rfl

/-- In `peel w`, a token at index `i` is terminal (`split = 0`) if and only if `i` is the last
index (`i = (peel w).length - 1`). -/
theorem isTerminal_iff_last_peel (w : List β) {i : ℕ} (hi : i < (peel w).length) :
    ((peel w)[i]'hi).isTerminal ↔ i = (peel w).length - 1 := by
  induction hlen : w.length using Nat.strong_induction_on generalizing w i with
  | ind n ih =>
    by_cases hw : w = []
    · subst hw; simp at hi
    · by_cases hℓ : leadingRunLen w = w.length
      · simp only [peel_of_leadingRunLen_eq hw hℓ] at hi ⊢
        have hi0 : i = 0 := by simp at hi; omega
        subst hi0
        simp [BilateralToken.isTerminal_iff_split_eq_zero]
      · have hℓlt : leadingRunLen w < w.length :=
          Nat.lt_of_le_of_ne (leadingRunLen_le_length w) hℓ
        have hle := leadingRunLen_add_trailingRunLen_le hℓlt
        by_cases hsum : leadingRunLen w + trailingRunLen w = w.length
        · simp only [peel_of_two_runs hℓlt hsum] at hi ⊢
          have hi0 : i = 0 := by simp at hi; omega
          subst hi0
          simp [BilateralToken.isTerminal_iff_split_eq_zero]
        · have hlt3 : leadingRunLen w + trailingRunLen w < w.length := by omega
          set mid := (w.drop (leadingRunLen w)).take
            (w.length - leadingRunLen w - trailingRunLen w) with hmid_def
          have hmid_ne : mid ≠ [] := by
            intro h
            have hl := congrArg List.length h
            simp only [hmid_def, List.length_take, List.length_drop, List.length_nil] at hl
            omega
          have hpeel_pos : 0 < (peel mid).length :=
            List.length_pos_of_ne_nil (peel_ne_nil hmid_ne)
          have hpos := leadingRunLen_pos hw
          have hpeel_eq : peel w =
              ⟨w.take (leadingRunLen w) ++ w.drop (w.length - trailingRunLen w),
                leadingRunLen w⟩ :: peel mid := by
            rw [hmid_def]
            exact peel_of_three_or_more_runs hlt3
          simp only [hpeel_eq] at hi ⊢
          cases i with
          | zero =>
            simp only [List.getElem_cons_zero, BilateralToken.isTerminal_iff_split_eq_zero,
              List.length_cons]
            constructor
            · intro h0; omega
            · intro h0; omega
          | succ j =>
            have hj : j < (peel mid).length := by
              simp only [List.length_cons] at hi; omega
            have hmid_lt : mid.length < n := by
              simp only [hmid_def, List.length_take, List.length_drop]
              omega
            have hrec := ih mid.length hmid_lt mid hj rfl
            simp only [List.getElem_cons_succ, List.length_cons]
            rw [hrec]
            omega

/-- **Proposition 4.6 (Sentinel token, `prop:sentinel`)**: for `|s| ≥ 1`, the first token of
`decompose s` is `τ_0 = (@$, 1)` (non-terminal with split position `1`). -/
theorem decompose_first_of_ne_nil {α : Type*} [DecidableEq α] {s : List α} (hs : s ≠ []) :
    (decompose s)[0]'(List.length_pos_of_ne_nil (decompose_ne_nil s)) =
      BilateralToken.sentinelNonTerminal ∧
    ¬ ((decompose s)[0]'(List.length_pos_of_ne_nil (decompose_ne_nil s))).isTerminal := by
  simp [decompose_of_ne_nil hs]

/-- **Proposition 4.6 (Terminal token position, `lem:terminal`)**: a terminal token (`p = 0`)
appears in `T = decompose s` if and only if it is the last element of `T`. -/
theorem isTerminal_iff_last_decompose {α : Type*} [DecidableEq α] (s : List α) {i : ℕ}
    (hi : i < (decompose s).length) :
    ((decompose s)[i]'hi).isTerminal ↔ i = (decompose s).length - 1 :=
  isTerminal_iff_last_peel (sentinelWrap s) hi

end SentinelAndTerminal

end Papers.arxiv_2604_26190

end
