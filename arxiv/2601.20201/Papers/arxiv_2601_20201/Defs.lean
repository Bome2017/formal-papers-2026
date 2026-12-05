module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaimei Huang, Yongzhou Wen, Sherry H. F.
   Yan, "Further refinements of Euler-Mahonian statistics for multipermutations",
   arXiv:2601.20201 (v1), https://arxiv.org/abs/2601.20201. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.Standardization
public import PaperLib.Combinatorics.Enumerative.Mahonian.Basic

/-!
# Refinements of Euler-Mahonian and Denert Statistics for Multipermutations: Foundations

Foundational definitions, canonical permutation bridges, small-alphabet collapses, and concrete
evaluations for multipermutations on $M = \{1^{k_1}, 2^{k_2}, \dots, n^{k_n}\}$:

1. **Multisets and multipermutations ($\mathfrak{S}_M$, $\mathfrak{S}_n$)**:
   `multSum`, `sortedWord`, `multiPerms`, `initMults`, `lastMult`, `permWords`, `permToWord`, and
   the computable equivalence `permEquivPermWords : Equiv.Perm (Fin n) ≃ permWords n`.
2. **Classical and $(g, \ell)$-refined descent, major, and inversion statistics**:
   `desSet`, `des`, `maj`, `invSet`, `inv`, `imvSet`, `imv`, `gDesSet`, `gInvSet`, `gDes`, `gMaj`,
   specializations (`rDes`, `rMaj`, `desLevel`, `majLevel`), and `gDesSetTruncated` with explicit
   counterexample witnesses comparing the index range $[m - 1]$ against $[n - 1]$.
3. **Excedance and Denert statistics and $(g, \ell)$-refinements**:
   `extractSubword_eq_map_filter_finRange`, `excpFinSet`, `excpSet`, `nexcpSet`, `exc`, `excWord`,
   `nexcWord`, `den`, `gExcpFinSet`, `gExcpSet`, `gNexcpSet`, `gExcWord`, `gNexcWord`,
   `denGapCount`, `gDen`, `gExc`, specializations (`rDen`, `rExc`, `denLevel`, `excLevel`),
   permutation bridges, small-$n$ base-case collapses, and worked Section 1 evaluations.

## Main declarations

- `Papers.arxiv_2601_20201.sortedWord`, `Papers.arxiv_2601_20201.multiPerms`,
  `Papers.arxiv_2601_20201.permWords`, `Papers.arxiv_2601_20201.permToWord`,
  `Papers.arxiv_2601_20201.permEquivPermWords`: multiset multipermutations and $1$-indexed
  permutation words.
- `Papers.arxiv_2601_20201.des`, `Papers.arxiv_2601_20201.maj`,
  `Papers.arxiv_2601_20201.inv`, `Papers.arxiv_2601_20201.imv`,
  `Papers.arxiv_2601_20201.gDes`, `Papers.arxiv_2601_20201.gMaj`: classical and $(g, \ell)$-gap
  descent, major, inversion, and weak inversion statistics.
- `Papers.arxiv_2601_20201.extractSubword_eq_map_filter_finRange`,
  `Papers.arxiv_2601_20201.exc`, `Papers.arxiv_2601_20201.den`,
  `Papers.arxiv_2601_20201.denGapCount`, `Papers.arxiv_2601_20201.gDen`,
  `Papers.arxiv_2601_20201.gExc`: filter-map subword characterization, Han's excedance and Denert
  statistics, and their $(g, \ell)$-gap refinements.
- `Papers.arxiv_2601_20201.gDen_eq_of_mem_permWords`,
  `Papers.arxiv_2601_20201.gDen_eq_inv_of_lt`, `Papers.arxiv_2601_20201.gMaj_eq_inv_of_lt`,
  `Papers.arxiv_2601_20201.example_word_4121155325`,
  `Papers.arxiv_2601_20201.example_word_4231156125`: permutation specialization, small-$n$
  collapses, and Section 1 worked examples.

## Source correspondence

Source: `den1.31.tex` (`arXiv:2601.20201v1`), Section 1 (lines
205–382) and base-case observations in Section 2 (lines 616, 640, 675):
- Section 1, lines 206–265: `multSum`, `sortedWord`,
  `multiPerms`, `permWords`, `desSet`, `des`, `maj`, `invSet`, `inv`, `imvSet`, `imv`, `gDesSet`,
  `gInvSet`, `gDes`, `gMaj`, `rDes`, `rMaj`, `desLevel`, `majLevel`.
- Section 1, lines 268–382 (`\label{den}`, Remark 1.4): `excpFinSet`,
  `excpSet`, `nexcpSet`, `exc`, `excWord`, `nexcWord`, `den`, `gExcpFinSet`, `gExcpSet`,
  `gNexcpSet`, `gExcWord`, `gNexcWord`, `denGapCount`, `gDen`, `gExc`, `rDen`, `rExc`, `denLevel`,
  `excLevel`, `gDen_eq_of_mem_permWords`, `gExc_permToWord`, `example_word_4121155325`,
  `example_word_4231156125`.
- Section 2, lines 616, 640, 675: `gExcpFinSet_eq_empty_of_lt`, `gExcpSet_eq_empty_of_lt`,
  `gDen_eq_inv_of_lt`, `gDesSet_eq_empty_of_lt`, `gDes_eq_zero_of_lt`, `gExc_eq_zero_of_lt`,
  `gInvSet_eq_invSet_of_lt`, `gMaj_eq_inv_of_lt`.

## Formalization Notes

- **Typographical range `[n - 1]` vs. `[m - 1]` in the displayed definition of $g\mathrm{Des}_\ell$
  (`den1.31.tex`, Section 1, line 232, `arXiv:2601.20201v1`)**: For a multipermutation
  $w = \alpha_1 \dots \alpha_m \in \mathfrak{S}_M$ of total length $m = k_1 + \dots + k_n$, line
  232 writes $g\mathrm{Des}_\ell(w) = \{i \in [n - 1] \mid \alpha_i \ge \alpha_{i + 1} + g,\
  \alpha_{i + 1} \ge \ell\}$ instead of $i \in [m - 1]$ (as in $\mathrm{Des}(w)$ on line 212 and in
  the paper's own worked example $w = 4121155325$ on line 242, where $n = 5$, $m = 10$, and
  $2\mathrm{Des}_3(w) = \{7\}$). Using $[n - 1]$ (`gDesSetTruncated`) fails both the specialization
  $1\mathrm{des}_1(w) = \mathrm{des}(w)$ (line 251) and equidistribution with $\mathrm{exc}$ on
  $M = \{1, 2^2, 3^2\}$ (`card_gDesSetTruncated_ne_des_witness`,
  `sum_gDesSetTruncated_ne_sum_exc_witness`), whereas indexing over $[m - 1]$ (`gDesSet`) satisfies
  `gDes_one_one` and `gMaj_one_one`.
-/

@[expose] public section

namespace Papers.arxiv_2601_20201

/-! ### 1. Multisets and Multipermutations (`\mathfrak{S}_M`, `\mathfrak{S}_n`) -/

section Multipermutations

/-- Total multiplicity $m = \sum_{i = 1}^n k_i$ of a multiset $M = \{1^{k_1}, \dots, n^{k_n}\}$. -/
def multSum {n : ℕ} (k : Fin n → ℕ) : ℕ := ∑ i : Fin n, k i

theorem multSum_def {n : ℕ} (k : Fin n → ℕ) : multSum k = ∑ i : Fin n, k i := rfl

@[simp, grind =]
theorem multSum_zero (k : Fin 0 → ℕ) : multSum k = 0 := by simp [multSum]

@[simp, grind =]
theorem multSum_snoc {n₀ : ℕ} (k' : Fin n₀ → ℕ) (a : ℕ) :
    multSum (Fin.snoc k' a) = multSum k' + a := by
  simp [multSum, Fin.sum_univ_castSucc]

@[simp, grind =]
theorem sum_ofFn_eq_multSum {n : ℕ} (k : Fin n → ℕ) : (List.ofFn k).sum = multSum k := by
  induction n with
  | zero => simp
  | succ n₀ ih =>
    rw [List.ofFn_succ, List.sum_cons, ih (fun i ↦ k i.succ), multSum_def, multSum_def,
      Fin.sum_univ_succ]

/-- Weakly increasing rearrangement $\overline{w} = 1^{k_1} 2^{k_2} \dots n^{k_n}$ of the multiset
with multiplicities `k : Fin n → ℕ`. -/
def sortedWord {n : ℕ} (k : Fin n → ℕ) : List ℕ :=
  (List.finRange n).flatMap fun i ↦ List.replicate (k i) ((i : ℕ) + 1)

theorem sortedWord_def {n : ℕ} (k : Fin n → ℕ) :
    sortedWord k = (List.finRange n).flatMap fun i ↦ List.replicate (k i) ((i : ℕ) + 1) := rfl

@[simp, grind =]
theorem sortedWord_zero (k : Fin 0 → ℕ) : sortedWord k = [] := by simp [sortedWord]

@[simp, grind =]
theorem sortedWord_snoc {n₀ : ℕ} (k' : Fin n₀ → ℕ) (a : ℕ) :
    sortedWord (Fin.snoc k' a) = sortedWord k' ++ List.replicate a (n₀ + 1) := by
  rw [sortedWord_def, List.finRange_succ_last, List.flatMap_append, List.flatMap_map]
  simp [sortedWord_def]

@[grind =]
theorem sortedWord_snoc_zero {n₀ : ℕ} (k' : Fin n₀ → ℕ) :
    sortedWord (Fin.snoc k' 0) = sortedWord k' := by
  simp [sortedWord_snoc]

@[simp, grind =]
theorem length_sortedWord {n : ℕ} (k : Fin n → ℕ) : (sortedWord k).length = multSum k := by
  induction n with
  | zero => simp
  | succ n₀ ih =>
    rw [← Fin.snoc_init_self k, sortedWord_snoc, multSum_snoc, List.length_append, ih,
      List.length_replicate]

/-- Every letter in `sortedWord k` lies in `[1, n]`. -/
theorem mem_sortedWord_bounds {n : ℕ} {k : Fin n → ℕ} {c : ℕ} (hc : c ∈ sortedWord k) :
    1 ≤ c ∧ c ≤ n := by
  rw [sortedWord_def, List.mem_flatMap] at hc; obtain ⟨i, _, hi⟩ := hc
  rcases List.mem_replicate.mp hi with ⟨_, rfl⟩
  exact ⟨Nat.succ_pos _, i.isLt⟩

/-- The canonical multiset word `sortedWord k` is weakly increasing (`Pairwise (· ≤ ·)`). -/
theorem pairwise_le_sortedWord {n : ℕ} (k : Fin n → ℕ) : (sortedWord k).Pairwise (· ≤ ·) := by
  induction n with
  | zero => simp
  | succ n₀ ih =>
    rw [← Fin.snoc_init_self k, sortedWord_snoc, List.pairwise_append]
    refine ⟨ih _, List.pairwise_replicate.mpr (Or.inr le_rfl), fun x hx y hy ↦ ?_⟩
    have hx_le := (mem_sortedWord_bounds hx).2; have hy_eq := (List.mem_replicate.mp hy).2; omega

@[simp, grind =]
theorem lexNormalForm_sortedWord {n : ℕ} (k : Fin n → ℕ) :
    (sortedWord k).lexNormalForm = sortedWord k :=
  List.lexNormalForm_eq_self_iff.mpr (pairwise_le_sortedWord k)

@[simp, grind =]
theorem count_sortedWord {n : ℕ} (k : Fin n → ℕ) (c : ℕ) :
    (sortedWord k).count c = if h : 1 ≤ c ∧ c ≤ n then k ⟨c - 1, by omega⟩ else 0 := by
  induction n with
  | zero =>
    rw [sortedWord_zero, List.count_nil, dite_eq_right (by omega : ¬ (1 ≤ c ∧ c ≤ 0))]
  | succ n₀ ih =>
    rw [← Fin.snoc_init_self k, sortedWord_snoc, List.count_append, ih, List.count_replicate]
    by_cases hc_top : c = n₀ + 1
    · subst hc_top
      rw [dite_eq_right (by omega : ¬ (1 ≤ n₀ + 1 ∧ n₀ + 1 ≤ n₀)),
        dite_eq_left (⟨by omega, le_rfl⟩ : 1 ≤ n₀ + 1 ∧ n₀ + 1 ≤ n₀ + 1)]
      simp only [beq_self_eq_true, ite_true, zero_add, Fin.snoc_init_self]; congr 1
    · rw [beq_false_of_ne (Ne.symm hc_top), ite_eq_right Bool.false_ne_true, add_zero]
      by_cases hc : 1 ≤ c ∧ c ≤ n₀
      · rw [dite_eq_left hc, dite_eq_left ⟨hc.1, hc.2.trans (Nat.le_succ n₀)⟩,
          Fin.snoc_init_self]; rfl
      · rw [dite_eq_right hc, dite_eq_right (by omega : ¬ (1 ≤ c ∧ c ≤ n₀ + 1))]

@[grind =]
theorem count_sortedWord_succ {n : ℕ} (k : Fin n → ℕ) (i : Fin n) :
    (sortedWord k).count ((i : ℕ) + 1) = k i := by
  rw [count_sortedWord, dite_eq_left ⟨Nat.succ_pos _, i.isLt⟩]; congr 1

/-- The finite set $\mathfrak{S}_M$ of all multipermutations on the multiset with multiplicities
`k : Fin n → ℕ`. -/
def multiPerms {n : ℕ} (k : Fin n → ℕ) : Finset (List ℕ) :=
  (sortedWord k).permutations.toFinset

theorem multiPerms_def {n : ℕ} (k : Fin n → ℕ) :
    multiPerms k = (sortedWord k).permutations.toFinset := rfl

@[simp, grind =]
theorem mem_multiPerms_iff {n : ℕ} {k : Fin n → ℕ} {w : List ℕ} :
    w ∈ multiPerms k ↔ w.Perm (sortedWord k) := by
  simp [multiPerms, List.mem_permutations]

/-- Multiplicity characterization of membership in `multiPerms k`. -/
theorem mem_multiPerms_iff_count {n : ℕ} {k : Fin n → ℕ} {w : List ℕ} :
    w ∈ multiPerms k ↔
      (∀ i : Fin n, w.count ((i : ℕ) + 1) = k i) ∧ ∀ c ∈ w, 1 ≤ c ∧ c ≤ n := by
  rw [mem_multiPerms_iff, List.perm_iff_count]
  refine ⟨fun h ↦ ⟨fun i ↦ (h ((i : ℕ) + 1)).trans (count_sortedWord_succ k i), fun c hc ↦ ?_⟩,
    fun ⟨hcnt, hbnd⟩ c ↦ ?_⟩
  · exact mem_sortedWord_bounds (List.count_pos_iff.mp (h c ▸ List.count_pos_iff.mpr hc))
  · rw [count_sortedWord]; split_ifs with hc
    · simpa [Nat.sub_add_cancel hc.1] using hcnt ⟨c - 1, by omega⟩
    · exact List.count_eq_zero.mpr fun hmem ↦ hc (hbnd c hmem)

theorem count_of_mem_multiPerms {n : ℕ} {k : Fin n → ℕ} {w : List ℕ} (hw : w ∈ multiPerms k)
    (c : ℕ) : w.count c = if h : 1 ≤ c ∧ c ≤ n then k ⟨c - 1, by omega⟩ else 0 :=
  ((mem_multiPerms_iff.mp hw).count_eq c).trans (count_sortedWord k c)

theorem count_succ_of_mem_multiPerms {n : ℕ} {k : Fin n → ℕ} {w : List ℕ}
    (hw : w ∈ multiPerms k) (i : Fin n) : w.count ((i : ℕ) + 1) = k i :=
  (mem_multiPerms_iff_count.mp hw).1 i

theorem length_of_mem_multiPerms {n : ℕ} {k : Fin n → ℕ} {w : List ℕ} (hw : w ∈ multiPerms k) :
    w.length = multSum k :=
  (mem_multiPerms_iff.mp hw).length_eq.trans (length_sortedWord k)

theorem lexNormalForm_of_mem_multiPerms {n : ℕ} {k : Fin n → ℕ} {w : List ℕ}
    (hw : w ∈ multiPerms k) : w.lexNormalForm = sortedWord k :=
  (List.lexNormalForm_eq_iff_perm.mpr (mem_multiPerms_iff.mp hw)).trans (lexNormalForm_sortedWord k)

theorem mem_of_mem_multiPerms {n : ℕ} {k : Fin n → ℕ} {w : List ℕ} (hw : w ∈ multiPerms k)
    {c : ℕ} (hc : c ∈ w) : 1 ≤ c ∧ c ≤ n :=
  (mem_multiPerms_iff_count.mp hw).2 c hc

theorem sortedWord_mem_multiPerms {n : ℕ} (k : Fin n → ℕ) : sortedWord k ∈ multiPerms k :=
  mem_multiPerms_iff.mpr (List.Perm.refl _)

/-- Every multiset `k : Fin n → ℕ` admits at least one multipermutation (`sortedWord k`). -/
theorem multiPerms_nonempty {n : ℕ} (k : Fin n → ℕ) : (multiPerms k).Nonempty :=
  ⟨sortedWord k, sortedWord_mem_multiPerms k⟩

/-- Multiplicity tuple `M' = M \setminus \{n^{k_n}\}` on the first `n - 1` letters. -/
def initMults {n : ℕ} (k : Fin n → ℕ) : Fin (n - 1) → ℕ := fun i ↦ k ⟨i.1, by omega⟩

theorem initMults_def {n : ℕ} (k : Fin n → ℕ) :
    initMults k = fun i : Fin (n - 1) ↦ k ⟨i.1, by omega⟩ := rfl

@[simp, grind =]
theorem initMults_apply {n : ℕ} (k : Fin n → ℕ) (i : Fin (n - 1)) :
    initMults k i = k ⟨i.1, by omega⟩ := rfl

/-- Multiplicity $k_n$ of the largest letter $n$ (or `0` when $n = 0$). -/
def lastMult {n : ℕ} (k : Fin n → ℕ) : ℕ :=
  if h : 1 ≤ n then k ⟨n - 1, by omega⟩ else 0

theorem lastMult_def {n : ℕ} (k : Fin n → ℕ) :
    lastMult k = if h : 1 ≤ n then k ⟨n - 1, by omega⟩ else 0 := rfl

@[simp, grind =]
theorem lastMult_zero (k : Fin 0 → ℕ) : lastMult k = 0 := rfl

theorem lastMult_of_one_le {n : ℕ} (k : Fin n → ℕ) (hn : 1 ≤ n) :
    lastMult k = k ⟨n - 1, by omega⟩ := dite_eq_left hn

@[simp, grind =]
theorem initMults_snoc {n₀ : ℕ} (k' : Fin n₀ → ℕ) (a : ℕ) :
    initMults (Fin.snoc k' a) = k' := by
  ext i
  have h : (⟨i.1, by omega⟩ : Fin (n₀ + 1)) = i.castSucc := rfl
  rw [initMults_apply, h]
  simp

@[simp, grind =]
theorem lastMult_snoc {n₀ : ℕ} (k' : Fin n₀ → ℕ) (a : ℕ) :
    lastMult (Fin.snoc k' a) = a := by
  rw [lastMult_of_one_le _ (Nat.succ_pos n₀)]
  have h : (⟨n₀ + 1 - 1, by omega⟩ : Fin (n₀ + 1)) = Fin.last n₀ := Fin.ext (by simp)
  rw [h]
  simp

@[simp, grind =]
theorem multSum_initMults_add_lastMult {n : ℕ} (k : Fin n → ℕ) :
    multSum (initMults k) + lastMult k = multSum k := by
  rcases n with _ | n₀
  · simp
  · rw [← Fin.snoc_init_self k, initMults_snoc, lastMult_snoc, multSum_snoc]

@[simp, grind =]
theorem multiPerms_snoc_zero {n₀ : ℕ} (k' : Fin n₀ → ℕ) :
    multiPerms (Fin.snoc k' 0) = multiPerms k' := by
  simp [multiPerms]

/-- Re-attaching `lastMult k` to `initMults k` recovers `sortedWord k` whenever `1 ≤ n`. -/
theorem sortedWord_snoc_initMults {n : ℕ} (k : Fin n → ℕ) (hn : 1 ≤ n) :
    sortedWord (Fin.snoc (initMults k) (lastMult k)) = sortedWord k := by
  obtain ⟨n₀, rfl⟩ : ∃ n₀, n = n₀ + 1 := ⟨n - 1, by omega⟩
  have hsnoc : Fin.snoc (initMults k) (lastMult k) = k := by
    rw [← Fin.snoc_init_self k, initMults_snoc, lastMult_snoc]
  rw [hsnoc]

/-- Re-attaching `lastMult k` to `initMults k` recovers `multiPerms k` whenever `1 ≤ n`. -/
theorem multiPerms_snoc_initMults {n : ℕ} (k : Fin n → ℕ) (hn : 1 ≤ n) :
    multiPerms (Fin.snoc (initMults k) (lastMult k)) = multiPerms k := by
  simp [multiPerms, sortedWord_snoc_initMults k hn]

/-- The finite set $\mathfrak{S}_n$ of duplicate-free permutation words on $\{1, \dots, n\}$. -/
def permWords (n : ℕ) : Finset (List ℕ) := multiPerms (fun _ : Fin n ↦ 1)

theorem permWords_def (n : ℕ) : permWords n = multiPerms (fun _ : Fin n ↦ 1) := rfl

theorem sortedWord_const_one (n : ℕ) :
    sortedWord (fun _ : Fin n ↦ 1) = (List.finRange n).map fun i : Fin n ↦ (i : ℕ) + 1 := by
  rw [sortedWord_def]
  have haux : ∀ l : List (Fin n),
      l.flatMap (fun i : Fin n ↦ List.replicate 1 ((i : ℕ) + 1)) =
        l.map fun i : Fin n ↦ (i : ℕ) + 1 := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.flatMap_cons, List.replicate_one, List.singleton_append, List.map_cons, ih]
  exact haux (List.finRange n)

@[simp, grind =]
theorem getElem_sortedWord_const_one (n i : ℕ)
    (hi : i < (sortedWord (fun _ : Fin n ↦ 1)).length) :
    (sortedWord (fun _ : Fin n ↦ 1))[i] = i + 1 := by
  simp [sortedWord_const_one]

/-- Every word in `permWords n` is duplicate-free (`List.Nodup`). -/
theorem nodup_of_mem_permWords {n : ℕ} {w : List ℕ} (hw : w ∈ permWords n) : w.Nodup := by
  have hperm := mem_multiPerms_iff.mp hw
  rw [sortedWord_const_one] at hperm
  exact hperm.nodup_iff.mpr
    ((List.nodup_finRange n).map fun i j hij ↦ Fin.ext (Nat.succ.inj hij))

theorem length_of_mem_permWords {n : ℕ} {w : List ℕ} (hw : w ∈ permWords n) : w.length = n := by
  simpa [permWords, multSum] using length_of_mem_multiPerms hw

/-- One-line $1$-indexed word $\pi_1 \pi_2 \dots \pi_n$ of a permutation $\pi \in \mathfrak{S}_n$.
-/
def permToWord {n : ℕ} (π : Equiv.Perm (Fin n)) : List ℕ :=
  List.ofFn fun i : Fin n ↦ (π i : ℕ) + 1

theorem permToWord_def {n : ℕ} (π : Equiv.Perm (Fin n)) :
    permToWord π = List.ofFn fun i : Fin n ↦ (π i : ℕ) + 1 := rfl

@[simp, grind =]
theorem length_permToWord {n : ℕ} (π : Equiv.Perm (Fin n)) : (permToWord π).length = n := by
  simp [permToWord]

@[simp, grind =]
theorem getElem_permToWord {n : ℕ} (π : Equiv.Perm (Fin n)) (i : ℕ)
    (hi : i < (permToWord π).length) :
    (permToWord π)[i] = (π ⟨i, by simpa using hi⟩ : ℕ) + 1 := by
  simp [permToWord]

theorem permToWord_eq_map_toWord {n : ℕ} (π : Equiv.Perm (Fin n)) :
    permToWord π = π.toWord.map fun j : Fin n ↦ (j : ℕ) + 1 := by
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  simp

theorem nodup_permToWord {n : ℕ} (π : Equiv.Perm (Fin n)) : (permToWord π).Nodup := by
  rw [permToWord_eq_map_toWord]
  exact π.nodup_toWord.map fun i j hij ↦ Fin.ext (Nat.succ.inj hij)

@[simp]
theorem permToWord_mem_permWords {n : ℕ} (π : Equiv.Perm (Fin n)) :
    permToWord π ∈ permWords n := by
  rw [permWords_def, mem_multiPerms_iff, sortedWord_const_one, permToWord_eq_map_toWord]
  exact π.perm_toWord_finRange.map _

@[simp, grind =]
theorem lexNormalForm_permToWord {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (permToWord π).lexNormalForm = sortedWord (fun _ : Fin n ↦ 1) :=
  lexNormalForm_of_mem_multiPerms (permToWord_mem_permWords π)

theorem permToWord_injective (n : ℕ) : Function.Injective (permToWord (n := n)) := by
  intro π₁ π₂ h
  ext i
  have hi : (i : ℕ) < (permToWord π₁).length := by simp
  have hget := List.getElem_of_eq h hi
  simp only [getElem_permToWord, Fin.eta] at hget
  omega

/-- Computable equivalence between `Equiv.Perm (Fin n)` and $1$-indexed permutation words
`permWords n`. -/
def permEquivPermWords (n : ℕ) : Equiv.Perm (Fin n) ≃ permWords n where
  toFun π := ⟨permToWord π, permToWord_mem_permWords π⟩
  invFun w :=
    let l : List (Fin n) := w.1.attach.map fun x ↦
      ⟨x.1 - 1, by
        have hb := mem_of_mem_multiPerms w.2 x.2
        omega⟩
    have hmap : l.map (fun j : Fin n ↦ (j : ℕ) + 1) = w.1 := by
      rw [List.map_map]
      conv_rhs => rw [← List.attach_map_subtype_val w.1]
      exact List.map_congr_left fun x _ ↦ Nat.sub_add_cancel (mem_of_mem_multiPerms w.2 x.2).1
    have hperm : l.Perm (List.finRange n) := by
      rw [List.perm_iff_count]
      intro i
      have hinj : Function.Injective (fun j : Fin n ↦ (j : ℕ) + 1) :=
        fun a b hab ↦ Fin.ext (Nat.succ.inj hab)
      have hc1 : (l.map fun j : Fin n ↦ (j : ℕ) + 1).count ((i : ℕ) + 1) = l.count i :=
        List.count_map_of_injective l _ hinj i
      have hc2 : ((List.finRange n).map fun j : Fin n ↦ (j : ℕ) + 1).count ((i : ℕ) + 1) =
          (List.finRange n).count i :=
        List.count_map_of_injective (List.finRange n) _ hinj i
      rw [← hc1, ← hc2, hmap, ← sortedWord_const_one]
      exact (mem_multiPerms_iff.mp w.2).count_eq _
    Equiv.Perm.ofWord l hperm
  left_inv π := by
    dsimp only
    apply permToWord_injective n
    rw [permToWord_eq_map_toWord, Equiv.Perm.toWord_ofWord]
    refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
    simp
  right_inv w := by
    apply Subtype.ext
    dsimp only
    rw [permToWord_eq_map_toWord, Equiv.Perm.toWord_ofWord, List.map_map]
    conv_rhs => rw [← List.attach_map_subtype_val w.1]
    exact List.map_congr_left fun x _ ↦ Nat.sub_add_cancel (mem_of_mem_multiPerms w.2 x.2).1

@[simp, grind =]
theorem permEquivPermWords_apply_coe {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (permEquivPermWords n π : List ℕ) = permToWord π := rfl

@[simp, grind =]
theorem permToWord_permEquivPermWords_symm {n : ℕ} (w : permWords n) :
    permToWord ((permEquivPermWords n).symm w) = (w : List ℕ) :=
  congrArg Subtype.val ((permEquivPermWords n).apply_symm_apply w)

end Multipermutations

/-! ### 2. Classical and `(g, ℓ)`-Refined Descent, Major, and Inversion Statistics -/

section DescentMajorInversion

private lemma val_succ_injective (m : ℕ) :
    Function.Injective (fun idx : Fin m ↦ (idx : ℕ) + 1) :=
  fun _ _ h ↦ Fin.ext (Nat.succ.inj h)

private lemma pair_val_succ_injective (m : ℕ) :
    Function.Injective (fun p : Fin m × Fin m ↦ ((p.1 : ℕ) + 1, (p.2 : ℕ) + 1)) :=
  fun _ _ h ↦ Prod.ext (Fin.ext (Nat.succ.inj (Prod.ext_iff.mp h).1))
    (Fin.ext (Nat.succ.inj (Prod.ext_iff.mp h).2))

/-- The $1$-indexed descent set $\mathrm{Des}(w) = \{i \in [m - 1] \mid w_i > w_{i + 1}\}$ of a
word `w : List ℕ`. -/
def desSet (w : List ℕ) : Finset ℕ :=
  (Finset.univ.filter fun idx : Fin (w.length - 1) ↦
    w[idx.1 + 1]'(by have := idx.2; omega) <
      w[idx.1]'(by have := idx.2; omega)).image fun idx : Fin (w.length - 1) ↦ (idx : ℕ) + 1

theorem desSet_def (w : List ℕ) :
    desSet w =
      (Finset.univ.filter fun idx : Fin (w.length - 1) ↦
        w[idx.1 + 1]'(by have := idx.2; omega) <
          w[idx.1]'(by have := idx.2; omega)).image
        fun idx : Fin (w.length - 1) ↦ (idx : ℕ) + 1 := rfl

@[simp, grind =]
theorem mem_desSet_iff {w : List ℕ} {i : ℕ} :
    i ∈ desSet w ↔ ∃ (_ : 1 ≤ i) (h2 : i < w.length), w[i] < w[i - 1] := by
  simp only [desSet_def, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨idx, hlt, h⟩ ↦ h ▸ ⟨Nat.succ_pos _, by have := idx.2; omega, hlt⟩,
    fun ⟨h1, h2, hlt⟩ ↦
      ⟨⟨i - 1, by omega⟩, by simpa [Nat.sub_add_cancel h1] using hlt, by simp; omega⟩⟩

/-- The descent number $\mathrm{des}(w) = |\mathrm{Des}(w)|$. -/
def des (w : List ℕ) : ℕ := (desSet w).card

theorem des_def (w : List ℕ) : des w = (desSet w).card := rfl

/-- The major index $\mathrm{maj}(w) = \sum_{i \in \mathrm{Des}(w)} i$. -/
def maj (w : List ℕ) : ℕ := ∑ i ∈ desSet w, i

theorem maj_def (w : List ℕ) : maj w = ∑ i ∈ desSet w, i := rfl

/-- The $1$-indexed inversion pair set
$\mathrm{Inv}(w) = \{(i, j) \mid 1 \le i < j \le |w|,\ w_i > w_j\}$. -/
def invSet (w : List ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.univ : Finset (Fin w.length × Fin w.length)).filter fun p ↦
    p.1 < p.2 ∧ w[p.2.1]'p.2.2 < w[p.1.1]'p.1.2).image
    fun p : Fin w.length × Fin w.length ↦ ((p.1 : ℕ) + 1, (p.2 : ℕ) + 1)

theorem invSet_def (w : List ℕ) :
    invSet w =
      ((Finset.univ : Finset (Fin w.length × Fin w.length)).filter fun p ↦
        p.1 < p.2 ∧ w[p.2.1]'p.2.2 < w[p.1.1]'p.1.2).image
        fun p : Fin w.length × Fin w.length ↦ ((p.1 : ℕ) + 1, (p.2 : ℕ) + 1) := rfl

theorem invSet_eq_image_wordInversions (w : List ℕ) :
    invSet w =
      w.wordInversions.image fun p : Fin w.length × Fin w.length ↦ ((p.1 : ℕ) + 1, (p.2 : ℕ) + 1) :=
  by rw [invSet_def]; congr 1; ext p; simp [List.mem_wordInversions]

@[simp, grind =]
theorem mem_invSet_iff {w : List ℕ} {p : ℕ × ℕ} :
    p ∈ invSet w ↔
      ∃ (h1 : 1 ≤ p.1) (h2 : p.1 < p.2) (h3 : p.2 ≤ w.length),
        w[p.2 - 1]'(by omega) < w[p.1 - 1]'(by omega) := by
  simp only [invSet_def, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨q, ⟨hab, hlt⟩, h⟩ ↦ h ▸ ⟨Nat.succ_pos _, Nat.add_lt_add_right hab 1, q.2.isLt, hlt⟩,
    fun ⟨h1, h2, h3, hlt⟩ ↦ ⟨(⟨p.1 - 1, by omega⟩, ⟨p.2 - 1, by omega⟩),
      ⟨by simp [Fin.lt_def]; omega, hlt⟩, Prod.ext (by simp; omega) (by simp; omega)⟩⟩

/-- The inversion number $\mathrm{inv}(w) = |\mathrm{Inv}(w)|$ of a word `w : List ℕ`. -/
def inv (w : List ℕ) : ℕ := (invSet w).card

theorem inv_def (w : List ℕ) : inv w = (invSet w).card := rfl

/-- The inversion number `inv w` agrees with `List.wordInvCount w`. -/
theorem inv_eq_wordInvCount (w : List ℕ) : inv w = w.wordInvCount := by
  rw [inv_def, List.wordInvCount_def, invSet_eq_image_wordInversions,
    Finset.card_image_of_injective _ (pair_val_succ_injective w.length)]

@[simp, grind =]
theorem inv_nil : inv [] = 0 := by rw [inv_eq_wordInvCount]; exact List.wordInvCount_nil

@[grind =]
theorem inv_singleton (a : ℕ) : inv [a] = 0 := by
  rw [inv_eq_wordInvCount]; exact List.wordInvCount_singleton a

@[simp, grind =]
theorem inv_cons (a : ℕ) (w : List ℕ) : inv (a :: w) = w.countP (· < a) + inv w := by
  rw [inv_eq_wordInvCount, inv_eq_wordInvCount]; exact List.wordInvCount_cons a w

theorem inv_append (u v : List ℕ) :
    inv (u ++ v) = inv u + inv v + (u.map fun x ↦ v.countP (· < x)).sum := by
  rw [inv_eq_wordInvCount, inv_eq_wordInvCount, inv_eq_wordInvCount]
  exact List.wordInvCount_append u v

/-- The $1$-indexed weak inversion pair set
$\mathrm{Imv}(w) = \{(i, j) \mid 1 \le i < j \le |w|,\ w_i \ge w_j\}$. -/
def imvSet (w : List ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.univ : Finset (Fin w.length × Fin w.length)).filter fun p ↦
    p.1 < p.2 ∧ w[p.2.1]'p.2.2 ≤ w[p.1.1]'p.1.2).image
    fun p : Fin w.length × Fin w.length ↦ ((p.1 : ℕ) + 1, (p.2 : ℕ) + 1)

theorem imvSet_def (w : List ℕ) :
    imvSet w =
      ((Finset.univ : Finset (Fin w.length × Fin w.length)).filter fun p ↦
        p.1 < p.2 ∧ w[p.2.1]'p.2.2 ≤ w[p.1.1]'p.1.2).image
        fun p : Fin w.length × Fin w.length ↦ ((p.1 : ℕ) + 1, (p.2 : ℕ) + 1) := rfl

@[simp, grind =]
theorem mem_imvSet_iff {w : List ℕ} {p : ℕ × ℕ} :
    p ∈ imvSet w ↔
      ∃ (h1 : 1 ≤ p.1) (h2 : p.1 < p.2) (h3 : p.2 ≤ w.length),
        w[p.2 - 1]'(by omega) ≤ w[p.1 - 1]'(by omega) := by
  simp only [imvSet_def, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨q, ⟨hab, hle⟩, h⟩ ↦ h ▸ ⟨Nat.succ_pos _, Nat.add_lt_add_right hab 1, q.2.isLt, hle⟩,
    fun ⟨h1, h2, h3, hle⟩ ↦ ⟨(⟨p.1 - 1, by omega⟩, ⟨p.2 - 1, by omega⟩),
      ⟨by simp [Fin.lt_def]; omega, hle⟩, Prod.ext (by simp; omega) (by simp; omega)⟩⟩

/-- The weak inversion number $\mathrm{imv}(w) = |\mathrm{Imv}(w)|$. -/
def imv (w : List ℕ) : ℕ := (imvSet w).card

theorem imv_def (w : List ℕ) : imv w = (imvSet w).card := rfl

theorem imv_eq_card_filter (w : List ℕ) :
    imv w = ((Finset.univ : Finset (Fin w.length × Fin w.length)).filter fun p ↦
      p.1 < p.2 ∧ w[p.2.1]'p.2.2 ≤ w[p.1.1]'p.1.2).card := by
  rw [imv_def, imvSet_def, Finset.card_image_of_injective _ (pair_val_succ_injective w.length)]

@[simp, grind =]
theorem imv_nil : imv [] = 0 := by simp [imv_eq_card_filter]

@[grind =]
theorem imv_singleton (a : ℕ) : imv [a] = 0 := by
  rw [imv_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨i, j⟩ _ ⟨hij, _⟩
  have hi := i.isLt; have hj := j.isLt; have hij' : (i : ℕ) < (j : ℕ) := hij
  simp only [List.length_singleton] at hi hj; omega

private lemma card_filter_le_eq_countP (a : ℕ) (w : List ℕ) :
    ((Finset.univ : Finset (Fin w.length)).filter fun j ↦ w[j.1]'j.2 ≤ a).card =
      w.countP (· ≤ a) := by
  induction w with
  | nil => simp
  | cons b u ih =>
    change ((Finset.univ : Finset (Fin (u.length + 1))).filter fun j ↦
      (b :: u)[j.1]'j.2 ≤ a).card = (b :: u).countP (· ≤ a)
    rw [Finset.card_filter, Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ,
      ← Finset.card_filter, ih, List.countP_cons]
    by_cases hba : b ≤ a <;> simp [hba, Nat.add_comm]

@[simp, grind =]
theorem imv_cons (a : ℕ) (w : List ℕ) : imv (a :: w) = w.countP (· ≤ a) + imv w := by
  rw [imv_eq_card_filter, imv_eq_card_filter, ← card_filter_le_eq_countP a w]
  let A : Finset (Fin w.length) := Finset.univ.filter fun j ↦ w[j.1]'j.2 ≤ a
  let B : Finset (Fin w.length × Fin w.length) := Finset.univ.filter fun q ↦
    q.1 < q.2 ∧ w[q.2.1]'q.2.2 ≤ w[q.1.1]'q.1.2
  let fA : Fin w.length → Fin (a :: w).length × Fin (a :: w).length := fun j ↦ (0, j.succ)
  let fB : Fin w.length × Fin w.length → Fin (a :: w).length × Fin (a :: w).length :=
    fun q ↦ (q.1.succ, q.2.succ)
  have hinjA : Function.Injective fA := fun _ _ h ↦ Fin.succ_inj.mp (Prod.ext_iff.mp h).2
  have hinjB : Function.Injective fB := fun _ _ h ↦
    Prod.ext (Fin.succ_inj.mp (Prod.ext_iff.mp h).1) (Fin.succ_inj.mp (Prod.ext_iff.mp h).2)
  have hdisj : Disjoint (A.image fA) (B.image fB) := by
    rw [Finset.disjoint_left]; intro p hpA hpB
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hpA
    obtain ⟨q, _, hq⟩ := Finset.mem_image.mp hpB
    exact Fin.succ_ne_zero q.1 (Prod.ext_iff.mp hq).1
  have hunion :
      ((Finset.univ : Finset (Fin (a :: w).length × Fin (a :: w).length)).filter fun p ↦
        p.1 < p.2 ∧ (a :: w)[p.2.1]'p.2.2 ≤ (a :: w)[p.1.1]'p.1.2) = A.image fA ∪ B.image fB := by
    ext ⟨p₁, p₂⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image,
      A, B, fA, fB]
    refine Fin.cases ?_ (fun i ↦ ?_) p₁
    · refine Fin.cases (by simp [Fin.succ_ne_zero])
        (fun _ ↦ by simp [Fin.succ_ne_zero, Fin.succ_inj]) p₂
    · refine Fin.cases (by simp [(Fin.succ_ne_zero i).symm, Fin.succ_ne_zero,
          not_lt_of_ge (Fin.zero_le _)])
        (fun _ ↦ by simp [(Fin.succ_ne_zero i).symm, Fin.succ_inj]) p₂
  rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinjA,
    Finset.card_image_of_injective _ hinjB]

/-- Appending two words decomposes `imv` into internal weak inversions plus cross weak inversions.
-/
theorem imv_append (u v : List ℕ) :
    imv (u ++ v) = imv u + imv v + (u.map fun x ↦ v.countP (· ≤ x)).sum := by
  induction u with
  | nil => simp
  | cons a u ih =>
    rw [List.cons_append, imv_cons, ih, imv_cons, List.countP_append, List.map_cons, List.sum_cons]
    omega

/-- On duplicate-free words (`List.Nodup`), weak inversions coincide with strict inversions. -/
theorem imv_eq_inv_of_nodup {w : List ℕ} (hw : w.Nodup) : imv w = inv w := by
  induction w with
  | nil => simp
  | cons a w ih =>
    obtain ⟨ha, hnod⟩ := List.nodup_cons.mp hw
    rw [imv_cons, inv_cons, ih hnod]
    refine congrArg (· + inv w) (List.countP_congr fun x hx ↦ ?_)
    have hne : x ≠ a := fun h ↦ ha (h ▸ hx)
    simp only [decide_eq_true_eq]; omega

/-- The $1$-indexed $g$-gap $\ell$-level descent set
$g\mathrm{Des}_\ell(w) = \{i \in [m - 1] \mid w_i \ge w_{i + 1} + g,\ w_{i + 1} \ge \ell\}$. -/
def gDesSet (g l : ℕ) (w : List ℕ) : Finset ℕ :=
  (Finset.univ.filter fun idx : Fin (w.length - 1) ↦
    w[idx.1 + 1]'(by have := idx.2; omega) + g ≤ w[idx.1]'(by have := idx.2; omega) ∧
      l ≤ w[idx.1 + 1]'(by have := idx.2; omega)).image
    fun idx : Fin (w.length - 1) ↦ (idx : ℕ) + 1

theorem gDesSet_def (g l : ℕ) (w : List ℕ) :
    gDesSet g l w =
      (Finset.univ.filter fun idx : Fin (w.length - 1) ↦
        w[idx.1 + 1]'(by have := idx.2; omega) + g ≤ w[idx.1]'(by have := idx.2; omega) ∧
          l ≤ w[idx.1 + 1]'(by have := idx.2; omega)).image
        fun idx : Fin (w.length - 1) ↦ (idx : ℕ) + 1 := rfl

@[simp, grind =]
theorem mem_gDesSet_iff {g l : ℕ} {w : List ℕ} {i : ℕ} :
    i ∈ gDesSet g l w ↔
      ∃ (_ : 1 ≤ i) (h2 : i < w.length), w[i] + g ≤ w[i - 1] ∧ l ≤ w[i] := by
  simp only [gDesSet_def, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨idx, ⟨hgap, hl⟩, h⟩ ↦ h ▸ ⟨Nat.succ_pos _, by have := idx.2; omega, hgap, hl⟩,
    fun ⟨h1, h2, hgap, hl⟩ ↦ ⟨⟨i - 1, by omega⟩, ⟨by simpa [Nat.sub_add_cancel h1] using hgap,
      by simpa [Nat.sub_add_cancel h1] using hl⟩, by simp; omega⟩⟩

/-- The $1$-indexed $g$-gap $\ell$-level inversion pair set
$g\mathrm{Inv}_\ell(w) = \{(i, j) \in \mathrm{Inv}(w) \mid w_j < \ell \text{ or } w_i < w_j + g\}$.
-/
def gInvSet (g l : ℕ) (w : List ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.univ : Finset (Fin w.length × Fin w.length)).filter fun p ↦
    (p.1 < p.2 ∧ w[p.2.1]'p.2.2 < w[p.1.1]'p.1.2) ∧
      (w[p.2.1]'p.2.2 < l ∨ w[p.1.1]'p.1.2 < w[p.2.1]'p.2.2 + g)).image
    fun p : Fin w.length × Fin w.length ↦ ((p.1 : ℕ) + 1, (p.2 : ℕ) + 1)

theorem gInvSet_def (g l : ℕ) (w : List ℕ) :
    gInvSet g l w =
      ((Finset.univ : Finset (Fin w.length × Fin w.length)).filter fun p ↦
        (p.1 < p.2 ∧ w[p.2.1]'p.2.2 < w[p.1.1]'p.1.2) ∧
          (w[p.2.1]'p.2.2 < l ∨ w[p.1.1]'p.1.2 < w[p.2.1]'p.2.2 + g)).image
        fun p : Fin w.length × Fin w.length ↦ ((p.1 : ℕ) + 1, (p.2 : ℕ) + 1) := rfl

@[simp, grind =]
theorem mem_gInvSet_iff {g l : ℕ} {w : List ℕ} {p : ℕ × ℕ} :
    p ∈ gInvSet g l w ↔
      ∃ (h1 : 1 ≤ p.1) (h2 : p.1 < p.2) (h3 : p.2 ≤ w.length),
        w[p.2 - 1]'(by omega) < w[p.1 - 1]'(by omega) ∧
          (w[p.2 - 1]'(by omega) < l ∨ w[p.1 - 1]'(by omega) < w[p.2 - 1]'(by omega) + g) := by
  simp only [gInvSet_def, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨⟨a, b⟩, ⟨⟨hab, hinv⟩, hcond⟩, h⟩ ↦
      h ▸ ⟨Nat.succ_pos _, Nat.add_lt_add_right hab 1, b.isLt, hinv, hcond⟩,
    fun ⟨h1, h2, h3, hinv, hcond⟩ ↦ ⟨(⟨p.1 - 1, by omega⟩, ⟨p.2 - 1, by omega⟩),
      ⟨⟨by simp [Fin.lt_def]; omega, hinv⟩, hcond⟩, Prod.ext (by simp; omega) (by simp; omega)⟩⟩

theorem gInvSet_subset_invSet (g l : ℕ) (w : List ℕ) : gInvSet g l w ⊆ invSet w := by
  intro p hp; obtain ⟨h1, h2, h3, hinv, _⟩ := mem_gInvSet_iff.mp hp
  exact mem_invSet_iff.mpr ⟨h1, h2, h3, hinv⟩

/-- The $g$-gap $\ell$-level descent number $g\mathrm{des}_\ell(w) = |g\mathrm{Des}_\ell(w)|$. -/
def gDes (g l : ℕ) (w : List ℕ) : ℕ := (gDesSet g l w).card

theorem gDes_def (g l : ℕ) (w : List ℕ) : gDes g l w = (gDesSet g l w).card := rfl

/-- The $g$-gap $\ell$-level major index
$g\mathrm{maj}_\ell(w) = \sum_{i \in g\mathrm{Des}_\ell(w)} i + |g\mathrm{Inv}_\ell(w)|$. -/
def gMaj (g l : ℕ) (w : List ℕ) : ℕ := (∑ i ∈ gDesSet g l w, i) + (gInvSet g l w).card

theorem gMaj_def (g l : ℕ) (w : List ℕ) :
    gMaj g l w = (∑ i ∈ gDesSet g l w, i) + (gInvSet g l w).card := rfl

/-- Rawlings' $r$-descent number $r\mathrm{des}(w) = r\mathrm{des}_1(w)$. -/
def rDes (r : ℕ) (w : List ℕ) : ℕ := gDes r 1 w

theorem rDes_def (r : ℕ) (w : List ℕ) : rDes r w = gDes r 1 w := rfl

/-- Rawlings' $r$-major index $r\mathrm{maj}(w) = r\mathrm{maj}_1(w)$. -/
def rMaj (r : ℕ) (w : List ℕ) : ℕ := gMaj r 1 w

theorem rMaj_def (r : ℕ) (w : List ℕ) : rMaj r w = gMaj r 1 w := rfl

/-- Liu's $r$-level descent number $\mathrm{des}_r(w) = 1\mathrm{des}_r(w)$. -/
def desLevel (r : ℕ) (w : List ℕ) : ℕ := gDes 1 r w

theorem desLevel_def (r : ℕ) (w : List ℕ) : desLevel r w = gDes 1 r w := rfl

/-- Liu's $r$-level major index $\mathrm{maj}_r(w) = 1\mathrm{maj}_r(w)$. -/
def majLevel (r : ℕ) (w : List ℕ) : ℕ := gMaj 1 r w

theorem majLevel_def (r : ℕ) (w : List ℕ) : majLevel r w = gMaj 1 r w := rfl

/-- When all letters of `w` are positive (`1 ≤ x`), `gDesSet 1 1 w` reduces to `desSet w`. -/
theorem gDesSet_one_one {w : List ℕ} (hw : ∀ x ∈ w, 1 ≤ x) : gDesSet 1 1 w = desSet w := by
  ext i; simp only [mem_gDesSet_iff, mem_desSet_iff]
  refine exists_congr fun h1 ↦ exists_congr fun h2 ↦ ?_
  have hpos : 1 ≤ w[i] := hw w[i] (List.getElem_mem h2); omega

/-- When all letters of `w` are positive (`1 ≤ x`), `gInvSet 1 1 w` is empty. -/
theorem gInvSet_one_one {w : List ℕ} (hw : ∀ x ∈ w, 1 ≤ x) : gInvSet 1 1 w = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro p hp
  obtain ⟨h1, h2, h3, hinv, hcond⟩ := mem_gInvSet_iff.mp hp
  have hpos : 1 ≤ w[p.2 - 1] := hw _ (List.getElem_mem (by omega)); omega

/-- For positive-letter words (`∀ x ∈ w, 1 ≤ x`), `gDes 1 1 w = des w`. -/
theorem gDes_one_one {w : List ℕ} (hw : ∀ x ∈ w, 1 ≤ x) : gDes 1 1 w = des w := by
  rw [gDes_def, des_def, gDesSet_one_one hw]

/-- For positive-letter words (`∀ x ∈ w, 1 ≤ x`), `gMaj 1 1 w = maj w`. -/
theorem gMaj_one_one {w : List ℕ} (hw : ∀ x ∈ w, 1 ≤ x) : gMaj 1 1 w = maj w := by
  rw [gMaj_def, maj_def, gDesSet_one_one hw, gInvSet_one_one hw, Finset.card_empty, add_zero]

/-- Truncated candidate descent set $\{i \in [n - 1] \mid w_i \ge w_{i + 1} + g,\ w_{i + 1} \ge l\}$
obtained by restricting the index range of `gDesSet` to `[n - 1]`. -/
def gDesSetTruncated (n g l : ℕ) (w : List ℕ) : Finset ℕ :=
  (gDesSet g l w).filter (· ≤ n - 1)

theorem gDesSetTruncated_def (n g l : ℕ) (w : List ℕ) :
    gDesSetTruncated n g l w = (gDesSet g l w).filter (· ≤ n - 1) := rfl

/-- Counterexample on $M = \{1, 2^2, 3^2\}$ (`n = 3, m = 5`, all $k_i \ge 1$) showing that
truncating $g\mathrm{Des}_\ell(w)$ to $[n - 1]$ breaks the specialization $1\mathrm{des}_1(w) =
\mathrm{des}(w)$ for $w = 12332 \in \mathfrak{S}_M$. -/
theorem card_gDesSetTruncated_ne_des_witness :
    [1, 2, 3, 3, 2] ∈ multiPerms ![1, 2, 2] ∧
      (∀ i : Fin 3, 1 ≤ (![1, 2, 2] : Fin 3 → ℕ) i) ∧
      (gDesSetTruncated 3 1 1 [1, 2, 3, 3, 2]).card ≠ des [1, 2, 3, 3, 2] := by
  refine ⟨mem_multiPerms_iff_count.mpr ⟨fun i ↦ ?_, by decide⟩,
    fun i ↦ by fin_cases i <;> decide, by decide⟩
  fin_cases i <;> decide

end DescentMajorInversion

/-! ### 3. Excedance & Denert Statistics and `(g, ℓ)`-Refinements -/

section ExcedanceDenert

/-- Zero-indexed excedance-place finset of `w : List ℕ`, recording positions `idx : Fin w.length`
with `idx + 1 < w.length` and `(w.mergeSort (· ≤ ·))[idx] < w[idx]` (equivalently
`w.lexNormalForm[idx] < w[idx]`). -/
def excpFinSet (w : List ℕ) : Finset (Fin w.length) :=
  Finset.univ.filter fun idx : Fin w.length ↦
    (idx : ℕ) + 1 < w.length ∧ (w.mergeSort (· ≤ ·))[idx.1]'(by simp) < w[idx.1]

theorem excpFinSet_def (w : List ℕ) :
    excpFinSet w =
      Finset.univ.filter fun idx : Fin w.length ↦
        (idx : ℕ) + 1 < w.length ∧ (w.mergeSort (· ≤ ·))[idx.1]'(by simp) < w[idx.1] := rfl

/-- The last entry `w.lexNormalForm[m - 1]` of `w.lexNormalForm` dominates every letter of `w`, so
`w.lexNormalForm[idx] < w[idx]` automatically implies `(idx : ℕ) + 1 < w.length`. -/
theorem succ_lt_length_of_lexNormalForm_lt {w : List ℕ} {idx : Fin w.length}
    (hlt : w.lexNormalForm[idx.1]'(by simp) < w[idx.1]) : (idx : ℕ) + 1 < w.length := by
  by_contra hnot
  have heq : idx.1 = w.length - 1 := by have := idx.2; omega
  obtain ⟨k, hk, hget⟩ := List.getElem_of_mem
    (w.perm_lexNormalForm.symm.mem_iff.mp (List.getElem_mem idx.2))
  have hle_k : k ≤ idx.1 := by have : k < w.length := (by simpa using hk); omega
  rcases eq_or_lt_of_le hle_k with rfl | hk_lt
  · omega
  · have hle_val := (List.pairwise_iff_getElem.mp w.pairwise_le_lexNormalForm) k idx.1 hk
      (by simp) hk_lt
    omega

@[simp, grind =]
theorem mem_excpFinSet_iff {w : List ℕ} {idx : Fin w.length} :
    idx ∈ excpFinSet w ↔ w.lexNormalForm[idx.1]'(by simp) < w[idx.1] := by
  simp only [excpFinSet_def, Finset.mem_filter, Finset.mem_univ, true_and,
    ← List.lexNormalForm_eq_mergeSort]
  exact ⟨And.right, fun h ↦ ⟨succ_lt_length_of_lexNormalForm_lt h, h⟩⟩

/-- The $1$-indexed excedance-place finset $\mathrm{Excp}(w) \subseteq [m - 1]$. -/
def excpSet (w : List ℕ) : Finset ℕ :=
  (excpFinSet w).image fun idx : Fin w.length ↦ (idx : ℕ) + 1

theorem excpSet_def (w : List ℕ) :
    excpSet w = (excpFinSet w).image fun idx : Fin w.length ↦ (idx : ℕ) + 1 := rfl

@[simp, grind =]
theorem mem_excpSet_iff {w : List ℕ} {i : ℕ} :
    i ∈ excpSet w ↔
      ∃ (h1 : 1 ≤ i) (h2 : i ≤ w.length),
        w.lexNormalForm[i - 1]'(by simp; omega) < w[i - 1]'(by omega) := by
  simp only [excpSet_def, Finset.mem_image, mem_excpFinSet_iff]
  exact ⟨fun ⟨idx, hlt, h⟩ ↦ h ▸ ⟨Nat.succ_pos _, idx.2, hlt⟩,
    fun ⟨h1, h2, hlt⟩ ↦ ⟨⟨i - 1, by omega⟩, hlt, by simp; omega⟩⟩

theorem mem_excpSet_lt_length {w : List ℕ} {i : ℕ} (hi : i ∈ excpSet w) : i < w.length := by
  obtain ⟨h1, h2, hlt⟩ := mem_excpSet_iff.mp hi
  have := succ_lt_length_of_lexNormalForm_lt (idx := ⟨i - 1, by omega⟩) hlt
  dsimp only at this; omega

/-- The $1$-indexed non-excedance-place finset $\mathrm{Nexcp}(w) = [m] \setminus \mathrm{Excp}(w)$.
-/
def nexcpSet (w : List ℕ) : Finset ℕ := Finset.Icc 1 w.length \ excpSet w

theorem nexcpSet_def (w : List ℕ) : nexcpSet w = Finset.Icc 1 w.length \ excpSet w := rfl

/-- The excedance number $\mathrm{exc}(w) = |\mathrm{Excp}(w)|$. -/
def exc (w : List ℕ) : ℕ := (excpSet w).card

theorem exc_def (w : List ℕ) : exc w = (excpSet w).card := rfl

theorem exc_eq_card_excpFinSet (w : List ℕ) : exc w = (excpFinSet w).card := by
  rw [exc_def, excpSet_def, Finset.card_image_of_injective _ (val_succ_injective w.length)]

private lemma sum_le_and_eq_of_getElem_le :
    ∀ {a b : List ℕ} (hlen : a.length = b.length)
      (_ : ∀ i (hi : i < a.length), a[i] ≤ b[i]'(hlen ▸ hi)),
      a.sum ≤ b.sum ∧ (a.sum = b.sum → a = b)
  | [], [], _, _ => ⟨le_rfl, fun _ ↦ rfl⟩
  | _ :: _, [], hlen, _ | [], _ :: _, hlen, _ => absurd hlen (by simp)
  | x :: xs, y :: ys, hlen, hle => by
      have hx : x ≤ y := hle 0 (Nat.succ_pos _)
      have ih := sum_le_and_eq_of_getElem_le (Nat.succ.inj hlen) fun i hi ↦
        hle (i + 1) (Nat.succ_lt_succ hi)
      have hxs : xs.sum ≤ ys.sum := ih.1
      refine ⟨by simp only [List.sum_cons]; omega, fun hsum ↦ ?_⟩
      simp only [List.sum_cons] at hsum
      exact congrArg₂ List.cons (by omega) (ih.2 (by omega))

/-- A word `w : List ℕ` has `exc w = 0` iff `w = w.lexNormalForm`. -/
theorem exc_eq_zero_iff_eq_lexNormalForm {w : List ℕ} : exc w = 0 ↔ w = w.lexNormalForm := by
  rw [exc_eq_card_excpFinSet, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  refine ⟨fun h ↦ ?_, fun hw idx ↦ ?_⟩
  · have hle : ∀ i (hi : i < w.length), w[i] ≤ w.lexNormalForm[i]'(by simp [hi]) :=
      fun i hi ↦ not_lt.mp (mt (mem_excpFinSet_iff (idx := ⟨i, hi⟩)).mpr (h ⟨i, hi⟩))
    exact (sum_le_and_eq_of_getElem_le (by simp) hle).2 w.perm_lexNormalForm.symm.sum_eq
  · rw [mem_excpFinSet_iff, List.getElem_of_eq hw.symm]; exact lt_irrefl _

/-- Filtering `List.finRange w.length` by `I` and indexing into `w` computes `w.extractSubword I`.
-/
theorem extractSubword_eq_map_filter_finRange {α : Type*} (w : List α)
    (I : Finset (Fin w.length)) :
    w.extractSubword I = ((List.finRange w.length).filter (· ∈ I)).map fun i ↦ w[i.1] := by
  let L : List (Fin w.length) := (List.finRange w.length).filter (· ∈ I)
  have hpair : L.Pairwise (· < ·) :=
    (List.pairwise_iff_getElem.mpr fun a b _ _ hab ↦ by simp [Fin.lt_def, hab]).filter _
  have hto : L.toFinset = I := by ext x; simp [L]
  have hlen : I.card = L.length := by rw [← hto, List.toFinset_card_of_nodup (hpair.imp ne_of_lt)]
  let f : Fin I.card → Fin w.length := fun k ↦ L[k.1]'(hlen ▸ k.2)
  have hf_mem : ∀ k, f k ∈ I := fun k ↦ by
    have hmem : f k ∈ L := List.getElem_mem (hlen ▸ k.2)
    exact of_decide_eq_true (List.mem_filter.mp hmem).2
  have hf_mono : StrictMono f := fun a b hab ↦
    List.pairwise_iff_getElem.mp hpair a.1 b.1 (hlen ▸ a.2) (hlen ▸ b.2) hab
  have hf_eq : f = ⇑(I.orderEmbOfFin rfl) := Finset.orderEmbOfFin_unique rfl hf_mem hf_mono
  refine List.ext_getElem (by simp [L, hlen]) fun k hk₁ _ ↦ ?_
  have hkI : k < I.card := by simpa using hk₁
  rw [List.getElem_extractSubword, ← congrFun hf_eq ⟨k, hkI⟩]; simp [L, f]

/-- The excedance subword $\mathrm{Exc}(w)$ extracted at `excpFinSet w`. -/
def excWord (w : List ℕ) : List ℕ := w.extractSubword (excpFinSet w)

theorem excWord_def (w : List ℕ) : excWord w = w.extractSubword (excpFinSet w) := rfl

/-- The non-excedance subword $\mathrm{Nexc}(w)$ extracted at `(excpFinSet w)ᶜ`. -/
def nexcWord (w : List ℕ) : List ℕ := w.extractSubword (excpFinSet w)ᶜ

theorem nexcWord_def (w : List ℕ) : nexcWord w = w.extractSubword (excpFinSet w)ᶜ := rfl

/-- Han's multipermutation Denert statistic
$\mathrm{den}(w) = \sum_{i \in \mathrm{Excp}(w)} i + \mathrm{imv}(\mathrm{Exc}(w)) +
\mathrm{inv}(\mathrm{Nexc}(w))$. -/
def den (w : List ℕ) : ℕ := (∑ i ∈ excpSet w, i) + imv (excWord w) + inv (nexcWord w)

theorem den_def (w : List ℕ) :
    den w = (∑ i ∈ excpSet w, i) + imv (excWord w) + inv (nexcWord w) := rfl

/-- Zero-indexed $g$-gap $\ell$-level excedance-place finset of `w : List ℕ`. -/
def gExcpFinSet (g l : ℕ) (w : List ℕ) : Finset (Fin w.length) :=
  Finset.univ.filter fun idx : Fin w.length ↦
    (w.mergeSort (· ≤ ·))[idx.1]'(by simp) + g ≤ w[idx.1] ∧ l ≤ w[idx.1]

theorem gExcpFinSet_def (g l : ℕ) (w : List ℕ) :
    gExcpFinSet g l w =
      Finset.univ.filter fun idx : Fin w.length ↦
        (w.mergeSort (· ≤ ·))[idx.1]'(by simp) + g ≤ w[idx.1] ∧ l ≤ w[idx.1] := rfl

@[simp, grind =]
theorem mem_gExcpFinSet_iff {g l : ℕ} {w : List ℕ} {idx : Fin w.length} :
    idx ∈ gExcpFinSet g l w ↔
      w.lexNormalForm[idx.1]'(by simp) + g ≤ w[idx.1] ∧ l ≤ w[idx.1] := by
  simp [gExcpFinSet_def, ← List.lexNormalForm_eq_mergeSort]

/-- The $1$-indexed $g$-gap $\ell$-level excedance-place finset $g\mathrm{Excp}_\ell(w)$. -/
def gExcpSet (g l : ℕ) (w : List ℕ) : Finset ℕ :=
  (gExcpFinSet g l w).image fun idx : Fin w.length ↦ (idx : ℕ) + 1

theorem gExcpSet_def (g l : ℕ) (w : List ℕ) :
    gExcpSet g l w = (gExcpFinSet g l w).image fun idx : Fin w.length ↦ (idx : ℕ) + 1 := rfl

@[simp, grind =]
theorem mem_gExcpSet_iff {g l : ℕ} {w : List ℕ} {i : ℕ} :
    i ∈ gExcpSet g l w ↔
      ∃ (h1 : 1 ≤ i) (h2 : i ≤ w.length),
        w.lexNormalForm[i - 1]'(by simp; omega) + g ≤ w[i - 1]'(by omega) ∧
          l ≤ w[i - 1]'(by omega) := by
  simp only [gExcpSet_def, Finset.mem_image, mem_gExcpFinSet_iff]
  exact ⟨fun ⟨idx, hcond, h⟩ ↦ h ▸ ⟨Nat.succ_pos _, idx.2, hcond⟩,
    fun ⟨h1, h2, hcond⟩ ↦ ⟨⟨i - 1, by omega⟩, hcond, by simp; omega⟩⟩

/-- The $1$-indexed non-$g$-gap-$\ell$-level excedance-place finset
$g\mathrm{Nexcp}_\ell(w) = [m] \setminus g\mathrm{Excp}_\ell(w)$. -/
def gNexcpSet (g l : ℕ) (w : List ℕ) : Finset ℕ := Finset.Icc 1 w.length \ gExcpSet g l w

theorem gNexcpSet_def (g l : ℕ) (w : List ℕ) :
    gNexcpSet g l w = Finset.Icc 1 w.length \ gExcpSet g l w := rfl

/-- The $g$-gap $\ell$-level excedance subword $g\mathrm{Exc}_\ell(w)$. -/
def gExcWord (g l : ℕ) (w : List ℕ) : List ℕ := w.extractSubword (gExcpFinSet g l w)

theorem gExcWord_def (g l : ℕ) (w : List ℕ) :
    gExcWord g l w = w.extractSubword (gExcpFinSet g l w) := rfl

/-- The $g$-gap $\ell$-level non-excedance subword $g\mathrm{Nexc}_\ell(w)$. -/
def gNexcWord (g l : ℕ) (w : List ℕ) : List ℕ := w.extractSubword (gExcpFinSet g l w)ᶜ

theorem gNexcWord_def (g l : ℕ) (w : List ℕ) :
    gNexcWord g l w = w.extractSubword (gExcpFinSet g l w)ᶜ := rfl

/-- Gap count $B^g_i(w) = |\{j \in [m] \mid w_i - g < x_j < w_i\}|$ at $1$-indexed position `i` of
`w : List ℕ` (equal to `0` if `i` lies outside `[1, w.length]`). -/
def denGapCount (g : ℕ) (w : List ℕ) (i : ℕ) : ℕ :=
  if hi : 1 ≤ i ∧ i ≤ w.length then
    (Finset.univ.filter fun j : Fin (w.mergeSort (· ≤ ·)).length ↦
      w[i - 1]'(by omega) < (w.mergeSort (· ≤ ·))[j.1]'j.2 + g ∧
        (w.mergeSort (· ≤ ·))[j.1]'j.2 < w[i - 1]'(by omega)).card
  else 0

theorem denGapCount_def (g : ℕ) (w : List ℕ) (i : ℕ) :
    denGapCount g w i =
      if hi : 1 ≤ i ∧ i ≤ w.length then
        (Finset.univ.filter fun j : Fin (w.mergeSort (· ≤ ·)).length ↦
          w[i - 1]'(by omega) < (w.mergeSort (· ≤ ·))[j.1]'j.2 + g ∧
            (w.mergeSort (· ≤ ·))[j.1]'j.2 < w[i - 1]'(by omega)).card
      else 0 := rfl

/-- Unfolding `denGapCount` in terms of `w.lexNormalForm`. -/
theorem denGapCount_eq_lexNormalForm (g : ℕ) (w : List ℕ) {i : ℕ} (hi1 : 1 ≤ i)
    (hi2 : i ≤ w.length) :
    denGapCount g w i =
      (Finset.univ.filter fun j : Fin w.lexNormalForm.length ↦
        w[i - 1]'(by omega) < w.lexNormalForm[j.1]'j.2 + g ∧
          w.lexNormalForm[j.1]'j.2 < w[i - 1]'(by omega)).card := by
  rw [denGapCount_def, dite_eq_left ⟨hi1, hi2⟩]
  refine Finset.card_equiv (finCongr (by simp)) fun j ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, finCongr_apply, Fin.val_cast,
    List.lexNormalForm_eq_mergeSort]

/-- Integer-difference characterization of `denGapCount`: the gap condition
`w[i - 1] < x_j + g ∧ x_j < w[i - 1]` coincides with `(w[i - 1] : ℤ) - g < x_j ∧ x_j < w[i - 1]`.
-/
theorem denGapCount_eq_card_int_sub (g : ℕ) (w : List ℕ) {i : ℕ} (hi1 : 1 ≤ i)
    (hi2 : i ≤ w.length) :
    denGapCount g w i =
      (Finset.univ.filter fun j : Fin w.lexNormalForm.length ↦
        (w[i - 1]'(by omega) : ℤ) - (g : ℤ) < (w.lexNormalForm[j.1]'j.2 : ℤ) ∧
          w.lexNormalForm[j.1]'j.2 < w[i - 1]'(by omega)).card := by
  rw [denGapCount_eq_lexNormalForm g w hi1 hi2]; congr 1; ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega

private lemma card_filter_fin_eq_countP {α : Type*} (u : List α) (p : α → Bool) :
    (Finset.univ.filter fun j : Fin u.length ↦ p (u[j.1]'j.2) = true).card = u.countP p := by
  induction u with
  | nil => simp
  | cons b v ih =>
    change (Finset.univ.filter fun j : Fin (v.length + 1) ↦ p ((b :: v)[j.1]'j.2) = true).card =
      (b :: v).countP p
    rw [Finset.card_filter, Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ,
      ← Finset.card_filter, ih, List.countP_cons]
    by_cases hpb : p b = true <;> simp [hpb, Nat.add_comm]

/-- Permutation-invariant `List.countP` formula for `denGapCount g w i` when `1 ≤ i ≤ w.length`. -/
theorem denGapCount_eq_countP (g : ℕ) (w : List ℕ) {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ w.length) :
    denGapCount g w i = w.countP (fun x ↦ w[i - 1]'(by omega) < x + g ∧ x < w[i - 1]'(by omega)) :=
  by
  rw [denGapCount_eq_lexNormalForm g w hi1 hi2]
  let p : ℕ → Bool := fun x ↦ decide (w[i - 1]'(by omega) < x + g ∧ x < w[i - 1]'(by omega))
  have hcard :
      (Finset.univ.filter fun j : Fin w.lexNormalForm.length ↦
        w[i - 1]'(by omega) < w.lexNormalForm[j.1]'j.2 + g ∧
          w.lexNormalForm[j.1]'j.2 < w[i - 1]'(by omega)).card = w.lexNormalForm.countP p := by
    simpa [p, decide_eq_true_eq] using card_filter_fin_eq_countP w.lexNormalForm p
  exact hcard.trans (w.perm_lexNormalForm.countP_eq p)

@[simp, grind =]
theorem denGapCount_one (w : List ℕ) (i : ℕ) : denGapCount 1 w i = 0 := by
  rw [denGapCount_def]; split_ifs with hi
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro j _; omega
  · rfl

/-- The $g$-gap $\ell$-level Denert statistic
$g\mathrm{den}_\ell(w) = \sum_{i \in g\mathrm{Excp}_\ell(w)} (i + B^g_i(w)) +
\mathrm{imv}(g\mathrm{Exc}_\ell(w)) + \mathrm{inv}(g\mathrm{Nexc}_\ell(w))$. -/
def gDen (g l : ℕ) (w : List ℕ) : ℕ :=
  (∑ i ∈ gExcpSet g l w, (i + denGapCount g w i)) + imv (gExcWord g l w) + inv (gNexcWord g l w)

theorem gDen_def (g l : ℕ) (w : List ℕ) :
    gDen g l w =
      (∑ i ∈ gExcpSet g l w, (i + denGapCount g w i)) + imv (gExcWord g l w) +
        inv (gNexcWord g l w) := rfl

/-- The $g$-gap $\ell$-level excedance number
$g\mathrm{exc}_\ell(w) = |\{i \in [m] \mid w_i \ge x_i + g,\ x_i \ge \ell\}|$. -/
def gExc (g l : ℕ) (w : List ℕ) : ℕ :=
  (Finset.univ.filter fun idx : Fin w.length ↦
    (w.mergeSort (· ≤ ·))[idx.1]'(by simp) + g ≤ w[idx.1] ∧
      l ≤ (w.mergeSort (· ≤ ·))[idx.1]'(by simp)).card

theorem gExc_def (g l : ℕ) (w : List ℕ) :
    gExc g l w =
      (Finset.univ.filter fun idx : Fin w.length ↦
        w.lexNormalForm[idx.1]'(by simp) + g ≤ w[idx.1] ∧
          l ≤ w.lexNormalForm[idx.1]'(by simp)).card := by
  simp only [gExc, List.lexNormalForm_eq_mergeSort]

/-- The $r$-gap Denert statistic $r\mathrm{den}(w) = r\mathrm{den}_1(w)$. -/
def rDen (r : ℕ) (w : List ℕ) : ℕ := gDen r 1 w

theorem rDen_def (r : ℕ) (w : List ℕ) : rDen r w = gDen r 1 w := rfl

/-- The $r$-gap excedance number $r\mathrm{exc}(w) = r\mathrm{exc}_1(w)$. -/
def rExc (r : ℕ) (w : List ℕ) : ℕ := gExc r 1 w

theorem rExc_def (r : ℕ) (w : List ℕ) : rExc r w = gExc r 1 w := rfl

/-- The $r$-level Denert statistic $\mathrm{den}_r(w) = 1\mathrm{den}_r(w)$. -/
def denLevel (r : ℕ) (w : List ℕ) : ℕ := gDen 1 r w

theorem denLevel_def (r : ℕ) (w : List ℕ) : denLevel r w = gDen 1 r w := rfl

/-- The $r$-level excedance number $\mathrm{exc}_r(w) = 1\mathrm{exc}_r(w)$. -/
def excLevel (r : ℕ) (w : List ℕ) : ℕ := gExc 1 r w

theorem excLevel_def (r : ℕ) (w : List ℕ) : excLevel r w = gExc 1 r w := rfl

/-- When all letters of `w` are positive (`1 ≤ x`), `gExcpFinSet 1 1 w` equals `excpFinSet w`. -/
theorem gExcpFinSet_one_one {w : List ℕ} (hw : ∀ x ∈ w, 1 ≤ x) :
    gExcpFinSet 1 1 w = excpFinSet w := by
  ext idx; simp only [mem_gExcpFinSet_iff, mem_excpFinSet_iff]
  have hpos : 1 ≤ w[idx.1] := hw _ (List.getElem_mem idx.2); omega

/-- When all letters of `w` are positive (`1 ≤ x`), `gExcpSet 1 1 w` equals `excpSet w`. -/
theorem gExcpSet_one_one {w : List ℕ} (hw : ∀ x ∈ w, 1 ≤ x) : gExcpSet 1 1 w = excpSet w := by
  rw [gExcpSet_def, excpSet_def, gExcpFinSet_one_one hw]

/-- For positive-letter words (`∀ x ∈ w, 1 ≤ x`), `gDen 1 1 w = den w`. -/
theorem gDen_one_one {w : List ℕ} (hw : ∀ x ∈ w, 1 ≤ x) : gDen 1 1 w = den w := by
  rw [gDen_def, den_def, gExcpSet_one_one hw, gExcWord_def, excWord_def, gNexcWord_def,
    nexcWord_def, gExcpFinSet_one_one hw]; simp

/-- For positive-letter words (`∀ x ∈ w, 1 ≤ x`), `gExc 1 1 w = exc w`. -/
theorem gExc_one_one {w : List ℕ} (hw : ∀ x ∈ w, 1 ≤ x) : gExc 1 1 w = exc w := by
  rw [gExc_def, exc_eq_card_excpFinSet]; congr 1; ext idx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_excpFinSet_iff]
  have hpos : 1 ≤ w.lexNormalForm[idx.1]'(by simp) :=
    hw _ (w.perm_lexNormalForm.mem_iff.mp (List.getElem_mem (by simp)))
  omega

/-- Counterexample on $M = \{1, 2^2, 3^2\}$ showing that the truncated descent set `[n - 1]` is not
equidistributed with `exc` over $\mathfrak{S}_M$. -/
theorem sum_gDesSetTruncated_ne_sum_exc_witness :
    (∑ w ∈ multiPerms ![1, 2, 2],
        (Polynomial.X : Polynomial ℤ) ^ (gDesSetTruncated 3 1 1 w).card) ≠
      ∑ w ∈ multiPerms ![1, 2, 2], (Polynomial.X : Polynomial ℤ) ^ exc w := by
  intro heq
  have hcard := congrArg (Polynomial.lcoeff ℤ 0) heq
  simp only [map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_X_pow, Finset.sum_boole,
    Nat.cast_inj] at hcard
  have hw1 : [1, 2, 2, 3, 3] ∈
      (multiPerms ![1, 2, 2]).filter fun w ↦ 0 = (gDesSetTruncated 3 1 1 w).card :=
    Finset.mem_filter.mpr ⟨mem_multiPerms_iff_count.mpr
      ⟨fun i ↦ by fin_cases i <;> decide, by decide⟩, by decide⟩
  have hw2 : [1, 2, 3, 3, 2] ∈
      (multiPerms ![1, 2, 2]).filter fun w ↦ 0 = (gDesSetTruncated 3 1 1 w).card :=
    Finset.mem_filter.mpr ⟨mem_multiPerms_iff_count.mpr
      ⟨fun i ↦ by fin_cases i <;> decide, by decide⟩, by decide⟩
  have hgt1 :=
    Finset.one_lt_card_iff.mpr ⟨[1, 2, 2, 3, 3], [1, 2, 3, 3, 2], hw1, hw2, by decide⟩
  have hsub : ((multiPerms ![1, 2, 2]).filter fun w ↦ 0 = exc w) ⊆ {sortedWord ![1, 2, 2]} := by
    intro w hw
    obtain ⟨hw_mem, hexc⟩ := Finset.mem_filter.mp hw
    rw [Finset.mem_singleton, exc_eq_zero_iff_eq_lexNormalForm.mp hexc.symm,
      lexNormalForm_of_mem_multiPerms hw_mem]
  have hle1 : ((multiPerms ![1, 2, 2]).filter fun w ↦ 0 = exc w).card ≤ 1 :=
    (Finset.card_le_card hsub).trans (by simp)
  omega

/-! #### Bridges to `Equiv.Perm` and Remark 1.4 on `permWords n` -/

/-- Descent-set bridge between `permToWord π` and `Equiv.Perm.descentSet`. -/
theorem desSet_permToWord {n : ℕ} (π : Equiv.Perm (Fin n)) :
    desSet (permToWord π) = π.descentSet.image fun i : Fin n ↦ (i : ℕ) + 1 := by
  rcases n with _ | m
  · simp [desSet_def, permToWord]
  · rw [Equiv.Perm.descentSet_succ_eq_map, Finset.map_eq_image, Finset.image_image]
    ext x
    simp only [mem_desSet_iff, length_permToWord, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and, Function.comp_apply, Fin.coe_castSuccEmb, Fin.val_castSucc]
    constructor
    · rintro ⟨h1, h2, hlt⟩
      refine ⟨⟨x - 1, by omega⟩, ?_, by simp; omega⟩
      simp only [getElem_permToWord, Fin.lt_def] at hlt ⊢
      have hidx1 : (⟨x, h2⟩ : Fin (m + 1)) = (⟨x - 1, by omega⟩ : Fin m).succ :=
        Fin.ext (by simp; omega)
      have hidx2 : (⟨x - 1, by omega⟩ : Fin (m + 1)) = (⟨x - 1, by omega⟩ : Fin m).castSucc := rfl
      rw [hidx1, hidx2] at hlt; omega
    · rintro ⟨j, hlt, rfl⟩
      refine ⟨Nat.succ_pos _, by omega, ?_⟩
      simp only [getElem_permToWord]
      have hlt' : (π j.succ : ℕ) < (π j.castSucc : ℕ) := hlt
      have hidx1 : (⟨(j : ℕ) + 1, by omega⟩ : Fin (m + 1)) = j.succ := rfl
      have hidx2 : (⟨(j : ℕ) + 1 - 1, by omega⟩ : Fin (m + 1)) = j.castSucc := Fin.ext (by simp)
      rw [hidx1, hidx2]; omega

/-- Bridge `des (permToWord π) = π.descentCount`. -/
@[simp, grind =]
theorem des_permToWord {n : ℕ} (π : Equiv.Perm (Fin n)) :
    des (permToWord π) = π.descentCount := by
  rw [des_def, desSet_permToWord, Finset.card_image_of_injective _ (val_succ_injective n),
    Equiv.Perm.descentCount_def]

/-- Bridge `maj (permToWord π) = π.majorIndex`. -/
@[simp, grind =]
theorem maj_permToWord {n : ℕ} (π : Equiv.Perm (Fin n)) :
    maj (permToWord π) = π.majorIndex := by
  rw [maj_def, desSet_permToWord, Finset.sum_image fun _ _ _ _ h ↦ val_succ_injective n h,
    Equiv.Perm.majorIndex_def]

/-- Bridge `inv (permToWord π) = PaperLib.Equiv.Perm.invCount π`. -/
@[simp, grind =]
theorem inv_permToWord {n : ℕ} (π : Equiv.Perm (Fin n)) :
    inv (permToWord π) = PaperLib.Equiv.Perm.invCount π := by
  have hmap : permToWord π = (List.ofFn π).map fun x : Fin n ↦ (x : ℕ) + 1 := by
    rw [permToWord_def, List.map_ofFn]; rfl
  have hmono : StrictMono (fun x : Fin n ↦ (x : ℕ) + 1) := fun _ _ h ↦ Nat.add_lt_add_right h 1
  rw [inv_eq_wordInvCount, hmap, List.wordInvCount_map_of_strictMono hmono,
    List.wordInvCount_eq_card_inversions_stdPerm, List.stdPerm_ofFn_perm,
    PaperLib.Equiv.Perm.invCount_def]
  let e : Fin (List.ofFn π).length ≃ Fin n := finCongr (List.length_ofFn (f := π))
  refine Finset.card_equiv (Equiv.prodCongr e e) fun ⟨i, j⟩ ↦ ?_
  simp only [Finset.mem_inversions, Finset.mem_univ, true_and, Equiv.prodCongr_apply,
    Prod.map_apply, Equiv.permCongr_apply, Equiv.symm_symm]
  exact and_congr Fin.lt_def.symm Iff.rfl

/-- Bridge `exc (permToWord π) = π.excedanceCount`. -/
@[simp, grind =]
theorem exc_permToWord {n : ℕ} (π : Equiv.Perm (Fin n)) :
    exc (permToWord π) = π.excedanceCount := by
  rw [exc_eq_card_excpFinSet, Equiv.Perm.excedanceCount_eq_card_filter]
  refine Finset.card_equiv (finCongr (length_permToWord π)) fun idx ↦ ?_
  simp only [mem_excpFinSet_iff, lexNormalForm_permToWord, getElem_sortedWord_const_one,
    getElem_permToWord, Finset.mem_filter, Finset.mem_univ, true_and, finCongr_apply, Fin.lt_def,
    Fin.val_cast]
  have heq : (⟨idx.1, by simpa using idx.2⟩ : Fin n) = idx.cast (length_permToWord π) := rfl
  rw [heq]; omega

/-- Bridge `gExc g l (permToWord π)` matching the permutation formula
$|\{i \in [n] \mid \pi_i \ge i + g,\ i \ge \ell\}|$. -/
theorem gExc_permToWord {n : ℕ} (g l : ℕ) (π : Equiv.Perm (Fin n)) :
    gExc g l (permToWord π) =
      (Finset.univ.filter fun i : Fin n ↦
        (i : ℕ) + 1 + g ≤ (π i : ℕ) + 1 ∧ l ≤ (i : ℕ) + 1).card := by
  rw [gExc_def]
  refine Finset.card_equiv (finCongr (length_permToWord π)) fun idx ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, lexNormalForm_permToWord,
    getElem_sortedWord_const_one, getElem_permToWord, finCongr_apply, Fin.val_cast]
  rfl

/-- On any permutation word `w ∈ permWords n`, every $g$-gap $\ell$-level excedance position `i`
has gap count $B^g_i(w) = g - 1$ whenever `1 ≤ g`. -/
theorem denGapCount_of_mem_permWords {n g l : ℕ} {w : List ℕ} (hw : w ∈ permWords n)
    (hg : 1 ≤ g) {i : ℕ} (hi : i ∈ gExcpSet g l w) :
    denGapCount g w i = g - 1 := by
  obtain ⟨hi1, hi2, hgap, _⟩ := mem_gExcpSet_iff.mp hi
  have hlex : w.lexNormalForm = sortedWord (fun _ : Fin n ↦ 1) :=
    lexNormalForm_of_mem_multiPerms hw
  have hlen : w.length = n := length_of_mem_permWords hw
  have hxi : w.lexNormalForm[i - 1]'(by simp; omega) = i := by
    simp only [hlex, getElem_sortedWord_const_one]; omega
  have hwi_ge : i + g ≤ w[i - 1]'(by omega) := by omega
  have hwi_le : w[i - 1]'(by omega) ≤ n :=
    (mem_of_mem_multiPerms hw (List.getElem_mem (by omega))).2
  rw [denGapCount_eq_countP g w hi1 hi2]
  let pred : ℕ → Bool := fun x ↦
    decide (w[i - 1]'(by omega) < x + g ∧ x < w[i - 1]'(by omega))
  calc
    w.countP pred = (sortedWord (fun _ : Fin n ↦ 1)).countP pred :=
      (mem_multiPerms_iff.mp hw).countP_eq pred
    _ = ((Finset.Icc 1 n).filter fun x ↦
          w[i - 1]'(by omega) < x + g ∧ x < w[i - 1]'(by omega)).card := by
        rw [sortedWord_const_one, List.countP_map,
          ← card_filter_fin_eq_countP (List.finRange n) (pred ∘ fun j : Fin n ↦ (j : ℕ) + 1)]
        simp only [List.getElem_finRange, Function.comp_apply, Fin.eta, pred, decide_eq_true_eq]
        refine Finset.card_bij (fun j _ ↦ (j : ℕ) + 1) ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc] at hj ⊢
          exact ⟨⟨Nat.succ_pos _, by simpa using j.isLt⟩, hj⟩
        · exact fun _ _ _ _ h ↦ Fin.ext (Nat.succ.inj h)
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_Icc] at hx
          refine ⟨⟨x - 1, by simp; omega⟩, ?_, by simp; omega⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_cast]; omega
    _ = (Finset.Ico (w[i - 1]'(by omega) + 1 - g) (w[i - 1]'(by omega))).card := by
        congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]; omega
    _ = g - 1 := by rw [Nat.card_Ico]; omega

/-- On `w ∈ permWords n` with `1 ≤ g`, `gDen g l w` simplifies to the permutation formula
$\sum_{i \in g\mathrm{Excp}_\ell(w)} (i + g - 1) + \mathrm{inv}(g\mathrm{Exc}_\ell(w)) +
\mathrm{inv}(g\mathrm{Nexc}_\ell(w))$. -/
theorem gDen_eq_of_mem_permWords {n g l : ℕ} {w : List ℕ} (hw : w ∈ permWords n) (hg : 1 ≤ g) :
    gDen g l w =
      (∑ i ∈ gExcpSet g l w, (i + g - 1)) + inv (gExcWord g l w) + inv (gNexcWord g l w) := by
  have hnod_exc : (gExcWord g l w).Nodup :=
    (w.extractSubword_sublist (gExcpFinSet g l w)).nodup (nodup_of_mem_permWords hw)
  rw [gDen_def, imv_eq_inv_of_nodup hnod_exc]; congr 2
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [denGapCount_of_mem_permWords hw hg hi]; omega

/-! #### Base-Case Collapses for Small Alphabet Size `n` -/

/-- When `n < max h (g + 1)`, every `w ∈ multiPerms k` has `gExcpFinSet g h w = ∅`. -/
theorem gExcpFinSet_eq_empty_of_lt {n g h : ℕ} {k : Fin n → ℕ} {w : List ℕ}
    (hw : w ∈ multiPerms k) (hn : n < max h (g + 1)) :
    gExcpFinSet g h w = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro idx hmem
  rw [mem_gExcpFinSet_iff] at hmem
  have hw_bnd := mem_of_mem_multiPerms hw (List.getElem_mem idx.2)
  have hx_bnd := mem_of_mem_multiPerms hw
    (w.perm_lexNormalForm.mem_iff.mp (List.getElem_mem (by simp : idx.1 < w.lexNormalForm.length)))
  rw [lt_max_iff] at hn; omega

/-- When `n < max h (g + 1)`, every `w ∈ multiPerms k` has `gExcpSet g h w = ∅`. -/
theorem gExcpSet_eq_empty_of_lt {n g h : ℕ} {k : Fin n → ℕ} {w : List ℕ}
    (hw : w ∈ multiPerms k) (hn : n < max h (g + 1)) :
    gExcpSet g h w = ∅ := by
  rw [gExcpSet_def, gExcpFinSet_eq_empty_of_lt hw hn, Finset.image_empty]

/-- When `n < max h (g + 1)`, `gDen g h w = inv w` for every `w ∈ multiPerms k`. -/
theorem gDen_eq_inv_of_lt {n g h : ℕ} {k : Fin n → ℕ} {w : List ℕ}
    (hw : w ∈ multiPerms k) (hn : n < max h (g + 1)) :
    gDen g h w = inv w := by
  rw [gDen_def, gExcpSet_eq_empty_of_lt hw hn, gExcWord_def, gNexcWord_def,
    gExcpFinSet_eq_empty_of_lt hw hn]; simp

/-- When `n < g + l`, `gDesSet g l w = ∅` for every `w ∈ multiPerms k`. -/
theorem gDesSet_eq_empty_of_lt {n g l : ℕ} {k : Fin n → ℕ} {w : List ℕ}
    (hw : w ∈ multiPerms k) (hn : n < g + l) :
    gDesSet g l w = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro i hi
  obtain ⟨h1, h2, hgap, hl⟩ := mem_gDesSet_iff.mp hi
  have hw1 := mem_of_mem_multiPerms hw (List.getElem_mem (by omega : i - 1 < w.length)); omega

/-- When `n < g + l`, `gDes g l w = 0` for every `w ∈ multiPerms k`. -/
theorem gDes_eq_zero_of_lt {n g l : ℕ} {k : Fin n → ℕ} {w : List ℕ}
    (hw : w ∈ multiPerms k) (hn : n < g + l) :
    gDes g l w = 0 := by
  rw [gDes_def, gDesSet_eq_empty_of_lt hw hn, Finset.card_empty]

/-- When `n < g + l`, `gExc g l w = 0` for every `w ∈ multiPerms k`. -/
theorem gExc_eq_zero_of_lt {n g l : ℕ} {k : Fin n → ℕ} {w : List ℕ}
    (hw : w ∈ multiPerms k) (hn : n < g + l) :
    gExc g l w = 0 := by
  rw [gExc_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro idx _ ⟨hgap, hl⟩
  have hw_bnd := mem_of_mem_multiPerms hw (List.getElem_mem idx.2); omega

/-- When `n < g + l`, `gInvSet g l w = invSet w` for every `w ∈ multiPerms k`. -/
theorem gInvSet_eq_invSet_of_lt {n g l : ℕ} {k : Fin n → ℕ} {w : List ℕ}
    (hw : w ∈ multiPerms k) (hn : n < g + l) :
    gInvSet g l w = invSet w := by
  ext p; simp only [mem_gInvSet_iff, mem_invSet_iff]
  refine exists_congr fun h1 ↦ exists_congr fun h2 ↦ exists_congr fun h3 ↦ ?_
  have hw1 := mem_of_mem_multiPerms hw (List.getElem_mem (by omega : p.1 - 1 < w.length)); omega

/-- When `n < g + l`, `gMaj g l w = inv w` for every `w ∈ multiPerms k`. -/
theorem gMaj_eq_inv_of_lt {n g l : ℕ} {k : Fin n → ℕ} {w : List ℕ}
    (hw : w ∈ multiPerms k) (hn : n < g + l) :
    gMaj g l w = inv w := by
  rw [gMaj_def, gDesSet_eq_empty_of_lt hw hn, gInvSet_eq_invSet_of_lt hw hn,
    Finset.sum_empty, zero_add, inv_def]

/-! #### Concrete Worked Examples from Section 1 -/

private lemma lexNormalForm_eq_of_perm {w u : List ℕ} (hp : w.Perm u)
    (hu : u.Pairwise (· ≤ ·)) : w.lexNormalForm = u :=
  (List.lexNormalForm_eq_iff_perm.mpr hp).trans (List.lexNormalForm_eq_self_iff.mpr hu)

private lemma image_univ_filter_eq_of_list {m : ℕ} {p : Fin m → Prop} [DecidablePred p]
    {f : Fin m → ℕ} {L : List ℕ} {s : Finset ℕ}
    (hL : ((List.finRange m).filter fun x ↦ decide (p x)).map f = L)
    (hs : ∀ x, x ∈ L ↔ x ∈ s) : (Finset.univ.filter p).image f = s := by
  ext x; simp [← hs, ← hL]

private lemma univ_filter_card_eq_length {m : ℕ} (p : Fin m → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card = ((List.finRange m).filter fun x ↦ decide (p x)).length := by
  let L := (List.finRange m).filter fun x ↦ decide (p x)
  have hto : L.toFinset = Finset.univ.filter p := by ext x; simp [L]
  rw [← hto, List.toFinset_card_of_nodup ((List.nodup_finRange m).filter _)]

private lemma card_gInvSet_eq_sum (g l : ℕ) (w : List ℕ) :
    (gInvSet g l w).card =
      ((List.finRange w.length).map fun i ↦
        ((List.finRange w.length).filter fun j ↦
          decide ((i < j ∧ w[j.1]'j.2 < w[i.1]'i.2) ∧
            (w[j.1]'j.2 < l ∨ w[i.1]'i.2 < w[j.1]'j.2 + g))).length).sum := by
  rw [gInvSet_def, Finset.card_image_of_injective _ (pair_val_succ_injective w.length),
    Finset.card_filter, Fintype.sum_prod_type]
  simp_rw [← Finset.card_filter]; rw [Fin.sum_univ_def]
  exact congrArg List.sum (List.map_congr_left fun i _ ↦ univ_filter_card_eq_length _)

private lemma excpFinSet_of_lexNormalForm {w u : List ℕ} (hu : w.lexNormalForm = u)
    (hlen : w.length = u.length) :
    excpFinSet w = Finset.univ.filter fun idx : Fin w.length ↦
      u[idx.1]'(hlen ▸ idx.2) < w[idx.1] := by
  ext idx; simp only [mem_excpFinSet_iff, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [List.getElem_of_eq hu]

private lemma gExcpFinSet_of_lexNormalForm (g l : ℕ) {w u : List ℕ} (hu : w.lexNormalForm = u)
    (hlen : w.length = u.length) :
    gExcpFinSet g l w = Finset.univ.filter fun idx : Fin w.length ↦
      u[idx.1]'(hlen ▸ idx.2) + g ≤ w[idx.1] ∧ l ≤ w[idx.1] := by
  ext idx; simp only [mem_gExcpFinSet_iff, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [List.getElem_of_eq hu]

private lemma gExc_eq_length_of_lexNormalForm (g l : ℕ) {w u : List ℕ} (hu : w.lexNormalForm = u)
    (hlen : w.length = u.length) :
    gExc g l w =
      ((List.finRange w.length).filter fun idx ↦
        decide (u[idx.1]'(hlen ▸ idx.2) + g ≤ w[idx.1] ∧ l ≤ u[idx.1]'(hlen ▸ idx.2))).length := by
  rw [gExc_def, ← univ_filter_card_eq_length]; congr 1; ext idx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rw [List.getElem_of_eq hu]

private lemma extractSubword_univ_filter {α : Type*} (w : List α) (p : Fin w.length → Prop)
    [DecidablePred p] :
    w.extractSubword (Finset.univ.filter p) =
      ((List.finRange w.length).filter fun i ↦ decide (p i)).map fun i ↦ w[i.1] := by
  rw [extractSubword_eq_map_filter_finRange]
  exact congrArg (List.map _) (List.filter_congr fun i _ ↦ by simp)

private lemma extractSubword_compl_univ_filter {α : Type*} (w : List α)
    (p : Fin w.length → Prop) [DecidablePred p] :
    w.extractSubword (Finset.univ.filter p)ᶜ =
      ((List.finRange w.length).filter fun i ↦ decide (¬ p i)).map fun i ↦ w[i.1] := by
  rw [extractSubword_eq_map_filter_finRange]
  exact congrArg (List.map _) (List.filter_congr fun i _ ↦ by simp)

/-- Concrete evaluation of the classical and $(g, \ell)$-refined statistics on
$w = 4121155325$. -/
theorem example_word_4121155325 :
    let w := [4, 1, 2, 1, 1, 5, 5, 3, 2, 5]
    desSet w = {1, 3, 7, 8} ∧
      des w = 4 ∧
      maj w = 19 ∧
      inv w = 13 ∧
      imv w = 20 ∧
      gDesSet 2 3 w = {7} ∧
      gDes 2 3 w = 1 ∧
      (gInvSet 2 3 w).card = 11 ∧
      gMaj 2 3 w = 18 ∧
      excpSet w = {1, 3, 6, 7} ∧
      exc w = 4 ∧
      excWord w = [4, 2, 5, 5] ∧
      nexcWord w = [1, 1, 1, 3, 2, 5] ∧
      den w = 20 := by
  dsimp only
  set w := [4, 1, 2, 1, 1, 5, 5, 3, 2, 5]
  have hlex : w.lexNormalForm = [1, 1, 1, 2, 2, 3, 4, 5, 5, 5] :=
    lexNormalForm_eq_of_perm (by decide) (by decide)
  have hexcpFin := excpFinSet_of_lexNormalForm hlex rfl
  have hdes : desSet w = {1, 3, 7, 8} := by
    rw [desSet_def]; exact image_univ_filter_eq_of_list (L := [1, 3, 7, 8]) (by decide) (by simp)
  have hgdes : gDesSet 2 3 w = {7} := by
    rw [gDesSet_def]; exact image_univ_filter_eq_of_list (L := [7]) (by decide) (by simp)
  have hginv : (gInvSet 2 3 w).card = 11 := by rw [card_gInvSet_eq_sum]; decide
  have hexcp : excpSet w = {1, 3, 6, 7} := by
    rw [excpSet_def, hexcpFin]
    exact image_univ_filter_eq_of_list (L := [1, 3, 6, 7]) (by decide) (by simp)
  have hexcw : excWord w = [4, 2, 5, 5] := by
    rw [excWord_def, hexcpFin, extractSubword_univ_filter]; decide
  have hnexcw : nexcWord w = [1, 1, 1, 3, 2, 5] := by
    rw [nexcWord_def, hexcpFin, extractSubword_compl_univ_filter]; decide
  refine ⟨hdes, ?_, ?_, by simp [w, inv_cons], by simp [w, imv_cons], hgdes, ?_, hginv, ?_,
    hexcp, ?_, hexcw, hnexcw, ?_⟩
  · rw [des_def, hdes]; simp
  · rw [maj_def, hdes]; simp
  · rw [gDes_def, hgdes]; simp
  · rw [gMaj_def, hgdes, hginv]; simp
  · rw [exc_def, hexcp]; simp
  · rw [den_def, hexcp, hexcw, hnexcw]; simp [imv_cons, inv_cons]

/-- Concrete evaluation of the $(g, \ell)$-refined Denert and excedance statistics on
$w = 4231156125$. -/
theorem example_word_4231156125 :
    let w := [4, 2, 3, 1, 1, 5, 6, 1, 2, 5]
    gExcpSet 2 4 w = {1, 6, 7} ∧
      gExcWord 2 4 w = [4, 5, 6] ∧
      gNexcWord 2 4 w = [2, 3, 1, 1, 1, 2, 5] ∧
      denGapCount 2 w 1 = 1 ∧
      denGapCount 2 w 6 = 1 ∧
      denGapCount 2 w 7 = 2 ∧
      gDen 2 4 w = 25 ∧
      gExc 2 4 w = 1 := by
  dsimp only
  set w := [4, 2, 3, 1, 1, 5, 6, 1, 2, 5]
  have hlex : w.lexNormalForm = [1, 1, 1, 2, 2, 3, 4, 5, 5, 6] :=
    lexNormalForm_eq_of_perm (by decide) (by decide)
  have hgexcpFin := gExcpFinSet_of_lexNormalForm 2 4 hlex rfl
  have hgexcp : gExcpSet 2 4 w = {1, 6, 7} := by
    rw [gExcpSet_def, hgexcpFin]
    exact image_univ_filter_eq_of_list (L := [1, 6, 7]) (by decide) (by simp)
  have hgexcw : gExcWord 2 4 w = [4, 5, 6] := by
    rw [gExcWord_def, hgexcpFin, extractSubword_univ_filter]; decide
  have hgnexcw : gNexcWord 2 4 w = [2, 3, 1, 1, 1, 2, 5] := by
    rw [gNexcWord_def, hgexcpFin, extractSubword_compl_univ_filter]; decide
  have hb1 : denGapCount 2 w 1 = 1 := by
    rw [denGapCount_eq_countP 2 w (by decide) (by decide)]; decide
  have hb6 : denGapCount 2 w 6 = 1 := by
    rw [denGapCount_eq_countP 2 w (by decide) (by decide)]; decide
  have hb7 : denGapCount 2 w 7 = 2 := by
    rw [denGapCount_eq_countP 2 w (by decide) (by decide)]; decide
  have hgexc : gExc 2 4 w = 1 := by
    rw [gExc_eq_length_of_lexNormalForm 2 4 hlex rfl]; decide
  refine ⟨hgexcp, hgexcw, hgnexcw, hb1, hb6, hb7, ?_, hgexc⟩
  rw [gDen_def, hgexcp, hgexcw, hgnexcw, Finset.sum_insert (by simp),
    Finset.sum_insert (by simp), Finset.sum_singleton, hb1, hb6, hb7]
  simp [imv_cons, inv_cons]

end ExcedanceDenert

end Papers.arxiv_2601_20201
