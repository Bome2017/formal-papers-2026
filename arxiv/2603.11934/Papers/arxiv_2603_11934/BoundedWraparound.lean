module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Gabric, Wazed Imam, Lukas Janik
   Jones, Joe Sawada, "Decoding universal cycles for t-subsets and t-multisets by decoding
   bounded-weight de Bruijn sequences", arXiv:2603.11934 (v1), https://arxiv.org/abs/2603.11934v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_11934.GranddaddyDecoding

/-!
# Degenerate Cases and Bounded-Weight Wraparound Substrings of $\mathcal{G}_k(n, w^\uparrow)$

Formalizes the boundary/degenerate cases ($w = kn$, $kn < w$), the lexicographically smallest
bounded-weight necklace `firstActualNecklace` ($\alpha_1 \in \mathbf{N}_k(n, w^\uparrow)$), and
the bounded wraparound strings `boundedWraparound` from Section 4 (`\label{sec:bounded}`, lines
360–400) of Gabric, Imam, Janik-Jones, and Sawada (`arXiv:2603.11934v1`) under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2603_11934.lowerWeightNecklaces_eq_singleton_of_eq`,
  `Papers.arxiv_2603_11934.boundedGranddaddy_eq_singleton_of_eq`,
  `Papers.arxiv_2603_11934.isUniversalCycle_boundedGranddaddy_of_eq`,
  `Papers.arxiv_2603_11934.isUniversalCycle_boundedGranddaddy_of_gt`.
- `Papers.arxiv_2603_11934.firstActualNecklace`,
  `Papers.arxiv_2603_11934.firstActualNecklace_mem_lowerWeightNecklaces`,
  `Papers.arxiv_2603_11934.firstActualNecklace_isPrefix_boundedGranddaddy`,
  `Papers.arxiv_2603_11934.firstActualNecklace_eq_firstNecklace`,
  `Papers.arxiv_2603_11934.firstActualNecklace_eq_replicate_one`.
- `Papers.arxiv_2603_11934.boundedWraparound`,
  `Papers.arxiv_2603_11934.length_boundedWraparound`,
  `Papers.arxiv_2603_11934.boundedWraparound_mem_lowerWeightStrings`,
  `Papers.arxiv_2603_11934.cyclicSubstring_boundedGranddaddy_wraparound`,
  `Papers.arxiv_2603_11934.notMem_granddaddyWraparound_of_notMem_boundedWraparound`.

## Source correspondence

- `subset.tex` (`arXiv:2603.11934v1`), Section 4 (lines 360–400).

## Formalization Notes

None in this module; see `Papers/arxiv_2603_11934/README.md` (`## Formalization Notes`) for compiled
statement notes.
-/

public section

namespace Papers.arxiv_2603_11934

open Finset

/-! ### Private list, power, and necklace helpers -/

private theorem getD_eq_getElem {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

private theorem getElem_congr_idx {α : Type*} (l : List α) {i j : ℕ} (h : i = j)
    (hi : i < l.length) : l[i] = l[j]'(h ▸ hi) := by subst h; rfl

private theorem headD_eq_head {α : Type*} {l : List α} (h : l ≠ []) (d : α) :
    l.headD d = l.head h := by
  cases l with
  | nil => exact absurd rfl h
  | cons _ _ => rfl

private theorem replicate_le_of_forall_ge {s : List ℕ} {a : ℕ} (h : ∀ x ∈ s, a ≤ x) :
    List.replicate s.length a ≤ s := by
  by_contra hgt; push Not at hgt
  rcases List.lt_iff_strictPrefix_or_exists.mp hgt with hsp | ⟨idx, hidx, _, hlt⟩
  · exact absurd (List.length_replicate (n := s.length) (a := a)).symm hsp.length_lt.ne
  · rw [List.length_replicate, min_self] at hidx; rw [List.getElem_replicate] at hlt
    exact not_le_of_gt hlt (h _ (List.getElem_mem hidx))

private theorem eq_take_of_isPrefix {u v : List ℕ} (h : u <+: v) : u = v.take u.length := by
  rcases h with ⟨w, rfl⟩; exact List.take_left.symm

private theorem pairwise_lt_getElem {l : List (List ℕ)} (hl : l.Pairwise (· < ·)) {a b : ℕ}
    (hab : a < b) (hb : b < l.length) : l[a] < l[b] :=
  List.pairwise_iff_getElem.mp hl a b (by omega) hb hab

private theorem headD_le_of_pairwise_lt {l : List (List ℕ)} (hl : l.Pairwise (· < ·)) {x : List ℕ}
    (hx : x ∈ l) : l.headD [] ≤ x := by
  cases l with
  | nil => cases hx
  | cons a t =>
    simp only [List.headD_cons]
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact le_rfl
    · exact ((List.pairwise_cons.mp hl).1 x hxt).le

private theorem headD_eq_of_pairwise_lt_of_least {l : List (List ℕ)} (hl : l.Pairwise (· < ·))
    {m : List ℕ} (hm : m ∈ l) (hle : ∀ x ∈ l, m ≤ x) : l.headD [] = m := by
  cases l with
  | nil => cases hm
  | cons a t =>
    simp only [List.headD_cons]
    exact le_antisymm (headD_le_of_pairwise_lt hl hm) (hle a List.mem_cons_self)

private theorem ap_eq_of_lyndon_wordPow {t s : List ℕ} {j : ℕ}
    (ht_lynd : t ≠ [] ∧ ∀ r < t.length, 0 < r → t < t.rotate r)
    (hj : 1 ≤ j) (hpow : wordPow t j = s) : ap s = t := by
  have ht : List.IsLyndon t :=
    List.isLyndon_iff_lt_rotate.mpr ⟨ht_lynd.1, fun r hr0 hr ↦ ht_lynd.2 r hr hr0⟩
  rcases isNecklace_and_isAperiodic_iff_isLyndon.mpr ht with ⟨ht_neck, ht_ap⟩
  have hs_ne : s ≠ [] := by
    rw [← hpow]
    exact List.ne_nil_of_length_pos
      (by rw [length_wordPow]; exact Nat.mul_pos hj (List.length_pos_of_ne_nil ht_neck.ne_nil))
  have hle₁ := length_ap_le_of_wordPow ht_neck.ne_nil hj hpow
  have hd_pos : 1 ≤ t.length / (ap s).length := Nat.div_pos hle₁ (length_ap_pos hs_ne)
  have ht_pow := (eq_wordPow_ap_of_wordPow ht_neck.ne_nil hj hpow).symm
  have hle₂ := length_ap_le_of_wordPow (ap_ne_nil hs_ne) hd_pos ht_pow
  rw [(isAperiodic_iff.mp ht_ap).2] at hle₂
  have htake : s.take t.length = t := by
    rw [← hpow]; simpa only [Nat.one_mul, wordPow_one] using take_mul_wordPow t hj
  rw [ap_eq_take_length_ap, le_antisymm hle₁ hle₂, htake]

/-- The aperiodic prefix of a constant word $\mathtt{a}^n$ ($1 \le n$) is $[\mathtt{a}]$. -/
theorem ap_replicate {n : ℕ} (hn : 1 ≤ n) (a : ℕ) : ap (List.replicate n a) = [a] := by
  have hpow : wordPow [a] n = List.replicate n a := by
    induction n with
    | zero => omega
    | succ m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp
      · rw [wordPow_succ, ih hm, List.singleton_append, List.replicate_succ]
  exact ap_eq_of_lyndon_wordPow (by simp) hn hpow

/-- The aperiodic prefix of a single-letter word $[\mathtt{a}]$ is $[\mathtt{a}]$. -/
theorem ap_singleton (a : ℕ) : ap [a] = [a] := by
  simpa only [List.replicate_one] using ap_replicate (n := 1) le_rfl a

/-- Every length-$n$ cyclic substring of a singleton cycle $[\mathtt{a}]$ is $\mathtt{a}^n$. -/
theorem cyclicSubstring_replicate (n a r : ℕ) :
    cyclicSubstring [a] n r = List.replicate n a := by
  apply List.ext_getElem (by simp)
  intro i hi _
  rw [length_cyclicSubstring] at hi
  simp only [cyclicSubstring_def, List.getElem_map, List.length_singleton,
    Nat.mod_one, List.getD_cons_zero, List.getElem_replicate]

/-! ### Degenerate and boundary cases ($w = kn$, $kn < w$) -/

/-- For $1 \le k$ and $1 \le n$, $\mathbf{N}_k(n, (kn)^\uparrow) = [\mathtt{k}^n]$. -/
theorem lowerWeightNecklaces_eq_singleton_of_eq {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    lowerWeightNecklaces k n (k * n) = [List.replicate n k] := by
  rw [lowerWeightNecklaces_def, lowerWeightStrings_eq_singleton_of_eq hk n, Finset.filter_singleton,
    ite_eq_left_iff.mpr (fun h ↦ absurd (isNecklace_replicate hn k) h), Finset.sort_singleton]

/-- For $1 \le k$ and $1 \le n$, $\mathcal{G}_k(n, (kn)^\uparrow) = [\mathtt{k}]$. -/
theorem boundedGranddaddy_eq_singleton_of_eq {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    boundedGranddaddy k n (k * n) = [k] := by
  rw [boundedGranddaddy_def, lowerWeightNecklaces_eq_singleton_of_eq hk hn,
    List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
    ap_replicate hn k]

/-- For $1 \le k$ and $1 \le n$, $\mathcal{G}_k(n, (kn)^\uparrow)$ is a universal cycle for
$\mathbf{S}_k(n, (kn)^\uparrow)$. -/
theorem isUniversalCycle_boundedGranddaddy_of_eq {k n : ℕ} (hk : 1 ≤ k) (_hn : 1 ≤ n) :
    IsUniversalCycle (boundedGranddaddy k n (k * n)) n (lowerWeightStrings k n (k * n)) := by
  rw [isUniversalCycle_iff, boundedGranddaddy_eq_singleton_of_eq hk _hn,
    lowerWeightStrings_eq_singleton_of_eq hk n]
  refine ⟨by simp, fun s hs ↦ ?_⟩
  rw [Finset.mem_singleton.mp hs]
  refine ⟨1, ⟨⟨le_rfl, le_rfl⟩, cyclicSubstring_replicate n k 1⟩, fun r ⟨hr, _⟩ ↦ ?_⟩
  simp only [List.length_singleton] at hr; omega

/-- When $kn < w$, $\mathcal{G}_k(n, w^\uparrow) = []$ is vacuously a universal cycle for
$\mathbf{S}_k(n, w^\uparrow) = \emptyset$. -/
theorem isUniversalCycle_boundedGranddaddy_of_gt {k n w : ℕ} (hw : k * n < w) :
    IsUniversalCycle (boundedGranddaddy k n w) n (lowerWeightStrings k n w) := by
  have hL : lowerWeightNecklaces k n w = [] := by
    rw [lowerWeightNecklaces_def, lowerWeightStrings_eq_empty_of_gt hw]; simp
  rw [isUniversalCycle_iff, boundedGranddaddy_def, hL, lowerWeightStrings_eq_empty_of_gt hw]
  simp

/-! ### First necklace $\alpha_1$ and bounded wraparound strings -/

/-- The lexicographically first necklace $\alpha_1$ in $\mathbf{N}_k(n, w^\uparrow)$
(defaulting to `[]` if empty). -/
def firstActualNecklace (k n w : ℕ) : List ℕ := (lowerWeightNecklaces k n w).headD []

theorem firstActualNecklace_def (k n w : ℕ) :
    firstActualNecklace k n w = (lowerWeightNecklaces k n w).headD [] := by rfl

/-- For $1 \le k$, $1 \le n$, and $w \le kn$, $\mathbf{N}_k(n, w^\uparrow)$ is nonempty. -/
theorem lowerWeightNecklaces_ne_nil {k n w : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (hw : w ≤ k * n) :
    lowerWeightNecklaces k n w ≠ [] := by
  intro hnil
  have hmem : List.replicate n k ∈ lowerWeightNecklaces k n w := by
    rw [mem_lowerWeightNecklaces_iff, mem_lowerWeightStrings_iff]
    refine ⟨⟨⟨List.length_replicate, fun x hx ↦ ?_⟩, ?_⟩, isNecklace_replicate hn k⟩
    · rw [List.eq_of_mem_replicate hx]; omega
    · rw [weight_replicate, Nat.mul_comm]; exact hw
  rw [hnil] at hmem; cases hmem

/-- For $1 \le k$, $1 \le n$, and $w \le kn$, `firstActualNecklace k n w` belongs to
$\mathbf{N}_k(n, w^\uparrow)$. -/
theorem firstActualNecklace_mem_lowerWeightNecklaces {k n w : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (hw : w ≤ k * n) : firstActualNecklace k n w ∈ lowerWeightNecklaces k n w := by
  rw [firstActualNecklace_def]
  cases hL : lowerWeightNecklaces k n w with
  | nil => exact absurd hL (lowerWeightNecklaces_ne_nil hk hn hw)
  | cons a _ => simp

/-- For $1 \le k$, $1 \le n$, and $w \le kn$, `firstActualNecklace k n w` is a necklace. -/
theorem firstActualNecklace_isNecklace {k n w : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (hw : w ≤ k * n) : IsNecklace (firstActualNecklace k n w) :=
  (mem_lowerWeightNecklaces_iff.mp (firstActualNecklace_mem_lowerWeightNecklaces hk hn hw)).2

/-- For $1 \le k$, $1 \le n$, and $w \le kn$, `firstActualNecklace k n w` has length $n$. -/
theorem length_firstActualNecklace {k n w : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (hw : w ≤ k * n) : (firstActualNecklace k n w).length = n :=
  (mem_lowerWeightStrings_iff.mp
    (mem_lowerWeightNecklaces_iff.mp
      (firstActualNecklace_mem_lowerWeightNecklaces hk hn hw)).1).1.1

/-- `firstActualNecklace k n w` is lexicographically at most every necklace in
$\mathbf{N}_k(n, w^\uparrow)$. -/
theorem firstActualNecklace_le_of_mem_lowerWeightNecklaces {k n w : ℕ} {α : List ℕ}
    (hα : α ∈ lowerWeightNecklaces k n w) : firstActualNecklace k n w ≤ α :=
  headD_le_of_pairwise_lt (pairwise_lt_lowerWeightNecklaces k n w) hα

/-- For $1 \le n$ and $\mathbf{s} \in \mathbf{S}_k(n, w^\uparrow)$,
`firstActualNecklace k n w ≤ neck s`. -/
theorem firstActualNecklace_le_neck {k n w : ℕ} (hn : 1 ≤ n) {s : List ℕ}
    (hs : s ∈ lowerWeightStrings k n w) : firstActualNecklace k n w ≤ neck s := by
  have hslen : s.length = n := (mem_lowerWeightStrings_iff.mp hs).1.1
  exact firstActualNecklace_le_of_mem_lowerWeightNecklaces
    (mem_lowerWeightNecklaces_iff.mpr ⟨neck_mem_lowerWeightStrings hs,
      isNecklace_neck (List.ne_nil_of_length_pos (by omega))⟩)

/-- For $1 < k$, $1 < n$, and $w < kn$, `firstActualNecklace k n w` is a prefix of
$\mathcal{G}_k(n, w^\uparrow)$. -/
theorem firstActualNecklace_isPrefix_boundedGranddaddy {k n w : ℕ} (hn : 1 < n) (hk : 1 < k)
    (hw : w < k * n) : firstActualNecklace k n w <+: boundedGranddaddy k n w := by
  rcases isPrefix_head_boundedGranddaddy hn hk hw with ⟨hne, hpref⟩
  rwa [firstActualNecklace_def, headD_eq_head hne]

/-- For $1 < k$, $1 < n$, and $n < w < kn$, `firstActualNecklace k n w = firstNecklace k n w`. -/
theorem firstActualNecklace_eq_firstNecklace {k n w : ℕ} (hn : 1 < n) (hk : 1 < k)
    (hnw : n < w) (hwkn : w < k * n) : firstActualNecklace k n w = firstNecklace k n w := by
  rcases firstNecklace_spec hn hk hnw hwkn with ⟨hne, hhead, _, _⟩
  rw [firstActualNecklace_def, headD_eq_head hne, hhead]

/-- For $1 \le k$, $1 \le n$, and $w \le n$, `firstActualNecklace k n w` equals $\mathtt{1}^n$. -/
theorem firstActualNecklace_eq_replicate_one {k n w : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (hw : w ≤ n) : firstActualNecklace k n w = List.replicate n 1 := by
  have hmem : List.replicate n 1 ∈ lowerWeightNecklaces k n w := by
    rw [mem_lowerWeightNecklaces_iff, mem_lowerWeightStrings_iff]
    refine ⟨⟨⟨List.length_replicate, fun x hx ↦ ?_⟩, ?_⟩, isNecklace_replicate hn 1⟩
    · rw [List.eq_of_mem_replicate hx]; omega
    · simpa [weight_replicate] using hw
  rw [firstActualNecklace_def]
  refine headD_eq_of_pairwise_lt_of_least (pairwise_lt_lowerWeightNecklaces k n w) hmem
    fun α hα ↦ ?_
  have hlen := (mem_lowerWeightStrings_iff.mp (mem_lowerWeightNecklaces_iff.mp hα).1).1.1
  have hsym := (mem_lowerWeightStrings_iff.mp (mem_lowerWeightNecklaces_iff.mp hα).1).1.2
  simpa only [hlen] using replicate_le_of_forall_ge fun x hx ↦ (hsym x hx).1

private theorem firstActualNecklace_head_lt {k n w : ℕ} (hk : 1 < k) (hn : 1 < n)
    (hw : w < k * n) :
    (firstActualNecklace k n w)[0]'(by rw [length_firstActualNecklace hk.le hn.le hw.le]; omega) <
      k := by
  rcases last_two_lowerWeightNecklaces hn hk hw with ⟨hm, _, hlast, _, _, _⟩
  set L := lowerWeightNecklaces k n w
  have hm' : 2 ≤ L.length := hm
  have h0_lt_last : L[0] < L[L.length - 1] := pairwise_lt_getElem
    (pairwise_lt_lowerWeightNecklaces k n w) (Nat.sub_pos_of_lt hm')
    (Nat.sub_lt (Nat.zero_lt_of_lt hm') Nat.zero_lt_one)
  have hα₁_lt : firstActualNecklace k n w < List.replicate n k := by
    rw [firstActualNecklace_def, headD_eq_head (lowerWeightNecklaces_ne_nil hk.le hn.le hw.le),
      List.head_eq_getElem_zero]
    rwa [hlast, lastNecklace_def] at h0_lt_last
  have hα₁_mem := firstActualNecklace_mem_lowerWeightNecklaces hk.le hn.le hw.le
  rcases mem_lowerWeightNecklaces_iff.mp hα₁_mem with ⟨hα₁_lws, hα₁_neck⟩
  rcases mem_lowerWeightStrings_iff.mp hα₁_lws with ⟨⟨hα₁_len, hα₁_sym⟩, _⟩
  rcases List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos (by omega :
    0 < (firstActualNecklace k n w).length)) with ⟨a, t, hα₁⟩
  simp only [hα₁, List.getElem_cons_zero]
  by_contra hge
  have hak : a = k := le_antisymm (hα₁_sym a (by simp [hα₁])).2 (by omega)
  have hrep : firstActualNecklace k n w = List.replicate n k := by
    apply List.ext_getElem (by simp [hα₁_len])
    intro i hi _
    rw [List.getElem_replicate]
    rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hi_pos
    · simp [hα₁, hak]
    · have hmem_t : (firstActualNecklace k n w)[i] ∈ t := by
        have hi' : i - 1 < t.length := by simp [hα₁] at hi; omega
        have hget : (firstActualNecklace k n w)[i] = t[i - 1] := by
          simp only [hα₁]; cases i with | zero => omega | succ m => rfl
        exact hget ▸ List.getElem_mem hi'
      have hle_a : a ≤ (firstActualNecklace k n w)[i] := (hα₁ ▸ hα₁_neck).head_le_of_mem hmem_t
      have hle_k : (firstActualNecklace k n w)[i] ≤ k := (hα₁_sym _ (List.getElem_mem hi)).2
      omega
  exact hα₁_lt.ne hrep

/-- The bounded wraparound string $\mathtt{k}^{n-j} \mathtt{a}_1 \cdots \mathtt{a}_j$
($0 \le j < n$), where $\alpha_1 = \mathtt{a}_1 \cdots \mathtt{a}_n$ is the first necklace in
$\mathbf{N}_k(n, w^\uparrow)$. -/
def boundedWraparound (k n w j : ℕ) : List ℕ :=
  List.replicate (n - j) k ++ (firstActualNecklace k n w).take j

theorem boundedWraparound_def (k n w j : ℕ) :
    boundedWraparound k n w j =
      List.replicate (n - j) k ++ (firstActualNecklace k n w).take j := by rfl

/-- For $1 \le k$, $1 \le n$, $w \le kn$, and $j \le n$, `boundedWraparound k n w j` has length
$n$. -/
theorem length_boundedWraparound {k n w j : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (hw : w ≤ k * n)
    (hj : j ≤ n) : (boundedWraparound k n w j).length = n := by
  simp [boundedWraparound_def, length_firstActualNecklace hk hn hw, min_eq_left hj]; omega

/-- For $1 \le k$, $1 \le n$, $w \le kn$, and $j \le n$, `boundedWraparound k n w j` belongs to
$\mathbf{S}_k(n, w^\uparrow)$. -/
theorem boundedWraparound_mem_lowerWeightStrings {k n w j : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (hw : w ≤ k * n) (hj : j ≤ n) :
    boundedWraparound k n w j ∈ lowerWeightStrings k n w := by
  have hα₁_mem := firstActualNecklace_mem_lowerWeightNecklaces hk hn hw
  rcases mem_lowerWeightStrings_iff.mp (mem_lowerWeightNecklaces_iff.mp hα₁_mem).1 with
    ⟨⟨hα₁_len, hα₁_sym⟩, hα₁_wt⟩
  refine mem_lowerWeightStrings_iff.mpr ⟨⟨length_boundedWraparound hk hn hw hj, fun x hx ↦ ?_⟩, ?_⟩
  · simp only [boundedWraparound_def, List.mem_append, List.mem_replicate] at hx
    rcases hx with ⟨_, rfl⟩ | hx_take
    · exact ⟨hk, le_rfl⟩
    · exact hα₁_sym x (List.mem_of_mem_take hx_take)
  · have hdrop_wt : weight ((firstActualNecklace k n w).drop j) ≤ (n - j) * k := by
      have hdrop_len : ((firstActualNecklace k n w).drop j).length = n - j := by
        rw [List.length_drop, hα₁_len]
      have hle := weight_le_of_getElem (s := (firstActualNecklace k n w).drop j)
        (φ := List.replicate (n - j) k) (by simp [hdrop_len]) fun i hi ↦ by
          rw [List.getElem_replicate]
          exact (hα₁_sym _ (List.mem_of_mem_drop (List.getElem_mem hi))).2
      simpa only [weight_replicate] using hle
    have hsum := weight_take_add_weight_drop (firstActualNecklace k n w) j
    rw [boundedWraparound_def, weight_append, weight_replicate]
    omega

/-- Injectivity of `boundedWraparound k n w` on `j < n` when $1 < k$, $1 < n$, and $w < kn$. -/
theorem boundedWraparound_injOn {k n w j₁ j₂ : ℕ} (hk : 1 < k) (hn : 1 < n)
    (hw : w < k * n) (hj₁ : j₁ < n) (hj₂ : j₂ < n)
    (h : boundedWraparound k n w j₁ = boundedWraparound k n w j₂) : j₁ = j₂ := by
  wlog hle : j₁ ≤ j₂ generalizing j₁ j₂
  · exact (this hj₂ hj₁ h.symm (Nat.le_of_not_le hle)).symm
  by_contra hne
  have hlt : j₁ < j₂ := lt_of_le_of_ne hle hne
  have hα₁_len := length_firstActualNecklace hk.le hn.le hw.le
  have hget := congrArg (fun l : List ℕ ↦ l[n - j₂]?) h
  have hb1 : n - j₂ < (boundedWraparound k n w j₁).length := by
    rw [length_boundedWraparound hk.le hn.le hw.le hj₁.le]; omega
  have hb2 : n - j₂ < (boundedWraparound k n w j₂).length := by
    rw [length_boundedWraparound hk.le hn.le hw.le hj₂.le]; omega
  rw [List.getElem?_eq_getElem hb1, List.getElem?_eq_getElem hb2, Option.some.injEq] at hget
  simp only [boundedWraparound_def] at hget
  rw [List.getElem_append_left (by simp; omega), List.getElem_replicate,
    List.getElem_append_right (by simp), List.getElem_take] at hget
  simp only [List.length_replicate, Nat.sub_self] at hget
  have h0_lt := firstActualNecklace_head_lt hk hn hw
  omega

/-- For $1 < k$, $1 < n$, and $w < kn$, $n \le S_k(n, w^\uparrow)$. -/
theorem le_cardLowerWeightStrings {k n w : ℕ} (hk : 1 < k) (hn : 1 < n)
    (hw : w < k * n) : n ≤ cardLowerWeightStrings k n w := by
  have hsub : (Finset.range n).image (boundedWraparound k n w) ⊆ lowerWeightStrings k n w := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨j, hj, rfl⟩
    exact boundedWraparound_mem_lowerWeightStrings hk.le hn.le hw.le (Finset.mem_range.mp hj).le
  have hcard : ((Finset.range n).image (boundedWraparound k n w)).card = n := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    exact fun j₁ hj₁ j₂ hj₂ h ↦
      boundedWraparound_injOn hk hn hw (Finset.mem_range.mp hj₁) (Finset.mem_range.mp hj₂) h
  calc n = ((Finset.range n).image (boundedWraparound k n w)).card := hcard.symm
    _ ≤ (lowerWeightStrings k n w).card := Finset.card_le_card hsub
    _ = cardLowerWeightStrings k n w := (cardLowerWeightStrings_def k n w).symm

/-- For $1 < k$, $1 < n$, $w < kn$, and $0 \le j < n$, the length-$n$ cyclic substring of
$\mathcal{G}_k(n, w^\uparrow)$ at $1$-based position $S_k(n, w^\uparrow) - (n - j) + 1$ equals
`boundedWraparound k n w j`. -/
theorem cyclicSubstring_boundedGranddaddy_wraparound {k n w j : ℕ} (hk : 1 < k) (hn : 1 < n)
    (hw : w < k * n) (hj : j < n) :
    cyclicSubstring (boundedGranddaddy k n w) n (cardLowerWeightStrings k n w - (n - j) + 1) =
      boundedWraparound k n w j := by
  set U := boundedGranddaddy k n w
  set S := cardLowerWeightStrings k n w
  set α₁ := firstActualNecklace k n w
  have hn_le_S : n ≤ S := le_cardLowerWeightStrings hk hn hw
  have hU_len : U.length = S := length_boundedGranddaddy k (by omega) w
  have hα₁_len : α₁.length = n := length_firstActualNecklace hk.le hn.le hw.le
  rcases firstActualNecklace_isPrefix_boundedGranddaddy hn hk hw with ⟨u_tail, hu_pref⟩
  rcases isSuffix_replicate_boundedGranddaddy hn hk hw with ⟨u_init, hu_suff⟩
  have hu_init_len : u_init.length = S - n := by
    have := congrArg List.length hu_suff
    rw [List.length_append, List.length_replicate, hU_len] at this; omega
  apply List.ext_getElem
  · rw [length_cyclicSubstring, length_boundedWraparound hk.le hn.le hw.le hj.le]
  intro i hi₁ _
  rw [length_cyclicSubstring] at hi₁
  simp only [cyclicSubstring_def, List.getElem_map, List.getElem_range]
  rw [show S - (n - j) + 1 - 1 = S - (n - j) by omega, hU_len]
  by_cases hlt : i < n - j
  · rw [Nat.mod_eq_of_lt (by omega), getD_eq_getElem U 0 (by rw [hU_len]; omega)]
    have h := congrArg (fun l : List ℕ ↦ l[S - (n - j) + i]?) hu_suff
    have hb1 : S - (n - j) + i < (u_init ++ List.replicate n k).length := by
      rw [hu_suff, hU_len]; omega
    rw [List.getElem?_eq_getElem hb1, List.getElem?_eq_getElem (by rw [hU_len]; omega),
      Option.some.injEq, List.getElem_append_right (by omega), List.getElem_replicate] at h
    rw [← h]; simp only [boundedWraparound_def]
    rw [List.getElem_append_left (by simp only [List.length_replicate]; exact hlt),
      List.getElem_replicate]
  · have hmod : (S - (n - j) + i) % S = i - (n - j) := by
      rw [show S - (n - j) + i = S + (i - (n - j)) by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [hmod, getD_eq_getElem U 0 (by rw [hU_len]; omega)]
    have h := congrArg (fun l : List ℕ ↦ l[i - (n - j)]?) hu_pref
    have hb1 : i - (n - j) < (α₁ ++ u_tail).length := by rw [hu_pref, hU_len]; omega
    rw [List.getElem?_eq_getElem hb1, List.getElem?_eq_getElem (by rw [hU_len]; omega),
      Option.some.injEq, List.getElem_append_left (by rw [hα₁_len]; omega)] at h
    rw [← h]; simp only [boundedWraparound_def]
    rw [List.getElem_append_right (by simp only [List.length_replicate]; omega)]
    simp only [List.length_replicate, List.getElem_take]
    rfl

private theorem boundedWraparound_eq_granddaddyWraparound_of_mem {k n w j : ℕ} (hk : 1 < k)
    (hn : 1 < n) (hw : w < k * n) (hj : j < n)
    (hmem : granddaddyWraparound k n j ∈ lowerWeightStrings k n w) :
    boundedWraparound k n w j = granddaddyWraparound k n j := by
  simp only [boundedWraparound_def, granddaddyWraparound_def]
  congr 1
  by_cases hwn : w ≤ n
  · rw [firstActualNecklace_eq_replicate_one hk.le hn.le hwn, List.take_replicate,
      min_eq_left hj.le]
  · push Not at hwn
    rw [firstActualNecklace_eq_firstNecklace hn hk hwn hw, firstNecklace_def]
    set j₀ := (w - n) / (k - 1)
    set r := (w - n) % (k - 1)
    set x := w - (n - j₀ - 1) - k * j₀
    have hk_mul : ∀ m : ℕ, (k - 1) * m + m = k * m := fun m ↦ by
      calc (k - 1) * m + m = ((k - 1) + 1) * m := by ring
        _ = k * m := by rw [Nat.sub_add_cancel (by omega : 1 ≤ k)]
    have hdiv : (k - 1) * j₀ + r = w - n := Nat.div_add_mod (w - n) (k - 1)
    have hj₀_lt : j₀ < n := Nat.div_lt_of_lt_mul (by have := hk_mul n; omega)
    have hwt : w ≤ (n - j) * k + j := by
      have h := (mem_lowerWeightStrings_iff.mp hmem).2
      simpa [granddaddyWraparound_def, weight_append, weight_replicate] using h
    have hnk : (n - j) * k + j = n + (k - 1) * (n - j) := by
      have := hk_mul (n - j); have := Nat.mul_comm (n - j) k; omega
    have hr_lt : r < k - 1 := Nat.mod_lt _ (by omega)
    have hx_eq : x = r + 1 := by have := hk_mul j₀; omega
    have hineq : (k - 1) * j₀ + r ≤ (k - 1) * (n - j) := by omega
    dsimp only
    rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
    · have hj₀_le : j₀ ≤ n - j := by
        by_contra hgt
        have := Nat.mul_le_mul_left (k - 1) (show n - j + 1 ≤ j₀ by omega)
        rw [Nat.mul_add, Nat.mul_one] at this; omega
      have hx1 : w - (n - j₀ - 1) - k * j₀ = 1 := by change x = 1; omega
      rw [hx1, ← List.replicate_succ',
        List.take_append_of_le_length (by simp only [List.length_replicate]; omega),
        List.take_replicate, min_eq_left (by omega)]
    · have hj₀_lt_nj : j₀ < n - j := by
        by_contra hle
        exact not_lt_of_ge (Nat.mul_le_mul_left (k - 1) (show n - j ≤ j₀ by omega)) (by omega)
      rw [List.append_assoc,
        List.take_append_of_le_length (by simp only [List.length_replicate]; omega),
        List.take_replicate, min_eq_left (by omega)]

/-- Any non-bounded-wraparound string $\mathbf{s} \in \mathbf{S}_k(n, w^\uparrow)$ is also a
non-wraparound string in $\mathbf{S}_k(n)$ for the Granddaddy sequence $\mathcal{G}_k(n)$. -/
theorem notMem_granddaddyWraparound_of_notMem_boundedWraparound {k n w : ℕ} (hk : 1 < k)
    (hn : 1 < n) (hw : w < k * n) {s : List ℕ} (hs : s ∈ lowerWeightStrings k n w)
    (hnw : s ∉ (Finset.range n).image (boundedWraparound k n w)) :
    s ∈ karyStrings k n ∧
      s ∉ (Finset.range n).image (fun j ↦ List.replicate (n - j) k ++ List.replicate j 1) := by
  refine ⟨mem_karyStrings_iff.mpr (mem_lowerWeightStrings_iff.mp hs).1, fun hmem ↦ hnw ?_⟩
  rcases Finset.mem_image.mp hmem with ⟨j, hj, rfl⟩
  refine Finset.mem_image.mpr ⟨j, hj, ?_⟩
  exact (boundedWraparound_eq_granddaddyWraparound_of_mem hk hn hw (Finset.mem_range.mp hj)
    (by simpa [granddaddyWraparound_def] using hs)).trans (granddaddyWraparound_def k n j)

end Papers.arxiv_2603_11934
