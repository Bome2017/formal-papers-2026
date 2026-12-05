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

public import PaperLib.Combinatorics.Words.Lyndon
public import PaperLib.Combinatorics.Words.Period
public import PaperLib.Combinatorics.Words.Unranking
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.Rotate

/-!
# Definitions: Bounded-Weight Strings, Necklaces, Aperiodic Prefixes, and Universal Cycles

Core combinatorial carriers and basic structural lemmas from Sections 1–4 of Gabric, Imam,
Janik-Jones, and Sawada (`arXiv:2603.11934v1`), formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2603_11934.weight`, `Papers.arxiv_2603_11934.karyStrings`,
  `Papers.arxiv_2603_11934.lowerWeightStrings`,
  `Papers.arxiv_2603_11934.cardLowerWeightStrings`,
  `Papers.arxiv_2603_11934.upperWeightStrings`,
  `Papers.arxiv_2603_11934.cardUpperWeightStrings`.
- `Papers.arxiv_2603_11934.wordPow`, `Papers.arxiv_2603_11934.IsNecklace`,
  `Papers.arxiv_2603_11934.rotationsFinset`, `Papers.arxiv_2603_11934.neck`,
  `Papers.arxiv_2603_11934.ap`, `Papers.arxiv_2603_11934.IsAperiodic`,
  `Papers.arxiv_2603_11934.IsPeriodic`.
- `Papers.arxiv_2603_11934.necklaces`, `Papers.arxiv_2603_11934.lowerWeightNecklaces`,
  `Papers.arxiv_2603_11934.granddaddy`, `Papers.arxiv_2603_11934.boundedGranddaddy`,
  `Papers.arxiv_2603_11934.setT`, `Papers.arxiv_2603_11934.countT`,
  `Papers.arxiv_2603_11934.cyclicSubstring`, `Papers.arxiv_2603_11934.IsUniversalCycleFor`,
  `Papers.arxiv_2603_11934.IsUniversalCycle`.

## Source correspondence

- `subset.tex` (`arXiv:2603.11934v1`):
  - Sections 1–2.1 (`\label{sec:back}`, lines 71–255): string sets, weights, necklaces, `neck`,
    `ap`, periodicity, Granddaddy sequences, and universal cycles.
  - Sections 3–4 (lines 331, 452–457): `setT` and `countT` ($T_k(n, w, \alpha)$).

## Formalization Notes

None in this module; see `Papers/arxiv_2603_11934/README.md` (`## Formalization Notes`) for compiled
statement notes.
-/

public section

namespace Papers.arxiv_2603_11934

open Finset

/-! ### $k$-ary strings, weights, and bounded-weight string collections -/

/-- The weight $\mathrm{weight}(\mathbf{s})$ of a string $\mathbf{s}$, defined as the sum of its
symbols. -/
def weight (s : List ℕ) : ℕ := s.sum

theorem weight_def (s : List ℕ) : weight s = s.sum := by rfl
@[simp, grind =] theorem weight_nil : weight [] = 0 := by rfl
@[simp, grind =] theorem weight_cons (a : ℕ) (s : List ℕ) : weight (a :: s) = a + weight s := by
  exact List.sum_cons
@[simp, grind =] theorem weight_append (s t : List ℕ) :
    weight (s ++ t) = weight s + weight t := by
  exact List.sum_append
@[simp, grind =] theorem weight_rotate (s : List ℕ) (r : ℕ) :
    weight (s.rotate r) = weight s := by
  exact (List.rotate_perm s r).sum_eq
@[simp, grind =] theorem weight_replicate (n a : ℕ) :
    weight (List.replicate n a) = n * a := by
  simp [weight]

/-- Splitting a string at index $i$ partitions its weight into prefix and suffix weights. -/
theorem weight_take_add_weight_drop (s : List ℕ) (i : ℕ) :
    weight (s.take i) + weight (s.drop i) = weight s := by
  rw [← weight_append, List.take_append_drop]

private def consPairEmb : (ℕ × List ℕ) ↪ List ℕ where
  toFun p := p.1 :: p.2
  inj' := fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by injection h with h1 h2; exact Prod.ext h1 h2

@[simp] private theorem consPairEmb_apply (p : ℕ × List ℕ) : consPairEmb p = p.1 :: p.2 := rfl

/-- The finite set $\mathbf{S}_k(n)$ of all length-$n$ strings over $\{1, 2, \ldots, k\}$. -/
def karyStrings (k : ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | n + 1 => ((Finset.Icc 1 k) ×ˢ (karyStrings k n)).map consPairEmb

@[simp, grind =] theorem karyStrings_zero (k : ℕ) : karyStrings k 0 = {[]} := by rfl

/-- Membership in $\mathbf{S}_k(n)$: length $n$ with all symbols in $\{1, \ldots, k\}$. -/
@[simp, grind =] theorem mem_karyStrings_iff {k n : ℕ} {s : List ℕ} :
    s ∈ karyStrings k n ↔ s.length = n ∧ ∀ x ∈ s, 1 ≤ x ∧ x ≤ k := by
  induction n generalizing s with
  | zero =>
    simp only [karyStrings_zero, Finset.mem_singleton, List.length_eq_zero_iff]
    exact ⟨fun h ↦ ⟨h, by subst h; simp⟩, fun h ↦ h.1⟩
  | succ n ih =>
    simp only [karyStrings, Finset.mem_map, Finset.mem_product, Finset.mem_Icc, consPairEmb_apply]
    constructor
    · rintro ⟨⟨a, t⟩, ⟨ha, ht⟩, rfl⟩
      rw [ih] at ht
      refine ⟨by simp [ht.1], fun x hx ↦ ?_⟩
      rcases List.mem_cons.mp hx with rfl | hxt
      · exact ha
      · exact ht.2 x hxt
    · rintro ⟨hlen, hmem⟩
      cases s with
      | nil => simp at hlen
      | cons a t =>
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        exact ⟨(a, t), ⟨hmem a List.mem_cons_self,
          ih.mpr ⟨hlen, fun x hx ↦ hmem x (List.mem_cons_of_mem a hx)⟩⟩, rfl⟩

/-- The cardinality of $\mathbf{S}_k(n)$ is $k^n$. -/
@[simp] theorem card_karyStrings (k n : ℕ) : (karyStrings k n).card = k ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [karyStrings, Finset.card_map, Finset.card_product, Nat.card_Icc,
      Nat.add_sub_cancel, ih, pow_succ']

/-- The set $\mathbf{S}_k(n)$ is closed under cyclic rotation. -/
theorem rotate_mem_karyStrings {k n : ℕ} {s : List ℕ} (hs : s ∈ karyStrings k n) (r : ℕ) :
    s.rotate r ∈ karyStrings k n := by
  rw [mem_karyStrings_iff] at hs ⊢
  exact ⟨by rw [List.length_rotate, hs.1], fun x hx ↦ hs.2 x (List.mem_rotate.mp hx)⟩

/-- Pointwise dominance between equal-length strings implies dominance of weights. -/
theorem weight_le_of_getElem {s φ : List ℕ} (hlen : s.length = φ.length)
    (hle : ∀ i (hi : i < s.length), s[i] ≤ φ[i]'(hlen ▸ hi)) : weight s ≤ weight φ := by
  induction s generalizing φ with
  | nil => simp
  | cons a t ih =>
    cases φ with
    | nil => simp at hlen
    | cons b u =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [weight_cons]
      have hab : a ≤ b := by
        have h0 := hle 0 (Nat.succ_pos _)
        simpa only [List.getElem_cons_zero] using h0
      have htu : ∀ i (hi : i < t.length), t[i] ≤ u[i]'(hlen ▸ hi) := fun i hi ↦ by
        have hi' := hle (i + 1) (Nat.succ_lt_succ hi)
        simpa only [List.getElem_cons_succ] using hi'
      exact Nat.add_le_add hab (ih hlen htu)

/-- Pointwise dominance with strict inequality at one position yields strict weight inequality. -/
theorem weight_lt_of_getElem {s φ : List ℕ} (hlen : s.length = φ.length) {idx : ℕ}
    (hidx : idx < s.length) (hle : ∀ i (hi : i < s.length), s[i] ≤ φ[i]'(hlen ▸ hi))
    (hlt : s[idx] < φ[idx]'(hlen ▸ hidx)) : weight s < weight φ := by
  induction s generalizing φ idx with
  | nil => simp at hidx
  | cons a t ih =>
    cases φ with
    | nil => simp at hlen
    | cons b u =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [weight_cons]
      have hab : a ≤ b := by
        have h0 := hle 0 (Nat.succ_pos _)
        simpa only [List.getElem_cons_zero] using h0
      have htu : ∀ i (hi : i < t.length), t[i] ≤ u[i]'(hlen ▸ hi) := fun i hi ↦ by
        have hi' := hle (i + 1) (Nat.succ_lt_succ hi)
        simpa only [List.getElem_cons_succ] using hi'
      cases idx with
      | zero =>
        have hlt0 : a < b := by simpa only [List.getElem_cons_zero] using hlt
        exact Nat.add_lt_add_of_lt_of_le hlt0 (weight_le_of_getElem hlen htu)
      | succ i =>
        have hlt' : t[i]'(by simpa using hidx) < u[i]'(by simpa [hlen] using hidx) := by
          simpa only [List.getElem_cons_succ] using hlt
        exact Nat.add_lt_add_of_le_of_lt hab (ih hlen (by simpa using hidx) htu hlt')

private theorem weight_le_mul_length {k : ℕ} {s : List ℕ} (h : ∀ x ∈ s, x ≤ k) :
    weight s ≤ k * s.length := by
  have hle := weight_le_of_getElem (s := s) (φ := List.replicate s.length k) (by simp)
    fun i hi ↦ by
      rw [List.getElem_replicate]
      exact h _ (List.getElem_mem hi)
  simpa only [weight_replicate, Nat.mul_comm] using hle

/-- Every string $\mathbf{s} \in \mathbf{S}_k(n)$ has weight between $n$ and $kn$. -/
theorem weight_bounds_of_mem_karyStrings {k n : ℕ} {s : List ℕ} (hs : s ∈ karyStrings k n) :
    n ≤ weight s ∧ weight s ≤ k * n := by
  rcases mem_karyStrings_iff.mp hs with ⟨rfl, hmem⟩
  refine ⟨?_, weight_le_mul_length fun x hx ↦ (hmem x hx).2⟩
  have hle := weight_le_of_getElem (s := List.replicate s.length 1) (φ := s) (by simp)
    fun i hi ↦ by
      rw [List.getElem_replicate]
      exact (hmem _ (List.getElem_mem (by simpa using hi))).1
  simpa only [weight_replicate, Nat.mul_one] using hle

/-- A string with symbols at most $k$ and weight at least $k |\mathbf{s}|$ equals $\mathtt{k}^n$. -/
theorem eq_replicate_of_weight_ge {k : ℕ} {s : List ℕ} (h : ∀ x ∈ s, x ≤ k)
    (hw : k * s.length ≤ weight s) : s = List.replicate s.length k := by
  by_contra hne
  have hex : ∃ idx : ℕ, ∃ hidx : idx < s.length, s[idx] < k := by
    by_contra hall
    push Not at hall
    apply hne
    apply List.ext_getElem (by simp)
    intro i hi _
    rw [List.getElem_replicate]
    exact le_antisymm (h _ (List.getElem_mem hi)) (hall i hi)
  rcases hex with ⟨idx, hidx, hlt⟩
  have hlt_w := weight_lt_of_getElem (s := s) (φ := List.replicate s.length k) (by simp) hidx
    (fun i hi ↦ by rw [List.getElem_replicate]; exact h _ (List.getElem_mem hi))
    (by rw [List.getElem_replicate]; exact hlt)
  simp only [weight_replicate, Nat.mul_comm s.length k] at hlt_w
  omega

/-- The subset $\mathbf{S}_k(n, w^\uparrow)$ of $\mathbf{S}_k(n)$ of strings with weight at
least $w$. -/
def lowerWeightStrings (k n w : ℕ) : Finset (List ℕ) :=
  (karyStrings k n).filter (fun s ↦ w ≤ weight s)

theorem lowerWeightStrings_def (k n w : ℕ) :
    lowerWeightStrings k n w = (karyStrings k n).filter (fun s ↦ w ≤ weight s) := by rfl
@[simp, grind =] theorem mem_lowerWeightStrings_iff {k n w : ℕ} {s : List ℕ} :
    s ∈ lowerWeightStrings k n w ↔ (s.length = n ∧ ∀ x ∈ s, 1 ≤ x ∧ x ≤ k) ∧ w ≤ weight s := by
  rw [lowerWeightStrings_def, Finset.mem_filter, mem_karyStrings_iff]

/-- The set $\mathbf{S}_k(n, w^\uparrow)$ is closed under cyclic rotation. -/
theorem rotate_mem_lowerWeightStrings {k n w : ℕ} {s : List ℕ}
    (hs : s ∈ lowerWeightStrings k n w) (r : ℕ) : s.rotate r ∈ lowerWeightStrings k n w := by
  rw [lowerWeightStrings_def, Finset.mem_filter] at hs ⊢
  exact ⟨rotate_mem_karyStrings hs.1 r, by rw [weight_rotate]; exact hs.2⟩

/-- The cardinality $S_k(n, w^\uparrow) = |\mathbf{S}_k(n, w^\uparrow)|$. -/
def cardLowerWeightStrings (k n w : ℕ) : ℕ := (lowerWeightStrings k n w).card

theorem cardLowerWeightStrings_def (k n w : ℕ) :
    cardLowerWeightStrings k n w = (lowerWeightStrings k n w).card := by rfl

/-- When $w \le n$, $\mathbf{S}_k(n, w^\uparrow) = \mathbf{S}_k(n)$. -/
theorem lowerWeightStrings_eq_karyStrings_of_le {k n w : ℕ} (hw : w ≤ n) :
    lowerWeightStrings k n w = karyStrings k n := by
  rw [lowerWeightStrings_def, Finset.filter_eq_self]
  exact fun _ hs ↦ hw.trans (weight_bounds_of_mem_karyStrings hs).1

/-- When $w \le n$, $S_k(n, w^\uparrow) = k^n$. -/
theorem cardLowerWeightStrings_of_le {k n w : ℕ} (hw : w ≤ n) :
    cardLowerWeightStrings k n w = k ^ n := by
  rw [cardLowerWeightStrings_def, lowerWeightStrings_eq_karyStrings_of_le hw, card_karyStrings]

/-- When $kn < w$, no string in $\mathbf{S}_k(n)$ has weight at least $w$. -/
theorem lowerWeightStrings_eq_empty_of_gt {k n w : ℕ} (hw : k * n < w) :
    lowerWeightStrings k n w = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro s hs
  rw [lowerWeightStrings_def, Finset.mem_filter] at hs
  exact hw.not_ge (hs.2.trans (weight_bounds_of_mem_karyStrings hs.1).2)

/-- For $1 \le k$, $\mathbf{S}_k(n, (kn)^\uparrow)$ consists solely of $\mathtt{k}^n$. -/
theorem lowerWeightStrings_eq_singleton_of_eq {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    lowerWeightStrings k n (k * n) = {List.replicate n k} := by
  ext s
  rw [mem_lowerWeightStrings_iff, Finset.mem_singleton]
  refine ⟨fun ⟨⟨h1, h2⟩, hw⟩ ↦ h1 ▸ eq_replicate_of_weight_ge (fun x hx ↦ (h2 x hx).2)
    (h1.symm ▸ hw), ?_⟩
  rintro rfl
  refine ⟨⟨List.length_replicate, fun x hx ↦ ?_⟩, by rw [weight_replicate, Nat.mul_comm]⟩
  rw [List.eq_of_mem_replicate hx]
  exact ⟨hk, le_rfl⟩

/-- The subset $\mathbf{S}_k(n, w_\downarrow)$ of $\mathbf{S}_k(n)$ of strings with weight at
most $w$. -/
def upperWeightStrings (k n w : ℕ) : Finset (List ℕ) :=
  (karyStrings k n).filter (fun s ↦ weight s ≤ w)

theorem upperWeightStrings_def (k n w : ℕ) :
    upperWeightStrings k n w = (karyStrings k n).filter (fun s ↦ weight s ≤ w) := by rfl
@[simp, grind =] theorem mem_upperWeightStrings_iff {k n w : ℕ} {s : List ℕ} :
    s ∈ upperWeightStrings k n w ↔ (s.length = n ∧ ∀ x ∈ s, 1 ≤ x ∧ x ≤ k) ∧ weight s ≤ w := by
  rw [upperWeightStrings_def, Finset.mem_filter, mem_karyStrings_iff]

/-- The cardinality $|\mathbf{S}_k(n, w_\downarrow)|$. -/
def cardUpperWeightStrings (k n w : ℕ) : ℕ := (upperWeightStrings k n w).card

theorem cardUpperWeightStrings_def (k n w : ℕ) :
    cardUpperWeightStrings k n w = (upperWeightStrings k n w).card := by rfl

/-! ### Concatenation powers, necklaces, `neck`, `ap`, and periodicity -/

/-- The $j$-fold concatenation power $\mathbf{t}^j$ of a word $\mathbf{t}$. -/
def wordPow (t : List ℕ) (j : ℕ) : List ℕ := (List.replicate j t).flatten

theorem wordPow_def (t : List ℕ) (j : ℕ) : wordPow t j = (List.replicate j t).flatten := by rfl
@[simp, grind =] theorem wordPow_zero (t : List ℕ) : wordPow t 0 = [] := by rfl
@[simp, grind =] theorem wordPow_succ (t : List ℕ) (j : ℕ) :
    wordPow t (j + 1) = t ++ wordPow t j := by
  simp [wordPow, List.replicate_succ]

/-- The first concatenation power $\mathbf{t}^1$ equals $\mathbf{t}$. -/
theorem wordPow_one (t : List ℕ) : wordPow t 1 = t := by simp

/-- Concatenation powers convert addition in the exponent into list concatenation. -/
theorem wordPow_add (t : List ℕ) (i j : ℕ) :
    wordPow t (i + j) = wordPow t i ++ wordPow t j := by
  induction i with
  | zero => simp
  | succ i ih => simp [Nat.succ_add, ih, List.append_assoc]

/-- Nested concatenation power identity $(\mathbf{t}^a)^b = \mathbf{t}^{ba}$. -/
theorem wordPow_mul (t : List ℕ) (a b : ℕ) :
    wordPow (wordPow t a) b = wordPow t (b * a) := by
  induction b with
  | zero => simp
  | succ b ih => rw [wordPow_succ, ih, Nat.succ_mul, Nat.add_comm, wordPow_add]

@[simp, grind =] theorem length_wordPow (t : List ℕ) (j : ℕ) :
    (wordPow t j).length = j * t.length := by
  induction j with
  | zero => simp
  | succ j ih => simp [ih, Nat.succ_mul, Nat.add_comm]

@[simp, grind =] theorem weight_wordPow (t : List ℕ) (j : ℕ) :
    weight (wordPow t j) = j * weight t := by
  induction j with
  | zero => simp
  | succ j ih => simp [ih, Nat.succ_mul, Nat.add_comm]

/-- Indexing into a concatenation power reduces modulo $|\mathbf{t}|$. -/
theorem getElem_wordPow {t : List ℕ} (ht : t ≠ []) (j i : ℕ)
    (hi : i < (wordPow t j).length) :
    (wordPow t j)[i] = t[i % t.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil ht)) := by
  induction j generalizing i with
  | zero => simp at hi
  | succ j ih =>
    simp only [wordPow_succ]
    by_cases hlt : i < t.length
    · rw [List.getElem_append_left hlt]
      simp [Nat.mod_eq_of_lt hlt]
    · have hge : t.length ≤ i := Nat.le_of_not_lt hlt
      have hlen_j : (wordPow t j).length = j * t.length := length_wordPow t j
      have hi_sub : i - t.length < (wordPow t j).length := by
        rw [length_wordPow, Nat.succ_mul] at hi
        omega
      rw [List.getElem_append_right hge, ih (i - t.length) hi_sub]
      have hmod : (i - t.length) % t.length = i % t.length := by
        conv_rhs => rw [← Nat.sub_add_cancel hge, Nat.add_mod_right]
      simp [hmod]

/-- Taking $m |\mathbf{t}|$ symbols of $\mathbf{t}^j$ ($m \le j$) yields $\mathbf{t}^m$. -/
theorem take_mul_wordPow (t : List ℕ) {m j : ℕ} (hmj : m ≤ j) :
    (wordPow t j).take (m * t.length) = wordPow t m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmj
  rw [wordPow_add, List.take_left' (length_wordPow t m)]

/-- Every positive power $\mathbf{t}^j$ ($j \ge 1$) of $\mathbf{t} \ne []$ has period
$|\mathbf{t}|$. -/
theorem hasPeriod_wordPow {t : List ℕ} (ht : t ≠ []) {j : ℕ} (hj : 1 ≤ j) :
    List.HasBoundedPeriod (wordPow t j) t.length := by
  refine List.hasBoundedPeriod_iff_getElem.mpr ⟨List.length_pos_of_ne_nil ht, ?_, fun i hi ↦ ?_⟩
  · rw [length_wordPow]
    exact Nat.le_mul_of_pos_left _ hj
  · rw [getElem_wordPow ht j i (by omega), getElem_wordPow ht j (i + t.length) hi]
    simp [Nat.add_mod_right]

private theorem wordPow_take_of_hasPeriod {s : List ℕ} {p : ℕ} (hp : List.HasBoundedPeriod s p)
    (hdvd : p ∣ s.length) : wordPow (s.take p) (s.length / p) = s := by
  have hplen : (s.take p).length = p := List.length_take_of_le hp.le_length
  have hne : s.take p ≠ [] := List.ne_nil_of_length_pos (by rw [hplen]; exact hp.pos)
  apply List.ext_getElem (by rw [length_wordPow, hplen, Nat.div_mul_cancel hdvd])
  intro i hi₁ hi₂
  rw [getElem_wordPow hne _ i hi₁]
  simp only [hplen, List.getElem_take]
  exact (hp.getElem_eq_mod i hi₂).symm

private theorem lt_of_take_eq_of_getElem_lt {u v : List ℕ} {idx : ℕ} (hu : idx < u.length)
    (hv : idx < v.length) (htake : ∀ j (hj : j < idx), u[j] = v[j]) (hlt : u[idx] < v[idx]) :
    u < v :=
  List.lt_iff_strictPrefix_or_exists.mpr (Or.inr ⟨idx, lt_min hu hv, htake, hlt⟩)

private theorem lt_of_getElem_zero_lt {u v : List ℕ} (hu : 0 < u.length) (hv : 0 < v.length)
    (hlt : u[0] < v[0]) : u < v :=
  lt_of_take_eq_of_getElem_lt hu hv (by simp) hlt

/-- A string $\mathbf{s}$ is a necklace if it is nonempty and lexicographically at most every
cyclic rotation of $\mathbf{s}$. -/
def IsNecklace (s : List ℕ) : Prop := s ≠ [] ∧ ∀ r : ℕ, s ≤ s.rotate r

theorem isNecklace_def (s : List ℕ) : IsNecklace s = (s ≠ [] ∧ ∀ r : ℕ, s ≤ s.rotate r) := by rfl
@[simp, grind =] theorem isNecklace_iff {s : List ℕ} :
    IsNecklace s ↔ s ≠ [] ∧ ∀ r : ℕ, s ≤ s.rotate r := by rfl

/-- Bounded-index characterization of necklaces over rotations $r < |\mathbf{s}|$. -/
theorem isNecklace_iff_forall_lt {s : List ℕ} :
    IsNecklace s ↔ s ≠ [] ∧ ∀ r < s.length, s ≤ s.rotate r := by
  rw [isNecklace_iff]
  refine and_congr_right fun hs ↦ ⟨fun h r _ ↦ h r, fun h r ↦ ?_⟩
  rw [← List.rotate_mod]
  exact h (r % s.length) (Nat.mod_lt _ (List.length_pos_of_ne_nil hs))

instance instDecidablePredIsNecklace : DecidablePred IsNecklace :=
  fun _ ↦ decidable_of_iff _ isNecklace_iff_forall_lt.symm

theorem IsNecklace.ne_nil {s : List ℕ} (h : IsNecklace s) : s ≠ [] := (isNecklace_iff.mp h).1
theorem IsNecklace.le_rotate {s : List ℕ} (h : IsNecklace s) (r : ℕ) : s ≤ s.rotate r :=
  (isNecklace_iff.mp h).2 r

/-- The initial symbol of a necklace is at most every symbol occurring in it. -/
theorem IsNecklace.head_le_of_mem {a : ℕ} {t : List ℕ} (hs : IsNecklace (a :: t)) {b : ℕ}
    (hb : b ∈ t) : a ≤ b := by
  by_contra hlt
  push Not at hlt
  rcases List.append_of_mem hb with ⟨u, v, rfl⟩
  have hrot : (a :: (u ++ b :: v)).rotate (a :: u).length = b :: (v ++ a :: u) := by
    rw [← List.cons_append]
    exact List.rotate_append_length_eq (a :: u) (b :: v)
  have hle := hs.le_rotate (a :: u).length
  rw [hrot] at hle
  exact not_lt_of_ge hle (lt_of_getElem_zero_lt (by simp) (by simp) (by simpa using hlt))

/-- Every nonempty constant string $\mathtt{a}^n$ is a necklace. -/
theorem isNecklace_replicate {n : ℕ} (hn : 1 ≤ n) (a : ℕ) :
    IsNecklace (List.replicate n a) :=
  isNecklace_iff.mpr ⟨by simp; omega, fun r ↦ by rw [List.rotate_replicate]⟩

/-- The finite set of all cyclic rotations of a string $\mathbf{s}$. -/
def rotationsFinset (s : List ℕ) : Finset (List ℕ) := (Finset.range s.length).image s.rotate

theorem rotationsFinset_def (s : List ℕ) :
    rotationsFinset s = (Finset.range s.length).image s.rotate := by rfl
@[simp, grind =] theorem mem_rotationsFinset_iff {s u : List ℕ} :
    u ∈ rotationsFinset s ↔ ∃ r < s.length, s.rotate r = u := by simp [rotationsFinset]

/-- Every nonempty string belongs to its own rotation finset. -/
theorem self_mem_rotationsFinset {s : List ℕ} (hs : s ≠ []) : s ∈ rotationsFinset s :=
  mem_rotationsFinset_iff.mpr ⟨0, List.length_pos_of_ne_nil hs, List.rotate_zero s⟩

/-- Every cyclic rotation of a nonempty string belongs to `rotationsFinset s`. -/
theorem rotate_mem_rotationsFinset {s : List ℕ} (hs : s ≠ []) (r : ℕ) :
    s.rotate r ∈ rotationsFinset s :=
  mem_rotationsFinset_iff.mpr
    ⟨r % s.length, Nat.mod_lt _ (List.length_pos_of_ne_nil hs), List.rotate_mod s r⟩

private theorem rotationsFinset_rotate_subset (s : List ℕ) (r : ℕ) :
    rotationsFinset (s.rotate r) ⊆ rotationsFinset s := by
  by_cases hs : s = []
  · subst hs; simp [rotationsFinset]
  · intro u hu
    rcases mem_rotationsFinset_iff.mp hu with ⟨j, _, rfl⟩
    rw [List.rotate_rotate]
    exact rotate_mem_rotationsFinset hs (r + j)

/-- Rotating a string leaves its `rotationsFinset` invariant. -/
theorem rotationsFinset_rotate (s : List ℕ) (r : ℕ) :
    rotationsFinset (s.rotate r) = rotationsFinset s := by
  by_cases hs : s = []
  · subst hs; simp [rotationsFinset]
  · apply Finset.Subset.antisymm (rotationsFinset_rotate_subset s r)
    have hinv : (s.rotate r).rotate (s.length - r % s.length) = s := by
      rw [← List.rotate_mod s r, List.rotate_rotate,
        Nat.add_sub_of_le (Nat.mod_lt r (List.length_pos_of_ne_nil hs)).le, List.rotate_length]
    simpa [hinv] using rotationsFinset_rotate_subset (s.rotate r) (s.length - r % s.length)

/-- The canonical necklace $\mathrm{neck}(\mathbf{s})$, defined as the lexicographically
smallest cyclic rotation of $\mathbf{s}$ (and `[]` for `[]`). -/
def neck (s : List ℕ) : List ℕ :=
  if hs : s = [] then [] else (rotationsFinset s).min' ⟨s, self_mem_rotationsFinset hs⟩

theorem neck_def (s : List ℕ) :
    neck s = if hs : s = [] then []
      else (rotationsFinset s).min' ⟨s, self_mem_rotationsFinset hs⟩ := by rfl
@[simp, grind =] theorem neck_nil : neck [] = [] := by rfl

/-- For nonempty $\mathbf{s}$, $\mathrm{neck}(\mathbf{s})$ belongs to `rotationsFinset s`. -/
theorem neck_mem_rotationsFinset {s : List ℕ} (hs : s ≠ []) : neck s ∈ rotationsFinset s := by
  simp only [neck, hs, ↓reduceDIte]
  exact Finset.min'_mem _ _

/-- Every string admits a rotation equal to `neck s`. -/
theorem exists_rotate_eq_neck (s : List ℕ) : ∃ r, s.rotate r = neck s := by
  by_cases hs : s = []
  · subst hs; exact ⟨0, by simp⟩
  · rcases mem_rotationsFinset_iff.mp (neck_mem_rotationsFinset hs) with ⟨r, _, hr⟩
    exact ⟨r, hr⟩

/-- For nonempty $\mathbf{s}$, $\mathrm{neck}(\mathbf{s})$ is at most every rotation of
$\mathbf{s}$. -/
theorem neck_le_rotate {s : List ℕ} (hs : s ≠ []) (r : ℕ) : neck s ≤ s.rotate r := by
  simp only [neck, hs, ↓reduceDIte]
  exact Finset.min'_le _ _ (rotate_mem_rotationsFinset hs r)

/-- For every string $\mathbf{s}$, $\mathrm{neck}(\mathbf{s}) \le \mathbf{s}$. -/
theorem neck_le_self (s : List ℕ) : neck s ≤ s := by
  by_cases hs : s = []
  · subst hs; simp
  · simpa using neck_le_rotate hs 0

/-- For nonempty $\mathbf{s}$, $\mathrm{neck}(\mathbf{s})$ is a necklace. -/
theorem isNecklace_neck {s : List ℕ} (hs : s ≠ []) : IsNecklace (neck s) := by
  rcases exists_rotate_eq_neck s with ⟨r₀, hr₀⟩
  refine isNecklace_iff.mpr ⟨by rw [← hr₀]; simpa [List.rotate_eq_nil_iff] using hs, fun r ↦ ?_⟩
  rw [← hr₀, List.rotate_rotate]
  exact hr₀ ▸ neck_le_rotate hs (r₀ + r)

@[simp, grind =] theorem neck_rotate (s : List ℕ) (r : ℕ) : neck (s.rotate r) = neck s := by
  by_cases hs : s = []
  · subst hs; simp
  · have hsr : s.rotate r ≠ [] := by simpa [List.rotate_eq_nil_iff] using hs
    apply le_antisymm
    · have hmem : neck s ∈ rotationsFinset (s.rotate r) := by
        rw [rotationsFinset_rotate]
        exact neck_mem_rotationsFinset hs
      rcases mem_rotationsFinset_iff.mp hmem with ⟨i, _, hi⟩
      exact hi ▸ neck_le_rotate hsr i
    · rcases exists_rotate_eq_neck (s.rotate r) with ⟨i, hi⟩
      rw [← hi, List.rotate_rotate]
      exact neck_le_rotate hs (r + i)

/-- A nonempty string equals its canonical necklace iff it is already a necklace. -/
theorem neck_eq_self_iff {s : List ℕ} (hs : s ≠ []) : neck s = s ↔ IsNecklace s := by
  refine ⟨fun h ↦ h ▸ isNecklace_neck hs, fun h ↦ le_antisymm (neck_le_self s) ?_⟩
  rcases exists_rotate_eq_neck s with ⟨r, hr⟩
  exact hr ▸ h.le_rotate r

@[simp, grind =] theorem length_neck (s : List ℕ) : (neck s).length = s.length := by
  rcases exists_rotate_eq_neck s with ⟨r, hr⟩
  rw [← hr, List.length_rotate]
@[simp, grind =] theorem weight_neck (s : List ℕ) : weight (neck s) = weight s := by
  rcases exists_rotate_eq_neck s with ⟨r, hr⟩
  rw [← hr, weight_rotate]

/-- Taking $\mathrm{neck}$ preserves membership in $\mathbf{S}_k(n)$. -/
theorem neck_mem_karyStrings {k n : ℕ} {s : List ℕ} (hs : s ∈ karyStrings k n) :
    neck s ∈ karyStrings k n := by
  rcases exists_rotate_eq_neck s with ⟨r, hr⟩
  exact hr ▸ rotate_mem_karyStrings hs r

/-- Taking $\mathrm{neck}$ preserves membership in $\mathbf{S}_k(n, w^\uparrow)$. -/
theorem neck_mem_lowerWeightStrings {k n w : ℕ} {s : List ℕ}
    (hs : s ∈ lowerWeightStrings k n w) : neck s ∈ lowerWeightStrings k n w := by
  rcases exists_rotate_eq_neck s with ⟨r, hr⟩
  exact hr ▸ rotate_mem_lowerWeightStrings hs r

private def IsApLen (s : List ℕ) (p : ℕ) : Prop :=
  1 ≤ p ∧ p ≤ s.length ∧ wordPow (s.take p) (s.length / p) = s

private instance instDecidablePredIsApLen (s : List ℕ) : DecidablePred (IsApLen s) :=
  fun _ ↦ inferInstanceAs (Decidable (_ ∧ _ ∧ _))

private theorem exists_isApLen {s : List ℕ} (hs : s ≠ []) : ∃ p, IsApLen s p := by
  have hpos := List.length_pos_of_ne_nil hs
  exact ⟨s.length, hpos, le_rfl, by rw [List.take_length, Nat.div_self hpos, wordPow_one]⟩

/-- The aperiodic prefix $\mathrm{ap}(\mathbf{s})$, defined as the shortest string $\mathbf{t}$
such that $\mathbf{s} = \mathbf{t}^j$ for some $j \ge 1$ (and `[]` for `[]`). -/
def ap (s : List ℕ) : List ℕ :=
  if hs : s = [] then [] else s.take (Nat.find (exists_isApLen hs))

@[simp, grind =] theorem ap_nil : ap [] = [] := by rfl

private theorem isApLen_length_ap {s : List ℕ} (hs : s ≠ []) : IsApLen s (ap s).length := by
  have hspec := Nat.find_spec (exists_isApLen hs)
  have hlen : (ap s).length = Nat.find (exists_isApLen hs) := by
    simp only [ap, hs, ↓reduceDIte, List.length_take, min_eq_left hspec.2.1]
  rwa [hlen]

private theorem length_ap_min {s : List ℕ} (hs : s ≠ []) {p : ℕ} (hp : IsApLen s p) :
    (ap s).length ≤ p := by
  have hspec := Nat.find_spec (exists_isApLen hs)
  have hlen : (ap s).length = Nat.find (exists_isApLen hs) := by
    simp only [ap, hs, ↓reduceDIte, List.length_take, min_eq_left hspec.2.1]
  rw [hlen]
  exact Nat.find_min' (exists_isApLen hs) hp

/-- The aperiodic prefix of a nonempty string has positive length. -/
theorem length_ap_pos {s : List ℕ} (hs : s ≠ []) : 0 < (ap s).length := (isApLen_length_ap hs).1
/-- The aperiodic prefix of a nonempty string is nonempty. -/
theorem ap_ne_nil {s : List ℕ} (hs : s ≠ []) : ap s ≠ [] :=
  List.ne_nil_of_length_pos (length_ap_pos hs)

/-- The length of $\mathrm{ap}(\mathbf{s})$ is at most $|\mathbf{s}|$. -/
theorem length_ap_le (s : List ℕ) : (ap s).length ≤ s.length := by
  by_cases hs : s = []
  · subst hs; simp
  · exact (isApLen_length_ap hs).2.1

/-- The aperiodic prefix equals `s.take (ap s).length`. -/
theorem ap_eq_take_length_ap (s : List ℕ) : ap s = s.take (ap s).length := by
  by_cases hs : s = []
  · subst hs; simp
  · have hspec := Nat.find_spec (exists_isApLen hs)
    simp only [ap, hs, ↓reduceDIte, List.length_take, min_eq_left hspec.2.1]

/-- Every nonempty string is a power of its aperiodic prefix. -/
theorem wordPow_ap {s : List ℕ} (hs : s ≠ []) :
    wordPow (ap s) (s.length / (ap s).length) = s := by
  have h := (isApLen_length_ap hs).2.2
  rwa [← ap_eq_take_length_ap] at h

/-- The length of $\mathrm{ap}(\mathbf{s})$ divides $|\mathbf{s}|$. -/
theorem length_ap_dvd (s : List ℕ) : (ap s).length ∣ s.length := by
  by_cases hs : s = []
  · subst hs; simp
  · have h := congrArg List.length (wordPow_ap hs)
    rw [length_wordPow, Nat.mul_comm] at h
    exact ⟨s.length / (ap s).length, h.symm⟩

/-- The aperiodic prefix $\mathrm{ap}(\mathbf{s})$ is a prefix of $\mathbf{s}$. -/
theorem ap_isPrefix (s : List ℕ) : ap s <+: s := by
  rw [ap_eq_take_length_ap]
  exact List.take_prefix _ _

/-- The aperiodic prefix $\mathrm{ap}(\mathbf{s})$ is a suffix of $\mathbf{s}$. -/
theorem ap_isSuffix (s : List ℕ) : ap s <:+ s := by
  by_cases hs : s = []
  · subst hs; simp
  · have hd := Nat.div_pos (length_ap_le s) (length_ap_pos hs)
    conv_rhs => rw [← wordPow_ap hs, ← Nat.sub_add_cancel hd, wordPow_add, wordPow_one]
    exact List.suffix_append _ _

/-- If $\mathbf{s} = \mathbf{t}^j$ with $\mathbf{t} \ne []$ and $j \ge 1$, then
$|\mathrm{ap}(\mathbf{s})|$ divides $|\mathbf{t}|$. -/
theorem length_ap_dvd_of_wordPow {t s : List ℕ} {j : ℕ} (ht : t ≠ []) (hj : 1 ≤ j)
    (h : wordPow t j = s) : (ap s).length ∣ t.length := by
  have hs : s ≠ [] := by
    rw [← h]
    exact List.ne_nil_of_length_pos (by
      rw [length_wordPow]
      exact Nat.mul_pos hj (List.length_pos_of_ne_nil ht))
  set p := (ap s).length
  set q := t.length
  have hd : 1 ≤ s.length / p := Nat.div_pos (length_ap_le s) (length_ap_pos hs)
  have hp2 : List.HasBoundedPeriod (wordPow s 2) p := by
    rw [show wordPow s 2 = wordPow (ap s) (2 * (s.length / p)) by
      rw [← wordPow_mul, wordPow_ap hs]]
    exact hasPeriod_wordPow (ap_ne_nil hs) (by omega)
  have hq2 : List.HasBoundedPeriod (wordPow s 2) q := by
    rw [show wordPow s 2 = wordPow t (2 * j) by rw [← h, wordPow_mul]]
    exact hasPeriod_wordPow ht (by omega)
  have hql : q ≤ s.length := by rw [← h, length_wordPow]; exact Nat.le_mul_of_pos_left _ hj
  have hgcd2 := hp2.gcd hq2 (by rw [length_wordPow]; have := length_ap_le s; omega)
  have htake_s : (wordPow s 2).take s.length = s := by
    simpa only [Nat.one_mul, wordPow_one] using take_mul_wordPow s (m := 1) (j := 2) (by omega)
  have hgs : List.HasBoundedPeriod s (Nat.gcd p q) := by
    have htake := hgcd2.take ((Nat.gcd_le_left q (length_ap_pos hs)).trans (length_ap_le s))
    rwa [htake_s] at htake
  have hgdvd : Nat.gcd p q ∣ s.length := (Nat.gcd_dvd_left p q).trans (length_ap_dvd s)
  have hple := length_ap_min hs ⟨hgs.pos, hgs.le_length, wordPow_take_of_hasPeriod hgs hgdvd⟩
  have heq_g : Nat.gcd p q = p := le_antisymm (Nat.gcd_le_left q (length_ap_pos hs)) hple
  rw [← heq_g]
  exact Nat.gcd_dvd_right p q

/-- Minimality of $\mathrm{ap}(\mathbf{s})$: if $\mathbf{s} = \mathbf{t}^j$ ($j \ge 1$,
$\mathbf{t} \ne []$), then $|\mathrm{ap}(\mathbf{s})| \le |\mathbf{t}|$. -/
theorem length_ap_le_of_wordPow {t s : List ℕ} {j : ℕ} (ht : t ≠ []) (hj : 1 ≤ j)
    (h : wordPow t j = s) : (ap s).length ≤ t.length :=
  Nat.le_of_dvd (List.length_pos_of_ne_nil ht) (length_ap_dvd_of_wordPow ht hj h)

/-- Every root $\mathbf{t}$ with $\mathbf{t}^j = \mathbf{s}$ ($j \ge 1$) is a power of
$\mathrm{ap}(\mathbf{s})$. -/
theorem eq_wordPow_ap_of_wordPow {t s : List ℕ} {j : ℕ} (ht : t ≠ []) (hj : 1 ≤ j)
    (h : wordPow t j = s) : t = wordPow (ap s) (t.length / (ap s).length) := by
  have hs : s ≠ [] := by
    rw [← h]
    exact List.ne_nil_of_length_pos (by
      rw [length_wordPow]
      exact Nat.mul_pos hj (List.length_pos_of_ne_nil ht))
  have ht_take : s.take t.length = t := by
    rw [← h]
    simpa only [Nat.one_mul, wordPow_one] using take_mul_wordPow t hj
  have hle : t.length / (ap s).length ≤ s.length / (ap s).length :=
    Nat.div_le_div_right (by rw [← h, length_wordPow]; exact Nat.le_mul_of_pos_left _ hj)
  conv_lhs =>
    rw [← ht_take, ← wordPow_ap hs,
      ← Nat.div_mul_cancel (length_ap_dvd_of_wordPow ht hj h), take_mul_wordPow (ap s) hle]

@[simp, grind =] theorem ap_ap (s : List ℕ) : ap (ap s) = ap s := by
  by_cases hs : s = []
  · subst hs; simp
  · have hap : ap s ≠ [] := ap_ne_nil hs
    have hd₁ := Nat.div_pos (length_ap_le (ap s)) (length_ap_pos hap)
    have hd₂ := Nat.div_pos (length_ap_le s) (length_ap_pos hs)
    have hpow : wordPow (ap (ap s))
        ((s.length / (ap s).length) * ((ap s).length / (ap (ap s)).length)) = s := by
      rw [← wordPow_mul, wordPow_ap hap, wordPow_ap hs]
    have hle := length_ap_le_of_wordPow (ap_ne_nil hap) (Nat.mul_pos hd₂ hd₁) hpow
    rw [ap_eq_take_length_ap (ap s), le_antisymm (length_ap_le (ap s)) hle, List.take_length]

/-- A string $\mathbf{s}$ is aperiodic (primitive) if it is nonempty and
$\mathrm{ap}(\mathbf{s}) = \mathbf{s}$. -/
def IsAperiodic (s : List ℕ) : Prop := s ≠ [] ∧ ap s = s

theorem isAperiodic_def (s : List ℕ) : IsAperiodic s = (s ≠ [] ∧ ap s = s) := by rfl
@[simp, grind =] theorem isAperiodic_iff {s : List ℕ} :
    IsAperiodic s ↔ s ≠ [] ∧ ap s = s := by rfl
instance instDecidablePredIsAperiodic : DecidablePred IsAperiodic :=
  fun _ ↦ decidable_of_iff _ isAperiodic_iff.symm

/-- A string $\mathbf{s}$ is periodic if it is nonempty and
$\mathrm{ap}(\mathbf{s}) \ne \mathbf{s}$. -/
def IsPeriodic (s : List ℕ) : Prop := s ≠ [] ∧ ap s ≠ s

theorem isPeriodic_def (s : List ℕ) : IsPeriodic s = (s ≠ [] ∧ ap s ≠ s) := by rfl
@[simp, grind =] theorem isPeriodic_iff {s : List ℕ} :
    IsPeriodic s ↔ s ≠ [] ∧ ap s ≠ s := by rfl
instance instDecidablePredIsPeriodic : DecidablePred IsPeriodic :=
  fun _ ↦ decidable_of_iff _ isPeriodic_iff.symm

/-- For any nonempty string $\mathbf{s}$, its aperiodic prefix $\mathrm{ap}(\mathbf{s})$ is
aperiodic. -/
theorem isAperiodic_ap {s : List ℕ} (hs : s ≠ []) : IsAperiodic (ap s) :=
  isAperiodic_iff.mpr ⟨ap_ne_nil hs, ap_ap s⟩

/-- A rotation `s.rotate d` fixes a nonempty string `s` iff `|(ap s)|` divides `d`. -/
theorem rotate_eq_self_iff_length_ap_dvd {s : List ℕ} (hs : s ≠ []) (d : ℕ) :
    s.rotate d = s ↔ (ap s).length ∣ d := by
  set p := (ap s).length
  have hp_dvd : p ∣ s.length := length_ap_dvd s
  have hslen_pos : 0 < s.length := List.length_pos_of_ne_nil hs
  constructor
  · intro hrot
    set r := d % s.length
    have hr_lt : r < s.length := Nat.mod_lt d hslen_pos
    suffices hr_dvd : p ∣ r by
      rw [← Nat.div_add_mod d s.length]
      exact dvd_add (hp_dvd.trans (dvd_mul_right _ _)) hr_dvd
    by_cases hr0 : r = 0
    · rw [hr0]; exact dvd_zero p
    · have hrot_r : s.rotate r = s := by rwa [List.rotate_mod]
      have hw_r : List.HasBoundedPeriod (wordPow s 2) r := by
        refine List.hasBoundedPeriod_iff_getElem.mpr ⟨Nat.pos_of_ne_zero hr0,
          by rw [length_wordPow]; omega, fun i hi ↦ ?_⟩
        rw [getElem_wordPow hs 2 i (by omega), getElem_wordPow hs 2 (i + r) hi]
        have hilt : i % s.length < s.length := Nat.mod_lt i hslen_pos
        have hget := congrArg (fun l : List ℕ ↦ l[i % s.length]?) hrot_r
        rw [List.getElem?_eq_getElem (by rw [List.length_rotate]; exact hilt),
          List.getElem?_eq_getElem hilt, Option.some.injEq, List.getElem_rotate] at hget
        have hmod : (i % s.length + r) % s.length = (i + r) % s.length :=
          Nat.mod_add_mod i s.length r
        exact hget.symm.trans (by simp only [hmod])
      have hgcd := hw_r.gcd (hasPeriod_wordPow hs (by omega)) (by rw [length_wordPow]; omega)
      have htake_s : (wordPow s 2).take s.length = s := by
        simpa only [Nat.one_mul, wordPow_one] using
          take_mul_wordPow s (m := 1) (j := 2) (by omega)
      have hgs : List.HasBoundedPeriod s (Nat.gcd r s.length) := by
        have htake := hgcd.take (Nat.gcd_le_right r hslen_pos)
        rwa [htake_s] at htake
      have hpow := wordPow_take_of_hasPeriod hgs (Nat.gcd_dvd_right r s.length)
      have hne_take : s.take (Nat.gcd r s.length) ≠ [] :=
        List.ne_nil_of_length_pos (by simp [List.length_take, min_eq_left hgs.le_length, hgs.pos])
      have hdvd_g := length_ap_dvd_of_wordPow hne_take
        (Nat.div_pos hgs.le_length hgs.pos) hpow
      rw [List.length_take_of_le hgs.le_length] at hdvd_g
      exact hdvd_g.trans (Nat.gcd_dvd_left r s.length)
  · rintro ⟨m, rfl⟩
    have hw : s = wordPow (ap s) (s.length / p) := (wordPow_ap hs).symm
    apply List.ext_getElem (List.length_rotate s _)
    intro i hi₁ hi₂
    rw [List.getElem_rotate]
    have hget1 : s[(i + p * m) % s.length]'(Nat.mod_lt _ hslen_pos) =
        (ap s)[((i + p * m) % s.length) % p]'(Nat.mod_lt _ (length_ap_pos hs)) := by
      have h := congrArg (fun l : List ℕ ↦ l[(i + p * m) % s.length]?) hw
      have hb1 := Nat.mod_lt (i + p * m) hslen_pos
      have hb2 : (i + p * m) % s.length < (wordPow (ap s) (s.length / p)).length := by
        rwa [← hw]
      rw [List.getElem?_eq_getElem hb1, List.getElem?_eq_getElem hb2, Option.some.injEq,
        getElem_wordPow (ap_ne_nil hs) _ _ hb2] at h
      exact h
    have hget2 : s[i]'hi₂ = (ap s)[i % p]'(Nat.mod_lt _ (length_ap_pos hs)) := by
      have h := congrArg (fun l : List ℕ ↦ l[i]?) hw
      have hb2 : i < (wordPow (ap s) (s.length / p)).length := by rwa [← hw]
      rw [List.getElem?_eq_getElem hi₂, List.getElem?_eq_getElem hb2, Option.some.injEq,
        getElem_wordPow (ap_ne_nil hs) _ _ hb2] at h
      exact h
    rw [hget1, hget2]
    have hmod : ((i + p * m) % s.length) % p = i % p := by
      rw [Nat.mod_mod_of_dvd _ hp_dvd, Nat.add_mul_mod_self_left]
    simp only [hmod]

/-- Equivalence between `IsAperiodic` and `List.IsPrimitive`. -/
theorem isAperiodic_iff_isPrimitive {s : List ℕ} : IsAperiodic s ↔ List.IsPrimitive s := by
  rw [isAperiodic_iff, List.isPrimitive_iff]
  refine and_congr_right fun hs ↦ ⟨fun hap d hd0 hd hrot ↦ ?_, fun hprim ↦ ?_⟩
  · have hdvd := (rotate_eq_self_iff_length_ap_dvd hs d).mp hrot
    rw [hap] at hdvd
    exact Nat.not_lt.mpr (Nat.le_of_dvd hd0 hdvd) hd
  · by_contra hne
    have hlt : (ap s).length < s.length := lt_of_le_of_ne (length_ap_le s) fun heq ↦
      hne (by rw [ap_eq_take_length_ap, heq, List.take_length])
    exact hprim (ap s).length (length_ap_pos hs) hlt
      ((rotate_eq_self_iff_length_ap_dvd hs _).mpr dvd_rfl)

/-- A string is an aperiodic necklace iff it is a Lyndon word (`List.IsLyndon`). -/
theorem isNecklace_and_isAperiodic_iff_isLyndon {s : List ℕ} :
    IsNecklace s ∧ IsAperiodic s ↔ List.IsLyndon s := by
  rw [isAperiodic_iff_isPrimitive, List.isLyndon_iff_lt_rotate, List.isPrimitive_iff,
    isNecklace_iff_forall_lt]
  constructor
  · rintro ⟨⟨hs, hle⟩, ⟨_, hne⟩⟩
    exact ⟨hs, fun k hk0 hk ↦ lt_of_le_of_ne (hle k hk) (Ne.symm (hne k hk0 hk))⟩
  · rintro ⟨hs, hlt⟩
    refine ⟨⟨hs, fun r hr ↦ ?_⟩, ⟨hs, fun d hd0 hd ↦ (hlt d hd0 hd).ne'⟩⟩
    rcases Nat.eq_zero_or_pos r with rfl | hr0
    · simp
    · exact (hlt r hr0 hr).le

private theorem wordPow_rotate (t : List ℕ) (d r : ℕ) :
    (wordPow t d).rotate r = wordPow (t.rotate r) d := by
  by_cases ht : t = []
  · subst ht; induction d <;> simp [*]
  · by_cases hd : d = 0
    · subst hd; simp
    · have htr : t.rotate r ≠ [] := by simpa [List.rotate_eq_nil_iff] using ht
      apply List.ext_getElem (by simp)
      intro i hi₁ hi₂
      rw [List.getElem_rotate, getElem_wordPow htr d i hi₂]
      have hmod_lt : (i + r) % (wordPow t d).length < (wordPow t d).length := by
        rw [List.length_rotate] at hi₁
        exact Nat.mod_lt _ (Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hi₁)
      rw [getElem_wordPow ht d _ hmod_lt]
      simp only [List.length_rotate, List.getElem_rotate, length_wordPow]
      have hmod : ((i + r) % (d * t.length)) % t.length = (i % t.length + r) % t.length := by
        rw [Nat.mod_mod_of_dvd _ (dvd_mul_left t.length d), Nat.mod_add_mod]
      simp only [hmod]

private theorem le_of_wordPow_le {u v : List ℕ} (hlen : u.length = v.length) {d : ℕ}
    (hd : 1 ≤ d) (hle : wordPow u d ≤ wordPow v d) : u ≤ v := by
  by_contra hgt
  push Not at hgt
  rcases List.lt_iff_strictPrefix_or_exists.mp hgt with hsp | ⟨idx, hidx, hpre, hlt⟩
  · exact absurd hlen hsp.length_lt.ne'
  · have hiv : idx < v.length := by omega
    have hiu : idx < u.length := by omega
    have hne_u := List.ne_nil_of_length_pos (by omega : 0 < u.length)
    have hne_v := List.ne_nil_of_length_pos (by omega : 0 < v.length)
    refine not_lt_of_ge hle (lt_of_take_eq_of_getElem_lt (idx := idx)
      (by rw [length_wordPow]; exact lt_of_lt_of_le hiv (Nat.le_mul_of_pos_left _ hd))
      (by rw [length_wordPow]; exact lt_of_lt_of_le hiu (Nat.le_mul_of_pos_left _ hd))
      (fun j hj ↦ ?_) ?_)
    · rw [getElem_wordPow hne_v, getElem_wordPow hne_u]
      simp [Nat.mod_eq_of_lt (by omega : j < v.length),
        Nat.mod_eq_of_lt (by omega : j < u.length), hpre j hj]
    · rw [getElem_wordPow hne_v, getElem_wordPow hne_u]
      simpa [Nat.mod_eq_of_lt hiv, Nat.mod_eq_of_lt hiu] using hlt

/-- The aperiodic prefix of any necklace is a Lyndon word. -/
theorem isLyndon_ap_of_isNecklace {α : List ℕ} (hα : IsNecklace α) : List.IsLyndon (ap α) := by
  rw [← isNecklace_and_isAperiodic_iff_isLyndon]
  refine ⟨isNecklace_iff.mpr ⟨ap_ne_nil hα.ne_nil, fun r ↦ ?_⟩, isAperiodic_ap hα.ne_nil⟩
  apply le_of_wordPow_le (List.length_rotate _ _).symm
    (Nat.div_pos (length_ap_le α) (length_ap_pos hα.ne_nil))
  rw [← wordPow_rotate, wordPow_ap hα.ne_nil]
  exact hα.le_rotate r

/-- Distinctness of cyclic rotations for indices strictly below $|\mathrm{ap}(\mathbf{s})|$. -/
theorem rotate_injOn_length_ap {s : List ℕ} (hs : s ≠ []) {r₁ r₂ : ℕ}
    (hr₁ : r₁ < (ap s).length) (hr₂ : r₂ < (ap s).length) (h : s.rotate r₁ = s.rotate r₂) :
    r₁ = r₂ := by
  wlog hle : r₁ ≤ r₂ generalizing r₁ r₂
  · exact (this hr₂ hr₁ h.symm (Nat.le_of_not_le hle)).symm
  set m := s.length - r₁ % s.length
  have hm1 : s.rotate (r₁ + m) = s := by
    rw [← List.rotate_rotate, ← List.rotate_mod s r₁, List.rotate_rotate,
      Nat.add_sub_of_le (Nat.mod_lt r₁ (List.length_pos_of_ne_nil hs)).le, List.rotate_length]
  have hm2 : s.rotate (r₂ + m) = s := by
    rw [← List.rotate_rotate, ← h, List.rotate_rotate, hm1]
  have hdvd : (ap s).length ∣ (r₂ - r₁) := by
    rw [show r₂ - r₁ = r₂ + m - (r₁ + m) by omega]
    exact Nat.dvd_sub ((rotate_eq_self_iff_length_ap_dvd hs _).mp hm2)
      ((rotate_eq_self_iff_length_ap_dvd hs _).mp hm1)
  rcases Nat.eq_zero_or_pos (r₂ - r₁) with h0 | hgt
  · omega
  · have := Nat.le_of_dvd hgt hdvd; omega

/-- The number of distinct cyclic rotations of a nonempty string $\mathbf{s}$ equals
$|\mathrm{ap}(\mathbf{s})|$. -/
theorem card_rotationsFinset {s : List ℕ} (hs : s ≠ []) :
    (rotationsFinset s).card = (ap s).length := by
  have heq : rotationsFinset s = (Finset.range (ap s).length).image s.rotate := by
    ext u
    simp only [mem_rotationsFinset_iff, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨r, _, rfl⟩
      refine ⟨r % (ap s).length, Nat.mod_lt _ (length_ap_pos hs), ?_⟩
      have hmul := (rotate_eq_self_iff_length_ap_dvd hs ((ap s).length * (r / (ap s).length))).mpr
        (dvd_mul_right _ _)
      conv_rhs => rw [← Nat.div_add_mod r (ap s).length, ← List.rotate_rotate, hmul]
    · rintro ⟨r, hr, rfl⟩
      exact ⟨r, lt_of_lt_of_le hr (length_ap_le s), rfl⟩
  rw [heq, Finset.card_image_of_injOn, Finset.card_range]
  exact fun _ hr₁ _ hr₂ h ↦
    rotate_injOn_length_ap hs (Finset.mem_range.mp hr₁) (Finset.mem_range.mp hr₂) h

/-! ### Ordered necklace lists, Granddaddy sequences, `setT`/`countT`, and universal cycles -/

/-- The lexicographically ordered list $\mathbf{N}_k(n)$ of all necklaces in
$\mathbf{S}_k(n)$. -/
def necklaces (k n : ℕ) : List (List ℕ) := ((karyStrings k n).filter IsNecklace).sort (· ≤ ·)

theorem necklaces_def (k n : ℕ) :
    necklaces k n = ((karyStrings k n).filter IsNecklace).sort (· ≤ ·) := by rfl
@[simp, grind =] theorem mem_necklaces_iff {k n : ℕ} {α : List ℕ} :
    α ∈ necklaces k n ↔ α ∈ karyStrings k n ∧ IsNecklace α := by
  rw [necklaces_def, Finset.mem_sort, Finset.mem_filter]
/-- The necklace list $\mathbf{N}_k(n)$ is strictly lexicographically increasing. -/
theorem pairwise_lt_necklaces (k n : ℕ) : (necklaces k n).Pairwise (· < ·) :=
  (Finset.sortedLT_sort _).pairwise
/-- The necklace list $\mathbf{N}_k(n)$ contains no duplicates. -/
theorem nodup_necklaces (k n : ℕ) : (necklaces k n).Nodup := Finset.sort_nodup _ _

/-- The lexicographically ordered list $\mathbf{N}_k(n, w^\uparrow)$ of all necklaces in
$\mathbf{S}_k(n, w^\uparrow)$. -/
def lowerWeightNecklaces (k n w : ℕ) : List (List ℕ) :=
  ((lowerWeightStrings k n w).filter IsNecklace).sort (· ≤ ·)

theorem lowerWeightNecklaces_def (k n w : ℕ) :
    lowerWeightNecklaces k n w = ((lowerWeightStrings k n w).filter IsNecklace).sort (· ≤ ·) := by
  rfl
@[simp, grind =] theorem mem_lowerWeightNecklaces_iff {k n w : ℕ} {α : List ℕ} :
    α ∈ lowerWeightNecklaces k n w ↔ α ∈ lowerWeightStrings k n w ∧ IsNecklace α := by
  rw [lowerWeightNecklaces_def, Finset.mem_sort, Finset.mem_filter]
/-- The bounded-weight necklace list $\mathbf{N}_k(n, w^\uparrow)$ is strictly increasing. -/
theorem pairwise_lt_lowerWeightNecklaces (k n w : ℕ) :
    (lowerWeightNecklaces k n w).Pairwise (· < ·) := (Finset.sortedLT_sort _).pairwise
/-- The bounded-weight necklace list $\mathbf{N}_k(n, w^\uparrow)$ has no duplicates. -/
theorem nodup_lowerWeightNecklaces (k n w : ℕ) : (lowerWeightNecklaces k n w).Nodup :=
  Finset.sort_nodup _ _
/-- When $w \le n$, $\mathbf{N}_k(n, w^\uparrow) = \mathbf{N}_k(n)$. -/
theorem lowerWeightNecklaces_eq_necklaces_of_le {k n w : ℕ} (hw : w ≤ n) :
    lowerWeightNecklaces k n w = necklaces k n := by
  rw [lowerWeightNecklaces_def, necklaces_def, lowerWeightStrings_eq_karyStrings_of_le hw]

/-- The Granddaddy de Bruijn sequence $\mathcal{G}_k(n)$, obtained by concatenating the
aperiodic prefixes of $\mathbf{N}_k(n)$. -/
def granddaddy (k n : ℕ) : List ℕ := ((necklaces k n).map ap).flatten

theorem granddaddy_def (k n : ℕ) : granddaddy k n = ((necklaces k n).map ap).flatten := by rfl

/-- The bounded-weight Granddaddy sequence $\mathcal{G}_k(n, w^\uparrow)$, obtained by
concatenating the aperiodic prefixes of $\mathbf{N}_k(n, w^\uparrow)$. -/
def boundedGranddaddy (k n w : ℕ) : List ℕ := ((lowerWeightNecklaces k n w).map ap).flatten

theorem boundedGranddaddy_def (k n w : ℕ) :
    boundedGranddaddy k n w = ((lowerWeightNecklaces k n w).map ap).flatten := by rfl
/-- When $w \le n$, $\mathcal{G}_k(n, w^\uparrow) = \mathcal{G}_k(n)$. -/
theorem boundedGranddaddy_eq_granddaddy_of_le {k n w : ℕ} (hw : w ≤ n) :
    boundedGranddaddy k n w = granddaddy k n := by
  rw [boundedGranddaddy_def, granddaddy_def, lowerWeightNecklaces_eq_necklaces_of_le hw]

/-- The subset $\mathbf{T}_k(n, w, \alpha)$ of $\mathbf{S}_k(n, w^\uparrow)$ consisting of
strings whose canonical necklace is strictly smaller than $\alpha$. -/
def setT (k n w : ℕ) (α : List ℕ) : Finset (List ℕ) :=
  (lowerWeightStrings k n w).filter (fun s ↦ neck s < α)

theorem setT_def (k n w : ℕ) (α : List ℕ) :
    setT k n w α = (lowerWeightStrings k n w).filter (fun s ↦ neck s < α) := by rfl
@[simp, grind =] theorem mem_setT_iff {k n w : ℕ} {α s : List ℕ} :
    s ∈ setT k n w α ↔ s ∈ lowerWeightStrings k n w ∧ neck s < α := by
  rw [setT_def, Finset.mem_filter]

/-- The cardinality $T_k(n, w, \alpha) = |\mathbf{T}_k(n, w, \alpha)|$. -/
def countT (k n w : ℕ) (α : List ℕ) : ℕ := (setT k n w α).card

theorem countT_def (k n w : ℕ) (α : List ℕ) : countT k n w α = (setT k n w α).card := by rfl

private theorem sum_map_eq_sum_toFinset {l : List (List ℕ)} (hl : l.Nodup) (f : List ℕ → ℕ) :
    (l.map f).sum = ∑ x ∈ l.toFinset, f x := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rcases List.nodup_cons.mp hl with ⟨ha, ht⟩
    have ha_fin : a ∉ t.toFinset := by simpa using ha
    rw [List.map_cons, List.sum_cons, List.toFinset_cons, Finset.sum_insert ha_fin, ih ht]

private theorem neck_fiber_eq_rotationsFinset {k n w : ℕ} (hn : 1 ≤ n) {β : List ℕ}
    (hβ : β ∈ lowerWeightStrings k n w) (hneck : IsNecklace β) :
    (lowerWeightStrings k n w).filter (fun s ↦ neck s = β) = rotationsFinset β := by
  ext s
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨hs, rfl⟩
    have hne : s ≠ [] := List.ne_nil_of_length_pos
      (by rw [(mem_lowerWeightStrings_iff.mp hs).1.1]; omega)
    rcases exists_rotate_eq_neck s with ⟨r, hr⟩
    rw [← hr, rotationsFinset_rotate]
    exact self_mem_rotationsFinset hne
  · intro hs
    rcases mem_rotationsFinset_iff.mp hs with ⟨r, _, rfl⟩
    exact ⟨rotate_mem_lowerWeightStrings hβ r,
      by rw [neck_rotate, (neck_eq_self_iff hneck.ne_nil).mpr hneck]⟩

private theorem card_filter_neck_eq_length_flatten {k n w : ℕ} (hn : 1 ≤ n)
    (p : List ℕ → Bool) :
    ((lowerWeightStrings k n w).filter (fun s ↦ p (neck s) = true)).card =
      (((lowerWeightNecklaces k n w).filter (fun β ↦ p β)).map ap).flatten.length := by
  set S := (lowerWeightStrings k n w).filter (fun s ↦ p (neck s) = true)
  set N := ((lowerWeightStrings k n w).filter IsNecklace).filter (fun β ↦ p β = true)
  have hmaps : (S : Set (List ℕ)).MapsTo neck N := by
    intro s hs
    simp only [Finset.mem_coe, S, N, Finset.mem_filter] at hs ⊢
    have hne : s ≠ [] := List.ne_nil_of_length_pos
      (by rw [(mem_lowerWeightStrings_iff.mp hs.1).1.1]; omega)
    exact ⟨⟨neck_mem_lowerWeightStrings hs.1, isNecklace_neck hne⟩, hs.2⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∑ β ∈ N, (S.filter (fun s ↦ neck s = β)).card = ∑ β ∈ N, (ap β).length := by
    refine Finset.sum_congr rfl fun β hβ ↦ ?_
    simp only [N, Finset.mem_filter] at hβ
    have heq : S.filter (fun s ↦ neck s = β) =
        (lowerWeightStrings k n w).filter (fun s ↦ neck s = β) := by
      ext s
      simp only [S, Finset.mem_filter]
      exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2 ▸ hβ.2⟩, h.2⟩⟩
    rw [heq, neck_fiber_eq_rotationsFinset hn hβ.1.1 hβ.1.2, card_rotationsFinset hβ.1.2.ne_nil]
  rw [hfib, List.length_flatten, List.map_map,
    sum_map_eq_sum_toFinset ((nodup_lowerWeightNecklaces k n w).filter _) _]
  congr 1
  ext β
  simp [lowerWeightNecklaces_def, N]

/-- For $1 \le n$, $|\mathcal{G}_k(n, w^\uparrow)| = S_k(n, w^\uparrow)$. -/
theorem length_boundedGranddaddy (k : ℕ) {n : ℕ} (hn : 1 ≤ n) (w : ℕ) :
    (boundedGranddaddy k n w).length = cardLowerWeightStrings k n w := by
  simpa [cardLowerWeightStrings_def, boundedGranddaddy_def] using
    (card_filter_neck_eq_length_flatten (k := k) (w := w) hn (fun _ ↦ true)).symm

/-- For $1 \le n$, $|\mathcal{G}_k(n)| = k^n$. -/
theorem length_granddaddy (k : ℕ) {n : ℕ} (hn : 1 ≤ n) : (granddaddy k n).length = k ^ n := by
  rw [← boundedGranddaddy_eq_granddaddy_of_le (Nat.zero_le n),
    length_boundedGranddaddy k hn 0, cardLowerWeightStrings_of_le (Nat.zero_le n)]

/-- For $1 \le n$ and any $\alpha$, $T_k(n, w, \alpha)$ equals the total length of the
aperiodic prefixes of all necklaces in $\mathbf{N}_k(n, w^\uparrow)$ strictly smaller than
$\alpha$. -/
theorem countT_eq_length_flatten_filter (k : ℕ) {n : ℕ} (hn : 1 ≤ n) (w : ℕ) (α : List ℕ) :
    countT k n w α =
      (((lowerWeightNecklaces k n w).filter (· < α)).map ap).flatten.length := by
  simpa [countT_def, setT_def] using
    card_filter_neck_eq_length_flatten (k := k) (w := w) hn (fun β ↦ decide (β < α))

/-- Filtering a strictly increasing list by `(· < l[i])` equals `l.take i`. -/
theorem filter_lt_getElem_eq_take {l : List (List ℕ)} (hl : l.Pairwise (· < ·))
    {i : ℕ} (hi : i < l.length) : l.filter (· < l[i]) = l.take i := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    rcases List.pairwise_cons.mp hl with ⟨hat, htp⟩
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, List.take_zero, List.filter_eq_nil_iff,
        List.mem_cons, decide_eq_true_eq]
      rintro x (rfl | hx)
      · exact lt_irrefl _
      · exact not_lt_of_gt (hat x hx)
    | succ i =>
      have hit : i < t.length := by simp at hi; omega
      simp [hat t[i] (List.getElem_mem hit), ih htp hit]

/-- For $1 \le n$ and $\alpha_i$ at $0$-based index $i$ in $\mathbf{N}_k(n, w^\uparrow)$,
$T_k(n, w, \alpha_i)$ equals the length of the concatenation of the preceding `ap` blocks. -/
theorem countT_eq_length_flatten_take (k : ℕ) {n : ℕ} (hn : 1 ≤ n) (w : ℕ) {i : ℕ}
    (hi : i < (lowerWeightNecklaces k n w).length) :
    countT k n w (lowerWeightNecklaces k n w)[i] =
      (((lowerWeightNecklaces k n w).take i).map ap).flatten.length := by
  rw [countT_eq_length_flatten_filter k hn w,
    filter_lt_getElem_eq_take (pairwise_lt_lowerWeightNecklaces k n w) hi]

/-- The length-$n$ cyclic substring of $\mathcal{U}$ starting at $1$-based position $r$. -/
def cyclicSubstring (U : List ℕ) (n r : ℕ) : List ℕ :=
  (List.range n).map (fun i ↦ U.getD ((r - 1 + i) % U.length) 0)

theorem cyclicSubstring_def (U : List ℕ) (n r : ℕ) :
    cyclicSubstring U n r = (List.range n).map (fun i ↦ U.getD ((r - 1 + i) % U.length) 0) := by
  rfl
@[simp, grind =] theorem length_cyclicSubstring (U : List ℕ) (n r : ℕ) :
    (cyclicSubstring U n r).length = n := by simp [cyclicSubstring]

/-- When $1 \le |\mathcal{U}|$ and $n \le |\mathcal{U}|$, `cyclicSubstring U n r` agrees with
taking the first $n$ symbols of `U.rotate (r - 1)`. -/
theorem cyclicSubstring_eq_take_rotate {U : List ℕ} {n : ℕ} (hU : 1 ≤ U.length)
    (hn : n ≤ U.length) (r : ℕ) : cyclicSubstring U n r = (U.rotate (r - 1)).take n := by
  have hrot_len : n ≤ (U.rotate (r - 1)).length := by rw [List.length_rotate]; exact hn
  apply List.ext_getElem (by rw [length_cyclicSubstring, List.length_take_of_le hrot_len])
  intro i hi₁ hi₂
  simp only [cyclicSubstring, List.getElem_map, List.getElem_range, List.getElem_take,
    List.getElem_rotate, List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem (Nat.mod_lt _ hU), Nat.add_comm (r - 1) i]
  rfl

/-- A cyclic sequence $\mathcal{U}$ is a universal cycle of window length $n$ for a finite set
$S$ under representation `rep` if $|\mathcal{U}| = |S|$ and each `rep x` ($x \in S$) occurs at a
unique $1$-based starting index $1 \le r \le |\mathcal{U}|$. -/
def IsUniversalCycleFor {β : Type*} (U : List ℕ) (n : ℕ) (S : Finset β)
    (rep : β → List ℕ) : Prop :=
  U.length = S.card ∧
    ∀ x ∈ S, ∃! r : ℕ, (1 ≤ r ∧ r ≤ U.length) ∧ cyclicSubstring U n r = rep x

theorem isUniversalCycleFor_def {β : Type*} (U : List ℕ) (n : ℕ) (S : Finset β)
    (rep : β → List ℕ) :
    IsUniversalCycleFor U n S rep =
      (U.length = S.card ∧
        ∀ x ∈ S, ∃! r : ℕ, (1 ≤ r ∧ r ≤ U.length) ∧ cyclicSubstring U n r = rep x) := by rfl
@[simp, grind =] theorem isUniversalCycleFor_iff {β : Type*} {U : List ℕ} {n : ℕ} {S : Finset β}
    {rep : β → List ℕ} :
    IsUniversalCycleFor U n S rep ↔
      U.length = S.card ∧
        ∀ x ∈ S, ∃! r : ℕ, (1 ≤ r ∧ r ≤ U.length) ∧ cyclicSubstring U n r = rep x := by rfl

/-- A cyclic sequence $\mathcal{U}$ is a universal cycle for a finite set $S$ of length-$n$
strings if $|\mathcal{U}| = |S|$ and every $\mathbf{s} \in S$ occurs once cyclically in
$\mathcal{U}$. -/
def IsUniversalCycle (U : List ℕ) (n : ℕ) (S : Finset (List ℕ)) : Prop :=
  IsUniversalCycleFor U n S id

theorem isUniversalCycle_def (U : List ℕ) (n : ℕ) (S : Finset (List ℕ)) :
    IsUniversalCycle U n S =
      (U.length = S.card ∧
        ∀ s ∈ S, ∃! r : ℕ, (1 ≤ r ∧ r ≤ U.length) ∧ cyclicSubstring U n r = s) := by rfl
@[simp, grind =] theorem isUniversalCycle_iff {U : List ℕ} {n : ℕ} {S : Finset (List ℕ)} :
    IsUniversalCycle U n S ↔
      U.length = S.card ∧
        ∀ s ∈ S, ∃! r : ℕ, (1 ≤ r ∧ r ≤ U.length) ∧ cyclicSubstring U n r = s := by rfl

end Papers.arxiv_2603_11934
