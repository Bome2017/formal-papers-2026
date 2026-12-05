module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toshiharu Minematsu, Shunsuke Inenaga,
   "Efficient LCE Queries and Lexicographic Minimizers on Sliding Suffix Trees",
   arXiv:2607.00389, https://arxiv.org/abs/2607.00389. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.List.Lex
public import Papers.arxiv_2607_00389.Defs

/-!
# Depth-k Frontier Combinatorics and Token Order

Combinatorial foundation for Section 5.1 (`sec:kfrontier`) of Minematsu and Inenaga,
*Efficient LCE Queries and Lexicographic Minimizers on Sliding Suffix Trees* (`arXiv:2607.00389`).

This module establishes the prefix-interval properties of suffix leaves in lexicographic order
(reusing `CslibFrontier.Foundations.Data.List.Lex`), the short-leaf activation property
(Lemma 5, `lem:short-activation`), the existence of leaf representatives for every valid `k`-mer
via Lemma 2 (`repMap_spec`), and exact `k`-mer equality and order comparison via frontier tokens
and order-maintenance labels on representative suffix leaves (Lemma 6, `lem:token-order`).

## Main definitions

* `compareTokens`: constant-time comparison of two frontier tokens via identity check and
  order-maintenance comparison of their representative leaf handles.
* `numImplicit`: number of implicit suffixes `S.length - firstImplicit S` in a window `S`.

## Main results

* `short_leaf_activation`: Lemma 5 (`lem:short-activation`, `main.tex:626-637`), proving that an
  active suffix leaf whose suffix has length exactly `k` cannot share its length-`k` prefix with
  any other active suffix, and therefore starts a brand-new frontier class.
* `short_leaf_activation_stream`: stream-level specialization of Lemma 5 for `currentWindow d T`.
* `kmer_lt_iff_suffix_lt`, `kmer_interval_contiguous`: distinct `k`-mers induce the exact same
  strict lexicographic order on all suffixes sharing them, and real suffix leaves sharing a fixed
  `k`-mer form a contiguous interval in lexicographic leaf order (`main.tex:549, 654`).
* `repMap_kmer_eq`, `exists_leaf_rep_for_valid_kmer`: every valid `k`-mer position (whether
  explicit or implicit) folds via `repMap` to an active leaf-represented position with the same
  `k`-mer (`main.tex:555-557, 677-679`).
* `local_anchor_same_frontier`: any local anchor of string depth at least `k` shared by two
  suffixes places them in the same depth-`k` frontier class (`main.tex:543, 670`).
* `lem_token_order_eq_iff`, `lem_token_order_lt_iff`, `lem_token_order_cmp`: Lemma 6
  (`lem:token-order`, `main.tex:639-657`), proving `tok i = tok j ↔ kmerEquiv S k i j` and that
  distinct tokens compare identically to their `k`-mers via order-maintenance labels of
  representative suffix leaves.
* `firstImplicit_slideWindow_lower`, `leafEvent_amortized_budget`: active suffix leaves never
  become implicit across a window slide, bounding amortized leaf events by `2` per shift via
  `numImplicit`.
-/

public section

namespace Papers.arxiv_2607_00389

universe u

variable {α : Type u}

/-! ## Lemma 5 (`lem:short-activation`): Activation of a short leaf -/

/-- **Lemma 5 (`lem:short-activation`, `main.tex:626-637`)**:
if `i` is an active leaf-represented suffix of `S` whose suffix length `S.length - i` equals
`k > 0`, then no other valid `k`-mer position `j ≠ i` in `S` has the same length-`k` prefix.
Consequently, when a previously short active suffix leaf reaches length `k`, its `k`-mer
necessarily forms a new frontier class. -/
theorem short_leaf_activation {S : List α} {k i : ℕ}
    (hleaf : IsLeafRepresented S i) (hlen : S.length - i = k) (hk : 0 < k) :
    ∀ j, IsValidKmerPos S k j → kmer S k j = kmer S k i → j = i := by
  intro j hj heq
  have hi_eq_kmer : S.drop i = kmer S k i := by
    rw [kmer_eq_take_drop]
    exact (List.take_of_length_le (by simp only [List.length_drop]; omega)).symm
  have hpref : S.drop i <+: S.drop j := by
    rw [hi_eq_kmer, ← heq]
    exact kmer_prefix_drop S k j
  have hj_le_i : j ≤ i := by
    have := hj.2
    omega
  rcases Nat.eq_or_lt_of_le hj_le_i with rfl | hlt
  · rfl
  · exact absurd ⟨hleaf.1, j, hlt, hpref⟩ hleaf.2

/-- Stream-level specialization of Lemma 5 (`lem:short-activation`) for active positions in the
current sliding window `currentWindow d T`: if an active leaf-represented position `p` reaches
suffix length `T.length - p = k > 0`, then no other active `k`-mer position `q ≠ p` shares its
`k`-mer. -/
theorem short_leaf_activation_stream {d k p : ℕ} {T : List α}
    (hp_win : winStart d T ≤ p)
    (hleaf : IsLeafRepresented (currentWindow d T) (p - winStart d T))
    (hlen : T.length - p = k) (hk : 0 < k) :
    ∀ q, IsActiveKmerPos d k T q → kmer T k q = kmer T k p → q = p := by
  intro q hq heq
  obtain ⟨hq_win, hq_val⟩ := (isActiveKmerPos_iff_valid d k T).mp hq
  have hlen_w : (currentWindow d T).length - (p - winStart d T) = k := by
    simp only [length_currentWindow, winStart_eq_sub] at hp_win ⊢
    omega
  have heq_w : kmer (currentWindow d T) k (q - winStart d T) =
      kmer (currentWindow d T) k (p - winStart d T) := by
    rw [kmer_currentWindow d k T hq_win, kmer_currentWindow d k T hp_win, heq]
  have hsub := short_leaf_activation hleaf hlen_w hk (q - winStart d T) hq_val heq_w
  omega

/-! ## Suffix-leaf lexicographic order and contiguous frontier intervals -/

/-- Splitting any suffix at depth `k` into its `k`-mer prefix and the remainder. -/
theorem drop_eq_kmer_append (S : List α) (k i : ℕ) :
    S.drop i = kmer S k i ++ S.drop (i + k) := by
  rw [kmer_eq_take_drop, ← List.drop_drop, List.take_append_drop]

/-- Distinct leaf-represented positions have distinct suffixes (indeed different lengths). -/
theorem drop_ne_of_ne {S : List α} {i j : ℕ} (hi : i < S.length) (hj : j < S.length)
    (hne : i ≠ j) : S.drop i ≠ S.drop j := by
  intro h
  have hlen := congrArg List.length h
  simp only [List.length_drop] at hlen
  omega

/-- Strict `k`-mer order implies strict suffix order (via
`List.append_lt_append_of_lt_of_length_eq`). -/
theorem suffix_lt_of_kmer_lt [LinearOrder α] {S : List α} {k i j : ℕ}
    (hi : IsValidKmerPos S k i) (hj : IsValidKmerPos S k j)
    (hlt : kmer S k i < kmer S k j) : S.drop i < S.drop j := by
  rw [drop_eq_kmer_append S k i, drop_eq_kmer_append S k j]
  exact List.append_lt_append_of_lt_of_length_eq hlt
    ((length_kmer hi).trans (length_kmer hj).symm) _ _

/-- Suffix order implies `k`-mer order (via `List.take_le_take_of_le`). -/
theorem kmer_le_of_suffix_le [LinearOrder α] {S : List α} {k i j : ℕ}
    (hle : S.drop i ≤ S.drop j) : kmer S k i ≤ kmer S k j :=
  List.take_le_take_of_le hle k

/-- For distinct `k`-mers, strict `k`-mer order is equivalent to strict suffix order
(`main.tex:549, 654`). -/
theorem kmer_lt_iff_suffix_lt [LinearOrder α] {S : List α} {k i j : ℕ}
    (hi : IsValidKmerPos S k i) (hj : IsValidKmerPos S k j)
    (hne : kmer S k i ≠ kmer S k j) :
    kmer S k i < kmer S k j ↔ S.drop i < S.drop j := by
  constructor
  · exact suffix_lt_of_kmer_lt hi hj
  · intro hlt
    exact lt_of_le_of_ne (kmer_le_of_suffix_le (le_of_lt hlt)) hne

/-- For distinct `k`-mers, `compareOfLessAndEq` on the `k`-mers equals `compareOfLessAndEq` on
their full suffixes. -/
theorem compare_kmer_eq_compare_suffix_of_ne [LinearOrder α] {S : List α} {k i j : ℕ}
    (hi : IsValidKmerPos S k i) (hj : IsValidKmerPos S k j)
    (hne : kmer S k i ≠ kmer S k j) :
    compareOfLessAndEq (kmer S k i) (kmer S k j) = compareOfLessAndEq (S.drop i) (S.drop j) := by
  have hsne : S.drop i ≠ S.drop j := fun heq => hne (by simp only [kmer_eq_take_drop, heq])
  by_cases hlt : kmer S k i < kmer S k j
  · have hslt : S.drop i < S.drop j := suffix_lt_of_kmer_lt hi hj hlt
    simp only [compareOfLessAndEq, hlt, hslt, ↓reduceIte]
  · have hsnlt : ¬ (S.drop i < S.drop j) := fun hslt =>
      hlt ((kmer_lt_iff_suffix_lt hi hj hne).mpr hslt)
    simp only [compareOfLessAndEq, hlt, hsnlt, hne, hsne, ↓reduceIte]

/-- **Contiguity of frontier intervals (`main.tex:549, 654`)**:
any string `u` lying lexicographically between two suffixes with the same length-`k` prefix `w`
also has `w` as a prefix (via `List.IsPrefix.of_prefix_of_le_of_le`). -/
theorem prefix_of_kmer_eq_of_le_of_le [LinearOrder α] {S : List α} {k i j : ℕ} {w u : List α}
    (hwi : kmer S k i = w) (hwj : kmer S k j = w)
    (h1 : S.drop i ≤ u) (h2 : u ≤ S.drop j) : w <+: u :=
  List.IsPrefix.of_prefix_of_le_of_le
    (hwi ▸ kmer_prefix_drop S k i) (hwj ▸ kmer_prefix_drop S k j) h1 h2

/-- Contiguity of frontier classes among suffix positions: if `i` and `j` share a valid `k`-mer
and `S.drop i ≤ S.drop m ≤ S.drop j`, then `m` is also a valid `k`-mer position with the exact
same `k`-mer (`main.tex:549, 654`). -/
theorem kmer_interval_contiguous [LinearOrder α] {S : List α} {k i j m : ℕ}
    (hi : IsValidKmerPos S k i) (heq : kmer S k i = kmer S k j)
    (h1 : S.drop i ≤ S.drop m) (h2 : S.drop m ≤ S.drop j) :
    IsValidKmerPos S k m ∧ kmer S k m = kmer S k i := by
  have hpref : kmer S k i <+: S.drop m :=
    prefix_of_kmer_eq_of_le_of_le rfl heq.symm h1 h2
  obtain ⟨tail, htail⟩ := hpref
  have hlen : k ≤ (S.drop m).length := by
    rw [← htail, List.length_append, length_kmer hi]
    omega
  have hm : IsValidKmerPos S k m :=
    ⟨hi.1, by simp only [List.length_drop] at hlen; have := hi.1; omega⟩
  refine ⟨hm, ?_⟩
  rw [kmer_eq_take_drop, ← htail, List.take_append_of_le_length (by rw [length_kmer hi]),
    List.take_of_length_le (by rw [length_kmer hi])]

/-! ## Representative leaf folding and local-anchor frontier access -/

/-- If `S.drop i <+: S.drop r` and `i` is a valid `k`-mer position, then `r` is also a valid
`k`-mer position with the same `k`-mer. -/
theorem kmer_eq_of_drop_prefix {S : List α} {k i r : ℕ}
    (hi : IsValidKmerPos S k i) (hpref : S.drop i <+: S.drop r) :
    IsValidKmerPos S k r ∧ kmer S k r = kmer S k i := by
  obtain ⟨tail, htail⟩ := hpref
  have hlen_i : k ≤ (S.drop i).length := by
    simp only [List.length_drop]; have := hi.2; omega
  have hlen_r : k ≤ (S.drop r).length := by
    rw [← htail, List.length_append]; omega
  refine ⟨⟨hi.1, by simp only [List.length_drop] at hlen_r; have := hi.1; omega⟩, ?_⟩
  rw [kmer_eq_take_drop, ← htail, List.take_append_of_le_length hlen_i, kmer_eq_take_drop]

/-- **Implicit-suffix folding to a leaf representative (`main.tex:555-557, 653`)**:
for every valid `k`-mer position `i`, `repMap (firstImplicit S) L i` is an active leaf-represented
valid `k`-mer position with the exact same `k`-mer as `i` (using Lemma 2 via `repMap_spec`). -/
theorem repMap_kmer_eq [DecidableEq α] {S : List α} {k L i : ℕ}
    (hL : firstImplicit S < S.length →
      L < firstImplicit S ∧ S.drop (firstImplicit S) <+: S.drop L)
    (hi : IsValidKmerPos S k i) :
    IsLeafRepresented S (repMap (firstImplicit S) L i) ∧
      IsValidKmerPos S k (repMap (firstImplicit S) L i) ∧
      kmer S k (repMap (firstImplicit S) L i) = kmer S k i := by
  have hi_lt : i < S.length := by have := hi.1; have := hi.2; omega
  obtain ⟨hleaf, hpref⟩ := repMap_spec hL hi_lt
  obtain ⟨hval, hkmer⟩ := kmer_eq_of_drop_prefix hi hpref
  exact ⟨hleaf, hval, hkmer⟩

/-- **Existence of an active descendant leaf for every surviving `k`-mer
(`main.tex:563, 677-679`)**:
for every valid `k`-mer position `i` in `S`, there exists an active leaf-represented position `r`
in `S` whose suffix has `kmer S k i` as its length-`k` prefix. -/
theorem exists_leaf_rep_for_valid_kmer {S : List α} {k i : ℕ}
    (hi : IsValidKmerPos S k i) :
    ∃ r, IsLeafRepresented S r ∧ IsValidKmerPos S k r ∧ kmer S k r = kmer S k i := by
  classical
  by_cases himp : firstImplicit S < S.length
  · obtain ⟨L, hLa, hpref⟩ := exists_descendant_leaf_of_implicit himp
    exact ⟨repMap (firstImplicit S) L i, repMap_kmer_eq (fun _ => ⟨hLa, hpref.2⟩) hi⟩
  · have hi_lt : i < S.length := by have := hi.1; have := hi.2; omega
    exact ⟨i, (isLeafRepresented_iff_lt_firstImplicit hi_lt).mpr (by omega), hi, rfl⟩

/-- **Local-anchor frontier rule (`main.tex:543, 670`)**:
if two valid `k`-mer positions `i` and `r` share a common ancestor string `z` of length at least
`k` (`z <+: S.drop i`, `z <+: S.drop r`, `k ≤ z.length`), then they lie in the same depth-`k`
frontier class (`kmer S k i = kmer S k r`). -/
theorem local_anchor_same_frontier {S : List α} {k i r : ℕ} {z : List α}
    (hz_len : k ≤ z.length) (hzi : z <+: S.drop i) (hzr : z <+: S.drop r) :
    kmer S k i = kmer S k r := by
  obtain ⟨ti, hti⟩ := hzi
  obtain ⟨tr, htr⟩ := hzr
  rw [kmer_eq_take_drop, kmer_eq_take_drop, ← hti, ← htr, List.take_append_of_le_length hz_len,
    List.take_append_of_le_length hz_len]

/-- Equivalent LCE formulation of the local-anchor frontier rule: if `k ≤ lce S i r`, then
`kmer S k i = kmer S k r`. -/
theorem local_anchor_same_frontier_of_lce [DecidableEq α] {S : List α} {k i r : ℕ}
    (hlce : k ≤ lce S i r) : kmer S k i = kmer S k r :=
  (le_lce_iff.mp hlce).2.2

/-! ## Lemma 6 (`lem:token-order`): Equality and order by frontier tokens -/

/-- Constant-time comparison of two frontier tokens `t₁, t₂` using equality check on tokens and
order-maintenance comparison `omCmp` on their representative handles (`main.tex:548, 648`). -/
@[expose] def compareTokens {Tok Handle : Type*} [DecidableEq Tok]
    (repHandle : Tok → Option Handle) (omCmp : Handle → Handle → Ordering)
    (t₁ t₂ : Tok) : Ordering :=
  if t₁ = t₂ then
    .eq
  else
    match repHandle t₁, repHandle t₂ with
    | some h₁, some h₂ => omCmp h₁ h₂
    | _, _ => .eq

/-- Comparing a token with itself returns `.eq`. -/
@[simp] theorem compareTokens_self {Tok Handle : Type*} [DecidableEq Tok]
    (repHandle : Tok → Option Handle) (omCmp : Handle → Handle → Ordering) (t : Tok) :
    compareTokens repHandle omCmp t t = .eq := by
  simp only [compareTokens, ↓reduceIte]

/-- Comparing distinct tokens delegates to `omCmp` on their representative handles. -/
theorem compareTokens_of_ne {Tok Handle : Type*} [DecidableEq Tok]
    (repHandle : Tok → Option Handle) (omCmp : Handle → Handle → Ordering)
    {t₁ t₂ : Tok} (hne : t₁ ≠ t₂) :
    compareTokens repHandle omCmp t₁ t₂ =
      match repHandle t₁, repHandle t₂ with
      | some h₁, some h₂ => omCmp h₁ h₂
      | _, _ => .eq := by
  simp only [compareTokens, hne, ↓reduceIte]

/-- **Lemma 6, Part 1 (`lem:token-order`, `main.tex:639-647`)**:
if leaf-represented valid positions share a token iff they share a `k`-mer (`htok_leaf`), and
every valid position folds to its `repMap` representative leaf (`htok_fold`), then for ALL valid
`k`-mer positions `i, j` (explicit or implicit), `tok i = tok j ↔ kmerEquiv S k i j`. -/
theorem lem_token_order_eq_iff [DecidableEq α] {Tok : Type*} {S : List α} {k L : ℕ}
    {tok : ℕ → Option Tok}
    (hL : firstImplicit S < S.length →
      L < firstImplicit S ∧ S.drop (firstImplicit S) <+: S.drop L)
    (htok_leaf : ∀ x y, IsLeafRepresented S x → IsValidKmerPos S k x →
      IsLeafRepresented S y → IsValidKmerPos S k y →
      (tok x = tok y ↔ kmerEquiv S k x y))
    (htok_fold : ∀ x, IsValidKmerPos S k x →
      tok x = tok (repMap (firstImplicit S) L x))
    {i j : ℕ} (hi : IsValidKmerPos S k i) (hj : IsValidKmerPos S k j) :
    tok i = tok j ↔ kmerEquiv S k i j := by
  obtain ⟨hli, hvi, hki⟩ := repMap_kmer_eq hL hi
  obtain ⟨hlj, hvj, hkj⟩ := repMap_kmer_eq hL hj
  rw [htok_fold i hi, htok_fold j hj, htok_leaf _ _ hli hvi hlj hvj]
  simp only [kmerEquiv_iff_eq, hki, hkj]

/-- **Lemma 6, Part 2 (`lem:token-order`, `main.tex:648-657`)**:
if `tok i = some t₁`, `tok j = some t₂` with `t₁ ≠ t₂`, and representative leaf handles `h₁, h₂`
of `t₁, t₂` sit at active suffix leaves in the same frontier classes with order-maintenance
comparison `omCmp` matching lexicographic suffix-leaf order, then `omCmp h₁ h₂` equals
`compareOfLessAndEq (kmer S k i) (kmer S k j)`. -/
theorem lem_token_order_cmp_ne [LinearOrder α] {Tok Handle : Type*} {S : List α} {k L : ℕ}
    {tok : ℕ → Option Tok} {handlePos : Handle → ℕ}
    {omCmp : Handle → Handle → Ordering}
    (hL : firstImplicit S < S.length →
      L < firstImplicit S ∧ S.drop (firstImplicit S) <+: S.drop L)
    (htok_leaf : ∀ x y, IsLeafRepresented S x → IsValidKmerPos S k x →
      IsLeafRepresented S y → IsValidKmerPos S k y →
      (tok x = tok y ↔ kmerEquiv S k x y))
    (htok_fold : ∀ x, IsValidKmerPos S k x →
      tok x = tok (repMap (firstImplicit S) L x))
    {i j : ℕ} {t₁ t₂ : Tok} {h₁ h₂ : Handle}
    (hi : IsValidKmerPos S k i) (hj : IsValidKmerPos S k j)
    (hti : tok i = some t₁) (htj : tok j = some t₂) (hne : t₁ ≠ t₂)
    (h1_leaf : IsLeafRepresented S (handlePos h₁))
    (h1_val : IsValidKmerPos S k (handlePos h₁))
    (h1_tok : tok (handlePos h₁) = some t₁)
    (h2_leaf : IsLeafRepresented S (handlePos h₂))
    (h2_val : IsValidKmerPos S k (handlePos h₂))
    (h2_tok : tok (handlePos h₂) = some t₂)
    (hom : omCmp h₁ h₂ = compareOfLessAndEq (S.drop (handlePos h₁)) (S.drop (handlePos h₂))) :
    omCmp h₁ h₂ = compareOfLessAndEq (kmer S k i) (kmer S k j) := by
  have hk1 : kmer S k (handlePos h₁) = kmer S k i :=
    (lem_token_order_eq_iff hL htok_leaf htok_fold h1_val hi).mp (h1_tok.trans hti.symm)
  have hk2 : kmer S k (handlePos h₂) = kmer S k j :=
    (lem_token_order_eq_iff hL htok_leaf htok_fold h2_val hj).mp (h2_tok.trans htj.symm)
  have hkne : kmer S k (handlePos h₁) ≠ kmer S k (handlePos h₂) := by
    intro heq
    have ht := (htok_leaf _ _ h1_leaf h1_val h2_leaf h2_val).mpr heq
    rw [h1_tok, h2_tok] at ht
    exact hne (Option.some.inj ht)
  rw [hom, ← compare_kmer_eq_compare_suffix_of_ne h1_val h2_val hkne, hk1, hk2]

/-- **Lemma 6, strict-order form (`lem:token-order`, `main.tex:648`)**:
for distinct tokens `t₁ ≠ t₂` at valid positions `i, j`, `omCmp h₁ h₂ = .lt` iff
`kmer S k i < kmer S k j`. -/
theorem lem_token_order_lt_iff [LinearOrder α] {Tok Handle : Type*} {S : List α} {k L : ℕ}
    {tok : ℕ → Option Tok} {handlePos : Handle → ℕ}
    {omCmp : Handle → Handle → Ordering}
    (hL : firstImplicit S < S.length →
      L < firstImplicit S ∧ S.drop (firstImplicit S) <+: S.drop L)
    (htok_leaf : ∀ x y, IsLeafRepresented S x → IsValidKmerPos S k x →
      IsLeafRepresented S y → IsValidKmerPos S k y →
      (tok x = tok y ↔ kmerEquiv S k x y))
    (htok_fold : ∀ x, IsValidKmerPos S k x →
      tok x = tok (repMap (firstImplicit S) L x))
    {i j : ℕ} {t₁ t₂ : Tok} {h₁ h₂ : Handle}
    (hi : IsValidKmerPos S k i) (hj : IsValidKmerPos S k j)
    (hti : tok i = some t₁) (htj : tok j = some t₂) (hne : t₁ ≠ t₂)
    (h1_leaf : IsLeafRepresented S (handlePos h₁))
    (h1_val : IsValidKmerPos S k (handlePos h₁))
    (h1_tok : tok (handlePos h₁) = some t₁)
    (h2_leaf : IsLeafRepresented S (handlePos h₂))
    (h2_val : IsValidKmerPos S k (handlePos h₂))
    (h2_tok : tok (handlePos h₂) = some t₂)
    (hom : omCmp h₁ h₂ = compareOfLessAndEq (S.drop (handlePos h₁)) (S.drop (handlePos h₂))) :
    omCmp h₁ h₂ = .lt ↔ kmer S k i < kmer S k j := by
  rw [lem_token_order_cmp_ne hL htok_leaf htok_fold hi hj hti htj hne
    h1_leaf h1_val h1_tok h2_leaf h2_val h2_tok hom]
  simp only [compareOfLessAndEq]
  split_ifs with hlt heq
  · simp [hlt]
  · simp [hlt]
  · simp [hlt]

/-- **Lemma 6, unified `compareTokens` correctness (`lem:token-order`, `main.tex:639-657`)**:
for ALL valid `k`-mer positions `i, j` (whether their tokens are equal or distinct),
`compareTokens repHandle omCmp t₁ t₂ = compareOfLessAndEq (kmer S k i) (kmer S k j)`. -/
theorem lem_token_order_cmp [LinearOrder α] {Tok Handle : Type*} [DecidableEq Tok]
    {S : List α} {k L : ℕ}
    {tok : ℕ → Option Tok} {repHandle : Tok → Option Handle}
    {handlePos : Handle → ℕ} {omCmp : Handle → Handle → Ordering}
    (hL : firstImplicit S < S.length →
      L < firstImplicit S ∧ S.drop (firstImplicit S) <+: S.drop L)
    (htok_leaf : ∀ x y, IsLeafRepresented S x → IsValidKmerPos S k x →
      IsLeafRepresented S y → IsValidKmerPos S k y →
      (tok x = tok y ↔ kmerEquiv S k x y))
    (htok_fold : ∀ x, IsValidKmerPos S k x →
      tok x = tok (repMap (firstImplicit S) L x))
    (hrep : ∀ t, (∃ i, IsValidKmerPos S k i ∧ tok i = some t) →
      ∃ h, repHandle t = some h ∧ IsLeafRepresented S (handlePos h) ∧
        IsValidKmerPos S k (handlePos h) ∧ tok (handlePos h) = some t)
    (hom : ∀ h₁ h₂, IsLeafRepresented S (handlePos h₁) → IsLeafRepresented S (handlePos h₂) →
      omCmp h₁ h₂ = compareOfLessAndEq (S.drop (handlePos h₁)) (S.drop (handlePos h₂)))
    {i j : ℕ} {t₁ t₂ : Tok}
    (hi : IsValidKmerPos S k i) (hj : IsValidKmerPos S k j)
    (hti : tok i = some t₁) (htj : tok j = some t₂) :
    compareTokens repHandle omCmp t₁ t₂ = compareOfLessAndEq (kmer S k i) (kmer S k j) := by
  unfold compareTokens
  by_cases hteq : t₁ = t₂
  · subst hteq
    simp only [↓reduceIte]
    have hkeq : kmer S k i = kmer S k j :=
      (lem_token_order_eq_iff hL htok_leaf htok_fold hi hj).mp (hti.trans htj.symm)
    simp only [hkeq, compareOfLessAndEq, lt_irrefl, ↓reduceIte]
  · simp only [hteq, ↓reduceIte]
    obtain ⟨h₁, hr1, hl1, hv1, ht1⟩ := hrep t₁ ⟨i, hi, hti⟩
    obtain ⟨h₂, hr2, hl2, hv2, ht2⟩ := hrep t₂ ⟨j, hj, htj⟩
    rw [hr1, hr2]
    exact lem_token_order_cmp_ne hL htok_leaf htok_fold hi hj hti htj hteq
      hl1 hv1 ht1 hl2 hv2 ht2 (hom h₁ h₂ hl1 hl2)

/-! ## Implicit-suffix potential for sliding suffix-tree leaf events -/

/-- Number of implicit suffixes in window `S`: `S.length - firstImplicit S`.
Every active suffix leaf stays leaf-represented until it expires from the window, so each newly
created leaf consumes one unit of `numImplicit` (plus at most `1` for the new character). -/
@[expose] def numImplicit [DecidableEq α] (S : List α) : ℕ :=
  S.length - firstImplicit S

/-- Appending a character preserves leaf-representedness of every suffix (`main.tex:203-206`). -/
theorem isLeafRepresented_append_singleton {S : List α} {c : α} {i : ℕ}
    (h : IsLeafRepresented S i) : IsLeafRepresented (S ++ [c]) i := by
  refine ⟨by rw [List.length_append, List.length_singleton]; have := h.1; omega, ?_⟩
  rintro ⟨_, j, hji, hpref⟩
  apply h.2
  refine ⟨h.1, j, hji, ?_⟩
  obtain ⟨tail, htail⟩ := hpref
  have hdi : (S ++ [c]).drop i = S.drop i ++ [c] :=
    List.drop_append_of_le_length (Nat.le_of_lt h.1)
  have hdj : (S ++ [c]).drop j = S.drop j ++ [c] :=
    List.drop_append_of_le_length (by have := h.1; omega)
  rw [hdi, hdj] at htail
  have hlen_i : (S.drop i).length ≤ (S.drop j).length := by
    simp only [List.length_drop]; omega
  have htake := congrArg (List.take (S.drop i).length) htail
  rw [List.append_assoc, List.take_append_of_le_length le_rfl, List.take_length,
    List.take_append_of_le_length hlen_i] at htake
  exact ⟨(S.drop j).drop (S.drop i).length, by
    conv_lhs => arg 1; rw [htake]
    exact List.take_append_drop _ _⟩

/-- Deleting the leading character preserves leaf-representedness of all remaining suffixes
`1 ≤ i < S.length`. -/
theorem isLeafRepresented_drop_one {S : List α} {i : ℕ}
    (h : IsLeafRepresented S (i + 1)) : IsLeafRepresented (S.drop 1) i := by
  refine ⟨by simp only [List.length_drop]; have := h.1; omega, ?_⟩
  rintro ⟨_, j, hji, hpref⟩
  apply h.2
  refine ⟨h.1, j + 1, by omega, ?_⟩
  simpa only [List.drop_drop, Nat.add_comm 1] using hpref

/-- Shifting a window preserves leaf-representedness of every non-expiring suffix leaf. -/
theorem isLeafRepresented_slideWindow {d i : ℕ} {S : List α} {c : α}
    (h : IsLeafRepresented S i)
    (hkeep : (S.length + 1) - d ≤ i) :
    IsLeafRepresented (slideWindow d S c) (i - ((S.length + 1) - d)) := by
  rw [slideWindow_eq_drop_append]
  by_cases hlt : S.length < d
  · have hsub : S.length + 1 - d = 0 := by omega
    rw [hsub, Nat.sub_zero, List.drop_zero]
    exact isLeafRepresented_append_singleton h
  · by_cases hd : d = 0
    · subst hd; have := h.1; omega
    · by_cases hle : S.length ≤ d
      · have hsub : S.length + 1 - d = 1 := by omega
        rw [hsub]
        have hi : i = (i - 1) + 1 := by omega
        have h1 : IsLeafRepresented (S ++ [c]) ((i - 1) + 1) :=
          hi ▸ isLeafRepresented_append_singleton h
        exact isLeafRepresented_drop_one h1
      · have : S.length + 1 - d ≤ i := hkeep
        have := h.1
        have hdrop_eq : (S ++ [c]).drop (S.length + 1 - d) =
            S.drop (S.length + 1 - d) ++ [c] :=
          List.drop_append_of_le_length (by omega)
        rw [hdrop_eq]
        refine isLeafRepresented_append_singleton ?_
        refine ⟨by simp only [List.length_drop]; omega, ?_⟩
        rintro ⟨_, j, hji, hpref⟩
        apply h.2
        refine ⟨h.1, (S.length + 1 - d) + j, by omega, ?_⟩
        rw [List.drop_drop, Nat.add_sub_cancel' hkeep] at hpref
        simpa only [List.drop_drop] using hpref

/-- Lower bound on `firstImplicit` after `slideWindow`: when `S.length ≤ d`, at most one leaf
(index `0`, when `S.length = d`) expires, so `firstImplicit` drops by at most `1`. -/
theorem firstImplicit_slideWindow_lower [DecidableEq α] {d : ℕ} {S : List α}
    (hlen : S.length ≤ d) (c : α) :
    firstImplicit S - (if S.length < d then 0 else 1) ≤ firstImplicit (slideWindow d S c) := by
  by_cases hlt : S.length < d
  · simp only [hlt, ↓reduceIte, Nat.sub_zero]
    by_contra hgt
    push Not at hgt
    have ha : firstImplicit (slideWindow d S c) < firstImplicit S := hgt
    have ha_lt : firstImplicit (slideWindow d S c) < S.length :=
      lt_of_lt_of_le ha (firstImplicit_le_length S)
    have hleaf_old : IsLeafRepresented S (firstImplicit (slideWindow d S c)) :=
      (isLeafRepresented_iff_lt_firstImplicit ha_lt).mpr ha
    have hsub : S.length + 1 - d = 0 := by omega
    have hleaf_new : IsLeafRepresented (slideWindow d S c) (firstImplicit (slideWindow d S c)) := by
      simpa only [hsub, Nat.sub_zero] using isLeafRepresented_slideWindow (d := d) (c := c)
        hleaf_old (by omega)
    have ha_new_lt : firstImplicit (slideWindow d S c) < (slideWindow d S c).length := by
      rw [length_slideWindow]; omega
    exact absurd ((isLeafRepresented_iff_lt_firstImplicit ha_new_lt).mp hleaf_new) (lt_irrefl _)
  · simp only [hlt, ↓reduceIte]
    by_contra hgt
    push Not at hgt
    have hd : 0 < d := by
      have := firstImplicit_le_length S; omega
    have hseq : S.length = d := by omega
    have hsub : S.length + 1 - d = 1 := by omega
    set a' := firstImplicit (slideWindow d S c)
    have ha1_lt : a' + 1 < firstImplicit S := by omega
    have ha1_len : a' + 1 < S.length := lt_of_lt_of_le ha1_lt (firstImplicit_le_length S)
    have hleaf_old : IsLeafRepresented S (a' + 1) :=
      (isLeafRepresented_iff_lt_firstImplicit ha1_len).mpr ha1_lt
    have hleaf_new : IsLeafRepresented (slideWindow d S c) a' := by
      have h := isLeafRepresented_slideWindow (d := d) (c := c) hleaf_old (by omega)
      simpa only [hsub, Nat.add_sub_cancel] using h
    have ha'_len : a' < (slideWindow d S c).length := by
      rw [length_slideWindow]; omega
    exact absurd ((isLeafRepresented_iff_lt_firstImplicit ha'_len).mp hleaf_new) (lt_irrefl _)

/-- **Amortized leaf-event budget (`numImplicit` potential)**:
if a shift from `S` (`S.length ≤ d`) to `S' = slideWindow d S c` produces `nEvents` leaf events
consisting of at most `1` expiry event (when `S.length = d`) plus the
`firstImplicit S' - (firstImplicit S - (if S.length < d then 0 else 1))` newly leaf-represented
positions, then `nEvents + numImplicit S' ≤ numImplicit S + 2`. -/
theorem leafEvent_amortized_budget [DecidableEq α] {d nEvents : ℕ} {S : List α}
    (hlen : S.length ≤ d) (c : α)
    (hbound : nEvents ≤ (if S.length < d then 0 else 1) +
      (firstImplicit (slideWindow d S c) - (firstImplicit S - (if S.length < d then 0 else 1)))) :
    nEvents + numImplicit (slideWindow d S c) ≤ numImplicit S + 2 := by
  have hlow := firstImplicit_slideWindow_lower hlen c
  have haS := firstImplicit_le_length (S := S)
  have haS' := firstImplicit_le_length (S := slideWindow d S c)
  have hlen' := length_slideWindow d S c
  unfold numImplicit
  by_cases hlt : S.length < d
  · simp only [hlt, ↓reduceIte, Nat.sub_zero, Nat.zero_add] at hbound hlow
    omega
  · simp only [hlt, ↓reduceIte] at hbound hlow
    by_cases hS0 : S.length = 0
    · have hd0 : d = 0 := by omega
      have hSnil : S = [] := List.eq_nil_of_length_eq_zero hS0
      subst hd0; subst hSnil
      have hsw : slideWindow 0 ([] : List α) c = [] := rfl
      rw [hsw] at hbound haS' ⊢
      have hfi : firstImplicit ([] : List α) = 0 := by omega
      rw [hfi] at hbound ⊢
      simp only [List.length_nil, Nat.sub_zero] at hbound ⊢
      omega
    · have ha_pos : 1 ≤ firstImplicit S := by
        have h0 : IsLeafRepresented S 0 := isLeafRepresented_zero (by omega)
        have := (isLeafRepresented_iff_lt_firstImplicit (by omega)).mp h0
        omega
      omega

end Papers.arxiv_2607_00389
