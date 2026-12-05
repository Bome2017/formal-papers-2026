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

public import Papers.arxiv_2603_11934.BoundedTriple
public import PaperLib.Combinatorics.Words.DeBruijnCycle

/-!
# Bounded Ranking, Universal Cycle Theorem, and `granddaddyRank`

Formalizes the main ranking and universal-cycle theorems from Section 4 (`\label{sec:bounded}`,
lines 449–475) of Gabric, Imam, Janik-Jones, and Sawada (`arXiv:2603.11934v1`) under standard
Lean axioms: `boundedRank`, the equality $T_k(n, w, \delta_2) = T_k(n, w, \beta_2)$, universality
of $\mathcal{G}_k(n, w^\uparrow)$ and $\mathcal{G}_k(n)$, and correctness/uniqueness of
`boundedRank` and `granddaddyRank`, together with bridges to
`PaperLib.Combinatorics.Words.DeBruijnCycle`.

## Main declarations

- `Papers.arxiv_2603_11934.boundedRank`,
  `Papers.arxiv_2603_11934.boundedRank_of_ge`,
  `Papers.arxiv_2603_11934.boundedRank_of_wraparound`,
  `Papers.arxiv_2603_11934.boundedRank_of_notMem_wraparound`.
- `Papers.arxiv_2603_11934.countT_delta2_eq_countT_beta2`,
  `Papers.arxiv_2603_11934.cyclicSubstring_boundedGranddaddy_boundedRank`,
  `Papers.arxiv_2603_11934.boundedRank_spec`,
  `Papers.arxiv_2603_11934.boundedRank_unique`.
- `Papers.arxiv_2603_11934.isUniversalCycle_boundedGranddaddy`,
  `Papers.arxiv_2603_11934.boundedRank_zero_eq_granddaddyRank`,
  `Papers.arxiv_2603_11934.isUniversalCycle_granddaddy`,
  `Papers.arxiv_2603_11934.granddaddyRank_spec`,
  `Papers.arxiv_2603_11934.granddaddyRank_unique`.
- `Papers.arxiv_2603_11934.cyclicSubstring_eq_cyclicFactor`,
  `Papers.arxiv_2603_11934.isUniversalCycle_iff_list_isUniversalCycleFor`,
  `Papers.arxiv_2603_11934.list_isUniversalCycleFor_boundedGranddaddy`,
  `Papers.arxiv_2603_11934.list_isUniversalCycleFor_granddaddy`,
  `Papers.arxiv_2603_11934.isDeBruijnSequence_granddaddy`.

## Source correspondence

- `subset.tex` (`arXiv:2603.11934v1`), Section 4 (lines 449–475).

## Formalization Notes

None in this module; see `Papers/arxiv_2603_11934/BoundedExamples.lean` and
`Papers/arxiv_2603_11934/README.md` (`## Formalization Notes`) for compiled statement notes.
-/

public section

namespace Papers.arxiv_2603_11934

open Finset

private theorem getD_eq_getElem {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

private theorem getElem_congr_idx {α : Type*} (l : List α) {i j : ℕ} (h : i = j)
    (hi : i < l.length) : l[i] = l[j]'(h ▸ hi) := by subst h; rfl

private theorem pairwise_lt_getElem {l : List (List ℕ)} (hl : l.Pairwise (· < ·)) {a b : ℕ}
    (hab : a < b) (hb : b < l.length) : l[a] < l[b] :=
  List.pairwise_iff_getElem.mp hl a b (by omega) hb hab

private theorem getElem_le_getElem_of_le {l : List (List ℕ)} (hl : l.Pairwise (· < ·)) {a b : ℕ}
    (hab : a ≤ b) (hb : b < l.length) : l[a] ≤ l[b] := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · exact (pairwise_lt_getElem hl hlt hb).le

/-! ### Bounded ranking, universal cycle theorem, and `granddaddyRank` verification -/

/-- The $1$-based rank of $\mathbf{s}$ in the bounded-weight Granddaddy sequence
$\mathcal{G}_k(n, w^\uparrow)$. -/
def boundedRank (k n w : ℕ) (s : List ℕ) : ℕ :=
  if k * n ≤ w then 1
  else match (List.range n).find? (fun j ↦ decide (s = boundedWraparound k n w j)) with
    | some j => cardLowerWeightStrings k n w - (n - j) + 1
    | none => countT k n w (beta2 k n s) - (splitP s).length + 1

theorem boundedRank_def (k n w : ℕ) (s : List ℕ) :
    boundedRank k n w s =
      if k * n ≤ w then 1
      else match (List.range n).find? (fun j ↦ decide (s = boundedWraparound k n w j)) with
        | some j => cardLowerWeightStrings k n w - (n - j) + 1
        | none => countT k n w (beta2 k n s) - (splitP s).length + 1 := by rfl

/-- When $kn \le w$, `boundedRank k n w s = 1`. -/
theorem boundedRank_of_ge {k n w : ℕ} (hw : k * n ≤ w) (s : List ℕ) :
    boundedRank k n w s = 1 := by
  rw [boundedRank_def, ite_eq_left_iff.mpr fun nh ↦ absurd hw nh]

/-- On bounded wraparound strings ($1 < k, 1 < n, w < kn, j < n$), `boundedRank` evaluates to
$S_k(n, w^\uparrow) - (n - j) + 1$. -/
theorem boundedRank_of_wraparound {k n w j : ℕ} (hk : 1 < k) (hn : 1 < n) (hw : w < k * n)
    (hj : j < n) :
    boundedRank k n w (boundedWraparound k n w j) = cardLowerWeightStrings k n w - (n - j) + 1 := by
  rw [boundedRank_def, ite_eq_right_iff.mpr fun h ↦ absurd hw (not_lt_of_ge h)]
  set p : ℕ → Bool := fun m ↦ decide (boundedWraparound k n w j = boundedWraparound k n w m)
  cases hfind : (List.range n).find? p with
  | none =>
    have hnone := List.find?_eq_none.mp hfind j (List.mem_range.mpr hj)
    simp [p] at hnone
  | some m =>
    have hm_lt : m < n := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
    have hm_eq : boundedWraparound k n w j = boundedWraparound k n w m :=
      of_decide_eq_true (by simpa [p] using List.find?_some hfind)
    rw [← boundedWraparound_injOn hk hn hw hj hm_lt hm_eq]

/-- On non-wraparound strings ($w < kn$), `boundedRank` evaluates to
$T_k(n, w, \beta_2) - |\mathrm{splitP}(\mathbf{s})| + 1$. -/
theorem boundedRank_of_notMem_wraparound {k n w : ℕ} (hw : w < k * n) {s : List ℕ}
    (hnw : s ∉ (Finset.range n).image (boundedWraparound k n w)) :
    boundedRank k n w s = countT k n w (beta2 k n s) - (splitP s).length + 1 := by
  rw [boundedRank_def, ite_eq_right_iff.mpr fun h ↦ absurd hw (not_lt_of_ge h)]
  set p : ℕ → Bool := fun j ↦ decide (s = boundedWraparound k n w j)
  cases hfind : (List.range n).find? p with
  | none => rfl
  | some j =>
    have hj_lt : j < n := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
    have hs_eq : s = boundedWraparound k n w j :=
      of_decide_eq_true (by simpa [p] using List.find?_some hfind)
    exact absurd (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj_lt, hs_eq.symm⟩) hnw

private theorem boundedRank_of_find_some {k n w j : ℕ} (hw : w < k * n) {s : List ℕ}
    (h : (List.range n).find? (fun m ↦ decide (s = boundedWraparound k n w m)) = some j) :
    boundedRank k n w s = cardLowerWeightStrings k n w - (n - j) + 1 := by
  rw [boundedRank_def, ite_eq_right_iff.mpr (fun nh ↦ absurd hw (not_lt_of_ge nh)), h]

private theorem boundedRank_of_find_none {k n w : ℕ} (hw : w < k * n) {s : List ℕ}
    (h : (List.range n).find? (fun m ↦ decide (s = boundedWraparound k n w m)) = none) :
    boundedRank k n w s = countT k n w (beta2 k n s) - (splitP s).length + 1 := by
  rw [boundedRank_def, ite_eq_right_iff.mpr (fun nh ↦ absurd hw (not_lt_of_ge nh)), h]

/-- For $1 < k$, $1 < n$, $w < kn$, and any non-wraparound string
$\mathbf{s} \in \mathbf{S}_k(n, w^\uparrow)$,
$T_k(n, w, \delta_2) = T_k(n, w, \beta_2)$. -/
theorem countT_delta2_eq_countT_beta2 {k n w : ℕ} (hk : 1 < k) (hn : 1 < n) (hw : w < k * n)
    {s : List ℕ} (hs : s ∈ lowerWeightStrings k n w)
    (hnw : s ∉ (Finset.range n).image (boundedWraparound k n w)) :
    countT k n w (delta2 k n w s) = countT k n w (beta2 k n s) := by
  rcases delta2_spec hk hn hw hs hnw with ⟨i₂, hi₂, hi₂_min, hδ2, _, _, hβ2_le, _, _, _⟩
  rw [countT_def, setT_def, countT_def, setT_def]
  congr 1; ext x; simp only [Finset.mem_filter]
  refine and_congr_right fun hx ↦ ?_
  have hslen : x.length = n := (mem_lowerWeightStrings_iff.mp hx).1.1
  have hx_ne : x ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hneck_mem : neck x ∈ lowerWeightNecklaces k n w :=
    mem_lowerWeightNecklaces_iff.mpr ⟨neck_mem_lowerWeightStrings hx, isNecklace_neck hx_ne⟩
  constructor
  · intro hlt
    rcases List.mem_iff_getElem.mp hneck_mem with ⟨j, hj, hLj⟩
    by_contra hge
    have hij : i₂ ≤ j := by
      by_contra hji; exact not_le_of_gt (hi₂_min j (by omega)) (hLj ▸ not_lt.mp hge)
    have hδ2_le : delta2 k n w s ≤ neck x := by
      rw [hδ2, ← hLj]
      exact getElem_le_getElem_of_le (pairwise_lt_lowerWeightNecklaces k n w) hij hj
    exact not_lt_of_ge hδ2_le hlt
  · intro hlt; exact lt_of_lt_of_le hlt hβ2_le

/-- Correctness of `boundedRank` for $1 < k$, $1 < n$, $w \le kn$, and
$\mathbf{s} \in \mathbf{S}_k(n, w^\uparrow)$: $1 \le \mathrm{boundedRank}(k, n, w, \mathbf{s})
\le S_k(n, w^\uparrow)$ and the cyclic length-$n$ substring of $\mathcal{G}_k(n, w^\uparrow)$ at
that position equals $\mathbf{s}$. -/
theorem cyclicSubstring_boundedGranddaddy_boundedRank {k n w : ℕ} (hk : 1 < k) (hn : 1 < n)
    (hw : w ≤ k * n) {s : List ℕ} (hs : s ∈ lowerWeightStrings k n w) :
    1 ≤ boundedRank k n w s ∧
      boundedRank k n w s ≤ cardLowerWeightStrings k n w ∧
      cyclicSubstring (boundedGranddaddy k n w) n (boundedRank k n w s) = s := by
  rcases eq_or_lt_of_le hw with rfl | hw_lt
  · rw [boundedRank_of_ge le_rfl, boundedGranddaddy_eq_singleton_of_eq hk.le hn.le,
      cardLowerWeightStrings_def, lowerWeightStrings_eq_singleton_of_eq hk.le n,
      Finset.card_singleton]
    have hs_eq : s = List.replicate n k :=
      Finset.mem_singleton.mp (lowerWeightStrings_eq_singleton_of_eq hk.le n ▸ hs)
    exact ⟨le_rfl, le_rfl, hs_eq ▸ cyclicSubstring_replicate n k 1⟩
  · by_cases hwrap : s ∈ (Finset.range n).image (boundedWraparound k n w)
    · rcases Finset.mem_image.mp hwrap with ⟨j, hj, rfl⟩
      have hj_lt : j < n := Finset.mem_range.mp hj
      have hn_le_S : n ≤ cardLowerWeightStrings k n w := le_cardLowerWeightStrings hk hn hw_lt
      rw [boundedRank_of_wraparound hk hn hw_lt hj_lt]
      refine ⟨by omega, by omega, cyclicSubstring_boundedGranddaddy_wraparound hk hn hw_lt hj_lt⟩
    · rw [boundedRank_of_notMem_wraparound hw_lt hwrap,
        ← countT_delta2_eq_countT_beta2 hk hn hw_lt hs hwrap]
      set U := boundedGranddaddy k n w
      set L := lowerWeightNecklaces k n w
      set S := cardLowerWeightStrings k n w
      have hU_len : U.length = S := length_boundedGranddaddy k hn.le w
      have hn_le_S : n ≤ S := le_cardLowerWeightStrings hk hn hw_lt
      have hslen : s.length = n := (mem_lowerWeightStrings_iff.mp hs).1.1
      by_cases hfirst : s = firstActualNecklace k n w
      · have hs_neck : IsNecklace s := hfirst ▸ firstActualNecklace_isNecklace hk.le hn.le hw_lt.le
        have hp0 : splitP s = [] := (splitP_eq_nil_iff hs_neck.ne_nil).mpr hs_neck
        rcases delta2_spec hk hn hw_lt hs hwrap with ⟨i₂, hi₂, _, hδ2, _, _, _, _, _, hiff⟩
        have hi₂0 : i₂ = 0 := hiff.mp hfirst
        have hi₂_lt : i₂ < L.length := by
          change i₂ < (lowerWeightNecklaces k n w).length; omega
        have hct0 : countT k n w (delta2 k n w s) = 0 := by
          rw [hδ2, getElem_congr_idx L hi₂0 hi₂_lt,
            countT_eq_length_flatten_take k hn.le w (hi₂0 ▸ hi₂_lt)]; simp
        rw [hct0, hp0, List.length_nil]
        refine ⟨by omega, by omega, ?_⟩
        rw [cyclicSubstring_eq_take_rotate (by omega) (by omega),
          show 0 - 0 + 1 - 1 = 0 by rfl, List.rotate_zero]
        rcases firstActualNecklace_isPrefix_boundedGranddaddy hn hk hw_lt with ⟨tail, htail⟩
        rw [← hfirst] at htail
        dsimp only [U]
        rw [← htail, List.take_append_of_le_length hslen.ge, List.take_of_length_le hslen.le]
      · rcases delta1_spec_of_ne_firstActualNecklace hk hn hw_lt hs hwrap hfirst with
          ⟨i₁, hi₁_add2, _, hδ1, hδ2, hδ3, _, _, _⟩
        have hi₁_add2' : i₁ + 2 < L.length := hi₁_add2
        rcases splitP_isSuffix_ap_delta1 hk hn hw_lt hs hwrap with ⟨u, hu⟩
        rcases splitQ_isPrefix_ap_delta2_append_ap_delta3 hk hn hw_lt hs hwrap with ⟨v, hv⟩
        set pref := ((L.take i₁).map ap).flatten
        set suf := ((L.drop (i₁ + 3)).map ap).flatten
        have htake1 : L.take (i₁ + 1) = L.take i₁ ++ [delta1 k n w s] := by
          rw [List.take_add_one, List.getElem?_eq_getElem (by omega), ← hδ1]; rfl
        have htake2 : L.take (i₁ + 2) = L.take (i₁ + 1) ++ [delta2 k n w s] := by
          rw [List.take_add_one, List.getElem?_eq_getElem (by omega), ← hδ2]; rfl
        have htake3 : L.take (i₁ + 3) = L.take (i₁ + 2) ++ [delta3 k n w s] := by
          rw [List.take_add_one, List.getElem?_eq_getElem hi₁_add2', ← hδ3]; rfl
        have hL_split : L = L.take i₁ ++ [delta1 k n w s, delta2 k n w s, delta3 k n w s] ++
            L.drop (i₁ + 3) := by
          conv_lhs => rw [← List.take_append_drop (i₁ + 3) L, htake3, htake2, htake1]
          simp [List.append_assoc]
        have hU_split : U = (pref ++ u) ++ (s ++ (v ++ suf)) := by
          have hU' : U = pref ++ (ap (delta1 k n w s) ++
              (ap (delta2 k n w s) ++ ap (delta3 k n w s))) ++ suf := by
            rw [show U = (L.map ap).flatten from boundedGranddaddy_def k n w]
            conv_lhs => rw [hL_split]
            simp [pref, suf, List.append_assoc]
          calc U = pref ++ (ap (delta1 k n w s) ++
                  (ap (delta2 k n w s) ++ ap (delta3 k n w s))) ++ suf := hU'
            _ = pref ++ ((u ++ splitP s) ++ (splitQ s ++ v)) ++ suf := by
                rw [← hu, ← hv, List.append_assoc]
            _ = (pref ++ u) ++ ((splitP s ++ splitQ s) ++ (v ++ suf)) := by
                simp only [List.append_assoc]
            _ = (pref ++ u) ++ (s ++ (v ++ suf)) := by rw [splitP_append_splitQ s]
        have hct_eq : countT k n w (delta2 k n w s) =
            pref.length + (ap (delta1 k n w s)).length := by
          rw [hδ2, countT_eq_length_flatten_take k hn.le w (by omega), htake1, List.map_append,
            List.flatten_append]; simp [pref]
        have hp_le_ap : (splitP s).length ≤ (ap (delta1 k n w s)).length := by
          have := congrArg List.length hu; rw [List.length_append] at this; omega
        have hu_len : u.length = (ap (delta1 k n w s)).length - (splitP s).length := by
          have := congrArg List.length hu; rw [List.length_append] at this; omega
        set r := countT k n w (delta2 k n w s) - (splitP s).length + 1
        have hr_sub : r - 1 = pref.length + u.length := by
          change countT k n w (delta2 k n w s) - (splitP s).length + 1 - 1 = _
          rw [hct_eq, hu_len]; omega
        have hbound_n : (r - 1) + n ≤ S := by
          have hlen := congrArg List.length hU_split
          rw [hU_len, List.length_append, List.length_append, List.length_append, hslen,
            ← hr_sub] at hlen
          omega
        refine ⟨by omega, by omega, ?_⟩
        apply List.ext_getElem (by rw [length_cyclicSubstring, hslen])
        intro i hi _
        rw [length_cyclicSubstring] at hi
        simp only [cyclicSubstring_def, List.getElem_map, List.getElem_range]
        have hlt_S : r - 1 + i < S := by omega
        rw [hU_len, Nat.mod_eq_of_lt hlt_S, getD_eq_getElem U 0 (by rw [hU_len]; exact hlt_S)]
        have hget := congrArg (fun l : List ℕ ↦ l[r - 1 + i]?) hU_split
        have hb1 : r - 1 + i < ((pref ++ u) ++ (s ++ (v ++ suf))).length := by
          rw [← hU_split, hU_len]; exact hlt_S
        have hpu_len : (pref ++ u).length = r - 1 := by rw [List.length_append, hr_sub]
        rw [List.getElem?_eq_getElem hb1, List.getElem?_eq_getElem (by rw [hU_len]; exact hlt_S),
          Option.some.injEq, List.getElem_append_right (by omega),
          List.getElem_append_left (by rw [hpu_len]; omega)] at hget
        rw [hget]
        exact getElem_congr_idx s (by rw [hpu_len]; omega) (by rw [hpu_len]; omega)

private theorem isUniversalCycle_of_surj {U : List ℕ} {n : ℕ} {S : Finset (List ℕ)}
    (hlen : U.length = S.card)
    (hsurj : ∀ s ∈ S, ∃ r, (1 ≤ r ∧ r ≤ U.length) ∧ cyclicSubstring U n r = s) :
    IsUniversalCycle U n S := by
  refine isUniversalCycle_iff.mpr ⟨hlen, fun s hs ↦ ?_⟩
  set A := Finset.Icc 1 U.length
  set f : ℕ → List ℕ := cyclicSubstring U n
  have hsub : S ⊆ A.image f := fun t ht ↦ by
    rcases hsurj t ht with ⟨r, ⟨hr1, hr2⟩, hft⟩
    exact Finset.mem_image.mpr ⟨r, Finset.mem_Icc.mpr ⟨hr1, hr2⟩, hft⟩
  have hcard_eq : (A.image f).card = A.card := le_antisymm Finset.card_image_le <| by
    have hA : A.card = S.card := by simp [A, hlen]
    exact hA ▸ Finset.card_le_card hsub
  have hinj : (A : Set ℕ).InjOn f := Finset.card_image_iff.mp hcard_eq
  rcases hsurj s hs with ⟨r, hr, hfr⟩
  exact ⟨r, ⟨hr, hfr⟩, fun r' ⟨hr', hfr'⟩ ↦
    hinj (Finset.mem_coe.mpr (Finset.mem_Icc.mpr hr'))
      (Finset.mem_coe.mpr (Finset.mem_Icc.mpr hr)) (hfr'.trans hfr.symm)⟩

private theorem lowerWeightStrings_one_eq {n w : ℕ} (hw : w ≤ n) :
    lowerWeightStrings 1 n w = {List.replicate n 1} := by
  rw [lowerWeightStrings_eq_karyStrings_of_le hw,
    ← lowerWeightStrings_eq_karyStrings_of_le (show 1 * n ≤ n by omega),
    lowerWeightStrings_eq_singleton_of_eq le_rfl n]

private theorem flatten_length_of_len_one (L : List (List ℕ)) (h : ∀ x ∈ L, x.length = 1) :
    L.flatten.length = L.length := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp [h x List.mem_cons_self, ih fun y hy ↦ h y (List.mem_cons_of_mem _ hy), Nat.add_comm]

private theorem getElem_flatten_of_len_one (L : List (List ℕ)) (h : ∀ x ∈ L, x.length = 1)
    (i : ℕ) (hi : i < L.length) :
    [L.flatten[i]'(by rw [flatten_length_of_len_one L h]; exact hi)] = L[i] := by
  induction L generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    rcases List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos (hx ▸ Nat.one_pos)) with
      ⟨b, u, rfl⟩
    have hu : u = [] := List.length_eq_zero_iff.mp (by simpa using hx)
    subst hu
    cases i with
    | zero => simp
    | succ j => simpa using ih (fun y hy ↦ h y (List.mem_cons_of_mem _ hy)) j (by simp at hi; omega)

private theorem map_ap_eq_self_of_len_one (L : List (List ℕ)) (h : ∀ x ∈ L, x.length = 1) :
    L.map ap = L := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    rcases List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos (hx ▸ Nat.one_pos)) with
      ⟨b, u, rfl⟩
    have hu : u = [] := List.length_eq_zero_iff.mp (by simpa using hx)
    subst hu
    simp [ap_singleton, ih fun y hy ↦ h y (List.mem_cons_of_mem _ hy)]

private theorem beta2_one_eq_self_of_mem {k a : ℕ} (ha : [a] ∈ necklaces k 1) :
    beta2 k 1 [a] = [a] := by
  set N := necklaces k 1
  rcases List.mem_iff_getElem.mp ha with ⟨i₀, hi₀, hNi₀⟩
  have hN_pos : 0 < N.length := Nat.zero_lt_of_lt hi₀
  have ha_neck : IsNecklace [a] := (mem_necklaces_iff.mp ha).2
  have hp0 : splitP [a] = [] := (splitP_eq_nil_iff (by simp)).mpr ha_neck
  have hq0 : splitQ [a] = [a] := (splitQ_eq_self_iff (by simp)).mpr ha_neck
  set idx := (i₀ + N.length - 1) % N.length
  have hmod : (idx + 1) % N.length = i₀ := by
    rw [Nat.mod_add_mod, show i₀ + N.length - 1 + 1 = N.length + i₀ by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt hi₀]
  let pPred : ℕ → Bool := fun x ↦
    decide (splitP [a] <:+ N.getD x [] ∧ splitQ [a] <+: N.getD ((x + 1) % N.length) [])
  have hidx_eq : granddaddyTripleIdx k 1 [a] = (List.range N.length).findIdx pPred := by
    rw [granddaddyTripleIdx_def]
  have hex : ∃ x ∈ List.range N.length, pPred x = true := by
    refine ⟨idx, List.mem_range.mpr (Nat.mod_lt _ hN_pos), decide_eq_true ⟨?_, ?_⟩⟩
    · rw [hp0]; exact List.nil_suffix
    · rw [hmod, getD_eq_getElem N [] hi₀, hNi₀, hq0]
  have hfind_lt : (List.range N.length).findIdx pPred < (List.range N.length).length :=
    List.findIdx_lt_length_of_exists hex
  have hfind_spec : pPred ((List.range N.length)[(List.range N.length).findIdx pPred]'hfind_lt) =
      true := List.findIdx_getElem (w := hfind_lt)
  simp only [List.getElem_range, pPred, decide_eq_true_eq] at hfind_spec
  rw [List.length_range] at hfind_lt
  rw [← hidx_eq] at hfind_lt hfind_spec
  set m := (granddaddyTripleIdx k 1 [a] + 1) % N.length
  have hm_lt : m < N.length := Nat.mod_lt _ hN_pos
  have hq_pref := hfind_spec.2
  rw [getD_eq_getElem N [] hm_lt, hq0] at hq_pref
  have hNm_len : N[m].length = 1 :=
    (mem_karyStrings_iff.mp (mem_necklaces_iff.mp (List.getElem_mem hm_lt)).1).1
  have hNm_eq : N[m] = [a] := by
    rcases hq_pref with ⟨t, ht⟩
    have hlen := congrArg List.length ht
    rw [List.length_append, List.length_singleton, hNm_len] at hlen
    have ht0 : t = [] := List.length_eq_zero_iff.mp (by omega)
    subst ht0; simpa using ht.symm
  rw [beta2_def, ite_eq_left_iff.mpr fun nh ↦ absurd hfind_lt nh,
    getD_eq_getElem N [] hm_lt, hNm_eq]

private theorem boundedRank_spec_of_n_eq_one {k w : ℕ} (hk : 1 ≤ k) (hw : w ≤ k * 1) {s : List ℕ}
    (hs : s ∈ lowerWeightStrings k 1 w) :
    1 ≤ boundedRank k 1 w s ∧
      boundedRank k 1 w s ≤ cardLowerWeightStrings k 1 w ∧
      cyclicSubstring (boundedGranddaddy k 1 w) 1 (boundedRank k 1 w s) = s := by
  rw [Nat.mul_one] at hw
  rcases eq_or_lt_of_le hw with hw_eq | hw_lt
  · have hbg1 := boundedGranddaddy_eq_singleton_of_eq hk (le_rfl : 1 ≤ 1)
    have hlws1 := lowerWeightStrings_eq_singleton_of_eq hk 1
    rw [Nat.mul_one] at hbg1 hlws1
    rw [hw_eq] at hs ⊢
    rw [boundedRank_of_ge (by omega : k * 1 ≤ k), hbg1,
      cardLowerWeightStrings_def, hlws1, Finset.card_singleton]
    have hs_eq : s = [k] := by simpa using Finset.mem_singleton.mp (hlws1 ▸ hs)
    rw [hs_eq]
    exact ⟨le_rfl, le_rfl, cyclicSubstring_replicate 1 k 1⟩
  · rcases mem_lowerWeightStrings_iff.mp hs with ⟨⟨hslen, hssym⟩, _⟩
    rcases List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos (by omega : 0 < s.length)) with
      ⟨a, u, rfl⟩
    have hu : u = [] := List.length_eq_zero_iff.mp (by simpa using hslen)
    subst hu
    have ha1 : 1 ≤ a := (hssym a List.mem_cons_self).1
    have hak : a ≤ k := (hssym a List.mem_cons_self).2
    set L := lowerWeightNecklaces k 1 w
    have hL_len_eq : ∀ x ∈ L, x.length = 1 := fun x hx ↦
      (mem_lowerWeightStrings_iff.mp (mem_lowerWeightNecklaces_iff.mp hx).1).1.1
    have hU_eq : boundedGranddaddy k 1 w = L.flatten := by
      rw [boundedGranddaddy_def, map_ap_eq_self_of_len_one L hL_len_eq]
    have hU_len : (boundedGranddaddy k 1 w).length = cardLowerWeightStrings k 1 w :=
      length_boundedGranddaddy k le_rfl w
    have hL_len : L.length = cardLowerWeightStrings k 1 w := by
      rw [← hU_len, hU_eq, flatten_length_of_len_one L hL_len_eq]
    have hneck_a : IsNecklace [a] := isNecklace_iff.mpr ⟨by simp, fun r ↦ by simp⟩
    have hmem_L : [a] ∈ L := mem_lowerWeightNecklaces_iff.mpr ⟨hs, hneck_a⟩
    by_cases hak_eq : a = k
    · rw [hak_eq] at hs hmem_L ⊢
      have h0_eq : boundedWraparound k 1 w 0 = [k] := by
        rw [boundedWraparound_def, Nat.sub_zero, List.take_zero, List.append_nil,
          List.replicate_one]
      have hfind : (List.range 1).find? (fun j ↦ decide ([k] = boundedWraparound k 1 w j)) =
          some 0 := by simp [h0_eq]
      rw [boundedRank_of_find_some (by omega : w < k * 1) hfind]
      have hS_pos : 1 ≤ cardLowerWeightStrings k 1 w := by
        rw [← hL_len]; exact List.length_pos_of_mem hmem_L
      refine ⟨by omega, by omega, ?_⟩
      have hlast_eq : L[L.length - 1]'(by omega) = [k] := by
        rcases List.mem_iff_getElem.mp hmem_L with ⟨j, hj, hLj⟩
        by_contra hne
        have hj_ne : j ≠ L.length - 1 := fun heq ↦ by subst heq; exact hne hLj
        have hj_lt_pred : j < (lowerWeightNecklaces k 1 w).length - 1 := by
          dsimp only [L] at hj hj_ne; omega
        have hlt := pairwise_lt_getElem (pairwise_lt_lowerWeightNecklaces k 1 w) hj_lt_pred
          (by dsimp only [L] at hj; omega)
        have hlast_kary := (mem_lowerWeightStrings_iff.mp
          (mem_lowerWeightNecklaces_iff.mp
            (List.getElem_mem (l := L) (n := L.length - 1) (by omega))).1).1
        rcases List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos
          (by rw [hlast_kary.1]; omega : 0 < (L[L.length - 1]'(by omega)).length)) with
          ⟨b, v, hbv⟩
        have hv : v = [] := List.length_eq_zero_iff.mp (by
          have := hlast_kary.1; rw [hbv] at this; simpa using this)
        subst hv
        have hbk : b ≤ k := (hlast_kary.2 b (by simp [hbv])).2
        rw [hLj, hbv] at hlt
        rcases List.lt_iff_strictPrefix_or_exists.mp hlt with hsp | ⟨idx, hidx, _, hg⟩
        · simp at hsp
        · simp only [List.length_singleton, min_self] at hidx
          have : idx = 0 := by omega
          subst this; simp at hg; omega
      have hcs : cyclicSubstring (boundedGranddaddy k 1 w) 1
          (cardLowerWeightStrings k 1 w - (1 - 0) + 1) =
          [(boundedGranddaddy k 1 w).getD (L.length - 1) 0] := by
        rw [cyclicSubstring_def, List.range_one, List.map_singleton, hU_len, ← hL_len,
          show L.length - (1 - 0) + 1 - 1 = L.length - 1 by omega,
          Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
      rw [hcs, getD_eq_getElem _ 0 (by rw [hU_len, ← hL_len]; omega)]
      have hg := getElem_flatten_of_len_one L hL_len_eq (L.length - 1) (by omega)
      rw [hlast_eq] at hg; simpa [hU_eq] using hg
    · have hne0 : decide ([a] = boundedWraparound k 1 w 0) = false := by
        rw [boundedWraparound_def, Nat.sub_zero, List.take_zero, List.append_nil,
          List.replicate_one, decide_eq_false_iff_not]
        exact fun h ↦ hak_eq (List.cons.inj h).1
      have hfind : (List.range 1).find? (fun j ↦ decide ([a] = boundedWraparound k 1 w j)) =
          none := by simp [hne0]
      have hp0 : splitP [a] = [] := (splitP_eq_nil_iff (by simp)).mpr hneck_a
      rcases List.mem_iff_getElem.mp hmem_L with ⟨i, hi, hLi⟩
      have hct : countT k 1 w [a] = i := by
        rw [← hLi, countT_eq_length_flatten_take k le_rfl w hi,
          map_ap_eq_self_of_len_one (L.take i) fun x hx ↦ hL_len_eq x (List.mem_of_mem_take hx),
          flatten_length_of_len_one (L.take i) fun x hx ↦ hL_len_eq x (List.mem_of_mem_take hx),
          List.length_take_of_le hi.le]
      have ha_N : [a] ∈ necklaces k 1 := mem_necklaces_iff.mpr
        ⟨mem_karyStrings_iff.mpr ⟨hslen, hssym⟩, hneck_a⟩
      rw [boundedRank_of_find_none (by omega : w < k * 1) hfind,
        beta2_one_eq_self_of_mem ha_N, hct, hp0, List.length_nil, Nat.sub_zero]
      refine ⟨by omega, by rw [← hL_len]; omega, ?_⟩
      rw [cyclicSubstring_def, List.range_one, List.map_singleton, hU_len, ← hL_len,
        Nat.add_sub_cancel, Nat.add_zero, Nat.mod_eq_of_lt hi,
        getD_eq_getElem _ 0 (by rw [hU_len, ← hL_len]; exact hi)]
      have hg := getElem_flatten_of_len_one L hL_len_eq i hi
      rw [hLi] at hg; simpa [hU_eq] using hg

/-- Universal specification of `boundedRank` for all $1 \le k$, $1 \le n$, $w \in \mathbb{N}$,
and $\mathbf{s} \in \mathbf{S}_k(n, w^\uparrow)$. -/
theorem boundedRank_spec {k n w : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) {s : List ℕ}
    (hs : s ∈ lowerWeightStrings k n w) :
    1 ≤ boundedRank k n w s ∧
      boundedRank k n w s ≤ cardLowerWeightStrings k n w ∧
      cyclicSubstring (boundedGranddaddy k n w) n (boundedRank k n w s) = s := by
  have hw : w ≤ k * n := by
    by_contra hgt; rw [lowerWeightStrings_eq_empty_of_gt (by omega)] at hs; simp at hs
  by_cases hk1 : k = 1
  · subst hk1; rw [Nat.one_mul] at hw
    have hs_eq : s = List.replicate n 1 :=
      Finset.mem_singleton.mp (lowerWeightStrings_one_eq hw ▸ hs)
    have hcard : cardLowerWeightStrings 1 n w = 1 := by
      rw [cardLowerWeightStrings_def, lowerWeightStrings_one_eq hw, Finset.card_singleton]
    have hbg : boundedGranddaddy 1 n w = [1] := by
      rw [boundedGranddaddy_def, lowerWeightNecklaces_def, lowerWeightStrings_one_eq hw,
        Finset.filter_singleton, ite_eq_left_iff.mpr fun nh ↦ absurd (isNecklace_replicate hn 1) nh,
        Finset.sort_singleton]
      simp [ap_replicate hn 1]
    have hrank : boundedRank 1 n w s = 1 := by
      by_cases hwn : w = n
      · exact boundedRank_of_ge (by omega) s
      · have hw_lt : w < 1 * n := by omega
        have h0 : decide (s = boundedWraparound 1 n w 0) = true := by
          rw [decide_eq_true_eq, boundedWraparound_def, Nat.sub_zero, List.take_zero,
            List.append_nil, hs_eq]
        cases hfind : (List.range n).find? (fun j ↦ decide (s = boundedWraparound 1 n w j)) with
        | none =>
          have := List.find?_eq_none.mp hfind 0 (List.mem_range.mpr hn); simp [h0] at this
        | some j =>
          have hj_lt : j < n := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
          rw [boundedRank_of_find_some hw_lt hfind, hcard]
          omega
    rw [hrank, hcard, hbg, hs_eq]
    exact ⟨le_rfl, le_rfl, cyclicSubstring_replicate n 1 1⟩
  · by_cases hn1 : n = 1
    · subst hn1; exact boundedRank_spec_of_n_eq_one hk hw hs
    · exact cyclicSubstring_boundedGranddaddy_boundedRank (by omega) (by omega) hw hs

/-- For all $1 \le k$, $1 \le n$, and $w \in \mathbb{N}$, $\mathcal{G}_k(n, w^\uparrow)$ is a
universal cycle for $\mathbf{S}_k(n, w^\uparrow)$. -/
theorem isUniversalCycle_boundedGranddaddy {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (w : ℕ) :
    IsUniversalCycle (boundedGranddaddy k n w) n (lowerWeightStrings k n w) := by
  by_cases hw : k * n < w
  · exact isUniversalCycle_boundedGranddaddy_of_gt hw
  · refine isUniversalCycle_of_surj (length_boundedGranddaddy k hn w |>.trans
        (cardLowerWeightStrings_def k n w)) fun s hs ↦ ?_
    rcases boundedRank_spec hk hn hs with ⟨h1, h2, h3⟩
    exact ⟨boundedRank k n w s, ⟨h1, by rw [length_boundedGranddaddy k hn w]; exact h2⟩, h3⟩

/-- Uniqueness of `boundedRank` ($1 \le k$, $1 \le n$,
$\mathbf{s} \in \mathbf{S}_k(n, w^\uparrow)$). -/
theorem boundedRank_unique {k n w : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) {s : List ℕ}
    (hs : s ∈ lowerWeightStrings k n w) {r : ℕ} (hr1 : 1 ≤ r)
    (hr2 : r ≤ cardLowerWeightStrings k n w)
    (hcs : cyclicSubstring (boundedGranddaddy k n w) n r = s) :
    r = boundedRank k n w s := by
  rcases (isUniversalCycle_iff.mp (isUniversalCycle_boundedGranddaddy hk hn w)).2 s hs with
    ⟨_, _, huniq⟩
  have hU_len : (boundedGranddaddy k n w).length = cardLowerWeightStrings k n w :=
    length_boundedGranddaddy k hn w
  rcases boundedRank_spec hk hn hs with ⟨hb1, hb2, hbc⟩
  exact (huniq r ⟨⟨hr1, hU_len ▸ hr2⟩, hcs⟩).trans
    (huniq (boundedRank k n w s) ⟨⟨hb1, hU_len ▸ hb2⟩, hbc⟩).symm

/-- For $1 \le k$ and $1 \le n$, `boundedRank k n 0 s = granddaddyRank k n s`. -/
theorem boundedRank_zero_eq_granddaddyRank {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (s : List ℕ) :
    boundedRank k n 0 s = granddaddyRank k n s := by
  have hkn_pos : 0 < k * n := Nat.mul_pos hk hn
  have hwrap : ∀ j < n, boundedWraparound k n 0 j = granddaddyWraparound k n j := fun j hj ↦ by
    rw [boundedWraparound_def, granddaddyWraparound_def,
      firstActualNecklace_eq_replicate_one hk hn (Nat.zero_le n), List.take_replicate,
      min_eq_left hj.le]
  rw [boundedRank_def, granddaddyRank_def, ite_eq_right_iff.mpr (fun h ↦ by omega),
    cardLowerWeightStrings_of_le (Nat.zero_le n), countTUnbounded_def]
  have hfind : ∀ l : List ℕ, (∀ j ∈ l, j < n) →
      l.find? (fun j ↦ decide (s = boundedWraparound k n 0 j)) =
        l.find? (fun j ↦ decide (s = granddaddyWraparound k n j)) := fun l hl ↦ by
    induction l with
    | nil => rfl
    | cons j jt ih =>
      simp only [List.find?_cons, hwrap j (hl j List.mem_cons_self)]
      cases decide (s = granddaddyWraparound k n j) <;>
        simp [ih fun x hx ↦ hl x (List.mem_cons_of_mem _ hx)]
  rw [hfind (List.range n) fun j hj ↦ List.mem_range.mp hj]
  cases (List.range n).find? (fun j ↦ decide (s = granddaddyWraparound k n j)) <;> rfl

/-- For $1 \le k$ and $1 \le n$, the Granddaddy sequence $\mathcal{G}_k(n)$ is a universal cycle
for $\mathbf{S}_k(n)$. -/
theorem isUniversalCycle_granddaddy {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    IsUniversalCycle (granddaddy k n) n (karyStrings k n) := by
  rw [← boundedGranddaddy_eq_granddaddy_of_le (Nat.zero_le n),
    ← lowerWeightStrings_eq_karyStrings_of_le (Nat.zero_le n)]
  exact isUniversalCycle_boundedGranddaddy hk hn 0

/-- Correctness of `granddaddyRank` for all $1 \le k$, $1 \le n$, and
$\mathbf{s} \in \mathbf{S}_k(n)$. -/
theorem granddaddyRank_spec {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) {s : List ℕ}
    (hs : s ∈ karyStrings k n) :
    1 ≤ granddaddyRank k n s ∧
      granddaddyRank k n s ≤ k ^ n ∧
      cyclicSubstring (granddaddy k n) n (granddaddyRank k n s) = s := by
  rw [← boundedRank_zero_eq_granddaddyRank hk hn s,
    ← boundedGranddaddy_eq_granddaddy_of_le (Nat.zero_le n),
    ← cardLowerWeightStrings_of_le (k := k) (Nat.zero_le n)]
  exact boundedRank_spec hk hn (lowerWeightStrings_eq_karyStrings_of_le (Nat.zero_le n) ▸ hs)

/-- Uniqueness of `granddaddyRank` ($1 \le k$, $1 \le n$, $\mathbf{s} \in \mathbf{S}_k(n)$). -/
theorem granddaddyRank_unique {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) {s : List ℕ}
    (hs : s ∈ karyStrings k n) {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ k ^ n)
    (hcs : cyclicSubstring (granddaddy k n) n r = s) :
    r = granddaddyRank k n s := by
  rw [← boundedRank_zero_eq_granddaddyRank hk hn s]
  exact boundedRank_unique hk hn (lowerWeightStrings_eq_karyStrings_of_le (Nat.zero_le n) ▸ hs)
    hr1 (by rwa [cardLowerWeightStrings_of_le (Nat.zero_le n)])
    (by rwa [boundedGranddaddy_eq_granddaddy_of_le (Nat.zero_le n)])

/-! ### Bridges to `PaperLib.Combinatorics.Words.DeBruijnCycle` -/

/-- For a nonempty word `U`, `cyclicSubstring U n r` coincides with `U.cyclicFactor (r - 1) n`. -/
theorem cyclicSubstring_eq_cyclicFactor {U : List ℕ} (hU : 0 < U.length) (n r : ℕ) :
    cyclicSubstring U n r = U.cyclicFactor (r - 1) n := by
  apply List.ext_getElem
  · rw [length_cyclicSubstring, List.length_cyclicFactor U hU]
  · intro i hi₁ _
    rw [length_cyclicSubstring] at hi₁
    simp only [cyclicSubstring_def, List.getElem_map, List.getElem_range]
    rw [List.getElem_cyclicFactor U hU (r - 1) n i hi₁, getD_eq_getElem U 0 (Nat.mod_lt _ hU)]

/-- Equivalence between `Papers.arxiv_2603_11934.IsUniversalCycle` and the canonical
`PaperLib` predicate `List.IsUniversalCycleFor` when `S` is nonempty of uniform length `n`. -/
theorem isUniversalCycle_iff_list_isUniversalCycleFor {U : List ℕ} {n : ℕ}
    {S : Finset (List ℕ)} (hS_pos : 0 < S.card) (hS_len : ∀ w ∈ S, w.length = n) :
    IsUniversalCycle U n S ↔ U.IsUniversalCycleFor S n := by
  rw [isUniversalCycle_iff, List.isUniversalCycleFor_iff]
  constructor
  · rintro ⟨hU_len, huniq⟩
    have hU_pos : 0 < U.length := hU_len ▸ hS_pos
    let rOf : S → ℕ := fun x ↦ Classical.choose (huniq x.1 x.2)
    have hrOf_spec : ∀ x : S,
        (1 ≤ rOf x ∧ rOf x ≤ U.length) ∧ cyclicSubstring U n (rOf x) = x.1 :=
      fun x ↦ (Classical.choose_spec (huniq x.1 x.2)).1
    let invF : S → Fin U.length := fun x ↦ ⟨rOf x - 1, by have := (hrOf_spec x).1; omega⟩
    have hinvF_inj : Function.Injective invF := by
      intro x y hxy
      have hval : rOf x - 1 = rOf y - 1 := congrArg Fin.val hxy
      have hx1 := (hrOf_spec x).1.1
      have hy1 := (hrOf_spec y).1.1
      have hreq : rOf x = rOf y := by omega
      exact Subtype.ext ((hrOf_spec x).2.symm.trans (hreq ▸ (hrOf_spec y).2))
    have hinvF_bij : Function.Bijective invF :=
      (Fintype.bijective_iff_injective_and_card invF).mpr ⟨hinvF_inj, by simp [hU_len]⟩
    have hmem : ∀ i : Fin U.length, U.cyclicFactor i.1 n ∈ S := by
      intro i
      rcases hinvF_bij.2 i with ⟨x, hxi⟩
      have hval : rOf x - 1 = i.1 := congrArg Fin.val hxi
      rw [← hval, ← cyclicSubstring_eq_cyclicFactor hU_pos n (rOf x), (hrOf_spec x).2]
      exact x.2
    let fwd : Fin U.length → S := fun i ↦ ⟨U.cyclicFactor i.1 n, hmem i⟩
    have hfwd_inj : Function.Injective fwd := by
      intro i j hij
      have hval : U.cyclicFactor i.1 n = U.cyclicFactor j.1 n := congrArg Subtype.val hij
      have hi_eq := cyclicSubstring_eq_cyclicFactor hU_pos n (i.1 + 1)
      have hj_eq := cyclicSubstring_eq_cyclicFactor hU_pos n (j.1 + 1)
      rw [Nat.add_sub_cancel] at hi_eq hj_eq
      have hi1 : (1 ≤ i.1 + 1 ∧ i.1 + 1 ≤ U.length) ∧
          cyclicSubstring U n (i.1 + 1) = U.cyclicFactor i.1 n :=
        ⟨⟨by omega, by omega⟩, hi_eq⟩
      have hj1 : (1 ≤ j.1 + 1 ∧ j.1 + 1 ≤ U.length) ∧
          cyclicSubstring U n (j.1 + 1) = U.cyclicFactor i.1 n :=
        ⟨⟨by omega, by omega⟩, hj_eq.trans hval.symm⟩
      rcases huniq (U.cyclicFactor i.1 n) (hmem i) with ⟨r₀, _, hr₀⟩
      have hsucc : i.1 + 1 = j.1 + 1 := (hr₀ _ hi1).trans (hr₀ _ hj1).symm
      exact Fin.ext (by omega)
    have hfwd_bij : Function.Bijective fwd :=
      (Fintype.bijective_iff_injective_and_card fwd).mpr ⟨hfwd_inj, by simp [hU_len]⟩
    exact ⟨hS_len, hU_len, hS_pos, hmem, hfwd_bij⟩
  · rintro ⟨_, hU_len, _, hmem, hbij⟩
    have hU_pos : 0 < U.length := hU_len ▸ hS_pos
    refine ⟨hU_len, fun s hs ↦ ?_⟩
    rcases hbij.2 ⟨s, hs⟩ with ⟨i, hi⟩
    have hcs_i : cyclicSubstring U n (i.1 + 1) = s := by
      rw [cyclicSubstring_eq_cyclicFactor hU_pos n (i.1 + 1), Nat.add_sub_cancel]
      exact congrArg Subtype.val hi
    refine ⟨i.1 + 1, ⟨⟨by omega, by omega⟩, hcs_i⟩, fun r ⟨⟨hr1, hr2⟩, hrcs⟩ ↦ ?_⟩
    have hcf_r : U.cyclicFactor (r - 1) n = s := by
      rw [← cyclicSubstring_eq_cyclicFactor hU_pos n r, hrcs]
    have hr_lt : r - 1 < U.length := by omega
    have hj : (⟨U.cyclicFactor (⟨r - 1, hr_lt⟩ : Fin U.length).1 n,
        hmem ⟨r - 1, hr_lt⟩⟩ : S) = ⟨U.cyclicFactor i.1 n, hmem i⟩ :=
      Subtype.ext (hcf_r.trans (congrArg Subtype.val hi).symm)
    have hfin : r - 1 = i.1 := congrArg Fin.val (hbij.1 hj)
    exact Nat.eq_add_of_sub_eq hr1 hfin

/-- For $1 \le k$, $1 \le n$, and $w \le kn$, $\mathcal{G}_k(n, w^\uparrow)$ satisfies
`List.IsUniversalCycleFor (lowerWeightStrings k n w) n`. -/
theorem list_isUniversalCycleFor_boundedGranddaddy {k n w : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (hw : w ≤ k * n) :
    (boundedGranddaddy k n w).IsUniversalCycleFor (lowerWeightStrings k n w) n := by
  have hrep_mem : List.replicate n k ∈ lowerWeightStrings k n w := by
    rw [mem_lowerWeightStrings_iff]
    refine ⟨⟨List.length_replicate, fun x hx ↦ ?_⟩, ?_⟩
    · rw [List.eq_of_mem_replicate hx]; exact ⟨hk, le_rfl⟩
    · rw [weight_replicate, Nat.mul_comm]; exact hw
  have hS_pos : 0 < (lowerWeightStrings k n w).card := Finset.card_pos.mpr ⟨_, hrep_mem⟩
  have hS_len : ∀ s ∈ lowerWeightStrings k n w, s.length = n := fun _ hs ↦
    (mem_lowerWeightStrings_iff.mp hs).1.1
  exact (isUniversalCycle_iff_list_isUniversalCycleFor hS_pos hS_len).mp
    (isUniversalCycle_boundedGranddaddy hk hn w)

/-- For $1 \le k$ and $1 \le n$, the Granddaddy sequence $\mathcal{G}_k(n)$ satisfies
`List.IsUniversalCycleFor (karyStrings k n) n`. -/
theorem list_isUniversalCycleFor_granddaddy {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    (granddaddy k n).IsUniversalCycleFor (karyStrings k n) n := by
  rw [← boundedGranddaddy_eq_granddaddy_of_le (Nat.zero_le n),
    ← lowerWeightStrings_eq_karyStrings_of_le (Nat.zero_le n)]
  exact list_isUniversalCycleFor_boundedGranddaddy hk hn (Nat.zero_le _)

/-- Shifted down by $1$ onto `Fin k`, the Granddaddy sequence $\mathcal{G}_k(n)$ is a de Bruijn
sequence of order $n$ over `Fin k` (`List.IsDeBruijnSequence`). -/
theorem isDeBruijnSequence_granddaddy {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    ((granddaddy k n).map (fun x ↦ (⟨(x - 1) % k, Nat.mod_lt _ hk⟩ : Fin k))).IsDeBruijnSequence
      (Fin k) n := by
  rw [List.isDeBruijnSequence_iff_isUniversalCycleFor]
  let shiftDown : ℕ → Fin k := fun x ↦ ⟨(x - 1) % k, Nat.mod_lt _ hk⟩
  let shiftUp : Fin k → ℕ := fun a ↦ a.1 + 1
  let SFin : Finset (List (Fin k)) := Finset.univ.image fun f : Fin n → Fin k ↦ List.ofFn f
  have hdown_up : ∀ a : Fin k, shiftDown (shiftUp a) = a := fun a ↦
    Fin.ext (by simp [shiftDown, shiftUp, Nat.mod_eq_of_lt a.2])
  have hup_down : ∀ x, 1 ≤ x → x ≤ k → shiftUp (shiftDown x) = x := fun x hx1 hxk ↦ by
    have hlt : x - 1 < k := by omega
    simp [shiftDown, shiftUp, Nat.mod_eq_of_lt hlt]; omega
  have hmap_up_down : ∀ w ∈ karyStrings k n, (w.map shiftDown).map shiftUp = w := fun w hw ↦ by
    have hsym := (mem_karyStrings_iff.mp hw).2
    rw [List.map_map]
    conv_rhs => rw [← List.map_id w]
    refine List.map_congr_left fun x hx ↦ ?_
    exact hup_down x (hsym x hx).1 (hsym x hx).2
  have hbij_mem : ∀ w ∈ karyStrings k n, w.map shiftDown ∈ SFin := fun w hw ↦ by
    rcases mem_karyStrings_iff.mp hw with ⟨hlen, _⟩
    refine Finset.mem_image.mpr ⟨fun j : Fin n ↦ shiftDown (w[j.1]'(by omega)),
      Finset.mem_univ _, ?_⟩
    apply List.ext_getElem (by simp [hlen])
    intro i hi _
    simp at hi
    simp [List.getElem_ofFn, List.getElem_map]
  have hinv_mem : ∀ v ∈ SFin, v.map shiftUp ∈ karyStrings k n := fun v hv ↦ by
    rcases Finset.mem_image.mp hv with ⟨f, _, rfl⟩
    rw [mem_karyStrings_iff]
    refine ⟨by simp, fun x hx ↦ ?_⟩
    rcases List.mem_map.mp hx with ⟨a, _, rfl⟩
    simp [shiftUp]
  have hmap_down_up : ∀ v : List (Fin k), (v.map shiftUp).map shiftDown = v := fun v ↦ by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id v]
    exact List.map_congr_left fun a _ ↦ hdown_up a
  have hS_len : ∀ w ∈ SFin, w.length = n := fun w hw ↦ by
    rcases Finset.mem_image.mp hw with ⟨f, _, rfl⟩
    exact List.length_ofFn
  have hcard_S : SFin.card = (karyStrings k n).card := by
    refine Finset.card_bij (fun v _ ↦ v.map shiftUp) (fun v hv ↦ hinv_mem v hv) ?_ ?_
    · intro v₁ _ v₂ _ heq
      have := congrArg (List.map shiftDown) heq
      simpa only [hmap_down_up] using this
    · intro w hw
      exact ⟨w.map shiftDown, hbij_mem w hw, hmap_up_down w hw⟩
  rcases List.isUniversalCycleFor_iff.mp (list_isUniversalCycleFor_granddaddy hk hn) with
    ⟨_, hU_len, hK_pos, hmem_K, hbij_K⟩
  have hU_pos : 0 < (granddaddy k n).length := hU_len ▸ hK_pos
  have hfactor_map : ∀ i : ℕ,
      ((granddaddy k n).map shiftDown).cyclicFactor i n =
        ((granddaddy k n).cyclicFactor i n).map shiftDown := fun i ↦ by
    rw [List.cyclicFactor_def, List.cyclicFactor_def]
    have hm_ne : ((granddaddy k n).map shiftDown).length ≠ 0 := by
      rw [List.length_map]; exact ne_of_gt hU_pos
    have hu_ne : (granddaddy k n).length ≠ 0 := ne_of_gt hU_pos
    simp only [hm_ne, hu_ne, ↓reduceDIte, List.map_map]
    refine List.map_congr_left fun j _ ↦ ?_
    simp [List.getElem_map, List.length_map]
  rw [List.isUniversalCycleFor_iff]
  refine ⟨hS_len, by rw [List.length_map, hU_len, hcard_S], by rw [hcard_S]; exact hK_pos, ?_, ?_⟩
  · intro i
    have hi' : i.1 < (granddaddy k n).length := by simpa using i.2
    rw [hfactor_map i.1]
    exact hbij_mem _ (hmem_K ⟨i.1, hi'⟩)
  · have hinj : Function.Injective (fun i : Fin ((granddaddy k n).map shiftDown).length ↦
        (⟨((granddaddy k n).map shiftDown).cyclicFactor i.1 n,
          by
            have hi' : i.1 < (granddaddy k n).length := by simpa using i.2
            rw [hfactor_map i.1]; exact hbij_mem _ (hmem_K ⟨i.1, hi'⟩)⟩ : SFin)) := by
      intro i j hij
      have hval : ((granddaddy k n).map shiftDown).cyclicFactor i.1 n =
          ((granddaddy k n).map shiftDown).cyclicFactor j.1 n := congrArg Subtype.val hij
      rw [hfactor_map i.1, hfactor_map j.1] at hval
      have hi' : i.1 < (granddaddy k n).length := by simpa using i.2
      have hj' : j.1 < (granddaddy k n).length := by simpa using j.2
      have hup := congrArg (List.map shiftUp) hval
      rw [hmap_up_down _ (hmem_K ⟨i.1, hi'⟩), hmap_up_down _ (hmem_K ⟨j.1, hj'⟩)] at hup
      have hfin : (⟨i.1, hi'⟩ : Fin (granddaddy k n).length) = ⟨j.1, hj'⟩ :=
        hbij_K.1 (Subtype.ext hup)
      exact Fin.ext (Fin.mk.inj hfin)
    exact (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨hinj, by rw [Fintype.card_fin, Fintype.card_coe, List.length_map, hU_len, hcard_S]⟩

end Papers.arxiv_2603_11934
