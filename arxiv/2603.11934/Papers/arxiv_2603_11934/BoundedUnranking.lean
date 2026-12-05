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

public import Papers.arxiv_2603_11934.BoundedCycle
public import Mathlib.Data.Nat.Log

/-!
# Bounded Unranking and Algorithm 1 for $\mathcal{G}_k(n, w^\uparrow)$

Formalizes Section 4.1 ("Unranking", `subset.tex`, lines 533–609)
of Gabric, Imam, Janik-Jones, and Sawada (`arXiv:2603.11934v1`) under standard Lean axioms:
strict monotonicity of `boundedRank` along $\mathbf{N}_k(n, w^\uparrow)$, `smallestNeck`,
Case 1 / Case 2 unranking, Algorithm 1 (`smallestNeckBin` and `smallestNeckAlgo`) with its
$\mathcal{O}(n \log k)$ rank-query bound (`Nat.clog 2 k`), `boundedUnrank` with mutual-inverse
correctness, the worked example at $k = 4, n = 3, w = 9, r = 3$, and the Algorithm 1 caption
bound witness (`not_algo1_caption_bound`).

## Main declarations

- Strict monotonicity along $\mathbf{N}_k(n, w^\uparrow)$:
  `Papers.arxiv_2603_11934.notMem_boundedWraparound_of_isNecklace_lt_replicate`,
  `Papers.arxiv_2603_11934.boundedRank_getElem_lt_last`,
  `Papers.arxiv_2603_11934.boundedRank_getElem_last`,
  `Papers.arxiv_2603_11934.boundedRank_getElem_succ_sub`,
  `Papers.arxiv_2603_11934.boundedRank_strictMono_lowerWeightNecklaces`.
- `Papers.arxiv_2603_11934.smallestNeck`,
  `Papers.arxiv_2603_11934.smallestNeck_spec`,
  `Papers.arxiv_2603_11934.smallestNeck_prev_spec`.
- Algorithm 1:
  `Papers.arxiv_2603_11934.smallestNeckBin`,
  `Papers.arxiv_2603_11934.smallestNeckLoop`,
  `Papers.arxiv_2603_11934.smallestNeckAlgo`,
  `Papers.arxiv_2603_11934.queriesSmallestNeckAlgo`,
  `Papers.arxiv_2603_11934.smallestNeckAlgo_eq_smallestNeck`,
  `Papers.arxiv_2603_11934.queriesSmallestNeckAlgo_le`.
- Unranking and inverse identities:
  `Papers.arxiv_2603_11934.boundedUnrank`,
  `Papers.arxiv_2603_11934.boundedUnrank_spec`,
  `Papers.arxiv_2603_11934.boundedRank_boundedUnrank`,
  `Papers.arxiv_2603_11934.boundedUnrank_boundedRank`.
- Witness and worked example:
  `Papers.arxiv_2603_11934.not_algo1_caption_bound`,
  `Papers.arxiv_2603_11934.boundedUnrank_example_four_three_nine`.

## Source correspondence

- `subset.tex` (`arXiv:2603.11934v1`), Section 4.1 (lines
  533–609), including Algorithm 1 (`\label{algo:unrank}`, lines 568–598) and the Section 4.1
  example (lines 548–562).

## Formalization Notes

- Algorithm 1 caption (`\label{algo:unrank}`, line 570) writes the upper bound
  $1 \le r \le S_k(n, w^\uparrow) - r + 1$ in place of $1 \le r \le S_k(n, w^\uparrow) - n + 1$;
  `not_algo1_caption_bound` exhibits $k = 4, n = 3, w = 9, r = 12$ where $r = 12 \le 18$ yet
  $\neg (12 \le 9)$. See `Papers/arxiv_2603_11934/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2603_11934

open Finset

/-! ### Private list and necklace helpers -/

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

private theorem lt_of_take_eq_of_getElem_lt {u v : List ℕ} {idx : ℕ} (hu : idx < u.length)
    (hv : idx < v.length) (htake : ∀ j (hj : j < idx), u[j] = v[j]) (hlt : u[idx] < v[idx]) :
    u < v :=
  List.lt_iff_strictPrefix_or_exists.mpr (Or.inr ⟨idx, lt_min hu hv, htake, hlt⟩)

private theorem find?_pairwise_lt_le {α : Type*} [LinearOrder α] {l : List α}
    (hl : l.Pairwise (· < ·)) {p : α → Bool} {b x : α}
    (hfind : l.find? p = some b) (hx : x ∈ l) (hpx : p x = true) : b ≤ x := by
  induction l with
  | nil => simp at hfind
  | cons a t ih =>
    rcases List.pairwise_cons.mp hl with ⟨hat, htp⟩
    simp only [List.find?_cons] at hfind
    cases hpa : p a with
    | true =>
      rw [hpa] at hfind
      obtain rfl := Option.some.inj hfind
      rcases List.mem_cons.mp hx with rfl | hxt
      · exact le_rfl
      · exact (hat x hxt).le
    | false =>
      rw [hpa] at hfind
      rcases List.mem_cons.mp hx with rfl | hxt
      · simp [hpa] at hpx
      · exact ih htp hfind hxt

private theorem isNecklace_increment_to {k n j : ℕ} {pref : List ℕ} :
    ∀ {y v : ℕ}, y ≤ v → v ≤ k →
      pref ++ [y] ++ List.replicate (n - j) k ∈ karyStrings k n →
      IsNecklace (pref ++ [y] ++ List.replicate (n - j) k) →
      1 ≤ j → j ≤ n → pref.length = j - 1 →
      pref ++ [v] ++ List.replicate (n - j) k ∈ karyStrings k n ∧
        IsNecklace (pref ++ [v] ++ List.replicate (n - j) k) := by
  intro y v hyv hvk
  set d := v - y with hd
  clear_value d
  induction d generalizing y with
  | zero =>
    have hy : y = v := by omega
    subst hy
    exact fun hm hn _ _ _ ↦ ⟨hm, hn⟩
  | succ d ih =>
    intro hm hn hj1 hjn hpref
    rcases isNecklace_increment_last_non_k hm hn rfl hj1 hjn hpref (by omega) with ⟨hm', hn'⟩
    exact ih (by omega) (by omega) hm' hn' hj1 hjn hpref

/-! ### Strict monotonicity of `boundedRank` along $\mathbf{N}_k(n, w^\uparrow)$ -/

/-- Every necklace in $\mathbf{N}_k(n, w^\uparrow)$ other than `lastNecklace k n` ($\mathtt{k}^n$)
is a non-wraparound string ($1 < k$, $1 < n$, $w < kn$). -/
theorem notMem_boundedWraparound_of_isNecklace_lt_replicate {k n w : ℕ} (hk : 1 < k) (_hn : 1 < n)
    (hw : w < k * n) {γ : List ℕ} (hγ : γ ∈ lowerWeightNecklaces k n w)
    (hne : γ ≠ lastNecklace k n) :
    γ ∉ (Finset.range n).image (boundedWraparound k n w) := by
  intro hmem
  rcases Finset.mem_image.mp hmem with ⟨j, hj, hbw⟩
  have hj_lt : j < n := Finset.mem_range.mp hj
  rcases mem_lowerWeightNecklaces_iff.mp hγ with ⟨hγ_lws, hγ_neck⟩
  rcases mem_lowerWeightStrings_iff.mp hγ_lws with ⟨⟨hγ_len, hγ_sym⟩, _⟩
  have hnj : 0 < n - j := by omega
  have hrep : List.replicate (n - j) k = k :: List.replicate (n - j - 1) k := by
    conv_lhs => rw [← Nat.sub_add_cancel hnj]
    exact List.replicate_succ
  have hbw' : γ = k :: (List.replicate (n - j - 1) k ++ (firstActualNecklace k n w).take j) := by
    rw [← hbw, boundedWraparound_def, hrep, List.cons_append]
  have hneck' : IsNecklace
      (k :: (List.replicate (n - j - 1) k ++ (firstActualNecklace k n w).take j)) :=
    hbw' ▸ hγ_neck
  have hge_k : ∀ y ∈ γ, k ≤ y := fun y hy ↦ by
    rw [hbw'] at hy
    rcases List.mem_cons.mp hy with rfl | hy_tail
    · exact le_rfl
    · exact hneck'.head_le_of_mem hy_tail
  apply hne
  apply List.ext_getElem (by simp [lastNecklace_def, hγ_len])
  intro i hi _
  simp only [lastNecklace_def, List.getElem_replicate]
  exact le_antisymm (hγ_sym _ (List.getElem_mem hi)).2 (hge_k _ (List.getElem_mem hi))

private theorem length_flatten_take_penultimate {k n w : ℕ} (hk : 1 < k) (hn : 1 < n)
    (hw : w < k * n) :
    (((lowerWeightNecklaces k n w).take ((lowerWeightNecklaces k n w).length - 2)).map
      ap).flatten.length + n + 1 = cardLowerWeightStrings k n w := by
  set L := lowerWeightNecklaces k n w
  rcases last_two_lowerWeightNecklaces hn hk hw with ⟨hm, _, _, ⟨init, hinit⟩, hu_ap, hv_ap⟩
  change init ++ [secondLastNecklace k n, lastNecklace k n] = L at hinit
  have hinit_len : init.length = L.length - 2 := by
    have hlen := congrArg List.length hinit
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen
    omega
  have htake : L.take (L.length - 2) = init := by
    rw [← hinit_len]
    conv_lhs => rw [← hinit]
    exact List.take_left
  have hS := length_boundedGranddaddy k hn.le w
  rw [boundedGranddaddy_def, show lowerWeightNecklaces k n w = L from rfl, ← hinit,
    List.map_append, List.flatten_append, List.length_append] at hS
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.length_append] at hS
  rw [(isAperiodic_iff.mp hu_ap).2, hv_ap, List.length_singleton] at hS
  have hulen : (secondLastNecklace k n).length = n := by
    simp [secondLastNecklace_def]; omega
  rw [htake]
  rw [hulen] at hS
  omega

/-- For $1 < k$, $1 < n$, $w < kn$, and any index $i < |\mathbf{N}_k(n, w^\uparrow)| - 1$,
$\mathrm{boundedRank}$ at $\alpha_i$ equals $T_k(n, w, \alpha_i) + 1$ and is at most
$S_k(n, w^\uparrow) - n$. -/
theorem boundedRank_getElem_lt_last {k n w i : ℕ} (hk : 1 < k) (hn : 1 < n) (hw : w < k * n)
    (hi : i < (lowerWeightNecklaces k n w).length - 1) :
    boundedRank k n w ((lowerWeightNecklaces k n w)[i]'(by omega)) =
        countT k n w ((lowerWeightNecklaces k n w)[i]'(by omega)) + 1 ∧
      boundedRank k n w ((lowerWeightNecklaces k n w)[i]'(by omega)) ≤
        cardLowerWeightStrings k n w - n := by
  set L := lowerWeightNecklaces k n w
  have hi_lt : i < L.length := by omega
  rcases last_two_lowerWeightNecklaces hn hk hw with ⟨hm, _, hlast, _, _, _⟩
  have hne_last : L[i] ≠ lastNecklace k n := by
    rw [← hlast]
    exact (pairwise_lt_getElem (pairwise_lt_lowerWeightNecklaces k n w) hi
      (by omega : L.length - 1 < L.length)).ne
  have hnw := notMem_boundedWraparound_of_isNecklace_lt_replicate hk hn hw
    (List.getElem_mem hi_lt) hne_last
  have hmem := mem_lowerWeightNecklaces_iff.mp (List.getElem_mem hi_lt)
  have hkary := mem_karyStrings_iff.mpr (mem_lowerWeightStrings_iff.mp hmem.1).1
  have hp0 : splitP L[i] = [] := (splitP_eq_nil_iff hmem.2.ne_nil).mpr hmem.2
  have hb2 : beta2 k n L[i] = L[i] := beta2_eq_self_of_isNecklace hk hn hkary hmem.2
  have hrank : boundedRank k n w L[i] = countT k n w L[i] + 1 := by
    rw [boundedRank_of_notMem_wraparound hw hnw, hb2, hp0, List.length_nil, Nat.sub_zero]
  refine ⟨hrank, ?_⟩
  rw [hrank, countT_eq_length_flatten_take k hn.le w hi_lt]
  have hpen := length_flatten_take_penultimate hk hn hw
  have hle_pen : i ≤ L.length - 2 := by omega
  have htake_pref : L.take i <+: L.take (L.length - 2) := by
    conv_lhs => rw [← min_eq_left hle_pen, ← List.take_take]
    exact List.take_prefix _ _
  rcases htake_pref with ⟨rest, hrest⟩
  have hlen_le : ((L.take i).map ap).flatten.length ≤
      ((L.take (L.length - 2)).map ap).flatten.length := by
    rw [← hrest, List.map_append, List.flatten_append, List.length_append]
    exact Nat.le_add_right _ _
  dsimp only [L] at hlen_le
  omega

/-- On `lastNecklace k n` ($\mathtt{k}^n$), `boundedRank` equals $S_k(n, w^\uparrow) - n + 1$
($1 < k$, $1 < n$, $w < kn$). -/
theorem boundedRank_lastNecklace {k n w : ℕ} (hk : 1 < k) (hn : 1 < n) (hw : w < k * n) :
    boundedRank k n w (lastNecklace k n) = cardLowerWeightStrings k n w - n + 1 := by
  have h0 : boundedWraparound k n w 0 = lastNecklace k n := by
    rw [boundedWraparound_def, Nat.sub_zero, List.take_zero, List.append_nil, lastNecklace_def]
  rw [← h0, boundedRank_of_wraparound hk hn hw (Nat.zero_lt_of_lt hn), Nat.sub_zero]

/-- On the last element of $\mathbf{N}_k(n, w^\uparrow)$, `boundedRank` equals
$S_k(n, w^\uparrow) - n + 1$ ($1 < k$, $1 < n$, $w < kn$). -/
theorem boundedRank_getElem_last {k n w : ℕ} (hk : 1 < k) (hn : 1 < n) (hw : w < k * n) :
    boundedRank k n w
        ((lowerWeightNecklaces k n w)[(lowerWeightNecklaces k n w).length - 1]'(by
          have := (last_two_lowerWeightNecklaces hn hk hw).1; omega)) =
      cardLowerWeightStrings k n w - n + 1 := by
  rw [(last_two_lowerWeightNecklaces hn hk hw).2.2.1]
  exact boundedRank_lastNecklace hk hn hw

private theorem boundedRank_getElem_zero {k n w : ℕ} (hk : 1 < k) (hn : 1 < n) (hw : w < k * n) :
    boundedRank k n w
        ((lowerWeightNecklaces k n w)[0]'(by
          have := (last_two_lowerWeightNecklaces hn hk hw).1; omega)) = 1 := by
  have hm := (last_two_lowerWeightNecklaces hn hk hw).1
  rw [(boundedRank_getElem_lt_last hk hn hw (by omega :
      0 < (lowerWeightNecklaces k n w).length - 1)).1,
    countT_eq_length_flatten_take k hn.le w (by omega)]
  simp

private theorem boundedRank_getElem_penultimate {k n w : ℕ} (hk : 1 < k) (hn : 1 < n)
    (hw : w < k * n) :
    boundedRank k n w
        ((lowerWeightNecklaces k n w)[(lowerWeightNecklaces k n w).length - 2]'(by
          have := (last_two_lowerWeightNecklaces hn hk hw).1; omega)) =
      cardLowerWeightStrings k n w - n := by
  have hm := (last_two_lowerWeightNecklaces hn hk hw).1
  have hpen := length_flatten_take_penultimate hk hn hw
  rw [(boundedRank_getElem_lt_last hk hn hw (by omega :
      (lowerWeightNecklaces k n w).length - 2 < (lowerWeightNecklaces k n w).length - 1)).1,
    countT_eq_length_flatten_take k hn.le w (by omega)]
  omega

/-- Consecutive necklaces $\alpha_i, \alpha_{i+1}$ in $\mathbf{N}_k(n, w^\uparrow)$ satisfy
$\mathrm{boundedRank}(\alpha_i) < \mathrm{boundedRank}(\alpha_{i+1})$ and
$\mathrm{boundedRank}(\alpha_{i+1}) - \mathrm{boundedRank}(\alpha_i) \le n$
($1 < k$, $1 < n$, $w < kn$). -/
theorem boundedRank_getElem_succ_sub {k n w i : ℕ} (hk : 1 < k) (hn : 1 < n) (hw : w < k * n)
    (hi : i + 1 < (lowerWeightNecklaces k n w).length) :
    boundedRank k n w ((lowerWeightNecklaces k n w)[i]'(by omega)) <
        boundedRank k n w ((lowerWeightNecklaces k n w)[i + 1]'hi) ∧
      boundedRank k n w ((lowerWeightNecklaces k n w)[i + 1]'hi) -
          boundedRank k n w ((lowerWeightNecklaces k n w)[i]'(by omega)) ≤ n := by
  set L := lowerWeightNecklaces k n w
  by_cases hi1 : i + 1 < L.length - 1
  · have h1 := (boundedRank_getElem_lt_last hk hn hw (by omega : i < L.length - 1)).1
    have h2 := (boundedRank_getElem_lt_last hk hn hw hi1).1
    rw [h1, h2, countT_eq_length_flatten_take k hn.le w (by omega),
      countT_eq_length_flatten_take k hn.le w hi]
    have htake : L.take (i + 1) = L.take i ++ [L[i]'(by omega)] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]; rfl
    rw [htake, List.map_append, List.flatten_append, List.length_append]
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
    have hLi := mem_lowerWeightNecklaces_iff.mp (List.getElem_mem (by omega : i < L.length))
    have hLi_len : L[i].length = n := (mem_lowerWeightStrings_iff.mp hLi.1).1.1
    have hap_pos : 0 < (ap L[i]).length := length_ap_pos hLi.2.ne_nil
    have hap_le : (ap L[i]).length ≤ n := (length_ap_le L[i]).trans_eq hLi_len
    dsimp only [L] at *
    omega
  · have hi_eq : i = L.length - 2 := by omega
    have hi1_eq : i + 1 = L.length - 1 := by omega
    have hpen := length_flatten_take_penultimate hk hn hw
    rw [getElem_congr_idx L hi_eq (by omega), boundedRank_getElem_penultimate hk hn hw,
      getElem_congr_idx L hi1_eq hi, boundedRank_getElem_last hk hn hw]
    omega

/-- `boundedRank k n w` is strictly increasing along `lowerWeightNecklaces k n w`
($1 < k$, $1 < n$, $w < kn$). -/
theorem boundedRank_strictMono_lowerWeightNecklaces {k n w i j : ℕ} (hk : 1 < k) (hn : 1 < n)
    (hw : w < k * n) (hij : i < j) (hj : j < (lowerWeightNecklaces k n w).length) :
    boundedRank k n w ((lowerWeightNecklaces k n w)[i]'(by omega)) <
      boundedRank k n w ((lowerWeightNecklaces k n w)[j]'hj) := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hij) with hlt | rfl
    · exact (ih hlt (by omega)).trans (boundedRank_getElem_succ_sub hk hn hw hj).1
    · exact (boundedRank_getElem_succ_sub hk hn hw hj).1

private theorem boundedRank_le_of_le_mem {k n w : ℕ} (hk : 1 < k) (hn : 1 < n) (hw : w < k * n)
    {α β : List ℕ} (hα : α ∈ lowerWeightNecklaces k n w) (hβ : β ∈ lowerWeightNecklaces k n w)
    (hle : α ≤ β) : boundedRank k n w α ≤ boundedRank k n w β := by
  rcases List.mem_iff_getElem.mp hα with ⟨i, hi, rfl⟩
  rcases List.mem_iff_getElem.mp hβ with ⟨j, hj, rfl⟩
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact (boundedRank_strictMono_lowerWeightNecklaces hk hn hw hij hj).le
  · exact le_rfl
  · exact absurd (pairwise_lt_getElem (pairwise_lt_lowerWeightNecklaces k n w) hji hi)
      (not_lt_of_ge hle)

/-! ### `smallestNeck` and Case 2 unranking specification -/

/-- The lexicographically smallest necklace in $\mathbf{N}_k(n, w^\uparrow)$ with
`boundedRank k n w γ ≥ r` (defaulting to `lastNecklace k n`). -/
def smallestNeck (k n w r : ℕ) : List ℕ :=
  ((lowerWeightNecklaces k n w).find? (fun γ ↦ decide (r ≤ boundedRank k n w γ))).getD
    (lastNecklace k n)

theorem smallestNeck_def (k n w r : ℕ) :
    smallestNeck k n w r =
      ((lowerWeightNecklaces k n w).find? (fun γ ↦ decide (r ≤ boundedRank k n w γ))).getD
        (lastNecklace k n) := by rfl

/-- Specification of `smallestNeck k n w r` for $1 < k$, $1 < n$, $w < kn$, and
$1 \le r \le S_k(n, w^\uparrow) - n + 1$. -/
theorem smallestNeck_spec {k n w r : ℕ} (hk : 1 < k) (hn : 1 < n) (hw : w < k * n)
    (_hr1 : 1 ≤ r) (hr2 : r ≤ cardLowerWeightStrings k n w - n + 1) :
    smallestNeck k n w r ∈ lowerWeightNecklaces k n w ∧
      r ≤ boundedRank k n w (smallestNeck k n w r) ∧
      ∀ γ ∈ lowerWeightNecklaces k n w, r ≤ boundedRank k n w γ →
        smallestNeck k n w r ≤ γ := by
  set L := lowerWeightNecklaces k n w
  set p : List ℕ → Bool := fun γ ↦ decide (r ≤ boundedRank k n w γ)
  have hlast_mem : lastNecklace k n ∈ L := by
    have hm := (last_two_lowerWeightNecklaces hn hk hw).1
    dsimp only [L]
    rw [← (last_two_lowerWeightNecklaces hn hk hw).2.2.1]
    exact List.getElem_mem (by omega)
  have hlast_p : p (lastNecklace k n) = true := by
    simp only [p, decide_eq_true_eq, boundedRank_lastNecklace hk hn hw]
    exact hr2
  cases hfind : L.find? p with
  | none =>
    exact absurd (List.find?_eq_none.mp hfind (lastNecklace k n) hlast_mem) (by simp [hlast_p])
  | some δ =>
    dsimp only [L, p] at hfind
    have hsn : smallestNeck k n w r = δ := by rw [smallestNeck_def, hfind]; rfl
    have hδ_rank : r ≤ boundedRank k n w δ := by
      have hpδ := List.find?_some (p := fun γ ↦ decide (r ≤ boundedRank k n w γ)) hfind
      simpa only [decide_eq_true_eq] using hpδ
    rw [hsn]
    refine ⟨List.mem_of_find?_eq_some hfind, hδ_rank, fun γ hγ hrank ↦ ?_⟩
    exact find?_pairwise_lt_le (pairwise_lt_lowerWeightNecklaces k n w) hfind hγ
      (decide_eq_true hrank)

private theorem smallestNeck_eq_getElem_iff {k n w r i : ℕ} (hk : 1 < k) (hn : 1 < n)
    (hw : w < k * n) (hr1 : 1 ≤ r) (hr2 : r ≤ cardLowerWeightStrings k n w - n + 1)
    (hi : i < (lowerWeightNecklaces k n w).length) :
    smallestNeck k n w r = (lowerWeightNecklaces k n w)[i]'hi ↔
      r ≤ boundedRank k n w ((lowerWeightNecklaces k n w)[i]'hi) ∧
        ∀ j (hj : j < i),
          boundedRank k n w ((lowerWeightNecklaces k n w)[j]'(hj.trans hi)) < r := by
  set L := lowerWeightNecklaces k n w
  rcases smallestNeck_spec hk hn hw hr1 hr2 with ⟨hsn_mem, hsn_ge, hsn_min⟩
  have hpw := pairwise_lt_lowerWeightNecklaces k n w
  constructor
  · intro heq
    rw [heq] at hsn_ge hsn_min
    refine ⟨hsn_ge, fun j hj ↦ ?_⟩
    by_contra hge
    push Not at hge
    have hle := hsn_min L[j] (List.getElem_mem (hj.trans hi)) hge
    exact not_lt_of_ge hle (pairwise_lt_getElem hpw hj hi)
  · rintro ⟨hi_ge, hi_min⟩
    rcases List.mem_iff_getElem.mp hsn_mem with ⟨m, hm, hm_eq⟩
    have hm_le : m ≤ i := by
      by_contra hgt
      have hle := hsn_min L[i] (List.getElem_mem hi) hi_ge
      rw [← hm_eq] at hle
      exact not_lt_of_ge hle (pairwise_lt_getElem hpw (by omega) hm)
    have hi_le : i ≤ m := by
      by_contra hgt
      have hlt := hi_min m (by omega)
      rw [hm_eq] at hlt
      exact not_le_of_gt hlt hsn_ge
    have heq_idx : m = i := le_antisymm hm_le hi_le
    rw [← hm_eq, getElem_congr_idx L heq_idx hm]

private theorem two_le_card_pred_succ_ap_of_index {k n w i : ℕ} (_hk : 1 < k) (_hn : 1 < n)
    (_hw : w < k * n) (hi : i + 1 < (lowerWeightNecklaces k n w).length) (hi_pos : 0 < i) :
    n + 1 ≤ (ap ((lowerWeightNecklaces k n w)[i - 1]'(by omega))).length +
      (ap ((lowerWeightNecklaces k n w)[i]'(by omega))).length := by
  set L := lowerWeightNecklaces k n w
  set α := L[i - 1]
  set β := L[i]
  have hα := mem_lowerWeightNecklaces_iff.mp (List.getElem_mem (by omega : i - 1 < L.length))
  have hβ := mem_lowerWeightNecklaces_iff.mp (List.getElem_mem (by omega : i < L.length))
  have hα_len : α.length = n := (mem_lowerWeightStrings_iff.mp hα.1).1.1
  have hβ_len : β.length = n := (mem_lowerWeightStrings_iff.mp hβ.1).1.1
  have hα_ap_pos : 1 ≤ (ap α).length := length_ap_pos hα.2.ne_nil
  have hβ_ap_pos : 1 ≤ (ap β).length := length_ap_pos hβ.2.ne_nil
  by_cases hap : ap α = α
  · rw [hap, hα_len]; omega
  · have hper : IsPeriodic L[i - 1] := isPeriodic_iff.mpr ⟨hα.2.ne_nil, hap⟩
    have hconsec := (periodic_consecutive_prefix_and_aperiodic (by omega : i - 1 + 1 < L.length)
      hper).2
    rw [getElem_congr_idx L (by omega : i - 1 + 1 = i) (by omega)] at hconsec
    have hap_β : (ap β).length = n := by rw [(isAperiodic_iff.mp hconsec).2, hβ_len]
    omega

/-- For $1 < k$, $1 < n$, $w < kn$, and $1 \le r \le S_k(n, w^\uparrow) - n + 1$, whenever
$r < r' = \mathrm{boundedRank}(\gamma_1)$ with $\gamma_1 = \mathrm{smallestNeck}(r)$, the necklace
$\gamma_2 = \mathrm{smallestNeck}(r' - n)$ immediately precedes $\gamma_1$ in
$\mathbf{N}_k(n, w^\uparrow)$, $1 \le r' - r < |\mathrm{ap}(\gamma_2)| \le n$, and the
length-$n$ cyclic substring of $\mathcal{G}_k(n, w^\uparrow)$ at $r$ is
$\gamma_2[n - (r' - r) ..] \cdot \gamma_1[.. n - (r' - r))$. -/
theorem smallestNeck_prev_spec {k n w r : ℕ} (hk : 1 < k) (hn : 1 < n) (hw : w < k * n)
    (hr1 : 1 ≤ r) (hr2 : r ≤ cardLowerWeightStrings k n w - n + 1)
    (hlt : r < boundedRank k n w (smallestNeck k n w r)) :
    let γ₁ := smallestNeck k n w r
    let r' := boundedRank k n w γ₁
    let γ₂ := smallestNeck k n w (r' - n)
    1 ≤ r' - n ∧
      r' - n ≤ cardLowerWeightStrings k n w - n + 1 ∧
      (∃ i₂ : ℕ, ∃ hi₂ : i₂ + 1 < (lowerWeightNecklaces k n w).length,
        (lowerWeightNecklaces k n w)[i₂]'(by omega) = γ₂ ∧
        (lowerWeightNecklaces k n w)[i₂ + 1]'hi₂ = γ₁) ∧
      1 ≤ r' - r ∧
      r' - r < (ap γ₂).length ∧
      (ap γ₂).length ≤ n ∧
      cyclicSubstring (boundedGranddaddy k n w) n r =
        γ₂.drop (n - (r' - r)) ++ γ₁.take (n - (r' - r)) := by
  set L := lowerWeightNecklaces k n w
  set S := cardLowerWeightStrings k n w
  set γ₁ := smallestNeck k n w r
  set r' := boundedRank k n w γ₁
  rcases smallestNeck_spec hk hn hw hr1 hr2 with ⟨hγ₁_mem, _, _⟩
  rcases List.mem_iff_getElem.mp hγ₁_mem with ⟨i₁, hi₁, hLi₁⟩
  have hsn_i₁ := (smallestNeck_eq_getElem_iff hk hn hw hr1 hr2 hi₁).mp hLi₁.symm
  rcases last_two_lowerWeightNecklaces hn hk hw with ⟨hm, _, _, _, _, _⟩
  have hm_L : 2 ≤ L.length := hm
  have hi₁_pos : 0 < i₁ := by
    by_contra hi0
    have hi_zero : i₁ = 0 := by omega
    have hr1' : r' = 1 := by
      dsimp only [r', γ₁]
      rw [← hLi₁, getElem_congr_idx L hi_zero hi₁, boundedRank_getElem_zero hk hn hw]
    omega
  have hi₁_lt_last : i₁ < L.length - 1 := by
    by_contra hge
    have hi₁' : i₁ < L.length := hi₁
    have hi_last : i₁ = L.length - 1 := by omega
    have hpen_lt := hsn_i₁.2 (L.length - 2) (by omega)
    rw [getElem_congr_idx L (by omega : L.length - 2 = L.length - 2) (by omega),
      boundedRank_getElem_penultimate hk hn hw] at hpen_lt
    have hr'_last : r' = S - n + 1 := by
      dsimp only [r', γ₁]
      rw [← hLi₁, getElem_congr_idx L hi_last hi₁, boundedRank_getElem_last hk hn hw]
    dsimp only [L, S, γ₁, r'] at *
    omega
  set i₂ := i₁ - 1
  have hi₂_succ : i₂ + 1 = i₁ := by omega
  have hi₂_add1 : i₂ + 1 < L.length := by omega
  have hi₂_lt_last : i₂ < L.length - 1 := by omega
  set δ₂ := L[i₂]
  have hδ₂_mem := mem_lowerWeightNecklaces_iff.mp (List.getElem_mem (by omega : i₂ < L.length))
  have hδ₂_len : δ₂.length = n := (mem_lowerWeightStrings_iff.mp hδ₂_mem.1).1.1
  have hδ₂_ap_pos : 1 ≤ (ap δ₂).length := length_ap_pos hδ₂_mem.2.ne_nil
  have hδ₂_ap_le : (ap δ₂).length ≤ n := hδ₂_len ▸ length_ap_le δ₂
  have hδ₂_rank_le : boundedRank k n w δ₂ ≤ S - n :=
    (boundedRank_getElem_lt_last hk hn hw hi₂_lt_last).2
  have hr'_eq : r' = boundedRank k n w δ₂ + (ap δ₂).length := by
    have h1 := (boundedRank_getElem_lt_last hk hn hw hi₁_lt_last).1
    have h2 := (boundedRank_getElem_lt_last hk hn hw hi₂_lt_last).1
    have htake : L.take i₁ = L.take i₂ ++ [δ₂] := by
      rw [show i₁ = i₂ + 1 by omega, List.take_add_one, List.getElem?_eq_getElem (by omega)]
      rfl
    dsimp only [r', γ₁]
    rw [← hLi₁, h1, countT_eq_length_flatten_take k hn.le w hi₁, htake, List.map_append,
      List.flatten_append, List.length_append]
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
    rw [← countT_eq_length_flatten_take k hn.le w (by omega : i₂ < L.length)]
    rw [Nat.add_right_comm, ← h2]
  have hr_bounds : boundedRank k n w δ₂ < r ∧ r < r' := ⟨hsn_i₁.2 i₂ (by omega), hlt⟩
  have hsub_le_rank : r' - n ≤ boundedRank k n w δ₂ := by omega
  have hrank_pred_of_pos : 0 < i₂ →
      boundedRank k n w δ₂ =
        boundedRank k n w (L[i₂ - 1]'(by omega)) + (ap (L[i₂ - 1]'(by omega))).length ∧
      n + 1 ≤ (ap (L[i₂ - 1]'(by omega))).length + (ap δ₂).length := by
    intro hi₂_pos
    have hpred := two_le_card_pred_succ_ap_of_index hk hn hw (by omega : i₂ + 1 < L.length)
      hi₂_pos
    have h1 := (boundedRank_getElem_lt_last hk hn hw hi₂_lt_last).1
    have h2 := (boundedRank_getElem_lt_last hk hn hw (by omega : i₂ - 1 < L.length - 1)).1
    have htake : L.take i₂ = L.take (i₂ - 1) ++ [L[i₂ - 1]'(by omega)] := by
      conv_lhs => rw [show i₂ = (i₂ - 1) + 1 by omega, List.take_add_one]
      rw [List.getElem?_eq_getElem (by omega)]; rfl
    have hrank_eq : boundedRank k n w δ₂ =
        boundedRank k n w (L[i₂ - 1]'(by omega)) + (ap (L[i₂ - 1]'(by omega))).length := by
      dsimp only [δ₂]
      rw [h1, countT_eq_length_flatten_take k hn.le w (by omega), htake, List.map_append,
        List.flatten_append, List.length_append]
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
      rw [← countT_eq_length_flatten_take k hn.le w (by omega), Nat.add_right_comm]
      dsimp only [L]
      rw [← h2]
    dsimp only [L, δ₂] at hpred hrank_eq ⊢
    exact ⟨hrank_eq, hpred⟩
  have hr'n_bounds : 1 ≤ r' - n ∧ r' - n ≤ S - n + 1 := by
    refine ⟨?_, by omega⟩
    by_cases hi₂0 : i₂ = 0
    · have hδ₂0 : δ₂ = firstActualNecklace k n w := by
        dsimp only [δ₂]
        rw [getElem_congr_idx L hi₂0 (by omega), firstActualNecklace_def]
        rcases List.exists_cons_of_ne_nil
            (List.ne_nil_of_length_pos (by omega : 0 < (lowerWeightNecklaces k n w).length)) with
          ⟨a, t, hat⟩
        dsimp only [L]
        simp [hat]
      by_cases hwn : w ≤ n
      · have hap1 : (ap δ₂).length = 1 := by
          rw [hδ₂0, firstActualNecklace_eq_replicate_one hk.le hn.le hwn, ap_replicate hn.le 1,
            List.length_singleton]
        have hδ₂_r1 : boundedRank k n w δ₂ = 1 := by
          dsimp only [δ₂]
          rw [getElem_congr_idx L hi₂0 (by omega), boundedRank_getElem_zero hk hn hw]
        omega
      · push Not at hwn
        have hper := (firstNecklace_spec hn hk hwn hw).2.2.2
        rw [← firstActualNecklace_eq_firstNecklace hn hk hwn hw, ← hδ₂0] at hper
        have hap_n : (ap δ₂).length = n := by rw [(isAperiodic_iff.mp hper).2, hδ₂_len]
        have hδ₂_r1 : boundedRank k n w δ₂ = 1 := by
          dsimp only [δ₂]
          rw [getElem_congr_idx L hi₂0 (by omega), boundedRank_getElem_zero hk hn hw]
        omega
    · have hi₂_pos : 0 < i₂ := by omega
      rcases hrank_pred_of_pos hi₂_pos with ⟨hrank_pred, hpred⟩
      have h1_pred : 1 ≤ boundedRank k n w (L[i₂ - 1]'(by omega)) :=
        (boundedRank_spec hk.le hn.le
          (mem_lowerWeightNecklaces_iff.mp (List.getElem_mem (by omega))).1).1
      dsimp only [L, δ₂] at hrank_pred hpred h1_pred
      omega
  have hsn_prev : smallestNeck k n w (r' - n) = δ₂ := by
    dsimp only [δ₂]
    rw [smallestNeck_eq_getElem_iff hk hn hw hr'n_bounds.1 hr'n_bounds.2 (by omega)]
    refine ⟨hsub_le_rank, fun j hj ↦ ?_⟩
    rcases lt_or_eq_of_le (by omega : j ≤ i₂ - 1) with hj_lt | rfl
    · have hi₂_pos : 0 < i₂ := by omega
      rcases hrank_pred_of_pos hi₂_pos with ⟨hrank_pred, hpred⟩
      have hmono := boundedRank_strictMono_lowerWeightNecklaces hk hn hw hj_lt (by omega)
      dsimp only [L, δ₂] at *
      omega
    · have hi₂_pos : 0 < i₂ := by omega
      rcases hrank_pred_of_pos hi₂_pos with ⟨hrank_pred, hpred⟩
      dsimp only [L, δ₂] at *
      omega
  refine ⟨hr'n_bounds.1, hr'n_bounds.2, ⟨i₂, hi₂_add1, ?_, ?_⟩, by omega,
    by rw [hsn_prev]; omega, by rw [hsn_prev]; exact hδ₂_ap_le, ?_⟩
  · exact hsn_prev.symm
  · exact getElem_congr_idx L hi₂_succ hi₂_add1 |>.trans hLi₁
  · rw [hsn_prev]
    set d := r' - r
    set pref := ((L.take i₂).map ap).flatten
    have hL_split : L = L.take i₂ ++ [δ₂, γ₁, L[i₁ + 1]'(by omega)] ++ L.drop (i₁ + 2) := by
      have h1 : L.take (i₁ + 2) = L.take (i₁ + 1) ++ [L[i₁ + 1]'(by omega)] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]; rfl
      have h2 : L.take (i₁ + 1) = L.take i₁ ++ [γ₁] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hi₁, hLi₁]; rfl
      have h3 : L.take i₁ = L.take i₂ ++ [δ₂] := by
        rw [show i₁ = i₂ + 1 by omega, List.take_add_one,
          List.getElem?_eq_getElem (by omega)]; rfl
      conv_lhs => rw [← List.take_append_drop (i₁ + 2) L, h1, h2, h3]
      simp [List.append_assoc]
    set tail := ap γ₁ ++ ap (L[i₁ + 1]'(by omega)) ++ ((L.drop (i₁ + 2)).map ap).flatten
    have hγ₁_mem := mem_lowerWeightNecklaces_iff.mp hγ₁_mem
    have hγ₁_len : γ₁.length = n := (mem_lowerWeightStrings_iff.mp hγ₁_mem.1).1.1
    have hγ₁_pref : γ₁ <+: tail := by
      by_cases hap : ap γ₁ = γ₁
      · rw [← hap]; exact (List.prefix_append _ _).trans (List.prefix_append _ _)
      · have hper : IsPeriodic L[i₁] := by
          rw [hLi₁]; exact isPeriodic_iff.mpr ⟨hγ₁_mem.2.ne_nil, hap⟩
        have hp :=
          (periodic_consecutive_prefix_and_aperiodic (by omega : i₁ + 1 < L.length) hper).1
        rw [hLi₁] at hp
        exact hp.trans (List.prefix_append _ _)
    rcases hγ₁_pref with ⟨rest, hrest⟩
    set U := boundedGranddaddy k n w
    have hU_len : U.length = S := length_boundedGranddaddy k hn.le w
    have hU_eq : U = (pref ++ ap δ₂) ++ (γ₁ ++ rest) := by
      dsimp only [U]
      rw [boundedGranddaddy_def]
      conv_lhs => rw [show lowerWeightNecklaces k n w = L from rfl, hL_split]
      dsimp only [tail] at hrest
      simp only [List.map_append, List.flatten_append, List.map_cons, List.map_nil,
        List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc] at hrest ⊢
      rw [← hrest]
    have hpref_len : pref.length = boundedRank k n w δ₂ - 1 := by
      rw [(boundedRank_getElem_lt_last hk hn hw hi₂_lt_last).1,
        countT_eq_length_flatten_take k hn.le w (by omega)]
      simp [pref, L]
    have hpa_len : (pref ++ ap δ₂).length = r' - 1 := by
      rw [List.length_append, hpref_len, hr'_eq]
      have h1 := (boundedRank_spec hk.le hn.le hδ₂_mem.1).1
      omega
    have hbound_n : r - 1 + n ≤ S := by
      have hlen := congrArg List.length hU_eq
      rw [hU_len, List.length_append, hpa_len, List.length_append, hγ₁_len] at hlen
      omega
    rcases ap_isSuffix δ₂ with ⟨u₂, hu₂⟩
    have hu₂_len : u₂.length = n - (ap δ₂).length := by
      have := congrArg List.length hu₂; rw [List.length_append, hδ₂_len] at this; omega
    apply List.ext_getElem
    · rw [length_cyclicSubstring, List.length_append, List.length_drop, List.length_take,
        hδ₂_len, hγ₁_len]
      omega
    intro m hm₁ _
    rw [length_cyclicSubstring] at hm₁
    simp only [cyclicSubstring_def, List.getElem_map, List.getElem_range]
    have hlt_S : r - 1 + m < S := by omega
    rw [hU_len, Nat.mod_eq_of_lt hlt_S, getD_eq_getElem U 0 (by rw [hU_len]; exact hlt_S)]
    have hget := congrArg (fun l : List ℕ ↦ l[r - 1 + m]?) hU_eq
    have hb1 : r - 1 + m < ((pref ++ ap δ₂) ++ (γ₁ ++ rest)).length := by
      rw [← hU_eq, hU_len]; exact hlt_S
    rw [List.getElem?_eq_getElem hb1, List.getElem?_eq_getElem (by rw [hU_len]; exact hlt_S),
      Option.some.injEq] at hget
    rw [hget]
    by_cases hmd : m < d
    · rw [List.getElem_append_left (by rw [hpa_len]; omega),
        List.getElem_append_right (by rw [hpref_len]; omega),
        List.getElem_append_left (by simp [hδ₂_len]; omega), List.getElem_drop]
      have hget₂ := congrArg (fun l : List ℕ ↦ l[n - d + m]?) hu₂
      have hb2 : n - d + m < (u₂ ++ ap δ₂).length := by rw [hu₂, hδ₂_len]; omega
      rw [List.getElem?_eq_getElem hb2, List.getElem?_eq_getElem (by rw [hδ₂_len]; omega),
        Option.some.injEq, List.getElem_append_right (by omega)] at hget₂
      rw [← hget₂]
      exact getElem_congr_idx (ap δ₂) (by rw [hpref_len, hu₂_len]; omega)
        (by rw [hpref_len]; omega)
    · have hidx_ge : (pref ++ ap δ₂).length ≤ r - 1 + m := by rw [hpa_len]; omega
      have hidx_lt : r - 1 + m - (pref ++ ap δ₂).length < γ₁.length := by
        rw [hpa_len, hγ₁_len]; omega
      have hdrop_le : (δ₂.drop (n - d)).length ≤ m := by
        rw [List.length_drop, hδ₂_len]; omega
      rw [List.getElem_append_right hidx_ge, List.getElem_append_left hidx_lt,
        List.getElem_append_right hdrop_le, List.getElem_take]
      have hidx_eq : r - 1 + m - (pref ++ ap δ₂).length = m - (δ₂.drop (n - d)).length := by
        rw [hpa_len, List.length_drop, hδ₂_len]; omega
      exact getElem_congr_idx γ₁ hidx_eq hidx_lt

/-! ### Algorithm 1: `smallestNeckBin`, `smallestNeckAlgo`, query bound -/

/-- Binary search step on $[lo, hi]$ returning `(val, queries)`, locating the least threshold
in $[lo, hi]$ where `cond` holds when `cond` is monotone. -/
def smallestNeckBin (cond : ℕ → Bool) (lo hi : ℕ) : ℕ × ℕ :=
  if h : lo < hi then
    let v := (lo + hi) / 2
    if cond v then
      let res := smallestNeckBin cond lo v
      (res.1, res.2 + 1)
    else
      let res := smallestNeckBin cond (v + 1) hi
      (res.1, res.2 + 1)
  else (hi, 0)
termination_by hi - lo
decreasing_by
  · omega
  · omega

theorem smallestNeckBin_def (cond : ℕ → Bool) (lo hi : ℕ) :
    smallestNeckBin cond lo hi =
      if lo < hi then
        if cond ((lo + hi) / 2) then
          ((smallestNeckBin cond lo ((lo + hi) / 2)).1,
            (smallestNeckBin cond lo ((lo + hi) / 2)).2 + 1)
        else
          ((smallestNeckBin cond ((lo + hi) / 2 + 1) hi).1,
            (smallestNeckBin cond ((lo + hi) / 2 + 1) hi).2 + 1)
      else (hi, 0) := by
  conv_lhs => rw [smallestNeckBin]
  dsimp only
  rfl

/-- Congruence of `smallestNeckBin` under predicates agreeing on `[lo, hi)`. -/
theorem smallestNeckBin_congr {c₁ c₂ : ℕ → Bool} {lo hi : ℕ}
    (h : ∀ v, lo ≤ v → v < hi → c₁ v = c₂ v) :
    smallestNeckBin c₁ lo hi = smallestNeckBin c₂ lo hi := by
  fun_induction smallestNeckBin c₁ lo hi with
  | case1 lo hi hlt v hc res ih =>
    have hv_lo : lo ≤ v := by dsimp only [v]; omega
    have hv_hi : v < hi := by dsimp only [v]; omega
    have ih' := ih fun x hx1 hx2 ↦ h x hx1 (lt_of_lt_of_le hx2 hv_hi.le)
    have hcv : c₂ ((lo + hi) / 2) = true := (h v hv_lo hv_hi).symm.trans hc
    dsimp only [v, res] at *
    rw [smallestNeckBin_def c₂ lo hi, ite_eq_left_iff.mpr (fun nh ↦ absurd hlt nh),
      ite_eq_left_iff.mpr (fun nh ↦ absurd hcv nh), ih']
  | case2 lo hi hlt v hc res ih =>
    have hv_lo : lo ≤ v := by dsimp only [v]; omega
    have hv_hi : v < hi := by dsimp only [v]; omega
    have ih' := ih fun x hx1 hx2 ↦ h x (by omega) hx2
    have hcv : ¬ (c₂ ((lo + hi) / 2) = true) := fun htrue ↦ hc ((h v hv_lo hv_hi).trans htrue)
    dsimp only [v, res] at *
    rw [smallestNeckBin_def c₂ lo hi, ite_eq_left_iff.mpr (fun nh ↦ absurd hlt nh),
      ite_eq_right_iff.mpr (fun htrue ↦ absurd htrue hcv), ih']
  | case3 lo hi hge =>
    rw [smallestNeckBin_def c₂ lo hi, ite_eq_right_iff.mpr fun nh ↦ absurd nh hge]

/-- Exact correctness of `smallestNeckBin` for a monotone threshold `a ∈ [lo, hi]`. -/
theorem smallestNeckBin_val_eq {cond : ℕ → Bool} {lo hi a : ℕ} (hlo : lo ≤ a) (ha : a ≤ hi)
    (hcond : ∀ v, lo ≤ v → v < hi → cond v = decide (a ≤ v)) :
    (smallestNeckBin cond lo hi).1 = a := by
  fun_induction smallestNeckBin cond lo hi with
  | case1 lo hi hlt v hc res ih =>
    have hv_lo : lo ≤ v := by dsimp only [v]; omega
    have hv_hi : v < hi := by dsimp only [v]; omega
    have hav : a ≤ v := of_decide_eq_true ((hcond v hv_lo hv_hi).symm.trans hc)
    exact ih hlo hav fun x hx1 hx2 ↦ hcond x hx1 (lt_of_lt_of_le hx2 hv_hi.le)
  | case2 lo hi hlt v hc res ih =>
    have hv_lo : lo ≤ v := by dsimp only [v]; omega
    have hv_hi : v < hi := by dsimp only [v]; omega
    have hva : v + 1 ≤ a := by
      have hne : cond v = false := Bool.eq_false_iff.mpr hc
      have hdec := (hcond v hv_lo hv_hi).symm.trans hne
      simp only [decide_eq_false_iff_not, not_le] at hdec
      exact hdec
    exact ih hva ha fun x hx1 hx2 ↦ hcond x (by omega) hx2
  | case3 lo hi hge => omega

/-- Exact worst-case query bound for `smallestNeckBin`: at most `Nat.clog 2 (hi - lo + 1)`. -/
theorem smallestNeckBin_queries_le (cond : ℕ → Bool) (lo hi : ℕ) :
    (smallestNeckBin cond lo hi).2 ≤ Nat.clog 2 (hi - lo + 1) := by
  fun_induction smallestNeckBin cond lo hi with
  | case1 lo hi hlt v hc res ih =>
    dsimp only [v, res] at *
    have hclog : Nat.clog 2 (hi - lo + 1) = Nat.clog 2 ((lo + hi) / 2 - lo + 1) + 1 := by
      rw [Nat.clog_of_two_le (by omega) (by omega)]
      congr 1; congr 1; omega
    omega
  | case2 lo hi hlt v hc res ih =>
    dsimp only [v, res] at *
    have hmono : Nat.clog 2 (hi - ((lo + hi) / 2 + 1) + 1) ≤ Nat.clog 2 ((hi - lo) / 2 + 1) :=
      Nat.clog_mono_right 2 (by omega)
    have hclog : Nat.clog 2 (hi - lo + 1) = Nat.clog 2 ((hi - lo) / 2 + 1) + 1 := by
      rw [Nat.clog_of_two_le (by omega) (by omega)]
      congr 1; congr 1; omega
    omega
  | case3 lo hi hge => exact Nat.zero_le _

/-- On `[1, k]`, `smallestNeckBin cond 1 k` performs at most `Nat.clog 2 k` queries. -/
theorem smallestNeckBin_one_queries_le (cond : ℕ → Bool) (k : ℕ) :
    (smallestNeckBin cond 1 k).2 ≤ Nat.clog 2 k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [smallestNeckBin_def]; simp
  · simpa only [Nat.sub_add_cancel hk] using smallestNeckBin_queries_le cond 1 k

private theorem smallestNeckBin_true_eq_clog (lo hi : ℕ) (hle : lo ≤ hi) :
    (smallestNeckBin (fun _ ↦ true) lo hi).2 = Nat.clog 2 (hi - lo + 1) := by
  fun_induction smallestNeckBin (fun _ ↦ true) lo hi with
  | case1 lo hi hlt v hc res ih =>
    dsimp only [v, res] at *
    rw [ih (by omega)]
    conv_rhs => rw [Nat.clog_of_two_le (by omega) (by omega)]
    congr 1; congr 1; omega
  | case2 lo hi hlt v hc res ih => simp at hc
  | case3 lo hi hge =>
    have heq : hi = lo := by omega
    subst heq; simp

/-- Threshold predicate tested at prefix `pref`, remaining suffix length `m`, and candidate
symbol `v`: whether `pref ++ [v] ++ k^m` lies in $\mathbf{N}_k(n, w^\uparrow)$ and has
`boundedRank ≥ r`. -/
def smallestNeckCond (k n w r : ℕ) (pref : List ℕ) (m v : ℕ) : Bool :=
  let cand := pref ++ [v] ++ List.replicate m k
  decide (cand ∈ lowerWeightNecklaces k n w ∧ r ≤ boundedRank k n w cand)

theorem smallestNeckCond_def (k n w r : ℕ) (pref : List ℕ) (m v : ℕ) :
    smallestNeckCond k n w r pref m v =
      let cand := pref ++ [v] ++ List.replicate m k
      decide (cand ∈ lowerWeightNecklaces k n w ∧ r ≤ boundedRank k n w cand) := by rfl

/-- Generic `m`-step binary-search symbol-selection loop, returning `(word, queries)`. -/
def smallestNeckLoop (cond : List ℕ → ℕ → ℕ → Bool) (k : ℕ) : ℕ → List ℕ → List ℕ × ℕ
  | 0, pref => (pref, 0)
  | m + 1, pref =>
    let res := smallestNeckBin (cond pref m) 1 k
    let next := smallestNeckLoop cond k m (pref ++ [res.1])
    (next.1, res.2 + next.2)

theorem smallestNeckLoop_zero (cond : List ℕ → ℕ → ℕ → Bool) (k : ℕ) (pref : List ℕ) :
    smallestNeckLoop cond k 0 pref = (pref, 0) := by rfl

theorem smallestNeckLoop_succ (cond : List ℕ → ℕ → ℕ → Bool) (k m : ℕ) (pref : List ℕ) :
    smallestNeckLoop cond k (m + 1) pref =
      let res := smallestNeckBin (cond pref m) 1 k
      let next := smallestNeckLoop cond k m (pref ++ [res.1])
      (next.1, res.2 + next.2) := by rfl

/-- Congruence of `smallestNeckLoop` under agreeing predicates on `1 ≤ v < k`. -/
theorem smallestNeckLoop_congr {c₁ c₂ : List ℕ → ℕ → ℕ → Bool} {k : ℕ} (m : ℕ) (pref : List ℕ)
    (h : ∀ p q v, p.length + q + 1 = pref.length + m → q ≤ m → 1 ≤ v → v < k →
      c₁ p q v = c₂ p q v) :
    smallestNeckLoop c₁ k m pref = smallestNeckLoop c₂ k m pref := by
  induction m generalizing pref with
  | zero => rfl
  | succ m ih =>
    simp only [smallestNeckLoop_succ]
    have hbin : smallestNeckBin (c₁ pref m) 1 k = smallestNeckBin (c₂ pref m) 1 k :=
      smallestNeckBin_congr fun v hv1 hvk ↦ h pref m v (by omega) (Nat.le_succ m) hv1 hvk
    rw [hbin]
    have hnext := ih (pref ++ [(smallestNeckBin (c₂ pref m) 1 k).1]) fun p q v hpq hqm hv1 hvk ↦
      h p q v (by simp only [List.length_append, List.length_singleton] at hpq; omega)
        (Nat.le_succ_of_le hqm) hv1 hvk
    rw [hnext]

/-- Computes `smallestNeck k n w r` by binary search over $1, \dots, k$ at each of the $n$
symbol positions. -/
def smallestNeckAlgo (k n w r : ℕ) : List ℕ :=
  (smallestNeckLoop (smallestNeckCond k n w r) k n []).1

theorem smallestNeckAlgo_def (k n w r : ℕ) :
    smallestNeckAlgo k n w r =
      (smallestNeckLoop (smallestNeckCond k n w r) k n []).1 := by rfl

/-- Actual number of rank queries made by `smallestNeckAlgo k n w r`. -/
def smallestNeckAlgoQueries (k n w r : ℕ) : ℕ :=
  (smallestNeckLoop (smallestNeckCond k n w r) k n []).2

theorem smallestNeckAlgoQueries_def (k n w r : ℕ) :
    smallestNeckAlgoQueries k n w r =
      (smallestNeckLoop (smallestNeckCond k n w r) k n []).2 := by rfl

/-- Worst-case binary-search rank-query count for alphabet size $k$ and length $n$. -/
def queriesSmallestNeckAlgo (k n : ℕ) : ℕ :=
  n * (smallestNeckBin (fun _ ↦ true) 1 k).2

theorem queriesSmallestNeckAlgo_def (k n : ℕ) :
    queriesSmallestNeckAlgo k n = n * (smallestNeckBin (fun _ ↦ true) 1 k).2 := by rfl

/-- Worst-case binary-search rank-query bound: `queriesSmallestNeckAlgo k n ≤ n * Nat.clog 2 k`. -/
theorem queriesSmallestNeckAlgo_le (k n : ℕ) :
    queriesSmallestNeckAlgo k n ≤ n * Nat.clog 2 k := by
  rw [queriesSmallestNeckAlgo_def]
  exact Nat.mul_le_mul_left n (smallestNeckBin_one_queries_le (fun _ ↦ true) k)

private theorem smallestNeckLoop_queries_le (cond : List ℕ → ℕ → ℕ → Bool) (k m : ℕ)
    (pref : List ℕ) :
    (smallestNeckLoop cond k m pref).2 ≤ m * (smallestNeckBin (fun _ ↦ true) 1 k).2 := by
  induction m generalizing pref with
  | zero => simp [smallestNeckLoop_zero]
  | succ m ih =>
    simp only [smallestNeckLoop_succ]
    have hq1 : (smallestNeckBin (cond pref m) 1 k).2 ≤
        (smallestNeckBin (fun _ ↦ true) 1 k).2 := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp [smallestNeckBin_def]
      · rw [smallestNeckBin_true_eq_clog 1 k hk, Nat.sub_add_cancel hk]
        exact smallestNeckBin_one_queries_le (cond pref m) k
    have hq2 := ih (pref ++ [(smallestNeckBin (cond pref m) 1 k).1])
    rw [Nat.succ_mul]
    omega

/-- The run-specific query count `smallestNeckAlgoQueries k n w r` is bounded by
`queriesSmallestNeckAlgo k n` (and hence by $n \lceil \log_2 k \rceil$). -/
theorem smallestNeckAlgoQueries_le (k n w r : ℕ) :
    smallestNeckAlgoQueries k n w r ≤ queriesSmallestNeckAlgo k n := by
  rw [smallestNeckAlgoQueries_def, queriesSmallestNeckAlgo_def]
  exact smallestNeckLoop_queries_le (smallestNeckCond k n w r) k n []

private theorem smallestNeckCond_iff_le {k n w r i v : ℕ} (hk : 1 < k) (hn : 1 < n)
    (hw : w < k * n) (hr1 : 1 ≤ r) (hr2 : r ≤ cardLowerWeightStrings k n w - n + 1)
    (hi : i < n) (_hv1 : 1 ≤ v) (hvk : v ≤ k) :
    smallestNeckCond k n w r ((smallestNeck k n w r).take i) (n - i - 1) v = true ↔
      (smallestNeck k n w r)[i]'(by
        have := (smallestNeck_spec hk hn hw hr1 hr2).1
        have := (mem_lowerWeightStrings_iff.mp (mem_lowerWeightNecklaces_iff.mp this).1).1.1
        omega) ≤ v := by
  set τ := smallestNeck k n w r
  rcases smallestNeck_spec hk hn hw hr1 hr2 with ⟨hτ_mem, hτ_rank, hτ_min⟩
  change τ ∈ lowerWeightNecklaces k n w at hτ_mem
  change r ≤ boundedRank k n w τ at hτ_rank
  change ∀ γ ∈ lowerWeightNecklaces k n w, r ≤ boundedRank k n w γ → τ ≤ γ at hτ_min
  rcases mem_lowerWeightNecklaces_iff.mp hτ_mem with ⟨hτ_lws, hτ_neck⟩
  rcases mem_lowerWeightStrings_iff.mp hτ_lws with ⟨⟨hτ_len, hτ_sym⟩, hτ_wt⟩
  have hτ_kary : τ ∈ karyStrings k n := mem_karyStrings_iff.mpr ⟨hτ_len, hτ_sym⟩
  set cand := τ.take i ++ [v] ++ List.replicate (n - i - 1) k
  have hcand_len : cand.length = n := by
    simp only [cand, List.length_append, List.length_take, List.length_singleton,
      List.length_replicate, hτ_len]
    omega
  rw [smallestNeckCond_def, decide_eq_true_eq]
  constructor
  · rintro ⟨hcand_mem, hcand_rank⟩
    have hτ_le_cand : τ ≤ cand := hτ_min cand hcand_mem hcand_rank
    by_contra hlt
    push Not at hlt
    have hcand_lt_τ : cand < τ := by
      have hlen_take : (τ.take i).length = i := by
        rw [List.length_take, hτ_len, min_eq_left hi.le]
      refine lt_of_take_eq_of_getElem_lt (idx := i) (by rw [hcand_len]; exact hi)
        (by rw [hτ_len]; exact hi) (fun j hj ↦ ?_) ?_
      · simp only [cand, List.append_assoc]
        rw [List.getElem_append_left (by rw [hlen_take]; exact hj), List.getElem_take]
      · simp only [cand, List.append_assoc]
        rw [List.getElem_append_right (by rw [hlen_take])]
        simpa [hlen_take] using hlt
    exact not_lt_of_ge hτ_le_cand hcand_lt_τ
  · intro hle_v
    change τ[i]'(by omega) ≤ v at hle_v
    have hτi_mem : τ[i]'(by omega) ∈ τ := List.getElem_mem (by omega)
    have hτi_le : τ[i]'(by omega) ≤ k := (hτ_sym _ hτi_mem).2
    have hsplit_take : τ.take (i + 1) = τ.take i ++ [τ[i]'(by omega)] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]; rfl
    have hrep_m : n - (i + 1) = n - i - 1 := by omega
    rcases isNecklace_replace_suffix_replicate (m := n - (i + 1)) hτ_kary hτ_neck
      (by omega) with ⟨hbase_kary, hbase_neck, hτ_le_base⟩
    rw [show n - (n - (i + 1)) = i + 1 by omega,
      hsplit_take] at hbase_kary hbase_neck hτ_le_base
    have hinc := isNecklace_increment_to (j := i + 1) hle_v hvk hbase_kary hbase_neck
      (by omega : 1 ≤ i + 1) (by omega : i + 1 ≤ n)
      (by simp only [List.length_take, hτ_len]; omega)
    rw [hrep_m] at hinc hτ_le_base
    have hcand_wt : w ≤ weight cand := by
      have hwt_base : weight τ ≤
          weight (τ.take i ++ [τ[i]'(by omega)] ++ List.replicate (n - i - 1) k) := by
        have hlen_base :
            (τ.take i ++ [τ[i]'(by omega)] ++ List.replicate (n - i - 1) k).length = n := by
          simp only [List.length_append, List.length_take, List.length_singleton,
            List.length_replicate, hτ_len]
          omega
        have hlen_take : (τ.take i).length = i := by
          rw [List.length_take, hτ_len, min_eq_left hi.le]
        refine weight_le_of_getElem (hτ_len.trans hlen_base.symm) fun idx hidx ↦ ?_
        by_cases hlt_i : idx < i + 1
        · simp only [List.append_assoc]
          rcases lt_or_eq_of_le (Nat.le_of_lt_succ hlt_i) with hj | rfl
          · rw [List.getElem_append_left (by rw [hlen_take]; exact hj), List.getElem_take]
          · rw [List.getElem_append_right (by rw [hlen_take])]
            simp [hlen_take]
        · simp only [List.append_assoc]
          rw [List.getElem_append_right (by rw [hlen_take]; omega),
            List.getElem_append_right (by simp only [List.length_cons, List.length_nil]; omega),
            List.getElem_replicate]
          exact (hτ_sym _ (List.getElem_mem hidx)).2
      have hwt_step :
          weight (τ.take i ++ [τ[i]'(by omega)] ++ List.replicate (n - i - 1) k) ≤
            weight cand := by
        simp only [cand, weight_append, weight_cons, weight_nil, weight_replicate]
        omega
      omega
    have hcand_mem : cand ∈ lowerWeightNecklaces k n w :=
      mem_lowerWeightNecklaces_iff.mpr
        ⟨mem_lowerWeightStrings_iff.mpr ⟨mem_karyStrings_iff.mp hinc.1, hcand_wt⟩, hinc.2⟩
    have hτ_le_cand : τ ≤ cand := by
      refine hτ_le_base.trans ?_
      rcases eq_or_lt_of_le hle_v with heq | hlt_v
      · rw [heq]
      · have hlen_take : (τ.take i).length = i := by
          rw [List.length_take, hτ_len, min_eq_left hi.le]
        refine (lt_of_take_eq_of_getElem_lt (idx := i)
          (by simp only [List.length_append, List.length_take, List.length_singleton,
            List.length_replicate, hτ_len]; omega)
          (by rw [hcand_len]; exact hi) (fun j hj ↦ ?_) ?_).le
        · simp only [cand, List.append_assoc]
          rw [List.getElem_append_left (by rw [hlen_take]; exact hj),
            List.getElem_append_left (by rw [hlen_take]; exact hj)]
        · simp only [cand, List.append_assoc]
          conv_lhs => rw [List.getElem_append_right (by rw [hlen_take])]
          conv_rhs => rw [List.getElem_append_right (by rw [hlen_take])]
          simpa [hlen_take] using hlt_v
    exact ⟨hcand_mem,
      hτ_rank.trans (boundedRank_le_of_le_mem hk hn hw hτ_mem hcand_mem hτ_le_cand)⟩

/-- Correctness of `smallestNeckAlgo`: for $1 < k$, $1 < n$, $w < kn$, and
$1 \le r \le S_k(n, w^\uparrow) - n + 1$, `smallestNeckAlgo k n w r = smallestNeck k n w r`. -/
theorem smallestNeckAlgo_eq_smallestNeck {k n w r : ℕ} (hk : 1 < k) (hn : 1 < n) (hw : w < k * n)
    (hr1 : 1 ≤ r) (hr2 : r ≤ cardLowerWeightStrings k n w - n + 1) :
    smallestNeckAlgo k n w r = smallestNeck k n w r := by
  set τ := smallestNeck k n w r
  have hτ_mem := (smallestNeck_spec hk hn hw hr1 hr2).1
  have hτ_lws := mem_lowerWeightStrings_iff.mp (mem_lowerWeightNecklaces_iff.mp hτ_mem).1
  have hτ_len : τ.length = n := hτ_lws.1.1
  have hτ_sym := hτ_lws.1.2
  suffices hinv : ∀ m i, i + m = n →
      (smallestNeckLoop (smallestNeckCond k n w r) k m (τ.take i)).1 = τ by
    simpa [smallestNeckAlgo_def, τ] using hinv n 0 (Nat.zero_add n)
  intro m
  induction m with
  | zero =>
    intro i hi
    have hin : i = n := by omega
    subst hin
    rw [smallestNeckLoop_zero, ← hτ_len, List.take_length]
  | succ m ih =>
    intro i him
    have hi : i < n := by omega
    have hm_eq : m = n - i - 1 := by omega
    have hτi_bounds := hτ_sym _ (List.getElem_mem (by rw [hτ_len]; exact hi))
    have hval : (smallestNeckBin (smallestNeckCond k n w r (τ.take i) m) 1 k).1 =
        τ[i]'(by rw [hτ_len]; exact hi) := by
      refine smallestNeckBin_val_eq hτi_bounds.1 hτi_bounds.2 fun v hv1 hvk ↦ ?_
      rw [hm_eq]
      have hiff := smallestNeckCond_iff_le hk hn hw hr1 hr2 hi hv1 hvk.le
      change smallestNeckCond k n w r (τ.take i) (n - i - 1) v = true ↔
        τ[i]'(by rw [hτ_len]; exact hi) ≤ v at hiff
      rcases hcb : smallestNeckCond k n w r (τ.take i) (n - i - 1) v with _ | _
      · exact (decide_eq_false fun hle ↦ Bool.false_ne_true (hcb.symm.trans (hiff.mpr hle))).symm
      · exact (decide_eq_true (hiff.mp hcb)).symm
    rw [smallestNeckLoop_succ]
    dsimp only
    have htake : τ.take (i + 1) = τ.take i ++ [τ[i]'(by rw [hτ_len]; exact hi)] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by rw [hτ_len]; exact hi)]; rfl
    rw [hval, ← htake]
    simpa using ih (i + 1) (by omega)

/-! ### `boundedUnrank` and mutual-inverse correctness -/

/-- The unranking function for $\mathcal{G}_k(n, w^\uparrow)$: returns the length-$n$ string at
$1$-based cyclic position $r$ in $\mathcal{G}_k(n, w^\uparrow)$. -/
def boundedUnrank (k n w r : ℕ) : List ℕ :=
  if k * n ≤ w then List.replicate n k
  else if k = 1 then List.replicate n 1
  else if n = 1 then [max 1 w + (r - 1)]
  else
    let S := cardLowerWeightStrings k n w
    if S - n + 1 < r then
      boundedWraparound k n w (r - (S - n + 1))
    else
      let γ₁ := smallestNeckAlgo k n w r
      let r' := boundedRank k n w γ₁
      if r = r' then γ₁
      else
        let γ₂ := smallestNeckAlgo k n w (r' - n)
        γ₂.drop (n - (r' - r)) ++ γ₁.take (n - (r' - r))

theorem boundedUnrank_def (k n w r : ℕ) :
    boundedUnrank k n w r =
      if k * n ≤ w then List.replicate n k
      else if k = 1 then List.replicate n 1
      else if n = 1 then [max 1 w + (r - 1)]
      else
        let S := cardLowerWeightStrings k n w
        if S - n + 1 < r then
          boundedWraparound k n w (r - (S - n + 1))
        else
          let γ₁ := smallestNeckAlgo k n w r
          let r' := boundedRank k n w γ₁
          if r = r' then γ₁
          else
            let γ₂ := smallestNeckAlgo k n w (r' - n)
            γ₂.drop (n - (r' - r)) ++ γ₁.take (n - (r' - r)) := by rfl

private theorem eq_of_pairwise_lt_of_mem_iff {l₁ l₂ : List (List ℕ)}
    (h₁ : l₁.Pairwise (· < ·)) (h₂ : l₂.Pairwise (· < ·))
    (hmem : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b ys => exact absurd ((hmem b).mpr List.mem_cons_self) List.not_mem_nil
  | cons a xs ih =>
    cases l₂ with
    | nil => exact absurd ((hmem a).mp List.mem_cons_self) List.not_mem_nil
    | cons b ys =>
      rcases List.pairwise_cons.mp h₁ with ⟨haxs, hxs_pw⟩
      rcases List.pairwise_cons.mp h₂ with ⟨hbys, hys_pw⟩
      have hab : a = b := by
        rcases List.mem_cons.mp ((hmem a).mp List.mem_cons_self) with rfl | hays
        · rfl
        · rcases List.mem_cons.mp ((hmem b).mpr List.mem_cons_self) with rfl | hbxs
          · rfl
          · exact absurd ((hbys a hays).trans (haxs b hbxs)) (lt_irrefl b)
      refine List.cons_eq_cons.mpr ⟨hab, ih hxs_pw hys_pw fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩⟩
      · rcases List.mem_cons.mp ((hmem x).mp (List.mem_cons_of_mem a hx)) with heq | hxy
        · exact absurd (haxs a (hab ▸ heq ▸ hx)) (lt_irrefl a)
        · exact hxy
      · rcases List.mem_cons.mp ((hmem x).mpr (List.mem_cons_of_mem b hx)) with heq | hxx
        · exact absurd (hbys b (hab.symm ▸ heq ▸ hx)) (lt_irrefl b)
        · exact hxx

private theorem boundedUnrank_spec_of_n_eq_one {k w r : ℕ} (_hk : 1 < k) (hw : w < k * 1)
    (hr1 : 1 ≤ r) (hr2 : r ≤ cardLowerWeightStrings k 1 w) :
    [max 1 w + (r - 1)] ∈ lowerWeightStrings k 1 w ∧
      cyclicSubstring (boundedGranddaddy k 1 w) 1 r = [max 1 w + (r - 1)] := by
  set lo := max 1 w
  have hlo_le : lo ≤ k := by omega
  have hlws_eq : lowerWeightStrings k 1 w = (Finset.Icc lo k).image (fun a ↦ [a]) := by
    ext s
    rw [mem_lowerWeightStrings_iff, Finset.mem_image]
    constructor
    · rintro ⟨⟨hlen, hsym⟩, hwt⟩
      rcases List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos (by omega : 0 < s.length)) with
        ⟨a, t, rfl⟩
      have ht : t = [] := List.length_eq_zero_iff.mp (by simpa using hlen)
      subst ht
      have ha := hsym a List.mem_cons_self
      have hwa : w ≤ a := by simpa [weight_def] using hwt
      exact ⟨a, Finset.mem_Icc.mpr ⟨by omega, ha.2⟩, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      rw [Finset.mem_Icc] at ha
      refine ⟨⟨rfl, fun x hx ↦ ?_⟩, ?_⟩
      · rw [List.mem_singleton.mp hx]; omega
      · simp only [weight_cons, weight_nil, Nat.add_zero]; omega
  have hcard : cardLowerWeightStrings k 1 w = k + 1 - lo := by
    rw [cardLowerWeightStrings_def, hlws_eq, Finset.card_image_of_injective _
      (fun a b h ↦ (List.cons.inj h).1), Nat.card_Icc]
  set m := k + 1 - lo
  set L₀ : List (List ℕ) := (List.range m).map (fun j ↦ [lo + j])
  have hL₀_pw : L₀.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab
    simp only [L₀, List.getElem_map, List.getElem_range]
    exact lt_of_take_eq_of_getElem_lt (idx := 0) (by simp) (by simp) (by simp)
      (by simp only [List.getElem_cons_zero]; omega)
  have hL_eq : lowerWeightNecklaces k 1 w = L₀ := by
    refine eq_of_pairwise_lt_of_mem_iff (pairwise_lt_lowerWeightNecklaces k 1 w) hL₀_pw fun x ↦ ?_
    rw [mem_lowerWeightNecklaces_iff, hlws_eq, Finset.mem_image]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, _⟩
      rw [Finset.mem_Icc] at ha
      exact List.mem_map.mpr ⟨a - lo, List.mem_range.mpr (by omega), by simp; omega⟩
    · intro hx
      rcases List.mem_map.mp hx with ⟨j, hj, rfl⟩
      rw [List.mem_range] at hj
      exact ⟨⟨lo + j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩,
        isNecklace_replicate (n := 1) le_rfl (lo + j)⟩
  have hU_eq : boundedGranddaddy k 1 w = (List.range m).map (fun j ↦ lo + j) := by
    rw [boundedGranddaddy_def, hL_eq]
    dsimp only [L₀]
    have hmap : ∀ xs : List ℕ,
        ((xs.map (fun j ↦ [lo + j])).map ap).flatten = xs.map (fun j ↦ lo + j) := by
      intro xs
      induction xs with
      | nil => simp
      | cons a t ih =>
        simp only [List.map_cons, List.flatten_cons, ap_singleton, List.singleton_append, ih]
    exact hmap (List.range m)
  have hm_r : r - 1 < m := by omega
  have hr_mem : [lo + (r - 1)] ∈ lowerWeightStrings k 1 w := by
    rw [hlws_eq, Finset.mem_image]
    exact ⟨lo + (r - 1), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩
  refine ⟨hr_mem, ?_⟩
  have hU_len : (boundedGranddaddy k 1 w).length = m := by simp [hU_eq]
  rw [cyclicSubstring_def, List.range_one, List.map_singleton, Nat.add_zero, hU_len,
    Nat.mod_eq_of_lt hm_r, getD_eq_getElem _ 0 (by rw [hU_len]; exact hm_r)]
  simp [hU_eq]

private theorem lowerWeightStrings_one_eq {n w : ℕ} (hw : w ≤ n) :
    lowerWeightStrings 1 n w = {List.replicate n 1} := by
  rw [lowerWeightStrings_eq_karyStrings_of_le hw,
    ← lowerWeightStrings_eq_karyStrings_of_le (show 1 * n ≤ n by omega),
    lowerWeightStrings_eq_singleton_of_eq le_rfl n]

/-- Correctness of `boundedUnrank` for all $1 \le k$, $1 \le n$, $w \le kn$, and
$1 \le r \le S_k(n, w^\uparrow)$: `boundedUnrank k n w r` belongs to
$\mathbf{S}_k(n, w^\uparrow)$ and equals the length-$n$ cyclic substring of
$\mathcal{G}_k(n, w^\uparrow)$ at $1$-based position $r$. -/
theorem boundedUnrank_spec {k n w r : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (hw : w ≤ k * n)
    (hr1 : 1 ≤ r) (hr2 : r ≤ cardLowerWeightStrings k n w) :
    boundedUnrank k n w r ∈ lowerWeightStrings k n w ∧
      cyclicSubstring (boundedGranddaddy k n w) n r = boundedUnrank k n w r := by
  by_cases hge : k * n ≤ w
  · have hweq : w = k * n := le_antisymm hw hge
    subst hweq
    rw [boundedUnrank_def, ite_eq_left_iff.mpr fun nh ↦ absurd le_rfl nh,
      boundedGranddaddy_eq_singleton_of_eq hk hn]
    refine ⟨?_, cyclicSubstring_replicate n k r⟩
    rw [lowerWeightStrings_eq_singleton_of_eq hk n, Finset.mem_singleton]
  · have hw_lt : w < k * n := lt_of_not_ge hge
    by_cases hk1 : k = 1
    · subst hk1
      rw [Nat.one_mul] at hw_lt
      rw [boundedUnrank_def, ite_eq_right_iff.mpr fun h ↦ absurd h hge,
        ite_eq_left_iff.mpr fun nh ↦ absurd rfl nh]
      have hcard : cardLowerWeightStrings 1 n w = 1 := by
        rw [cardLowerWeightStrings_def, lowerWeightStrings_one_eq hw_lt.le, Finset.card_singleton]
      have hbg : boundedGranddaddy 1 n w = [1] := by
        rw [boundedGranddaddy_def, lowerWeightNecklaces_def, lowerWeightStrings_one_eq hw_lt.le,
          Finset.filter_singleton,
          ite_eq_left_iff.mpr fun nh ↦ absurd (isNecklace_replicate hn 1) nh,
          Finset.sort_singleton]
        simp [ap_replicate hn 1]
      refine ⟨?_, ?_⟩
      · rw [lowerWeightStrings_one_eq hw_lt.le, Finset.mem_singleton]
      · rw [hbg, cyclicSubstring_replicate]
    · have hk_gt : 1 < k := by omega
      by_cases hn1 : n = 1
      · subst hn1
        rw [boundedUnrank_def, ite_eq_right_iff.mpr fun h ↦ absurd h hge,
          ite_eq_right_iff.mpr fun h ↦ absurd h hk1,
          ite_eq_left_iff.mpr fun nh ↦ absurd rfl nh]
        exact boundedUnrank_spec_of_n_eq_one hk_gt hw_lt hr1 hr2
      · have hn_gt : 1 < n := by omega
        rw [boundedUnrank_def, ite_eq_right_iff.mpr fun h ↦ absurd h hge,
          ite_eq_right_iff.mpr fun h ↦ absurd h hk1,
          ite_eq_right_iff.mpr fun h ↦ absurd h hn1]
        dsimp only
        set S := cardLowerWeightStrings k n w
        have hn_le_S : n ≤ S := le_cardLowerWeightStrings hk_gt hn_gt hw_lt
        by_cases hcase1 : S - n + 1 < r
        · rw [ite_eq_left_iff.mpr fun nh ↦ absurd hcase1 nh]
          set j := r - (S - n + 1)
          have hj_lt : j < n := by omega
          have hr_eq : S - (n - j) + 1 = r := by omega
          refine ⟨boundedWraparound_mem_lowerWeightStrings hk hn hw hj_lt.le, ?_⟩
          rw [← hr_eq]
          exact cyclicSubstring_boundedGranddaddy_wraparound hk_gt hn_gt hw_lt hj_lt
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcase1]
          have hr2' : r ≤ S - n + 1 := by omega
          have hsn1 : smallestNeckAlgo k n w r = smallestNeck k n w r :=
            smallestNeckAlgo_eq_smallestNeck hk_gt hn_gt hw_lt hr1 hr2'
          rw [hsn1]
          set γ₁ := smallestNeck k n w r
          set r' := boundedRank k n w γ₁
          rcases smallestNeck_spec hk_gt hn_gt hw_lt hr1 hr2' with ⟨hγ₁_mem, hle_r', _⟩
          have hγ₁_lws := (mem_lowerWeightNecklaces_iff.mp hγ₁_mem).1
          by_cases heq_r : r = r'
          · rw [ite_eq_left_iff.mpr fun nh ↦ absurd heq_r nh]
            refine ⟨hγ₁_lws, ?_⟩
            rw [heq_r]
            exact (boundedRank_spec hk hn hγ₁_lws).2.2
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h heq_r]
            have hlt_r : r < r' := lt_of_le_of_ne hle_r' heq_r
            rcases smallestNeck_prev_spec hk_gt hn_gt hw_lt hr1 hr2' hlt_r with
              ⟨hr'n1, hr'n2, _, _, _, _, hcs⟩
            have hsn2 : smallestNeckAlgo k n w (r' - n) = smallestNeck k n w (r' - n) :=
              smallestNeckAlgo_eq_smallestNeck hk_gt hn_gt hw_lt hr'n1 hr'n2
            rw [hsn2, ← hcs]
            have huc := List.isUniversalCycleFor_iff.mp
              (list_isUniversalCycleFor_boundedGranddaddy hk hn hw)
            have hU_len : (boundedGranddaddy k n w).length = S :=
              length_boundedGranddaddy k hn w
            have hU_pos : 0 < (boundedGranddaddy k n w).length := by omega
            have hr_lt_U : r - 1 < (boundedGranddaddy k n w).length := by omega
            refine ⟨?_, rfl⟩
            rw [cyclicSubstring_eq_cyclicFactor hU_pos n r]
            exact huc.2.2.2.1 ⟨r - 1, hr_lt_U⟩

/-- Left inverse: `boundedRank k n w (boundedUnrank k n w r) = r` for all $1 \le k$, $1 \le n$,
$w \le kn$, and $1 \le r \le S_k(n, w^\uparrow)$. -/
theorem boundedRank_boundedUnrank {k n w r : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (hw : w ≤ k * n)
    (hr1 : 1 ≤ r) (hr2 : r ≤ cardLowerWeightStrings k n w) :
    boundedRank k n w (boundedUnrank k n w r) = r := by
  rcases boundedUnrank_spec hk hn hw hr1 hr2 with ⟨hs, hcs⟩
  exact (boundedRank_unique hk hn hs hr1 hr2 hcs).symm

/-- Right inverse: `boundedUnrank k n w (boundedRank k n w s) = s` for every
$\mathbf{s} \in \mathbf{S}_k(n, w^\uparrow)$ ($1 \le k$, $1 \le n$). -/
theorem boundedUnrank_boundedRank {k n w : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) {s : List ℕ}
    (hs : s ∈ lowerWeightStrings k n w) :
    boundedUnrank k n w (boundedRank k n w s) = s := by
  have hw : w ≤ k * n := by
    by_contra hgt
    rw [lowerWeightStrings_eq_empty_of_gt (by omega)] at hs
    simp at hs
  rcases boundedRank_spec hk hn hs with ⟨hr1, hr2, hcs⟩
  exact (boundedUnrank_spec hk hn hw hr1 hr2).2.symm.trans hcs

/-! ### Algorithm 1 caption bound witness and Section 4.1 worked example -/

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
  rw [ap_eq_take_length_ap s, le_antisymm hle₁ hle₂, htake]

private theorem lowerWeightNecklaces_four_three_nine :
    lowerWeightNecklaces 4 3 9 =
      [[1, 4, 4], [2, 3, 4], [2, 4, 3], [2, 4, 4],
       [3, 3, 3], [3, 3, 4], [3, 4, 4], [4, 4, 4]] := by
  refine eq_of_pairwise_lt_of_mem_iff (pairwise_lt_lowerWeightNecklaces 4 3 9) (by decide)
    fun x ↦ ?_
  rw [mem_lowerWeightNecklaces_iff, mem_lowerWeightStrings_iff, isNecklace_iff_forall_lt]
  constructor
  · rintro ⟨⟨⟨hlen, hsym⟩, hwt⟩, hneck⟩
    rcases x with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨_, _⟩⟩⟩⟩
    · simp at hlen
    · simp at hlen
    · simp at hlen
    · have ha : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by have := hsym a (by simp); omega
      have hb : b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 := by have := hsym b (by simp); omega
      have hc : c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 := by have := hsym c (by simp); omega
      have hwt' : 9 ≤ a + (b + c) := by simpa [weight_def] using hwt
      rcases ha with rfl | rfl | rfl | rfl <;>
        rcases hb with rfl | rfl | rfl | rfl <;>
        rcases hc with rfl | rfl | rfl | rfl <;>
        (try omega) <;> revert hneck <;> decide
    · simp at hlen
  · intro hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine ⟨⟨⟨rfl, by decide⟩, by rw [weight_def]; decide⟩, by decide⟩

private theorem ap_144 : ap [1, 4, 4] = [1, 4, 4] :=
  ap_eq_of_lyndon_wordPow (by decide) (j := 1) le_rfl (wordPow_one _)
private theorem ap_234 : ap [2, 3, 4] = [2, 3, 4] :=
  ap_eq_of_lyndon_wordPow (by decide) (j := 1) le_rfl (wordPow_one _)
private theorem ap_243 : ap [2, 4, 3] = [2, 4, 3] :=
  ap_eq_of_lyndon_wordPow (by decide) (j := 1) le_rfl (wordPow_one _)
private theorem ap_244 : ap [2, 4, 4] = [2, 4, 4] :=
  ap_eq_of_lyndon_wordPow (by decide) (j := 1) le_rfl (wordPow_one _)
private theorem ap_333 : ap [3, 3, 3] = [3] := ap_replicate (n := 3) (by omega) 3
private theorem ap_334 : ap [3, 3, 4] = [3, 3, 4] :=
  ap_eq_of_lyndon_wordPow (by decide) (j := 1) le_rfl (wordPow_one _)
private theorem ap_344 : ap [3, 4, 4] = [3, 4, 4] :=
  ap_eq_of_lyndon_wordPow (by decide) (j := 1) le_rfl (wordPow_one _)
private theorem ap_444 : ap [4, 4, 4] = [4] := ap_replicate (n := 3) (by omega) 4

private theorem boundedGranddaddy_four_three_nine :
    boundedGranddaddy 4 3 9 =
      [1, 4, 4, 2, 3, 4, 2, 4, 3, 2, 4, 4, 3, 3, 3, 4, 3, 4, 4, 4] := by
  rw [boundedGranddaddy_def, lowerWeightNecklaces_four_three_nine]
  simp only [List.map_cons, List.map_nil, ap_144, ap_234, ap_243, ap_244, ap_333, ap_334,
    ap_344, ap_444]
  rfl

private theorem cardLowerWeightStrings_four_three_nine : cardLowerWeightStrings 4 3 9 = 20 := by
  rw [← length_boundedGranddaddy 4 (by omega) 9, boundedGranddaddy_four_three_nine]; rfl

private theorem boundedRank_four_three_nine_144 : boundedRank 4 3 9 [1, 4, 4] = 1 := by
  have hlen : (lowerWeightNecklaces 4 3 9).length = 8 := by
    rw [lowerWeightNecklaces_four_three_nine]; rfl
  have hL0 : (lowerWeightNecklaces 4 3 9)[0]'(by omega) = [1, 4, 4] := by
    rw [← getD_eq_getElem _ [] (by omega), lowerWeightNecklaces_four_three_nine]; rfl
  rw [← hL0, (boundedRank_getElem_lt_last (by omega) (by omega) (by omega : 9 < 4 * 3)
      (by omega : 0 < (lowerWeightNecklaces 4 3 9).length - 1)).1,
    countT_eq_length_flatten_take 4 (by omega) 9 (by omega)]
  simp

private theorem boundedRank_four_three_nine_234 : boundedRank 4 3 9 [2, 3, 4] = 4 := by
  have hlen : (lowerWeightNecklaces 4 3 9).length = 8 := by
    rw [lowerWeightNecklaces_four_three_nine]; rfl
  have hL1 : (lowerWeightNecklaces 4 3 9)[1]'(by omega) = [2, 3, 4] := by
    rw [← getD_eq_getElem _ [] (by omega), lowerWeightNecklaces_four_three_nine]; rfl
  rw [← hL1, (boundedRank_getElem_lt_last (by omega) (by omega) (by omega : 9 < 4 * 3)
      (by omega : 1 < (lowerWeightNecklaces 4 3 9).length - 1)).1,
    countT_eq_length_flatten_take 4 (by omega) 9 (by omega),
    lowerWeightNecklaces_four_three_nine]
  simp [ap_144]

private theorem boundedRank_four_three_nine_244 : boundedRank 4 3 9 [2, 4, 4] = 10 := by
  have hlen : (lowerWeightNecklaces 4 3 9).length = 8 := by
    rw [lowerWeightNecklaces_four_three_nine]; rfl
  have hL3 : (lowerWeightNecklaces 4 3 9)[3]'(by omega) = [2, 4, 4] := by
    rw [← getD_eq_getElem _ [] (by omega), lowerWeightNecklaces_four_three_nine]; rfl
  rw [← hL3, (boundedRank_getElem_lt_last (by omega) (by omega) (by omega : 9 < 4 * 3)
      (by omega : 3 < (lowerWeightNecklaces 4 3 9).length - 1)).1,
    countT_eq_length_flatten_take 4 (by omega) 9 (by omega),
    lowerWeightNecklaces_four_three_nine]
  simp [ap_144, ap_234, ap_243]

private theorem boundedRank_four_three_nine_333 : boundedRank 4 3 9 [3, 3, 3] = 13 := by
  have hlen : (lowerWeightNecklaces 4 3 9).length = 8 := by
    rw [lowerWeightNecklaces_four_three_nine]; rfl
  have hL4 : (lowerWeightNecklaces 4 3 9)[4]'(by omega) = [3, 3, 3] := by
    rw [← getD_eq_getElem _ [] (by omega), lowerWeightNecklaces_four_three_nine]; rfl
  rw [← hL4, (boundedRank_getElem_lt_last (by omega) (by omega) (by omega : 9 < 4 * 3)
      (by omega : 4 < (lowerWeightNecklaces 4 3 9).length - 1)).1,
    countT_eq_length_flatten_take 4 (by omega) 9 (by omega),
    lowerWeightNecklaces_four_three_nine]
  simp [ap_144, ap_234, ap_243, ap_244]

/-- Boundary witness at $k = 4, n = 3, w = 9, r = 12$: $1 \le r \le S_4(3, 9^\uparrow) - 3 + 1$
($12 \le 18$) holds and `smallestNeckAlgo 4 3 9 12` returns $\mathtt{333}$ (rank $13$), whereas
$r \le S_4(3, 9^\uparrow) - r + 1$ ($12 \le 9$) fails. -/
theorem not_algo1_caption_bound :
    1 ≤ 12 ∧
      12 ≤ cardLowerWeightStrings 4 3 9 - 3 + 1 ∧
      ¬ (12 ≤ cardLowerWeightStrings 4 3 9 - 12 + 1) ∧
      smallestNeckAlgo 4 3 9 12 = [3, 3, 3] ∧
      boundedRank 4 3 9 [3, 3, 3] = 13 := by
  have hS := cardLowerWeightStrings_four_three_nine
  have hlen : (lowerWeightNecklaces 4 3 9).length = 8 := by
    rw [lowerWeightNecklaces_four_three_nine]; rfl
  have hL4 : (lowerWeightNecklaces 4 3 9)[4]'(by omega) = [3, 3, 3] := by
    rw [← getD_eq_getElem _ [] (by omega), lowerWeightNecklaces_four_three_nine]; rfl
  have hL3 : (lowerWeightNecklaces 4 3 9)[3]'(by omega) = [2, 4, 4] := by
    rw [← getD_eq_getElem _ [] (by omega), lowerWeightNecklaces_four_three_nine]; rfl
  have hsn : smallestNeck 4 3 9 12 = [3, 3, 3] := by
    rw [← hL4]
    refine (smallestNeck_eq_getElem_iff (by omega) (by omega) (by omega : 9 < 4 * 3)
      (by omega) (by omega) (by omega : 4 < (lowerWeightNecklaces 4 3 9).length)).mpr
      ⟨by rw [hL4, boundedRank_four_three_nine_333]; omega, fun j hj ↦ ?_⟩
    rcases lt_or_eq_of_le (by omega : j ≤ 3) with hj_lt | rfl
    · exact (boundedRank_strictMono_lowerWeightNecklaces (by omega) (by omega)
        (by omega : 9 < 4 * 3) hj_lt (by omega)).trans (by
          rw [getElem_congr_idx _ (by omega : 4 - 1 = 3) (by omega), hL3,
            boundedRank_four_three_nine_244]; omega)
    · rw [getElem_congr_idx _ (by omega : 3 = 3) (by omega), hL3, boundedRank_four_three_nine_244]
      omega
  refine ⟨by omega, by omega, by omega, ?_, boundedRank_four_three_nine_333⟩
  rw [smallestNeckAlgo_eq_smallestNeck (by omega) (by omega) (by omega : 9 < 4 * 3)
    (by omega) (by omega), hsn]

/-- Concrete unranking example at $k = 4, n = 3, w = 9, r = 3$: $\gamma_1 = \mathtt{234}$ has
rank $r' = 4$, $\gamma_2 = \mathtt{144}$, and `boundedUnrank 4 3 9 3 = [4, 2, 3]`. -/
theorem boundedUnrank_example_four_three_nine :
    smallestNeck 4 3 9 3 = [2, 3, 4] ∧
      boundedRank 4 3 9 [2, 3, 4] = 4 ∧
      smallestNeck 4 3 9 (4 - 3) = [1, 4, 4] ∧
      boundedUnrank 4 3 9 3 = [4, 2, 3] ∧
      cyclicSubstring (boundedGranddaddy 4 3 9) 3 3 = [4, 2, 3] := by
  have hS := cardLowerWeightStrings_four_three_nine
  have hlen : (lowerWeightNecklaces 4 3 9).length = 8 := by
    rw [lowerWeightNecklaces_four_three_nine]; rfl
  have hL0 : (lowerWeightNecklaces 4 3 9)[0]'(by omega) = [1, 4, 4] := by
    rw [← getD_eq_getElem _ [] (by omega), lowerWeightNecklaces_four_three_nine]; rfl
  have hL1 : (lowerWeightNecklaces 4 3 9)[1]'(by omega) = [2, 3, 4] := by
    rw [← getD_eq_getElem _ [] (by omega), lowerWeightNecklaces_four_three_nine]; rfl
  have hsn1 : smallestNeck 4 3 9 3 = [2, 3, 4] := by
    rw [← hL1]
    refine (smallestNeck_eq_getElem_iff (by omega) (by omega) (by omega : 9 < 4 * 3)
      (by omega) (by omega) (by omega : 1 < (lowerWeightNecklaces 4 3 9).length)).mpr
      ⟨by rw [hL1, boundedRank_four_three_nine_234]; omega, fun j hj ↦ ?_⟩
    have hj0 : j = 0 := by omega
    rw [getElem_congr_idx _ hj0 (by omega), hL0, boundedRank_four_three_nine_144]; omega
  have hsn2 : smallestNeck 4 3 9 (4 - 3) = [1, 4, 4] := by
    rw [← hL0]
    refine (smallestNeck_eq_getElem_iff (by omega) (by omega) (by omega : 9 < 4 * 3)
      (by omega) (by omega) (by omega : 0 < (lowerWeightNecklaces 4 3 9).length)).mpr
      ⟨by rw [hL0, boundedRank_four_three_nine_144], fun j hj ↦ by omega⟩
  have hcs : cyclicSubstring (boundedGranddaddy 4 3 9) 3 3 = [4, 2, 3] := by
    rw [boundedGranddaddy_four_three_nine, cyclicSubstring_def]; rfl
  have hun : boundedUnrank 4 3 9 3 = [4, 2, 3] := by
    have hsp := (boundedUnrank_spec (k := 4) (n := 3) (w := 9) (r := 3) (by omega) (by omega)
      (by omega) (by omega) (by omega)).2
    exact hsp.symm.trans hcs
  exact ⟨hsn1, boundedRank_four_three_nine_234, hsn2, hun, hcs⟩

end Papers.arxiv_2603_11934
