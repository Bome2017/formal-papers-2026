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

public import Papers.arxiv_2603_11934.Defs

/-!
# Structural Properties of Necklaces and Bounded-Weight Necklace Lists

Formalizes Section 2.2 (Properties 1–5) and boundary counterexamples from Gabric, Imam,
Janik-Jones, and Sawada (`arXiv:2603.11934v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2603_11934.isNecklace_increment_last_non_k` (`prop:lastnon`),
  `Papers.arxiv_2603_11934.isNecklace_replace_suffix_replicate`.
- `Papers.arxiv_2603_11934.firstNecklace`,
  `Papers.arxiv_2603_11934.firstNecklace_spec` (`prop:first`).
- `Papers.arxiv_2603_11934.secondLastNecklace`, `Papers.arxiv_2603_11934.lastNecklace`,
  `Papers.arxiv_2603_11934.last_two_lowerWeightNecklaces` (`prop:last`).
- `Papers.arxiv_2603_11934.periodic_consecutive_prefix_and_aperiodic` (`prop:periodic`).
- `Papers.arxiv_2603_11934.necklace_lt_subword_cons_of_lt`,
  `Papers.arxiv_2603_11934.necklace_lt_subword_append_of_lt` (`prop:suffix`).
- `Papers.arxiv_2603_11934.isPrefix_head_boundedGranddaddy`,
  `Papers.arxiv_2603_11934.isSuffix_replicate_boundedGranddaddy`.
- Boundary counterexamples:
  `Papers.arxiv_2603_11934.not_isNecklace_literal_aj_witness`,
  `Papers.arxiv_2603_11934.not_isAperiodic_first_lowerWeightNecklaces_four`,
  `Papers.arxiv_2603_11934.weight_first_lowerWeightNecklaces_three_ne`,
  `Papers.arxiv_2603_11934.boundedGranddaddy_ne_granddaddy_two_four`.

## Source correspondence

- `subset.tex` (`arXiv:2603.11934v1`), Section 2.2 (lines 256–293)
  and Section 4 (lines 360, 395–398):
  - `\label{prop:lastnon}` (line 260): `isNecklace_increment_last_non_k`.
  - `\label{prop:first}` (line 265): `firstNecklace`, `firstNecklace_spec`.
  - `\label{prop:last}` (line 270): `secondLastNecklace`, `lastNecklace`,
    `last_two_lowerWeightNecklaces`.
  - `\label{prop:periodic}` (line 279): `periodic_consecutive_prefix_and_aperiodic`.
  - `\label{prop:suffix}` (line 289): `necklace_lt_subword_append_of_lt`.

## Formalization Notes

- Property 1 (`\label{prop:lastnon}`, line 261) prints
  $\mathtt{a}_1 \cdots \mathtt{a}_j (\mathtt{x}+1) \mathtt{k}^{n-j}$ (length $n + 1$, refuted on
  $\alpha = \mathtt{1313}$ at $j = 3$ by `not_isNecklace_literal_aj_witness`); the intended
  length-$n$ word is $\mathtt{a}_1 \cdots \mathtt{a}_{j-1} (\mathtt{x}+1) \mathtt{k}^{n-j}$
  (`isNecklace_increment_last_non_k`).
- Property 2 (`\label{prop:first}`, line 266) states $k < w < kn$. When $k < w \le n$, the first
  necklace in $\mathbf{N}_k(n, w^\uparrow)$ is $\mathtt{1}^n$, which is periodic
  (`not_isAperiodic_first_lowerWeightNecklaces_four`) and has weight $n \ne w$ for $w < n$
  (`weight_first_lowerWeightNecklaces_three_ne`). Requiring $n < w < kn$ repairs Property 2
  (`firstNecklace_spec`).
- Section 4 (line 360) states $\mathcal{G}_k(n, w^\uparrow) = \mathcal{G}_k(n)$ for $w = k$,
  which holds when $w \le n$ (`boundedGranddaddy_eq_granddaddy_of_le`) and fails when $n < k$
  (`boundedGranddaddy_ne_granddaddy_two_four`). See `Papers/arxiv_2603_11934/README.md`
  (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2603_11934

open Finset

private theorem lt_of_take_eq_of_getElem_lt {u v : List ℕ} {idx : ℕ} (hu : idx < u.length)
    (hv : idx < v.length) (htake : ∀ j (hj : j < idx), u[j] = v[j]) (hlt : u[idx] < v[idx]) :
    u < v :=
  List.lt_iff_strictPrefix_or_exists.mpr (Or.inr ⟨idx, lt_min hu hv, htake, hlt⟩)

private theorem lt_of_getElem_zero_lt {u v : List ℕ} (hu : 0 < u.length) (hv : 0 < v.length)
    (hlt : u[0] < v[0]) : u < v :=
  lt_of_take_eq_of_getElem_lt hu hv (by simp) hlt

/-- If $\alpha = \mathtt{a}_1 \cdots \mathtt{a}_n$ is a necklace, $1 \le i \le j \le n$, and
$\alpha_{j-1} < x$ ($0$-indexed), then $\alpha$ is strictly smaller than
$\mathtt{a}_i \cdots \mathtt{a}_{j-1} x \mathbf{u}$ for any suffix $\mathbf{u}$. -/
theorem necklace_lt_subword_cons_of_lt {α : List ℕ} {n i j x : ℕ} (hα : IsNecklace α)
    (hlen : α.length = n) (hi : 1 ≤ i) (hij : i ≤ j) (hjn : j ≤ n)
    (hx : α[j - 1]'(by omega) < x) (u : List ℕ) :
    α < (α.drop (i - 1)).take (j - i) ++ x :: u := by
  have hj_drop : α.drop (j - 1) = α[j - 1]'(by omega) :: α.drop j := by
    rw [List.drop_eq_getElem_cons (by omega), show j - 1 + 1 = j by omega]
  have hrot : α.rotate (i - 1) =
      (α.drop (i - 1)).take (j - i) ++
        α[j - 1]'(by omega) :: (α.drop j ++ α.take (i - 1)) := by
    rw [List.rotate_eq_drop_append_take (by omega)]
    conv_lhs => rw [← List.take_append_drop (j - i) (α.drop (i - 1))]
    rw [List.drop_drop, show i - 1 + (j - i) = j - 1 by omega, hj_drop, List.append_assoc,
      List.cons_append]
  refine lt_of_le_of_lt (hα.le_rotate (i - 1)) ?_
  rw [hrot]
  have hsub_len : ((α.drop (i - 1)).take (j - i)).length = j - i := by
    simp [hlen]; omega
  refine lt_of_take_eq_of_getElem_lt (idx := j - i) (by simp [hsub_len])
    (by simp [hsub_len]) (fun idx hidx ↦ ?_) ?_
  · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
  · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
    simpa [hsub_len] using hx

/-- If $\alpha = \mathtt{a}_1 \cdots \mathtt{a}_n$ is a necklace, $1 \le i \le j \le n$, and
$\alpha_{j-1} < x$ ($0$-indexed), then $\alpha$ is strictly lexicographically smaller than
$\mathtt{a}_i \cdots \mathtt{a}_{j-1} x$. -/
theorem necklace_lt_subword_append_of_lt {α : List ℕ} {n i j x : ℕ} (hα : IsNecklace α)
    (hlen : α.length = n) (hi : 1 ≤ i) (hij : i ≤ j) (hjn : j ≤ n)
    (hx : α[j - 1]'(by omega) < x) : α < (α.drop (i - 1)).take (j - i) ++ [x] :=
  necklace_lt_subword_cons_of_lt hα hlen hi hij hjn hx []

private theorem lt_of_take_lt_of_length_eq {u v : List ℕ} {m : ℕ}
    (hlen : (u.take m).length = (v.take m).length) (hlt : u.take m < v.take m) : u < v := by
  rcases List.lt_iff_strictPrefix_or_exists.mp hlt with hsp | ⟨idx, hidx, hpre, hget⟩
  · exact absurd hlen hsp.length_lt.ne
  · have htu : (u.take m).length = min m u.length := List.length_take
    have htv : (v.take m).length = min m v.length := List.length_take
    have hidx_u : idx < u.length := by omega
    have hidx_v : idx < v.length := by omega
    exact lt_of_take_eq_of_getElem_lt hidx_u hidx_v
      (fun i hi ↦ by simpa only [List.getElem_take] using hpre i hi)
      (by simpa only [List.getElem_take] using hget)

/-- Incrementing the last non-$k$ symbol of a necklace
$\alpha = \mathrm{pref} \cdot x \cdot \mathtt{k}^{n-j} \in \mathbf{S}_k(n)$ ($x < k$) yields a
necklace in $\mathbf{S}_k(n)$. -/
theorem isNecklace_increment_last_non_k {k n j x : ℕ} {α pref : List ℕ}
    (hmem : α ∈ karyStrings k n) (hα : IsNecklace α)
    (hdecomp : α = pref ++ [x] ++ List.replicate (n - j) k)
    (hj1 : 1 ≤ j) (hjn : j ≤ n) (hpref : pref.length = j - 1) (hxk : x < k) :
    pref ++ [x + 1] ++ List.replicate (n - j) k ∈ karyStrings k n ∧
      IsNecklace (pref ++ [x + 1] ++ List.replicate (n - j) k) := by
  rcases mem_karyStrings_iff.mp hmem with ⟨_, hsym⟩
  have hx1 : 1 ≤ x := (hsym x (by rw [hdecomp]; simp)).1
  set β := pref ++ [x + 1] ++ List.replicate (n - j) k
  have hβlen : β.length = n := by simp [β, hpref]; omega
  have hβmem : β ∈ karyStrings k n := by
    refine mem_karyStrings_iff.mpr ⟨hβlen, fun y hy ↦ ?_⟩
    simp only [β, List.mem_append, List.mem_singleton, List.mem_replicate] at hy
    rcases hy with (hyp | rfl) | ⟨_, rfl⟩
    · exact hsym y (by rw [hdecomp]; simp [hyp])
    · omega
    · omega
  refine ⟨hβmem, isNecklace_iff_forall_lt.mpr ⟨by simp [β], fun r hr ↦ ?_⟩⟩
  rw [hβlen] at hr
  rcases Nat.eq_zero_or_pos r with rfl | hr0
  · simp
  · by_cases hrj : r ≤ j - 1
    · set m := j - r
      have hm_le_pref : m ≤ pref.length := by omega
      have hα_take : α.take m = pref.take m := by
        rw [hdecomp, List.append_assoc, List.take_append_of_le_length hm_le_pref]
      have hβ_take : β.take m = pref.take m := by
        simp only [β, List.append_assoc, List.take_append_of_le_length hm_le_pref]
      have hrot_take : (β.rotate r).take m = pref.drop r ++ [x + 1] := by
        rw [List.rotate_eq_drop_append_take (by omega)]
        have hdrop : β.drop r = (pref.drop r ++ [x + 1]) ++ List.replicate (n - j) k := by
          simp only [β, List.append_assoc]
          rw [List.drop_append_of_le_length (by omega)]
        rw [hdrop, List.append_assoc, List.take_left' (by simp [hpref]; omega)]
      have hαj : α[j - 1]'(by rw [hdecomp]; simp [hpref]) = x := by
        simp only [hdecomp, List.append_assoc]
        rw [List.getElem_append_right (by omega)]
        simp [hpref]
      have hsub : (α.drop r).take (j - (r + 1)) = pref.drop r := by
        simp only [hdecomp, List.append_assoc]
        rw [List.drop_append_of_le_length (by omega),
          List.take_append_of_le_length (by simp [hpref]; omega),
          List.take_of_length_le (by simp [hpref]; omega)]
      have hprop5 := necklace_lt_subword_append_of_lt hα
        (by rw [hdecomp]; simp [hpref]; omega) (i := r + 1) (j := j) (x := x + 1)
        (by omega) (by omega) hjn (by omega)
      simp only [Nat.add_sub_cancel, hsub] at hprop5
      have htake_lt : α.take m < pref.drop r ++ [x + 1] :=
        not_le.mp fun hle ↦ not_le_of_gt hprop5
          (hle.trans (List.le_of_isPrefix (List.take_prefix m α)))
      refine (lt_of_take_lt_of_length_eq (m := m) ?_ ?_).le
      · simp [List.length_take, hβlen, List.length_rotate]
      · rwa [hβ_take, ← hα_take, hrot_take]
    · push Not at hrj
      have hrot_head : (β.rotate r)[0]'(by rw [List.length_rotate, hβlen]; omega) = k := by
        rw [List.getElem_rotate]
        simp only [Nat.zero_add, hβlen, Nat.mod_eq_of_lt hr]
        change (pref ++ [x + 1] ++ List.replicate (n - j) k)[r]'(by rw [hβlen]; exact hr) = k
        rw [List.getElem_append_right (by simp [hpref]; omega), List.getElem_replicate]
      by_cases hj_eq : j = 1
      · subst hj_eq
        have hp0 : pref = [] := List.length_eq_zero_iff.mp hpref
        by_cases hx1k : x + 1 < k
        · refine (lt_of_getElem_zero_lt (by rw [hβlen]; omega)
            (by rw [List.length_rotate, hβlen]; omega) ?_).le
          rw [hrot_head]
          simp [β, hp0, hx1k]
        · have hxk_eq : x + 1 = k := by omega
          have hβrep : β = List.replicate n k := by
            simp only [β, hp0, List.nil_append, List.singleton_append, hxk_eq]
            conv_rhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n), List.replicate_succ]
          rw [hβrep, List.rotate_replicate]
      · cases pref with
        | nil => simp at hpref; omega
        | cons a t =>
          have hα' : IsNecklace (a :: (t ++ [x] ++ List.replicate (n - j) k)) := by
            simpa [hdecomp, List.append_assoc] using hα
          have hax : a ≤ x := hα'.head_le_of_mem (by simp)
          refine (lt_of_getElem_zero_lt (by rw [hβlen]; omega)
            (by rw [List.length_rotate, hβlen]; omega) ?_).le
          rw [hrot_head]
          simp [β]; omega

/-- Witness for the subscript typo in Property 1: for
$\alpha = \mathtt{1313} \in \mathbf{N}_3(4)$, $j = 3$, and $x = 1$, keeping $\mathtt{a}_3$ yields
$\mathtt{13123}$, which is neither of length $4$ nor a necklace. -/
theorem not_isNecklace_literal_aj_witness :
    [1, 3, 1, 3] ∈ necklaces 3 4 ∧
      [1, 3, 1, 3] = [1, 3] ++ [1] ++ List.replicate (4 - 3) 3 ∧
      ¬ IsNecklace ([1, 3, 1] ++ [1 + 1] ++ List.replicate (4 - 3) 3) := by
  refine ⟨?_, rfl, ?_⟩
  · rw [mem_necklaces_iff, mem_karyStrings_iff, isNecklace_iff_forall_lt]
    decide
  · rw [isNecklace_iff_forall_lt]
    decide

private theorem le_replicate_of_forall_le {s : List ℕ} {k : ℕ} (h : ∀ x ∈ s, x ≤ k) :
    s ≤ List.replicate s.length k := by
  by_contra hgt
  push Not at hgt
  rcases List.lt_iff_strictPrefix_or_exists.mp hgt with hsp | ⟨idx, hidx, _, hlt⟩
  · exact absurd (List.length_replicate (n := s.length) (a := k)) hsp.length_lt.ne
  · rw [List.length_replicate, min_self] at hidx
    rw [List.getElem_replicate] at hlt
    exact not_le_of_gt hlt (h _ (List.getElem_mem hidx))

private theorem isNecklace_increment_to_k {k n j : ℕ} {pref : List ℕ} :
    ∀ {y : ℕ}, y ≤ k →
      pref ++ [y] ++ List.replicate (n - j) k ∈ karyStrings k n →
      IsNecklace (pref ++ [y] ++ List.replicate (n - j) k) →
      1 ≤ j → j ≤ n → pref.length = j - 1 →
      pref ++ [k] ++ List.replicate (n - j) k ∈ karyStrings k n ∧
        IsNecklace (pref ++ [k] ++ List.replicate (n - j) k) := by
  intro y hy
  set d := k - y with hd
  clear_value d
  induction d generalizing y with
  | zero =>
    have hyk : y = k := by omega
    subst hyk
    exact fun hm hn _ _ _ ↦ ⟨hm, hn⟩
  | succ d ih =>
    intro hm hn hj1 hjn hpref
    rcases isNecklace_increment_last_non_k hm hn rfl hj1 hjn hpref (by omega) with ⟨hm', hn'⟩
    exact ih (by omega) (by omega) hm' hn' hj1 hjn hpref

/-- Replacing the last $m$ symbols ($0 \le m \le n$) of a necklace $\alpha \in \mathbf{S}_k(n)$
by $\mathtt{k}^m$ yields a necklace in $\mathbf{S}_k(n)$ that is lexicographically at least
$\alpha$. -/
theorem isNecklace_replace_suffix_replicate {k n m : ℕ} {α : List ℕ}
    (hmem : α ∈ karyStrings k n) (hα : IsNecklace α) (hmn : m ≤ n) :
    α.take (n - m) ++ List.replicate m k ∈ karyStrings k n ∧
      IsNecklace (α.take (n - m) ++ List.replicate m k) ∧
      α ≤ α.take (n - m) ++ List.replicate m k := by
  rcases mem_karyStrings_iff.mp hmem with ⟨hlen, hsym⟩
  have hle : α ≤ α.take (n - m) ++ List.replicate m k := by
    by_contra hgt
    push Not at hgt
    have hrhs_len : (α.take (n - m) ++ List.replicate m k).length = n := by
      simp [hlen]; omega
    rcases List.lt_iff_strictPrefix_or_exists.mp hgt with hsp | ⟨idx, hidx, _, hlt⟩
    · exact absurd (hrhs_len.trans hlen.symm) hsp.length_lt.ne
    · rw [hrhs_len, hlen, min_self] at hidx
      by_cases hlt_nm : idx < n - m
      · rw [List.getElem_append_left (by simp [hlen]; omega), List.getElem_take] at hlt
        exact lt_irrefl _ hlt
      · rw [List.getElem_append_right (by simp [hlen]; omega), List.getElem_replicate] at hlt
        exact not_le_of_gt hlt (hsym _ (List.getElem_mem (by omega))).2
  have h : α.take (n - m) ++ List.replicate m k ∈ karyStrings k n ∧
      IsNecklace (α.take (n - m) ++ List.replicate m k) := by
    clear hle
    induction m with
    | zero =>
      have htake : α.take (n - 0) ++ List.replicate 0 k = α := by simp [hlen]
      rw [htake]
      exact ⟨hmem, hα⟩
    | succ m ih =>
      rcases ih (by omega) with ⟨hm', hn'⟩
      set idx := n - (m + 1)
      have hidx_lt : idx < α.length := by omega
      have htake_split : α.take (n - m) = α.take idx ++ [α[idx]'hidx_lt] := by
        rw [show n - m = idx + 1 by omega, List.take_add_one,
          List.getElem?_eq_getElem hidx_lt]
        simp
      have hm_eq : m = n - (n - m) := by omega
      have hlist_eq : (α.take idx ++ [α[idx]'hidx_lt]) ++ List.replicate m k =
          α.take idx ++ [α[idx]'hidx_lt] ++ List.replicate (n - (n - m)) k := by
        rw [← hm_eq]
      rw [htake_split, hlist_eq] at hm' hn'
      have hstep := isNecklace_increment_to_k (pref := α.take idx) (j := n - m)
        ((hsym _ (List.getElem_mem hidx_lt)).2) hm' hn'
        (by omega) (by omega) (by simp [hlen]; omega)
      have hrep : α.take idx ++ [k] ++ List.replicate (n - (n - m)) k =
          α.take idx ++ List.replicate (m + 1) k := by
        rw [← hm_eq, List.append_assoc, List.singleton_append, ← List.replicate_succ]
      rwa [hrep] at hstep
  exact ⟨h.1, h.2, hle⟩

/-- The candidate first necklace $\mathtt{1}^{n-j-1} x \mathtt{k}^j$ in
$\mathbf{N}_k(n, w^\uparrow)$ for $n < w < kn$, where $j = \lfloor (w - n)/(k - 1)\rfloor$ and
$x = w - (n - j - 1) - kj$. -/
def firstNecklace (k n w : ℕ) : List ℕ :=
  let j := (w - n) / (k - 1)
  let x := w - (n - j - 1) - k * j
  List.replicate (n - j - 1) 1 ++ [x] ++ List.replicate j k

theorem firstNecklace_def (k n w : ℕ) :
    firstNecklace k n w =
      let j := (w - n) / (k - 1)
      let x := w - (n - j - 1) - k * j
      List.replicate (n - j - 1) 1 ++ [x] ++ List.replicate j k := by rfl

private theorem head?_sort_eq_some_of_least {S : Finset (List ℕ)} {m : List ℕ} (hm : m ∈ S)
    (hle : ∀ x ∈ S, m ≤ x) : (S.sort (· ≤ ·)).head? = some m := by
  have hmem : m ∈ S.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr hm
  cases hsort : S.sort (· ≤ ·) with
  | nil => rw [hsort] at hmem; cases hmem
  | cons a t =>
    simp only [List.head?_cons, Option.some.injEq]
    have ha : a ∈ S := (Finset.mem_sort (· ≤ ·)).mp (by rw [hsort]; exact List.mem_cons_self)
    have hpw := Finset.pairwise_sort S (· ≤ ·)
    rw [hsort, List.pairwise_cons] at hpw
    rw [hsort] at hmem
    rcases List.mem_cons.mp hmem with rfl | hmt
    · rfl
    · exact le_antisymm (hpw.1 m hmt) (hle a ha)

private theorem isLyndon_ones_append {m : ℕ} (hm : 1 ≤ m) {u : List ℕ} (hu : u ≠ [])
    (hgt : ∀ y ∈ u, 2 ≤ y) : List.IsLyndon (List.replicate m 1 ++ u) := by
  have hu_pos : 0 < u.length := List.length_pos_of_ne_nil hu
  set φ := List.replicate m 1 ++ u
  have hφlen : φ.length = m + u.length := by simp [φ]
  refine List.isLyndon_iff_lt_rotate.mpr ⟨by simp [φ]; omega, fun r hr0 hr ↦ ?_⟩
  rw [hφlen] at hr
  by_cases hrm : r < m
  · refine lt_of_take_eq_of_getElem_lt (idx := m - r) (by rw [hφlen]; omega)
      (by rw [List.length_rotate, hφlen]; omega) (fun i hi ↦ ?_) ?_
    · rw [List.getElem_rotate]
      have hmod : (i + r) % φ.length = i + r := Nat.mod_eq_of_lt (by rw [hφlen]; omega)
      have h1 : φ[i]'(by rw [hφlen]; omega) = 1 := by
        change (List.replicate m 1 ++ u)[i]'(by simp; omega) = 1
        rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
      have h2 : φ[(i + r) % φ.length]'(Nat.mod_lt _ (by rw [hφlen]; omega)) = 1 := by
        have hget := congrArg (fun idx ↦ φ[idx]?) hmod
        rw [List.getElem?_eq_getElem (Nat.mod_lt _ (by rw [hφlen]; omega)),
          List.getElem?_eq_getElem (by rw [hφlen]; omega), Option.some.injEq] at hget
        rw [hget]
        change (List.replicate m 1 ++ u)[i + r]'(by simp; omega) = 1
        rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
      rw [h1, h2]
    · rw [List.getElem_rotate]
      have hmod : (m - r + r) % φ.length = m := by
        rw [show m - r + r = m by omega, Nat.mod_eq_of_lt (by rw [hφlen]; omega)]
      have h1 : φ[m - r]'(by rw [hφlen]; omega) = 1 := by
        change (List.replicate m 1 ++ u)[m - r]'(by simp; omega) = 1
        rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
      have h2 : φ[(m - r + r) % φ.length]'(Nat.mod_lt _ (by rw [hφlen]; omega)) = u[0]'hu_pos := by
        have hget := congrArg (fun idx ↦ φ[idx]?) hmod
        rw [List.getElem?_eq_getElem (Nat.mod_lt _ (by rw [hφlen]; omega)),
          List.getElem?_eq_getElem (by rw [hφlen]; omega), Option.some.injEq] at hget
        rw [hget]
        change (List.replicate m 1 ++ u)[m]'(by
          simp only [List.length_append, List.length_replicate, lt_add_iff_pos_right]
          exact hu_pos) = u[0]'hu_pos
        rw [List.getElem_append_right (by simp)]
        simp
      rw [h1, h2]
      have := hgt _ (List.getElem_mem hu_pos)
      omega
  · push Not at hrm
    refine lt_of_getElem_zero_lt (by rw [hφlen]; omega)
      (by rw [List.length_rotate, hφlen]; omega) ?_
    rw [List.getElem_rotate]
    have hmod : (0 + r) % φ.length = r := by
      rw [Nat.zero_add, Nat.mod_eq_of_lt (by rw [hφlen]; exact hr)]
    have h1 : φ[0]'(by rw [hφlen]; omega) = 1 := by
      change (List.replicate m 1 ++ u)[0]'(by simp; omega) = 1
      rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
    have h2 : φ[(0 + r) % φ.length]'(Nat.mod_lt _ (by rw [hφlen]; omega)) =
        u[r - m]'(by omega) := by
      have hget := congrArg (fun idx ↦ φ[idx]?) hmod
      rw [List.getElem?_eq_getElem (Nat.mod_lt _ (by rw [hφlen]; omega)),
        List.getElem?_eq_getElem (by rw [hφlen]; exact hr), Option.some.injEq] at hget
      rw [hget]
      change (List.replicate m 1 ++ u)[r]'(by simp; omega) = u[r - m]'(by omega)
      rw [List.getElem_append_right (by simp; omega)]
      simp
    rw [h1, h2]
    have := hgt _ (List.getElem_mem (by omega : r - m < u.length))
    omega

private theorem wordPow_singleton (a n : ℕ) : wordPow [a] n = List.replicate n a := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih, List.replicate_succ]

/-- For $1 < n$, $1 < k$, and $n < w < kn$, the lexicographically first necklace in
$\mathbf{N}_k(n, w^\uparrow)$ is `firstNecklace k n w`, which has weight $w$ and is
aperiodic. -/
theorem firstNecklace_spec {k n w : ℕ} (hn : 1 < n) (hk : 1 < k) (hnw : n < w)
    (hwkn : w < k * n) :
    ∃ hne : lowerWeightNecklaces k n w ≠ [],
      (lowerWeightNecklaces k n w).head hne = firstNecklace k n w ∧
        weight (firstNecklace k n w) = w ∧
        IsAperiodic (firstNecklace k n w) := by
  set j := (w - n) / (k - 1)
  set r := (w - n) % (k - 1)
  have hk_mul : ∀ m : ℕ, (k - 1) * m + m = k * m := fun m ↦ by
    calc (k - 1) * m + m = ((k - 1) + 1) * m := by ring
      _ = k * m := by rw [Nat.sub_add_cancel (by omega : 1 ≤ k)]
  have hj_lt : j < n := Nat.div_lt_of_lt_mul (by have := hk_mul n; omega)
  have hr_lt : r < k - 1 := Nat.mod_lt _ (by omega)
  have hdiv : (k - 1) * j + r = w - n := Nat.div_add_mod (w - n) (k - 1)
  set m1 := n - j - 1
  have hm1_add : m1 + 1 + j = n := by omega
  set x := w - m1 - k * j
  have hxr : x = r + 1 := by have := hk_mul j; omega
  set φ := List.replicate m1 1 ++ [x] ++ List.replicate j k
  have hφ_def : firstNecklace k n w = φ := rfl
  have hφ_len : φ.length = n := by simp [φ]; omega
  have hφ_wt : weight φ = w := by
    simp only [φ, weight_append, weight_replicate, weight_cons, weight_nil]
    have := hk_mul j
    have : j * k = k * j := Nat.mul_comm j k
    omega
  have hφ_mem : φ ∈ lowerWeightStrings k n w := by
    refine mem_lowerWeightStrings_iff.mpr ⟨⟨hφ_len, fun y hy ↦ ?_⟩, hφ_wt.ge⟩
    simp only [φ, List.mem_append, List.mem_replicate, List.mem_singleton] at hy
    rcases hy with (⟨_, rfl⟩ | rfl) | ⟨_, rfl⟩ <;> omega
  have hφ_lyndon : List.IsLyndon φ := by
    by_cases hm0 : m1 = 0
    · have hj_eq : j = n - 1 := by omega
      have hφ1 : φ = x :: List.replicate (n - 1) k := by
        change List.replicate m1 1 ++ [x] ++ List.replicate j k = _
        rw [hm0, hj_eq]; simp
      rw [hφ1]
      refine List.isLyndon_iff_lt_rotate.mpr ⟨by simp, fun rot hrot0 hrot ↦ ?_⟩
      simp only [List.length_cons, List.length_replicate, show n - 1 + 1 = n by omega] at hrot
      refine lt_of_getElem_zero_lt (by simp) (by simp) ?_
      rw [List.getElem_rotate]
      simp only [Nat.zero_add, List.length_cons, List.length_replicate,
        show n - 1 + 1 = n by omega, Nat.mod_eq_of_lt hrot]
      cases rot with
      | zero => omega
      | succ rot' => simp; omega
    · by_cases hx1 : x = 1
      · have hj1 : 1 ≤ j := by
          by_contra hj0
          simp only [not_le, Nat.lt_one_iff] at hj0
          simp only [φ, hj0, hx1, weight_append, weight_replicate, weight_cons,
            weight_nil] at hφ_wt
          omega
        have hφ2 : φ = List.replicate (n - j) 1 ++ List.replicate j k := by
          change (List.replicate m1 1 ++ [x]) ++ List.replicate j k = _
          conv_rhs => rw [show n - j = m1 + 1 by omega, List.replicate_succ']
          rw [hx1]
        rw [hφ2]
        exact isLyndon_ones_append (by omega) (by simp; omega) fun y hy ↦ by
          rw [List.eq_of_mem_replicate hy]; omega
      · change List.IsLyndon ((List.replicate m1 1 ++ [x]) ++ List.replicate j k)
        rw [List.append_assoc]
        exact isLyndon_ones_append (by omega) (by simp) fun y hy ↦ by
          simp only [List.singleton_append, List.mem_cons, List.mem_replicate] at hy
          rcases hy with rfl | ⟨_, rfl⟩ <;> omega
  rcases isNecklace_and_isAperiodic_iff_isLyndon.mpr hφ_lyndon with ⟨hφ_neck, hφ_ap⟩
  have hφ_get_one : ∀ i (hi : i < m1),
      φ[i]'(by rw [hφ_len]; exact lt_of_lt_of_le hi (Nat.sub_le _ _ |> le_trans (Nat.sub_le _ _))) =
        1 := fun i hi ↦ by
    have hin : i < m1 + (j + 1) := Nat.lt_add_right (j + 1) hi
    change ((List.replicate m1 1 ++ [x]) ++ List.replicate j k)[i]'(by simpa using hin) = 1
    rw [List.getElem_append_left
        (by simp only [List.length_append, List.length_replicate, List.length_singleton]; omega),
      List.getElem_append_left (by simp only [List.length_replicate]; exact hi),
      List.getElem_replicate]
  have hφ_get_k : ∀ i (hge : m1 + 1 ≤ i) (hi : i < n), φ[i]'(by rw [hφ_len]; exact hi) = k :=
    fun i hge hi ↦ by
      have hin : i < m1 + (j + 1) := by have := hm1_add; omega
      change ((List.replicate m1 1 ++ [x]) ++ List.replicate j k)[i]'(by simpa using hin) = k
      rw [List.getElem_append_right
          (by simp only [List.length_append, List.length_replicate, List.length_singleton]; omega),
        List.getElem_replicate]
  have hleast : ∀ s ∈ lowerWeightStrings k n w, φ ≤ s := by
    intro s hs
    rcases mem_lowerWeightStrings_iff.mp hs with ⟨⟨hslen, hssym⟩, hsw⟩
    by_contra hlt
    push Not at hlt
    rcases List.lt_iff_strictPrefix_or_exists.mp hlt with hsp | ⟨idx, hidx, hpre, hget⟩
    · exact absurd (hslen.trans hφ_len.symm) hsp.length_lt.ne
    · rw [hslen, hφ_len, min_self] at hidx
      by_cases h1 : idx < m1
      · have := hφ_get_one idx h1
        have := (hssym _ (List.getElem_mem (by omega : idx < s.length))).1
        omega
      · have hlt_w := weight_lt_of_getElem (hslen.trans hφ_len.symm)
          (by omega : idx < s.length) (fun i hi ↦ ?_) hget
        · omega
        · rcases lt_trichotomy i idx with hi_lt | rfl | hi_gt
          · exact (hpre i hi_lt).le
          · exact hget.le
          · rw [hφ_get_k i (by omega) (by omega)]
            exact (hssym _ (List.getElem_mem hi)).2
  have hhead? : (lowerWeightNecklaces k n w).head? = some φ := by
    rw [lowerWeightNecklaces_def]
    exact head?_sort_eq_some_of_least (Finset.mem_filter.mpr ⟨hφ_mem, hφ_neck⟩)
      fun s hs ↦ hleast s (Finset.mem_filter.mp hs).1
  have hne : lowerWeightNecklaces k n w ≠ [] := fun hnil ↦ by simp [hnil] at hhead?
  refine ⟨hne, ?_, hφ_def ▸ hφ_wt, hφ_def ▸ hφ_ap⟩
  rw [List.head?_eq_some_head hne, Option.some.injEq] at hhead?
  exact hhead?.trans hφ_def.symm

/-- Boundary counterexample at $k = 2, n = 4, w = 4$ ($k < w \le n$): the first necklace in
$\mathbf{N}_2(4, 4^\uparrow)$ is $\mathtt{1111}$, which is not aperiodic. -/
theorem not_isAperiodic_first_lowerWeightNecklaces_four :
    (lowerWeightNecklaces 2 4 4).head? = some [1, 1, 1, 1] ∧ ¬ IsAperiodic [1, 1, 1, 1] := by
  constructor
  · rw [lowerWeightNecklaces_def]
    refine head?_sort_eq_some_of_least ?_ fun s hs ↦ ?_
    · rw [Finset.mem_filter, mem_lowerWeightStrings_iff, weight_def]
      exact ⟨⟨⟨rfl, by decide⟩, by decide⟩, isNecklace_replicate (n := 4) (by omega) 1⟩
    · rcases mem_lowerWeightStrings_iff.mp (Finset.mem_filter.mp hs).1 with ⟨⟨hlen, hsym⟩, _⟩
      by_contra hlt
      push Not at hlt
      rcases List.lt_iff_strictPrefix_or_exists.mp hlt with hsp | ⟨idx, hidx, _, hget⟩
      · exact absurd hlen hsp.length_lt.ne
      · rw [hlen] at hidx
        have hs1 := (hsym _ (List.getElem_mem (by omega : idx < s.length))).1
        have h1 : ([1, 1, 1, 1] : List ℕ)[idx]'(by omega) = 1 := by
          rcases (by omega : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3) with
            rfl | rfl | rfl | rfl <;> rfl
        omega
  · intro hap
    have hle := length_ap_le_of_wordPow (t := [1]) (s := [1, 1, 1, 1]) (j := 4)
      (by decide) (by omega) (wordPow_singleton 1 4)
    rw [(isAperiodic_iff.mp hap).2] at hle
    simp at hle

/-- Boundary counterexample at $k = 2, n = 4, w = 3$ ($k < w < n$): the first necklace in
$\mathbf{N}_2(4, 3^\uparrow)$ is $\mathtt{1111}$, whose weight is $4 \ne 3$. -/
theorem weight_first_lowerWeightNecklaces_three_ne :
    (lowerWeightNecklaces 2 4 3).head? = some [1, 1, 1, 1] ∧ weight [1, 1, 1, 1] ≠ 3 := by
  rw [lowerWeightNecklaces_eq_necklaces_of_le (by omega : 3 ≤ 4),
    ← lowerWeightNecklaces_eq_necklaces_of_le (by omega : 4 ≤ 4)]
  refine ⟨not_isAperiodic_first_lowerWeightNecklaces_four.1, ?_⟩
  rw [weight_def]
  decide

/-- Boundary counterexample for $w = k$ when $n < k$ ($n = 2, k = 4, w = 4$):
$\mathcal{G}_4(2, 4^\uparrow) \ne \mathcal{G}_4(2)$. -/
theorem boundedGranddaddy_ne_granddaddy_two_four :
    boundedGranddaddy 4 2 4 ≠ granddaddy 4 2 := by
  intro heq
  have hlen := congrArg List.length heq
  rw [length_boundedGranddaddy 4 (by omega) 4, length_granddaddy 4 (by omega),
    cardLowerWeightStrings_def] at hlen
  have hlt : (lowerWeightStrings 4 2 4).card < (karyStrings 4 2).card := by
    refine Finset.card_lt_card ⟨by rw [lowerWeightStrings_def]; exact Finset.filter_subset _ _,
      fun hsub ↦ ?_⟩
    have hmem := mem_lowerWeightStrings_iff.mp
      (hsub (mem_karyStrings_iff.mpr ⟨rfl, by decide⟩ : ([1, 1] : List ℕ) ∈ karyStrings 4 2))
    have hw11 : weight [1, 1] = 2 := by rw [weight_def]; rfl
    omega
  rw [card_karyStrings] at hlt
  omega

/-- The second-to-last necklace $(\mathtt{k}-1)\mathtt{k}^{n-1}$ in
$\mathbf{N}_k(n, w^\uparrow)$ for $w < kn$. -/
def secondLastNecklace (k n : ℕ) : List ℕ := (k - 1) :: List.replicate (n - 1) k

theorem secondLastNecklace_def (k n : ℕ) :
    secondLastNecklace k n = (k - 1) :: List.replicate (n - 1) k := by rfl

/-- The last necklace $\mathtt{k}^n$ in $\mathbf{N}_k(n, w^\uparrow)$ for $w \le kn$. -/
def lastNecklace (k n : ℕ) : List ℕ := List.replicate n k

theorem lastNecklace_def (k n : ℕ) : lastNecklace k n = List.replicate n k := by rfl

private theorem suffix_last_two_of_pairwise_lt {l : List (List ℕ)} (hl : l.Pairwise (· < ·))
    {u v : List ℕ} (hu : u ∈ l) (hv : v ∈ l) (huv : u < v)
    (hmax : ∀ x ∈ l, x ≤ u ∨ x = v) : [u, v] <:+ l := by
  have hrev_pw : l.reverse.Pairwise (fun a b ↦ b < a) := List.pairwise_reverse.mpr hl
  have hvr : v ∈ l.reverse := List.mem_reverse.mpr hv
  cases hr1 : l.reverse with
  | nil => rw [hr1] at hvr; cases hvr
  | cons a r =>
    rw [hr1, List.pairwise_cons] at hrev_pw
    have ha_mem : a ∈ l := List.mem_reverse.mp (by rw [hr1]; exact List.mem_cons_self)
    have hav : a = v := by
      rw [hr1] at hvr
      rcases List.mem_cons.mp hvr with rfl | hvr'
      · rfl
      · rcases hmax a ha_mem with hau | rfl
        · exact absurd (lt_of_le_of_lt hau huv) (not_lt_of_gt (hrev_pw.1 v hvr'))
        · rfl
    subst hav
    have hur : u ∈ r := by
      rcases List.mem_cons.mp (hr1 ▸ List.mem_reverse.mpr hu) with rfl | h
      · exact absurd huv (lt_irrefl _)
      · exact h
    cases hr2 : r with
    | nil => rw [hr2] at hur; cases hur
    | cons b r' =>
      have hpw2 := hrev_pw.2
      rw [hr2, List.pairwise_cons] at hpw2
      have hb_mem : b ∈ l :=
        List.mem_reverse.mp (by rw [hr1, hr2]; exact List.mem_cons_of_mem _ List.mem_cons_self)
      have hbu : b = u := by
        rw [hr2] at hur
        rcases List.mem_cons.mp hur with rfl | hur'
        · rfl
        · have hbv : b < a := hrev_pw.1 b (by rw [hr2]; exact List.mem_cons_self)
          rcases hmax b hb_mem with hbu' | rfl
          · exact le_antisymm hbu' (hpw2.1 u hur').le
          · exact absurd hbv (lt_irrefl _)
      subst hbu
      have hl_eq : l = r'.reverse ++ [b, a] := by
        simpa [List.append_assoc] using congrArg List.reverse (hr1.trans (congrArg (a :: ·) hr2))
      rw [hl_eq]
      exact List.suffix_append _ _

/-- For $1 < n$, $1 < k$, and $w < kn$, $\mathbf{N}_k(n, w^\uparrow)$ has at least two
elements, and its last two elements are $(\mathtt{k}-1)\mathtt{k}^{n-1}$ (aperiodic) and
$\mathtt{k}^n$ (whose aperiodic prefix is $[\mathtt{k}]$). -/
theorem last_two_lowerWeightNecklaces {k n w : ℕ} (hn : 1 < n) (hk : 1 < k) (hw : w < k * n) :
    ∃ hm : 2 ≤ (lowerWeightNecklaces k n w).length,
      (lowerWeightNecklaces k n w)[(lowerWeightNecklaces k n w).length - 2] =
          secondLastNecklace k n ∧
        (lowerWeightNecklaces k n w)[(lowerWeightNecklaces k n w).length - 1] =
          lastNecklace k n ∧
        [secondLastNecklace k n, lastNecklace k n] <:+ lowerWeightNecklaces k n w ∧
        IsAperiodic (secondLastNecklace k n) ∧
        ap (lastNecklace k n) = [k] := by
  set u := secondLastNecklace k n
  set v := lastNecklace k n
  have hulen : u.length = n := by simp [u, secondLastNecklace]; omega
  have hu_lyndon : List.IsLyndon u := by
    refine List.isLyndon_iff_lt_rotate.mpr ⟨by simp [u, secondLastNecklace], fun r hr0 hr ↦ ?_⟩
    rw [hulen] at hr
    refine lt_of_getElem_zero_lt (by rw [hulen]; omega)
      (by rw [List.length_rotate, hulen]; omega) ?_
    rw [List.getElem_rotate]
    simp only [Nat.zero_add, hulen, Nat.mod_eq_of_lt hr]
    cases r with
    | zero => omega
    | succ r' => simp [u, secondLastNecklace]; omega
  rcases isNecklace_and_isAperiodic_iff_isLyndon.mpr hu_lyndon with ⟨hu_neck, hu_ap⟩
  have hu_mem : u ∈ lowerWeightNecklaces k n w := by
    refine mem_lowerWeightNecklaces_iff.mpr ⟨mem_lowerWeightStrings_iff.mpr
      ⟨⟨hulen, fun x hx ↦ ?_⟩, ?_⟩, hu_neck⟩
    · simp only [u, secondLastNecklace, List.mem_cons, List.mem_replicate] at hx
      rcases hx with rfl | ⟨_, rfl⟩ <;> omega
    · simp only [u, secondLastNecklace, weight_cons, weight_replicate]
      have hnk : (n - 1) * k + k = k * n := by
        calc (n - 1) * k + k = ((n - 1) + 1) * k := by ring
          _ = k * n := by rw [Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.mul_comm]
      omega
  have hv_mem : v ∈ lowerWeightNecklaces k n w := by
    refine mem_lowerWeightNecklaces_iff.mpr ⟨mem_lowerWeightStrings_iff.mpr
      ⟨⟨by simp [v, lastNecklace], fun x hx ↦ ?_⟩, ?_⟩, isNecklace_replicate (by omega) k⟩
    · rw [List.eq_of_mem_replicate hx]; omega
    · simp [v, lastNecklace, Nat.mul_comm]; omega
  have huv : u < v := by
    have hv_eq : v = k :: List.replicate (n - 1) k := by
      simp only [v, lastNecklace]
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n), List.replicate_succ]
    rw [hv_eq]
    exact lt_of_getElem_zero_lt (by rw [hulen]; omega) (by simp)
      (by simp [u, secondLastNecklace]; omega)
  have hmax : ∀ α ∈ lowerWeightNecklaces k n w, α ≤ u ∨ α = v := by
    intro α hα
    rcases mem_lowerWeightNecklaces_iff.mp hα with ⟨hαs, hαn⟩
    rcases mem_lowerWeightStrings_iff.mp hαs with ⟨⟨hαlen, hαsym⟩, _⟩
    by_cases heq : α = v
    · exact Or.inr heq
    · left
      have hex : ∃ y ∈ α, y < k := by
        by_contra hall
        push Not at hall
        apply heq
        apply List.ext_getElem (by simp [v, lastNecklace, hαlen])
        intro i hi _
        simp only [v, lastNecklace, List.getElem_replicate]
        exact le_antisymm ((hαsym _ (List.getElem_mem hi)).2) (hall _ (List.getElem_mem hi))
      cases α with
      | nil => simp at hαlen; omega
      | cons a t =>
        rcases hex with ⟨y, hy, hyk⟩
        have hak : a ≤ k - 1 := by
          rcases List.mem_cons.mp hy with rfl | hyt
          · omega
          · have := hαn.head_le_of_mem hyt; omega
        rcases lt_or_eq_of_le hak with hlt | rfl
        · exact (lt_of_getElem_zero_lt (by simp) (by rw [hulen]; omega)
            (by simpa [u, secondLastNecklace] using hlt)).le
        · have htlen : t.length = n - 1 := by simp at hαlen; omega
          have htle : t ≤ List.replicate (n - 1) k :=
            htlen ▸ le_replicate_of_forall_le fun x hx ↦ (hαsym x (List.mem_cons_of_mem _ hx)).2
          change (k - 1) :: t ≤ (k - 1) :: List.replicate (n - 1) k
          exact List.cons_le_cons (k - 1) htle
  rcases suffix_last_two_of_pairwise_lt (pairwise_lt_lowerWeightNecklaces k n w)
    hu_mem hv_mem huv hmax with ⟨init, hinit⟩
  have hm : 2 ≤ (lowerWeightNecklaces k n w).length := by rw [← hinit]; simp
  have hap_v : ap v = [k] := by
    have hv_ne : v ≠ [] := by simp [v, lastNecklace]; omega
    have h1 := length_ap_le_of_wordPow (t := [k]) (s := v) (j := n) (by simp) (by omega)
      (wordPow_singleton k n)
    have h0 := length_ap_pos hv_ne
    have hlen1 : (ap v).length = 1 := by simp at h1; omega
    rw [ap_eq_take_length_ap, hlen1]
    simp only [v, lastNecklace]
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n), List.replicate_succ]
    rfl
  have hget2 : (lowerWeightNecklaces k n w)[(lowerWeightNecklaces k n w).length - 2] = u := by
    have h := congrArg (fun l : List (List ℕ) ↦ l[init.length]?) hinit
    have hb1 : init.length < (init ++ [u, v]).length := by simp
    have hb2 : init.length < (lowerWeightNecklaces k n w).length := by rwa [← hinit]
    have hidx : (lowerWeightNecklaces k n w).length - 2 = init.length := by
      rw [← hinit]; simp
    rw [List.getElem?_eq_getElem hb1, List.getElem?_eq_getElem hb2, Option.some.injEq,
      List.getElem_append_right le_rfl] at h
    simp only [Nat.sub_self, List.getElem_cons_zero] at h
    simpa [hidx] using h.symm
  have hget1 : (lowerWeightNecklaces k n w)[(lowerWeightNecklaces k n w).length - 1] = v := by
    have h := congrArg (fun l : List (List ℕ) ↦ l[init.length + 1]?) hinit
    have hb1 : init.length + 1 < (init ++ [u, v]).length := by simp
    have hb2 : init.length + 1 < (lowerWeightNecklaces k n w).length := by rwa [← hinit]
    have hidx : (lowerWeightNecklaces k n w).length - 1 = init.length + 1 := by
      rw [← hinit]; simp
    rw [List.getElem?_eq_getElem hb1, List.getElem?_eq_getElem hb2, Option.some.injEq,
      List.getElem_append_right (by omega)] at h
    simp only [Nat.add_sub_cancel_left, List.getElem_cons_succ, List.getElem_cons_zero] at h
    simpa [hidx] using h.symm
  exact ⟨hm, hget2, hget1, ⟨init, hinit⟩, hu_ap, hap_v⟩

private theorem exists_decomp_last_non_k {k : ℕ} {γ : List ℕ} (hγ : ∀ y ∈ γ, y ≤ k)
    (hne : γ ≠ List.replicate γ.length k) :
    ∃ u x m, γ = u ++ [x] ++ List.replicate m k ∧ x < k := by
  induction γ using List.reverseRecOn with
  | nil => exact absurd rfl hne
  | append_singleton init last ih =>
    rcases lt_or_eq_of_le (hγ last (by simp)) with hlt | hlast
    · exact ⟨init, last, 0, by simp, hlt⟩
    · have hne' : init ≠ List.replicate init.length k := fun h ↦ hne <| by
        rw [List.length_append, List.length_singleton, List.replicate_succ', hlast]
        exact congrArg (· ++ [k]) h
      rcases ih (fun y hy ↦ hγ y (by simp [hy])) hne' with ⟨u, x, m, hinit, hxk⟩
      exact ⟨u, x, m + 1, by rw [hlast, hinit, List.replicate_succ', List.append_assoc], hxk⟩

private theorem pairwise_lt_getElem {l : List (List ℕ)} (hl : l.Pairwise (· < ·)) {a b : ℕ}
    (hab : a < b) (hb : b < l.length) : l[a] < l[b] := by
  induction l generalizing a b with
  | nil => simp at hb
  | cons x xs ih =>
    rcases List.pairwise_cons.mp hl with ⟨hxs, hp⟩
    cases b with
    | zero => omega
    | succ b' =>
      have hb' : b' < xs.length := by simp at hb; omega
      cases a with
      | zero => exact hxs xs[b'] (List.getElem_mem hb')
      | succ a' => exact ih hp (by omega) hb'

private theorem getElem_succ_le_of_lt {l : List (List ℕ)} (hl : l.Pairwise (· < ·)) {i : ℕ}
    (hi : i + 1 < l.length) {β : List ℕ} (hβ : β ∈ l) (hlt : l[i] < β) : l[i + 1] ≤ β := by
  rcases List.mem_iff_getElem.mp hβ with ⟨j, hj, rfl⟩
  rcases lt_trichotomy j (i + 1) with hji | rfl | hij
  · rcases lt_or_eq_of_le (Nat.le_of_lt_succ hji) with hlt' | rfl
    · exact absurd hlt (not_lt_of_gt (pairwise_lt_getElem hl hlt' (by omega)))
    · exact absurd hlt (lt_irrefl _)
  · exact le_rfl
  · exact (pairwise_lt_getElem hl hij hj).le

private theorem not_hasPeriod_lt_of_isLyndon {γ : List ℕ} (hγ : List.IsLyndon γ) {r : ℕ}
    (hp : List.HasBoundedPeriod γ r) (hr : r < γ.length) : False := by
  rcases List.hasBoundedPeriod_iff_take_eq_drop.mp hp with ⟨_, _, heq⟩
  have hbf := List.isBifixFree_iff_forall_len.mp hγ.isBifixFree (γ.length - r)
    (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
  rw [show γ.length - (γ.length - r) = r by omega] at hbf
  exact hbf heq

/-- If $\alpha_i$ and $\alpha_{i+1}$ are consecutive necklaces in $\mathbf{N}_k(n, w^\uparrow)$
and $\alpha_i$ is periodic, then $\alpha_i$ is a prefix of
$\mathrm{ap}(\alpha_i) \cdot \mathrm{ap}(\alpha_{i+1})$ and $\alpha_{i+1}$ is aperiodic. -/
theorem periodic_consecutive_prefix_and_aperiodic {k n w i : ℕ}
    (hi : i + 1 < (lowerWeightNecklaces k n w).length)
    (hper : IsPeriodic (lowerWeightNecklaces k n w)[i]) :
    (lowerWeightNecklaces k n w)[i] <+:
        ap (lowerWeightNecklaces k n w)[i] ++ ap (lowerWeightNecklaces k n w)[i + 1] ∧
      IsAperiodic (lowerWeightNecklaces k n w)[i + 1] := by
  set L := lowerWeightNecklaces k n w
  set α₁ := L[i]
  set α₂ := L[i + 1]
  have hpw := pairwise_lt_lowerWeightNecklaces k n w
  have hα₁_lt_α₂ : α₁ < α₂ := pairwise_lt_getElem hpw (by omega) hi
  rcases mem_lowerWeightNecklaces_iff.mp (show α₁ ∈ L from List.getElem_mem (by omega)) with
    ⟨hα₁_lws, hα₁_neck⟩
  rcases mem_lowerWeightNecklaces_iff.mp (show α₂ ∈ L from List.getElem_mem hi) with
    ⟨hα₂_lws, hα₂_neck⟩
  rcases mem_lowerWeightStrings_iff.mp hα₁_lws with ⟨⟨hα₁_len, hα₁_sym⟩, hα₁_wt⟩
  rcases mem_lowerWeightStrings_iff.mp hα₂_lws with ⟨⟨hα₂_len, hα₂_sym⟩, _⟩
  set γ := ap α₁
  set p := γ.length
  set d := n / p
  have hp_pos : 0 < p := length_ap_pos hα₁_neck.ne_nil
  have hp_dvd : p ∣ n := hα₁_len ▸ length_ap_dvd α₁
  have hdp : d * p = n := Nat.div_mul_cancel hp_dvd
  have hα₁_pow : wordPow γ d = α₁ := by
    simpa [d, p, γ, hα₁_len] using wordPow_ap hα₁_neck.ne_nil
  have hp_lt_n : p < n := lt_of_le_of_ne (hα₁_len ▸ length_ap_le α₁) fun heq ↦
    (isPeriodic_iff.mp hper).2 (by
      rw [ap_eq_take_length_ap, show (ap α₁).length = p from rfl, heq, ← hα₁_len,
        List.take_length])
  have hd_ge : 2 ≤ d := by
    by_contra hd1
    have : d ≤ 1 := by omega
    have := Nat.mul_le_mul_right p this
    omega
  have hdp1 : (d - 1) * p + p = n := by
    calc (d - 1) * p + p = ((d - 1) + 1) * p := by ring
      _ = n := by rw [Nat.sub_add_cancel (by omega : 1 ≤ d), hdp]
  have hγ_lyndon : List.IsLyndon γ := isLyndon_ap_of_isNecklace hα₁_neck
  have hγ_sym : ∀ y ∈ γ, 1 ≤ y ∧ y ≤ k := fun y hy ↦ hα₁_sym y ((ap_isPrefix α₁).subset hy)
  have hγ_ne_rep : γ ≠ List.replicate p k := by
    intro hrep
    have hpow_rep : wordPow γ d = List.replicate n k := by
      apply List.ext_getElem (by simp [p, hdp])
      intro idx hidx _
      rw [getElem_wordPow (ap_ne_nil hα₁_neck.ne_nil) d idx hidx, List.getElem_replicate]
      have hget := congrArg (fun l : List ℕ ↦ l[idx % p]?) hrep
      have hm := Nat.mod_lt idx hp_pos
      rw [List.getElem?_eq_getElem hm,
        List.getElem?_eq_getElem (by simp only [List.length_replicate]; exact hm),
        Option.some.injEq, List.getElem_replicate] at hget
      exact hget
    have hα₁_rep : α₁ = List.replicate n k := hα₁_pow.symm.trans hpow_rep
    have hle_max : α₂ ≤ List.replicate n k :=
      hα₂_len ▸ le_replicate_of_forall_le fun y hy ↦ (hα₂_sym y hy).2
    exact not_lt_of_ge (hα₁_rep ▸ hle_max) hα₁_lt_α₂
  rcases exists_decomp_last_non_k (fun y hy ↦ (hγ_sym y hy).2) hγ_ne_rep with
    ⟨u, x, m, hγ_eq, hxk⟩
  have hum : u.length + 1 + m = p := by
    have := congrArg List.length hγ_eq
    simp only [List.length_append, List.length_singleton, List.length_replicate] at this
    omega
  set pref := wordPow γ (d - 1) ++ u
  have hpref_len : pref.length = n - m - 1 := by
    have hwl : (wordPow γ (d - 1)).length = (d - 1) * p := length_wordPow γ (d - 1)
    rw [List.length_append, hwl]
    omega
  have hα₁_decomp : α₁ = pref ++ [x] ++ List.replicate (n - (n - m)) k := by
    have h1 : α₁ = wordPow γ (d - 1) ++ γ := by
      have hd_split : d = (d - 1) + 1 := by omega
      conv_lhs => rw [← hα₁_pow, hd_split, wordPow_add, wordPow_one]
    rw [h1, show n - (n - m) = m by omega]
    conv_lhs => rhs; rw [hγ_eq]
    simp [pref, List.append_assoc]
  have hinc := isNecklace_increment_last_non_k
    (mem_karyStrings_iff.mpr ⟨hα₁_len, hα₁_sym⟩) hα₁_neck hα₁_decomp (j := n - m)
    (by omega) (by omega) hpref_len hxk
  set β := pref ++ [x + 1] ++ List.replicate (n - (n - m)) k
  have hβ_mem : β ∈ L := by
    refine mem_lowerWeightNecklaces_iff.mpr ⟨mem_lowerWeightStrings_iff.mpr
      ⟨mem_karyStrings_iff.mp hinc.1, ?_⟩, hinc.2⟩
    have hwt : weight α₁ + 1 = weight β := by rw [hα₁_decomp]; simp [β]; omega
    omega
  have hα₁_lt_β : α₁ < β := by
    rw [hα₁_decomp]
    refine lt_of_take_eq_of_getElem_lt (idx := pref.length)
      (by simp only [List.append_assoc, List.length_append, List.length_cons]; omega)
      (by simp only [β, List.append_assoc, List.length_append, List.length_cons]; omega)
      (fun idx hidx ↦ ?_) ?_
    · simp only [β, List.append_assoc]
      rw [List.getElem_append_left hidx, List.getElem_append_left hidx]
    · simp only [β, List.append_assoc]
      rw [List.getElem_append_right le_rfl, List.getElem_append_right le_rfl]
      simp
  have hα₂_le_β : α₂ ≤ β := getElem_succ_le_of_lt hpw hi hβ_mem hα₁_lt_β
  have hw_pref_β : wordPow γ (d - 1) <+: β := by
    simp only [β, pref, List.append_assoc]
    exact List.prefix_append _ _
  have hw_pref_α₁ : wordPow γ (d - 1) <+: α₁ := by
    have hd_split : d = (d - 1) + 1 := by omega
    rw [← hα₁_pow, hd_split, wordPow_add]
    exact List.prefix_append _ _
  have hw_pref_α₂ : wordPow γ (d - 1) <+: α₂ :=
    List.isPrefix_of_le_of_le_of_isPrefix
      ((List.le_of_isPrefix hw_pref_α₁).trans hα₁_lt_α₂.le) hα₂_le_β hw_pref_β
  have hα₂_aper : IsAperiodic α₂ := by
    by_contra hnot
    have hper₂ : IsPeriodic α₂ :=
      isPeriodic_iff.mpr
        ⟨hα₂_neck.ne_nil, fun hap ↦ hnot (isAperiodic_iff.mpr ⟨hα₂_neck.ne_nil, hap⟩)⟩
    set τ := ap α₂
    set q := τ.length
    set e := n / q
    have hq_pos : 0 < q := length_ap_pos hα₂_neck.ne_nil
    have hq_dvd : q ∣ n := hα₂_len ▸ length_ap_dvd α₂
    have heq_n : e * q = n := Nat.div_mul_cancel hq_dvd
    have hα₂_pow : wordPow τ e = α₂ := by
      simpa [e, q, τ, hα₂_len] using wordPow_ap hα₂_neck.ne_nil
    have hq_lt_n : q < n := lt_of_le_of_ne (hα₂_len ▸ length_ap_le α₂) fun heq ↦
      (isPeriodic_iff.mp hper₂).2 (by
        rw [ap_eq_take_length_ap, show (ap α₂).length = q from rfl, heq, ← hα₂_len,
          List.take_length])
    have he_ge : 2 ≤ e := by
      by_contra he1
      have : e ≤ 1 := by omega
      have := Nat.mul_le_mul_right q this
      omega
    have h2q_le_n : 2 * q ≤ n := by
      have := Nat.mul_le_mul_right q he_ge
      omega
    set W := wordPow γ (d - 1)
    have hW_len : W.length = (d - 1) * p := length_wordPow γ (d - 1)
    have hW_take : α₂.take W.length = W := by
      rcases hw_pref_α₂ with ⟨rest, hrest⟩
      rw [← hrest, List.take_left]
    have hq_le_W : q ≤ W.length := by
      rw [hW_len]
      have hd2 : d ≤ 2 * (d - 1) := by omega
      have hmul := Nat.mul_le_mul_right p hd2
      rw [hdp, Nat.mul_assoc 2 (d - 1) p] at hmul
      omega
    have hW_per_q : List.HasBoundedPeriod W q := by
      rw [← hW_take]
      have hα₂_per_q : List.HasBoundedPeriod α₂ q := by
        rw [← hα₂_pow]
        exact hasPeriod_wordPow (ap_ne_nil hα₂_neck.ne_nil) (by omega)
      exact hα₂_per_q.take hq_le_W
    have hcontra_of_dvd : p ∣ q → False := fun hpdvd ↦ by
      have hW_q : W.take q = τ := by
        rw [← hW_take, List.take_take, min_eq_left hq_le_W, ← ap_eq_take_length_ap]
      have hqp_le : q / p ≤ d - 1 := by
        rw [hW_len] at hq_le_W
        exact Nat.le_of_mul_le_mul_right (by rwa [Nat.div_mul_cancel hpdvd]) hp_pos
      have hτ_pow : τ = wordPow γ (q / p) := by
        have hmul_qp : (q / p) * p = q := Nat.div_mul_cancel hpdvd
        conv_lhs => rw [← hW_q, ← hmul_qp, take_mul_wordPow γ hqp_le]
      have heqp : e * (q / p) = d := Nat.eq_of_mul_eq_mul_right hp_pos
        (by rw [Nat.mul_assoc, Nat.div_mul_cancel hpdvd, heq_n, hdp])
      exact hα₁_lt_α₂.ne' (by rw [← hα₂_pow, hτ_pow, wordPow_mul, heqp, hα₁_pow])
    by_cases hd2 : d = 2
    · have hW_eq_γ : W = γ := by simp [W, hd2]
      rw [hW_eq_γ] at hW_per_q
      rw [hW_len, hd2, show 2 - 1 = 1 by rfl, Nat.one_mul] at hq_le_W
      rcases lt_or_eq_of_le hq_le_W with hqlt | hqeq
      · exact not_hasPeriod_lt_of_isLyndon hγ_lyndon hW_per_q hqlt
      · exact hcontra_of_dvd (hqeq ▸ dvd_rfl)
    · have hW_per_p : List.HasBoundedPeriod W p :=
        hasPeriod_wordPow (ap_ne_nil hα₁_neck.ne_nil) (by omega)
      have hfw : p + q - Nat.gcd p q ≤ W.length := by
        rw [hW_len]
        by_cases hd4 : 4 ≤ d
        · have hd_ineq : d ≤ 2 * (d - 2) := by omega
          have hmul := Nat.mul_le_mul_right p hd_ineq
          rw [hdp, Nat.mul_assoc 2 (d - 2) p] at hmul
          have hq_le : q ≤ (d - 2) * p := by omega
          have hsum_p : p + (d - 2) * p = (d - 1) * p := by
            calc p + (d - 2) * p = (1 + (d - 2)) * p := by ring
              _ = (d - 1) * p := by congr 1; omega
          omega
        · have hd_eq3 : d = 3 := by omega
          have h3p : 3 * p = n := by rw [← hdp, hd_eq3]
          have h2p_eq : (d - 1) * p = 2 * p := by rw [hd_eq3]
          by_cases he3 : 3 ≤ e
          · have h3q_le_n : 3 * q ≤ n := by
              have := Nat.mul_le_mul_right q he3
              omega
            have hq_le_p : q ≤ p := by omega
            have hg_pos : 1 ≤ Nat.gcd p q := Nat.gcd_pos_of_pos_left q hp_pos
            omega
          · have he_eq2 : e = 2 := by omega
            have h2q3p : 2 * q = 3 * p := by rw [← he_eq2, heq_n, ← h3p]
            rcases (by decide : Nat.Coprime 2 3).dvd_of_dvd_mul_left ⟨q, h2q3p.symm⟩ with
              ⟨c, hpc⟩
            have hqc : q = 3 * c := by omega
            have hc_le_g : c ≤ Nat.gcd p q :=
              Nat.le_of_dvd (Nat.gcd_pos_of_pos_left q hp_pos)
                (Nat.dvd_gcd ⟨2, by omega⟩ ⟨3, by omega⟩)
            omega
      have hgcd_W := hW_per_p.gcd hW_per_q hfw
      have hγ_take : W.take p = γ := by
        simpa only [Nat.one_mul, wordPow_one] using
          take_mul_wordPow γ (m := 1) (j := d - 1) (by omega)
      have hg_le_p : Nat.gcd p q ≤ p := Nat.gcd_le_left q hp_pos
      have hgcd_γ : List.HasBoundedPeriod γ (Nat.gcd p q) := by
        rw [← hγ_take]
        exact hgcd_W.take hg_le_p
      rcases lt_or_eq_of_le hg_le_p with hglt | hgeq
      · exact not_hasPeriod_lt_of_isLyndon hγ_lyndon hgcd_γ hglt
      · exact hcontra_of_dvd (hgeq ▸ Nat.gcd_dvd_right p q)
  refine ⟨?_, hα₂_aper⟩
  rw [(isAperiodic_iff.mp hα₂_aper).2, ← hα₁_pow, show d = 1 + (d - 1) by omega,
    wordPow_add, wordPow_one]
  rcases hw_pref_α₂ with ⟨rest, hrest⟩
  exact ⟨rest, by rw [List.append_assoc, hrest]⟩

/-- For $1 < n$, $1 < k$, and $w < kn$, the first necklace in $\mathbf{N}_k(n, w^\uparrow)$ is
a prefix of $\mathcal{G}_k(n, w^\uparrow)$. -/
theorem isPrefix_head_boundedGranddaddy {k n w : ℕ} (hn : 1 < n) (hk : 1 < k)
    (hw : w < k * n) :
    ∃ hne : lowerWeightNecklaces k n w ≠ [],
      (lowerWeightNecklaces k n w).head hne <+: boundedGranddaddy k n w := by
  rcases last_two_lowerWeightNecklaces hn hk hw with ⟨hm, _, _, _, _, _⟩
  cases hL : lowerWeightNecklaces k n w with
  | nil => rw [hL] at hm; simp at hm
  | cons α₀ tail =>
    cases htail : tail with
    | nil => rw [hL, htail] at hm; simp at hm
    | cons α₁ rest =>
      refine ⟨by simp, ?_⟩
      simp only [List.head_cons]
      have hbg : boundedGranddaddy k n w = (ap α₀ ++ ap α₁) ++ (rest.map ap).flatten := by
        simp [boundedGranddaddy_def, hL, htail, List.append_assoc]
      rw [hbg]
      have hα₀_mem : α₀ ∈ lowerWeightNecklaces k n w := by simp [hL]
      have hα₀_ne : α₀ ≠ [] := (mem_lowerWeightNecklaces_iff.mp hα₀_mem).2.ne_nil
      by_cases hap : ap α₀ = α₀
      · rw [hap, List.append_assoc]
        exact List.prefix_append _ _
      · have hi : 0 + 1 < (lowerWeightNecklaces k n w).length := by simp [hL, htail]
        have hper : IsPeriodic (lowerWeightNecklaces k n w)[0] := by
          simpa [hL] using isPeriodic_iff.mpr ⟨hα₀_ne, hap⟩
        have hpref := (periodic_consecutive_prefix_and_aperiodic hi hper).1
        simp only [hL, htail, List.getElem_cons_zero, List.getElem_cons_succ] at hpref
        exact hpref.trans (List.prefix_append _ _)

/-- For $1 < n$, $1 < k$, and $w < kn$, $\mathtt{k}^n$ is a suffix of
$\mathcal{G}_k(n, w^\uparrow)$. -/
theorem isSuffix_replicate_boundedGranddaddy {k n w : ℕ} (hn : 1 < n) (hk : 1 < k)
    (hw : w < k * n) : List.replicate n k <:+ boundedGranddaddy k n w := by
  rcases last_two_lowerWeightNecklaces hn hk hw with ⟨_, _, _, ⟨init, hinit⟩, hu_ap, hv_ap⟩
  rw [boundedGranddaddy_def, ← hinit, List.map_append, List.flatten_append]
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
  rw [(isAperiodic_iff.mp hu_ap).2, hv_ap, secondLastNecklace_def, List.cons_append]
  have hrep : List.replicate (n - 1) k ++ [k] = List.replicate n k := by
    conv_rhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n), List.replicate_succ']
  rw [hrep]
  exact (List.suffix_cons (k - 1) (List.replicate n k)).trans (List.suffix_append _ _)

end Papers.arxiv_2603_11934
