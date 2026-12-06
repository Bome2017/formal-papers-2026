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

public import Papers.arxiv_2603_11934.DuvalNecklace

/-!
# Quadratic-Time FKM Successor and Fast $\beta_2$ Computation

Formalizes the quadratic-time, linear-space FKM next-necklace step (`fkmStep`, `fkmNext`) and
fast computation of $\beta_2$ (`beta2Fast`, `beta2Fast_eq_beta2`) used in Sections 3 and 4 of
Gabric, Imam, Janik-Jones, and Sawada (`arXiv:2603.11934v1`) under standard Lean axioms,
completely independent of `Finset` / `necklaces` enumeration.

## Main declarations

- `Papers.arxiv_2603_11934.lastNonKIdx`, `Papers.arxiv_2603_11934.fkmStep`,
  `Papers.arxiv_2603_11934.fkmNext`, `Papers.arxiv_2603_11934.fkmNext_eq_next_necklace`,
  `Papers.arxiv_2603_11934.fkmNext_smallest_ge_prenecklace`,
  `Papers.arxiv_2603_11934.beta2FastOfIdx`, `Papers.arxiv_2603_11934.beta2FastOfIdx_def`,
  `Papers.arxiv_2603_11934.beta2Fast`, `Papers.arxiv_2603_11934.beta2Fast_eq_beta2`,
  `Papers.arxiv_2603_11934.beta2FastSteps`, `Papers.arxiv_2603_11934.beta2FastSteps_le`,
  `Papers.arxiv_2603_11934.stepsBeta2Fast`, `Papers.arxiv_2603_11934.spaceBeta2Fast`.

## Source correspondence

- `subset.tex` (`arXiv:2603.11934v1`), Section 3 (line 326)
  and Section 4 (lines 492, 608).
-/

public section

namespace Papers.arxiv_2603_11934

/-! ### Private order and indexing helpers -/

private theorem lt_of_take_eq_of_getElem_lt {u v : List ℕ} {idx : ℕ} (hu : idx < u.length)
    (hv : idx < v.length) (htake : ∀ j (hj : j < idx), u[j] = v[j]) (hlt : u[idx] < v[idx]) :
    u < v :=
  List.lt_iff_strictPrefix_or_exists.mpr (Or.inr ⟨idx, lt_min hu hv, htake, hlt⟩)


private theorem eq_take_of_isPrefix {u v : List ℕ} (h : u <+: v) : u = v.take u.length := by
  rcases h with ⟨w, rfl⟩; exact List.take_left.symm

private theorem eq_drop_of_isSuffix {u v : List ℕ} (h : u <:+ v) :
    u = v.drop (v.length - u.length) := by
  rcases h with ⟨w, rfl⟩; rw [List.length_append, Nat.add_sub_cancel, List.drop_left]

private theorem take_le_take_of_le {u v : List ℕ} (h : u ≤ v) (m : ℕ)
    (hum : m ≤ u.length) (hvm : m ≤ v.length) : u.take m ≤ v.take m := by
  by_contra hgt; push Not at hgt
  rcases List.lt_iff_strictPrefix_or_exists.mp hgt with hsp | ⟨idx, hidx, hp, hg⟩
  · exact absurd ((List.length_take_of_le hvm).trans (List.length_take_of_le hum).symm)
      hsp.length_lt.ne
  · simp only [List.length_take, min_eq_left hum, min_eq_left hvm, min_self] at hidx
    exact not_lt_of_ge h (lt_of_take_eq_of_getElem_lt (idx := idx) (by omega) (by omega)
      (fun i hi ↦ by simpa only [List.getElem_take] using hp i hi)
      (by simpa only [List.getElem_take] using hg))

private theorem append_lt_append_left {z u v : List ℕ} (hlt : u < v) : z ++ u < z ++ v := by
  rcases List.lt_iff_strictPrefix_or_exists.mp hlt with ⟨⟨w, rfl⟩, hne⟩ | ⟨idx, _, hp, hg⟩
  · exact List.lt_of_strictPrefix ⟨⟨w, by rw [List.append_assoc]⟩,
      fun heq ↦ hne (List.append_cancel_left heq)⟩
  · refine lt_of_take_eq_of_getElem_lt (idx := z.length + idx)
      (by simp; omega) (by simp; omega) (fun i hi ↦ ?_) ?_
    · by_cases hiz : i < z.length
      · rw [List.getElem_append_left hiz, List.getElem_append_left hiz]
      · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
        exact hp (i - z.length) (by omega)
    · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      simpa [Nat.add_sub_cancel_left] using hg

private theorem append_le_append_left {z u v : List ℕ} (h : u ≤ v) : z ++ u ≤ z ++ v :=
  (eq_or_lt_of_le h).elim (fun h0 ↦ h0 ▸ le_rfl) fun hlt ↦ (append_lt_append_left hlt).le

private theorem le_replicate_of_forall_le {s : List ℕ} {k : ℕ} (h : ∀ x ∈ s, x ≤ k) :
    s ≤ List.replicate s.length k := by
  by_contra hgt; push Not at hgt
  rcases List.lt_iff_strictPrefix_or_exists.mp hgt with hsp | ⟨idx, hidx, _, hlt⟩
  · exact absurd (List.length_replicate (n := s.length) (a := k)) hsp.length_lt.ne
  · rw [List.length_replicate, min_self] at hidx; rw [List.getElem_replicate] at hlt
    exact not_le_of_gt hlt (h _ (List.getElem_mem hidx))

private theorem not_isPrefix_of_lt_append_replicate {k n : ℕ} {q v : List ℕ}
    (hv : v ∈ karyStrings k n) (hlt : q ++ List.replicate (n - q.length) k < v) :
    ¬ (q <+: v) := by
  rintro ⟨tail, rfl⟩; rcases mem_karyStrings_iff.mp hv with ⟨hvlen, hvsym⟩
  have htail_len : tail.length = n - q.length := by simp at hvlen; omega
  have htail_le : tail ≤ List.replicate (n - q.length) k :=
    htail_len ▸ le_replicate_of_forall_le fun x hx ↦ (hvsym x (by simp [hx])).2
  exact not_le_of_gt hlt (append_le_append_left htail_le)

private theorem pairwise_lt_getElem {l : List (List ℕ)} (hl : l.Pairwise (· < ·)) {a b : ℕ}
    (hab : a < b) (hb : b < l.length) : l[a] < l[b] :=
  List.pairwise_iff_getElem.mp hl a b (by omega) hb hab

private theorem getElem_succ_le_of_lt {l : List (List ℕ)} (hl : l.Pairwise (· < ·)) {i : ℕ}
    (hi : i + 1 < l.length) {β : List ℕ} (hβ : β ∈ l) (hlt : l[i] < β) : l[i + 1] ≤ β := by
  rcases List.mem_iff_getElem.mp hβ with ⟨j, hj, rfl⟩
  rcases lt_trichotomy j (i + 1) with hji | rfl | hij
  · rcases lt_or_eq_of_le (Nat.le_of_lt_succ hji) with hlt' | rfl
    · exact absurd hlt (not_lt_of_gt (pairwise_lt_getElem hl hlt' (by omega)))
    · exact absurd hlt (lt_irrefl _)
  · exact le_rfl
  · exact (pairwise_lt_getElem hl hij hj).le

private theorem getElem_congr_idx {α : Type*} (l : List α) {i j : ℕ} (h : i = j)
    (hi : i < l.length) : l[i] = l[j]'(h ▸ hi) := by subst h; rfl

private theorem getD_eq_getElem {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]


/-! ### Part 3: Quadratic-time, linear-space FKM step and `beta2Fast` -/

/-- Scans indices `< i` downward to find the rightmost index `< i` where `x.getD m k < k`. -/
def lastNonKIdxAux (k : ℕ) (x : List ℕ) : ℕ → Option ℕ
  | 0 => none
  | m + 1 => if x.getD m k < k then some m else lastNonKIdxAux k x m

theorem lastNonKIdxAux_eq (k : ℕ) (x : List ℕ) :
    (lastNonKIdxAux k x 0 = none) ∧ ∀ m, lastNonKIdxAux k x (m + 1) =
      if x.getD m k < k then some m else lastNonKIdxAux k x m :=
  ⟨rfl, fun _ ↦ rfl⟩

/-- Rightmost index `i < x.length` with `x[i] < k`, or `none` if all entries are `≥ k`. -/
def lastNonKIdx (k : ℕ) (x : List ℕ) : Option ℕ := lastNonKIdxAux k x x.length

theorem lastNonKIdx_def (k : ℕ) (x : List ℕ) :
    lastNonKIdx k x = lastNonKIdxAux k x x.length := by rfl

private theorem lastNonKIdxAux_eq_some_iff {k : ℕ} {x : List ℕ} {r i : ℕ} :
    lastNonKIdxAux k x r = some i ↔
      i < r ∧ x.getD i k < k ∧ ∀ j, i < j → j < r → k ≤ x.getD j k := by
  induction r with
  | zero => simp [lastNonKIdxAux]
  | succ m ih =>
    simp only [lastNonKIdxAux]
    by_cases hm : x.getD m k < k
    · simp only [hm, ↓reduceIte, Option.some.injEq]
      refine ⟨fun h ↦ by subst h; exact ⟨Nat.lt_succ_self m, hm, fun _ _ _ ↦ by omega⟩,
        fun ⟨hi, _, hge⟩ ↦ by_contra fun hne ↦
          absurd (hge m (by omega) (by omega)) (not_le_of_gt hm)⟩
    · simp only [hm, ↓reduceIte, ih]
      refine ⟨fun ⟨hi, hv, hge⟩ ↦ ⟨by omega, hv, fun j h1 h2 ↦
          (lt_or_eq_of_le (Nat.le_of_lt_succ h2)).elim (hge j h1) fun heq ↦ heq ▸ not_lt.mp hm⟩,
        fun ⟨hi, hv, hge⟩ ↦ ⟨by_contra fun h ↦ by
          have : i = m := by omega
          subst this; exact hm hv, hv, fun j h1 h2 ↦ hge j h1 (by omega)⟩⟩

private theorem lastNonKIdxAux_eq_none_iff {k : ℕ} {x : List ℕ} {r : ℕ} :
    lastNonKIdxAux k x r = none ↔ ∀ j, j < r → k ≤ x.getD j k := by
  induction r with
  | zero => simp [lastNonKIdxAux]
  | succ m ih =>
    simp only [lastNonKIdxAux]
    by_cases hm : x.getD m k < k
    · simp only [hm, ↓reduceIte, reduceCtorEq, false_iff, not_forall]
      exact ⟨m, Nat.lt_succ_self m, not_le_of_gt hm⟩
    · simp only [hm, ↓reduceIte, ih]
      exact ⟨fun h j hj ↦ (Nat.lt_succ_iff_lt_or_eq.mp hj).elim (h j) (· ▸ not_lt.mp hm),
        fun h j hj ↦ h j (Nat.lt_succ_of_lt hj)⟩

private theorem lastNonKIdx_eq_some_of_lt_replicate {k n : ℕ} {x : List ℕ}
    (hx : x ∈ karyStrings k n) (hx_lt : x < List.replicate n k) :
    ∃ i, i < n ∧ lastNonKIdx k x = some i ∧ x.getD i k < k ∧
      ∀ j, i < j → j < n → x.getD j k = k := by
  rcases mem_karyStrings_iff.mp hx with ⟨hxlen, hxsym⟩
  cases h : lastNonKIdx k x with
  | none =>
    rw [lastNonKIdx_def, lastNonKIdxAux_eq_none_iff, hxlen] at h
    exfalso; apply hx_lt.ne; apply List.ext_getElem (by simp [hxlen])
    intro j hj _; rw [List.getElem_replicate]
    have hkj := h j (by omega); rw [getD_eq_getElem x k hj] at hkj
    exact le_antisymm (hxsym _ (List.getElem_mem hj)).2 hkj
  | some i =>
    have hs := h; rw [lastNonKIdx_def, lastNonKIdxAux_eq_some_iff, hxlen] at hs
    rcases hs with ⟨hi_lt, hxi_lt, htail⟩
    refine ⟨i, hi_lt, rfl, hxi_lt, fun j hij hj ↦ ?_⟩
    have hjx : j < x.length := by omega
    rw [getD_eq_getElem x k hjx]
    exact le_antisymm (hxsym _ (List.getElem_mem hjx)).2
      (by have hkj := htail j hij hj; rwa [getD_eq_getElem x k hjx] at hkj)

/-- Single FKM step: increments the rightmost non-`k` symbol at `i` and cyclically repeats
the prefix `x.take i ++ [x[i] + 1]` to length `n`. -/
def fkmStep (k n : ℕ) (x : List ℕ) : List ℕ :=
  match lastNonKIdx k x with
  | none => x
  | some i => repeatToLen (x.take i ++ [x.getD i 0 + 1]) n

theorem fkmStep_def (k n : ℕ) (x : List ℕ) :
    fkmStep k n x = match lastNonKIdx k x with
      | none => x
      | some i => repeatToLen (x.take i ++ [x.getD i 0 + 1]) n := by rfl

private theorem fkmStep_spec {k n p : ℕ} {x : List ℕ} (hn : 0 < n)
    (hx : x ∈ karyStrings k n) (hx_lt : x < List.replicate n k)
    (hdp : duvalPeriod? x = some p) :
    let x' := fkmStep k n x
    ∃ i < n, lastNonKIdx k x = some i ∧ x' ∈ karyStrings k n ∧
      duvalPeriod? x' = some (i + 1) ∧ x < x' ∧
      (∀ γ ∈ necklaces k n, x < γ → x' ≤ γ) ∧
      (isNecklaceFast x' = true ∨
        (∃ i' < n, i < i' ∧ lastNonKIdx k x' = some i' ∧ x' < List.replicate n k)) := by
  rcases lastNonKIdx_eq_some_of_lt_replicate hx hx_lt with ⟨i, hi_lt, hlnk, hxi_lt, htail_k⟩
  rcases mem_karyStrings_iff.mp hx with ⟨hxlen, hxsym⟩
  have hxi_len : i < x.length := by omega
  rw [getD_eq_getElem x k hxi_len] at hxi_lt
  set t := x.take i ++ [x[i]'hxi_len + 1]
  have ht_len : t.length = i + 1 := by simp [t, List.length_take, hxlen, hi_lt.le]
  have ht_ne : t ≠ [] := List.ne_nil_of_length_pos (by omega)
  have ht_take_len : (x.take i).length = i := List.length_take_of_le (by omega)
  have ht_get : ∀ j (hj : j < i), t[j]'(by omega) = x[j]'(by omega) := fun j hj ↦ by
    simp only [t, List.getElem_append_left (ht_take_len.symm ▸ hj), List.getElem_take]
  have ht_last : t[i]'(by omega) = x[i]'hxi_len + 1 := by
    simp [t, List.length_take, hxlen, hi_lt.le]
  have ht_sym : ∀ a ∈ t, 1 ≤ a ∧ a ≤ k := fun a ha ↦ by
    rcases List.mem_append.mp ha with h1 | h2
    · exact hxsym a (List.mem_of_mem_take h1)
    · rw [List.mem_singleton] at h2; have := (hxsym _ (List.getElem_mem hxi_len)).1; omega
  have hx'_eq : fkmStep k n x = repeatToLen t n := by
    rw [fkmStep_def, hlnk]; dsimp only; rw [getD_eq_getElem x 0 hxi_len]
  set x' := fkmStep k n x
  have hx'_kary : x' ∈ karyStrings k n := hx'_eq ▸ repeatToLen_mem_karyStrings ht_ne ht_sym
  have hx'_len : x'.length = n := hx'_eq ▸ length_repeatToLen ht_ne n
  have hx'_get : ∀ j (hj : j < n),
      x'[j]'(by omega) = t[j % (i + 1)]'(by rw [ht_len]; exact Nat.mod_lt j (by omega)) :=
    fun j hj ↦ by
      simp only [x', hx'_eq, getElem_repeatToLen ht_ne (by rw [length_repeatToLen ht_ne]; exact hj)]
      congr 1; simp [ht_len]
  have ht_lynd : List.IsLyndon t := isLyndon_take_append_succ_of_duvalPeriod? hdp hxi_len
  have hdp' : duvalPeriod? x' = some (i + 1) := by
    refine duvalPeriod?_eq_some_iff.mpr ⟨by omega, by omega, ?_, fun j hj ↦ ?_⟩
    · have : x'.take (i + 1) = t := by
        rw [hx'_eq, ← ht_len]; exact take_repeatToLen ht_ne (by omega)
      rwa [this]
    · simp only [x', hx'_eq]
      simpa [ht_len] using getElem_add_repeatToLen ht_ne n
        (by rw [length_repeatToLen ht_ne, ht_len]; omega)
  have hx'_lt_i : ∀ j (hj : j < i), x'[j]'(by omega) = x[j]'(by omega) := fun j hj ↦ by
    rw [hx'_get j (by omega)]; simp only [Nat.mod_eq_of_lt (by omega : j < i + 1), ht_get j hj]
  have hx'_at_i : x'[i]'(by omega) = x[i]'hxi_len + 1 := by
    rw [hx'_get i hi_lt]; simp only [Nat.mod_eq_of_lt (by omega : i < i + 1), ht_last]
  have hx_lt_x' : x < x' := lt_of_take_eq_of_getElem_lt (idx := i) (by omega) (by omega)
    (fun j hj ↦ (hx'_lt_i j hj).symm) (by rw [hx'_at_i]; omega)
  have hmin : ∀ γ ∈ necklaces k n, x < γ → x' ≤ γ := by
    intro γ hγ_mem hx_γ
    rcases mem_necklaces_iff.mp hγ_mem with ⟨hγ_kary, hγ_neck⟩
    rcases mem_karyStrings_iff.mp hγ_kary with ⟨hγ_len, hγ_sym⟩
    rcases List.lt_iff_strictPrefix_or_exists.mp hx_γ with hsp | ⟨d, hd, hd_pre, hd_lt⟩
    · exact absurd (hxlen.trans hγ_len.symm) hsp.length_lt.ne
    · rw [hxlen, hγ_len, min_self] at hd
      have hd_le : d ≤ i := by
        by_contra hd_gt; push Not at hd_gt
        have hdk := htail_k d hd_gt hd; rw [getD_eq_getElem x k (by omega)] at hdk
        have := (hγ_sym _ (List.getElem_mem (by omega : d < γ.length))).2; omega
      rcases lt_or_eq_of_le hd_le with hd_lt_i | hdi
      · exact (lt_of_take_eq_of_getElem_lt (idx := d) (by omega) (by omega)
          (fun j hj ↦ by rw [hx'_lt_i j (by omega), hd_pre j hj])
          (by rw [hx'_lt_i d hd_lt_i]; exact hd_lt)).le
      · subst hdi
        by_cases hlt1 : x[d]'hxi_len + 1 < γ[d]'(by omega)
        · exact (lt_of_take_eq_of_getElem_lt (idx := d) (by omega) (by omega)
            (fun j hj ↦ by rw [hx'_lt_i j hj, hd_pre j hj]) (by rw [hx'_at_i]; exact hlt1)).le
        · have ht_pref : t <+: γ := List.prefix_iff_getElem?.mpr fun j hj ↦ by
            rw [List.getElem?_eq_getElem (by omega : j < γ.length), Option.some.injEq]
            rcases lt_or_eq_of_le (by omega : j ≤ d) with hj_lt | rfl
            · rw [ht_get j hj_lt, hd_pre j hj_lt]
            · rw [ht_last]; omega
          have hdp_t : duvalPeriod? t = some t.length :=
            duvalPeriod?_eq_some_iff.mpr ⟨by omega, le_rfl, by simpa, fun _ hj ↦ by omega⟩
          simpa only [x', hx'_eq, List.take_length] using
            repeatToLen_le_of_isNecklace hdp_t (by omega) hγ_len hγ_neck ht_pref
  refine ⟨i, hi_lt, hlnk, hx'_kary, hdp', hx_lt_x', hmin, ?_⟩
  by_cases hnf : isNecklaceFast x' = true
  · exact Or.inl hnf
  · right
    have hnot_neck : ¬ IsNecklace x' := by
      rw [isNecklaceFast_eq_decide, decide_eq_true_iff] at hnf; exact hnf
    have hi_pos : 0 < i := Nat.pos_of_ne_zero fun hi0 ↦ hnot_neck <| by
      have hx'_rep : x' = List.replicate n (x[0]'(by omega) + 1) := by
        apply List.ext_getElem (by simp [hx'_len]); intro j hj _
        rw [List.getElem_replicate, hx'_get j (by omega)]; simp [hi0, t]
      rw [hx'_rep]; exact isNecklace_replicate hn _
    have hi1_lt : i + 1 < n := by
      by_contra hge; have heq : i + 1 = n := by omega
      exact hnf <| by
        rw [isNecklaceFast_def, hdp', decide_eq_true_eq]
        exact ⟨by rw [hx'_len]; exact hn, by rw [hx'_len, heq, Nat.mod_self]⟩
    have hx'_lt_k : x' < List.replicate n k := lt_of_le_of_ne
      (hx'_len ▸ le_replicate_of_forall_le fun a ha ↦ ((mem_karyStrings_iff.mp hx'_kary).2 a ha).2)
      fun heq ↦ hnot_neck (heq ▸ isNecklace_replicate hn k)
    rcases lastNonKIdx_eq_some_of_lt_replicate hx'_kary hx'_lt_k with ⟨i', hi'_lt, hlnk', _, htail'⟩
    have hx0_le : x[0]'(by omega) ≤ x[i]'hxi_len := by
      have hpre := (isPrenecklace_iff_forall_take_le_drop.mp
        (isPrenecklaceFast_iff.mp (by rw [isPrenecklaceFast_def, hdp]; rfl))).2 i hi_pos (by omega)
      by_contra hgt; push Not at hgt
      exact not_lt_of_ge hpre (lt_of_take_eq_of_getElem_lt (idx := 0) (by simp; omega)
        (by simp; omega) (fun _ hj ↦ by omega) (by simpa using hgt))
    have hx'_next : x'[i + 1]'(by rw [hx'_len]; exact hi1_lt) < k := by
      rw [hx'_get (i + 1) hi1_lt]
      have h0 : t[(i + 1) % (i + 1)]'(by rw [ht_len]; exact Nat.mod_lt _ (by omega)) =
          t[0]'(by omega) := getElem_congr_idx t (Nat.mod_self _) _
      rw [h0, ht_get 0 hi_pos]; omega
    have hi_lt_i' : i < i' := by
      by_contra hle; push Not at hle
      have hi1k := htail' (i + 1) (by omega) hi1_lt
      rw [getD_eq_getElem x' k (by rw [hx'_len]; exact hi1_lt)] at hi1k
      exact absurd hi1k (ne_of_lt hx'_next)
    exact ⟨i', hi'_lt, hi_lt_i', hlnk', hx'_lt_k⟩

/-- Fuel-bounded FKM iteration advancing via `fkmStep` until `isNecklaceFast` becomes `true`. -/
def fkmNextAux (k n : ℕ) : ℕ → List ℕ → List ℕ
  | 0, x => x
  | fuel + 1, x => if isNecklaceFast x then x else fkmNextAux k n fuel (fkmStep k n x)

theorem fkmNextAux_eq (k n : ℕ) :
    (∀ x, fkmNextAux k n 0 x = x) ∧ ∀ fuel x, fkmNextAux k n (fuel + 1) x =
      if isNecklaceFast x then x else fkmNextAux k n fuel (fkmStep k n x) :=
  ⟨fun _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Quadratic-time, linear-space FKM next-necklace function returning the lexicographically
next necklace strictly greater than a prenecklace `x < List.replicate n k`. -/
def fkmNext (k n : ℕ) (x : List ℕ) : List ℕ := fkmNextAux k n n (fkmStep k n x)

theorem fkmNext_def (k n : ℕ) (x : List ℕ) :
    fkmNext k n x = fkmNextAux k n n (fkmStep k n x) := by rfl

private theorem fkmNextAux_spec {k n : ℕ} (hn : 0 < n) :
    ∀ fuel (y : List ℕ), y ∈ karyStrings k n → (duvalPeriod? y).isSome →
      (isNecklaceFast y = true ∨
        ∃ iy < n, lastNonKIdx k y = some iy ∧ y < List.replicate n k ∧ n - iy ≤ fuel) →
      let r := fkmNextAux k n fuel y
      r ∈ necklaces k n ∧ y ≤ r ∧ ∀ γ ∈ necklaces k n, y ≤ γ → r ≤ γ := by
  intro fuel; induction fuel with
  | zero =>
    intro y hy_kary _ hst
    have hnf : isNecklaceFast y = true := by
      rcases hst with h | ⟨iy, _⟩
      · exact h
      · omega
    rw [isNecklaceFast_eq_decide, decide_eq_true_iff] at hnf
    exact ⟨mem_necklaces_iff.mpr ⟨hy_kary, hnf⟩, le_rfl, fun _ _ h ↦ h⟩
  | succ fuel ih =>
    intro y hy_kary hy_pre hst
    rw [(fkmNextAux_eq k n).2]
    by_cases hnf : isNecklaceFast y = true
    · simp only [hnf, ↓reduceIte]
      rw [isNecklaceFast_eq_decide, decide_eq_true_iff] at hnf
      exact ⟨mem_necklaces_iff.mpr ⟨hy_kary, hnf⟩, le_rfl, fun _ _ h ↦ h⟩
    · simp only [Bool.eq_false_iff.mpr hnf, Bool.false_eq_true, ↓reduceIte]
      rcases hst with h | ⟨iy, hiy, hlnk_iy, hy_lt, hfuel⟩
      · exact absurd h hnf
      · obtain ⟨py, hpy⟩ := Option.isSome_iff_exists.mp hy_pre
        rcases fkmStep_spec hn hy_kary hy_lt hpy with
          ⟨i, hi_lt, hlnk_i, hy'_kary, hdp', hy_lt_y', hmin', hst'⟩
        obtain rfl : i = iy := Option.some.inj (hlnk_i.symm.trans hlnk_iy)
        have hst'' : isNecklaceFast (fkmStep k n y) = true ∨
            ∃ i' < n, lastNonKIdx k (fkmStep k n y) = some i' ∧
              fkmStep k n y < List.replicate n k ∧ n - i' ≤ fuel :=
          hst'.elim Or.inl fun ⟨i', hi'_lt, hi_lt_i', hlnk', hy'_lt⟩ ↦
            Or.inr ⟨i', hi'_lt, hlnk', hy'_lt, by omega⟩
        rcases ih (fkmStep k n y) hy'_kary (by rw [hdp']; rfl) hst'' with
          ⟨hr_mem, hy'_le_r, hr_min⟩
        refine ⟨hr_mem, hy_lt_y'.le.trans hy'_le_r, fun γ hγ hle ↦ hr_min γ hγ (hmin' γ hγ ?_)⟩
        refine lt_of_le_of_ne hle fun heq ↦ ?_
        subst heq; rw [isNecklaceFast_eq_decide, decide_eq_true_iff] at hnf
        exact hnf (mem_necklaces_iff.mp hγ).2

/-- For any prenecklace `x ∈ karyStrings k n` (`x < List.replicate n k`), `fkmNext k n x` is the
lexicographically smallest necklace in `necklaces k n` strictly greater than `x`. -/
theorem fkmNext_smallest_gt_prenecklace {k n : ℕ} (hn : 0 < n) {x : List ℕ}
    (hx : x ∈ karyStrings k n) (hx_lt : x < List.replicate n k)
    (hpre : isPrenecklaceFast x = true) :
    let r := fkmNext k n x
    r ∈ necklaces k n ∧ x < r ∧ ∀ γ ∈ necklaces k n, x < γ → r ≤ γ := by
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (by rwa [isPrenecklaceFast_def] at hpre)
  rcases fkmStep_spec hn hx hx_lt hp with ⟨_, _, _, hx'_kary, hdp', hx_lt_x', hmin', hst'⟩
  have hst'' : isNecklaceFast (fkmStep k n x) = true ∨
      ∃ i' < n, lastNonKIdx k (fkmStep k n x) = some i' ∧
        fkmStep k n x < List.replicate n k ∧ n - i' ≤ n :=
    hst'.elim Or.inl fun ⟨i', hi'_lt, _, hlnk', hx'_lt⟩ ↦
      Or.inr ⟨i', hi'_lt, hlnk', hx'_lt, Nat.sub_le n i'⟩
  rcases fkmNextAux_spec hn n (fkmStep k n x) hx'_kary (by rw [hdp']; rfl) hst'' with
    ⟨hr_mem, hx'_le_r, hr_min⟩
  exact ⟨hr_mem, lt_of_lt_of_le hx_lt_x' hx'_le_r, fun γ hγ hlt ↦ hr_min γ hγ (hmin' γ hγ hlt)⟩

/-- For any prenecklace `x ∈ karyStrings k n` (`x < List.replicate n k`), checking
`isNecklaceFast x` and otherwise invoking `fkmNext k n x` yields the smallest necklace in
`necklaces k n` greater than or equal to `x`. -/
theorem fkmNext_smallest_ge_prenecklace {k n : ℕ} (hn : 0 < n) {x : List ℕ}
    (hx : x ∈ karyStrings k n) (hx_lt : x < List.replicate n k)
    (hpre : isPrenecklaceFast x = true) :
    let r := if isNecklaceFast x then x else fkmNext k n x
    r ∈ necklaces k n ∧ x ≤ r ∧ ∀ γ ∈ necklaces k n, x ≤ γ → r ≤ γ := by
  by_cases hnf : isNecklaceFast x = true
  · simp only [hnf, ↓reduceIte]
    rw [isNecklaceFast_eq_decide, decide_eq_true_iff] at hnf
    exact ⟨mem_necklaces_iff.mpr ⟨hx, hnf⟩, le_rfl, fun _ _ h ↦ h⟩
  · simp only [Bool.eq_false_iff.mpr hnf, Bool.false_eq_true, ↓reduceIte]
    rcases fkmNext_smallest_gt_prenecklace hn hx hx_lt hpre with ⟨hr_mem, hx_lt_r, hr_min⟩
    refine ⟨hr_mem, hx_lt_r.le, fun γ hγ hle ↦ hr_min γ hγ (lt_of_le_of_ne hle fun heq ↦ ?_)⟩
    subst heq; rw [isNecklaceFast_eq_decide, decide_eq_true_iff] at hnf
    exact hnf (mem_necklaces_iff.mp hγ).2

/-- Exact correctness of `fkmNext`: for `i + 1 < (necklaces k n).length`, `fkmNext k n` maps
`(necklaces k n)[i]` to its immediate successor `(necklaces k n)[i + 1]` in `necklaces k n`. -/
theorem fkmNext_eq_next_necklace {k n i : ℕ} (hn : 0 < n) (hi : i + 1 < (necklaces k n).length) :
    fkmNext k n (necklaces k n)[i] = (necklaces k n)[i + 1] := by
  set N := necklaces k n
  have hpw := pairwise_lt_necklaces k n
  have hmem_i : N[i] ∈ N := List.getElem_mem (by omega)
  have hmem_succ : N[i + 1] ∈ N := List.getElem_mem hi
  have hlt_succ : N[i] < N[i + 1] := pairwise_lt_getElem hpw (Nat.lt_succ_self i) hi
  have hsucc_le : N[i + 1] ≤ List.replicate n k := by
    have h1 := mem_karyStrings_iff.mp (mem_necklaces_iff.mp hmem_succ).1
    rw [← h1.1]; exact le_replicate_of_forall_le fun a ha ↦ (h1.2 a ha).2
  have hi_pre : isPrenecklaceFast N[i] = true :=
    isPrenecklaceFast_iff.mpr (isPrenecklace_iff.mpr ⟨(mem_necklaces_iff.mp hmem_i).2.ne_nil, [],
      by simpa using (mem_necklaces_iff.mp hmem_i).2⟩)
  rcases fkmNext_smallest_gt_prenecklace hn (mem_necklaces_iff.mp hmem_i).1
    (lt_of_lt_of_le hlt_succ hsucc_le) hi_pre with ⟨hr_mem, hlt_r, hr_min⟩
  exact le_antisymm (hr_min _ hmem_succ hlt_succ) (getElem_succ_le_of_lt hpw hi hr_mem hlt_r)

/-- Auxiliary computation of $\beta_2$ given a precomputed split index `idx = splitIdxFast s`,
avoiding recomputation when the caller also needs $|\mathbf{p}| = |\mathbf{s}.\mathrm{take}\;
\mathrm{idx}|$. -/
def beta2FastOfIdx (k n : ℕ) (s : List ℕ) (idx : ℕ) : List ℕ :=
  let p := s.take idx
  let q := s.drop idx
  if p = [] then s
  else if p ≠ List.replicate p.length k then fkmNext k n (q ++ p)
  else if q = List.replicate q.length 1 then List.replicate n 1
  else
    let per := (duvalPeriod? q).getD 1
    let x₁ := repeatToLen (q.take per) n
    if isNecklaceFast x₁ then x₁ else fkmNext k n x₁

theorem beta2FastOfIdx_def (k n : ℕ) (s : List ℕ) (idx : ℕ) :
    beta2FastOfIdx k n s idx =
      let p := s.take idx
      let q := s.drop idx
      if p = [] then s
      else if p ≠ List.replicate p.length k then fkmNext k n (q ++ p)
      else if q = List.replicate q.length 1 then List.replicate n 1
      else
        let per := (duvalPeriod? q).getD 1
        let x₁ := repeatToLen (q.take per) n
        if isNecklaceFast x₁ then x₁ else fkmNext k n x₁ := by rfl

/-- Quadratic-time, linear-space computation of $\beta_2$ for $\mathbf{s} \in \mathbf{S}_k(n)$
via Duval's algorithm, `splitIdxFast`, and FKM next-necklace search, independent of `necklaces`. -/
def beta2Fast (k n : ℕ) (s : List ℕ) : List ℕ :=
  beta2FastOfIdx k n s (splitIdxFast s)

theorem beta2Fast_def (k n : ℕ) (s : List ℕ) :
    beta2Fast k n s =
      let idx := splitIdxFast s
      let p := s.take idx
      let q := s.drop idx
      if p = [] then s
      else if p ≠ List.replicate p.length k then fkmNext k n (q ++ p)
      else if q = List.replicate q.length 1 then List.replicate n 1
      else
        let per := (duvalPeriod? q).getD 1
        let x₁ := repeatToLen (q.take per) n
        if isNecklaceFast x₁ then x₁ else fkmNext k n x₁ := by rfl

/-- Exact correctness of `beta2Fast`: for $1 < k$, $1 < n$, and $\mathbf{s} \in \mathbf{S}_k(n)$,
`beta2Fast k n s = beta2 k n s`. -/
theorem beta2Fast_eq_beta2 {k n : ℕ} (hk : 1 < k) (hn : 1 < n) {s : List ℕ}
    (hs : s ∈ karyStrings k n) : beta2Fast k n s = beta2 k n s := by
  have hslen : s.length = n := (mem_karyStrings_iff.mp hs).1
  have hs_ne : s ≠ [] := List.ne_nil_of_length_pos (by omega)
  set N := necklaces k n
  have hpw := pairwise_lt_necklaces k n
  have hgt := granddaddy_triple_of_replicate_one hk hn
  have h1_kary : List.replicate n 1 ∈ karyStrings k n := mem_karyStrings_iff.mpr
    ⟨List.length_replicate, fun a ha ↦ by rw [List.eq_of_mem_replicate ha]; omega⟩
  rcases beta1_beta2_beta3_spec hk hn h1_kary with ⟨h1_idx, h1_b1, h1_b2, _, _, _⟩
  have hN_pos : 0 < N.length := Nat.zero_lt_of_lt h1_idx
  have hN_last : N[N.length - 1]'(Nat.sub_lt hN_pos Nat.one_pos) = List.replicate n k := by
    rw [← getElem_congr_idx N hgt.2.2.1 h1_idx, ← h1_b1, hgt.2.2.2.1]
  have hN_zero : N[0]'hN_pos = List.replicate n 1 := by
    have hmod : (granddaddyTripleIdx k n (List.replicate n 1) + 1) % N.length = 0 := by
      rw [hgt.2.2.1, show N.length - 1 + 1 = N.length by omega, Nat.mod_self]
    rw [← getElem_congr_idx N hmod (Nat.mod_lt _ hN_pos), ← h1_b2, hgt.2.2.2.2.1]
  rw [beta2Fast_def, splitIdxFast_eq_splitIdx]; dsimp only; rw [← splitP_def, ← splitQ_def]
  set p := splitP s; set q := splitQ s
  have hq_ne : q ≠ [] := splitQ_ne_nil hs_ne
  have hpq_len : p.length + q.length = n := by rw [length_splitP_add_length_splitQ, hslen]
  have hqp_mem : q ++ p ∈ N := by
    rw [splitQ_append_splitP_eq_rotate s]
    exact mem_necklaces_iff.mpr ⟨rotate_mem_karyStrings hs _,
      (splitQ_append_splitP_eq_rotate s) ▸ isNecklace_splitQ_append_splitP hs_ne⟩
  by_cases hp0 : p = []
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hp0 h]
    exact (beta2_eq_self_of_isNecklace hk hn hs ((splitP_eq_nil_iff hs_ne).mp hp0)).symm
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp0]
  by_cases hp_ne_rep : p ≠ List.replicate p.length k
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hp_ne_rep h]
    rcases List.mem_iff_getElem.mp hqp_mem with ⟨i₀, hi₀, hNi₀⟩
    have hqp_kary := (mem_necklaces_iff.mp hqp_mem).1
    have hqp_len : (q ++ p).length = n := (mem_karyStrings_iff.mp hqp_kary).1
    have hqp_lt_k : q ++ p < List.replicate n k := lt_of_le_of_ne
      (hqp_len ▸ le_replicate_of_forall_le fun a ha ↦ ((mem_karyStrings_iff.mp hqp_kary).2 a ha).2)
      fun heq ↦ hp_ne_rep <| by
        have hdrop := congrArg (List.drop q.length) heq
        rw [List.drop_left, List.drop_replicate, show n - q.length = p.length by omega] at hdrop
        exact hdrop
    have hi₀_succ : i₀ + 1 < N.length := by
      by_contra hge
      have hlt_k : N[i₀] < List.replicate n k := hNi₀ ▸ hqp_lt_k
      rw [getElem_congr_idx N (by omega : i₀ = N.length - 1) hi₀, hN_last] at hlt_k
      exact lt_irrefl _ hlt_k
    have htake_qp : (q ++ p).take (n - p.length) = q := by
      rw [show n - p.length = q.length by omega, List.take_left]
    rcases isNecklace_replace_suffix_replicate (m := p.length)
      hqp_kary (mem_necklaces_iff.mp hqp_mem).2 (by omega) with ⟨hδ_kary, hδ_neck, hqp_le_δ⟩
    rw [htake_qp] at hδ_kary hδ_neck hqp_le_δ
    have hsucc_le_δ : N[i₀ + 1] ≤ q ++ List.replicate p.length k :=
      getElem_succ_le_of_lt hpw hi₀_succ (mem_necklaces_iff.mpr ⟨hδ_kary, hδ_neck⟩)
        (hNi₀.symm ▸ lt_of_le_of_ne hqp_le_δ fun heq ↦ hp_ne_rep (List.append_cancel_left heq))
    have hq_succ : q <+: N[i₀ + 1] := List.isPrefix_of_le_of_le_of_isPrefix
      ((List.le_of_isPrefix (List.prefix_append q p)).trans
        (hNi₀ ▸ (pairwise_lt_getElem hpw (Nat.lt_succ_self i₀) hi₀_succ).le))
      hsucc_le_δ (List.prefix_append q _)
    have hidx_eq : granddaddyTripleIdx k n s = i₀ := by
      rw [granddaddyTripleIdx_eq_iff hk hn hs]
      refine ⟨hi₀, ?_, ?_⟩
      · rw [getD_eq_getElem N [] hi₀, hNi₀]; exact List.suffix_append _ _
      · rw [Nat.mod_eq_of_lt hi₀_succ, getD_eq_getElem N [] hi₀_succ]; exact hq_succ
    rcases beta1_beta2_beta3_spec hk hn hs with ⟨_, _, hb2, _, _, _⟩
    rw [hb2, getElem_congr_idx N (by rw [hidx_eq, Nat.mod_eq_of_lt hi₀_succ]) (Nat.mod_lt _ hN_pos),
      ← hNi₀]
    exact fkmNext_eq_next_necklace (by omega) hi₀_succ
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp_ne_rep]
  have hp_rep : p = List.replicate p.length k := not_not.mp hp_ne_rep
  by_cases hq_rep : q = List.replicate q.length 1
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hq_rep h]
    have hidx_last : granddaddyTripleIdx k n s = N.length - 1 := by
      rw [granddaddyTripleIdx_eq_iff hk hn hs]
      refine ⟨Nat.sub_lt hN_pos Nat.one_pos, ?_, ?_⟩
      · change p <:+ N.getD (N.length - 1) []
        rw [getD_eq_getElem N [] (Nat.sub_lt hN_pos Nat.one_pos), hN_last, hp_rep]
        conv_rhs => rw [show n = q.length + p.length by omega, List.replicate_add]
        exact List.suffix_append _ _
      · have hmod : (N.length - 1 + 1) % N.length = 0 := by
          rw [show N.length - 1 + 1 = N.length by omega, Nat.mod_self]
        change q <+: N.getD ((N.length - 1 + 1) % N.length) []
        rw [hmod, getD_eq_getElem N [] hN_pos, hN_zero, hq_rep]
        conv_rhs => rw [show n = q.length + p.length by omega, List.replicate_add]
        exact List.prefix_append _ _
    rcases beta1_beta2_beta3_spec hk hn hs with ⟨_, _, hb2, _, _, _⟩
    have hmod : (granddaddyTripleIdx k n s + 1) % N.length = 0 := by
      rw [hidx_last, show N.length - 1 + 1 = N.length by omega, Nat.mod_self]
    rw [hb2, getElem_congr_idx N hmod (Nat.mod_lt _ hN_pos), hN_zero]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hq_rep]
  have hq_pre : IsPrenecklace q :=
    isPrenecklace_iff.mpr ⟨hq_ne, p, isNecklace_splitQ_append_splitP hs_ne⟩
  obtain ⟨per, hdp_q⟩ := Option.isSome_iff_exists.mp
    (by rw [← isPrenecklaceFast_def]; exact isPrenecklaceFast_iff.mpr hq_pre)
  simp only [hdp_q, Option.getD_some]
  rcases duvalPeriod?_eq_some_spec hdp_q with ⟨hper1, hper_q, _, _⟩
  set t := q.take per; set x₁ := repeatToLen t n
  have ht_len : t.length = per := List.length_take_of_le hper_q
  have ht_ne : t ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hq_sym : ∀ a ∈ q, 1 ≤ a ∧ a ≤ k := fun a ha ↦ (mem_karyStrings_iff.mp hs).2 a
    (by rw [← splitP_append_splitQ s]; exact List.mem_append_right _ ha)
  have hx₁_kary : x₁ ∈ karyStrings k n :=
    repeatToLen_mem_karyStrings ht_ne fun a ha ↦ hq_sym a (List.mem_of_mem_take ha)
  have hx₁_len : x₁.length = n := length_repeatToLen ht_ne n
  have hx₁_take : x₁.take per = t := by rw [← ht_len]; exact take_repeatToLen ht_ne (by omega)
  have hdp_x₁ : duvalPeriod? x₁ = some per := duvalPeriod?_eq_some_iff.mpr
    ⟨hper1, by omega, hx₁_take.symm ▸ (duvalPeriod?_eq_some_spec hdp_q).2.2.1, fun j hj ↦ by
      simpa [x₁, ht_len] using getElem_add_repeatToLen ht_ne n (by rw [hx₁_len, ht_len]; omega)⟩
  have hx₁_lt : x₁ < List.replicate n k := lt_of_le_of_ne
    (hx₁_len ▸ le_replicate_of_forall_le fun a ha ↦ ((mem_karyStrings_iff.mp hx₁_kary).2 a ha).2)
    fun heq ↦ hp0 <| (splitP_eq_nil_iff hs_ne).mpr <| by
      have hq_k : q = List.replicate q.length k := by
        apply List.ext_getElem (by simp); intro j hj _
        rw [List.getElem_replicate]
        have hj_x : j < x₁.length := by rw [hx₁_len]; omega
        have hmod_x := congrArg (fun l : List ℕ ↦ l[j]?) heq
        rw [List.getElem?_eq_getElem hj_x, List.getElem?_eq_getElem (by simp; omega),
          Option.some.injEq, List.getElem_replicate] at hmod_x
        have hxj : x₁[j]'hj_x = (q.take per)[j % per]'(by
            rw [List.length_take_of_le hper_q]; exact Nat.mod_lt _ hper1) := by
          rw [getElem_repeatToLen ht_ne hj_x]; exact getElem_congr_idx t (by rw [ht_len]) _
        rw [getElem_eq_take_mod_of_duvalPeriod? hdp_q hj, ← hxj, hmod_x]
      have hs_k : s = List.replicate n k := by
        rw [← splitP_append_splitQ s]; change p ++ q = List.replicate n k
        rw [hp_rep, hq_k, ← List.replicate_add, hpq_len]
      exact hs_k ▸ isNecklace_replicate (by omega) k
  set β' := if isNecklaceFast x₁ then x₁ else fkmNext k n x₁
  rcases fkmNext_smallest_ge_prenecklace (by omega) hx₁_kary hx₁_lt
    (by rw [isPrenecklaceFast_def, hdp_x₁]; rfl) with ⟨hβ'_mem, hx₁_le_β', hβ'_min⟩
  have hb2_mem : beta2 k n s ∈ N := beta2_mem_necklaces hk hn hs
  have hb2_kary := (mem_necklaces_iff.mp hb2_mem).1
  have hb2_len : (beta2 k n s).length = n := (mem_karyStrings_iff.mp hb2_kary).1
  have hq_b2 : q <+: beta2 k n s := splitQ_isPrefix_beta2 hk hn hs
  have hβ'_le_b2 : β' ≤ beta2 k n s := hβ'_min _ hb2_mem
    (repeatToLen_le_of_isNecklace hdp_q (by omega) hb2_len (mem_necklaces_iff.mp hb2_mem).2 hq_b2)
  have hβ'_le_qp : β' ≤ q ++ p := hβ'_min _ hqp_mem
    (repeatToLen_le_of_isNecklace hdp_q (by omega) (by simp; omega)
      (mem_necklaces_iff.mp hqp_mem).2 (List.prefix_append q p))
  have hq_x₁ : q <+: x₁ := List.prefix_iff_getElem?.mpr fun j hj ↦ by
    have hj_x : j < x₁.length := by rw [hx₁_len]; omega
    rw [List.getElem?_eq_getElem hj_x, Option.some.injEq, getElem_repeatToLen ht_ne hj_x]
    simpa [t, ht_len] using (getElem_eq_take_mod_of_duvalPeriod? hdp_q hj).symm
  have hq_β' : q <+: β' := List.isPrefix_of_le_of_le_of_isPrefix
    ((List.le_of_isPrefix hq_x₁).trans hx₁_le_β') hβ'_le_qp (List.prefix_append q p)
  rcases beta1_beta2_beta3_spec hk hn hs with ⟨hidx, hb1, hb2, _, hp_b1, _⟩
  set idx := granddaddyTripleIdx k n s
  have hidx_N : idx < N.length := hidx
  have hmod_ne0 : (idx + 1) % N.length ≠ 0 := fun h0 ↦ hq_rep <| by
    have hb2_zero : beta2 k n s = List.replicate n 1 :=
      hb2.trans ((getElem_congr_idx N h0 (Nat.mod_lt _ hN_pos)).trans hN_zero)
    rw [hb2_zero] at hq_b2
    conv_lhs => rw [eq_take_of_isPrefix hq_b2, List.take_replicate, min_eq_left (by omega)]
  have hidx_succ : idx + 1 < N.length := by
    by_contra hge; exact hmod_ne0 (by rw [show idx + 1 = N.length by omega, Nat.mod_self])
  have hb2_eq : beta2 k n s = N[idx + 1]'hidx_succ :=
    hb2.trans (getElem_congr_idx N (Nat.mod_eq_of_lt hidx_succ) (Nat.mod_lt _ hN_pos))
  have hb2_le_β' : beta2 k n s ≤ β' := by
    by_contra hβ'_lt_b2; push Not at hβ'_lt_b2
    rcases List.mem_iff_getElem.mp hβ'_mem with ⟨j', hj', hNj'⟩
    have hNj'' : N[j'] = β' := hNj'
    have hj'_lt : j' < idx + 1 := by
      by_contra hj'_ge; push Not at hj'_ge
      rcases eq_or_lt_of_le hj'_ge with rfl | hgt
      · exact (hNj'' ▸ hb2_eq ▸ hβ'_lt_b2).ne rfl
      · exact not_lt_of_gt (pairwise_lt_getElem hpw hgt hj') (hNj''.symm ▸ hb2_eq ▸ hβ'_lt_b2)
    have hβ'_le_b1 : β' ≤ beta1 k n s := by
      rw [← hNj'', hb1]
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj'_lt) with hlt' | rfl
      · exact (pairwise_lt_getElem hpw hlt' hidx).le
      · exact le_rfl
    have hb1_len : (beta1 k n s).length = n :=
      (mem_karyStrings_iff.mp (mem_necklaces_iff.mp (beta1_mem_necklaces hk hn hs)).1).1
    have hβ'_len : β'.length = n :=
      (mem_karyStrings_iff.mp (mem_necklaces_iff.mp hβ'_mem).1).1
    have hb1_lt_b2 : beta1 k n s < beta2 k n s := by
      rw [hb1, hb2_eq]; exact pairwise_lt_getElem hpw (Nat.lt_succ_self idx) hidx_succ
    have htake_eq : (beta1 k n s).take q.length = q := le_antisymm
      (by simpa [← eq_take_of_isPrefix hq_b2] using
        take_le_take_of_le hb1_lt_b2.le q.length (by omega) (by omega))
      (by simpa [← eq_take_of_isPrefix hq_β'] using
        take_le_take_of_le hβ'_le_b1 q.length (by omega) (by omega))
    have hp_b1' : p <:+ beta1 k n s := hp_b1
    have hb1_eq : beta1 k n s = q ++ List.replicate (n - q.length) k := by
      rw [← List.take_append_drop q.length (beta1 k n s), htake_eq]
      have hdrop : (beta1 k n s).drop q.length = p := by
        rw [show q.length = (beta1 k n s).length - p.length by omega, ← eq_drop_of_isSuffix hp_b1']
      rw [hdrop, hp_rep]; congr 2; omega
    exact not_isPrefix_of_lt_append_replicate hb2_kary (hb1_eq ▸ hb1_lt_b2) hq_b2
  exact le_antisymm hβ'_le_b2 hb2_le_β'

private theorem length_fkmStep {k n : ℕ} {x : List ℕ} (hx : x.length = n) :
    (fkmStep k n x).length = n := by
  rw [fkmStep_def]
  cases lastNonKIdx k x with
  | none => exact hx
  | some _ => exact length_repeatToLen (List.append_ne_nil_of_right_ne_nil _ (by simp)) n

/-- Exact step counter for `fkmNextAux`, counting `isNecklaceFast` (`duvalLoopSteps + 1`) and
`fkmStep` (`x.length + 2 * n`) operations per iteration. -/
def fkmNextAuxSteps (k n : ℕ) : ℕ → List ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, x =>
    duvalLoopSteps x 1 1 + 1 +
      if isNecklaceFast x then 0
      else x.length + 2 * n + fkmNextAuxSteps k n fuel (fkmStep k n x)

theorem fkmNextAuxSteps_eq (k n : ℕ) :
    (∀ x, fkmNextAuxSteps k n 0 x = 0) ∧ ∀ fuel x,
      fkmNextAuxSteps k n (fuel + 1) x =
        duvalLoopSteps x 1 1 + 1 +
          if isNecklaceFast x then 0
          else x.length + 2 * n + fkmNextAuxSteps k n fuel (fkmStep k n x) :=
  ⟨fun _ ↦ rfl, fun _ _ ↦ rfl⟩

theorem fkmNextAuxSteps_le {k n : ℕ} :
    ∀ fuel (y : List ℕ), y.length = n → fkmNextAuxSteps k n fuel y ≤ fuel * (4 * n + 1) := by
  intro fuel; induction fuel with
  | zero => intro y _; simp [fkmNextAuxSteps]
  | succ fuel ih =>
    intro y hy
    rw [(fkmNextAuxSteps_eq k n).2, Nat.add_mul, Nat.one_mul]
    have hduv : duvalLoopSteps y 1 1 ≤ n := by
      simpa [hy] using (duvalLoopSteps_le y 1 1).trans (Nat.sub_le y.length 1)
    split_ifs
    · omega
    · have hih := ih (fkmStep k n y) (length_fkmStep hy); omega

/-- Quadratic time step bound for `beta2Fast` on length-`n` words. -/
def stepsBeta2Fast (n : ℕ) : ℕ := stepsSplitIdxFast n + 7 * n + (3 * n + n * (4 * n + 1))

theorem stepsBeta2Fast_def (n : ℕ) :
    stepsBeta2Fast n = stepsSplitIdxFast n + 7 * n + (3 * n + n * (4 * n + 1)) := by rfl

theorem stepsBeta2Fast_le (n : ℕ) : stepsBeta2Fast n ≤ 17 * n ^ 2 := by
  rw [stepsBeta2Fast_def, stepsSplitIdxFast_def]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have : n ≤ n ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_self n
    nlinarith

theorem steps_beta2Fast_subroutines_le {k n : ℕ} {s y : List ℕ} (hs : s.length = n)
    (hy : y.length = n) :
    splitIdxAuxSteps s 0 + duvalLoopSteps (splitQFast s) 1 1 +
      fkmNextAuxSteps k n n (fkmStep k n y) ≤ stepsBeta2Fast n := by
  have h1 : splitIdxAuxSteps s 0 ≤ stepsSplitIdxFast n := hs ▸ splitIdxAuxSteps_zero_le s
  have h2 : duvalLoopSteps (splitQFast s) 1 1 ≤ n := by
    refine (duvalLoopSteps_le _ 1 1).trans ?_
    rw [splitQFast_def, List.length_drop, hs]; omega
  have h3 := fkmNextAuxSteps_le (k := k) n (fkmStep k n y) (length_fkmStep hy)
  rw [stepsBeta2Fast_def]; omega

/-- Exact instrumented step counter mirroring `beta2Fast k n s`. -/
def beta2FastSteps (k n : ℕ) (s : List ℕ) : ℕ :=
  let idx := splitIdxFast s
  let p := s.take idx
  let q := s.drop idx
  splitIdxAuxSteps s 0 + 2 * n +
    if p = [] then 0
    else if p ≠ List.replicate p.length k then (q ++ p).length + 2 * n +
      fkmNextAuxSteps k n n (fkmStep k n (q ++ p))
    else if q = List.replicate q.length 1 then n
    else
      let per := (duvalPeriod? q).getD 1
      let x₁ := repeatToLen (q.take per) n
      duvalLoopSteps q 1 1 + 1 + n + duvalLoopSteps x₁ 1 1 + 1 +
        if isNecklaceFast x₁ then 0 else x₁.length + 2 * n + fkmNextAuxSteps k n n (fkmStep k n x₁)

/-- Coupled step bound for `beta2Fast`: for any length-`n` word `s`,
`beta2FastSteps k n s ≤ stepsBeta2Fast n`. -/
theorem beta2FastSteps_le_stepsBeta2Fast (k n : ℕ) {s : List ℕ} (hs : s.length = n) :
    beta2FastSteps k n s ≤ stepsBeta2Fast n := by
  unfold beta2FastSteps
  dsimp only
  set idx := splitIdxFast s
  set p := s.take idx
  set q := s.drop idx
  have hsplit : splitIdxAuxSteps s 0 ≤ stepsSplitIdxFast n := hs ▸ splitIdxAuxSteps_zero_le s
  have hidx_le : idx ≤ n := by
    by_cases hs0 : s = []
    · subst hs0; simp [idx, splitIdxFast_def, splitIdxAux_eq]
    · rw [← hs]; exact (splitIdxFast_eq_splitIdx s ▸ splitIdx_lt_length hs0).le
  have hpq : p.length + q.length = n := by
    simp only [p, q, List.length_take, List.length_drop, hs, min_eq_left hidx_le]
    exact Nat.add_sub_of_le hidx_le
  split_ifs with hp0 hp_rep hq_rep hneck
  · rw [stepsBeta2Fast_def]; omega
  · have hlen_qp : (q ++ p).length = n := by rw [List.length_append]; omega
    have hfkm := fkmNextAuxSteps_le (k := k) n (fkmStep k n (q ++ p)) (length_fkmStep hlen_qp)
    rw [stepsBeta2Fast_def, hlen_qp]
    omega
  · rw [stepsBeta2Fast_def]; omega
  · have hn_pos : 1 ≤ n := by have := List.length_pos_of_ne_nil hp0; omega
    have hq_le : q.length ≤ n := by omega
    have hduv_q : duvalLoopSteps q 1 1 ≤ n := (duvalLoopSteps_le q 1 1).trans (by omega)
    set per := (duvalPeriod? q).getD 1
    set x₁ := repeatToLen (q.take per) n
    have hx₁_le : x₁.length ≤ n := by
      by_cases hnil : q.take per = []
      · simp [x₁, repeatToLen_def, hnil]
      · simp [x₁, length_repeatToLen hnil]
    have hduv_x1 : duvalLoopSteps x₁ 1 1 ≤ n := (duvalLoopSteps_le x₁ 1 1).trans (by omega)
    rw [stepsBeta2Fast_def]; omega
  · have hn_pos : 1 ≤ n := by have := List.length_pos_of_ne_nil hp0; omega
    have hq_le : q.length ≤ n := by omega
    have hduv_q : duvalLoopSteps q 1 1 ≤ n := (duvalLoopSteps_le q 1 1).trans (by omega)
    set per := (duvalPeriod? q).getD 1
    set x₁ := repeatToLen (q.take per) n
    have hq_ne : q ≠ [] := fun hq0 ↦ hq_rep (by simp [hq0])
    have hper_pos : 0 < per := by
      cases hdp : duvalPeriod? q with
      | none => simp [per, hdp]
      | some v =>
        have hv := (duvalPeriod?_eq_some_spec hdp).1
        simp [per, hdp]; omega
    have hne_nil : q.take per ≠ [] := by
      intro hnil
      rw [List.take_eq_nil_iff] at hnil
      rcases hnil with hper0 | hq0
      · omega
      · exact hq_ne hq0
    have hx₁_len : x₁.length = n := length_repeatToLen hne_nil n
    have hduv_x1 : duvalLoopSteps x₁ 1 1 ≤ n := (duvalLoopSteps_le x₁ 1 1).trans (by omega)
    have hfkm := fkmNextAuxSteps_le (k := k) n (fkmStep k n x₁) (length_fkmStep hx₁_len)
    rw [stepsBeta2Fast_def, hx₁_len]; omega

/-- Quadratic step bound for `beta2Fast`: `beta2FastSteps k n s ≤ 17 * n ^ 2` for every
length-`n` word `s`. -/
theorem beta2FastSteps_le (k n : ℕ) {s : List ℕ} (hs : s.length = n) :
    beta2FastSteps k n s ≤ 17 * n ^ 2 :=
  (beta2FastSteps_le_stepsBeta2Fast k n hs).trans (stepsBeta2Fast_le n)

/-- Linear workspace bound for `beta2Fast` on length-`n` words. -/
def spaceBeta2Fast (n : ℕ) : ℕ := spaceSplitIdxFast n + 4 * n

theorem spaceBeta2Fast_def (n : ℕ) : spaceBeta2Fast n = spaceSplitIdxFast n + 4 * n := by rfl

theorem spaceBeta2Fast_le (n : ℕ) : spaceBeta2Fast n ≤ 6 * n + 2 := by
  rw [spaceBeta2Fast_def, spaceSplitIdxFast_def, spaceIsNecklaceFast_def]; omega

end Papers.arxiv_2603_11934
