module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Bathie, Paul Huber, Guillaume
   Lagarde, Akka Zemmari, "The k-bit Sensitivity of LZ77", arXiv:2602.19649,
   https://arxiv.org/abs/2602.19649. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_19649.JumpFunction

import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Infix
import Mathlib.Tactic.Linarith

/-!
# Section 3.1 (Part 2): Proposition 6 and Theorem 1 (General Upper Bound)

This module completes Section 3.1 (`\label{sec:lz77-sensitivity}`, `main.tex:603-887`) of
Bathie, Huber, Lagarde, and Zemmari (`arXiv:2602.19649`), proving Proposition 6
(`\label{prop:interval-bound}`, `main.tex:603-614`), Theorem 1 (`\label{thm:upper-general}`,
`main.tex:157-163`), and the single-edit factor-2 upper bound (`main.tex:155`).

## Main results

- `prop_interval_bound`: Proposition 6 (`\label{prop:interval-bound}`, `main.tex:603-614`).
- `sum_phraseStartsIn_sub_three_le`: master excess sum bound
  $\sum_j \max(0, s_j - 3) \le 4 \Delta(w, w')$.
- `thm_upper_general`: Theorem 1 (`\label{thm:upper-general}`, `main.tex:157-163`),
  $C_{\mathrm{LZ77}}(w') \le 3 C_{\mathrm{LZ77}}(w) + 4 k$ for all $w' \in B(w, k)$.
- `lz77Complexity_le_two_mul_of_hammingDist_le_one`: sharp single-edit bound
  $C_{\mathrm{LZ77}}(w') \le 2 C_{\mathrm{LZ77}}(w)$ for $w' \in B(w, 1)$ (`main.tex:155`).
-/

public section

namespace Papers.arxiv_2602_19649

section GeneralUpper

private theorem sum_filter_length_le_edits {α : Type*} (edits : List ℕ)
    (ws : List (List α)) (hne : ∀ u ∈ ws, u ≠ []) :
    (∑ j ∈ Finset.range ws.length,
      (edits.filter fun p ↦ phraseStart ws j ≤ p ∧ p ≤ phraseEnd ws j).length) ≤
      edits.length := by
  induction edits with
  | nil => simp
  | cons e es ih =>
    have hsplit : ∀ j, ((e :: es).filter fun p ↦ phraseStart ws j ≤ p ∧ p ≤ phraseEnd ws j).length =
        (if phraseStart ws j ≤ e ∧ e ≤ phraseEnd ws j then 1 else 0) +
          (es.filter fun p ↦ phraseStart ws j ≤ p ∧ p ≤ phraseEnd ws j).length := by
      intro j
      rw [List.filter_cons]
      by_cases h : phraseStart ws j ≤ e ∧ e ≤ phraseEnd ws j <;> simp [h, Nat.add_comm]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hone : (∑ j ∈ Finset.range ws.length,
        if phraseStart ws j ≤ e ∧ e ≤ phraseEnd ws j then 1 else 0) ≤ 1 := by
      rw [Finset.sum_boole, Nat.cast_id]
      refine Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_range] at hj₁ hj₂
      by_contra hne_j
      rcases lt_or_gt_of_ne hne_j with hlt | hgt
      · have h1 := phraseEnd_add_one hne hj₁.1
        have h2 : phraseStart ws (j₁ + 1) ≤ phraseStart ws j₂ := phraseStart_mono hlt
        omega
      · have h1 := phraseEnd_add_one hne hj₂.1
        have h2 : phraseStart ws (j₂ + 1) ≤ phraseStart ws j₁ := phraseStart_mono hgt
        omega
    simp only [List.length_cons]
    omega

variable {α : Type*} [DecidableEq α]

/-- If `subword w' (phraseStart (lz77Parse w') i₁) P` already occurs in the prefix before phrase
`i₁`, then any later phrase `i₂ > i₁` of `lz77Parse w'` starts at or after `P + 1`. -/
theorem next_phraseStart_ge_of_isInfix {w' : List α} {i₁ i₂ P : ℕ}
    (hi : i₁ < i₂) (hi₂ : i₂ < lz77Complexity w')
    (hinf : subword w' (phraseStart (lz77Parse w') i₁) P <:+:
      w'.take (phraseStart (lz77Parse w') i₁)) :
    P + 1 ≤ phraseStart (lz77Parse w') i₂ := by
  have hi₂_len : i₂ < (lz77Parse w').length := hi₂
  have hi₁ : i₁ < (lz77Parse w').length := lt_of_lt_of_le hi hi₂_len.le
  have hmono : phraseStart (lz77Parse w') (i₁ + 1) ≤ phraseStart (lz77Parse w') i₂ :=
    phraseStart_mono hi
  by_contra hlt
  push Not at hlt
  have hP : phraseStart (lz77Parse w') (i₁ + 1) ≤ P := by omega
  have hsub : subword w' (phraseStart (lz77Parse w') i₁) (phraseStart (lz77Parse w') (i₁ + 1)) <:+:
      w'.take (phraseStart (lz77Parse w') i₁) :=
    (subword_isInfix_subword le_rfl hP).trans hinf
  have hword_eq : (lz77Parse w')[i₁]'hi₁ =
      subword w' (phraseStart (lz77Parse w') i₁) (phraseStart (lz77Parse w') (i₁ + 1)) := by
    rw [← subword_phraseStart_succ hi₁, flatten_lz77Parse]
  rw [← hword_eq] at hsub
  have hex : ∀ k (h : List α) (ws : List (List α)),
      IsLZ77Exhaustive h ws → (hk : k + 1 < ws.length) →
      ¬ (ws[k]'(by omega) <:+: h ++ (ws.take k).flatten) := by
    intro k h ws hex hk
    induction k generalizing h ws with
    | zero =>
      rcases ws with _ | ⟨u, _ | ⟨v, rest⟩⟩
      · simp at hk
      · simp at hk
      · rw [isLZ77Exhaustive_cons] at hex
        simpa using hex.1 (by simp)
    | succ k ih =>
      rcases ws with _ | ⟨u, rest⟩
      · simp at hk
      · rw [isLZ77Exhaustive_cons] at hex
        have hrec := ih (h ++ u) rest hex.2 (by simp at hk; omega)
        simpa [List.take_succ_cons, List.flatten_cons, List.append_assoc] using hrec
  have hnot := hex i₁ [] (lz77Parse w') (isLZ77Exhaustive_lz77Parse w') (by omega)
  have htake_eq : ((lz77Parse w').take i₁).flatten =
      w'.take (phraseStart (lz77Parse w') i₁) := by
    have hfl : w' = ((lz77Parse w').take i₁).flatten ++ ((lz77Parse w').drop i₁).flatten :=
      (flatten_lz77Parse w').symm.trans (by rw [← List.flatten_append, List.take_append_drop])
    have hlen : ((lz77Parse w').take i₁).flatten.length = phraseStart (lz77Parse w') i₁ :=
      length_flatten_take_eq_phraseStart (lz77Parse w') i₁
    rw [← hlen]
    conv_rhs => arg 2; rw [hfl]
    rw [List.take_left]
  rw [List.nil_append, htake_eq] at hnot
  exact hnot hsub

/-- Sub-interval bound (Case 1 of Proposition 6, `main.tex:801-846`): if `[L, R)` contains no
positions from `edits` and `subword w L R` occurs in `w.take L`, then
`phraseStartsIn w' L R ≤ 3 + jumpDepth w w' edits L - jumpDepth w w' edits R`. -/
theorem phraseStartsIn_le_of_clean_prefix {w w' : List α} {edits : List ℕ}
    (hlen : w'.length = w.length) (hsorted : edits.Pairwise (· < ·))
    (_hbound : ∀ p ∈ edits, p < w.length)
    (hcover : mismatchPositions w w' ⊆ edits.toFinset)
    {L R : ℕ} (hLR : L ≤ R) (hR : R < w.length)
    (hclean : ∀ p ∈ edits, p < L ∨ R ≤ p)
    (hoccur : subword w L R <:+: w.take L) :
    phraseStartsIn w' L R ≤
      3 + jumpDepth w w' edits L - jumpDepth w w' edits R := by
  have hanti := jumpDepth_anti w w' hsorted hLR
  set s := phraseStartsIn w' L R
  by_cases hs3 : s ≤ 3
  · omega
  · push Not at hs3
    let S := (Finset.range (lz77Complexity w')).filter fun i ↦
      L ≤ phraseStart (lz77Parse w') i ∧ phraseStart (lz77Parse w') i ≤ R
    have hScard : S.card = s := rfl
    let idx := S.sort (· ≤ ·)
    have hidx_len : idx.length = s := by rw [Finset.length_sort, hScard]
    have hidx_strict : idx.Pairwise (· < ·) := by
      rw [List.pairwise_iff_getElem]
      intro a b ha hb hab
      have hle : idx[a] ≤ idx[b] :=
        List.pairwise_iff_getElem.mp (S.pairwise_sort (· ≤ ·)) a b ha hb hab
      have hne_ab : a ≠ b := ne_of_lt hab
      have hne : idx[a] ≠ idx[b] := fun heq ↦
        hne_ab (Fin.ext_iff.mp ((List.nodup_iff_injective_getElem.mp (S.sort_nodup (· ≤ ·)))
          (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) heq))
      omega
    have hidx_mem : ∀ c (hc : c < s), idx[c]'(hidx_len ▸ hc) ∈ S := fun c hc ↦
      (S.mem_sort (· ≤ ·)).mp (List.getElem_mem (hidx_len ▸ hc))
    let q : ℕ → ℕ := fun c ↦
      if hc : c < s then phraseStart (lz77Parse w') (idx[c]'(hidx_len ▸ hc)) else 0
    have hq_mem : ∀ c (hc : c < s), L ≤ q c ∧ q c ≤ R := by
      intro c hc
      simp only [q, hc, ↓reduceDIte]
      exact (Finset.mem_filter.mp (hidx_mem c hc)).2
    have hq_step : ∀ c (hc : c + 1 < s) (P : ℕ),
        subword w' (q c) P <:+: w'.take L → P + 1 ≤ q (c + 1) := by
      intro c hc P hinf
      have hc0 : c < s := by omega
      simp only [q, hc0, hc, ↓reduceDIte] at hinf ⊢
      have hi1_mem := Finset.mem_filter.mp (hidx_mem c hc0)
      have hi2_mem := Finset.mem_filter.mp (hidx_mem (c + 1) hc)
      have hi_lt : idx[c]'(hidx_len ▸ hc0) < idx[c + 1]'(hidx_len ▸ hc) :=
        List.pairwise_iff_getElem.mp hidx_strict c (c + 1) (hidx_len ▸ hc0) (hidx_len ▸ hc)
          (by omega)
      have htake_sub : w'.take L <+:
          w'.take (phraseStart (lz77Parse w') (idx[c]'(hidx_len ▸ hc0))) :=
        List.take_prefix_take_left hi1_mem.2.1
      exact next_phraseStart_ge_of_isInfix hi_lt (Finset.mem_range.mp hi2_mem.1)
        (hinf.trans htake_sub.isInfix)
    obtain ⟨x, y, hxy, hy_take, hsub_xy⟩ := exists_subword_of_isInfix hoccur
    have hyL : y ≤ L := le_trans hy_take (List.length_take_le L w)
    have hy_len : y ≤ w.length := (hyL.trans hLR).trans hR.le
    have hsub_xy_w : subword w x y = subword w L R := by
      rw [← subword_take_eq hyL, hsub_xy]
    have hlen_xy : y - x = R - L := by
      have h1 := congrArg List.length hsub_xy_w
      rw [length_subword hy_len, length_subword hR.le] at h1
      exact h1
    have hw'_LR : subword w' L R = subword w x y := by
      rw [hsub_xy_w]
      refine subword_eq_of_disjoint_mismatchPositions hlen hR.le fun i hi ↦ ?_
      exact hclean i (List.mem_toFinset.mp (hcover hi))
    have hsub_shift : ∀ a b, x ≤ a → b ≤ y →
        subword w' (L + (a - x)) (L + (b - x)) = subword w a b := by
      intro a b hxa hby
      by_cases hab : a ≤ b
      · have h1 : subword w' (L + (a - x)) (L + (b - x)) =
            subword (subword w' L R) (a - x) (b - x) := by
          apply List.ext_getElem
          · rw [length_subword (by omega),
              length_subword (by rw [length_subword (hlen ▸ hR.le)]; omega)]
            omega
          · intro u hu1 hu2
            rw [getElem_subword (by omega) hu1,
              getElem_subword (by rw [length_subword (hlen ▸ hR.le)]; omega) hu2,
              getElem_subword (hlen ▸ hR.le)]
            congr 1
            omega
        have h2 : subword (subword w x y) (a - x) (b - x) = subword w a b := by
          apply List.ext_getElem
          · rw [length_subword (by rw [length_subword hy_len]; omega),
              length_subword (hby.trans hy_len)]
            omega
          · intro u hu1 hu2
            rw [getElem_subword (by rw [length_subword hy_len]; omega) hu1,
              getElem_subword hy_len,
              getElem_subword (hby.trans hy_len) hu2]
            congr 1
            omega
        rw [h1, hw'_LR, h2]
      · rw [subword_of_ge (by omega), subword_of_ge (by omega)]
    -- Sorted prefix characterization of `edits.filter (· < bound)`
    have hfilter_take : ∀ bound, edits.filter (· < bound) =
        edits.take ((edits.filter (· < bound)).length) := by
      intro bound
      suffices ∀ (es : List ℕ), es.Pairwise (· < ·) →
          es.filter (· < bound) = es.take ((es.filter (· < bound)).length) from this edits hsorted
      intro es hpw
      induction es with
      | nil => rfl
      | cons e es ih =>
        rw [List.pairwise_cons] at hpw
        rw [List.filter_cons]
        by_cases he : e < bound
        · simp only [decide_eq_true he, ↓reduceIte, List.length_cons, List.take_succ_cons]
          congr 1
          exact ih hpw.2
        · have hnil : es.filter (· < bound) = [] :=
            List.filter_eq_nil_iff.mpr fun z hz ↦ by
              have := hpw.1 z hz
              simp
              omega
          simp [he, hnil]
    have hfilter_lt_iff : ∀ bound u (hu : u < edits.length),
        u < (edits.filter (· < bound)).length ↔ edits[u] < bound := by
      intro bound u hu
      set kb := (edits.filter (· < bound)).length
      have hkb_le : kb ≤ edits.length := List.length_filter_le _ _
      constructor
      · intro huk
        have hget : (edits.take kb)[u]'(by simp; omega) = edits[u] := List.getElem_take
        have hmem : edits[u] ∈ edits.take kb :=
          hget ▸ List.getElem_mem (by simp; omega)
        rw [← hfilter_take bound, List.mem_filter] at hmem
        exact of_decide_eq_true hmem.2
      · intro hlt
        have hmem : edits[u] ∈ edits.take kb := by
          rw [← hfilter_take bound, List.mem_filter]
          exact ⟨List.getElem_mem hu, decide_eq_true hlt⟩
        obtain ⟨idx', hidx', heq⟩ := List.getElem_of_mem hmem
        rw [List.getElem_take] at heq
        rw [List.length_take] at hidx'
        have hinj : idx' = u := by
          by_contra hne_u
          rcases lt_or_gt_of_ne hne_u with h1 | h2
          · have : edits[idx']'(by omega) < edits[u] :=
              List.pairwise_iff_getElem.mp hsorted idx' u (by omega) hu h1
            omega
          · have : edits[u] < edits[idx']'(by omega) :=
              List.pairwise_iff_getElem.mp hsorted u idx' hu (by omega) h2
            omega
        omega
    obtain ⟨l, hl_def⟩ : ∃ l, l = (edits.filter (· < x)).length := ⟨_, rfl⟩
    obtain ⟨lm, hlm_def⟩ : ∃ lm, lm = (edits.filter (· < y)).length := ⟨_, rfl⟩
    have hl_le_edits : l ≤ edits.length := hl_def ▸ List.length_filter_le _ _
    have hlm_le_edits : lm ≤ edits.length := hlm_def ▸ List.length_filter_le _ _
    have h_l_le_lm : l ≤ lm := by
      rcases Nat.eq_zero_or_pos l with hl0 | hlpos
      · omega
      · have hlt_x : edits[l - 1]'(by omega) < x :=
          (hfilter_lt_iff x (l - 1) (by omega)).mp (by rw [← hl_def]; omega)
        have hlt_lm : l - 1 < lm := by
          rw [hlm_def]
          exact (hfilter_lt_iff y (l - 1) (by omega)).mpr (lt_of_lt_of_le hlt_x hxy)
        omega
    obtain ⟨m, hlm_eq⟩ : ∃ m, lm = l + m := Nat.exists_eq_add_of_le h_l_le_lm
    have hl_add_m_le : l + m ≤ edits.length := hlm_eq ▸ hlm_le_edits
    have hedits_lt_x : ∀ u (hu : u < l), edits[u]'(by omega) < x := fun u hu ↦
      (hfilter_lt_iff x u (by omega)).mp (hl_def ▸ hu)
    have hedits_ge_x : ∀ u (hu : u < edits.length), l ≤ u → x ≤ edits[u] := fun u hu hlu ↦
      not_lt.mp (mt (hfilter_lt_iff x u hu).mpr (by rw [← hl_def]; omega))
    have hedits_lt_y : ∀ u (hu : u < l + m), edits[u]'(by omega) < y := fun u hu ↦
      (hfilter_lt_iff y u (by omega)).mp (by rw [← hlm_def, hlm_eq]; exact hu)
    have hedits_ge_y : ∀ u (hu : u < edits.length), l + m ≤ u → y ≤ edits[u] := fun u hu hlu ↦
      not_lt.mp (mt (hfilter_lt_iff y u hu).mpr (by rw [← hlm_def, hlm_eq]; omega))
    have hclean_xy_in_takeL : ∀ a b, x ≤ a → b ≤ y →
        (∀ p ∈ edits, p < a ∨ b ≤ p) → subword w a b <:+: w'.take L := by
      intro a b _hxa hby hdisj
      have heq_w' : subword w a b = subword w' a b :=
        (subword_eq_of_disjoint_mismatchPositions hlen (hby.trans hy_len)
          fun i hi ↦ hdisj i (List.mem_toFinset.mp (hcover hi))).symm
      rw [heq_w', ← subword_zero]
      exact subword_isInfix_subword (Nat.zero_le a) (hby.trans hyL)
    have hm_pos : 1 ≤ m := by
      by_contra hm0
      have hm_zero : m = 0 := by omega
      have hinf_xy : subword w x y <:+: w'.take L := by
        refine hclean_xy_in_takeL x y le_rfl le_rfl fun p hp ↦ ?_
        obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem hp
        by_cases hul : u < l
        · exact .inl (hedits_lt_x u hul)
        · exact .inr (hedits_ge_y u hu (by omega))
      have hsub_q0 : subword w' (q 0) R <:+: w'.take L :=
        (hw'_LR ▸ subword_isInfix_subword (hq_mem 0 (by omega)).1 le_rfl).trans hinf_xy
      have hq1_gt : R + 1 ≤ q 1 := hq_step 0 (by omega) R hsub_q0
      have hq1_le : q 1 ≤ R := (hq_mem 1 (by omega)).2
      omega
    let ℓ_iter : ℕ → ℕ := fun c ↦ (jumpMap w w' edits L)^[c] l
    have hstep_bridge : ∀ c (hc : c + 1 < s),
        ℓ_iter c ≤ l + m →
        (c = 0 ∨ (1 ≤ c ∧ 1 ≤ ℓ_iter c ∧ L + (segStart edits (ℓ_iter c) - x) ≤ q c)) →
        (ℓ_iter (c + 1) ≤ l + m →
          1 ≤ ℓ_iter (c + 1) ∧ L + (segStart edits (ℓ_iter (c + 1)) - x) ≤ q (c + 1)) ∧
        (l + m < ℓ_iter (c + 1) → R + 1 ≤ q (c + 1)) := by
      intro c hc hle_cur hprev
      have ha_start : ∃ a_start, x ≤ a_start ∧ a_start ≤ y ∧
          segStart edits (ℓ_iter c) ≤ a_start ∧
          L + (a_start - x) ≤ q c ∧
          (∀ (hlt_lm : ℓ_iter c < l + m), ∀ p ∈ edits,
            p < a_start ∨ edits[ℓ_iter c]'(lt_of_lt_of_le hlt_lm hl_add_m_le) ≤ p) ∧
          (ℓ_iter c = l + m → ∀ p ∈ edits, p < a_start ∨ y ≤ p) := by
        rcases hprev with rfl | ⟨hc_pos, h1, hq_lo⟩
        · refine ⟨x, le_rfl, hxy, ?_, by simp [(hq_mem 0 (by omega)).1], ?_, ?_⟩
          · rcases Nat.eq_zero_or_pos l with hl0 | hlpos
            · simp [ℓ_iter, hl0]
            · simp only [ℓ_iter, Function.iterate_zero_apply]
              rw [segStart_eq_getElem hlpos hl_le_edits]
              have := hedits_lt_x (l - 1) (by omega)
              omega
          · intro hlt_lm p hp
            obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem hp
            by_cases hul : u < l
            · exact .inl (hedits_lt_x u hul)
            · right
              simp only [ℓ_iter, Function.iterate_zero_apply] at hlt_lm ⊢
              rcases eq_or_lt_of_le (Nat.le_of_not_lt hul) with rfl | hgt
              · exact le_rfl
              · exact (List.pairwise_iff_getElem.mp hsorted l u
                  (lt_of_lt_of_le hlt_lm hl_add_m_le) hu hgt).le
          · intro _heq_lm p hp
            obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem hp
            by_cases hul : u < l
            · exact .inl (hedits_lt_x u hul)
            · simp only [ℓ_iter, Function.iterate_zero_apply] at _heq_lm
              exact .inr (hedits_ge_y u hu (by omega))
        · have hcur_le_edits : ℓ_iter c ≤ edits.length := hle_cur.trans hl_add_m_le
          have hsub_lt_lm : ℓ_iter c - 1 < l + m := by omega
          have hsub_lt_ed : ℓ_iter c - 1 < edits.length := lt_of_lt_of_le hsub_lt_lm hl_add_m_le
          have hed_lt : edits[ℓ_iter c - 1]'hsub_lt_ed < y := hedits_lt_y _ hsub_lt_lm
          have hge_l1 : l + 1 ≤ ℓ_iter c := by
            have hmin : min edits.length (l + c) ≤ ℓ_iter c :=
              min_le_iterate_jumpMap w w' edits L c l
            omega
          have hed_ge : x ≤ edits[ℓ_iter c - 1]'hsub_lt_ed :=
            hedits_ge_x _ hsub_lt_ed (by omega)
          have hseg_eq : segStart edits (ℓ_iter c) = edits[ℓ_iter c - 1]'hsub_lt_ed + 1 :=
            segStart_eq_getElem h1 hcur_le_edits
          refine ⟨segStart edits (ℓ_iter c), by omega, by omega, le_rfl, hq_lo, ?_, ?_⟩
          · intro hlt_lm p hp
            obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem hp
            by_cases hu_le : u ≤ ℓ_iter c - 1
            · left
              rw [hseg_eq]
              rcases eq_or_lt_of_le hu_le with heq | hlt_u
              · simp [heq]
              · have : edits[u] < edits[ℓ_iter c - 1]'hsub_lt_ed :=
                  List.pairwise_iff_getElem.mp hsorted u (ℓ_iter c - 1) hu hsub_lt_ed hlt_u
                omega
            · right
              rcases eq_or_lt_of_le (show ℓ_iter c ≤ u by omega) with rfl | hgt
              · exact le_rfl
              · exact (List.pairwise_iff_getElem.mp hsorted (ℓ_iter c) u
                  (lt_of_lt_of_le hlt_lm hl_add_m_le) hu hgt).le
          · intro _heq_lm p hp
            obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem hp
            by_cases hu_le : u ≤ ℓ_iter c - 1
            · left
              rw [hseg_eq]
              rcases eq_or_lt_of_le hu_le with heq | hlt_u
              · simp [heq]
              · have : edits[u] < edits[ℓ_iter c - 1]'hsub_lt_ed :=
                  List.pairwise_iff_getElem.mp hsorted u (ℓ_iter c - 1) hu hsub_lt_ed hlt_u
                omega
            · exact .inr (hedits_ge_y u hu (by omega))
      obtain ⟨a_start, hxa, _hay, hseg_a, hq_a, hdisj_lt, hdisj_eq⟩ := ha_start
      have hnext_eq : ℓ_iter (c + 1) = jumpMap w w' edits L (ℓ_iter c) :=
        Function.iterate_succ_apply' _ c l
      constructor
      · intro hnext_le
        have hlt_cur : ℓ_iter c < l + m := by
          rcases lt_or_eq_of_le hle_cur with hlt | heq_lm
          · exact hlt
          · exfalso
            have hlt_k : ℓ_iter c < edits.length := by
              by_contra hgek
              have hinf_y : subword w a_start y <:+: w'.take L :=
                hclean_xy_in_takeL a_start y hxa le_rfl (hdisj_eq heq_lm)
              have hsub_q : subword w' (q c) R <:+: w'.take L := by
                have h1 : subword w' (L + (a_start - x)) R = subword w a_start y := by
                  have := hsub_shift a_start y hxa le_rfl
                  rwa [hlen_xy, Nat.add_sub_cancel' hLR] at this
                exact (h1 ▸ subword_isInfix_subword hq_a le_rfl).trans hinf_y
              have hstep := hq_step c hc R hsub_q
              have hq1_le := (hq_mem (c + 1) hc).2
              omega
            have := lt_jumpMap w w' edits L hlt_k
            rw [← hnext_eq] at this
            omega
        have hcur_k : ℓ_iter c < edits.length := lt_of_lt_of_le hlt_cur hl_add_m_le
        have h1_next : 1 ≤ ℓ_iter (c + 1) := by
          rw [hnext_eq]
          have := lt_jumpMap w w' edits L hcur_k
          omega
        refine ⟨h1_next, ?_⟩
        have hnext_le_ed : ℓ_iter (c + 1) ≤ edits.length := hnext_le.trans hl_add_m_le
        have hsub1_lt_lm : ℓ_iter (c + 1) - 1 < l + m := by omega
        have hsub1_lt_ed : ℓ_iter (c + 1) - 1 < edits.length :=
          lt_of_lt_of_le hsub1_lt_lm hl_add_m_le
        obtain ⟨b_end, hb_def⟩ : ∃ b, b = edits[ℓ_iter (c + 1) - 1]'hsub1_lt_ed := ⟨_, rfl⟩
        have hb_seg_start : segStart edits (ℓ_iter (c + 1)) = b_end + 1 := by
          rw [segStart_eq_getElem h1_next hnext_le_ed, hb_def]
        have hb_le_y : b_end ≤ y := hb_def ▸ (hedits_lt_y _ hsub1_lt_lm).le
        have hb_ge_x : x ≤ b_end := by
          rw [hb_def]
          have hgt_c : ℓ_iter c < ℓ_iter (c + 1) := hnext_eq ▸ lt_jumpMap w w' edits L hcur_k
          have hmin := min_le_iterate_jumpMap w w' edits L c l
          dsimp only [ℓ_iter] at hcur_k hgt_c hsub1_lt_ed
          exact hedits_ge_x _ hsub1_lt_ed (by omega)
        have hinf_ab : subword w a_start b_end <:+: w'.take L := by
          have hgt_cur : ℓ_iter c < jumpMap w w' edits L (ℓ_iter c) :=
            lt_jumpMap w w' edits L hcur_k
          rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt_cur) with heq1 | hgt2
          · have hb_eq : b_end = edits[ℓ_iter c]'hcur_k := by
              rw [hb_def]
              congr 1
              omega
            rw [hb_eq]
            exact hclean_xy_in_takeL a_start _ hxa (hb_eq ▸ hb_le_y) (hdisj_lt hlt_cur)
          · have hinf_jmp := subword_jumpMap_isInfix hcur_k hgt2
            have hb_seg : b_end = segEnd edits (jumpMap w w' edits L (ℓ_iter c)) := by
              rw [hb_def, segEnd_eq_getElem (by omega) (jumpMap_le_length w w' edits L hcur_k.le)]
              congr 1
              omega
            rw [hb_seg]
            exact (subword_isInfix_subword hseg_a le_rfl).trans hinf_jmp
        rw [hb_seg_start]
        by_cases hqc_P : q c ≤ L + (b_end - x)
        · have hsub_q : subword w' (q c) (L + (b_end - x)) <:+: w'.take L := by
            have h1 : subword w' (L + (a_start - x)) (L + (b_end - x)) = subword w a_start b_end :=
              hsub_shift a_start b_end hxa hb_le_y
            exact (h1 ▸ subword_isInfix_subword hq_a le_rfl).trans hinf_ab
          have hstep := hq_step c hc (L + (b_end - x)) hsub_q
          omega
        · have hc0 : c < s := by omega
          have hlt_idx : q c < q (c + 1) := by
            simp only [q, hc0, hc, ↓reduceDIte]
            have hi_lt : idx[c]'(hidx_len ▸ hc0) < idx[c + 1]'(hidx_len ▸ hc) :=
              List.pairwise_iff_getElem.mp hidx_strict c (c + 1) (hidx_len ▸ hc0)
                (hidx_len ▸ hc) (by omega)
            exact phraseStart_strictMono (fun _ hu ↦ ne_nil_of_mem_lz77Parse hu) hi_lt
              (Finset.mem_range.mp (Finset.mem_filter.mp (hidx_mem (c + 1) hc)).1).le
          omega
      · intro hnext_gt
        have hinf_ay : subword w a_start y <:+: w'.take L := by
          rcases lt_or_eq_of_le hle_cur with hlt_cur | heq_lm
          · have hcur_k : ℓ_iter c < edits.length := lt_of_lt_of_le hlt_cur hl_add_m_le
            have hgt2 : ℓ_iter c + 1 < jumpMap w w' edits L (ℓ_iter c) := by
              rw [← hnext_eq]
              omega
            have hinf_jmp := subword_jumpMap_isInfix hcur_k hgt2
            have hjle : jumpMap w w' edits L (ℓ_iter c) ≤ edits.length :=
              jumpMap_le_length w w' edits L hcur_k.le
            have hy_le_seg : y ≤ segEnd edits (jumpMap w w' edits L (ℓ_iter c)) := by
              rw [segEnd_eq_getElem (by omega) hjle]
              exact hedits_ge_y _ (by omega) (by rw [← hnext_eq]; omega)
            exact (subword_isInfix_subword hseg_a hy_le_seg).trans hinf_jmp
          · exact hclean_xy_in_takeL a_start y hxa le_rfl (hdisj_eq heq_lm)
        have hsub_q : subword w' (q c) R <:+: w'.take L := by
          have h1 : subword w' (L + (a_start - x)) R = subword w a_start y := by
            have := hsub_shift a_start y hxa le_rfl
            rwa [hlen_xy, Nat.add_sub_cancel' hLR] at this
          exact (h1 ▸ subword_isInfix_subword hq_a le_rfl).trans hinf_ay
        exact hq_step c hc R hsub_q
    have hind : ∀ c (hc : c ≤ s - 2),
        ℓ_iter c < l + m ∧
        (c = 0 ∨ (1 ≤ c ∧ 1 ≤ ℓ_iter c ∧ L + (segStart edits (ℓ_iter c) - x) ≤ q c)) := by
      intro c hc
      induction c with
      | zero =>
        exact ⟨by simp [ℓ_iter]; omega, .inl rfl⟩
      | succ c ih =>
        obtain ⟨hlt_c, hprev_c⟩ := ih (by omega)
        have hbr := hstep_bridge c (by omega) hlt_c.le hprev_c
        by_cases hle_next : ℓ_iter (c + 1) ≤ l + m
        · obtain ⟨h1_n, hq_n⟩ := hbr.1 hle_next
          rcases lt_or_eq_of_le hle_next with hlt_n | heq_n
          · exact ⟨hlt_n, .inr ⟨by omega, h1_n, hq_n⟩⟩
          · have hbr2 := hstep_bridge (c + 1) (by omega) heq_n.le (.inr ⟨by omega, h1_n, hq_n⟩)
            have hnext_gt2 : l + m < ℓ_iter (c + 2) := by
              by_cases hk2 : ℓ_iter (c + 1) < edits.length
              · have := lt_jumpMap w w' edits L hk2
                have heq2 : ℓ_iter (c + 2) = jumpMap w w' edits L (ℓ_iter (c + 1)) :=
                  Function.iterate_succ_apply' _ (c + 1) l
                omega
              · have hsub1_lt : ℓ_iter (c + 1) - 1 < l + m := by omega
                have hsub1_ed : ℓ_iter (c + 1) - 1 < edits.length :=
                  lt_of_lt_of_le hsub1_lt hl_add_m_le
                have hseg_eq : segStart edits (ℓ_iter (c + 1)) =
                    edits[ℓ_iter (c + 1) - 1]'hsub1_ed + 1 :=
                  segStart_eq_getElem h1_n (hle_next.trans hl_add_m_le)
                have hge_l1 : l + 1 ≤ ℓ_iter (c + 1) := by
                  have hmin : min edits.length (l + (c + 1)) ≤ ℓ_iter (c + 1) :=
                    min_le_iterate_jumpMap w w' edits L (c + 1) l
                  have hle_ed : ℓ_iter (c + 1) ≤ edits.length := hle_next.trans hl_add_m_le
                  omega
                have hxa : x ≤ segStart edits (ℓ_iter (c + 1)) := by
                  have := hedits_ge_x _ hsub1_ed (by omega)
                  rw [hseg_eq]
                  omega
                have hinf_tail : subword w (segStart edits (ℓ_iter (c + 1))) y <:+:
                    w'.take L := by
                  refine hclean_xy_in_takeL _ y hxa le_rfl fun p hp ↦ ?_
                  obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem hp
                  by_cases hu_le : u ≤ ℓ_iter (c + 1) - 1
                  · left
                    rw [hseg_eq]
                    rcases eq_or_lt_of_le hu_le with heq | hlt_u
                    · simp [heq]
                    · have : edits[u] < edits[ℓ_iter (c + 1) - 1]'hsub1_ed :=
                        List.pairwise_iff_getElem.mp hsorted u (ℓ_iter (c + 1) - 1) hu
                          hsub1_ed hlt_u
                      omega
                  · exact .inr (hedits_ge_y u hu (by omega))
                have hsub_qc1 : subword w' (q (c + 1)) R <:+: w'.take L := by
                  have h1 : subword w' (L + (segStart edits (ℓ_iter (c + 1)) - x)) R =
                      subword w (segStart edits (ℓ_iter (c + 1))) y := by
                    have := hsub_shift _ y hxa le_rfl
                    rwa [hlen_xy, Nat.add_sub_cancel' hLR] at this
                  exact (h1 ▸ subword_isInfix_subword hq_n le_rfl).trans hinf_tail
                have hq2_gt : R + 1 ≤ q (c + 2) := hq_step (c + 1) (by omega) R hsub_qc1
                have hq2_le : q (c + 2) ≤ R := (hq_mem (c + 2) (by omega)).2
                omega
            have hq2_gt : R + 1 ≤ q (c + 2) := hbr2.2 hnext_gt2
            have hq2_le : q (c + 2) ≤ R := (hq_mem (c + 2) (by omega)).2
            omega
        · push Not at hle_next
          have hq1_gt := hbr.2 hle_next
          have hq1_le := (hq_mem (c + 1) (by omega)).2
          omega
    obtain ⟨hlt_s2, hprev_s2⟩ := hind (s - 2) le_rfl
    have hs1_le : ℓ_iter (s - 1) ≤ l + m := by
      by_contra hgt
      push Not at hgt
      have hbr := hstep_bridge (s - 2) (by omega) hlt_s2.le hprev_s2
      have hgt' : l + m < ℓ_iter (s - 2 + 1) := by
        rwa [show s - 2 + 1 = s - 1 by omega]
      have hq_gt : R + 1 ≤ q (s - 1) := by
        rw [show s - 1 = s - 2 + 1 by omega]
        exact hbr.2 hgt'
      have hq_le : q (s - 1) ≤ R := (hq_mem (s - 1) (by omega)).2
      omega
    have hm_ge : s - 1 ≤ m := by
      have hmin := min_le_iterate_jumpMap w w' edits L (s - 2) l
      dsimp only [ℓ_iter] at hlt_s2
      omega
    have hcap_s2 : (jumpMap w w' edits L)^[(s - 1) - 1] l < edits.length := by
      have heq : (s - 1) - 1 = s - 2 := by omega
      rw [heq]
      exact lt_of_lt_of_le hlt_s2 hl_add_m_le
    have hgR : l + m ≤ jumpMap w w' edits R (l + 1) := by
      have hlt_lm : l + 1 < l + m := by omega
      refine le_jumpMap_of_isInfix hsorted hlt_lm hl_add_m_le ?_
      rw [segStart_eq_getElem (by omega) (by omega), segEnd_eq_getElem (by omega) hl_add_m_le]
      simp only [Nat.add_sub_cancel]
      have hxa : x ≤ edits[l]'(by omega) + 1 := by
        have := hedits_ge_x l (by omega) le_rfl
        omega
      have hby : edits[l + m - 1]'(by omega) ≤ y :=
        (hedits_lt_y (l + m - 1) (by omega)).le
      have hinf_xy : subword w (edits[l]'(by omega) + 1) (edits[l + m - 1]'(by omega)) <:+:
          subword w x y :=
        subword_isInfix_subword hxa hby
      rw [← hw'_LR] at hinf_xy
      exact hinf_xy.trans (subword_isInfix_subword (Nat.zero_le L) le_rfl)
    have hgap := lemma_jump_gap w w' hsorted hLR (s := s - 1) (by omega) hcap_s2 hs1_le hgR
    omega

/-- Multi-edit interval bound: if `subword w L R <:+: w.take L` (`L ≤ R < w.length`) and `edits`
has `n_edits` elements in `[L, R]`, then
`phraseStartsIn w' L R ≤ 3 + jumpDepth w w' edits L - jumpDepth w w' edits R + 3 * n_edits`. -/
theorem phraseStartsIn_le_of_prefix_infix {w w' : List α} {edits : List ℕ}
    (hlen : w'.length = w.length) (hsorted : edits.Pairwise (· < ·))
    (hbound : ∀ p ∈ edits, p < w.length)
    (hcover : mismatchPositions w w' ⊆ edits.toFinset) :
    ∀ {L R : ℕ}, L ≤ R → R < w.length → subword w L R <:+: w.take L →
      phraseStartsIn w' L R ≤
        3 + jumpDepth w w' edits L - jumpDepth w w' edits R +
          3 * (edits.filter fun p ↦ L ≤ p ∧ p ≤ R).length := by
  suffices ∀ n_edits L R, (edits.filter fun p ↦ L ≤ p ∧ p ≤ R).length = n_edits →
      L ≤ R → R < w.length → subword w L R <:+: w.take L →
      phraseStartsIn w' L R ≤
        3 + jumpDepth w w' edits L - jumpDepth w w' edits R + 3 * n_edits from
    fun {L R} hLR hR hoccur ↦ this _ L R rfl hLR hR hoccur
  intro n_edits
  refine Nat.strong_induction_on n_edits fun n_edits ih L R hn hLR hR hoccur ↦ ?_
  by_cases hclean : ∀ p ∈ edits, p < L ∨ R ≤ p
  · have hbase := phraseStartsIn_le_of_clean_prefix hlen hsorted hbound hcover hLR hR hclean hoccur
    omega
  · push Not at hclean
    let mid := edits.filter fun p ↦ L ≤ p ∧ p < R
    have hmid_ne : mid ≠ [] := by
      obtain ⟨p, hp, hLp, hpR⟩ := hclean
      exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨hp, by simp [hLp, hpR]⟩)
    let p₀ := mid.head hmid_ne
    have hp₀_mem : p₀ ∈ mid := List.head_mem hmid_ne
    rw [List.mem_filter] at hp₀_mem
    have hp₀_edits : p₀ ∈ edits := hp₀_mem.1
    have hp₀_bounds : L ≤ p₀ ∧ p₀ < R := by simpa using hp₀_mem.2
    have hp₀_min : ∀ p ∈ edits, p < L ∨ p₀ ≤ p := by
      intro p hp
      by_cases hpL : p < L
      · exact .inl hpL
      · right
        by_cases hpR : p < R
        · have hpm : p ∈ mid := List.mem_filter.mpr ⟨hp, by simp; omega⟩
          have hpw_mid : mid.Pairwise (· < ·) := hsorted.filter _
          have hhead : mid = p₀ :: mid.tail := (List.cons_head_tail hmid_ne).symm
          rw [hhead, List.pairwise_cons] at hpw_mid
          rw [hhead, List.mem_cons] at hpm
          rcases hpm with rfl | hpt
          · exact le_rfl
          · exact (hpw_mid.1 p hpt).le
        · omega
    have hsplit := phraseStartsIn_split w' hp₀_bounds.1 (by omega : p₀ + 1 ≤ R)
    have hleft := phraseStartsIn_le_of_clean_prefix hlen hsorted hbound hcover hp₀_bounds.1
      (lt_trans hp₀_bounds.2 hR) hp₀_min
      ((subword_isInfix_subword le_rfl hp₀_bounds.2.le).trans hoccur)
    let rem := edits.filter fun p ↦ p₀ + 1 ≤ p ∧ p ≤ R
    have hsub_filter : (p₀ :: rem).Subperm (edits.filter fun p ↦ L ≤ p ∧ p ≤ R) := by
      have hnodup : (p₀ :: rem).Nodup := by
        rw [List.nodup_cons]
        refine ⟨fun hmem ↦ ?_, (hsorted.imp ne_of_lt |> List.Pairwise.nodup).filter _⟩
        rw [List.mem_filter] at hmem
        have : p₀ + 1 ≤ p₀ := (of_decide_eq_true hmem.2).1
        omega
      refine hnodup.subperm fun q hq ↦ ?_
      rcases List.mem_cons.mp hq with rfl | hq_rem
      · exact List.mem_filter.mpr ⟨hp₀_edits, by simp [hp₀_bounds.1, hp₀_bounds.2.le]⟩
      · rw [List.mem_filter] at hq_rem ⊢
        have hqb : p₀ + 1 ≤ q ∧ q ≤ R := by simpa using hq_rem.2
        exact ⟨hq_rem.1, by simp; omega⟩
    have hrem_len : rem.length + 1 ≤ n_edits := by
      rw [← hn]
      simpa using hsub_filter.length_le
    have hoccur_right : subword w (p₀ + 1) R <:+: w.take (p₀ + 1) :=
      ((subword_isInfix_subword (by omega) le_rfl).trans hoccur).trans
        (List.take_prefix_take_left (by omega : L ≤ p₀ + 1)).isInfix
    have hright := ih rem.length (by omega) (p₀ + 1) R rfl (by omega) hR hoccur_right
    have hd1 : jumpDepth w w' edits R ≤ jumpDepth w w' edits (p₀ + 1) :=
      jumpDepth_anti w w' hsorted (by omega)
    have hd2 : jumpDepth w w' edits (p₀ + 1) ≤ jumpDepth w w' edits p₀ :=
      jumpDepth_anti w w' hsorted (by omega)
    have hd3 : jumpDepth w w' edits p₀ ≤ jumpDepth w w' edits L :=
      jumpDepth_anti w w' hsorted hp₀_bounds.1
    omega

/-- **Proposition 6** (`\label{prop:interval-bound}`, `main.tex:603-614`): for the `j`-th phrase
$P_j$ of `lz77Parse w` with endpoints $l_j, r_j$ and $n_j$ substitutions in $[l_j, r_j]$,
$$|\{i : l_j \le l(Q_i) \le r_j\}| \le 3 + \|g_{l_j}\| - \|g_{r_j}\| + 3 n_j.$$ -/
theorem prop_interval_bound {w w' : List α} {edits : List ℕ}
    (hlen : w'.length = w.length) (hsorted : edits.Pairwise (· < ·))
    (hbound : ∀ p ∈ edits, p < w.length)
    (hcover : mismatchPositions w w' ⊆ edits.toFinset)
    {j : ℕ} (hj : j < lz77Complexity w) :
    let ws := lz77Parse w
    let lj := phraseStart ws j
    let rj := phraseEnd ws j
    let nj := (edits.filter fun p ↦ lj ≤ p ∧ p ≤ rj).length
    phraseStartsIn w' lj rj ≤
      3 + jumpDepth w w' edits lj - jumpDepth w w' edits rj + 3 * nj := by
  intro ws lj rj nj
  have hne : ∀ u ∈ ws, u ≠ [] := fun _ hu ↦ ne_nil_of_mem_lz77Parse hu
  have hj_len : j < ws.length := hj
  have hlj_rj : lj ≤ rj := phraseStart_le_phraseEnd hne hj_len
  have hrj_lt : rj < w.length := by
    have := phraseEnd_lt_flatten_length hne hj_len
    rwa [flatten_lz77Parse] at this
  have hoccur : subword w lj rj <:+: w.take lj := by
    by_cases heq : lj = rj
    · rw [heq, subword_self]
      exact List.nil_infix
    · have _hlt : lj < rj := lt_of_le_of_ne hlj_rj heq
      have hsub_phrase : subword w lj (rj + 1) = ws[j] := by
        have h1 := subword_phraseStart_succ (ws := ws) hj_len
        rw [flatten_lz77Parse, ← phraseEnd_add_one hne hj_len] at h1
        exact h1
      have hdrop : ws[j].dropLast = subword w lj rj := by
        rw [← hsub_phrase, dropLast_subword (by omega) (by omega)]
        simp
      rw [← hdrop]
      have hhist_at : ∀ k (h : List α) (ps : List (List α)),
          IsLZ77History h ps → (hk : k < ps.length) →
          ps[k].dropLast <:+: h ++ (ps.take k).flatten := by
        intro k h ps hps hk
        induction k generalizing h ps with
        | zero =>
          rcases ps with _ | ⟨u, rest⟩
          · simp at hk
          · simp only [isLZ77History_cons] at hps
            simpa using hps.2.1
        | succ k ih =>
          rcases ps with _ | ⟨u, rest⟩
          · simp at hk
          · simp only [isLZ77History_cons] at hps
            have hrec := ih (h ++ u) rest hps.2.2 (by simp at hk; omega)
            simpa [List.take_succ_cons, List.flatten_cons, List.append_assoc] using hrec
      have hinf := hhist_at j [] ws (isLZ77History_lz77Parse w) hj_len
      have htake_eq : (ws.take j).flatten = w.take lj := by
        have hfl : w = (ws.take j).flatten ++ (ws.drop j).flatten := by
          rw [← flatten_lz77Parse w, ← List.flatten_append, List.take_append_drop]
        have hlen_j : (ws.take j).flatten.length = lj :=
          length_flatten_take_eq_phraseStart ws j
        conv_rhs => rw [hfl, ← hlen_j, List.take_left]
      rwa [List.nil_append, htake_eq] at hinf
  exact phraseStartsIn_le_of_prefix_infix hlen hsorted hbound hcover hlj_rj hrj_lt hoccur

/-! ## Master excess sum, single-edit bound, and Theorem 1 -/

private theorem sum_telescoping_jumpDepth (w w' : List α) {edits : List ℕ}
    (hsorted : edits.Pairwise (· < ·)) (ws : List (List α)) (hne : ∀ u ∈ ws, u ≠ []) :
    ∀ z ≤ ws.length, z ≠ 0 →
      (∑ j ∈ Finset.range z,
        (jumpDepth w w' edits (phraseStart ws j) - jumpDepth w w' edits (phraseEnd ws j))) ≤
        jumpDepth w w' edits 0 - jumpDepth w w' edits (phraseEnd ws (z - 1))
  | 0, _, hz => absurd rfl hz
  | 1, _, _ => by simp
  | z + 2, hz, _ => by
    rw [Finset.sum_range_succ]
    have ih := sum_telescoping_jumpDepth w w' hsorted ws hne (z + 1) (by omega) (by omega)
    have hsub1 : z + 1 - 1 = z := rfl
    have hsub2 : z + 2 - 1 = z + 1 := rfl
    rw [hsub1] at ih
    rw [hsub2]
    have h1 := jumpDepth_anti w w' hsorted (phraseStart_le_phraseEnd hne (j := z + 1) (by omega))
    have h2 : jumpDepth w w' edits (phraseStart ws (z + 1)) ≤
        jumpDepth w w' edits (phraseEnd ws z) := by
      apply jumpDepth_anti w w' hsorted
      have := phraseEnd_add_one hne (j := z) (by omega)
      omega
    have h3 : jumpDepth w w' edits (phraseEnd ws z) ≤ jumpDepth w w' edits 0 :=
      jumpDepth_anti w w' hsorted (Nat.zero_le _)
    omega

/-- **Master excess bound**: the total excess of phrase-starts above `3` per phrase of `w` is at
most `4 * wordHammingDist w w'`. This refines Theorem 1 and directly
powers the trichotomy in Section 4. -/
theorem sum_phraseStartsIn_sub_three_le {w w' : List α} (hlen : w'.length = w.length) :
    (∑ j ∈ Finset.range (lz77Complexity w),
      (phraseStartsIn w' (phraseStart (lz77Parse w) j) (phraseEnd (lz77Parse w) j) - 3)) ≤
      4 * wordHammingDist w w' := by
  rcases eq_or_ne w [] with rfl | hw
  · simp
  · let edits := (mismatchPositions w w').sort (· ≤ ·)
    have hedits_len : edits.length = wordHammingDist w w' := Finset.length_sort _
    have hsorted : edits.Pairwise (· < ·) := by
      rw [List.pairwise_iff_getElem]
      intro a b ha hb hab
      have hle : edits[a] ≤ edits[b] := List.pairwise_iff_getElem.mp
        ((mismatchPositions w w').pairwise_sort (· ≤ ·)) a b ha hb hab
      have hne_ab : a ≠ b := ne_of_lt hab
      have hne : edits[a] ≠ edits[b] := fun heq ↦
        hne_ab (Fin.ext_iff.mp ((List.nodup_iff_injective_getElem.mp
          ((mismatchPositions w w').sort_nodup (· ≤ ·))) (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) heq))
      omega
    have hbound : ∀ p ∈ edits, p < w.length := by
      intro p hp
      rw [Finset.mem_sort] at hp
      exact ((mem_mismatchPositions_iff hlen).mp hp).1
    have hcover : mismatchPositions w w' ⊆ edits.toFinset := by
      intro p hp
      rw [List.mem_toFinset, Finset.mem_sort]
      exact hp
    have hpt : ∀ j ∈ Finset.range (lz77Complexity w),
        phraseStartsIn w' (phraseStart (lz77Parse w) j) (phraseEnd (lz77Parse w) j) - 3 ≤
          (jumpDepth w w' edits (phraseStart (lz77Parse w) j) -
            jumpDepth w w' edits (phraseEnd (lz77Parse w) j)) +
          3 * (edits.filter fun p ↦
            phraseStart (lz77Parse w) j ≤ p ∧ p ≤ phraseEnd (lz77Parse w) j).length := by
      intro j hj
      have hprop := prop_interval_bound hlen hsorted hbound hcover (Finset.mem_range.mp hj)
      have hanti := jumpDepth_anti w w' hsorted
        (phraseStart_le_phraseEnd (fun _ hu ↦ ne_nil_of_mem_lz77Parse hu)
          (Finset.mem_range.mp hj))
      omega
    calc (∑ j ∈ Finset.range (lz77Complexity w),
          (phraseStartsIn w' (phraseStart (lz77Parse w) j) (phraseEnd (lz77Parse w) j) - 3))
        ≤ ∑ j ∈ Finset.range (lz77Complexity w),
            ((jumpDepth w w' edits (phraseStart (lz77Parse w) j) -
              jumpDepth w w' edits (phraseEnd (lz77Parse w) j)) +
            3 * (edits.filter fun p ↦
              phraseStart (lz77Parse w) j ≤ p ∧ p ≤ phraseEnd (lz77Parse w) j).length) :=
          Finset.sum_le_sum hpt
      _ = (∑ j ∈ Finset.range (lz77Complexity w),
            (jumpDepth w w' edits (phraseStart (lz77Parse w) j) -
              jumpDepth w w' edits (phraseEnd (lz77Parse w) j))) +
          3 * (∑ j ∈ Finset.range (lz77Complexity w),
            (edits.filter fun p ↦
              phraseStart (lz77Parse w) j ≤ p ∧ p ≤ phraseEnd (lz77Parse w) j).length) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ (jumpDepth w w' edits 0 -
            jumpDepth w w' edits (phraseEnd (lz77Parse w) (lz77Complexity w - 1))) +
          3 * edits.length := by
          gcongr
          · exact sum_telescoping_jumpDepth w w' hsorted (lz77Parse w)
              (fun _ hu ↦ ne_nil_of_mem_lz77Parse hu) (lz77Complexity w) le_rfl
              (lz77Complexity_pos_iff.mpr hw).ne'
          · exact sum_filter_length_le_edits edits (lz77Parse w)
              (fun _ hu ↦ ne_nil_of_mem_lz77Parse hu)
      _ ≤ edits.length + 3 * edits.length := by
          rw [jumpDepth_zero w w' hsorted hbound]
          omega
      _ = 4 * wordHammingDist w w' := by
          rw [hedits_len]
          omega

/-- **Theorem 1** (`\label{thm:upper-general}`, `main.tex:157-163, 531`):
For all $k \in \mathbb{N}$, $w \in \Sigma^*$, and $w' \in B(w, k)$,
$$C_{\mathrm{LZ77}}(w') \le 3 \cdot C_{\mathrm{LZ77}}(w) + 4 k.$$ -/
theorem thm_upper_general (k : ℕ) (w w' : List α) (hw' : w' ∈ hammingBall w k) :
    lz77Complexity w' ≤ 3 * lz77Complexity w + 4 * k := by
  obtain ⟨hlen, hdist⟩ := hw'
  rw [← sum_phraseStartsIn_lz77Parse hlen]
  have hle_each : ∀ j ∈ Finset.range (lz77Complexity w),
      phraseStartsIn w' (phraseStart (lz77Parse w) j) (phraseEnd (lz77Parse w) j) ≤
        3 + (phraseStartsIn w' (phraseStart (lz77Parse w) j) (phraseEnd (lz77Parse w) j) - 3) := by
    intro j _
    omega
  calc (∑ j ∈ Finset.range (lz77Complexity w),
        phraseStartsIn w' (phraseStart (lz77Parse w) j) (phraseEnd (lz77Parse w) j))
      ≤ ∑ j ∈ Finset.range (lz77Complexity w),
          (3 + (phraseStartsIn w' (phraseStart (lz77Parse w) j)
            (phraseEnd (lz77Parse w) j) - 3)) :=
        Finset.sum_le_sum hle_each
    _ = 3 * lz77Complexity w +
        ∑ j ∈ Finset.range (lz77Complexity w),
          (phraseStartsIn w' (phraseStart (lz77Parse w) j) (phraseEnd (lz77Parse w) j) - 3) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
    _ ≤ 3 * lz77Complexity w + 4 * wordHammingDist w w' :=
        Nat.add_le_add_left (sum_phraseStartsIn_sub_three_le hlen) _
    _ ≤ 3 * lz77Complexity w + 4 * k := by omega

/-! ## Single-edit sharp factor-2 upper bound (`main.tex:155`) -/

/-- If `subword w' L R <:+: w'.take L`, then `[L, R]` contains at most `1` phrase-start of
`lz77Parse w'`. -/
theorem phraseStartsIn_le_one_of_isInfix {w' : List α} {L R : ℕ}
    (hinf : subword w' L R <:+: w'.take L) :
    phraseStartsIn w' L R ≤ 1 := by
  by_contra hgt
  push Not at hgt
  let S := (Finset.range (lz77Complexity w')).filter fun i ↦
    L ≤ phraseStart (lz77Parse w') i ∧ phraseStart (lz77Parse w') i ≤ R
  obtain ⟨i₁, hi₁, i₂, hi₂, hne⟩ := Finset.one_lt_card.mp (show 1 < S.card from hgt)
  wlog hlt : i₁ < i₂ generalizing i₁ i₂
  · exact this i₂ hi₂ i₁ hi₁ hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
  have h1 := Finset.mem_filter.mp hi₁
  have h2 := Finset.mem_filter.mp hi₂
  have hsub : subword w' (phraseStart (lz77Parse w') i₁) R <:+:
      w'.take (phraseStart (lz77Parse w') i₁) :=
    ((subword_isInfix_subword h1.2.1 le_rfl).trans hinf).trans
      (List.take_prefix_take_left h1.2.1).isInfix
  have hstep := next_phraseStart_ge_of_isInfix hlt (Finset.mem_range.mp h2.1) hsub
  omega

/-- Under at most one substitution (`w' ∈ hammingBall w 1`), every phrase of `lz77Parse w`
contains at most two phrase-starts of `lz77Parse w'` (`main.tex:155`). -/
theorem phraseStartsIn_le_two_of_hammingDist_le_one {w w' : List α}
    (hw' : w' ∈ hammingBall w 1) {j : ℕ} (hj : j < lz77Complexity w) :
    phraseStartsIn w' (phraseStart (lz77Parse w) j) (phraseEnd (lz77Parse w) j) ≤ 2 := by
  obtain ⟨hlen, hdist⟩ := hw'
  set ws := lz77Parse w
  set lj := phraseStart ws j
  set rj := phraseEnd ws j
  have hne : ∀ u ∈ ws, u ≠ [] := fun _ hu ↦ ne_nil_of_mem_lz77Parse hu
  have hlj_rj : lj ≤ rj := phraseStart_le_phraseEnd hne hj
  have hrj_lt : rj < w.length := by
    have := phraseEnd_lt_flatten_length hne hj
    rwa [flatten_lz77Parse] at this
  rcases eq_or_lt_of_le hlj_rj with heq | _hstrict
  · rw [heq]
    exact (phraseStartsIn_self_le_one w' rj).trans (by omega)
  · have hsub_phrase : subword w lj (rj + 1) = ws[j]'hj := by
      have h1 := subword_phraseStart_succ (ws := ws) hj
      rw [flatten_lz77Parse, ← phraseEnd_add_one hne hj] at h1
      exact h1
    have hdrop : (ws[j]'hj).dropLast = subword w lj rj := by
      rw [← hsub_phrase, dropLast_subword (by omega) (by omega)]
      simp
    have hoccur : subword w lj rj <:+: w.take lj := by
      rw [← hdrop]
      have hhist_at : ∀ k (h : List α) (ps : List (List α)),
          IsLZ77History h ps → (hk : k < ps.length) →
          ps[k].dropLast <:+: h ++ (ps.take k).flatten := by
        intro k h ps hps hk
        induction k generalizing h ps with
        | zero =>
          rcases ps with _ | ⟨u, rest⟩
          · simp at hk
          · simp only [isLZ77History_cons] at hps
            simpa using hps.2.1
        | succ k ih =>
          rcases ps with _ | ⟨u, rest⟩
          · simp at hk
          · simp only [isLZ77History_cons] at hps
            have hrec := ih (h ++ u) rest hps.2.2 (by simp at hk; omega)
            simpa [List.take_succ_cons, List.flatten_cons, List.append_assoc] using hrec
      have hinf := hhist_at j [] ws (isLZ77History_lz77Parse w) hj
      have htake_eq : (ws.take j).flatten = w.take lj := by
        have hfl : w = (ws.take j).flatten ++ (ws.drop j).flatten := by
          rw [← flatten_lz77Parse w, ← List.flatten_append, List.take_append_drop]
        have hlen_j : (ws.take j).flatten.length = lj :=
          length_flatten_take_eq_phraseStart ws j
        conv_rhs => rw [hfl, ← hlen_j, List.take_left]
      rwa [List.nil_append, htake_eq] at hinf
    obtain ⟨x, y, hxy, hy_take, hsub_xy_take⟩ := exists_subword_of_isInfix hoccur
    have hyL : y ≤ lj := le_trans hy_take (List.length_take_le lj w)
    have hy_len : y ≤ w.length := (hyL.trans hlj_rj).trans hrj_lt.le
    have hsub_xy : subword w x y = subword w lj rj := by
      rw [← subword_take_eq hyL, hsub_xy_take]
    have hlen_xy : y - x = rj - lj := by
      have h1 := congrArg List.length hsub_xy
      rw [length_subword hy_len, length_subword hrj_lt.le] at h1
      exact h1
    rcases Nat.eq_zero_or_pos (wordHammingDist w w') with hd0 | hd1
    · obtain rfl := (wordHammingDist_eq_zero_iff hlen).mp hd0
      exact (phraseStartsIn_le_one_of_isInfix hoccur).trans (by omega)
    · have hcard1 : (mismatchPositions w w').card = 1 := by
        rw [wordHammingDist_eq_card_mismatchPositions] at hd1 hdist
        omega
      obtain ⟨e, he_eq⟩ := Finset.card_eq_one.mp hcard1
      by_cases he_in_xy : x ≤ e ∧ e < y
      · set mid := lj + (e - x)
        have hmid_bounds : lj ≤ mid ∧ mid < rj := by omega
        have hmid_le : mid ≤ w.length := by omega
        have he_le : e ≤ w.length := by omega
        rw [phraseStartsIn_split w' hmid_bounds.1 (by omega : mid + 1 ≤ rj)]
        have hleft : subword w' lj mid <:+: w'.take lj := by
          have h1 : subword w' lj mid = subword w lj mid :=
            subword_eq_of_disjoint_mismatchPositions hlen hmid_le fun i hi ↦ by
              rw [he_eq, Finset.mem_singleton] at hi; subst hi; omega
          have h2 : subword w lj mid = subword w x e := by
            have h3 : subword (subword w lj rj) 0 (e - x) = subword w lj mid :=
              subword_subword_zero (by omega)
            have h4 : subword (subword w x y) 0 (e - x) = subword w x e := by
              simpa [Nat.add_sub_of_le he_in_xy.1] using
                (subword_subword_zero (w := w) (a := x) (b := y) (len := e - x) (by omega))
            rw [← h3, ← hsub_xy, h4]
          have h5 : subword w x e = subword w' x e :=
            (subword_eq_of_disjoint_mismatchPositions hlen he_le fun i hi ↦ by
              rw [he_eq, Finset.mem_singleton] at hi; subst hi; omega).symm
          rw [h1, h2, h5, ← subword_zero]
          exact subword_isInfix_subword (Nat.zero_le x) (by omega)
        have hright : subword w' (mid + 1) rj <:+: w'.take (mid + 1) := by
          have h1 : subword w' (mid + 1) rj = subword w (mid + 1) rj :=
            subword_eq_of_disjoint_mismatchPositions hlen hrj_lt.le fun i hi ↦ by
              rw [he_eq, Finset.mem_singleton] at hi; subst hi; omega
          have h2 : subword w (mid + 1) rj = subword w (e + 1) y := by
            apply List.ext_getElem
            · rw [length_subword hrj_lt.le, length_subword hy_len]
              omega
            · intro u hu1 hu2
              rw [getElem_subword hrj_lt.le hu1, getElem_subword hy_len hu2]
              have hu_lt : u < rj - (mid + 1) := by rw [length_subword hrj_lt.le] at hu1; exact hu1
              have hget := congrArg (fun l ↦ l[(e + 1 - x) + u]?) hsub_xy
              rw [List.getElem?_eq_getElem (by rw [length_subword hy_len]; omega),
                List.getElem?_eq_getElem (by rw [length_subword hrj_lt.le]; omega),
                Option.some.injEq, getElem_subword hy_len,
                getElem_subword hrj_lt.le] at hget
              convert hget.symm using 2 <;> omega
          have h5 : subword w (e + 1) y = subword w' (e + 1) y :=
            (subword_eq_of_disjoint_mismatchPositions hlen hy_len fun i hi ↦ by
              rw [he_eq, Finset.mem_singleton] at hi; subst hi; omega).symm
          rw [h1, h2, h5, ← subword_zero]
          exact subword_isInfix_subword (Nat.zero_le _) (by omega)
        have := phraseStartsIn_le_one_of_isInfix hleft
        have := phraseStartsIn_le_one_of_isInfix hright
        omega
      · have hoccur' : subword w lj rj <:+: w'.take lj := by
          rw [← hsub_xy]
          have h5 : subword w x y = subword w' x y :=
            (subword_eq_of_disjoint_mismatchPositions hlen hy_len fun i hi ↦ by
              rw [he_eq, Finset.mem_singleton] at hi; subst hi; omega).symm
          rw [h5, ← subword_zero]
          exact subword_isInfix_subword (Nat.zero_le x) hyL
        by_cases he_in_lj : lj ≤ e ∧ e < rj
        · rw [phraseStartsIn_split w' he_in_lj.1 (by omega : e + 1 ≤ rj)]
          have he_le : e ≤ w.length := by omega
          have hleft : subword w' lj e <:+: w'.take lj := by
            rw [subword_eq_of_disjoint_mismatchPositions hlen he_le fun i hi ↦ by
              rw [he_eq, Finset.mem_singleton] at hi; subst hi; omega]
            exact (subword_isInfix_subword le_rfl he_in_lj.2.le).trans hoccur'
          have hright : subword w' (e + 1) rj <:+: w'.take (e + 1) := by
            rw [subword_eq_of_disjoint_mismatchPositions hlen hrj_lt.le fun i hi ↦ by
              rw [he_eq, Finset.mem_singleton] at hi; subst hi; omega]
            exact ((subword_isInfix_subword (by omega) le_rfl).trans hoccur').trans
              (List.take_prefix_take_left (by omega : lj ≤ e + 1)).isInfix
          have := phraseStartsIn_le_one_of_isInfix hleft
          have := phraseStartsIn_le_one_of_isInfix hright
          omega
        · have hw'_eq : subword w' lj rj = subword w lj rj :=
            subword_eq_of_disjoint_mismatchPositions hlen hrj_lt.le fun i hi ↦ by
              rw [he_eq, Finset.mem_singleton] at hi; subst hi; omega
          exact (phraseStartsIn_le_one_of_isInfix (hw'_eq ▸ hoccur')).trans (by omega)

/-- **Single-edit sharp bound** (`main.tex:155`, Akagi–Funakoshi–Inenaga 2023): for a single
substitution edit ($w' \in B(w, 1)$), $C_{\mathrm{LZ77}}(w') \le 2 \cdot C_{\mathrm{LZ77}}(w)$. -/
theorem lz77Complexity_le_two_mul_of_hammingDist_le_one {w w' : List α}
    (hw' : w' ∈ hammingBall w 1) :
    lz77Complexity w' ≤ 2 * lz77Complexity w := by
  rw [← sum_phraseStartsIn_lz77Parse hw'.1]
  calc (∑ j ∈ Finset.range (lz77Complexity w),
        phraseStartsIn w' (phraseStart (lz77Parse w) j) (phraseEnd (lz77Parse w) j))
      ≤ ∑ _j ∈ Finset.range (lz77Complexity w), 2 :=
        Finset.sum_le_sum fun j hj ↦
          phraseStartsIn_le_two_of_hammingDist_le_one hw' (Finset.mem_range.mp hj)
    _ = 2 * lz77Complexity w := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]

end GeneralUpper

end Papers.arxiv_2602_19649
