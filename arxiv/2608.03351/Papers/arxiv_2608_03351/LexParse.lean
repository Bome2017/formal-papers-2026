module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroki Shibata, Yuto Fujie, "Sensitivity
   and Size Relationships of the Lempel-Ziv Factorization", arXiv:2608.03351,
   https://arxiv.org/abs/2608.03351. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2608_03351.LexParseConstruction

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Log
import Mathlib.Order.WithBot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Incomparability between the LZ Factorization and Lex-Parse

This module completes Section 4.2 of Shibata and Fujie (`arXiv:2608.03351`), proving the lex-parse
lower bound `v(UV) ≥ 2 ^ α * (α - 1) / 4 + 1` (Theorem `thm:v_UV`), the arbitrary-length ratio
lower bound (Theorem `thm:lex_lz_lowerbound`), and the tight worst-case ratio
`Ratio_{v,z}(n) ∈ Θ(log n)`.

## Main results

* `Papers.arxiv_2608_03351.v_UV` (Theorem `thm:v_UV`): `v(U ++ V) ≥ 2 ^ α * (α - 1) / 4 + 1`.
* `Papers.arxiv_2608_03351.lex_lz_lowerbound` (Theorem `thm:lex_lz_lowerbound`).
* `Papers.arxiv_2608_03351.ratio_v_z_isTheta` (Section 4.2 Corollary):
  `Ratio_{v,z}(n) ∈ Θ(log n)`.
-/

public section

namespace Papers.arxiv_2608_03351

open Asymptotics Filter

/-! ## Theorem `thm:v_UV` -/

section BoundVUV

/-- **Theorem `thm:v_UV`** (`main.tex` lines 827--855):
For every `α ≥ 2` (in particular `α ≥ 3`), `v(U ++ V) ≥ 2 ^ α * (α - 1) / 4 + 1`. -/
theorem v_UV {α : ℕ} (hα : 2 ≤ α) :
    2 ^ α * (α - 1) / 4 + 1 ≤ lexParseSize (strU α ++ strV α) := by
  classical
  rw [lexParseSize_eq_length_lexParse]
  set m := 2 ^ α
  set L := m + 1
  set S := strU α ++ strV α
  set ws := lexParse S
  have hflat : ws.flatten = S := flatten_lexParse S
  have hne : ∀ u ∈ ws, u ≠ [] := fun _ hu => ne_nil_of_mem_lexParse hu
  have hm4 : 4 ≤ m := by
    calc 4 = 2 ^ 2 := by ring
      _ ≤ 2 ^ α := Nat.pow_le_pow_right (by omega) hα
  have hL_pos : 0 < L := Nat.succ_pos _
  -- Represent `S = U ++ V` as a uniform block concatenation of `2 * (m - 1)` blocks of length `L`.
  set allBlocks : List (List (LexAlpha (2 ^ α))) :=
    (sOrder α).map (blockP α) ++ (tOrder α).map (blockQ α)
  have hS_flat : allBlocks.flatten = S := by
    simp [allBlocks, S, strU_eq, strV_eq, List.flatten_append]
  have hblocks_L : ∀ b ∈ allBlocks, b.length = L := by
    intro b hb
    rw [List.mem_append] at hb
    rcases hb with hb | hb <;> rw [List.mem_map] at hb <;> rcases hb with ⟨x, _, rfl⟩
    · exact length_blockP α x
    · exact length_blockQ α x
  have hblocks_len : allBlocks.length = 2 * (m - 1) := by
    simp only [allBlocks, List.length_append, List.length_map, length_sOrder, length_tOrder]
    omega
  have hS_len : S.length = 2 * (m - 1) * L := by
    rw [← hS_flat, length_flatten_uniform hblocks_L, hblocks_len]
  have hS_ne : S ≠ [] :=
    List.ne_nil_of_length_pos (by rw [hS_len]; exact Nat.mul_pos (by omega) hL_pos)
  have hws_pos : 1 ≤ ws.length := by
    rw [← lexParseSize_eq_length_lexParse]
    exact lexParseSize_pos hS_ne
  -- Index valid pairs `(idx, j)` with `idx < m - 1`, `x = (tOrder α)[idx]`, `IsValidLexPair α x j`.
  let xAt : ℕ → ℕ := fun idx => (tOrder α).getD idx 1
  let validPairs : Finset (ℕ × ℕ) :=
    ((Finset.range (tOrder α).length) ×ˢ Finset.range (α - 1)).filter
      (fun p => (xAt p.1 / 2 ^ p.2) % 4 = 1)
  let tPos : ℕ × ℕ → ℕ := fun p => ((m - 1) + p.1) * L + lexK α (xAt p.1) p.2
  have hpair_valid : ∀ p ∈ validPairs,
      ∃ hidx : p.1 < (tOrder α).length,
        xAt p.1 = (tOrder α)[p.1] ∧
        IsValidLexPair α (xAt p.1) p.2 ∧
        tPos p + lexD α p.2 < ((m - 1) + p.1) * L + m ∧
        tPos p + lexD α p.2 < S.length := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    have hidx : p.1 < (tOrder α).length := hp.1.1
    have hx_eq : xAt p.1 = (tOrder α)[p.1] := by
      simp [xAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
    have hx_mem := mem_tOrder_iff.mp (hx_eq ▸ List.getElem_mem hidx)
    have hval : IsValidLexPair α (xAt p.1) p.2 :=
      isValidLexPair_iff.mpr ⟨hx_mem.2, by omega, hp.2⟩
    obtain ⟨_, hk2d_lt, _, _, _, _, _, _⟩ := validLexPair_props hval
    have hd_pos : 0 < lexD α p.2 := lexD_pos α p.2
    have ht_blk : tPos p + lexD α p.2 < ((m - 1) + p.1) * L + m := by
      change ((m - 1) + p.1) * L + lexK α (xAt p.1) p.2 + lexD α p.2 <
        ((m - 1) + p.1) * L + m
      omega
    have ht_S : tPos p + lexD α p.2 < S.length := by
      rw [hS_len]
      have hidx_le : (m - 1) + p.1 + 1 ≤ 2 * (m - 1) := by rw [length_tOrder] at hidx; omega
      have hmul : ((m - 1) + p.1 + 1) * L ≤ 2 * (m - 1) * L := Nat.mul_le_mul_right L hidx_le
      have hstep : ((m - 1) + p.1) * L + m + 1 = ((m - 1) + p.1 + 1) * L := by ring
      omega
    exact ⟨hidx, hx_eq, hval, ht_blk, ht_S⟩
  -- For each `p ∈ validPairs`, every lexicographically smaller suffix has `lcpLen ≤ d_j`.
  have hlcp_bound : ∀ p ∈ validPairs, ∀ q < S.length,
      S.drop q < S.drop (tPos p) → List.lcpLen (S.drop (tPos p)) (S.drop q) ≤ lexD α p.2 := by
    intro p hp q hq hlt_q
    obtain ⟨hidx, hx_eq, hval, ht_blk, ht_S⟩ := hpair_valid p hp
    set x := xAt p.1
    set j := p.2
    set k := lexK α x j
    set d := lexD α j
    obtain ⟨hx1, hk2d_lt, hrev_k, _, _, _, _, _⟩ := validLexPair_props hval
    have hd_pos : 0 < d := lexD_pos α j
    have hk_lt : k < m := by omega
    by_contra hgt
    have hge : d + 1 ≤ List.lcpLen (S.drop (tPos p)) (S.drop q) := by omega
    have htake_eq : (S.drop (tPos p)).take (d + 1) = (S.drop q).take (d + 1) :=
      (List.le_lcpLen_iff.mp hge).2.2
    -- Identify the `(m - 1) + p.1`-th block of `allBlocks` as `blockQ α x`.
    have hblk_t_idx : (m - 1) + p.1 < allBlocks.length := by
      rw [hblocks_len]; rw [length_tOrder] at hidx; omega
    have hblk_t : allBlocks[(m - 1) + p.1]'hblk_t_idx = blockQ α x := by
      simp only [allBlocks]
      rw [List.getElem_append_right (by simp only [List.length_map, length_sOrder]; omega),
        List.getElem_map]
      simp only [List.length_map, length_sOrder, show m - 1 + p.1 - (2 ^ α - 1) = p.1 by omega,
        ← hx_eq]
    have ht_slice : (S.drop (tPos p)).take (L - k) = (blockQ α x).drop k := by
      have h1 := drop_take_flatten_uniform hL_pos hblocks_L hblk_t_idx
      rw [hS_flat, hblk_t] at h1
      have h2 := congrArg (List.drop k) h1
      rw [List.drop_take, List.drop_drop] at h2
      exact h2
    have hH_t : (S.drop (tPos p)).take (d + 1) = subH α x j := by
      have h1 := congrArg (List.take (d + 1)) ht_slice
      rw [List.take_take, Nat.min_eq_left (by omega : d + 1 ≤ L - k)] at h1
      exact h1.trans (subH_eq α x j).symm
    have hH_q : (S.drop q).take (d + 1) = subH α x j := htake_eq.symm.trans hH_t
    -- Inspect block `b := q / L` and offset `off := q % L` of `q`.
    set b := q / L
    set off := q % L
    have hb_lt : b < allBlocks.length := by
      rw [hS_len, ← hblocks_len, Nat.mul_comm] at hq
      exact Nat.div_lt_of_lt_mul hq
    have hoff_lt : off < L := Nat.mod_lt q hL_pos
    have hq_eq : q = b * L + off := by
      have := Nat.div_add_mod q L
      rw [Nat.mul_comm] at this
      exact this.symm
    -- The character `S[q]` equals `H_{x, j}[0] = a_k`, forcing `off = k`.
    have hSq : S[q]'hq = LexAlpha.a ⟨k, hk_lt⟩ := by
      have h0 := congrArg (fun l => l[0]?) hH_q
      have hQx_k : (blockQ α x)[k]'(by rw [length_blockQ]; omega) = LexAlpha.a ⟨k, hk_lt⟩ := by
        rw [getElem_blockQ_lt hk_lt, getElem_lexBody hk_lt]
        have hlt_kx : bitRev α k < x := by
          have : 0 < 2 ^ j := Nat.two_pow_pos j
          change bitRev α (lexK α x j) < x
          omega
        simp only [hlt_kx, ↓reduceIte]
      simp only [subH_eq, List.getElem?_take, Nat.zero_lt_succ, ↓reduceIte, List.getElem?_drop,
        Nat.add_zero] at h0
      change S[q]? = (blockQ α x)[k]? at h0
      rw [List.getElem?_eq_getElem hq,
        List.getElem?_eq_getElem (by rw [length_blockQ]; omega : k < (blockQ α x).length),
        Option.some.injEq] at h0
      exact h0.trans hQx_k
    have hSq_blk :
        (allBlocks[b]'hb_lt)[off]'(by rw [hblocks_L _ (List.getElem_mem hb_lt)]; exact hoff_lt) =
          LexAlpha.a ⟨k, hk_lt⟩ := by
      have h1 := getElem_flatten_uniform hL_pos hblocks_L (p := q) (by rwa [hS_flat])
      have h2 := List.getElem_of_eq hS_flat (i := q) (by rwa [hS_flat])
      exact (h1.symm.trans h2).trans hSq
    -- Case split on whether `b < m - 1` (block `P_y` in `U`) or `b ≥ m - 1` (block `Q_y` in `V`).
    by_cases hbU : b < m - 1
    · have hblk_b : allBlocks[b]'hb_lt = blockP α (b + 1) := by
        simp only [allBlocks]
        rw [List.getElem_append_left (by simp only [List.length_map, length_sOrder]; omega),
          List.getElem_map, getElem_sOrder (by rw [length_sOrder]; omega)]
      have hoff_eq : off = k := by
        have h' := (List.getElem_of_eq hblk_b (i := off)
          (by rw [hblocks_L _ (List.getElem_mem hb_lt)]; exact hoff_lt)).symm.trans hSq_blk
        exact ((blockP_getElem_eq_a_iff _).mp h').1
      have hq_slice : (S.drop q).take (L - k) = (blockP α (b + 1)).drop k := by
        have h1 := drop_take_flatten_uniform hL_pos hblocks_L hb_lt
        rw [hS_flat, hblk_b] at h1
        have h2 := congrArg (List.drop k) h1
        rw [List.drop_take, List.drop_drop, show b * L + k = q by omega] at h2
        exact h2
      have hpre_P : subH α x j <+: (blockP α (b + 1)).drop k := by
        rw [List.prefix_iff_eq_take]
        have hH_len' : (subH α x j).length = d + 1 := by
          simp only [subH_eq, List.length_take, List.length_drop, length_blockQ]; omega
        rw [hH_len', ← hq_slice, List.take_take, Nat.min_eq_left (by omega : d + 1 ≤ L - k), hH_q]
      have hb1_lt : b + 1 < 2 ^ α := by change b < 2 ^ α - 1 at hbU; omega
      have hlt_blk :=
        ((lex_large_occurrences hval (y := b + 1) hb1_lt).2 hpre_P).2
      -- Extend `Q_x[k..m] < P_{b+1}[k..m]` to full suffixes `S.drop (tPos p) < S.drop q`.
      have hlt_full : S.drop (tPos p) < S.drop q := by
        rw [← List.take_append_drop (L - k) (S.drop (tPos p)),
          ← List.take_append_drop (L - k) (S.drop q), ht_slice, hq_slice]
        exact append_lt_append_of_lt_of_length_eq (by simp) hlt_blk
      exact lt_asymm hlt_q hlt_full
    · have hbV : b - (m - 1) < (tOrder α).length := by
        rw [hblocks_len] at hb_lt; rw [length_tOrder]; omega
      set y := (tOrder α)[b - (m - 1)]'hbV
      have hy_mem := mem_tOrder_iff.mp (List.getElem_mem hbV)
      have hblk_b : allBlocks[b]'hb_lt = blockQ α y := by
        simp only [allBlocks]
        rw [List.getElem_append_right (by simp only [List.length_map, length_sOrder]; omega),
          List.getElem_map]
        simp only [List.length_map, length_sOrder, show b - (2 ^ α - 1) = b - (m - 1) from rfl, y]
      have hoff_eq : off = k := by
        have h' := (List.getElem_of_eq hblk_b (i := off)
          (by rw [hblocks_L _ (List.getElem_mem hb_lt)]; exact hoff_lt)).symm.trans hSq_blk
        exact ((blockQ_getElem_eq_a_iff _).mp h').1
      have hne_b : b ≠ (m - 1) + p.1 := by
        intro heq_b
        have hq_eq_t : q = tPos p := by
          rw [heq_b, hoff_eq] at hq_eq
          exact hq_eq
        rw [hq_eq_t] at hlt_q
        exact lt_irrefl _ hlt_q
      have hne_yx : y ≠ x := by
        rw [hx_eq]
        intro heq_yx
        have hinj := (List.Nodup.getElem_inj_iff (nodup_tOrder α)).mp heq_yx
        omega
      have hq_slice : (S.drop q).take (L - k) = (blockQ α y).drop k := by
        have h1 := drop_take_flatten_uniform hL_pos hblocks_L hb_lt
        rw [hS_flat, hblk_b] at h1
        have h2 := congrArg (List.drop k) h1
        rw [List.drop_take, List.drop_drop, show b * L + k = q by omega] at h2
        exact h2
      have hpre_Q : subH α x j <+: (blockQ α y).drop k := by
        rw [List.prefix_iff_eq_take]
        have hH_len' : (subH α x j).length = d + 1 := by
          simp only [subH_eq, List.length_take, List.length_drop, length_blockQ]; omega
        rw [hH_len', ← hq_slice, List.take_take, Nat.min_eq_left (by omega : d + 1 ≤ L - k), hH_q]
      have hlt_blk := ((lex_large_occurrences hval hy_mem.2).1 hpre_Q hne_yx).2
      have hlt_full : S.drop (tPos p) < S.drop q := by
        rw [← List.take_append_drop (L - k) (S.drop (tPos p)),
          ← List.take_append_drop (L - k) (S.drop q), ht_slice, hq_slice]
        exact append_lt_append_of_lt_of_length_eq (by simp) hlt_blk
      exact lt_asymm hlt_q hlt_full
  -- By `lex_parse_boundary`, each `p ∈ validPairs` yields a non-last phrase ending in
  -- `[tPos p, tPos p + lexD α p.2)`.
  have hphrase_exists : ∀ p ∈ validPairs,
      ∃ i, ∃ hi : i < ws.length - 1,
        tPos p ≤ phraseStart ws i + (ws[i]'(by omega)).length - 1 ∧
        phraseStart ws i + (ws[i]'(by omega)).length - 1 < tPos p + lexD α p.2 := by
    intro p hp
    obtain ⟨_, _, _, _, ht_S⟩ := hpair_valid p hp
    have hd_ge1 : 1 ≤ lexD α p.2 := one_le_lexD α p.2
    have ht_lt : tPos p < ws.flatten.length := by rw [hflat]; omega
    obtain ⟨i, hi, hi_lo, hi_hi⟩ := exists_phrase_containing ht_lt
    have hpos_i : 1 ≤ ws[i].length := List.length_pos_of_ne_nil (hne _ (List.getElem_mem hi))
    have he_lt := lex_parse_boundary hd_ge1 (hlcp_bound p hp) hi hi_lo hi_hi
    have hi_not_last : i < ws.length - 1 := by
      by_contra hge
      have hi_eq : i = ws.length - 1 := by omega
      have hsum : phraseStart ws i + ws[i].length = S.length := by
        rw [← hflat, ← phraseStart_succ ws hi, show i + 1 = ws.length by omega,
          phraseStart_of_length_le ws le_rfl]
      change phraseStart ws i + ws[i].length - 1 < tPos p + lexD α p.2 at he_lt
      omega
    exact ⟨i, hi_not_last, by omega, he_lt⟩
  choose f hf_lt hf_lo hf_hi using fun p (hp : p ∈ validPairs) => hphrase_exists p hp
  -- Disjointness of intervals `[tPos p, tPos p + lexD α p.2)` implies `f` is injective.
  have hinj : Set.InjOn (fun p => if hp : p ∈ validPairs then f p hp else 0) validPairs := by
    intro p₁ hp₁ p₂ hp₂ heq
    rw [Finset.mem_coe] at hp₁ hp₂
    simp only [hp₁, hp₂, ↓reduceDIte] at heq
    set i := f p₁ hp₁
    have hi_lt : i < ws.length := by have := hf_lt p₁ hp₁; omega
    set e := phraseStart ws i + ws[i].length - 1
    have h1_lo : tPos p₁ ≤ e := hf_lo p₁ hp₁
    have h1_hi : e < tPos p₁ + lexD α p₁.2 := hf_hi p₁ hp₁
    have h2_lo : tPos p₂ ≤ e := by
      have h := hf_lo p₂ hp₂; simpa only [← heq, i, e] using h
    have h2_hi : e < tPos p₂ + lexD α p₂.2 := by
      have h := hf_hi p₂ hp₂; simpa only [← heq, i, e] using h
    obtain ⟨_, _, hval₁, ht1_blk, _⟩ := hpair_valid p₁ hp₁
    obtain ⟨_, _, hval₂, ht2_blk, _⟩ := hpair_valid p₂ hp₂
    by_contra hne_p
    rcases lt_trichotomy p₁.1 p₂.1 with hlt1 | heq1 | hgt1
    · have hle : ((m - 1) + p₁.1) * L + m ≤ ((m - 1) + p₂.1) * L := by
        calc ((m - 1) + p₁.1) * L + m ≤ ((m - 1) + p₁.1 + 1) * L := by ring_nf; omega
          _ ≤ ((m - 1) + p₂.1) * L := Nat.mul_le_mul_right L (by omega)
      have h2_blk : ((m - 1) + p₂.1) * L ≤ tPos p₂ := by dsimp only [tPos]; omega
      omega
    · cases p₁ with | mk idx₁ j₁ =>
      cases p₂ with | mk idx₂ j₂ =>
      dsimp only at heq1 h1_lo h1_hi h2_lo h2_hi hval₁ hval₂
      subst heq1
      have hj_ne : j₁ ≠ j₂ := fun h => hne_p (by subst h; rfl)
      have hdisj_same (ja jb : ℕ) (hva : IsValidLexPair α (xAt idx₁) ja)
          (hvb : IsValidLexPair α (xAt idx₁) jb) (hjlt : ja < jb) :
          lexK α (xAt idx₁) ja + lexD α ja ≤ lexK α (xAt idx₁) jb := by
        have hva' := isValidLexPair_iff.mp hva
        have hvb' := isValidLexPair_iff.mp hvb
        have hgap : ja + 2 ≤ jb := by
          by_contra hnot
          have hjb_eq : jb = ja + 1 := by omega
          have h1 := hva'.2.2
          have h2 := hvb'.2.2
          rw [hjb_eq, Nat.pow_succ, ← Nat.div_div_eq_div_mul] at h2
          omega
        have hd_le : 4 * lexD α jb ≤ lexD α ja := by
          rw [lexD_eq, lexD_eq]
          have h4 : 4 * 2 ^ (α - jb - 2) = 2 ^ (α - jb - 2 + 2) := by rw [Nat.pow_add]; ring
          rw [h4]
          exact Nat.pow_le_pow_right (by omega) (by omega)
        have ha_eq := (validLexPair_props hva).2.2.2.2.2.1
        have hb_eq := (validLexPair_props hvb).2.2.2.2.2.1
        omega
      rcases lt_or_gt_of_ne hj_ne with hlt2 | hgt2
      · have hdisj := hdisj_same j₁ j₂ hval₁ hval₂ hlt2
        dsimp only [tPos] at h1_hi h2_lo
        omega
      · have hdisj := hdisj_same j₂ j₁ hval₂ hval₁ hgt2
        dsimp only [tPos] at h2_hi h1_lo
        omega
    · have hle : ((m - 1) + p₂.1) * L + m ≤ ((m - 1) + p₁.1) * L := by
        calc ((m - 1) + p₂.1) * L + m ≤ ((m - 1) + p₂.1 + 1) * L := by ring_nf; omega
          _ ≤ ((m - 1) + p₁.1) * L := Nat.mul_le_mul_right L (by omega)
      have h1_blk : ((m - 1) + p₁.1) * L ≤ tPos p₁ := by dsimp only [tPos]; omega
      omega
  have hcard_le : validPairs.card ≤ ws.length - 1 := by
    rw [← Finset.card_range (ws.length - 1)]
    refine Finset.card_le_card_of_injOn
      (fun p => if hp : p ∈ validPairs then f p hp else 0) ?_ hinj
    intro p hp
    rw [Finset.mem_coe] at hp ⊢
    simp only [hp, ↓reduceDIte, Finset.mem_range]
    exact hf_lt p hp
  -- Compute `validPairs.card = 2 ^ α * (α - 1) / 4`.
  have hcard_eq : validPairs.card = 2 ^ α * (α - 1) / 4 := by
    set target := ((Finset.range m) ×ˢ Finset.range (α - 1)).filter
      (fun p => (p.1 / 2 ^ p.2) % 4 = 1)
    have hbij1 : validPairs.card = target.card := by
      refine Finset.card_bij (fun p _ => (xAt p.1, p.2)) ?_ ?_ ?_
      · intro p hp
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp ⊢
        have hx_eq : xAt p.1 = (tOrder α)[p.1]'hp.1.1 := by
          simp [xAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp.1.1]
        have hx_in : xAt p.1 ∈ tOrder α := by rw [hx_eq]; exact List.getElem_mem hp.1.1
        have hx_mem := mem_tOrder_iff.mp hx_in
        exact ⟨⟨hx_mem.2, hp.1.2⟩, hp.2⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        rw [Prod.mk.injEq] at heq
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp₁ hp₂
        have hx₁ : xAt p₁.1 = (tOrder α)[p₁.1]'hp₁.1.1 := by
          simp [xAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp₁.1.1]
        have hx₂ : xAt p₂.1 = (tOrder α)[p₂.1]'hp₂.1.1 := by
          simp [xAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp₂.1.1]
        rw [hx₁, hx₂] at heq
        have h1 := (List.Nodup.getElem_inj_iff (nodup_tOrder α)).mp heq.1
        exact Prod.ext h1 heq.2
      · intro q hq
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hq
        have hq1_pos : 1 ≤ q.1 := by
          by_contra h0
          have hq0 : q.1 = 0 := by omega
          rw [hq0, Nat.zero_div] at hq
          omega
        have hmem : q.1 ∈ tOrder α := mem_tOrder_iff.mpr ⟨hq1_pos, hq.1.1⟩
        rw [List.mem_iff_getElem] at hmem
        obtain ⟨idx, hidx, hidx_eq⟩ := hmem
        have hx_eq : xAt idx = q.1 := by
          simp [xAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, hidx_eq]
        refine ⟨(idx, q.2), ?_, Prod.ext hx_eq rfl⟩
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
        exact ⟨⟨hidx, hq.1.2⟩, by simpa [hx_eq] using hq.2⟩
    rw [hbij1]
    -- Count `target` by summing over `j ∈ Finset.range (α - 1)`.
    have hsum_target : target.card =
        ∑ j ∈ Finset.range (α - 1),
          ((Finset.range m).filter (fun x => (x / 2 ^ j) % 4 = 1)).card := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product_right]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [hsum_target]
    have hslice_card : ∀ j ∈ Finset.range (α - 1),
        ((Finset.range m).filter (fun x => (x / 2 ^ j) % 4 = 1)).card = 2 ^ (α - 2) := by
      intro j hj
      rw [Finset.mem_range] at hj
      have hpow_prod : (Finset.range (2 ^ (α - j - 2)) ×ˢ Finset.range (2 ^ j)).card =
          2 ^ (α - 2) := by
        rw [Finset.card_product, Finset.card_range, Finset.card_range, ← Nat.pow_add]
        congr 1; omega
      rw [← hpow_prod]
      refine Finset.card_bij (fun x _ => (x / 2 ^ (j + 2), x % 2 ^ j)) ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_filter, Finset.mem_range] at hx
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
        refine ⟨?_, Nat.mod_lt x (Nat.two_pow_pos j)⟩
        have hpow : m = 2 ^ (α - j - 2) * 2 ^ (j + 2) := by
          change 2 ^ α = _; rw [← Nat.pow_add]; congr 1; omega
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
        omega
      · intro x hx y hy hxy
        rw [Prod.mk.injEq] at hxy
        rw [Finset.mem_filter, Finset.mem_range] at hx hy
        have hdecomp (z : ℕ) (hz : (z / 2 ^ j) % 4 = 1) :
            z = (z / 2 ^ (j + 2)) * 2 ^ (j + 2) + 2 ^ j + z % 2 ^ j := by
          have h1 := Nat.div_add_mod z (2 ^ j)
          have hpow : 2 ^ (j + 2) = 2 ^ j * 4 := by rw [Nat.pow_add]
          have hA : z / 2 ^ (j + 2) = (z / 2 ^ j) / 4 := by rw [hpow, Nat.div_div_eq_div_mul]
          have hdiv : z / 2 ^ j = 4 * (z / 2 ^ (j + 2)) + 1 := by omega
          rw [hdiv] at h1
          calc z = 2 ^ j * (4 * (z / 2 ^ (j + 2)) + 1) + z % 2 ^ j := h1.symm
            _ = (z / 2 ^ (j + 2)) * (2 ^ j * 4) + 2 ^ j + z % 2 ^ j := by ring
            _ = (z / 2 ^ (j + 2)) * 2 ^ (j + 2) + 2 ^ j + z % 2 ^ j := by rw [hpow]
        rw [hdecomp x hx.2, hdecomp y hy.2, hxy.1, hxy.2]
      · intro ab hab
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hab
        set z := ab.1 * 2 ^ (j + 2) + 2 ^ j + ab.2
        have h2j : 0 < 2 ^ j := Nat.two_pow_pos j
        have hpow : 2 ^ (j + 2) = 4 * 2 ^ j := by rw [Nat.pow_add]; ring
        have hz_div_j : z / 2 ^ j = 4 * ab.1 + 1 := by
          have hz_eq : z = (4 * ab.1 + 1) * 2 ^ j + ab.2 := by
            change ab.1 * 2 ^ (j + 2) + 2 ^ j + ab.2 = _; rw [hpow]; ring
          rw [hz_eq, Nat.mul_comm, Nat.mul_add_div h2j, Nat.div_eq_of_lt hab.2, Nat.add_zero]
        have hz_mod_j : z % 2 ^ j = ab.2 := by
          have hz_eq : z = (4 * ab.1 + 1) * 2 ^ j + ab.2 := by
            change ab.1 * 2 ^ (j + 2) + 2 ^ j + ab.2 = _; rw [hpow]; ring
          rw [hz_eq, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hab.2]
        have hz_div_j2 : z / 2 ^ (j + 2) = ab.1 := by
          rw [show 2 ^ (j + 2) = 2 ^ j * 4 by rw [Nat.pow_add],
            ← Nat.div_div_eq_div_mul, hz_div_j]
          omega
        refine ⟨z, ?_, Prod.ext hz_div_j2 hz_mod_j⟩
        rw [Finset.mem_filter, Finset.mem_range]
        refine ⟨?_, by rw [hz_div_j]; omega⟩
        have hpow_m : m = 2 ^ (α - j - 2) * 2 ^ (j + 2) := by
          change 2 ^ α = _; rw [← Nat.pow_add]; congr 1; omega
        have hle : (ab.1 + 1) * 2 ^ (j + 2) ≤ 2 ^ (α - j - 2) * 2 ^ (j + 2) :=
          Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, Nat.one_mul, hpow] at hle
        rw [hpow] at hpow_m
        have hz_lt : z < ab.1 * (4 * 2 ^ j) + 4 * 2 ^ j := by
          change ab.1 * 2 ^ (j + 2) + 2 ^ j + ab.2 < _; rw [hpow]; omega
        omega
    rw [Finset.sum_congr rfl hslice_card, Finset.sum_const, Finset.card_range, smul_eq_mul]
    have hpow4 : 2 ^ α = 4 * 2 ^ (α - 2) := by
      conv_lhs => rw [show α = (α - 2) + 2 by omega, Nat.pow_add]
      ring
    rw [hpow4, show 4 * 2 ^ (α - 2) * (α - 1) = 4 * ((α - 1) * 2 ^ (α - 2)) by ring,
      Nat.mul_div_right _ (by omega)]
  omega

end BoundVUV

/-! ## Theorem `thm:lex_lz_lowerbound` and Corollary `Ratio_{v,z}(n) ∈ Θ(log n)` -/

section LexLzLowerBound

private def lexWithTopToFin (m : ℕ) : WithTop (LexAlpha m) → Fin (3 * m + 3) :=
  WithTop.recTopCoe ⟨3 * m + 2, by omega⟩ (fun c => ⟨lexRank m c, by
    have := lexRank_lt m c; omega⟩)

private theorem lexWithTopToFin_strictMono (m : ℕ) : StrictMono (lexWithTopToFin m) := by
  intro a b' hab
  induction a using WithTop.recTopCoe with
  | top => exact (not_top_lt hab).elim
  | coe a =>
    induction b' using WithTop.recTopCoe with
    | top =>
      change (⟨lexRank m a, _⟩ : Fin (3 * m + 3)) < ⟨3 * m + 2, _⟩
      exact Fin.mk_lt_mk.mpr (lexRank_lt m a)
    | coe b' =>
      change (⟨lexRank m a, _⟩ : Fin (3 * m + 3)) < ⟨lexRank m b', _⟩
      exact Fin.mk_lt_mk.mpr (lexAlpha_lt_iff.mp (WithTop.coe_lt_coe.mp hab))

/-- Strictly monotone embedding of `WithTop (LexAlpha m)` into any infinite linear order `γ`. -/
theorem exists_strictMono_withTop_lexAlpha (γ : Type*) [LinearOrder γ] [Infinite γ] (m : ℕ) :
    ∃ f : WithTop (LexAlpha m) → γ, StrictMono f := by
  obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq γ (3 * m + 3)
  let e : Fin (3 * m + 3) ↪o γ := s.orderEmbOfFin hs
  exact ⟨fun c => e (lexWithTopToFin m c), e.strictMono.comp (lexWithTopToFin_strictMono m)⟩

/-- **Theorem `thm:lex_lz_lowerbound`** (`main.tex` lines 858--880):
For every infinite linearly ordered alphabet `γ`, there exist `c > 0` and `N` such that for
every `n ≥ N`, there exists a string `W : List γ` of length `n` with
`v(W) / z(W) ≥ c * log n`. -/
theorem lex_lz_lowerbound {γ : Type*} [LinearOrder γ] [Infinite γ] :
    ∃ c > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N,
      ∃ W : List γ, W.length = n ∧
        c * Real.log (n : ℝ) ≤ (lexParseSize W : ℝ) / (lzSize W : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨1 / (144 * Real.log 2), by positivity, 126, fun n hn => ?_⟩
  set α := Nat.log 4 (n / 2 + 1)
  have hα3 : 3 ≤ α := Nat.le_log_of_pow_le (by omega) (by omega)
  have hpow_le : 4 ^ α ≤ n / 2 + 1 := Nat.pow_log_le_self 4 (by omega)
  have hpow_gt : n / 2 + 1 < 4 ^ (α + 1) := Nat.lt_pow_succ_log_self (by omega) _
  set nα := 2 * (4 ^ α - 1)
  have hnα_le : nα ≤ n := by omega
  set ℓ := n - nα
  set m := 2 ^ α
  have hm8 : 8 ≤ m := by
    calc 8 = 2 ^ 3 := by ring
      _ ≤ 2 ^ α := Nat.pow_le_pow_right (by omega) hα3
  obtain ⟨f, hf⟩ := exists_strictMono_withTop_lexAlpha γ (2 ^ α)
  set UV := strU α ++ strV α
  set UV_top : List (WithTop (LexAlpha (2 ^ α))) := UV.map WithTop.some
  set W₀ : List (WithTop (LexAlpha (2 ^ α))) := UV_top ++ List.replicate ℓ ⊤
  refine ⟨W₀.map f, ?_, ?_⟩
  · simp only [List.length_map, List.length_append, List.length_replicate, W₀, UV_top, UV,
      length_strU_eq_four_pow_sub_one, length_strV_eq_four_pow_sub_one]
    omega
  · -- Verify the uniqueness of the last character of `UV` (`dollarV` of the last block of `V`).
    have hUV_len : UV.length = nα := by
      simp only [List.length_append, UV, length_strU_eq_four_pow_sub_one,
        length_strV_eq_four_pow_sub_one]
      omega
    have hUV_ne : UV ≠ [] := List.ne_nil_of_length_pos (by rw [hUV_len]; omega)
    have hUV_top_ne : UV_top ≠ [] := fun h => hUV_ne (List.map_eq_nil_iff.mp h)
    set L := m + 1
    have hL_pos : 0 < L := Nat.succ_pos _
    set allBlocks : List (List (LexAlpha (2 ^ α))) :=
      (sOrder α).map (blockP α) ++ (tOrder α).map (blockQ α)
    have hUV_flat : allBlocks.flatten = UV := by
      simp [allBlocks, UV, strU_eq, strV_eq, List.flatten_append]
    have hblocks_L : ∀ b ∈ allBlocks, b.length = L := by
      intro b hb
      rw [List.mem_append] at hb
      rcases hb with hb | hb <;> rw [List.mem_map] at hb <;> rcases hb with ⟨x, _, rfl⟩
      · exact length_blockP α x
      · exact length_blockQ α x
    have hblocks_len : allBlocks.length = 2 * (m - 1) := by
      simp only [allBlocks, List.length_append, List.length_map, length_sOrder, length_tOrder]
      omega
    have hUV_len2 : UV.length = 2 * (m - 1) * L := by
      rw [← hUV_flat, length_flatten_uniform hblocks_L, hblocks_len]
    -- Last character of `UV` is `dollarV y_last` where `y_last = (tOrder α)[m - 2]`.
    have hlast_idx : m - 2 < (tOrder α).length := by rw [length_tOrder]; omega
    set y_last := (tOrder α)[m - 2]'hlast_idx
    have hy_last_mem := mem_tOrder_iff.mp (List.getElem_mem hlast_idx)
    have hUV_last : UV[UV.length - 1]'(by rw [hUV_len]; omega) =
        LexAlpha.dollarV ⟨y_last, hy_last_mem.2⟩ := by
      have h1 := getElem_flatten_uniform hL_pos hblocks_L (p := UV.length - 1)
        (by rw [hUV_flat]; omega)
      have h2 := List.getElem_of_eq hUV_flat (i := UV.length - 1) (by rw [hUV_flat]; omega)
      rw [← h2, h1]
      have hdecomp : UV.length - 1 = (2 * (m - 1) - 1) * L + m := by
        rw [hUV_len2]
        have : 2 * (m - 1) * L = (2 * (m - 1) - 1) * L + L := by
          conv_lhs => rw [show 2 * (m - 1) = (2 * (m - 1) - 1) + 1 by omega, Nat.add_mul,
            Nat.one_mul]
        omega
      have hdiv : (UV.length - 1) / L = 2 * (m - 1) - 1 := by
        rw [hdecomp, Nat.mul_comm, Nat.mul_add_div hL_pos, Nat.div_eq_of_lt (by omega),
          Nat.add_zero]
      have hmod : (UV.length - 1) % L = m := by
        rw [hdecomp, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hblk_last : allBlocks[(UV.length - 1) / L]'(by rw [hblocks_len, hdiv]; omega) =
          blockQ α y_last := by
        simp only [hdiv, allBlocks]
        rw [List.getElem_append_right (by simp only [List.length_map, length_sOrder]; omega),
          List.getElem_map]
        simp only [List.length_map, length_sOrder,
          show 2 * (m - 1) - 1 - (2 ^ α - 1) = m - 2 by omega, y_last]
      have h3 := List.getElem_of_eq hblk_last (i := (UV.length - 1) % L)
        (by rw [hblocks_L _ (List.getElem_mem _)]; exact Nat.mod_lt _ hL_pos)
      rw [h3]
      simpa only [hmod] using getElem_blockQ_last hy_last_mem.2
    have hUV_unique_last : ∀ i (hi : i < UV.length - 1),
        UV[i]'(by omega) ≠ UV[UV.length - 1]'(by rw [hUV_len]; omega) := by
      intro i hi heq
      rw [hUV_last] at heq
      have h1 := getElem_flatten_uniform hL_pos hblocks_L (p := i) (by rw [hUV_flat]; omega)
      have h2 := List.getElem_of_eq hUV_flat (i := i) (by rw [hUV_flat]; omega)
      have heq' := (h1.symm.trans h2).trans heq
      set b := i / L
      set off := i % L
      have hb_lt : b < allBlocks.length := by
        rw [hUV_len2, ← hblocks_len, Nat.mul_comm] at hi
        exact Nat.div_lt_of_lt_mul (by omega)
      have hoff_lt : off < L := Nat.mod_lt i hL_pos
      by_cases hbU : b < m - 1
      · have hblk : allBlocks[b]'hb_lt = blockP α (b + 1) := by
          simp only [allBlocks]
          rw [List.getElem_append_left (by simp only [List.length_map, length_sOrder]; omega),
            List.getElem_map, getElem_sOrder (by rw [length_sOrder]; omega)]
        have heq'' := (List.getElem_of_eq hblk (i := off)
          (by rw [hblocks_L _ (List.getElem_mem hb_lt)]; exact hoff_lt)).symm.trans heq'
        by_cases hoff_m : off < m
        · rw [getElem_blockP_lt hoff_m, getElem_lexBody hoff_m] at heq''
          split_ifs at heq''
        · have hoff_eq : off = m := by omega
          have heq''' : (blockP α (b + 1))[2 ^ α]'(by rw [length_blockP]; omega) =
              LexAlpha.dollarV ⟨y_last, hy_last_mem.2⟩ := by
            simpa only [hoff_eq] using heq''
          rw [getElem_blockP_last (by omega : b + 1 < 2 ^ α)] at heq'''
          cases heq'''
      · have hbV : b - (m - 1) < (tOrder α).length := by
          rw [hblocks_len] at hb_lt; rw [length_tOrder]; omega
        set y := (tOrder α)[b - (m - 1)]'hbV
        have hy_mem := mem_tOrder_iff.mp (List.getElem_mem hbV)
        have hblk : allBlocks[b]'hb_lt = blockQ α y := by
          simp only [allBlocks]
          rw [List.getElem_append_right (by simp only [List.length_map, length_sOrder]; omega),
            List.getElem_map]
          simp only [List.length_map, length_sOrder,
            show b - (2 ^ α - 1) = b - (m - 1) from rfl, y]
        have heq'' := (List.getElem_of_eq hblk (i := off)
          (by rw [hblocks_L _ (List.getElem_mem hb_lt)]; exact hoff_lt)).symm.trans heq'
        by_cases hoff_m : off < m
        · rw [getElem_blockQ_lt hoff_m, getElem_lexBody hoff_m] at heq''
          split_ifs at heq''
        · have hoff_eq : off = m := by omega
          have heq''' : (blockQ α y)[2 ^ α]'(by rw [length_blockQ]; omega) =
              LexAlpha.dollarV ⟨y_last, hy_last_mem.2⟩ := by
            simpa only [hoff_eq] using heq''
          rw [getElem_blockQ_last hy_mem.2] at heq'''
          simp only [LexAlpha.dollarV.injEq, Fin.ext_iff] at heq'''
          have hidx_eq : b - (m - 1) = m - 2 :=
            (List.Nodup.getElem_inj_iff (nodup_tOrder α)).mp heq'''
          have hq : L * b + off = i := Nat.div_add_mod i L
          have hb_eq : b = 2 * (m - 1) - 1 := by omega
          rw [hb_eq, hoff_eq, Nat.mul_comm] at hq
          have hi_eq : i = 2 * (m - 1) * L - 1 := by
            have hstep : 2 * (m - 1) * L = (2 * (m - 1) - 1) * L + L := by
              conv_lhs => rw [show 2 * (m - 1) = (2 * (m - 1) - 1) + 1 by omega, Nat.add_mul,
                Nat.one_mul]
            omega
          omega
    -- Apply `lexParseSize_append_replicate_max` to `UV_top` and `⊤`.
    have hcoe_mono : StrictMono (WithTop.some : LexAlpha (2 ^ α) → WithTop (LexAlpha (2 ^ α))) :=
      fun _ _ h => WithTop.coe_lt_coe.mpr h
    have hv_lb : 2 ^ α * (α - 1) / 4 + 1 ≤ lexParseSize (W₀.map f) := by
      rw [lexParseSize_map_strictMono hf]
      have hpad := (lexParseSize_append_replicate_max hUV_top_ne
        (c := (⊤ : WithTop (LexAlpha (2 ^ α))))
        (fun i hi => by
          simp only [UV_top, List.length_map] at hi ⊢
          simp only [List.getElem_map]
          intro h
          exact hUV_unique_last i hi (WithTop.coe_eq_coe.mp h))
        (fun a ha => by
          rw [List.mem_map] at ha
          rcases ha with ⟨c, _, rfl⟩
          exact WithTop.coe_lt_top c) ℓ).1
      change lexParseSize (UV.map WithTop.some) ≤ lexParseSize W₀ at hpad
      rw [lexParseSize_map_strictMono hcoe_mono] at hpad
      exact (v_UV (by omega)).trans hpad
    have hz_ub : lzSize (W₀.map f) ≤ 8 * 2 ^ α - 6 := by
      rw [lzSize_map_injective hf.injective]
      have h1 := lzSize_append_le UV_top (List.replicate ℓ (⊤ : WithTop (LexAlpha (2 ^ α))))
      change lzSize W₀ ≤ lzSize (UV.map WithTop.some) + lzSize (List.replicate ℓ ⊤) at h1
      rw [lzSize_map_injective hcoe_mono.injective] at h1
      have h2 := z_UV (α := α) (by omega)
      change lzSize UV ≤ 8 * 2 ^ α - 8 at h2
      have h3 := lzSize_replicate_le_two ℓ (⊤ : WithTop (LexAlpha (2 ^ α)))
      omega
    have hz_pos : (0 : ℝ) < (lzSize (W₀.map f) : ℝ) := by
      have hne : W₀.map f ≠ [] := List.ne_nil_of_length_pos (by
        simp only [List.length_map, List.length_append, List.length_replicate, W₀, UV_top, hUV_len]
        omega)
      exact_mod_cast lzSize_pos hne
    have hn_lt : n < 2 ^ (3 * α) := by
      have h1 : 4 ^ (α + 1) = 2 ^ (2 * α + 2) := by
        rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← Nat.pow_mul, show 2 * (α + 1) = 2 * α + 2 by ring]
      have h2 : 2 * 4 ^ (α + 1) = 2 ^ (2 * α + 3) := by
        rw [h1]
        conv_rhs => rw [show 2 * α + 3 = (2 * α + 2) + 1 by omega, Nat.pow_succ]
        ring
      have h3 : 2 ^ (2 * α + 3) ≤ 2 ^ (3 * α) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hlog_le : Real.log (n : ℝ) ≤ 3 * (α : ℝ) * Real.log 2 := by
      have hle : (n : ℝ) ≤ (2 : ℝ) ^ (3 * α) := by exact_mod_cast hn_lt.le
      have h := Real.log_le_log (by positivity) hle
      rw [Real.log_pow] at h
      push_cast at h
      linarith
    have hv_real : (2 ^ α : ℝ) * ((α - 1 : ℕ) : ℝ) / 4 ≤ (lexParseSize (W₀.map f) : ℝ) := by
      have hdiv : 4 * (2 ^ α * (α - 1) / 4) = 2 ^ α * (α - 1) := by
        have h4 : 4 ∣ 2 ^ α := by
          rw [show (4 : ℕ) = 2 ^ 2 from rfl]
          exact Nat.pow_dvd_pow 2 (by omega)
        rcases h4 with ⟨q, hq⟩
        rw [hq, show 4 * q * (α - 1) = 4 * (q * (α - 1)) by ring, Nat.mul_div_right _ (by omega)]
      have hnat : 2 ^ α * (α - 1) ≤ 4 * lexParseSize (W₀.map f) := by omega
      have hcast : (2 ^ α : ℝ) * ((α - 1 : ℕ) : ℝ) ≤ 4 * (lexParseSize (W₀.map f) : ℝ) := by
        exact_mod_cast hnat
      linarith
    have hz_real : (lzSize (W₀.map f) : ℝ) ≤ 8 * (2 ^ α : ℝ) := by
      have hnat : lzSize (W₀.map f) ≤ 8 * 2 ^ α := by omega
      exact_mod_cast hnat
    have hα_sub : (2 : ℝ) * (α : ℝ) ≤ 3 * ((α - 1 : ℕ) : ℝ) := by
      have hnat : 2 * α ≤ 3 * (α - 1) := by omega
      exact_mod_cast hnat
    rw [le_div_iff₀ hz_pos]
    have hcoeff : 1 / (144 * Real.log 2) * Real.log (n : ℝ) ≤ ((α - 1 : ℕ) : ℝ) / 32 := by
      have hmul : 1 / (144 * Real.log 2) * Real.log (n : ℝ) ≤
          1 / (144 * Real.log 2) * (3 * (α : ℝ) * Real.log 2) :=
        mul_le_mul_of_nonneg_left hlog_le (by positivity)
      have hsimp : 1 / (144 * Real.log 2) * (3 * (α : ℝ) * Real.log 2) = (α : ℝ) / 48 := by
        field_simp; ring
      linarith
    calc
      1 / (144 * Real.log 2) * Real.log (n : ℝ) * (lzSize (W₀.map f) : ℝ)
        ≤ (((α - 1 : ℕ) : ℝ) / 32) * (lzSize (W₀.map f) : ℝ) :=
          mul_le_mul_of_nonneg_right hcoeff hz_pos.le
      _ ≤ (((α - 1 : ℕ) : ℝ) / 32) * (8 * (2 ^ α : ℝ)) :=
          mul_le_mul_of_nonneg_left hz_real (by positivity)
      _ = (2 ^ α : ℝ) * ((α - 1 : ℕ) : ℝ) / 4 := by ring
      _ ≤ (lexParseSize (W₀.map f) : ℝ) := hv_real

/-- **Corollary (Worst-Case Ratio of the Lex-Parse to the LZ Factorization)**
(`main.tex` lines 883--885): `Ratio_{v,z}(n) ∈ Θ(log n)`. -/
theorem ratio_v_z_isTheta {γ : Type*} [LinearOrder γ] [Infinite γ] :
    (fun n : ℕ =>
      worstCaseRatio (fun S : List γ => (lexParseSize S : ℝ))
        (fun S : List γ => (lzSize S : ℝ)) n) =Θ[atTop]
      (fun n : ℕ => Real.log (n : ℝ)) := by
  refine isTheta_log_of_isBigO_and_lower (ratio_v_z_isBigO (α := γ)) ?_
  obtain ⟨c, hc, N, hN⟩ := lex_lz_lowerbound (γ := γ)
  refine ⟨c, hc, max N 2, fun n hn => ?_⟩
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  obtain ⟨W, hlen, hratio⟩ := hN n (le_trans (le_max_left _ _) hn)
  refine hratio.trans
    (le_worstCaseRatio (f := fun S : List γ => (lexParseSize S : ℝ))
      (g := fun S : List γ => (lzSize S : ℝ))
      (M := (21 / Real.log 2) * Real.log (n : ℝ)) (fun S hlen' => ?_) hlen)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hS_ne : S ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hz_pos : (0 : ℝ) < (lzSize S : ℝ) := by exact_mod_cast lzSize_pos hS_ne
  rw [div_le_iff₀ hz_pos]
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hcoeff : 0 ≤ (21 / Real.log 2) * Real.log (n : ℝ) := by positivity
  calc
    (lexParseSize S : ℝ)
      ≤ (21 / Real.log 2) * substringComplexity S * Real.log (S.length : ℝ) :=
        lexParseSize_le_delta_log (by omega)
    _ = (21 / Real.log 2) * substringComplexity S * Real.log (n : ℝ) := by rw [hlen']
    _ ≤ (21 / Real.log 2) * (lzSize S : ℝ) * Real.log (n : ℝ) := by
        have := substringComplexity_le_lzSize S; nlinarith
    _ = (21 / Real.log 2) * Real.log (n : ℝ) * (lzSize S : ℝ) := by ring

end LexLzLowerBound

end Papers.arxiv_2608_03351
