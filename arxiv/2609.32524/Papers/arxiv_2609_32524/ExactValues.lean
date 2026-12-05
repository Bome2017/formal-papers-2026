module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajay Kumar, Rajiv Kumar, Paramhans
   Kushwaha, "The Waldschmidt constant of square-free principal Borel ideals", arXiv:2609.32524,
   https://arxiv.org/abs/2609.32524. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_32524.LowerBound

import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.IntervalCases

/-!
# Exact Values and Rational Realization for Square-Free Principal Borel Ideals

Formalization of Section 5 of `sfBorel.tex` (`arXiv:2609.32524`):
- Equality criterion attaining the general lower bound (`waldschmidtConstant_eq_lowerBound`);
- Truncation corollary (`waldschmidtConstant_eq_of_truncation`) and prefix characterization
  (`tPrimeList_isPrefix_gapList_iff`);
- Concrete Section 5 examples (`example_eq_lowerBound_family`, `example_cor_fin20`);
- Auxiliary integer sequences (`seqA`, `seqB`) and rational realization
  (`exists_sfPrincipalBorel_waldschmidtConstant_eq`).

All results use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2609_32524

open MvPolynomial

/-! ### 1. Equality theorem and truncation corollary -/

section EqualityTheorem

private lemma mem_tailInterval_iff_lt_oneIdx {n : ℕ} (σ : Finset (Fin n)) (r : Fin σ.card)
    (v : Fin n) : v ∈ tailInterval σ r ↔ r.1 ≤ v.1 ∧ v.1 < oneIdx σ r := by
  rw [mem_tailInterval_iff_oneIdx]; omega

private lemma card_filter_ico_fin {n : ℕ} (a b : ℕ) (hbn : b ≤ n) :
    (Finset.univ.filter fun v : Fin n ↦ a ≤ v.1 ∧ v.1 < b).card = b - a := by
  have himg : (Finset.univ.filter fun v : Fin n ↦ a ≤ v.1 ∧ v.1 < b).image Fin.val =
      Finset.Ico a b := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
    exact ⟨fun ⟨v, hv, hvx⟩ ↦ hvx ▸ hv, fun ⟨h1, h2⟩ ↦ ⟨⟨x, h2.trans_le hbn⟩, ⟨h1, h2⟩, rfl⟩⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Nat.card_Ico]

private lemma card_tailInterval_filter_ico {n : ℕ} (σ : Finset (Fin n)) (r : Fin σ.card)
    (a b : ℕ) :
    ((tailInterval σ r).filter fun v : Fin n ↦ a ≤ v.1 ∧ v.1 < b).card =
      min b (oneIdx σ r) - max a r.1 := by
  have himg : ((tailInterval σ r).filter fun v : Fin n ↦ a ≤ v.1 ∧ v.1 < b).image Fin.val =
      Finset.Ico (max a r.1) (min b (oneIdx σ r)) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, mem_tailInterval_iff_lt_oneIdx,
      Finset.mem_Ico]
    refine ⟨fun ⟨v, ⟨⟨hrv, hvr⟩, hav, hvb⟩, hvx⟩ ↦ hvx ▸ ⟨max_le hav hrv, lt_min hvb hvr⟩, ?_⟩
    rintro ⟨hlo, hhi⟩; have hxr : x < oneIdx σ r := hhi.trans_le (min_le_right _ _)
    exact ⟨⟨x, hxr.trans_le (oneIdx_le σ r)⟩, ⟨⟨(le_max_right _ _).trans hlo, hxr⟩,
      (le_max_left _ _).trans hlo, hhi.trans_le (min_le_left _ _)⟩, rfl⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Nat.card_Ico]

private lemma sum_tailInterval_ite_ico {n M : ℕ} (σ : Finset (Fin n)) (r : Fin σ.card)
    (P : Fin M → Prop) [DecidablePred P] (lo hi : Fin M → ℕ) (c : Fin M → ℝ) :
    (∑ v ∈ tailInterval σ r, ∑ q : Fin M,
        if P q ∧ lo q ≤ v.1 ∧ v.1 < hi q then c q else 0) =
      ∑ q : Fin M, if P q then
        ((min (hi q) (oneIdx σ r) - max (lo q) r.1 : ℕ) : ℝ) * c q else 0 := by
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ ↦ ?_; split_ifs with hq
  · simp_rw [hq, true_and]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_tailInterval_filter_ico]
  · exact Finset.sum_eq_zero fun v _ ↦ ite_eq_right fun h ↦ absurd h.1 hq

private lemma sum_univ_ite_ico {n M : ℕ} (P : Fin M → Prop) [DecidablePred P]
    (lo hi : Fin M → ℕ) (hhi : ∀ q, P q → hi q ≤ n) (c : Fin M → ℝ) :
    (∑ v : Fin n, ∑ q : Fin M, if P q ∧ lo q ≤ v.1 ∧ v.1 < hi q then c q else 0) =
      ∑ q : Fin M, if P q then ((hi q - lo q : ℕ) : ℝ) * c q else 0 := by
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ ↦ ?_; split_ifs with hq
  · simp_rw [hq, true_and]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_filter_ico_fin _ _ (hhi q hq)]
  · exact Finset.sum_eq_zero fun v _ ↦ ite_eq_right fun h ↦ absurd h.1 hq

private lemma card_tailInterval_cast_sub {n : ℕ} (σ : Finset (Fin n)) (r : Fin σ.card) :
    ((tailInterval σ r).card : ℝ) = (oneIdx σ r : ℝ) - r.1 := by
  rw [card_tailInterval_eq_oneIdx, Nat.cast_add, Nat.cast_sub (pos_le_oneIdx σ r),
    Nat.cast_add, Nat.cast_one]; ring

private lemma getElem_eq_of_idx {α : Type*} (l : List α) {i j : ℕ} (hi : i < l.length)
    (hj : j < l.length) (hij : i = j) : l[i]'hi = l[j]'hj := by subst hij; rfl

private lemma getElem_congr_list {α : Type*} {l₁ l₂ : List α} (h : l₁ = l₂) {i : ℕ}
    (hi : i < l₁.length) : l₁[i]'hi = l₂[i]'(h ▸ hi) := by subst h; rfl

private lemma pairwise_getElem_le {α : Type*} [LinearOrder α] {l : List α}
    (hl : l.Pairwise (· < ·)) {i j : ℕ} (hi : i < l.length) (hj : j < l.length)
    (hij : i ≤ j) : l[i] ≤ l[j] :=
  (lt_or_eq_of_le hij).elim (fun h ↦ ((List.pairwise_iff_getElem.mp hl) i j hi hj h).le)
    fun h ↦ (getElem_eq_of_idx l hi hj h).le

private lemma gapList_ne_nil {n : ℕ} {σ : Finset (Fin n)} (hs : σ.Nonempty) :
    gapList σ ≠ [] := List.ne_nil_of_mem <|
  (mem_gapList_iff σ _).mpr ((mem_gapIndices_iff σ _).mp (maxGap_mem_gapIndices σ hs))

private lemma gapList_last_eq_maxGap {n : ℕ} {σ : Finset (Fin n)} (hs : σ.Nonempty) :
    (gapList σ)[(gapList σ).length - 1]'(Nat.sub_lt
      (List.length_pos_iff_ne_nil.mpr (gapList_ne_nil hs)) one_pos) = maxGap σ hs := by
  obtain ⟨m, hm, hgm⟩ := List.mem_iff_getElem.mp
    ((mem_gapList_iff σ _).mpr ((mem_gapIndices_iff σ _).mp (maxGap_mem_gapIndices σ hs)))
  have hlt : (gapList σ).length - 1 < (gapList σ).length :=
    Nat.sub_lt (List.length_pos_iff_ne_nil.mpr (gapList_ne_nil hs)) one_pos
  exact le_antisymm (le_maxGap σ hs _)
    (hgm ▸ pairwise_getElem_le (gapList_sorted σ) hm hlt (Nat.le_sub_one_of_lt hm))

private lemma tPrimeLast_lt_cutoff {n : ℕ} {σ : Finset (Fin n)} (hs : σ.Nonempty)
    (htk : oneIdx σ (minGap σ hs) < σ.card) :
    tPrimeLast σ hs htk < cutoffGapIndex σ hs htk := by
  have h1 := (cutoffGapIndex_spec σ hs htk).2.1; have h2 := pos_le_oneIdx σ (tPrimeLast σ hs htk)
  exact Fin.lt_def.mpr (by omega)

private lemma tPrimeList_append_cutoff_pairwise {n : ℕ} {σ : Finset (Fin n)} (hs : σ.Nonempty)
    (htk : oneIdx σ (minGap σ hs) < σ.card) :
    (tPrimeList σ ++ [cutoffGapIndex σ hs htk]).Pairwise (· < ·) := by
  refine List.pairwise_append.mpr ⟨tPrimeList_pairwise_lt σ, List.pairwise_singleton _ _, ?_⟩
  intro a ha b hb; rw [List.mem_singleton] at hb; subst hb
  have hlen := List.length_pos_iff_ne_nil.mpr (tPrimeList_nonempty hs htk)
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
  exact (show (tPrimeList σ)[i] ≤ tPrimeLast σ hs htk by
    rw [tPrimeLast_def, List.getLast_eq_getElem]
    exact pairwise_getElem_le (tPrimeList_pairwise_lt σ) hi (Nat.sub_lt hlen one_pos)
      (Nat.le_sub_one_of_lt hi)).trans_lt (tPrimeLast_lt_cutoff hs htk)

private lemma gapList_tele {n : ℕ} (σ : Finset (Fin n)) {a b : ℕ} (hab : a ≤ b)
    (hb : b < (gapList σ).length) :
    (∑ q : Fin ((gapList σ).length - 1), if a ≤ q.1 ∧ q.1 < b then
      (((gapList σ)[q.1 + 1]'(by have := q.2; omega)).1 -
        ((gapList σ)[q.1]'(by have := q.2; omega)).1 : ℕ) else 0 : ℝ) =
      (((gapList σ)[b]'hb).1 : ℝ) - (((gapList σ)[a]'(hab.trans_lt hb)).1 : ℝ) := by
  let f (q : Fin ((gapList σ).length - 1)) : ℝ :=
    (((gapList σ)[q.1 + 1]'(by have := q.2; omega)).1 -
      ((gapList σ)[q.1]'(by have := q.2; omega)).1 : ℕ)
  change (∑ q : Fin ((gapList σ).length - 1), if a ≤ q.1 ∧ q.1 < b then f q else 0) = _
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero =>
    rw [Finset.sum_eq_zero fun q _ ↦ ite_eq_right fun h ↦ by omega]
    simp only [Nat.add_zero, sub_self]
  | succ d ih =>
    have hd_lt : a + d < (gapList σ).length := Nat.lt_of_succ_lt hb
    have hsplit : ∀ q, (if a ≤ q.1 ∧ q.1 < a + (d + 1) then f q else 0) =
        (if a ≤ q.1 ∧ q.1 < a + d then f q else 0) + (if q.1 = a + d then f q else 0) :=
      fun q ↦ by split_ifs <;> first | omega | ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    rw [ih (Nat.le_add_right a d) hd_lt]
    let q0 : Fin ((gapList σ).length - 1) := ⟨a + d, by omega⟩
    have hsingle : (∑ q, if q.1 = a + d then f q else 0) =
        (((gapList σ)[a + d + 1]'hb).1 : ℝ) - (((gapList σ)[a + d]'hd_lt).1 : ℝ) := by
      rw [Finset.sum_eq_single q0 (fun q _ hq ↦ ite_eq_right fun h ↦ hq (Fin.ext h))
        (fun h ↦ absurd (Finset.mem_univ q0) h), ite_eq_left (rfl : q0.1 = a + d)]
      have hle : ((gapList σ)[a + d]'hd_lt).1 ≤ ((gapList σ)[a + d + 1]'hb).1 :=
        ((List.pairwise_iff_getElem.mp (gapList_sorted σ)) (a + d) (a + d + 1)
          hd_lt hb (Nat.lt_succ_self _)).le
      dsimp only [f]
      rw [show (gapList σ)[q0.1 + 1]'(by have := q0.2; omega) =
            (gapList σ)[a + d + 1]'hb from rfl,
        show (gapList σ)[q0.1]'(by have := q0.2; omega) = (gapList σ)[a + d]'hd_lt from rfl,
        Nat.cast_sub hle]
    have hidx : (gapList σ)[a + d + 1]'hb = (gapList σ)[a + (d + 1)]'hb := rfl
    rw [hsingle, hidx]; ring

/-- Equality holds in the general Waldschmidt lower bound when every intermediate gap between
consecutive entries of `T'(m)` (and up to the cutoff gap `t_l`) satisfies the mixed density
inequality. -/
theorem waldschmidtConstant_eq_lowerBound {K : Type*} [Field K] {n : ℕ}
    (σ : Finset (Fin n)) (hs : σ.Nonempty) (htk : oneIdx σ (minGap σ hs) < σ.card)
    (heq : ∀ j : Fin (tPrimeList σ).length,
      let tkj := (tPrimeList σ)[j.1]
      let tprev := if h : j.1 + 1 < (tPrimeList σ).length
        then (tPrimeList σ)[j.1 + 1] else cutoffGapIndex σ hs htk
      ∀ tp ∈ gapIndices σ, tkj < tp → tp < tprev →
        ((oneIdx σ tkj : ℝ) - (tp.1 + 1) + 1) / ((tailInterval σ tkj).card : ℝ) +
          ((oneIdx σ tp : ℝ) - oneIdx σ tkj) / ((tailInterval σ tprev).card : ℝ) ≥ 1) :
    waldschmidtConstant (sfPrincipalBorelIdeal K σ) = lowerBoundExpr σ hs htk := by
  refine le_antisymm ?_ (lowerBound_waldschmidtConstant σ hs htk)
  have hσ_le_n : σ.card ≤ n := σ.card_le_univ.trans_eq (Fintype.card_fin n)
  have htp_ne := tPrimeList_nonempty hs htk
  have htp_len := List.length_pos_iff_ne_nil.mpr htp_ne
  have htp_chain := List.isChain_iff_getElem.mp (tPrimeList_chain σ)
  let tl := cutoffGapIndex σ hs htk; have htl_spec := cutoffGapIndex_spec σ hs htk
  let g := gapList σ; have hg_pair_l : g.Pairwise (· < ·) := gapList_sorted σ
  have hg_pair := List.pairwise_iff_getElem.mp hg_pair_l
  have hg_len : 0 < g.length := List.length_pos_iff_ne_nil.mpr (gapList_ne_nil hs)
  have hg_last := gapList_last_eq_maxGap hs
  obtain ⟨lIdx, hlIdx_lt, hlIdx_eq⟩ :=
    List.mem_iff_getElem.mp ((mem_gapList_iff σ _).mpr htl_spec.1)
  let pts : List (Fin σ.card) := tPrimeList σ ++ [tl]
  have hpts_len : pts.length = (tPrimeList σ).length + 1 := by simp [pts]
  have hpts_pair_l : pts.Pairwise (· < ·) := tPrimeList_append_cutoff_pairwise hs htk
  have hpts_pair := List.pairwise_iff_getElem.mp hpts_pair_l
  have hpts_last : pts[(tPrimeList σ).length]'(by omega) = tl := by
    dsimp only [pts]; rw [List.getElem_append_right le_rfl]; simp
  have hpts_pred_last : pts[(tPrimeList σ).length - 1]'(by omega) = tPrimeLast σ hs htk := by
    dsimp only [pts]; rw [List.getElem_append_left (Nat.sub_lt htp_len one_pos),
      tPrimeLast_def, List.getLast_eq_getElem]
  have hpts_step : ∀ i (hi : i + 1 < pts.length), oneIdx σ pts[i] ≤ (pts[i + 1]).1 :=
    fun i hi ↦ by
      have hi_tp : i < (tPrimeList σ).length := by omega
      rw [show pts[i] = (tPrimeList σ)[i] from List.getElem_append_left hi_tp]
      by_cases hi1 : i + 1 < (tPrimeList σ).length
      · rw [show pts[i + 1] = (tPrimeList σ)[i + 1] from List.getElem_append_left hi1]
        exact Nat.lt_succ_iff.mp (htp_chain i hi1).1
      · have htail : pts[i + 1] = tl :=
          (getElem_eq_of_idx pts hi (by omega) (by omega)).trans hpts_last
        have hlast_eq : (tPrimeList σ)[i] = tPrimeLast σ hs htk := by
          rw [tPrimeLast_def, List.getLast_eq_getElem]
          exact getElem_eq_of_idx (tPrimeList σ) hi_tp (Nat.sub_lt htp_len one_pos) (by omega)
        rw [htail, hlast_eq]; exact Nat.lt_succ_iff.mp htl_spec.2.1
  let loPts : Fin pts.length → ℕ := fun j ↦
    if h : j.1 = 0 then 0 else oneIdx σ (pts[j.1 - 1]'(by omega))
  let hiPts : Fin pts.length → ℕ := fun j ↦ oneIdx σ pts[j.1]
  let valPts : Fin pts.length → ℝ := fun j ↦ 1 / ((tailInterval σ pts[j.1]).card : ℝ)
  let loGap : Fin (g.length - 1) → ℕ := fun q ↦ oneIdx σ (g[q.1]'(by have := q.2; omega))
  let hiGap : Fin (g.length - 1) → ℕ := fun q ↦ oneIdx σ (g[q.1 + 1]'(by have := q.2; omega))
  let diffGap (q : Fin (g.length - 1)) : ℝ :=
    (((g[q.1 + 1]'(by have := q.2; omega)).1 - (g[q.1]'(by have := q.2; omega)).1 : ℕ) : ℝ)
  let valGap : Fin (g.length - 1) → ℝ := fun q ↦
    diffGap q / (((hiGap q - loGap q : ℕ) : ℝ) * ((tailInterval σ tl).card : ℝ))
  let y : Fin n → ℝ := fun v ↦
    (∑ j : Fin pts.length, if loPts j ≤ v.1 ∧ v.1 < hiPts j then valPts j else 0) +
      ∑ q : Fin (g.length - 1),
        if lIdx ≤ q.1 ∧ loGap q ≤ v.1 ∧ v.1 < hiGap q then valGap q else 0
  have hpts_lo_le_hi : ∀ j : Fin pts.length, loPts j ≤ hiPts j := fun j ↦ by
    dsimp only [loPts, hiPts]; split_ifs
    · exact Nat.zero_le _
    · exact ((strictMono_oneIdx σ) (hpts_pair (j.1 - 1) j.1 (by omega) j.2 (by omega))).le
  have hpts_hi_le_tl : ∀ j : Fin pts.length, hiPts j ≤ oneIdx σ tl := fun j ↦ by
    dsimp only [hiPts]; rw [← hpts_last]
    exact (strictMono_oneIdx σ).monotone (pairwise_getElem_le hpts_pair_l j.2
      (by omega : (tPrimeList σ).length < pts.length) (by have := j.2; omega))
  have hpts_disj : ∀ {j₁ j₂ : Fin pts.length}, j₁ < j₂ → hiPts j₁ ≤ loPts j₂ :=
    fun {j₁ j₂} hj ↦ by
      have hj1 : j₁.1 < j₂.1 := hj; dsimp only [loPts, hiPts]; rw [dite_eq_right (by omega)]
      exact (strictMono_oneIdx σ).monotone (pairwise_getElem_le hpts_pair_l j₁.2 (by omega)
        (by omega))
  have hvalPts_anti : ∀ {j₁ j₂ : Fin pts.length}, j₁ ≤ j₂ → valPts j₂ ≤ valPts j₁ :=
    fun {j₁ j₂} hj ↦ by
      rcases eq_or_lt_of_le hj with rfl | hlt
      · exact le_rfl
      · have hmem : pts[j₁.1] ∈ pts := List.getElem_mem j₁.2
        rw [List.mem_append, List.mem_singleton] at hmem
        have hgap1 : IsGapIndex σ pts[j₁.1] :=
          hmem.elim (mem_tPrimeList_isGapIndex σ) (· ▸ htl_spec.1)
        have hcard_lt := gapIndex_tailCard_strictMono σ hgap1 (hpts_pair j₁.1 j₂.1 j₁.2 j₂.2 hlt)
        have hpos1 : (0 : ℝ) < ((tailInterval σ pts[j₁.1]).card : ℝ) := by
          rw [card_tailInterval_eq_oneIdx]; exact_mod_cast Nat.succ_pos _
        exact one_div_le_one_div_of_le hpos1 (by exact_mod_cast hcard_lt.le)
  have hgap_lt : ∀ q : Fin (g.length - 1), loGap q < hiGap q := fun q ↦
    strictMono_oneIdx σ (hg_pair q.1 (q.1 + 1) (by have := q.2; omega) (by have := q.2; omega)
      (Nat.lt_succ_self q.1))
  have hgap_disj : ∀ {q₁ q₂ : Fin (g.length - 1)}, q₁ < q₂ → hiGap q₁ ≤ loGap q₂ :=
    fun {q₁ q₂} hq ↦ by
      have hq' : q₁.1 < q₂.1 := hq; have hq1 := q₁.2; have hq2 := q₂.2; dsimp only [hiGap, loGap]
      exact (strictMono_oneIdx σ).monotone (pairwise_getElem_le hg_pair_l (by omega) (by omega)
        (by omega))
  have htl_card_pos : (0 : ℝ) < ((tailInterval σ tl).card : ℝ) := by
    rw [card_tailInterval_eq_oneIdx]; exact_mod_cast Nat.succ_pos _
  have hvalGap_le : ∀ q : Fin (g.length - 1), valGap q ≤ 1 / ((tailInterval σ tl).card : ℝ) :=
    fun q ↦ by
      have hq' := q.2
      have hadd := oneIdx_add_sub_le σ
        (hg_pair q.1 (q.1 + 1) (by omega) (by omega) (Nat.lt_succ_self q.1)).le
      have hsub_le : diffGap q ≤ ((hiGap q - loGap q : ℕ) : ℝ) := by
        dsimp only [diffGap]
        exact_mod_cast (by dsimp only [hiGap, loGap]; omega :
          (g[q.1 + 1]'(by omega)).1 - (g[q.1]'(by omega)).1 ≤ hiGap q - loGap q)
      have hden_pos : (0 : ℝ) < ((hiGap q - loGap q : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (Nat.sub_pos_of_lt (hgap_lt q))
      calc valGap q = (diffGap q / ((hiGap q - loGap q : ℕ) : ℝ)) /
            ((tailInterval σ tl).card : ℝ) := by dsimp only [valGap]; rw [div_mul_eq_div_div]
        _ ≤ 1 / ((tailInterval σ tl).card : ℝ) :=
            div_le_div_of_nonneg_right (div_le_one_of_le₀ hsub_le hden_pos.le) htl_card_pos.le
  have hy0 : ∀ v : Fin n, 0 ≤ y v := fun v ↦ add_nonneg
    (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)
    (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)
  have hy_of_lt_tl : ∀ v : Fin n, v.1 < oneIdx σ tl →
      ∃ j : Fin pts.length, loPts j ≤ v.1 ∧ v.1 < hiPts j ∧ y v = valPts j := fun v hv ↦ by
    let S : Finset (Fin pts.length) := Finset.univ.filter fun j ↦ v.1 < hiPts j
    have hS : S.Nonempty := ⟨⟨(tPrimeList σ).length, by omega⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by dsimp only [hiPts]; rwa [hpts_last]⟩⟩
    let j0 := S.min' hS
    have hj0_hi : v.1 < hiPts j0 := (Finset.mem_filter.mp (S.min'_mem hS)).2
    have hj0_lo : loPts j0 ≤ v.1 := by
      dsimp only [loPts]; split_ifs with h0
      · exact Nat.zero_le _
      · have hnot : ⟨j0.1 - 1, by omega⟩ ∉ S := fun hm ↦
          (Fin.lt_def.mpr (by dsimp; omega)).not_ge (S.min'_le _ hm)
        simpa [S] using hnot
    have hsum1 : (∑ j : Fin pts.length, if loPts j ≤ v.1 ∧ v.1 < hiPts j then valPts j else 0) =
        valPts j0 :=
      (Finset.sum_eq_single j0 (fun j _ hj ↦ ite_eq_right fun h ↦ by
        rcases lt_or_gt_of_ne hj with hlt | hgt
        · exact absurd h.2 (not_lt.mpr ((hpts_disj hlt).trans hj0_lo))
        · exact absurd h.1 (not_le.mpr (hj0_hi.trans_le (hpts_disj hgt))))
        (fun h ↦ absurd (Finset.mem_univ j0) h)).trans (ite_eq_left ⟨hj0_lo, hj0_hi⟩)
    have hsum2 : (∑ q : Fin (g.length - 1),
        if lIdx ≤ q.1 ∧ loGap q ≤ v.1 ∧ v.1 < hiGap q then valGap q else 0) = 0 :=
      Finset.sum_eq_zero fun q _ ↦ ite_eq_right fun ⟨hq_ge, _, _⟩ ↦ by
        have hq' := q.2
        have hle_one : oneIdx σ tl ≤ loGap q := (strictMono_oneIdx σ).monotone (by
          dsimp only [tl, g]; rw [← hlIdx_eq]
          exact pairwise_getElem_le hg_pair_l hlIdx_lt _ hq_ge)
        omega
    exact ⟨j0, hj0_lo, hj0_hi, by dsimp only [y]; rw [hsum1, hsum2, add_zero]⟩
  have hy_anti_tl : ∀ a b : Fin n, a ≤ b → b.1 < oneIdx σ tl → y b ≤ y a :=
    fun a b hab hb ↦ by
      obtain ⟨ja, _, _, hya⟩ := hy_of_lt_tl a (lt_of_le_of_lt hab hb)
      obtain ⟨jb, _, _, hyb⟩ := hy_of_lt_tl b hb
      have hjab : ja ≤ jb := by_contra fun hba ↦ by
        have := hpts_disj (not_le.mp hba); have : a.1 ≤ b.1 := hab; omega
      rw [hya, hyb]; exact hvalPts_anti hjab
  have h2 : ∀ a b : Fin n, a ≤ b → b.1 < σ.card → y b ≤ y a := fun a b hab hb ↦
    hy_anti_tl a b hab (hb.trans_le htl_spec.2.2.1)
  have hv0_lt : σ.card - 1 < n := (Nat.sub_lt hs.card_pos one_pos).trans_le hσ_le_n
  have hy_v0 : y ⟨σ.card - 1, hv0_lt⟩ = 1 / ((tailInterval σ tl).card : ℝ) := by
    obtain ⟨j0, hj0_lo, hj0_hi, hy0_eq⟩ := hy_of_lt_tl ⟨σ.card - 1, hv0_lt⟩
      (lt_of_lt_of_le (Nat.sub_lt hs.card_pos one_pos) htl_spec.2.2.1)
    let jlast : Fin pts.length := ⟨(tPrimeList σ).length, by omega⟩
    have hjlast_lo : loPts jlast ≤ σ.card - 1 := by
      dsimp only [loPts, jlast]; rw [dite_eq_right (by omega), hpts_pred_last]
      exact Nat.le_sub_one_of_lt (tPrimeLast_oneIdx_lt σ hs htk)
    have hjlast_hi : σ.card - 1 < hiPts jlast := by
      dsimp only [hiPts, jlast]; rw [hpts_last]
      exact lt_of_lt_of_le (Nat.sub_lt hs.card_pos one_pos) htl_spec.2.2.1
    have hj0_eq : j0 = jlast := by_contra fun hne ↦
      (lt_or_gt_of_ne hne).elim (fun h ↦ (hpts_disj h).not_gt (hjlast_lo.trans_lt hj0_hi))
        fun h ↦ (hpts_disj h).not_gt (hj0_lo.trans_lt hjlast_hi)
    rw [hy0_eq, hj0_eq]; dsimp only [valPts, jlast]; rw [hpts_last]
  have h3 : ∀ v : Fin n, σ.card ≤ v.1 → v ≤ σ.max' hs →
      y v ≤ y ⟨σ.card - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hs.card_pos one_pos)
        (by simpa using Finset.card_le_univ σ)⟩ := fun v hv _ ↦ by
    change y v ≤ y ⟨σ.card - 1, hv0_lt⟩; rw [hy_v0]
    by_cases hv_tl : v.1 < oneIdx σ tl
    · rw [← hy_v0]
      exact hy_anti_tl ⟨σ.card - 1, hv0_lt⟩ v (Fin.le_def.mpr (by dsimp; omega)) hv_tl
    · have htl_le_v : oneIdx σ tl ≤ v.1 := not_lt.mp hv_tl
      have hsum1 : (∑ j : Fin pts.length,
          if loPts j ≤ v.1 ∧ v.1 < hiPts j then valPts j else 0) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ ite_eq_right fun ⟨_, hv_hi⟩ ↦
          absurd hv_hi (not_lt.mpr ((hpts_hi_le_tl j).trans htl_le_v))
      dsimp only [y]; rw [hsum1, zero_add]
      by_cases hex : ∃ q : Fin (g.length - 1), lIdx ≤ q.1 ∧ loGap q ≤ v.1 ∧ v.1 < hiGap q
      · obtain ⟨q0, hq0⟩ := hex
        rw [Finset.sum_eq_single q0 (fun q _ hq ↦ ite_eq_right fun h ↦ by
          rcases lt_or_gt_of_ne hq with hlt | hgt
          · exact absurd hq0.2.1 (not_le.mpr (h.2.2.trans_le (hgap_disj hlt)))
          · exact absurd h.2.1 (not_le.mpr (hq0.2.2.trans_le (hgap_disj hgt))))
          (fun h ↦ absurd (Finset.mem_univ q0) h), ite_eq_left hq0]
        exact hvalGap_le q0
      · push Not at hex
        rw [Finset.sum_eq_zero fun q _ ↦ ite_eq_right fun h ↦
          absurd h.2.2 (not_lt.mpr (hex q h.1 h.2.1))]
        exact div_nonneg zero_le_one htl_card_pos.le
  let termPts (r : Fin σ.card) (j : Fin pts.length) : ℝ :=
    ((min (hiPts j) (oneIdx σ r) - max (loPts j) r.1 : ℕ) : ℝ) * valPts j
  let termGap (r : Fin σ.card) (q : Fin (g.length - 1)) : ℝ :=
    if lIdx ≤ q.1 then ((min (hiGap q) (oneIdx σ r) - max (loGap q) r.1 : ℕ) : ℝ) * valGap q
    else 0
  have h1_gap : ∀ r ∈ gapIndices σ, 1 ≤ ∑ v ∈ tailInterval σ r, y v := fun r hr ↦ by
    have hsum_tail : ∑ v ∈ tailInterval σ r, y v =
        (∑ j : Fin pts.length, termPts r j) + ∑ q : Fin (g.length - 1), termGap r q := by
      dsimp only [y]; rw [Finset.sum_add_distrib]
      have h1 := sum_tailInterval_ite_ico σ r (fun _ ↦ True) loPts hiPts valPts
      simp only [true_and, ite_true] at h1
      rw [h1, sum_tailInterval_ite_ico σ r (lIdx ≤ ·.1) loGap hiGap valGap]
    rw [hsum_tail]
    have htnn1 : ∀ j, 0 ≤ termPts r j := fun _ ↦
      mul_nonneg (Nat.cast_nonneg _) (div_nonneg zero_le_one (Nat.cast_nonneg _))
    have htnn2 : ∀ q, 0 ≤ termGap r q := fun _ ↦ by dsimp only [termGap]; split_ifs <;> positivity
    have hs2_nn : 0 ≤ ∑ q, termGap r q := Finset.sum_nonneg fun q _ ↦ htnn2 q
    by_cases hr_pts : r ∈ pts
    · obtain ⟨j0, hj0_lt, hj0_eq⟩ := List.mem_iff_getElem.mp hr_pts
      let j0f : Fin pts.length := ⟨j0, hj0_lt⟩
      have hlo_le : loPts j0f ≤ r.1 := by
        dsimp only [loPts, j0f]; split_ifs with h0
        · exact Nat.zero_le _
        · have hj0' : j0 - 1 + 1 < pts.length := by omega
          have hstep := hpts_step (j0 - 1) hj0'
          rwa [getElem_eq_of_idx pts hj0' hj0_lt (by omega), hj0_eq] at hstep
      have hcard_r : min (hiPts j0f) (oneIdx σ r) - max (loPts j0f) r.1 =
          (tailInterval σ r).card := by
        have hhi_eq : hiPts j0f = oneIdx σ r := by dsimp only [hiPts, j0f]; rw [hj0_eq]
        have := pos_le_oneIdx σ r
        rw [hhi_eq, min_self, max_eq_right hlo_le, card_tailInterval_eq_oneIdx]; omega
      have hcard_pos : ((tailInterval σ r).card : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (by rw [card_tailInterval_eq_oneIdx]; exact Nat.succ_ne_zero _)
      have hval1 : termPts r j0f = 1 := by
        dsimp only [termPts, valPts, j0f]; rw [hcard_r, hj0_eq, mul_one_div_cancel hcard_pos]
      linarith [Finset.single_le_sum (fun j _ ↦ htnn1 j) (Finset.mem_univ j0f)]
    · by_cases hr_lt_tl : r < tl
      · let S : Finset (Fin (tPrimeList σ).length) :=
          Finset.univ.filter fun j ↦ (tPrimeList σ)[j.1] < r
        have hS : S.Nonempty := ⟨⟨0, htp_len⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [(List.head_eq_getElem_zero htp_ne).symm.trans (tPrimeList_head hs htk)]
          exact lt_of_le_of_ne (minGap_le σ hs hr) fun h ↦
            hr_pts (h ▸ List.mem_append_left [tl]
              ((tPrimeList_head hs htk) ▸ List.head_mem htp_ne))⟩⟩
        let j0 := S.max' hS; let tkj := (tPrimeList σ)[j0.1]
        have htkj_lt : tkj < r := (Finset.mem_filter.mp (S.max'_mem hS)).2
        let tprev := if h : j0.1 + 1 < (tPrimeList σ).length
          then (tPrimeList σ)[j0.1 + 1] else tl
        have hr_lt_tprev : r < tprev := by
          by_contra! hge; rcases eq_or_lt_of_le hge with hrt | hlt
          · refine hr_pts (hrt ▸ ?_); dsimp only [tprev, pts]; split_ifs
            · exact List.mem_append_left [tl] (List.getElem_mem _)
            · exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
          · dsimp only [tprev] at hlt; split_ifs at hlt with hj1
            · have hm := S.le_max' ⟨j0.1 + 1, hj1⟩
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
              change j0.1 + 1 ≤ j0.1 at hm; omega
            · exact hr_lt_tl.not_gt hlt
        have hr_le_oneIdx : r.1 + 1 ≤ oneIdx σ tkj := by
          by_cases hj1 : j0.1 + 1 < (tPrimeList σ).length
          · have htprev_eq : tprev = (tPrimeList σ)[j0.1 + 1] := dite_eq_left hj1
            have hr_one : oneIdx σ r ≤ σ.card - 1 := by
              have := (strictMono_oneIdx σ) (htprev_eq ▸ hr_lt_tprev)
              have := mem_tPrimeList_oneIdx_lt σ (List.getElem_mem hj1); omega
            by_contra! hgt
            exact hr_lt_tprev.not_ge (htprev_eq ▸ (htp_chain j0.1 hj1).2.2.2 r hr hgt hr_one)
          · have hlast_eq : tkj = tPrimeLast σ hs htk := by
              rw [tPrimeLast_def, List.getLast_eq_getElem]
              exact getElem_eq_of_idx (tPrimeList σ) j0.2 (Nat.sub_lt htp_len one_pos) (by omega)
            exact hlast_eq ▸ htl_spec.2.2.2 r hr hr_lt_tl
        let j1 : Fin pts.length := ⟨j0.1, by omega⟩
        let j2 : Fin pts.length := ⟨j0.1 + 1, by omega⟩
        have hpts_j1 : pts[j1.1] = tkj := List.getElem_append_left j0.2
        have hpts_j2 : pts[j2.1] = tprev := by
          dsimp only [j2, tprev]; split_ifs with hj1
          · exact List.getElem_append_left hj1
          · exact (getElem_eq_of_idx pts (by omega) (by omega) (by omega)).trans hpts_last
        have hlo_j1 : loPts j1 ≤ r.1 := by
          dsimp only [loPts, j1]; split_ifs with h0
          · exact Nat.zero_le _
          · have hj0' : j0.1 - 1 + 1 < pts.length := by have := j0.2; omega
            have hstep := hpts_step (j0.1 - 1) hj0'
            rw [getElem_eq_of_idx pts hj0' j1.2 (by dsimp only [j1]; omega), hpts_j1] at hstep
            exact hstep.trans htkj_lt.le
        have hone_lt := strictMono_oneIdx σ htkj_lt
        have hone_lt2 := strictMono_oneIdx σ hr_lt_tprev
        have hterm_j1 : termPts r j1 =
            ((oneIdx σ tkj : ℝ) - (r.1 + 1) + 1) / ((tailInterval σ tkj).card : ℝ) := by
          dsimp only [termPts, hiPts, valPts]
          rw [hpts_j1, min_eq_left hone_lt.le, max_eq_right hlo_j1,
            Nat.cast_sub (by omega : r.1 ≤ oneIdx σ tkj), mul_one_div]; congr 1; ring
        have hterm_j2 : termPts r j2 =
            ((oneIdx σ r : ℝ) - oneIdx σ tkj) / ((tailInterval σ tprev).card : ℝ) := by
          have hlo : loPts j2 = oneIdx σ tkj := by
            dsimp only [loPts, j2]; rw [dite_eq_right (Nat.succ_ne_zero j0.1),
              getElem_eq_of_idx pts (by have := j2.2; omega) j1.2
                (by dsimp only [j1, j2]; omega), hpts_j1]
          dsimp only [termPts, hiPts, valPts]
          rw [hlo, hpts_j2, min_eq_right hone_lt2.le, max_eq_left (by omega : r.1 ≤ oneIdx σ tkj),
            Nat.cast_sub hone_lt.le, mul_one_div]
        linarith [Finset.add_le_sum (fun j _ ↦ htnn1 j) (Finset.mem_univ j1) (Finset.mem_univ j2)
          (by simp [j1, j2, Fin.ext_iff]), heq j0 r hr htkj_lt hr_lt_tprev]
      · have htl_lt_r : tl < r := lt_of_le_of_ne (not_lt.mp hr_lt_tl) fun heq_tl ↦
          hr_pts (heq_tl ▸ List.mem_append_right _ (List.mem_singleton.mpr rfl))
        obtain ⟨q_r, hq_r_lt, hq_r_eq⟩ := List.mem_iff_getElem.mp
          ((mem_gapList_iff σ _).mpr ((mem_gapIndices_iff σ r).mp hr))
        have hl_lt_qr : lIdx < q_r := by_contra fun hge ↦ htl_lt_r.not_ge (by
          have hle_g := pairwise_getElem_le hg_pair_l hq_r_lt hlIdx_lt (not_lt.mp hge)
          dsimp only [g] at hle_g; rwa [hq_r_eq, hlIdx_eq] at hle_g)
        let jlast : Fin pts.length := ⟨(tPrimeList σ).length, by omega⟩
        have hr_lt_tl_one : r.1 < oneIdx σ tl := r.2.trans_le htl_spec.2.2.1
        have hlo_last : loPts jlast ≤ r.1 := by
          dsimp only [loPts, jlast]; rw [dite_eq_right htp_len.ne', hpts_pred_last]
          exact (Nat.lt_succ_iff.mp htl_spec.2.1).trans htl_lt_r.le
        have hterm_last : termPts r jlast =
            ((oneIdx σ tl : ℝ) - r.1) / ((tailInterval σ tl).card : ℝ) := by
          dsimp only [termPts, hiPts, valPts, jlast]
          rw [hpts_last, min_eq_left (strictMono_oneIdx σ htl_lt_r).le, max_eq_right hlo_last,
            Nat.cast_sub hr_lt_tl_one.le, mul_one_div]
        have hs1 := hterm_last ▸ Finset.single_le_sum (fun j _ ↦ htnn1 j) (Finset.mem_univ jlast)
        have hs2_ge : (∑ q : Fin (g.length - 1),
              if lIdx ≤ q.1 ∧ q.1 < q_r then diffGap q else 0) / ((tailInterval σ tl).card : ℝ) ≤
            ∑ q : Fin (g.length - 1), termGap r q := by
          rw [Finset.sum_div]; refine Finset.sum_le_sum fun q _ ↦ ?_; have hq' := q.2
          by_cases hq : lIdx ≤ q.1 ∧ q.1 < q_r
          · dsimp only [termGap]; rw [ite_eq_left hq, ite_eq_left hq.1]
            have hle_lo : r.1 < loGap q := hr_lt_tl_one.trans_le ((strictMono_oneIdx σ).monotone
              (by dsimp only [tl, g]; rw [← hlIdx_eq]
                  exact pairwise_getElem_le hg_pair_l hlIdx_lt _ hq.1))
            have hhi_le : hiGap q ≤ oneIdx σ r := (strictMono_oneIdx σ).monotone
              (by dsimp only [g]; rw [← hq_r_eq]
                  exact pairwise_getElem_le hg_pair_l _ hq_r_lt (Nat.succ_le_of_lt hq.2))
            have hden_ne : ((hiGap q - loGap q : ℕ) : ℝ) ≠ 0 := by
              exact_mod_cast (Nat.sub_pos_of_lt (hgap_lt q)).ne'
            rw [min_eq_left hhi_le, max_eq_left hle_lo.le]
            dsimp only [valGap]; rw [mul_div_assoc', mul_div_mul_left _ _ hden_ne]
          · rw [ite_eq_right hq, zero_div]; exact htnn2 q
        have htele : (∑ q : Fin (g.length - 1),
              if lIdx ≤ q.1 ∧ q.1 < q_r then diffGap q else 0) / ((tailInterval σ tl).card : ℝ) =
            ((r.1 : ℝ) - tl.1) / ((tailInterval σ tl).card : ℝ) := by
          dsimp only [diffGap, g]; rw [gapList_tele σ hl_lt_qr.le hq_r_lt, hq_r_eq, hlIdx_eq]
        have hsum_eq1 : ((oneIdx σ tl : ℝ) - r.1) / ((tailInterval σ tl).card : ℝ) +
            ((r.1 : ℝ) - tl.1) / ((tailInterval σ tl).card : ℝ) = 1 := by
          rw [← add_div, show ((oneIdx σ tl : ℝ) - r.1) + ((r.1 : ℝ) - tl.1) =
              (oneIdx σ tl : ℝ) - tl.1 from by ring,
            ← card_tailInterval_cast_sub σ tl, div_self htl_card_pos.ne']
        linarith
  have h1 := forall_tailInterval_ge_one_of_gap hs y h1_gap h2 h3
  have hsum_y : ∑ v : Fin n, y v = lowerBoundExpr σ hs htk := by
    have hc1 := sum_univ_ite_ico (fun _ : Fin pts.length ↦ True) loPts hiPts
      (fun j _ ↦ (hpts_hi_le_tl j).trans (oneIdx_le σ tl)) valPts
    simp only [true_and, ite_true] at hc1
    have hc2 := sum_univ_ite_ico (lIdx ≤ ·.1) loGap hiGap (fun q _ ↦ oneIdx_le σ _) valGap
    dsimp only [y]; rw [Finset.sum_add_distrib, hc1, hc2]
    let r0 := (tPrimeList σ).length - 1
    let e : Fin pts.length ≃ Fin ((r0 + 1) + 1) :=
      (Fin.castOrderIso (by dsimp only [r0]; rw [hpts_len]; omega)).toEquiv
    let termU (j : Fin pts.length) : ℝ := ((hiPts j - loPts j : ℕ) : ℝ) * valPts j
    let midTerm (j : Fin ((tPrimeList σ).length - 1)) : ℝ :=
      ((oneIdx σ ((tPrimeList σ)[j.1 + 1]'(by have := j.2; omega)) : ℝ) -
        (oneIdx σ ((tPrimeList σ)[j.1]'(by have := j.2; omega)) : ℝ)) /
        ((tailInterval σ ((tPrimeList σ)[j.1 + 1]'(by have := j.2; omega))).card : ℝ)
    have hs1 : (∑ j : Fin pts.length, termU j) =
        (oneIdx σ (minGap σ hs) : ℝ) / ((tailInterval σ (minGap σ hs)).card : ℝ) +
          (∑ j, midTerm j) + ((oneIdx σ tl : ℝ) - (oneIdx σ (tPrimeLast σ hs htk) : ℝ)) /
            ((tailInterval σ tl).card : ℝ) := by
      rw [← Equiv.sum_comp e.symm, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
      have h0 : termU (e.symm 0) =
          (oneIdx σ (minGap σ hs) : ℝ) / ((tailInterval σ (minGap σ hs)).card : ℝ) := by
        have hidx0 : (e.symm 0).1 = 0 := rfl
        have hpt0 : pts[(e.symm 0).1] = minGap σ hs :=
          (getElem_eq_of_idx pts (e.symm 0).2 (by omega) hidx0).trans
            ((List.getElem_append_left htp_len).trans
              ((List.head_eq_getElem_zero htp_ne).symm.trans (tPrimeList_head hs htk)))
        dsimp only [termU, loPts, hiPts, valPts]
        rw [dite_eq_left hidx0, Nat.sub_zero, hpt0, mul_one_div]
      have hmid : (∑ m : Fin r0, termU (e.symm m.castSucc.succ)) = ∑ j, midTerm j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hidx : (e.symm j.castSucc.succ).1 = j.1 + 1 := rfl
        have hj1 : j.1 + 1 < (tPrimeList σ).length := by
          have := j.2; dsimp only [r0] at this; omega
        have hpt1 : pts[(e.symm j.castSucc.succ).1] = (tPrimeList σ)[j.1 + 1] :=
          (getElem_eq_of_idx pts (e.symm j.castSucc.succ).2 (by omega) hidx).trans
            (List.getElem_append_left hj1)
        have hpt0 : pts[(e.symm j.castSucc.succ).1 - 1]'(by omega) = (tPrimeList σ)[j.1] :=
          (getElem_eq_of_idx pts (by omega) (by omega) (by rw [hidx]; omega)).trans
            (List.getElem_append_left (by omega))
        have hle_one := hpts_lo_le_hi (e.symm j.castSucc.succ)
        dsimp only [termU, loPts, hiPts, valPts, midTerm] at hle_one ⊢
        rw [dite_eq_right (by rw [hidx]; omega), hpt0, hpt1] at hle_one ⊢
        rw [Nat.cast_sub hle_one, mul_one_div]
      have hlast : termU (e.symm (Fin.last r0).succ) =
          ((oneIdx σ tl : ℝ) - (oneIdx σ (tPrimeLast σ hs htk) : ℝ)) /
            ((tailInterval σ tl).card : ℝ) := by
        have hidx : (e.symm (Fin.last r0).succ).1 = (tPrimeList σ).length :=
          Nat.sub_add_cancel htp_len
        have hpt1 : pts[(e.symm (Fin.last r0).succ).1] = tl :=
          (getElem_eq_of_idx pts (e.symm (Fin.last r0).succ).2 (by omega) hidx).trans hpts_last
        have hpt0 : pts[(e.symm (Fin.last r0).succ).1 - 1]'(by omega) = tPrimeLast σ hs htk :=
          (getElem_eq_of_idx pts (by omega) (by omega) (by rw [hidx])).trans hpts_pred_last
        have hle_one := hpts_lo_le_hi (e.symm (Fin.last r0).succ)
        dsimp only [termU, loPts, hiPts, valPts] at hle_one ⊢
        rw [dite_eq_right (by rw [hidx]; omega), hpt0, hpt1] at hle_one ⊢
        rw [Nat.cast_sub hle_one, mul_one_div]
      rw [h0, hmid, hlast]; ring
    have hs2 : (∑ q : Fin (g.length - 1),
        if lIdx ≤ q.1 then ((hiGap q - loGap q : ℕ) : ℝ) * valGap q else 0) =
        (((σ.card : ℝ) - 1) - tl.1) / ((tailInterval σ tl).card : ℝ) := by
      rw [show (∑ q : Fin (g.length - 1), if lIdx ≤ q.1 then
            ((hiGap q - loGap q : ℕ) : ℝ) * valGap q else 0) =
          (∑ q : Fin (g.length - 1), if lIdx ≤ q.1 ∧ q.1 < g.length - 1 then diffGap q else 0) /
            ((tailInterval σ tl).card : ℝ) from by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun q _ ↦ ?_
        by_cases hq : lIdx ≤ q.1
        · rw [ite_eq_left hq, ite_eq_left ⟨hq, q.2⟩]
          have hden_ne : ((hiGap q - loGap q : ℕ) : ℝ) ≠ 0 := by
            exact_mod_cast (Nat.sub_pos_of_lt (hgap_lt q)).ne'
          dsimp only [valGap]; rw [mul_div_assoc', mul_div_mul_left _ _ hden_ne]
        · rw [ite_eq_right hq, ite_eq_right (by tauto), zero_div]]
      dsimp only [diffGap, g]
      rw [gapList_tele σ (Nat.le_sub_one_of_lt hlIdx_lt) (Nat.sub_lt hg_len one_pos),
        hg_last, hlIdx_eq, maxGap_val, Nat.cast_sub hs.card_pos, Nat.cast_one]
    have hcomb : ((oneIdx σ tl : ℝ) - (oneIdx σ (tPrimeLast σ hs htk) : ℝ)) /
          ((tailInterval σ tl).card : ℝ) +
        (((σ.card : ℝ) - 1) - tl.1) / ((tailInterval σ tl).card : ℝ) =
        1 + ((σ.card : ℝ) - (oneIdx σ (tPrimeLast σ hs htk) : ℝ) - 1) /
          ((tailInterval σ tl).card : ℝ) := by
      rw [← add_div, show ((oneIdx σ tl : ℝ) - oneIdx σ (tPrimeLast σ hs htk)) +
          (((σ.card : ℝ) - 1) - tl.1) = ((oneIdx σ tl : ℝ) - tl.1) +
            ((σ.card : ℝ) - oneIdx σ (tPrimeLast σ hs htk) - 1) from by ring,
        add_div, ← card_tailInterval_cast_sub σ tl, div_self htl_card_pos.ne']
    rw [hs1, hs2, add_assoc, hcomb, lowerBoundExpr_def]; dsimp only [tl, midTerm]; ring
  exact (waldschmidtConstant_le_of_submatrix_primal hs y hy0 h1 h2 h3).trans_eq hsum_y

/-- `T'(m)` is a prefix of `T(m)` if and only if every gap index strictly before `t_{k_1}`
belongs to `T'(m)`. -/
theorem tPrimeList_isPrefix_gapList_iff {n : ℕ} (σ : Finset (Fin n)) (hs : σ.Nonempty)
    (htk : oneIdx σ (minGap σ hs) < σ.card) :
    (gapList σ).take (tPrimeList σ).length = tPrimeList σ ↔
      ∀ t ∈ gapIndices σ, t < tPrimeLast σ hs htk → t ∈ tPrimeList σ := by
  have hne := tPrimeList_nonempty hs htk
  have hlen := List.length_pos_iff_ne_nil.mpr hne
  have hlast : (tPrimeList σ)[(tPrimeList σ).length - 1]'(Nat.sub_lt hlen one_pos) =
      tPrimeLast σ hs htk := by rw [tPrimeLast_def, List.getLast_eq_getElem]
  have hgp := List.pairwise_iff_getElem.mp (gapList_sorted σ)
  constructor
  · intro htake t ht hlt
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp
      ((mem_gapList_iff σ t).mpr ((mem_gapIndices_iff σ t).mp ht))
    have htake_len : ((gapList σ).take (tPrimeList σ).length).length = (tPrimeList σ).length :=
      congrArg List.length htake
    rw [List.length_take] at htake_len
    have hlt_g : (tPrimeList σ).length - 1 < (gapList σ).length := by omega
    have hlast_g : (gapList σ)[(tPrimeList σ).length - 1]'hlt_g = tPrimeLast σ hs htk := by
      have hget := congrArg (fun l : List (Fin σ.card) ↦ l[(tPrimeList σ).length - 1]?) htake
      have hlt_take : (tPrimeList σ).length - 1 <
          ((gapList σ).take (tPrimeList σ).length).length := by rw [List.length_take]; omega
      rw [List.getElem?_eq_getElem hlt_take, List.getElem?_eq_getElem (Nat.sub_lt hlen one_pos),
        List.getElem_take, Option.some.injEq] at hget
      exact hget.trans hlast
    have hi_lt : i < (tPrimeList σ).length - 1 := by
      by_contra! hge; rcases eq_or_lt_of_le hge with heq | hgt
      · rw [getElem_eq_of_idx (gapList σ) hi hlt_g heq.symm, hlast_g] at hlt
        exact lt_irrefl _ hlt
      · exact (hlt.trans (hlast_g ▸ hgp ((tPrimeList σ).length - 1) i hlt_g hi hgt)).false
    rw [← htake]
    exact List.mem_iff_getElem.mpr ⟨i, by rw [List.length_take]; exact lt_min (by omega) hi,
      by rw [List.getElem_take]⟩
  · intro htrunc
    obtain ⟨m, hm_lt, hm_eq⟩ := List.mem_iff_getElem.mp
      ((mem_gapList_iff σ _).mpr (tPrimeLast_isGapIndex σ hs htk))
    have hperm : List.Perm ((gapList σ).take (m + 1)) (tPrimeList σ) := by
      refine (List.perm_ext_iff_of_nodup (gapList_nodup σ).take
        (tPrimeList_pairwise_lt σ).nodup).mpr fun x ↦ ?_
      rw [List.mem_take_iff_getElem]; constructor
      · rintro ⟨i, hi_min, rfl⟩
        have hi : i < (gapList σ).length := lt_of_lt_of_le hi_min (min_le_right _ _)
        rcases eq_or_lt_of_le (by omega : i ≤ m) with heq | hlt
        · rw [getElem_eq_of_idx (gapList σ) hi hm_lt heq, hm_eq]
          exact tPrimeLast_mem_tPrimeList σ hs htk
        · exact htrunc _ ((mem_gapIndices_iff σ _).mpr ((mem_gapList_iff σ _).mp
            (List.getElem_mem hi))) (hm_eq ▸ hgp i m hi hm_lt hlt)
      · intro hx; obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
        have hle_last : (tPrimeList σ)[j] ≤ tPrimeLast σ hs htk := hlast ▸
          pairwise_getElem_le (tPrimeList_pairwise_lt σ) hj (Nat.sub_lt hlen one_pos)
            (Nat.le_sub_one_of_lt hj)
        obtain ⟨i, hi, hi_eq⟩ := List.mem_iff_getElem.mp
          ((mem_gapList_iff σ _).mpr (mem_tPrimeList_isGapIndex σ (List.getElem_mem hj)))
        have him : i ≤ m := by_contra fun hgt ↦
          hle_last.not_gt (hm_eq ▸ hi_eq ▸ hgp m i hm_lt hi (not_le.mp hgt))
        exact ⟨i, lt_min (Nat.lt_succ_of_le him) hi, hi_eq⟩
    have heq : (gapList σ).take (m + 1) = tPrimeList σ :=
      List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2)
        ((gapList_sorted σ).take.imp fun h ↦ h.le)
        ((tPrimeList_pairwise_lt σ).imp fun h ↦ h.le) hperm
    have hlen_eq : m + 1 = (tPrimeList σ).length := by
      have := congrArg List.length heq
      rwa [List.length_take, min_eq_left (Nat.succ_le_of_lt hm_lt)] at this
    rwa [hlen_eq] at heq

/-- When `T'(m)` is a truncation (prefix) of `T(m)` and there is no gap strictly between
`t_{k_1}` and `t_l`, `waldschmidtConstant (sfPrincipalBorelIdeal K σ)` equals
`lowerBoundExpr σ hs htk`. -/
theorem waldschmidtConstant_eq_of_truncation {K : Type*} [Field K] {n : ℕ}
    (σ : Finset (Fin n)) (hs : σ.Nonempty) (htk : oneIdx σ (minGap σ hs) < σ.card)
    (htrunc : ∀ t ∈ gapIndices σ, t < tPrimeLast σ hs htk → t ∈ tPrimeList σ)
    (hnone : ¬ ∃ tp ∈ gapIndices σ,
      tPrimeLast σ hs htk < tp ∧ tp < cutoffGapIndex σ hs htk) :
    waldschmidtConstant (sfPrincipalBorelIdeal K σ) = lowerBoundExpr σ hs htk := by
  refine waldschmidtConstant_eq_lowerBound σ hs htk fun j tp htp h1 h2 ↦ ?_; exfalso
  by_cases hj : j.1 + 1 < (tPrimeList σ).length
  · rw [dite_eq_left hj] at h2
    have hlen := List.length_pos_iff_ne_nil.mpr (tPrimeList_nonempty hs htk)
    have hlast_ge : (tPrimeList σ)[j.1 + 1] ≤ tPrimeLast σ hs htk := by
      rw [tPrimeLast_def, List.getLast_eq_getElem]
      exact pairwise_getElem_le (tPrimeList_pairwise_lt σ) hj (Nat.sub_lt hlen one_pos)
        (Nat.le_sub_one_of_lt hj)
    obtain ⟨i, hi, htp_eq⟩ := List.mem_iff_getElem.mp (htrunc tp htp (h2.trans_le hlast_ge))
    rw [← htp_eq] at h1 h2
    have h1' : j.1 < i := by_contra fun hle ↦
      h1.not_ge (pairwise_getElem_le (tPrimeList_pairwise_lt σ) hi j.2 (not_lt.mp hle))
    have h2' : i < j.1 + 1 := by_contra fun hle ↦
      h2.not_ge (pairwise_getElem_le (tPrimeList_pairwise_lt σ) hj hi (not_lt.mp hle))
    omega
  · have hj_last : (tPrimeList σ)[j.1] = tPrimeLast σ hs htk := by
      rw [tPrimeLast_def, List.getLast_eq_getElem]
      exact getElem_eq_of_idx (tPrimeList σ) j.2
        (Nat.sub_lt (List.length_pos_iff_ne_nil.mpr (tPrimeList_nonempty hs htk)) one_pos)
        (by omega)
    rw [hj_last] at h1; rw [dite_eq_right hj] at h2; exact hnone ⟨tp, htp, h1, h2⟩

end EqualityTheorem

/-! ### 2. Concrete Section 5 examples -/

section Examples

private lemma orderEmbOfFin_toFinset_of_pairwise {n : ℕ} (L : List (Fin n))
    (hL : L.Pairwise (· < ·)) {σ : Finset (Fin n)} (hσ : σ = L.toFinset) (j : Fin σ.card) :
    σ.orderEmbOfFin rfl j = L[j.1]'(Nat.lt_of_lt_of_eq j.2 (by
      rw [hσ, List.toFinset_card_of_nodup hL.nodup])) := by
  have hcard : σ.card = L.length := by rw [hσ, List.toFinset_card_of_nodup hL.nodup]
  let g : Fin σ.card → Fin n := fun i ↦ L[i.1]'(hcard ▸ i.2)
  have hg_mono : StrictMono g := fun a b hab ↦
    (List.pairwise_iff_getElem.mp hL) a.1 b.1 (hcard ▸ a.2) (hcard ▸ b.2) hab
  exact congrFun (Finset.orderEmbOfFin_unique rfl
    (fun i ↦ hσ ▸ List.mem_toFinset.mpr (List.getElem_mem _)) hg_mono).symm j

private lemma sort_toFinset_of_pairwise {α : Type*} [LinearOrder α] (L : List α)
    (hL : L.Pairwise (· < ·)) : (L.toFinset).sort (· ≤ ·) = L :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2)
    ((L.toFinset).sortedLT_sort.pairwise.imp fun h ↦ h.le) (hL.imp fun h ↦ h.le)
    ((List.perm_ext_iff_of_nodup (Finset.sort_nodup L.toFinset (· ≤ ·)) hL.nodup).mpr fun x ↦ by
      simp [Finset.mem_sort])

private lemma tPrimeList_eq_of_spec {n : ℕ} {σ : Finset (Fin n)} (hs : σ.Nonempty)
    (htk : oneIdx σ (minGap σ hs) < σ.card) (T : List (Fin σ.card)) (hT_ne : T ≠ [])
    (hT_head : T.head hT_ne = minGap σ hs)
    (hT_step : ∀ i (hi : i + 1 < T.length),
      oneIdx σ T[i] < (T[i + 1]).1 + 1 ∧ T[i + 1] ∈ gapIndices σ ∧
        oneIdx σ T[i + 1] ≤ σ.card - 1 ∧
        ∀ t ∈ gapIndices σ, oneIdx σ T[i] < t.1 + 1 → oneIdx σ t ≤ σ.card - 1 → T[i + 1] ≤ t)
    (hT_last : ∀ t ∈ gapIndices σ,
      oneIdx σ (T.getLast hT_ne) < t.1 + 1 → σ.card ≤ oneIdx σ t) :
    tPrimeList σ = T := by
  have htp_ne := tPrimeList_nonempty hs htk
  have htp_len := List.length_pos_iff_ne_nil.mpr htp_ne
  have hT_len := List.length_pos_iff_ne_nil.mpr hT_ne
  have hch := List.isChain_iff_getElem.mp (tPrimeList_chain σ)
  have hpref : ∀ i (hi : i < (tPrimeList σ).length), ∃ hiT : i < T.length,
      (tPrimeList σ)[i] = T[i]'hiT := fun i ↦ by
    induction i with
    | zero => exact fun _ ↦ ⟨hT_len, by
        rw [← List.head_eq_getElem_zero htp_ne, ← List.head_eq_getElem_zero hT_ne,
          tPrimeList_head hs htk, hT_head]⟩
    | succ i ih =>
      intro hi; obtain ⟨hiT, hi_eq⟩ := ih (by omega)
      have h1 := hch i hi; rw [hi_eq] at h1
      have hi1T : i + 1 < T.length := by_contra fun hge ↦ by
        have hlast_eq : T[i]'hiT = T.getLast hT_ne := by
          rw [List.getLast_eq_getElem]; exact getElem_eq_of_idx T hiT (by omega) (by omega)
        have := hT_last _ h1.2.1 (hlast_eq ▸ h1.1); have := h1.2.2.1; omega
      have h2 := hT_step i hi1T
      exact ⟨hi1T, le_antisymm (h1.2.2.2 (T[i + 1]'hi1T) h2.2.1 h2.1 h2.2.2.1)
        (h2.2.2.2 ((tPrimeList σ)[i + 1]) h1.2.1 h1.1 h1.2.2.1)⟩
  have hlen_eq : (tPrimeList σ).length = T.length := by
    have hle : (tPrimeList σ).length ≤ T.length := by
      have := (hpref ((tPrimeList σ).length - 1) (Nat.sub_lt htp_len one_pos)).1; omega
    refine le_antisymm hle ?_; by_contra! hlt
    let m := (tPrimeList σ).length - 1
    have hlast_eq : tPrimeLast σ hs htk = T[m]'(by omega) := by
      rw [tPrimeLast_def, List.getLast_eq_getElem]; exact (hpref m (Nat.sub_lt htp_len one_pos)).2
    have hstep := hT_step m (by omega)
    have hnext : T[(tPrimeList σ).length]'hlt = T[m + 1]'(by omega) :=
      getElem_eq_of_idx T hlt (by omega) (by dsimp only [m]; omega)
    have hmax := tPrimeLast_maximal σ hs htk (T[(tPrimeList σ).length]'hlt)
      (hnext ▸ hstep.2.1) (by rw [hlast_eq, hnext]; exact hstep.1)
    have := hnext ▸ hstep.2.2.1; omega
  exact List.ext_getElem hlen_eq fun i hi1 _ ↦ (hpref i hi1).2

/-- Infinite family example illustrating the equality theorem for `m = x_2 x_5 x_7 x_{i_4}
x_{i_5} x_{i_6}` with `i_4 ≥ 9` (`8 ≤ a₄.1`), giving Waldschmidt constant `13 / 5`. -/
theorem example_eq_lowerBound_family {K : Type*} [Field K] {n : ℕ}
    {a₄ a₅ a₆ : Fin n} (ha₄ : 8 ≤ a₄.1) (ha₄₅ : a₄ < a₅) (ha₅₆ : a₅ < a₆) :
    let σ : Finset (Fin n) :=
      {⟨1, by have := Fin.lt_def.mp (ha₄₅.trans ha₅₆); have := a₆.2; omega⟩,
       ⟨4, by have := Fin.lt_def.mp (ha₄₅.trans ha₅₆); have := a₆.2; omega⟩,
       ⟨6, by have := Fin.lt_def.mp (ha₄₅.trans ha₅₆); have := a₆.2; omega⟩,
       a₄, a₅, a₆}
    waldschmidtConstant (sfPrincipalBorelIdeal K σ) = 13 / 5 := by
  intro σ; have hn11 : 11 ≤ n := by
    have : a₄.1 < a₅.1 := ha₄₅; have : a₅.1 < a₆.1 := ha₅₆; have := a₆.2; omega
  let b1 : Fin n := ⟨1, by omega⟩; let b4 : Fin n := ⟨4, by omega⟩
  let b6 : Fin n := ⟨6, by omega⟩; let L : List (Fin n) := [b1, b4, b6, a₄, a₅, a₆]
  have hL : L.Pairwise (· < ·) := List.isChain_iff_pairwise.mp <|
    .cons_cons (Fin.lt_def.mpr (by simp [b1, b4])) <| .cons_cons (Fin.lt_def.mpr
      (by simp [b4, b6])) <| .cons_cons (Fin.lt_def.mpr (by simp [b6]; omega)) <|
        .cons_cons ha₄₅ (.cons_cons ha₅₆ (.singleton _))
  have hσ : σ = L.toFinset := by ext x; simp [σ, L, b1, b4, b6]
  have hcard : σ.card = 6 := by rw [hσ, List.toFinset_card_of_nodup hL.nodup]; rfl
  have hs : σ.Nonempty := ⟨b1, by rw [hσ]; simp [L]⟩
  have hemb := orderEmbOfFin_toFinset_of_pairwise L hL hσ
  let g0 : Fin σ.card := ⟨0, by omega⟩; let g1 : Fin σ.card := ⟨1, by omega⟩
  let g2 : Fin σ.card := ⟨2, by omega⟩; let g3 : Fin σ.card := ⟨3, by omega⟩
  have ho : oneIdx σ g0 = 2 ∧ oneIdx σ g1 = 5 ∧ oneIdx σ g2 = 7 ∧ oneIdx σ g3 = a₄.1 + 1 := by
    simp [oneIdx_def, hemb, L, g0, g1, g2, g3, b1, b4, b6]
  have hg0_gap : IsGapIndex σ g0 := (isGapIndex_iff_oneIdx σ g0).mpr <| Or.inr
    ⟨by dsimp [g0]; omega, by change oneIdx σ g0 + 1 < oneIdx σ g1; rw [ho.1, ho.2.1]; decide⟩
  have hg2_gap : IsGapIndex σ g2 := (isGapIndex_iff_oneIdx σ g2).mpr <| Or.inr
    ⟨by dsimp [g2]; omega, by
      change oneIdx σ g2 + 1 < oneIdx σ g3; rw [ho.2.2.1, ho.2.2.2]; omega⟩
  have hminGap : minGap σ hs = g0 := le_antisymm
    (minGap_le σ hs ((mem_gapIndices_iff σ g0).mpr hg0_gap)) (Fin.le_def.mpr (Nat.zero_le _))
  have htk : oneIdx σ (minGap σ hs) < σ.card := by rw [hminGap, hcard, ho.1]; decide
  have htp_eq : tPrimeList σ = [g0] := tPrimeList_eq_of_spec hs htk [g0] (by simp)
    (by simp [hminGap]) (fun i hi ↦ by simp at hi) fun t _ hlt ↦ by
      have ht2 : g2 ≤ t := Fin.le_def.mpr (by
        rw [List.getLast_singleton, ho.1] at hlt; dsimp [g2]; omega)
      exact (by rw [hcard, ho.2.2.1]; decide : σ.card ≤ oneIdx σ g2).trans
        ((strictMono_oneIdx σ).monotone ht2)
  have hlast : tPrimeLast σ hs htk = g0 := by rw [tPrimeLast_def]; simp [htp_eq]
  have htl : cutoffGapIndex σ hs htk = g2 := by
    have hspec := cutoffGapIndex_spec σ hs htk
    refine le_antisymm (not_lt.mp fun hlt ↦ ?_) (Fin.le_def.mpr (by
      have h := hspec.2.1; rw [hlast, ho.1] at h; dsimp [g2]; omega))
    have hlt_spec := hspec.2.2.2 g2 ((mem_gapIndices_iff σ g2).mpr hg2_gap) hlt
    rw [hlast, ho.1] at hlt_spec; dsimp [g2] at hlt_spec; omega
  have hmain : waldschmidtConstant (sfPrincipalBorelIdeal K σ) = lowerBoundExpr σ hs htk := by
    refine waldschmidtConstant_eq_lowerBound σ hs htk fun j tp _ h1 h2 ↦ ?_
    have hlen1 : (tPrimeList σ).length = 1 := by rw [htp_eq]; rfl
    have hj0 : j.1 = 0 := by have := j.2; omega
    have htkj : (tPrimeList σ)[j.1] = g0 := (getElem_congr_list htp_eq j.2).trans (by simp [hj0])
    have htprev : (if h : j.1 + 1 < (tPrimeList σ).length then (tPrimeList σ)[j.1 + 1]
        else cutoffGapIndex σ hs htk) = g2 := by rw [dite_eq_right (by omega), htl]
    rw [htkj] at h1 ⊢; rw [htprev] at h2 ⊢
    have htp_g1 : tp = g1 := Fin.ext (by
      have h1' : g0.1 < tp.1 := h1; have h2' : tp.1 < g2.1 := h2
      dsimp only [g0, g2, g1] at h1' h2' ⊢; omega)
    rw [htp_g1,
      show (tailInterval σ g0).card = 2 from by rw [card_tailInterval_eq_oneIdx, ho.1]; rfl,
      show (tailInterval σ g2).card = 5 from by rw [card_tailInterval_eq_oneIdx, ho.2.2.1]; rfl,
      ho.1, ho.2.1]
    dsimp only [g1]; norm_num
  have hempty : IsEmpty (Fin ((tPrimeList σ).length - 1)) := ⟨fun j ↦ by
    have := j.2; have h := congrArg List.length htp_eq; simp at h; omega⟩
  rw [lowerBoundExpr_def, Fintype.sum_empty, hlast, htl, hminGap, hcard,
    show (tailInterval σ g0).card = 2 from by rw [card_tailInterval_eq_oneIdx, ho.1]; rfl,
    show (tailInterval σ g2).card = 5 from by rw [card_tailInterval_eq_oneIdx, ho.2.2.1]; rfl,
    ho.1] at hmain
  linarith

/-- Concrete 15-element example in `Fin 20` computed from the truncation corollary, giving
Waldschmidt constant `5`. -/
theorem example_cor_fin20 {K : Type*} [Field K] :
    let σ : Finset (Fin 20) := {1, 3, 4, 6, 7, 8, 10, 11, 12, 13, 15, 16, 17, 18, 19}
    (gapList σ).map (fun j ↦ j.1 + 1) = [1, 3, 6, 10, 15] ∧
      (gapList σ).map (oneIdx σ) = [2, 5, 9, 14, 20] ∧
      (tPrimeList σ).map (fun j ↦ j.1 + 1) = [1, 3, 6, 10] ∧
      waldschmidtConstant (sfPrincipalBorelIdeal K σ) = 5 := by
  intro σ; have hs : σ.Nonempty := ⟨1, by decide⟩
  let L : List (Fin 20) := [1, 3, 4, 6, 7, 8, 10, 11, 12, 13, 15, 16, 17, 18, 19]
  have hL : L.Pairwise (· < ·) := by decide
  have hσ : σ = L.toFinset := by decide
  have hcard : σ.card = 15 := by rw [hσ, List.toFinset_card_of_nodup hL.nodup]; rfl
  have hemb := orderEmbOfFin_toFinset_of_pairwise L hL hσ
  let g0 : Fin σ.card := ⟨0, by omega⟩; let g2 : Fin σ.card := ⟨2, by omega⟩
  let g5 : Fin σ.card := ⟨5, by omega⟩; let g9 : Fin σ.card := ⟨9, by omega⟩
  let g14 : Fin σ.card := ⟨14, by omega⟩; let G : List (Fin σ.card) := [g0, g2, g5, g9, g14]
  have ho : oneIdx σ g0 = 2 ∧ oneIdx σ g2 = 5 ∧ oneIdx σ g5 = 9 ∧
      oneIdx σ g9 = 14 ∧ oneIdx σ g14 = 20 := by
    simp [oneIdx_def, hemb, L, g0, g2, g5, g9, g14]
  have hgap : gapIndices σ = G.toFinset := by
    ext ⟨jv, hjv⟩; rw [mem_gapIndices_iff, isGapIndex_iff_oneIdx]
    have hj15 : jv < 15 := hcard ▸ hjv
    interval_cases jv <;> simp [G, g0, g2, g5, g9, g14, Fin.ext_iff, oneIdx_def, hemb, L, hcard]
  have hG_cases : ∀ q ∈ gapIndices σ, q = g0 ∨ q = g2 ∨ q = g5 ∨ q = g9 ∨ q = g14 := fun q hq ↦ by
    rw [hgap] at hq; simpa [G] using hq
  have hgapList : gapList σ = G := by
    rw [gapList_def, hgap]
    exact sort_toFinset_of_pairwise G (List.isChain_iff_pairwise.mp <|
      .cons_cons (Fin.lt_def.mpr (by simp [g0, g2])) <|
      .cons_cons (Fin.lt_def.mpr (by simp [g2, g5])) <|
      .cons_cons (Fin.lt_def.mpr (by simp [g5, g9])) <|
      .cons_cons (Fin.lt_def.mpr (by simp [g9, g14])) (.singleton _))
  have hminGap : minGap σ hs = g0 :=
    le_antisymm (minGap_le σ hs (by rw [hgap]; simp [G])) (Fin.le_def.mpr (Nat.zero_le _))
  have htk : oneIdx σ (minGap σ hs) < σ.card := by rw [hminGap, hcard, ho.1]; decide
  have htp_eq : tPrimeList σ = [g0, g2, g5, g9] := tPrimeList_eq_of_spec hs htk [g0, g2, g5, g9]
    (by simp) (by simp [hminGap])
    (fun i hi ↦ by
      have hi3 : i < 3 := by simp only [List.length_cons, List.length_nil] at hi; omega
      interval_cases i
      · refine ⟨by simp [ho.1, g2], by rw [hgap]; simp [G],
          by change oneIdx σ g2 ≤ σ.card - 1; rw [ho.2.1, hcard]; decide, fun t ht h1 _ ↦ ?_⟩
        rcases hG_cases t ht with rfl | rfl | rfl | rfl | rfl <;>
          simp [g0, g2, g5, g9, g14, ho.1, Fin.le_def] at h1 ⊢
      · refine ⟨by simp [ho.2.1, g5], by rw [hgap]; simp [G],
          by change oneIdx σ g5 ≤ σ.card - 1; rw [ho.2.2.1, hcard]; decide, fun t ht h1 _ ↦ ?_⟩
        rcases hG_cases t ht with rfl | rfl | rfl | rfl | rfl <;>
          simp [g0, g2, g5, g9, g14, ho.2.1, Fin.le_def] at h1 ⊢
      · refine ⟨by simp [ho.2.2.1, g9], by rw [hgap]; simp [G],
          by change oneIdx σ g9 ≤ σ.card - 1; rw [ho.2.2.2.1, hcard], fun t ht h1 _ ↦ ?_⟩
        rcases hG_cases t ht with rfl | rfl | rfl | rfl | rfl <;>
          simp [g0, g2, g5, g9, g14, ho.2.2.1, Fin.le_def] at h1 ⊢)
    (fun t ht hlt ↦ by
      have hl : [g0, g2, g5, g9].getLast (by simp) = g9 := rfl
      rw [hl, ho.2.2.2.1] at hlt
      rcases hG_cases t ht with rfl | rfl | rfl | rfl | rfl <;>
        simp [g0, g2, g5, g9, g14] at hlt
      rw [ho.2.2.2.2, hcard]; decide)
  have hlast : tPrimeLast σ hs htk = g9 := by rw [tPrimeLast_def]; simp [htp_eq]
  have htl : cutoffGapIndex σ hs htk = g14 := by
    have hspec := cutoffGapIndex_spec σ hs htk; have hge := hspec.2.1
    rw [hlast, ho.2.2.2.1] at hge
    rcases hG_cases _ ((mem_gapIndices_iff σ _).mpr hspec.1) with h | h | h | h | h
    · rw [h] at hge; simp [g0] at hge
    · rw [h] at hge; simp [g2] at hge
    · rw [h] at hge; simp [g5] at hge
    · rw [h] at hge; simp [g9] at hge
    · exact h
  have htrunc : ∀ t ∈ gapIndices σ, t < tPrimeLast σ hs htk → t ∈ tPrimeList σ := by
    intro t ht hlt; rw [hlast] at hlt; rw [htp_eq]
    rcases hG_cases t ht with rfl | rfl | rfl | rfl | rfl <;>
      simp [g0, g2, g5, g9, g14, Fin.lt_def] at hlt ⊢
  have hnone : ¬ ∃ tp ∈ gapIndices σ,
      tPrimeLast σ hs htk < tp ∧ tp < cutoffGapIndex σ hs htk := by
    rintro ⟨tp, htp, h1, h2⟩; rw [hlast] at h1; rw [htl] at h2
    rcases hG_cases tp htp with rfl | rfl | rfl | rfl | rfl <;>
      simp [g0, g2, g5, g9, g14, Fin.lt_def] at h1 h2
  have hmain := waldschmidtConstant_eq_of_truncation (K := K) σ hs htk htrunc hnone
  have hc0 : (tailInterval σ g0).card = 2 := by rw [card_tailInterval_eq_oneIdx, ho.1]; rfl
  have hc2 : (tailInterval σ g2).card = 3 := by rw [card_tailInterval_eq_oneIdx, ho.2.1]; rfl
  have hc5 : (tailInterval σ g5).card = 4 := by rw [card_tailInterval_eq_oneIdx, ho.2.2.1]; rfl
  have hc9 : (tailInterval σ g9).card = 5 := by rw [card_tailInterval_eq_oneIdx, ho.2.2.2.1]; rfl
  have hc14 : (tailInterval σ g14).card = 6 := by
    rw [card_tailInterval_eq_oneIdx, ho.2.2.2.2]; rfl
  have hsum_mid :
      (∑ j : Fin ((tPrimeList σ).length - 1),
        ((oneIdx σ ((tPrimeList σ)[j.1 + 1]'(by have := j.2; omega)) : ℝ) -
          (oneIdx σ ((tPrimeList σ)[j.1]'(by have := j.2; omega)) : ℝ)) /
          ((tailInterval σ ((tPrimeList σ)[j.1 + 1]'(by have := j.2; omega))).card : ℝ)) = 3 := by
    let e : Fin ((tPrimeList σ).length - 1) ≃ Fin 3 :=
      (Fin.castOrderIso (by rw [htp_eq]; rfl)).toEquiv
    simp_rw [getElem_congr_list htp_eq]
    rw [← Equiv.sum_comp e.symm, Fin.sum_univ_three]
    have h0 : (e.symm 0).1 = 0 := rfl; have h1 : (e.symm 1).1 = 1 := rfl
    have h2 : (e.symm 2).1 = 2 := rfl; simp_rw [h0, h1, h2]
    simp only [List.getElem_cons_zero, List.getElem_cons_succ, hc2, hc5, hc9,
      ho.1, ho.2.1, ho.2.2.1, ho.2.2.2.1]; norm_num
  rw [lowerBoundExpr_def, hsum_mid, hlast, htl, hminGap, hcard, hc0, hc14,
    ho.1, ho.2.2.2.1] at hmain
  refine ⟨by rw [hgapList]; rfl, by rw [hgapList]; simp [G, ho], by rw [htp_eq]; rfl, ?_⟩
  linarith

end Examples

/-! ### 3. Sequences `seqA`, `seqB` and rational realization -/

section RationalRealization

/-- First auxiliary sequence `a_j` defined by `a_0 = 1` and `a_{j+1} = a_j + j`. -/
def seqA : ℕ → ℕ
  | 0 => 1
  | j + 1 => seqA j + j

/-- Definitional unfolding of `seqA`. -/
lemma seqA_def (j : ℕ) :
    seqA j = match j with | 0 => 1 | j + 1 => seqA j + j := by cases j <;> rfl

/-- Base value `seqA 0 = 1`. -/
@[simp] theorem seqA_zero : seqA 0 = 1 := by rw [seqA_def]

/-- Step recurrence `seqA (j + 1) = seqA j + j`. -/
@[simp] theorem seqA_succ (j : ℕ) : seqA (j + 1) = seqA j + j := by rw [seqA_def]

/-- Second auxiliary sequence `b_j` defined by `b_0 = 0` and `b_{j+1} = b_j + (j + 1)`. -/
def seqB : ℕ → ℕ
  | 0 => 0
  | j + 1 => seqB j + (j + 1)

/-- Definitional unfolding of `seqB`. -/
lemma seqB_def (j : ℕ) :
    seqB j = match j with | 0 => 0 | j + 1 => seqB j + (j + 1) := by cases j <;> rfl

/-- Base value `seqB 0 = 0`. -/
@[simp] theorem seqB_zero : seqB 0 = 0 := by rw [seqB_def]

/-- Step recurrence `seqB (j + 1) = seqB j + (j + 1)`. -/
@[simp] theorem seqB_succ (j : ℕ) : seqB (j + 1) = seqB j + (j + 1) := by rw [seqB_def]

/-- Signed difference identity `(seqB j : ℤ) - seqA j = (j : ℤ) - 1`. -/
theorem seqB_sub_seqA_int (j : ℕ) : (seqB j : ℤ) - seqA j = (j : ℤ) - 1 := by
  induction j with
  | zero => simp
  | succ j ih => simp only [seqB_succ, seqA_succ, Nat.cast_add]; omega

/-- Natural-number difference identity `seqB j - seqA j = j - 1`. -/
theorem seqB_sub_seqA (j : ℕ) : seqB j - seqA j = j - 1 := by
  have h := seqB_sub_seqA_int j; omega

/-- Offset recurrence `seqA j = seqB (j - 1) + 1` for `1 ≤ j`. -/
theorem seqA_eq_seqB_pred_add_one {j : ℕ} (hj : 1 ≤ j) : seqA j = seqB (j - 1) + 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [Nat.add_comm 1 m]; simp only [Nat.add_sub_cancel]
  have h := seqB_sub_seqA_int m; simp only [seqA_succ]; omega

private lemma one_le_seqA (j : ℕ) : 1 ≤ seqA j := by
  induction j with | zero => simp | succ j ih => simp only [seqA_succ]; omega

private lemma seqB_mono : Monotone seqB :=
  monotone_nat_of_le_succ fun j ↦ by simp only [seqB_succ]; omega

private lemma orderEmbOfFin_Icc_val {n : ℕ} (a b : Fin n) (hab : a ≤ b)
    (r : Fin (Finset.Icc a b).card) : ((Finset.Icc a b).orderEmbOfFin rfl r).1 = a.1 + r.1 := by
  let g : Fin (Finset.Icc a b).card → Fin n := fun q ↦
    ⟨a.1 + q.1, by have hq := q.2; simp only [Fin.card_Icc] at hq; omega⟩
  have hg_mono : StrictMono g := fun _ _ hq ↦
    Fin.lt_def.mpr (Nat.add_lt_add_left (Fin.lt_def.mp hq) a.1)
  have hg_mem : ∀ q, g q ∈ Finset.Icc a b := fun q ↦ Finset.mem_Icc.mpr
    ⟨Fin.le_def.mpr (by dsimp only [g]; omega), Fin.le_def.mpr (by
      have hq := q.2; simp only [Fin.card_Icc] at hq; dsimp only [g]; omega)⟩
  exact congrArg Fin.val (congrFun (Finset.orderEmbOfFin_unique rfl hg_mem hg_mono) r).symm

private lemma realization_k_eq_one {K : Type*} [Field K] (c b : ℕ) (hb : 0 < b) :
    let n := c + b
    let σ : Finset (Fin n) := Finset.Icc ⟨b - 1, by omega⟩ ⟨c + b - 1, by omega⟩
    σ.Nonempty ∧ (gapIndices σ).card = 1 ∧
      waldschmidtConstant (sfPrincipalBorelIdeal K σ) = ((c + b : ℕ) : ℝ) / (b : ℝ) := by
  intro n σ; let lo : Fin n := ⟨b - 1, by omega⟩; let hi : Fin n := ⟨c + b - 1, by omega⟩
  have hle : lo ≤ hi := Fin.le_def.mpr (by dsimp only [lo, hi]; omega)
  have hs : σ.Nonempty := Finset.nonempty_Icc.mpr hle
  have hcard : σ.card = c + 1 := by
    change (Finset.Icc lo hi).card = c + 1; rw [Fin.card_Icc]; dsimp only [lo, hi]; omega
  have horder_val : ∀ r : Fin σ.card, (σ.orderEmbOfFin rfl r).1 = (b - 1) + r.1 := fun r ↦ by
    simpa [σ, lo] using orderEmbOfFin_Icc_val lo hi hle r
  have hgap_eq : gapIndices σ = {maxGap σ hs} := by
    ext r; rw [mem_gapIndices_iff, isGapIndex_iff_oneIdx, Finset.mem_singleton]
    refine ⟨fun h ↦ h.elim (fun hr ↦ Fin.ext (hr.trans (maxGap_val σ hs).symm)) fun ⟨_, hlt⟩ ↦ by
        rw [oneIdx_def, oneIdx_def, horder_val, horder_val] at hlt
        change (b - 1) + r.1 + 1 + 1 < (b - 1) + (r.1 + 1) + 1 at hlt; omega,
      fun h ↦ h ▸ Or.inl (maxGap_val σ hs)⟩
  have hupper :
      waldschmidtConstant (sfPrincipalBorelIdeal K σ) ≤ ((c + b : ℕ) : ℝ) / (b : ℝ) := by
    let y : Fin n → ℝ := fun _ ↦ 1 / (b : ℝ)
    have h1 : ∀ r : Fin σ.card, 1 ≤ ∑ v ∈ tailInterval σ r, y v := fun r ↦ by
      have hcard_r : (tailInterval σ r).card = b := by rw [card_tailInterval, horder_val]; omega
      rw [Finset.sum_const, hcard_r, nsmul_eq_mul,
        mul_one_div_cancel (Nat.cast_ne_zero.mpr hb.ne')]
    have hsum : ∑ v : Fin n, y v = ((c + b : ℕ) : ℝ) / (b : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div]
    exact (waldschmidtConstant_le_of_submatrix_primal hs y
      (fun _ ↦ div_nonneg zero_le_one (Nat.cast_nonneg _)) h1
      (fun _ _ _ _ ↦ le_rfl) (fun _ _ _ ↦ le_rfl)).trans_eq hsum
  have hlower :
      ((c + b : ℕ) : ℝ) / (b : ℝ) ≤ waldschmidtConstant (sfPrincipalBorelIdeal K σ) := by
    let z : Finset (Fin n) → ℝ := fun C ↦
      if C.card = b then 1 / (Nat.choose (n - 1) (b - 1) : ℝ) else 0
    have hz0 : ∀ C, 0 ≤ z C := fun C ↦ by dsimp only [z]; split_ifs <;> positivity
    have hz_supp : ∀ C, z C ≠ 0 → C ∈ minimalPrimeFinsets (sfPrincipalBorelIdeal K σ) :=
      fun C hC ↦ by
        have hCb : C.card = b := by by_contra hne; exact hC (ite_eq_right hne)
        have hmax_ord : (σ.orderEmbOfFin rfl (maxGap σ hs)).1 = b - 1 + c := by
          simpa [maxGap_val, hcard] using horder_val (maxGap σ hs)
        have hmax_v : (maxGap σ hs).1 = c := by rw [maxGap_val, hcard]; omega
        refine mem_minimalPrimeFinsets_sfPrincipalBorelIdeal_of_lt_card σ
          ((mem_gapIndices_iff σ _).mp (maxGap_mem_gapIndices σ hs)) ?_ fun q hq hlt ↦ ?_
        · rw [tailInterval_def, isSquarefreeBorelMove_Icc_iff (Fin.le_def.mpr <| by
            have := pos_le_oneIdx σ (maxGap σ hs); rw [oneIdx_def] at this; dsimp; omega)]
          refine ⟨by rw [hCb, hmax_ord, hmax_v]; omega, fun x _ ↦ ?_⟩
          rw [Fin.le_def]; simp_rw [hmax_ord]; have hx := x.2; dsimp only [n] at hx; omega
        · rw [hgap_eq, Finset.mem_singleton] at hq; exact absurd (hq ▸ hlt) (lt_irrefl _)
    have hbn : b ≤ n := by dsimp only [n]; omega
    let B := (Finset.univ : Finset (Fin n)).powersetCard b
    have hz_col : ∀ e : Fin n,
        ∑ C ∈ (minimalPrimeFinsets (sfPrincipalBorelIdeal K σ)).filter (e ∈ ·), z C ≤ 1 :=
      fun e ↦ by
        let M := minimalPrimeFinsets (sfPrincipalBorelIdeal K σ)
        have hsum_eq : ∑ C ∈ M.filter (e ∈ ·), z C =
            ∑ C ∈ (M.filter (e ∈ ·)).filter (fun C ↦ C.card = b),
              1 / (Nat.choose (n - 1) (b - 1) : ℝ) := by
          dsimp only [z]; exact (Finset.sum_filter _ _).symm
        rw [hsum_eq, Finset.sum_const, nsmul_eq_mul]
        have hfilter_sub : (M.filter (e ∈ ·)).filter (fun C ↦ C.card = b) ⊆ B.filter (e ∈ ·) :=
          fun C hC ↦ by
            rw [Finset.mem_filter, Finset.mem_filter] at hC
            exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ C, hC.2⟩,
              hC.1.2⟩
        have hcard_Be : (B.filter (e ∈ ·)).card = Nat.choose (n - 1) (b - 1) := by
          have hbij : (B.filter (e ∈ ·)).card =
              ((Finset.univ.erase e).powersetCard (b - 1)).card :=
            Finset.card_bij (fun C _ ↦ C.erase e)
              (fun C hC ↦ by
                rw [Finset.mem_filter, Finset.mem_powersetCard] at hC
                exact Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase e hC.1.1,
                  by rw [Finset.card_erase_of_mem hC.2, hC.1.2]⟩)
              (fun C₁ hC₁ C₂ hC₂ heq ↦ by
                rw [← Finset.insert_erase (Finset.mem_filter.mp hC₁).2,
                  ← Finset.insert_erase (Finset.mem_filter.mp hC₂).2, heq])
              (fun D hD ↦ by
                rw [Finset.mem_powersetCard] at hD
                have heD : e ∉ D := fun hm ↦ Finset.notMem_erase e _ (hD.1 hm)
                exact ⟨insert e D, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
                  ⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem heD, hD.2]; omega⟩,
                  Finset.mem_insert_self e D⟩, Finset.erase_insert heD⟩)
          rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ e),
            Finset.card_univ, Fintype.card_fin]
        have hcard_le := hcard_Be ▸ Finset.card_le_card hfilter_sub
        have hpos_ch : (0 : ℝ) < Nat.choose (n - 1) (b - 1) :=
          Nat.cast_pos.mpr (Nat.choose_pos (by dsimp only [n]; omega))
        calc (((M.filter (e ∈ ·)).filter (fun C ↦ C.card = b)).card : ℝ) *
              (1 / (Nat.choose (n - 1) (b - 1) : ℝ))
            ≤ (Nat.choose (n - 1) (b - 1) : ℝ) * (1 / (Nat.choose (n - 1) (b - 1) : ℝ)) := by
              gcongr
          _ = 1 := mul_one_div_cancel hpos_ch.ne'
    have hz_sum : ∑ C ∈ minimalPrimeFinsets (sfPrincipalBorelIdeal K σ), z C =
        ((c + b : ℕ) : ℝ) / (b : ℝ) := by
      have heq_filt :
          (minimalPrimeFinsets (sfPrincipalBorelIdeal K σ)).filter (fun C ↦ C.card = b) = B := by
        ext C; simp only [Finset.mem_filter, B, Finset.mem_powersetCard, Finset.subset_univ,
          true_and]
        refine ⟨fun h ↦ h.2, fun h ↦ ⟨hz_supp C ?_, h⟩⟩
        dsimp only [z]; rw [ite_eq_left h]
        exact one_div_ne_zero
          (Nat.cast_ne_zero.mpr (Nat.choose_pos (by dsimp only [n]; omega)).ne')
      rw [show ∑ C ∈ minimalPrimeFinsets (sfPrincipalBorelIdeal K σ), z C =
            ∑ C ∈ B, 1 / (Nat.choose (n - 1) (b - 1) : ℝ) from by
          dsimp only [z]; rw [← Finset.sum_filter, heq_filt],
        Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one_div, choose_div_choose_pred_eq hb hbn]
    exact hz_sum ▸ le_waldschmidtConstant_of_dual
      (isSquarefreeMonomialIdeal_sfPrincipalBorelIdeal K σ) (sfPrincipalBorelIdeal_ne_bot K σ)
      (sfPrincipalBorelIdeal_ne_top K hs) hz0 hz_supp hz_col
  exact ⟨hs, by rw [hgap_eq, Finset.card_singleton], le_antisymm hupper hlower⟩

private lemma realization_k_ge_two {K : Type*} [Field K] {k : ℕ} (hk : 2 ≤ k) (c b : ℕ)
    (hb : 0 < b) :
    ∃ (n : ℕ) (σ : Finset (Fin n)), σ.Nonempty ∧ (gapIndices σ).card = k ∧
      waldschmidtConstant (sfPrincipalBorelIdeal K σ) = ((c + k * b : ℕ) : ℝ) / (b : ℝ) := by
  let n : ℕ := c + k * b + seqB (k - 1)
  let L0 : ℕ → ℕ := fun j ↦ if j = 0 then b - 1 else c + j * b + seqA j
  let R0 : ℕ → ℕ := fun j ↦ c + (j + 1) * b + seqB j - 1
  let degBlock : ℕ → ℕ := fun j ↦ R0 j - L0 j + 1
  let prefCard : ℕ → ℕ := fun m ↦ ∑ j ∈ Finset.range m, degBlock j
  have hR0_pos : ∀ j, 1 ≤ c + (j + 1) * b + seqB j := fun j ↦ by
    have : b ≤ (j + 1) * b := Nat.le_mul_of_pos_left b (Nat.succ_pos j); omega
  have hL0_le_R0 : ∀ j, L0 j ≤ R0 j := fun j ↦ by
    dsimp only [L0, R0]; split_ifs with h0
    · subst h0; simp only [zero_add, one_mul, seqB_zero, add_zero]; omega
    · have := seqB_sub_seqA_int j; rw [Nat.succ_mul]; omega
  have hgap_step : ∀ j, R0 j + 2 = L0 (j + 1) := fun j ↦ by
    dsimp only [L0, R0]; rw [ite_eq_right (Nat.succ_ne_zero j)]
    have ha : seqA (j + 1) = seqB j + 1 := by
      simpa using seqA_eq_seqB_pred_add_one (Nat.succ_pos j)
    have := hR0_pos j; omega
  have hR0_lt_n : ∀ {j : ℕ}, j < k → R0 j < n := fun {j} hj ↦ by
    dsimp only [R0, n]; have := Nat.mul_le_mul_right b (by omega : j + 1 ≤ k)
    have := seqB_mono (show j ≤ k - 1 by omega); have := hR0_pos j; omega
  have hdeg_eq : ∀ j, degBlock j = if j = 0 then c + 1 else b + j - 1 := fun j ↦ by
    dsimp only [degBlock, L0, R0]; split_ifs with h0
    · subst h0; simp only [zero_add, one_mul, seqB_zero, add_zero]; omega
    · have := seqB_sub_seqA_int j; have := hR0_pos j; rw [Nat.succ_mul]; omega
  have hdeg_pos : ∀ j, 1 ≤ degBlock j := fun j ↦ by rw [hdeg_eq]; split_ifs <;> omega
  have hpref_succ : ∀ m, prefCard (m + 1) = prefCard m + degBlock m :=
    fun m ↦ Finset.sum_range_succ degBlock m
  have hpref_eq : ∀ j, prefCard (j + 1) = c + j * b + seqA j := fun j ↦ by
    induction j with
    | zero => dsimp only [prefCard]; rw [Finset.sum_range_one, hdeg_eq 0, ite_eq_left rfl]; simp
    | succ j ih =>
      rw [hpref_succ (j + 1), ih, hdeg_eq (j + 1), ite_eq_right (Nat.succ_ne_zero j),
        seqA_succ, Nat.succ_mul]; omega
  have hpref_pos : ∀ j, 1 ≤ prefCard (j + 1) := fun j ↦ by
    rw [hpref_eq]; have := one_le_seqA j; omega
  have hpref_mono : Monotone prefCard := fun _ _ hab ↦
    Finset.sum_le_sum_of_subset (Finset.range_mono hab)
  let blockNat : ℕ → List ℕ := fun j ↦ (List.range (degBlock j)).map (L0 j + ·)
  let listNat : ℕ → List ℕ := fun m ↦ (List.range m).flatMap blockNat
  have hblock_bounds : ∀ j x, x ∈ blockNat j → L0 j ≤ x ∧ x ≤ R0 j := fun j x hx ↦ by
    simp only [blockNat, List.mem_map, List.mem_range] at hx
    rcases hx with ⟨t, ht, rfl⟩; have := hL0_le_R0 j; dsimp only [degBlock] at ht; omega
  have hlist_succ : ∀ m, listNat (m + 1) = listNat m ++ blockNat m := fun m ↦ by
    dsimp only [listNat]; rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
  have hlist_len : ∀ m, (listNat m).length = prefCard m := fun m ↦ by
    induction m with
    | zero => simp [listNat, prefCard]
    | succ m ih =>
      rw [hlist_succ, List.length_append, ih, show (blockNat m).length = degBlock m by
        simp [blockNat], ← hpref_succ]
  have hlist_lt_L0 : ∀ m x, x ∈ listNat m → x < L0 m := fun m ↦ by
    induction m with
    | zero => simp [listNat]
    | succ m ih =>
      intro x hx; rw [hlist_succ, List.mem_append] at hx
      rcases hx with hx1 | hx2
      · have := ih x hx1; have := hgap_step m; have := hL0_le_R0 m; omega
      · exact (hblock_bounds m x hx2).2.trans_lt (by have := hgap_step m; omega)
  have hlist_pair : ∀ m, (listNat m).Pairwise (· < ·) := fun m ↦ by
    induction m with
    | zero => simp [listNat]
    | succ m ih =>
      rw [hlist_succ, List.pairwise_append]
      exact ⟨ih, List.pairwise_map.mpr (List.pairwise_lt_range.imp fun h ↦ by omega),
        fun a ha b hb ↦ (hlist_lt_L0 m a ha).trans_le (hblock_bounds m b hb).1⟩
  have hlist_get : ∀ m j t (hj : j < m) (ht : t < degBlock j),
      (listNat m)[prefCard j + t]'(by
        rw [hlist_len]
        exact (Nat.add_lt_add_left ht _).trans_le
          (hpref_succ j ▸ hpref_mono (by omega : j + 1 ≤ m))) = L0 j + t := fun m ↦ by
    induction m with
    | zero => intro j _ hj; omega
    | succ m ih =>
      intro j t hj ht; have hlen_m := hlist_len m
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjm | rfl
      · have hlt_m : prefCard j + t < (listNat m).length := by
          rw [hlen_m]
          exact (Nat.add_lt_add_left ht _).trans_le
            (hpref_succ j ▸ hpref_mono (by omega : j + 1 ≤ m))
        simp_rw [hlist_succ]; rw [List.getElem_append_left hlt_m]; exact ih j t hjm ht
      · have hge_m : (listNat j).length ≤ prefCard j + t := by rw [hlen_m]; omega
        simp_rw [hlist_succ]; rw [List.getElem_append_right hge_m]
        have hsub : prefCard j + t - (listNat j).length = t := by rw [hlen_m]; omega
        simp only [hsub, blockNat, List.getElem_map, List.getElem_range]
  have hlist_lt_n : ∀ x ∈ listNat k, x < n := fun x hx ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [hlist_succ, List.mem_append] at hx
    rcases hx with hx1 | hx2
    · exact (hlist_lt_L0 m x hx1).trans_le
        ((hL0_le_R0 m).trans (hR0_lt_n (Nat.lt_succ_self m)).le)
    · exact (hblock_bounds m x hx2).2.trans_lt (hR0_lt_n (Nat.lt_succ_self m))
  let L : List (Fin n) := (listNat k).attach.map fun x ↦ ⟨x.1, hlist_lt_n x.1 x.2⟩
  have hL_len : L.length = prefCard k := by
    dsimp only [L]; rw [List.length_map, List.length_attach, hlist_len]
  have hL_get : ∀ i (hi : i < L.length), (L[i]'hi).1 =
      (listNat k)[i]'(by rw [hlist_len, ← hL_len]; exact hi) := fun i hi ↦ by dsimp only [L]; simp
  have hL_pair : L.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]; intro i j hi hj hij
    exact Fin.lt_def.mpr <| by
      rw [hL_get i hi, hL_get j hj]
      exact (List.pairwise_iff_getElem.mp (hlist_pair k)) i j _ _ hij
  let σ : Finset (Fin n) := L.toFinset
  have hσ_card : σ.card = prefCard k := (List.toFinset_card_of_nodup hL_pair.nodup).trans hL_len
  have hσ_card_eq : σ.card = c + (k - 1) * b + seqA (k - 1) := by
    rw [hσ_card]; conv_lhs => rw [show k = (k - 1) + 1 by omega]
    exact hpref_eq (k - 1)
  have hs : σ.Nonempty := Finset.card_pos.mp
    (by rw [hσ_card_eq]; have := one_le_seqA (k - 1); omega)
  have hemb := orderEmbOfFin_toFinset_of_pairwise L hL_pair rfl
  have hone_val : ∀ pos : Fin σ.card, oneIdx σ pos = (listNat k)[pos.1]'(by
      rw [hlist_len, ← hσ_card]; exact pos.2) + 1 := fun pos ↦ by rw [oneIdx_def, hemb, hL_get]
  have hone_block : ∀ (pos : Fin σ.card) {j t : ℕ} (hj : j < k) (ht : t < degBlock j),
      pos.1 = prefCard j + t → oneIdx σ pos = L0 j + t + 1 := fun pos {j t} hj ht h ↦ by
    have hlt : prefCard j + t < (listNat k).length := by
      rw [hlist_len]
      exact (Nat.add_lt_add_left ht _).trans_le (hpref_succ j ▸ hpref_mono (by omega : j + 1 ≤ k))
    rw [hone_val, getElem_eq_of_idx (listNat k) _ hlt h, hlist_get k j t hj ht]
  let gapIdx : Fin k → Fin σ.card := fun j ↦ ⟨prefCard (j.1 + 1) - 1, by
    have := hpref_mono (by have := j.2; omega : j.1 + 1 ≤ k); have := hpref_pos j.1
    rw [hσ_card]; omega⟩
  have hgapIdx_strictMono : StrictMono gapIdx := fun j₁ j₂ hj ↦ Fin.lt_def.mpr <| by
    have hj' : j₁.1 < j₂.1 := hj; have := hpref_pos j₁.1
    have h1 : prefCard (j₁.1 + 1) + degBlock (j₁.1 + 1) = prefCard (j₁.1 + 2) :=
      (hpref_succ (j₁.1 + 1)).symm
    have := hdeg_pos (j₁.1 + 1); have := hpref_mono (show j₁.1 + 2 ≤ j₂.1 + 1 by omega)
    dsimp only [gapIdx]; omega
  have hone_gapIdx : ∀ j : Fin k, oneIdx σ (gapIdx j) = R0 j.1 + 1 := fun j ↦ by
    have := hpref_succ j.1; have := hdeg_pos j.1; have := hL0_le_R0 j.1
    rw [hone_block (gapIdx j) (t := degBlock j.1 - 1) j.2 (by omega) (by
      dsimp only [gapIdx]; omega)]
    dsimp only [degBlock]; omega
  have hgap_iff : ∀ r : Fin σ.card, IsGapIndex σ r ↔ ∃ j : Fin k, r = gapIdx j := fun r ↦ by
    have hr_pref : r.1 < prefCard k := hσ_card ▸ r.2
    let S : Finset (Fin k) := Finset.univ.filter fun j ↦ prefCard j.1 ≤ r.1
    have hS : S.Nonempty := ⟨⟨0, by omega⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simp [prefCard]⟩⟩
    let j0 := S.max' hS
    have hj0_le : prefCard j0.1 ≤ r.1 := (Finset.mem_filter.mp (S.max'_mem hS)).2
    have hj0_lt : r.1 < prefCard (j0.1 + 1) := by
      by_cases hj1 : j0.1 + 1 < k
      · by_contra! hge
        have hm := S.le_max' ⟨j0.1 + 1, hj1⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩)
        change j0.1 + 1 ≤ j0.1 at hm; omega
      · have heq_k : j0.1 + 1 = k := by have := j0.2; omega
        rwa [heq_k]
    let t := r.1 - prefCard j0.1; have hsum1 := hpref_succ j0.1
    have ht_lt : t < degBlock j0.1 := by omega
    have hr_one : oneIdx σ r = L0 j0.1 + t + 1 := hone_block r j0.2 ht_lt (by omega)
    rw [isGapIndex_iff_oneIdx]; constructor
    · intro hgap
      by_cases ht_last : t + 1 = degBlock j0.1
      · exact ⟨j0, Fin.ext (by dsimp only [gapIdx]; omega)⟩
      · exfalso; have ht1 : t + 1 < degBlock j0.1 := by omega
        have hr1_lt : r.1 + 1 < σ.card := lt_of_lt_of_eq
          ((show r.1 + 1 < prefCard (j0.1 + 1) by omega).trans_le
            (hpref_mono (by have := j0.2; omega : j0.1 + 1 ≤ k))) hσ_card.symm
        have hr1_one : oneIdx σ ⟨r.1 + 1, hr1_lt⟩ = L0 j0.1 + (t + 1) + 1 :=
          hone_block _ j0.2 ht1 (by
            change r.1 + 1 = prefCard j0.1 + (r.1 - prefCard j0.1 + 1)
            rw [← Nat.add_assoc, Nat.add_sub_cancel' hj0_le])
        rcases hgap with hmax | ⟨_, hlt⟩
        · have := r.2; omega
        · exact absurd (hr1_one ▸ hr_one ▸ hlt) (by omega)
    · rintro ⟨j, rfl⟩
      by_cases hjk : j.1 + 1 = k
      · left; have hpref_k : prefCard (j.1 + 1) = σ.card := by rw [hjk, hσ_card]
        dsimp only [gapIdx]; omega
      · right; have hj1 : j.1 + 1 < k := by have := j.2; omega
        have hr1_lt : (gapIdx j).1 + 1 < σ.card := by
          have h1 := hpref_succ (j.1 + 1)
          rw [show j.1 + 1 + 1 = j.1 + 2 by omega] at h1
          have := hdeg_pos (j.1 + 1); have := hpref_mono (by omega : j.1 + 2 ≤ k)
          have := hpref_pos j.1
          have hlt : (gapIdx j).1 + 1 < prefCard k := by dsimp only [gapIdx]; omega
          exact lt_of_lt_of_eq hlt hσ_card.symm
        refine ⟨hr1_lt, ?_⟩; have := hpref_pos j.1
        have hone_succ : oneIdx σ ⟨(gapIdx j).1 + 1, hr1_lt⟩ = L0 (j.1 + 1) + 1 :=
          (hone_block _ hj1 (hdeg_pos _) (by
            change (gapIdx j).1 + 1 = prefCard (j.1 + 1) + 0
            dsimp only [gapIdx]; omega)).trans (by omega)
        rw [hone_gapIdx, hone_succ, ← hgap_step j.1]; omega
  have hgap_img : gapIndices σ = Finset.univ.image gapIdx := by
    ext r; simp only [mem_gapIndices_iff, Finset.mem_image, Finset.mem_univ, true_and, hgap_iff]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨j, hj.symm⟩, fun ⟨j, hj⟩ ↦ ⟨j, hj.symm⟩⟩
  have hgap_card : (gapIndices σ).card = k := by
    rw [hgap_img, Finset.card_image_of_injective _ hgapIdx_strictMono.injective, Finset.card_fin]
  have hminGap : minGap σ hs = gapIdx ⟨0, by omega⟩ := le_antisymm
    (minGap_le σ hs (by rw [hgap_img]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _))) (by
      obtain ⟨j, hj⟩ := (hgap_iff _).mp ((mem_gapIndices_iff σ _).mp (minGap_mem_gapIndices σ hs))
      rw [hj]; exact hgapIdx_strictMono.monotone (Fin.le_def.mpr (Nat.zero_le _)))
  have htk : oneIdx σ (minGap σ hs) < σ.card := by
    rw [hminGap, hone_gapIdx, hσ_card_eq]; dsimp only [R0]
    simp only [zero_add, one_mul, seqB_zero, add_zero]
    have := Nat.le_mul_of_pos_left b (by omega : 1 ≤ k - 1); have := one_le_seqA (k - 1); omega
  have hone_gap_lt_card : ∀ j : Fin k, oneIdx σ (gapIdx j) < σ.card ↔ j.1 < k - 1 := fun j ↦ by
    rw [hone_gapIdx, hσ_card_eq]
    by_cases hj : j.1 < k - 1
    · have hle : prefCard (j.1 + 2) ≤ prefCard k := hpref_mono (by omega)
      have ha : seqA (j.1 + 1) = seqB j.1 + 1 := by
        simpa using seqA_eq_seqB_pred_add_one (Nat.succ_pos j.1)
      have hpc : prefCard k = c + (k - 1) * b + seqA (k - 1) := hσ_card ▸ hσ_card_eq
      rw [hpref_eq (j.1 + 1), ha, hpc] at hle; dsimp only [R0]; have := hR0_pos j.1
      rw [iff_true_intro hj, iff_true]; omega
    · have hjk : j.1 = k - 1 := by have := j.2; omega
      rw [iff_false_intro hj, iff_false, not_lt, hjk]; dsimp only [R0]; have := hR0_pos (k - 1)
      have := seqB_sub_seqA_int (k - 1); have : (2 : ℤ) ≤ k := by exact_mod_cast hk
      have hkb : (k - 1) * b + b ≤ k * b := by
        conv_rhs => rw [show k = (k - 1) + 1 by omega]; rw [Nat.succ_mul]
      rw [show (k - 1 + 1) * b = (k - 1) * b + b by rw [Nat.succ_mul]]; omega
  let T : List (Fin σ.card) := (List.finRange (k - 1)).map fun j ↦ gapIdx ⟨j.1, by omega⟩
  have hT_len : T.length = k - 1 := by simp [T]
  have hT_ne : T ≠ [] := List.length_pos_iff_ne_nil.mp (by rw [hT_len]; omega)
  have hT_get : ∀ i (hi : i < T.length), T[i]'hi = gapIdx ⟨i, by rw [hT_len] at hi; omega⟩ :=
    fun i hi ↦ by simp [T]
  have hgapIdx_succ : ∀ i (hi : i + 1 < k),
      oneIdx σ (gapIdx ⟨i, by omega⟩) + 1 = (gapIdx ⟨i + 1, hi⟩).1 + 1 := fun i hi ↦ by
    rw [hone_gapIdx]; dsimp only [gapIdx, R0]
    have ha : seqA (i + 1) = seqB i + 1 := by
      simpa using seqA_eq_seqB_pred_add_one (Nat.succ_pos i)
    have := hpref_pos (i + 1); have := hpref_eq (i + 1); have := hR0_pos i; omega
  have htp_eq : tPrimeList σ = T := tPrimeList_eq_of_spec hs htk T hT_ne
    (by rw [List.head_eq_getElem_zero, hT_get 0 (by rw [hT_len]; omega), hminGap])
    (fun i hi ↦ by
      rw [hT_get i (by omega), hT_get (i + 1) hi]
      have hlt_c := (hone_gap_lt_card ⟨i + 1, by omega⟩).mpr (by rw [hT_len] at hi; exact hi)
      have hstep1 := hgapIdx_succ i (by omega)
      refine ⟨by omega, by rw [hgap_img]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _),
        by omega, fun t ht ht1 _ ↦ ?_⟩
      obtain ⟨j, rfl⟩ := (hgap_iff t).mp ((mem_gapIndices_iff σ t).mp ht)
      rw [hgapIdx_strictMono.le_iff_le]; change i + 1 ≤ j.1; by_contra! hle
      have hlt3 := (strictMono_oneIdx σ).monotone
        (hgapIdx_strictMono.monotone (Fin.le_def.mpr (by omega : j.1 ≤ i) : j ≤ ⟨i, by omega⟩))
      have := pos_le_oneIdx σ (gapIdx j); omega)
    (fun t ht hlt ↦ by
      rw [List.getLast_eq_getElem, hT_get (T.length - 1)
        (Nat.sub_lt (by rw [hT_len]; omega) one_pos)] at hlt
      obtain ⟨j, rfl⟩ := (hgap_iff t).mp ((mem_gapIndices_iff σ t).mp ht)
      have hstep := hgapIdx_succ (k - 2) (by omega)
      have hlt_g : (gapIdx ⟨k - 1, by omega⟩).1 < (gapIdx j).1 + 1 := by
        have heq_idx : (⟨T.length - 1, by rw [hT_len]; omega⟩ : Fin k) = ⟨k - 2, by omega⟩ :=
          Fin.ext (by dsimp; rw [hT_len]; omega)
        have hstep' : oneIdx σ (gapIdx ⟨k - 2, by omega⟩) + 1 =
            (gapIdx ⟨k - 1, by omega⟩).1 + 1 := by
          simpa [show k - 2 + 1 = k - 1 by omega] using hstep
        rw [heq_idx] at hlt; omega
      have hle_j : k - 1 ≤ j.1 := hgapIdx_strictMono.le_iff_le.mp (Fin.le_def.mpr (by omega) :
        gapIdx ⟨k - 1, by omega⟩ ≤ gapIdx j)
      have hjk : j = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp; have := j.2; omega)
      rw [hjk]; exact not_lt.mp (mt (hone_gap_lt_card ⟨k - 1, by omega⟩).mp (by simp)))
  have hlast_eq : tPrimeLast σ hs htk = gapIdx ⟨k - 2, by omega⟩ := by
    have hlen_t : (tPrimeList σ).length = T.length := congrArg List.length htp_eq
    rw [tPrimeLast_def, List.getLast_eq_getElem, getElem_congr_list htp_eq,
      getElem_eq_of_idx T _ (Nat.sub_lt (by rw [hT_len]; omega) one_pos) (by omega),
      hT_get _ (Nat.sub_lt (by rw [hT_len]; omega) one_pos)]
    exact congrArg gapIdx (Fin.ext (by dsimp; rw [hT_len]; omega))
  have hcutoff_eq : cutoffGapIndex σ hs htk = gapIdx ⟨k - 1, by omega⟩ := by
    obtain ⟨j, hj⟩ := (hgap_iff (cutoffGapIndex σ hs htk)).mp (cutoffGapIndex_spec σ hs htk).1
    have hj_gt : k - 2 < j.1 := hgapIdx_strictMono.lt_iff_lt.mp
      (by simpa [hlast_eq, hj] using tPrimeLast_lt_cutoff hs htk)
    exact hj.trans (congrArg gapIdx (Fin.ext (by dsimp; have := j.2; omega)))
  have htrunc : ∀ t ∈ gapIndices σ, t < tPrimeLast σ hs htk → t ∈ tPrimeList σ := by
    intro t ht hlt; obtain ⟨j, rfl⟩ := (hgap_iff t).mp ((mem_gapIndices_iff σ t).mp ht)
    rw [hlast_eq] at hlt; have hj_lt : j.1 < k - 2 := hgapIdx_strictMono.lt_iff_lt.mp hlt
    rw [htp_eq, ← hT_get j.1 (by rw [hT_len]; omega)]
    exact List.getElem_mem (by rw [hT_len]; omega)
  have hnone : ¬ ∃ tp ∈ gapIndices σ,
      tPrimeLast σ hs htk < tp ∧ tp < cutoffGapIndex σ hs htk := by
    rintro ⟨tp, htp, h1, h2⟩
    obtain ⟨j, rfl⟩ := (hgap_iff tp).mp ((mem_gapIndices_iff σ tp).mp htp)
    rw [hlast_eq] at h1; rw [hcutoff_eq] at h2
    have h1' := hgapIdx_strictMono.lt_iff_lt.mp h1; have h2' := hgapIdx_strictMono.lt_iff_lt.mp h2
    change k - 2 < j.1 at h1'; change j.1 < k - 1 at h2'; omega
  have hmain := waldschmidtConstant_eq_of_truncation (K := K) σ hs htk htrunc hnone
  have hlast_one : oneIdx σ (tPrimeLast σ hs htk) = σ.card - 1 := by
    rw [hlast_eq, hone_gapIdx, hσ_card_eq]; dsimp only [R0]
    have ha := seqA_eq_seqB_pred_add_one (show 1 ≤ k - 1 by omega)
    rw [show k - 1 - 1 = k - 2 by omega] at ha
    have hk2_eq : k - 2 + 1 = k - 1 := by omega
    have hr0_pos := hR0_pos (k - 2); have := one_le_seqA (k - 1)
    simp_rw [hk2_eq, ha] at hr0_pos ⊢; omega
  have hfirst_term : (oneIdx σ (minGap σ hs) : ℝ) / ((tailInterval σ (minGap σ hs)).card : ℝ) =
      ((c + b : ℕ) : ℝ) / (b : ℝ) := by
    rw [hminGap, hone_gapIdx, card_tailInterval]
    have hemb0 : (σ.orderEmbOfFin rfl (gapIdx ⟨0, by omega⟩)).1 = R0 0 := by
      have := hone_gapIdx ⟨0, by omega⟩; rw [oneIdx_def] at this; dsimp at this; omega
    have hgap0 : (gapIdx ⟨0, by omega⟩).1 = c := by dsimp only [gapIdx]; rw [hpref_eq 0]; simp
    rw [hemb0, hgap0]; dsimp only [R0]; simp only [zero_add, one_mul, seqB_zero, add_zero]
    rw [show c + b - 1 + 1 = c + b by omega, show c + b - 1 - c + 1 = b by omega]
  have hmid_sum :
      (∑ j : Fin ((tPrimeList σ).length - 1),
        ((oneIdx σ ((tPrimeList σ)[j.1 + 1]'(by have := j.2; omega)) : ℝ) -
          (oneIdx σ ((tPrimeList σ)[j.1]'(by have := j.2; omega)) : ℝ)) /
          ((tailInterval σ ((tPrimeList σ)[j.1 + 1]'(by have := j.2; omega))).card : ℝ)) =
        ((k - 2 : ℕ) : ℝ) := by
    trans ∑ _ : Fin ((tPrimeList σ).length - 1), (1 : ℝ)
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hlen_t : (tPrimeList σ).length = k - 1 := htp_eq ▸ hT_len
      have hj1 : j.1 + 1 < k - 1 := by have := j.2; omega
      have htp1 : (tPrimeList σ)[j.1 + 1]'(by have := j.2; omega) =
          gapIdx ⟨j.1 + 1, by omega⟩ :=
        (getElem_congr_list htp_eq _).trans (hT_get (j.1 + 1) (by rw [hT_len]; exact hj1))
      have htp0 : (tPrimeList σ)[j.1]'(by have := j.2; omega) = gapIdx ⟨j.1, by omega⟩ :=
        (getElem_congr_list htp_eq _).trans (hT_get j.1 (by rw [hT_len]; omega))
      rw [htp1, htp0, hone_gapIdx, hone_gapIdx, card_tailInterval_eq_oneIdx, hone_gapIdx]
      have hg_val : (gapIdx ⟨j.1 + 1, by omega⟩).1 + 1 =
          c + (j.1 + 1) * b + seqA (j.1 + 1) := by
        dsimp only [gapIdx]; rw [hpref_eq (j.1 + 1)]; have := one_le_seqA (j.1 + 1); omega
      have hr0_1 := hR0_pos j.1; have hr0_2 := hR0_pos (j.1 + 1)
      have hmul : (j.1 + 1 + 1) * b = (j.1 + 1) * b + b := Nat.succ_mul (j.1 + 1) b
      have hsb := seqB_succ j.1; have hba := seqB_sub_seqA_int (j.1 + 1)
      have hnum_le : R0 j.1 + 1 ≤ R0 (j.1 + 1) + 1 := by dsimp only [R0]; omega
      rw [← Nat.cast_sub hnum_le, hg_val]; dsimp only [R0]
      have hnum_eq : c + (j.1 + 1 + 1) * b + seqB (j.1 + 1) - 1 + 1 -
          (c + (j.1 + 1) * b + seqB j.1 - 1 + 1) = b + j.1 + 1 := by omega
      have hden_eq : c + (j.1 + 1 + 1) * b + seqB (j.1 + 1) - 1 + 1 -
          (c + (j.1 + 1) * b + seqA (j.1 + 1)) + 1 = b + j.1 + 1 := by omega
      rw [hnum_eq, hden_eq]; exact div_self (Nat.cast_ne_zero.mpr (by omega))
    · rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one, htp_eq, hT_len,
        show k - 1 - 1 = k - 2 by omega]
  have htail_zero : ((σ.card : ℝ) - (oneIdx σ (tPrimeLast σ hs htk) : ℝ) - 1) /
      ((tailInterval σ (cutoffGapIndex σ hs htk)).card : ℝ) = 0 := by
    rw [hlast_one, Nat.cast_sub hs.card_pos, Nat.cast_one]; ring
  rw [lowerBoundExpr_def, htail_zero, hfirst_term, hmid_sum] at hmain
  have hq_eq : 1 + 0 + ((c + b : ℕ) : ℝ) / (b : ℝ) + ((k - 2 : ℕ) : ℝ) =
      ((c + k * b : ℕ) : ℝ) / (b : ℝ) := by
    have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
    simp only [Nat.cast_sub hk, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    field_simp [hb_ne]; ring
  exact ⟨n, σ, hs, hgap_card, hmain.trans hq_eq⟩

/-- For every `1 ≤ k` and rational `q ≥ k`, there exists a square-free principal Borel ideal
with `k` gap positions whose Waldschmidt constant equals `q`. -/
theorem exists_sfPrincipalBorel_waldschmidtConstant_eq {K : Type*} [Field K] {k : ℕ}
    (hk : 1 ≤ k) (q : ℚ) (hq : (k : ℚ) ≤ q) :
    ∃ (n : ℕ) (σ : Finset (Fin n)), σ.Nonempty ∧ (gapIndices σ).card = k ∧
      waldschmidtConstant (sfPrincipalBorelIdeal K σ) = (q : ℝ) := by
  let b : ℕ := q.den; have hb : 0 < b := q.pos
  have hq_pos : (0 : ℚ) < q := lt_of_lt_of_le (by exact_mod_cast hk) hq
  let a : ℕ := q.num.toNat
  have ha_eq : (a : ℤ) = q.num := Int.toNat_of_nonneg (Rat.num_pos.mpr hq_pos).le
  have hq_rat : q = (a : ℚ) / (b : ℚ) := by rw [← Rat.num_div_den q, ← ha_eq]; push_cast; rfl
  have hq_real : (q : ℝ) = (a : ℝ) / (b : ℝ) := by
    calc (q : ℝ) = (((a : ℚ) / (b : ℚ) : ℚ) : ℝ) := by rw [← hq_rat]
      _ = (a : ℝ) / (b : ℝ) := by push_cast; rfl
  have hkb_le_a : k * b ≤ a := by
    have hk_le : (k : ℚ) ≤ (a : ℚ) / (b : ℚ) := hq_rat ▸ hq
    exact_mod_cast (le_div_iff₀ (by exact_mod_cast hb : (0 : ℚ) < b)).mp hk_le
  let c : ℕ := a - k * b
  rw [hq_real, (Nat.sub_add_cancel hkb_le_a).symm]
  rcases eq_or_lt_of_le hk with rfl | hk2
  · have hc_eq : c = a - b := by dsimp only [c]; rw [one_mul]
    rw [one_mul, ← hc_eq]
    exact ⟨c + b, Finset.Icc ⟨b - 1, by omega⟩ ⟨c + b - 1, by omega⟩,
      realization_k_eq_one (K := K) c b hb⟩
  · exact realization_k_ge_two hk2 c b hb

end RationalRealization

end Papers.arxiv_2609_32524
end
