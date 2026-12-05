module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sihong Pan, Mark Skandera, Jiayuan Wang,
   "From Unit Interval Orders to Totally Nonnegative Matrices: Permanental Inequalities and
   Bruhat-Increasing Bijections", arXiv:2610.04809, https://arxiv.org/abs/2610.04809. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_04809.StarCounting
public import Papers.arxiv_2610_04809.BalancedBruhat

import Mathlib.Tactic.FinCases

/-!
# Path-Family Counting Corollaries for Descending Star Networks

Formalizes the path-family counting formulas and inequalities from Section 3 (second half) of
S. Pan, M. Skandera, and J. Wang, *From Unit Interval Orders to Totally Nonnegative Matrices:
Permanental Inequalities and Bruhat-Increasing Bijections* (`arXiv:2610.04809`), proved under
standard Lean axioms.

## Source correspondence

- Lemma `\label{eq:counting number of path families}` (`\ref{equ: size}`):
  `card_pathFamily_univ_mul_prod`, `card_pathFamily_univ_eq_div`.
- Lemma `\label{eq:counting odd-evens}` (`\ref{eq:evenoddfraction}`):
  `card_pathFamily_even_odd_mul_prod`, `card_pathFamily_even_odd_eq_div`.
- Lemma `\label{eq:counting top-bots}` (denominator adjustment + sharp repair):
  `eq_counting_top_bots_counterexample`, `card_pathFamily_prefix_mul_compl_mul_prod`,
  `card_pathFamily_prefix_mul_compl_eq_div`.
- Corollary `\label{cor: ascending star network}` (repaired):
  `card_pathFamily_even_odd_le_prefix_of_unique`.
- Lemma `\label{lem: minusxi}`: `card_pathFamily_compl_singleton_mul_prod`,
  `card_pathFamily_compl_singleton_eq_div`.

## Formalization Notes

Lemma `\label{eq:counting top-bots}` omits $k_p!$ from the denominator when $p < r$ (and
Corollary `\label{cor: ascending star network}` relies on this omitted denominator via
$\lfloor k_p/2\rfloor!\lceil k_p/2\rceil!$); see `eq_counting_top_bots_counterexample`,
`card_pathFamily_prefix_mul_compl_eq_div`, `card_pathFamily_even_odd_le_prefix_of_unique`,
and `Papers/arxiv_2610_04809/README.md` (`## Formalization Notes`).
-/

public section

open Finset Matrix TauCeti
open scoped Nat

namespace Papers.arxiv_2610_04809

/-- **Lemma 3.17**: product identity for the
total number of full source-to-sink path families $|\Pi_{[n],[n]}(F)|$. -/
theorem card_pathFamily_univ_mul_prod {n : ℕ} (F : DescendingStarNetwork n) :
    Nat.card (F.PathFamily Finset.univ Finset.univ rfl) *
      (∏ t : Fin (F.intervals.length - 1), (F.starOverlap t)!) =
    ∏ t : Fin F.intervals.length, (F.starSize t)! := by
  have h := F.permanent_submatrix_mul_prod Finset.univ
  rw [F.permanent_pathMatrix_submatrix Finset.univ Finset.univ rfl] at h
  simpa only [F.intervalCardOn_univ_eq_starSize, F.intervalCardOn_univ_eq_starOverlap] using h

/-- **Lemma 3.17 (`\label{eq:counting number of path families}`, `\ref{equ: size}`)**: exact
fractional formula for $|\Pi_{[n],[n]}(F)|$. -/
theorem card_pathFamily_univ_eq_div {n : ℕ} (F : DescendingStarNetwork n) :
    (Nat.card (F.PathFamily Finset.univ Finset.univ rfl) : ℝ) =
      (∏ t : Fin F.intervals.length, ((F.starSize t)! : ℝ)) /
        (∏ t : Fin (F.intervals.length - 1), ((F.starOverlap t)! : ℝ)) := by
  have hpos : (∏ t : Fin (F.intervals.length - 1), ((F.starOverlap t)! : ℝ)) ≠ 0 :=
    (prod_pos fun t _ ↦ by positivity).ne'
  rw [eq_div_iff hpos]
  exact_mod_cast card_pathFamily_univ_mul_prod F

private lemma intervalCardOn_even_odd_prod {n : ℕ} (c d : Fin n) :
    (intervalCardOn (evenOneBasedFinset n) (c, d))! *
      (intervalCardOn (evenOneBasedFinset n)ᶜ (c, d))! =
    (intervalCardOn Finset.univ (c, d) / 2)! * ((intervalCardOn Finset.univ (c, d) + 1) / 2)! := by
  have hev : evenOneBasedFinset n =
      Finset.univ.filter fun i : Fin n ↦ (i.val + 1) % 2 = 0 % 2 := by
    ext i; simp only [mem_evenOneBasedFinset, mem_filter, mem_univ, true_and]; omega
  have hodd : (evenOneBasedFinset n)ᶜ =
      Finset.univ.filter fun i : Fin n ↦ (i.val + 1) % 2 = 1 % 2 := by
    ext i; simp only [mem_compl, mem_evenOneBasedFinset, mem_filter, mem_univ, true_and]; omega
  rw [hodd, hev, intervalCardOn_residueFinset, intervalCardOn_residueFinset]
  set a := (residueInterval (c.val + 1) (d.val + 1) 0 2).card
  set b := (residueInterval (c.val + 1) (d.val + 1) 1 2).card
  have hnear := card_residueInterval_nearlyEqual (by decide : 0 < 2) (c.val + 1) (d.val + 1)
  rw [isNearlyEqual_iff_le_add_one] at hnear
  have hle1 : a ≤ b + 1 := by simpa [a, b] using hnear ⟨0, by decide⟩ ⟨1, by decide⟩
  have hle2 : b ≤ a + 1 := by simpa [a, b] using hnear ⟨1, by decide⟩ ⟨0, by decide⟩
  have hsum : a + b = intervalCardOn Finset.univ (c, d) := by
    have hsum0 := sum_card_residueInterval (by decide : 0 < 2) (c.val + 1) (d.val + 1)
    rw [Fin.sum_univ_two] at hsum0
    change a + b = (Finset.Icc (c.val + 1) (d.val + 1)).card at hsum0
    rw [hsum0, Nat.card_Icc]
    rcases le_or_gt c d with hcd | hdc
    · rw [intervalCardOn_univ hcd]; omega
    · rw [intervalCardOn_univ_lt hdc]; omega
  rcases le_or_gt a b with hab | hba
  · have ha : a = intervalCardOn Finset.univ (c, d) / 2 := by omega
    have hb : b = (intervalCardOn Finset.univ (c, d) + 1) / 2 := by omega
    rw [ha, hb]
  · have ha : a = (intervalCardOn Finset.univ (c, d) + 1) / 2 := by omega
    have hb : b = intervalCardOn Finset.univ (c, d) / 2 := by omega
    rw [ha, hb, mul_comm]

/-- **Lemma 3.18**: product identity for
$|\Pi_{I,I}(F)| \cdot |\Pi_{\bar I,\bar I}(F)|$ where $I = [n] \cap 2\mathbb{Z}$. -/
theorem card_pathFamily_even_odd_mul_prod {n : ℕ} (F : DescendingStarNetwork n) :
    (Nat.card (F.PathFamily (evenOneBasedFinset n) (evenOneBasedFinset n) rfl) *
      Nat.card (F.PathFamily (evenOneBasedFinset n)ᶜ (evenOneBasedFinset n)ᶜ rfl)) *
      (∏ t : Fin (F.intervals.length - 1),
        ((F.starOverlap t / 2)! * ((F.starOverlap t + 1) / 2)!)) =
    ∏ t : Fin F.intervals.length, ((F.starSize t / 2)! * ((F.starSize t + 1) / 2)!) := by
  have hev := F.permanent_submatrix_mul_prod (evenOneBasedFinset n)
  have hodd := F.permanent_submatrix_mul_prod (evenOneBasedFinset n)ᶜ
  rw [F.permanent_pathMatrix_submatrix (evenOneBasedFinset n) _ rfl] at hev
  rw [F.permanent_pathMatrix_submatrix (evenOneBasedFinset n)ᶜ _ rfl] at hodd
  have hmul := congrArg₂ (· * ·) hev hodd
  have hlhs :
      (Nat.card (F.PathFamily (evenOneBasedFinset n) (evenOneBasedFinset n) rfl) *
        ∏ t : Fin (F.intervals.length - 1),
          (intervalCardOn (evenOneBasedFinset n)
            ((F.intervals[t.val]'(by omega)).1, (F.intervals[t.val + 1]'(by omega)).2))!) *
      (Nat.card (F.PathFamily (evenOneBasedFinset n)ᶜ (evenOneBasedFinset n)ᶜ rfl) *
        ∏ t : Fin (F.intervals.length - 1),
          (intervalCardOn (evenOneBasedFinset n)ᶜ
            ((F.intervals[t.val]'(by omega)).1, (F.intervals[t.val + 1]'(by omega)).2))!) =
      (Nat.card (F.PathFamily (evenOneBasedFinset n) (evenOneBasedFinset n) rfl) *
        Nat.card (F.PathFamily (evenOneBasedFinset n)ᶜ (evenOneBasedFinset n)ᶜ rfl)) *
      ∏ t : Fin (F.intervals.length - 1),
        ((F.starOverlap t / 2)! * ((F.starOverlap t + 1) / 2)!) := by
    calc _ = (Nat.card (F.PathFamily (evenOneBasedFinset n) (evenOneBasedFinset n) rfl) *
          Nat.card (F.PathFamily (evenOneBasedFinset n)ᶜ (evenOneBasedFinset n)ᶜ rfl)) *
          ((∏ t : Fin (F.intervals.length - 1),
            (intervalCardOn (evenOneBasedFinset n)
              ((F.intervals[t.val]'(by omega)).1, (F.intervals[t.val + 1]'(by omega)).2))!) *
           (∏ t : Fin (F.intervals.length - 1),
            (intervalCardOn (evenOneBasedFinset n)ᶜ
              ((F.intervals[t.val]'(by omega)).1, (F.intervals[t.val + 1]'(by omega)).2))!)) := by
            ring
      _ = _ := by
          rw [← Finset.prod_mul_distrib]
          congr 1; refine Finset.prod_congr rfl fun t _ ↦ ?_
          rw [intervalCardOn_even_odd_prod, F.intervalCardOn_univ_eq_starOverlap t]
  have hrhs :
      (∏ t : Fin F.intervals.length,
        (intervalCardOn (evenOneBasedFinset n) (F.intervals[t.val]))!) *
      (∏ t : Fin F.intervals.length,
        (intervalCardOn (evenOneBasedFinset n)ᶜ (F.intervals[t.val]))!) =
      ∏ t : Fin F.intervals.length, ((F.starSize t / 2)! * ((F.starSize t + 1) / 2)!) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    rw [intervalCardOn_even_odd_prod, F.intervalCardOn_univ_eq_starSize t]
  exact hlhs.symm.trans (hmul.trans hrhs)

/-- **Lemma 3.18 (`\label{eq:counting odd-evens}`, `\ref{eq:evenoddfraction}`)**: exact
fractional formula for $|\Pi_{I,I}(F)| \cdot |\Pi_{\bar I,\bar I}(F)|$. -/
theorem card_pathFamily_even_odd_eq_div {n : ℕ} (F : DescendingStarNetwork n) :
    (Nat.card (F.PathFamily (evenOneBasedFinset n) (evenOneBasedFinset n) rfl) *
      Nat.card (F.PathFamily (evenOneBasedFinset n)ᶜ (evenOneBasedFinset n)ᶜ rfl) : ℝ) =
    (∏ t : Fin F.intervals.length,
        (((F.starSize t / 2)! * ((F.starSize t + 1) / 2)! : ℕ) : ℝ)) /
      (∏ t : Fin (F.intervals.length - 1),
        (((F.starOverlap t / 2)! * ((F.starOverlap t + 1) / 2)! : ℕ) : ℝ)) := by
  have hpos : (∏ t : Fin (F.intervals.length - 1),
      (((F.starOverlap t / 2)! * ((F.starOverlap t + 1) / 2)! : ℕ) : ℝ)) ≠ 0 :=
    (prod_pos fun t _ ↦ by positivity).ne'
  rw [eq_div_iff hpos]
  exact_mod_cast card_pathFamily_even_odd_mul_prod F

/-- Helper predicate: in 1-based coordinates, interval `iv` intersects `[h, h + 1]`. -/
def intervalIntersectsCut {n : ℕ} (h : ℕ) (iv : Fin n × Fin n) : Bool :=
  decide (iv.1.val ≤ h ∧ h ≤ iv.2.val + 1)

theorem intervalIntersectsCut_iff {n : ℕ} (h : ℕ) (iv : Fin n × Fin n) :
    intervalIntersectsCut h iv = true ↔ iv.1.val ≤ h ∧ h ≤ iv.2.val + 1 := by
  simp [intervalIntersectsCut]

private lemma intervalCardOn_add_compl {n : ℕ} (S : Finset (Fin n)) (iv : Fin n × Fin n) :
    intervalCardOn S iv + intervalCardOn Sᶜ iv = intervalCardOn Finset.univ iv := by
  rw [intervalCardOn_def, intervalCardOn_def, intervalCardOn_def,
    ← Finset.card_union_of_disjoint
      (disjoint_compl_right.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  congr 1; ext x; simp only [mem_union, mem_filter, mem_compl, mem_univ, true_and]; tauto

private lemma intervalCardOn_prefix_compl_of_unique {n : ℕ} (F : DescendingStarNetwork n)
    {h : ℕ} (hh : 1 ≤ h) (hhn : h ≤ n) (p : Fin F.intervals.length)
    (hp : ∀ t : Fin F.intervals.length,
      intervalIntersectsCut h (F.intervals[t.val]) = true ↔ t = p) :
    ((F.intervals[p.val]).1.val < h ∧ h ≤ (F.intervals[p.val]).2.val + 1) ∧
    (∀ t : Fin F.intervals.length, t < p → h < (F.intervals[t.val]).1.val) ∧
    (∀ t : Fin F.intervals.length, p < t → (F.intervals[t.val]).2.val + 1 < h) := by
  have hp_cut := (intervalIntersectsCut_iff h _).mp ((hp p).mpr rfl)
  have hc_lt : (F.intervals[p.val]).1.val < h := by
    obtain ⟨_, hiv, h1, h2⟩ := F.covering ⟨h - 1, by omega⟩
    obtain ⟨t, ht, hteq⟩ := List.mem_iff_getElem.mp hiv
    have h1' : (F.intervals[t]).1.val ≤ h - 1 := Fin.le_def.mp (hteq ▸ h1)
    have h2' : h - 1 ≤ (F.intervals[t]).2.val := Fin.le_def.mp (hteq ▸ h2)
    have ht_cut : intervalIntersectsCut h (F.intervals[t]) = true :=
      (intervalIntersectsCut_iff h _).mpr ⟨by omega, by omega⟩
    have htp : (⟨t, ht⟩ : Fin F.intervals.length) = p := (hp ⟨t, ht⟩).mp ht_cut
    rw [← htp]; dsimp only; omega
  refine ⟨⟨hc_lt, hp_cut.2⟩, fun t htp ↦ ?_, fun t hpt ↦ ?_⟩
  · have hnt : t ≠ p := htp.ne
    have hnot : ¬ ((F.intervals[t.val]).1.val ≤ h ∧ h ≤ (F.intervals[t.val]).2.val + 1) := by
      simpa [intervalIntersectsCut_iff, hnt] using hp t
    have hd := F.snd_strictAnti htp p.isLt
    omega
  · have hnt : t ≠ p := hpt.ne'
    have hnot : ¬ ((F.intervals[t.val]).1.val ≤ h ∧ h ≤ (F.intervals[t.val]).2.val + 1) := by
      simpa [intervalIntersectsCut_iff, hnt] using hp t
    have hc := F.fst_strictAnti hpt t.isLt
    omega

/-- **Lemma 3.19 (`\label{eq:counting top-bots}`, sharp repair — product form):** when `p` is
the unique star intersecting `[h, h + 1]`, ALL `r - 1` overlap factorials `k_t!` (including `k_p!`)
appear on the left-hand side:
`(|Π_{J,J}(F)| * |Π_{\bar J,\bar J}(F)|) * ∏_{t=0}^{r-2} k_t! =`
`(h - c_p)! (d_p + 1 - h)! ∏_{t ≠ p} m_t!`. -/
theorem card_pathFamily_prefix_mul_compl_mul_prod {n : ℕ} (F : DescendingStarNetwork n)
    {h : ℕ} (hh : 1 ≤ h) (hhn : h ≤ n) (p : Fin F.intervals.length)
    (hp : ∀ t : Fin F.intervals.length,
      intervalIntersectsCut h (F.intervals[t.val]) = true ↔ t = p) :
    (Nat.card (F.PathFamily (prefixFinset n h) (prefixFinset n h) rfl) *
      Nat.card (F.PathFamily (prefixFinset n h)ᶜ (prefixFinset n h)ᶜ rfl)) *
      (∏ t : Fin (F.intervals.length - 1), (F.starOverlap t)!) =
    ((h - (F.intervals[p.val]).1.val)! * ((F.intervals[p.val]).2.val + 1 - h)!) *
      ∏ t ∈ (Finset.univ : Finset (Fin F.intervals.length)).erase p, (F.starSize t)! := by
  obtain ⟨⟨hcp, hdp⟩, hlt_p, hgt_p⟩ := intervalCardOn_prefix_compl_of_unique F hh hhn p hp
  have h1 := F.permanent_submatrix_mul_prod (prefixFinset n h)
  have h2 := F.permanent_submatrix_mul_prod (prefixFinset n h)ᶜ
  rw [F.permanent_pathMatrix_submatrix (prefixFinset n h) _ rfl] at h1
  rw [F.permanent_pathMatrix_submatrix (prefixFinset n h)ᶜ _ rfl] at h2
  have hmul := congrArg₂ (· * ·) h1 h2
  have hstar_prod (t : Fin F.intervals.length) :
      (intervalCardOn (prefixFinset n h) (F.intervals[t.val]))! *
        (intervalCardOn (prefixFinset n h)ᶜ (F.intervals[t.val]))! =
      if t = p then (h - (F.intervals[p.val]).1.val)! * ((F.intervals[p.val]).2.val + 1 - h)!
      else (F.starSize t)! := by
    have hsplit_iv :
        intervalCardOn (prefixFinset n h) (F.intervals[t.val]) +
        intervalCardOn (prefixFinset n h)ᶜ (F.intervals[t.val]) = F.starSize t :=
      (intervalCardOn_add_compl (prefixFinset n h) (F.intervals[t.val])).trans
        (F.intervalCardOn_univ_eq_starSize t)
    rcases lt_trichotomy t p with htp | rfl | hpt
    · simp only [htp.ne, ↓reduceIte]
      have hc := hlt_p t htp
      have h0 : intervalCardOn (prefixFinset n h) (F.intervals[t.val]) = 0 := by
        rw [intervalCardOn_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x hx; simp only [mem_prefixFinset] at hx; intro ⟨hcx, _⟩
        have hx1 : (F.intervals[t.val]).1.val ≤ x.val := Fin.le_def.mp hcx; omega
      have hc_eq : intervalCardOn (prefixFinset n h)ᶜ (F.intervals[t.val]) = F.starSize t := by
        omega
      rw [h0, Nat.factorial_zero, one_mul, hc_eq]
    · simp only [↓reduceIte]
      have hpre : intervalCardOn (prefixFinset n h) (F.intervals[t.val]) =
          h - (F.intervals[t.val]).1.val := by
        have heq : ((prefixFinset n h).filter
            fun x ↦ (F.intervals[t.val]).1 ≤ x ∧ x ≤ (F.intervals[t.val]).2).image Fin.val =
            Finset.Ico (F.intervals[t.val]).1.val h := by
          ext m; simp only [mem_image, mem_filter, mem_prefixFinset, mem_Ico, Fin.le_iff_val_le_val]
          refine ⟨by rintro ⟨x, ⟨hx, hc, _⟩, rfl⟩; exact ⟨hc, hx⟩, fun ⟨hc, hm⟩ ↦ ?_⟩
          refine ⟨⟨m, hm.trans_le hhn⟩, ⟨hm, hc, ?_⟩, rfl⟩
          dsimp only; omega
        rw [intervalCardOn_def, ← Finset.card_image_of_injective _ Fin.val_injective, heq,
          Nat.card_Ico]
      have hsz_t : F.starSize t =
          (F.intervals[t.val]).2.val + 1 - (F.intervals[t.val]).1.val := by
        rw [← F.intervalCardOn_univ_eq_starSize t,
          intervalCardOn_univ (F.fst_le_snd_getElem t.val t.isLt)]
      have hpost : intervalCardOn (prefixFinset n h)ᶜ (F.intervals[t.val]) =
          (F.intervals[t.val]).2.val + 1 - h := by
        rw [hsz_t] at hsplit_iv; omega
      rw [hpre, hpost]
    · simp only [hpt.ne', ↓reduceIte]
      have hd := hgt_p t hpt
      have h0 : intervalCardOn (prefixFinset n h)ᶜ (F.intervals[t.val]) = 0 := by
        rw [intervalCardOn_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x hx; simp only [mem_compl, mem_prefixFinset, not_lt] at hx; intro ⟨_, hxd⟩
        have hx2 : x.val ≤ (F.intervals[t.val]).2.val := Fin.le_def.mp hxd; omega
      have hp_eq : intervalCardOn (prefixFinset n h) (F.intervals[t.val]) = F.starSize t := by
        omega
      rw [h0, Nat.factorial_zero, mul_one, hp_eq]
  have hov_prod (t : Fin (F.intervals.length - 1)) :
      (intervalCardOn (prefixFinset n h)
        ((F.intervals[t.val]'(by omega)).1, (F.intervals[t.val + 1]'(by omega)).2))! *
      (intervalCardOn (prefixFinset n h)ᶜ
        ((F.intervals[t.val]'(by omega)).1, (F.intervals[t.val + 1]'(by omega)).2))! =
      (F.starOverlap t)! := by
    have hsplit_ov :
        intervalCardOn (prefixFinset n h)
          ((F.intervals[t.val]'(by omega)).1, (F.intervals[t.val + 1]'(by omega)).2) +
        intervalCardOn (prefixFinset n h)ᶜ
          ((F.intervals[t.val]'(by omega)).1, (F.intervals[t.val + 1]'(by omega)).2) =
        F.starOverlap t :=
      (intervalCardOn_add_compl (prefixFinset n h) _).trans
        (F.intervalCardOn_univ_eq_starOverlap t)
    rcases lt_or_ge t.val p.val with htp | hpt
    · have hc := hlt_p ⟨t.val, by omega⟩ htp
      dsimp only at hc
      have h0 : intervalCardOn (prefixFinset n h)
          ((F.intervals[t.val]'(by omega)).1, (F.intervals[t.val + 1]'(by omega)).2) = 0 := by
        rw [intervalCardOn_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x hx; simp only [mem_prefixFinset] at hx; intro ⟨hcx, _⟩
        have hx1 : (F.intervals[t.val]'(by omega)).1.val ≤ x.val := Fin.le_def.mp hcx
        omega
      rw [h0, Nat.factorial_zero, one_mul, show intervalCardOn (prefixFinset n h)ᶜ _ =
        F.starOverlap t by omega]
    · have hd := hgt_p ⟨t.val + 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
      dsimp only at hd
      have h0 : intervalCardOn (prefixFinset n h)ᶜ
          ((F.intervals[t.val]'(by omega)).1, (F.intervals[t.val + 1]'(by omega)).2) = 0 := by
        rw [intervalCardOn_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x hx; simp only [mem_compl, mem_prefixFinset, not_lt] at hx; intro ⟨_, hxd⟩
        have hx2 : x.val ≤ (F.intervals[t.val + 1]'(by omega)).2.val := Fin.le_def.mp hxd
        omega
      rw [h0, Nat.factorial_zero, mul_one, show intervalCardOn (prefixFinset n h) _ =
        F.starOverlap t by omega]
  have hlhs :
      (Nat.card (F.PathFamily (prefixFinset n h) (prefixFinset n h) rfl) *
        ∏ t : Fin (F.intervals.length - 1),
          (intervalCardOn (prefixFinset n h)
            ((F.intervals[t.val]'(by omega)).1, (F.intervals[t.val + 1]'(by omega)).2))!) *
      (Nat.card (F.PathFamily (prefixFinset n h)ᶜ (prefixFinset n h)ᶜ rfl) *
        ∏ t : Fin (F.intervals.length - 1),
          (intervalCardOn (prefixFinset n h)ᶜ
            ((F.intervals[t.val]'(by omega)).1, (F.intervals[t.val + 1]'(by omega)).2))!) =
      (Nat.card (F.PathFamily (prefixFinset n h) (prefixFinset n h) rfl) *
        Nat.card (F.PathFamily (prefixFinset n h)ᶜ (prefixFinset n h)ᶜ rfl)) *
      ∏ t : Fin (F.intervals.length - 1), (F.starOverlap t)! := by
    calc _ = (Nat.card (F.PathFamily (prefixFinset n h) (prefixFinset n h) rfl) *
          Nat.card (F.PathFamily (prefixFinset n h)ᶜ (prefixFinset n h)ᶜ rfl)) *
          ((∏ t : Fin (F.intervals.length - 1),
            (intervalCardOn (prefixFinset n h)
              ((F.intervals[t.val]'(by omega)).1, (F.intervals[t.val + 1]'(by omega)).2))!) *
           (∏ t : Fin (F.intervals.length - 1),
            (intervalCardOn (prefixFinset n h)ᶜ
              ((F.intervals[t.val]'(by omega)).1, (F.intervals[t.val + 1]'(by omega)).2))!)) := by
            ring
      _ = _ := by
          rw [← Finset.prod_mul_distrib]
          congr 1; exact Finset.prod_congr rfl fun t _ ↦ hov_prod t
  have hrhs :
      (∏ t : Fin F.intervals.length,
        (intervalCardOn (prefixFinset n h) (F.intervals[t.val]))!) *
      (∏ t : Fin F.intervals.length,
        (intervalCardOn (prefixFinset n h)ᶜ (F.intervals[t.val]))!) =
      ((h - (F.intervals[p.val]).1.val)! * ((F.intervals[p.val]).2.val + 1 - h)!) *
        ∏ t ∈ (Finset.univ : Finset (Fin F.intervals.length)).erase p, (F.starSize t)! := by
    rw [← Finset.prod_mul_distrib, Finset.prod_congr rfl fun t _ ↦ hstar_prod t,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p)]
    simp only [↓reduceIte]
    congr 1; refine Finset.prod_congr rfl fun t ht ↦ by simp [(Finset.mem_erase.mp ht).1]
  exact hlhs.symm.trans (hmul.trans hrhs)

/-- **Lemma 3.19 (`\label{eq:counting top-bots}`, sharp repair — fractional form):** includes the
full overlap denominator `∏_{t=0}^{r-2} k_t!`. -/
theorem card_pathFamily_prefix_mul_compl_eq_div {n : ℕ} (F : DescendingStarNetwork n)
    {h : ℕ} (hh : 1 ≤ h) (hhn : h ≤ n) (p : Fin F.intervals.length)
    (hp : ∀ t : Fin F.intervals.length,
      intervalIntersectsCut h (F.intervals[t.val]) = true ↔ t = p) :
    (Nat.card (F.PathFamily (prefixFinset n h) (prefixFinset n h) rfl) *
      Nat.card (F.PathFamily (prefixFinset n h)ᶜ (prefixFinset n h)ᶜ rfl) : ℝ) =
    (((h - (F.intervals[p.val]).1.val)! * ((F.intervals[p.val]).2.val + 1 - h)! : ℕ) : ℝ) *
      (∏ t ∈ (Finset.univ : Finset (Fin F.intervals.length)).erase p, ((F.starSize t)! : ℝ)) /
      (∏ t : Fin (F.intervals.length - 1), ((F.starOverlap t)! : ℝ)) := by
  have hpos : (∏ t : Fin (F.intervals.length - 1), ((F.starOverlap t)! : ℝ)) ≠ 0 :=
    (prod_pos fun t _ ↦ by positivity).ne'
  rw [eq_div_iff hpos]
  exact_mod_cast card_pathFamily_prefix_mul_compl_mul_prod F hh hhn p hp

/-- **Case-1 Counterexample to literal Lemma 3.19 (`\label{eq:counting top-bots}`,
`main.tex:2470-2478`)**: on the paper's own `n = 10` network
$F = F_{[8,10]} \bullet F_{[3,8]} \bullet F_{[1,5]}$ at $h = 6$ (with unique cut star $p = 2$,
0-based `p = 1`, overlap $k_2 = 3$), the actual product
$|\Pi_{[6],[6]}(F)| \cdot |\Pi_{[7,10],[7,10]}(F)| = 480 \cdot 12 = 5760$, whereas the
literal lemma expression omitting $k_2! = 3!$ evaluates to
$\frac{(6-3+1)!(8-6)! \cdot 3! \cdot 5!}{1!} = 34560 \neq 5760$. -/
theorem eq_counting_top_bots_counterexample :
    let F : DescendingStarNetwork 10 :=
      { intervals := [(7, 9), (2, 7), (0, 4)]
        fst_le_snd := by decide
        fst_anti := by decide
        snd_anti := by decide
        covering := by decide }
    (∀ t : Fin F.intervals.length, intervalIntersectsCut 6 (F.intervals[t.val]) = true ↔
      t = ⟨1, by decide⟩) ∧
    (Nat.card (F.PathFamily (prefixFinset 10 6) (prefixFinset 10 6) rfl) *
      Nat.card (F.PathFamily (prefixFinset 10 6)ᶜ (prefixFinset 10 6)ᶜ rfl) = 5760) ∧
    (((6 - 2)! * (7 + 1 - 6)! * (3! * 5!) : ℝ) / (1! : ℝ) = 34560) ∧
    ((5760 : ℝ) ≠ 34560) := by
  intro F
  have hp : ∀ t : Fin F.intervals.length, intervalIntersectsCut 6 (F.intervals[t.val]) = true ↔
      t = ⟨1, by decide⟩ := fun t ↦ by
    rw [intervalIntersectsCut_iff]
    fin_cases t <;> simp [F]
  have hcard :=
    card_pathFamily_prefix_mul_compl_mul_prod F (by decide) (by decide) ⟨1, by decide⟩ hp
  have hsz (t : Fin F.intervals.length) :
      F.starSize t = (F.intervals[t.val]).2.val + 1 - (F.intervals[t.val]).1.val := by
    rw [← F.intervalCardOn_univ_eq_starSize t,
      intervalCardOn_univ (F.fst_le_snd_getElem t.val t.isLt)]
  have hlen : F.intervals.length = 3 := rfl
  have hov0 : F.starOverlap ⟨0, by decide⟩ = 1 := by
    rw [← F.intervalCardOn_univ_eq_starOverlap, intervalCardOn_univ (by simp [F])]
    simp [F]
  have hov1 : F.starOverlap ⟨1, by decide⟩ = 3 := by
    rw [← F.intervalCardOn_univ_eq_starOverlap, intervalCardOn_univ (by simp [F])]
    simp [F]
  have hprod_ov : (∏ t : Fin (F.intervals.length - 1), (F.starOverlap t)!) = 6 := by
    change (∏ t : Fin 2, (F.starOverlap ⟨t.val, by rw [hlen]; omega⟩)!) = 6
    rw [Fin.prod_univ_two]
    simp only [Fin.val_zero, Fin.val_one]
    rw [show (⟨0, by rw [hlen]; omega⟩ : Fin (F.intervals.length - 1)) = ⟨0, by decide⟩ from rfl,
      show (⟨1, by rw [hlen]; omega⟩ : Fin (F.intervals.length - 1)) = ⟨1, by decide⟩ from rfl,
      hov0, hov1]
    decide
  have hprod_rhs : ((6 - (F.intervals[1]).1.val)! * ((F.intervals[1]).2.val + 1 - 6)!) *
      ∏ t ∈ (Finset.univ : Finset (Fin F.intervals.length)).erase ⟨1, by decide⟩,
        (F.starSize t)! = 34560 := by
    have h1 : (6 - (F.intervals[1]).1.val)! * ((F.intervals[1]).2.val + 1 - 6)! = 48 := by
      simp [F, Nat.factorial]
    have h2 : ∏ t ∈ (Finset.univ : Finset (Fin F.intervals.length)).erase ⟨1, by decide⟩,
        (F.starSize t)! = 720 := by
      simp only [hsz]
      change ∏ t ∈ (Finset.univ : Finset (Fin 3)).erase 1, _ = 720
      decide
    rw [h1, h2]
  rw [hprod_ov, hprod_rhs] at hcard
  refine ⟨hp, by omega, by norm_num [Nat.factorial], by norm_num⟩

/-- **Corollary 3.20 (`\label{cor: ascending star network}`, repaired proof):** when `p` is the
unique star intersecting `[h, h + 1]`,
$|\Pi_{I,I}(F)| \cdot |\Pi_{\bar I,\bar I}(F)| \le |\Pi_{J,J}(F)| \cdot |\Pi_{\bar J,\bar J}(F)|$.
Here factors `t < p` pair `m_t` with `k_t`, factor `p` splits `m_p = (h - c_p) + (d_p + 1 - h)` via
`factorial_div_two_mul_ceil_le`, and factors `p ≤ t` pair `m_{t+1}` with `k_t`. -/
theorem card_pathFamily_even_odd_le_prefix_of_unique {n : ℕ} (F : DescendingStarNetwork n)
    {h : ℕ} (hh : 1 ≤ h) (hhn : h ≤ n) (p : Fin F.intervals.length)
    (hp : ∀ t : Fin F.intervals.length,
      intervalIntersectsCut h (F.intervals[t.val]) = true ↔ t = p) :
    Nat.card (F.PathFamily (evenOneBasedFinset n) (evenOneBasedFinset n) rfl) *
      Nat.card (F.PathFamily (evenOneBasedFinset n)ᶜ (evenOneBasedFinset n)ᶜ rfl) ≤
    Nat.card (F.PathFamily (prefixFinset n h) (prefixFinset n h) rfl) *
      Nat.card (F.PathFamily (prefixFinset n h)ᶜ (prefixFinset n h)ᶜ rfl) := by
  have hev := card_pathFamily_even_odd_mul_prod F
  have hpre := card_pathFamily_prefix_mul_compl_mul_prod F hh hhn p hp
  set LHS := Nat.card (F.PathFamily (evenOneBasedFinset n) (evenOneBasedFinset n) rfl) *
    Nat.card (F.PathFamily (evenOneBasedFinset n)ᶜ (evenOneBasedFinset n)ᶜ rfl)
  set RHS := Nat.card (F.PathFamily (prefixFinset n h) (prefixFinset n h) rfl) *
    Nat.card (F.PathFamily (prefixFinset n h)ᶜ (prefixFinset n h)ᶜ rfl)
  let hm (t : Fin F.intervals.length) := (F.starSize t / 2)! * ((F.starSize t + 1) / 2)!
  let hk (t : Fin (F.intervals.length - 1)) :=
    (F.starOverlap t / 2)! * ((F.starOverlap t + 1) / 2)!
  let K := ∏ t : Fin (F.intervals.length - 1), (F.starOverlap t)!
  let H := ∏ t : Fin (F.intervals.length - 1), hk t
  have hK_pos : 0 < K := Finset.prod_pos fun t _ ↦ Nat.factorial_pos _
  have hH_pos : 0 < H := Finset.prod_pos fun t _ ↦
    mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  suffices hmul : LHS * (H * K) ≤ RHS * (H * K) from
    Nat.le_of_mul_le_mul_right hmul (mul_pos hH_pos hK_pos)
  have hpair : (∏ t : Fin F.intervals.length, hm t) * K ≤
      ((h - (F.intervals[p.val]).1.val)! * ((F.intervals[p.val]).2.val + 1 - h)!) *
        (∏ t ∈ (Finset.univ : Finset (Fin F.intervals.length)).erase p, (F.starSize t)!) * H := by
    let eIdx : Fin (F.intervals.length - 1) ≃
        { t : Fin F.intervals.length // t ≠ p } :=
      { toFun := fun t ↦ if hlt : t.val < p.val then ⟨⟨t.val, by omega⟩, Fin.ne_of_lt hlt⟩
          else ⟨⟨t.val + 1, by omega⟩, by
            intro he; have := congrArg Fin.val he; dsimp at this; omega⟩
        invFun := fun t ↦ if hlt : t.1.val < p.val then ⟨t.1.val, by omega⟩
          else ⟨t.1.val - 1, by
            have hlt_t := t.1.isLt; have hlt_p := p.isLt
            have hne : t.1.val ≠ p.val := Fin.val_ne_of_ne t.2
            omega⟩
        left_inv := fun t ↦ Fin.ext <| by
          dsimp only
          by_cases hlt : t.val < p.val
          · simp [hlt]
          · simp only [hlt, ↓reduceDIte]
            have hge : ¬ t.val + 1 < p.val := by omega
            simp [hge]
        right_inv := fun t ↦ Subtype.ext <| Fin.ext <| by
          dsimp only
          have hne : t.1.val ≠ p.val := Fin.val_ne_of_ne t.2
          by_cases hlt : t.1.val < p.val
          · simp [hlt]
          · have h1 : ¬ t.1.val - 1 < p.val := by omega
            simp [hlt, h1]; omega }
    have hsplit_hm : (∏ t : Fin F.intervals.length, hm t) =
        hm p * ∏ t : Fin (F.intervals.length - 1), hm (eIdx t).1 := by
      rw [← Finset.mul_prod_erase Finset.univ hm (Finset.mem_univ p)]
      congr 1; rw [← Finset.prod_coe_sort (Finset.univ.erase p)]
      let eErase : Fin (F.intervals.length - 1) ≃ ↑(Finset.univ.erase p) :=
        eIdx.trans ⟨fun t ↦ ⟨t.1, Finset.mem_erase.mpr ⟨t.2, Finset.mem_univ _⟩⟩,
          fun t ↦ ⟨t.1, (Finset.mem_erase.mp t.2).1⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [← eErase.prod_comp]; rfl
    have hsplit_sz : (∏ t ∈ (Finset.univ : Finset (Fin F.intervals.length)).erase p,
        (F.starSize t)!) = ∏ t : Fin (F.intervals.length - 1), (F.starSize (eIdx t).1)! := by
      rw [← Finset.prod_coe_sort (Finset.univ.erase p)]
      let eErase : Fin (F.intervals.length - 1) ≃ ↑(Finset.univ.erase p) :=
        eIdx.trans ⟨fun t ↦ ⟨t.1, Finset.mem_erase.mpr ⟨t.2, Finset.mem_univ _⟩⟩,
          fun t ↦ ⟨t.1, (Finset.mem_erase.mp t.2).1⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [← eErase.prod_comp]; rfl
    have hp_ineq :
        hm p ≤ (h - (F.intervals[p.val]).1.val)! * ((F.intervals[p.val]).2.val + 1 - h)! := by
      obtain ⟨⟨hcp, hdp⟩, _, _⟩ := intervalCardOn_prefix_compl_of_unique F hh hhn p hp
      refine factorial_div_two_mul_ceil_le ?_
      rw [← F.intervalCardOn_univ_eq_starSize p,
        intervalCardOn_univ (F.fst_le_snd_getElem p.val p.isLt)]
      omega
    have ht_ineq : ∀ t : Fin (F.intervals.length - 1),
        hm (eIdx t).1 * (F.starOverlap t)! ≤ (F.starSize (eIdx t).1)! * hk t := by
      intro t
      by_cases hlt : t.val < p.val
      · have hval : (eIdx t).1 = ⟨t.val, by omega⟩ := by simp [eIdx, hlt]
        rw [hval]
        exact factorial_halves_mul_le (F.starOverlap_le_starSize t)
      · have hval : (eIdx t).1 = ⟨t.val + 1, by omega⟩ := by simp [eIdx, hlt]
        rw [hval]
        exact factorial_halves_mul_le (F.starOverlap_le_starSize_succ t)
    have hprod_t := Finset.prod_le_prod
      (s := (Finset.univ : Finset (Fin (F.intervals.length - 1))))
      fun t _ ↦ ht_ineq t
    simp only [Finset.prod_mul_distrib] at hprod_t
    rw [hsplit_hm, hsplit_sz]
    calc hm p * (∏ t, hm (eIdx t).1) * K
          = hm p * ((∏ t, hm (eIdx t).1) * K) := by ring
      _ ≤ ((h - (F.intervals[p.val]).1.val)! * ((F.intervals[p.val]).2.val + 1 - h)!) *
            ((∏ t, (F.starSize (eIdx t).1)!) * H) :=
          Nat.mul_le_mul hp_ineq hprod_t
      _ = _ := by ring
  calc LHS * (H * K) = (LHS * H) * K := by ring
    _ = (∏ t, hm t) * K := by rw [hev]
    _ ≤ ((h - (F.intervals[p.val]).1.val)! * ((F.intervals[p.val]).2.val + 1 - h)!) *
          (∏ t ∈ Finset.univ.erase p, (F.starSize t)!) * H := hpair
    _ = (RHS * K) * H := by rw [hpre]
    _ = RHS * (H * K) := by ring

/-- Every `i : Fin n` lies in a nonempty contiguous range `[p, q]` of stars of `F`. -/
theorem DescendingStarNetwork.exists_unique_range_containing {n : ℕ} (F : DescendingStarNetwork n)
    (i : Fin n) : ∃ p q : Fin F.intervals.length, p ≤ q ∧
      ∀ t : Fin F.intervals.length,
        ((F.intervals[t.val]).1 ≤ i ∧ i ≤ (F.intervals[t.val]).2) ↔ p ≤ t ∧ t ≤ q := by
  let S : Finset (Fin F.intervals.length) := Finset.univ.filter fun t ↦
    (F.intervals[t.val]).1 ≤ i ∧ i ≤ (F.intervals[t.val]).2
  have hS_ne : S.Nonempty := by
    obtain ⟨_, hiv, h1, h2⟩ := F.covering i
    obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hiv
    exact ⟨⟨t, ht⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩⟩
  refine ⟨S.min' hS_ne, S.max' hS_ne, S.min'_le _ (S.max'_mem hS_ne), fun t ↦ ⟨fun h ↦
    ⟨S.min'_le t (mem_filter.mpr ⟨mem_univ _, h⟩),
      S.le_max' t (mem_filter.mpr ⟨mem_univ _, h⟩)⟩, fun ⟨hpt, htq⟩ ↦ ?_⟩⟩
  have hp_mem := (mem_filter.mp (S.min'_mem hS_ne)).2
  have hq_mem := (mem_filter.mp (S.max'_mem hS_ne)).2
  exact ⟨(F.fst_le_of_le hpt t.isLt).trans hp_mem.1,
    hq_mem.2.trans (F.snd_le_of_le htq (S.max' hS_ne).isLt)⟩

/-- For every `i : Fin n`, $|\Pi_{\{i\},\{i\}}(F)| = 1$. -/
theorem DescendingStarNetwork.card_pathFamily_singleton {n : ℕ} (F : DescendingStarNetwork n)
    (i : Fin n) : Nat.card (F.PathFamily {i} {i} rfl) = 1 := by
  rw [← F.permanent_pathMatrix_submatrix {i} {i} rfl, Matrix.permanent]
  have h1 : ∀ x : Fin ({i} : Finset (Fin n)).card,
      (({i} : Finset (Fin n)).orderEmbOfFin rfl x) = i := fun x ↦
    Finset.mem_singleton.mp (Finset.orderEmbOfFin_mem ({i} : Finset (Fin n)) rfl x)
  have hsub : Subsingleton (Fin ({i} : Finset (Fin n)).card) :=
    Fin.subsingleton_iff_le_one.mpr (by simp)
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin ({i} : Finset (Fin n)).card))
    (fun σ _ hne ↦ absurd (Subsingleton.elim σ 1) hne) (by simp)]
  simp [Matrix.submatrix_apply, h1]

/-- **Lemma 3.21 (`\label{lem: minusxi}`, product form):** for `i : Fin n` with contiguous
containing star range `[p, q]`, deleting `i` decrements `m_t` for `p ≤ t ≤ q` and `k_t` for
`p ≤ t < q`. -/
theorem card_pathFamily_compl_singleton_mul_prod {n : ℕ} (F : DescendingStarNetwork n)
    (i : Fin n) {p q : Fin F.intervals.length} (hpq : p ≤ q)
    (hrange : ∀ t : Fin F.intervals.length,
      ((F.intervals[t.val]).1 ≤ i ∧ i ≤ (F.intervals[t.val]).2) ↔ p ≤ t ∧ t ≤ q) :
    (Nat.card (F.PathFamily ({i}ᶜ) ({i}ᶜ) rfl) * Nat.card (F.PathFamily {i} {i} rfl)) *
      (∏ t : Fin (F.intervals.length - 1),
        (if p.val ≤ t.val ∧ t.val < q.val then F.starOverlap t - 1 else F.starOverlap t)!) =
    ∏ t : Fin F.intervals.length,
      (if p ≤ t ∧ t ≤ q then F.starSize t - 1 else F.starSize t)! := by
  rw [F.card_pathFamily_singleton i, mul_one]
  have h := F.permanent_submatrix_mul_prod ({i}ᶜ)
  rw [F.permanent_pathMatrix_submatrix ({i}ᶜ) ({i}ᶜ) rfl] at h
  have hstar (t : Fin F.intervals.length) :
      intervalCardOn ({i}ᶜ) (F.intervals[t.val]) =
        if p ≤ t ∧ t ≤ q then F.starSize t - 1 else F.starSize t := by
    have hsum : intervalCardOn ({i}ᶜ) (F.intervals[t.val]) +
        intervalCardOn {i} (F.intervals[t.val]) = F.starSize t := by
      rw [add_comm]
      exact (intervalCardOn_add_compl {i} (F.intervals[t.val])).trans
        (F.intervalCardOn_univ_eq_starSize t)
    by_cases h1 : p ≤ t ∧ t ≤ q
    · have hsgl : intervalCardOn {i} (F.intervals[t.val]) = 1 := by
        rw [intervalCardOn_def, Finset.filter_singleton]
        simp [(hrange t).mpr h1]
      simp [h1]; rw [hsgl] at hsum; omega
    · have hsgl : intervalCardOn {i} (F.intervals[t.val]) = 0 := by
        rw [intervalCardOn_def, Finset.filter_singleton]
        simp [mt (hrange t).mp h1]
      simp [h1]; rw [hsgl] at hsum; omega
  have hov (t : Fin (F.intervals.length - 1)) :
      intervalCardOn ({i}ᶜ)
          ((F.intervals[t.val]'(by omega)).1, (F.intervals[t.val + 1]'(by omega)).2) =
        if p.val ≤ t.val ∧ t.val < q.val then F.starOverlap t - 1 else F.starOverlap t := by
    let ivOv := ((F.intervals[t.val]'(by omega)).1, (F.intervals[t.val + 1]'(by omega)).2)
    have hsum : intervalCardOn ({i}ᶜ) ivOv + intervalCardOn {i} ivOv = F.starOverlap t := by
      rw [add_comm]
      exact (intervalCardOn_add_compl {i} ivOv).trans (F.intervalCardOn_univ_eq_starOverlap t)
    have hpq' : p.val ≤ q.val := hpq
    have hin : (ivOv.1 ≤ i ∧ i ≤ ivOv.2) ↔ p.val ≤ t.val ∧ t.val < q.val := by
      have ht0 := (hrange ⟨t.val, by omega⟩).mpr
      have ht1 := (hrange ⟨t.val + 1, by omega⟩).mpr
      refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨hpt, htq⟩ ↦
        ⟨(ht0 ⟨Fin.le_def.mpr (by dsimp only; omega), Fin.le_def.mpr (by dsimp only; omega)⟩).1,
         (ht1 ⟨Fin.le_def.mpr (by dsimp only; omega), Fin.le_def.mpr (by dsimp only; omega)⟩).2⟩⟩
      have hi0 : (F.intervals[t.val]'(by omega)).1 ≤ i ∧
          i ≤ (F.intervals[t.val]'(by omega)).2 :=
        ⟨h1, h2.trans (F.snd_strictAnti (Nat.lt_succ_self t.val) (by omega)).le⟩
      have hi1 : (F.intervals[t.val + 1]'(by omega)).1 ≤ i ∧
          i ≤ (F.intervals[t.val + 1]'(by omega)).2 :=
        ⟨(F.fst_strictAnti (Nat.lt_succ_self t.val) (by omega)).le.trans h1, h2⟩
      have r0 := (hrange ⟨t.val, by omega⟩).mp hi0
      have r1 := (hrange ⟨t.val + 1, by omega⟩).mp hi1
      exact ⟨Fin.le_def.mp r0.1, Nat.lt_of_succ_le (Fin.le_def.mp r1.2)⟩
    by_cases hc : p.val ≤ t.val ∧ t.val < q.val
    · have hsgl : intervalCardOn {i} ivOv = 1 := by
        rw [intervalCardOn_def, Finset.filter_singleton]
        simp [hin.mpr hc]
      dsimp only [ivOv] at hsum hsgl
      simp [hc]; rw [hsgl] at hsum; omega
    · have hsgl : intervalCardOn {i} ivOv = 0 := by
        rw [intervalCardOn_def, Finset.filter_singleton]
        simp [mt hin.mp hc]
      dsimp only [ivOv] at hsum hsgl
      simp [hc]; rw [hsgl] at hsum; omega
  simpa only [hstar, hov] using h

/-- **Lemma 3.21 (`\label{lem: minusxi}`, fractional form).** -/
theorem card_pathFamily_compl_singleton_eq_div {n : ℕ} (F : DescendingStarNetwork n)
    (i : Fin n) {p q : Fin F.intervals.length} (hpq : p ≤ q)
    (hrange : ∀ t : Fin F.intervals.length,
      ((F.intervals[t.val]).1 ≤ i ∧ i ≤ (F.intervals[t.val]).2) ↔ p ≤ t ∧ t ≤ q) :
    (Nat.card (F.PathFamily ({i}ᶜ) ({i}ᶜ) rfl) * Nat.card (F.PathFamily {i} {i} rfl) : ℝ) =
    (∏ t : Fin F.intervals.length,
        (((if p ≤ t ∧ t ≤ q then F.starSize t - 1 else F.starSize t)! : ℕ) : ℝ)) /
      (∏ t : Fin (F.intervals.length - 1),
        (((if p.val ≤ t.val ∧ t.val < q.val then F.starOverlap t - 1
          else F.starOverlap t)! : ℕ) : ℝ)) := by
  have hpos : (∏ t : Fin (F.intervals.length - 1),
      (((if p.val ≤ t.val ∧ t.val < q.val then F.starOverlap t - 1
        else F.starOverlap t)! : ℕ) : ℝ)) ≠ 0 :=
    (prod_pos fun t _ ↦ by positivity).ne'
  rw [eq_div_iff hpos]
  exact_mod_cast card_pathFamily_compl_singleton_mul_prod F i hpq hrange

end Papers.arxiv_2610_04809
