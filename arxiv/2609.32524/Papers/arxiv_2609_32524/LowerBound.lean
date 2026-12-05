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

public import Papers.arxiv_2609_32524.Defs

import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.IntervalCases

/-!
# General Lower Bound and Concrete Examples for Square-Free Principal Borel Ideals

Formalization of Section 3 Theorem `thm: lower-bound in general` (`sfBorel.tex:215-256`) and the
concrete examples of Sections 2–3 (`sfBorel.tex:163-165, 180-182, 211-213, 258-269`) on top of
`Papers.«arxiv-2609.32524».Defs`. All results use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2609_32524

open MvPolynomial

/-! ### 1. Lower-bound expression `lowerBoundExpr` and API -/

section LowerBoundExpr

/-- General lower-bound expression for `waldschmidtConstant (sfPrincipalBorelIdeal K σ)` from
Theorem `thm: lower-bound in general` (`sfBorel.tex:215-218`). -/
noncomputable def lowerBoundExpr {n : ℕ} (σ : Finset (Fin n)) (hs : σ.Nonempty)
    (htk : oneIdx σ (minGap σ hs) < σ.card) : ℝ :=
  1 + ((σ.card : ℝ) - (oneIdx σ (tPrimeLast σ hs htk) : ℝ) - 1) /
      ((tailInterval σ (cutoffGapIndex σ hs htk)).card : ℝ) +
    (oneIdx σ (minGap σ hs) : ℝ) / ((tailInterval σ (minGap σ hs)).card : ℝ) +
    ∑ j : Fin ((tPrimeList σ).length - 1),
      ((oneIdx σ ((tPrimeList σ)[j.1 + 1]'(by have := j.2; omega)) : ℝ) -
        (oneIdx σ ((tPrimeList σ)[j.1]'(by have := j.2; omega)) : ℝ)) /
        ((tailInterval σ ((tPrimeList σ)[j.1 + 1]'(by have := j.2; omega))).card : ℝ)

/-- Definitional unfolding of `lowerBoundExpr`. -/
lemma lowerBoundExpr_def {n : ℕ} (σ : Finset (Fin n)) (hs : σ.Nonempty)
    (htk : oneIdx σ (minGap σ hs) < σ.card) :
    lowerBoundExpr σ hs htk =
      1 + ((σ.card : ℝ) - (oneIdx σ (tPrimeLast σ hs htk) : ℝ) - 1) /
          ((tailInterval σ (cutoffGapIndex σ hs htk)).card : ℝ) +
        (oneIdx σ (minGap σ hs) : ℝ) / ((tailInterval σ (minGap σ hs)).card : ℝ) +
        ∑ j : Fin ((tPrimeList σ).length - 1),
          ((oneIdx σ ((tPrimeList σ)[j.1 + 1]'(by have := j.2; omega)) : ℝ) -
            (oneIdx σ ((tPrimeList σ)[j.1]'(by have := j.2; omega)) : ℝ)) /
            ((tailInterval σ ((tPrimeList σ)[j.1 + 1]'(by have := j.2; omega))).card : ℝ) := by
  rfl

private lemma card_tailInterval_cast_eq_oneIdx {n : ℕ} (σ : Finset (Fin n)) (t : Fin σ.card) :
    ((tailInterval σ t).card : ℝ) = (oneIdx σ t : ℝ) - ((t.1 + 1 : ℕ) : ℝ) + 1 := by
  rw [card_tailInterval_eq_oneIdx, Nat.cast_add, Nat.cast_sub (pos_le_oneIdx σ t), Nat.cast_one]

/-- Explicit 1-based index form of `lowerBoundExpr` matching Theorem
`thm: lower-bound in general`. -/
theorem lowerBoundExpr_eq_oneIdx {n : ℕ} (σ : Finset (Fin n)) (hs : σ.Nonempty)
    (htk : oneIdx σ (minGap σ hs) < σ.card) :
    lowerBoundExpr σ hs htk =
      1 + ((σ.card : ℝ) - (oneIdx σ (tPrimeLast σ hs htk) : ℝ) - 1) /
          ((oneIdx σ (cutoffGapIndex σ hs htk) : ℝ) -
            (((cutoffGapIndex σ hs htk).1 + 1 : ℕ) : ℝ) + 1) +
        (oneIdx σ (minGap σ hs) : ℝ) /
          ((oneIdx σ (minGap σ hs) : ℝ) - (((minGap σ hs).1 + 1 : ℕ) : ℝ) + 1) +
        ∑ j : Fin ((tPrimeList σ).length - 1),
          ((oneIdx σ ((tPrimeList σ)[j.1 + 1]'(by have := j.2; omega)) : ℝ) -
            (oneIdx σ ((tPrimeList σ)[j.1]'(by have := j.2; omega)) : ℝ)) /
            ((oneIdx σ ((tPrimeList σ)[j.1 + 1]'(by have := j.2; omega)) : ℝ) -
              ((((tPrimeList σ)[j.1 + 1]'(by have := j.2; omega)).1 + 1 : ℕ) : ℝ) + 1) := by
  rw [lowerBoundExpr_def]; simp_rw [card_tailInterval_cast_eq_oneIdx]

end LowerBoundExpr

/-! ### 2. General lower bound `thm: lower-bound in general` (`sfBorel.tex:215-256`) -/

section LowerBoundProof

private lemma val_le_orderEmb {n : ℕ} (σ : Finset (Fin n)) (r : Fin σ.card) :
    r.1 ≤ (σ.orderEmbOfFin rfl r).1 := by
  have h := pos_le_oneIdx σ r; rw [oneIdx_def] at h; omega

private lemma card_inter_Iic_lt_of_disjoint_Iio {n : ℕ} {σ : Finset (Fin n)} {q : Fin σ.card}
    {c : Fin n} {C : Finset (Fin n)} (hqc : q.1 < c.1) (hdisj : Disjoint (Finset.Iio c) C) :
    (C ∩ Finset.Iic (σ.orderEmbOfFin rfl q)).card < (tailInterval σ q).card := by
  have hqu := val_le_orderEmb σ q
  have hle := Finset.card_le_card (s := C ∩ Finset.Iic (σ.orderEmbOfFin rfl q))
    (t := Finset.Icc c (σ.orderEmbOfFin rfl q)) fun x hx ↦ by
      rw [Finset.mem_inter, Finset.mem_Iic] at hx
      exact Finset.mem_Icc.mpr ⟨Fin.le_def.mpr (not_lt.mp fun hlt ↦
        Finset.disjoint_left.mp hdisj (Finset.mem_Iio.mpr hlt) hx.1), hx.2⟩
  rw [card_tailInterval]; by_cases hcu : c ≤ σ.orderEmbOfFin rfl q
  · have : c.1 ≤ (σ.orderEmbOfFin rfl q).1 := hcu; rw [Fin.card_Icc] at hle; omega
  · rw [Finset.Icc_eq_empty hcu, Finset.card_empty] at hle; omega

private lemma mem_minimalPrimeFinsets_of_disjoint_Iio {K : Type*} [Field K] {n : ℕ}
    (σ : Finset (Fin n)) {r : Fin σ.card} (hr : IsGapIndex σ r) {c : Fin n}
    (hq_lt : ∀ q ∈ gapIndices σ, q < r → q.1 < c.1) {C : Finset (Fin n)}
    (hmove : IsSquarefreeBorelMove C (tailInterval σ r)) (hdisj : Disjoint (Finset.Iio c) C) :
    C ∈ minimalPrimeFinsets (sfPrincipalBorelIdeal K σ) :=
  mem_minimalPrimeFinsets_sfPrincipalBorelIdeal_of_lt_card σ hr hmove fun q hq hqr ↦
    card_inter_Iic_lt_of_disjoint_Iio (hq_lt q hq hqr) hdisj

private lemma mem_minimalPrimeFinsets_tail_maxGap {K : Type*} [Field K] {n : ℕ}
    (σ : Finset (Fin n)) (hs : σ.Nonempty) (htk : oneIdx σ (minGap σ hs) < σ.card)
    {c : Fin n} (hc_val : c.1 = oneIdx σ (tPrimeLast σ hs htk)) {C : Finset (Fin n)}
    (hmove : IsSquarefreeBorelMove C (tailInterval σ (maxGap σ hs)))
    (hdisj : Disjoint (Finset.Iio c) C)
    (hIoc : Finset.Ioc (σ.orderEmbOfFin rfl (cutoffGapIndex σ hs htk))
      (σ.orderEmbOfFin rfl (maxGap σ hs)) ⊆ C) :
    C ∈ minimalPrimeFinsets (sfPrincipalBorelIdeal K σ) := by
  have hspec := cutoffGapIndex_spec σ hs htk
  refine mem_minimalPrimeFinsets_sfPrincipalBorelIdeal_of_lt_card σ
    ((mem_gapIndices_iff σ _).mp (maxGap_mem_gapIndices σ hs)) hmove fun q hq hqt0 ↦ ?_
  by_cases hqtl : q < cutoffGapIndex σ hs htk
  · exact card_inter_Iic_lt_of_disjoint_Iio (by have := hspec.2.2.2 q hq hqtl; omega) hdisj
  · let dl := σ.orderEmbOfFin rfl (cutoffGapIndex σ hs htk)
    let b0 := σ.orderEmbOfFin rfl (maxGap σ hs); let u := σ.orderEmbOfFin rfl q
    have hdlu : dl ≤ u := (σ.orderEmbOfFin rfl).monotone (not_lt.mp hqtl)
    have hub0 : u ≤ b0 := (σ.orderEmbOfFin rfl).monotone hqt0.le
    have hsum : (C ∩ Finset.Iic u).card + (Finset.Ioc u b0).card ≤ C.card := by
      rw [← Finset.card_union_of_disjoint <| Finset.disjoint_left.mpr fun _ h1 h2 ↦
        (Finset.mem_Ioc.mp h2).1.not_ge (Finset.mem_Iic.mp (Finset.mem_inter.mp h1).2)]
      exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_left fun _ h ↦ hIoc
        (Finset.mem_Ioc.mpr ⟨hdlu.trans_lt (Finset.mem_Ioc.mp h).1, (Finset.mem_Ioc.mp h).2⟩))
    rw [hmove.card_eq, card_tailInterval, Fin.card_Ioc] at hsum; dsimp only [dl, b0, u] at hsum
    have := hspec.2.2.1; rw [oneIdx_def] at this; have := maxGap_val σ hs
    have := val_le_orderEmb σ q; have := val_le_orderEmb σ (maxGap σ hs)
    have : dl.1 ≤ u.1 := hdlu; have : u.1 ≤ b0.1 := hub0; have : q.1 < (maxGap σ hs).1 := hqt0
    dsimp only [dl, b0, u] at *; rw [card_tailInterval]; omega

private noncomputable def unitWeight {n : ℕ} (σ : Finset (Fin n)) (r : Fin σ.card)
    (c : Fin n) : ℝ :=
  1 / (Nat.choose ((σ.orderEmbOfFin rfl r).1 - c.1) ((σ.orderEmbOfFin rfl r).1 - r.1) : ℝ)

private abbrev ZSupp (K : Type*) [Field K] {n : ℕ} (σ : Finset (Fin n)) (r : Fin σ.card)
    (c d : Fin n) : Prop :=
  ∀ D, IsSquarefreeBorelMove D (tailInterval σ r) ∧ Disjoint (Finset.Iio c) D ∧
    Finset.Ioc d (σ.orderEmbOfFin rfl r) ⊆ D → D ∈ minimalPrimeFinsets (sfPrincipalBorelIdeal K σ)

private noncomputable def zBorelFam {n : ℕ} (σ : Finset (Fin n)) (r : Fin σ.card)
    (c d : Fin n) (w : ℝ) (C : Finset (Fin n)) : ℝ :=
  if IsSquarefreeBorelMove C (tailInterval σ r) ∧ Disjoint (Finset.Iio c) C ∧
    Finset.Ioc d (σ.orderEmbOfFin rfl r) ⊆ C then w else 0

private lemma zBorelFam_nonneg {n : ℕ} {σ : Finset (Fin n)} {r : Fin σ.card} {c d : Fin n}
    {w : ℝ} (hw : 0 ≤ w) (C : Finset (Fin n)) : 0 ≤ zBorelFam σ r c d w C := by
  rw [zBorelFam]; split_ifs <;> [exact hw; exact le_rfl]

private lemma zBorelFam_eq_zero_of_not_mem {K : Type*} [Field K] {n : ℕ} {σ : Finset (Fin n)}
    {r : Fin σ.card} {c d : Fin n} {w : ℝ} {C : Finset (Fin n)} (hsupp : ZSupp K σ r c d)
    (hC : C ∉ minimalPrimeFinsets (sfPrincipalBorelIdeal K σ)) : zBorelFam σ r c d w C = 0 := by
  rw [zBorelFam]; split_ifs with h <;> [exact absurd (hsupp C h) hC; rfl]

private lemma zBorelFam_sum_filter_eq {K : Type*} [Field K] {n : ℕ} (σ : Finset (Fin n))
    (r : Fin σ.card) (c d : Fin n) (w : ℝ) (Q : Finset (Fin n) → Prop) [DecidablePred Q]
    (hsupp : ZSupp K σ r c d) :
    ∑ C ∈ (minimalPrimeFinsets (sfPrincipalBorelIdeal K σ)).filter Q, zBorelFam σ r c d w C =
      ((Finset.univ.filter fun C ↦ IsSquarefreeBorelMove C (tailInterval σ r) ∧ Disjoint
        (Finset.Iio c) C ∧ Finset.Ioc d (σ.orderEmbOfFin rfl r) ⊆ C ∧ Q C).card : ℝ) * w := by
  let M := minimalPrimeFinsets (sfPrincipalBorelIdeal K σ)
  let P : Finset (Fin n) → Prop := fun C ↦ IsSquarefreeBorelMove C (tailInterval σ r) ∧
    Disjoint (Finset.Iio c) C ∧ Finset.Ioc d (σ.orderEmbOfFin rfl r) ⊆ C
  have h1 : ∑ C ∈ M.filter Q, zBorelFam σ r c d w C = ∑ C ∈ (M.filter Q).filter P, w :=
    (Finset.sum_filter _ _).symm
  have h2 : (M.filter Q).filter P = Finset.univ.filter fun C ↦ P C ∧ Q C := by
    ext C; simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, M]
    exact ⟨fun ⟨⟨_, hQ⟩, hP⟩ ↦ ⟨hP, hQ⟩, fun ⟨hP, hQ⟩ ↦ ⟨⟨hsupp C hP, hQ⟩, hP⟩⟩
  rw [h1, h2, Finset.sum_const, nsmul_eq_mul]; simp only [P, and_assoc]

private lemma zBorelFam_sum_eq {K : Type*} [Field K] {n : ℕ} (σ : Finset (Fin n))
    (r : Fin σ.card) {c d : Fin n} (w : ℝ) (hcd : c ≤ d) (hdb : d ≤ σ.orderEmbOfFin rfl r)
    (hrd : r.1 ≤ d.1 + 1) (hsupp : ZSupp K σ r c d) :
    ∑ C ∈ minimalPrimeFinsets (sfPrincipalBorelIdeal K σ), zBorelFam σ r c d w C =
      (Nat.choose (d.1 + 1 - c.1) (d.1 + 1 - r.1) : ℝ) * w := by
  simpa [card_filter_borelMove_tailInterval σ r hcd hdb hrd] using
    zBorelFam_sum_filter_eq σ r c d w (fun _ ↦ True) hsupp

private lemma zBorelFam_col_zero {K : Type*} [Field K] {n : ℕ} (σ : Finset (Fin n))
    (r : Fin σ.card) (c d : Fin n) (w : ℝ) {e : Fin n}
    (he : e < c ∨ σ.orderEmbOfFin rfl r < e) : ∑ C ∈ (minimalPrimeFinsets
      (sfPrincipalBorelIdeal K σ)).filter (e ∈ ·), zBorelFam σ r c d w C = 0 :=
  Finset.sum_eq_zero fun _ hC ↦ by
    rw [zBorelFam]; split_ifs with h
    · exact he.elim (fun h1 ↦ absurd (Finset.mem_filter.mp hC).2 (Finset.disjoint_left.mp h.2.1
        (Finset.mem_Iio.mpr h1))) fun h2 ↦
          absurd (mem_borelMove_tailInterval_le h.1 (Finset.mem_filter.mp hC).2) h2.not_ge
    · rfl

private lemma zBorelFam_unit_sum_eq {K : Type*} [Field K] {n : ℕ} (σ : Finset (Fin n))
    (r : Fin σ.card) (c : Fin n) (hcr : c.1 ≤ r.1)
    (hsupp : ZSupp K σ r c (σ.orderEmbOfFin rfl r)) : ∑ C ∈ minimalPrimeFinsets
      (sfPrincipalBorelIdeal K σ), zBorelFam σ r c (σ.orderEmbOfFin rfl r) (unitWeight σ r c) C =
    ((oneIdx σ r : ℝ) - (c.1 : ℝ)) / ((tailInterval σ r).card : ℝ) := by
  have hr_le := val_le_orderEmb σ r
  have hrat := choose_div_choose_pred_eq (by omega : 1 ≤ (σ.orderEmbOfFin rfl r).1 + 1 - r.1)
    (by omega : (σ.orderEmbOfFin rfl r).1 + 1 - r.1 ≤ (σ.orderEmbOfFin rfl r).1 + 1 - c.1)
  simp only [show (σ.orderEmbOfFin rfl r).1 + 1 - c.1 - 1 = (σ.orderEmbOfFin rfl r).1 - c.1
    by omega, show (σ.orderEmbOfFin rfl r).1 + 1 - r.1 - 1 =
      (σ.orderEmbOfFin rfl r).1 - r.1 by omega] at hrat
  rw [zBorelFam_sum_eq σ r _ (Fin.le_def.mpr (hcr.trans hr_le)) le_rfl
    (hr_le.trans (Nat.le_succ _)) hsupp, unitWeight, mul_one_div, hrat,
    Nat.cast_sub (by omega : c.1 ≤ (σ.orderEmbOfFin rfl r).1 + 1), show (tailInterval σ r).card
      = (σ.orderEmbOfFin rfl r).1 + 1 - r.1 by rw [card_tailInterval]; omega,
    oneIdx_def, Nat.cast_add, Nat.cast_one]

private lemma zBorelFam_unit_col_eq_one {K : Type*} [Field K] {n : ℕ} (σ : Finset (Fin n))
    (r : Fin σ.card) (c : Fin n) (hcr : c.1 ≤ r.1) {e : Fin n} (hce : c ≤ e)
    (heb : e ≤ σ.orderEmbOfFin rfl r) (hsupp : ZSupp K σ r c (σ.orderEmbOfFin rfl r)) :
    ∑ C ∈ (minimalPrimeFinsets (sfPrincipalBorelIdeal K σ)).filter (e ∈ ·),
        zBorelFam σ r c (σ.orderEmbOfFin rfl r) (unitWeight σ r c) C = 1 := by
  have hr_le := val_le_orderEmb σ r
  rw [zBorelFam_sum_filter_eq σ r c _ _ (e ∈ ·) hsupp, unitWeight,
    card_filter_borelMove_tailInterval_mem σ r hce heb le_rfl hr_le]
  exact mul_one_div_cancel (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne')

private lemma tPrimeList_oneIdx_le_of_le {n : ℕ} (σ : Finset (Fin n)) {i j : ℕ}
    (hi : i < (tPrimeList σ).length) (hj : j < (tPrimeList σ).length) (hij : i ≤ j) :
    oneIdx σ (tPrimeList σ)[i] ≤ oneIdx σ (tPrimeList σ)[j] :=
  (strictMono_oneIdx σ).monotone <| (lt_or_eq_of_le hij).elim
    (fun h ↦ ((List.pairwise_iff_getElem.mp (tPrimeList_pairwise_lt σ)) i j hi hj h).le)
    (fun h ↦ by subst h; rfl)

private lemma tPrimeList_partition_of_lt {n : ℕ} (σ : Finset (Fin n)) (hs : σ.Nonempty)
    (htk : oneIdx σ (minGap σ hs) < σ.card) {e : ℕ} (he : e < oneIdx σ (tPrimeLast σ hs htk)) :
    e < oneIdx σ (minGap σ hs) ∨ ∃ m : Fin ((tPrimeList σ).length - 1),
      oneIdx σ ((tPrimeList σ)[m.1]'(by have := m.2; omega)) ≤ e ∧
        e < oneIdx σ ((tPrimeList σ)[m.1 + 1]'(by have := m.2; omega)) := by
  have hne := tPrimeList_nonempty hs htk; have hlen := List.length_pos_of_ne_nil hne
  let S : Finset (Fin (tPrimeList σ).length) :=
    Finset.univ.filter fun m ↦ oneIdx σ (tPrimeList σ)[m.1] ≤ e
  by_cases hS : S.Nonempty
  · right; let m0 := S.max' hS
    have hm0_le : oneIdx σ (tPrimeList σ)[m0.1] ≤ e := (Finset.mem_filter.mp (S.max'_mem hS)).2
    have hm0_lt : m0.1 < (tPrimeList σ).length - 1 := by_contra fun hge ↦ by
      have heq : (tPrimeList σ)[m0.1] = tPrimeLast σ hs htk := by
        rw [tPrimeLast_def, List.getLast_eq_getElem]; congr 1; have := m0.2; omega
      rw [heq] at hm0_le; omega
    refine ⟨⟨m0.1, hm0_lt⟩, hm0_le, not_le.mp fun hle ↦ ?_⟩
    have hm1 : m0.1 + 1 ≤ m0.1 := S.le_max' ⟨m0.1 + 1, by have := m0.2; omega⟩
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
    omega
  · left; rw [Finset.not_nonempty_iff_eq_empty] at hS
    have h0 := hS ▸ Finset.notMem_empty (⟨0, hlen⟩ : Fin (tPrimeList σ).length)
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at h0
    rwa [← List.head_eq_getElem_zero hne, tPrimeList_head hs htk] at h0

/-- **Theorem `thm: lower-bound in general` (`sfBorel.tex:215-256`)**:
for any nonempty `σ : Finset (Fin n)` with `oneIdx σ (minGap σ hs) < σ.card`,
`lowerBoundExpr σ hs htk ≤ waldschmidtConstant (sfPrincipalBorelIdeal K σ)`. -/
theorem lowerBound_waldschmidtConstant {K : Type*} [Field K] {n : ℕ}
    (σ : Finset (Fin n)) (hs : σ.Nonempty) (htk : oneIdx σ (minGap σ hs) < σ.card) :
    lowerBoundExpr σ hs htk ≤ waldschmidtConstant (sfPrincipalBorelIdeal K σ) := by
  have hσ_le_n : σ.card ≤ n := σ.card_le_univ.trans_eq (Fintype.card_fin n)
  have hn_pos : 0 < n := hs.card_pos.trans_le hσ_le_n
  have htp_ne := tPrimeList_nonempty hs htk; have htp_len := List.length_pos_of_ne_nil htp_ne
  have htp_chain := List.isChain_iff_getElem.mp (tPrimeList_chain σ)
  have htk_eq0 : (tPrimeList σ)[0] = minGap σ hs :=
    (List.head_eq_getElem_zero htp_ne).symm.trans (tPrimeList_head hs htk)
  have htk1_eq_last : (tPrimeList σ)[(tPrimeList σ).length - 1]'(Nat.sub_lt htp_len one_pos) =
      tPrimeLast σ hs htk := by rw [tPrimeLast_def, List.getLast_eq_getElem]
  have htk1_lt_card := tPrimeLast_oneIdx_lt σ hs htk
  have htl_spec := cutoffGapIndex_spec σ hs htk; let tl := cutoffGapIndex σ hs htk
  let c0 : Fin n := ⟨0, hn_pos⟩; let dl : Fin n := σ.orderEmbOfFin rfl tl
  let cl : Fin n := ⟨oneIdx σ (tPrimeLast σ hs htk), htk1_lt_card.trans_le hσ_le_n⟩
  have hc0_val : c0.1 = 0 := rfl; have hcl_val : cl.1 = oneIdx σ (tPrimeLast σ hs htk) := rfl
  have hdl_val : dl.1 + 1 = oneIdx σ tl := (oneIdx_def σ _).symm
  have hcl_le_tl : cl.1 ≤ tl.1 := by have := htl_spec.2.1; rw [hcl_val]; omega
  have htl_le_dl : tl.1 ≤ dl.1 := val_le_orderEmb σ _
  have hcl_le_dl : cl ≤ dl := Fin.le_def.mpr (hcl_le_tl.trans htl_le_dl)
  have hdl_le_b0 : dl ≤ σ.orderEmbOfFin rfl (maxGap σ hs) :=
    (σ.orderEmbOfFin rfl).monotone (le_maxGap σ hs _)
  have hcl_le_t0 : cl.1 ≤ (maxGap σ hs).1 := by rw [maxGap_val, hcl_val]; omega
  have ht0_le_dl : (maxGap σ hs).1 ≤ dl.1 := by
    have := htl_spec.2.2.1; dsimp only [tl] at *; rw [maxGap_val]; omega
  let hm1 := fun m : Fin ((tPrimeList σ).length - 1) ↦ Nat.lt_pred_iff.mp m.2
  let hm0 := fun m : Fin ((tPrimeList σ).length - 1) ↦ Nat.lt_of_succ_lt (hm1 m)
  let cm : Fin ((tPrimeList σ).length - 1) → Fin n := fun m ↦
    ⟨oneIdx σ ((tPrimeList σ)[m.1]'(hm0 m)),
      (mem_tPrimeList_oneIdx_lt σ (List.getElem_mem _)).trans_le hσ_le_n⟩
  let rm := fun m : Fin ((tPrimeList σ).length - 1) ↦ (tPrimeList σ)[m.1 + 1]'(hm1 m)
  let w3 : ℝ := unitWeight σ tl cl *
    (((σ.card : ℝ) - (oneIdx σ (tPrimeLast σ hs htk) : ℝ) - 1) / ((dl.1 + 1 - cl.1 : ℕ) : ℝ))
  let w4 : ℝ := 1 / (Nat.choose (dl.1 + 1 - cl.1) (dl.1 + 1 - (maxGap σ hs).1) : ℝ)
  let z1 := zBorelFam σ (minGap σ hs) c0 (σ.orderEmbOfFin rfl (minGap σ hs))
    (unitWeight σ (minGap σ hs) c0)
  let z2 : Fin ((tPrimeList σ).length - 1) → Finset (Fin n) → ℝ := fun m ↦
    zBorelFam σ (rm m) (cm m) (σ.orderEmbOfFin rfl (rm m)) (unitWeight σ (rm m) (cm m))
  let z3 := zBorelFam σ tl cl dl w3; let z4 := zBorelFam σ (maxGap σ hs) cl dl w4
  let z : Finset (Fin n) → ℝ := fun C ↦ z1 C + (∑ m, z2 m C) + z3 C + z4 C
  have hcm_le_rm : ∀ m, (cm m).1 ≤ (rm m).1 :=
    fun m ↦ Nat.lt_succ_iff.mp (htp_chain m.1 (hm1 m)).1
  have hz1_supp : ZSupp K σ (minGap σ hs) c0 (σ.orderEmbOfFin rfl (minGap σ hs)) := fun _ hD ↦
    mem_minimalPrimeFinsets_of_disjoint_Iio σ ((mem_gapIndices_iff σ _).mp
      (minGap_mem_gapIndices σ hs)) (fun _ hq hlt ↦ absurd hlt (minGap_le σ hs hq).not_gt)
      hD.1 hD.2.1
  have hz2_supp : ∀ m, ZSupp K σ (rm m) (cm m) (σ.orderEmbOfFin rfl (rm m)) := fun m _ hD ↦ by
    have hch := htp_chain m.1 (hm1 m)
    refine mem_minimalPrimeFinsets_of_disjoint_Iio σ ((mem_gapIndices_iff σ _).mp hch.2.1)
      (fun q hq hq_lt ↦ ?_) hD.1 hD.2.1
    change q.1 < oneIdx σ ((tPrimeList σ)[m.1]'(hm0 m))
    by_cases hqa : q ≤ (tPrimeList σ)[m.1]'(hm0 m)
    · have := pos_le_oneIdx σ ((tPrimeList σ)[m.1]'(hm0 m))
      have : q.1 ≤ ((tPrimeList σ)[m.1]'(hm0 m)).1 := hqa; omega
    · have := (strictMono_oneIdx σ) hq_lt; have := hch.2.2.1
      have := not_lt.mp fun h ↦ hq_lt.not_ge (hch.2.2.2 q hq h (by omega)); omega
  have hz3_supp : ZSupp K σ tl cl dl := fun _ hD ↦
    mem_minimalPrimeFinsets_of_disjoint_Iio σ htl_spec.1
      (fun q hq hlt ↦ by have := htl_spec.2.2.2 q hq hlt; omega) hD.1 hD.2.1
  have hz4_supp : ZSupp K σ (maxGap σ hs) cl dl := fun _ hD ↦
    mem_minimalPrimeFinsets_tail_maxGap σ hs htk rfl hD.1 hD.2.1 hD.2.2
  have htk1_le_card_r : (oneIdx σ (tPrimeLast σ hs htk) : ℝ) + 1 ≤ σ.card := by
    exact_mod_cast htk1_lt_card
  have hz_nonneg : ∀ C, 0 ≤ z C := fun C ↦ add_nonneg (add_nonneg (add_nonneg
    (zBorelFam_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _)) C)
    (Finset.sum_nonneg fun _ _ ↦ zBorelFam_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _)) C))
    (zBorelFam_nonneg (mul_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _))
      (div_nonneg (by linarith) (Nat.cast_nonneg _))) C))
    (zBorelFam_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _)) C)
  let M := minimalPrimeFinsets (sfPrincipalBorelIdeal K σ)
  have hz_supp : ∀ C, z C ≠ 0 → C ∈ M := fun C hC ↦ by_contra fun hnot ↦ hC <| by
    dsimp only [z, z1, z2, z3, z4]; rw [zBorelFam_eq_zero_of_not_mem hz1_supp hnot,
      Finset.sum_eq_zero fun m _ ↦ zBorelFam_eq_zero_of_not_mem (hz2_supp m) hnot,
      zBorelFam_eq_zero_of_not_mem hz3_supp hnot, zBorelFam_eq_zero_of_not_mem hz4_supp hnot]
    ring
  have hz_sum : ∑ C ∈ M, z C = lowerBoundExpr σ hs htk := by
    have hs2 : ∀ m, ∑ C ∈ M, z2 m C = ((oneIdx σ ((tPrimeList σ)[m.1 + 1]'(hm1 m)) : ℝ) -
        (oneIdx σ ((tPrimeList σ)[m.1]'(hm0 m)) : ℝ)) /
        ((tailInterval σ ((tPrimeList σ)[m.1 + 1]'(hm1 m))).card : ℝ) :=
      fun m ↦ zBorelFam_unit_sum_eq σ (rm m) (cm m) (hcm_le_rm m) (hz2_supp m)
    have hs3 : ∑ C ∈ M, z3 C = ((σ.card : ℝ) - (oneIdx σ (tPrimeLast σ hs htk) : ℝ) - 1) /
        ((tailInterval σ tl).card : ℝ) := by
      rw [zBorelFam_sum_eq σ tl w3 hcl_le_dl le_rfl (htl_le_dl.trans (Nat.le_succ _)) hz3_supp]
      have hrat := choose_div_choose_pred_eq (by omega : 1 ≤ dl.1 + 1 - tl.1)
        (by omega : dl.1 + 1 - tl.1 ≤ dl.1 + 1 - cl.1)
      simp only [show dl.1 + 1 - cl.1 - 1 = dl.1 - cl.1 by omega,
        show dl.1 + 1 - tl.1 - 1 = dl.1 - tl.1 by omega] at hrat
      have hN_ne : ((dl.1 + 1 - cl.1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hcard_eq : (tailInterval σ tl).card = dl.1 + 1 - tl.1 :=
        by rw [card_tailInterval]; omega
      dsimp only [w3, unitWeight]; rw [← mul_assoc, mul_one_div, hrat, hcard_eq]
      field_simp [hN_ne]
    rw [show ∑ C ∈ M, z C =
          (∑ C ∈ M, z1 C) + (∑ m, ∑ C ∈ M, z2 m C) + (∑ C ∈ M, z3 C) + ∑ C ∈ M, z4 C from by
        simp only [z, Finset.sum_add_distrib]; rw [Finset.sum_comm (s := M)]]
    dsimp only [tl] at hs3; dsimp only [z1, z4, w4]
    rw [zBorelFam_unit_sum_eq σ (minGap σ hs) c0 (Nat.zero_le _) hz1_supp, hc0_val,
      Nat.cast_zero, sub_zero, hs3, zBorelFam_sum_eq σ (maxGap σ hs) _ hcl_le_dl hdl_le_b0
        (by omega) hz4_supp, mul_one_div_cancel (Nat.cast_ne_zero.mpr
        (Nat.choose_pos (by omega)).ne'), lowerBoundExpr_def]; simp_rw [hs2]; ring
  have hz_col : ∀ e : Fin n, (∑ C ∈ M.filter (e ∈ ·), z C) ≤ 1 := by
    intro e; let Me := M.filter (e ∈ ·)
    rw [show ∑ C ∈ Me, z C =
          (∑ C ∈ Me, z1 C) + (∑ m, ∑ C ∈ Me, z2 m C) + (∑ C ∈ Me, z3 C) + ∑ C ∈ Me, z4 C from
        by simp only [z, Finset.sum_add_distrib]; rw [Finset.sum_comm (s := Me)]]
    by_cases he_b0 : σ.orderEmbOfFin rfl (maxGap σ hs) < e
    · have hMe : Me = ∅ := Finset.filter_eq_empty_iff.mpr fun C hC heC ↦ he_b0.not_ge <|
        (by rw [maxGap_def]; exact (Finset.orderEmbOfFin_last rfl hs.card_pos).symm :
          σ.max' hs = σ.orderEmbOfFin rfl (maxGap σ hs)) ▸
          mem_minimalPrimeFinsets_sfPrincipalBorelIdeal_subset_Iic hs hC e heC
      simp [hMe]
    have he_le_b0 : e ≤ σ.orderEmbOfFin rfl (maxGap σ hs) := not_lt.mp he_b0
    by_cases he_lt_cl : e < cl
    · rw [zBorelFam_col_zero σ _ cl dl w3 (Or.inl he_lt_cl),
        zBorelFam_col_zero σ _ cl dl w4 (Or.inl he_lt_cl)]
      rcases tPrimeList_partition_of_lt σ hs htk (Fin.lt_def.mp he_lt_cl) with
          he_lt_tk | ⟨m0, hm0_lo, hm0_hi⟩
      · have he_le_bk : e ≤ σ.orderEmbOfFin rfl (minGap σ hs) :=
          Fin.le_def.mpr <| by have := oneIdx_def σ (minGap σ hs); omega
        rw [zBorelFam_unit_col_eq_one σ (minGap σ hs) c0 (Nat.zero_le _)
          (Fin.le_def.mpr (Nat.zero_le _)) he_le_bk hz1_supp, Finset.sum_eq_zero fun m _ ↦
            zBorelFam_col_zero σ (rm m) (cm m) _ _ (Or.inl <| Fin.lt_def.mpr <| lt_of_lt_of_le
              he_lt_tk (htk_eq0 ▸ tPrimeList_oneIdx_le_of_le σ (i := 0) (j := m.1) htp_len
                (hm0 m) (Nat.zero_le m.1)))]; norm_num
      · have hbk_lt_e : σ.orderEmbOfFin rfl (minGap σ hs) < e := Fin.lt_def.mpr <| by
          have := tPrimeList_oneIdx_le_of_le σ (i := 0) (j := m0.1) htp_len
            (hm0 m0) (Nat.zero_le _); rw [htk_eq0, oneIdx_def] at this; omega
        rw [zBorelFam_col_zero σ _ c0 _ _ (Or.inr hbk_lt_e),
          Finset.sum_eq_single m0 (fun m _ hm ↦ by
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hm) with hlt | hgt
            · refine zBorelFam_col_zero σ (rm m) (cm m) _ _ (Or.inr <| Fin.lt_def.mpr ?_)
              have := tPrimeList_oneIdx_le_of_le σ (i := m.1 + 1) (j := m0.1) (hm1 m) (hm0 m0) hlt
              dsimp only [rm]; rw [oneIdx_def] at this; omega
            · exact zBorelFam_col_zero σ (rm m) (cm m) _ _ (Or.inl <| Fin.lt_def.mpr <|
                lt_of_lt_of_le hm0_hi (tPrimeList_oneIdx_le_of_le σ (i := m0.1 + 1) (j := m.1)
                  (hm1 m0) (hm0 m) hgt))) (fun h ↦ absurd (Finset.mem_univ m0) h),
          zBorelFam_unit_col_eq_one σ (rm m0) (cm m0) (hcm_le_rm m0) (Fin.le_def.mpr hm0_lo)
            (Fin.le_def.mpr (by have := hm0_hi; rw [oneIdx_def] at this; dsimp only [rm]; omega))
            (hz2_supp m0)]; norm_num
    have hcl_le_e : cl ≤ e := not_lt.mp he_lt_cl
    have hle_last : ∀ i (hi : i < (tPrimeList σ).length),
        oneIdx σ ((tPrimeList σ)[i]'hi) ≤ cl.1 := fun i hi ↦ by
      have h := tPrimeList_oneIdx_le_of_le σ hi (Nat.sub_lt htp_len one_pos)
        (Nat.le_sub_one_of_lt hi)
      rwa [htk1_eq_last, ← hcl_val] at h
    have hbk_lt_e : σ.orderEmbOfFin rfl (minGap σ hs) < e :=
      (Fin.lt_def.mpr (by have := hle_last 0 htp_len; rw [htk_eq0, oneIdx_def] at this; omega))
        |>.trans_le hcl_le_e
    rw [zBorelFam_col_zero σ _ c0 _ _ (Or.inr hbk_lt_e), Finset.sum_eq_zero fun m _ ↦
      zBorelFam_col_zero σ (rm m) (cm m) _ _ (Or.inr <| (Fin.lt_def.mpr (by
        have := hle_last (m.1 + 1) (hm1 m); dsimp only [rm]; rw [oneIdx_def] at this
        omega)).trans_le hcl_le_e)]
    by_cases he_le_dl : e ≤ dl
    · have hz3_col : ∑ C ∈ Me, z3 C = ((σ.card : ℝ) - (oneIdx σ (tPrimeLast σ hs htk) : ℝ) - 1) /
          ((dl.1 + 1 - cl.1 : ℕ) : ℝ) := by
        rw [zBorelFam_sum_filter_eq σ _ cl dl w3 (e ∈ ·) hz3_supp,
          card_filter_borelMove_tailInterval_mem σ _ hcl_le_e he_le_dl le_rfl htl_le_dl]
        have hne0 : (Nat.choose (dl.1 - cl.1) (dl.1 - tl.1) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
        dsimp only [w3, unitWeight]; rw [← mul_assoc, mul_one_div, div_self hne0, one_mul]
      have hz4_col : ∑ C ∈ Me, z4 C =
          ((dl.1 + 1 - (maxGap σ hs).1 : ℕ) : ℝ) / ((dl.1 + 1 - cl.1 : ℕ) : ℝ) := by
        rw [zBorelFam_sum_filter_eq σ _ cl dl w4 (e ∈ ·) hz4_supp,
          card_filter_borelMove_tailInterval_mem σ _ hcl_le_e he_le_dl hdl_le_b0 ht0_le_dl,
          mul_one_div]
        have : cl.1 ≤ e.1 := hcl_le_e; have : e.1 ≤ dl.1 := he_le_dl
        have hrat := choose_pred_div_choose_eq (by omega : 1 ≤ dl.1 + 1 - (maxGap σ hs).1)
          (by omega : dl.1 + 1 - (maxGap σ hs).1 ≤ dl.1 + 1 - cl.1)
        rwa [show dl.1 + 1 - cl.1 - 1 = dl.1 - cl.1 by omega,
          show dl.1 + 1 - (maxGap σ hs).1 - 1 = dl.1 - (maxGap σ hs).1 by omega] at hrat
      have hN_ne : ((dl.1 + 1 - cl.1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hnum : ((σ.card : ℝ) - (oneIdx σ (tPrimeLast σ hs htk) : ℝ) - 1) +
          ((dl.1 + 1 - (maxGap σ hs).1 : ℕ) : ℝ) = ((dl.1 + 1 - cl.1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : (maxGap σ hs).1 ≤ dl.1 + 1), Nat.cast_sub (by omega : cl.1 ≤
          dl.1 + 1), maxGap_val, Nat.cast_sub hs.card_pos, Nat.cast_add, Nat.cast_one, ← hcl_val]
        ring
      rw [hz3_col, hz4_col]
      exact le_of_eq <| by rw [add_zero, zero_add, ← add_div, hnum, div_self hN_ne]
    · have hdl_lt_e : dl < e := not_le.mp he_le_dl
      let b0 := σ.orderEmbOfFin rfl (maxGap σ hs)
      have hfilt : (Finset.univ.filter fun C ↦
            IsSquarefreeBorelMove C (tailInterval σ (maxGap σ hs)) ∧
              Disjoint (Finset.Iio cl) C ∧ Finset.Ioc dl b0 ⊆ C ∧ e ∈ C) =
          Finset.univ.filter fun C ↦ IsSquarefreeBorelMove C (tailInterval σ (maxGap σ hs)) ∧
            Disjoint (Finset.Iio cl) C ∧ Finset.Ioc dl b0 ⊆ C := by
        ext C; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2.1⟩,
          fun h ↦ ⟨h.1, h.2.1, h.2.2, h.2.2 (Finset.mem_Ioc.mpr ⟨hdl_lt_e, he_le_b0⟩)⟩⟩
      rw [zBorelFam_col_zero σ _ cl dl w3 (Or.inr hdl_lt_e),
        zBorelFam_sum_filter_eq σ _ cl dl w4 (e ∈ ·) hz4_supp, hfilt,
        card_filter_borelMove_tailInterval σ _ hcl_le_dl hdl_le_b0 (by omega)]
      dsimp only [w4]
      rw [mul_one_div_cancel (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne')]; norm_num
  rw [← hz_sum]
  exact le_waldschmidtConstant_of_dual (isSquarefreeMonomialIdeal_sfPrincipalBorelIdeal K σ)
    (sfPrincipalBorelIdeal_ne_bot K σ) (sfPrincipalBorelIdeal_ne_top K hs)
    hz_nonneg hz_supp hz_col

end LowerBoundProof

/-! ### 3. Concrete examples of Sections 2–3 (`sfBorel.tex:163-165, 180-182, 211-213, 258-269`) -/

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

/-- **Section 2 Example (`sfBorel.tex:163-165`)**:
for `m = x_2 x_3 x_6 x_8 x_9 x_{13}` in `K[x_1, ..., x_{15}]`, `T(m) = (2, 3, 5, 6)` and
`IT(m) = (3, 6, 9, 13)`. -/
theorem example_gapTuple_fin15 :
    let σ : Finset (Fin 15) := {1, 2, 5, 7, 8, 12}
    (gapList σ).map (fun j ↦ j.1 + 1) = [2, 3, 5, 6] ∧
      (gapList σ).map (oneIdx σ) = [3, 6, 9, 13] := by
  intro σ; let L : List (Fin 15) := [1, 2, 5, 7, 8, 12]
  have hL : L.Pairwise (· < ·) := by decide
  have hσ : σ = L.toFinset := by decide
  have hcard : σ.card = 6 := by rw [hσ, List.toFinset_card_of_nodup hL.nodup]; rfl
  have hemb := orderEmbOfFin_toFinset_of_pairwise L hL hσ
  let G : List (Fin σ.card) := [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩]
  have hgap : gapIndices σ = G.toFinset := by
    ext ⟨jv, hjv⟩; rw [mem_gapIndices_iff, isGapIndex_iff_oneIdx]
    have hj6 : jv < 6 := hcard ▸ hjv
    interval_cases jv <;> simp [G, Fin.ext_iff, oneIdx_def, hemb, L, hcard]
  rw [gapList_def, hgap, sort_toFinset_of_pairwise G (by simp [G, List.pairwise_cons])]
  exact ⟨rfl, by simp [G, oneIdx_def, hemb, L]⟩

/-- **Section 2 Example (`sfBorel.tex:180-182`)**:
for `n ≥ 5` and `m = x_2 x_{n-1} x_n`, `T(m) = (1, 3)`, `IT(m) = (2, n)`, and
`sfBorel(m)` has `2 * n - 2` minimal primes. -/
theorem example_deg3_minimalPrimes {K : Type*} [Field K] {n : ℕ} (hn : 5 ≤ n) :
    let σ : Finset (Fin n) := {⟨1, by omega⟩, ⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩}
    (gapList σ).map (fun j ↦ j.1 + 1) = [1, 3] ∧ (gapList σ).map (oneIdx σ) = [2, n] ∧
      (minimalPrimeFinsets (sfPrincipalBorelIdeal K σ)).card = 2 * n - 2 := by
  intro σ
  let a1 : Fin n := ⟨1, by omega⟩; let an2 : Fin n := ⟨n - 2, by omega⟩
  let an1 : Fin n := ⟨n - 1, by omega⟩; let L : List (Fin n) := [a1, an2, an1]
  have hL : L.Pairwise (· < ·) := List.isChain_iff_pairwise.mp <|
    .cons_cons (Fin.lt_def.mpr (by simp [a1, an2]; omega)) <|
      .cons_cons (Fin.lt_def.mpr (by simp [an2, an1]; omega)) (.singleton _)
  have hσ : σ = L.toFinset := by ext x; simp [σ, L, a1, an2, an1]
  have hcard : σ.card = 3 := by rw [hσ, List.toFinset_card_of_nodup hL.nodup]; rfl
  let g0 : Fin σ.card := ⟨0, by omega⟩; let g1 : Fin σ.card := ⟨1, by omega⟩
  let g2 : Fin σ.card := ⟨2, by omega⟩; let G : List (Fin σ.card) := [g0, g2]
  have hemb := orderEmbOfFin_toFinset_of_pairwise L hL hσ
  have he0 : σ.orderEmbOfFin rfl g0 = a1 := hemb g0
  have he2 : σ.orderEmbOfFin rfl g2 = an1 := hemb g2
  have ho0 : oneIdx σ g0 = 2 := by rw [oneIdx_def, he0]
  have ho1 : oneIdx σ g1 = n - 1 := by rw [oneIdx_def, hemb]; simp [L, an2, g1]; omega
  have ho2 : oneIdx σ g2 = n := by rw [oneIdx_def, he2]; simp [an1]; omega
  have hgap : gapIndices σ = G.toFinset := by
    ext ⟨jv, hjv⟩; rw [mem_gapIndices_iff, isGapIndex_iff_oneIdx]
    have hj3 : jv < 3 := hcard ▸ hjv; interval_cases jv
    · exact ⟨fun _ ↦ by simp [G, g0, Fin.ext_iff], fun _ ↦ Or.inr ⟨by dsimp [g0]; omega,
        by change oneIdx σ g0 + 1 < oneIdx σ g1; rw [ho0, ho1]; omega⟩⟩
    · refine ⟨fun h ↦ ?_, fun h ↦ by simp [G, g0, g2, Fin.ext_iff] at h⟩
      rcases h with h | ⟨_, h⟩ <;> [ (dsimp only at h; omega);
        (change oneIdx σ g1 + 1 < oneIdx σ g2 at h; rw [ho1, ho2] at h; omega) ]
    · exact ⟨fun _ ↦ by simp [G, g2, Fin.ext_iff], fun _ ↦ Or.inl (by dsimp [g2]; omega)⟩
  have hgapList : gapList σ = G := by
    rw [gapList_def, hgap]
    exact sort_toFinset_of_pairwise G (List.pairwise_pair.mpr (Fin.lt_def.mpr (by simp [g0, g2])))
  refine ⟨by rw [hgapList]; rfl, by rw [hgapList]; simp [G, ho0, ho2], ?_⟩
  let p0 : Fin n := ⟨0, by omega⟩; let p1 : Fin n := ⟨1, by omega⟩
  have hp01 : p0 ≠ p1 := by simp [p0, p1, Fin.ext_iff]
  have hIic0 : Finset.Iic (σ.orderEmbOfFin rfl g0) = ({p0, p1} : Finset (Fin n)) := by
    ext x; simp only [Finset.mem_Iic, he0, Finset.mem_insert, Finset.mem_singleton,
      Fin.ext_iff, Fin.le_def, a1, p0, p1]; omega
  have htail0 : tailInterval σ g0 = ({p0, p1} : Finset (Fin n)) := by
    ext x; rw [mem_tailInterval]; exact ⟨fun h ↦ hIic0 ▸ Finset.mem_Iic.mpr h.2,
      fun h ↦ ⟨Nat.zero_le _, Finset.mem_Iic.mp (hIic0 ▸ h)⟩⟩
  have htail12 : ∀ r : Fin σ.card, r.1 = 1 ∨ r.1 = 2 → (tailInterval σ r).card = n - 2 := by
    rintro r (hr | hr)
    · obtain rfl : r = g1 := Fin.ext hr; rw [card_tailInterval_eq_oneIdx, ho1]; simp [g1]; omega
    · obtain rfl : r = g2 := Fin.ext hr; rw [card_tailInterval_eq_oneIdx, ho2]; simp [g2]; omega
  have hsd : ∀ A : Finset (Fin n), (Finset.univ \ A).card = n - A.card := fun A ↦ by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  let S : Finset (Finset (Fin n)) := Finset.powersetCard 2 (Finset.univ : Finset (Fin n)) \
    Finset.powersetCard 2 (Finset.univ \ ({p0, p1} : Finset (Fin n)))
  have hmin_eq : minimalPrimeFinsets (sfPrincipalBorelIdeal K σ) =
      insert ({p0, p1} : Finset (Fin n)) (S.image (Finset.univ \ ·)) := by
    ext C; simp only [Finset.mem_insert, Finset.mem_image]; constructor
    · intro hC
      obtain ⟨C', hCeq, ⟨r, τ, hmove, hτC'⟩, hmin⟩ :=
        (mem_minimalPrimes_sfPrincipalBorelIdeal_iff σ _).mp (mem_minimalPrimeFinsets_iff.mp hC)
      obtain ⟨_, _, huniq⟩ := (isSquarefreeMonomialIdeal_sfPrincipalBorelIdeal K σ
        ).existsUnique_coordVarIdeal_of_mem_minimalPrimes (mem_minimalPrimeFinsets_iff.mp hC)
      obtain rfl : C = C' := (huniq C rfl).trans (huniq C' hCeq).symm
      obtain rfl : C = τ :=
        Finset.Subset.antisymm (hmin ⟨r, τ, hmove, Finset.Subset.rfl⟩ hτC') hτC'
      rcases (by omega : r.1 = 0 ∨ (r.1 = 1 ∨ r.1 = 2)) with hr0 | hr12
      · left; obtain rfl : r = g0 := Fin.ext hr0
        exact Finset.eq_of_subset_of_card_le
          (fun _ hx ↦ hIic0 ▸ Finset.mem_Iic.mpr (mem_borelMove_tailInterval_le hmove hx))
          (by rw [hmove.card_eq, htail0])
      · right; have hC_card : C.card = n - 2 := hmove.card_eq.trans (htail12 r hr12)
        have hnot_sub : ¬ ({p0, p1} : Finset (Fin n)) ⊆ C := fun hsub ↦ by
          have := (Finset.card_le_card (hmin ⟨g0, {p0, p1}, htail0 ▸
            IsSquarefreeBorelMove.refl _, Finset.Subset.rfl⟩ hsub)).trans
            (Finset.card_pair hp01).le; omega
        refine ⟨Finset.univ \ C, Finset.mem_sdiff.mpr ⟨Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, by rw [hsd, hC_card]; omega⟩, fun h ↦ hnot_sub fun x hx ↦
            by_contra fun hxC ↦ (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp h).1
              (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxC⟩))).2 hx⟩, by simp⟩
    · rintro (rfl | ⟨p, hpS, rfl⟩)
      · rw [← htail0]; exact mem_minimalPrimeFinsets_iff.mpr <|
          coordVarIdeal_tailInterval_mem_minimalPrimes_of_isGapIndex σ
            ((mem_gapIndices_iff σ g0).mp (by rw [hgap]; simp [G]))
      · rw [Finset.mem_sdiff, Finset.mem_powersetCard, Finset.mem_powersetCard] at hpS
        obtain ⟨v, hv_p, hv_01⟩ : ∃ v ∈ p, v ∈ ({p0, p1} : Finset (Fin n)) := by
          by_contra! hnone
          exact hpS.2 ⟨fun x hx ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnone x hx⟩, hpS.1.2⟩
        have hcomp_card : (Finset.univ \ p).card = n - 2 := by rw [hsd, hpS.1.2]
        have hmove : IsSquarefreeBorelMove (Finset.univ \ p) (tailInterval σ g2) := by
          rw [tailInterval_def, he2, isSquarefreeBorelMove_Icc_iff (Fin.le_def.mpr
            (by simp [g2, an1]; omega))]
          exact ⟨by rw [hcomp_card]; simp [g2, an1]; omega,
            fun x _ ↦ Fin.le_def.mpr (by simp [an1]; have := x.2; omega)⟩
        refine mem_minimalPrimeFinsets_sfPrincipalBorelIdeal_of_lt_card σ
          ((mem_gapIndices_iff σ g2).mp (by rw [hgap]; simp [G])) hmove fun q hq hqg2 ↦ ?_
        obtain rfl : q = g0 := by rw [hgap] at hq; simpa [G, hqg2.ne] using hq
        rw [hIic0, htail0]; exact Finset.card_lt_card (Finset.ssubset_iff_of_subset
          Finset.inter_subset_right |>.mpr ⟨v, hv_01, fun hvi ↦
            (Finset.mem_sdiff.mp (Finset.mem_inter.mp hvi).1).2 hv_p⟩)
  have hnot_mem : ({p0, p1} : Finset (Fin n)) ∉ S.image (Finset.univ \ ·) := by
    rintro hmem; obtain ⟨p, hpS, hp_eq⟩ := Finset.mem_image.mp hmem
    have hl := congrArg Finset.card hp_eq
    rw [hsd, (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp hpS).1).2,
      Finset.card_pair hp01] at hl; omega
  have hS_card : S.card = 2 * n - 3 := by
    rw [Finset.card_sdiff_of_subset (Finset.powersetCard_mono Finset.sdiff_subset),
      Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      hsd, Finset.card_pair hp01]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [show 5 + m - 2 = m + 3 by omega, show 5 + m = m + 5 by omega, Nat.choose_succ_succ
      (m + 4) 1, Nat.choose_succ_succ (m + 3) 1]
    simp only [Nat.choose_one_right, show Nat.succ 1 = 2 from rfl]; omega
  rw [hmin_eq, Finset.card_insert_of_notMem hnot_mem, Finset.card_image_of_injOn
    (fun _ _ _ _ heq ↦ by simpa using congrArg (fun T : Finset (Fin n) ↦ Finset.univ \ T) heq),
    hS_card]; omega

/-- **Section 3 Example (`sfBorel.tex:211-213`)**:
for `m = x_2 x_4 x_6 x_8 x_9 x_{10} x_{11} x_{12} x_{15}`, `T(m) = (1, 2, 3, 8, 9)`,
`T'(m) = (1, 3)`, and `t_l = 8`. -/
theorem example_tPrime_fin15 :
    let σ : Finset (Fin 15) := {1, 3, 5, 7, 8, 9, 10, 11, 14}
    ∃ (hs : σ.Nonempty) (htk : oneIdx σ (minGap σ hs) < σ.card),
      (gapList σ).map (fun j ↦ j.1 + 1) = [1, 2, 3, 8, 9] ∧
        (tPrimeList σ).map (fun j ↦ j.1 + 1) = [1, 3] ∧
        (cutoffGapIndex σ hs htk).1 + 1 = 8 := by
  intro σ; have hs : σ.Nonempty := ⟨1, by decide⟩
  let L : List (Fin 15) := [1, 3, 5, 7, 8, 9, 10, 11, 14]
  have hL : L.Pairwise (· < ·) := by decide
  have hσ : σ = L.toFinset := by decide
  have hcard : σ.card = 9 := by rw [hσ, List.toFinset_card_of_nodup hL.nodup]; rfl
  have hemb := orderEmbOfFin_toFinset_of_pairwise L hL hσ
  let g0 : Fin σ.card := ⟨0, by omega⟩; let g1 : Fin σ.card := ⟨1, by omega⟩
  let g2 : Fin σ.card := ⟨2, by omega⟩; let g7 : Fin σ.card := ⟨7, by omega⟩
  let g8 : Fin σ.card := ⟨8, by omega⟩; let G : List (Fin σ.card) := [g0, g1, g2, g7, g8]
  have ho : oneIdx σ g0 = 2 ∧ oneIdx σ g1 = 4 ∧ oneIdx σ g2 = 6 ∧ oneIdx σ g7 = 12 ∧
      oneIdx σ g8 = 15 := by simp [oneIdx_def, hemb, L, g0, g1, g2, g7, g8]
  have hgap : gapIndices σ = G.toFinset := by
    ext ⟨jv, hjv⟩; rw [mem_gapIndices_iff, isGapIndex_iff_oneIdx]
    have hj9 : jv < 9 := hcard ▸ hjv
    interval_cases jv <;> simp [G, g0, g1, g2, g7, g8, Fin.ext_iff, oneIdx_def, hemb, L, hcard]
  have hG_cases : ∀ q ∈ gapIndices σ, q = g0 ∨ q = g1 ∨ q = g2 ∨ q = g7 ∨ q = g8 := fun q hq ↦ by
    rw [hgap] at hq; simpa [G] using hq
  have hminGap : minGap σ hs = g0 :=
    le_antisymm (minGap_le σ hs (by rw [hgap]; simp [G])) (Fin.le_def.mpr (Nat.zero_le _))
  have htk : oneIdx σ (minGap σ hs) < σ.card := by rw [hminGap, hcard, ho.1]; decide
  have htp_eq : tPrimeList σ = [g0, g2] := by
    have hhead := (tPrimeList_head hs htk).trans hminGap; have hch := tPrimeList_chain σ
    cases htp : tPrimeList σ with
    | nil => exact absurd htp (tPrimeList_nonempty hs htk)
    | cons a l =>
      have ha : a = g0 := by simpa [htp] using hhead
      rcases l with _ | ⟨b, t⟩
      · have hmax := tPrimeLast_maximal σ hs htk g2 (by rw [hgap]; simp [G])
          (by rw [tPrimeLast_def]; simp [htp, ha, ho.1, g2])
        rw [ho.2.2.1, hcard] at hmax; omega
      · rw [htp, ha] at hch; have hb1 := (List.isChain_cons_cons.mp hch).1
        have hb : b = g2 := le_antisymm
          (hb1.2.2.2 g2 (by rw [hgap]; simp [G]) (by simp [ho.1, g2])
            (by rw [ho.2.2.1, hcard]; omega))
          (Fin.le_def.mpr (by have := hb1.1; rw [ho.1] at this; dsimp [g2]; omega))
        rcases t with _ | ⟨c, u⟩
        · rw [ha, hb]
        · have hc := (List.isChain_cons_cons.mp (hb ▸ (List.isChain_cons_cons.mp hch).2)).1
          rcases hG_cases _ hc.2.1 with h | h | h | h | h <;> rw [h] at hc <;>
            simp [g0, g1, g2, ho.2.2.1, ho.2.2.2.1, ho.2.2.2.2, hcard] at hc
  have hlast_g2 : tPrimeLast σ hs htk = g2 := by rw [tPrimeLast_def]; simp [htp_eq]
  have hspec := cutoffGapIndex_spec σ hs htk
  have htl7 : cutoffGapIndex σ hs htk = g7 := by
    have hge := hspec.2.1; rw [hlast_g2, ho.2.2.1] at hge
    refine le_antisymm (not_lt.mp fun hlt ↦ ?_) ?_
    · have hlt' := hspec.2.2.2 g7 (by rw [hgap]; simp [G]) hlt
      rw [hlast_g2, ho.2.2.1] at hlt'; simp [g7] at hlt'
    · rcases hG_cases _ ((mem_gapIndices_iff σ _).mpr hspec.1) with h | h | h | h | h <;>
        first | (rw [h] at hge; simp [g0, g1, g2] at hge; done) | exact h.symm.le |
          exact h ▸ Fin.le_def.mpr (by simp [g7, g8])
  refine ⟨hs, htk, ?_, by rw [htp_eq]; rfl, by rw [htl7]⟩
  rw [gapList_def, hgap, sort_toFinset_of_pairwise G
    (by simp [G, List.pairwise_cons, g0, g1, g2, g7, g8])]; rfl

/-- **Section 3 Example (`exm: Lower bound is attained for infinitely`, `sfBorel.tex:258-269`)**:
for `m = x_2 x_5 x_7 x_{i_4} x_{i_5} x_{i_6}` with `i_4 ≥ 9` (`8 ≤ a₄.1`),
`waldschmidtConstant (sfPrincipalBorelIdeal K σ) = 13 / 5`. -/
theorem example_lowerBound_attained_family {K : Type*} [Field K] {n : ℕ}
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
  have ho : oneIdx σ g0 = 2 ∧ oneIdx σ g1 = 5 ∧ oneIdx σ g2 = 7 ∧ oneIdx σ g3 = a₄.1 + 1 :=
    by simp [oneIdx_def, hemb, L, g0, g1, g2, g3, b1, b4, b6]
  have hg0_gap : IsGapIndex σ g0 := (isGapIndex_iff_oneIdx σ g0).mpr <| Or.inr
    ⟨by dsimp [g0]; omega, by change oneIdx σ g0 + 1 < oneIdx σ g1; rw [ho.1, ho.2.1]; decide⟩
  have hg2_gap : IsGapIndex σ g2 := (isGapIndex_iff_oneIdx σ g2).mpr <| Or.inr
    ⟨by dsimp [g2]; omega, by
      change oneIdx σ g2 + 1 < oneIdx σ g3; rw [ho.2.2.1, ho.2.2.2]; omega⟩
  have hminGap : minGap σ hs = g0 := le_antisymm
    (minGap_le σ hs ((mem_gapIndices_iff σ g0).mpr hg0_gap)) (Fin.le_def.mpr (Nat.zero_le _))
  have htk : oneIdx σ (minGap σ hs) < σ.card := by rw [hminGap, hcard, ho.1]; decide
  have htp_eq : tPrimeList σ = [g0] := by
    have hhead := (tPrimeList_head hs htk).trans hminGap; have hch := tPrimeList_chain σ
    cases htp : tPrimeList σ with
    | nil => exact absurd htp (tPrimeList_nonempty hs htk)
    | cons a l =>
      have ha : a = g0 := by simpa [htp] using hhead
      rcases l with _ | ⟨b, t⟩
      · exact congrArg ([·]) ha
      · rw [htp, ha] at hch; have h1 := (List.isChain_cons_cons.mp hch).1
        have hmono := (strictMono_oneIdx σ).monotone (Fin.le_def.mpr (by
          have := h1.1; rw [ho.1] at this; dsimp [g2]; omega) : g2 ≤ b)
        have hle5 := h1.2.2.1.trans (by rw [hcard]); rw [ho.2.2.1] at hmono; omega
  have hlast : tPrimeLast σ hs htk = g0 := by rw [tPrimeLast_def]; simp [htp_eq]
  have htl : cutoffGapIndex σ hs htk = g2 := by
    have hspec := cutoffGapIndex_spec σ hs htk
    refine le_antisymm (not_lt.mp fun hlt ↦ ?_) (Fin.le_def.mpr (by
      have h := hspec.2.1; rw [hlast, ho.1] at h; dsimp [g2]; omega))
    have hlt_spec := hspec.2.2.2 g2 ((mem_gapIndices_iff σ g2).mpr hg2_gap) hlt
    rw [hlast, ho.1] at hlt_spec; dsimp [g2] at hlt_spec; omega
  have hlower : (13 / 5 : ℝ) ≤ waldschmidtConstant (sfPrincipalBorelIdeal K σ) := by
    have hlb := lowerBound_waldschmidtConstant (K := K) σ hs htk
    have hempty : IsEmpty (Fin ((tPrimeList σ).length - 1)) := ⟨fun j ↦ by
      have := j.2; have h := congrArg List.length htp_eq; simp at h; omega⟩
    rw [lowerBoundExpr_def, Fintype.sum_empty, hlast, htl, hminGap, hcard,
      show (tailInterval σ g0).card = 2 from by rw [card_tailInterval_eq_oneIdx, ho.1]; rfl,
      show (tailInterval σ g2).card = 5 from by rw [card_tailInterval_eq_oneIdx, ho.2.2.1]; rfl,
      ho.1] at hlb; linarith
  have hupper : waldschmidtConstant (sfPrincipalBorelIdeal K σ) ≤ 13 / 5 := by
    let y : Fin n → ℝ := fun v ↦ if v.1 < 2 then 1 / 2 else if v.1 < 10 then 1 / 5 else 0
    have hy0 : ∀ v, 0 ≤ y v := fun v ↦ by dsimp only [y]; split_ifs <;> norm_num
    have hy_anti : ∀ a b : Fin n, a ≤ b → y b ≤ y a := fun a b hab ↦ by
      have hab' : a.1 ≤ b.1 := hab; dsimp only [y]; split_ifs <;> norm_num <;> omega
    have h1 : ∀ r : Fin σ.card, 1 ≤ ∑ v ∈ tailInterval σ r, y v := fun r ↦ by
      rcases r with ⟨rv, hrv⟩; have hrv6 : rv < 6 := hcard ▸ hrv
      rcases Nat.lt_trichotomy rv 1 with hr0 | hr1 | hr2
      · obtain rfl : rv = 0 := by omega
        have hm0 : (⟨0, by omega⟩ : Fin n) ∈ tailInterval σ ⟨0, hrv⟩ :=
          by rw [mem_tailInterval, hemb]; exact ⟨Nat.zero_le _, Fin.le_def.mpr (by simp [L, b1])⟩
        have hm1 : (⟨1, by omega⟩ : Fin n) ∈ tailInterval σ ⟨0, hrv⟩ :=
          by rw [mem_tailInterval, hemb]; exact ⟨by simp, Fin.le_def.mpr (by simp [L, b1])⟩
        have hle := Finset.add_le_sum (fun v _ ↦ hy0 v) hm0 hm1 (by simp [Fin.ext_iff])
        have h01 : y ⟨0, by omega⟩ = 1 / 2 ∧ y ⟨1, by omega⟩ = 1 / 2 := by simp [y]
        linarith
      · subst hr1
        let S14 : Finset (Fin n) := {⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩}
        have hsub : S14 ⊆ tailInterval σ ⟨1, hrv⟩ := fun v hv ↦ by
          rw [mem_tailInterval, hemb]
          simp only [S14, Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl | rfl <;>
            exact ⟨by dsimp; omega, Fin.le_def.mpr (by simp [L, b4])⟩
        have hS14 : ∑ v ∈ S14, y v = 11 / 10 := by
          simp [S14, y, Finset.sum_insert, Fin.ext_iff]; norm_num
        linarith [hS14 ▸ Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ hy0 _]
      · have hrm : rv + 4 ≤ (σ.orderEmbOfFin rfl ⟨rv, hrv⟩).1 := by
          rw [hemb]; interval_cases rv <;>
            simp only [L, b6, List.getElem_cons_succ, List.getElem_cons_zero, Nat.reduceAdd] <;>
            (have : a₄.1 < a₅.1 := ha₄₅; have : a₅.1 < a₆.1 := ha₅₆; omega)
        have hrb : rv + 4 < n := hrm.trans_lt (σ.orderEmbOfFin rfl ⟨rv, hrv⟩).2
        have hsc : ∑ v ∈ Finset.Icc (⟨rv, by omega⟩ : Fin n) ⟨rv + 4, hrb⟩, y v = 1 := by
          rw [Finset.sum_congr rfl fun v hv ↦ show y v = 1 / 5 from by
              rw [Finset.mem_Icc, Fin.le_def, Fin.le_def] at hv
              change rv ≤ v.1 ∧ v.1 ≤ rv + 4 at hv; dsimp only [y]
              split_ifs <;> [omega; rfl; omega],
            Finset.sum_const, Fin.card_Icc, nsmul_eq_mul, show (⟨rv + 4, hrb⟩ : Fin n).1 + 1 -
              (⟨rv, by omega⟩ : Fin n).1 = 5 by dsimp; omega]; norm_num
        exact hsc ▸ Finset.sum_le_sum_of_subset_of_nonneg (fun v hv ↦ by
          rw [Finset.mem_Icc] at hv; have hv1 : rv ≤ v.1 := hv.1
          have hv2 : v.1 ≤ rv + 4 := hv.2; rw [mem_tailInterval]
          exact ⟨hv1, Fin.le_def.mpr (hv2.trans hrm)⟩) fun _ _ _ ↦ hy0 _
    have hflt : ∀ k (hk : k < n),
        (Finset.univ.filter fun v : Fin n ↦ v.1 < k) = Finset.Iio ⟨k, hk⟩ :=
      fun k hk ↦ by ext v; simp [Finset.mem_Iio, Fin.lt_def]
    have hsum_y : ∑ v : Fin n, y v = 13 / 5 := by
      simp_rw [show ∀ v : Fin n, y v = (if v.1 < 2 then (3 / 10 : ℝ) else 0) +
          (if v.1 < 10 then (1 / 5 : ℝ) else 0) from fun v ↦ by
            dsimp only [y]; split_ifs <;> norm_num; omega, Finset.sum_add_distrib,
        Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
        hflt 2 (by omega), hflt 10 (by omega), Fin.card_Iio]; norm_num
    exact (waldschmidtConstant_le_of_submatrix_primal hs y hy0 h1
      (fun a b hab _ ↦ hy_anti a b hab) (fun v hv _ ↦ hy_anti _ v (Fin.le_def.mpr (by
        have hcv : σ.card ≤ v.1 := hv; rw [hcard] at hcv; simp; omega)))).trans_eq hsum_y
  exact le_antisymm hupper hlower

end Examples

end Papers.arxiv_2609_32524
end
