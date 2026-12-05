module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brieuc Le roux Tardif, "Price Information
   Is Not Enough: Ordering and Decision Rules in Storage Bidding", arXiv:2608.08377 (v1),
   https://arxiv.org/abs/2608.08377. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_08377.OrdinalSufficiency
public import Papers.arxiv_2608_08377.RankScore

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Extreme-Swap Destruction, `[0, 100]` Ordinal Bidder, and Physical SoC Non-Ordinality

Formalization of the Section VI.E ordinal-mechanism experiments and Section IV.C / Conclusion
intra-day SoC-binding counterexample of Brieuc Le Roux-Tardif, *Price Information Is Not Enough:
Ordering and Decision Rules in Storage Bidding* (`arXiv:2608.08377v1`), under standard Lean
axioms.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators Matrix

namespace Papers.arxiv_2608_08377

/-! ### Section VI.E: Canonical extreme-swap operator `swapExtreme` -/

section SwapExtreme

variable {n : ℕ}

/-- Canonical extreme-swap operator exchanging the cheapest and dearest interval coordinates of a
price vector $p : \mathrm{Fin}\,n \to \mathbb{R}$ while keeping all other coordinates exact
(Section VI.E). -/
noncomputable def swapExtreme (p : Fin n → ℝ) : Fin n → ℝ :=
  if h : 0 < n then p ∘ Equiv.swap (Tuple.sort p ⟨0, h⟩) (Tuple.sortDesc p ⟨0, h⟩) else p

/-- Definitional unfolding of `swapExtreme`. -/
theorem swapExtreme_def (p : Fin n → ℝ) :
    swapExtreme p =
      if h : 0 < n then p ∘ Equiv.swap (Tuple.sort p ⟨0, h⟩) (Tuple.sortDesc p ⟨0, h⟩)
      else p := by
  rfl

/-- Coordinatewise evaluation of `swapExtreme` for positive horizon `0 < n`. -/
@[simp, grind =]
theorem swapExtreme_apply (h : 0 < n) (p : Fin n → ℝ) (t : Fin n) :
    swapExtreme p t = p (Equiv.swap (Tuple.sort p ⟨0, h⟩) (Tuple.sortDesc p ⟨0, h⟩) t) := by
  simp [swapExtreme_def, h]

/-- Coordinatewise evaluation of `swapExtreme` on `Fin 0`. -/
@[simp]
theorem swapExtreme_fin_zero (p : Fin 0 → ℝ) : swapExtreme p = p := by simp [swapExtreme_def]

private lemma tupleSort_zero_eq_of_unique {p : Fin n → ℝ} {iMin : Fin n}
    (h : ∀ j, j ≠ iMin → p iMin < p j) : Tuple.sort p ⟨0, iMin.pos⟩ = iMin := by
  by_contra hne
  have hle : p (Tuple.sort p ⟨0, iMin.pos⟩) ≤ p (Tuple.sort p ((Tuple.sort p).symm iMin)) :=
    Tuple.monotone_sort p (Fin.mk_le_mk.mpr (Nat.zero_le _))
  rw [Equiv.apply_symm_apply] at hle
  exact absurd (h _ hne) (not_lt.mpr hle)

private lemma tupleSortDesc_zero_eq_of_unique {p : Fin n → ℝ} {iMax : Fin n}
    (h : ∀ j, j ≠ iMax → p j < p iMax) : Tuple.sortDesc p ⟨0, iMax.pos⟩ = iMax := by
  by_contra hne
  have hle : p (Tuple.sortDesc p ((Tuple.sortDesc p).symm iMax)) ≤
      p (Tuple.sortDesc p ⟨0, iMax.pos⟩) :=
    Tuple.antitone_sortDesc p (Fin.mk_le_mk.mpr (Nat.zero_le _))
  rw [Equiv.apply_symm_apply] at hle
  exact absurd (h _ hne) (not_lt.mpr hle)

/-- When `iMin` is the strict global minimum and `iMax` is the strict global maximum of `p`,
`swapExtreme p` equals `p ∘ Equiv.swap iMin iMax`. -/
theorem swapExtreme_eq_comp_swap_of_unique {p : Fin n → ℝ} {iMin iMax : Fin n}
    (hMin : ∀ j : Fin n, j ≠ iMin → p iMin < p j)
    (hMax : ∀ j : Fin n, j ≠ iMax → p j < p iMax) :
    swapExtreme p = p ∘ Equiv.swap iMin iMax := by
  ext t; simp [swapExtreme_apply iMin.pos, tupleSort_zero_eq_of_unique hMin,
    tupleSortDesc_zero_eq_of_unique hMax]

/-- Explicit evaluation of `swapExtreme` on strictly increasing triples `![a, b, c]`. -/
theorem swapExtreme_fin3_of_lt {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    swapExtreme ![a, b, c] = ![c, b, a] := by
  rw [swapExtreme_eq_comp_swap_of_unique (iMin := 0) (iMax := 2)
    (fun j _ ↦ by fin_cases j <;> simp_all [hab.trans hbc])
    (fun j _ ↦ by fin_cases j <;> simp_all [hab.trans hbc])]
  ext t; fin_cases t <;> simp [Equiv.swap_apply_def]

private lemma swapExtreme_fin3_of_gt {a b c : ℝ} (hba : b < a) (hcb : c < b) :
    swapExtreme ![a, b, c] = ![c, b, a] := by
  rw [swapExtreme_eq_comp_swap_of_unique (iMin := 2) (iMax := 0)
    (fun j _ ↦ by fin_cases j <;> simp_all [hcb.trans hba])
    (fun j _ ↦ by fin_cases j <;> simp_all [hcb.trans hba])]
  ext t; fin_cases t <;> simp [Equiv.swap_apply_def]

private theorem measurableSet_perm_rel (π : Equiv.Perm (Fin n))
    {R : (Fin n → ℝ) → Fin n → Fin n → Prop}
    (hR : ∀ a b, a ≤ b → MeasurableSet {p : Fin n → ℝ | R p a b}) :
    MeasurableSet {p : Fin n → ℝ | (∀ a b, a ≤ b → R p a b) ∧
      (∀ a b, a ≤ b → p (π a) = p (π b) → π a ≤ π b)} := by
  simp only [Set.ofPred_and, Set.ofPred_forall]
  refine (MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun b ↦ ?_).inter
    (MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun b ↦ ?_)
  · by_cases hab : a ≤ b <;> [simpa [hab] using hR a b hab; simp [hab]]
  · by_cases h : a ≤ b ∧ ¬π a ≤ π b
    · have ha : Measurable (fun p : Fin n → ℝ ↦ p (π a)) := measurable_pi_apply (π a)
      have hb : Measurable (fun p : Fin n → ℝ ↦ p (π b)) := measurable_pi_apply (π b)
      have h1 := measurableSet_lt ha hb
      have h2 := measurableSet_lt hb ha
      convert h1.union h2 using 1; ext p; simp [h.1, h.2]
    · simp only [not_and_or, not_not] at h; rcases h with h | h <;> simp [h]

private theorem measurableSet_tupleSort_eq (τ : Equiv.Perm (Fin n)) :
    MeasurableSet {p : Fin n → ℝ | Tuple.sort p = τ} := by
  simpa only [eq_comm (a := Tuple.sort _), Tuple.eq_sort_iff, Monotone, _root_.IsStable,
    Function.comp_apply] using measurableSet_perm_rel τ (R := fun p a b ↦ p (τ a) ≤ p (τ b))
      fun a b _ ↦ measurableSet_le (measurable_pi_apply (τ a)) (measurable_pi_apply (τ b))

private theorem measurableSet_tupleSortDesc_eq (σ : Equiv.Perm (Fin n)) :
    MeasurableSet {p : Fin n → ℝ | Tuple.sortDesc p = σ} := by
  simpa only [eq_comm (a := Tuple.sortDesc _), Tuple.eq_sortDesc_iff, Antitone, _root_.IsStable,
    Function.comp_apply] using measurableSet_perm_rel σ (R := fun p a b ↦ p (σ b) ≤ p (σ a))
      fun a b _ ↦ measurableSet_le (measurable_pi_apply (σ b)) (measurable_pi_apply (σ a))

/-- Borel measurability of `swapExtreme` on `Fin n → ℝ`. -/
theorem measurable_swapExtreme {n : ℕ} : Measurable (swapExtreme (n := n)) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa [show swapExtreme (n := 0) = id from funext swapExtreme_fin_zero]
      using measurable_id
  · refine measurable_pi_iff.mpr fun t ↦ ?_
    rw [show (fun p : Fin n → ℝ ↦ swapExtreme p t) = fun p ↦ ∑ σ : Equiv.Perm (Fin n),
        ∑ τ : Equiv.Perm (Fin n),
          ({q | Tuple.sortDesc q = σ} ∩ {q | Tuple.sort q = τ}).indicator
            (fun q ↦ q (Equiv.swap (τ ⟨0, hn⟩) (σ ⟨0, hn⟩) t)) p by
      ext p; rw [swapExtreme_apply hn,
        Finset.sum_eq_single_of_mem (Tuple.sortDesc p) (Finset.mem_univ _)]
      · rw [Finset.sum_eq_single_of_mem (Tuple.sort p) (Finset.mem_univ _)]
        · simp [indicator_of_mem]
        · exact fun τ _ hτ ↦ by simp [indicator_of_notMem, hτ.symm]
      · exact fun σ _ hσ ↦ Finset.sum_eq_zero fun τ _ ↦ by simp [indicator_of_notMem, hσ.symm]]
    exact Finset.measurable_sum Finset.univ fun σ _ ↦ Finset.measurable_sum Finset.univ
      fun τ _ ↦ (measurable_pi_apply (Equiv.swap (τ ⟨0, hn⟩) (σ ⟨0, hn⟩) t)).indicator
        ((measurableSet_tupleSortDesc_eq σ).inter (measurableSet_tupleSort_eq τ))

end SwapExtreme

/-! ### Section VI.E: Extreme-swap revenue destruction on relaxed and physical assets -/

section ExtremeSwapWitnesses

private noncomputable abbrev X3Rel := relaxedStorageSet (n := 3) 1 1 (4 / 5) (16 / 25)
private noncomputable abbrev X3Phys := physicalStorageSet (n := 3) 1 1 2 1 (4 / 5) (16 / 25)
private noncomputable abbrev X3Excl :=
  physicalStorageSetWithExclusion (n := 3) 1 1 2 1 (4 / 5) (16 / 25)
private noncomputable abbrev x3Clim : Fin 3 → ℝ := ![-1, 0, 16 / 25]
private noncomputable abbrev x3Swap : Fin 3 → ℝ := ![16 / 25, 0, -1]
private lemma isCompact_X3Rel : IsCompact X3Rel :=
  isCompact_relaxedStorageSet 1 1 (4 / 5) (16 / 25)
private lemma isCompact_X3Phys : IsCompact X3Phys :=
  isCompact_physicalStorageSet 1 1 2 1 (4 / 5) (16 / 25)
private lemma isCompact_X3Excl : IsCompact X3Excl :=
  isCompact_physicalStorageSetWithExclusion 1 1 2 1 (4 / 5) (16 / 25)
private lemma X3Excl_nonempty : X3Excl.Nonempty :=
  physicalStorageSetWithExclusion_nonempty (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

private lemma optSchedule_eq_of_unique {n : ℕ} {Y : Set (Fin n → ℝ)} (hYc : IsCompact Y)
    {x : Fin n → ℝ} (hx : x ∈ Y) {q : Fin n → ℝ}
    (huniq : ∀ y ∈ Y, revenue x q ≤ revenue y q → y = x) : optSchedule Y q = x :=
  huniq _ (optSchedule_mem hYc ⟨x, hx⟩ q)
    ((revenue_le_supportFun hYc hx q).trans_eq (revenue_optSchedule hYc ⟨x, hx⟩ q).symm)

private lemma x3Clim_mem_X3Excl : x3Clim ∈ X3Excl := mem_physicalStorageSetWithExclusion_iff.mpr
  ⟨![1, 0, 0], ![0, 0, 16 / 25], by ext t; fin_cases t <;> norm_num [x3Clim],
    fun t ↦ by fin_cases t <;> norm_num, fun t ↦ by fin_cases t <;> norm_num,
    fun t ↦ by fin_cases t <;> simp, fun k ↦ by
      fin_cases k <;> simp [socTrajectory_apply, Fin.sum_univ_three] <;> norm_num,
    by norm_num [Fin.sum_univ_three],
    by rw [socTrajectory_last, Fin.sum_univ_three]; simp; norm_num⟩

private lemma x3Swap_mem_X3Excl : x3Swap ∈ X3Excl := mem_physicalStorageSetWithExclusion_iff.mpr
  ⟨![0, 0, 1], ![16 / 25, 0, 0], by ext t; fin_cases t <;> norm_num [x3Swap],
    fun t ↦ by fin_cases t <;> norm_num, fun t ↦ by fin_cases t <;> norm_num,
    fun t ↦ by fin_cases t <;> simp, fun k ↦ by
      fin_cases k <;> simp [socTrajectory_apply, Fin.sum_univ_three] <;> norm_num,
    by norm_num [Fin.sum_univ_three],
    by rw [socTrajectory_last, Fin.sum_univ_three]; simp; norm_num⟩

private lemma X3Rel_clim_gap (p : Fin 3 → ℝ) {x : Fin 3 → ℝ} (hx : x ∈ X3Rel) :
    ∃ c d : Fin 3 → ℝ, x = d - c ∧ (∀ t, 0 ≤ c t) ∧ (∀ t, 0 ≤ d t) ∧
      d 0 + d 1 + d 2 ≤ 16 / 25 ∧ c 0 = (25 / 16 : ℝ) * (d 0 + d 1 + d 2) - c 1 - c 2 ∧
      revenue x3Clim p - revenue x p =
        (p 2 - (25 / 16 : ℝ) * p 0) * ((16 / 25 : ℝ) - (d 0 + d 1 + d 2)) +
        (p 2 - p 0) * d 0 + (p 2 - p 1) * d 1 + (p 1 - p 0) * c 1 + (p 2 - p 0) * c 2 := by
  rcases mem_relaxedStorageSet_iff.mp hx with ⟨c, d, rfl, hc, hd, hdB, hbal⟩
  simp only [Fin.sum_univ_three] at hdB hbal
  have hc0 : c 0 = (25 / 16 : ℝ) * (d 0 + d 1 + d 2) - c 1 - c 2 := by linarith
  refine ⟨c, d, rfl, fun t ↦ (hc t).1, fun t ↦ (hd t).1, hdB, hc0, ?_⟩
  rw [revenue_eq_sum, revenue_eq_sum]; simp only [Fin.sum_univ_three, x3Clim, Pi.sub_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]; rw [hc0]; ring

private lemma supportFun_X3Excl_eq_clim (p : Fin 3 → ℝ)
    (hp01 : p 0 ≤ p 1) (hp12 : p 1 ≤ p 2) (hprof : (25 / 16 : ℝ) * p 0 ≤ p 2) :
    supportFun X3Excl p = revenue x3Clim p :=
  le_antisymm (by
    rw [supportFun_le_iff isCompact_X3Excl X3Excl_nonempty]; intro x hx
    obtain ⟨c, d, _, hc, hd, _, _, _⟩ := X3Rel_clim_gap p
      (physicalStorageSetWithExclusion_subset_relaxedStorageSet _ _ _ _ _ _ hx)
    nlinarith [hp01.trans hp12, hc 1, hc 2, hd 0, hd 1])
    (revenue_le_supportFun isCompact_X3Excl x3Clim_mem_X3Excl p)

private lemma optSchedule_X3_eq_clim {Y : Set (Fin 3 → ℝ)} (hYc : IsCompact Y)
    (hY_sub : Y ⊆ X3Rel) (hmem : x3Clim ∈ Y) {p : Fin 3 → ℝ}
    (hp01 : p 0 < p 1) (hp12 : p 1 < p 2) (hprof : (25 / 16 : ℝ) * p 0 < p 2) :
    optSchedule Y p = x3Clim := by
  refine optSchedule_eq_of_unique hYc hmem fun y hy hge ↦ ?_
  obtain ⟨c, d, rfl, hc, hd, hdB, hc0, hgap⟩ := X3Rel_clim_gap p (hY_sub hy)
  have h02 := hp01.trans hp12
  have ⟨_, _, _, _, _⟩ :
      d 0 + d 1 + d 2 = 16 / 25 ∧ d 0 = 0 ∧ d 1 = 0 ∧ c 1 = 0 ∧ c 2 = 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith [hc 1, hc 2, hd 0, hd 1]
  ext t; fin_cases t <;> simp [x3Clim] <;> linarith

private lemma optSchedule_X3_eq_swap {Y : Set (Fin 3 → ℝ)} (hYc : IsCompact Y)
    (hY_sub : Y ⊆ X3Rel) (hmem : x3Swap ∈ Y) {p : Fin 3 → ℝ}
    (hp21 : p 2 < p 1) (hp10 : p 1 < p 0) (hprof : (25 / 16 : ℝ) * p 2 < p 0) :
    optSchedule Y p = x3Swap := by
  refine optSchedule_eq_of_unique hYc hmem fun y hy hge ↦ ?_
  rcases mem_relaxedStorageSet_iff.mp (hY_sub hy) with ⟨c, d, rfl, hc, hd, hdB, hbal⟩
  simp only [Fin.sum_univ_three] at hdB hbal
  have hc2 : c 2 = (25 / 16 : ℝ) * (d 0 + d 1 + d 2) - c 0 - c 1 := by linarith
  have hgap : revenue x3Swap p - revenue (d - c) p =
      (p 0 - (25 / 16 : ℝ) * p 2) * ((16 / 25 : ℝ) - (d 0 + d 1 + d 2)) +
      (p 0 - p 2) * d 2 + (p 0 - p 1) * d 1 + (p 1 - p 2) * c 1 + (p 0 - p 2) * c 0 := by
    rw [revenue_eq_sum, revenue_eq_sum]; simp only [Fin.sum_univ_three, x3Swap, Pi.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]; rw [hc2]; ring
  have h20 := hp21.trans hp10
  have ⟨_, _, _, _, _⟩ :
      d 0 + d 1 + d 2 = 16 / 25 ∧ d 2 = 0 ∧ d 1 = 0 ∧ c 1 = 0 ∧ c 0 = 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith [(hc 0).1, (hc 1).1, (hd 1).1, (hd 2).1]
  ext t; fin_cases t <;> simp [x3Swap] <;> linarith

private lemma opt_X3Excl_clim {p : Fin 3 → ℝ} (h01 : p 0 < p 1) (h12 : p 1 < p 2)
    (hp : (25 / 16 : ℝ) * p 0 < p 2) : optSchedule X3Excl p = x3Clim :=
  optSchedule_X3_eq_clim isCompact_X3Excl
    (physicalStorageSetWithExclusion_subset_relaxedStorageSet _ _ _ _ _ _) x3Clim_mem_X3Excl
    h01 h12 hp

private lemma opt_X3Excl_swap {p : Fin 3 → ℝ} (h21 : p 2 < p 1) (h10 : p 1 < p 0)
    (hp : (25 / 16 : ℝ) * p 2 < p 0) : optSchedule X3Excl p = x3Swap :=
  optSchedule_X3_eq_swap isCompact_X3Excl
    (physicalStorageSetWithExclusion_subset_relaxedStorageSet _ _ _ _ _ _) x3Swap_mem_X3Excl
    h21 h10 hp

private lemma X3Rel_zero_eq (p : Fin 3 → ℝ) {x : Fin 3 → ℝ} (hx : x ∈ X3Rel) :
    ∃ c d : Fin 3 → ℝ, x = d - c ∧ (∀ t, 0 ≤ c t) ∧ (∀ t, 0 ≤ d t) ∧
      c 0 = (25 / 16 : ℝ) * (d 0 + d 1 + d 2) - c 1 - c 2 ∧
      revenue x p = -(((25 / 16 : ℝ) * p 0 - p 0) * d 0 + ((25 / 16 : ℝ) * p 0 - p 1) * d 1 +
        ((25 / 16 : ℝ) * p 0 - p 2) * d 2 + (p 1 - p 0) * c 1 + (p 2 - p 0) * c 2) := by
  rcases mem_relaxedStorageSet_iff.mp hx with ⟨c, d, rfl, hc, hd, _, hbal⟩
  simp only [Fin.sum_univ_three] at hbal
  have hc0 : c 0 = (25 / 16 : ℝ) * (d 0 + d 1 + d 2) - c 1 - c 2 := by linarith
  refine ⟨c, d, rfl, fun t ↦ (hc t).1, fun t ↦ (hd t).1, hc0, ?_⟩
  rw [revenue_eq_sum, Fin.sum_univ_three]; simp only [Pi.sub_apply]; rw [hc0]; ring

private lemma supportFun_X3Excl_le_zero (p : Fin 3 → ℝ) (hp0 : p 0 ≤ p 1) (hp1 : p 0 ≤ p 2)
    (h0 : p 0 ≤ (25 / 16 : ℝ) * p 0) (h1 : p 1 ≤ (25 / 16 : ℝ) * p 0)
    (h2 : p 2 ≤ (25 / 16 : ℝ) * p 0) :
    supportFun X3Excl p ≤ 0 := by
  rw [supportFun_le_iff isCompact_X3Excl X3Excl_nonempty]; intro x hx
  obtain ⟨c, d, _, hc, hd, _, _⟩ := X3Rel_zero_eq p
    (physicalStorageSetWithExclusion_subset_relaxedStorageSet _ _ _ _ _ _ hx)
  nlinarith [hc 1, hc 2, hd 0, hd 1, hd 2]

private lemma optSchedule_X3Excl_eq_zero {p : Fin 3 → ℝ} (hp0 : 0 < p 0)
    (h01 : p 0 ≤ p 1) (h02 : p 0 ≤ p 2)
    (hf1 : p 1 < (25 / 16 : ℝ) * p 0) (hf2 : p 2 < (25 / 16 : ℝ) * p 0) :
    optSchedule X3Excl p = 0 := by
  refine optSchedule_eq_of_unique isCompact_X3Excl
    (zero_mem_physicalStorageSetWithExclusion (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)) fun y hy hge ↦ ?_
  have hf0 : p 0 < (25 / 16 : ℝ) * p 0 := by linarith
  rw [show revenue (0 : Fin 3 → ℝ) p = 0 by simp [revenue_eq_sum]] at hge
  obtain ⟨c, d, rfl, hc, hd, hc0, hrev⟩ := X3Rel_zero_eq p
    (physicalStorageSetWithExclusion_subset_relaxedStorageSet _ _ _ _ _ _ hy)
  have ⟨_, _, _⟩ : d 0 = 0 ∧ d 1 = 0 ∧ d 2 = 0 := by
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith [hc 1, hc 2, hd 0, hd 1, hd 2]
  have := hc 0; have := hc 1; have := hc 2; ext t; fin_cases t <;> simp <;> linarith

private lemma extreme_swap_X3 {Y : Set (Fin 3 → ℝ)} (hYc : IsCompact Y) (hY : Y ⊆ X3Rel)
    (hc : x3Clim ∈ Y) (hs : x3Swap ∈ Y) :
    revenue (optSchedule Y (swapExtreme ![10, 50, 100])) ![10, 50, 100] < 0 ∧
    0 < revenue (optSchedule Y ![20, 50, 90]) ![10, 50, 100] ∧
    revenue (optSchedule Y (swapExtreme ![10, 50, 100])) ![10, 50, 100] <
      revenue (optSchedule Y ![20, 50, 90]) ![10, 50, 100] := by
  rw [swapExtreme_fin3_of_lt (by norm_num) (by norm_num),
    optSchedule_X3_eq_clim hYc hY hc (p := ![20, 50, 90])
      (by norm_num) (by norm_num) (by norm_num),
    optSchedule_X3_eq_swap hYc hY hs (p := ![100, 50, 10])
      (by norm_num) (by norm_num) (by norm_num)]
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [revenue_eq_sum, Fin.sum_univ_three, x3Clim, x3Swap]

/-- **Extreme-swap revenue destruction below climatology on `relaxedStorageSet`**
(Section VI.E): exchanging the cheapest (`t = 0`) and dearest (`t = 2`) intervals of
`p_true = ![10, 50, 100]` yields `p_swap = swapExtreme p_true = ![100, 50, 10]`, driving plug-in
revenue strictly below `0` and strictly below the climatological plug-in revenue from
`p_clim = ![20, 50, 90]`. -/
theorem exists_extreme_swap_below_climatology_relaxed :
    let X := relaxedStorageSet (n := 3) 1 1 (4 / 5) (16 / 25)
    let p_clim : Fin 3 → ℝ := ![20, 50, 90]
    let p_true : Fin 3 → ℝ := ![10, 50, 100]
    let p_swap : Fin 3 → ℝ := swapExtreme p_true
    p_swap = ![100, 50, 10] ∧
    revenue (optSchedule X p_swap) p_true < 0 ∧
    0 < revenue (optSchedule X p_clim) p_true ∧
    revenue (optSchedule X p_swap) p_true < revenue (optSchedule X p_clim) p_true :=
  ⟨swapExtreme_fin3_of_lt (by norm_num) (by norm_num),
   extreme_swap_X3 isCompact_X3Rel Subset.rfl
     (physicalStorageSetWithExclusion_subset_relaxedStorageSet _ _ _ _ _ _ x3Clim_mem_X3Excl)
     (physicalStorageSetWithExclusion_subset_relaxedStorageSet _ _ _ _ _ _ x3Swap_mem_X3Excl)⟩

/-- **Extreme-swap revenue destruction below climatology on physical assets** (Section VI.E):
on both `physicalStorageSet` and `physicalStorageSetWithExclusion`, `p_swap = swapExtreme p_true`
yields strictly negative revenue and strictly underperforms climatology
`p_clim = ![20, 50, 90]`. -/
theorem exists_extreme_swap_below_climatology_physical :
    let X_phys := physicalStorageSet (n := 3) 1 1 2 1 (4 / 5) (16 / 25)
    let X_excl := physicalStorageSetWithExclusion (n := 3) 1 1 2 1 (4 / 5) (16 / 25)
    let p_clim : Fin 3 → ℝ := ![20, 50, 90]
    let p_true : Fin 3 → ℝ := ![10, 50, 100]
    let p_swap : Fin 3 → ℝ := swapExtreme p_true
    p_swap = ![100, 50, 10] ∧
    revenue (optSchedule X_phys p_swap) p_true < 0 ∧
    0 < revenue (optSchedule X_phys p_clim) p_true ∧
    revenue (optSchedule X_phys p_swap) p_true < revenue (optSchedule X_phys p_clim) p_true ∧
    revenue (optSchedule X_excl p_swap) p_true < 0 ∧
    0 < revenue (optSchedule X_excl p_clim) p_true ∧
    revenue (optSchedule X_excl p_swap) p_true < revenue (optSchedule X_excl p_clim) p_true := by
  have h1 := extreme_swap_X3 isCompact_X3Phys
    (physicalStorageSet_subset_relaxedStorageSet _ _ _ _ _ _)
    (physicalStorageSetWithExclusion_subset _ _ _ _ _ _ x3Clim_mem_X3Excl)
    (physicalStorageSetWithExclusion_subset _ _ _ _ _ _ x3Swap_mem_X3Excl)
  have h2 := extreme_swap_X3 isCompact_X3Excl
    (physicalStorageSetWithExclusion_subset_relaxedStorageSet _ _ _ _ _ _)
    x3Clim_mem_X3Excl x3Swap_mem_X3Excl
  exact ⟨swapExtreme_fin3_of_lt (by norm_num) (by norm_num), h1.1, h1.2.1, h1.2.2, h2⟩

private noncomputable def twoPointBool (r s : ℝ≥0) : Measure Bool :=
  (r : ℝ≥0∞) • Measure.dirac true + (s : ℝ≥0∞) • Measure.dirac false
private lemma isProbabilityMeasure_twoPointBool {r s : ℝ≥0} (h : r + s = 1) :
    IsProbabilityMeasure (twoPointBool r s) := ⟨by
  simp only [twoPointBool, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    indicator_univ, Pi.one_apply, smul_eq_mul, mul_one, ← ENNReal.coe_add, ENNReal.coe_eq_one, h]⟩
private lemma integral_twoPointBool {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (r s : ℝ≥0) (f : Bool → E) :
    ∫ b, f b ∂(twoPointBool r s) = (r : ℝ) • f true + (s : ℝ) • f false := by
  have hi (q : ℝ≥0) (b) : Integrable f ((q : ℝ≥0∞) • Measure.dirac b) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top
  rw [twoPointBool, integral_add_measure (hi r true) (hi s false),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]; simp
private noncomputable def boolP : Measure (Bool × Bool) :=
  (twoPointBool (1 / 2) (1 / 2)).prod (twoPointBool (3 / 4) (1 / 4))
private lemma prob_bool12 : IsProbabilityMeasure (twoPointBool (1 / 2) (1 / 2)) :=
  isProbabilityMeasure_twoPointBool (by norm_num)
private lemma prob_bool34 : IsProbabilityMeasure (twoPointBool (3 / 4) (1 / 4)) :=
  isProbabilityMeasure_twoPointBool (by norm_num)
private lemma isProbabilityMeasure_boolP : IsProbabilityMeasure boolP := by
  have := prob_bool12; have := prob_bool34; dsimp [boolP]; infer_instance
private lemma integral_boolP {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : Bool × Bool → E) :
    ∫ ω, f ω ∂boolP =
      (1 / 2 : ℝ) • ((3 / 4 : ℝ) • f (true, true) + (1 / 4 : ℝ) • f (true, false)) +
      (1 / 2 : ℝ) • ((3 / 4 : ℝ) • f (false, true) + (1 / 4 : ℝ) • f (false, false)) := by
  have := prob_bool12; have := prob_bool34
  rw [boolP, integral_prod f Integrable.of_finite]; simp_rw [integral_twoPointBool]; norm_num

private lemma condExp_boolP_fst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : Bool × Bool → E) (μ : Bool → E)
    (hμ : ∀ c : Bool, μ c = (3 / 4 : ℝ) • f (c, true) + (1 / 4 : ℝ) • f (c, false)) :
    boolP[f | sigmaContext Prod.fst] =ᵐ[boolP] fun ω ↦ μ ω.1 := by
  have := prob_bool12; have := prob_bool34; have := isProbabilityMeasure_boolP
  refine (ae_eq_condExp_of_forall_setIntegral_eq (sigmaContext_le measurable_fst)
    Integrable.of_finite (fun _ _ _ ↦ Integrable.of_finite.integrableOn) (fun s hs _ ↦ ?_)
    (continuous_of_discreteTopology.stronglyMeasurable.comp_measurable
      (measurable_context_sigmaContext Prod.fst)).aestronglyMeasurable).symm
  rw [sigmaContext_def, MeasurableSpace.measurableSet_comap] at hs; rcases hs with ⟨B, _, rfl⟩
  have hS : MeasurableSet (Prod.fst ⁻¹' B : Set (Bool × Bool)) := measurable_fst .of_discrete
  rw [← integral_indicator hS, ← integral_indicator hS, boolP,
    integral_prod _ Integrable.of_finite, integral_prod _ Integrable.of_finite]
  refine integral_congr_ae (Eventually.of_forall fun c ↦ ?_)
  dsimp only; rw [integral_twoPointBool, integral_twoPointBool]
  by_cases hc : c ∈ B <;> simp [hc, hμ c, smul_smul]; norm_num; module

private lemma bayesValue_self_eq_clairvoyantValue {X : Set (Fin 3 → ℝ)}
    {P : Measure (Bool × Bool)} [IsProbabilityMeasure P] (C : Bool × Bool → Bool)
    (π : Bool × Bool → Fin 3 → ℝ) : bayesValue X P C π π = clairvoyantValue X P π := by
  rw [bayesValue_def, condExp_of_stronglyMeasurable (sigmaSignalContext_le .of_discrete
    .of_discrete) (measurable_signal_sigmaSignalContext C π).stronglyMeasurable
    Integrable.of_finite, clairvoyantValue_def]

private lemma rev_le_sup_X3Excl (x : Fin 3 → ℝ) (hx : x ∈ X3Excl) (p : Fin 3 → ℝ) {c : ℝ}
    (hc : c = revenue x p) : c ≤ supportFun X3Excl p :=
  hc ▸ revenue_le_supportFun isCompact_X3Excl hx p

/-- **Full probability-space extreme-swap revenue destruction below `0`, `V₀`, and `V(S | C)`**
(Section VI.E): on `physicalStorageSetWithExclusion`, there exists a probability space
`(Bool × Bool, P)` with non-trivial context `C = Prod.fst`, strictly positive prices `π`, and
perfect signal `S = π` such that bidding `optSchedule X (swapExtreme (π ω))` earns strictly
negative expected revenue and strictly underperforms both climatology `V₀` and `V(S | C)`. -/
theorem exists_extreme_swap_below_baseline_physical :
    let X := physicalStorageSetWithExclusion (n := 3) 1 1 2 1 (4 / 5) (16 / 25)
    let C : Bool × Bool → Bool := Prod.fst
    ∃ (P : Measure (Bool × Bool)) (π : Bool × Bool → Fin 3 → ℝ),
      IsProbabilityMeasure P ∧
      (∃ ω₁ ω₂ : Bool × Bool, C ω₁ ≠ C ω₂) ∧
      (∀ ω t, 0 < π ω t) ∧
      let S := π
      expectedRevenue P (fun ω ↦ optSchedule X (swapExtreme (π ω))) π < 0 ∧
      0 < baselineValue X P C π ∧
      baselineValue X P C π < bayesValue X P C S π ∧
      expectedRevenue P (fun ω ↦ optSchedule X (swapExtreme (π ω))) π <
        baselineValue X P C π ∧
      expectedRevenue P (fun ω ↦ optSchedule X (swapExtreme (π ω))) π <
        bayesValue X P C S π := by
  dsimp only; have hP_prob := isProbabilityMeasure_boolP
  let π : Bool × Bool → Fin 3 → ℝ := fun ω ↦ match ω with
    | (true, true) => ![10, 50, 100] | (true, false) => ![80, 50, 20]
    | (false, true) => ![11, 51, 101] | (false, false) => ![81, 51, 21]
  have hopt (ω : Bool × Bool) :
      optSchedule X3Excl (swapExtreme (π ω)) = if ω.2 then x3Swap else x3Clim := by
    rcases ω with ⟨_ | _, _ | _⟩ <;> first
      | (rw [swapExtreme_fin3_of_lt (by norm_num [π]) (by norm_num [π])]
         exact opt_X3Excl_swap (by norm_num [π]) (by norm_num [π]) (by norm_num [π]))
      | (rw [swapExtreme_fin3_of_gt (by norm_num [π]) (by norm_num [π])]
         exact opt_X3Excl_clim (by norm_num [π]) (by norm_num [π]) (by norm_num [π]))
  have hexp_swap :
      expectedRevenue boolP (fun ω ↦ optSchedule X3Excl (swapExtreme (π ω))) π < 0 := by
    rw [expectedRevenue_def, integral_boolP]; simp only [hopt, ↓reduceIte, smul_eq_mul]
    norm_num [revenue_eq_sum, Fin.sum_univ_three, x3Swap, x3Clim, π]
  let μ : Bool → Fin 3 → ℝ := fun c ↦ if c then ![55 / 2, 50, 80] else ![57 / 2, 51, 81]
  have hce := condExp_boolP_fst π μ fun c ↦ by
    cases c <;> ext t <;> fin_cases t <;> norm_num [μ, π]
  have hbase : 0 < baselineValue X3Excl boolP Prod.fst π ∧
      baselineValue X3Excl boolP Prod.fst π ≤ 24 := by
    rw [baselineValue_def, integral_congr_ae (hce.mono fun _ h ↦ by rw [h]), integral_boolP,
      supportFun_X3Excl_eq_clim (μ true) (by norm_num [μ]) (by norm_num [μ]) (by norm_num [μ]),
      supportFun_X3Excl_eq_clim (μ false) (by norm_num [μ]) (by norm_num [μ]) (by norm_num [μ])]
    norm_num [revenue_eq_sum, Fin.sum_univ_three, x3Clim, μ, smul_eq_mul]
  have hbayes_lo : (40 : ℝ) < bayesValue X3Excl boolP Prod.fst π π := by
    rw [bayesValue_self_eq_clairvoyantValue, clairvoyantValue_def, integral_boolP]
    have h0 (q) : 0 ≤ supportFun X3Excl q :=
      rev_le_sup_X3Excl 0 (zero_mem_physicalStorageSetWithExclusion (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)) q (by simp [revenue_eq_sum])
    have := rev_le_sup_X3Excl x3Clim x3Clim_mem_X3Excl (π (true, true))
      (by norm_num [revenue_eq_sum, Fin.sum_univ_three, x3Clim, π] : (54 : ℝ) = _)
    have := rev_le_sup_X3Excl x3Clim x3Clim_mem_X3Excl (π (false, true))
      (by norm_num [revenue_eq_sum, Fin.sum_univ_three, x3Clim, π] : (1341 / 25 : ℝ) = _)
    have := h0 (π (true, false)); have := h0 (π (false, false))
    simp only [smul_eq_mul]; linarith
  refine ⟨boolP, π, hP_prob, ⟨(true, true), (false, true), by decide⟩,
    fun ω t ↦ by rcases ω with ⟨_ | _, _ | _⟩ <;> fin_cases t <;> norm_num [π],
    hexp_swap, hbase.1, by linarith [hbase.2], by linarith [hbase.1], by linarith⟩

end ExtremeSwapWitnesses

/-! ### Section VI.E: `[0, 100]` Ordinal Bidder `linRankBid` -/

section LinRankBid

variable {n : ℕ}

/-- Linear `[0, 100]` rank-scaling ordinal bid vector (Section VI.E): maps every interval `t`
to `100 * (# {s | p s < p t} / (n - 1))` for `n ≥ 2` (and constant `50` for `n ≤ 1`), preserving
interval ordering while erasing all price-level and spread magnitudes. -/
noncomputable def linRankBid (p : Fin n → ℝ) (t : Fin n) : ℝ :=
  if n ≤ 1 then 50
  else 100 * (((Finset.univ.filter fun s : Fin n ↦ p s < p t).card : ℝ) / ((n - 1 : ℕ) : ℝ))

/-- Definitional unfolding of `linRankBid`. -/
theorem linRankBid_def (p : Fin n → ℝ) :
    linRankBid p = fun t : Fin n ↦ if n ≤ 1 then 50
      else 100 *
        (((Finset.univ.filter fun s : Fin n ↦ p s < p t).card : ℝ) / ((n - 1 : ℕ) : ℝ)) := by
  rfl

/-- Coordinatewise evaluation of `linRankBid`. -/
@[simp, grind =]
theorem linRankBid_apply (p : Fin n → ℝ) (t : Fin n) :
    linRankBid p t = if n ≤ 1 then 50
      else 100 *
        (((Finset.univ.filter fun s : Fin n ↦ p s < p t).card : ℝ) / ((n - 1 : ℕ) : ℝ)) := by
  rfl

/-- Range bound `0 ≤ linRankBid p t ≤ 100` for every `p` and `t`. -/
theorem linRankBid_mem_Icc (p : Fin n → ℝ) (t : Fin n) :
    0 ≤ linRankBid p t ∧ linRankBid p t ≤ 100 := by
  rw [linRankBid_apply]; split_ifs with hn
  · norm_num
  · have hden : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsub : (Finset.univ.filter fun s : Fin n ↦ p s < p t) ⊆ Finset.univ.erase t :=
      fun s hs ↦ Finset.mem_erase.mpr
        ⟨by rintro rfl; exact lt_irrefl _ (Finset.mem_filter.mp hs).2, Finset.mem_univ s⟩
    have hcard : (Finset.univ.filter fun s : Fin n ↦ p s < p t).card ≤ n - 1 := by
      simpa [Finset.card_univ, Fintype.card_fin] using Finset.card_le_card hsub
    have hratio := (div_le_one hden).mpr (Nat.cast_le.mpr hcard)
    exact ⟨mul_nonneg (by norm_num) (div_nonneg (Nat.cast_nonneg _) hden.le), by nlinarith⟩

/-- Strict order preservation of `linRankBid` for `2 ≤ n` (valid even with tied prices). -/
theorem linRankBid_lt_iff (hn : 2 ≤ n) (p : Fin n → ℝ) (i j : Fin n) :
    p i < p j ↔ linRankBid p i < linRankBid p j := by
  have hn1 : ¬ n ≤ 1 := by omega
  have hden : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hstrict : ∀ {a b : Fin n}, p a < p b → linRankBid p a < linRankBid p b := fun {a b} h ↦ by
    have hssub : (Finset.univ.filter fun s : Fin n ↦ p s < p a) ⊂
        Finset.univ.filter fun s : Fin n ↦ p s < p b := Finset.ssubset_iff_subset_ne.mpr
      ⟨fun s hs ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs).2.trans h⟩,
       fun heq ↦ by have ha : a ∈ Finset.univ.filter fun s ↦ p s < p b := by simpa using h
                    rw [← heq] at ha; simp at ha⟩
    simp only [linRankBid_apply, hn1, ↓reduceIte]
    exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_right
      (Nat.cast_lt.mpr (Finset.card_lt_card hssub)) hden) (by norm_num)
  refine ⟨hstrict, fun hlt ↦ ?_⟩
  rcases lt_trichotomy (p i) (p j) with hij | hij | hji
  · exact hij
  · simp [linRankBid_apply, hn1, hij] at hlt
  · exact absurd (hstrict hji) (asymm hlt)

/-- Weak order preservation of `linRankBid` for `2 ≤ n` (valid even with tied prices). -/
theorem linRankBid_le_iff (hn : 2 ≤ n) (p : Fin n → ℝ) (i j : Fin n) :
    p i ≤ p j ↔ linRankBid p i ≤ linRankBid p j := by
  rw [← not_lt, ← not_lt, linRankBid_lt_iff hn p j i]

/-- `linRankBid` depends on `p` solely through its induced weak ordering `p i ≤ p j`. -/
theorem linRankBid_congr_ord {p q : Fin n → ℝ}
    (h_ord : ∀ i j : Fin n, p i ≤ p j ↔ q i ≤ q j) : linRankBid p = linRankBid q := by
  ext t; simp only [linRankBid_apply]; split_ifs with hn; · rfl
  rw [show (Finset.univ.filter fun s : Fin n ↦ p s < p t) =
    Finset.univ.filter fun s : Fin n ↦ q s < q t from
      Finset.ext fun s ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        lt_iff_not_ge, h_ord]]

/-- `linRankBid` is invariant under arbitrary strictly increasing transformations `f`. -/
theorem linRankBid_comp_strictMono {f : ℝ → ℝ} (hf : StrictMono f) (p : Fin n → ℝ) :
    linRankBid (f ∘ p) = linRankBid p :=
  linRankBid_congr_ord fun _ _ ↦ hf.le_iff_le

/-- Borel measurability of `linRankBid` on `Fin n → ℝ`. -/
theorem measurable_linRankBid {n : ℕ} : Measurable (linRankBid (n := n)) := by
  refine measurable_pi_iff.mpr fun t ↦ ?_
  by_cases hn : n ≤ 1
  · simp [linRankBid_apply, hn, measurable_const]
  · rw [show (fun p : Fin n → ℝ ↦ linRankBid p t) = fun p ↦
        100 * ((∑ s : Fin n, ({q : Fin n → ℝ | q s < q t}).indicator (fun _ ↦ (1 : ℝ)) p) /
          ((n - 1 : ℕ) : ℝ)) by
      ext p; simp only [linRankBid_apply, hn, ↓reduceIte, indicator, mem_ofPred_eq]
      congr 2; rw [Finset.card_filter, Nat.cast_sum]; simp]
    exact .const_mul (.div_const (Finset.measurable_sum Finset.univ fun s _ ↦
      measurable_const.indicator
        (measurableSet_lt (measurable_pi_apply s) (measurable_pi_apply t))) _) _

/-- For every non-constant price vector `p`, `linRankBid p` attains spread-weighted rank score
`spreadRankScore (linRankBid p) p = 1`. -/
theorem spreadRankScore_linRankBid_eq_one {p : Fin n → ℝ}
    (h_nonconst : ∃ i j : Fin n, p i ≠ p j) : spreadRankScore (linRankBid p) p = 1 := by
  have hn : 2 ≤ n := by
    by_contra hc; rcases h_nonconst with ⟨i, j, hij⟩; exact hij (congrArg p (Fin.ext (by omega)))
  exact spreadRankScore_eq_one_of_concordant h_nonconst fun i j h ↦
    (linRankBid_lt_iff hn p i j).mp h

/-- **Corollary 4 / Section VI.E `[0, 100]` rank sufficiency**: on lossless `relaxedStorageSet`
(`η = 1`) with `2 ≤ n`, running `canonicalGreedySchedule` on `linRankBid (π ω)` attains the full
clairvoyant value `V⋆`. -/
theorem expectedRevenue_canonicalGreedy_linRankBid_eq_clairvoyantValue
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {Pmax Δt B : ℝ} (hP : 0 ≤ Pmax * Δt) (hB : 0 ≤ B) (hn : 2 ≤ n)
    {P : Measure[mΩ] Ω} (π : Ω → Fin n → ℝ) :
    expectedRevenue P (fun ω ↦ canonicalGreedySchedule Pmax Δt 1 B (linRankBid (π ω))) π =
      clairvoyantValue (relaxedStorageSet Pmax Δt 1 B) P π := by
  refine expectedRevenue_canonicalGreedySchedule_eq_clairvoyantValue hP one_pos hB
    (C := fun _ : Ω ↦ ()) (S := π) (fun q ↦ linRankBid q.2)
    (Eventually.of_forall fun ω ↦ ⟨fun i j ↦ (linRankBid_le_iff hn (π ω) i j).symm, ?_⟩)
  intro i j; simp only [one_pow, div_one, sub_pos]; exact (linRankBid_lt_iff hn (π ω) i j).symm

private lemma linRankBid_fin3_of_lt {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    linRankBid ![a, b, c] = ![0, 50, 100] := by
  ext t; simp only [linRankBid_apply, Nat.reduceLeDiff, ↓reduceIte, Finset.card_filter,
    Fin.sum_univ_three]
  fin_cases t <;> simp [hab, hbc, hab.trans hbc, hab.not_gt, hbc.not_gt,
    (hab.trans hbc).not_gt, show (100 : ℝ) * 2⁻¹ = 50 by norm_num]

private lemma linRankBid_fin3_of_gt {a b c : ℝ} (hab : b < a) (hbc : c < b) :
    linRankBid ![a, b, c] = ![100, 50, 0] := by
  ext t; simp only [linRankBid_apply, Nat.reduceLeDiff, ↓reduceIte, Finset.card_filter,
    Fin.sum_univ_three]
  fin_cases t <;> simp [hab, hbc, hbc.trans hab, hab.not_gt, hbc.not_gt,
    (hbc.trans hab).not_gt, show (100 : ℝ) * 2⁻¹ = 50 by norm_num]

/-- **Section VI.E `[0, 100]` ordinal bidder witness on `physicalStorageSetWithExclusion`**:
exhibits a probability space `(Bool × Bool, P)` with non-trivial context `C = Prod.fst` where
prices vary strongly in level and spread across states, `linRankBid (π ω)` collapses distinct
increasing price trajectories onto the identical `[0, 100]` vector `![0, 50, 100]`, attains
`spreadRankScore = 1`, strictly beats climatology `V₀`, and attains `V⋆`, while erasing the
spread-profitability threshold on a flat unprofitable day `p_flat`. -/
theorem exists_ordinal_bidder_0_100_witness :
    let X := physicalStorageSetWithExclusion (n := 3) 1 1 2 1 (4 / 5) (16 / 25)
    let C : Bool × Bool → Bool := Prod.fst
    ∃ (P : Measure (Bool × Bool)) (π : Bool × Bool → Fin 3 → ℝ),
      IsProbabilityMeasure P ∧
      (∃ ω₁ ω₂ : Bool × Bool, C ω₁ ≠ C ω₂) ∧
      (∀ ω t, 0 < π ω t) ∧
      (∃ ω₁ ω₂ : Bool × Bool,
        StrictMono (π ω₁) ∧ StrictMono (π ω₂) ∧
        π ω₁ 2 < π ω₂ 0 ∧
        linRankBid (π ω₁) = ![0, 50, 100] ∧
        linRankBid (π ω₂) = ![0, 50, 100]) ∧
      (∀ ω t, 0 ≤ linRankBid (π ω) t ∧ linRankBid (π ω) t ≤ 100) ∧
      (∀ ω, spreadRankScore (linRankBid (π ω)) (π ω) = 1) ∧
      baselineValue X P C π <
        expectedRevenue P (fun ω ↦ optSchedule X (linRankBid (π ω))) π ∧
      expectedRevenue P (fun ω ↦ optSchedule X (linRankBid (π ω))) π =
        clairvoyantValue X P π ∧
      (∃ p_flat : Fin 3 → ℝ,
        (∀ t, 0 < p_flat t) ∧
        linRankBid p_flat = ![0, 50, 100] ∧
        optSchedule X p_flat = 0 ∧
        revenue (optSchedule X (linRankBid p_flat)) p_flat < 0) := by
  dsimp only; have hP_prob := isProbabilityMeasure_boolP
  let π : Bool × Bool → Fin 3 → ℝ := fun ω ↦ match ω with
    | (true, true) => ![10, 50, 100] | (true, false) => ![100, 50, 10]
    | (false, true) => ![200, 250, 400] | (false, false) => ![400, 250, 200]
  have hrank (ω : Bool × Bool) :
      linRankBid (π ω) = if ω.2 then ![0, 50, 100] else ![100, 50, 0] := by
    rcases ω with ⟨_ | _, _ | _⟩ <;> first
      | exact linRankBid_fin3_of_lt (by norm_num) (by norm_num)
      | exact linRankBid_fin3_of_gt (by norm_num) (by norm_num)
  have hinc := opt_X3Excl_clim (p := ![0, 50, 100]) (by norm_num) (by norm_num) (by norm_num)
  have hdec := opt_X3Excl_swap (p := ![100, 50, 0]) (by norm_num) (by norm_num) (by norm_num)
  have hexp_eq_clair :
      expectedRevenue boolP (fun ω ↦ optSchedule X3Excl (linRankBid (π ω))) π =
        clairvoyantValue X3Excl boolP π := by
    rw [expectedRevenue_def, clairvoyantValue_def]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp only; rw [← revenue_optSchedule isCompact_X3Excl X3Excl_nonempty (π ω), hrank]
    rcases ω with ⟨_ | _, _ | _⟩ <;> simp only [Bool.false_eq_true, ↓reduceIte, hinc, hdec] <;>
      exact congrArg (revenue · _) (by
        first
        | exact (opt_X3Excl_clim (by norm_num [π]) (by norm_num [π]) (by norm_num [π])).symm
        | exact (opt_X3Excl_swap (by norm_num [π]) (by norm_num [π]) (by norm_num [π])).symm)
  have hexp_val :
      expectedRevenue boolP (fun ω ↦ optSchedule X3Excl (linRankBid (π ω))) π = 55 := by
    rw [expectedRevenue_def, integral_boolP]
    simp only [hrank, Bool.false_eq_true, ↓reduceIte, hinc, hdec, smul_eq_mul]
    norm_num [revenue_eq_sum, Fin.sum_univ_three, x3Clim, x3Swap, π]
  let μ : Bool → Fin 3 → ℝ := fun c ↦ if c then ![65 / 2, 50, 155 / 2] else ![250, 250, 350]
  have hce := condExp_boolP_fst π μ fun c ↦ by
    cases c <;> ext t <;> fin_cases t <;> norm_num [μ, π]
  have hbase_le : baselineValue X3Excl boolP Prod.fst π ≤ 10 := by
    rw [baselineValue_def, integral_congr_ae (hce.mono fun _ h ↦ by rw [h]), integral_boolP]
    have h1 : supportFun X3Excl (μ true) = 171 / 10 :=
      (supportFun_X3Excl_eq_clim (μ true) (by norm_num [μ]) (by norm_num [μ])
        (by norm_num [μ])).trans (by norm_num [revenue_eq_sum, Fin.sum_univ_three, x3Clim, μ])
    have h2 := supportFun_X3Excl_le_zero (μ false) (by norm_num [μ]) (by norm_num [μ])
      (by norm_num [μ]) (by norm_num [μ]) (by norm_num [μ])
    simp only [smul_eq_mul]; linarith
  let pf : Fin 3 → ℝ := ![100, 110, 120]
  have hfr : linRankBid pf = ![0, 50, 100] :=
    linRankBid_fin3_of_lt (by norm_num [pf]) (by norm_num [pf])
  refine ⟨boolP, π, hP_prob, ⟨(true, true), (false, true), by decide⟩,
    fun ω t ↦ by rcases ω with ⟨_ | _, _ | _⟩ <;> fin_cases t <;> norm_num [π],
    ⟨(true, true), (false, true),
      Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i <;> norm_num [π],
      Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i <;> norm_num [π],
      by norm_num [π], by simpa using hrank (true, true), by simpa using hrank (false, true)⟩,
    fun ω t ↦ linRankBid_mem_Icc (π ω) t,
    fun ω ↦ spreadRankScore_linRankBid_eq_one
      ⟨0, 2, by rcases ω with ⟨_ | _, _ | _⟩ <;> norm_num [π]⟩,
    by linarith, hexp_eq_clair,
    ⟨pf, fun t ↦ by fin_cases t <;> norm_num [pf], hfr,
      optSchedule_X3Excl_eq_zero (by norm_num [pf]) (by norm_num [pf])
        (by norm_num [pf]) (by norm_num [pf]) (by norm_num [pf]),
      by rw [hfr, hinc]; norm_num [revenue_eq_sum, Fin.sum_univ_three, x3Clim, pf]⟩⟩

end LinRankBid

/-! ### Section IV.C & Conclusion: Physical intra-day SoC-binding non-ordinality witness -/

section PhysicalSocBindingCounterexample

private abbrev X4Phys := physicalStorageSet (n := 4) 1 1 1 0 1 1
private abbrev X4Excl := physicalStorageSetWithExclusion (n := 4) 1 1 1 0 1 1
private abbrev x4P : Fin 4 → ℝ := ![-1, 1, 0, 0]
private abbrev x4Q : Fin 4 → ℝ := ![0, 0, -1, 1]
private lemma isCompact_X4Phys : IsCompact X4Phys := isCompact_physicalStorageSet 1 1 1 0 1 1
private lemma isCompact_X4Excl : IsCompact X4Excl :=
  isCompact_physicalStorageSetWithExclusion 1 1 1 0 1 1
private lemma soc2_fin4 (c d : Fin 4 → ℝ) :
    socTrajectory 1 0 c d 2 = (c 0 - d 0) + (c 1 - d 1) := by
  simp [socTrajectory_apply, Fin.sum_univ_four]

private lemma x4P_mem_X4Excl : x4P ∈ X4Excl := mem_physicalStorageSetWithExclusion_iff.mpr
  ⟨![1, 0, 0, 0], ![0, 1, 0, 0], by ext t; fin_cases t <;> norm_num [x4P],
    fun t ↦ by fin_cases t <;> norm_num, fun t ↦ by fin_cases t <;> norm_num,
    fun t ↦ by fin_cases t <;> simp, fun k ↦ by
      fin_cases k <;> simp [socTrajectory_apply, Fin.sum_univ_four],
    by norm_num [Fin.sum_univ_four], by rw [socTrajectory_last, Fin.sum_univ_four]; simp⟩

private lemma x4Q_mem_X4Excl : x4Q ∈ X4Excl := mem_physicalStorageSetWithExclusion_iff.mpr
  ⟨![0, 0, 1, 0], ![0, 0, 0, 1], by ext t; fin_cases t <;> norm_num [x4Q],
    fun t ↦ by fin_cases t <;> norm_num, fun t ↦ by fin_cases t <;> norm_num,
    fun t ↦ by fin_cases t <;> simp, fun k ↦ by
      fin_cases k <;> simp [socTrajectory_apply, Fin.sum_univ_four],
    by norm_num [Fin.sum_univ_four], by rw [socTrajectory_last, Fin.sum_univ_four]; simp⟩

private lemma eq_x4P_of_mem_X4Phys {x : Fin 4 → ℝ} (hx : x ∈ X4Phys)
    (hge : 90 ≤ revenue x ![11, 101, 1, 21]) : x = x4P := by
  rcases mem_physicalStorageSet_iff.mp hx with ⟨c, d, rfl, hc, hd, hsoc, hdB, hbal⟩
  let e2 := (c 0 - d 0) + (c 1 - d 1); let e3 := e2 + (c 2 - d 2)
  have he2 : 0 ≤ e2 := by dsimp [e2]; rw [← soc2_fin4]; exact (hsoc 2).1
  have he3 : 0 ≤ e3 := by
    have h3 := (hsoc 3).1
    simp only [socTrajectory_apply, Fin.sum_univ_four] at h3
    norm_num at h3
    dsimp [e3, e2]
    linarith
  have hbal' : e3 + (c 3 - d 3) = 0 := by
    dsimp [e3, e2]; rw [socTrajectory_last, Fin.sum_univ_four] at hbal; linarith
  rw [revenue_eq_sum] at hge
  simp only [Fin.sum_univ_four, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons] at hdB hge
  have hc0 : c 0 = e2 + d 0 + d 1 - c 1 := by dsimp [e2]; ring
  have hc2 : c 2 = e3 - e2 + d 2 := by dsimp [e3]; ring
  have hid : 90 - ((d 0 - c 0) * 11 + (d 1 - c 1) * 101 + (d 2 - c 2) * 1 + (d 3 - c 3) * 21) =
      90 * (1 - (d 0 + d 1 + d 2 + d 3)) + 90 * d 0 + 90 * c 1 + 90 * d 2 +
        10 * e2 + 70 * e3 + 90 * c 3 := by
    rw [hc0, hc2, show d 3 = e3 + c 3 by linarith]; ring
  have := (hc 1).1; have := (hc 3).1; have := (hd 0).1; have := (hd 2).1; have := (hd 3).1
  have hB0 := sub_nonneg.mpr hdB; ext t; fin_cases t <;> simp [x4P] <;> linarith

private lemma eq_x4Q_of_mem_X4Phys {x : Fin 4 → ℝ} (hx : x ∈ X4Phys)
    (hge : 20 ≤ revenue x ![11, 22, 1, 21]) : x = x4Q := by
  rcases mem_physicalStorageSet_iff.mp hx with ⟨c, d, rfl, hc, hd, hsoc, hdB, hbal⟩
  let e2 := (c 0 - d 0) + (c 1 - d 1)
  have he2 : 0 ≤ e2 := by dsimp [e2]; rw [← soc2_fin4]; exact (hsoc 2).1
  have hbal' : e2 + (c 2 - d 2) + (c 3 - d 3) = 0 := by
    dsimp [e2]; rw [socTrajectory_last, Fin.sum_univ_four] at hbal; linarith
  rw [revenue_eq_sum] at hge
  simp only [Fin.sum_univ_four, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons] at hdB hge
  have hc0 : c 0 = e2 + d 0 + d 1 - c 1 := by dsimp [e2]; ring
  have hc2 : c 2 = d 3 - c 3 - e2 + d 2 := by linarith
  have hid : 20 - ((d 0 - c 0) * 11 + (d 1 - c 1) * 22 + (d 2 - c 2) * 1 + (d 3 - c 3) * 21) =
      20 * (1 - (d 0 + d 1 + d 2 + d 3)) + 20 * d 0 + 9 * d 1 + 20 * d 2 +
        11 * c 1 + 10 * e2 + 20 * c 3 := by rw [hc0, hc2]; ring
  have := (hc 1).1; have := (hc 3).1; have := (hd 0).1
  have := (hd 1).1; have := (hd 2).1; have := (hd 3).1
  have hB0 := sub_nonneg.mpr hdB; ext t; fin_cases t <;> simp [x4Q] <;> linarith

private lemma canonicalGreedySchedule_x4_p :
    canonicalGreedySchedule 1 1 1 1 (![11, 101, 1, 21] : Fin 4 → ℝ) = ![0, 1, -1, 0] := by
  let p : Fin 4 → ℝ := ![11, 101, 1, 21]
  have hτ0 : Tuple.sort p 0 = 2 := tupleSort_zero_eq_of_unique (p := p) (iMin := 2)
    fun j hj ↦ by fin_cases j <;> first | exact absurd rfl hj | norm_num [p]
  have hσ0 : Tuple.sortDesc p 0 = 1 := tupleSortDesc_zero_eq_of_unique (p := p) (iMax := 1)
    fun j hj ↦ by fin_cases j <;> first | exact absurd rfl hj | norm_num [p]
  have hcell (i j : Fin 4) : pairCellCap 1 1 1 (maxTradedMass 4 1 1 1 1) i j =
      if i = 0 ∧ j = 0 then 1 else 0 := by
    rw [show maxTradedMass 4 1 1 1 1 = 1 by norm_num [maxTradedMass_def], pairCellCap_apply]
    fin_cases i <;> fin_cases j <;> simp [slotCumCap_apply]
  have hm : greedyPairTransport 1 1 1 1 (Tuple.sortDesc p) (Tuple.sort p) p =
      fun a b ↦ if a = 2 ∧ b = 1 then 1 else 0 := by
    ext a b; rw [greedyPairTransport_apply, hcell]
    have ha : (Tuple.sort p).symm a = 0 ↔ a = 2 := by rw [← hτ0, Equiv.symm_apply_eq]
    have hb : (Tuple.sortDesc p).symm b = 0 ↔ b = 1 := by rw [← hσ0, Equiv.symm_apply_eq]
    by_cases h1 : a = 2 ∧ b = 1
    · rcases h1 with ⟨rfl, rfl⟩; simp [ha.mpr rfl, hb.mpr rfl, p]
    · simp [h1, mt (ha.and hb).mp h1]
  rw [canonicalGreedySchedule_def, greedyPairSchedule_def, hm]
  ext t; rw [transportSchedule_apply]; fin_cases t <;> simp

/-- **Section IV.C & Conclusion intra-day SoC-binding counterexample**: on the 4-interval
lossless battery `Pmax = 1, Δt = 1, Emax = 1, e₀ = 0, η = 1, B = 1`, the price vectors
`p = ![11, 101, 1, 21]` and `q = ![11, 22, 1, 21]` induce the exact same strict ordering and
profitable pairs, yet `canonicalGreedySchedule` is infeasible on both `physicalStorageSet` and
`physicalStorageSetWithExclusion`, the unique optimizers for `p` and `q` differ (`![-1, 1, 0, 0]`
versus `![0, 0, -1, 1]`), and no feasible schedule is simultaneously optimal for `p` and `q`. -/
theorem exists_physical_soc_binding_non_ordinal_witness :
    let X_phys := physicalStorageSet (n := 4) 1 1 1 0 1 1
    let X_excl := physicalStorageSetWithExclusion (n := 4) 1 1 1 0 1 1
    let p : Fin 4 → ℝ := ![11, 101, 1, 21]
    let q : Fin 4 → ℝ := ![11, 22, 1, 21]
    (∀ t, 0 < p t ∧ 0 < q t) ∧
    (∀ i j : Fin 4, p i ≤ p j ↔ q i ≤ q j) ∧
    (∀ i j : Fin 4, 0 < p j - p i / 1 ^ 2 ↔ 0 < q j - q i / 1 ^ 2) ∧
    (canonicalGreedySchedule 1 1 1 1 p ∉ X_phys ∧
      canonicalGreedySchedule 1 1 1 1 p ∉ X_excl) ∧
    (optSchedule X_phys p = ![-1, 1, 0, 0] ∧ optSchedule X_excl p = ![-1, 1, 0, 0]) ∧
    (optSchedule X_phys q = ![0, 0, -1, 1] ∧ optSchedule X_excl q = ![0, 0, -1, 1]) ∧
    (¬ ∃ x ∈ X_phys, revenue x p = supportFun X_phys p ∧
      revenue x q = supportFun X_phys q) ∧
    (¬ ∃ x ∈ X_excl, revenue x p = supportFun X_excl p ∧
      revenue x q = supportFun X_excl q) := by
  dsimp only
  let p : Fin 4 → ℝ := ![11, 101, 1, 21]; let q : Fin 4 → ℝ := ![11, 22, 1, 21]
  have hsub : X4Excl ⊆ X4Phys := physicalStorageSetWithExclusion_subset _ _ _ _ _ _
  have hrev_xp : revenue x4P p = 90 := by norm_num [revenue_eq_sum, Fin.sum_univ_four, x4P, p]
  have hrev_xq : revenue x4Q q = 20 := by norm_num [revenue_eq_sum, Fin.sum_univ_four, x4Q, q]
  have hopt_pp : optSchedule X4Phys p = x4P := optSchedule_eq_of_unique isCompact_X4Phys
    (hsub x4P_mem_X4Excl) fun _ hy hge ↦ eq_x4P_of_mem_X4Phys hy (hrev_xp ▸ hge)
  have hopt_pe : optSchedule X4Excl p = x4P := optSchedule_eq_of_unique isCompact_X4Excl
    x4P_mem_X4Excl fun _ hy hge ↦ eq_x4P_of_mem_X4Phys (hsub hy) (hrev_xp ▸ hge)
  have hopt_qp : optSchedule X4Phys q = x4Q := optSchedule_eq_of_unique isCompact_X4Phys
    (hsub x4Q_mem_X4Excl) fun _ hy hge ↦ eq_x4Q_of_mem_X4Phys hy (hrev_xq ▸ hge)
  have hopt_qe : optSchedule X4Excl q = x4Q := optSchedule_eq_of_unique isCompact_X4Excl
    x4Q_mem_X4Excl fun _ hy hge ↦ eq_x4Q_of_mem_X4Phys (hsub hy) (hrev_xq ▸ hge)
  have hnot_in_phys : canonicalGreedySchedule 1 1 1 1 p ∉ X4Phys := by
    rw [canonicalGreedySchedule_x4_p, mem_physicalStorageSet_iff]
    rintro ⟨c, d, hxdc, _, _, hsoc, _, _⟩
    have hs2 : 0 ≤ (c 0 - d 0) + (c 1 - d 1) := by rw [← soc2_fin4]; exact (hsoc 2).1
    have hx0 : d 0 - c 0 = 0 := (congrFun hxdc 0).symm
    have hx1 : d 1 - c 1 = 1 := (congrFun hxdc 1).symm; linarith
  refine ⟨fun t ↦ by fin_cases t <;> norm_num [p, q],
    fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [p, q],
    fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [p, q],
    ⟨hnot_in_phys, fun h ↦ hnot_in_phys (hsub h)⟩,
    ⟨hopt_pp, hopt_pe⟩, ⟨hopt_qp, hopt_qe⟩, ?_, ?_⟩
  · rintro ⟨x, hx, hp_eq, hq_eq⟩
    rw [← revenue_optSchedule isCompact_X4Phys ⟨x, hx⟩ p, hopt_pp, hrev_xp] at hp_eq
    rw [← revenue_optSchedule isCompact_X4Phys ⟨x, hx⟩ q, hopt_qp, hrev_xq] at hq_eq
    have h0 := congrFun ((eq_x4P_of_mem_X4Phys hx hp_eq.ge).symm.trans
      (eq_x4Q_of_mem_X4Phys hx hq_eq.ge)) 0; norm_num [x4P, x4Q] at h0
  · rintro ⟨x, hx, hp_eq, hq_eq⟩
    rw [← revenue_optSchedule isCompact_X4Excl ⟨x, hx⟩ p, hopt_pe, hrev_xp] at hp_eq
    rw [← revenue_optSchedule isCompact_X4Excl ⟨x, hx⟩ q, hopt_qe, hrev_xq] at hq_eq
    have h0 := congrFun ((eq_x4P_of_mem_X4Phys (hsub hx) hp_eq.ge).symm.trans
      (eq_x4Q_of_mem_X4Phys (hsub hx) hq_eq.ge)) 0; norm_num [x4P, x4Q] at h0

end PhysicalSocBindingCounterexample

end Papers.arxiv_2608_08377
