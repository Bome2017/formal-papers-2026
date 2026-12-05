module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishesh Jain, Dylan King, Clayton Mizgerd,
   "The online monotone array completion problem", arXiv:2606.32015 (v1),
   https://arxiv.org/abs/2606.32015. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Combinatorics.RandomPermutation.Basic
public import PaperLib.Probability.IncreasingSubsequence.Basic
public import Papers.arxiv_2606_32015.Defs

import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists

/-!
# Truncated Patience Sorting, With-Replacement Strategy, and Permutation LIS Counting

Formalization of the with-replacement block setup, the truncated patience sorting strategy $S'_r$,
its admissibility invariant, the truncated patience sorting invariant, and the permutation LIS
counting bound.

## Main declarations

- `Papers.arxiv_2606_32015.patienceStepTrunc`, `Papers.arxiv_2606_32015.patienceListTrunc`,
  `Papers.arxiv_2606_32015.listLNDS`, `Papers.arxiv_2606_32015.listLIS`,
  `Papers.arxiv_2606_32015.length_patienceListTrunc_eq_min_listLNDS`,
  `Papers.arxiv_2606_32015.length_patienceListTrunc_eq_min_listLIS`,
  `Papers.arxiv_2606_32015.listLIS_ofFn_eq_lis_inv_sort`: pure truncated patience sorting on
  lists and its correspondence with $\mathrm{LNDS}$, $\mathrm{LIS}$, and `Equiv.Perm.lis`.
- `Papers.arxiv_2606_32015.repBlockCount`, `Papers.arxiv_2606_32015.repBlockSize`,
  `Papers.arxiv_2606_32015.repBlockOffset`, `Papers.arxiv_2606_32015.repBlockInterval`,
  `Papers.arxiv_2606_32015.sum_repBlockSize_eq`,
  `Papers.arxiv_2606_32015.iUnion_repBlockInterval_eq_Icc`,
  `Papers.arxiv_2606_32015.unif01_repBlockInterval`: balanced block partition of $\{0, \dots,
  n - 1\}$ and $[0, 1]$.
- `Papers.arxiv_2606_32015.repStep`, `Papers.arxiv_2606_32015.repStateOfHist`,
  `Papers.arxiv_2606_32015.repPatienceStrategy`, `Papers.arxiv_2606_32015.blockFilteredSeq`,
  `Papers.arxiv_2606_32015.repStep_isLegalRepMove`,
  `Papers.arxiv_2606_32015.repStateSeq_patience_invariant`: formal construction of $S'_r$ and
  its block-patience admissibility invariant.
- `Papers.arxiv_2606_32015.card_filter_lis_lt_le`,
  `Papers.arxiv_2606_32015.perm_uniformMeasure_real_lis_lt_le`: counting and probability bounds
  for permutations with small longest increasing subsequence.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2606.32015v1`, Section 4,
lines 1354–1550):

- Section 4 block setup and Algorithm:
  `repBlockCount`, `repBlockSize`, `repBlockOffset`, `repBlockInterval`, `repStep`,
  `repPatienceStrategy`.
- Lemma: `repStep_isLegalRepMove`,
  `repStateSeq_patience_invariant`.
- Lemma: `length_patienceListTrunc_eq_min_listLNDS`,
  `length_patienceListTrunc_eq_min_listLIS`.
- Lemma: `card_filter_lis_lt_le`,
  `perm_uniformMeasure_real_lis_lt_le`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Papers.arxiv_2606_32015

/-! ### Pure Truncated Patience Sorting on `List ℝ` -/
section TruncatedPatienceSorting

/-- Auxiliary helper replacing the leftmost element of `xs` strictly exceeding `x` with `x`. -/
noncomputable def patienceReplace (x : ℝ) : List ℝ → List ℝ
  | [] => []
  | a :: as => if x < a then x :: as else a :: patienceReplace x as

private lemma patienceReplace_length (x : ℝ) (xs : List ℝ) :
    (patienceReplace x xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => dsimp only [patienceReplace]; split_ifs <;> simp [ih]

private lemma patienceReplace_spec {x : ℝ} {xs : List ℝ} (hex : ∃ a ∈ xs, x < a) :
    ∃ j : ℕ, j < xs.length ∧ (∀ i < j, ∃ b, xs[i]? = some b ∧ b ≤ x) ∧
      (∃ b, xs[j]? = some b ∧ x < b) ∧ (patienceReplace x xs)[j]? = some x ∧
      (∀ ℓ ≠ j, (patienceReplace x xs)[ℓ]? = xs[ℓ]?) := by
  induction xs with
  | nil => simp at hex
  | cons a as ih =>
    by_cases hxa : x < a
    · refine ⟨0, Nat.zero_lt_succ _, fun _ hi ↦ (Nat.not_lt_zero _ hi).elim,
        ⟨a, rfl, hxa⟩, by simp [patienceReplace, hxa], fun ℓ hℓ ↦ ?_⟩
      cases ℓ with | zero => exact (hℓ rfl).elim | succ _ => simp [patienceReplace, hxa]
    · have hex' : ∃ b ∈ as, x < b := by
        rcases hex with ⟨b, hb, hxb⟩
        rcases List.mem_cons.mp hb with rfl | hb' <;> [exact (hxa hxb).elim; exact ⟨b, hb', hxb⟩]
      obtain ⟨j', hj'len, hlt, hj', hrepl, hother⟩ := ih hex'
      refine ⟨j' + 1, Nat.succ_lt_succ hj'len, fun i hi ↦ ?_, hj', ?_, fun ℓ hℓ ↦ ?_⟩
      · cases i with
        | zero => exact ⟨a, rfl, le_of_not_gt hxa⟩
        | succ i' => exact hlt i' (Nat.lt_of_succ_lt_succ hi)
      · simp [patienceReplace, hxa, hrepl]
      · cases ℓ with
        | zero => simp [patienceReplace, hxa]
        | succ ℓ' => simp [patienceReplace, hxa, hother ℓ' fun h ↦ hℓ (congrArg Nat.succ h)]

private lemma mem_patienceReplace {x y : ℝ} {xs : List ℝ} (hy : y ∈ patienceReplace x xs) :
    y = x ∨ y ∈ xs := by
  induction xs with
  | nil => simp [patienceReplace] at hy
  | cons a as ih =>
    dsimp only [patienceReplace] at hy; split_ifs at hy
    · rcases List.mem_cons.mp hy with rfl | h <;>
        [exact Or.inl rfl; exact Or.inr (List.mem_cons_of_mem a h)]
    · rcases List.mem_cons.mp hy with rfl | h <;>
        [exact Or.inr List.mem_cons_self; exact (ih h).imp id (List.mem_cons_of_mem a)]

/-- One step of truncated patience sorting with capacity `s`: replaces the leftmost element
strictly greater than `x` in `xs` with `x`; if none exists and `xs.length < s`, appends `x`;
otherwise leaves `xs` unchanged. -/
noncomputable def patienceStepTrunc (s : ℕ) (xs : List ℝ) (x : ℝ) : List ℝ := by
  classical
  exact if ∃ a ∈ xs, x < a then patienceReplace x xs else if xs.length < s then xs ++ [x] else xs

/-- Iterated truncated patience sorting with capacity `s` starting from the empty list. -/
noncomputable def patienceListTrunc (s : ℕ) (xs : List ℝ) : List ℝ :=
  xs.foldl (patienceStepTrunc s) []
lemma patienceListTrunc_def (s : ℕ) (xs : List ℝ) :
    patienceListTrunc s xs = xs.foldl (patienceStepTrunc s) [] := rfl
@[simp] lemma patienceListTrunc_nil (s : ℕ) : patienceListTrunc s [] = [] := rfl

lemma patienceListTrunc_append (s : ℕ) (xs ys : List ℝ) :
    patienceListTrunc s (xs ++ ys) = ys.foldl (patienceStepTrunc s) (patienceListTrunc s xs) := by
  simp [patienceListTrunc_def, List.foldl_append]

lemma patienceListTrunc_concat (s : ℕ) (xs : List ℝ) (x : ℝ) :
    patienceListTrunc s (xs ++ [x]) = patienceStepTrunc s (patienceListTrunc s xs) x := by
  simp [patienceListTrunc_append]

lemma mem_patienceStepTrunc {s : ℕ} {xs : List ℝ} {x y : ℝ}
    (hy : y ∈ patienceStepTrunc s xs x) : y = x ∨ y ∈ xs := by
  dsimp only [patienceStepTrunc] at hy; split_ifs at hy
  · exact mem_patienceReplace hy
  · rw [List.mem_append, List.mem_singleton] at hy; exact hy.symm
  · exact Or.inr hy

lemma mem_patienceListTrunc_subset {s : ℕ} {xs : List ℝ} :
    ∀ {y : ℝ}, y ∈ patienceListTrunc s xs → y ∈ xs := by
  induction xs using List.reverseRecOn with
  | nil => simp
  | append_singleton xs x ih =>
    intro y hy; rw [patienceListTrunc_concat] at hy
    rcases mem_patienceStepTrunc hy with rfl | hmem <;>
      [simp; exact List.mem_append_left [x] (ih hmem)]

lemma length_patienceStepTrunc_ge (s : ℕ) (xs : List ℝ) (x : ℝ) :
    xs.length ≤ (patienceStepTrunc s xs x).length := by
  dsimp only [patienceStepTrunc]; split_ifs <;> simp [patienceReplace_length]

lemma length_patienceStepTrunc_le {s : ℕ} {xs : List ℝ} (hxs : xs.length ≤ s) (x : ℝ) :
    (patienceStepTrunc s xs x).length ≤ s := by
  dsimp only [patienceStepTrunc]; split_ifs with h1 h2
  · simpa [patienceReplace_length] using hxs
  · simp; omega
  · exact hxs

lemma length_patienceListTrunc_le (s : ℕ) (xs : List ℝ) :
    (patienceListTrunc s xs).length ≤ s := by
  induction xs using List.reverseRecOn with
  | nil => simp
  | append_singleton _ x ih =>
    rw [patienceListTrunc_concat]; exact length_patienceStepTrunc_le ih x

lemma length_patienceListTrunc_mono_prefix (s : ℕ) (xs ys : List ℝ) :
    (patienceListTrunc s xs).length ≤ (patienceListTrunc s (xs ++ ys)).length := by
  rw [patienceListTrunc_append]; induction ys using List.reverseRecOn with
  | nil => simp
  | append_singleton _ y ih =>
    rw [List.foldl_append]; exact ih.trans (length_patienceStepTrunc_ge s _ y)

private lemma getElem_eq_of_getElem?_eq {l : List ℝ} {i : ℕ} {hi : i < l.length} {v : ℝ}
    (h : l[i]? = some v) : l[i] = v := Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans h)

lemma pairwise_patienceStepTrunc {s : ℕ} {xs : List ℝ} {x : ℝ}
    (hxs : xs.Pairwise (· ≤ ·)) : (patienceStepTrunc s xs x).Pairwise (· ≤ ·) := by
  dsimp only [patienceStepTrunc]; split_ifs with hex _
  · obtain ⟨j, _, hlt, ⟨_, hjb, hxb⟩, hrepl, hother⟩ := patienceReplace_spec hex
    rw [List.pairwise_iff_getElem] at hxs ⊢; intro i k hi hk hik
    have hlen : (patienceReplace x xs).length = xs.length := patienceReplace_length x xs
    have hi' : i < xs.length := hlen ▸ hi; have hk' : k < xs.length := hlen ▸ hk
    by_cases hij : i = j
    · subst hij
      rw [getElem_eq_of_getElem?_eq hrepl,
        getElem_eq_of_getElem?_eq ((hother k hik.ne').trans (List.getElem?_eq_getElem hk'))]
      exact hxb.le.trans ((getElem_eq_of_getElem?_eq hjb) ▸ hxs i k hi' hk' hik)
    · have hzi : (patienceReplace x xs)[i] = xs[i] :=
        getElem_eq_of_getElem?_eq ((hother i hij).trans (List.getElem?_eq_getElem hi'))
      by_cases hkj : k = j
      · subst hkj; obtain ⟨_, hic, hcx⟩ := hlt i (lt_of_le_of_ne (le_of_lt hik) hij)
        rw [hzi, getElem_eq_of_getElem?_eq hrepl]; exact (getElem_eq_of_getElem?_eq hic).symm ▸ hcx
      · rw [hzi, getElem_eq_of_getElem?_eq ((hother k hkj).trans (List.getElem?_eq_getElem hk'))]
        exact hxs i k hi' hk' hik
  · rw [List.pairwise_append]; refine ⟨hxs, List.pairwise_singleton _ _, fun a ha b hb ↦ ?_⟩
    rw [List.mem_singleton] at hb; subst hb; exact not_lt.mp fun hlt ↦ hex ⟨a, ha, hlt⟩
  · exact hxs

lemma pairwise_patienceListTrunc (s : ℕ) (xs : List ℝ) :
    (patienceListTrunc s xs).Pairwise (· ≤ ·) := by
  induction xs using List.reverseRecOn with
  | nil => simp
  | append_singleton xs x ih => rw [patienceListTrunc_concat]; exact pairwise_patienceStepTrunc ih

/-- Length of the longest weakly nondecreasing subsequence of `xs`. -/
noncomputable def listLNDS (xs : List ℝ) : ℕ := by
  classical
  exact (xs.sublists.toFinset.filter fun sub ↦ sub.Pairwise (· ≤ ·)).sup List.length
lemma listLNDS_def (xs : List ℝ) : listLNDS xs = by
    classical
    exact (xs.sublists.toFinset.filter fun s ↦ s.Pairwise (· ≤ ·)).sup List.length := rfl

/-- Length of the longest strictly increasing subsequence of `xs`. -/
noncomputable def listLIS (xs : List ℝ) : ℕ := by
  classical
  exact (xs.sublists.toFinset.filter fun sub ↦ sub.Pairwise (· < ·)).sup List.length
lemma listLIS_def (xs : List ℝ) : listLIS xs = by
    classical
    exact (xs.sublists.toFinset.filter fun s ↦ s.Pairwise (· < ·)).sup List.length := rfl

lemma length_le_listLNDS {sub xs : List ℝ} (hsub : List.Sublist sub xs)
    (hp : sub.Pairwise (· ≤ ·)) : sub.length ≤ listLNDS xs := by
  classical
  exact Finset.le_sup (f := List.length)
    (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_sublists.mpr hsub), hp⟩)

lemma length_le_listLIS {sub xs : List ℝ} (hsub : List.Sublist sub xs)
    (hp : sub.Pairwise (· < ·)) : sub.length ≤ listLIS xs := by
  classical
  exact Finset.le_sup (f := List.length)
    (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_sublists.mpr hsub), hp⟩)

lemma exists_sublist_length_eq_listLNDS (xs : List ℝ) :
    ∃ sub : List ℝ, List.Sublist sub xs ∧ sub.Pairwise (· ≤ ·) ∧ sub.length = listLNDS xs := by
  classical
  have hne : ([] : List ℝ) ∈ xs.sublists.toFinset.filter fun s ↦ s.Pairwise (· ≤ ·) :=
    Finset.mem_filter.mpr
      ⟨List.mem_toFinset.mpr (List.mem_sublists.mpr (List.nil_sublist _)), List.Pairwise.nil⟩
  obtain ⟨sub, hmem, hlen⟩ := Finset.exists_mem_eq_sup _ ⟨[], hne⟩ List.length
  rw [Finset.mem_filter, List.mem_toFinset, List.mem_sublists] at hmem
  exact ⟨sub, hmem.1, hmem.2, hlen.symm⟩

lemma exists_sublist_length_eq_listLIS (xs : List ℝ) :
    ∃ sub : List ℝ, List.Sublist sub xs ∧ sub.Pairwise (· < ·) ∧ sub.length = listLIS xs := by
  classical
  have hne : ([] : List ℝ) ∈ xs.sublists.toFinset.filter fun s ↦ s.Pairwise (· < ·) :=
    Finset.mem_filter.mpr
      ⟨List.mem_toFinset.mpr (List.mem_sublists.mpr (List.nil_sublist _)), List.Pairwise.nil⟩
  obtain ⟨sub, hmem, hlen⟩ := Finset.exists_mem_eq_sup _ ⟨[], hne⟩ List.length
  rw [Finset.mem_filter, List.mem_toFinset, List.mem_sublists] at hmem
  exact ⟨sub, hmem.1, hmem.2, hlen.symm⟩

lemma listLIS_le_listLNDS (xs : List ℝ) : listLIS xs ≤ listLNDS xs := by
  obtain ⟨sub, hsub, hp, hlen⟩ := exists_sublist_length_eq_listLIS xs
  exact hlen ▸ length_le_listLNDS hsub (hp.imp fun h ↦ h.le)

private lemma pairwise_lt_of_nodup_of_pairwise_le {sub : List ℝ} (hnd : sub.Nodup)
    (hle : sub.Pairwise (· ≤ ·)) : sub.Pairwise (· < ·) := by
  induction sub with
  | nil => exact List.Pairwise.nil
  | cons _ _ ih =>
    rw [List.nodup_cons] at hnd; rw [List.pairwise_cons] at hle ⊢
    exact ⟨fun b hb ↦ lt_of_le_of_ne (hle.1 b hb) fun hab ↦ hnd.1 (hab ▸ hb), ih hnd.2 hle.2⟩

lemma listLNDS_eq_listLIS_of_nodup {xs : List ℝ} (hxs : xs.Nodup) : listLNDS xs = listLIS xs := by
  refine le_antisymm ?_ (listLIS_le_listLNDS xs)
  obtain ⟨sub, hsub, hp, hlen⟩ := exists_sublist_length_eq_listLNDS xs
  exact hlen ▸ length_le_listLIS hsub (pairwise_lt_of_nodup_of_pairwise_le (hsub.nodup hxs) hp)

lemma listLIS_append_ge_right (xs ys : List ℝ) : listLIS ys ≤ listLIS (xs ++ ys) := by
  obtain ⟨sub, hsub, hp, hlen⟩ := exists_sublist_length_eq_listLIS ys
  exact hlen ▸ length_le_listLIS (hsub.trans (List.sublist_append_right xs ys)) hp

lemma listLNDS_append_ge_right (xs ys : List ℝ) : listLNDS ys ≤ listLNDS (xs ++ ys) := by
  obtain ⟨sub, hsub, hp, hlen⟩ := exists_sublist_length_eq_listLNDS ys
  exact hlen ▸ length_le_listLNDS (hsub.trans (List.sublist_append_right xs ys)) hp

private lemma pairwise_append_singleton_iff {sub : List ℝ} {x : ℝ} :
    (sub ++ [x]).Pairwise (· ≤ ·) ↔ sub.Pairwise (· ≤ ·) ∧ ∀ y ∈ sub, y ≤ x := by
  rw [List.pairwise_append]; simp

private lemma mem_le_getLast_of_pairwise {sub : List ℝ} (hp : sub.Pairwise (· ≤ ·)) {y : ℝ}
    (hy : sub.getLast? = some y) : ∀ z ∈ sub, z ≤ y := by
  induction sub with
  | nil => simp at hy
  | cons _ as ih =>
    cases as with
    | nil => simp only [List.getLast?_singleton, Option.some.injEq] at hy; subst hy; simp
    | cons b bs =>
      rw [List.pairwise_cons] at hp; have hy' : (b :: bs).getLast? = some y := by simpa using hy
      intro z hz; rcases List.mem_cons.mp hz with rfl | hmem
      · exact hp.1 y (List.mem_of_mem_getLast? hy')
      · exact ih hp.2 hy' z hmem

private lemma sublist_append_singleton_cases {sub xs : List ℝ} {x : ℝ}
    (h : List.Sublist sub (xs ++ [x])) :
    List.Sublist sub xs ∨ ∃ sub₀ : List ℝ, List.Sublist sub₀ xs ∧ sub = sub₀ ++ [x] := by
  rcases List.sublist_append_iff.mp h with ⟨l₁, _, h_eq, hl₁, hl₂⟩
  cases hl₂ with
  | cons _ hl₂' => exact Or.inl (by simpa [List.sublist_nil.mp hl₂', h_eq] using hl₁)
  | cons_cons _ hl₂' => exact Or.inr ⟨l₁, hl₁, by rw [List.sublist_nil.mp hl₂'] at h_eq; exact h_eq⟩

private lemma getLast?_eq_some_of_length_succ {l : List ℝ} {k : ℕ} (hk : l.length = k + 1) :
    ∃ z, l.getLast? = some z := by
  cases h : l.getLast? with
  | none => simp [List.getLast?_eq_none_iff] at h; simp [h] at hk
  | some z => exact ⟨z, rfl⟩

private lemma patienceStep_append_witness {xs sub₀ : List ℝ} {b x : ℝ} {ℓ' : ℕ}
    (hsub₀ : List.Sublist sub₀ xs) (hp₀ : sub₀.Pairwise (· ≤ ·)) (hlen₀ : sub₀.length = ℓ' + 1)
    (hy₀ : sub₀.getLast? = some b) (hbx : b ≤ x) :
    ∃ sub : List ℝ, List.Sublist sub (xs ++ [x]) ∧ sub.Pairwise (· ≤ ·) ∧
      sub.length = ℓ' + 2 ∧ sub.getLast? = some x :=
  ⟨sub₀ ++ [x], hsub₀.append (List.Sublist.refl [x]), pairwise_append_singleton_iff.mpr
    ⟨hp₀, fun z hz ↦ (mem_le_getLast_of_pairwise hp₀ hy₀ z hz).trans hbx⟩, by simp [hlen₀], by simp⟩

private lemma patienceListTrunc_invariant (s : ℕ) (xs : List ℝ) :
    (∀ ℓ < s, ∀ a, (patienceListTrunc s xs)[ℓ]? = some a →
      ∃ sub : List ℝ, List.Sublist sub xs ∧ sub.Pairwise (· ≤ ·) ∧ sub.length = ℓ + 1 ∧
        sub.getLast? = some a) ∧
    (∀ ℓ < s, ∀ sub : List ℝ, List.Sublist sub xs → sub.Pairwise (· ≤ ·) →
      sub.length = ℓ + 1 → ∀ y, sub.getLast? = some y →
      ∃ a, (patienceListTrunc s xs)[ℓ]? = some a ∧ a ≤ y) := by
  induction xs using List.reverseRecOn with
  | nil =>
    refine ⟨fun _ _ _ ha ↦ by simp at ha, fun _ _ _ hsub _ hlen _ _ ↦ ?_⟩
    rw [List.sublist_nil] at hsub; subst hsub; simp at hlen
  | append_singleton xs x ih =>
    rcases ih with ⟨ihB, ihC⟩; set ps := patienceListTrunc s xs
    have hps_pw : ps.Pairwise (· ≤ ·) := pairwise_patienceListTrunc s xs
    have hps_len : ps.length ≤ s := length_patienceListTrunc_le s xs
    rw [patienceListTrunc_concat]; dsimp only [patienceStepTrunc]; split_ifs with hex hlt
    · obtain ⟨j, hjlen, hlt_j, hj, hrepl, hother⟩ := patienceReplace_spec hex
      refine ⟨fun ℓ hℓ a ha ↦ ?_, fun ℓ hℓ sub hsub hp hlen y hy ↦ ?_⟩
      · by_cases hℓj : ℓ = j
        · subst hℓj; rw [Option.some.inj (ha.symm.trans hrepl)]
          cases ℓ with
          | zero => exact ⟨[x], List.singleton_sublist.mpr (by simp),
              List.pairwise_singleton _ _, rfl, rfl⟩
          | succ ℓ' =>
            obtain ⟨b, hb_get, hbx⟩ := hlt_j ℓ' (Nat.lt_succ_self _)
            obtain ⟨sub₀, hsub₀, hp₀, hlen₀, hy₀⟩ :=
              ihB ℓ' (lt_trans (Nat.lt_succ_self _) hℓ) b hb_get
            exact patienceStep_append_witness hsub₀ hp₀ hlen₀ hy₀ hbx
        · rw [hother ℓ hℓj] at ha; obtain ⟨sub₀, hsub₀, hp₀, hlen₀, hy₀⟩ := ihB ℓ hℓ a ha
          exact ⟨sub₀, hsub₀.trans (List.sublist_append_left xs [x]), hp₀, hlen₀, hy₀⟩
      · rcases sublist_append_singleton_cases hsub with hsub₀ | ⟨l₁, hl₁, hsub_eq⟩
        · obtain ⟨a, ha_get, hay⟩ := ihC ℓ hℓ sub hsub₀ hp hlen y hy
          by_cases hℓj : ℓ = j
          · subst hℓj; obtain ⟨b, hjb, hxb⟩ := hj; rw [ha_get] at hjb
            exact ⟨x, hrepl, hxb.le.trans ((Option.some.inj hjb) ▸ hay)⟩
          · exact ⟨a, by rw [hother ℓ hℓj]; exact ha_get, hay⟩
        · rw [hsub_eq] at hp hlen hy
          have hyx : y = x := Option.some.inj (hy.symm.trans (by simp)); rw [hyx]
          obtain ⟨hp₁, hle₁⟩ := pairwise_append_singleton_iff.mp hp
          cases ℓ with
          | zero =>
            by_cases hj0 : j = 0
            · subst hj0; exact ⟨x, hrepl, le_rfl⟩
            · obtain ⟨b, hb_get, hbx⟩ := hlt_j 0 (Nat.pos_of_ne_zero hj0)
              exact ⟨b, by rw [hother 0 (Ne.symm hj0)]; exact hb_get, hbx⟩
          | succ ℓ' =>
            have hl₁_len : l₁.length = ℓ' + 1 := by simpa using hlen
            obtain ⟨z, hz⟩ := getLast?_eq_some_of_length_succ hl₁_len
            have hzx : z ≤ x := hle₁ z (List.mem_of_mem_getLast? hz)
            obtain ⟨a, ha_get, haz⟩ :=
              ihC ℓ' (lt_trans (Nat.lt_succ_self _) hℓ) l₁ hl₁ hp₁ hl₁_len z hz
            have hℓ'len : ℓ' < ps.length := (List.getElem?_eq_some_iff.mp ha_get).1
            have ha_eq : ps[ℓ'] = a := getElem_eq_of_getElem?_eq ha_get
            have hℓ'ltj : ℓ' < j := by
              by_contra hnot; have hjle : j ≤ ℓ' := le_of_not_gt hnot
              obtain ⟨b, hjb, hxb⟩ := hj; have hjb_eq : ps[j] = b := getElem_eq_of_getElem?_eq hjb
              rw [List.pairwise_iff_getElem] at hps_pw
              have hle_pw : ps[j] ≤ ps[ℓ'] := by
                rcases hjle.eq_or_lt with heq | hlt' <;>
                  [exact heq ▸ le_rfl; exact hps_pw j ℓ' hjlen hℓ'len hlt']
              linarith [haz.trans hzx]
            rcases (Nat.succ_le_of_lt hℓ'ltj).eq_or_lt with hEq | hLt
            · rw [show ℓ' + 1 = j from hEq]; exact ⟨x, hrepl, le_rfl⟩
            · obtain ⟨b, hbb, hbx⟩ := hlt_j (ℓ' + 1) hLt
              exact ⟨b, by rw [hother (ℓ' + 1) hLt.ne]; exact hbb, hbx⟩
    · refine ⟨fun ℓ hℓ a ha ↦ ?_, fun ℓ hℓ sub hsub hp hlen y hy ↦ ?_⟩
      · have hlen_lt : ℓ < ps.length + 1 := by simpa using (List.getElem?_eq_some_iff.mp ha).1
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hlen_lt) with hlt_ps | rfl
        · rw [List.getElem?_append_left hlt_ps] at ha
          obtain ⟨sub₀, hsub₀, hp₀, hlen₀, hy₀⟩ := ihB ℓ hℓ a ha
          exact ⟨sub₀, hsub₀.trans (List.sublist_append_left xs [x]), hp₀, hlen₀, hy₀⟩
        · rw [List.getElem?_append_right le_rfl, Nat.sub_self] at ha
          simp only [List.getElem?_cons_zero, Option.some.injEq] at ha; rw [← ha]
          cases hps0 : ps.length with
          | zero => exact ⟨[x], List.singleton_sublist.mpr (by simp),
              List.pairwise_singleton _ _, by simp, rfl⟩
          | succ m =>
            have hm_len : m < ps.length := by omega
            obtain ⟨sub₀, hsub₀, hp₀, hlen₀, hy₀⟩ :=
              ihB m (lt_of_lt_of_le hm_len hps_len) ps[m] (List.getElem?_eq_getElem hm_len)
            have hmx : ps[m] ≤ x := not_lt.mp fun hlt' ↦ hex ⟨ps[m], List.getElem_mem hm_len, hlt'⟩
            simpa [hps0] using patienceStep_append_witness hsub₀ hp₀ hlen₀ hy₀ hmx
      · rcases sublist_append_singleton_cases hsub with hsub₀ | ⟨l₁, hl₁, hsub_eq⟩
        · obtain ⟨a, ha_get, hay⟩ := ihC ℓ hℓ sub hsub₀ hp hlen y hy
          exact ⟨a, (List.getElem?_append_left (List.getElem?_eq_some_iff.mp ha_get).1).trans
            ha_get, hay⟩
        · rw [hsub_eq] at hp hlen hy
          have hyx : y = x := Option.some.inj (hy.symm.trans (by simp)); rw [hyx]
          obtain ⟨hp₁, _⟩ := pairwise_append_singleton_iff.mp hp
          cases ℓ with
          | zero =>
            cases hps0 : ps.length with
            | zero => simp [show patienceListTrunc s xs = [] from List.length_eq_zero_iff.mp hps0]
            | succ _ =>
              have h0_ps : 0 < ps.length := by omega
              exact ⟨ps[0], by rw [List.getElem?_append_left h0_ps, List.getElem?_eq_getElem h0_ps],
                not_lt.mp fun hlt' ↦ hex ⟨ps[0], List.getElem_mem h0_ps, hlt'⟩⟩
          | succ ℓ' =>
            have hl₁_len : l₁.length = ℓ' + 1 := by simpa using hlen
            obtain ⟨z, hz⟩ := getLast?_eq_some_of_length_succ hl₁_len
            obtain ⟨a, ha_get, _⟩ :=
              ihC ℓ' (lt_trans (Nat.lt_succ_self _) hℓ) l₁ hl₁ hp₁ hl₁_len z hz
            have hℓ'len : ℓ' < ps.length := (List.getElem?_eq_some_iff.mp ha_get).1
            rcases lt_or_eq_of_le (Nat.succ_le_of_lt hℓ'len) with hlt_ps | heq_ps
            · exact ⟨ps[ℓ' + 1],
                by rw [List.getElem?_append_left hlt_ps, List.getElem?_eq_getElem hlt_ps],
                not_lt.mp fun hlt' ↦ hex ⟨ps[ℓ' + 1], List.getElem_mem hlt_ps, hlt'⟩⟩
            · exact ⟨x, by rw [List.getElem?_append_right heq_ps.ge, heq_ps, Nat.sub_self]; simp,
                le_rfl⟩
    · have hps_eq : ps.length = s := le_antisymm hps_len (not_lt.mp hlt)
      refine ⟨fun ℓ hℓ a ha ↦ ?_, fun ℓ hℓ sub hsub hp hlen y hy ↦ ?_⟩
      · obtain ⟨sub₀, hsub₀, hp₀, hlen₀, hy₀⟩ := ihB ℓ hℓ a ha
        exact ⟨sub₀, hsub₀.trans (List.sublist_append_left xs [x]), hp₀, hlen₀, hy₀⟩
      · have hℓ_ps : ℓ < ps.length := hps_eq.symm ▸ hℓ
        rcases sublist_append_singleton_cases hsub with hsub₀ | ⟨_, _, hsub_eq⟩
        · exact ihC ℓ hℓ sub hsub₀ hp hlen y hy
        · rw [hsub_eq] at hy
          have hyx : y = x := Option.some.inj (hy.symm.trans (by simp)); rw [hyx]
          exact ⟨ps[ℓ], List.getElem?_eq_getElem hℓ_ps,
            not_lt.mp fun hlt' ↦ hex ⟨ps[ℓ], List.getElem_mem hℓ_ps, hlt'⟩⟩

/-- Truncated patience sorting length equals `min s (listLNDS xs)` for all `xs : List ℝ` and
`s : ℕ`. -/
theorem length_patienceListTrunc_eq_min_listLNDS (s : ℕ) (xs : List ℝ) :
    (patienceListTrunc s xs).length = min s (listLNDS xs) := by
  have hinv := patienceListTrunc_invariant s xs
  refine le_antisymm (le_min (length_patienceListTrunc_le s xs) ?_) ?_
  · cases hlen : (patienceListTrunc s xs).length with
    | zero => exact Nat.zero_le _
    | succ k =>
      have hk_len : k < (patienceListTrunc s xs).length := by omega
      obtain ⟨sub, hsub, hp, hsub_len, _⟩ := hinv.1 k
        (lt_of_lt_of_le hk_len (length_patienceListTrunc_le s xs))
        (patienceListTrunc s xs)[k] (List.getElem?_eq_getElem hk_len)
      exact hsub_len ▸ length_le_listLNDS hsub hp
  · obtain ⟨sub, hsub, hp, hsub_len⟩ := exists_sublist_length_eq_listLNDS xs; rw [← hsub_len]
    cases hm : min s sub.length with
    | zero => exact Nat.zero_le _
    | succ k =>
      have hk_s : k < s := (by omega); have hk_sub : k + 1 ≤ sub.length := (by omega)
      let sub' := sub.take (k + 1)
      obtain ⟨y, hy⟩ := getLast?_eq_some_of_length_succ (List.length_take_of_le hk_sub)
      obtain ⟨a, ha, _⟩ := hinv.2 k hk_s sub' ((List.take_sublist _ _).trans hsub)
        (List.Pairwise.sublist (List.take_sublist _ _) hp) (List.length_take_of_le hk_sub) y hy
      have hk_ps : k < (patienceListTrunc s xs).length := (List.getElem?_eq_some_iff.mp ha).1
      omega

/-- Truncated patience sorting invariant for duplicate-free lists: `(patienceListTrunc s xs).length`
equals `min s (listLIS xs)` whenever `xs.Nodup`. -/
theorem length_patienceListTrunc_eq_min_listLIS (s : ℕ) {xs : List ℝ} (hxs : xs.Nodup) :
    (patienceListTrunc s xs).length = min s (listLIS xs) := by
  rw [length_patienceListTrunc_eq_min_listLNDS, listLNDS_eq_listLIS_of_nodup hxs]

lemma length_patienceListTrunc_mono_suffix (s : ℕ) (xs ys : List ℝ) :
    (patienceListTrunc s ys).length ≤ (patienceListTrunc s (xs ++ ys)).length := by
  rw [length_patienceListTrunc_eq_min_listLNDS, length_patienceListTrunc_eq_min_listLNDS]
  exact min_le_min_left s (listLNDS_append_ge_right xs ys)

private lemma sublist_iff_exists_strictMono_ofFn {K : ℕ} {f : Fin K → ℝ} {sub : List ℝ} :
    List.Sublist sub (List.ofFn f) ↔
      ∃ (k : ℕ) (idx : Fin k → Fin K), StrictMono idx ∧ sub = List.ofFn (f ∘ idx) := by
  rw [List.sublist_iff_exists_orderEmbedding_getElem?_eq]; constructor
  · rintro ⟨g, hg⟩
    refine ⟨sub.length, fun i ↦ ⟨g i.val, ?_⟩, fun _ _ h ↦ Fin.mk_lt_mk.mpr (g.strictMono h),
        List.ext_getElem? fun i ↦ ?_⟩
    · have h1 : sub[i.val]? = some sub[i.val] := List.getElem?_eq_getElem i.isLt
      rw [hg i.val] at h1; simpa [List.length_ofFn] using (List.getElem?_eq_some_iff.mp h1).1
    · by_cases hi : i < sub.length
      · have hs : (List.ofFn f)[g i]? = some sub[i] :=
          (hg i).symm.trans (List.getElem?_eq_getElem hi)
        have hlen : g i < K := by simpa [List.length_ofFn] using (List.getElem?_eq_some_iff.mp hs).1
        rw [hg i, List.getElem?_eq_getElem (by simp [List.length_ofFn, hlen]),
          List.getElem?_eq_getElem (by simp [List.length_ofFn, hi])]; simp
      · rw [List.getElem?_eq_none (not_lt.mp hi),
          List.getElem?_eq_none (by simp only [List.length_ofFn]; exact not_lt.mp hi)]
  · rintro ⟨k, idx, hidx, rfl⟩
    let fn : ℕ → ℕ := fun i ↦ if h : i < k then (idx ⟨i, h⟩).val else K + i
    have hfn : StrictMono fn := fun a b hab ↦ by
      dsimp only [fn]; split_ifs with ha hb hb
      · exact hidx (Fin.mk_lt_mk.mpr hab)
      · exact (idx ⟨a, ha⟩).isLt.trans_le (Nat.le_add_right K b)
      · omega
      · omega
    refine ⟨OrderEmbedding.ofStrictMono fn hfn, fun i ↦ ?_⟩; rw [OrderEmbedding.coe_ofStrictMono]
    by_cases hi : i < k
    · rw [show fn i = (idx ⟨i, hi⟩).val from by simp [fn, hi],
        List.getElem?_eq_getElem (by simp [List.length_ofFn, hi]),
        List.getElem?_eq_getElem (by simp [List.length_ofFn])]; simp
    · rw [List.getElem?_eq_none (by simp only [List.length_ofFn]; exact not_lt.mp hi),
        List.getElem?_eq_none (by simp [List.length_ofFn, show K ≤ fn i from by simp [fn, hi]])]

/-- For an injective tuple `x : Fin K → ℝ`, the longest strictly increasing subsequence length of
`List.ofFn x` coincides with `((Tuple.sort x)⁻¹).lis`. -/
theorem listLIS_ofFn_eq_lis_inv_sort {K : ℕ} {x : Fin K → ℝ} (hx : Function.Injective x) :
    listLIS (List.ofFn x) = ((Tuple.sort x)⁻¹).lis := by
  let σ : Equiv.Perm (Fin K) := Tuple.sort x
  have hxσ : StrictMono (x ∘ σ) :=
    (Tuple.monotone_sort x).strictMono_of_injective (hx.comp σ.injective)
  have hrel : ∀ i j : Fin K, x i < x j ↔ σ⁻¹ i < σ⁻¹ j := fun i j ↦ by
    change x i < x j ↔ σ.symm i < σ.symm j; rw [← hxσ.lt_iff_lt]; simp [σ]
  refine le_antisymm ?_ ?_
  · obtain ⟨sub, hsub, hp, hlen⟩ := exists_sublist_length_eq_listLIS (List.ofFn x)
    obtain ⟨k, idx, hidx, rfl⟩ := sublist_iff_exists_strictMono_ofFn.mp hsub
    rw [List.pairwise_ofFn] at hp; rw [← hlen, List.length_ofFn]
    exact (Equiv.Perm.le_lis_iff_exists_strictMono σ⁻¹ k).mpr
      ⟨idx, hidx, fun _ _ h ↦ (hrel _ _).mp (hp h)⟩
  · obtain ⟨idx, hidx, hσidx⟩ := (Equiv.Perm.le_lis_iff_exists_strictMono σ⁻¹ (σ⁻¹).lis).mp le_rfl
    have hp : (List.ofFn (x ∘ idx)).Pairwise (· < ·) :=
      List.pairwise_ofFn.mpr fun _ _ h ↦ (hrel _ _).mpr (hσidx h)
    simpa [List.length_ofFn] using
      length_le_listLIS (sublist_iff_exists_strictMono_ofFn.mpr ⟨_, idx, hidx, rfl⟩) hp

end TruncatedPatienceSorting
/-! ### Balanced Block Partition -/
section BalancedBlockPartition

/-- Number of blocks $m = \lfloor n / r \rfloor$ in the balanced block partition. -/
def repBlockCount (n r : ℕ) : ℕ := n / r
lemma repBlockCount_def (n r : ℕ) : repBlockCount n r = n / r := rfl

/-- Size $s_j \in \{r, r + 1\}$ of block $B_j$ for $j \in \mathrm{Fin}\,(\lfloor n / r \rfloor)$. -/
def repBlockSize (n r : ℕ) (j : Fin (repBlockCount n r)) : ℕ := if j.val < n % r then r + 1 else r
lemma repBlockSize_def (n r : ℕ) (j : Fin (repBlockCount n r)) :
    repBlockSize n r j = if j.val < n % r then r + 1 else r := rfl

lemma repBlockSize_ge (n r : ℕ) (j : Fin (repBlockCount n r)) : r ≤ repBlockSize n r j := by
  dsimp only [repBlockSize]; split_ifs <;> omega

lemma repBlockSize_le (n r : ℕ) (j : Fin (repBlockCount n r)) : repBlockSize n r j ≤ r + 1 := by
  dsimp only [repBlockSize]; split_ifs <;> omega

lemma mod_lt_repBlockCount {n r : ℕ} (hr : 1 ≤ r) (hrn : r ^ 2 ≤ n) : n % r < repBlockCount n r :=
  (Nat.mod_lt n hr).trans_le ((Nat.le_div_iff_mul_le hr).mpr (by simpa [sq] using hrn))

lemma repBlockCount_pos {n r : ℕ} (hr : 1 ≤ r) (hrn : r ^ 2 ≤ n) : 0 < repBlockCount n r :=
  lt_of_le_of_lt (Nat.zero_le _) (mod_lt_repBlockCount hr hrn)

lemma n_pos_of_sq_le {n r : ℕ} (hr : 1 ≤ r) (hrn : r ^ 2 ≤ n) : 0 < n :=
  lt_of_lt_of_le (one_le_pow₀ hr) hrn

lemma sum_repBlockSize_eq {n r : ℕ} (hr : 1 ≤ r) (hrn : r ^ 2 ≤ n) :
    ∑ j : Fin (repBlockCount n r), repBlockSize n r j = n := by
  have hq : n % r < repBlockCount n r := mod_lt_repBlockCount hr hrn
  have hsum : (∑ j : Fin (repBlockCount n r), repBlockSize n r j) =
      (∑ _j : Fin (repBlockCount n r), r) +
        (∑ j : Fin (repBlockCount n r), if j.val < n % r then 1 else 0) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [repBlockSize]; split_ifs <;> omega
  have hcard : (Finset.univ.filter fun j : Fin (repBlockCount n r) ↦ j.val < n % r).card = n % r :=
    (Finset.card_bij (fun j hj ↦ ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      fun k _ ↦ ⟨⟨k.val, k.isLt.trans hq⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, rfl⟩).trans (Finset.card_fin _)
  rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Finset.sum_boole,
    hcard, repBlockCount_def, mul_comm]; exact Nat.div_add_mod n r

/-- Left coordinate offset $\sum_{i < j} s_i$ of block $B_j$. -/
def repBlockOffset (n r : ℕ) (j : Fin (repBlockCount n r)) : ℕ :=
  ∑ i ∈ Finset.univ.filter (· < j), repBlockSize n r i
lemma repBlockOffset_def (n r : ℕ) (j : Fin (repBlockCount n r)) :
    repBlockOffset n r j = ∑ i ∈ Finset.univ.filter (· < j), repBlockSize n r i := rfl

lemma repBlockOffset_zero (n r : ℕ) (h0 : 0 < repBlockCount n r) :
    repBlockOffset n r ⟨0, h0⟩ = 0 := by simp [repBlockOffset_def, Fin.lt_def]

lemma repBlockOffset_succ (n r : ℕ) {j : Fin (repBlockCount n r)}
    (hj : j.val + 1 < repBlockCount n r) :
    repBlockOffset n r ⟨j.val + 1, hj⟩ = repBlockOffset n r j + repBlockSize n r j := by
  rw [repBlockOffset_def, repBlockOffset_def, show (Finset.univ.filter fun i : Fin
      (repBlockCount n r) ↦ i < ⟨j.val + 1, hj⟩) = insert j (Finset.univ.filter (· < j)) by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    rw [Fin.lt_def, Fin.lt_def, Fin.ext_iff]; dsimp only; omega, Finset.sum_insert (by simp),
    add_comm]

lemma repBlockOffset_add_repBlockSize_le_of_lt {n r : ℕ} {i j : Fin (repBlockCount n r)}
    (hij : i < j) : repBlockOffset n r i + repBlockSize n r i ≤ repBlockOffset n r j := by
  rw [repBlockOffset_def, repBlockOffset_def, add_comm, ← Finset.sum_insert (by simp)]
  refine Finset.sum_le_sum_of_subset fun k hk ↦ ?_
  simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
  rcases hk with rfl | hki <;> [exact hij; exact hki.trans hij]

lemma repBlockOffset_add_repBlockSize_le_sum (n r : ℕ) (j : Fin (repBlockCount n r)) :
    repBlockOffset n r j + repBlockSize n r j ≤
      ∑ i : Fin (repBlockCount n r), repBlockSize n r i := by
  rw [repBlockOffset_def, add_comm, ← Finset.sum_insert (by simp)]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

lemma repBlockOffset_add_repBlockSize_le {n r : ℕ} (hr : 1 ≤ r) (hrn : r ^ 2 ≤ n)
    (j : Fin (repBlockCount n r)) : repBlockOffset n r j + repBlockSize n r j ≤ n :=
  (repBlockOffset_add_repBlockSize_le_sum n r j).trans_eq (sum_repBlockSize_eq hr hrn)

lemma repBlockOffset_add_repBlockSize_eq_of_last {n r : ℕ} (hr : 1 ≤ r) (hrn : r ^ 2 ≤ n)
    {j : Fin (repBlockCount n r)} (hj : j.val + 1 = repBlockCount n r) :
    repBlockOffset n r j + repBlockSize n r j = n := by
  rw [repBlockOffset_def, add_comm, ← Finset.sum_insert (by simp),
    show insert j (Finset.univ.filter (· < j)) = Finset.univ by
      ext i; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rw [Fin.lt_def, Fin.ext_iff]; omega, sum_repBlockSize_eq hr hrn]

/-- Every `y ∈ [0, n)` falls in the real interval of a unique block offset window. -/
private lemma repBlock_mem_of_lt_n {n r : ℕ} (hr : 1 ≤ r) (hrn : r ^ 2 ≤ n) {y : ℝ}
    (hy0 : 0 ≤ y) (hyn : y < n) : ∃ j : Fin (repBlockCount n r),
      (repBlockOffset n r j : ℝ) ≤ y ∧
        y < ((repBlockOffset n r j + repBlockSize n r j : ℕ) : ℝ) := by
  classical
  have hm : 0 < repBlockCount n r := repBlockCount_pos hr hrn
  let last : Fin (repBlockCount n r) := ⟨repBlockCount n r - 1, Nat.sub_lt hm zero_lt_one⟩
  have hlast : ((repBlockOffset n r last + repBlockSize n r last : ℕ) : ℝ) = n := by
    exact_mod_cast repBlockOffset_add_repBlockSize_eq_of_last hr hrn (Nat.sub_add_cancel hm)
  let S : Finset (Fin (repBlockCount n r)) := Finset.univ.filter fun j ↦
    y < ((repBlockOffset n r j + repBlockSize n r j : ℕ) : ℝ)
  have hlast_mem : last ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ last, hlast.symm ▸ hyn⟩
  let j := S.min' ⟨last, hlast_mem⟩
  refine ⟨j, ?_, (Finset.mem_filter.mp (Finset.min'_mem S ⟨last, hlast_mem⟩)).2⟩
  cases hj0 : j.val with
  | zero => rw [show j = ⟨0, hm⟩ from Fin.ext hj0, repBlockOffset_zero n r hm]; simpa using hy0
  | succ k =>
    let j0 : Fin (repBlockCount n r) := ⟨k, by omega⟩
    have hj0_lt : j0 < j := by rw [Fin.lt_def, hj0]; exact Nat.lt_succ_self k
    have hj0_le : ((repBlockOffset n r j0 + repBlockSize n r j0 : ℕ) : ℝ) ≤ y :=
      not_lt.mp fun h ↦ absurd (Finset.min'_le S j0
        (Finset.mem_filter.mpr ⟨Finset.mem_univ j0, h⟩)) (not_le_of_gt hj0_lt)
    have hsucc : repBlockOffset n r j = repBlockOffset n r j0 + repBlockSize n r j0 := by
      have hk1 : k + 1 < repBlockCount n r := by rw [← hj0]; exact j.isLt
      rw [show j = ⟨j0.val + 1, hk1⟩ from Fin.ext (by simp [j0, hj0]), repBlockOffset_succ n r hk1]
    simpa [hsucc] using hj0_le

/-- The subinterval $I_j \subseteq [0, 1]$ of length $s_j / n$ assigned to block $B_j$
(half-open `Ico` for $j + 1 < m$, closed `Icc` for the rightmost block $j + 1 = m$). -/
noncomputable def repBlockInterval (n r : ℕ) (j : Fin (repBlockCount n r)) : Set ℝ :=
  if j.val + 1 < repBlockCount n r then
    Ico ((repBlockOffset n r j : ℝ) / n) (((repBlockOffset n r j + repBlockSize n r j : ℕ) : ℝ) / n)
  else
    Icc ((repBlockOffset n r j : ℝ) / n) (((repBlockOffset n r j + repBlockSize n r j : ℕ) : ℝ) / n)

lemma repBlockInterval_def (n r : ℕ) (j : Fin (repBlockCount n r)) : repBlockInterval n r j =
    if j.val + 1 < repBlockCount n r then Ico ((repBlockOffset n r j : ℝ) / n)
      (((repBlockOffset n r j + repBlockSize n r j : ℕ) : ℝ) / n)
    else Icc ((repBlockOffset n r j : ℝ) / n)
      (((repBlockOffset n r j + repBlockSize n r j : ℕ) : ℝ) / n) := rfl

lemma measurableSet_repBlockInterval (n r : ℕ) (j : Fin (repBlockCount n r)) :
    MeasurableSet (repBlockInterval n r j) := by
  dsimp only [repBlockInterval]; split_ifs <;> [exact measurableSet_Ico; exact measurableSet_Icc]

lemma repBlockInterval_subset_Icc {n r : ℕ} (hr : 1 ≤ r) (hrn : r ^ 2 ≤ n)
    (j : Fin (repBlockCount n r)) : repBlockInterval n r j ⊆ Icc (0 : ℝ) 1 := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (n_pos_of_sq_le hr hrn)
  have hle : ((repBlockOffset n r j + repBlockSize n r j : ℕ) : ℝ) / n ≤ 1 := by
    rw [div_le_one hn]; exact_mod_cast repBlockOffset_add_repBlockSize_le hr hrn j
  have h0 : (0 : ℝ) ≤ (repBlockOffset n r j : ℝ) / n := by positivity
  dsimp only [repBlockInterval]; split_ifs <;>
    [exact fun _ hx ↦ ⟨h0.trans hx.1, hx.2.le.trans hle⟩;
     exact fun _ hx ↦ ⟨h0.trans hx.1, hx.2.trans hle⟩]

lemma lt_of_mem_repBlockInterval {n r : ℕ} {i j : Fin (repBlockCount n r)} (hij : i < j)
    {x y : ℝ} (hx : x ∈ repBlockInterval n r i) (hy : y ∈ repBlockInterval n r j) : x < y := by
  have hi_lt : i.val + 1 < repBlockCount n r := Nat.lt_of_le_of_lt hij j.isLt
  dsimp only [repBlockInterval] at hx hy; split_ifs at hx
  have hright : ((repBlockOffset n r i + repBlockSize n r i : ℕ) : ℝ) / n ≤
      (repBlockOffset n r j : ℝ) / n := by
    gcongr; exact repBlockOffset_add_repBlockSize_le_of_lt hij
  exact hx.2.trans_le (hright.trans (by split_ifs at hy <;> exact hy.1))

lemma pairwise_disjoint_repBlockInterval (n r : ℕ) :
    Pairwise fun i j ↦ Disjoint (repBlockInterval n r i) (repBlockInterval n r j) := by
  intro i j hij; rw [Set.disjoint_left]; intro x hxi hxj
  rcases lt_or_gt_of_ne hij with hlt | hlt <;>
    [exact (lt_of_mem_repBlockInterval hlt hxi hxj).false;
     exact (lt_of_mem_repBlockInterval hlt hxj hxi).false]

lemma iUnion_repBlockInterval_eq_Icc {n r : ℕ} (hr : 1 ≤ r) (hrn : r ^ 2 ≤ n) :
    ⋃ j : Fin (repBlockCount n r), repBlockInterval n r j = Icc (0 : ℝ) 1 := by
  refine subset_antisymm (Set.iUnion_subset fun j ↦ repBlockInterval_subset_Icc hr hrn j) ?_
  intro x hx; have hm : 0 < repBlockCount n r := repBlockCount_pos hr hrn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (n_pos_of_sq_le hr hrn)
  rcases hx.2.eq_or_lt with rfl | hx_lt
  · let last : Fin (repBlockCount n r) := ⟨repBlockCount n r - 1, Nat.sub_lt hm zero_lt_one⟩
    have hlast : ((repBlockOffset n r last + repBlockSize n r last : ℕ) : ℝ) / n = 1 := by
      rw [repBlockOffset_add_repBlockSize_eq_of_last hr hrn (Nat.sub_add_cancel hm),
        div_self hn_pos.ne']
    refine Set.mem_iUnion.mpr ⟨last, ?_⟩; dsimp only [repBlockInterval]; split_ifs with hlt
    · exact absurd hlt (by simp [last]; omega)
    · rw [hlast]; refine ⟨(div_le_one hn_pos).mpr ?_, le_rfl⟩
      exact_mod_cast Nat.le_trans (Nat.le_add_right _ _)
        (repBlockOffset_add_repBlockSize_le hr hrn last)
  · obtain ⟨j, hj1, hj2⟩ := repBlock_mem_of_lt_n hr hrn (mul_nonneg hx.1 hn_pos.le)
      ((lt_div_iff₀ hn_pos).mp (by simpa [div_self hn_pos.ne'] using hx_lt))
    refine Set.mem_iUnion.mpr ⟨j, ?_⟩; dsimp only [repBlockInterval]
    have h1 : (repBlockOffset n r j : ℝ) / n ≤ x := (div_le_iff₀ hn_pos).mpr hj1
    have h2 : x < ((repBlockOffset n r j + repBlockSize n r j : ℕ) : ℝ) / n :=
      (lt_div_iff₀ hn_pos).mpr hj2
    split_ifs <;> [exact ⟨h1, h2⟩; exact ⟨h1, h2.le⟩]

lemma unif01_repBlockInterval {n r : ℕ} (hr : 1 ≤ r) (hrn : r ^ 2 ≤ n)
    (j : Fin (repBlockCount n r)) :
    unif01 (repBlockInterval n r j) = ENNReal.ofReal ((repBlockSize n r j : ℝ) / n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (n_pos_of_sq_le hr hrn)
  have ha : 0 ≤ (repBlockOffset n r j : ℝ) / n := by positivity
  have hb : ((repBlockOffset n r j + repBlockSize n r j : ℕ) : ℝ) / n ≤ 1 := by
    rw [div_le_one hn_pos]; exact_mod_cast repBlockOffset_add_repBlockSize_le hr hrn j
  have hab : (repBlockOffset n r j : ℝ) / n ≤
      ((repBlockOffset n r j + repBlockSize n r j : ℕ) : ℝ) / n := by
    gcongr; exact Nat.le_add_right _ _
  have hdiff : ((repBlockOffset n r j + repBlockSize n r j : ℕ) : ℝ) / n -
      (repBlockOffset n r j : ℝ) / n = (repBlockSize n r j : ℝ) / n := by push_cast; ring
  dsimp only [repBlockInterval]; split_ifs <;> [rw [unif01_Ico ha hb hab, hdiff];
    rw [unif01_Icc ha hb hab, hdiff]]

lemma unif01_real_repBlockInterval {n r : ℕ} (hr : 1 ≤ r) (hrn : r ^ 2 ≤ n)
    (j : Fin (repBlockCount n r)) :
    unif01.real (repBlockInterval n r j) = (repBlockSize n r j : ℝ) / n := by
  rw [measureReal_def, unif01_repBlockInterval hr hrn j, ENNReal.toReal_ofReal (by positivity)]

end BalancedBlockPartition
/-! ### Strategy $S'_r$ and Admissibility -/
section RepPatienceStrategy

/-- Canonical coordinate inside block `B_j` at local offset `ℓ < repBlockSize n r j`. -/
def repBlockCoord {n r : ℕ} (hr : 1 ≤ r) (hrn : r ^ 2 ≤ n)
    (j : Fin (repBlockCount n r)) (ℓ : ℕ) (hℓ : ℓ < repBlockSize n r j) : Fin n :=
  ⟨repBlockOffset n r j + ℓ,
    lt_of_lt_of_le (Nat.add_lt_add_left hℓ _) (repBlockOffset_add_repBlockSize_le hr hrn j)⟩

/-- Leftmost block `j` whose interval `I_j` contains `x`, if any. -/
noncomputable def repFindBlock (n r : ℕ) (x : ℝ) : Option (Fin (repBlockCount n r)) := by
  classical
  exact (List.finRange (repBlockCount n r)).find? fun j ↦ decide (x ∈ repBlockInterval n r j)

/-- Leftmost occupied coordinate in block `B_j` whose stored value strictly exceeds `x`. -/
noncomputable def repFindGt (n r : ℕ) (j : Fin (repBlockCount n r))
    (a : PartialArray n) (x : ℝ) : Option (Fin n) := by
  classical
  exact (List.finRange n).find? fun i ↦
    decide (repBlockOffset n r j ≤ i.val ∧ i.val < repBlockOffset n r j + repBlockSize n r j) &&
      (a.entries i).isSome && decide (x < (a.entries i).getD 0)

/-- Leftmost empty coordinate in block `B_j`. -/
noncomputable def repFindEmpty (n r : ℕ) (j : Fin (repBlockCount n r))
    (a : PartialArray n) : Option (Fin n) := by
  classical
  exact (List.finRange n).find? fun i ↦
    decide (repBlockOffset n r j ≤ i.val ∧ i.val < repBlockOffset n r j + repBlockSize n r j) &&
      (a.entries i).isNone

/-- Single-step local move rule for the with-replacement truncated patience sorting strategy $S'_r$.
Given $x \in I_j$, it overwrites the leftmost occupied entry in $B_j$ strictly exceeding $x$ if one
exists, otherwise places $x$ in the leftmost empty slot of $B_j$ if one exists, and otherwise
discards $x$. -/
noncomputable def repStep (n r : ℕ) (a : PartialArray n) (x : ℝ) : Move n :=
  match repFindBlock n r x with
  | none => .discard
  | some j =>
    match repFindGt n r j a x with
    | some i => .place i
    | none =>
      match repFindEmpty n r j a with
      | some i => .place i
      | none => .discard

private lemma measurableSet_list_find?_eq {α β : Type*} [MeasurableSpace α]
    {p : β → α → Bool} (hp : ∀ b, MeasurableSet {z | p b z = true}) :
    ∀ (L : List β) (r : Option β), MeasurableSet {z | L.find? (p · z) = r}
  | [], _ => by simp only [List.find?_nil]; exact MeasurableSet.const _
  | b :: bs, r => by
    rw [show {z | (b :: bs).find? (p · z) = r} = ({z | p b z = true} ∩ {z | some b = r}) ∪
        ({z | p b z = true}ᶜ ∩ {z | bs.find? (p · z) = r}) by
      ext z; simp only [mem_ofPred_eq, List.find?_cons, mem_union, mem_inter_iff, mem_compl_iff]
      cases p b z <;> simp]
    exact ((hp b).inter (MeasurableSet.const _)).union
      ((hp b).compl.inter (measurableSet_list_find?_eq hp bs r))

private lemma measurable_repStep_comp {α : Type*} [MeasurableSpace α] {n r : ℕ}
    {a : α → PartialArray n} {x : α → ℝ} (ha : Measurable a) (hx : Measurable x) :
    Measurable (fun z ↦ repStep n r (a z) (x z)) := by
  have ha' := PartialArray.measurable_iff_toBoolReal.mp ha
  have hm_blk : ∀ r₀, MeasurableSet {z | repFindBlock n r (x z) = r₀} := fun r₀ ↦ by
    classical
    refine measurableSet_list_find?_eq (fun j ↦ ?_) _ r₀
    simpa [Set.preimage] using (measurableSet_repBlockInterval n r j).preimage hx
  have hm_gt : ∀ j r₀, MeasurableSet {z | repFindGt n r j (a z) (x z) = r₀} := fun j r₀ ↦ by
    classical
    refine measurableSet_list_find?_eq (fun i ↦ ?_) _ r₀
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    let p : Prop := repBlockOffset n r j ≤ i.val ∧
      i.val < repBlockOffset n r j + repBlockSize n r j
    rw [show {z | (p ∧ ((a z).entries i).isSome = true) ∧ x z < ((a z).entries i).getD 0} =
        ({z | p} ∩ {z | ((a z).entries i).isSome = true}) ∩
          {z | x z < ((a z).entries i).getD 0} by ext z; simp [p]]
    exact ((MeasurableSet.const _).inter ((ha' i).1 (measurableSet_singleton true))).inter
      (measurableSet_lt hx (ha' i).2)
  have hm_emp : ∀ j r₀, MeasurableSet {z | repFindEmpty n r j (a z) = r₀} := fun j r₀ ↦ by
    classical
    refine measurableSet_list_find?_eq (fun i ↦ ?_) _ r₀
    simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none]
    let p : Prop := repBlockOffset n r j ≤ i.val ∧
      i.val < repBlockOffset n r j + repBlockSize n r j
    rw [show {z | p ∧ (a z).entries i = none} =
        {z | p} ∩ ((fun z ↦ ((a z).entries i).isSome) ⁻¹' {false}) by
      ext z; simp [p, Option.isSome_eq_false_iff]]
    exact (MeasurableSet.const _).inter ((ha' i).1 (measurableSet_singleton false))
  have hm_place : ∀ i : Fin n, MeasurableSet {z | repStep n r (a z) (x z) = Move.place i} := by
    intro i
    rw [show {z | repStep n r (a z) (x z) = Move.place i} =
        ⋃ j : Fin (repBlockCount n r), {z | repFindBlock n r (x z) = some j} ∩
          ({z | repFindGt n r j (a z) (x z) = some i} ∪
            ({z | repFindGt n r j (a z) (x z) = none} ∩
              {z | repFindEmpty n r j (a z) = some i})) by
      ext z; simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_union, repStep]; constructor
      · intro h; cases hb : repFindBlock n r (x z) with
        | none => rw [hb] at h; cases h
        | some j =>
          refine ⟨j, rfl, ?_⟩; rw [hb] at h; dsimp only at h
          cases hg : repFindGt n r j (a z) (x z) with
          | some _ => rw [hg] at h; cases h; exact Or.inl rfl
          | none =>
            refine Or.inr ⟨rfl, ?_⟩; rw [hg] at h; dsimp only at h
            cases he : repFindEmpty n r j (a z) with
            | none => rw [he] at h; cases h | some _ => rw [he] at h; cases h; rfl
      · rintro ⟨j, hbj, hgt | ⟨hgt, hem⟩⟩ <;> [rw [hbj]; rw [hbj]] <;> dsimp only
        · rw [hgt]
        · rw [hgt]; dsimp only; rw [hem]]
    exact MeasurableSet.iUnion fun j ↦ (hm_blk (some j)).inter
      ((hm_gt j (some i)).union ((hm_gt j none).inter (hm_emp j (some i))))
  have hm_discard : MeasurableSet {z | repStep n r (a z) (x z) = Move.discard} := by
    rw [show {z | repStep n r (a z) (x z) = Move.discard} =
        (⋃ i : Fin n, {z | repStep n r (a z) (x z) = Move.place i})ᶜ by
      ext z; simp only [mem_ofPred_eq, mem_compl_iff, mem_iUnion]
      cases repStep n r (a z) (x z) <;> simp]
    exact (MeasurableSet.iUnion hm_place).compl
  intro s _; rw [← biUnion_of_singleton s, preimage_iUnion₂]
  refine MeasurableSet.biUnion (to_countable s) fun mv _ ↦ ?_
  cases mv with | discard => exact hm_discard | place i => exact hm_place i

private lemma measurableSet_canPlaceAt_comp_aux {α : Type*} [MeasurableSpace α] {n : ℕ}
    {a : α → PartialArray n} {x : α → ℝ} (ha : Measurable a) (hx : Measurable x) (j : Fin n) :
    MeasurableSet {z | (a z).CanPlaceAt (x z) j} := by
  rw [PartialArray.measurable_iff_toBoolReal] at ha
  rw [show {z | (a z).CanPlaceAt (x z) j} = ({z | 0 ≤ x z} ∩ {z | x z ≤ 1}) ∩
      ((⋂ k : Fin n, ⋂ (_ : k < j),
        ({z | ((a z).entries k).isSome = false} ∪ {z | ((a z).entries k).getD 0 ≤ x z})) ∩
      (⋂ k : Fin n, ⋂ (_ : j < k),
        ({z | ((a z).entries k).isSome = false} ∪ {z | x z ≤ ((a z).entries k).getD 0}))) by
    ext z; simp only [mem_ofPred_eq, PartialArray.canPlaceAt_iff, mem_inter_iff, mem_iInter,
      mem_union, Bool.eq_false_iff, imp_iff_not_or]]
  refine ((measurableSet_le measurable_const hx).inter (measurableSet_le hx measurable_const)).inter
    ((MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦
      (((ha k).1) (measurableSet_singleton false)).union (measurableSet_le ((ha k).2) hx)).inter
     (MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦
      (((ha k).1) (measurableSet_singleton false)).union (measurableSet_le hx ((ha k).2))))

private lemma applyRepMove_entries_eq_ite {n : ℕ} (a : PartialArray n) (x : ℝ) (mv : Move n)
    (i : Fin n) :
    (a.applyRepMove x mv).entries i =
      if mv = Move.place i ∧ a.CanPlaceAt x i then some x else a.entries i := by
  cases mv with
  | discard => rw [PartialArray.applyRepMove_discard]; simp
  | place j =>
    by_cases hleg : a.CanPlaceAt x j
    · rw [PartialArray.applyRepMove_of_legal hleg, PartialArray.place_entries]
      by_cases hij : i = j
      · subst hij; simp [hleg]
      · simp [hij, Ne.symm hij]
    · have heq : a.applyRepMove x (Move.place j) = a := dite_eq_right hleg
      rw [heq]; split_ifs with h
      · exact (hleg (Move.place.inj h.1 ▸ h.2)).elim
      · rfl

private lemma measurable_applyRepMove_comp_aux {α : Type*} [MeasurableSpace α] {n : ℕ}
    {a : α → PartialArray n} {x : α → ℝ} {mv : α → Move n}
    (ha : Measurable a) (hx : Measurable x) (hmv : Measurable mv) :
    Measurable (fun z ↦ (a z).applyRepMove (x z) (mv z)) := by
  have ha' := PartialArray.measurable_iff_toBoolReal.mp ha
  rw [PartialArray.measurable_iff_toBoolReal]; intro i
  have hm_hit : MeasurableSet {z | mv z = Move.place i ∧ (a z).CanPlaceAt (x z) i} :=
    (hmv (measurableSet_singleton (Move.place i))).inter (measurableSet_canPlaceAt_comp_aux ha hx i)
  refine ⟨?_, ?_⟩
  · rw [show (fun z ↦ (((a z).applyRepMove (x z) (mv z)).entries i).isSome) =
        fun z ↦ if mv z = Move.place i ∧ (a z).CanPlaceAt (x z) i
          then true else ((a z).entries i).isSome by
      funext z; rw [applyRepMove_entries_eq_ite]; split_ifs <;> simp]
    exact Measurable.ite hm_hit measurable_const (ha' i).1
  · rw [show (fun z ↦ (((a z).applyRepMove (x z) (mv z)).entries i).getD 0) =
        fun z ↦ if mv z = Move.place i ∧ (a z).CanPlaceAt (x z) i
          then x z else ((a z).entries i).getD 0 by
      funext z; rw [applyRepMove_entries_eq_ite]; split_ifs <;> simp]
    exact Measurable.ite hm_hit hx (ha' i).2

/-- History-based Markov recursion computing the array state of $S'_r$ after $t$ samples. -/
noncomputable def repStateOfHist (n r : ℕ) : ∀ t : ℕ, (Fin t → ℝ) → PartialArray n
  | 0, _ => PartialArray.empty n
  | t + 1, hist =>
    let prev := repStateOfHist n r t (Fin.init hist)
    let x := hist (Fin.last t)
    prev.applyRepMove x (repStep n r prev x)

lemma measurable_repStateOfHist (n r t : ℕ) : Measurable (repStateOfHist n r t) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    have hprev : Measurable (fun hist : Fin (t + 1) → ℝ ↦ repStateOfHist n r t (Fin.init hist)) :=
      ih.comp (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.castSucc)
    have hlast : Measurable (fun hist : Fin (t + 1) → ℝ ↦ hist (Fin.last t)) :=
      measurable_pi_apply (Fin.last t)
    exact measurable_applyRepMove_comp_aux hprev hlast (measurable_repStep_comp hprev hlast)

/-- The deterministic with-replacement block patience-sorting strategy $S'_r$. -/
noncomputable def repPatienceStrategy (n r : ℕ) : DetRepStrategy n where
  decide t hist x := repStep n r (repStateOfHist n r t hist) x
  measurable_decide t := by
    exact measurable_repStep_comp ((measurable_repStateOfHist n r t).comp measurable_fst)
      measurable_snd

lemma repPatienceStrategy_stateSeq (n r t : ℕ) (seq : ℕ → ℝ) :
    repStateSeq (repPatienceStrategy n r).toStrategy t () seq =
      repStateOfHist n r t (prefixHist t seq) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [repStateSeq_succ (repPatienceStrategy n r).toStrategy t () seq, ih]; rfl

/-- Subsequence of the first `t` samples of `seq` that fall into block interval `I_j`. -/
noncomputable def blockFilteredSeq (n r : ℕ) (j : Fin (repBlockCount n r))
    (seq : ℕ → ℝ) : ℕ → List ℝ
  | 0 => []
  | t + 1 => by
    classical
    exact if seq t ∈ repBlockInterval n r j then blockFilteredSeq n r j seq t ++ [seq t]
      else blockFilteredSeq n r j seq t
@[simp] lemma blockFilteredSeq_zero (n r : ℕ) (j : Fin (repBlockCount n r)) (seq : ℕ → ℝ) :
    blockFilteredSeq n r j seq 0 = [] := rfl
lemma blockFilteredSeq_succ (n r : ℕ) (j : Fin (repBlockCount n r)) (seq : ℕ → ℝ) (t : ℕ) :
    blockFilteredSeq n r j seq (t + 1) = by
      classical
      exact if seq t ∈ repBlockInterval n r j then blockFilteredSeq n r j seq t ++ [seq t]
        else blockFilteredSeq n r j seq t := rfl

lemma mem_blockFilteredSeq {n r : ℕ} {j : Fin (repBlockCount n r)} {seq : ℕ → ℝ} {t : ℕ}
    {y : ℝ} (hy : y ∈ blockFilteredSeq n r j seq t) : y ∈ repBlockInterval n r j := by
  induction t with
  | zero => simp at hy
  | succ t ih =>
    rw [blockFilteredSeq_succ] at hy; split_ifs at hy with hmem
    · rw [List.mem_append, List.mem_singleton] at hy
      rcases hy with hy | rfl <;> [exact ih hy; exact hmem]
    · exact ih hy

private lemma isSome_getElem?_iff (l : List ℝ) (m : ℕ) : l[m]?.isSome ↔ m < l.length := by
  cases h : l[m]? with
  | none => exact iff_of_false Bool.false_ne_true (not_lt.mpr (List.getElem?_eq_none_iff.mp h))
  | some _ => exact iff_of_true rfl (List.getElem?_eq_some_iff.mp h).1

private lemma coord_unique_block {n r : ℕ} (hr : 1 ≤ r) (hrn : r ^ 2 ≤ n) (i : Fin n) :
    ∃! j : Fin (repBlockCount n r),
      repBlockOffset n r j ≤ i.val ∧ i.val < repBlockOffset n r j + repBlockSize n r j := by
  obtain ⟨j, hj1, hj2⟩ :=
    repBlock_mem_of_lt_n hr hrn (Nat.cast_nonneg i.val) (Nat.cast_lt.mpr i.isLt)
  have h1 : repBlockOffset n r j ≤ i.val := by exact_mod_cast hj1
  have h2 : i.val < repBlockOffset n r j + repBlockSize n r j := by exact_mod_cast hj2
  refine ⟨j, ⟨h1, h2⟩, fun j' hj' ↦ ?_⟩
  by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hle := repBlockOffset_add_repBlockSize_le_of_lt hlt; omega
  · have hle := repBlockOffset_add_repBlockSize_le_of_lt hlt; omega

private lemma block_lt_of_coord_lt {n r : ℕ} {i₁ i₂ : Fin n} {j₁ j₂ : Fin (repBlockCount n r)}
    (h1 : repBlockOffset n r j₁ ≤ i₁.val ∧ i₁.val < repBlockOffset n r j₁ + repBlockSize n r j₁)
    (h2 : repBlockOffset n r j₂ ≤ i₂.val ∧ i₂.val < repBlockOffset n r j₂ + repBlockSize n r j₂)
    (hne : j₁ ≠ j₂) (hlt : i₁ < i₂) : j₁ < j₂ := by
  by_contra hnot; have hj : j₂ < j₁ := lt_of_le_of_ne (le_of_not_gt hnot) (Ne.symm hne)
  have hle := repBlockOffset_add_repBlockSize_le_of_lt hj
  have hlt' : i₁.val < i₂.val := hlt; omega

private lemma coord_eq_repBlockCoord {n r : ℕ} (hr : 1 ≤ r) (hrn : r ^ 2 ≤ n)
    {j : Fin (repBlockCount n r)} {i : Fin n}
    (h1 : repBlockOffset n r j ≤ i.val) (h2 : i.val < repBlockOffset n r j + repBlockSize n r j) :
    i = repBlockCoord hr hrn j (i.val - repBlockOffset n r j) (by omega) :=
  Fin.ext (by simp [repBlockCoord]; omega)

private lemma repFindBlock_eq_some_iff {n r : ℕ} {x : ℝ} {j : Fin (repBlockCount n r)} :
    repFindBlock n r x = some j ↔ x ∈ repBlockInterval n r j := by
  classical
  dsimp only [repFindBlock]
  rw [show List.finRange (repBlockCount n r) = List.ofFn id from rfl, List.find?_ofFn_eq_some]
  simp only [decide_eq_true_eq, id_eq]
  exact ⟨fun ⟨hx, _⟩ ↦ hx, fun hx ↦ ⟨hx, j, rfl, fun j' hj' hmem ↦
    (lt_of_mem_repBlockInterval hj' hmem hx).false⟩⟩

/-- Structural block-patience invariant on a partial array `a`: every occupied entry in block
`B_j` lies in `I_j`, and within each block `B_j` the occupied slots form a prefix. -/
def repBlockAligned (n r : ℕ) (a : PartialArray n) : Prop :=
  (∀ (j : Fin (repBlockCount n r)) (i : Fin n),
    repBlockOffset n r j ≤ i.val → i.val < repBlockOffset n r j + repBlockSize n r j →
    ∀ y, a.entries i = some y → y ∈ repBlockInterval n r j) ∧
  (∀ (j : Fin (repBlockCount n r)) (i₁ i₂ : Fin n),
    repBlockOffset n r j ≤ i₁.val → i₁ < i₂ →
    i₂.val < repBlockOffset n r j + repBlockSize n r j →
    (a.entries i₂).isSome → (a.entries i₁).isSome)
lemma repBlockAligned_def (n r : ℕ) (a : PartialArray n) :
    repBlockAligned n r a ↔
      (∀ (j : Fin (repBlockCount n r)) (i : Fin n),
        repBlockOffset n r j ≤ i.val → i.val < repBlockOffset n r j + repBlockSize n r j →
        ∀ y, a.entries i = some y → y ∈ repBlockInterval n r j) ∧
      (∀ (j : Fin (repBlockCount n r)) (i₁ i₂ : Fin n),
        repBlockOffset n r j ≤ i₁.val → i₁ < i₂ →
        i₂.val < repBlockOffset n r j + repBlockSize n r j →
        (a.entries i₂).isSome → (a.entries i₁).isSome) := Iff.rfl

private lemma repFindGt_eq_some_iff {n r : ℕ} {j : Fin (repBlockCount n r)}
    {a : PartialArray n} {x : ℝ} {i : Fin n} :
    repFindGt n r j a x = some i ↔
      (repBlockOffset n r j ≤ i.val ∧ i.val < repBlockOffset n r j + repBlockSize n r j) ∧
      (∃ y, a.entries i = some y ∧ x < y) ∧
      ∀ k : Fin n, repBlockOffset n r j ≤ k.val → k < i → ∀ y, a.entries k = some y → y ≤ x := by
  classical
  dsimp only [repFindGt]
  rw [show List.finRange n = List.ofFn id from rfl, List.find?_ofFn_eq_some]
  simp only [Bool.and_eq_true, decide_eq_true_eq, id_eq]; constructor
  · rintro ⟨⟨⟨hblk, his⟩, hlt⟩, i', hi', hmin⟩; subst hi'
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp his
    refine ⟨hblk, ⟨y, hy, by simpa [hy] using hlt⟩, fun k hk_low hk_lt z hz ↦ ?_⟩
    by_contra hzx; have hki : k.val < i'.val := hk_lt
    exact hmin k hk_lt ⟨⟨⟨hk_low, hki.trans hblk.2⟩, by simp [hz]⟩,
      by simpa [hz] using lt_of_not_ge hzx⟩
  · rintro ⟨hblk, ⟨y, hy, hxy⟩, hleft⟩
    refine ⟨⟨⟨hblk, by simp [hy]⟩, by simpa [hy] using hxy⟩, i, rfl, fun k hki hcond ↦ ?_⟩
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hcond.1.2
    exact (not_lt_of_ge (hleft k hcond.1.1.1 hki z hz)) (by simpa [hz] using hcond.2)

private lemma repFindGt_eq_none_iff {n r : ℕ} {j : Fin (repBlockCount n r)}
    {a : PartialArray n} {x : ℝ} :
    repFindGt n r j a x = none ↔
      ∀ k : Fin n, repBlockOffset n r j ≤ k.val →
        k.val < repBlockOffset n r j + repBlockSize n r j → ∀ y, a.entries k = some y → y ≤ x := by
  classical
  dsimp only [repFindGt]; rw [List.find?_eq_none]
  simp only [List.mem_finRange, true_implies, Bool.and_eq_true, decide_eq_true_eq, not_and]
  exact ⟨fun h k hk1 hk2 y hy ↦ by_contra fun hxy ↦
      h k ⟨⟨hk1, hk2⟩, by simp [hy]⟩ (by simpa [hy] using lt_of_not_ge hxy),
    fun h k ⟨hblk, his⟩ hlt ↦ let ⟨y, hy⟩ := Option.isSome_iff_exists.mp his
      (not_lt_of_ge (h k hblk.1 hblk.2 y hy)) (by simpa [hy] using hlt)⟩

private lemma repFindEmpty_eq_some_iff {n r : ℕ} {j : Fin (repBlockCount n r)}
    {a : PartialArray n} {i : Fin n} :
    repFindEmpty n r j a = some i ↔
      (repBlockOffset n r j ≤ i.val ∧ i.val < repBlockOffset n r j + repBlockSize n r j) ∧
      a.entries i = none ∧
      ∀ k : Fin n, repBlockOffset n r j ≤ k.val → k < i → (a.entries k).isSome := by
  classical
  dsimp only [repFindEmpty]
  rw [show List.finRange n = List.ofFn id from rfl, List.find?_ofFn_eq_some]
  simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none, id_eq]; constructor
  · rintro ⟨⟨hblk, hnone⟩, i', hi', hmin⟩; subst hi'
    refine ⟨hblk, hnone, fun k hk_low hk_lt ↦ by_contra fun hnot ↦ ?_⟩
    have hki : k.val < i'.val := hk_lt
    exact hmin k hk_lt ⟨⟨hk_low, hki.trans hblk.2⟩, Option.not_isSome_iff_eq_none.mp hnot⟩
  · rintro ⟨hblk, hnone, hleft⟩
    refine ⟨⟨hblk, hnone⟩, i, rfl, fun k hki hcond ↦ ?_⟩
    have hks := hleft k hcond.1.1 hki; simp [hcond.2] at hks

private lemma repFindEmpty_eq_none_iff {n r : ℕ} {j : Fin (repBlockCount n r)}
    {a : PartialArray n} :
    repFindEmpty n r j a = none ↔
      ∀ k : Fin n, repBlockOffset n r j ≤ k.val →
        k.val < repBlockOffset n r j + repBlockSize n r j → (a.entries k).isSome := by
  classical
  dsimp only [repFindEmpty]; rw [List.find?_eq_none]
  simp only [List.mem_finRange, true_implies, Bool.and_eq_true, decide_eq_true_eq,
    Option.isNone_iff_eq_none, not_and]
  exact ⟨fun h k hk1 hk2 ↦ Option.ne_none_iff_isSome.mp (h k ⟨hk1, hk2⟩),
    fun h k hblk hnone ↦ Option.ne_none_iff_isSome.mpr (h k hblk.1 hblk.2) hnone⟩

private lemma repBlockAligned.canPlaceAt_of_block {n r : ℕ} (hr : 1 ≤ r) (hrn : r ^ 2 ≤ n)
    {a : PartialArray n} (ha : repBlockAligned n r a) {j : Fin (repBlockCount n r)}
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hxj : x ∈ repBlockInterval n r j) {i : Fin n}
    (hi : repBlockOffset n r j ≤ i.val ∧ i.val < repBlockOffset n r j + repBlockSize n r j)
    (hl : ∀ k : Fin n, repBlockOffset n r j ≤ k.val → k < i → ∀ y, a.entries k = some y → y ≤ x)
    (hr_blk : ∀ k : Fin n, i < k → k.val < repBlockOffset n r j + repBlockSize n r j →
      ∀ z, a.entries k = some z → x ≤ z) : a.CanPlaceAt x i := by
  refine ⟨hx, fun k hki z hz ↦ ?_, fun k hik z hz ↦ ?_⟩
  · obtain ⟨j', hj'_blk, _⟩ := coord_unique_block hr hrn k
    by_cases hjj' : j' = j
    · subst hjj'; exact hl k hj'_blk.1 hki z hz
    · exact (lt_of_mem_repBlockInterval (block_lt_of_coord_lt hj'_blk hi hjj' hki)
        (ha.1 j' k hj'_blk.1 hj'_blk.2 z hz) hxj).le
  · obtain ⟨j', hj'_blk, _⟩ := coord_unique_block hr hrn k
    by_cases hjj' : j' = j
    · subst hjj'; exact hr_blk k hik hj'_blk.2 z hz
    · exact (lt_of_mem_repBlockInterval (block_lt_of_coord_lt hi hj'_blk (Ne.symm hjj') hik)
        hxj (ha.1 j' k hj'_blk.1 hj'_blk.2 z hz)).le

/-- Admissibility of `repStep`: when `1 ≤ r`, `r ^ 2 ≤ n`, `x ∈ [0, 1]`, and `a` satisfies the
block-patience alignment invariant, `repStep n r a x` is a legal with-replacement move. -/
theorem repStep_isLegalRepMove {n r : ℕ} (hr : 1 ≤ r) (hrn : r ^ 2 ≤ n)
    {a : PartialArray n} (ha : repBlockAligned n r a) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    a.IsLegalRepMove x (repStep n r a x) := by
  obtain ⟨j, hj_mem⟩ : ∃ j : Fin (repBlockCount n r), x ∈ repBlockInterval n r j := by
    have hx' := hx; rw [← iUnion_repBlockInterval_eq_Icc hr hrn, Set.mem_iUnion] at hx'; exact hx'
  have hfb : repFindBlock n r x = some j := repFindBlock_eq_some_iff.mpr hj_mem
  dsimp only [repStep]; rw [hfb]; dsimp only
  cases hg : repFindGt n r j a x with
  | some i =>
    obtain ⟨hi_blk, ⟨y, hy, hxy⟩, hleft_le⟩ := repFindGt_eq_some_iff.mp hg
    rw [PartialArray.isLegalRepMove_place]
    exact ha.canPlaceAt_of_block hr hrn hx hj_mem hi_blk hleft_le
      fun k hik _ z hz ↦ hxy.le.trans (a.monotone hik y z hy hz)
  | none =>
    have hgt_none := repFindGt_eq_none_iff.mp hg
    cases he : repFindEmpty n r j a with
    | none => simp
    | some i =>
      obtain ⟨hi_blk, hi_none, _⟩ := repFindEmpty_eq_some_iff.mp he
      rw [PartialArray.isLegalRepMove_place]
      exact ha.canPlaceAt_of_block hr hrn hx hj_mem hi_blk
        (fun k hk _ z hz ↦ hgt_none k hk (by have : k.val < i.val := ‹k < i›; omega) z hz)
        fun k hik hk z hz ↦ by
          have his : (a.entries i).isSome := ha.2 j i k hi_blk.1 hik hk (by simp [hz])
          simp [hi_none] at his

private lemma repBlockAligned_of_match {n r : ℕ} (hr : 1 ≤ r) (hrn : r ^ 2 ≤ n)
    {a : PartialArray n} {seq : ℕ → ℝ} {t : ℕ}
    (hmatch : ∀ (j : Fin (repBlockCount n r)) (ℓ : ℕ) (hℓ : ℓ < repBlockSize n r j),
      a.entries (repBlockCoord hr hrn j ℓ hℓ) =
        (patienceListTrunc (repBlockSize n r j) (blockFilteredSeq n r j seq t))[ℓ]?) :
    repBlockAligned n r a := by
  refine ⟨fun j i hi1 hi2 y hy ↦ ?_, fun j i₁ i₂ hi1 hii hi2 h2 ↦ ?_⟩
  · have hm := hmatch j (i.val - repBlockOffset n r j) (by omega)
    rw [← coord_eq_repBlockCoord hr hrn hi1 hi2, hy] at hm
    exact mem_blockFilteredSeq (mem_patienceListTrunc_subset (List.mem_of_getElem? hm.symm))
  · have hlt : i₁.val < i₂.val := hii
    have hm₁ := hmatch j (i₁.val - repBlockOffset n r j) (by omega)
    have hm₂ := hmatch j (i₂.val - repBlockOffset n r j) (by omega)
    rw [← coord_eq_repBlockCoord hr hrn hi1 (by omega)] at hm₁
    rw [← coord_eq_repBlockCoord hr hrn (by omega) hi2] at hm₂
    rw [hm₂, isSome_getElem?_iff] at h2; rw [hm₁, isSome_getElem?_iff]; omega

private lemma repStep_place_in_block {n r : ℕ} {a : PartialArray n} {x : ℝ}
    {j₀ : Fin (repBlockCount n r)} {i : Fin n} (hfb : repFindBlock n r x = some j₀)
    (hstep : repStep n r a x = Move.place i) :
    repBlockOffset n r j₀ ≤ i.val ∧ i.val < repBlockOffset n r j₀ + repBlockSize n r j₀ := by
  dsimp only [repStep] at hstep; rw [hfb] at hstep; dsimp only at hstep
  cases hg : repFindGt n r j₀ a x with
  | some _ => rw [hg] at hstep; cases hstep; exact (repFindGt_eq_some_iff.mp hg).1
  | none =>
    rw [hg] at hstep; dsimp only at hstep
    cases he : repFindEmpty n r j₀ a with
    | none => rw [he] at hstep; cases hstep
    | some _ => rw [he] at hstep; cases hstep; exact (repFindEmpty_eq_some_iff.mp he).1

private lemma applyRepMove_place_blockCoord {n r : ℕ} (hr : 1 ≤ r) (hrn : r ^ 2 ≤ n)
    {a : PartialArray n} {x : ℝ} {j : Fin (repBlockCount n r)} {m ℓ : ℕ}
    (hm : m < repBlockSize n r j) (hℓ : ℓ < repBlockSize n r j)
    (hleg : a.IsLegalRepMove x (Move.place (repBlockCoord hr hrn j m hm))) :
    (a.applyRepMove x (Move.place (repBlockCoord hr hrn j m hm))).entries
        (repBlockCoord hr hrn j ℓ hℓ) =
      if ℓ = m then some x else a.entries (repBlockCoord hr hrn j ℓ hℓ) := by
  rw [PartialArray.isLegalRepMove_place] at hleg
  rw [PartialArray.applyRepMove_of_legal hleg, PartialArray.place_entries]
  split_ifs with h
  · subst h; rw [Function.update_self]
  · rw [Function.update_of_ne fun heq ↦ h (Nat.add_left_cancel (congrArg Fin.val heq))]

private lemma repStep_matches_patienceStep {n r : ℕ} (hr : 1 ≤ r) (hrn : r ^ 2 ≤ n)
    {a : PartialArray n} {seq : ℕ → ℝ} {t : ℕ} {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    [∀ j, Decidable (x ∈ repBlockInterval n r j)]
    (hmatch : ∀ (j : Fin (repBlockCount n r)) (ℓ : ℕ) (hℓ : ℓ < repBlockSize n r j),
      a.entries (repBlockCoord hr hrn j ℓ hℓ) =
        (patienceListTrunc (repBlockSize n r j) (blockFilteredSeq n r j seq t))[ℓ]?) :
    ∀ (j : Fin (repBlockCount n r)) (ℓ : ℕ) (hℓ : ℓ < repBlockSize n r j),
      (a.applyRepMove x (repStep n r a x)).entries (repBlockCoord hr hrn j ℓ hℓ) =
        (if x ∈ repBlockInterval n r j then
           patienceStepTrunc (repBlockSize n r j)
             (patienceListTrunc (repBlockSize n r j) (blockFilteredSeq n r j seq t)) x
         else patienceListTrunc (repBlockSize n r j) (blockFilteredSeq n r j seq t))[ℓ]? := by
  have hlegal : a.IsLegalRepMove x (repStep n r a x) :=
    repStep_isLegalRepMove hr hrn (repBlockAligned_of_match hr hrn hmatch) hx
  obtain ⟨j₀, hj₀_mem⟩ : ∃ j₀ : Fin (repBlockCount n r), x ∈ repBlockInterval n r j₀ := by
    have hx' := hx; rw [← iUnion_repBlockInterval_eq_Icc hr hrn, Set.mem_iUnion] at hx'; exact hx'
  have hfb : repFindBlock n r x = some j₀ := repFindBlock_eq_some_iff.mpr hj₀_mem
  intro j ℓ hℓ
  by_cases hjj₀ : j = j₀
  · subst hjj₀; set ps := patienceListTrunc (repBlockSize n r j) (blockFilteredSeq n r j seq t)
    have hps_len : ps.length ≤ repBlockSize n r j := length_patienceListTrunc_le _ _
    split_ifs; dsimp only [patienceStepTrunc]
    by_cases hex : ∃ y ∈ ps, x < y
    · obtain ⟨m, hm_len, hlt_m, ⟨y₀, hm_y₀, hxy₀⟩, hrepl, hother⟩ := patienceReplace_spec hex
      have hm_s : m < repBlockSize n r j := hm_len.trans_le hps_len
      let i_m := repBlockCoord hr hrn j m hm_s
      have hgt : repFindGt n r j a x = some i_m := by
        refine repFindGt_eq_some_iff.mpr ⟨⟨Nat.le_add_right _ _, Nat.add_lt_add_left hm_s _⟩,
          ⟨y₀, by rw [hmatch j m hm_s]; exact hm_y₀, hxy₀⟩, fun k' hk'_low hk'_lt z hz ↦ ?_⟩
        have hlt_v : k'.val < i_m.val := hk'_lt; simp only [i_m, repBlockCoord] at hlt_v
        obtain ⟨b, hb_eq, hbx⟩ := hlt_m (k'.val - repBlockOffset n r j) (by omega)
        have hent : a.entries k' = some b := by
          rw [coord_eq_repBlockCoord hr hrn hk'_low (by omega), hmatch j _ (by omega)]; exact hb_eq
        rw [hz] at hent; exact (Option.some.inj hent).symm ▸ hbx
      have hstep : repStep n r a x = Move.place i_m := by simp [repStep, hfb, hgt]
      rw [hstep, applyRepMove_place_blockCoord hr hrn hm_s hℓ (hstep ▸ hlegal)]; split_ifs with hℓm
      · subst hℓm; exact hrepl.symm
      · rw [hother ℓ hℓm]; exact hmatch j ℓ hℓ
    · have hgt_none : repFindGt n r j a x = none := repFindGt_eq_none_iff.mpr fun i hi1 hi2 y hy ↦
        not_lt.mp fun hlt ↦ hex ⟨y, List.mem_of_getElem? (by
          rw [← hmatch j (i.val - repBlockOffset n r j) (by omega),
            ← coord_eq_repBlockCoord hr hrn hi1 hi2, hy]), hlt⟩
      by_cases hps_lt : ps.length < repBlockSize n r j
      · let i_end := repBlockCoord hr hrn j ps.length hps_lt
        have hempty : repFindEmpty n r j a = some i_end := by
          refine repFindEmpty_eq_some_iff.mpr ⟨⟨Nat.le_add_right _ _, Nat.add_lt_add_left hps_lt _⟩,
            by rw [hmatch j ps.length hps_lt]; exact List.getElem?_eq_none le_rfl,
            fun k' hk'_low hk'_lt ↦ ?_⟩
          have hlt_v : k'.val < i_end.val := hk'_lt; simp only [i_end, repBlockCoord] at hlt_v
          rw [coord_eq_repBlockCoord hr hrn hk'_low (by omega), hmatch j _ (by omega),
            isSome_getElem?_iff]; change k'.val - repBlockOffset n r j < ps.length; omega
        have hstep : repStep n r a x = Move.place i_end := by simp [repStep, hfb, hgt_none, hempty]
        rw [hstep, applyRepMove_place_blockCoord hr hrn hps_lt hℓ (hstep ▸ hlegal)]
        split_ifs with hℓ_end
        · subst hℓ_end; rw [List.getElem?_append_right le_rfl, Nat.sub_self]; simp
        · rcases lt_or_gt_of_ne hℓ_end with hlt_ps | hgt_ps
          · rw [List.getElem?_append_left hlt_ps]; exact hmatch j ℓ hℓ
          · rw [List.getElem?_append_right hgt_ps.le, hmatch j ℓ hℓ,
              List.getElem?_eq_none hgt_ps.le, List.getElem?_eq_none (by simp; omega)]
      · have hps_ge : repBlockSize n r j ≤ ps.length := not_lt.mp hps_lt
        have hempty_none : repFindEmpty n r j a = none :=
          repFindEmpty_eq_none_iff.mpr fun i hi1 hi2 ↦ by
            rw [coord_eq_repBlockCoord hr hrn hi1 hi2, hmatch j _ (by omega), isSome_getElem?_iff]
            exact lt_of_lt_of_le (by omega) hps_ge
        have hstep : repStep n r a x = Move.discard := by simp [repStep, hfb, hgt_none, hempty_none]
        rw [hstep, PartialArray.applyRepMove_discard]; split_ifs; exact hmatch j ℓ hℓ
  · have hxj : x ∉ repBlockInterval n r j := fun hmem ↦
      Set.disjoint_left.mp (pairwise_disjoint_repBlockInterval n r hjj₀) hmem hj₀_mem
    split_ifs; cases hmv : repStep n r a x with
    | discard => rw [PartialArray.applyRepMove_discard]; exact hmatch j ℓ hℓ
    | place i =>
      have hi_blk := repStep_place_in_block hfb hmv
      have hcan : a.CanPlaceAt x i := by simpa [hmv, PartialArray.isLegalRepMove_place] using hlegal
      have hki : repBlockCoord hr hrn j ℓ hℓ ≠ i := fun heq ↦ hjj₀ ((coord_unique_block hr hrn
        (repBlockCoord hr hrn j ℓ hℓ)).unique ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hℓ _⟩
        (heq ▸ hi_blk))
      rw [PartialArray.applyRepMove_of_legal hcan, PartialArray.place_entries,
        Function.update_of_ne hki]; exact hmatch j ℓ hℓ

/-- Complete inductive invariant for $S'_r$: whenever `1 ≤ r`, `r ^ 2 ≤ n`, and
`seq 0, ..., seq (t - 1) ∈ [0, 1]`, the state
`repStateSeq (repPatienceStrategy n r).toStrategy t () seq` agrees slot-for-slot inside each block
`B_j` with `patienceListTrunc (repBlockSize n r j) (blockFilteredSeq n r j seq t)` padded by
`none`. -/
theorem repStateSeq_patience_invariant {n r : ℕ} (hr : 1 ≤ r) (hrn : r ^ 2 ≤ n)
    (seq : ℕ → ℝ) (t : ℕ) (hseq : ∀ s < t, seq s ∈ Icc (0 : ℝ) 1) :
    ∀ (j : Fin (repBlockCount n r)) (ℓ : ℕ) (hℓ : ℓ < repBlockSize n r j),
      (repStateSeq (repPatienceStrategy n r).toStrategy t () seq).entries
          (repBlockCoord hr hrn j ℓ hℓ) =
        (patienceListTrunc (repBlockSize n r j) (blockFilteredSeq n r j seq t))[ℓ]? := by
  classical
  induction t with
  | zero => intro j ℓ hℓ; rw [repStateSeq_zero (repPatienceStrategy n r).toStrategy () seq]; simp
  | succ t ih =>
    intro j ℓ hℓ; rw [repStateSeq_succ (repPatienceStrategy n r).toStrategy t () seq]
    change ((repStateSeq (repPatienceStrategy n r).toStrategy t () seq).applyRepMove (seq t)
        (repStep n r (repStateOfHist n r t (prefixHist t seq)) (seq t))).entries
          (repBlockCoord hr hrn j ℓ hℓ) =
      (patienceListTrunc (repBlockSize n r j) (blockFilteredSeq n r j seq (t + 1)))[ℓ]?
    rw [← repPatienceStrategy_stateSeq n r t seq, repStep_matches_patienceStep hr hrn
      (hseq t (Nat.lt_succ_self t)) (ih fun s hs ↦ hseq s (Nat.lt_succ_of_lt hs)) j ℓ hℓ,
      blockFilteredSeq_succ]
    by_cases hmem : seq t ∈ repBlockInterval n r j <;>
      simp only [hmem, ↓reduceIte, patienceListTrunc_concat]
/-- Corollary of `repStateSeq_patience_invariant`: the number of occupied slots in block `B_j` at
time `t` equals `(patienceListTrunc (repBlockSize n r j) (blockFilteredSeq n r j seq t)).length`. -/
theorem repStateSeq_block_filledCount {n r : ℕ} (hr : 1 ≤ r) (hrn : r ^ 2 ≤ n)
    (seq : ℕ → ℝ) (t : ℕ) (hseq : ∀ s < t, seq s ∈ Icc (0 : ℝ) 1)
    (j : Fin (repBlockCount n r)) :
    (Finset.univ.filter fun ℓ : Fin (repBlockSize n r j) ↦
      ((repStateSeq (repPatienceStrategy n r).toStrategy t () seq).entries
        (repBlockCoord hr hrn j ℓ.val ℓ.isLt)).isSome).card =
      (patienceListTrunc (repBlockSize n r j) (blockFilteredSeq n r j seq t)).length := by
  set ps := patienceListTrunc (repBlockSize n r j) (blockFilteredSeq n r j seq t)
  have hps_len : ps.length ≤ repBlockSize n r j := length_patienceListTrunc_le _ _
  have hset : (Finset.univ.filter fun ℓ : Fin (repBlockSize n r j) ↦
      ((repStateSeq (repPatienceStrategy n r).toStrategy t () seq).entries
        (repBlockCoord hr hrn j ℓ.val ℓ.isLt)).isSome) =
      Finset.univ.filter fun ℓ : Fin (repBlockSize n r j) ↦ ℓ.val < ps.length := by
    ext ℓ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [repStateSeq_patience_invariant hr hrn seq t hseq j ℓ.val ℓ.isLt, isSome_getElem?_iff]
  have hbij : (Finset.univ.filter fun ℓ : Fin (repBlockSize n r j) ↦ ℓ.val < ps.length).card =
      (Finset.univ : Finset (Fin ps.length)).card :=
    Finset.card_bij (fun ℓ hℓ ↦ ⟨ℓ.val, (Finset.mem_filter.mp hℓ).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      fun m _ ↦ ⟨⟨m.val, m.isLt.trans_le hps_len⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, m.isLt⟩, rfl⟩
  rw [hset, hbij, Finset.card_fin]
/-- Every move chosen by `repPatienceStrategy n r` along any trajectory in `[0, 1]` is a legal
with-replacement move. -/
theorem repPatienceStrategy_isLegalRepMove {n r : ℕ} (hr : 1 ≤ r) (hrn : r ^ 2 ≤ n)
    (seq : ℕ → ℝ) (t : ℕ) (hseq : ∀ s ≤ t, seq s ∈ Icc (0 : ℝ) 1) :
    (repStateSeq (repPatienceStrategy n r).toStrategy t () seq).IsLegalRepMove (seq t)
      ((repPatienceStrategy n r).decide t (prefixHist t seq) (seq t)) := by
  have ha := repBlockAligned_of_match hr hrn
    (repStateSeq_patience_invariant hr hrn seq t fun s hs ↦ hseq s hs.le)
  change (repStateSeq (repPatienceStrategy n r).toStrategy t () seq).IsLegalRepMove (seq t)
    (repStep n r (repStateOfHist n r t (prefixHist t seq)) (seq t))
  rw [← repPatienceStrategy_stateSeq n r t seq]
  exact repStep_isLegalRepMove hr hrn ha (hseq t le_rfl)
/-- Every state produced by `repPatienceStrategy n r` is globally monotone. -/
theorem repPatienceStrategy_monotone {n r : ℕ} (t : ℕ) (seq : ℕ → ℝ) :
    ∀ ⦃i k : Fin n⦄, i < k → ∀ x y,
      (repStateSeq (repPatienceStrategy n r).toStrategy t () seq).entries i = some x →
      (repStateSeq (repPatienceStrategy n r).toStrategy t () seq).entries k = some y →
      x ≤ y := (repStateSeq (repPatienceStrategy n r).toStrategy t () seq).monotone
end RepPatienceStrategy
/-! ### Counting Permutations with Bounded LIS -/
section CountingLIS
/-- Length of the longest strictly increasing subsequence of `π` ending at position `t`. -/
def endLis {K : ℕ} (π : Equiv.Perm (Fin K)) (t : Fin K) : ℕ := by
  classical
  exact (Finset.univ.filter fun A : Finset (Fin K) ↦
    t ∈ A ∧ (∀ i ∈ A, i ≤ t) ∧ StrictMonoOn π (A : Set (Fin K))).sup Finset.card
lemma endLis_def {K : ℕ} (π : Equiv.Perm (Fin K)) (t : Fin K) : endLis π t = by
    classical
    exact (Finset.univ.filter fun A : Finset (Fin K) ↦
      t ∈ A ∧ (∀ i ∈ A, i ≤ t) ∧ StrictMonoOn π (A : Set (Fin K))).sup Finset.card := rfl
private lemma singleton_mem_endLisFilter {K : ℕ} (π : Equiv.Perm (Fin K)) (t : Fin K) :
    ({t} : Finset (Fin K)) ∈ (by
      classical
      exact Finset.univ.filter fun A : Finset (Fin K) ↦
        t ∈ A ∧ (∀ i ∈ A, i ≤ t) ∧ StrictMonoOn π (A : Set (Fin K))) := by
  classical
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_singleton_self t,
    fun _ hi ↦ by rw [Finset.mem_singleton.mp hi], by simp⟩
private lemma exists_finset_card_eq_endLis {K : ℕ} (π : Equiv.Perm (Fin K)) (t : Fin K) :
    ∃ A : Finset (Fin K), t ∈ A ∧ (∀ i ∈ A, i ≤ t) ∧ StrictMonoOn π (A : Set (Fin K)) ∧
      A.card = endLis π t := by
  classical
  obtain ⟨A, hA, hcard⟩ :=
    Finset.exists_mem_eq_sup _ ⟨{t}, singleton_mem_endLisFilter π t⟩ Finset.card
  rw [Finset.mem_filter] at hA; exact ⟨A, hA.2.1, hA.2.2.1, hA.2.2.2, hcard.symm⟩
private lemma one_le_endLis {K : ℕ} (π : Equiv.Perm (Fin K)) (t : Fin K) : 1 ≤ endLis π t := by
  classical
  exact (Finset.card_singleton t).symm.trans_le
    (Finset.le_sup (f := Finset.card) (singleton_mem_endLisFilter π t))
private lemma endLis_le_lis {K : ℕ} (π : Equiv.Perm (Fin K)) (t : Fin K) : endLis π t ≤ π.lis := by
  obtain ⟨A, -, -, hmono, hcard⟩ := exists_finset_card_eq_endLis π t
  exact hcard ▸ Equiv.Perm.card_le_lis hmono
private lemma apply_gt_of_lt_of_endLis_eq {K : ℕ} {π : Equiv.Perm (Fin K)} {u v : Fin K}
    (huv : u < v) (hc : endLis π u = endLis π v) : π v < π u := by
  by_contra hnot
  have hlt : π u < π v := lt_of_le_of_ne (le_of_not_gt hnot) fun h ↦ huv.ne (π.injective h)
  obtain ⟨A, huA, hAub, hAmono, hAcard⟩ := exists_finset_card_eq_endLis π u
  have hvA : v ∉ A := fun hv ↦ (not_le_of_gt huv) (hAub v hv)
  have hA'mono : StrictMonoOn π ((insert v A : Finset (Fin K)) : Set (Fin K)) := by
    intro a ha b hb hab; simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact (lt_irrefl _ hab).elim
    · exact (not_lt_of_gt ((hAub b hb).trans_lt huv) hab).elim
    · rcases (hAub a ha).eq_or_lt with rfl | hau <;>
        [exact hlt; exact (hAmono ha huA hau).trans hlt]
    · exact hAmono ha hb hab
  classical
  have hle_sup : (insert v A).card ≤ endLis π v := Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self v A, fun i hi ↦ by
      rcases Finset.mem_insert.mp hi with rfl | hiA <;> [exact le_rfl; exact (hAub i hiA).trans
        huv.le], hA'mono⟩)
  rw [Finset.card_insert_of_notMem hvA, hAcard, hc] at hle_sup; omega
private lemma card_pos_filter_lt_eq {K : ℕ} (π : Equiv.Perm (Fin K)) (t : Fin K)
    {c cInv : Fin K → ℕ} (hc : ∀ u, endLis π u = c u) (hcInv : ∀ v, endLis π (π⁻¹ v) = cInv v) :
    ((Finset.univ.filter fun u ↦ c u = c t).filter (· < t)).card =
      ((Finset.univ.filter fun v ↦ cInv v = c t).filter (π t < ·)).card := by
  refine Finset.card_bij (fun u _ ↦ π u) (fun u hu ↦ ?_) (fun _ _ _ _ h ↦ π.injective h)
    (fun v hv ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    have hinv : π⁻¹ (π u) = u := by simp
    exact ⟨by rw [← hcInv, hinv, hc]; exact hu.1,
      apply_gt_of_lt_of_endLis_eq hu.2 (by rw [hc, hc, hu.1])⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    have hinv : π (π⁻¹ v) = v := by simp
    refine ⟨π⁻¹ v, ⟨by rw [← hc, hcInv]; exact hv.1, ?_⟩, hinv⟩
    rcases lt_trichotomy (π⁻¹ v) t with hlt | heq | hgt
    · exact hlt
    · exact (lt_irrefl _ ((by rw [← heq]; exact hinv : π t = v) ▸ hv.2)).elim
    · exact (lt_asymm (hinv ▸
        apply_gt_of_lt_of_endLis_eq hgt (by rw [hc, hcInv]; exact hv.1.symm)) hv.2).elim
private lemma perm_eq_of_endLis_eq {K : ℕ} {π₁ π₂ : Equiv.Perm (Fin K)}
    (hc₁ : ∀ t : Fin K, endLis π₁ t = endLis π₂ t)
    (hc₂ : ∀ v : Fin K, endLis π₁ (π₁⁻¹ v) = endLis π₂ (π₂⁻¹ v)) : π₁ = π₂ := by
  ext t; let Val := Finset.univ.filter fun v ↦ endLis π₁ (π₁⁻¹ v) = endLis π₁ t
  have hcard : (Val.filter (π₁ t < ·)).card = (Val.filter (π₂ t < ·)).card :=
    (card_pos_filter_lt_eq π₁ t (fun _ ↦ rfl) (fun _ ↦ rfl)).symm.trans
      (card_pos_filter_lt_eq π₂ t (fun u ↦ (hc₁ u).symm) (fun v ↦ (hc₂ v).symm))
  have hv₁ : π₁ t ∈ Val := by simp [Val]
  have hv₂ : π₂ t ∈ Val := by
    have hinv : π₂⁻¹ (π₂ t) = t := by simp
    simp only [Val, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hc₂, hinv, ← hc₁ t]
  have hss : ∀ {a b : Fin K}, a < b → b ∈ Val →
      (Val.filter (b < ·)).card < (Val.filter (a < ·)).card := fun {a b} hab hb ↦
    Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun v hv ↦ by
      simp only [Finset.mem_filter] at hv ⊢; exact ⟨hv.1, hab.trans hv.2⟩).mpr
      ⟨b, Finset.mem_filter.mpr ⟨hb, hab⟩, by simp⟩)
  rcases lt_trichotomy (π₁ t) (π₂ t) with hlt | heq | hgt
  · exact absurd (hss hlt hv₂) (by omega)
  · exact congrArg Fin.val heq
  · exact absurd (hss hgt hv₁) (by omega)

/-- Counting bound: for `1 ≤ K` and `1 ≤ s`, the number of permutations `π` in `S_K` with
`π.lis < s` is at most `(s - 1) ^ (2 * K)`. -/
theorem card_filter_lis_lt_le {K s : ℕ} (hK : 1 ≤ K) (hs : 1 ≤ s) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin K) ↦ π.lis < s).card ≤ (s - 1) ^ (2 * K) := by
  rcases eq_or_lt_of_le hs with rfl | _
  · rw [show Finset.univ.filter (fun π : Equiv.Perm (Fin K) ↦ π.lis < 1) = ∅ by
      ext π; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_lt]; exact Equiv.Perm.lis_pos hK π, Finset.card_empty]; exact Nat.zero_le _
  · let S := Finset.univ.filter fun π : Equiv.Perm (Fin K) ↦ π.lis < s
    let f : S → (Fin K → Fin (s - 1)) × (Fin K → Fin (s - 1)) := fun π ↦
      (fun t ↦ ⟨endLis π.1 t - 1, by
        have h1 := one_le_endLis π.1 t; have h2 := endLis_le_lis π.1 t
        have h3 : π.1.lis < s := (Finset.mem_filter.mp π.2).2; omega⟩,
       fun v ↦ ⟨endLis π.1 (π.1⁻¹ v) - 1, by
        have h1 := one_le_endLis π.1 (π.1⁻¹ v); have h2 := endLis_le_lis π.1 (π.1⁻¹ v)
        have h3 : π.1.lis < s := (Finset.mem_filter.mp π.2).2; omega⟩)
    have hinj : Function.Injective f := fun π₁ π₂ hfeq ↦ Subtype.ext (perm_eq_of_endLis_eq
      (fun t ↦ by have ht := congrArg (fun p ↦ (p.1 t).val) hfeq; dsimp only [f] at ht
                  have ha := one_le_endLis π₁.1 t; have hb := one_le_endLis π₂.1 t; omega)
      (fun v ↦ by have hv := congrArg (fun p ↦ (p.2 v).val) hfeq; dsimp only [f] at hv
                  have ha := one_le_endLis π₁.1 (π₁.1⁻¹ v)
                  have hb := one_le_endLis π₂.1 (π₂.1⁻¹ v); omega))
    calc S.card = Fintype.card S := (Fintype.card_coe S).symm
      _ ≤ Fintype.card ((Fin K → Fin (s - 1)) × (Fin K → Fin (s - 1))) :=
          Fintype.card_le_of_injective f hinj
      _ = (s - 1) ^ (2 * K) := by
          simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]; rw [two_mul, pow_add]

/-- Probability bound for permutations with bounded longest increasing subsequence: for `1 ≤ K`
and `2 ≤ s`, under the uniform measure on `Equiv.Perm (Fin K)`,
`ℙ(π.lis < s) ≤ ((s : ℝ) - 1) ^ (2 * K) / K!`. -/
theorem perm_uniformMeasure_real_lis_lt_le {K s : ℕ} (hK : 1 ≤ K) (hs : 2 ≤ s)
    [MeasurableSpace (Equiv.Perm (Fin K))] [MeasurableSingletonClass (Equiv.Perm (Fin K))] :
    ((Equiv.Perm.uniformMeasure (Fin K)).real {π : Equiv.Perm (Fin K) | π.lis < s}) ≤
      (((s : ℝ) - 1) ^ (2 * K)) / (K.factorial : ℝ) := by
  classical
  rw [Equiv.Perm.uniformMeasure_real_setOf, Fintype.card_fin]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  simpa [Nat.cast_sub (by omega : 1 ≤ s)] using
    (Nat.cast_le (α := ℝ)).mpr (card_filter_lis_lt_le hK (by omega : 1 ≤ s))

/-- Specialization of `perm_uniformMeasure_real_lis_lt_le` to the discrete measurable space `⊤`
on `Equiv.Perm (Fin K)`. -/
theorem perm_uniformMeasure_top_real_lis_lt_le {K s : ℕ} (hK : 1 ≤ K) (hs : 2 ≤ s) :
    ((@Equiv.Perm.uniformMeasure (Fin K) ⊤).real {π : Equiv.Perm (Fin K) | π.lis < s}) ≤
      (((s : ℝ) - 1) ^ (2 * K)) / (K.factorial : ℝ) :=
  let _ : MeasurableSpace (Equiv.Perm (Fin K)) := ⊤
  have _ : MeasurableSingletonClass (Equiv.Perm (Fin K)) := ⟨fun _ ↦ trivial⟩
  perm_uniformMeasure_real_lis_lt_le hK hs
end CountingLIS
end Papers.arxiv_2606_32015
