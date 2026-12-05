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

public import Papers.arxiv_2610_04809.StarCorollaries

import Mathlib.Tactic.FinCases

/-!
# Merging Stars in a Descending Star Network

Formalizes Section 4 of Sihong Pan, Mark Skandera, and Jiayuan Wang,
*From Unit Interval Orders to Totally Nonnegative Matrices: Permanental Inequalities and
Bruhat-Increasing Bijections* (`arXiv:2610.04809`), proved under standard Lean axioms.

## Main declarations

- `permanent_le_of_le`, `permanent_submatrix_mul_compl_le`: entrywise monotonicity of permanents
  and complementary principal permanent products for matrices with nonnegative entries.
- `phiMerge`: the `h`-merge map $\phi_h : \mathcal{D}_n \to \mathcal{D}_n$ combining all stars
  whose defining intervals intersect $[h, h + 1]$ into a single star $[c_p, d_q]$.
- `phiMerge_unique_cut`: when $1 \le h \le n$, $\phi_h(F)$ has a unique star intersecting
  $[h, h + 1]$.
- `pathMatrix_le_phiMerge`, `permanent_submatrix_mul_compl_le_phiMerge`: path-matrix dominance
  $F \mapsto \phi_h(F)$ and permanent inequality on arbitrary principal complements.
- `pathMatrix_submatrix_prefix_eq_phiMerge`, `pathMatrix_submatrix_compl_prefix_eq_phiMerge`,
  `card_pathFamily_prefix_mul_compl_phiMerge`: invariance of $[1, h]$ and $[h + 1, n]$ blocks
  and path-family counts under $\phi_h$.
- `example_phiMerge_ten`, `example_phiMerge_four_matrices`: worked $n = 10$ verification from
  Section 4.

## Source correspondence

- Proposition 4.1: `permanent_le_of_le`,
  `permanent_submatrix_le_of_le`, `permanent_submatrix_mul_compl_le`.
- Construction of $\phi_h$ (`main.tex:2615-2627`): `phiMerge`.
- Examples (`main.tex:2633-2746, 2844-2871`): `example_phiMerge_ten`,
  `example_phiMerge_four_matrices`.
- Corollary 4.2: `pathMatrix_le_phiMerge`,
  `permanent_submatrix_mul_compl_le_phiMerge`, `card_pathFamily_mul_compl_le_phiMerge`.
- Proposition 4.3:
  `pathMatrix_submatrix_prefix_eq_phiMerge`, `pathMatrix_submatrix_compl_prefix_eq_phiMerge`,
  `card_pathFamily_prefix_eq_phiMerge`, `card_pathFamily_compl_prefix_eq_phiMerge`,
  `card_pathFamily_prefix_mul_compl_phiMerge`.

## Formalization Notes

None.
-/

public section

open Finset Matrix TauCeti
open scoped Nat

namespace Papers.arxiv_2610_04809

/-! ### 1. Monotonicity of permanents under entrywise bounds (`prop: obvious perm inequality`) -/

section PermanentMono

/-- Nonnegativity of `A.permanent` when every entry of `A` is nonnegative. -/
private lemma permanent_nonneg_of_nonneg {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]
    [PartialOrder R] [IsOrderedRing R] {A : Matrix ι ι R} (h0 : ∀ i j, 0 ≤ A i j) :
    0 ≤ A.permanent :=
  Finset.sum_nonneg fun σ _ ↦ Finset.prod_nonneg fun i _ ↦ h0 (σ i) i

/-- **Proposition 4.1**: if `0 ≤ A i j ≤ B i j` for all
`i, j`, then `A.permanent ≤ B.permanent`. -/
theorem permanent_le_of_le {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]
    [PartialOrder R] [IsOrderedRing R] {A B : Matrix ι ι R} (h0 : ∀ i j, 0 ≤ A i j)
    (hAB : ∀ i j, A i j ≤ B i j) : A.permanent ≤ B.permanent := by
  refine Finset.sum_le_sum fun σ _ ↦ ?_
  exact Finset.prod_le_prod₀ (fun i _ ↦ h0 (σ i) i) fun i _ ↦ hAB (σ i) i

/-- Entrywise monotonicity for any principal submatrix permanent. -/
theorem permanent_submatrix_le_of_le {n : ℕ} {R : Type*} [CommSemiring R] [PartialOrder R]
    [IsOrderedRing R] {A B : Matrix (Fin n) (Fin n) R} (h0 : ∀ i j, 0 ≤ A i j)
    (hAB : ∀ i j, A i j ≤ B i j) (L : Finset (Fin n)) :
    (A.submatrix (L.orderEmbOfFin rfl) (L.orderEmbOfFin rfl)).permanent ≤
      (B.submatrix (L.orderEmbOfFin rfl) (L.orderEmbOfFin rfl)).permanent :=
  permanent_le_of_le (fun _ _ ↦ h0 _ _) (fun _ _ ↦ hAB _ _)

/-- **Proposition 4.1 (`\label{prop: obvious perm inequality}`, complementary submatrices)**: if
`0 ≤ A i j ≤ B i j` for all `i, j`, then for any `L : Finset (Fin n)`,
`perm(A_{L, L}) * perm(A_{Lᶜ, Lᶜ}) ≤ perm(B_{L, L}) * perm(B_{Lᶜ, Lᶜ})`. -/
theorem permanent_submatrix_mul_compl_le {n : ℕ} {R : Type*} [CommSemiring R] [PartialOrder R]
    [IsOrderedRing R] {A B : Matrix (Fin n) (Fin n) R} (h0 : ∀ i j, 0 ≤ A i j)
    (hAB : ∀ i j, A i j ≤ B i j) (L : Finset (Fin n)) :
    (A.submatrix (L.orderEmbOfFin rfl) (L.orderEmbOfFin rfl)).permanent *
        (A.submatrix (Lᶜ.orderEmbOfFin rfl) (Lᶜ.orderEmbOfFin rfl)).permanent ≤
      (B.submatrix (L.orderEmbOfFin rfl) (L.orderEmbOfFin rfl)).permanent *
        (B.submatrix (Lᶜ.orderEmbOfFin rfl) (Lᶜ.orderEmbOfFin rfl)).permanent :=
  mul_le_mul (permanent_submatrix_le_of_le h0 hAB L) (permanent_submatrix_le_of_le h0 hAB Lᶜ)
    (permanent_nonneg_of_nonneg fun _ _ ↦ h0 _ _)
    (permanent_nonneg_of_nonneg fun _ _ ↦ (h0 _ _).trans (hAB _ _))

end PermanentMono

/-! ### 2. The `h`-merge operation `\phi_h : \mathcal{D}_n \to \mathcal{D}_n` -/

section PhiMerge

private def cutIndexFinset {n : ℕ} (h : ℕ) (F : DescendingStarNetwork n) :
    Finset (Fin F.intervals.length) :=
  Finset.univ.filter fun t ↦ intervalIntersectsCut h F.intervals[t.val] = true

private lemma mem_cutIndexFinset_iff {n : ℕ} (h : ℕ) (F : DescendingStarNetwork n)
    (t : Fin F.intervals.length) :
    t ∈ cutIndexFinset h F ↔ intervalIntersectsCut h F.intervals[t.val] = true := by
  simp [cutIndexFinset]

private lemma cutIndexFinset_nonempty {n : ℕ} {h : ℕ} (hh : 1 ≤ h) (hhn : h ≤ n)
    (F : DescendingStarNetwork n) : (cutIndexFinset h F).Nonempty := by
  obtain ⟨_, hiv, h1, h2⟩ := F.covering ⟨h - 1, by omega⟩
  obtain ⟨t, ht, hteq⟩ := List.mem_iff_getElem.mp hiv
  have h1' : (F.intervals[(⟨t, ht⟩ : Fin F.intervals.length).val]).1.val ≤ h - 1 :=
    Fin.le_def.mp (hteq ▸ h1)
  have h2' : h - 1 ≤ (F.intervals[(⟨t, ht⟩ : Fin F.intervals.length).val]).2.val :=
    Fin.le_def.mp (hteq ▸ h2)
  exact ⟨⟨t, ht⟩, (mem_cutIndexFinset_iff h F ⟨t, ht⟩).mpr <|
    (intervalIntersectsCut_iff h _).mpr ⟨by omega, by omega⟩⟩

private def phiMergeList {n : ℕ} (h : ℕ) (F : DescendingStarNetwork n) :
    List (Fin n × Fin n) :=
  if hS : (cutIndexFinset h F).Nonempty then
    let q := (cutIndexFinset h F).min' hS
    let p := (cutIndexFinset h F).max' hS
    F.intervals.take q.val ++ [(F.intervals[p.val].1, F.intervals[q.val].2)] ++
      F.intervals.drop (p.val + 1)
  else F.intervals

private lemma phiMergeList_fst_le_snd {n : ℕ} (h : ℕ) (F : DescendingStarNetwork n) :
    ∀ iv ∈ phiMergeList h F, iv.1 ≤ iv.2 := by
  intro iv hiv
  by_cases hS : (cutIndexFinset h F).Nonempty
  · simp only [phiMergeList, hS, ↓reduceDIte, List.mem_append, List.mem_singleton] at hiv
    rcases hiv with (hm | rfl) | hm
    · exact F.fst_le_snd iv (List.mem_of_mem_take hm)
    · have hqp := (cutIndexFinset h F).min'_le _ ((cutIndexFinset h F).max'_mem hS)
      exact (F.fst_le_of_le hqp _).trans (F.fst_le_snd_getElem _ _)
    · exact F.fst_le_snd iv (List.mem_of_mem_drop hm)
  · simp only [phiMergeList, hS, ↓reduceDIte] at hiv
    exact F.fst_le_snd iv hiv

private lemma phiMergeList_fst_anti {n : ℕ} (h : ℕ) (F : DescendingStarNetwork n) :
    (phiMergeList h F).Pairwise (fun u v ↦ v.1 < u.1) := by
  by_cases hS : (cutIndexFinset h F).Nonempty
  · simp only [phiMergeList, hS, ↓reduceDIte]
    set q := (cutIndexFinset h F).min' hS
    set p := (cutIndexFinset h F).max' hS
    have hqp : q ≤ p := (cutIndexFinset h F).min'_le _ ((cutIndexFinset h F).max'_mem hS)
    have hqp' : q.val ≤ p.val := hqp
    have htake : (F.intervals.take q.val).Pairwise (fun u v ↦ v.1 < u.1) :=
      F.fst_anti.sublist (List.take_sublist _ _)
    have hdrop : (F.intervals.drop (p.val + 1)).Pairwise (fun u v ↦ v.1 < u.1) :=
      F.fst_anti.sublist (List.drop_sublist _ _)
    have hfst : ((F.intervals.take q.val) ++
        [(F.intervals[p.val].1, F.intervals[q.val].2)]).Pairwise (fun u v ↦ v.1 < u.1) := by
      refine List.pairwise_append.mpr ⟨htake, List.pairwise_singleton _ _, ?_⟩
      intro u hu v hv
      simp only [List.mem_singleton] at hv
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
      simp only [List.getElem_take]
      rw [List.length_take] at hi
      have hi_lt : i < q.val := lt_of_lt_of_le hi (Nat.min_le_left _ _)
      rw [hv]
      exact F.fst_strictAnti (hi_lt.trans_le hqp') p.isLt
    refine List.pairwise_append.mpr ⟨hfst, hdrop, ?_⟩
    intro u hu v hv
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
    simp only [List.getElem_drop]
    have hjt : p.val + 1 + j < F.intervals.length := by rw [List.length_drop] at hj; omega
    simp only [List.mem_append, List.mem_singleton] at hu
    rcases hu with hu | rfl
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
      rw [List.length_take] at hi
      have hi_lt : i < q.val := lt_of_lt_of_le hi (Nat.min_le_left _ _)
      simpa only [List.getElem_take] using
        F.fst_strictAnti (by omega : i < p.val + 1 + j) hjt
    · exact F.fst_strictAnti (by omega) hjt
  · simp only [phiMergeList, hS, ↓reduceDIte]
    exact F.fst_anti

private lemma phiMergeList_snd_anti {n : ℕ} (h : ℕ) (F : DescendingStarNetwork n) :
    (phiMergeList h F).Pairwise (fun u v ↦ v.2 < u.2) := by
  by_cases hS : (cutIndexFinset h F).Nonempty
  · simp only [phiMergeList, hS, ↓reduceDIte]
    set q := (cutIndexFinset h F).min' hS
    set p := (cutIndexFinset h F).max' hS
    have hqp : q ≤ p := (cutIndexFinset h F).min'_le _ ((cutIndexFinset h F).max'_mem hS)
    have hqp' : q.val ≤ p.val := hqp
    have htake : (F.intervals.take q.val).Pairwise (fun u v ↦ v.2 < u.2) :=
      F.snd_anti.sublist (List.take_sublist _ _)
    have hdrop : (F.intervals.drop (p.val + 1)).Pairwise (fun u v ↦ v.2 < u.2) :=
      F.snd_anti.sublist (List.drop_sublist _ _)
    have hsnd : ((F.intervals.take q.val) ++
        [(F.intervals[p.val].1, F.intervals[q.val].2)]).Pairwise (fun u v ↦ v.2 < u.2) := by
      refine List.pairwise_append.mpr ⟨htake, List.pairwise_singleton _ _, ?_⟩
      intro u hu v hv
      simp only [List.mem_singleton] at hv
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
      rw [List.length_take] at hi
      have hi_lt : i < q.val := lt_of_lt_of_le hi (Nat.min_le_left _ _)
      rw [hv]
      simpa only [List.getElem_take] using F.snd_strictAnti hi_lt q.isLt
    refine List.pairwise_append.mpr ⟨hsnd, hdrop, ?_⟩
    intro u hu v hv
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
    simp only [List.getElem_drop]
    have hjt : p.val + 1 + j < F.intervals.length := by rw [List.length_drop] at hj; omega
    simp only [List.mem_append, List.mem_singleton] at hu
    rcases hu with hu | rfl
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
      rw [List.length_take] at hi
      have hi_lt : i < q.val := lt_of_lt_of_le hi (Nat.min_le_left _ _)
      simpa only [List.getElem_take] using
        F.snd_strictAnti (by omega : i < p.val + 1 + j) hjt
    · exact F.snd_strictAnti (by omega : q.val < p.val + 1 + j) hjt
  · simp only [phiMergeList, hS, ↓reduceDIte]
    exact F.snd_anti

private lemma phiMergeList_covering {n : ℕ} (h : ℕ) (F : DescendingStarNetwork n) :
    ∀ i : Fin n, ∃ iv ∈ phiMergeList h F, iv.1 ≤ i ∧ i ≤ iv.2 := by
  intro i
  obtain ⟨iv, hiv, h1, h2⟩ := F.covering i
  by_cases hS : (cutIndexFinset h F).Nonempty
  · simp only [phiMergeList, hS, ↓reduceDIte, List.mem_append, List.mem_singleton]
    set q := (cutIndexFinset h F).min' hS
    set p := (cutIndexFinset h F).max' hS
    obtain ⟨t, ht, hteq⟩ := List.mem_iff_getElem.mp hiv
    subst hteq
    rcases lt_or_ge t q.val with htq | hqt
    · refine ⟨F.intervals[t], Or.inl (Or.inl ?_), h1, h2⟩
      exact List.mem_iff_getElem.mpr ⟨t, by rw [List.length_take]; omega, by simp⟩
    · rcases le_or_gt t p.val with htp | hpt
      · refine ⟨(F.intervals[p.val].1, F.intervals[q.val].2), Or.inl (Or.inr rfl), ?_, ?_⟩
        · exact (F.fst_le_of_le htp p.isLt).trans h1
        · exact h2.trans (F.snd_le_of_le hqt ht)
      · refine ⟨F.intervals[t], Or.inr ?_, h1, h2⟩
        refine List.mem_iff_getElem.mpr ⟨t - (p.val + 1), by rw [List.length_drop]; omega, ?_⟩
        simp only [List.getElem_drop]
        congr 1; change p.val + 1 + (t - (p.val + 1)) = t; omega
  · simp only [phiMergeList, hS, ↓reduceDIte]
    exact ⟨iv, hiv, h1, h2⟩

/-- **The `h`-merge map** $\phi_h : \mathcal{D}_n \to \mathcal{D}_n$ (`main.tex:2615-2627`):
merges all stars in `F` whose intervals intersect $[h, h + 1]$ (in 1-based coordinates) into the
single star $[c_p, d_q]$, where $q = \min S$ and $p = \max S$ among cut-intersecting indices. -/
def phiMerge {n : ℕ} (h : ℕ) (F : DescendingStarNetwork n) : DescendingStarNetwork n where
  intervals := phiMergeList h F
  fst_le_snd := phiMergeList_fst_le_snd h F
  fst_anti := phiMergeList_fst_anti h F
  snd_anti := phiMergeList_snd_anti h F
  covering := phiMergeList_covering h F

private lemma phiMerge_intervals {n : ℕ} (h : ℕ) (F : DescendingStarNetwork n) :
    (phiMerge h F).intervals = phiMergeList h F := rfl

theorem phiMerge_of_not_nonempty {n : ℕ} (h : ℕ) (F : DescendingStarNetwork n)
    (hS : ¬ (Finset.univ.filter fun t : Fin F.intervals.length ↦
      intervalIntersectsCut h F.intervals[t.val] = true).Nonempty) :
    phiMerge h F = F := by
  ext1
  rw [phiMerge_intervals, phiMergeList]
  have hS' : ¬ (cutIndexFinset h F).Nonempty := hS
  simp [hS']

theorem phiMerge_intervals_of_nonempty {n : ℕ} (h : ℕ) (F : DescendingStarNetwork n)
    (hS : (Finset.univ.filter fun t : Fin F.intervals.length ↦
      intervalIntersectsCut h F.intervals[t.val] = true).Nonempty) :
    (phiMerge h F).intervals =
      F.intervals.take
          ((Finset.univ.filter fun t : Fin F.intervals.length ↦
            intervalIntersectsCut h F.intervals[t.val] = true).min' hS).val ++
        [(F.intervals[((Finset.univ.filter fun t : Fin F.intervals.length ↦
            intervalIntersectsCut h F.intervals[t.val] = true).max' hS).val].1,
          F.intervals[((Finset.univ.filter fun t : Fin F.intervals.length ↦
            intervalIntersectsCut h F.intervals[t.val] = true).min' hS).val].2)] ++
      F.intervals.drop
          (((Finset.univ.filter fun t : Fin F.intervals.length ↦
            intervalIntersectsCut h F.intervals[t.val] = true).max' hS).val + 1) := by
  have hS' : (cutIndexFinset h F).Nonempty := hS
  rw [phiMerge_intervals, phiMergeList, dite_eq_left hS']
  rfl

/-- If `p` is the unique star in `F` intersecting `[h, h + 1]`, then `phiMerge h F = F`. -/
theorem phiMerge_eq_self_of_unique {n : ℕ} (h : ℕ) (F : DescendingStarNetwork n)
    (p : Fin F.intervals.length)
    (hp : ∀ t : Fin F.intervals.length,
      intervalIntersectsCut h F.intervals[t.val] = true ↔ t = p) :
    phiMerge h F = F := by
  have hS : (cutIndexFinset h F).Nonempty :=
    ⟨p, (mem_cutIndexFinset_iff h F p).mpr ((hp p).mpr rfl)⟩
  have hset : cutIndexFinset h F = {p} := by
    ext t; simp [mem_cutIndexFinset_iff, hp t]
  have hmin : (cutIndexFinset h F).min' hS = p := by
    have hm : (cutIndexFinset h F).min' hS ∈ ({p} : Finset _) :=
      hset ▸ (cutIndexFinset h F).min'_mem hS
    exact Finset.mem_singleton.mp hm
  have hmax : (cutIndexFinset h F).max' hS = p := by
    have hm : (cutIndexFinset h F).max' hS ∈ ({p} : Finset _) :=
      hset ▸ (cutIndexFinset h F).max'_mem hS
    exact Finset.mem_singleton.mp hm
  ext1
  simp only [phiMerge_intervals, phiMergeList, dite_eq_left hS, hmin, hmax]
  refine List.ext_getElem ?_ fun i hi1 hi2 ↦ ?_
  · have hlt : p.val < F.intervals.length := p.isLt
    simp only [List.length_append, List.length_take, List.length_cons, List.length_nil,
      List.length_drop]
    omega
  · have hlt : p.val < F.intervals.length := p.isLt
    have htake_len : (F.intervals.take p.val).length = p.val := List.length_take_of_le hlt.le
    rcases lt_trichotomy i p.val with hip | rfl | hpi
    · rw [List.getElem_append_left (by simp; omega),
        List.getElem_append_left (by simp; omega), List.getElem_take]
    · rw [List.getElem_append_left (by simp),
        List.getElem_append_right (by simp [htake_len])]
      simp [htake_len]
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_append, htake_len, List.length_cons, List.length_nil,
        List.getElem_drop]
      congr 1; omega

/-- Whenever `1 ≤ h ≤ n`, the merged network `phiMerge h F` has a unique star intersecting
`[h, h + 1]` (namely the merged star at index `q'`). -/
theorem phiMerge_unique_cut {n : ℕ} {h : ℕ} (hh : 1 ≤ h) (hhn : h ≤ n)
    (F : DescendingStarNetwork n) :
    ∃ q' : Fin (phiMerge h F).intervals.length,
      ∀ t : Fin (phiMerge h F).intervals.length,
        intervalIntersectsCut h (phiMerge h F).intervals[t.val] = true ↔ t = q' := by
  have hS := cutIndexFinset_nonempty hh hhn F
  set q := (cutIndexFinset h F).min' hS
  set p := (cutIndexFinset h F).max' hS
  have hqS := (intervalIntersectsCut_iff h _).mp ((mem_cutIndexFinset_iff h F q).mp
    ((cutIndexFinset h F).min'_mem hS))
  have hpS := (intervalIntersectsCut_iff h _).mp ((mem_cutIndexFinset_iff h F p).mp
    ((cutIndexFinset h F).max'_mem hS))
  have hlist : (phiMerge h F).intervals =
      F.intervals.take q.val ++ [(F.intervals[p.val].1, F.intervals[q.val].2)] ++
        F.intervals.drop (p.val + 1) := by
    rw [phiMerge_intervals, phiMergeList, dite_eq_left hS]
  have htake_len : (F.intervals.take q.val).length = q.val :=
    List.length_take_of_le q.isLt.le
  have hlen : (phiMerge h F).intervals.length =
      q.val + 1 + (F.intervals.length - (p.val + 1)) := by
    rw [hlist]
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_drop, htake_len]
  let q' : Fin (phiMerge h F).intervals.length := ⟨q.val, by omega⟩
  refine ⟨q', fun t ↦ ⟨fun ht ↦ ?_, fun hteq ↦ ?_⟩⟩
  · by_contra hne
    have htv : t.val ≠ q.val := fun hval ↦ hne (Fin.ext hval)
    rcases lt_or_gt_of_ne htv with htq | hqt
    · have hget : (phiMerge h F).intervals[t.val] = F.intervals[t.val] := by
        simp only [hlist]
        rw [List.getElem_append_left (by simp [htake_len]; omega),
          List.getElem_append_left (by simp [htake_len]; omega), List.getElem_take]
      rw [hget] at ht
      have hmem : (⟨t.val, htq.trans q.isLt⟩ : Fin F.intervals.length) ∈ cutIndexFinset h F :=
        (mem_cutIndexFinset_iff h F _).mpr ht
      exact htq.not_ge ((cutIndexFinset h F).min'_le _ hmem)
    · have hget : (phiMerge h F).intervals[t.val] =
          F.intervals[p.val + 1 + (t.val - (q.val + 1))] := by
        simp only [hlist]
        rw [List.getElem_append_right (by simp [htake_len]; omega)]
        simp only [List.length_append, htake_len, List.length_cons, List.length_nil,
          List.getElem_drop]
      rw [hget] at ht
      have hmem : (⟨p.val + 1 + (t.val - (q.val + 1)), by omega⟩ : Fin F.intervals.length) ∈
          cutIndexFinset h F := (mem_cutIndexFinset_iff h F _).mpr ht
      have hle := (cutIndexFinset h F).le_max' _ hmem
      have hle' : p.val + 1 + (t.val - (q.val + 1)) ≤ p.val := Fin.le_def.mp hle
      omega
  · subst hteq
    have hq'v : q'.val = q.val := rfl
    have hget : (phiMerge h F).intervals[q'.val] =
        (F.intervals[p.val].1, F.intervals[q.val].2) := by
      simp only [hlist, hq'v]
      rw [List.getElem_append_left (by simp [htake_len]),
        List.getElem_append_right (by simp [htake_len])]
      simp [htake_len]
    rw [hget, intervalIntersectsCut_iff]
    exact ⟨hpS.1, hqS.2⟩

end PhiMerge

/-! ### 3. Dominance and block invariance (`more ones implies greater per`, Prop. 4.3) -/

section DominanceAndContraction

/-- **Corollary 4.2 (`\label{more ones implies greater per}`, entrywise bound)**: every entry of
`F.pathMatrix` is at most the corresponding entry of `(phiMerge h F).pathMatrix`. -/
theorem pathMatrix_le_phiMerge {n : ℕ} (h : ℕ) (F : DescendingStarNetwork n) (i j : Fin n) :
    F.pathMatrix i j ≤ (phiMerge h F).pathMatrix i j := by
  have hle_case : ∀ ⦃u v : Fin n⦄, u ≤ v → F.pathMatrix u v ≤ (phiMerge h F).pathMatrix u v := by
    intro u v huv
    rcases F.pathMatrix_eq_zero_or_one u v with h0 | h1
    · simp [h0]
    · obtain ⟨iv, hiv, h1u, hv2⟩ := (F.pathMatrix_eq_one_iff_of_le huv).mp h1
      suffices h2 : (phiMerge h F).pathMatrix u v = 1 by rw [h1, h2]
      rw [(phiMerge h F).pathMatrix_eq_one_iff_of_le huv]
      by_cases hS : (cutIndexFinset h F).Nonempty
      · set q := (cutIndexFinset h F).min' hS
        set p := (cutIndexFinset h F).max' hS
        obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hiv
        rw [phiMerge_intervals, phiMergeList, dite_eq_left hS]
        simp only [List.mem_append, List.mem_singleton]
        rcases lt_or_ge t q.val with htq | hqt
        · refine ⟨F.intervals[t], Or.inl (Or.inl ?_), h1u, hv2⟩
          exact List.mem_iff_getElem.mpr ⟨t, by rw [List.length_take]; omega, by simp⟩
        · rcases le_or_gt t p.val with htp | hpt
          · refine ⟨(F.intervals[p.val].1, F.intervals[q.val].2), Or.inl (Or.inr rfl), ?_, ?_⟩
            · exact (F.fst_le_of_le htp p.isLt).trans h1u
            · exact hv2.trans (F.snd_le_of_le hqt ht)
          · refine ⟨F.intervals[t], Or.inr ?_, h1u, hv2⟩
            refine List.mem_iff_getElem.mpr ⟨t - (p.val + 1), by rw [List.length_drop]; omega, ?_⟩
            simp only [List.getElem_drop]
            congr 1; change p.val + 1 + (t - (p.val + 1)) = t; omega
      · refine ⟨iv, ?_, h1u, hv2⟩
        rw [phiMerge_intervals, phiMergeList, dite_eq_right hS]
        exact hiv
  rcases le_or_gt i j with hij | hji
  · exact hle_case hij
  · rcases F.pathMatrix_eq_zero_or_one i j with h0 | h1
    · simp [h0]
    · have hsteps := (F.pathMatrix_eq_one_iff_of_gt hji).mp h1
      suffices h2 : (phiMerge h F).pathMatrix i j = 1 by rw [h1, h2]
      rw [(phiMerge h F).pathMatrix_eq_one_iff_of_gt hji]
      intro k hk hjk
      have hle := hle_case (show k ≤ ⟨k.val + 1, (Nat.succ_le_of_lt hk).trans_lt i.isLt⟩ from
        Fin.le_def.mpr (Nat.le_succ k.val))
      rw [hsteps k hk hjk] at hle
      exact le_antisymm ((phiMerge h F).pathMatrix_le_one _ _) hle

/-- **Corollary 4.2**: for every `h : ℕ` and
`L : Finset (Fin n)`, passing from `F` to `phiMerge h F` weakly increases
`perm(A_{L, L}) * perm(A_{Lᶜ, Lᶜ})`. -/
theorem permanent_submatrix_mul_compl_le_phiMerge {n : ℕ} (h : ℕ) (F : DescendingStarNetwork n)
    (L : Finset (Fin n)) :
    (F.pathMatrix.submatrix (L.orderEmbOfFin rfl) (L.orderEmbOfFin rfl)).permanent *
        (F.pathMatrix.submatrix (Lᶜ.orderEmbOfFin rfl) (Lᶜ.orderEmbOfFin rfl)).permanent ≤
      ((phiMerge h F).pathMatrix.submatrix (L.orderEmbOfFin rfl)
          (L.orderEmbOfFin rfl)).permanent *
        ((phiMerge h F).pathMatrix.submatrix (Lᶜ.orderEmbOfFin rfl)
          (Lᶜ.orderEmbOfFin rfl)).permanent :=
  permanent_submatrix_mul_compl_le (fun _ _ ↦ Nat.zero_le _) (pathMatrix_le_phiMerge h F) L

/-- Path-family cardinality form of Corollary 4.2. -/
theorem card_pathFamily_mul_compl_le_phiMerge {n : ℕ} (h : ℕ) (F : DescendingStarNetwork n)
    (L : Finset (Fin n)) :
    Nat.card (F.PathFamily L L rfl) * Nat.card (F.PathFamily Lᶜ Lᶜ rfl) ≤
      Nat.card ((phiMerge h F).PathFamily L L rfl) *
        Nat.card ((phiMerge h F).PathFamily Lᶜ Lᶜ rfl) := by
  rw [← F.permanent_pathMatrix_submatrix L L rfl, ← F.permanent_pathMatrix_submatrix Lᶜ Lᶜ rfl,
    ← (phiMerge h F).permanent_pathMatrix_submatrix L L rfl,
    ← (phiMerge h F).permanent_pathMatrix_submatrix Lᶜ Lᶜ rfl]
  exact permanent_submatrix_mul_compl_le_phiMerge h F L

private lemma pathMatrix_phiMerge_le_of_prefix {n : ℕ} (h : ℕ) (F : DescendingStarNetwork n)
    {i j : Fin n} (hi : i.val < h) (hj : j.val < h) :
    (phiMerge h F).pathMatrix i j ≤ F.pathMatrix i j := by
  have hle_case : ∀ ⦃u v : Fin n⦄, u ≤ v → u.val < h → v.val < h →
      (phiMerge h F).pathMatrix u v ≤ F.pathMatrix u v := by
    intro u v huv _ hvh
    rcases (phiMerge h F).pathMatrix_eq_zero_or_one u v with h0 | h1
    · simp [h0]
    · obtain ⟨iv, hiv, h1u, hv2⟩ := ((phiMerge h F).pathMatrix_eq_one_iff_of_le huv).mp h1
      suffices h2 : F.pathMatrix u v = 1 by rw [h1, h2]
      rw [F.pathMatrix_eq_one_iff_of_le huv]
      by_cases hS : (cutIndexFinset h F).Nonempty
      · rw [phiMerge_intervals, phiMergeList, dite_eq_left hS] at hiv
        simp only [List.mem_append, List.mem_singleton] at hiv
        set q := (cutIndexFinset h F).min' hS
        set p := (cutIndexFinset h F).max' hS
        rcases hiv with (hm | rfl) | hm
        · exact ⟨iv, List.mem_of_mem_take hm, h1u, hv2⟩
        · have hpS := (intervalIntersectsCut_iff h _).mp ((mem_cutIndexFinset_iff h F p).mp
            ((cutIndexFinset h F).max'_mem hS))
          have hvp : v ≤ F.intervals[p.val].2 := Fin.le_def.mpr (by omega)
          exact ⟨F.intervals[p.val], List.getElem_mem p.isLt, h1u, hvp⟩
        · exact ⟨iv, List.mem_of_mem_drop hm, h1u, hv2⟩
      · rw [phiMerge_intervals, phiMergeList, dite_eq_right hS] at hiv
        exact ⟨iv, hiv, h1u, hv2⟩
  rcases le_or_gt i j with hij | hji
  · exact hle_case hij hi hj
  · rcases (phiMerge h F).pathMatrix_eq_zero_or_one i j with h0 | h1
    · simp [h0]
    · have hsteps := ((phiMerge h F).pathMatrix_eq_one_iff_of_gt hji).mp h1
      suffices h2 : F.pathMatrix i j = 1 by rw [h1, h2]
      rw [F.pathMatrix_eq_one_iff_of_gt hji]
      intro k hk hjk
      have hle := hle_case (show k ≤ ⟨k.val + 1, (Nat.succ_le_of_lt hk).trans_lt i.isLt⟩ from
        Fin.le_def.mpr (Nat.le_succ k.val)) (Nat.lt_trans hk hi) (by
          change k.val + 1 < h; have : k.val < i.val := hk; omega)
      rw [hsteps k hk hjk] at hle
      exact le_antisymm (F.pathMatrix_le_one _ _) hle

private lemma pathMatrix_phiMerge_le_of_compl_prefix {n : ℕ} (h : ℕ)
    (F : DescendingStarNetwork n) {i j : Fin n} (hi : h ≤ i.val) (hj : h ≤ j.val) :
    (phiMerge h F).pathMatrix i j ≤ F.pathMatrix i j := by
  have hle_case : ∀ ⦃u v : Fin n⦄, u ≤ v → h ≤ u.val → h ≤ v.val →
      (phiMerge h F).pathMatrix u v ≤ F.pathMatrix u v := by
    intro u v huv huh _
    rcases (phiMerge h F).pathMatrix_eq_zero_or_one u v with h0 | h1
    · simp [h0]
    · obtain ⟨iv, hiv, h1u, hv2⟩ := ((phiMerge h F).pathMatrix_eq_one_iff_of_le huv).mp h1
      suffices h2 : F.pathMatrix u v = 1 by rw [h1, h2]
      rw [F.pathMatrix_eq_one_iff_of_le huv]
      by_cases hS : (cutIndexFinset h F).Nonempty
      · rw [phiMerge_intervals, phiMergeList, dite_eq_left hS] at hiv
        simp only [List.mem_append, List.mem_singleton] at hiv
        set q := (cutIndexFinset h F).min' hS
        rcases hiv with (hm | rfl) | hm
        · exact ⟨iv, List.mem_of_mem_take hm, h1u, hv2⟩
        · have hqS := (intervalIntersectsCut_iff h _).mp ((mem_cutIndexFinset_iff h F q).mp
            ((cutIndexFinset h F).min'_mem hS))
          have hqu : F.intervals[q.val].1 ≤ u := Fin.le_def.mpr (by omega)
          exact ⟨F.intervals[q.val], List.getElem_mem q.isLt, hqu, hv2⟩
        · exact ⟨iv, List.mem_of_mem_drop hm, h1u, hv2⟩
      · rw [phiMerge_intervals, phiMergeList, dite_eq_right hS] at hiv
        exact ⟨iv, hiv, h1u, hv2⟩
  rcases le_or_gt i j with hij | hji
  · exact hle_case hij hi hj
  · rcases (phiMerge h F).pathMatrix_eq_zero_or_one i j with h0 | h1
    · simp [h0]
    · have hsteps := ((phiMerge h F).pathMatrix_eq_one_iff_of_gt hji).mp h1
      suffices h2 : F.pathMatrix i j = 1 by rw [h1, h2]
      rw [F.pathMatrix_eq_one_iff_of_gt hji]
      intro k hk hjk
      have hjk' : j.val ≤ k.val := Fin.le_def.mp hjk
      have hle := hle_case (show k ≤ ⟨k.val + 1, (Nat.succ_le_of_lt hk).trans_lt i.isLt⟩ from
        Fin.le_def.mpr (Nat.le_succ k.val)) (by omega) (by change h ≤ k.val + 1; omega)
      rw [hsteps k hk hjk] at hle
      exact le_antisymm (F.pathMatrix_le_one _ _) hle

/-- **Proposition 4.3(i) (`\label{p: star network contraction}`, top block)**:
`F.pathMatrix_{[h],[h]} = (phiMerge h F).pathMatrix_{[h],[h]}`. -/
theorem pathMatrix_submatrix_prefix_eq_phiMerge {n : ℕ} (h : ℕ) (F : DescendingStarNetwork n) :
    F.pathMatrix.submatrix ((prefixFinset n h).orderEmbOfFin rfl)
        ((prefixFinset n h).orderEmbOfFin rfl) =
      (phiMerge h F).pathMatrix.submatrix ((prefixFinset n h).orderEmbOfFin rfl)
        ((prefixFinset n h).orderEmbOfFin rfl) := by
  ext a b
  have ha := mem_prefixFinset.mp (Finset.orderEmbOfFin_mem (prefixFinset n h) rfl a)
  have hb := mem_prefixFinset.mp (Finset.orderEmbOfFin_mem (prefixFinset n h) rfl b)
  exact le_antisymm (pathMatrix_le_phiMerge h F _ _)
    (pathMatrix_phiMerge_le_of_prefix h F ha hb)

/-- **Proposition 4.3(i) (`\label{p: star network contraction}`, bottom block)**:
`F.pathMatrix_{[h+1,n],[h+1,n]} = (phiMerge h F).pathMatrix_{[h+1,n],[h+1,n]}`. -/
theorem pathMatrix_submatrix_compl_prefix_eq_phiMerge {n : ℕ} (h : ℕ)
    (F : DescendingStarNetwork n) :
    F.pathMatrix.submatrix ((prefixFinset n h)ᶜ.orderEmbOfFin rfl)
        ((prefixFinset n h)ᶜ.orderEmbOfFin rfl) =
      (phiMerge h F).pathMatrix.submatrix ((prefixFinset n h)ᶜ.orderEmbOfFin rfl)
        ((prefixFinset n h)ᶜ.orderEmbOfFin rfl) := by
  ext a b
  have ha : h ≤ ((prefixFinset n h)ᶜ.orderEmbOfFin rfl a).val := by
    have hm := Finset.orderEmbOfFin_mem (prefixFinset n h)ᶜ rfl a
    simp only [Finset.mem_compl, mem_prefixFinset, not_lt] at hm
    exact hm
  have hb : h ≤ ((prefixFinset n h)ᶜ.orderEmbOfFin rfl b).val := by
    have hm := Finset.orderEmbOfFin_mem (prefixFinset n h)ᶜ rfl b
    simp only [Finset.mem_compl, mem_prefixFinset, not_lt] at hm
    exact hm
  exact le_antisymm (pathMatrix_le_phiMerge h F _ _)
    (pathMatrix_phiMerge_le_of_compl_prefix h F ha hb)

/-- **Proposition 4.3(ii) (`\label{p: star network contraction}`, prefix factor)**:
`|\Pi_{[h],[h]}(F)| = |\Pi_{[h],[h]}(\phi_h(F))|`. -/
theorem card_pathFamily_prefix_eq_phiMerge {n : ℕ} (h : ℕ) (F : DescendingStarNetwork n) :
    Nat.card (F.PathFamily (prefixFinset n h) (prefixFinset n h) rfl) =
      Nat.card ((phiMerge h F).PathFamily (prefixFinset n h) (prefixFinset n h) rfl) := by
  rw [← F.permanent_pathMatrix_submatrix (prefixFinset n h) (prefixFinset n h) rfl,
    ← (phiMerge h F).permanent_pathMatrix_submatrix (prefixFinset n h) (prefixFinset n h) rfl,
    pathMatrix_submatrix_prefix_eq_phiMerge h F]

/-- **Proposition 4.3(ii) (`\label{p: star network contraction}`, complement factor)**:
`|\Pi_{[h+1,n],[h+1,n]}(F)| = |\Pi_{[h+1,n],[h+1,n]}(\phi_h(F))|`. -/
theorem card_pathFamily_compl_prefix_eq_phiMerge {n : ℕ} (h : ℕ) (F : DescendingStarNetwork n) :
    Nat.card (F.PathFamily (prefixFinset n h)ᶜ (prefixFinset n h)ᶜ rfl) =
      Nat.card ((phiMerge h F).PathFamily (prefixFinset n h)ᶜ (prefixFinset n h)ᶜ rfl) := by
  rw [← F.permanent_pathMatrix_submatrix (prefixFinset n h)ᶜ (prefixFinset n h)ᶜ rfl,
    ← (phiMerge h F).permanent_pathMatrix_submatrix (prefixFinset n h)ᶜ (prefixFinset n h)ᶜ rfl,
    pathMatrix_submatrix_compl_prefix_eq_phiMerge h F]

/-- **Proposition 4.3(ii)**:
`|\Pi_{[h],[h]}(F)| * |\Pi_{[h+1,n],[h+1,n]}(F)| =
|\Pi_{[h],[h]}(\phi_h(F))| * |\Pi_{[h+1,n],[h+1,n]}(\phi_h(F))|`. -/
theorem card_pathFamily_prefix_mul_compl_phiMerge {n : ℕ} (h : ℕ) (F : DescendingStarNetwork n) :
    Nat.card (F.PathFamily (prefixFinset n h) (prefixFinset n h) rfl) *
        Nat.card (F.PathFamily (prefixFinset n h)ᶜ (prefixFinset n h)ᶜ rfl) =
      Nat.card ((phiMerge h F).PathFamily (prefixFinset n h) (prefixFinset n h) rfl) *
        Nat.card ((phiMerge h F).PathFamily (prefixFinset n h)ᶜ (prefixFinset n h)ᶜ rfl) := by
  rw [card_pathFamily_prefix_eq_phiMerge h F, card_pathFamily_compl_prefix_eq_phiMerge h F]

end DominanceAndContraction

/-! ### 4. Worked `n = 10` examples (`main.tex:2633-2746, 2844-2871`) -/

section Examples

private lemma dsn_pathMatrix_eq_of_decide {n : ℕ} (F : DescendingStarNetwork n)
    (M : Matrix (Fin n) (Fin n) ℕ)
    (hle : ((List.finRange n).all fun i ↦ (List.finRange n).all fun j ↦
      !decide (i ≤ j) ||
        decide ((if F.intervals.any (fun iv ↦ decide (iv.1 ≤ i ∧ j ≤ iv.2)) then 1 else 0) =
          M i j)) = true)
    (hgt : ((List.finRange n).all fun i ↦ (List.finRange n).all fun j ↦
      !decide (j < i) ||
        decide ((if (List.finRange n).all (fun k ↦ !decide (j ≤ k ∧ k < i) ||
            F.intervals.any (fun iv ↦ decide (iv.1.val ≤ k.val ∧ k.val + 1 ≤ iv.2.val)))
          then 1 else 0) = M i j)) = true) :
    F.pathMatrix = M := by
  ext i j
  rcases le_or_gt i j with hij | hji
  · rw [F.pathMatrix_of_le hij]
    rw [List.all_eq_true] at hle
    have h1 := hle i (List.mem_finRange i)
    rw [List.all_eq_true] at h1
    have h2 := h1 j (List.mem_finRange j)
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_le,
      decide_eq_true_eq] at h2
    rcases h2 with hnot | h2
    · exact absurd hij hnot.not_ge
    · rw [← h2]; congr 1
      simp only [List.any_eq_true, decide_eq_true_eq]
  · rw [F.pathMatrix_of_gt hji]
    rw [List.all_eq_true] at hgt
    have h1 := hgt i (List.mem_finRange i)
    rw [List.all_eq_true] at h1
    have h2 := h1 j (List.mem_finRange j)
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt,
      decide_eq_true_eq] at h2
    rcases h2 with hnot | h2
    · exact absurd hji hnot.not_gt
    · refine Eq.trans (if_congr ?_ rfl rfl) h2
      rw [List.all_eq_true]
      refine ⟨fun h k _ ↦ ?_, fun h k hk hjk ↦ ?_⟩
      · simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
          not_and, not_lt, List.any_eq_true, decide_eq_true_eq]
        by_cases hcond : j ≤ k ∧ k < i
        · right
          have h1 := (F.pathMatrix_eq_one_iff_of_le (Fin.le_def.mpr (Nat.le_succ k.val))).mp
            (h k hcond.2 hcond.1)
          obtain ⟨iv, hiv, h1k, hk2⟩ := h1
          exact ⟨iv, hiv, Fin.le_def.mp h1k, Fin.le_def.mp hk2⟩
        · exact Or.inl fun hj ↦ not_lt.mp fun hk' ↦ hcond ⟨hj, hk'⟩
      · have hk' := h k (List.mem_finRange k)
        simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_and,
          not_lt, List.any_eq_true, decide_eq_true_eq] at hk'
        rcases hk' with hnot | ⟨iv, hiv, h1k, hk2⟩
        · exact absurd hk (hnot hjk).not_gt
        · exact (F.pathMatrix_eq_one_iff_of_le (Fin.le_def.mpr (Nat.le_succ k.val))).mpr
            ⟨iv, hiv, Fin.le_def.mpr h1k, Fin.le_def.mpr hk2⟩

private lemma intervalCardOn_prefixFinset_eq {n : ℕ} {h : ℕ} (hhn : h ≤ n) (iv : Fin n × Fin n) :
    intervalCardOn (prefixFinset n h) iv = min h (iv.2.val + 1) - iv.1.val := by
  have heq : ((prefixFinset n h).filter fun x ↦ iv.1 ≤ x ∧ x ≤ iv.2).image Fin.val =
      Finset.Ico iv.1.val (min h (iv.2.val + 1)) := by
    ext m
    simp only [Finset.mem_image, Finset.mem_filter, mem_prefixFinset, Finset.mem_Ico,
      Fin.le_iff_val_le_val, lt_min_iff]
    exact ⟨by rintro ⟨x, ⟨hx, hc, hd⟩, rfl⟩; exact ⟨hc, hx, Nat.lt_succ_of_le hd⟩,
      fun ⟨hc, hmh, hmd⟩ ↦ ⟨⟨m, hmh.trans_le hhn⟩, ⟨hmh, hc, Nat.le_of_lt_succ hmd⟩, rfl⟩⟩
  rw [intervalCardOn_def, ← Finset.card_image_of_injective _ Fin.val_injective, heq, Nat.card_Ico]

private lemma intervalCardOn_compl_prefixFinset_eq {n : ℕ} (h : ℕ) (iv : Fin n × Fin n) :
    intervalCardOn (prefixFinset n h)ᶜ iv = iv.2.val + 1 - max h iv.1.val := by
  have heq : ((prefixFinset n h)ᶜ.filter fun x ↦ iv.1 ≤ x ∧ x ≤ iv.2).image Fin.val =
      Finset.Ico (max h iv.1.val) (iv.2.val + 1) := by
    ext m
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_compl, mem_prefixFinset, not_lt,
      Finset.mem_Ico, Fin.le_iff_val_le_val, max_le_iff]
    exact ⟨by rintro ⟨x, ⟨hx, hc, hd⟩, rfl⟩; exact ⟨⟨hx, hc⟩, Nat.lt_succ_of_le hd⟩,
      fun ⟨⟨hmh, hmc⟩, hmd⟩ ↦ ⟨⟨m, hmd.trans_le iv.2.isLt⟩, ⟨hmh, hmc, Nat.le_of_lt_succ hmd⟩, rfl⟩⟩
  rw [intervalCardOn_def, ← Finset.card_image_of_injective _ Fin.val_injective, heq, Nat.card_Ico]

private lemma phiMerge_intervals_eq_of_range {n : ℕ} (h : ℕ) (F : DescendingStarNetwork n)
    (q p : Fin F.intervals.length) (hqp : q ≤ p)
    (hrange : ∀ t : Fin F.intervals.length,
      intervalIntersectsCut h F.intervals[t.val] = true ↔ q ≤ t ∧ t ≤ p) :
    (phiMerge h F).intervals =
      F.intervals.take q.val ++ [(F.intervals[p.val].1, F.intervals[q.val].2)] ++
        F.intervals.drop (p.val + 1) := by
  have hS : (cutIndexFinset h F).Nonempty :=
    ⟨q, (mem_cutIndexFinset_iff h F q).mpr ((hrange q).mpr ⟨le_rfl, hqp⟩)⟩
  have hmin : (cutIndexFinset h F).min' hS = q := by
    refine le_antisymm (Finset.min'_le _ _ ((mem_cutIndexFinset_iff h F q).mpr
      ((hrange q).mpr ⟨le_rfl, hqp⟩))) (Finset.le_min' _ _ _ fun t ht ↦ ?_)
    exact ((hrange t).mp ((mem_cutIndexFinset_iff h F t).mp ht)).1
  have hmax : (cutIndexFinset h F).max' hS = p := by
    refine le_antisymm (Finset.max'_le _ _ _ fun t ht ↦ ?_)
      (Finset.le_max' _ _ ((mem_cutIndexFinset_iff h F p).mpr ((hrange p).mpr ⟨hqp, le_rfl⟩)))
    exact ((hrange t).mp ((mem_cutIndexFinset_iff h F t).mp ht)).2
  simp only [phiMerge_intervals, phiMergeList, dite_eq_left hS, hmin, hmax]

/-- Worked example (`main.tex:2633-2746`): for
$F = F_{[6,10]} \bullet F_{[5,8]} \bullet F_{[3,6]} \bullet F_{[1,3]} \in \mathcal{D}_{10}$,
all ten images $\phi_1(F), \dots, \phi_{10}(F)$ match the paper's exact interval lists. -/
theorem example_phiMerge_ten :
    let F : DescendingStarNetwork 10 :=
      { intervals := [(5, 9), (4, 7), (2, 5), (0, 2)]
        fst_le_snd := by decide
        fst_anti := by decide
        snd_anti := by decide
        covering := by decide }
    (phiMerge 1 F).intervals = [(5, 9), (4, 7), (2, 5), (0, 2)] ∧
    (phiMerge 9 F).intervals = [(5, 9), (4, 7), (2, 5), (0, 2)] ∧
    (phiMerge 10 F).intervals = [(5, 9), (4, 7), (2, 5), (0, 2)] ∧
    (phiMerge 2 F).intervals = [(5, 9), (4, 7), (0, 5)] ∧
    (phiMerge 3 F).intervals = [(5, 9), (4, 7), (0, 5)] ∧
    (phiMerge 4 F).intervals = [(5, 9), (2, 7), (0, 2)] ∧
    (phiMerge 5 F).intervals = [(2, 9), (0, 2)] ∧
    (phiMerge 6 F).intervals = [(2, 9), (0, 2)] ∧
    (phiMerge 7 F).intervals = [(4, 9), (2, 5), (0, 2)] ∧
    (phiMerge 8 F).intervals = [(4, 9), (2, 5), (0, 2)] := by
  intro F
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [phiMerge_intervals_eq_of_range 1 F ⟨3, by decide⟩ ⟨3, by decide⟩ (by decide)
      fun t ↦ by rw [intervalIntersectsCut_iff]; fin_cases t <;> simp [F, Fin.le_iff_val_le_val]]
    simp [F]
  · rw [phiMerge_intervals_eq_of_range 9 F ⟨0, by decide⟩ ⟨0, by decide⟩ (by decide)
      fun t ↦ by rw [intervalIntersectsCut_iff]; fin_cases t <;> simp [F]]
    simp [F]
  · rw [phiMerge_intervals_eq_of_range 10 F ⟨0, by decide⟩ ⟨0, by decide⟩ (by decide)
      fun t ↦ by rw [intervalIntersectsCut_iff]; fin_cases t <;> simp [F]]
    simp [F]
  · rw [phiMerge_intervals_eq_of_range 2 F ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide)
      fun t ↦ by rw [intervalIntersectsCut_iff]; fin_cases t <;> simp [F, Fin.le_iff_val_le_val]]
    simp [F]
  · rw [phiMerge_intervals_eq_of_range 3 F ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide)
      fun t ↦ by rw [intervalIntersectsCut_iff]; fin_cases t <;> simp [F, Fin.le_iff_val_le_val]]
    simp [F]
  · rw [phiMerge_intervals_eq_of_range 4 F ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)
      fun t ↦ by rw [intervalIntersectsCut_iff]; fin_cases t <;> simp [F, Fin.le_iff_val_le_val]]
    simp [F]
  · rw [phiMerge_intervals_eq_of_range 5 F ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide)
      fun t ↦ by rw [intervalIntersectsCut_iff]; fin_cases t <;> simp [F, Fin.le_iff_val_le_val]]
    simp [F]
  · rw [phiMerge_intervals_eq_of_range 6 F ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide)
      fun t ↦ by rw [intervalIntersectsCut_iff]; fin_cases t <;> simp [F, Fin.le_iff_val_le_val]]
    simp [F]
  · rw [phiMerge_intervals_eq_of_range 7 F ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
      fun t ↦ by rw [intervalIntersectsCut_iff]; fin_cases t <;> simp [F, Fin.le_iff_val_le_val]]
    simp [F]
  · rw [phiMerge_intervals_eq_of_range 8 F ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
      fun t ↦ by rw [intervalIntersectsCut_iff]; fin_cases t <;> simp [F, Fin.le_iff_val_le_val]]
    simp [F]

/-- Explicit path matrices $A, B$ and path-family counts $12, 480$ (`main.tex:2844-2871`) for
$F = F_{[6,10]} \bullet F_{[5,8]} \bullet F_{[3,6]} \bullet F_{[1,3]}$ and $\phi_4(F)$. -/
theorem example_phiMerge_four_matrices :
    let F : DescendingStarNetwork 10 :=
      { intervals := [(5, 9), (4, 7), (2, 5), (0, 2)]
        fst_le_snd := by decide
        fst_anti := by decide
        snd_anti := by decide
        covering := by decide }
    let Amat : Matrix (Fin 10) (Fin 10) ℕ :=
      !![1, 1, 1, 0, 0, 0, 0, 0, 0, 0;
         1, 1, 1, 0, 0, 0, 0, 0, 0, 0;
         1, 1, 1, 1, 1, 1, 0, 0, 0, 0;
         1, 1, 1, 1, 1, 1, 0, 0, 0, 0;
         1, 1, 1, 1, 1, 1, 1, 1, 0, 0;
         1, 1, 1, 1, 1, 1, 1, 1, 1, 1;
         1, 1, 1, 1, 1, 1, 1, 1, 1, 1;
         1, 1, 1, 1, 1, 1, 1, 1, 1, 1;
         1, 1, 1, 1, 1, 1, 1, 1, 1, 1;
         1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
    let Bmat : Matrix (Fin 10) (Fin 10) ℕ :=
      !![1, 1, 1, 0, 0, 0, 0, 0, 0, 0;
         1, 1, 1, 0, 0, 0, 0, 0, 0, 0;
         1, 1, 1, 1, 1, 1, 1, 1, 0, 0;
         1, 1, 1, 1, 1, 1, 1, 1, 0, 0;
         1, 1, 1, 1, 1, 1, 1, 1, 0, 0;
         1, 1, 1, 1, 1, 1, 1, 1, 1, 1;
         1, 1, 1, 1, 1, 1, 1, 1, 1, 1;
         1, 1, 1, 1, 1, 1, 1, 1, 1, 1;
         1, 1, 1, 1, 1, 1, 1, 1, 1, 1;
         1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
    F.pathMatrix = Amat ∧
      (phiMerge 4 F).pathMatrix = Bmat ∧
      Nat.card (F.PathFamily (prefixFinset 10 4) (prefixFinset 10 4) rfl) = 12 ∧
      Nat.card ((phiMerge 4 F).PathFamily (prefixFinset 10 4) (prefixFinset 10 4) rfl) = 12 ∧
      Nat.card (F.PathFamily (prefixFinset 10 4)ᶜ (prefixFinset 10 4)ᶜ rfl) = 480 ∧
      Nat.card ((phiMerge 4 F).PathFamily (prefixFinset 10 4)ᶜ (prefixFinset 10 4)ᶜ rfl) =
        480 := by
  intro F Amat Bmat
  have hA : F.pathMatrix = Amat :=
    dsn_pathMatrix_eq_of_decide F Amat (by decide) (by decide)
  have hphi4 : (phiMerge 4 F).intervals = [(5, 9), (2, 7), (0, 2)] := by
    rw [phiMerge_intervals_eq_of_range 4 F ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)
      fun t ↦ by rw [intervalIntersectsCut_iff]; fin_cases t <;> simp [F, Fin.le_iff_val_le_val]]
    simp [F]
  have hB : (phiMerge 4 F).pathMatrix = Bmat := by
    apply dsn_pathMatrix_eq_of_decide
    · rw [hphi4]; decide
    · rw [hphi4]; decide
  have hpre : Nat.card (F.PathFamily (prefixFinset 10 4) (prefixFinset 10 4) rfl) = 12 := by
    have h := F.permanent_submatrix_mul_prod (prefixFinset 10 4)
    rw [F.permanent_pathMatrix_submatrix (prefixFinset 10 4) _ rfl] at h
    have hprod_ov : (∏ t : Fin (F.intervals.length - 1),
        (intervalCardOn (prefixFinset 10 4)
          ((F.intervals[t.val]'(by omega)).1, (F.intervals[t.val + 1]'(by omega)).2))!) = 1 := by
      simp only [intervalCardOn_prefixFinset_eq (by decide : 4 ≤ 10)]
      change (∏ t : Fin 3, _) = 1
      rw [Fin.prod_univ_three]
      norm_num [F, Nat.factorial]
    have hprod_sz : (∏ t : Fin F.intervals.length,
        (intervalCardOn (prefixFinset 10 4) (F.intervals[t.val]))!) = 12 := by
      simp only [intervalCardOn_prefixFinset_eq (by decide : 4 ≤ 10)]
      change (∏ t : Fin 4, _) = 12
      rw [Fin.prod_univ_four]
      norm_num [F, Nat.factorial]
    rw [hprod_ov, hprod_sz, mul_one] at h
    exact h
  have hpost : Nat.card (F.PathFamily (prefixFinset 10 4)ᶜ (prefixFinset 10 4)ᶜ rfl) = 480 := by
    have h := F.permanent_submatrix_mul_prod (prefixFinset 10 4)ᶜ
    rw [F.permanent_pathMatrix_submatrix (prefixFinset 10 4)ᶜ _ rfl] at h
    have hprod_ov : (∏ t : Fin (F.intervals.length - 1),
        (intervalCardOn (prefixFinset 10 4)ᶜ
          ((F.intervals[t.val]'(by omega)).1, (F.intervals[t.val + 1]'(by omega)).2))!) = 12 := by
      simp only [intervalCardOn_compl_prefixFinset_eq]
      change (∏ t : Fin 3, _) = 12
      rw [Fin.prod_univ_three]
      norm_num [F, Nat.factorial]
    have hprod_sz : (∏ t : Fin F.intervals.length,
        (intervalCardOn (prefixFinset 10 4)ᶜ (F.intervals[t.val]))!) = 5760 := by
      simp only [intervalCardOn_compl_prefixFinset_eq]
      change (∏ t : Fin 4, _) = 5760
      rw [Fin.prod_univ_four]
      norm_num [F, Nat.factorial]
    rw [hprod_ov, hprod_sz] at h
    omega
  refine ⟨hA, hB, hpre, ?_, hpost, ?_⟩
  · rw [← card_pathFamily_prefix_eq_phiMerge 4 F, hpre]
  · rw [← card_pathFamily_compl_prefix_eq_phiMerge 4 F, hpost]

end Examples

end Papers.arxiv_2610_04809
