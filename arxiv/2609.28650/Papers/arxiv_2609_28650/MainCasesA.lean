module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucy Martinez, Doron Zeilberger, "A parking
   function analog of the Schröder numbers", arXiv:2609.28650 (2026-09-23),
   https://arxiv.org/abs/2609.28650. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_28650.SchroderPermScheme

import Mathlib.Algebra.BigOperators.Fin

/-!
# Main Recurrence Cases 1–4 and Boundary Lemmas for `{1234, 2134}`-Avoiding Parking Functions

Formalization of boundary vanishing properties of `pk2`, the length-1 bi-suffix domain
characterization `biSuffixSet1_schroder`, and Cases 1–4 of the main recurrence theorem in Section
4.2 of Lucy Martinez and Doron Zeilberger, *A parking function analog of the Schröder numbers*
(`arXiv:2609.28650`):

1. **Boundary vanishing and length-1 bi-suffix domain**: `pk2_eq_zero_of_lt_one_i`,
   `pk2_eq_zero_of_lt_one_r`, `pk2_eq_zero_of_i_lt_r`, `pk2_eq_zero_of_n_lt_i`, and
   `biSuffixSet1_schroder`.
2. **Case 1 (`r = 1`)**: `pk2_rec_r_one`, proving
   `pk2 n i 1 = ∑ j ∈ Finset.Icc i (n - 1), pk1 (n - 1) j` via deletion of the final entry `i` and
   reduction onto `⋃ j ∈ [i, n - 1], A_1(n - 1, j)`.
3. **Case 4 (`i = r < n`) and Case 2 (`r = 2, i = 2`)**: `pk2_rec_i_eq_r_lt_n_pk1`,
   `pk2_rec_i_eq_r_lt_n`, and `pk2_rec_r_two_i_two`, decomposing permutations in `A_1(n, r)` with
   `p_n = r < n` as skew-sums of a prefix in `A(n - r)` and a suffix in `A_1(r, r)` with identical
   split parking tables.
4. **Case 3 (`r = 2, i ≠ 2`)**: `pk2_rec_r_two_i_ne_two`, proving
   `pk2 n i 2 = 4 * pk2 (n - 1) (i - 1) 1` by splitting on `π_{n-1} ∈ {1, 2}` via
   `val_penult_eq_zero_or_one_of_lt_last` and deleting the penultimate position.

## Main declarations

* `Papers.arxiv_2609_28650.pk2_eq_zero_of_lt_one_i`,
  `Papers.arxiv_2609_28650.pk2_eq_zero_of_lt_one_r`,
  `Papers.arxiv_2609_28650.pk2_eq_zero_of_i_lt_r`,
  `Papers.arxiv_2609_28650.pk2_eq_zero_of_n_lt_i`,
  `Papers.arxiv_2609_28650.biSuffixSet1_schroder`.
* `Papers.arxiv_2609_28650.pk2_rec_r_one`,
  `Papers.arxiv_2609_28650.pk2_rec_r_two_i_two`,
  `Papers.arxiv_2609_28650.pk2_rec_r_two_i_ne_two`,
  `Papers.arxiv_2609_28650.pk2_rec_i_eq_r_lt_n_pk1`,
  `Papers.arxiv_2609_28650.pk2_rec_i_eq_r_lt_n`.

## Source correspondence

Corresponds to Section 4.2 of `main.tex`, specifically lines 489–494
of the Main Theorem and Cases 1–3 (`\label{case2b}`, lines 535–558) of its proof.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_28650

open Combinatorics

/-! ### 1. Boundary vanishing helpers and length-1 bi-suffix characterization -/

section Boundary

private lemma pk2_eq_zero_of_not_bounds {n i r : ℕ}
    (h : ¬ (1 ≤ r ∧ r ≤ i ∧ i ≤ n)) : pk2 n i r = 0 := by
  by_cases hn : 0 < n
  · rw [pk2_eq_sum_avPerm hn]
    refine Finset.sum_eq_zero fun π hπ ↦ False.elim (h ?_)
    have hb := biSuffix1_bounds hn π
    rw [(Finset.mem_filter.mp hπ).2] at hb
    exact hb
  · rw [pk2_def, dite_eq_right hn]

/-- When `i < 1`, no length-1 bi-suffix equals `(i, r)`, so `pk2 n i r = 0`. -/
theorem pk2_eq_zero_of_lt_one_i {n i r : ℕ} (hi : i < 1) : pk2 n i r = 0 :=
  pk2_eq_zero_of_not_bounds (by omega)

/-- When `r < 1`, no length-1 bi-suffix equals `(i, r)`, so `pk2 n i r = 0`. -/
theorem pk2_eq_zero_of_lt_one_r {n i r : ℕ} (hr : r < 1) : pk2 n i r = 0 :=
  pk2_eq_zero_of_not_bounds (by omega)

/-- When `i < r`, no length-1 bi-suffix equals `(i, r)`, so `pk2 n i r = 0`. -/
theorem pk2_eq_zero_of_i_lt_r {n i r : ℕ} (hir : i < r) : pk2 n i r = 0 :=
  pk2_eq_zero_of_not_bounds (by omega)

/-- When `n < i`, no length-1 bi-suffix equals `(i, r)`, so `pk2 n i r = 0`. -/
theorem pk2_eq_zero_of_n_lt_i {n i r : ℕ} (hin : n < i) : pk2 n i r = 0 :=
  pk2_eq_zero_of_not_bounds (by omega)

/-- Every length-1 bi-suffix `ir = (i, r) ∈ B_n^{(1)}(1234, 2134)` for `1 ≤ n` satisfies either
`1 ≤ r ≤ i ≤ n - 1` or `(i, r) = (n, n)`. -/
theorem biSuffixSet1_schroder {n : ℕ} {ir : ℕ × ℕ} (hn : 1 ≤ n)
    (hir : ir ∈ biSuffixSet1 n {PatternPerm.perm1234, PatternPerm.perm2134}) :
    (1 ≤ ir.2 ∧ ir.2 ≤ ir.1 ∧ ir.1 ≤ n - 1) ∨ ir = (n, n) := by
  have hn0 : 0 < n := hn
  rw [biSuffixSet1_def, dite_eq_left hn0, Finset.mem_image] at hir
  obtain ⟨π, _, hbi⟩ := hir
  have hb := biSuffix1_bounds hn0 π
  rw [hbi] at hb
  rcases eq_or_lt_of_le hb.2.2 with hin | hin
  · right
    have hlast : (π ⟨n - 1, Nat.sub_lt hn0 Nat.one_pos⟩).val + 1 = n := by
      have h1 := congrArg Prod.fst hbi
      rw [biSuffix1_def] at h1
      omega
    have hpt : parkingTable π ⟨n - 1, Nat.sub_lt hn0 Nat.one_pos⟩ = n := by
      rw [parkingTable_def]
      have hle := parkingRunLength_eq_succ_of_forall_le (w := π)
        (i := ⟨n - 1, Nat.sub_lt hn0 Nat.one_pos⟩) fun j _ ↦
          Fin.le_iff_val_le_val.mpr (by have := (π j).isLt; omega)
      dsimp only at hle
      omega
    have h2 : ir.2 = n := by
      have hs := congrArg Prod.snd hbi
      rw [biSuffix1_def] at hs
      omega
    exact Prod.ext hin h2
  · exact Or.inl ⟨hb.1, hb.2.1, by omega⟩

end Boundary

/-! ### 2. Position-deletion and value-insertion helpers -/

section InsertHelpers

private lemma succAbove_redPerm_deletePos {m : ℕ} (pos : Fin (m + 1))
    (π : Equiv.Perm (Fin (m + 1))) (i : Fin m) :
    (π pos).succAbove (redPerm (deletePos π pos) (deletePos_injective π.injective pos) i) =
      π (pos.succAbove i) := by
  have hne : ∀ k : Fin m, π (pos.succAbove k) ≠ π pos :=
    fun k h ↦ Fin.succAbove_ne pos k (π.injective h)
  let w : Fin m → Fin m := fun k ↦ (finSuccAboveEquiv (π pos)).symm ⟨π (pos.succAbove k), hne k⟩
  have hw_sa : ∀ k : Fin m, (π pos).succAbove (w k) = π (pos.succAbove k) := fun k ↦
    congrArg Subtype.val ((finSuccAboveEquiv (π pos)).apply_symm_apply ⟨_, hne k⟩)
  have hw_inj : Function.Injective w := fun k₁ k₂ h ↦ Fin.succAbove_right_injective
    (π.injective ((hw_sa k₁).symm.trans ((congrArg (π pos).succAbove h).trans (hw_sa k₂))))
  have hiso : IsOrderIsomorphic (Equiv.ofBijective w (Finite.injective_iff_bijective.mp hw_inj))
      (deletePos π pos) := fun a b ↦ by
    change w a < w b ↔ π (pos.succAbove a) < π (pos.succAbove b)
    rw [← (Fin.strictMono_succAbove (π pos)).lt_iff_lt, hw_sa, hw_sa]
  rw [(eq_redPerm_of_isOrderIsomorphic (deletePos_injective π.injective pos) hiso).symm]
  exact hw_sa i

private def insertAtVal {m : ℕ} (pos val : Fin (m + 1)) (τ : Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin (m + 1)) where
  toFun := pos.succAboveCases val fun i ↦ val.succAbove (τ i)
  invFun := val.succAboveCases pos fun v ↦ pos.succAbove (τ.symm v)
  left_inv x := Fin.succAboveCases pos (by simp) (fun i ↦ by simp) x
  right_inv y := Fin.succAboveCases val (by simp) (fun v ↦ by simp) y

private lemma insertAtVal_apply_self {m : ℕ} (pos val : Fin (m + 1)) (τ : Equiv.Perm (Fin m)) :
    insertAtVal pos val τ pos = val := by
  change pos.succAboveCases val (fun i ↦ val.succAbove (τ i)) pos = val
  simp

private lemma insertAtVal_apply_succAbove {m : ℕ} (pos val : Fin (m + 1))
    (τ : Equiv.Perm (Fin m)) (i : Fin m) :
    insertAtVal pos val τ (pos.succAbove i) = val.succAbove (τ i) := by
  change pos.succAboveCases val (fun j ↦ val.succAbove (τ j)) (pos.succAbove i) =
    val.succAbove (τ i)
  simp

private lemma redPerm_deletePos_insertAtVal {m : ℕ} (pos val : Fin (m + 1))
    (τ : Equiv.Perm (Fin m)) :
    redPerm (deletePos (insertAtVal pos val τ) pos)
        (deletePos_injective (insertAtVal pos val τ).injective pos) = τ := by
  refine (eq_redPerm_of_isOrderIsomorphic (p := τ)
    (deletePos_injective (insertAtVal pos val τ).injective pos) fun i j ↦ ?_).symm
  simp only [deletePos_apply, insertAtVal_apply_succAbove]
  exact (Fin.strictMono_succAbove val).lt_iff_lt.symm

private lemma redPerm_deleteLast_eq {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) :
    redPerm (deleteLast π) (deleteLast_injective π.injective) =
      redPerm (deletePos π (Fin.last m)) (deletePos_injective π.injective (Fin.last m)) :=
  eq_redPerm_of_isOrderIsomorphic _
    (by rw [deletePos_last]; exact isOrderIsomorphic_redPerm (deleteLast π) _)

private lemma insertAtVal_redPerm_deletePos {m : ℕ} (pos : Fin (m + 1))
    (π : Equiv.Perm (Fin (m + 1))) :
    insertAtVal pos (π pos)
      (redPerm (deletePos π pos) (deletePos_injective π.injective pos)) = π := by
  refine Equiv.Perm.ext fun x ↦ ?_
  by_cases hxp : x = pos
  · subst hxp; exact insertAtVal_apply_self _ _ _
  · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hxp
    rw [insertAtVal_apply_succAbove]
    exact succAbove_redPerm_deletePos pos π i

private lemma eq_of_redPerm_deletePos_eq {m : ℕ} (pos : Fin (m + 1))
    {π₁ π₂ : Equiv.Perm (Fin (m + 1))} (hv : π₁ pos = π₂ pos)
    (heq : redPerm (deletePos π₁ pos) (deletePos_injective π₁.injective pos) =
      redPerm (deletePos π₂ pos) (deletePos_injective π₂.injective pos)) : π₁ = π₂ := by
  rw [← insertAtVal_redPerm_deletePos pos π₁, ← insertAtVal_redPerm_deletePos pos π₂, hv, heq]

private lemma val_redPerm_deletePos_of_lt {m : ℕ} (pos : Fin (m + 1))
    (π : Equiv.Perm (Fin (m + 1))) {k : Fin m} {q : Fin (m + 1)} (hq : pos.succAbove k = q)
    (hlt : π pos < π q) :
    (redPerm (deletePos π pos) (deletePos_injective π.injective pos) k).val + 1 = (π q).val := by
  let τ := redPerm (deletePos π pos) (deletePos_injective π.injective pos)
  have hsucc := succAbove_redPerm_deletePos pos π k
  rw [hq] at hsucc
  have hcast_lt : ¬ (τ k).castSucc < π pos := fun hlt' ↦ by
    have hlt_sa : (π pos).val < ((π pos).succAbove (τ k)).val := by rw [hsucc]; exact hlt
    rw [Fin.succAbove_of_castSucc_lt _ _ hlt'] at hlt_sa
    have hv : (τ k).val < (π pos).val := hlt'
    simp only [Fin.val_castSucc] at hlt_sa
    omega
  rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hcast_lt)] at hsucc
  have hv := congrArg Fin.val hsucc
  simp only [Fin.val_succ] at hv
  change (τ k).val + 1 = _
  omega

private lemma avoids_insertAtVal_of_no_quad {m : ℕ} {pos val : Fin (m + 1)}
    {τ : Equiv.Perm (Fin m)} (hτ : τ ∈ A1234 m)
    (hno : ∀ a b c d : Fin (m + 1), a < b → b < c → c < d →
      insertAtVal pos val τ a < insertAtVal pos val τ c →
      insertAtVal pos val τ b < insertAtVal pos val τ c →
      insertAtVal pos val τ c < insertAtVal pos val τ d →
      pos ∈ ({a, b, c, d} : Finset (Fin (m + 1))) → False) :
    insertAtVal pos val τ ∈ A1234 (m + 1) := by
  rw [mem_A1234_iff]
  intro a b c d hab hbc hcd ⟨hac, hbc', hcd'⟩
  by_cases hmem : pos ∈ ({a, b, c, d} : Finset (Fin (m + 1)))
  · exact hno a b c d hab hbc hcd hac hbc' hcd' hmem
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmem
    obtain ⟨a', rfl⟩ := Fin.exists_succAbove_eq (Ne.symm hmem.1)
    obtain ⟨b', rfl⟩ := Fin.exists_succAbove_eq (Ne.symm hmem.2.1)
    obtain ⟨c', rfl⟩ := Fin.exists_succAbove_eq (Ne.symm hmem.2.2.1)
    obtain ⟨d', rfl⟩ := Fin.exists_succAbove_eq (Ne.symm hmem.2.2.2)
    simp only [insertAtVal_apply_succAbove, (Fin.strictMono_succAbove val).lt_iff_lt,
      Fin.succAbove_lt_succAbove_iff] at hab hbc hcd hac hbc' hcd'
    exact mem_A1234_iff.mp hτ a' b' c' d' hab hbc hcd ⟨hac, hbc', hcd'⟩

private lemma two_lt_inj_contradiction {m : ℕ} {val : Fin (m + 1)} (hval : val.val ≤ 1)
    {π : Equiv.Perm (Fin (m + 1))} {x y : Fin (m + 1)} (hxy : x < y)
    (hx : (π x).val < val.val) (hy : (π y).val < val.val) : False :=
  hxy.ne (π.injective ((Fin.ext (by dsimp; omega) : π x = ⟨0, Nat.succ_pos m⟩).trans
    (Fin.ext (by dsimp; omega) : (⟨0, Nat.succ_pos m⟩ : Fin (m + 1)) = π y)))

private lemma insertAtVal_penult_avoids_of_val_le_one {m : ℕ} (hm : 1 ≤ m) {val : Fin (m + 1)}
    (hval : val.val ≤ 1) {τ : Equiv.Perm (Fin m)} (hτ : τ ∈ A1234 m) :
    insertAtVal ⟨m - 1, by omega⟩ val τ ∈ A1234 (m + 1) := by
  refine avoids_insertAtVal_of_no_quad hτ fun a b c d hab hbc hcd hac hbc' hcd' hmem ↦ ?_
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl
  · have h1 : (⟨m - 1, by omega⟩ : Fin (m + 1)).val < c.val := hab.trans hbc
    have h2 : c.val < d.val := hcd
    have h3 : d.val < m + 1 := d.isLt
    dsimp only at h1; omega
  · have h1 : (⟨m - 1, by omega⟩ : Fin (m + 1)).val < c.val := hbc
    have h2 : c.val < d.val := hcd
    have h3 : d.val < m + 1 := d.isLt
    dsimp only at h1; omega
  · rw [insertAtVal_apply_self] at hac hbc'
    exact two_lt_inj_contradiction hval hab hac hbc'
  · rw [insertAtVal_apply_self] at hcd'
    exact two_lt_inj_contradiction hval (hab.trans hbc) (hac.trans hcd') hcd'

end InsertHelpers

/-! ### 3. Case 1 (`r = 1`) -/

section Case1

/-- Recurrence for `pk2 n i 1` (`r = 1`): for `2 ≤ n` and `1 ≤ i`,
`pk2 n i 1 = ∑ j ∈ Finset.Icc i (n - 1), pk1 (n - 1) j`. -/
theorem pk2_rec_r_one {n i : ℕ} (hn : 2 ≤ n) (hi : 1 ≤ i) :
    pk2 n i 1 = ∑ j ∈ Finset.Icc i (n - 1), pk1 (n - 1) j := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  have hm_sub : m - 1 < m := Nat.sub_lt hm Nat.one_pos
  rw [Nat.add_sub_cancel]
  by_cases him : i ≤ m
  · rw [pk2_eq_sum_A1234Last (Nat.succ_pos m)]
    let val : Fin (m + 1) := ⟨i - 1, by omega⟩
    let S := (A1234Last (m + 1) i).filter fun π ↦ parkingTable π (Fin.last m) = 1
    let T := (Finset.Icc i m).biUnion (A1234Last m)
    have hpen_sa : (Fin.last m).succAbove ⟨m - 1, hm_sub⟩ = ⟨m - 1, by omega⟩ :=
      Fin.ext (by simp [Fin.succAbove_last])
    have hbij : ∑ π ∈ S, ∏ k : Fin (m + 1), parkingTable π k =
        ∑ τ ∈ T, ∏ k : Fin m, parkingTable τ k := by
      refine Finset.sum_bij
        (fun π _ ↦ redPerm (deleteLast π) (deleteLast_injective π.injective))
        (fun π hπ ↦ ?_) (fun π₁ h₁ π₂ h₂ heq ↦ ?_) (fun τ hτ ↦ ?_) (fun π hπ ↦ ?_)
      · obtain ⟨hπ_last, hpt⟩ := Finset.mem_filter.mp hπ
        obtain ⟨_, hπ_av, hlast_val⟩ := mem_A1234Last.mp hπ_last
        have hlt_pen : π (Fin.last m) < π ⟨m - 1, by omega⟩ := by
          have hc := ((parkingTable_eq_iff π (Fin.last m) 1).mp hpt).2.2.2
            (by simp only [Fin.val_last]; omega)
          simpa only [Fin.val_last] using hc
        have hv := val_redPerm_deletePos_of_lt (Fin.last m) π hpen_sa hlt_pen
        have hlast_i : (π (Fin.last m)).val + 1 = i := hlast_val
        have hpen_lt := (π ⟨m - 1, by omega⟩).isLt
        have hlt_v : (π (Fin.last m)).val < (π ⟨m - 1, by omega⟩).val := hlt_pen
        refine Finset.mem_biUnion.mpr ⟨(π ⟨m - 1, by omega⟩).val,
          Finset.mem_Icc.mpr ⟨by omega, by omega⟩, mem_A1234Last.mpr
            ⟨hm, redPerm_deleteLast_mem_avPerm hπ_av, ?_⟩⟩
        rw [redPerm_deleteLast_eq]
        exact hv
      · refine eq_of_redPerm_deletePos_eq (Fin.last m) ?_
          (by rwa [← redPerm_deleteLast_eq, ← redPerm_deleteLast_eq])
        have hv₁ : (π₁ (Fin.last m)).val + 1 = i :=
          (mem_A1234Last.mp (Finset.mem_filter.mp h₁).1).2.2
        have hv₂ : (π₂ (Fin.last m)).val + 1 = i :=
          (mem_A1234Last.mp (Finset.mem_filter.mp h₂).1).2.2
        exact Fin.ext (by omega)
      · obtain ⟨j, hj_icc, hτ_last⟩ := Finset.mem_biUnion.mp hτ
        obtain ⟨hji, hjm⟩ := Finset.mem_Icc.mp hj_icc
        obtain ⟨_, hτ_av, hτ_val⟩ := mem_A1234Last.mp hτ_last
        let π := insertAtVal (Fin.last m) val τ
        have hval_sa : ∀ x : Fin m, π x.castSucc = val.succAbove (τ x) := fun x ↦ by
          rw [← congrFun Fin.succAbove_last x, insertAtVal_apply_succAbove]
        have hπ_pen : π ⟨m - 1, by omega⟩ = ⟨j, by omega⟩ := by
          have h' := hval_sa ⟨m - 1, hm_sub⟩
          have hτ_v : (τ ⟨m - 1, hm_sub⟩).val + 1 = j := hτ_val
          rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_iff_val_le_val.mpr
            (by dsimp only [val, Fin.val_castSucc]; omega))] at h'
          exact h'.trans (Fin.ext (by simp only [Fin.val_succ]; omega))
        have hπ_av : π ∈ A1234 (m + 1) := by
          refine avoids_insertAtVal_of_no_quad hτ_av fun a b c d hab hbc hcd hac hbc' hcd' hmem ↦ ?_
          have hd : d = Fin.last m := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with rfl | rfl | rfl | rfl
            · exact absurd (hab.trans (hbc.trans hcd)) (not_lt_of_ge (Fin.le_last _))
            · exact absurd (hbc.trans hcd) (not_lt_of_ge (Fin.le_last _))
            · exact absurd hcd (not_lt_of_ge (Fin.le_last _))
            · rfl
          subst hd
          rw [insertAtVal_apply_self] at hcd'
          have hc_lt_pen : c < ⟨m - 1, by omega⟩ := by
            have hne : c ≠ ⟨m - 1, by omega⟩ := fun heq ↦ by
              rw [heq, hπ_pen] at hcd'
              have : j < val.val := hcd'
              dsimp only [val] at this; omega
            have hcm : c.val < (Fin.last m).val := hcd
            simp only [Fin.val_last] at hcm
            exact Fin.lt_def.mpr (lt_of_le_of_ne (by dsimp only; omega) fun h ↦ hne (Fin.ext h))
          have hcd_pen : π c < π ⟨m - 1, by omega⟩ :=
            hcd'.trans (by rw [hπ_pen]; exact Fin.lt_def.mpr (by dsimp [val]; omega))
          have ha' : π a = val.succAbove (τ ⟨a.val, hab.trans (hbc.trans hcd)⟩) :=
            hval_sa ⟨a.val, hab.trans (hbc.trans hcd)⟩
          have hb' : π b = val.succAbove (τ ⟨b.val, hbc.trans hcd⟩) :=
            hval_sa ⟨b.val, hbc.trans hcd⟩
          have hc' : π c = val.succAbove (τ ⟨c.val, hcd⟩) := hval_sa ⟨c.val, hcd⟩
          have hpen' : π ⟨m - 1, by omega⟩ = val.succAbove (τ ⟨m - 1, hm_sub⟩) :=
            hval_sa ⟨m - 1, hm_sub⟩
          change π a < π c at hac; change π b < π c at hbc'
          rw [ha', hc', (Fin.strictMono_succAbove val).lt_iff_lt] at hac
          rw [hb', hc', (Fin.strictMono_succAbove val).lt_iff_lt] at hbc'
          rw [hc', hpen', (Fin.strictMono_succAbove val).lt_iff_lt] at hcd_pen
          exact mem_A1234_iff.mp hτ_av _ _ _ _ hab hbc hc_lt_pen ⟨hac, hbc', hcd_pen⟩
        have hπ_last_val : (π (Fin.last m)).val + 1 = i := by
          rw [insertAtVal_apply_self]; dsimp only [val]; omega
        have hπ_pt : parkingTable π (Fin.last m) = 1 := by
          rw [parkingTable_def]
          refine parkingRunLength_eq_one_of_lt (j := ⟨m - 1, by omega⟩)
            (by simp only [Fin.val_last]; omega) ?_
          rw [insertAtVal_apply_self, hπ_pen]
          exact Fin.lt_def.mpr (by dsimp [val]; omega)
        exact ⟨π, Finset.mem_filter.mpr ⟨mem_A1234Last.mpr
          ⟨Nat.succ_pos m, hπ_av, hπ_last_val⟩, hπ_pt⟩,
          (redPerm_deleteLast_eq π).trans (redPerm_deletePos_insertAtVal (Fin.last m) val τ)⟩
      · rw [prod_parkingTable_eq_mul_redPerm_deleteLast π, (Finset.mem_filter.mp hπ).2, one_mul]
    change ∑ π ∈ S, ∏ k : Fin (m + 1), parkingTable π k = _
    rw [hbij, Finset.sum_biUnion]
    · exact Finset.sum_congr rfl fun j _ ↦ (pk1_eq_sum_avPerm m j).symm
    · intro j₁ _ j₂ _ hne
      exact Finset.disjoint_left.mpr fun τ h₁ h₂ ↦
        hne ((mem_A1234Last.mp h₁).2.2.symm.trans (mem_A1234Last.mp h₂).2.2)
  · have hsum_zero : ∑ j ∈ Finset.Icc i m, pk1 m j = 0 := by
      rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    rw [hsum_zero]
    rcases eq_or_lt_of_le (show m + 1 ≤ i by omega) with rfl | hgt
    · exact pk2_self_eq_zero_of_lt (by omega)
    · exact pk2_eq_zero_of_n_lt_i hgt

end Case1

/-! ### 4. Skew-sum decomposition, Case 4 (`i = r < n`), and Case 2 (`r = 2, i = 2`) -/

section SkewAndCases2And4

private def skewPerm {n r : ℕ} (hrn : r < n)
    (σ : Equiv.Perm (Fin (n - r))) (τ : Equiv.Perm (Fin r)) : Equiv.Perm (Fin n) where
  toFun x :=
    if hx : x.val < n - r then
      ⟨r + (σ ⟨x.val, hx⟩).val, by have := (σ ⟨x.val, hx⟩).isLt; omega⟩
    else
      ⟨(τ ⟨x.val - (n - r), by omega⟩).val, by have := (τ ⟨x.val - (n - r), by omega⟩).isLt; omega⟩
  invFun y :=
    if hy : y.val < r then
      ⟨n - r + (τ.symm ⟨y.val, hy⟩).val, by have := (τ.symm ⟨y.val, hy⟩).isLt; omega⟩
    else
      ⟨(σ.symm ⟨y.val - r, by omega⟩).val, by have := (σ.symm ⟨y.val - r, by omega⟩).isLt; omega⟩
  left_inv x := by
    by_cases hx : x.val < n - r
    · have hnr : ¬ r + (σ ⟨x.val, hx⟩).val < r := by omega
      simp only [hx, ↓reduceDIte, hnr]
      apply Fin.ext; dsimp only
      have heq : (⟨r + (σ ⟨x.val, hx⟩).val - r, by omega⟩ : Fin (n - r)) = σ ⟨x.val, hx⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [heq, σ.symm_apply_apply]
    · have hr : (τ ⟨x.val - (n - r), by omega⟩).val < r := (τ _).isLt
      simp only [hx, ↓reduceDIte, hr, Fin.eta, Equiv.symm_apply_apply]
      exact Fin.ext (by dsimp only; omega)
  right_inv y := by
    by_cases hy : y.val < r
    · have hnr : ¬ n - r + (τ.symm ⟨y.val, hy⟩).val < n - r := by omega
      simp only [hy, ↓reduceDIte, hnr]
      apply Fin.ext; dsimp only
      have heq : (⟨n - r + (τ.symm ⟨y.val, hy⟩).val - (n - r), by omega⟩ : Fin r) =
          τ.symm ⟨y.val, hy⟩ := Fin.ext (by dsimp only; omega)
      rw [heq, τ.apply_symm_apply]
    · have hlt : (σ.symm ⟨y.val - r, by omega⟩).val < n - r := (σ.symm _).isLt
      simp only [hy, ↓reduceDIte, hlt, Fin.eta, Equiv.apply_symm_apply]
      exact Fin.ext (by dsimp only; omega)

private lemma skewPerm_apply_left {n r : ℕ} (hrn : r < n)
    (σ : Equiv.Perm (Fin (n - r))) (τ : Equiv.Perm (Fin r)) {x : Fin n} (hx : x.val < n - r) :
    (skewPerm hrn σ τ x).val = r + (σ ⟨x.val, hx⟩).val := by
  simp only [skewPerm, Equiv.coe_fn_mk, hx, ↓reduceDIte]

private lemma skewPerm_apply_right {n r : ℕ} (hrn : r < n)
    (σ : Equiv.Perm (Fin (n - r))) (τ : Equiv.Perm (Fin r)) (u : Fin r) :
    (skewPerm hrn σ τ ⟨n - r + u.val, by omega⟩).val = (τ u).val := by
  have hnx : ¬ n - r + u.val < n - r := by omega
  simp only [skewPerm, Equiv.coe_fn_mk, hnx, ↓reduceDIte]
  exact congrArg (fun v ↦ (τ v).val) (Fin.ext (by dsimp only; omega))

private lemma skewPerm_apply_ge_left {n r : ℕ} (hrn : r < n)
    (σ : Equiv.Perm (Fin (n - r))) (τ : Equiv.Perm (Fin r)) {x : Fin n} (hx : n - r ≤ x.val) :
    (skewPerm hrn σ τ x).val = (τ ⟨x.val - (n - r), by omega⟩).val := by
  have heq : x = ⟨n - r + (x.val - (n - r)), by omega⟩ := Fin.ext (by dsimp only; omega)
  conv_lhs => rw [heq]
  exact skewPerm_apply_right hrn σ τ ⟨x.val - (n - r), by omega⟩

private lemma skewPerm_injective {n r : ℕ} (hrn : r < n)
    {σ₁ σ₂ : Equiv.Perm (Fin (n - r))} {τ₁ τ₂ : Equiv.Perm (Fin r)}
    (heq : skewPerm hrn σ₁ τ₁ = skewPerm hrn σ₂ τ₂) : σ₁ = σ₂ ∧ τ₁ = τ₂ := by
  refine ⟨Equiv.Perm.ext fun a ↦ Fin.ext ?_, Equiv.Perm.ext fun u ↦ Fin.ext ?_⟩
  · have h := congrArg (fun p : Equiv.Perm (Fin n) ↦ (p ⟨a.val, by omega⟩).val) heq
    rw [skewPerm_apply_left hrn σ₁ τ₁ a.isLt, skewPerm_apply_left hrn σ₂ τ₂ a.isLt] at h
    simpa using h
  · have h := congrArg (fun p : Equiv.Perm (Fin n) ↦ (p ⟨n - r + u.val, by omega⟩).val) heq
    rw [skewPerm_apply_right hrn σ₁ τ₁ u, skewPerm_apply_right hrn σ₂ τ₂ u] at h
    exact h

private lemma skewPerm_mem_A1234 {n r : ℕ} (hrn : r < n)
    {σ : Equiv.Perm (Fin (n - r))} {τ : Equiv.Perm (Fin r)}
    (hσ : σ ∈ A1234 (n - r)) (hτ : τ ∈ A1234 r) :
    skewPerm hrn σ τ ∈ A1234 n := by
  let π := skewPerm hrn σ τ
  rw [mem_A1234_iff]
  intro a b c d hab hbc hcd ⟨hac, hbc', hcd'⟩
  by_cases hc : c.val < n - r
  · have ha : a.val < n - r := (Fin.lt_def.mp (hab.trans hbc)).trans hc
    have hb : b.val < n - r := (Fin.lt_def.mp hbc).trans hc
    have hvc : r ≤ (π c).val := by rw [skewPerm_apply_left hrn σ τ hc]; omega
    have hd : d.val < n - r := by
      by_contra hnd
      have hvd := skewPerm_apply_ge_left hrn σ τ (not_lt.mp hnd)
      have hlt_r := (τ ⟨d.val - (n - r), by omega⟩).isLt
      have hcd_v : (π c).val < (π d).val := hcd'
      rw [hvd] at hcd_v
      omega
    have hac_v : (π a).val < (π c).val := hac
    have hbc_v : (π b).val < (π c).val := hbc'
    have hcd_v : (π c).val < (π d).val := hcd'
    rw [skewPerm_apply_left hrn σ τ ha, skewPerm_apply_left hrn σ τ hc] at hac_v
    rw [skewPerm_apply_left hrn σ τ hb, skewPerm_apply_left hrn σ τ hc] at hbc_v
    rw [skewPerm_apply_left hrn σ τ hc, skewPerm_apply_left hrn σ τ hd] at hcd_v
    exact mem_A1234_iff.mp hσ ⟨a.val, ha⟩ ⟨b.val, hb⟩ ⟨c.val, hc⟩ ⟨d.val, hd⟩
      hab hbc hcd ⟨Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega)⟩
  · have hc' : n - r ≤ c.val := not_lt.mp hc
    have hd' : n - r ≤ d.val := hc'.trans hcd.le
    have hvc : (π c).val < r := by
      rw [skewPerm_apply_ge_left hrn σ τ hc']; exact (τ _).isLt
    have ha' : n - r ≤ a.val := by
      by_contra hna
      have hva := skewPerm_apply_left hrn σ τ (not_le.mp hna)
      have hac_v : (π a).val < (π c).val := hac
      rw [hva] at hac_v
      omega
    have hb' : n - r ≤ b.val := ha'.trans hab.le
    have hac_v : (π a).val < (π c).val := hac
    have hbc_v : (π b).val < (π c).val := hbc'
    have hcd_v : (π c).val < (π d).val := hcd'
    rw [skewPerm_apply_ge_left hrn σ τ ha', skewPerm_apply_ge_left hrn σ τ hc'] at hac_v
    rw [skewPerm_apply_ge_left hrn σ τ hb', skewPerm_apply_ge_left hrn σ τ hc'] at hbc_v
    rw [skewPerm_apply_ge_left hrn σ τ hc', skewPerm_apply_ge_left hrn σ τ hd'] at hcd_v
    exact mem_A1234_iff.mp hτ
      ⟨a.val - (n - r), by omega⟩ ⟨b.val - (n - r), by omega⟩
      ⟨c.val - (n - r), by omega⟩ ⟨d.val - (n - r), by omega⟩
      (Fin.lt_def.mpr (by have : a.val < b.val := hab; dsimp only; omega))
      (Fin.lt_def.mpr (by have : b.val < c.val := hbc; dsimp only; omega))
      (Fin.lt_def.mpr (by have : c.val < d.val := hcd; dsimp only; omega))
      ⟨hac_v, hbc_v, hcd_v⟩

private lemma parkingTable_skewPerm_left {n r : ℕ} (hrn : r < n)
    (σ : Equiv.Perm (Fin (n - r))) (τ : Equiv.Perm (Fin r)) (a : Fin (n - r)) :
    parkingTable (skewPerm hrn σ τ) ⟨a.val, by omega⟩ = parkingTable σ a := by
  let π := skewPerm hrn σ τ
  let e : Fin (n - r) ↪o Fin n := OrderEmbedding.ofStrictMono
    (fun t : Fin (n - r) ↦ (⟨t.val, by omega⟩ : Fin n)) (fun _ _ h ↦ h)
  have hiso : IsOrderIsomorphic σ (subword π e) := fun x y ↦ by
    change σ x < σ y ↔ π ⟨x.val, by omega⟩ < π ⟨y.val, by omega⟩
    rw [Fin.lt_def, Fin.lt_def, skewPerm_apply_left hrn σ τ x.isLt,
      skewPerm_apply_left hrn σ τ y.isLt]
    simp only [Fin.eta]
    omega
  have hred : redPerm (subword π e) (subword_injective π.injective e) = σ :=
    (eq_redPerm_of_isOrderIsomorphic (subword_injective π.injective e) hiso).symm
  have hpre := parkingTable_redPerm_subword_of_prefix le_rfl (Nat.sub_le n r) π e
    (fun _ ↦ rfl) a
  rw [hred] at hpre
  exact hpre.symm

private lemma parkingTable_skewPerm_right {n r : ℕ} (hrn : r < n)
    (σ : Equiv.Perm (Fin (n - r))) (τ : Equiv.Perm (Fin r)) (u : Fin r) :
    parkingTable (skewPerm hrn σ τ) ⟨n - r + u.val, by omega⟩ = parkingTable τ u := by
  let π := skewPerm hrn σ τ
  let x : Fin n := ⟨n - r + u.val, by omega⟩
  let L := parkingTable τ u
  have hchar := (parkingTable_eq_iff τ u L).mp rfl
  obtain ⟨hL1, hLu, hle_τ, hlt_τ⟩ := hchar
  refine (parkingTable_eq_iff π x L).mpr
    ⟨hL1, by dsimp [x]; omega, fun j hj1 hj2 ↦ ?_, fun hlt ↦ ?_⟩
  · have hj_ge : n - r ≤ j.val := by dsimp only [x] at hj1; omega
    have hj_val := skewPerm_apply_ge_left hrn σ τ hj_ge
    have hx_val := skewPerm_apply_right hrn σ τ u
    have htau := hle_τ ⟨j.val - (n - r), by dsimp [x] at hj2; omega⟩
      (by dsimp only [x] at hj1 ⊢; omega) (by dsimp only [x] at hj2 ⊢; omega)
    exact Fin.le_iff_val_le_val.mpr (by rw [hj_val, hx_val]; exact htau)
  · rcases eq_or_lt_of_le hLu with hL_eq | hL_lt
    · have hidx_lt : x.val - L < n - r := by dsimp only [x]; omega
      have hprev := skewPerm_apply_left hrn σ τ (x := ⟨x.val - L, by omega⟩) hidx_lt
      have hx_val := skewPerm_apply_right hrn σ τ u
      have hu_lt := (τ u).isLt
      exact Fin.lt_def.mpr (by rw [hx_val, hprev]; omega)
    · have hidx_ge : n - r ≤ x.val - L := by dsimp only [x]; omega
      have hprev := skewPerm_apply_ge_left hrn σ τ (x := ⟨x.val - L, by omega⟩) hidx_ge
      have hx_val := skewPerm_apply_right hrn σ τ u
      have htau_lt : (τ u).val < (τ ⟨u.val - L, by omega⟩).val := hlt_τ hL_lt
      have heq_sub : (⟨x.val - L - (n - r), by omega⟩ : Fin r) = ⟨u.val - L, by omega⟩ :=
        Fin.ext (by dsimp only [x]; omega)
      rw [heq_sub] at hprev
      exact Fin.lt_def.mpr (by rw [hx_val, hprev]; exact htau_lt)

private lemma prod_parkingTable_skewPerm {n r : ℕ} (hrn : r < n)
    (σ : Equiv.Perm (Fin (n - r))) (τ : Equiv.Perm (Fin r)) :
    (∏ x : Fin n, parkingTable (skewPerm hrn σ τ) x) =
      (∏ a : Fin (n - r), parkingTable σ a) * (∏ u : Fin r, parkingTable τ u) := by
  let π := skewPerm hrn σ τ
  let S₁ : Finset (Fin n) := Finset.univ.filter fun x : Fin n ↦ x.val < n - r
  let S₂ : Finset (Fin n) := Finset.univ.filter fun x : Fin n ↦ ¬ x.val < n - r
  have huniv : (Finset.univ : Finset (Fin n)) = S₁ ∪ S₂ := by
    ext x
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, true_iff]
    exact em _
  have hdisj : Disjoint S₁ S₂ :=
    Finset.disjoint_left.mpr fun x h₁ h₂ ↦ (Finset.mem_filter.mp h₂).2 (Finset.mem_filter.mp h₁).2
  rw [huniv, Finset.prod_union hdisj]
  congr 1
  · refine (Finset.prod_bij (fun a _ ↦ (⟨a.val, by omega⟩ : Fin n))
      (fun a _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.isLt⟩)
      (fun a₁ _ a₂ _ h ↦ by have hv := congrArg Fin.val h; exact Fin.ext hv)
      (fun x hx ↦ ⟨⟨x.val, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      fun a _ ↦ (parkingTable_skewPerm_left hrn σ τ a).symm).symm
  · refine (Finset.prod_bij (fun u _ ↦ (⟨n - r + u.val, by omega⟩ : Fin n))
      (fun u _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩)
      (fun u₁ _ u₂ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))
      (fun x hx ↦ ⟨⟨x.val - (n - r), by have := (Finset.mem_filter.mp hx).2; omega⟩,
        Finset.mem_univ _, Fin.ext (by
          have := not_lt.mp (Finset.mem_filter.mp hx).2; dsimp only; omega)⟩)
      fun u _ ↦ (parkingTable_skewPerm_right hrn σ τ u).symm).symm

/-- Skew-decomposition recurrence for `pk2 n r r` (`i = r < n`, `pk1` form): for `r < n`,
`pk2 n r r = pk (n - r) * pk1 r r`. -/
theorem pk2_rec_i_eq_r_lt_n_pk1 {n r : ℕ} (hrn : r < n) :
    pk2 n r r = pk (n - r) * pk1 r r := by
  by_cases hr : 1 ≤ r
  · have hn0 : 0 < n := Nat.zero_lt_of_lt hrn
    rw [pk2_eq_sum_A1234Last hn0, pk_def, pkCount_eq_sum_prod_parkingTable, ← A1234_def,
      pk1_eq_sum_avPerm, Finset.sum_mul_sum, ← Finset.sum_product']
    let S := (A1234Last n r).filter fun π ↦
      parkingTable π ⟨n - 1, Nat.sub_lt hn0 Nat.one_pos⟩ = r
    refine (Finset.sum_bij
      (fun (p : Equiv.Perm (Fin (n - r)) × Equiv.Perm (Fin r)) _ ↦ skewPerm hrn p.1 p.2)
      (fun p hp ↦ ?_)
      (fun p₁ _ p₂ _ heq ↦ Prod.ext (skewPerm_injective hrn heq).1 (skewPerm_injective hrn heq).2)
      (fun π hπ ↦ ?_)
      fun p _ ↦ (prod_parkingTable_skewPerm hrn p.1 p.2).symm).symm
    · obtain ⟨hσ, hτ_last⟩ := Finset.mem_product.mp hp
      obtain ⟨_, hτ_av, hτ_val⟩ := mem_A1234Last.mp hτ_last
      have hlast_idx : (⟨n - 1, Nat.sub_lt hn0 Nat.one_pos⟩ : Fin n) =
          ⟨n - r + (r - 1), by omega⟩ := Fin.ext (by dsimp only; omega)
      have hπ_last : (skewPerm hrn p.1 p.2 ⟨n - 1, Nat.sub_lt hn0 Nat.one_pos⟩).val + 1 = r := by
        rw [hlast_idx, skewPerm_apply_right hrn p.1 p.2 ⟨r - 1, by omega⟩]
        exact hτ_val
      have hτ_pt : parkingTable p.2 ⟨r - 1, by omega⟩ = r := by
        rw [parkingTable_def]
        have hle := parkingRunLength_eq_succ_of_forall_le (w := p.2) (i := ⟨r - 1, by omega⟩)
          fun j _ ↦ Fin.le_iff_val_le_val.mpr (by have := (p.2 j).isLt; omega)
        dsimp only at hle; omega
      have hπ_pt : parkingTable (skewPerm hrn p.1 p.2) ⟨n - 1, Nat.sub_lt hn0 Nat.one_pos⟩ = r := by
        rw [hlast_idx, parkingTable_skewPerm_right hrn p.1 p.2 ⟨r - 1, by omega⟩, hτ_pt]
      exact Finset.mem_filter.mpr
        ⟨mem_A1234Last.mpr ⟨hn0, skewPerm_mem_A1234 hrn hσ hτ_av, hπ_last⟩, hπ_pt⟩
    · obtain ⟨hπ_last, hpt⟩ := Finset.mem_filter.mp hπ
      obtain ⟨_, hπ_av, hlast_val⟩ := mem_A1234Last.mp hπ_last
      let eL : Fin (n - r) ↪o Fin n := OrderEmbedding.ofStrictMono
        (fun a : Fin (n - r) ↦ (⟨a.val, by omega⟩ : Fin n)) (fun _ _ h ↦ h)
      let eR : Fin r ↪o Fin n := OrderEmbedding.ofStrictMono
        (fun u : Fin r ↦ (⟨n - r + u.val, by omega⟩ : Fin n))
        (fun _ _ h ↦ Fin.lt_def.mpr (Nat.add_lt_add_left h _))
      let σ := redPerm (subword π eL) (subword_injective π.injective eL)
      let τ := redPerm (subword π eR) (subword_injective π.injective eR)
      have hR_lt : ∀ u : Fin r, (π (eR u)).val < r := fun u ↦ by
        have hle := le_of_le_parkingRunLength (w := π) (i := ⟨n - 1, Nat.sub_lt hn0 Nat.one_pos⟩)
          (j := eR u) (k := r) (by rw [← parkingTable_def]; omega)
          (by change n - 1 + 1 - r ≤ n - r + u.val; omega)
          (by change n - r + u.val ≤ n - 1; omega)
        have hv : (π (eR u)).val ≤ (π ⟨n - 1, Nat.sub_lt hn0 Nat.one_pos⟩).val := hle
        omega
      let τ₀ : Fin r → Fin r := fun u ↦ ⟨(π (eR u)).val, hR_lt u⟩
      have hτ₀_inj : Function.Injective τ₀ := fun u₁ u₂ h ↦ by
        have hv : (τ₀ u₁).val = (τ₀ u₂).val := congrArg Fin.val h
        exact eR.injective (π.injective (Fin.ext hv))
      have hτ_eq : Equiv.ofBijective τ₀ (Finite.injective_iff_bijective.mp hτ₀_inj) = τ :=
        eq_redPerm_of_isOrderIsomorphic (subword_injective π.injective eR) fun u₁ u₂ ↦ Fin.lt_def
      have hτ_val : ∀ u : Fin r, (τ u).val = (π (eR u)).val := fun u ↦ by
        rw [← hτ_eq]; rfl
      have hL_ge : ∀ a : Fin (n - r), r ≤ (π (eL a)).val := fun a ↦ by
        by_contra hlt
        obtain ⟨u, hu⟩ := (Finite.injective_iff_bijective.mp hτ₀_inj).2
          ⟨(π (eL a)).val, not_le.mp hlt⟩
        have hv : (τ₀ u).val = (π (eL a)).val := congrArg Fin.val hu
        have heq : π (eR u) = π (eL a) := Fin.ext hv
        have hidx := congrArg Fin.val (π.injective heq)
        change n - r + u.val = a.val at hidx
        omega
      let σ₀ : Fin (n - r) → Fin (n - r) := fun a ↦
        ⟨(π (eL a)).val - r, by have := (π (eL a)).isLt; omega⟩
      have hσ₀_inj : Function.Injective σ₀ := fun a₁ a₂ h ↦ by
        have hv := congrArg Fin.val h
        dsimp only [σ₀] at hv
        have h₁ := hL_ge a₁; have h₂ := hL_ge a₂
        exact eL.injective (π.injective (Fin.ext (by omega)))
      have hσ_eq : Equiv.ofBijective σ₀ (Finite.injective_iff_bijective.mp hσ₀_inj) = σ :=
        eq_redPerm_of_isOrderIsomorphic (subword_injective π.injective eL) fun a₁ a₂ ↦ by
          change σ₀ a₁ < σ₀ a₂ ↔ π (eL a₁) < π (eL a₂)
          rw [Fin.lt_def, Fin.lt_def]; dsimp only [σ₀]
          have h₁ := hL_ge a₁; have h₂ := hL_ge a₂
          omega
      have hσ_val : ∀ a : Fin (n - r), r + (σ a).val = (π (eL a)).val := fun a ↦ by
        rw [← hσ_eq]
        have h₁ := hL_ge a
        change r + ((π (eL a)).val - r) = (π (eL a)).val
        omega
      have hσ_mem : σ ∈ A1234 (n - r) := redPerm_subword_mem_avPerm hπ_av eL
      have hτ_mem : τ ∈ A1234Last r r := by
        refine mem_A1234Last.mpr ⟨hr, redPerm_subword_mem_avPerm hπ_av eR, ?_⟩
        rw [hτ_val ⟨r - 1, by omega⟩]
        have heR_last : eR ⟨r - 1, by omega⟩ = ⟨n - 1, Nat.sub_lt hn0 Nat.one_pos⟩ :=
          Fin.ext (by change n - r + (r - 1) = n - 1; omega)
        rw [heR_last, hlast_val]
      refine ⟨(σ, τ), Finset.mem_product.mpr ⟨hσ_mem, hτ_mem⟩, Equiv.Perm.ext fun x ↦ Fin.ext ?_⟩
      by_cases hx : x.val < n - r
      · rw [skewPerm_apply_left hrn σ τ hx, hσ_val ⟨x.val, hx⟩]; rfl
      · rw [skewPerm_apply_ge_left hrn σ τ (not_lt.mp hx), hτ_val ⟨x.val - (n - r), by omega⟩]
        exact congrArg (fun idx ↦ (π idx).val) (Fin.ext (by
          change n - r + (x.val - (n - r)) = x.val; omega))
  · rw [pk2_eq_zero_of_lt_one_r (by omega)]
    have hr0 : r = 0 := by omega
    subst hr0
    rw [pk1_def, dite_eq_right (Nat.lt_irrefl 0), mul_zero]

/-- Skew-decomposition recurrence for `pk2 n r r` (`i = r < n`): for `r < n`,
`pk2 n r r = pk (n - r) * pk2 r r r`. -/
theorem pk2_rec_i_eq_r_lt_n {n r : ℕ} (hrn : r < n) :
    pk2 n r r = pk (n - r) * pk2 r r r := by
  by_cases hr : 1 ≤ r
  · rw [pk2_rec_i_eq_r_lt_n_pk1 hrn, pk1_last_eq_pk2_self hr]
  · rw [pk2_eq_zero_of_lt_one_r (by omega), pk2_eq_zero_of_lt_one_r (by omega), mul_zero]

private lemma pk1_two_two : pk1 2 2 = 2 := by
  rw [pk1_eq_sum_avPerm]
  have hset : A1234Last 2 2 = {1} := by
    ext τ
    simp only [mem_A1234Last, Finset.mem_singleton]
    refine ⟨fun ⟨_, _, hlast⟩ ↦ ?_, fun h ↦ ?_⟩
    · have h1 : τ 1 = 1 := Fin.ext (by
        change (τ 1).val + 1 = 2 at hlast; dsimp only [Fin.val_one]; omega)
      have h0 : τ 0 = 0 := by
        have hne : τ 0 ≠ τ 1 := τ.injective.ne (by decide)
        rw [h1] at hne
        have hlt := (τ 0).isLt
        exact Fin.ext (by
          have hv : (τ 0).val ≠ 1 := fun hv ↦ hne (Fin.ext hv)
          dsimp only [Fin.val_zero]; omega)
      refine Equiv.Perm.ext fun x ↦ ?_
      fin_cases x
      · exact h0
      · exact h1
    · subst h
      refine ⟨by decide, mem_A1234_iff.mpr fun a b c d hab hbc hcd ↦ ?_, by decide⟩
      have ha : 0 ≤ a.val := Nat.zero_le _
      have hab' : a.val < b.val := hab
      have hbc' : b.val < c.val := hbc
      have hcd' : c.val < d.val := hcd
      have hd : d.val < 2 := d.isLt
      omega
  rw [hset, Finset.sum_singleton, Fin.prod_univ_two]
  have hp0 : parkingTable (1 : Equiv.Perm (Fin 2)) 0 = 1 := by
    rw [parkingTable_def]
    exact parkingRunLength_eq_one_of_val_eq_zero _ rfl
  have hp1 : parkingTable (1 : Equiv.Perm (Fin 2)) 1 = 2 := by
    rw [parkingTable_def]
    exact parkingRunLength_eq_succ_of_forall_le fun j hj ↦ hj
  rw [hp0, hp1]
  rfl

/-- Recurrence for `pk2 n 2 2` (`r = 2, i = 2`): for `2 ≤ n`, `pk2 n 2 2 = 2 * pk (n - 2)`. -/
theorem pk2_rec_r_two_i_two {n : ℕ} (hn : 2 ≤ n) : pk2 n 2 2 = 2 * pk (n - 2) := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · rw [← pk1_last_eq_pk2_self (by decide), pk1_two_two, Nat.sub_self, pk_zero, mul_one]
  · rw [pk2_rec_i_eq_r_lt_n_pk1 hgt, pk1_two_two, mul_comm]

end SkewAndCases2And4

/-! ### 5. Case 3 (`r = 2, i ≠ 2`) -/

section Case3

private lemma sum_S_penult_val_eq {m i v : ℕ} (hm : 3 ≤ m) (hi : 2 < i) (him : i ≤ m)
    (hv : v ≤ 1) :
    ∑ π ∈ ((A1234Last (m + 1) i).filter fun π ↦ parkingTable π (Fin.last m) = 2).filter
        (fun π ↦ (π ⟨m - 1, by omega⟩).val = v),
      (∏ k : Fin (m + 1), parkingTable π k) =
      2 * pk2 m (i - 1) 1 := by
  have hm0 : 0 < m := by omega
  rw [pk2_eq_sum_A1234Last hm0 (i - 1) 1, Finset.mul_sum]
  let pen : Fin (m + 1) := ⟨m - 1, by omega⟩
  let antepen : Fin (m + 1) := ⟨m - 2, by omega⟩
  let val : Fin (m + 1) := ⟨v, by omega⟩
  let lastM : Fin m := ⟨m - 1, Nat.sub_lt hm0 Nat.one_pos⟩
  let prevM : Fin m := ⟨m - 2, by omega⟩
  have hlast_sa : pen.succAbove lastM = Fin.last m := by
    rw [Fin.succAbove_of_le_castSucc _ _ (le_rfl : pen ≤ lastM.castSucc)]
    exact Fin.ext (by simp only [Fin.val_succ, Fin.val_last, lastM]; omega)
  have hprev_sa : pen.succAbove prevM = antepen := by
    rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by dsimp [prevM, pen]; omega))]
    exact Fin.ext rfl
  refine Finset.sum_bij
    (fun π _ ↦ redPerm (deletePos π pen) (deletePos_injective π.injective pen))
    (fun π hπ ↦ ?_) (fun π₁ h₁ π₂ h₂ heq ↦ ?_) (fun τ hτ ↦ ?_) (fun π hπ ↦ ?_)
  · obtain ⟨hπS, hpen_v⟩ := Finset.mem_filter.mp hπ
    obtain ⟨hπ_last, hpt2⟩ := Finset.mem_filter.mp hπS
    obtain ⟨_, hπ_av, hlast_i⟩ := mem_A1234Last.mp hπ_last
    have hlast_v : (π (Fin.last m)).val + 1 = i := hlast_i
    have hpen_val : (π pen).val = v := hpen_v
    have hlt_pl : π pen < π (Fin.last m) := Fin.lt_def.mpr (by omega)
    have hlt_la : π (Fin.last m) < π antepen := by
      have hc := ((parkingTable_eq_iff π (Fin.last m) 2).mp hpt2).2.2.2
        (by simp only [Fin.val_last]; omega)
      simpa only [Fin.val_last] using hc
    let τ := redPerm (deletePos π pen) (deletePos_injective π.injective pen)
    have hτ_last : (τ lastM).val + 1 = i - 1 := by
      have hv_red := val_redPerm_deletePos_of_lt pen π hlast_sa hlt_pl
      change (τ lastM).val + 1 = (π (Fin.last m)).val at hv_red
      omega
    have hτ_pt : parkingTable τ lastM = 1 := by
      rw [parkingTable_def]
      refine parkingRunLength_eq_one_of_lt (j := prevM) (by dsimp [prevM, lastM]; omega) ?_
      have hiso := isOrderIsomorphic_redPerm (deletePos π pen) (deletePos_injective π.injective pen)
      rw [(isOrderIsomorphic_def _ _).mp hiso lastM prevM, deletePos_apply, deletePos_apply,
        hlast_sa, hprev_sa]
      exact hlt_la
    exact Finset.mem_filter.mpr
      ⟨mem_A1234Last.mpr ⟨hm0, redPerm_deletePos_mem_avPerm hπ_av pen, hτ_last⟩, hτ_pt⟩
  · refine eq_of_redPerm_deletePos_eq pen ?_ heq
    have h₁' := (Finset.mem_filter.mp h₁).2
    have h₂' := (Finset.mem_filter.mp h₂).2
    exact Fin.ext (h₁'.trans h₂'.symm)
  · obtain ⟨hτ_last, hτ_pt⟩ := Finset.mem_filter.mp hτ
    obtain ⟨_, hτ_av, hτ_last_v⟩ := mem_A1234Last.mp hτ_last
    have hτ_last_val : (τ lastM).val + 1 = i - 1 := hτ_last_v
    let π := insertAtVal pen val τ
    have hπ_av : π ∈ A1234 (m + 1) :=
      insertAtVal_penult_avoids_of_val_le_one (by omega) (by dsimp [val]; omega) hτ_av
    have hπ_pen : (π pen).val = v := by rw [insertAtVal_apply_self]
    have hπ_last : (π (Fin.last m)).val + 1 = i := by
      rw [← hlast_sa, insertAtVal_apply_succAbove, Fin.succAbove_of_le_castSucc _ _
        (Fin.le_iff_val_le_val.mpr (by dsimp only [val, Fin.val_castSucc]; omega))]
      simp only [Fin.val_succ]; omega
    have hτ_lt : τ lastM < τ prevM := by
      have hc := ((parkingTable_eq_iff τ lastM 1).mp hτ_pt).2.2.2
        (by dsimp [lastM]; omega)
      have heq_idx : (⟨lastM.val - 1, by omega⟩ : Fin m) = prevM :=
        Fin.ext (by dsimp [lastM, prevM]; omega)
      rwa [heq_idx] at hc
    have hπ_la : π (Fin.last m) < π antepen := by
      rw [← hlast_sa, ← hprev_sa, insertAtVal_apply_succAbove, insertAtVal_apply_succAbove]
      exact (Fin.strictMono_succAbove val) hτ_lt
    have hπ_pt2 : parkingTable π (Fin.last m) = 2 := by
      refine (parkingTable_eq_iff π (Fin.last m) 2).mpr
        ⟨by decide, by simp only [Fin.val_last]; omega, fun j hj1 hj2 ↦ ?_, fun _ ↦ ?_⟩
      · simp only [Fin.val_last] at hj1 hj2
        rcases eq_or_lt_of_le hj2 with hjm | hjm
        · rw [(Fin.ext hjm : j = Fin.last m)]
        · have hj_pen : j = pen := Fin.ext (by dsimp [pen]; omega)
          rw [hj_pen]
          exact Fin.le_iff_val_le_val.mpr (by omega)
      · simpa only [Fin.val_last] using hπ_la
    have hidx_eq : (⟨m + 1 - 1, by omega⟩ : Fin (m + 1)) = Fin.last m := Fin.ext rfl
    exact ⟨π, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_A1234Last.mpr
      ⟨Nat.succ_pos m, hπ_av, by rwa [hidx_eq]⟩, hπ_pt2⟩, hπ_pen⟩,
      redPerm_deletePos_insertAtVal pen val τ⟩
  · obtain ⟨hπS, hpen_v⟩ := Finset.mem_filter.mp hπ
    obtain ⟨hπ_last, hpt2⟩ := Finset.mem_filter.mp hπS
    obtain ⟨_, _, hlast_i⟩ := mem_A1234Last.mp hπ_last
    have hlast_v : (π (Fin.last m)).val + 1 = i := hlast_i
    have hpen_val : (π pen).val = v := hpen_v
    have hlt_la : π (Fin.last m) < π antepen := by
      have hc := ((parkingTable_eq_iff π (Fin.last m) 2).mp hpt2).2.2.2
        (by simp only [Fin.val_last]; omega)
      simpa only [Fin.val_last] using hc
    have hlt_pa : π pen < π antepen :=
      (Fin.lt_def.mpr (by omega) : π pen < π (Fin.last m)).trans hlt_la
    have hpt_pen : parkingTable π pen = 1 := by
      rw [parkingTable_def]
      exact parkingRunLength_eq_one_of_lt (j := antepen) (by dsimp [antepen, pen]; omega) hlt_pa
    let τ := redPerm (deletePos π pen) (deletePos_injective π.injective pen)
    have hτ_pt : parkingTable τ lastM = 1 := by
      rw [parkingTable_def]
      refine parkingRunLength_eq_one_of_lt (j := prevM) (by dsimp [prevM, lastM]; omega) ?_
      have hiso := isOrderIsomorphic_redPerm (deletePos π pen) (deletePos_injective π.injective pen)
      rw [(isOrderIsomorphic_def _ _).mp hiso lastM prevM, deletePos_apply, deletePos_apply,
        hlast_sa, hprev_sa]
      exact hlt_la
    have hpre_eq : ∀ t : Fin (m - 1),
        parkingTable τ (t.castLE (by omega)) = parkingTable π (t.castLE (by omega)) := fun t ↦ by
      have hsub := parkingTable_redPerm_subword_of_prefix (m := m - 1) (k := m) (n := m + 1)
        (by omega) (by omega) π (Fin.succAboveOrderEmb pen) (fun u ↦ by
          change (pen.succAbove (u.castLE (by omega))).val = u.val
          rw [Fin.succAbove_of_castSucc_lt _ _
            (Fin.lt_def.mpr (by dsimp [pen]; exact u.isLt))]
          rfl) t
      have hred_eq : redPerm (subword π (Fin.succAboveOrderEmb pen))
          (subword_injective π.injective (Fin.succAboveOrderEmb pen)) = τ := rfl
      rwa [hred_eq] at hsub
    obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    subst hk
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    have hl1 : (Fin.last k).castSucc = pen := Fin.ext (by simp [pen])
    have hl2 : Fin.last k = lastM := Fin.ext (by simp [lastM])
    rw [hl1, hpt_pen, hpt2, hl2, hτ_pt, mul_one, mul_one, mul_comm _ 2]
    congr 1
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    have hpre_t := hpre_eq t
    have ht1 : (t.castLE (by omega) : Fin (k + 1)) = t.castSucc := Fin.ext rfl
    have ht2 : (t.castLE (by omega) : Fin (k + 2)) = t.castSucc.castSucc := Fin.ext rfl
    rw [ht1, ht2] at hpre_t
    exact hpre_t.symm

/-- Recurrence for `pk2 n i 2` (`r = 2, i ≠ 2`): for `i ≠ 2`,
`pk2 n i 2 = 4 * pk2 (n - 1) (i - 1) 1`. -/
theorem pk2_rec_r_two_i_ne_two {n i : ℕ} (hi : i ≠ 2) :
    pk2 n i 2 = 4 * pk2 (n - 1) (i - 1) 1 := by
  rcases lt_or_gt_of_ne hi with hlt2 | hgt2
  · rw [pk2_eq_zero_of_i_lt_r hlt2, pk2_eq_zero_of_lt_one_i (by omega), mul_zero]
  · by_cases hin : i < n
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hm : 3 ≤ m := by omega
      rw [Nat.add_sub_cancel, pk2_eq_sum_A1234Last (Nat.succ_pos m)]
      let S := (A1234Last (m + 1) i).filter fun π ↦ parkingTable π (Fin.last m) = 2
      let pen : Fin (m + 1) := ⟨m - 1, by omega⟩
      let S₀ := S.filter fun π ↦ (π pen).val = 0
      let S₁ := S.filter fun π ↦ (π pen).val = 1
      have hpart : S = S₀ ∪ S₁ := by
        ext π
        simp only [S₀, S₁, Finset.mem_union, Finset.mem_filter]
        refine ⟨fun hπ ↦ ?_, fun h ↦ h.elim And.left And.left⟩
        obtain ⟨hπ_last, hpt2⟩ := Finset.mem_filter.mp hπ
        obtain ⟨_, hπ_av, _⟩ := mem_A1234Last.mp hπ_last
        have hle_pl : π pen ≤ π (Fin.last m) :=
          le_of_le_parkingRunLength (w := π) (i := Fin.last m) (j := pen) (k := 2)
            (by rw [← parkingTable_def, hpt2]) (by simp only [Fin.val_last, pen]; omega)
            (Fin.le_last pen)
        have hlt_pl : π pen < π (Fin.last m) :=
          lt_of_le_of_ne hle_pl (π.injective.ne (Fin.ne_of_lt (Fin.lt_def.mpr
            (by simp only [Fin.val_last, pen]; omega))))
        have h01 := val_penult_eq_zero_or_one_of_lt_last (by omega) hπ_av
          (by simpa [pen, Fin.last] using hlt_pl)
        rcases h01 with h0 | h1
        · exact Or.inl ⟨hπ, by simpa [pen] using h0⟩
        · exact Or.inr ⟨hπ, by simpa [pen] using h1⟩
      have hdisj : Disjoint S₀ S₁ :=
        Finset.disjoint_left.mpr fun π h₀ h₁ ↦ by
          have hv₀ := (Finset.mem_filter.mp h₀).2
          have hv₁ := (Finset.mem_filter.mp h₁).2
          omega
      change ∑ π ∈ S, ∏ j : Fin (m + 1), parkingTable π j = _
      rw [hpart, Finset.sum_union hdisj,
        sum_S_penult_val_eq hm hgt2 (by omega) (Nat.zero_le 1),
        sum_S_penult_val_eq hm hgt2 (by omega) le_rfl]
      omega
    · rcases eq_or_lt_of_le (not_lt.mp hin) with rfl | hni
      · rw [pk2_self_eq_zero_of_lt hgt2, pk2_self_eq_zero_of_lt (by omega), mul_zero]
      · rw [pk2_eq_zero_of_n_lt_i hni, pk2_eq_zero_of_n_lt_i (by omega), mul_zero]

end Case3

end Papers.arxiv_2609_28650
