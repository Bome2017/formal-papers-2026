module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Luc Baril, José L. Ramírez, Samuel
   Ramírez, "Fibonacci Polyominoes: Refined Enumeration and Dyck-Path Bijections",
   arXiv:2609.30097, https://arxiv.org/abs/2609.30097. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_30097.Polyominoes
public import Papers.arxiv_2609_30097.DyckBijection
public import Mathlib.Data.Tree.Basic

/-!
# Dyck-Path Bijection for Fibonacci Polyominoes and Binary-Tree Interpretation

This module completes Section 3 of Jean-Luc Baril, José L. Ramírez, and Samuel Ramírez,
*Fibonacci Polyominoes: Refined Enumeration and Dyck-Path Bijections* (`arXiv:2609.30097`), under
standard Lean axioms:

1. Equivalence of `LabeledDyckPath.lv` with counting `U U σ D D` factors whose second `U` carries
   label `0` (`lines 965–967`).
2. Labeled binary-tree interpretation `toLabeledTree` (`lines 1421–1511`), including the inorder
   recovery $a_i = \mathrm{rdep}(v_i) + \Lambda(v_i)$, agreement with `DyckWord.equivTree`,
   preorder label reading, and tree formulas for `seqExc`, `seqAsc`, `seqRlmin`, and `seqLev`.
3. Theorem 3.2 (, `lines 1519–1614`): partitioning
   `fibPolysOfPerim m n` according to whether the last column has height $\ge 2$ or $= 1$,
   explicit bijections to `seqSetA` and `labeledDyckSetD`, and the closed-form perimeter counts
   $C_m \binom{n-2}{m-1} + C_{m-1} \binom{n-2}{m-2}$ and $p(n, n) = C_{n-1}$.
4. Concrete verifications of the paper's worked examples (`a = [4, 2, 3, 1, 3, 1, 3, 3]`, Figure 3,
   and `(m, n) = (2, 5)`).

## Main declarations
- `Papers.arxiv_2609_30097.LabeledDyckPath.IsZeroFactorPos`,
  `Papers.arxiv_2609_30097.LabeledDyckPath.zeroFactorPositions`,
  `Papers.arxiv_2609_30097.LabeledDyckPath.lv_eq_card_zeroFactors`: factor characterization of
  `lv`.
- `Papers.arxiv_2609_30097.toLabeledTree`, `Papers.arxiv_2609_30097.inorderValues`,
  `Papers.arxiv_2609_30097.inorderValues_toLabeledTree`,
  `Papers.arxiv_2609_30097.toLabeledTree_map_unit_eq_toTree`,
  `Papers.arxiv_2609_30097.preorderLabels_toLabeledTree`,
  `Papers.arxiv_2609_30097.seqExc_eq_treeLabelSum`,
  `Papers.arxiv_2609_30097.seqAsc_eq_treeNoLeftChildCount_sub_one`,
  `Papers.arxiv_2609_30097.seqRlmin_eq_treeRightSpineCard`,
  `Papers.arxiv_2609_30097.seqLev_eq_treeLevCount`: binary-tree interpretation.
- `Papers.arxiv_2609_30097.polyToSeqGeTwo`, `Papers.arxiv_2609_30097.polyToSeqEqOne`,
  `Papers.arxiv_2609_30097.fibPolysLastGeTwoEquivSeqSetA`,
  `Papers.arxiv_2609_30097.fibPolysLastGeTwoEquivLabeledDyck`,
  `Papers.arxiv_2609_30097.fibPolysLastEqOneEquivSeqSetA`,
  `Papers.arxiv_2609_30097.fibPolysLastEqOneEquivLabeledDyck`,
  `Papers.arxiv_2609_30097.card_fibPolysOfPerim_last_ge_two`,
  `Papers.arxiv_2609_30097.card_fibPolysOfPerim_last_eq_one`,
  `Papers.arxiv_2609_30097.card_fibPolysOfPerim`,
  `Papers.arxiv_2609_30097.card_fibPolysOfPerim_diag`: Theorem 3.2.

## Source correspondence
- `main-2.tex`:
  - Section 3 (`lines 965–1012`): `LabeledDyckPath.lv_eq_card_zeroFactors`, `fig3Dyck`,
    `fig3Dyck_check`.
  - Section 3 (`lines 1237–1270`): `ex3Seq`, `phiFun_ex3Seq`, `ex3Seq_stats`.
  - Section 3 (`lines 1421–1511`): `toLabeledTree`, `inorderValues_toLabeledTree`,
    `toLabeledTree_map_unit_eq_toTree`, `preorderLabels_toLabeledTree`, `seqExc_eq_treeLabelSum`,
    `seqAsc_eq_treeNoLeftChildCount_sub_one`, `seqRlmin_eq_treeRightSpineCard`,
    `seqLev_eq_treeLevCount`.
  - Section 3 (, `lines 1519–1638`):
    `fibPolysLastGeTwoEquivSeqSetA`, `fibPolysLastGeTwoEquivLabeledDyck`,
    `fibPolysLastEqOneEquivSeqSetA`, `fibPolysLastEqOneEquivLabeledDyck`,
    `card_fibPolysOfPerim_last_ge_two`, `card_fibPolysOfPerim_last_eq_one`,
    `card_fibPolysOfPerim`, `card_fibPolysOfPerim_diag`, `card_fibPolysOfPerim_two_five`.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2609_30097

section ZeroFactorEquivalence

open DyckStep

/-- Position `i` in `d.path` starts a factor `U U σ D D` (with `σ : DyckWord`) whose second `U`
carries label `0`. -/
def LabeledDyckPath.IsZeroFactorPos (d : LabeledDyckPath) (i : ℕ) : Prop :=
  ∃ σ : DyckWord,
    i + σ.toList.length + 4 ≤ d.path.toList.length ∧
    (d.path.toList.drop i).take (σ.toList.length + 4) = U :: U :: σ.toList ++ [D, D] ∧
    d.labels.getD ((d.path.toList.take (i + 1)).count U) 1 = 0

/-- Definitional unfolding of `LabeledDyckPath.IsZeroFactorPos`. -/
lemma LabeledDyckPath.isZeroFactorPos_def (d : LabeledDyckPath) (i : ℕ) :
    d.IsZeroFactorPos i ↔
      ∃ σ : DyckWord,
        i + σ.toList.length + 4 ≤ d.path.toList.length ∧
        (d.path.toList.drop i).take (σ.toList.length + 4) = U :: U :: σ.toList ++ [D, D] ∧
        d.labels.getD ((d.path.toList.take (i + 1)).count U) 1 = 0 := Iff.rfl

/-- Finite set of positions `i` where `d` has a `U U σ D D` factor with second `U` labeled `0`. -/
noncomputable def LabeledDyckPath.zeroFactorPositions (d : LabeledDyckPath) : Finset ℕ := by
  classical exact (Finset.range d.path.toList.length).filter (d.IsZeroFactorPos ·)

private lemma list_take_drop_left {α : Type*} {L₁ L₂ : List α} {i n : ℕ} (h : i + n ≤ L₁.length) :
    ((L₁ ++ L₂).drop i).take n = (L₁.drop i).take n := by
  rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]

private lemma list_take_drop_right {α : Type*} {L₁ L₂ : List α} {i n : ℕ} (h : L₁.length ≤ i) :
    ((L₁ ++ L₂).drop i).take n = (L₂.drop (i - L₁.length)).take n := by
  rw [List.drop_append, List.drop_eq_nil_of_le h, List.nil_append]

private lemma list_getD_eq_getElem_any {α : Type*} (d : α) :
    ∀ (l : List α) (k : ℕ) (hk : k < l.length), l.getD k d = l[k]
  | _ :: _, 0, _ => rfl
  | _ :: t, k + 1, hk => list_getD_eq_getElem_any d t k (by simpa using hk)

private lemma dyck_factor_height_ge {p σ : DyckWord} {i t : ℕ}
    (hsub : (p.toList.drop i).take (σ.toList.length + 4) = U :: U :: σ.toList ++ [D, D])
    (ht : t ≤ σ.toList.length + 4) :
    (p.toList.take i).count U - (p.toList.take i).count D ≤
      (p.toList.take (i + t)).count U - (p.toList.take (i + t)).count D ∧
    (1 ≤ t → t < σ.toList.length + 4 →
      (p.toList.take i).count U - (p.toList.take i).count D <
      (p.toList.take (i + t)).count U - (p.toList.take (i + t)).count D) := by
  have hseg : (p.toList.drop i).take t = (U :: U :: σ.toList ++ [D, D]).take t := by
    rw [← hsub, List.take_take, min_eq_left ht]
  have hbal : ((U :: U :: σ.toList ++ [D, D]).take t).count D ≤
      ((U :: U :: σ.toList ++ [D, D]).take t).count U ∧
      (1 ≤ t → t < σ.toList.length + 4 →
        ((U :: U :: σ.toList ++ [D, D]).take t).count D <
        ((U :: U :: σ.toList ++ [D, D]).take t).count U) := by
    cases t with
    | zero => simp
    | succ t' =>
      simp only [List.cons_append, List.take_succ_cons, List.count_cons, beq_self_eq_true,
        ite_true, beq_iff_eq, reduceCtorEq, ite_false, add_zero]
      cases t' with
      | zero => simp
      | succ s =>
        simp only [List.take_succ_cons, List.count_cons, beq_self_eq_true, ite_true,
          beq_iff_eq, reduceCtorEq, ite_false, add_zero]
        by_cases hs : s ≤ σ.toList.length
        · rw [List.take_append_of_le_length hs]
          have := σ.count_D_le_count_U s; exact ⟨by omega, fun _ _ ↦ by omega⟩
        · rw [List.take_append, List.take_of_length_le (by omega), List.count_append,
            List.count_append, σ.count_U_eq_count_D]
          have hcase : s - σ.toList.length = 1 ∨ s - σ.toList.length = 2 := by omega
          rcases hcase with h1 | h2
          · rw [h1]; simp
          · rw [h2]; simp; omega
  rw [List.take_add, List.count_append, List.count_append, hseg]
  have hbase := p.count_D_le_count_U i
  exact ⟨by omega, fun h1 h2 ↦ by have := hbal.2 h1 h2; omega⟩

/-- Equivalence of `LabeledDyckPath.lv` with counting `U U σ D D` factors whose second `U` has
label `0`. -/
theorem LabeledDyckPath.lv_eq_card_zeroFactors (d : LabeledDyckPath) :
    d.lv = d.zeroFactorPositions.card := by
  classical
  induction d using labeledDyckRec with
  | hempty =>
    have h0 : (0 : DyckWord).toList = [] := rfl
    rw [lv_empty]; simp [LabeledDyckPath.path_empty, zeroFactorPositions, h0]
  | hstep ρ dL dR ihL ihR =>
    let d' := nestAdd ρ dL dR
    have hplist : d'.path.toList = (U :: dL.path.toList ++ [D]) ++ dR.path.toList := rfl
    have hLlen : (U :: dL.path.toList ++ [D]).length = dL.path.toList.length + 2 := by simp
    have h0_iff : d'.IsZeroFactorPos 0 ↔ IsPrimitiveDyck dL.path ∧ dL.labels.headD 1 = 0 := by
      rw [isZeroFactorPos_def, isPrimitiveDyck_iff_exists_nest]
      constructor
      · rintro ⟨σ, _, hfac, hlab⟩
        have hfr_eq : d'.path.firstReturn = dL.path.toList.length + 1 := by
          simp [d', DyckWord.firstReturn_add]
        have hbal_end : (d'.path.toList.take (σ.toList.length + 4)).count U =
            (d'.path.toList.take (σ.toList.length + 4)).count D := by
          rw [List.drop_zero] at hfac; rw [hfac]; simp [σ.count_U_eq_count_D]
        have hge : d'.path.firstReturn + 1 ≤ σ.toList.length + 4 := by
          by_contra hlt
          have hstep := d'.path.count_D_lt_count_U_of_lt_firstReturn
            (i := σ.toList.length + 3) (by omega)
          rw [show σ.toList.length + 3 + 1 = σ.toList.length + 4 by omega] at hstep; omega
        have hle : σ.toList.length + 4 ≤ d'.path.firstReturn + 1 := by
          by_contra hgt
          have hstep := (dyck_factor_height_ge (p := d'.path) (σ := σ) (i := 0) hfac (by omega)).2
            (by omega) (by omega)
          have hfr_bal := d'.path.count_take_firstReturn_add_one (fun h0 ↦ by
            have := congrArg DyckWord.semilength h0; simp [d'] at this)
          simp only [List.take_zero, List.count_nil, Nat.sub_self, zero_add] at hstep; omega
        have hL_eq : dL.path = σ.nest := by
          rw [List.drop_zero, hplist, List.take_append_of_le_length (by omega),
            List.take_of_length_le (by omega)] at hfac
          have h1 : dL.path.toList ++ [D] = (U :: σ.toList ++ [D]) ++ [D] := by
            simpa [List.cons_append, List.append_assoc] using hfac
          exact DyckWord.ext (List.append_cancel_right h1)
        have hlab' : dL.labels.headD 1 = 0 := by
          have hcnt : (d'.path.toList.take 1).count U = 1 := by rw [hplist]; simp
          rw [hcnt] at hlab
          cases hll : dL.labels with
          | nil => have hsemi := dL.length_labels; rw [hll, hL_eq] at hsemi; simp at hsemi
          | cons _ _ => simpa [d', hll] using hlab
        exact ⟨⟨σ, hL_eq⟩, hlab'⟩
      · rintro ⟨⟨σ, hL_eq⟩, hlab⟩
        have hσ_nest_len : σ.nest.toList.length = σ.toList.length + 2 := by
          change ([U] ++ σ.toList ++ [D]).length = _; simp
        refine ⟨σ, by rw [hplist, List.length_append, hLlen, hL_eq, hσ_nest_len]; omega, ?_, ?_⟩
        · rw [List.drop_zero, hplist,
            List.take_append_of_le_length (by rw [hLlen, hL_eq, hσ_nest_len]),
            List.take_of_length_le (by rw [hLlen, hL_eq, hσ_nest_len]), hL_eq]
          change U :: (U :: σ.toList ++ [D]) ++ [D] = _; simp [List.append_assoc]
        · have hcnt : (d'.path.toList.take 1).count U = 1 := by rw [hplist]; simp
          rw [hcnt]
          cases hll : dL.labels with
          | nil => have hsemi := dL.length_labels; rw [hll, hL_eq] at hsemi; simp at hsemi
          | cons _ _ => simpa [d', hll] using hlab
    have hL_iff : ∀ k < dL.path.toList.length,
        d'.IsZeroFactorPos (k + 1) ↔ dL.IsZeroFactorPos k := by
      intro k hk; rw [isZeroFactorPos_def, isZeroFactorPos_def]
      have hcnt_eq : (d'.path.toList.take (k + 1 + 1)).count U =
          (dL.path.toList.take (k + 1)).count U + 1 := by
        rw [hplist, show (U :: dL.path.toList ++ [D]) ++ dR.path.toList =
            U :: (dL.path.toList ++ [D] ++ dR.path.toList) by simp [List.append_assoc],
          List.take_succ_cons, List.count_cons, List.append_assoc,
          List.take_append_of_le_length (by omega)]
        simp
      have hdrop_eq : ∀ n, k + n ≤ dL.path.toList.length →
          (d'.path.toList.drop (k + 1)).take n = (dL.path.toList.drop k).take n := fun n hn ↦ by
        rw [hplist, show (U :: dL.path.toList ++ [D]) ++ dR.path.toList =
            U :: (dL.path.toList ++ ([D] ++ dR.path.toList)) by simp [List.append_assoc],
          List.drop_succ_cons, list_take_drop_left hn]
      have hcnt_lt : ∀ σ : DyckWord, k + σ.toList.length + 4 ≤ dL.path.toList.length →
          (dL.path.toList.drop k).take (σ.toList.length + 4) = U :: U :: σ.toList ++ [D, D] →
          (dL.path.toList.take (k + 1)).count U < dL.labels.length := fun σ _ hfac ↦ by
        rw [dL.length_labels]
        have hrem : 1 ≤ (dL.path.toList.drop (k + 1)).count U := by
          have hd1 : dL.path.toList.drop (k + 1) = (dL.path.toList.drop k).tail := by
            rw [← List.drop_one, List.drop_drop, add_comm]
          have hd2 : dL.path.toList.drop k = (dL.path.toList.drop k).take (σ.toList.length + 4) ++
              dL.path.toList.drop (k + (σ.toList.length + 4)) := by
            rw [← List.drop_drop, List.take_append_drop]
          rw [hd1, hd2, hfac]; simp
        have htot : (dL.path.toList.take (k + 1)).count U +
            (dL.path.toList.drop (k + 1)).count U = dL.path.semilength := by
          rw [← List.count_append, List.take_append_drop]; rfl
        omega
      constructor
      · rintro ⟨σ, _, hfac, hlab⟩
        have hle : k + σ.toList.length + 4 ≤ dL.path.toList.length := by
          by_contra hgt
          have hge := (dyck_factor_height_ge (p := d'.path) (σ := σ) (i := k + 1) hfac
            (t := dL.path.toList.length + 2 - (k + 1)) (by omega)).1
          have hht_k : 1 ≤ (d'.path.toList.take (k + 1)).count U -
              (d'.path.toList.take (k + 1)).count D := by
            rw [hplist, show (U :: dL.path.toList ++ [D]) ++ dR.path.toList =
                U :: (dL.path.toList ++ ([D] ++ dR.path.toList)) by simp [List.append_assoc],
              List.take_succ_cons, List.count_cons, List.count_cons,
              List.take_append_of_le_length (by omega)]
            have := dL.path.count_D_le_count_U k; simp; omega
          have hht_end :
              (d'.path.toList.take (k + 1 + (dL.path.toList.length + 2 - (k + 1)))).count U =
              (d'.path.toList.take (k + 1 + (dL.path.toList.length + 2 - (k + 1)))).count D := by
            rw [show k + 1 + (dL.path.toList.length + 2 - (k + 1)) =
                (U :: dL.path.toList ++ [D]).length by omega,
              hplist, List.take_append_of_le_length (le_refl _),
              List.take_of_length_le (le_refl _)]
            exact dL.path.nest.count_U_eq_count_D
          omega
        have hfacL : (dL.path.toList.drop k).take (σ.toList.length + 4) =
            U :: U :: σ.toList ++ [D, D] := by rwa [hdrop_eq _ hle] at hfac
        refine ⟨σ, hle, hfacL, ?_⟩
        have hlt := hcnt_lt σ hle hfacL
        rw [hcnt_eq, labels_nestAdd, List.getD_cons_succ,
          list_getD_eq_getElem_any 1 _ _ (by simp; omega), List.getElem_append_left hlt,
          ← list_getD_eq_getElem_any 1 _ _ hlt] at hlab
        exact hlab
      · rintro ⟨σ, hle, hfac, hlab⟩
        have hlt := hcnt_lt σ hle hfac
        refine ⟨σ, by rw [hplist, List.length_append, hLlen]; omega, by rwa [hdrop_eq _ hle], ?_⟩
        rw [hcnt_eq, labels_nestAdd, List.getD_cons_succ,
          list_getD_eq_getElem_any 1 _ _ (by simp; omega), List.getElem_append_left hlt,
          ← list_getD_eq_getElem_any 1 _ _ hlt]
        exact hlab
    have hD_not : ¬ d'.IsZeroFactorPos (dL.path.toList.length + 1) := by
      rintro ⟨σ, _, hfac, _⟩
      have h0 := congrArg List.head? hfac
      have hdrop : (d'.path.toList.drop (dL.path.toList.length + 1)).take (σ.toList.length + 4) =
          (D :: dR.path.toList).take (σ.toList.length + 4) := by
        rw [hplist, show (U :: dL.path.toList ++ [D]) ++ dR.path.toList =
            U :: (dL.path.toList ++ D :: dR.path.toList) by simp [List.append_assoc],
          List.drop_succ_cons, List.drop_left]
      rw [hdrop] at h0; simp at h0
    have hR_iff : ∀ k < dR.path.toList.length,
        d'.IsZeroFactorPos (dL.path.toList.length + 2 + k) ↔ dR.IsZeroFactorPos k := by
      intro k _; rw [isZeroFactorPos_def, isZeroFactorPos_def]
      have hcnt : (d'.path.toList.take (dL.path.toList.length + 2 + k + 1)).count U =
          (dL.labels.length + (dR.path.toList.take (k + 1)).count U) + 1 := by
        rw [hplist, List.take_append, List.take_of_length_le (by omega),
          show dL.path.toList.length + 2 + k + 1 - (U :: dL.path.toList ++ [D]).length = k + 1 by
            rw [hLlen]; omega, List.count_append, dL.length_labels]
        simp [DyckWord.semilength]; omega
      have hlab_eq : d'.labels.getD ((d'.path.toList.take
          (dL.path.toList.length + 2 + k + 1)).count U) 1 =
          dR.labels.getD ((dR.path.toList.take (k + 1)).count U) 1 := by
        rw [hcnt, labels_nestAdd, List.getD_cons_succ]
        by_cases hlt : (dR.path.toList.take (k + 1)).count U < dR.labels.length
        · rw [list_getD_eq_getElem_any 1 _ _ (by simp; omega), List.getElem_append_right (by omega),
            list_getD_eq_getElem_any 1 _ _ hlt]
          simp
        · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]
      have hfac_eq : ∀ n, (d'.path.toList.drop (dL.path.toList.length + 2 + k)).take n =
          (dR.path.toList.drop k).take n := fun n ↦ by
        rw [hplist, list_take_drop_right (by omega),
          show dL.path.toList.length + 2 + k - (U :: dL.path.toList ++ [D]).length = k by
            rw [hLlen]; omega]
      constructor
      · rintro ⟨σ, hbd, hfac, hlab⟩
        exact ⟨σ, by rw [hplist, List.length_append, hLlen] at hbd; omega,
          by rwa [hfac_eq] at hfac, by rwa [hlab_eq] at hlab⟩
      · rintro ⟨σ, hle, hfac, hlab⟩
        exact ⟨σ, by rw [hplist, List.length_append, hLlen]; omega,
          by rwa [hfac_eq], by rwa [hlab_eq]⟩
    let S := (dL.zeroFactorPositions.image (· + 1)) ∪
        (dR.zeroFactorPositions.image (dL.path.toList.length + 2 + ·))
    have hdisj : Disjoint (dL.zeroFactorPositions.image (· + 1))
        (dR.zeroFactorPositions.image (dL.path.toList.length + 2 + ·)) := by
      rw [Finset.disjoint_left]; intro j hj₁ hj₂; rw [Finset.mem_image] at hj₁ hj₂
      obtain ⟨k₁, hk₁, rfl⟩ := hj₁; obtain ⟨_, _, h2⟩ := hj₂
      rw [zeroFactorPositions, Finset.mem_filter, Finset.mem_range] at hk₁; omega
    have hcardS : S.card = dL.zeroFactorPositions.card + dR.zeroFactorPositions.card := by
      rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (fun _ _ h ↦ by omega),
        Finset.card_image_of_injective _ (fun _ _ h ↦ by omega)]
    have hpart : d'.zeroFactorPositions =
        if IsPrimitiveDyck dL.path ∧ dL.labels.headD 1 = 0 then insert 0 S else S := by
      have hmemD : ∀ j, j ∈ d'.zeroFactorPositions ↔
          j < d'.path.toList.length ∧ d'.IsZeroFactorPos j := fun j ↦ by simp [zeroFactorPositions]
      have hmemS : ∀ j, j ∈ S ↔
          (∃ k, k < dL.path.toList.length ∧ dL.IsZeroFactorPos k ∧ k + 1 = j) ∨
          (∃ k, k < dR.path.toList.length ∧ dR.IsZeroFactorPos k ∧
            dL.path.toList.length + 2 + k = j) := fun j ↦ by
        simp only [S, zeroFactorPositions, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
          Finset.mem_range, and_assoc]
      have hsucc : ∀ m, (m + 1 ∈ d'.zeroFactorPositions) ↔ m + 1 ∈ S := fun m ↦ by
        rw [hmemD (m + 1), hmemS (m + 1)]; constructor
        · rintro ⟨hj, hfz⟩
          by_cases hlt : m < dL.path.toList.length
          · exact Or.inl ⟨m, hlt, (hL_iff m hlt).mp hfz, rfl⟩
          · by_cases heq : m = dL.path.toList.length
            · exact absurd (heq ▸ hfz) hD_not
            · have hk : m + 1 - (dL.path.toList.length + 2) < dR.path.toList.length := by
                rw [hplist, List.length_append, hLlen] at hj; omega
              refine Or.inr ⟨m + 1 - (dL.path.toList.length + 2), hk, (hR_iff _ hk).mp ?_, by omega⟩
              rwa [show dL.path.toList.length + 2 + (m + 1 - (dL.path.toList.length + 2)) = m + 1 by
                omega]
        · rintro (⟨k, hk, hfk, hk1⟩ | ⟨k, hk, hfk, hk1⟩)
          · have hkm : k = m := by omega
            subst hkm
            exact ⟨by rw [hplist, List.length_append, hLlen]; omega, (hL_iff k hk).mpr hfk⟩
          · rw [← hk1]
            exact ⟨by rw [hplist, List.length_append, hLlen]; omega, (hR_iff k hk).mpr hfk⟩
      ext j; split_ifs with hδ
      · cases j with
        | zero =>
          simp only [Finset.mem_insert, true_or, iff_true, hmemD 0]
          exact ⟨by rw [hplist, List.length_append, hLlen]; omega, h0_iff.mpr hδ⟩
        | succ m => simpa [Finset.mem_insert] using hsucc m
      · cases j with
        | zero =>
          rw [hmemD 0, hmemS 0]
          exact ⟨fun ⟨_, hfz⟩ ↦ absurd (h0_iff.mp hfz) hδ,
            fun h ↦ by rcases h with ⟨_, _, _, hk⟩ | ⟨_, _, _, hk⟩ <;> omega⟩
        | succ m => exact hsucc m
    rw [lv_nestAdd, ihL, ihR]
    change dL.zeroFactorPositions.card + dR.zeroFactorPositions.card + deltaLabel dL =
      d'.zeroFactorPositions.card
    rw [hpart, deltaLabel_def]
    split_ifs with hδ
    · rw [Finset.card_insert_of_notMem (by simp [S]), hcardS]
    · rw [hcardS, add_zero]

end ZeroFactorEquivalence

section BinaryTreeInterpretation

/-- Labeled plane binary tree $\mathcal{T}(\mathbf{a})$ associated with a sequence $\mathbf{a}$
via the rightmost-minimum decomposition. -/
def toLabeledTree (a : List ℕ) : BinaryTree ℕ :=
  if h : a = [] then .nil
  else
    let ρ := listMin a
    let k := rightmostMinIdx a
    let aL := (a.take k).map (· - ρ)
    let aR := (a.drop (k + 1)).map (· - (ρ + 1))
    .node ρ (toLabeledTree aL) (toLabeledTree aR)
termination_by a.length
decreasing_by
  · exact (split_at_rightmostMin h).1
  · exact (split_at_rightmostMin h).2.1

@[simp, grind =] lemma toLabeledTree_nil : toLabeledTree [] = .nil := by
  rw [toLabeledTree]; simp

/-- Recursive unfolding of `toLabeledTree` on a decomposed sequence. -/
lemma toLabeledTree_decomp (ρ : ℕ) (aL aR : List ℕ) :
    toLabeledTree (aL.map (ρ + ·) ++ ρ :: aR.map (ρ + 1 + ·)) =
      .node ρ (toLabeledTree aL) (toLabeledTree aR) := by
  let a := aL.map (ρ + ·) ++ ρ :: aR.map (ρ + 1 + ·)
  have ha : a ≠ [] := by simp [a]
  obtain ⟨hmin, _, hL, hR⟩ := rightmostMin_decomp_unique ρ aL aR
  conv_lhs => rw [toLabeledTree]
  rw [dite_eq_right_iff.mpr (fun h ↦ absurd h ha)]; dsimp only; rw [hL, hR, hmin]

/-- Preorder traversal of node labels of a labeled binary tree. -/
def preorderLabels : BinaryTree ℕ → List ℕ
  | .nil => []
  | .node ρ l r => ρ :: (preorderLabels l ++ preorderLabels r)

/-- Auxiliary inorder reconstruction accumulating right-edge depth `rdep` and path label sum `Λ`. -/
def inorderValuesAux (rdep acc : ℕ) : BinaryTree ℕ → List ℕ
  | .nil => []
  | .node ρ l r =>
      inorderValuesAux rdep (acc + ρ) l ++
      (rdep + (acc + ρ)) :: inorderValuesAux (rdep + 1) (acc + ρ) r

/-- Direct inorder recovery of the sequence from a labeled tree via
$a_i = \mathrm{rdep}(v_i) + \Lambda_T(v_i)$. -/
def inorderValues (t : BinaryTree ℕ) : List ℕ := inorderValuesAux 0 0 t

private lemma inorderValuesAux_shift (rdep acc : ℕ) (t : BinaryTree ℕ) :
    inorderValuesAux rdep acc t = (inorderValues t).map ((rdep + acc) + ·) := by
  induction t generalizing rdep acc with
  | nil => simp [inorderValues, inorderValuesAux]
  | node ρ l r ihl ihr =>
    simp only [inorderValues, inorderValuesAux, List.map_append, List.map_cons]
    rw [ihl rdep (acc + ρ), ihr (rdep + 1) (acc + ρ), ihl 0 (0 + ρ), ihr (0 + 1) (0 + ρ),
      List.map_map, List.map_map]
    refine congrArg₂ (· ++ ·) ?_ (congrArg₂ List.cons (by omega) ?_)
    · exact List.map_congr_left fun _ _ ↦ by dsimp; omega
    · exact List.map_congr_left fun _ _ ↦ by dsimp; omega

/-- Inorder recovery theorem: for every sequence `a`, reading
$\mathrm{rdep}(v_i) + \Lambda(v_i)$ in inorder on $\mathcal{T}(\mathbf{a})$ recovers `a`. -/
theorem inorderValues_toLabeledTree (a : List ℕ) :
    inorderValues (toLabeledTree a) = a := by
  induction a using listMinRec with
  | hnil => simp [inorderValues, inorderValuesAux]
  | hstep ρ aL aR ihL ihR =>
    rw [toLabeledTree_decomp]
    simp only [inorderValues, inorderValuesAux, zero_add]
    rw [inorderValuesAux_shift 0 ρ, inorderValuesAux_shift 1 ρ, ihL, ihR]
    simp only [zero_add]
    refine congrArg₂ (· ++ ·) rfl (congrArg (ρ :: ·) ?_)
    exact List.map_congr_left fun _ _ ↦ by omega

/-- Forgetting labels sends `toLabeledTree a` to `DyckWord.equivTree (phiFun a).path`. -/
theorem toLabeledTree_map_unit_eq_toTree (a : List ℕ) :
    (toLabeledTree a).map (fun _ ↦ ()) = DyckWord.equivTree (phiFun a).path := by
  have htree_nestAdd : ∀ pL pR : DyckWord,
      DyckWord.equivTree (pL.nest + pR) =
        BinaryTree.node () (DyckWord.equivTree pL) (DyckWord.equivTree pR) := by
    intro pL pR
    have h1 : (pL.nest + pR) =
        DyckWord.ofTree (BinaryTree.node () (DyckWord.equivTree pL) (DyckWord.equivTree pR)) := by
      simp [DyckWord.ofTree, DyckWord.equivTree_apply, DyckWord.ofTree_toTree]
    rw [h1, DyckWord.equivTree_apply, DyckWord.toTree_ofTree]
  induction a using listMinRec with
  | hnil =>
    simp only [toLabeledTree_nil, BinaryTree.map, phiFun_nil, LabeledDyckPath.path_empty]
    change BinaryTree.nil = DyckWord.toTree 0
    rw [DyckWord.toTree]; simp
  | hstep ρ aL aR ihL ihR =>
    rw [toLabeledTree_decomp, BinaryTree.map, phiFun_decomp, LabeledDyckPath.path_nestAdd,
      htree_nestAdd, ihL, ihR]

/-- Reading node labels of `toLabeledTree a` in preorder recovers `(phiFun a).labels`. -/
theorem preorderLabels_toLabeledTree (a : List ℕ) :
    preorderLabels (toLabeledTree a) = (phiFun a).labels := by
  induction a using listMinRec with
  | hnil => simp [preorderLabels, LabeledDyckPath.labels_empty]
  | hstep ρ aL aR ihL ihR =>
    rw [toLabeledTree_decomp, preorderLabels, phiFun_decomp, LabeledDyckPath.labels_nestAdd,
      ihL, ihR]

/-- Sum of all node labels $\sum_{v \in T} \lambda(v)$. -/
def treeLabelSum : BinaryTree ℕ → ℕ
  | .nil => 0
  | .node ρ l r => ρ + treeLabelSum l + treeLabelSum r

/-- Indicator equal to `1` on `.nil` and `0` on nonempty binary trees. -/
def treeIsNilVal : BinaryTree ℕ → ℕ
  | .nil => 1
  | .node _ _ _ => 0

/-- Number of nodes of `t` with no left child. -/
def treeNoLeftChildCount : BinaryTree ℕ → ℕ
  | .nil => 0
  | .node _ l r => treeIsNilVal l + treeNoLeftChildCount l + treeNoLeftChildCount r

/-- Number of nodes on the right spine $|\mathrm{Rspine}(T)|$. -/
def treeRightSpineCard : BinaryTree ℕ → ℕ
  | .nil => 0
  | .node _ _ r => 1 + treeRightSpineCard r

/-- Indicator equal to `1` iff the tree is rooted at `0` with no right child. -/
def treeLeftZeroNoRightVal : BinaryTree ℕ → ℕ
  | .node 0 _ .nil => 1
  | _ => 0

/-- Number of nodes whose left child `w` has no right child and satisfies $\lambda(w) = 0$. -/
def treeLevCount : BinaryTree ℕ → ℕ
  | .nil => 0
  | .node _ l r => treeLeftZeroNoRightVal l + treeLevCount l + treeLevCount r

/-- Tree formula for excess: $\mathrm{exc}(\mathbf{a}) = \sum_{v \in T} \lambda(v)$. -/
theorem seqExc_eq_treeLabelSum (a : List ℕ) :
    seqExc a = treeLabelSum (toLabeledTree a) := by
  induction a using listMinRec with
  | hnil => simp [treeLabelSum]
  | hstep ρ aL aR ihL ihR =>
    rw [seqExc_decomp, toLabeledTree_decomp, treeLabelSum, ihL, ihR]

/-- Tree formula for ascents:
$\mathrm{asc}(\mathbf{a}) = |\{v \in T : v\text{ has no left child}\}| - 1$. -/
theorem seqAsc_eq_treeNoLeftChildCount_sub_one (a : List ℕ) :
    seqAsc a = treeNoLeftChildCount (toLabeledTree a) - 1 := by
  have haux : ∀ b : List ℕ,
      treeNoLeftChildCount (toLabeledTree b) = seqAsc b + if b = [] then 0 else 1 := by
    intro b
    induction b using listMinRec with
    | hnil => simp [treeNoLeftChildCount]
    | hstep ρ aL aR ihL ihR =>
      have hne : aL.map (ρ + ·) ++ ρ :: aR.map (ρ + 1 + ·) ≠ [] := by simp
      rw [toLabeledTree_decomp, treeNoLeftChildCount, ihL, ihR, seqAsc_decomp,
        ite_eq_right_iff.mpr fun h ↦ absurd h hne]
      cases hL : toLabeledTree aL with
      | nil =>
        have haL : aL = [] := by
          have := inorderValues_toLabeledTree aL; rw [hL] at this; exact this.symm
        subst haL; simp only [treeIsNilVal]; split_ifs <;> omega
      | node _ _ _ =>
        have haL : aL ≠ [] := fun h0 ↦ by rw [h0, toLabeledTree_nil] at hL; cases hL
        simp only [treeIsNilVal]; split_ifs <;> first | omega | contradiction
  rw [haux]; split_ifs with h <;> simp [h]

/-- Tree formula for right-to-left minima:
$\mathrm{rlmin}(\mathbf{a}) = |\mathrm{Rspine}(T)|$. -/
theorem seqRlmin_eq_treeRightSpineCard (a : List ℕ) :
    seqRlmin a = treeRightSpineCard (toLabeledTree a) := by
  induction a using listMinRec with
  | hnil => simp [treeRightSpineCard]
  | hstep ρ aL aR _ ihR =>
    rw [seqRlmin_decomp, toLabeledTree_decomp, treeRightSpineCard, ihR]

/-- Tree formula for levels: $\mathrm{lev}(\mathbf{a})$ counts nodes whose left child `w` has no
right child and label `0`. -/
theorem seqLev_eq_treeLevCount (a : List ℕ) :
    seqLev a = treeLevCount (toLabeledTree a) := by
  have hmatch : ∀ b : List ℕ,
      treeLeftZeroNoRightVal (toLabeledTree b) =
        if b ≠ [] ∧ b.getLast? = some 0 then 1 else 0 := by
    intro b
    by_cases hb : b = []
    · subst hb; simp [treeLeftZeroNoRightVal]
    · obtain ⟨_, _, hdecomp⟩ := split_at_rightmostMin hb
      let ρ := listMin b
      let aL := (b.take (rightmostMinIdx b)).map (· - ρ)
      let aR := (b.drop (rightmostMinIdx b + 1)).map (· - (ρ + 1))
      have hb_eq : b = aL.map (ρ + ·) ++ ρ :: aR.map (ρ + 1 + ·) := hdecomp
      have htree : toLabeledTree b = .node ρ (toLabeledTree aL) (toLabeledTree aR) := by
        conv_lhs => rw [hb_eq]; exact toLabeledTree_decomp ρ aL aR
      have hRnil : toLabeledTree aR = .nil ↔ aR = [] := by
        refine ⟨fun h0 ↦ ?_, fun h0 ↦ by rw [h0, toLabeledTree_nil]⟩
        have := inorderValues_toLabeledTree aR; rw [h0] at this; exact this.symm
      have hiff : (ρ = 0 ∧ toLabeledTree aR = .nil) ↔ (b ≠ [] ∧ b.getLast? = some 0) := by
        rw [hRnil, and_iff_right hb]
        constructor
        · rintro ⟨hρ0, haR0⟩
          rw [hb_eq, haR0, List.map_nil, hρ0]; simp
        · intro hlast
          have hR0 : aR = [] := by
            by_contra hRne
            have hlast_R : b.getLast? = (aR.map (ρ + 1 + ·)).getLast? := by
              rw [hb_eq, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
                List.getLast?_cons_of_ne_nil (by simp [hRne])]
            rw [hlast_R] at hlast
            have hmem := List.mem_of_getLast? hlast
            rw [List.mem_map] at hmem; obtain ⟨_, _, h0⟩ := hmem; omega
          have hρ0 : ρ = 0 := by
            rw [hb_eq, hR0, List.map_nil] at hlast; simpa using hlast
          exact ⟨hρ0, hR0⟩
      rw [htree]
      cases hρ : ρ with
      | zero =>
        cases hR : toLabeledTree aR with
        | nil =>
          have htrue : b ≠ [] ∧ b.getLast? = some 0 := hiff.mp ⟨hρ, hR⟩
          simp [treeLeftZeroNoRightVal, htrue]
        | node _ _ _ =>
          have hfalse : ¬ (b ≠ [] ∧ b.getLast? = some 0) := fun h ↦ by
            have := (hiff.mpr h).2; rw [hR] at this; cases this
          simp [treeLeftZeroNoRightVal, hfalse]
      | succ _ =>
        have hfalse : ¬ (b ≠ [] ∧ b.getLast? = some 0) := fun h ↦ by
          have := (hiff.mpr h).1; omega
        simp [treeLeftZeroNoRightVal, hfalse]
  induction a using listMinRec with
  | hnil => simp [treeLevCount]
  | hstep ρ aL aR ihL ihR =>
    rw [seqLev_decomp, toLabeledTree_decomp, treeLevCount, hmatch aL, ihL, ihR]; omega

end BinaryTreeInterpretation

section Theorem32

private lemma list_getD_eq_getElem_nat :
    ∀ (l : List ℕ) (k : ℕ) (hk : k < l.length), l.getD k 0 = l[k]
  | _ :: _, 0, _ => rfl
  | _ :: t, k + 1, hk => list_getD_eq_getElem_nat t k (by simpa using hk)

private lemma list_headD_eq_getD_zero (l : List ℕ) : l.headD 0 = l.getD 0 0 := by
  cases l <;> rfl

/-- First-case height-to-sequence map ($h_m \ge 2$):
$\mathbf{a}(P) = (h_m - 2, h_{m-1} - 2, \ldots, h_1 - 2)$. -/
def polyToSeqGeTwo (P : FibonacciPolyomino) : List ℕ :=
  P.heights.reverse.map (· - 2)

/-- Definitional unfolding of `polyToSeqGeTwo`. -/
lemma polyToSeqGeTwo_def (P : FibonacciPolyomino) :
    polyToSeqGeTwo P = P.heights.reverse.map (· - 2) := rfl

/-- Second-case height-to-sequence map ($h_m = 1$):
$\mathbf{a}(P) = (h_{m-1} - 2, h_{m-2} - 2, \ldots, h_1 - 2)$. -/
def polyToSeqEqOne (P : FibonacciPolyomino) : List ℕ :=
  P.heights.dropLast.reverse.map (· - 2)

/-- Definitional unfolding of `polyToSeqEqOne`. -/
lemma polyToSeqEqOne_def (P : FibonacciPolyomino) :
    polyToSeqEqOne P = P.heights.dropLast.reverse.map (· - 2) := rfl

/-- Reversing a nonempty sequence and adding `2` yields a valid Fibonacci height sequence. -/
lemma isFibHeights_ofSeqGeTwo {a : List ℕ} (ha : a ≠ []) :
    IsFibHeights (a.reverse.map (· + 2)) := by
  rw [isFibHeights_iff]
  refine ⟨by simp [ha], fun i hi ↦ by simp, fun x hx ↦ ?_⟩
  rw [List.mem_map] at hx; obtain ⟨_, _, rfl⟩ := hx; omega

/-- Reversing a sequence, adding `2`, and appending `1` yields a valid Fibonacci height sequence. -/
lemma isFibHeights_ofSeqEqOne (a : List ℕ) :
    IsFibHeights (a.reverse.map (· + 2) ++ [1]) := by
  rw [isFibHeights_iff]
  refine ⟨by simp, fun i hi ↦ ?_, fun x hx ↦ ?_⟩
  · have hlt : i < (a.reverse.map (· + 2)).length := by simp at hi ⊢; omega
    rw [List.getElem_append_left hlt]; simp
  · rw [List.mem_append, List.mem_map, List.mem_singleton] at hx
    rcases hx with ⟨_, _, rfl⟩ | rfl <;> omega

private lemma sum_reverse_sub_diffs (h : List ℕ) (hh : ∀ i, i < h.length → 2 ≤ h.getD i 0) :
    ∑ j ∈ Finset.range (h.length - 1),
      ((h.reverse.map (· - 2)).getD (j + 1) 0 - (h.reverse.map (· - 2)).getD j 0 - 1) =
    ∑ i ∈ Finset.range (h.length - 1), (h.getD i 0 - h.getD (i + 1) 0 - 1) := by
  cases h with
  | nil => simp
  | cons x t =>
    simp only [List.length_cons, Nat.add_sub_cancel]
    rw [← Finset.sum_range_reflect (fun i ↦ (x :: t).getD i 0 - (x :: t).getD (i + 1) 0 - 1)]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hlen : ((x :: t).reverse.map (· - 2)).length = t.length + 1 := by simp
    rw [list_getD_eq_getElem_nat _ (j + 1) (by omega),
      list_getD_eq_getElem_nat _ j (by omega), List.getElem_map, List.getElem_map,
      List.getElem_reverse, List.getElem_reverse]
    simp only [List.length_cons, show t.length + 1 - 1 - (j + 1) = t.length - 1 - j by omega,
      show t.length + 1 - 1 - j = t.length - 1 - j + 1 by omega]
    rw [← list_getD_eq_getElem_nat (x :: t) (t.length - 1 - j) (by simp; omega),
      ← list_getD_eq_getElem_nat (x :: t) (t.length - 1 - j + 1) (by simp; omega)]
    have h1 := hh (t.length - 1 - j) (by simp; omega)
    have h2 := hh (t.length - 1 - j + 1) (by simp; omega)
    omega

/-- In Case 1 ($h_m \ge 2$), $\mathrm{exc}(\mathbf{a}(P)) + m + 1 = \mathrm{yper}(P)$. -/
lemma seqExc_polyToSeqGeTwo_add {P : FibonacciPolyomino}
    (hlast : 2 ≤ P.colHeight (P.numCols - 1)) :
    seqExc (polyToSeqGeTwo P) + P.numCols + 1 = P.yper := by
  have hm := P.one_le_numCols
  have hlen : P.heights.length = P.numCols := P.length_heights
  have hge2 : ∀ i, i < P.heights.length → 2 ≤ P.heights.getD i 0 := fun i hi ↦ by
    rw [list_getD_eq_getElem_nat _ _ hi, P.getElem_heights hi]
    by_cases heq : i = P.numCols - 1
    · rwa [heq]
    · exact P.two_le_colHeight (by omega)
  have hhead : (polyToSeqGeTwo P).headD 0 = P.colHeight (P.numCols - 1) - 2 := by
    rw [polyToSeqGeTwo_def, list_headD_eq_getD_zero,
      list_getD_eq_getElem_nat _ 0 (by simp [hlen]; omega), List.getElem_map,
      List.getElem_reverse, P.getElem_heights]
    simp [hlen]
  have hsum := sum_reverse_sub_diffs P.heights hge2
  have hsum_col : ∑ i ∈ Finset.range (P.numCols - 1),
      (P.heights.getD i 0 - P.heights.getD (i + 1) 0 - 1) =
      ∑ i ∈ Finset.range (P.numCols - 1), (P.colHeight i - P.colHeight (i + 1) - 1) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    rw [list_getD_eq_getElem_nat _ i (by omega), list_getD_eq_getElem_nat _ (i + 1) (by omega),
      P.getElem_heights, P.getElem_heights]
  rw [seqExc_def, hhead, polyToSeqGeTwo_def, List.length_map, List.length_reverse, hsum, hlen,
    hsum_col, P.yper_eq_heights]; omega

/-- In Case 2 ($h_m = 1$, $m \ge 2$), $\mathrm{exc}(\mathbf{a}(P)) + m = \mathrm{yper}(P)$. -/
lemma seqExc_polyToSeqEqOne_add {P : FibonacciPolyomino} (hm : 2 ≤ P.numCols)
    (hlast : P.colHeight (P.numCols - 1) = 1) :
    seqExc (polyToSeqEqOne P) + P.numCols = P.yper := by
  let h' := P.heights.dropLast
  have hlen : P.heights.length = P.numCols := P.length_heights
  have hlen' : h'.length = P.numCols - 1 := by simp [h', hlen]
  have hget' : ∀ i, i < P.numCols - 1 → h'.getD i 0 = P.colHeight i := fun i hi ↦ by
    rw [list_getD_eq_getElem_nat _ i (by omega)]
    simp only [h', List.getElem_dropLast]
    exact P.getElem_heights (by omega)
  have hge2 : ∀ i, i < h'.length → 2 ≤ h'.getD i 0 := fun i hi ↦ by
    rw [hget' i (by omega)]; exact P.two_le_colHeight (by omega)
  have hhead : (polyToSeqEqOne P).headD 0 = P.colHeight (P.numCols - 2) - 2 := by
    rw [polyToSeqEqOne_def, list_headD_eq_getD_zero,
      list_getD_eq_getElem_nat _ 0 (by simp [hlen]; omega), List.getElem_map,
      List.getElem_reverse]
    simp only [List.length_dropLast, hlen, Nat.sub_zero, List.getElem_dropLast]
    rw [P.getElem_heights (by omega), show P.numCols - 1 - 1 = P.numCols - 2 by omega]
  have hsum := sum_reverse_sub_diffs h' hge2
  have hsum_split : ∑ i ∈ Finset.range (P.numCols - 1),
      (P.colHeight i - P.colHeight (i + 1) - 1) =
      (∑ i ∈ Finset.range (P.numCols - 2), (P.colHeight i - P.colHeight (i + 1) - 1)) +
      (P.colHeight (P.numCols - 2) - 2) := by
    rw [show P.numCols - 1 = (P.numCols - 2) + 1 by omega, Finset.sum_range_succ,
      show P.numCols - 2 + 1 = P.numCols - 1 by omega, hlast]
    have := P.two_le_colHeight (k := P.numCols - 2) (by omega); omega
  have hsum_eq : ∑ i ∈ Finset.range (h'.length - 1), (h'.getD i 0 - h'.getD (i + 1) 0 - 1) =
      ∑ i ∈ Finset.range (P.numCols - 2), (P.colHeight i - P.colHeight (i + 1) - 1) := by
    rw [show h'.length - 1 = P.numCols - 2 by omega]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi; rw [hget' i (by omega), hget' (i + 1) (by omega)]
  have hpen : 2 ≤ P.colHeight (P.numCols - 2) := P.two_le_colHeight (by omega)
  rw [seqExc_def, hhead, polyToSeqEqOne_def, List.length_map, List.length_reverse]
  change (P.colHeight (P.numCols - 2) - 2) +
    (∑ j ∈ Finset.range (h'.length - 1),
      ((h'.reverse.map (· - 2)).getD (j + 1) 0 - (h'.reverse.map (· - 2)).getD j 0 - 1)) +
    P.numCols = P.yper
  rw [hsum, hsum_eq, P.yper_eq_heights, hsum_split, hlast]; omega

/-- Bijection (first case, $h_m \ge 2$) between Fibonacci polyominoes in $\mathcal{F}_{m, n}$
with last column height $\ge 2$ and $\mathcal{A}_{m, n - m - 1}$ (when $1 \le m$ and
$m + 1 \le n$). -/
def fibPolysLastGeTwoEquivSeqSetA {m n : ℕ} (hm : 1 ≤ m) (hmn : m + 1 ≤ n) :
    { P // P ∈ (fibPolysOfPerim m n).filter fun P ↦ 2 ≤ P.colHeight (m - 1) } ≃
      { a // a ∈ seqSetA m (n - m - 1) } where
  toFun P := ⟨polyToSeqGeTwo P.1, by
    have hmem := Finset.mem_filter.mp P.2
    have hper := mem_fibPolysOfPerim.mp hmem.1
    have hx : P.1.numCols = m := by rw [← P.1.xper_eq_numCols, hper.1]
    have hlast : 2 ≤ P.1.colHeight (P.1.numCols - 1) := by rw [hx]; exact hmem.2
    have hexc := seqExc_polyToSeqGeTwo_add hlast
    rw [mem_seqSetA]; refine ⟨?_, by omega⟩
    rw [polyToSeqGeTwo_def, List.length_map, List.length_reverse, P.1.length_heights, hx]⟩
  invFun a :=
    have ha := mem_seqSetA.mp a.2
    have hne : a.1 ≠ [] := fun h ↦ by simp [h] at ha; omega
    let h := a.1.reverse.map (· + 2)
    let hh := isFibHeights_ofSeqGeTwo hne
    let P := FibonacciPolyomino.ofHeights h hh
    ⟨P, by
      have hP_heights : P.heights = h := FibonacciPolyomino.heights_ofHeights h hh
      have hP_numCols : P.numCols = m := by
        rw [FibonacciPolyomino.numCols_ofHeights]; simp [h, ha.1]
      have hP_last : 2 ≤ P.colHeight (P.numCols - 1) := by
        rw [FibonacciPolyomino.colHeight_ofHeights_of_lt hh (by simp [ha.1, hP_numCols]; omega)]
        simp
      have hpoly : polyToSeqGeTwo P = a.1 := by
        rw [polyToSeqGeTwo_def, hP_heights]
        simp only [h, List.map_reverse, List.reverse_reverse, List.map_map]
        exact (List.map_congr_left fun _ _ ↦ by dsimp; omega).trans (List.map_id _)
      have hexc := seqExc_polyToSeqGeTwo_add hP_last
      rw [hpoly, ha.2, hP_numCols] at hexc
      rw [Finset.mem_filter, mem_fibPolysOfPerim]
      exact ⟨⟨by rw [P.xper_eq_numCols, hP_numCols], by omega⟩, by rwa [← hP_numCols]⟩⟩
  left_inv P := by
    apply Subtype.ext; dsimp only; apply FibonacciPolyomino.heights_injective
    rw [FibonacciPolyomino.heights_ofHeights, polyToSeqGeTwo_def]
    simp only [List.map_reverse, List.reverse_reverse, List.map_map]
    have hmem := Finset.mem_filter.mp P.2
    have hper := mem_fibPolysOfPerim.mp hmem.1
    have hx : P.1.numCols = m := by rw [← P.1.xper_eq_numCols, hper.1]
    have hge2 : ∀ x ∈ P.1.heights, 2 ≤ x := fun x hx' ↦ by
      rw [List.mem_iff_getElem] at hx'; obtain ⟨i, hi, rfl⟩ := hx'
      rw [P.1.getElem_heights hi]
      by_cases heq : i = P.1.numCols - 1
      · rw [heq, hx]; exact hmem.2
      · exact P.1.two_le_colHeight (by have := P.1.length_heights; omega)
    exact (List.map_congr_left fun x hx' ↦ by
      have := hge2 x hx'; dsimp; omega).trans (List.map_id _)
  right_inv a := by
    apply Subtype.ext; dsimp only
    rw [polyToSeqGeTwo_def, FibonacciPolyomino.heights_ofHeights]
    simp only [List.map_reverse, List.reverse_reverse, List.map_map]
    exact (List.map_congr_left fun _ _ ↦ by dsimp; omega).trans (List.map_id _)

/-- Bijection (first case, $h_m \ge 2$) with labeled Dyck paths $\mathcal{D}_{m, n - m - 1}$. -/
def fibPolysLastGeTwoEquivLabeledDyck {m n : ℕ} (hm : 1 ≤ m) (hmn : m + 1 ≤ n) :
    { P // P ∈ (fibPolysOfPerim m n).filter fun P ↦ 2 ≤ P.colHeight (m - 1) } ≃
      { d // d ∈ labeledDyckSetD m (n - m - 1) } :=
  (fibPolysLastGeTwoEquivSeqSetA hm hmn).trans (phiEquiv m (n - m - 1))

/-- Bijection (second case, $h_m = 1$) between Fibonacci polyominoes in $\mathcal{F}_{m, n}$
with last column height $= 1$ and $\mathcal{A}_{m - 1, n - m}$ (when $2 \le m$ and $m \le n$). -/
def fibPolysLastEqOneEquivSeqSetA {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    { P // P ∈ (fibPolysOfPerim m n).filter fun P ↦ P.colHeight (m - 1) = 1 } ≃
      { a // a ∈ seqSetA (m - 1) (n - m) } where
  toFun P := ⟨polyToSeqEqOne P.1, by
    have hmem := Finset.mem_filter.mp P.2
    have hper := mem_fibPolysOfPerim.mp hmem.1
    have hx : P.1.numCols = m := by rw [← P.1.xper_eq_numCols, hper.1]
    have hlast : P.1.colHeight (P.1.numCols - 1) = 1 := by rw [hx]; exact hmem.2
    have hexc := seqExc_polyToSeqEqOne_add (by omega) hlast
    rw [mem_seqSetA]; refine ⟨?_, by omega⟩
    rw [polyToSeqEqOne_def, List.length_map, List.length_reverse, List.length_dropLast,
      P.1.length_heights, hx]⟩
  invFun a :=
    have ha := mem_seqSetA.mp a.2
    let h := a.1.reverse.map (· + 2) ++ [1]
    let hh := isFibHeights_ofSeqEqOne a.1
    let P := FibonacciPolyomino.ofHeights h hh
    ⟨P, by
      have hP_heights : P.heights = h := FibonacciPolyomino.heights_ofHeights h hh
      have hP_numCols : P.numCols = m := by
        rw [FibonacciPolyomino.numCols_ofHeights]; simp [h, ha.1]; omega
      have hP_last : P.colHeight (P.numCols - 1) = 1 := by
        rw [FibonacciPolyomino.colHeight_ofHeights_of_lt hh (by simp [ha.1, hP_numCols]),
          List.getElem_append_right (by simp [ha.1, hP_numCols])]
        simp [ha.1, hP_numCols]
      have hpoly : polyToSeqEqOne P = a.1 := by
        rw [polyToSeqEqOne_def, hP_heights]
        simp only [h, List.dropLast_concat, List.map_reverse, List.reverse_reverse, List.map_map]
        exact (List.map_congr_left fun _ _ ↦ by dsimp; omega).trans (List.map_id _)
      have hexc := seqExc_polyToSeqEqOne_add (by omega) hP_last
      rw [hpoly, ha.2, hP_numCols] at hexc
      rw [Finset.mem_filter, mem_fibPolysOfPerim]
      exact ⟨⟨by rw [P.xper_eq_numCols, hP_numCols], by omega⟩, by rwa [← hP_numCols]⟩⟩
  left_inv P := by
    apply Subtype.ext; dsimp only; apply FibonacciPolyomino.heights_injective
    rw [FibonacciPolyomino.heights_ofHeights, polyToSeqEqOne_def]
    simp only [List.map_reverse, List.reverse_reverse, List.map_map]
    have hmem := Finset.mem_filter.mp P.2
    have hper := mem_fibPolysOfPerim.mp hmem.1
    have hx : P.1.numCols = m := by rw [← P.1.xper_eq_numCols, hper.1]
    have hge2 : ∀ x ∈ P.1.heights.dropLast, 2 ≤ x := fun x hx' ↦ by
      rw [List.mem_iff_getElem] at hx'; obtain ⟨i, hi, rfl⟩ := hx'
      rw [List.getElem_dropLast, P.1.getElem_heights]
      exact P.1.two_le_colHeight (by simp [P.1.length_heights] at hi; omega)
    have hdl : (P.1.heights.dropLast.map ((· + 2) ∘ (· - 2))) = P.1.heights.dropLast :=
      (List.map_congr_left fun x hx' ↦ by have := hge2 x hx'; dsimp; omega).trans (List.map_id _)
    rw [hdl]
    have hlast_eq : P.1.heights.getLast P.1.heights_ne_nil = 1 := by
      rw [List.getLast_eq_getElem, P.1.getElem_heights, P.1.length_heights, hx]; exact hmem.2
    simpa [hlast_eq] using List.dropLast_append_getLast P.1.heights_ne_nil
  right_inv a := by
    apply Subtype.ext; dsimp only
    rw [polyToSeqEqOne_def, FibonacciPolyomino.heights_ofHeights, List.dropLast_concat]
    simp only [List.map_reverse, List.reverse_reverse, List.map_map]
    exact (List.map_congr_left fun _ _ ↦ by dsimp; omega).trans (List.map_id _)

/-- Bijection (second case, $h_m = 1$) with labeled Dyck paths $\mathcal{D}_{m - 1, n - m}$. -/
def fibPolysLastEqOneEquivLabeledDyck {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    { P // P ∈ (fibPolysOfPerim m n).filter fun P ↦ P.colHeight (m - 1) = 1 } ≃
      { d // d ∈ labeledDyckSetD (m - 1) (n - m) } :=
  (fibPolysLastEqOneEquivSeqSetA hm hmn).trans (phiEquiv (m - 1) (n - m))

/-- First-case perimeter count: for $1 \le m$ and $2 \le n$, the number of Fibonacci polyominoes
in $\mathcal{F}_{m, n}$ whose last column has height $\ge 2$ equals
$C_m \binom{n - 2}{m - 1}$. -/
theorem card_fibPolysOfPerim_last_ge_two {m n : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n) :
    ((fibPolysOfPerim m n).filter fun P ↦ 2 ≤ P.colHeight (m - 1)).card =
      catalan m * (n - 2).choose (m - 1) := by
  by_cases hmn : m + 1 ≤ n
  · have hcard : ((fibPolysOfPerim m n).filter fun P ↦ 2 ≤ P.colHeight (m - 1)).card =
        (seqSetA m (n - m - 1)).card := by
      rw [← Fintype.card_coe, ← Fintype.card_coe]
      exact Fintype.card_congr (fibPolysLastGeTwoEquivSeqSetA hm hmn)
    rw [hcard, card_seqSetA hm, show n - m - 1 + m - 1 = n - 2 by omega]
  · have hchoose : (n - 2).choose (m - 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [hchoose, mul_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro P hP
    rw [Finset.mem_filter, mem_fibPolysOfPerim] at hP
    have hx : P.numCols = m := by rw [← P.xper_eq_numCols, hP.1.1]
    have hlast : 2 ≤ P.colHeight (P.numCols - 1) := by rw [hx]; exact hP.2
    have hexc := seqExc_polyToSeqGeTwo_add hlast; omega

/-- Second-case perimeter count: for $2 \le m$ and $2 \le n$, the number of Fibonacci polyominoes
in $\mathcal{F}_{m, n}$ whose last column has height $= 1$ equals
$C_{m - 1} \binom{n - 2}{m - 2}$. -/
theorem card_fibPolysOfPerim_last_eq_one {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    ((fibPolysOfPerim m n).filter fun P ↦ P.colHeight (m - 1) = 1).card =
      catalan (m - 1) * (n - 2).choose (m - 2) := by
  by_cases hmn : m ≤ n
  · have hcard : ((fibPolysOfPerim m n).filter fun P ↦ P.colHeight (m - 1) = 1).card =
        (seqSetA (m - 1) (n - m)).card := by
      rw [← Fintype.card_coe, ← Fintype.card_coe]
      exact Fintype.card_congr (fibPolysLastEqOneEquivSeqSetA hm hmn)
    rw [hcard, card_seqSetA (by omega), show n - m + (m - 1) - 1 = n - 2 by omega,
      show m - 1 - 1 = m - 2 by omega]
  · have hchoose : (n - 2).choose (m - 2) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [hchoose, mul_zero, fibPolysOfPerim_eq_empty_of_lt (by omega)]; simp

/-- For $m = 1$ and $n \ge 2$, no polyomino in $\mathcal{F}_{1, n}$ has last column height $1$. -/
lemma card_fibPolysOfPerim_one_last_eq_one {n : ℕ} (hn : 2 ≤ n) :
    ((fibPolysOfPerim 1 n).filter fun P ↦ P.colHeight 0 = 1).card = 0 := by
  rw [fibPolysOfPerim_one_left (by omega), Finset.filter_singleton]
  simp [FibonacciPolyomino.colHeight_zero_singleCol, show n ≠ 1 by omega]

/-- Perimeter enumeration formula via Catalan numbers: for all $m \ge 2$ and $n \ge 2$,
$|\mathcal{F}_{m, n}| = C_m \binom{n - 2}{m - 1} + C_{m - 1} \binom{n - 2}{m - 2}$. -/
theorem card_fibPolysOfPerim {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (fibPolysOfPerim m n).card =
      catalan m * (n - 2).choose (m - 1) + catalan (m - 1) * (n - 2).choose (m - 2) := by
  have hunion : fibPolysOfPerim m n =
      ((fibPolysOfPerim m n).filter fun P ↦ 2 ≤ P.colHeight (m - 1)) ∪
      ((fibPolysOfPerim m n).filter fun P ↦ P.colHeight (m - 1) = 1) := by
    ext P; simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hP
      have hper := mem_fibPolysOfPerim.mp hP
      have hx : P.numCols = m := by rw [← P.xper_eq_numCols, hper.1]
      have h1 : 1 ≤ P.colHeight (m - 1) := P.one_le_colHeight (by omega)
      rcases (show 2 ≤ P.colHeight (m - 1) ∨ P.colHeight (m - 1) = 1 by omega) with h | h
      exacts [Or.inl ⟨hP, h⟩, Or.inr ⟨hP, h⟩]
    · rintro (⟨hP, _⟩ | ⟨hP, _⟩) <;> exact hP
  have hdisj : Disjoint ((fibPolysOfPerim m n).filter fun P ↦ 2 ≤ P.colHeight (m - 1))
      ((fibPolysOfPerim m n).filter fun P ↦ P.colHeight (m - 1) = 1) := by
    rw [Finset.disjoint_left]; intro P h1 h2
    rw [Finset.mem_filter] at h1 h2; omega
  rw [hunion, Finset.card_union_of_disjoint hdisj,
    card_fibPolysOfPerim_last_ge_two (by omega) hn, card_fibPolysOfPerim_last_eq_one hm hn]

/-- Unified perimeter enumeration formula for all $m \ge 1$ and $n \ge 2$ (setting the second term
to `0` when `m = 1`):
$|\mathcal{F}_{m, n}| = C_m \binom{n - 2}{m - 1} +
  \text{if } m = 1 \text{ then } 0 \text{ else } C_{m - 1} \binom{n - 2}{m - 2}$. -/
theorem card_fibPolysOfPerim_of_one_le {m n : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n) :
    (fibPolysOfPerim m n).card =
      catalan m * (n - 2).choose (m - 1) +
        if m = 1 then 0 else catalan (m - 1) * (n - 2).choose (m - 2) := by
  by_cases hm1 : m = 1
  · subst hm1; rw [fibPolysOfPerim_one_left (by omega)]; simp [catalan_one]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm1]; exact card_fibPolysOfPerim (by omega) hn

/-- Diagonal perimeter enumeration formula: for every $n \ge 2$,
$p(n, n) = |\mathcal{F}_{n, n}| = C_{n - 1}$. -/
theorem card_fibPolysOfPerim_diag {n : ℕ} (hn : 2 ≤ n) :
    (fibPolysOfPerim n n).card = catalan (n - 1) := by
  rw [card_fibPolysOfPerim hn hn, Nat.choose_eq_zero_of_lt (by omega), Nat.choose_self]; simp

end Theorem32

section WorkedExamples

open DyckStep

private lemma dyckPeaks_nest (p : DyckWord) :
    dyckPeaks p.nest = dyckPeaks p + if p = 0 then 1 else 0 := by
  simpa using dyckPeaks_nest_add p 0

/-- Benchmark sequence $\mathbf{a} = (4, 2, 3, 1, 3, 1, 3, 3)$. -/
def ex3Seq : List ℕ := [4, 2, 3, 1, 3, 1, 3, 3]

private lemma phiFun_singleton_val (x : ℕ) :
    phiFun [x] = LabeledDyckPath.nestAdd x LabeledDyckPath.empty LabeledDyckPath.empty := by
  simpa using phiFun_decomp x [] []

/-- Explicit evaluation of `phiFun ex3Seq`:
$\pi = UUUUDDUDDUDDUUDD$ and $\lambda = (1, 0, 1, 2, 0, 1, 1, 0)$. -/
theorem phiFun_ex3Seq :
    let e := LabeledDyckPath.empty
    let n2 := LabeledDyckPath.nestAdd 2 e e
    let n0 := LabeledDyckPath.nestAdd 0 e e
    let n1L := LabeledDyckPath.nestAdd 1 n2 n0
    let n1R := LabeledDyckPath.nestAdd 1 e e
    let left0 := LabeledDyckPath.nestAdd 0 n1L n1R
    let right1 := LabeledDyckPath.nestAdd 1 (LabeledDyckPath.nestAdd 0 e e) e
    phiFun ex3Seq = LabeledDyckPath.nestAdd 1 left0 right1 := by
  have h1 : phiFun [2] = LabeledDyckPath.nestAdd 2 .empty .empty := phiFun_singleton_val 2
  have h2 : phiFun [0] = LabeledDyckPath.nestAdd 0 .empty .empty := phiFun_singleton_val 0
  have h3 : phiFun [1] = LabeledDyckPath.nestAdd 1 .empty .empty := phiFun_singleton_val 1
  have h4 : phiFun [3, 1, 2] =
      LabeledDyckPath.nestAdd 1 (phiFun [2]) (phiFun [0]) := by
    simpa using phiFun_decomp 1 [2] [0]
  have h5 : phiFun [3, 1, 2, 0, 2] =
      LabeledDyckPath.nestAdd 0 (phiFun [3, 1, 2]) (phiFun [1]) := by
    simpa using phiFun_decomp 0 [3, 1, 2] [1]
  have h6 : phiFun [1, 1] = LabeledDyckPath.nestAdd 1 (phiFun [0]) (phiFun []) := by
    simpa using phiFun_decomp 1 [0] []
  have h7 : phiFun ex3Seq =
      LabeledDyckPath.nestAdd 1 (phiFun [3, 1, 2, 0, 2]) (phiFun [1, 1]) := by
    simpa [ex3Seq] using phiFun_decomp 1 [3, 1, 2, 0, 2] [1, 1]
  rw [h7, h5, h4, h6, h1, h2, h3, phiFun_nil]

/-- Verification of all statistics and Dyck-path values for the worked example
$\mathbf{a} = (4, 2, 3, 1, 3, 1, 3, 3)$. -/
theorem ex3Seq_stats :
    seqExc ex3Seq = 6 ∧ seqAsc ex3Seq = 3 ∧ seqLev ex3Seq = 1 ∧ seqRlmin ex3Seq = 2 ∧
    (phiFun ex3Seq).labels = [1, 0, 1, 2, 0, 1, 1, 0] ∧
    (phiFun ex3Seq).path.toList = [U, U, U, U, D, D, U, D, D, U, D, D, U, U, D, D] ∧
    (phiFun ex3Seq).weight = 6 ∧
    dyckPeaks (phiFun ex3Seq).path = 4 ∧
    (phiFun ex3Seq).lv = 1 ∧
    dyckReturns (phiFun ex3Seq).path = 2 ∧
    (phiFun ex3Seq).labels.headD 0 = 1 := by
  have hphi := phiFun_ex3Seq
  have hlabels : (phiFun ex3Seq).labels = [1, 0, 1, 2, 0, 1, 1, 0] := by
    rw [hphi]; rfl
  have hpath : (phiFun ex3Seq).path.toList =
      [U, U, U, U, D, D, U, D, D, U, D, D, U, U, D, D] := by
    rw [hphi]; rfl
  have hwt : (phiFun ex3Seq).weight = 6 := by rw [LabeledDyckPath.weight_def, hlabels]; rfl
  have hexc : seqExc ex3Seq = 6 := by rw [← weight_phiFun, hwt]
  have hpk : dyckPeaks (phiFun ex3Seq).path = 4 := by
    rw [hphi]
    simp [LabeledDyckPath.path_nestAdd, dyckPeaks_nest_add, dyckPeaks_nest]
  have hasc : seqAsc ex3Seq = 3 := by rw [seqAsc_eq_dyckPeaks_sub_one, hpk]
  have hret : dyckReturns (phiFun ex3Seq).path = 2 := by
    rw [hphi]
    simp only [LabeledDyckPath.path_nestAdd, LabeledDyckPath.path_empty, dyckReturns_nest_add,
      dyckReturns_zero]
  have hrlmin : seqRlmin ex3Seq = 2 := by rw [seqRlmin_eq_dyckReturns_phiFun, hret]
  have hlv : (phiFun ex3Seq).lv = 1 := by
    rw [hphi]
    simp only [LabeledDyckPath.lv_nestAdd, LabeledDyckPath.lv_empty, deltaLabel_empty]
    simp [deltaLabel_def, isPrimitiveDyck_iff_outsidePart_eq_zero]
  have hlev : seqLev ex3Seq = 1 := by rw [seqLev_eq_lv_phiFun, hlv]
  have hhead : (phiFun ex3Seq).labels.headD 0 = 1 := by rw [hlabels]; rfl
  exact ⟨hexc, hasc, hlev, hrlmin, hlabels, hpath, hwt, hpk, hlv, hret, hhead⟩

/-- Explicit labeled binary tree for `ex3Seq`, together with all four tree statistics. -/
theorem toLabeledTree_ex3Seq_stats :
    let t := BinaryTree.node 1
      (.node 0 (.node 1 (.node 2 .nil .nil) (.node 0 .nil .nil)) (.node 1 .nil .nil))
      (.node 1 (.node 0 .nil .nil) .nil)
    toLabeledTree ex3Seq = t ∧
    inorderValues t = ex3Seq ∧
    preorderLabels t = [1, 0, 1, 2, 0, 1, 1, 0] ∧
    treeLabelSum t = 6 ∧
    treeNoLeftChildCount t = 4 ∧
    treeRightSpineCard t = 2 ∧
    treeLevCount t = 1 := by
  have ht : toLabeledTree ex3Seq = BinaryTree.node 1
      (.node 0 (.node 1 (.node 2 .nil .nil) (.node 0 .nil .nil)) (.node 1 .nil .nil))
      (.node 1 (.node 0 .nil .nil) .nil) := by
    have h1 : toLabeledTree [2] = .node 2 .nil .nil := by simpa using toLabeledTree_decomp 2 [] []
    have h2 : toLabeledTree [0] = .node 0 .nil .nil := by simpa using toLabeledTree_decomp 0 [] []
    have h3 : toLabeledTree [1] = .node 1 .nil .nil := by simpa using toLabeledTree_decomp 1 [] []
    have h4 : toLabeledTree [3, 1, 2] = .node 1 (toLabeledTree [2]) (toLabeledTree [0]) := by
      simpa using toLabeledTree_decomp 1 [2] [0]
    have h5 : toLabeledTree [3, 1, 2, 0, 2] =
        .node 0 (toLabeledTree [3, 1, 2]) (toLabeledTree [1]) := by
      simpa using toLabeledTree_decomp 0 [3, 1, 2] [1]
    have h6 : toLabeledTree [1, 1] = .node 1 (toLabeledTree [0]) (toLabeledTree []) := by
      simpa using toLabeledTree_decomp 1 [0] []
    have h7 : toLabeledTree ex3Seq =
        .node 1 (toLabeledTree [3, 1, 2, 0, 2]) (toLabeledTree [1, 1]) := by
      simpa [ex3Seq] using toLabeledTree_decomp 1 [3, 1, 2, 0, 2] [1, 1]
    rw [h7, h5, h4, h6, h1, h2, h3, toLabeledTree_nil]
  exact ⟨ht, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Labeled Dyck path of semilength `9` with labels `(3, 5, 2, 7, 4, 0, 6, 0, 0)`, weight `27`,
and `lv = 3`. -/
def fig3Dyck : LabeledDyckPath :=
  let e := LabeledDyckPath.empty
  let p0 := LabeledDyckPath.nestAdd 0 e e
  let p00 := LabeledDyckPath.nestAdd 0 p0 e
  let p6 := LabeledDyckPath.nestAdd 6 p00 e
  let p4 := LabeledDyckPath.nestAdd 4 p0 p6
  let p7 := LabeledDyckPath.nestAdd 7 e p4
  let p2 := LabeledDyckPath.nestAdd 2 p7 e
  let p5 := LabeledDyckPath.nestAdd 5 e p2
  LabeledDyckPath.nestAdd 3 e p5

/-- Verification of `fig3Dyck`: semilength `9`, labels `[3, 5, 2, 7, 4, 0, 6, 0, 0]`, weight `27`,
and `lv = 3`. -/
theorem fig3Dyck_check :
    fig3Dyck.path.semilength = 9 ∧
    fig3Dyck.labels = [3, 5, 2, 7, 4, 0, 6, 0, 0] ∧
    fig3Dyck.weight = 27 ∧
    fig3Dyck.lv = 3 := by
  refine ⟨by rfl, by rfl, by rfl, ?_⟩
  simp only [fig3Dyck, LabeledDyckPath.lv_nestAdd, LabeledDyckPath.lv_empty, deltaLabel_empty]
  simp [deltaLabel_def, isPrimitiveDyck_iff_outsidePart_eq_zero]

/-- Verification of the `(m, n) = (2, 5)` Fibonacci polyomino perimeter counts:
$p(2, 5) = 6 + 1 = 7$. -/
theorem card_fibPolysOfPerim_two_five :
    ((fibPolysOfPerim 2 5).filter fun P ↦ 2 ≤ P.colHeight 1).card = 6 ∧
    ((fibPolysOfPerim 2 5).filter fun P ↦ P.colHeight 1 = 1).card = 1 ∧
    (fibPolysOfPerim 2 5).card = 7 := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [catalan] using card_fibPolysOfPerim_last_ge_two (m := 2) (n := 5) (by omega) (by omega)
  · simpa [catalan] using card_fibPolysOfPerim_last_eq_one (m := 2) (n := 5) (by omega) (by omega)
  · simpa [catalan] using card_fibPolysOfPerim (m := 2) (n := 5) (by omega) (by omega)

end WorkedExamples

end Papers.arxiv_2609_30097
