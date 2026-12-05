module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaxin Guo, Tao Hu, Quanyu Tang, "The
   number of Laplacian eigenvalues of trees less than one", arXiv:2610.06899,
   https://arxiv.org/abs/2610.06899v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_06899.Defs
public import Papers.arxiv_2610_06899.Section3A_Base
import Papers.arxiv_2610_06899.Preliminaries
import Papers.arxiv_2610_06899.Section2_Spectral
import Papers.arxiv_2610_06899.Section3_Splits
import Papers.arxiv_2610_06899.Section4_Sufficiency

/-!
# Section 3.1 Lemmas, Corollary 3.8, and $d \equiv 2 \pmod 3$ Necessity (`arXiv:2610.06899v1`)

Formalization of the remaining Section 3.1 results and the $d \equiv 2 \pmod 3$ necessity proof of
Guo, Hu, and Tang, *"The number of Laplacian eigenvalues of trees less than one"*
(`arXiv:2610.06899v1`), under standard Lean axioms:

1. **Lemma 3.7, case (F2)**: `lapCountLtOne_forbiddenF2`.
2. **Lemma 3.7, case (F3)**: `lapCountLtOne_forbiddenF3`.
3. **Corollary 3.8 (`cor:d-one`)**: `isAdmissibleD1CaterpillarOverPath_of_eq`,
   `isClassOneExtremalTree_of_diam_mod_three_eq_one`.
4. **Necessity for $d \equiv 2 \pmod 3$ (Theorem 1.4 / Corollary 4.1)**:
   `exists_attachPendants_mod_three_eq_one_of_diam_mod_three_eq_two`,
   `isClassOneExtremalTree_of_diam_mod_three_eq_two`.
-/

public section

namespace Papers.arxiv_2610_06899

open SimpleGraph

/-! ### 1. Graph Isomorphisms for (F2) and (F3) Cuts -/

private def adjoinTwoLeavesCongr {m n : ℕ} (h : m = n) {p₁ p₂ : Fin m} {q₁ q₂ : Fin n}
    (h1 : p₁.val = q₁.val) (h2 : p₂.val = q₂.val) :
    ((pathGraph m).adjoinLeaf p₁).adjoinLeaf (some p₂) ≃g
      ((pathGraph n).adjoinLeaf q₁).adjoinLeaf (some q₂) where
  toEquiv := Equiv.optionCongr (Equiv.optionCongr (finCongr h))
  map_rel_iff' {x y} := by
    rcases x with _ | _ | i <;> rcases y with _ | _ | j
    all_goals simp only [Equiv.optionCongr_apply, Option.map_none, Option.map_some,
      SimpleGraph.attachLeaf_adj_none_none, SimpleGraph.attachLeaf_adj_none_some,
      SimpleGraph.attachLeaf_adj_some_none, SimpleGraph.attachLeaf_adj_some_some,
      Option.some.injEq, reduceCtorEq, pathGraph_adj, Fin.ext_iff, finCongr_apply, Fin.val_cast,
      h1, h2]

private def adjoinTwoLeavesSplitLeftRight {m n p₁ p₂ : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hp1 : p₁ < m) (hmp2 : m ≤ p₂) (hp2 : p₂ < m + n) :
    ((pathGraph (m + n)).adjoinLeaf ⟨p₁, by omega⟩).adjoinLeaf (some ⟨p₂, hp2⟩) ≃g
      bridgeJoin
        (attachPendants (pathGraph m) (fun i : Fin m ↦ if i.val = p₁ then 1 else 0))
        ((pathGraph n).adjoinLeaf ⟨p₂ - m, by omega⟩)
        (.inl ⟨m - 1, by omega⟩) (some ⟨0, by omega⟩) where
  toEquiv :=
    { toFun := fun
        | none => .inr none
        | some none => .inl (.inr ⟨⟨p₁, hp1⟩, ⟨0, by simp⟩⟩)
        | some (some i) => if hi : i.val < m then .inl (.inl ⟨i.val, hi⟩)
                           else .inr (some ⟨i.val - m, by omega⟩)
      invFun := fun
        | .inl (.inl i) => some (some ⟨i.val, by omega⟩)
        | .inl (.inr _) => some none
        | .inr none => none
        | .inr (some j) => some (some ⟨m + j.val, by omega⟩)
      left_inv := fun
        | none => rfl
        | some none => rfl
        | some (some i) => by
          by_cases hi : i.val < m
          · simp [hi]
          · simp only [hi, ↓reduceDIte, Option.some.injEq, Fin.ext_iff]; omega
      right_inv := fun
        | .inl (.inl i) => by simp [i.isLt]
        | .inl (.inr ⟨i, q⟩) => by
          have hi : i.val = p₁ := by
            by_contra hne; have := q.isLt; simp [hne] at this
          have hq : q.val = 0 := by have := q.isLt; simp [hi] at this; omega
          have hi' : i = ⟨p₁, hp1⟩ := Fin.ext hi
          subst hi'
          have hq' : q = ⟨0, by simp⟩ := Fin.ext hq
          subst hq'; rfl
        | .inr none => rfl
        | .inr (some j) => by
          have hnot : ¬ (m + j.val < m) := by omega
          simp only [hnot, ↓reduceDIte, Sum.inr.injEq, Option.some.injEq, Fin.ext_iff]; omega }
  map_rel_iff' {x y} := by
    rcases x with _ | _ | i <;> rcases y with _ | _ | j
    · simp
    · simp
    · by_cases hj : j.val < m
      · simp only [Equiv.coe_fn_mk, hj, ↓reduceDIte, bridgeJoin_adj_inr_inl,
          SimpleGraph.attachLeaf_adj_none_some, Option.some.injEq, reduceCtorEq, false_and,
          false_iff, Fin.ext_iff]; omega
      · simp only [Equiv.coe_fn_mk, hj, ↓reduceDIte, bridgeJoin_adj_inr_inr,
          SimpleGraph.attachLeaf_adj_none_some, Option.some.injEq, Fin.ext_iff]; omega
    · simp
    · simp
    · by_cases hj : j.val < m
      · simp only [Equiv.coe_fn_mk, hj, ↓reduceDIte, bridgeJoin_adj_inl_inl,
          attachPendants_adj_inr_inl, SimpleGraph.attachLeaf_adj_some_some,
          SimpleGraph.attachLeaf_adj_none_some, Fin.ext_iff]
      · simp only [Equiv.coe_fn_mk, hj, ↓reduceDIte, bridgeJoin_adj_inl_inr,
          SimpleGraph.attachLeaf_adj_some_some, SimpleGraph.attachLeaf_adj_none_some,
          reduceCtorEq, false_and, false_iff, Fin.ext_iff]; omega
    · by_cases hi : i.val < m
      · simp only [Equiv.coe_fn_mk, hi, ↓reduceDIte, bridgeJoin_adj_inl_inr,
          SimpleGraph.attachLeaf_adj_some_none, Option.some.injEq, reduceCtorEq, and_false,
          false_iff, Fin.ext_iff]; omega
      · simp only [Equiv.coe_fn_mk, hi, ↓reduceDIte, bridgeJoin_adj_inr_inr,
          SimpleGraph.attachLeaf_adj_some_none, Option.some.injEq, Fin.ext_iff]; omega
    · by_cases hi : i.val < m
      · simp only [Equiv.coe_fn_mk, hi, ↓reduceDIte, bridgeJoin_adj_inl_inl,
          attachPendants_adj_inl_inr, SimpleGraph.attachLeaf_adj_some_some,
          SimpleGraph.attachLeaf_adj_some_none, Fin.ext_iff]
      · simp only [Equiv.coe_fn_mk, hi, ↓reduceDIte, bridgeJoin_adj_inr_inl,
          SimpleGraph.attachLeaf_adj_some_some, SimpleGraph.attachLeaf_adj_some_none,
          reduceCtorEq, and_false, false_iff, Fin.ext_iff]; omega
    · by_cases hi : i.val < m <;> by_cases hj : j.val < m
      · simp only [Equiv.coe_fn_mk, hi, hj, ↓reduceDIte, bridgeJoin_adj_inl_inl,
          attachPendants_adj_inl_inl, SimpleGraph.attachLeaf_adj_some_some,
          pathGraph_adj]
      · simp only [Equiv.coe_fn_mk, hi, hj, ↓reduceDIte, bridgeJoin_adj_inl_inr,
          SimpleGraph.attachLeaf_adj_some_some, pathGraph_adj, Sum.inl.injEq, Option.some.injEq,
          Fin.ext_iff]; omega
      · simp only [Equiv.coe_fn_mk, hi, hj, ↓reduceDIte, bridgeJoin_adj_inr_inl,
          SimpleGraph.attachLeaf_adj_some_some, pathGraph_adj, Sum.inl.injEq, Option.some.injEq,
          Fin.ext_iff]; omega
      · simp only [Equiv.coe_fn_mk, hi, hj, ↓reduceDIte, bridgeJoin_adj_inr_inr,
          SimpleGraph.attachLeaf_adj_some_some, pathGraph_adj]; omega

private def adjoinTwoLeavesAdjacentSplit {m n : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n) :
    ((pathGraph (m + n)).adjoinLeaf ⟨m, by omega⟩).adjoinLeaf (some ⟨m + 1, by omega⟩) ≃g
      bridgeJoin (pathGraph m) ((pathGraph (n + 1)).adjoinLeaf ⟨2, by omega⟩)
        ⟨m - 1, by omega⟩ (some ⟨1, by omega⟩) where
  toEquiv :=
    { toFun := fun
        | none => .inr none
        | some none => .inr (some ⟨0, by omega⟩)
        | some (some i) => if hi : i.val < m then .inl ⟨i.val, hi⟩
                           else .inr (some ⟨i.val - m + 1, by omega⟩)
      invFun := fun
        | .inl i => some (some ⟨i.val, by omega⟩)
        | .inr none => none
        | .inr (some j) => if h0 : j.val = 0 then some none
                           else some (some ⟨m + (j.val - 1), by omega⟩)
      left_inv := fun
        | none => rfl
        | some none => by simp
        | some (some i) => by
          by_cases hi : i.val < m
          · simp [hi]
          · have h0 : i.val - m + 1 ≠ 0 := by omega
            simp only [hi, ↓reduceDIte, h0, Option.some.injEq, Fin.ext_iff]; omega
      right_inv := fun
        | .inl i => by simp [i.isLt]
        | .inr none => rfl
        | .inr (some j) => by
          by_cases h0 : j.val = 0
          · simp [h0, Fin.ext_iff]
          · have hnot : ¬ (m + (j.val - 1) < m) := by omega
            simp only [h0, ↓reduceDIte, hnot, Sum.inr.injEq, Option.some.injEq,
              Fin.ext_iff]; omega }
  map_rel_iff' {x y} := by
    rcases x with _ | _ | i <;> rcases y with _ | _ | j
    · simp
    · simp only [Equiv.coe_fn_mk, bridgeJoin_adj_inr_inr,
        SimpleGraph.attachLeaf_adj_none_some, reduceCtorEq, Fin.ext_iff]
    · by_cases hj : j.val < m
      · simp only [Equiv.coe_fn_mk, hj, ↓reduceDIte, bridgeJoin_adj_inr_inl,
          SimpleGraph.attachLeaf_adj_none_some, Option.some.injEq, reduceCtorEq, false_and,
          false_iff, Fin.ext_iff]; omega
      · simp only [Equiv.coe_fn_mk, hj, ↓reduceDIte, bridgeJoin_adj_inr_inr,
          SimpleGraph.attachLeaf_adj_none_some, Option.some.injEq, Fin.ext_iff]; omega
    · simp only [Equiv.coe_fn_mk, bridgeJoin_adj_inr_inr,
        SimpleGraph.attachLeaf_adj_some_none, reduceCtorEq, Fin.ext_iff]
    · simp
    · by_cases hj : j.val < m
      · simp only [Equiv.coe_fn_mk, hj, ↓reduceDIte, bridgeJoin_adj_inr_inl,
          SimpleGraph.attachLeaf_adj_some_some, SimpleGraph.attachLeaf_adj_none_some,
          Option.some.injEq, Fin.ext_iff]; omega
      · simp only [Equiv.coe_fn_mk, hj, ↓reduceDIte, bridgeJoin_adj_inr_inr,
          SimpleGraph.attachLeaf_adj_some_some, SimpleGraph.attachLeaf_adj_none_some,
          pathGraph_adj, Fin.ext_iff]; omega
    · by_cases hi : i.val < m
      · simp only [Equiv.coe_fn_mk, hi, ↓reduceDIte, bridgeJoin_adj_inl_inr,
          SimpleGraph.attachLeaf_adj_some_none, Option.some.injEq, reduceCtorEq, and_false,
          false_iff, Fin.ext_iff]; omega
      · simp only [Equiv.coe_fn_mk, hi, ↓reduceDIte, bridgeJoin_adj_inr_inr,
          SimpleGraph.attachLeaf_adj_some_none, Option.some.injEq, Fin.ext_iff]; omega
    · by_cases hi : i.val < m
      · simp only [Equiv.coe_fn_mk, hi, ↓reduceDIte, bridgeJoin_adj_inl_inr,
          SimpleGraph.attachLeaf_adj_some_some, SimpleGraph.attachLeaf_adj_some_none,
          Option.some.injEq, Fin.ext_iff]; omega
      · simp only [Equiv.coe_fn_mk, hi, ↓reduceDIte, bridgeJoin_adj_inr_inr,
          SimpleGraph.attachLeaf_adj_some_some, SimpleGraph.attachLeaf_adj_some_none,
          pathGraph_adj, Fin.ext_iff]; omega
    · by_cases hi : i.val < m <;> by_cases hj : j.val < m
      · simp only [Equiv.coe_fn_mk, hi, hj, ↓reduceDIte, bridgeJoin_adj_inl_inl,
          SimpleGraph.attachLeaf_adj_some_some, pathGraph_adj]
      · simp only [Equiv.coe_fn_mk, hi, hj, ↓reduceDIte, bridgeJoin_adj_inl_inr,
          SimpleGraph.attachLeaf_adj_some_some, pathGraph_adj, Option.some.injEq, Fin.ext_iff]
        omega
      · simp only [Equiv.coe_fn_mk, hi, hj, ↓reduceDIte, bridgeJoin_adj_inr_inl,
          SimpleGraph.attachLeaf_adj_some_some, pathGraph_adj, Option.some.injEq, Fin.ext_iff]
        omega
      · simp only [Equiv.coe_fn_mk, hi, hj, ↓reduceDIte, bridgeJoin_adj_inr_inr,
          SimpleGraph.attachLeaf_adj_some_some, pathGraph_adj]; omega

private def bridgeJoinPathTwoCongr {m n : ℕ} (h : m = n) {p : Fin m} {q : Fin n}
    (hpq : p.val = q.val) :
    bridgeJoin (pathGraph m) (pathGraph 2) p 0 ≃g bridgeJoin (pathGraph n) (pathGraph 2) q 0 where
  toEquiv := Equiv.sumCongr (finCongr h) (Equiv.refl (Fin 2))
  map_rel_iff' {x y} := by
    rcases x with i | a <;> rcases y with j | b
    · simp only [Equiv.sumCongr_apply, Sum.map_inl, bridgeJoin_adj_inl_inl,
        pathGraph_adj, finCongr_apply, Fin.val_cast]
    · simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.refl_apply,
        bridgeJoin_adj_inl_inr, Fin.ext_iff, finCongr_apply, Fin.val_cast, hpq]
    · simp only [Equiv.sumCongr_apply, Sum.map_inr, Sum.map_inl, Equiv.refl_apply,
        bridgeJoin_adj_inr_inl, Fin.ext_iff, finCongr_apply, Fin.val_cast, hpq]
    · simp only [Equiv.sumCongr_apply, Sum.map_inr, Equiv.refl_apply,
        bridgeJoin_adj_inr_inr]

private def bridgeJoinPathTwoSplitAtSucc {m n : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n) :
    bridgeJoin (pathGraph (m + n)) (pathGraph 2) ⟨m + 1, by omega⟩ 0 ≃g
      bridgeJoin (pathGraph m) ((pathGraph (n + 1)).adjoinLeaf ⟨2, by omega⟩)
        ⟨m - 1, by omega⟩ none where
  toEquiv :=
    { toFun := fun
        | .inl i => if hi : i.val < m then .inl ⟨i.val, hi⟩
                    else if h0 : i.val = m then .inr none
                    else .inr (some ⟨i.val - m + 1, by omega⟩)
        | .inr j => if j.val = 0 then .inr (some ⟨1, by omega⟩) else .inr (some ⟨0, by omega⟩)
      invFun := fun
        | .inl i => .inl ⟨i.val, by omega⟩
        | .inr none => .inl ⟨m, by omega⟩
        | .inr (some j) => if h0 : j.val = 0 then .inr 1
                           else if h1 : j.val = 1 then .inr 0
                           else .inl ⟨m + (j.val - 1), by omega⟩
      left_inv := fun
        | .inl i => by
          by_cases hi : i.val < m
          · simp [hi]
          · by_cases h0 : i.val = m
            · simp [h0, Fin.ext_iff]
            · have ha : i.val - m + 1 ≠ 0 := by omega
              have hb : i.val - m + 1 ≠ 1 := by omega
              simp only [hi, h0, ↓reduceDIte, ha, hb, Sum.inl.injEq, Fin.ext_iff]; omega
        | .inr j => by fin_cases j <;> simp
      right_inv := fun
        | .inl i => by simp [i.isLt]
        | .inr none => by simp
        | .inr (some j) => by
          by_cases h0 : j.val = 0
          · simp [h0, Fin.ext_iff]
          · by_cases h1 : j.val = 1
            · simp [h1, Fin.ext_iff]
            · have hnot1 : ¬ (m + (j.val - 1) < m) := by omega
              have hnot2 : m + (j.val - 1) ≠ m := by omega
              simp only [h0, h1, ↓reduceDIte, hnot1, hnot2, Sum.inr.injEq, Option.some.injEq,
                Fin.ext_iff]; omega }
  map_rel_iff' {x y} := by
    rcases x with i | a <;> rcases y with j | b
    · by_cases hi : i.val < m
      · by_cases hj : j.val < m
        · simp only [Equiv.coe_fn_mk, hi, hj, ↓reduceDIte, bridgeJoin_adj_inl_inl,
            pathGraph_adj]
        · by_cases hj0 : j.val = m
          · simp only [Equiv.coe_fn_mk, hi, hj, ↓reduceDIte]
            simp only [hj0, ↓reduceDIte, bridgeJoin_adj_inl_inr,
              bridgeJoin_adj_inl_inl, pathGraph_adj, Fin.ext_iff, and_true]; omega
          · simp only [Equiv.coe_fn_mk, hi, hj, hj0, ↓reduceDIte,
              bridgeJoin_adj_inl_inr, bridgeJoin_adj_inl_inl,
              pathGraph_adj, reduceCtorEq, and_false, false_iff]; omega
      · by_cases hi0 : i.val = m
        · by_cases hj : j.val < m
          · simp only [Equiv.coe_fn_mk, hi, hj, ↓reduceDIte]
            simp only [hi0, ↓reduceDIte, bridgeJoin_adj_inr_inl,
              bridgeJoin_adj_inl_inl, pathGraph_adj, Fin.ext_iff, true_and]; omega
          · by_cases hj0 : j.val = m
            · simp only [Equiv.coe_fn_mk, hi, hj, ↓reduceDIte]
              simp only [hi0, hj0, ↓reduceDIte, bridgeJoin_adj_inr_inr,
                SimpleGraph.attachLeaf_adj_none_none, bridgeJoin_adj_inl_inl,
                pathGraph_adj, false_iff]; omega
            · simp only [Equiv.coe_fn_mk, hi, hj, ↓reduceDIte]
              simp only [hi0, hj0, ↓reduceDIte, bridgeJoin_adj_inr_inr,
                SimpleGraph.attachLeaf_adj_none_some, bridgeJoin_adj_inl_inl,
                pathGraph_adj, Fin.ext_iff]; omega
        · by_cases hj : j.val < m
          · simp only [Equiv.coe_fn_mk, hi, hi0, hj, ↓reduceDIte,
              bridgeJoin_adj_inr_inl, bridgeJoin_adj_inl_inl,
              pathGraph_adj, reduceCtorEq, false_and, false_iff]; omega
          · by_cases hj0 : j.val = m
            · simp only [Equiv.coe_fn_mk, hi, hj, ↓reduceDIte]
              simp only [hi0, hj0, ↓reduceDIte, bridgeJoin_adj_inr_inr,
                SimpleGraph.attachLeaf_adj_some_none, bridgeJoin_adj_inl_inl,
                pathGraph_adj, Fin.ext_iff]; omega
            · simp only [Equiv.coe_fn_mk, hi, hi0, hj, hj0, ↓reduceDIte,
                bridgeJoin_adj_inr_inr, SimpleGraph.attachLeaf_adj_some_some,
                bridgeJoin_adj_inl_inl, pathGraph_adj]; omega
    · fin_cases b
      · by_cases hi : i.val < m
        · simp only [Equiv.coe_fn_mk, hi, ↓reduceDIte, Fin.val_zero, ↓reduceIte,
            bridgeJoin_adj_inl_inr, reduceCtorEq, and_false, false_iff, Fin.ext_iff,
            Fin.isValue]; omega
        · by_cases hi0 : i.val = m
          · simp only [Equiv.coe_fn_mk, hi, ↓reduceDIte]
            simp only [hi0, ↓reduceDIte, Fin.val_zero, ↓reduceIte,
              bridgeJoin_adj_inr_inr, SimpleGraph.attachLeaf_adj_none_some,
              bridgeJoin_adj_inl_inr, Fin.ext_iff, Fin.isValue]; omega
          · simp only [Equiv.coe_fn_mk, hi, hi0, ↓reduceDIte, Fin.val_zero, ↓reduceIte,
              bridgeJoin_adj_inr_inr, SimpleGraph.attachLeaf_adj_some_some,
              bridgeJoin_adj_inl_inr, pathGraph_adj, Fin.ext_iff, Fin.isValue,
              and_true]; omega
      · by_cases hi : i.val < m
        · simp only [Equiv.coe_fn_mk, hi, ↓reduceDIte, one_ne_zero, ↓reduceIte,
            bridgeJoin_adj_inl_inr, reduceCtorEq, and_false, false_iff, Fin.ext_iff,
            Fin.isValue]; omega
        · by_cases hi0 : i.val = m
          · simp only [Equiv.coe_fn_mk, hi, ↓reduceDIte]
            simp only [hi0, ↓reduceDIte, one_ne_zero, ↓reduceIte,
              bridgeJoin_adj_inr_inr, SimpleGraph.attachLeaf_adj_none_some,
              bridgeJoin_adj_inl_inr, Fin.ext_iff, Fin.isValue]; omega
          · simp only [Equiv.coe_fn_mk, hi, hi0, ↓reduceDIte, one_ne_zero, ↓reduceIte,
              bridgeJoin_adj_inr_inr, SimpleGraph.attachLeaf_adj_some_some,
              bridgeJoin_adj_inl_inr, pathGraph_adj, Fin.ext_iff, Fin.isValue]; omega
    · fin_cases a
      · by_cases hj : j.val < m
        · simp only [Equiv.coe_fn_mk, hj, ↓reduceDIte, Fin.val_zero, ↓reduceIte,
            bridgeJoin_adj_inr_inl, reduceCtorEq, false_and, false_iff, Fin.ext_iff,
            Fin.isValue]; omega
        · by_cases hj0 : j.val = m
          · simp only [Equiv.coe_fn_mk, hj, ↓reduceDIte]
            simp only [hj0, ↓reduceDIte, Fin.val_zero, ↓reduceIte,
              bridgeJoin_adj_inr_inr, SimpleGraph.attachLeaf_adj_some_none,
              bridgeJoin_adj_inr_inl, Fin.ext_iff, Fin.isValue]; omega
          · simp only [Equiv.coe_fn_mk, hj, hj0, ↓reduceDIte, Fin.val_zero, ↓reduceIte,
              bridgeJoin_adj_inr_inr, SimpleGraph.attachLeaf_adj_some_some,
              bridgeJoin_adj_inr_inl, pathGraph_adj, Fin.ext_iff, Fin.isValue,
              true_and]; omega
      · by_cases hj : j.val < m
        · simp only [Equiv.coe_fn_mk, hj, ↓reduceDIte, one_ne_zero, ↓reduceIte,
            bridgeJoin_adj_inr_inl, reduceCtorEq, false_and, false_iff, Fin.ext_iff,
            Fin.isValue]; omega
        · by_cases hj0 : j.val = m
          · simp only [Equiv.coe_fn_mk, hj, ↓reduceDIte]
            simp only [hj0, ↓reduceDIte, one_ne_zero, ↓reduceIte,
              bridgeJoin_adj_inr_inr, SimpleGraph.attachLeaf_adj_some_none,
              bridgeJoin_adj_inr_inl, Fin.ext_iff, Fin.isValue]; omega
          · simp only [Equiv.coe_fn_mk, hj, hj0, ↓reduceDIte, one_ne_zero, ↓reduceIte,
              bridgeJoin_adj_inr_inr, SimpleGraph.attachLeaf_adj_some_some,
              bridgeJoin_adj_inr_inl, pathGraph_adj, Fin.ext_iff, Fin.isValue]; omega
    · fin_cases a <;> fin_cases b <;>
        simp [bridgeJoin_adj_inr_inr, SimpleGraph.attachLeaf_adj_some_some,
          pathGraph_adj]

/-! ### 2. Lemma 3.7, Cases (F2) and (F3) -/

/-- **Lemma 3.7, case (F2)** (Section 3.1, lines 533–545):
For `1 ≤ a ≤ b ≤ k - 1`, $m_{T'}[0,1) = \lceil(d+1)/3\rceil + 1 = k + 2$ where $T'$ is `(F2)` of
diameter $d = 3k + 1$ with pendant leaves at $v_{3a}$ and $v_{3b + 1}$. -/
theorem lapCountLtOne_forbiddenF2 {k a b : ℕ} (ha1 : 1 ≤ a) (hab : a ≤ b) (hbk : b + 1 ≤ k)
    (ha : 3 * a < 3 * k + 2) (hb : 3 * b + 1 < 3 * k + 2) :
    lapCountLtOne (forbiddenF2 k a b ha hb) = ceilDivThree (3 * k + 1) + 1 := by
  change lapCountLtOne (((pathGraph (3 * k + 2)).adjoinLeaf ⟨3 * a, ha⟩).adjoinLeaf
    (some ⟨3 * b + 1, hb⟩)) = _
  rcases eq_or_lt_of_le hab with rfl | hlt
  · let m := 3 * a
    let n := 3 * (k - a) + 2
    have heq : 3 * k + 2 = m + n := by omega
    rw [Iso.lapCountLtOne_eq (adjoinTwoLeavesCongr heq
          (p₁ := ⟨3 * a, ha⟩) (p₂ := ⟨3 * a + 1, hb⟩)
          (q₁ := ⟨m, by omega⟩) (q₂ := ⟨m + 1, by omega⟩) rfl rfl),
      Iso.lapCountLtOne_eq (adjoinTwoLeavesAdjacentSplit (m := m) (n := n) (by omega) (by omega)),
      lapCountLtOne_bridgeJoin_of_isNonzero _ _ _ _
        (isNonzeroEigenvalueOneVertex_pathGraph_last (by omega) ⟨a, rfl⟩),
      lapCountLtOne_pathGraph,
      lapCountLtOne_adjoinLeaf_pathGraph_wrong_pos (d := n) (p := 2)
        (by dsimp [n]; omega) (by omega) (by dsimp [n]; omega) (by decide),
      ceilDivThree_def]
    omega
  · let m := 3 * a + 2
    let n := 3 * (k - a)
    let multL : Fin (3 * a + 2) → ℕ := fun i ↦ if i.val = 3 * a then 1 else 0
    have heq : 3 * k + 2 = m + n := by omega
    have hL_count : lapCountLtOne (attachPendants (pathGraph (3 * a + 2)) multL) =
        ceilDivThree (3 * a + 1) := by
      refine lapCountLtOne_attachPendants_pathGraph_eq_ceilDivThree
        (D := admissibleSetD1 a 1) (isMinDominatingSet_admissibleSetD1 le_rfl ha1) fun i hi ↦ ?_
      have hiv : i.val = 3 * a := by
        by_contra hne; exact hi (by simp [multL, hne])
      refine ⟨?_, by omega, by omega⟩
      rw [mem_admissibleSetD1]; right; omega
    have hL_nz : IsNonzeroEigenvalueOneVertex (attachPendants (pathGraph (3 * a + 2)) multL)
        (Sum.inl ⟨3 * a + 1, by omega⟩) :=
      isNonzeroEigenvalueOneVertex_attachPendants_last multL (p := ⟨3 * a, by omega⟩)
        (by simp [multL])
        (fun j hj ↦ by simp only [multL]; exact ite_eq_right_iff.mpr fun h ↦ by dsimp at hj; omega)
        (by dsimp; omega)
    have hR_count : lapCountLtOne ((pathGraph n).adjoinLeaf ⟨3 * b + 1 - m, by omega⟩) =
        n / 3 + 1 := by
      have hdn : n = (n - 1) + 1 := by omega
      have hiso : (pathGraph n).adjoinLeaf ⟨3 * b + 1 - m, by omega⟩ ≃g
          (pathGraph ((n - 1) + 1)).adjoinLeaf ⟨3 * b + 1 - m, by omega⟩ :=
        { toEquiv := Equiv.optionCongr (finCongr hdn)
          map_rel_iff' := fun {x y} ↦ by
            rcases x with _ | i <;> rcases y with _ | j
            · simp
            · simp only [Equiv.optionCongr_apply, Option.map_none, Option.map_some,
                SimpleGraph.attachLeaf_adj_none_some, Fin.ext_iff, finCongr_apply, Fin.val_cast]
            · simp only [Equiv.optionCongr_apply, Option.map_none, Option.map_some,
                SimpleGraph.attachLeaf_adj_some_none, Fin.ext_iff, finCongr_apply, Fin.val_cast]
            · simp only [Equiv.optionCongr_apply, Option.map_some,
                SimpleGraph.attachLeaf_adj_some_some, pathGraph_adj, finCongr_apply, Fin.val_cast] }
      rw [Iso.lapCountLtOne_eq hiso,
        lapCountLtOne_adjoinLeaf_pathGraph_wrong_pos (d := n - 1) (p := 3 * b + 1 - m)
          (by dsimp [n]; omega) (by dsimp [m]; omega) (by dsimp [m, n]; omega)
          (by dsimp [m]; omega)]
      omega
    rw [Iso.lapCountLtOne_eq (adjoinTwoLeavesCongr heq
          (p₁ := ⟨3 * a, ha⟩) (p₂ := ⟨3 * b + 1, hb⟩)
          (q₁ := ⟨3 * a, by omega⟩) (q₂ := ⟨3 * b + 1, by omega⟩) rfl rfl),
      Iso.lapCountLtOne_eq (adjoinTwoLeavesSplitLeftRight (m := 3 * a + 2) (n := n)
        (p₁ := 3 * a) (p₂ := 3 * b + 1) (by omega) (by omega) (by omega) (by omega) (by omega))]
    change lapCountLtOne (bridgeJoin (attachPendants (pathGraph (3 * a + 2)) multL)
      ((pathGraph n).adjoinLeaf ⟨3 * b + 1 - m, by omega⟩)
      (Sum.inl ⟨3 * a + 1, by omega⟩) (some ⟨0, by omega⟩)) = _
    rw [lapCountLtOne_bridgeJoin_of_isNonzero _ _ _ _ hL_nz,
      hL_count, hR_count, ceilDivThree_def, ceilDivThree_def]
    omega

/-- **Lemma 3.7, case (F3)** (Section 3.1, lines 547–552):
For `1 ≤ a ≤ k - 1`, $m_{T'}[0,1) = \lceil(d+1)/3\rceil + 1 = k + 2$ where $T'$ is `(F3)` of
diameter $d = 3k + 1$ with a length-2 pendant path attached at $v_{3a + 1}$. -/
theorem lapCountLtOne_forbiddenF3 {k a : ℕ} (ha1 : 1 ≤ a) (hak : a + 1 ≤ k)
    (ha : 3 * a + 1 < 3 * k + 2) :
    lapCountLtOne (forbiddenF3 k a ha) = ceilDivThree (3 * k + 1) + 1 := by
  let m := 3 * a
  let n := 3 * (k - a) + 2
  have heq : 3 * k + 2 = m + n := by omega
  change lapCountLtOne (bridgeJoin (pathGraph (3 * k + 2)) (pathGraph 2) ⟨3 * a + 1, ha⟩ 0) = _
  rw [Iso.lapCountLtOne_eq (bridgeJoinPathTwoCongr heq
        (p := ⟨3 * a + 1, ha⟩) (q := ⟨m + 1, by omega⟩) rfl),
    Iso.lapCountLtOne_eq (bridgeJoinPathTwoSplitAtSucc (m := m) (n := n) (by omega) (by omega)),
    lapCountLtOne_bridgeJoin_of_isNonzero _ _ _ _
      (isNonzeroEigenvalueOneVertex_pathGraph_last (by omega) ⟨a, rfl⟩),
    lapCountLtOne_pathGraph,
    lapCountLtOne_adjoinLeaf_pathGraph_wrong_pos (d := n) (p := 2)
      (by dsimp [n]; omega) (by omega) (by dsimp [n]; omega) (by decide),
    ceilDivThree_def]
  omega

/-! ### 3. Corollary 3.8 (`cor:d-one`) -/

/-- **Corollary 3.8 (caterpillar form, `cor:d-one`)**: If a finite tree $T$ of diameter
$d = 3k + 1$ ($k \ge 1$) has a diametral path $P$ with $\mathrm{dist}(w, P) \le 2$ for all $w$ and
$m_T[0,1) = \lceil(d+1)/3\rceil$, then $T$ is an admissible caterpillar over $P$. -/
theorem isAdmissibleD1CaterpillarOverPath_of_eq {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {k : ℕ} (hk : 1 ≤ k) {u v : V} {p : T.Walk u v}
    (hp : IsDiametralPath T p) (hd : T.diam = 3 * k + 1)
    (hdist2 : HasMaxDistFromPathTwo T p) (heq : lapCountLtOne T = ceilDivThree T.diam) :
    IsAdmissibleD1CaterpillarOverPath k T p := by
  rw [isAdmissibleD1CaterpillarOverPath_iff_not_containsForbiddenF hT hk hp hd hdist2]
  intro hforb
  simp only [containsForbiddenF_iff, containsSubtreeOverPath_iff] at hforb
  have hP_tree : (pathGraph (3 * k + 2)).IsTree := isTree_pathGraph.mpr (by omega)
  rcases hforb with
    ⟨a, ha1, hak, f, _⟩ | ⟨a, b, ha1, hab, hbk, f, _⟩ |
    ⟨a, ha1, hak, f, _⟩ | ⟨a, ha1, hak, f, _⟩
  · have hle : lapCountLtOne (forbiddenF1 k a (by omega)) ≤ lapCountLtOne T :=
      lapCountLtOne_le_of_embedding_isTree rfl
        (isTree_attachLeaf hP_tree ⟨3 * a - 1, by omega⟩) hT f
    rw [lapCountLtOne_forbiddenF1 ha1 hak (by omega), heq, hd] at hle; omega
  · have hle : lapCountLtOne (forbiddenF2 k a b (by omega) (by omega)) ≤ lapCountLtOne T :=
      lapCountLtOne_le_of_embedding_isTree rfl
        (isTree_attachLeaf (isTree_attachLeaf hP_tree ⟨3 * a, by omega⟩)
          (some ⟨3 * b + 1, by omega⟩)) hT f
    rw [lapCountLtOne_forbiddenF2 (k := k) ha1 hab (by omega) (by omega) (by omega),
      heq, hd] at hle; omega
  · have hle : lapCountLtOne (forbiddenF3 k a (by omega)) ≤ lapCountLtOne T :=
      lapCountLtOne_le_of_embedding_isTree rfl
        (bridgeJoin_isTree hP_tree (isTree_pathGraph.mpr (by decide))
          ⟨3 * a + 1, by omega⟩ 0) hT f
    rw [lapCountLtOne_forbiddenF3 (k := k) ha1 (by omega) (by omega), heq, hd] at hle; omega
  · have hle : lapCountLtOne (forbiddenF4 k a (by omega)) ≤ lapCountLtOne T :=
      lapCountLtOne_le_of_embedding_isTree rfl
        (bridgeJoin_isTree hP_tree (isTree_pathGraph.mpr (by decide))
          ⟨3 * a, by omega⟩ 0) hT f
    rw [lapCountLtOne_forbiddenF4 (k := k) ha1 (by omega) (by omega), heq, hd] at hle; omega

/-- **Corollary 3.8 (`cor:d-one`, Class (i) form)**: If a finite tree $T$ of diameter $d = 3k + 1$
($k \ge 1$) has a diametral path $P$ with $\mathrm{dist}(w, P) \le 2$ for all $w$ and
$m_T[0,1) = \lceil(d+1)/3\rceil$, then $T$ belongs to Class (i) (`IsClassOneExtremalTree T`). -/
theorem isClassOneExtremalTree_of_diam_mod_three_eq_one {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {k : ℕ} (hk : 1 ≤ k) {u v : V} {p : T.Walk u v}
    (hp : IsDiametralPath T p) (hd : T.diam = 3 * k + 1)
    (hdist2 : HasMaxDistFromPathTwo T p) (heq : lapCountLtOne T = ceilDivThree T.diam) :
    IsClassOneExtremalTree T :=
  isClassOneExtremalTree_of_isAdmissibleD1CaterpillarOverPath hd
    (isAdmissibleD1CaterpillarOverPath_of_eq hT hk hp hd hdist2 heq)

/-! ### 4. Necessity for $d \equiv 2 \pmod 3$ (Theorem 1.4 & Corollary 4.1) -/

private noncomputable def treeUniquePath {U : Type*} {T : SimpleGraph U}
    (hT : T.IsTree) (x y : U) : T.Walk x y :=
  (hT.existsUnique_path x y).choose

private lemma treeUniquePath_isPath {U : Type*} {T : SimpleGraph U}
    (hT : T.IsTree) (x y : U) : (treeUniquePath hT x y).IsPath :=
  (hT.existsUnique_path x y).choose_spec.1

private lemma treeUniquePath_eq_of_isPath {U : Type*} {T : SimpleGraph U}
    (hT : T.IsTree) {x y : U} {q : T.Walk x y} (hq : q.IsPath) :
    q = treeUniquePath hT x y :=
  (hT.existsUnique_path x y).choose_spec.2 q hq

private lemma treeUniquePath_length_eq_dist {U : Type*} {T : SimpleGraph U}
    (hT : T.IsTree) (x y : U) : (treeUniquePath hT x y).length = T.dist x y := by
  classical
  refine le_antisymm ?_ (SimpleGraph.dist_le _)
  obtain ⟨w, hw⟩ := (hT.connected x y).exists_walk_length_eq_dist
  rw [← treeUniquePath_eq_of_isPath hT w.bypass_isPath]
  exact (Walk.length_bypass_le_length w).trans_eq hw

private lemma dist_add_dist_eq_of_mem_treeUniquePath {U : Type*} {T : SimpleGraph U}
    (hT : T.IsTree) {x y z : U} (hz : z ∈ (treeUniquePath hT x y).support) :
    T.dist x z + T.dist z y = T.dist x y := by
  classical
  let q := treeUniquePath hT x y
  have hq : q.IsPath := treeUniquePath_isPath hT x y
  rw [← treeUniquePath_length_eq_dist hT x z, ← treeUniquePath_length_eq_dist hT z y,
    ← treeUniquePath_length_eq_dist hT x y,
    ← treeUniquePath_eq_of_isPath hT (hq.takeUntil hz),
    ← treeUniquePath_eq_of_isPath hT (hq.dropUntil hz),
    ← Walk.length_append, Walk.take_spec q hz]

private def treeEmbeddingOfHomInj' {U Z : Type*} {H : SimpleGraph Z} {T : SimpleGraph U}
    (hH : H.Connected) (hT : T.IsTree) (f : H →g T) (hf : Function.Injective f) : H ↪g T where
  toFun := f
  inj' := hf
  map_rel_iff' {x y} := by
    classical
    refine ⟨fun hadj ↦ ?_, f.map_rel⟩
    change T.Adj (f x) (f y) at hadj
    obtain ⟨w⟩ := hH x y; let q := w.toPath
    have hedge : (Walk.cons hadj (.nil : T.Walk (f y) (f y))).IsPath := by
      rw [Walk.isPath_def]; simp [hadj.ne]
    have heq : q.1.map f = Walk.cons hadj .nil := by
      rw [treeUniquePath_eq_of_isPath hT (q.2.map hf), treeUniquePath_eq_of_isPath hT hedge]
    have hlen : q.1.length = 1 := by simpa using congrArg Walk.length heq
    cases hq1 : q.1 with
    | nil => simp [hq1] at hlen
    | cons hxy q' => cases q' with | nil => exact hxy | cons _ _ => simp [hq1] at hlen

private lemma path_getVert_injective' {U : Type*} {T : SimpleGraph U} {u v : U} {d : ℕ}
    {p : T.Walk u v} (hp : p.IsPath) (hlen : p.length = d) :
    Function.Injective (fun i : Fin (d + 1) ↦ p.getVert i.val) := by
  intro i j hij
  have hi : i.val < p.support.length := by rw [Walk.length_support, hlen]; exact i.isLt
  have hj : j.val < p.support.length := by rw [Walk.length_support, hlen]; exact j.isLt
  have hget : p.support[i.val]'hi = p.support[j.val]'hj := by
    rw [← Walk.getVert_eq_support_getElem p (by omega),
      ← Walk.getVert_eq_support_getElem p (by omega)]; exact hij
  exact Fin.ext ((List.Nodup.getElem_inj_iff hp.support_nodup).mp hget)

private lemma mem_support_iff_exists_getVert' {U : Type*} {T : SimpleGraph U} {u v : U} {d : ℕ}
    {p : T.Walk u v} (hlen : p.length = d) (x : U) :
    x ∈ p.support ↔ ∃ i : Fin (d + 1), p.getVert i.val = x := by
  rw [List.mem_iff_getElem]
  exact ⟨fun ⟨n, hn, h⟩ ↦ ⟨⟨n, by rw [Walk.length_support, hlen] at hn; exact hn⟩,
           (Walk.getVert_eq_support_getElem p (by rw [Walk.length_support] at hn; omega)).trans h⟩,
         fun ⟨i, hi⟩ ↦ ⟨i.val, by rw [Walk.length_support, hlen]; exact i.isLt,
           (Walk.getVert_eq_support_getElem p (by omega)).symm.trans hi⟩⟩

private lemma path_adj_getVert_succ' {U : Type*} {T : SimpleGraph U} {u v : U} {d : ℕ}
    {p : T.Walk u v} (hlen : p.length = d) {i j : Fin (d + 1)}
    (hadj : (pathGraph (d + 1)).Adj i j) : T.Adj (p.getVert i.val) (p.getVert j.val) := by
  rw [pathGraph_adj] at hadj
  rcases hadj with h | h
  · rw [← h]; exact p.adj_getVert_succ (by omega)
  · rw [← h]; exact (p.adj_getVert_succ (by omega)).symm

private lemma path_dist_getVert' {U : Type*} {T : SimpleGraph U} {u v : U} {d : ℕ}
    (hT : T.IsTree) {p : T.Walk u v} (hp : p.IsPath) (hlen : p.length = d)
    {i j : Fin (d + 1)} (hij : i.val ≤ j.val) :
    T.dist (p.getVert i.val) (p.getVert j.val) = j.val - i.val := by
  classical
  have hdist0 : ∀ m : Fin (d + 1), T.dist u (p.getVert m.val) = m.val := fun m ↦ by
    have hm : p.getVert m.val ∈ p.support := (mem_support_iff_exists_getVert' hlen _).mpr ⟨m, rfl⟩
    have hlen_le := Walk.length_takeUntil_le_length p hm
    have hget : p.getVert (p.takeUntil (p.getVert m.val) hm).length = p.getVert m.val := by
      rw [← Walk.getVert_takeUntil hm (le_refl _), Walk.getVert_length]
    have hlen_eq : (p.takeUntil (p.getVert m.val) hm).length = m.val :=
      congrArg Fin.val (path_getVert_injective' hp hlen (a₁ := ⟨_, by omega⟩) (a₂ := m) hget)
    rw [← treeUniquePath_length_eq_dist hT, ← treeUniquePath_eq_of_isPath hT (hp.takeUntil hm),
      hlen_eq]
  have hj : p.getVert j.val ∈ p.support := (mem_support_iff_exists_getVert' hlen _).mpr ⟨j, rfl⟩
  have hmem_ij : p.getVert i.val ∈ (treeUniquePath hT u (p.getVert j.val)).support := by
    rw [← treeUniquePath_eq_of_isPath hT (hp.takeUntil hj)]
    have hlt : i.val ≤ (p.takeUntil (p.getVert j.val) hj).length := by
      rw [treeUniquePath_eq_of_isPath hT (hp.takeUntil hj), treeUniquePath_length_eq_dist hT,
        hdist0 j]
      exact hij
    rw [← Walk.getVert_takeUntil hj hlt]; exact Walk.getVert_mem_support _ _
  have hadd := dist_add_dist_eq_of_mem_treeUniquePath hT hmem_ij
  rw [hdist0 i, hdist0 j] at hadd; omega

private lemma exists_unique_projection_onto_path' {U : Type*} {T : SimpleGraph U}
    {u v : U} {d : ℕ} (hT : T.IsTree) {p : T.Walk u v} (hp : p.IsPath) (hlen : p.length = d)
    (w : U) :
    ∃ i₀ : Fin (d + 1),
      (∀ j : Fin (d + 1), T.dist (p.getVert j.val) w =
        T.dist (p.getVert j.val) (p.getVert i₀.val) + T.dist (p.getVert i₀.val) w) ∧
      (∀ z ∈ (treeUniquePath hT (p.getVert i₀.val) w).support,
        z ∈ p.support → z = p.getVert i₀.val) := by
  classical
  have hsub_p : ∀ i j : Fin (d + 1),
      ∀ x ∈ (treeUniquePath hT (p.getVert i.val) (p.getVert j.val)).support, x ∈ p.support := by
    intro i j x hx
    have hsub : ∀ {a : U} (ha : a ∈ p.support),
        ∀ z ∈ (treeUniquePath hT u a).support, z ∈ p.support :=
      fun ha z hz ↦ Walk.support_takeUntil_subset_support p ha
        (by rwa [treeUniquePath_eq_of_isPath hT (hp.takeUntil ha)])
    have hi := (mem_support_iff_exists_getVert' hlen _).mpr ⟨i, rfl⟩
    have hj := (mem_support_iff_exists_getVert' hlen _).mpr ⟨j, rfl⟩
    have hwalk := treeUniquePath_eq_of_isPath hT
      (((treeUniquePath hT u (p.getVert i.val)).reverse.append
        (treeUniquePath hT u (p.getVert j.val))).toPath.2)
    rw [← hwalk] at hx; have hx' := Walk.support_toPath_subset_support _ hx
    rw [Walk.support_append, List.mem_append] at hx'
    rcases hx' with hxa | hxb
    · rw [Walk.support_reverse, List.mem_reverse] at hxa; exact hsub hi x hxa
    · exact hsub hj x (List.mem_of_mem_tail hxb)
  obtain ⟨i₀, _, himin⟩ :=
    Finset.exists_min_image (Finset.univ : Finset (Fin (d + 1)))
      (fun i ↦ T.dist (p.getVert i.val) w) Finset.univ_nonempty
  have hinter : ∀ z ∈ (treeUniquePath hT (p.getVert i₀.val) w).support,
      z ∈ p.support → z = p.getVert i₀.val := fun z hz hzp ↦ by
    by_contra hne; obtain ⟨j, rfl⟩ := (mem_support_iff_exists_getVert' hlen z).mp hzp
    have hadd := dist_add_dist_eq_of_mem_treeUniquePath hT hz
    have h0 : T.dist (p.getVert i₀.val) (p.getVert j.val) ≠ 0 :=
      fun h ↦ hne ((hT.connected _ _).dist_eq_zero_iff.mp h).symm
    have := himin j (Finset.mem_univ j); omega
  refine ⟨i₀, fun j ↦ ?_, hinter⟩
  let q1 := treeUniquePath hT (p.getVert j.val) (p.getVert i₀.val)
  let q2 := treeUniquePath hT (p.getVert i₀.val) w
  have hpath : (q1.append q2).IsPath := by
    rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
    refine ⟨(treeUniquePath_isPath hT _ _).support_nodup,
      (treeUniquePath_isPath hT _ _).support_nodup.tail, fun a ha b hb hab ↦ ?_⟩
    subst hab
    have heq := hinter a (List.mem_of_mem_tail hb) (hsub_p j i₀ a ha)
    subst heq
    have hnodup := (treeUniquePath_isPath hT (p.getVert i₀.val) w).support_nodup
    have hcons : q2.support = p.getVert i₀.val :: q2.support.tail := by
      cases q2 <;> simp [Walk.support_cons, Walk.support_nil]
    rw [hcons, List.nodup_cons] at hnodup; exact hnodup.1 hb
  have hlen_eq := congrArg Walk.length (treeUniquePath_eq_of_isPath hT hpath)
  rw [Walk.length_append, treeUniquePath_length_eq_dist hT, treeUniquePath_length_eq_dist hT,
    treeUniquePath_length_eq_dist hT] at hlen_eq
  exact hlen_eq.symm

private lemma proj_eq_of_adj' {U : Type*} {T : SimpleGraph U} {u v : U} {d : ℕ}
    (hT : T.IsTree) {p : T.Walk u v} (hp : p.IsPath) (hlen : p.length = d)
    {w : U} (hwnot : w ∉ p.support) {i₀ j : Fin (d + 1)}
    (hdist : T.dist (p.getVert j.val) w =
      T.dist (p.getVert j.val) (p.getVert i₀.val) + T.dist (p.getVert i₀.val) w)
    (hadj : T.Adj (p.getVert j.val) w) : j = i₀ := by
  have hdj := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
  have h0 : T.dist (p.getVert i₀.val) w ≠ 0 := fun h ↦
    hwnot ((mem_support_iff_exists_getVert' hlen _).mpr ⟨i₀,
      (hT.connected _ _).dist_eq_zero_iff.mp h⟩)
  have hd0 : T.dist (p.getVert j.val) (p.getVert i₀.val) = 0 := by omega
  exact path_getVert_injective' hp hlen ((hT.connected _ _).dist_eq_zero_iff.mp hd0)

private lemma path_proj_bounds_of_dist' {U : Type*} [Finite U] {T : SimpleGraph U} (hT : T.IsTree)
    {u v : U} {d : ℕ} {p : T.Walk u v} (hp : p.IsPath) (hlen : p.length = d) (hdiam : T.diam = d)
    {w : U} {i₀ : Fin (d + 1)} (hdist_i₀ : ∀ j : Fin (d + 1),
      T.dist (p.getVert j.val) w =
        T.dist (p.getVert j.val) (p.getVert i₀.val) + T.dist (p.getVert i₀.val) w) :
    T.dist (p.getVert i₀.val) w ≤ i₀.val ∧ i₀.val + T.dist (p.getVert i₀.val) w ≤ d := by
  have : Nonempty U := hT.connected.nonempty
  have hle_diam : ∀ a b : U, T.dist a b ≤ d := fun a b ↦
    hdiam ▸ SimpleGraph.dist_le_diam (SimpleGraph.connected_iff_ediam_ne_top.mp hT.connected)
  have hd0 := hdist_i₀ ⟨0, by omega⟩; have hdd := hdist_i₀ ⟨d, by omega⟩
  have h0i := path_dist_getVert' hT hp hlen (i := ⟨0, by omega⟩) (j := i₀) (by dsimp; omega)
  have hid := path_dist_getVert' hT hp hlen (i := i₀) (j := ⟨d, by omega⟩) (by dsimp; omega)
  dsimp only at hd0 hdd h0i hid
  rw [h0i] at hd0; rw [T.dist_comm (u := p.getVert d) (v := p.getVert i₀.val), hid] at hdd
  have := hle_diam (p.getVert 0) w; have := hle_diam (p.getVert d) w; omega

private lemma emb_adjoinLeaf_of_adj {U : Type*} {T : SimpleGraph U} {u v : U} {d : ℕ}
    (hT : T.IsTree) {p : T.Walk u v} (hp : p.IsPath) (hlen : p.length = d)
    (i₀ : Fin (d + 1)) {w : U} (hw : w ∉ p.support) (hadj : T.Adj (p.getVert i₀.val) w) :
    Nonempty ((pathGraph (d + 1)).adjoinLeaf i₀ ↪g T) := by
  let g : (pathGraph (d + 1)).adjoinLeaf i₀ →g T :=
    { toFun := fun | none => w | some i => p.getVert i.val
      map_rel' := by
        intro x y hxy; rcases x with _ | i <;> rcases y with _ | j
        all_goals simp only [SimpleGraph.attachLeaf_adj_none_none,
          SimpleGraph.attachLeaf_adj_none_some, SimpleGraph.attachLeaf_adj_some_none,
          SimpleGraph.attachLeaf_adj_some_some] at hxy
        · subst hxy; exact hadj.symm
        · subst hxy; exact hadj
        · exact path_adj_getVert_succ' hlen hxy }
  have hinj : Function.Injective g := fun x y hxy ↦ by
    rcases x with _ | i <;> rcases y with _ | j
    · rfl
    · exact absurd ((mem_support_iff_exists_getVert' hlen _).mpr ⟨j, hxy.symm⟩) hw
    · exact absurd ((mem_support_iff_exists_getVert' hlen _).mpr ⟨i, hxy⟩) hw
    · exact congrArg some (path_getVert_injective' hp hlen hxy)
  exact ⟨treeEmbeddingOfHomInj'
    (isTree_attachLeaf (isTree_pathGraph.mpr (Nat.succ_ne_zero d)) i₀).connected hT g hinj⟩

private lemma emb_bridgeJoin_pathTwo_of_adj {U : Type*} {T : SimpleGraph U} {u v : U} {d : ℕ}
    (hT : T.IsTree) {p : T.Walk u v} (hp : p.IsPath) (hlen : p.length = d)
    (i₀ : Fin (d + 1)) {w₁ w₂ : U} (hw1 : w₁ ∉ p.support) (hw2 : w₂ ∉ p.support)
    (hwne : w₁ ≠ w₂) (hadj1 : T.Adj (p.getVert i₀.val) w₁) (hadj2 : T.Adj w₁ w₂) :
    Nonempty (bridgeJoin (pathGraph (d + 1)) (pathGraph 2) i₀ 0 ↪g T) := by
  let g : bridgeJoin (pathGraph (d + 1)) (pathGraph 2) i₀ 0 →g T :=
    { toFun := fun | .inl i => p.getVert i.val | .inr j => if j.val = 0 then w₁ else w₂
      map_rel' := by
        intro x y hxy; rcases x with i | j <;> rcases y with i' | j'
        · rw [bridgeJoin_adj_inl_inl] at hxy; exact path_adj_getVert_succ' hlen hxy
        · rw [bridgeJoin_adj_inl_inr] at hxy; rcases hxy with ⟨rfl, rfl⟩; exact hadj1
        · rw [bridgeJoin_adj_inr_inl] at hxy
          rcases hxy with ⟨rfl, rfl⟩; exact hadj1.symm
        · rw [bridgeJoin_adj_inr_inr] at hxy
          fin_cases j <;> fin_cases j'
          · exact absurd hxy (by simp)
          · exact hadj2
          · exact hadj2.symm
          · exact absurd hxy (by simp) }
  have hinj : Function.Injective g := fun x y hxy ↦ by
    rcases x with i | j <;> rcases y with i' | j'
    · exact congrArg Sum.inl (path_getVert_injective' hp hlen hxy)
    · fin_cases j'
      · exact absurd ((mem_support_iff_exists_getVert' hlen _).mpr ⟨i, hxy⟩) hw1
      · exact absurd ((mem_support_iff_exists_getVert' hlen _).mpr ⟨i, hxy⟩) hw2
    · fin_cases j
      · exact absurd ((mem_support_iff_exists_getVert' hlen _).mpr ⟨i', hxy.symm⟩) hw1
      · exact absurd ((mem_support_iff_exists_getVert' hlen _).mpr ⟨i', hxy.symm⟩) hw2
    · fin_cases j <;> fin_cases j'
      · rfl
      · exact absurd hxy hwne
      · exact absurd hxy.symm hwne
      · rfl
  exact ⟨treeEmbeddingOfHomInj' (bridgeJoin_isTree
    (isTree_pathGraph.mpr (Nat.succ_ne_zero d)) (isTree_pathGraph.mpr (by decide)) i₀ 0).connected
    hT g hinj⟩

private lemma no_adj_outside_path_of_dist1' {U : Type*} {T : SimpleGraph U}
    {u v : U} {d : ℕ} (hT : T.IsTree) {p : T.Walk u v} (hp : p.IsPath) (hlen : p.length = d)
    (hout : ∀ w : U, w ∉ p.support → ∃! i₀ : Fin (d + 1), T.Adj (p.getVert i₀.val) w)
    {a b : U} (ha : a ∉ p.support) (hb : b ∉ p.support) : ¬ T.Adj a b := by
  intro hadj
  obtain ⟨ia, hia, _⟩ := hout a ha; obtain ⟨ib, hib, _⟩ := hout b hb
  have hpa : (Walk.cons hia (Walk.cons hadj .nil)).IsPath := by
    rw [Walk.isPath_def]; simp only [Walk.support_cons, Walk.support_nil, List.nodup_cons,
      List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil,
      and_true]
    exact ⟨⟨hia.ne, fun h ↦ hb ((mem_support_iff_exists_getVert' hlen _).mpr ⟨ia, h⟩)⟩, hadj.ne⟩
  have hd_ab : T.dist (p.getVert ia.val) b = 2 := by
    rw [← treeUniquePath_length_eq_dist hT, ← treeUniquePath_eq_of_isPath hT hpa]; rfl
  obtain ⟨i₀, hdist_i₀, _⟩ := exists_unique_projection_onto_path' hT hp hlen b
  have hi0_eq : i₀ = ib := (proj_eq_of_adj' hT hp hlen hb (hdist_i₀ ib) hib).symm
  subst hi0_eq
  have h2 := hdist_i₀ ia; rw [hd_ab, SimpleGraph.dist_eq_one_iff_adj.mpr hib] at h2
  have hadj_ab' : T.Adj (p.getVert ia.val) (p.getVert i₀.val) :=
    SimpleGraph.dist_eq_one_iff_adj.mp (by omega)
  have hpb : (Walk.cons hadj_ab' (Walk.cons hib .nil)).IsPath := by
    rw [Walk.isPath_def]; simp only [Walk.support_cons, Walk.support_nil, List.nodup_cons,
      List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil,
      and_true]
    exact ⟨⟨hadj_ab'.ne, fun h ↦ hb ((mem_support_iff_exists_getVert' hlen _).mpr ⟨ia, h⟩)⟩, hib.ne⟩
  have heq : Walk.cons hia (Walk.cons hadj .nil) = Walk.cons hadj_ab' (Walk.cons hib .nil) := by
    rw [treeUniquePath_eq_of_isPath hT hpa, treeUniquePath_eq_of_isPath hT hpb]
  exact ha ((mem_support_iff_exists_getVert' hlen _).mpr ⟨i₀,
    (by simpa [Walk.snd] using congrArg Walk.snd heq : a = p.getVert i₀.val).symm⟩)

/-- **Necessity for $d \equiv 2 \pmod 3$ (Theorem 1.4 / Corollary 4.1, line 734)**:
If $T$ is a finite tree of diameter $d = 3k + 2$ with a diametral path $P$ satisfying
$\mathrm{dist}(w, P) \le 2$ for all $w$ and $m_T[0,1) = \lceil(d+1)/3\rceil$, then $T$ is a
caterpillar obtained from $P_{3k+3}$ by attaching pendant leaves only at vertices $v_i$ with
$i \equiv 1 \pmod 3$ and $1 \le i \le 3k + 1$. -/
theorem exists_attachPendants_mod_three_eq_one_of_diam_mod_three_eq_two {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {k : ℕ} {u v : V} {p : T.Walk u v}
    (hp : IsDiametralPath T p) (hd : T.diam = 3 * k + 2)
    (hdist2 : HasMaxDistFromPathTwo T p) (heq : lapCountLtOne T = ceilDivThree T.diam) :
    ∃ mult : Fin (3 * k + 3) → ℕ,
      (∀ i : Fin (3 * k + 3), mult i ≠ 0 →
        i.val % 3 = 1 ∧ 1 ≤ i.val ∧ i.val + 1 ≤ 3 * k + 2) ∧
      Nonempty (T ≃g attachPendants (pathGraph (3 * k + 3)) mult) := by
  classical
  have hp' := (isDiametralPath_iff T p).mp hp
  have hp_path := hp'.1; have hp_len : p.length = 3 * k + 2 := hp'.2.1.trans hd
  have hv_inj := path_getVert_injective' hp_path hp_len
  have hP_tree : (pathGraph (3 * k + 3)).IsTree := isTree_pathGraph.mpr (by omega)
  have hwrong_absurd : ∀ (i : Fin (3 * k + 3)) (w : V), w ∉ p.support →
      T.Adj (p.getVert i.val) w → 1 ≤ i.val → i.val + 1 ≤ 3 * k + 2 → i.val % 3 ≠ 1 → False :=
    fun i w hwnot hadj hi1 hid hmod ↦ by
      obtain ⟨f⟩ := emb_adjoinLeaf_of_adj hT hp_path hp_len i hwnot hadj
      have hle := lapCountLtOne_le_of_embedding_isTree rfl (isTree_attachLeaf hP_tree i) hT f
      have hwrong := lapCountLtOne_adjoinLeaf_pathGraph_wrong_pos (d := 3 * k + 2) (p := i.val)
        (by omega) hi1 hid hmod
      rw [show (⟨i.val, by omega⟩ : Fin (3 * k + 2 + 1)) = i from Fin.ext rfl] at hwrong
      rw [hwrong, heq, hd, ceilDivThree_def] at hle; omega
  have hout_dist1 : ∀ w : V, w ∉ p.support →
      ∃! i₀ : Fin (3 * k + 3), T.Adj (p.getVert i₀.val) w := by
    intro w hwnot
    obtain ⟨i₀, hdist_i₀, hinter⟩ := exists_unique_projection_onto_path' hT hp_path hp_len w
    have hdw_le2 : T.dist (p.getVert i₀.val) w ≤ 2 := by
      obtain ⟨x, hxp, hdx⟩ := (hasMaxDistFromPathTwo_iff T p).mp hdist2 w
      obtain ⟨j, rfl⟩ := (mem_support_iff_exists_getVert' hp_len x).mp hxp
      have := hdist_i₀ j; rw [T.dist_comm] at hdx; omega
    have hdw_pos : 1 ≤ T.dist (p.getVert i₀.val) w := by
      have h0 : T.dist (p.getVert i₀.val) w ≠ 0 := fun h ↦
        hwnot ((mem_support_iff_exists_getVert' hp_len _).mpr ⟨i₀,
          (hT.connected _ _).dist_eq_zero_iff.mp h⟩)
      omega
    have hdw_eq1 : T.dist (p.getVert i₀.val) w = 1 := by
      by_contra hne1; have hdw2 : T.dist (p.getVert i₀.val) w = 2 := by omega
      have hb := path_proj_bounds_of_dist' hT hp_path hp_len hd hdist_i₀
      let q := treeUniquePath hT (p.getVert i₀.val) w
      have hqlen : q.length = 2 := (treeUniquePath_length_eq_dist hT _ _).trans hdw2
      cases hq : q with
      | nil => simp [hq] at hqlen
      | cons hadj1 q1 => cases hq1 : q1 with
        | nil => simp [hq, hq1] at hqlen
        | cons hadj2 q2 => cases q2 with
          | nil =>
            rename_i w₁
            have hw1_notP : w₁ ∉ p.support := fun hw1P ↦
              hadj1.ne (hinter w₁ (by change w₁ ∈ q.support; rw [hq]; simp) hw1P).symm
            by_cases hmod1 : i₀.val % 3 = 1
            · let a := i₀.val / 3
              have ha_eq : (⟨3 * a + 1, by omega⟩ : Fin (3 * k + 3)) = i₀ :=
                Fin.ext (by dsimp [a]; omega)
              obtain ⟨f⟩ := emb_bridgeJoin_pathTwo_of_adj hT hp_path hp_len ⟨3 * a + 1, by omega⟩
                hw1_notP hwnot hadj2.ne (ha_eq.symm ▸ hadj1) hadj2
              have hle := lapCountLtOne_le_of_embedding_isTree rfl
                (bridgeJoin_isTree hP_tree (isTree_pathGraph.mpr (by decide))
                  ⟨3 * a + 1, by omega⟩ 0) hT f
              have hlow := ceilDivThree_add_one_le_lapCountLtOne_d2_attachPathTwo
                (k := k) (a := a) (by dsimp [a]; omega) (by dsimp [a]; omega) (by omega)
              rw [heq, hd] at hle; omega
            · exact hwrong_absurd i₀ w₁ hw1_notP hadj1 (by omega) (by omega) hmod1
          | cons _ _ => simp [hq, hq1] at hqlen
    exact ⟨i₀, SimpleGraph.dist_eq_one_iff_adj.mp hdw_eq1,
      fun j hadj ↦ proj_eq_of_adj' hT hp_path hp_len hwnot (hdist_i₀ j) hadj⟩
  let leafFinset (i : Fin (3 * k + 3)) : Finset V :=
    Finset.univ.filter fun w ↦ w ∉ p.support ∧ T.Adj (p.getVert i.val) w
  let mult : Fin (3 * k + 3) → ℕ := fun i ↦ (leafFinset i).card
  have hmult_supp : ∀ i : Fin (3 * k + 3), mult i ≠ 0 →
      i.val % 3 = 1 ∧ 1 ≤ i.val ∧ i.val + 1 ≤ 3 * k + 2 := fun i hne ↦ by
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
    obtain ⟨hwnot, hadj⟩ := (Finset.mem_filter.mp hw).2
    obtain ⟨i₀, hdist_i₀, _⟩ := exists_unique_projection_onto_path' hT hp_path hp_len w
    have hi0 : i₀ = i := (proj_eq_of_adj' hT hp_path hp_len hwnot (hdist_i₀ i) hadj).symm
    subst hi0
    have hb := path_proj_bounds_of_dist' hT hp_path hp_len hd hdist_i₀
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj] at hb
    refine ⟨?_, by omega, by omega⟩
    by_contra hmod
    exact hwrong_absurd i₀ w hwnot hadj (by omega) (by omega) hmod
  let leafEquiv (i : Fin (3 * k + 3)) : Fin (mult i) ≃ {w : V // w ∈ leafFinset i} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe (leafFinset i))).symm
  let toFun : (Fin (3 * k + 3) ⊕ Σ i : Fin (3 * k + 3), Fin (mult i)) → V
    | .inl i => p.getVert i.val
    | .inr ⟨i, m⟩ => (leafEquiv i m).1
  have htoFun_inj : Function.Injective toFun := fun x y hxy ↦ by
    cases x with
    | inl i => cases y with
      | inl _ => exact congrArg Sum.inl (hv_inj hxy)
      | inr q => rcases q with ⟨j, m⟩
                 exact absurd ((mem_support_iff_exists_getVert' hp_len _).mpr ⟨i, hxy⟩)
                   (Finset.mem_filter.mp (leafEquiv j m).2).2.1
    | inr q => rcases q with ⟨i, m⟩; cases y with
      | inl j => exact absurd ((mem_support_iff_exists_getVert' hp_len _).mpr ⟨j, hxy.symm⟩)
                   (Finset.mem_filter.mp (leafEquiv i m).2).2.1
      | inr q' => rcases q' with ⟨j, m'⟩
                  have h1 := (Finset.mem_filter.mp (leafEquiv i m).2).2
                  have h2 := (Finset.mem_filter.mp (leafEquiv j m').2).2
                  obtain ⟨_, _, huniq⟩ := hout_dist1 (leafEquiv i m).1 h1.1
                  have hij : i = j :=
                    (huniq i h1.2).trans (huniq j (by simpa [toFun, hxy] using h2.2)).symm
                  subst hij; have hm := (leafEquiv i).injective (Subtype.ext hxy); subst hm; rfl
  have htoFun_surj : Function.Surjective toFun := fun w ↦ by
    by_cases hwP : w ∈ p.support
    · obtain ⟨i, hi⟩ := (mem_support_iff_exists_getVert' hp_len w).mp hwP; exact ⟨.inl i, hi⟩
    · obtain ⟨i, hadj, _⟩ := hout_dist1 w hwP
      exact ⟨.inr ⟨i, (leafEquiv i).symm ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwP,
        hadj⟩⟩⟩, by simp [toFun]⟩
  let e : attachPendants (pathGraph (3 * k + 3)) mult ≃g T :=
    { Equiv.ofBijective toFun ⟨htoFun_inj, htoFun_surj⟩ with
      map_rel_iff' := by
        intro x y
        change T.Adj (toFun x) (toFun y) ↔ (attachPendants (pathGraph (3 * k + 3)) mult).Adj x y
        cases x with
        | inl i => cases y with
          | inl j =>
            rw [attachPendants_adj_inl_inl]
            refine ⟨fun hadj ↦ ?_, path_adj_getVert_succ' hp_len⟩
            have hdist := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
            by_cases hij : i.val ≤ j.val
            · have hd' := path_dist_getVert' hT hp_path hp_len hij
              rw [hdist] at hd'; rw [pathGraph_adj]; left; omega
            · have hd' := path_dist_getVert' hT hp_path hp_len (i := j) (j := i) (by omega)
              rw [T.dist_comm, hdist] at hd'; rw [pathGraph_adj]; right; omega
          | inr q =>
            rcases q with ⟨j, m⟩; rw [attachPendants_adj_inl_inr]
            have hmem := (Finset.mem_filter.mp (leafEquiv j m).2).2
            exact ⟨fun hadj ↦ by obtain ⟨_, _, huniq⟩ := hout_dist1 _ hmem.1
                                 exact (huniq i hadj).trans (huniq j hmem.2).symm,
                   fun h ↦ h ▸ hmem.2⟩
        | inr q => rcases q with ⟨i, m⟩; cases y with
          | inl j =>
            rw [attachPendants_adj_inr_inl]
            have hmem := (Finset.mem_filter.mp (leafEquiv i m).2).2
            exact ⟨fun hadj ↦ by obtain ⟨_, _, huniq⟩ := hout_dist1 _ hmem.1
                                 exact (huniq j hadj.symm).trans (huniq i hmem.2).symm,
                   fun h ↦ h ▸ hmem.2.symm⟩
          | inr q' =>
            rcases q' with ⟨j, m'⟩
            exact iff_of_false
              (no_adj_outside_path_of_dist1' hT hp_path hp_len hout_dist1
                (Finset.mem_filter.mp (leafEquiv i m).2).2.1
                (Finset.mem_filter.mp (leafEquiv j m').2).2.1)
              (attachPendants_adj_inr_inr _ _ _ _) }
  exact ⟨mult, hmult_supp, ⟨e.symm⟩⟩

/-- **Necessity for $d \equiv 2 \pmod 3$ (Class (i) form)**:
If $T$ is a finite tree of diameter $d = 3k + 2$ with a diametral path $P$ satisfying
$\mathrm{dist}(w, P) \le 2$ for all $w$ and $m_T[0,1) = \lceil(d+1)/3\rceil$, then $T$ belongs to
Class (i) (`IsClassOneExtremalTree T`). -/
theorem isClassOneExtremalTree_of_diam_mod_three_eq_two {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {k : ℕ} {u v : V} {p : T.Walk u v}
    (hp : IsDiametralPath T p) (hd : T.diam = 3 * k + 2)
    (hdist2 : HasMaxDistFromPathTwo T p) (heq : lapCountLtOne T = ceilDivThree T.diam) :
    IsClassOneExtremalTree T := by
  obtain ⟨mult, hmult, ⟨e⟩⟩ :=
    exists_attachPendants_mod_three_eq_one_of_diam_mod_three_eq_two hT hp hd hdist2 heq
  rw [isClassOneExtremalTree_def]
  let φ : Fin (T.diam + 1) ≃ Fin (3 * k + 3) := finCongr (by omega)
  let D : Finset (Fin (T.diam + 1)) := Finset.univ.filter fun i ↦ i.val % 3 = 1
  have hD_card : D.card = k + 1 := by
    refine (Finset.card_bij (fun (i : Fin (T.diam + 1)) (hi : i ∈ D) ↦
        (⟨i.val / 3, by have := (Finset.mem_filter.mp hi).2; omega⟩ : Fin (k + 1)))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a ha b hb hab ↦ by
        have ha1 := (Finset.mem_filter.mp ha).2
        have hb1 := (Finset.mem_filter.mp hb).2
        have hv : a.val / 3 = b.val / 3 := congrArg Fin.val hab
        exact Fin.ext (by omega))
      (fun m _ ↦ ⟨⟨3 * m.val + 1, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
        Fin.ext (by dsimp; omega)⟩)).trans (Finset.card_fin _)
  have hD_min : (pathGraph (T.diam + 1)).IsMinDominatingSet D := by
    rw [SimpleGraph.isMinDominatingSet_iff, SimpleGraph.isDominatingSet_iff]
    refine ⟨fun x hx ↦ ?_, ?_⟩
    · have hx1 : x.val % 3 ≠ 1 := fun h1 ↦
        hx (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h1⟩))
      by_cases hx0 : x.val % 3 = 0
      · refine ⟨⟨x.val + 1, by omega⟩,
          Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩), ?_⟩
        rw [pathGraph_adj]; left; rfl
      · refine ⟨⟨x.val - 1, by omega⟩,
          Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩), ?_⟩
        rw [pathGraph_adj]; right; dsimp; omega
    · rw [hD_card, dominationNumber_pathGraph_eq_ceilDivThree, hd, ceilDivThree_def]; omega
  let hpathIso : pathGraph (T.diam + 1) ≃g pathGraph (3 * k + 3) :=
    { toEquiv := φ, map_rel_iff' := by intro i j; simp [pathGraph_adj, φ] }
  refine ⟨D, fun i ↦ mult (φ i), hD_min, fun i hi ↦ ?_,
    ⟨e.trans (attachPendantsCongr hpathIso (fun _ ↦ rfl)).symm⟩⟩
  have hm := hmult (φ i) hi
  have hval : (φ i).val = i.val := rfl
  exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩, by omega, by omega⟩

end Papers.arxiv_2610_06899
