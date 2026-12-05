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
import Papers.arxiv_2610_06899.Preliminaries
import Papers.arxiv_2610_06899.Section2_Spectral
import Papers.arxiv_2610_06899.Section3A_Base

/-!
# Cut-Additivity and $T_6$ Spectral Splits for `arXiv:2610.06899v1`

Formalization of the cut-additivity and $T_6$-decomposition spectral bounds of Guo, Hu, and Tang,
*"The number of Laplacian eigenvalues of trees less than one"* (`arXiv:2610.06899v1`), under
standard Lean axioms:

1. **Lemma 3.7, case (F1)**: `lapCountLtOne_forbiddenF1`.
2. **Lemma 3.7, case (F4)**: `lapCountLtOne_forbiddenF4`.
3. **Lemma 3.10, case (C2)**: `lapCountLtOne_forbiddenC2`.
4. **Length-2 pendant path lower bound for $d = 3k + 2$**:
   `ceilDivThree_add_one_le_lapCountLtOne_d2_attachPathTwo`.
-/

public section

namespace Papers.arxiv_2610_06899

open SimpleGraph

/-! ### 1. Reusable Bridge-Join and Path-Splitting Isomorphisms -/

private def bridgeJoinSymm {U W : Type*} (G₁ : SimpleGraph U) (G₂ : SimpleGraph W)
    (v₁ : U) (v₂ : W) : bridgeJoin G₁ G₂ v₁ v₂ ≃g bridgeJoin G₂ G₁ v₂ v₁ where
  toEquiv := Equiv.sumComm U W
  map_rel_iff' {x y} := by
    rcases x with u | w <;> rcases y with u' | w'
    · simp [bridgeJoin_adj_inl_inl, bridgeJoin_adj_inr_inr]
    · simp [bridgeJoin_adj_inl_inr, bridgeJoin_adj_inr_inl]
    · simp [bridgeJoin_adj_inr_inl, bridgeJoin_adj_inl_inr, and_comm]
    · simp [bridgeJoin_adj_inr_inr, bridgeJoin_adj_inl_inl]

private lemma lapCountLtOne_bridgeJoin_of_isNonzero_right {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq W] (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) [DecidableRel G₂.Adj]
    (v₁ : V) (v₂ : W) (hv₂ : IsNonzeroEigenvalueOneVertex G₂ v₂) :
    lapCountLtOne (bridgeJoin G₁ G₂ v₁ v₂) = lapCountLtOne G₁ + lapCountLtOne G₂ := by
  rw [Iso.lapCountLtOne_eq (bridgeJoinSymm G₁ G₂ v₁ v₂),
    lapCountLtOne_bridgeJoin_of_isNonzero G₂ G₁ v₂ v₁ hv₂, add_comm]

private def adjoinLeafPathGraphCongr {m n : ℕ} (h : m = n) {p : Fin m} {q : Fin n}
    (hpq : p.val = q.val) :
    (pathGraph m).adjoinLeaf p ≃g (pathGraph n).adjoinLeaf q where
  toEquiv := Equiv.optionCongr (finCongr h)
  map_rel_iff' {x y} := by
    rcases x with _ | i <;> rcases y with _ | j
    · simp
    · simp only [Equiv.optionCongr_apply, Option.map_none, Option.map_some,
        SimpleGraph.attachLeaf_adj_none_some, Fin.ext_iff, finCongr_apply, Fin.val_cast, hpq]
    · simp only [Equiv.optionCongr_apply, Option.map_none, Option.map_some,
        SimpleGraph.attachLeaf_adj_some_none, Fin.ext_iff, finCongr_apply, Fin.val_cast, hpq]
    · simp only [Equiv.optionCongr_apply, Option.map_some,
        SimpleGraph.attachLeaf_adj_some_some, pathGraph_adj, finCongr_apply, Fin.val_cast]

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

private def adjoinLeafPathGraphSplitLeft {m n p : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hmp : m ≤ p) (hp : p < m + n) :
    (pathGraph (m + n)).adjoinLeaf ⟨p, hp⟩ ≃g
      bridgeJoin (pathGraph m) ((pathGraph n).adjoinLeaf ⟨p - m, by omega⟩)
        ⟨m - 1, by omega⟩ (some ⟨0, by omega⟩) where
  toEquiv :=
    { toFun := fun
        | none => .inr none
        | some i => if hi : i.val < m then .inl ⟨i.val, hi⟩
                    else .inr (some ⟨i.val - m, by omega⟩)
      invFun := fun
        | .inl i => some ⟨i.val, by omega⟩
        | .inr none => none
        | .inr (some j) => some ⟨m + j.val, by omega⟩
      left_inv := fun
        | none => rfl
        | some i => by
          by_cases hi : i.val < m
          · simp [hi]
          · simp only [hi, ↓reduceDIte, Option.some.injEq, Fin.ext_iff]; omega
      right_inv := fun
        | .inl i => by simp [i.isLt]
        | .inr none => rfl
        | .inr (some j) => by
          have hnot : ¬ (m + j.val < m) := by omega
          simp only [hnot, ↓reduceDIte, Sum.inr.injEq, Option.some.injEq, Fin.ext_iff]; omega }
  map_rel_iff' {x y} := by
    rcases x with _ | i <;> rcases y with _ | j
    · simp
    · by_cases hj : j.val < m
      · simp only [Equiv.coe_fn_mk, hj, ↓reduceDIte, bridgeJoin_adj_inr_inl,
          SimpleGraph.attachLeaf_adj_none_some, reduceCtorEq, false_and, false_iff, Fin.ext_iff]
        omega
      · simp only [Equiv.coe_fn_mk, hj, ↓reduceDIte, bridgeJoin_adj_inr_inr,
          SimpleGraph.attachLeaf_adj_none_some, Fin.ext_iff]; omega
    · by_cases hi : i.val < m
      · simp only [Equiv.coe_fn_mk, hi, ↓reduceDIte, bridgeJoin_adj_inl_inr,
          SimpleGraph.attachLeaf_adj_some_none, reduceCtorEq, and_false, false_iff, Fin.ext_iff]
        omega
      · simp only [Equiv.coe_fn_mk, hi, ↓reduceDIte, bridgeJoin_adj_inr_inr,
          SimpleGraph.attachLeaf_adj_some_none, Fin.ext_iff]; omega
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

private def adjoinLeafPathGraphSplitRight {n r p : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) (hp : p < n) :
    (pathGraph (n + r)).adjoinLeaf ⟨p, by omega⟩ ≃g
      bridgeJoin ((pathGraph n).adjoinLeaf ⟨p, hp⟩) (pathGraph r)
        (some ⟨n - 1, by omega⟩) ⟨0, by omega⟩ where
  toEquiv :=
    { toFun := fun
        | none => .inl none
        | some i => if hi : i.val < n then .inl (some ⟨i.val, hi⟩)
                    else .inr ⟨i.val - n, by omega⟩
      invFun := fun
        | .inl none => none
        | .inl (some i) => some ⟨i.val, by omega⟩
        | .inr j => some ⟨n + j.val, by omega⟩
      left_inv := fun
        | none => rfl
        | some i => by
          by_cases hi : i.val < n
          · simp [hi]
          · simp only [hi, ↓reduceDIte, Option.some.injEq, Fin.ext_iff]; omega
      right_inv := fun
        | .inl none => rfl
        | .inl (some i) => by simp [i.isLt]
        | .inr j => by
          have hnot : ¬ (n + j.val < n) := by omega
          simp only [hnot, ↓reduceDIte, Sum.inr.injEq, Fin.ext_iff]; omega }
  map_rel_iff' {x y} := by
    rcases x with _ | i <;> rcases y with _ | j
    · simp
    · by_cases hj : j.val < n
      · simp only [Equiv.coe_fn_mk, hj, ↓reduceDIte, bridgeJoin_adj_inl_inl,
          SimpleGraph.attachLeaf_adj_none_some, Fin.ext_iff]
      · simp only [Equiv.coe_fn_mk, hj, ↓reduceDIte, bridgeJoin_adj_inl_inr,
          SimpleGraph.attachLeaf_adj_none_some, reduceCtorEq, false_and, false_iff, Fin.ext_iff]
        omega
    · by_cases hi : i.val < n
      · simp only [Equiv.coe_fn_mk, hi, ↓reduceDIte, bridgeJoin_adj_inl_inl,
          SimpleGraph.attachLeaf_adj_some_none, Fin.ext_iff]
      · simp only [Equiv.coe_fn_mk, hi, ↓reduceDIte, bridgeJoin_adj_inr_inl,
          SimpleGraph.attachLeaf_adj_some_none, reduceCtorEq, and_false, false_iff, Fin.ext_iff]
        omega
    · by_cases hi : i.val < n <;> by_cases hj : j.val < n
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

private lemma treeT6_adj_iff : ∀ i j : Fin 6,
    treeT6.Adj i j ↔
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ (j = 0 ∨ j = 2)) ∨ (i = 2 ∧ (j = 1 ∨ j = 3 ∨ j = 5)) ∨
      (i = 3 ∧ (j = 2 ∨ j = 4)) ∨ (i = 4 ∧ j = 3) ∨ (i = 5 ∧ j = 2) := by
  decide

private def adjoinLeafPathFiveIsoTreeT6 :
    (pathGraph 5).adjoinLeaf ⟨2, by decide⟩ ≃g treeT6 where
  toEquiv :=
    { toFun := fun | none => 5 | some i => ⟨i.val, by omega⟩
      invFun := fun i ↦ if hi : i.val < 5 then some ⟨i.val, hi⟩ else none
      left_inv := fun | none => by decide | some i => by simp [i.isLt]
      right_inv := fun i ↦ by fin_cases i <;> decide }
  map_rel_iff' {x y} := by
    rcases x with _ | i <;> rcases y with _ | j
    · simp
    · fin_cases j <;> simp [treeT6_adj_iff, SimpleGraph.attachLeaf_adj_none_some]
    · fin_cases i <;> simp [treeT6_adj_iff, SimpleGraph.attachLeaf_adj_some_none]
    · fin_cases i <;> fin_cases j <;>
        simp [treeT6_adj_iff, SimpleGraph.attachLeaf_adj_some_some, pathGraph_adj]

private lemma lapCountLtOne_adjoinLeaf_pathGraph_three_mul (l r : ℕ) (hl : 3 ∣ l) (hr : 3 ∣ r) :
    lapCountLtOne ((pathGraph (l + 5 + r)).adjoinLeaf ⟨l + 2, by omega⟩) = l / 3 + 3 + r / 3 := by
  have hmid : lapCountLtOne ((pathGraph 5).adjoinLeaf ⟨2, by decide⟩) = 3 := by
    rw [Iso.lapCountLtOne_eq adjoinLeafPathFiveIsoTreeT6, lapCountLtOne_treeT6]
  have hright : lapCountLtOne ((pathGraph (5 + r)).adjoinLeaf ⟨2, by omega⟩) = 3 + r / 3 := by
    rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · simpa using hmid
    · rw [Iso.lapCountLtOne_eq (adjoinLeafPathGraphSplitRight (n := 5) (r := r) (p := 2)
        (by omega) hrpos (by omega)),
        lapCountLtOne_bridgeJoin_of_isNonzero_right _ _ _ _
          (isNonzeroEigenvalueOneVertex_pathGraph_zero hrpos hr),
        hmid, lapCountLtOne_pathGraph]
      obtain ⟨b, rfl⟩ := hr; omega
  rcases Nat.eq_zero_or_pos l with rfl | hlpos
  · rw [Iso.lapCountLtOne_eq (adjoinLeafPathGraphCongr (by omega : 0 + 5 + r = 5 + r)
      (p := ⟨0 + 2, by omega⟩) (q := ⟨2, by omega⟩) rfl), hright]
  · rw [Iso.lapCountLtOne_eq (adjoinLeafPathGraphCongr (by omega : l + 5 + r = l + (5 + r))
      (p := ⟨l + 2, by omega⟩) (q := ⟨l + 2, by omega⟩) rfl),
      Iso.lapCountLtOne_eq (adjoinLeafPathGraphSplitLeft (m := l) (n := 5 + r) (p := l + 2)
        hlpos (by omega) (by omega) (by omega)),
      lapCountLtOne_bridgeJoin_of_isNonzero _ _ _ _
        (isNonzeroEigenvalueOneVertex_pathGraph_last hlpos hl),
      lapCountLtOne_pathGraph,
      Iso.lapCountLtOne_eq (adjoinLeafPathGraphCongr rfl
        (p := ⟨l + 2 - l, by omega⟩) (q := ⟨2, by omega⟩) (by dsimp; omega)),
      hright]
    obtain ⟨a, rfl⟩ := hl; omega

/-! ### 2. Lemma 3.7, Case (F1) -/

/-- **Lemma 3.7, case (F1)** (Section 3.1, lines 522–531):
For `1 ≤ a ≤ k`, $m_{T'}[0,1) = \lceil(d+1)/3\rceil + 1 = k + 2$ where $T'$ is `(F1)` of diameter
$d = 3k + 1$ with leaf attached at $v_{3a - 1}$. -/
theorem lapCountLtOne_forbiddenF1 {k a : ℕ} (ha1 : 1 ≤ a) (hak : a ≤ k)
    (ha : 3 * a - 1 < 3 * k + 2) :
    lapCountLtOne (forbiddenF1 k a ha) = ceilDivThree (3 * k + 1) + 1 := by
  let l := 3 * (a - 1)
  let r := 3 * (k - a)
  have heq : 3 * k + 2 = l + 5 + r := by omega
  have hval : (⟨3 * a - 1, ha⟩ : Fin (3 * k + 2)).val =
      (⟨l + 2, by omega⟩ : Fin (l + 5 + r)).val := by dsimp [l]; omega
  rw [show forbiddenF1 k a ha = (pathGraph (3 * k + 2)).adjoinLeaf ⟨3 * a - 1, ha⟩ from rfl,
    Iso.lapCountLtOne_eq (adjoinLeafPathGraphCongr heq hval),
    lapCountLtOne_adjoinLeaf_pathGraph_three_mul l r ⟨a - 1, rfl⟩ ⟨k - a, rfl⟩,
    ceilDivThree_def]
  omega

/-! ### 3. Lemma 3.7, Case (F4) -/

private def bridgeJoinPathTwoSplitAtAttach {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    bridgeJoin (pathGraph (m + n)) (pathGraph 2) ⟨m, by omega⟩ 0 ≃g
      bridgeJoin (pathGraph m) (pathGraph (n + 2)) ⟨m - 1, by omega⟩ ⟨2, by omega⟩ where
  toEquiv :=
    { toFun := fun
        | .inl i => if hi : i.val < m then .inl ⟨i.val, hi⟩
                    else .inr ⟨i.val - m + 2, by omega⟩
        | .inr j => if j.val = 0 then .inr ⟨1, by omega⟩ else .inr ⟨0, by omega⟩
      invFun := fun
        | .inl i => .inl ⟨i.val, by omega⟩
        | .inr j => if h0 : j.val = 0 then .inr 1
                    else if h1 : j.val = 1 then .inr 0
                    else .inl ⟨m + (j.val - 2), by omega⟩
      left_inv := fun
        | .inl i => by
          by_cases hi : i.val < m
          · simp [hi]
          · have h0 : i.val - m + 2 ≠ 0 := by omega
            have h1 : i.val - m + 2 ≠ 1 := by omega
            simp only [hi, ↓reduceDIte, h0, h1, Sum.inl.injEq, Fin.ext_iff]; omega
        | .inr j => by fin_cases j <;> simp
      right_inv := fun
        | .inl i => by simp [i.isLt]
        | .inr j => by
          by_cases h0 : j.val = 0
          · simp [h0, Fin.ext_iff]
          · by_cases h1 : j.val = 1
            · simp [h1, Fin.ext_iff]
            · have hnot : ¬ (m + (j.val - 2) < m) := by omega
              simp only [h0, h1, ↓reduceDIte, hnot, Sum.inr.injEq, Fin.ext_iff]; omega }
  map_rel_iff' {x y} := by
    rcases x with i | a <;> rcases y with j | b
    · by_cases hi : i.val < m <;> by_cases hj : j.val < m
      · simp only [Equiv.coe_fn_mk, hi, hj, ↓reduceDIte, bridgeJoin_adj_inl_inl,
          pathGraph_adj]
      · simp only [Equiv.coe_fn_mk, hi, hj, ↓reduceDIte, bridgeJoin_adj_inl_inr,
          bridgeJoin_adj_inl_inl, pathGraph_adj, Fin.ext_iff]; omega
      · simp only [Equiv.coe_fn_mk, hi, hj, ↓reduceDIte, bridgeJoin_adj_inr_inl,
          bridgeJoin_adj_inl_inl, pathGraph_adj, Fin.ext_iff]; omega
      · simp only [Equiv.coe_fn_mk, hi, hj, ↓reduceDIte, bridgeJoin_adj_inr_inr,
          bridgeJoin_adj_inl_inl, pathGraph_adj]; omega
    · fin_cases b <;> by_cases hi : i.val < m
      · simp only [Equiv.coe_fn_mk, hi, ↓reduceDIte, bridgeJoin_adj_inl_inr,
          Fin.val_zero, ↓reduceIte, Fin.ext_iff, Fin.isValue, and_true]; omega
      · simp only [Equiv.coe_fn_mk, hi, ↓reduceDIte, bridgeJoin_adj_inr_inr,
          bridgeJoin_adj_inl_inr, Fin.val_zero, ↓reduceIte, pathGraph_adj,
          Fin.ext_iff, Fin.isValue, and_true]; omega
      · simp only [Equiv.coe_fn_mk, hi, ↓reduceDIte, bridgeJoin_adj_inl_inr,
          one_ne_zero, ↓reduceIte, Fin.ext_iff, Fin.isValue]; omega
      · simp only [Equiv.coe_fn_mk, hi, ↓reduceDIte, bridgeJoin_adj_inr_inr,
          bridgeJoin_adj_inl_inr, one_ne_zero, ↓reduceIte, pathGraph_adj,
          Fin.ext_iff, Fin.isValue]; omega
    · fin_cases a <;> by_cases hj : j.val < m
      · simp only [Equiv.coe_fn_mk, hj, ↓reduceDIte, bridgeJoin_adj_inr_inl,
          Fin.val_zero, ↓reduceIte, Fin.ext_iff, Fin.isValue]; omega
      · simp only [Equiv.coe_fn_mk, hj, ↓reduceDIte, bridgeJoin_adj_inr_inr,
          bridgeJoin_adj_inr_inl, Fin.val_zero, ↓reduceIte, pathGraph_adj,
          Fin.ext_iff, Fin.isValue, true_and]; omega
      · simp only [Equiv.coe_fn_mk, hj, ↓reduceDIte, bridgeJoin_adj_inr_inl,
          one_ne_zero, ↓reduceIte, Fin.ext_iff, Fin.isValue]; omega
      · simp only [Equiv.coe_fn_mk, hj, ↓reduceDIte, bridgeJoin_adj_inr_inr,
          bridgeJoin_adj_inr_inl, one_ne_zero, ↓reduceIte, pathGraph_adj,
          Fin.ext_iff, Fin.isValue]; omega
    · fin_cases a <;> fin_cases b <;>
        simp [bridgeJoin_adj_inr_inr, pathGraph_adj]

/-- **Lemma 3.7, case (F4)** (Section 3.1, lines 554–557):
For `1 ≤ a ≤ k - 1`, $m_{T'}[0,1) = \lceil(d+1)/3\rceil + 1 = k + 2$ where $T'$ is `(F4)` of
diameter $d = 3k + 1$ with a length-2 pendant path attached at $v_{3a}$. -/
theorem lapCountLtOne_forbiddenF4 {k a : ℕ} (ha1 : 1 ≤ a) (hak : a + 1 ≤ k)
    (ha : 3 * a < 3 * k + 2) :
    lapCountLtOne (forbiddenF4 k a ha) = ceilDivThree (3 * k + 1) + 1 := by
  let m := 3 * a
  let n := 3 * (k - a) + 2
  have heq : 3 * k + 2 = m + n := by omega
  have hval : (⟨3 * a, ha⟩ : Fin (3 * k + 2)).val = (⟨m, by omega⟩ : Fin (m + n)).val := rfl
  rw [show forbiddenF4 k a ha = bridgeJoin (pathGraph (3 * k + 2)) (pathGraph 2) ⟨3 * a, ha⟩ 0
        from rfl,
    Iso.lapCountLtOne_eq (bridgeJoinPathTwoCongr heq hval),
    Iso.lapCountLtOne_eq (bridgeJoinPathTwoSplitAtAttach (m := m) (n := n) (by omega) (by omega)),
    lapCountLtOne_bridgeJoin_of_isNonzero _ _ _ _
      (isNonzeroEigenvalueOneVertex_pathGraph_last (by omega) ⟨a, rfl⟩),
    lapCountLtOne_pathGraph, lapCountLtOne_pathGraph, ceilDivThree_def]
  omega

/-! ### 4. Lemma 3.10, Case (C2) and Length-2 Pendant Path Split for $d = 3k + 2$ -/

private def bridgeJoinPathTwoSplitLeft {m n p : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hmp : m ≤ p) (hp : p < m + n) :
    bridgeJoin (pathGraph (m + n)) (pathGraph 2) ⟨p, hp⟩ 0 ≃g
      bridgeJoin (pathGraph m) (bridgeJoin (pathGraph n) (pathGraph 2) ⟨p - m, by omega⟩ 0)
        ⟨m - 1, by omega⟩ (.inl ⟨0, by omega⟩) where
  toEquiv :=
    { toFun := fun
        | .inl i => if hi : i.val < m then .inl ⟨i.val, hi⟩
                    else .inr (.inl ⟨i.val - m, by omega⟩)
        | .inr j => .inr (.inr j)
      invFun := fun
        | .inl i => .inl ⟨i.val, by omega⟩
        | .inr (.inl j) => .inl ⟨m + j.val, by omega⟩
        | .inr (.inr j) => .inr j
      left_inv := fun
        | .inl i => by
          by_cases hi : i.val < m
          · simp [hi]
          · simp only [hi, ↓reduceDIte, Sum.inl.injEq, Fin.ext_iff]; omega
        | .inr _ => rfl
      right_inv := fun
        | .inl i => by simp [i.isLt]
        | .inr (.inl j) => by
          have hnot : ¬ (m + j.val < m) := by omega
          simp only [hnot, ↓reduceDIte, Sum.inr.injEq, Sum.inl.injEq, Fin.ext_iff]; omega
        | .inr (.inr _) => rfl }
  map_rel_iff' {x y} := by
    rcases x with i | a <;> rcases y with j | b
    · by_cases hi : i.val < m <;> by_cases hj : j.val < m
      · simp only [Equiv.coe_fn_mk, hi, hj, ↓reduceDIte, bridgeJoin_adj_inl_inl,
          pathGraph_adj]
      · simp only [Equiv.coe_fn_mk, hi, hj, ↓reduceDIte, bridgeJoin_adj_inl_inr,
          bridgeJoin_adj_inl_inl, pathGraph_adj, Sum.inl.injEq, Fin.ext_iff]; omega
      · simp only [Equiv.coe_fn_mk, hi, hj, ↓reduceDIte, bridgeJoin_adj_inr_inl,
          bridgeJoin_adj_inl_inl, pathGraph_adj, Sum.inl.injEq, Fin.ext_iff]; omega
      · simp only [Equiv.coe_fn_mk, hi, hj, ↓reduceDIte, bridgeJoin_adj_inr_inr,
          bridgeJoin_adj_inl_inl, pathGraph_adj]; omega
    · by_cases hi : i.val < m
      · simp only [Equiv.coe_fn_mk, hi, ↓reduceDIte, bridgeJoin_adj_inl_inr,
          reduceCtorEq, and_false, false_iff, Fin.ext_iff]; omega
      · simp only [Equiv.coe_fn_mk, hi, ↓reduceDIte, bridgeJoin_adj_inr_inr,
          bridgeJoin_adj_inl_inr, Fin.ext_iff]; omega
    · by_cases hj : j.val < m
      · simp only [Equiv.coe_fn_mk, hj, ↓reduceDIte, bridgeJoin_adj_inr_inl,
          reduceCtorEq, false_and, false_iff, Fin.ext_iff]; omega
      · simp only [Equiv.coe_fn_mk, hj, ↓reduceDIte, bridgeJoin_adj_inr_inr,
          bridgeJoin_adj_inr_inl, Fin.ext_iff]; omega
    · simp [bridgeJoin_adj_inr_inr]

private def bridgeJoinPathTwoSplitRight {n r p : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) (hp : p < n) :
    bridgeJoin (pathGraph (n + r)) (pathGraph 2) ⟨p, by omega⟩ 0 ≃g
      bridgeJoin (bridgeJoin (pathGraph n) (pathGraph 2) ⟨p, hp⟩ 0) (pathGraph r)
        (.inl ⟨n - 1, by omega⟩) ⟨0, by omega⟩ where
  toEquiv :=
    { toFun := fun
        | .inl i => if hi : i.val < n then .inl (.inl ⟨i.val, hi⟩)
                    else .inr ⟨i.val - n, by omega⟩
        | .inr j => .inl (.inr j)
      invFun := fun
        | .inl (.inl i) => .inl ⟨i.val, by omega⟩
        | .inl (.inr j) => .inr j
        | .inr j => .inl ⟨n + j.val, by omega⟩
      left_inv := fun
        | .inl i => by
          by_cases hi : i.val < n
          · simp [hi]
          · simp only [hi, ↓reduceDIte, Sum.inl.injEq, Fin.ext_iff]; omega
        | .inr _ => rfl
      right_inv := fun
        | .inl (.inl i) => by simp [i.isLt]
        | .inl (.inr _) => rfl
        | .inr j => by
          have hnot : ¬ (n + j.val < n) := by omega
          simp only [hnot, ↓reduceDIte, Sum.inr.injEq, Fin.ext_iff]; omega }
  map_rel_iff' {x y} := by
    rcases x with i | a <;> rcases y with j | b
    · by_cases hi : i.val < n <;> by_cases hj : j.val < n
      · simp only [Equiv.coe_fn_mk, hi, hj, ↓reduceDIte, bridgeJoin_adj_inl_inl,
          pathGraph_adj]
      · simp only [Equiv.coe_fn_mk, hi, hj, ↓reduceDIte, bridgeJoin_adj_inl_inr,
          bridgeJoin_adj_inl_inl, pathGraph_adj, Sum.inl.injEq, Fin.ext_iff]; omega
      · simp only [Equiv.coe_fn_mk, hi, hj, ↓reduceDIte, bridgeJoin_adj_inr_inl,
          bridgeJoin_adj_inl_inl, pathGraph_adj, Sum.inl.injEq, Fin.ext_iff]; omega
      · simp only [Equiv.coe_fn_mk, hi, hj, ↓reduceDIte, bridgeJoin_adj_inr_inr,
          bridgeJoin_adj_inl_inl, pathGraph_adj]; omega
    · by_cases hi : i.val < n
      · simp only [Equiv.coe_fn_mk, hi, ↓reduceDIte, bridgeJoin_adj_inl_inl,
          bridgeJoin_adj_inl_inr, Fin.ext_iff]
      · simp only [Equiv.coe_fn_mk, hi, ↓reduceDIte, bridgeJoin_adj_inr_inl,
          bridgeJoin_adj_inl_inr, reduceCtorEq, and_false, false_iff, Fin.ext_iff]
        omega
    · by_cases hj : j.val < n
      · simp only [Equiv.coe_fn_mk, hj, ↓reduceDIte, bridgeJoin_adj_inl_inl,
          bridgeJoin_adj_inr_inl, Fin.ext_iff]
      · simp only [Equiv.coe_fn_mk, hj, ↓reduceDIte, bridgeJoin_adj_inl_inr,
          bridgeJoin_adj_inr_inl, reduceCtorEq, false_and, false_iff, Fin.ext_iff]
        omega
    · simp [bridgeJoin_adj_inl_inl, bridgeJoin_adj_inr_inr]

private def bridgeJoinPathTwoReverseIso {d i : ℕ} (hi : i < d + 1) :
    bridgeJoin (pathGraph (d + 1)) (pathGraph 2) ⟨i, hi⟩ 0 ≃g
      bridgeJoin (pathGraph (d + 1)) (pathGraph 2) ⟨d - i, by omega⟩ 0 where
  toEquiv :=
    { toFun := fun | .inl j => .inl ⟨d - j.val, by omega⟩ | .inr a => .inr a
      invFun := fun | .inl j => .inl ⟨d - j.val, by omega⟩ | .inr a => .inr a
      left_inv := fun
        | .inl j => by simp only [Sum.inl.injEq, Fin.ext_iff]; omega
        | .inr _ => rfl
      right_inv := fun
        | .inl j => by simp only [Sum.inl.injEq, Fin.ext_iff]; omega
        | .inr _ => rfl }
  map_rel_iff' {x y} := by
    rcases x with j | a <;> rcases y with k | b
    · simp only [Equiv.coe_fn_mk, bridgeJoin_adj_inl_inl, pathGraph_adj]; omega
    · simp only [Equiv.coe_fn_mk, bridgeJoin_adj_inl_inr, Fin.ext_iff]; omega
    · simp only [Equiv.coe_fn_mk, bridgeJoin_adj_inr_inl, Fin.ext_iff]; omega
    · simp only [Equiv.coe_fn_mk, bridgeJoin_adj_inr_inr]

private def bridgeJoinPathTwoAtOneIsoAdjoinLeaf {n : ℕ} (hn : 2 ≤ n) :
    bridgeJoin (pathGraph n) (pathGraph 2) ⟨1, by omega⟩ 0 ≃g
      (pathGraph (n + 1)).adjoinLeaf ⟨2, by omega⟩ where
  toEquiv :=
    { toFun := fun
        | .inl i => if hi : i.val = 0 then none else some ⟨i.val + 1, by omega⟩
        | .inr j => if j.val = 0 then some ⟨1, by omega⟩ else some ⟨0, by omega⟩
      invFun := fun
        | none => .inl ⟨0, by omega⟩
        | some i => if h0 : i.val = 0 then .inr 1
                    else if h1 : i.val = 1 then .inr 0
                    else .inl ⟨i.val - 1, by omega⟩
      left_inv := fun
        | .inl i => by
          by_cases h0 : i.val = 0
          · simp [h0, Fin.ext_iff]
          · have h1 : i.val + 1 ≠ 0 := by omega
            have h2 : i.val + 1 ≠ 1 := by omega
            simp only [h0, ↓reduceDIte, h1, h2, Sum.inl.injEq, Fin.ext_iff]; omega
        | .inr j => by fin_cases j <;> simp
      right_inv := fun
        | none => by simp
        | some i => by
          by_cases h0 : i.val = 0
          · simp [h0, Fin.ext_iff]
          · by_cases h1 : i.val = 1
            · simp [h1, Fin.ext_iff]
            · have h2 : i.val - 1 ≠ 0 := by omega
              simp only [h0, h1, ↓reduceDIte, h2, Option.some.injEq, Fin.ext_iff]; omega }
  map_rel_iff' {x y} := by
    rcases x with i | a <;> rcases y with j | b
    · by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
      · simp only [Equiv.coe_fn_mk, hi, hj, ↓reduceDIte, SimpleGraph.attachLeaf_adj_none_none,
          bridgeJoin_adj_inl_inl, pathGraph_adj, false_iff]; omega
      · simp only [Equiv.coe_fn_mk, hi, hj, ↓reduceDIte, SimpleGraph.attachLeaf_adj_none_some,
          bridgeJoin_adj_inl_inl, pathGraph_adj, Fin.ext_iff]; omega
      · simp only [Equiv.coe_fn_mk, hi, hj, ↓reduceDIte, SimpleGraph.attachLeaf_adj_some_none,
          bridgeJoin_adj_inl_inl, pathGraph_adj, Fin.ext_iff]; omega
      · simp only [Equiv.coe_fn_mk, hi, hj, ↓reduceDIte, SimpleGraph.attachLeaf_adj_some_some,
          bridgeJoin_adj_inl_inl, pathGraph_adj]; omega
    · fin_cases b <;> by_cases hi : i.val = 0
      · simp only [Equiv.coe_fn_mk, hi, ↓reduceDIte, Fin.val_zero, ↓reduceIte,
          SimpleGraph.attachLeaf_adj_none_some, bridgeJoin_adj_inl_inr,
          Fin.ext_iff, Fin.isValue]; omega
      · simp only [Equiv.coe_fn_mk, hi, ↓reduceDIte, Fin.val_zero, ↓reduceIte,
          SimpleGraph.attachLeaf_adj_some_some, bridgeJoin_adj_inl_inr,
          pathGraph_adj, Fin.ext_iff, Fin.isValue, and_true]; omega
      · simp only [Equiv.coe_fn_mk, hi, ↓reduceDIte, one_ne_zero, ↓reduceIte,
          SimpleGraph.attachLeaf_adj_none_some, bridgeJoin_adj_inl_inr,
          Fin.ext_iff, Fin.isValue]; omega
      · simp only [Equiv.coe_fn_mk, hi, ↓reduceDIte, one_ne_zero, ↓reduceIte,
          SimpleGraph.attachLeaf_adj_some_some, bridgeJoin_adj_inl_inr,
          pathGraph_adj, Fin.ext_iff, Fin.isValue]; omega
    · fin_cases a <;> by_cases hj : j.val = 0
      · simp only [Equiv.coe_fn_mk, hj, ↓reduceDIte, Fin.val_zero, ↓reduceIte,
          SimpleGraph.attachLeaf_adj_some_none, bridgeJoin_adj_inr_inl,
          Fin.ext_iff, Fin.isValue]; omega
      · simp only [Equiv.coe_fn_mk, hj, ↓reduceDIte, Fin.val_zero, ↓reduceIte,
          SimpleGraph.attachLeaf_adj_some_some, bridgeJoin_adj_inr_inl,
          pathGraph_adj, Fin.ext_iff, Fin.isValue, true_and]; omega
      · simp only [Equiv.coe_fn_mk, hj, ↓reduceDIte, one_ne_zero, ↓reduceIte,
          SimpleGraph.attachLeaf_adj_some_none, bridgeJoin_adj_inr_inl,
          Fin.ext_iff, Fin.isValue]; omega
      · simp only [Equiv.coe_fn_mk, hj, ↓reduceDIte, one_ne_zero, ↓reduceIte,
          SimpleGraph.attachLeaf_adj_some_some, bridgeJoin_adj_inr_inl,
          pathGraph_adj, Fin.ext_iff, Fin.isValue]; omega
    · fin_cases a <;> fin_cases b <;>
        simp [SimpleGraph.attachLeaf_adj_some_some, bridgeJoin_adj_inr_inr,
          pathGraph_adj]

private lemma lapCountLtOne_bridgeJoin_pathTwo_three_mul (l r : ℕ) (hl : 3 ∣ l) (hr : 3 ∣ r) :
    lapCountLtOne (bridgeJoin (pathGraph (l + 4 + r)) (pathGraph 2) ⟨l + 1, by omega⟩ 0) =
      l / 3 + 3 + r / 3 := by
  have hmid : lapCountLtOne (bridgeJoin (pathGraph 4) (pathGraph 2) ⟨1, by decide⟩ 0) = 3 := by
    rw [Iso.lapCountLtOne_eq (bridgeJoinPathTwoAtOneIsoAdjoinLeaf (n := 4) (by omega)),
      Iso.lapCountLtOne_eq adjoinLeafPathFiveIsoTreeT6, lapCountLtOne_treeT6]
  have hright :
      lapCountLtOne (bridgeJoin (pathGraph (4 + r)) (pathGraph 2) ⟨1, by omega⟩ 0) =
        3 + r / 3 := by
    rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · simpa using hmid
    · rw [Iso.lapCountLtOne_eq (bridgeJoinPathTwoSplitRight (n := 4) (r := r) (p := 1)
        (by omega) hrpos (by omega)),
        lapCountLtOne_bridgeJoin_of_isNonzero_right _ _ _ _
          (isNonzeroEigenvalueOneVertex_pathGraph_zero hrpos hr),
        hmid, lapCountLtOne_pathGraph]
      obtain ⟨b, rfl⟩ := hr; omega
  rcases Nat.eq_zero_or_pos l with rfl | hlpos
  · rw [Iso.lapCountLtOne_eq (bridgeJoinPathTwoCongr (by omega : 0 + 4 + r = 4 + r)
      (p := ⟨0 + 1, by omega⟩) (q := ⟨1, by omega⟩) rfl), hright]
  · rw [Iso.lapCountLtOne_eq (bridgeJoinPathTwoCongr (by omega : l + 4 + r = l + (4 + r))
      (p := ⟨l + 1, by omega⟩) (q := ⟨l + 1, by omega⟩) rfl),
      Iso.lapCountLtOne_eq (bridgeJoinPathTwoSplitLeft (m := l) (n := 4 + r) (p := l + 1)
        hlpos (by omega) (by omega) (by omega)),
      lapCountLtOne_bridgeJoin_of_isNonzero _ _ _ _
        (isNonzeroEigenvalueOneVertex_pathGraph_last hlpos hl),
      lapCountLtOne_pathGraph,
      Iso.lapCountLtOne_eq (bridgeJoinPathTwoCongr rfl
        (p := ⟨l + 1 - l, by omega⟩) (q := ⟨1, by omega⟩) (by dsimp; omega)),
      hright]
    obtain ⟨a, rfl⟩ := hl; omega

/-- **Lemma 3.10, case (C2)** (Section 3.2, lines 643–656):
For $d = 3k$ ($k \ge 2$) and $2 \le i \le 3k - 2$ with $3 \nmid i$, attaching a length-2 pendant
path at $v_i$ yields $m_{T'}[0,1) = \lceil(d+1)/3\rceil + 1 = k + 2$. -/
theorem lapCountLtOne_forbiddenC2 {k i : ℕ} (hi_lo : 2 ≤ i) (hi_hi : i + 2 ≤ 3 * k)
    (hmod : i % 3 ≠ 0) (hi : i < 3 * k + 1) :
    lapCountLtOne (forbiddenC2 k i hi) = ceilDivThree (3 * k) + 1 := by
  have hcase1 : ∀ j : ℕ, 2 ≤ j → j + 2 ≤ 3 * k → j % 3 = 1 → (hj : j < 3 * k + 1) →
      lapCountLtOne (bridgeJoin (pathGraph (3 * k + 1)) (pathGraph 2) ⟨j, hj⟩ 0) =
        ceilDivThree (3 * k) + 1 := fun j hj_lo hj_hi hj1 hj ↦ by
    let l := j - 1
    let r := 3 * k - j - 2
    have heq : 3 * k + 1 = l + 4 + r := by omega
    have hval : (⟨j, hj⟩ : Fin (3 * k + 1)).val = (⟨l + 1, by omega⟩ : Fin (l + 4 + r)).val := by
      dsimp [l]; omega
    rw [Iso.lapCountLtOne_eq (bridgeJoinPathTwoCongr heq hval),
      lapCountLtOne_bridgeJoin_pathTwo_three_mul l r ⟨(j - 1) / 3, by omega⟩
        ⟨(3 * k - j - 2) / 3, by omega⟩,
      ceilDivThree_def]
    omega
  change lapCountLtOne (bridgeJoin (pathGraph (3 * k + 1)) (pathGraph 2) ⟨i, hi⟩ 0) = _
  by_cases hi1 : i % 3 = 1
  · exact hcase1 i hi_lo hi_hi hi1 hi
  · rw [Iso.lapCountLtOne_eq (bridgeJoinPathTwoReverseIso hi)]
    exact hcase1 (3 * k - i) (by omega) (by omega) (by omega) (by omega)

/-- **Length-2 pendant path lower bound for $d = 3k + 2$** (Theorem 1.4 necessity, line 734):
For $1 \le a \le k - 1$, attaching a pendant path of length `2` at $v_{3a + 1}$ on $P_{3k + 3}$
yields at least $\lceil(3k + 3)/3\rceil + 1 = k + 2$ Laplacian eigenvalues strictly less than `1`.
-/
theorem ceilDivThree_add_one_le_lapCountLtOne_d2_attachPathTwo {k a : ℕ}
    (ha1 : 1 ≤ a) (hak : a + 1 ≤ k) (ha : 3 * a + 1 < 3 * k + 3) :
    ceilDivThree (3 * k + 2) + 1 ≤
      lapCountLtOne (bridgeJoin (pathGraph (3 * k + 3)) (pathGraph 2) ⟨3 * a + 1, ha⟩ 0) := by
  let m := 3 * a
  let n := 3 * (k - a) + 3
  have heq : 3 * k + 3 = m + n := by omega
  have hval : (⟨3 * a + 1, ha⟩ : Fin (3 * k + 3)).val =
      (⟨m + 1, by omega⟩ : Fin (m + n)).val := rfl
  have hval1 : (⟨m + 1 - m, by omega⟩ : Fin n).val = (⟨1, by omega⟩ : Fin n).val := by
    change m + 1 - m = 1; omega
  rw [Iso.lapCountLtOne_eq (bridgeJoinPathTwoCongr heq hval),
    Iso.lapCountLtOne_eq (bridgeJoinPathTwoSplitLeft (m := m) (n := n) (p := m + 1)
      (by omega) (by omega) (by omega) (by omega)),
    lapCountLtOne_bridgeJoin_of_isNonzero _ _ _ _
      (isNonzeroEigenvalueOneVertex_pathGraph_last (by omega) ⟨a, rfl⟩),
    lapCountLtOne_pathGraph,
    Iso.lapCountLtOne_eq (bridgeJoinPathTwoCongr (rfl : n = n) hval1),
    Iso.lapCountLtOne_eq (bridgeJoinPathTwoAtOneIsoAdjoinLeaf (n := n) (by omega))]
  have hle := lapCountLtOne_le_adjoinLeaf (pathGraph (n + 1)) ⟨2, by omega⟩
  rw [lapCountLtOne_pathGraph] at hle
  rw [ceilDivThree_def]
  omega

end Papers.arxiv_2610_06899
