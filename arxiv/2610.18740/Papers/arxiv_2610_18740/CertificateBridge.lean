module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Cremer, "Selecting the 7th
   Smallest of 16 Elements Takes Exactly 28 Comparisons", arXiv:2610.18740 (v1),
   https://arxiv.org/abs/2610.18740. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Extension.SelectionComplexity
public import Papers.arxiv_2610_18740.CertificateChecker
public import Papers.arxiv_2610_18740.Cert16
public import Papers.arxiv_2610_18740.Cert17Small
public import Papers.arxiv_2610_18740.Cert17Rank7
public import Papers.arxiv_2610_18740.Cert17Rank8
public import Papers.arxiv_2610_18740.Cert17Rank9B
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn

/-!
# Bridge from Selection DAG Certificates to Canonical Selection Complexity

Connects the paper's selection DAG certificate programs (`SelectsWithin`) and unfolded comparison
decision trees (`RawCompTree`) to the canonical `Order.ComparisonTree` and
`Order.selectionComplexity` carriers under standard Lean axioms, exporting all seven unconditional
selection upper bounds for $n \in \{16, 17\}$ (together with their order-dual rank counterparts)
and the leaf-counting barrier for $V_8(16)$.

## Main declarations

- `Papers.arxiv_2610_18740.RawCompTree.toComparisonTree`,
  `Papers.arxiv_2610_18740.RawCompTree.SelectsRank.toComparisonTree`: structural translation from
  `RawCompTree n` to `Order.ComparisonTree (Fin n)` preserving depth, leaf count, evaluation, and
  rank selection.
- `Papers.arxiv_2610_18740.selectionComplexity_le_of_selectsWithin`: general upper-bound transfer
  from `SelectsWithin prog n r w` ($r < n$) to `Order.selectionComplexity n (r + 1) ≤ w`.
- `Papers.arxiv_2610_18740.selectionComplexity_16_7_le_28`,
  `Papers.arxiv_2610_18740.selectionComplexity_16_10_le_28`,
  `Papers.arxiv_2610_18740.selectionComplexity_16_8_le_29`,
  `Papers.arxiv_2610_18740.selectionComplexity_16_9_le_29`,
  `Papers.arxiv_2610_18740.selectionComplexity_17_5_le_27`,
  `Papers.arxiv_2610_18740.selectionComplexity_17_13_le_27`,
  `Papers.arxiv_2610_18740.selectionComplexity_17_6_le_29`,
  `Papers.arxiv_2610_18740.selectionComplexity_17_7_le_30`,
  `Papers.arxiv_2610_18740.selectionComplexity_17_8_le_31`,
  `Papers.arxiv_2610_18740.selectionComplexity_17_9_le_31`: unconditional upper bounds on
  `Order.selectionComplexity` proved from the verified certificates.
- `Papers.arxiv_2610_18740.rem_leafcount_exists_tree`,
  `Papers.arxiv_2610_18740.rem_leafcount_clog_le_28`: existence of a depth-`≤ 29` comparison tree
  for rank `8` of `16` with fewer than $2^{28}$ leaves, showing no universal leaf-count lower bound
  can prove $V_8(16) \ge 29$ via its ceiling base-2 logarithm.

## Source correspondence

`selection-7-of-16.tex` (`arXiv:2610.18740v1`): upper-bound parts of
`\label{thm:main7}`, `\label{thm:main8}`, and `\label{thm:main17}`, Section 3 (`\label{sec:cert}`),
and Section 5 (`\label{rem:leafcount}`).
-/

@[expose] public section

namespace Papers.arxiv_2610_18740

/-! ### Translation from `RawCompTree` to `Order.ComparisonTree` -/

/-- Translate an explicit `RawCompTree n` to a canonical `Order.ComparisonTree (Fin n)`. -/
def RawCompTree.toComparisonTree {n : ℕ} : RawCompTree n → Order.ComparisonTree (Fin n)
  | .leaf i => .leaf i
  | .node x y l r => .node x y l.toComparisonTree r.toComparisonTree

@[simp, grind =] lemma RawCompTree.toComparisonTree_leaf {n : ℕ} (i : Fin n) :
    (RawCompTree.leaf i).toComparisonTree = .leaf i := rfl

@[simp, grind =] lemma RawCompTree.toComparisonTree_node {n : ℕ} (x y : Fin n)
    (l r : RawCompTree n) :
    (RawCompTree.node x y l r).toComparisonTree =
      .node x y l.toComparisonTree r.toComparisonTree := rfl

@[simp, grind =] theorem RawCompTree.depth_toComparisonTree {n : ℕ} (t : RawCompTree n) :
    t.toComparisonTree.depth = t.depth := by
  induction t <;> simp [*]

@[simp, grind =] theorem RawCompTree.numLeaves_toComparisonTree {n : ℕ} (t : RawCompTree n) :
    t.toComparisonTree.numLeaves = t.leafCount := by
  induction t <;> simp [*]

@[simp] theorem RawCompTree.eval_toComparisonTree {n : ℕ} {β : Type*} [LinearOrder β]
    (t : RawCompTree n) (xs : Fin n → β) :
    t.toComparisonTree.eval (fun a b ↦ decide (xs a < xs b)) = t.eval xs := by
  induction t with
  | leaf _ => rfl
  | node x y _ _ ihl ihr => by_cases h : xs x < xs y <;> simp [h, ihl, ihr]

@[simp] theorem RawCompTree.pathCost_toComparisonTree {n : ℕ} {β : Type*} [LinearOrder β]
    (t : RawCompTree n) (xs : Fin n → β) :
    t.toComparisonTree.pathCost (fun a b ↦ decide (xs a < xs b)) = t.evalCost xs := by
  induction t with
  | leaf _ => rfl
  | node x y _ _ ihl ihr => by_cases h : xs x < xs y <;> simp [h, ihl, ihr]

private lemma card_filter_lt_equiv_fin {n m : ℕ} (f : Fin n ≃ Fin m) (k : Fin m) :
    (Finset.univ.filter (fun x : Fin n ↦ f x < k)).card = (k : ℕ) := by
  rw [← Fintype.card_fin (k : ℕ), ← Finset.card_univ]
  refine Finset.card_bij (fun x hx ↦ (⟨(f x : ℕ), (Finset.mem_filter.mp hx).2⟩ : Fin (k : ℕ)))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun a _ b _ h ↦ f.injective (Fin.ext (congr_arg (Fin.val : Fin (k : ℕ) → ℕ) h))) fun j _ ↦
    ⟨f.symm ⟨j.1, j.2.trans k.2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Equiv.apply_symm_apply]; exact j.2⟩, by simp⟩

/-- Any `RawCompTree n` selecting 0-based rank `r < n` translates to an
`Order.ComparisonTree (Fin n)` selecting 1-based rank `r + 1` on `Order.discretePartialOrder`. -/
theorem RawCompTree.SelectsRank.toComparisonTree {n r : ℕ} {t : RawCompTree n}
    (hr : r < n) (ht : t.SelectsRank r) :
    t.toComparisonTree.SelectsRank (Order.discretePartialOrder (Fin n)) (r + 1) := by
  have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
  refine ⟨⟨by omega, by omega⟩, fun e _ ↦ ?_⟩
  rw [RawCompTree.eval_toComparisonTree]
  have hfilt := t.card_filter_lt_eval_of_selectsRank ht e.symm e.symm.injective
  rw [card_filter_lt_equiv_fin e.symm (e.symm (t.eval e.symm))] at hfilt
  exact (e.eq_symm_apply.mp (Fin.ext hfilt.symm)).symm

/-- Any `RawCompTree n` selecting 0-based rank `r < n` with depth at most `w` witnesses
`Order.selectionComplexity n (r + 1) ≤ w`. -/
theorem RawCompTree.SelectsRank.selectionComplexity_le {n r w : ℕ} {t : RawCompTree n}
    (hr : r < n) (ht : t.SelectsRank r) (hd : t.depth ≤ w) :
    Order.selectionComplexity n (r + 1) ≤ w := by
  rw [Order.selectionComplexity_def]
  exact Order.posetSelectionComplexity_le_of_depth_le (ht.toComparisonTree hr) (by simpa using hd)

/-! ### General Bridge from `SelectsWithin` to `Order.selectionComplexity` -/

private def progToComparisonTree {n : ℕ} (prog : PosTrie CertFn) (fb : Fin n) :
    ℕ → ℕ → List (Fin n) → Order.ComparisonTree (Fin n)
  | 0, _, _ => .leaf fb
  | fuel + 1, idx, xs =>
    match prog.get idx with
    | none => .leaf fb
    | some (.ret m _ retIdx _) =>
      if xs.length == m then
        match xs[retIdx]? with
        | some ans => .leaf ans
        | none => .leaf fb
      else .leaf fb
    | some (.cmp m _ lhs rhs clt alt cgt agt _ _ _) =>
      if xs.length == m then
        match xs[lhs]?, xs[rhs]? with
        | some xl, some xr =>
          let tLt := match selectArgs xs alt with
            | some subLt => progToComparisonTree prog fb fuel clt subLt
            | none => .leaf fb
          let tGt := match selectArgs xs agt with
            | some subGt => progToComparisonTree prog fb fuel cgt subGt
            | none => .leaf fb
          .node xl xr tLt tGt
        | _, _ => .leaf fb
      else .leaf fb

private lemma progToComparisonTree_spec {n : ℕ} (prog : PosTrie CertFn) (fb : Fin n)
    (f : Fin n → ℕ) :
    ∀ (fuel idx : ℕ) (xs : List (Fin n)) {ans cost : ℕ},
      evalCertTrie prog fuel idx (xs.map f) = some (ans, cost) →
      f ((progToComparisonTree prog fb fuel idx xs).eval (fun a b ↦ decide (f a < f b))) = ans ∧
        (progToComparisonTree prog fb fuel idx xs).pathCost (fun a b ↦ decide (f a < f b)) = cost
  | 0, _, _, _, _, h => by simp at h
  | fuel + 1, idx, xs, ans, cost, h => by
    cases hget : prog.get idx with
    | none => rw [evalCertTrie_succ_of_get_none hget] at h; simp at h
    | some fn =>
      cases fn with
      | ret m rk retIdx ps =>
        rw [evalCertTrie_succ_of_get_ret hget, List.length_map] at h
        by_cases hlen : (xs.length == m) = true
        · simp only [progToComparisonTree, hget, hlen, ↓reduceIte, List.getElem?_map] at h ⊢
          cases hret : xs[retIdx]? with
          | none => simp [hret] at h
          | some a =>
            simp only [hret, Option.map, Option.some.injEq, Prod.mk.injEq] at h ⊢
            exact ⟨h.1, h.2⟩
        · simp [hlen] at h
      | cmp m rk lhs rhs clt alt cgt agt cb lc ps =>
        rw [evalCertTrie_succ_of_get_cmp hget, List.length_map] at h
        by_cases hlen : (xs.length == m) = true
        · simp only [progToComparisonTree, hget, hlen, ↓reduceIte, List.getElem?_map] at h ⊢
          cases hl : xs[lhs]? with
          | none => simp [hl] at h
          | some xl =>
            cases hr : xs[rhs]? with
            | none => simp [hl, hr] at h
            | some xr =>
              simp only [hl, hr, Option.map] at h ⊢
              by_cases hlt : f xl < f xr
              · simp only [hlt, ↓reduceIte, selectArgs_map, Option.map] at h
                cases hsel : selectArgs xs alt with
                | none => simp [hsel] at h
                | some subLt =>
                  rw [hsel] at h; dsimp only at h
                  cases hev : evalCertTrie prog fuel clt (subLt.map f) with
                  | none => simp [hev] at h
                  | some res =>
                    rw [hev] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
                    obtain ⟨ih_ev, ih_cost⟩ :=
                      progToComparisonTree_spec prog fb f fuel clt subLt hev
                    simp [hlt, ih_ev, ih_cost, h.1, h.2.symm]
              · simp only [hlt, ↓reduceIte, selectArgs_map, Option.map] at h
                cases hsel : selectArgs xs agt with
                | none => simp [hsel] at h
                | some subGt =>
                  rw [hsel] at h; dsimp only at h
                  cases hev : evalCertTrie prog fuel cgt (subGt.map f) with
                  | none => simp [hev] at h
                  | some res =>
                    rw [hev] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
                    obtain ⟨ih_ev, ih_cost⟩ :=
                      progToComparisonTree_spec prog fb f fuel cgt subGt hev
                    simp [hlt, ih_ev, ih_cost, h.1, h.2.symm]
        · simp [hlen] at h

/-- If a selection DAG program `prog` satisfies `SelectsWithin prog n r w` with `r < n`, then
selecting the `(r + 1)`-st smallest of `n` elements requires at most `w` pairwise comparisons. -/
theorem selectionComplexity_le_of_selectsWithin {prog : PosTrie CertFn} {n r w : ℕ}
    (hr : r < n) (h : SelectsWithin prog n r w) :
    Order.selectionComplexity n (r + 1) ≤ w := by
  obtain ⟨fuel, hfuel⟩ := h
  have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
  let fb : Fin n := ⟨0, by omega⟩
  let xs₀ : List (Fin n) := List.finRange n
  let T : Order.ComparisonTree (Fin n) := progToComparisonTree prog fb fuel 0 xs₀
  rw [Order.selectionComplexity_def,
    Order.posetSelectionComplexity_le_iff_hasWorstCostLe (by omega) (by omega)]
  suffices hmain : ∀ e : Fin (Fintype.card (Fin n)) ≃ Fin n,
      T.eval (fun a b ↦ decide (e.symm a < e.symm b)) = e ⟨r, by omega⟩ ∧
        T.pathCost (fun a b ↦ decide (e.symm a < e.symm b)) ≤ w from
    ⟨T, ⟨⟨by omega, by omega⟩, fun e _ ↦ (hmain e).1⟩, fun e _ ↦ (hmain e).2⟩
  intro e
  let f : Fin n → ℕ := fun j ↦ (e.symm j).1
  have hf_inj : Function.Injective f := fun a b hab ↦ e.symm.injective (Fin.ext hab)
  obtain ⟨ans, cost, hev, _, hfilt, hcost_le⟩ :=
    hfuel (xs₀.map f) (by simp [xs₀]) ((List.nodup_finRange n).map hf_inj)
  have hlt_eq : (fun a b : Fin n ↦ decide (f a < f b)) =
      fun a b ↦ decide (e.symm a < e.symm b) := by
    funext a b; exact decide_eq_decide.mpr Fin.lt_def.symm
  obtain ⟨hev_eq, hpc_eq⟩ := progToComparisonTree_spec prog fb f fuel 0 xs₀ hev
  rw [hlt_eq] at hev_eq hpc_eq
  refine ⟨?_, hpc_eq.le.trans hcost_le⟩
  set v := T.eval fun a b ↦ decide (e.symm a < e.symm b)
  rw [← hev_eq, List.filter_map, List.length_map] at hfilt
  have hlen_card : (xs₀.filter ((fun x ↦ decide (x < f v)) ∘ f)).length =
      (Finset.univ.filter (fun j : Fin n ↦ e.symm j < e.symm v)).card := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
    congr 1; ext j
    simp [f]
  rw [hlen_card, card_filter_lt_equiv_fin e.symm (e.symm v)] at hfilt
  exact (e.eq_symm_apply.mp (Fin.ext hfilt.symm)).symm

/-! ### Unconditional Selection Upper Bounds for $n = 16$ and $n = 17$ -/

/-- Selecting the 7th smallest of 16 elements takes at most 28 comparisons: $V_7(16) \le 28$. -/
theorem selectionComplexity_16_7_le_28 : Order.selectionComplexity 16 7 ≤ 28 :=
  let ⟨_, h⟩ := exists_selectsWithin_16_6_28
  selectionComplexity_le_of_selectsWithin (by omega) h

/-- Selecting the 10th smallest of 16 elements takes at most 28 comparisons: $V_{10}(16) \le 28$. -/
theorem selectionComplexity_16_10_le_28 : Order.selectionComplexity 16 10 ≤ 28 := by
  rw [Order.selectionComplexity_symm (n := 16) (i := 10) (by omega) (by omega)]
  exact selectionComplexity_16_7_le_28

/-- Selecting the 8th smallest of 16 elements takes at most 29 comparisons: $V_8(16) \le 29$. -/
theorem selectionComplexity_16_8_le_29 : Order.selectionComplexity 16 8 ≤ 29 :=
  let ⟨_, h⟩ := exists_selectsWithin_16_7_29
  selectionComplexity_le_of_selectsWithin (by omega) h

/-- Selecting the 9th smallest of 16 elements takes at most 29 comparisons: $V_9(16) \le 29$. -/
theorem selectionComplexity_16_9_le_29 : Order.selectionComplexity 16 9 ≤ 29 := by
  rw [Order.selectionComplexity_symm (n := 16) (i := 9) (by omega) (by omega)]
  exact selectionComplexity_16_8_le_29

/-- Selecting the 5th smallest of 17 elements takes at most 27 comparisons: $V_5(17) \le 27$. -/
theorem selectionComplexity_17_5_le_27 : Order.selectionComplexity 17 5 ≤ 27 :=
  let ⟨_, h⟩ := exists_selectsWithin_17_4_27
  selectionComplexity_le_of_selectsWithin (by omega) h

/-- Selecting the 13th smallest of 17 elements takes at most 27 comparisons: $V_{13}(17) \le 27$. -/
theorem selectionComplexity_17_13_le_27 : Order.selectionComplexity 17 13 ≤ 27 := by
  rw [Order.selectionComplexity_symm (n := 17) (i := 13) (by omega) (by omega)]
  exact selectionComplexity_17_5_le_27

/-- Selecting the 6th smallest of 17 elements takes at most 29 comparisons: $V_6(17) \le 29$. -/
theorem selectionComplexity_17_6_le_29 : Order.selectionComplexity 17 6 ≤ 29 :=
  let ⟨_, h⟩ := exists_selectsWithin_17_5_29
  selectionComplexity_le_of_selectsWithin (by omega) h

/-- Selecting the 12th smallest of 17 elements takes at most 29 comparisons: $V_{12}(17) \le 29$. -/
theorem selectionComplexity_17_12_le_29 : Order.selectionComplexity 17 12 ≤ 29 := by
  rw [Order.selectionComplexity_symm (n := 17) (i := 12) (by omega) (by omega)]
  exact selectionComplexity_17_6_le_29

/-- Selecting the 7th smallest of 17 elements takes at most 30 comparisons: $V_7(17) \le 30$. -/
theorem selectionComplexity_17_7_le_30 : Order.selectionComplexity 17 7 ≤ 30 :=
  let ⟨_, h⟩ := exists_selectsWithin_17_6_30
  selectionComplexity_le_of_selectsWithin (by omega) h

/-- Selecting the 11th smallest of 17 elements takes at most 30 comparisons: $V_{11}(17) \le 30$. -/
theorem selectionComplexity_17_11_le_30 : Order.selectionComplexity 17 11 ≤ 30 := by
  rw [Order.selectionComplexity_symm (n := 17) (i := 11) (by omega) (by omega)]
  exact selectionComplexity_17_7_le_30

/-- Selecting the 8th smallest of 17 elements takes at most 31 comparisons: $V_8(17) \le 31$. -/
theorem selectionComplexity_17_8_le_31 : Order.selectionComplexity 17 8 ≤ 31 :=
  let ⟨_, h⟩ := exists_selectsWithin_17_7_31
  selectionComplexity_le_of_selectsWithin (by omega) h

/-- Selecting the 10th smallest of 17 elements takes at most 31 comparisons: $V_{10}(17) \le 31$. -/
theorem selectionComplexity_17_10_le_31 : Order.selectionComplexity 17 10 ≤ 31 := by
  rw [Order.selectionComplexity_symm (n := 17) (i := 10) (by omega) (by omega)]
  exact selectionComplexity_17_8_le_31

/-- Selecting the 9th smallest of 17 elements takes at most 31 comparisons: $V_9(17) \le 31$. -/
theorem selectionComplexity_17_9_le_31 : Order.selectionComplexity 17 9 ≤ 31 :=
  let ⟨_, h⟩ := exists_selectsWithin_17_8_31
  selectionComplexity_le_of_selectsWithin (by omega) h

/-! ### Limit of Leaf Counting for $V_8(16)$ -/

/-- There exists a comparison tree selecting the 8th smallest of 16 elements of worst-case depth
at most `29` with at most `245563392` leaves (strictly fewer than $2^{28}$). -/
theorem rem_leafcount_exists_tree :
    ∃ T : Order.ComparisonTree (Fin 16),
      T.SelectsRank (Order.discretePartialOrder (Fin 16)) 8 ∧
        T.depth ≤ 29 ∧ T.numLeaves ≤ 245563392 ∧ T.numLeaves < 2 ^ 28 := by
  obtain ⟨t, hSel, hDep, hLeaves, hLt⟩ := exists_rawCompTree_16_7_29_leaves
  exact ⟨t.toComparisonTree, hSel.toComparisonTree (by omega), by simpa using hDep,
    by simpa using hLeaves, by simpa using lt_of_le_of_lt hLeaves hLt⟩

/-- Any lower bound `B` valid for the number of leaves of every comparison tree selecting the 8th
smallest of 16 elements satisfies $\lceil \log_2 B \rceil \le 28$, and therefore cannot establish
$V_8(16) \ge 29$ by taking its ceiling base-2 logarithm. -/
theorem rem_leafcount_clog_le_28 {B : ℕ}
    (hB : ∀ T : Order.ComparisonTree (Fin 16),
      T.SelectsRank (Order.discretePartialOrder (Fin 16)) 8 → B ≤ T.numLeaves) :
    Nat.clog 2 B ≤ 28 := by
  obtain ⟨T, hSel, _, _, hLt⟩ := rem_leafcount_exists_tree
  exact (Nat.clog_le_iff_le_pow (by omega)).mpr ((hB T hSel).trans hLt.le)

end Papers.arxiv_2610_18740
