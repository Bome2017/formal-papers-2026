module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chase Hutton, Adam Melrod, "Truly
   Work-efficient Parallel Deterministic $(Δ+1)$-coloring and Maximal Independent Set",
   arXiv:2608.08296, https://arxiv.org/abs/2608.08296. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_08296.LubyColoringExtract
import Papers.arxiv_2608_08296.LubyColoringStep
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Ring

/-!
# Induced Subgraph CSR Compaction for Luby Coloring

This module builds and verifies `lubyCompactGraphProg`, a strict CREW PRAM program that takes a
`CSRGraph H` on `Fin n_r`, a 0/1 survival indicator `drop`, and an original-ID array `origId`, and
compacts `H` onto the surviving induced subgraph `H.comap (dropEmb ...)` in `O(n_r + m_r + 1)`
work and `O(log (n_r + 2 * m_r + 2))` depth.

## Main definitions

- `dropEmb`: order-preserving embedding of surviving vertices `Fin (filterCount P n_r)` into
  `Fin n_r`.
- `lubyCompactGraphProg`: CREW PRAM program compacting CSR adjacency lists, `origId`, `oldId`,
  `newId`, and CSR edge `owner` arrays.

## Main results

- `eval_lubyCompactGraphProg`: full CREW PRAM specification producing `CSRGraph (H.comap emb)`.
-/

public section

namespace Papers.arxiv_2608_08296

/-! ### Order-Preserving Embedding of Surviving Vertices -/

/-- Order-preserving embedding of the `filterCount P n` surviving indices into `Fin n`. -/
def dropEmb (P : ℕ → Bool) (n : ℕ) (k : Fin (filterCount P n)) : Fin n :=
  ⟨((List.range n).filter P)[k.1]'k.2, by
    have hMem := List.getElem_mem (l := (List.range n).filter P) k.2
    rw [List.mem_filter, List.mem_range] at hMem
    exact hMem.1⟩

/-- Every embedded vertex satisfies `P`. -/
theorem dropEmb_pred (P : ℕ → Bool) (n : ℕ) (k : Fin (filterCount P n)) :
    P (dropEmb P n k).1 = true := by
  have hMem := List.getElem_mem (l := (List.range n).filter P) k.2
  rw [List.mem_filter] at hMem
  exact hMem.2

/-- `dropEmb` is strictly monotone on vertex indices. -/
theorem dropEmb_strictMono (P : ℕ → Bool) (n : ℕ) :
    StrictMono (fun k : Fin (filterCount P n) ↦ (dropEmb P n k).1) := by
  intro a b hab
  have hSorted : ((List.range n).filter P).Pairwise (· < ·) :=
    List.Pairwise.filter P List.pairwise_lt_range
  exact List.pairwise_iff_getElem.mp hSorted a.1 b.1 a.2 b.2 hab

/-- `dropEmb` is injective. -/
theorem dropEmb_injective (P : ℕ → Bool) (n : ℕ) : Function.Injective (dropEmb P n) :=
  fun _ _ h ↦ (dropEmb_strictMono P n).injective (congrArg Fin.val h)

/-- Prefix filter count at `dropEmb P n k` equals `k`. -/
theorem filterCount_dropEmb (P : ℕ → Bool) (n : ℕ) (k : Fin (filterCount P n)) :
    filterCount P (dropEmb P n k).1 = k.1 := by
  have hlt : (dropEmb P n k).1 < n := (dropEmb P n k).2
  have hP : P (dropEmb P n k).1 = true := dropEmb_pred P n k
  have hPosLt : filterCount P (dropEmb P n k).1 < filterCount P n :=
    filterCount_lt_of_true hlt hP
  have hGet := getElem_filter_range hlt hP
  have hNd : ((List.range n).filter P).Nodup := List.Nodup.filter P List.nodup_range
  exact (List.Nodup.getElem_inj_iff hNd).mp hGet

/-- `dropEmb` at `filterCount P v` recovers `v` whenever `P v = true`. -/
theorem dropEmb_filterCount (P : ℕ → Bool) {n v : ℕ} (hv : v < n) (hP : P v = true) :
    (dropEmb P n ⟨filterCount P v, filterCount_lt_of_true hv hP⟩).1 = v :=
  getElem_filter_range hv hP

/-- No index strictly between `dropEmb k` and `dropEmb (k + 1)` (or `n`) satisfies `P`. -/
theorem dropEmb_gap_false (P : ℕ → Bool) (n : ℕ) :
    (∀ u < n, (∀ k : Fin (filterCount P n), u < (dropEmb P n k).1) → P u = false) ∧
    (∀ k : Fin (filterCount P n), ∀ u, (dropEmb P n k).1 < u → u < n →
      (∀ hk1 : k.1 + 1 < filterCount P n, u < (dropEmb P n ⟨k.1 + 1, hk1⟩).1) →
      P u = false) := by
  constructor
  · intro u hun hlt
    by_contra hne
    have hP : P u = true := by cases h : P u <;> simp_all
    have h0 : 0 < filterCount P n := lt_of_le_of_lt (Nat.zero_le _) (filterCount_lt_of_true hun hP)
    have hC := hlt ⟨filterCount P u, filterCount_lt_of_true hun hP⟩
    rw [dropEmb_filterCount P hun hP] at hC
    exact lt_irrefl u hC
  · intro k u hku hun hlt
    by_contra hne
    have hP : P u = true := by cases h : P u <;> simp_all
    have hFcLt : filterCount P u < filterCount P n := filterCount_lt_of_true hun hP
    have hFcGt : k.1 < filterCount P u := by
      have h1 : filterCount P (dropEmb P n k).1 + 1 = filterCount P ((dropEmb P n k).1 + 1) := by
        rw [filterCount_eq_sum, filterCount_eq_sum, Finset.sum_range_succ, dropEmb_pred P n k]; simp
      have h2 := filterCount_mono P (show (dropEmb P n k).1 + 1 ≤ u by omega)
      rw [filterCount_dropEmb] at h1
      omega
    have hk1 : k.1 + 1 < filterCount P n := by omega
    have hMono := (dropEmb_strictMono P n).monotone
      (show (⟨k.1 + 1, hk1⟩ : Fin _) ≤ ⟨filterCount P u, hFcLt⟩ by simp [Fin.le_def]; omega)
    rw [dropEmb_filterCount P hun hP] at hMono
    have hC := hlt hk1
    omega

/-! ### Induced-Subgraph Degree and CSR Edge-Filter Accounting -/

private theorem filterCount_const_of_false {P : ℕ → Bool} {a b : ℕ} (hab : a ≤ b)
    (hFalse : ∀ j, a ≤ j → j < b → P j = false) :
    filterCount P b = filterCount P a := by
  rw [filterCount_eq_sum, filterCount_eq_sum]
  have hSplit : Finset.range b = Finset.range a ∪ Finset.Ico a b := by
    ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hDisj : Disjoint (Finset.range a) (Finset.Ico a b) :=
    Finset.disjoint_left.mpr fun j h1 h2 ↦ by
      rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
  rw [hSplit, Finset.sum_union hDisj]
  have hZ : ∑ j ∈ Finset.Ico a b, (if P j then (1 : ℕ) else 0) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rcases Finset.mem_Ico.mp hj with ⟨h1, h2⟩
      simp [hFalse j h1 h2]
  omega

private theorem induced_csr_step {n w : ℕ} {H : SimpleGraph (Fin n)} [DecidableRel H.Adj]
    {mem : Mem} {adjOff adjData owner : ArrId}
    (hG : CSRGraph H w mem adjOff adjData)
    (hOwn : ∀ v : Fin n, ∀ j, mem adjOff v.1 ≤ j → j < mem adjOff (v.1 + 1) → mem owner j = v.1)
    (P : ℕ → Bool) :
    let Pe : ℕ → Bool := fun j ↦ P (mem owner j) && P (mem adjData j)
    let emb := dropEmb P n
    let H' := H.comap emb
    (∀ v : Fin n, P v.1 = false →
      filterCount Pe (mem adjOff (v.1 + 1)) = filterCount Pe (mem adjOff v.1)) ∧
    (∀ k : Fin (filterCount P n),
      filterCount Pe (mem adjOff ((emb k).1 + 1)) =
        filterCount Pe (mem adjOff (emb k).1) + H'.degree k) := by
  intro Pe emb H'
  constructor
  · intro v hPv
    exact filterCount_const_of_false (hG.off_mono (Nat.le_succ v.1) v.isLt) fun j h1 h2 ↦ by
      simp [Pe, hOwn v j h1 h2, hPv]
  · intro k
    have hLe : mem adjOff (emb k).1 ≤ mem adjOff ((emb k).1 + 1) :=
      hG.off_mono (Nat.le_succ _) (emb k).isLt
    rw [filterCount_eq_sum, filterCount_eq_sum]
    have hSplit : Finset.range (mem adjOff ((emb k).1 + 1)) =
        Finset.range (mem adjOff (emb k).1) ∪
          Finset.Ico (mem adjOff (emb k).1) (mem adjOff ((emb k).1 + 1)) := by
      ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hDisj : Disjoint (Finset.range (mem adjOff (emb k).1))
        (Finset.Ico (mem adjOff (emb k).1) (mem adjOff ((emb k).1 + 1))) :=
      Finset.disjoint_left.mpr fun j h1 h2 ↦ by
        rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
    rw [hSplit, Finset.sum_union hDisj]
    congr 1
    rw [← Finset.card_filter, ← H'.card_neighborFinset_eq_degree]
    refine Finset.card_bij
      (fun j hj ↦ (⟨filterCount P (mem adjData j), by
        rcases Finset.mem_filter.mp hj with ⟨hjI, hPe⟩
        rcases Finset.mem_Ico.mp hjI with ⟨h1, h2⟩
        have hAd := hG.adj_mem (emb k) j h1 h2
        simp only [Pe, Bool.and_eq_true] at hPe
        exact filterCount_lt_of_true hAd.1 hPe.2⟩ : Fin (filterCount P n))) ?_ ?_ ?_
    · intro j hj
      rcases Finset.mem_filter.mp hj with ⟨hjI, hPe⟩
      rcases Finset.mem_Ico.mp hjI with ⟨h1, h2⟩
      have hAd := hG.adj_mem (emb k) j h1 h2
      simp only [Pe, Bool.and_eq_true] at hPe
      rw [SimpleGraph.mem_neighborFinset]
      change H.Adj (emb k) (emb ⟨filterCount P (mem adjData j), _⟩)
      have hEq : emb ⟨filterCount P (mem adjData j), filterCount_lt_of_true hAd.1 hPe.2⟩ =
          ⟨mem adjData j, hAd.1⟩ := Fin.ext (dropEmb_filterCount P hAd.1 hPe.2)
      rw [hEq]; exact hAd.2
    · intro j₁ h1 j₂ h2 hEq
      rcases Finset.mem_filter.mp h1 with ⟨hj1, hPe1⟩
      rcases Finset.mem_filter.mp h2 with ⟨hj2, hPe2⟩
      rcases Finset.mem_Ico.mp hj1 with ⟨a1, b1⟩
      rcases Finset.mem_Ico.mp hj2 with ⟨a2, b2⟩
      have hAd1 := hG.adj_mem (emb k) j₁ a1 b1
      have hAd2 := hG.adj_mem (emb k) j₂ a2 b2
      simp only [Pe, Bool.and_eq_true] at hPe1 hPe2
      have hValEq : filterCount P (mem adjData j₁) = filterCount P (mem adjData j₂) :=
        congrArg Fin.val hEq
      have hEmbEq : (emb ⟨filterCount P (mem adjData j₁), filterCount_lt_of_true hAd1.1 hPe1.2⟩).1 =
          (emb ⟨filterCount P (mem adjData j₂), filterCount_lt_of_true hAd2.1 hPe2.2⟩).1 :=
        congrArg (fun x : Fin (filterCount P n) ↦ (emb x).1) (Fin.ext hValEq)
      rw [dropEmb_filterCount P hAd1.1 hPe1.2, dropEmb_filterCount P hAd2.1 hPe2.2] at hEmbEq
      exact hG.adj_nodup (emb k) j₁ j₂ a1 b1 a2 b2 hEmbEq
    · intro k' hk'
      rw [SimpleGraph.mem_neighborFinset] at hk'
      have hAdj : H.Adj (emb k) (emb k') := hk'
      rcases hG.exists_pos_of_adj hAdj with ⟨j, hj1, hj2, hjd⟩
      refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hj1, hj2⟩, ?_⟩, ?_⟩
      · simp only [Pe, Bool.and_eq_true, hOwn (emb k) j hj1 hj2, hjd]
        exact ⟨dropEmb_pred P n k, dropEmb_pred P n k'⟩
      · exact Fin.ext (by simp only [hjd]; exact filterCount_dropEmb P n k')

private theorem filterCount_edge_gap {n w : ℕ} {H : SimpleGraph (Fin n)} [DecidableRel H.Adj]
    {mem : Mem} {adjOff adjData owner : ArrId}
    (hG : CSRGraph H w mem adjOff adjData)
    (hOwn : ∀ v : Fin n, ∀ j, mem adjOff v.1 ≤ j → j < mem adjOff (v.1 + 1) → mem owner j = v.1)
    (P : ℕ → Bool) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ n)
    (hFalse : ∀ u, a ≤ u → u < b → P u = false) :
    filterCount (fun j ↦ P (mem owner j) && P (mem adjData j)) (mem adjOff b) =
      filterCount (fun j ↦ P (mem owner j) && P (mem adjData j)) (mem adjOff a) := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0; rfl
  | succ k ih =>
    by_cases hEq : a = k + 1
    · subst hEq; rfl
    · have hkLt : k < n := by omega
      have hStep := (induced_csr_step hG hOwn P).1 ⟨k, hkLt⟩ (hFalse k (by omega) (by omega))
      dsimp only at hStep
      exact hStep.trans (ih (by omega) (by omega) fun u h1 h2 ↦ hFalse u h1 (by omega))

/-! ### `lubyCompactGraphProg`: CREW Induced-Subgraph CSR Compaction -/

private def lubyCompactGraphSetupProg : PRAMProg :=
  .seq (.setReg 1 (.load 0 (.reg 0))) <|
  .seq (.call [.reg 0] [2] [2] [4] prefixSumProg) <|
  .seq (.call [.reg 0] [3, 2] [3] [5] filterProg) <|
  .seq (.call [.reg 0] [0, 1] [4] [6, 7, 8] lubyExtractEdgesProg) <|
  .seq (.allocFill 9 15 (.reg 1)
    (.mul (.load 2 (.load 8 (.reg 15))) (.load 2 (.load 1 (.reg 15))))) <|
  .allocFill 10 15 (.reg 1) (.load 4 (.load 1 (.reg 15)))

private def lubyCompactGraphFinishProg : PRAMProg :=
  .seq (.call [.reg 1] [10, 9] [5] [11] filterProg) <|
  .seq (.call [.reg 1] [9] [6] [12] prefixSumProg) <|
  .seq (.allocFill 13 15 (.reg 0) (.reg 15)) <|
  .seq (.call [.reg 0] [13, 2] [7] [14] filterProg) <|
  .seq (.allocFill 15 15 (.add (.reg 2) (.const 1))
    (.ite (.lt (.reg 15) (.reg 2))
      (.load 12 (.load 0 (.load 14 (.reg 15))))
      (.load 12 (.reg 1)))) <|
  .seq (.copyArrReg 0 15) <|
  .seq (.copyArrReg 1 11) <|
  .seq (.copyArrReg 2 5) <|
  .seq (.copyArrReg 3 14) <|
  .seq (.copyArrReg 4 4) <|
  .seq (.copyArrReg 5 8) <|
  .setReg 0 (.reg 2)

/-- Strict CREW PRAM program compacting a CSR graph `H` onto surviving vertices (`drop[v] = 1`).
Inputs: `env 0 = n_r`, `arr 0 = adjOff`, `arr 1 = adjData`, `arr 2 = drop`, `arr 3 = origId`.
Outputs: `env 0 = n_next`, fresh
- `arr 0 = adjOffNew`, `arr 1 = adjDataNew` (`CSRGraph (H.comap emb)`)
- `arr 2 = origIdNew`, `arr 3 = oldId` (`oldId[k] = emb k`), `arr 4 = newId`
  (`newId[v] = filterCount (drop · = 1) v`), `arr 5 = owner` (length `2 * m_r` CSR owner). -/
def lubyCompactGraphProg : PRAMProg :=
  .seq lubyCompactGraphSetupProg lubyCompactGraphFinishProg

private theorem eval_lubyCompactGraphSetupProg {w n_r : ℕ} {H : SimpleGraph (Fin n_r)}
    [DecidableRel H.Adj] {s : PRAMState}
    (hw : 4 ≤ w)
    (hBound : 16 * (n_r + 2 * H.edgeFinset.card + 2) < 2 ^ w)
    (he0 : s.env 0 = n_r)
    (hFresh : ∀ r ∈ [0, 1, 2, 3], ¬ AllocUnder s.scope s.nextArr (s.arrEnv r))
    (hCSR : CSRGraph H w s.mem (s.arrEnv 0) (s.arrEnv 1))
    (hDrop01 : ∀ v < n_r, s.mem (s.arrEnv 2) v ≤ 1)
    (hOrigFit : ∀ v < n_r, s.mem (s.arrEnv 3) v < 2 ^ w) :
    let m_r := H.edgeFinset.card
    let Pv : ℕ → Bool := fun v ↦ decide (s.mem (s.arrEnv 2) v = 1)
    let n_next := filterCount Pv n_r
    let emb := dropEmb Pv n_r
    ∃ s6 W D R T,
      Eval .crew w lubyCompactGraphSetupProg s s6 W D R T ∧
      s6.scope = s.scope ∧ s.nextArr < s6.nextArr ∧
      s6.env 0 = n_r ∧ s6.env 1 = 2 * m_r ∧ s6.env 2 = n_next ∧
      s6.arrEnv 0 = s.arrEnv 0 ∧ s6.arrEnv 1 = s.arrEnv 1 ∧ s6.arrEnv 2 = s.arrEnv 2 ∧
      (∀ r ∈ [4, 5, 8, 9, 10],
        AllocUnder s.scope s.nextArr (s6.arrEnv r) ∧
        ¬ AllocUnder s6.scope s6.nextArr (s6.arrEnv r)) ∧
      (∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s6.mem aid j = s.mem aid j) ∧
      (∀ v ≤ n_r, s6.mem (s6.arrEnv 4) v = filterCount Pv v) ∧
      (∀ k : Fin n_next, s6.mem (s6.arrEnv 5) k.1 = s.mem (s.arrEnv 3) (emb k).1) ∧
      (∀ v : Fin n_r, ∀ j, s.mem (s.arrEnv 0) v.1 ≤ j → j < s.mem (s.arrEnv 0) (v.1 + 1) →
        s6.mem (s6.arrEnv 8) j = v.1) ∧
      (∀ j < 2 * m_r, s6.mem (s6.arrEnv 9) j =
        if (Pv (s6.mem (s6.arrEnv 8) j) && Pv (s.mem (s.arrEnv 1) j)) then 1 else 0) ∧
      (∀ j < 2 * m_r, s6.mem (s6.arrEnv 10) j = filterCount Pv (s.mem (s.arrEnv 1) j)) ∧
      W ≤ 2500 * (n_r + 2 * m_r + 2) ∧
      D ≤ 1000 * (Nat.clog 2 (n_r + 2 * m_r + 2) + 1) + 150 := by
  intro m_r Pv n_next emb
  have hEnd : s.mem (s.arrEnv 0) n_r = 2 * m_r := hCSR.off_end_eq_two_mul_edges
  have hNnextLe : n_next ≤ n_r := by
    rw [show n_next = filterCount Pv n_r from rfl, filterCount_eq_sum]
    calc _ ≤ ∑ _i ∈ Finset.range n_r, 1 := Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> omega
      _ = n_r := by simp
  have hFresh0 := hFresh 0 (by decide)
  have hFresh1 := hFresh 1 (by decide)
  have hFresh2 := hFresh 2 (by decide)
  have hFresh3 := hFresh 3 (by decide)
  -- Step 1: `reg 1 := adjOff[n_r] = 2 * m_r`
  let s1 := s.setReg 1 (2 * m_r)
  have hs1Nx : s1.nextArr = s.nextArr := rfl
  have hs1Sc : s1.scope = s.scope := rfl
  have hE1 : Eval .crew w (.setReg 1 (.load 0 (.reg 0))) s s1 2 2 _ _ :=
    Eval.setReg_eq
      (WExpr.fits_load (WExpr.fits_reg (by
        rw [he0]; omega)) (by rw [WExpr.eval_reg, he0, hEnd]; omega))
      (by simp [he0, hEnd]) (by funext q; rfl)
  -- Step 2: `call prefixSumProg` on `drop[0..n_r)` → `reg 2 = n_next`, `arr 4 = newId`
  let sc2 : PRAMState :=
    { mem := s1.mem
      env := fun i ↦ ([WExpr.reg 0].map (WExpr.eval w s1.mem s1.arrEnv s1.env)).getD i 0
      arrEnv := fun i ↦ s1.arrEnv ([2].getD i 0)
      scope := s1.nextArr :: s1.scope
      nextArr := 0 }
  have hsc2_0 : sc2.env 0 = n_r := by simp [sc2, s1, he0]
  have hSumDrop : ∀ i ≤ n_r, ∑ j ∈ Finset.range i, s.mem (s.arrEnv 2) j = filterCount Pv i := by
    intro i hi; rw [filterCount_eq_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjn : j < n_r := lt_of_lt_of_le (Finset.mem_range.mp hj) hi
    have h01 := hDrop01 j hjn
    simp only [Pv, decide_eq_true_eq]; split_ifs <;> omega
  rcases eval_prefixSumProg (w := w) (s := sc2) hw (by rw [hsc2_0]; omega)
      (by
        rw [hsc2_0]; change ∑ j ∈ Finset.range n_r, s.mem (s.arrEnv 2) j < 2 ^ w
        rw [hSumDrop n_r (le_refl n_r)]; omega) with
    ⟨sb2, W2, D2, _, _, hEb2, _, _, hsb2A0, hTb2, _, hsb2Tot, hsb2Pref, hW2, hD2⟩
  have hCall2 := Eval.call (mode := .crew) (w := w) (argExprs := [.reg 0]) (arrArgs := [2])
    (retRegs := [2]) (retArrs := [4]) (body := prefixSumProg) (s := s1)
    (fun e he ↦ by
      simp only [List.mem_singleton] at he; subst he
      exact WExpr.fits_reg (by simp [s1, he0]; omega)) hEb2
  set s2 : PRAMState :=
    { s1 with
      mem := sb2.mem
      env := writeRegs s1.env [2] ((List.range 1).map sb2.env)
      arrEnv := writeRegs s1.arrEnv [4] ((List.range 1).map sb2.arrEnv)
      nextArr := s1.nextArr + 1 }
  have hs2Sc : s2.scope = s.scope := rfl
  have hs2Nx : s2.nextArr = s.nextArr + 1 := rfl
  have hs2Pres0 : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s2.mem aid j = s.mem aid j :=
    fun aid j hNA ↦ Eval.mem_eq_of_not_writes hEb2 fun hT ↦
      hNA (AllocUnder.of_child (hTb2 aid j hT))
  have hs2E : s2.env 0 = n_r ∧ s2.env 1 = 2 * m_r ∧ s2.env 2 = n_next := by
    refine ⟨?_, ?_, ?_⟩
    · simp [s2, List.range_one, s1, he0]
    · simp [s2, List.range_one, s1]
    · simp only [s2, writeRegs_cons, writeRegs_nil_left, List.range_one, List.map_cons,
        List.map_nil, Function.update_self, hsb2Tot, hsc2_0]
      exact hSumDrop n_r (le_refl n_r)
  have hs2A : s2.arrEnv 0 = s.arrEnv 0 ∧ s2.arrEnv 1 = s.arrEnv 1 ∧
      s2.arrEnv 2 = s.arrEnv 2 ∧ s2.arrEnv 3 = s.arrEnv 3 ∧ s2.arrEnv 4 = sb2.arrEnv 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [s2, List.range_one, s1]
  have hs2NewId : ∀ v ≤ n_r, s2.mem (sb2.arrEnv 0) v = filterCount Pv v := fun v hv ↦ by
    change sb2.mem (sb2.arrEnv 0) v = _
    rw [hsb2Pref v (by rw [hsc2_0]; exact hv)]
    exact hSumDrop v hv
  -- Step 3: `call filterProg` on `(origId, drop)` → `arr 5 = origIdNew`
  let sc3 : PRAMState :=
    { mem := s2.mem
      env := fun i ↦ ([WExpr.reg 0].map (WExpr.eval w s2.mem s2.arrEnv s2.env)).getD i 0
      arrEnv := fun i ↦ s2.arrEnv ([3, 2].getD i 0)
      scope := s2.nextArr :: s2.scope
      nextArr := 0 }
  have hsc3_0 : sc3.env 0 = n_r := by simp [sc3, hs2E.1]
  rcases eval_filterProg (w := w) (s := sc3) hw (by rw [hsc3_0]; omega)
      (fun hA ↦ by
        have hL := AllocUnder.of_child hA
        change AllocUnder s2.scope s2.nextArr (s2.arrEnv 3) at hL
        rw [hs2Sc, hs2Nx, hs2A.2.2.2.1] at hL
        exact hFresh3 (AllocUnder.mono (by omega) hL))
      (fun hA ↦ by
        have hL := AllocUnder.of_child hA
        change AllocUnder s2.scope s2.nextArr (s2.arrEnv 2) at hL
        rw [hs2Sc, hs2Nx, hs2A.2.2.1] at hL
        exact hFresh2 (AllocUnder.mono (by omega) hL))
      (fun v hv ↦ by
        rw [hsc3_0] at hv; change s2.mem (s2.arrEnv 3) v < 2 ^ w
        rw [hs2A.2.2.2.1, hs2Pres0 _ v hFresh3]; exact hOrigFit v hv)
      (fun v hv ↦ by
        rw [hsc3_0] at hv; change s2.mem (s2.arrEnv 2) v ≤ 1
        rw [hs2A.2.2.1, hs2Pres0 _ v hFresh2]; exact hDrop01 v hv) with
    ⟨sb3, W3, D3, _, _, hEb3, _, _, hsb3A0, hTb3, _, _, hsb3Out, hW3, hD3⟩
  have hCall3 := Eval.call (mode := .crew) (w := w) (argExprs := [.reg 0]) (arrArgs := [3, 2])
    (retRegs := [3]) (retArrs := [5]) (body := filterProg) (s := s2)
    (fun e he ↦ by
      simp only [List.mem_singleton] at he; subst he
      exact WExpr.fits_reg (by rw [hs2E.1]; omega)) hEb3
  set s3 : PRAMState :=
    { s2 with
      mem := sb3.mem
      env := writeRegs s2.env [3] ((List.range 1).map sb3.env)
      arrEnv := writeRegs s2.arrEnv [5] ((List.range 1).map sb3.arrEnv)
      nextArr := s2.nextArr + 1 }
  have hs3Sc : s3.scope = s.scope := rfl
  have hs3Nx : s3.nextArr = s.nextArr + 2 := rfl
  have hs3Pres2 : ∀ aid j, ¬ AllocUnder s2.scope s2.nextArr aid → s3.mem aid j = s2.mem aid j :=
    fun aid j hNA ↦ Eval.mem_eq_of_not_writes hEb3 fun hT ↦
      hNA (AllocUnder.of_child (hTb3 aid j hT))
  have hs3Pres0 : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s3.mem aid j = s.mem aid j :=
    fun aid j hNA ↦
      (hs3Pres2 aid j fun hA ↦ by
        rw [hs2Sc, hs2Nx] at hA; exact hNA (AllocUnder.mono (by omega) hA)).trans
          (hs2Pres0 aid j hNA)
  have hs3E : s3.env 0 = n_r ∧ s3.env 1 = 2 * m_r ∧ s3.env 2 = n_next := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [s3, List.range_one, hs2E.1, hs2E.2.1, hs2E.2.2]
  have hs3A : s3.arrEnv 0 = s.arrEnv 0 ∧ s3.arrEnv 1 = s.arrEnv 1 ∧
      s3.arrEnv 2 = s.arrEnv 2 ∧ s3.arrEnv 4 = sb2.arrEnv 0 ∧ s3.arrEnv 5 = sb3.arrEnv 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [s3, List.range_one, hs2A.1, hs2A.2.1, hs2A.2.2.1, hs2A.2.2.2.2]
  have hs3OrigNew : ∀ k : Fin n_next, s3.mem (sb3.arrEnv 0) k.1 = s.mem (s.arrEnv 3) (emb k).1 :=
    fun k ↦ by
      change sb3.mem (sb3.arrEnv 0) k.1 = _
      have hFl3 : (List.range n_r).filter (fun v ↦ decide (sc3.mem (sc3.arrEnv 1) v ≠ 0)) =
          (List.range n_r).filter Pv := by
        refine List.filter_congr fun v hv ↦ ?_
        have hvn := List.mem_range.mp hv
        change decide (s2.mem (s2.arrEnv 2) v ≠ 0) = decide (s.mem (s.arrEnv 2) v = 1)
        rw [hs2A.2.2.1, hs2Pres0 _ v hFresh2]
        have := hDrop01 v hvn
        by_cases h1 : s.mem (s.arrEnv 2) v = 1
        · simp [h1]
        · simp [h1]; omega
      have hk3 : k.1 < filterCount (fun v ↦ decide (sc3.mem (sc3.arrEnv 1) v ≠ 0)) (sc3.env 0) := by
        rw [hsc3_0]; exact lt_of_lt_of_eq k.2 (congrArg List.length hFl3.symm)
      rw [hsb3Out k.1 hk3]
      have hIeq : ((List.range (sc3.env 0)).filter
          (fun v ↦ decide (sc3.mem (sc3.arrEnv 1) v ≠ 0)))[k.1]'hk3 = (emb k).1 := by
        simp only [hsc3_0, hFl3]; rfl
      rw [hIeq]; change s2.mem (s2.arrEnv 3) (emb k).1 = _
      rw [hs2A.2.2.2.1, hs2Pres0 _ _ hFresh3]
  -- Step 4: `call lubyExtractEdgesProg` → `arr 8 = owner`
  let sc4 : PRAMState :=
    { mem := s3.mem
      env := fun i ↦ ([WExpr.reg 0].map (WExpr.eval w s3.mem s3.arrEnv s3.env)).getD i 0
      arrEnv := fun i ↦ s3.arrEnv ([0, 1].getD i 0)
      scope := s3.nextArr :: s3.scope
      nextArr := 0 }
  have hsc4_0 : sc4.env 0 = n_r := by simp [sc4, hs3E.1]
  have hCSR3 : CSRGraph H w sc4.mem (sc4.arrEnv 0) (sc4.arrEnv 1) := by
    change CSRGraph H w s3.mem (s3.arrEnv 0) (s3.arrEnv 1)
    rw [hs3A.1, hs3A.2.1]
    exact ⟨by rw [hs3Pres0 _ 0 hFresh0]; exact hCSR.off_zero,
      fun v ↦ by rw [hs3Pres0 _ _ hFresh0, hs3Pres0 _ _ hFresh0]; exact hCSR.off_succ v,
      by rw [hs3Pres0 _ _ hFresh0]; exact hCSR.total_lt,
      hCSR.n_lt,
      fun v k h1 h2 ↦ by
        rw [hs3Pres0 _ _ hFresh0] at h1 h2; rw [hs3Pres0 _ _ hFresh1]
        exact hCSR.adj_mem v k h1 h2,
      fun v k₁ k₂ h1 h2 h3 h4 hEq ↦ by
        rw [hs3Pres0 _ _ hFresh0] at h1 h2 h3 h4
        rw [hs3Pres0 _ _ hFresh1, hs3Pres0 _ _ hFresh1] at hEq
        exact hCSR.adj_nodup v k₁ k₂ h1 h2 h3 h4 hEq⟩
  rcases eval_lubyExtractEdgesProg (w := w) (n_r := n_r) (H := H) (s := sc4) hw (by omega)
      hsc4_0
      (fun hA ↦ by
        have hL := AllocUnder.of_child hA
        change AllocUnder s3.scope s3.nextArr (s3.arrEnv 0) at hL
        rw [hs3Sc, hs3Nx, hs3A.1] at hL
        exact hFresh0 (AllocUnder.mono (by omega) hL))
      (fun hA ↦ by
        have hL := AllocUnder.of_child hA
        change AllocUnder s3.scope s3.nextArr (s3.arrEnv 1) at hL
        rw [hs3Sc, hs3Nx, hs3A.2.1] at hL
        exact hFresh1 (AllocUnder.mono (by omega) hL))
      hCSR3 with
    ⟨sb4, W4, D4, _, _, hEb4, _, _, _, hsb4A02, hsb4Pres, hsb4Own, _, _, _, hW4, hD4⟩
  have hCall4 := Eval.call (mode := .crew) (w := w) (argExprs := [.reg 0]) (arrArgs := [0, 1])
    (retRegs := [4]) (retArrs := [6, 7, 8]) (body := lubyExtractEdgesProg) (s := s3)
    (fun e he ↦ by
      simp only [List.mem_singleton] at he; subst he
      exact WExpr.fits_reg (by rw [hs3E.1]; omega)) hEb4
  set s4 : PRAMState :=
    { s3 with
      mem := sb4.mem
      env := writeRegs s3.env [4] ((List.range 1).map sb4.env)
      arrEnv := writeRegs s3.arrEnv [6, 7, 8] ((List.range 3).map sb4.arrEnv)
      nextArr := s3.nextArr + 1 }
  have hs4Sc : s4.scope = s.scope := rfl
  have hs4Nx : s4.nextArr = s.nextArr + 3 := rfl
  have hs4Pres3 : ∀ aid j, ¬ AllocUnder s3.scope s3.nextArr aid → s4.mem aid j = s3.mem aid j :=
    fun aid j hNA ↦ hsb4Pres aid j fun hA ↦ hNA (AllocUnder.of_child hA)
  have hs4Pres0 : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s4.mem aid j = s.mem aid j :=
    fun aid j hNA ↦
      (hs4Pres3 aid j fun hA ↦ by
        rw [hs3Sc, hs3Nx] at hA; exact hNA (AllocUnder.mono (by omega) hA)).trans
          (hs3Pres0 aid j hNA)
  have hs4E : s4.env 0 = n_r ∧ s4.env 1 = 2 * m_r ∧ s4.env 2 = n_next := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [s4, List.range_one, hs3E.1, hs3E.2.1, hs3E.2.2]
  have hs4A : s4.arrEnv 0 = s.arrEnv 0 ∧ s4.arrEnv 1 = s.arrEnv 1 ∧
      s4.arrEnv 2 = s.arrEnv 2 ∧ s4.arrEnv 4 = sb2.arrEnv 0 ∧
      s4.arrEnv 5 = sb3.arrEnv 0 ∧ s4.arrEnv 8 = sb4.arrEnv 2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [s4, List.range_succ, hs3A.1, hs3A.2.1, hs3A.2.2.1, hs3A.2.2.2.1, hs3A.2.2.2.2]
  have hs4Own : ∀ v : Fin n_r, ∀ j,
      s.mem (s.arrEnv 0) v.1 ≤ j → j < s.mem (s.arrEnv 0) (v.1 + 1) →
      s4.mem (sb4.arrEnv 2) j = v.1 := fun v j h1 h2 ↦ by
    have h1' : sc4.mem (sc4.arrEnv 0) v.1 ≤ j := by
      change s3.mem (s3.arrEnv 0) v.1 ≤ j; rw [hs3A.1, hs3Pres0 _ _ hFresh0]; exact h1
    have h2' : j < sc4.mem (sc4.arrEnv 0) (v.1 + 1) := by
      change j < s3.mem (s3.arrEnv 0) (v.1 + 1); rw [hs3A.1, hs3Pres0 _ _ hFresh0]; exact h2
    exact hsb4Own v j h1' h2'
  have hs4OwnLt : ∀ j < 2 * m_r, s4.mem (sb4.arrEnv 2) j < n_r := fun j hj ↦ by
    rcases (hCSR.existsUnique_owner (hEnd.symm ▸ hj)).exists with ⟨v, hv1, hv2⟩
    rw [hs4Own v j hv1 hv2]; exact v.isLt
  have hs4AdjLt : ∀ j < 2 * m_r, s.mem (s.arrEnv 1) j < n_r := fun j hj ↦ by
    rcases (hCSR.existsUnique_owner (hEnd.symm ▸ hj)).exists with ⟨v, hv1, hv2⟩
    exact (hCSR.adj_mem v j hv1 hv2).1
  have hs4NewId : ∀ v ≤ n_r, s4.mem (sb2.arrEnv 0) v = filterCount Pv v := fun v hv ↦ by
    rw [hs4Pres3 _ v (by
          rw [hs3Sc, hs3Nx]
          exact fun hA ↦ not_allocUnder_succ_of_child hsb2A0 (AllocUnder.mono (by omega) hA)),
      hs3Pres2 _ v (not_allocUnder_succ_of_child hsb2A0)]
    exact hs2NewId v hv
  -- Step 5: `allocFill 9` for `keepEdge[j] := drop[owner[j]] * drop[adjData[j]]`
  let Pe : ℕ → Bool := fun j ↦ Pv (s4.mem (sb4.arrEnv 2) j) && Pv (s.mem (s.arrEnv 1) j)
  rcases allocFill_step (mode := .crew) (w := w) (arrReg := 9) (var := 15)
      (countExpr := .reg 1)
      (valExpr := .mul (.load 2 (.load 8 (.reg 15))) (.load 2 (.load 1 (.reg 15)))) (s := s4)
      (WExpr.fits_reg (by rw [hs4E.2.1]; omega))
      (fun j hj ↦ by
        have hjm : j < 2 * m_r := by simpa [hs4E.2.1] using hj
        have hoLt := hs4OwnLt j hjm; have haLt := hs4AdjLt j hjm
        have hdO := hDrop01 _ hoLt; have hdA := hDrop01 _ haLt
        have hL8 : (WExpr.load 8 (.reg 15)).Fits w s4.mem s4.arrEnv (Function.update s4.env 15 j) :=
          WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by simp only [WExpr.eval_reg, Function.update_self, hs4A.2.2.2.2.2]; omega)
        have hL1 : (WExpr.load 1 (.reg 15)).Fits w s4.mem s4.arrEnv (Function.update s4.env 15 j) :=
          WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by simp only [WExpr.eval_reg, Function.update_self, hs4A.2.1,
                hs4Pres0 _ j hFresh1]; omega)
        refine ⟨by omega, WExpr.fits_mul
          (WExpr.fits_load hL8 (by
            simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self, hs4A.2.2.1,
                hs4A.2.2.2.2.2, hs4Pres0 _ _ hFresh2]; omega))
          (WExpr.fits_load hL1 (by
            simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self, hs4A.2.2.1, hs4A.2.1,
                hs4Pres0 _ _ hFresh1, hs4Pres0 _ _ hFresh2]; omega))
          (by
            simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self, hs4A.2.2.1, hs4A.2.1,
                hs4A.2.2.2.2.2, hs4Pres0 _ _ hFresh1, hs4Pres0 _ _ hFresh2]
            have : s.mem (s.arrEnv 2) (s4.mem (sb4.arrEnv 2) j) *
                s.mem (s.arrEnv 2) (s.mem (s.arrEnv 1) j) ≤ 1 := Nat.mul_le_mul hdO hdA
            omega)⟩) with
    ⟨s5, hE5, hs5Sc, hs5Nx, hs5A9, hs5AOth, hs5E, hs5W, hs5O, _, _⟩
  have hs5Pres4 : ∀ aid j, ¬ AllocUnder s4.scope s4.nextArr aid → s5.mem aid j = s4.mem aid j :=
    fun aid j hNA ↦ hs5O aid j (AllocUnder.ne_of_not hNA (AllocUnder.self _ _))
  have hs5Pres0 : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s5.mem aid j = s.mem aid j :=
    fun aid j hNA ↦
      (hs5Pres4 aid j fun hA ↦ by
        rw [hs4Sc, hs4Nx] at hA; exact hNA (AllocUnder.mono (by omega) hA)).trans
          (hs4Pres0 aid j hNA)
  have hs5Keep : ∀ j < 2 * m_r, s5.mem ((s.nextArr + 3) :: s.scope) j = if Pe j then 1 else 0 :=
    fun j hj ↦ by
      have hEq : s4.nextArr :: s4.scope = (s.nextArr + 3) :: s.scope := rfl
      rw [← hEq, hs5W j (by simpa [hs4E.2.1] using hj)]
      simp only [WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop, WordBinOp.eval_mul,
          Function.update_self, hs4A.2.2.1, hs4A.2.1, hs4A.2.2.2.2.2, hs4Pres0 _ _ hFresh1,
          hs4Pres0 _ _ hFresh2]
      have hdO := hDrop01 _ (hs4OwnLt j hj); have hdA := hDrop01 _ (hs4AdjLt j hj)
      simp only [Pe, Pv, Bool.and_eq_true, decide_eq_true_eq]
      by_cases h1 : s.mem (s.arrEnv 2) (s4.mem (sb4.arrEnv 2) j) = 1 <;>
        by_cases h2 : s.mem (s.arrEnv 2) (s.mem (s.arrEnv 1) j) = 1 <;>
        simp [h1, h2] <;> omega
  -- Step 6: `allocFill 10` for `mappedAdj[j] := newId[adjData[j]]`
  rcases allocFill_step (mode := .crew) (w := w) (arrReg := 10) (var := 15)
      (countExpr := .reg 1) (valExpr := .load 4 (.load 1 (.reg 15))) (s := s5)
      (WExpr.fits_reg (by rw [hs5E, hs4E.2.1]; omega))
      (fun j hj ↦ by
        have hjm : j < 2 * m_r := by simpa [hs5E, hs4E.2.1] using hj
        have haLt := hs4AdjLt j hjm
        have hL1 : (WExpr.load 1 (.reg 15)).Fits w s5.mem s5.arrEnv (Function.update s5.env 15 j) :=
          WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by simp only [WExpr.eval_reg, Function.update_self, hs5AOth 1 (by omega), hs4A.2.1,
                hs5Pres0 _ j hFresh1]; omega)
        have hN4 : s5.mem (sb2.arrEnv 0) (s.mem (s.arrEnv 1) j) =
            filterCount Pv (s.mem (s.arrEnv 1) j) := by
          rw [hs5Pres4 _ _ (by
            rw [hs4Sc, hs4Nx]
            exact fun hA ↦ not_allocUnder_succ_of_child hsb2A0 (AllocUnder.mono (by omega) hA))]
          exact hs4NewId _ (le_of_lt haLt)
        have hFcLe : filterCount Pv (s.mem (s.arrEnv 1) j) ≤ n_next :=
          filterCount_mono Pv (le_of_lt haLt)
        exact ⟨by omega, WExpr.fits_load hL1 (by
          simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self, hs5AOth 1 (by omega),
              hs5AOth 4 (by omega), hs4A.2.1, hs4A.2.2.2.1, hs5Pres0 _ j hFresh1,
              hN4]; omega)⟩) with
    ⟨s6, hE6, hs6Sc, hs6Nx, hs6A10, hs6AOth, hs6E, hs6W, hs6O, _, _⟩
  have hs6Pres5 : ∀ aid j, ¬ AllocUnder s5.scope s5.nextArr aid → s6.mem aid j = s5.mem aid j :=
    fun aid j hNA ↦ hs6O aid j (AllocUnder.ne_of_not hNA (AllocUnder.self _ _))
  have hs6Sc' : s6.scope = s.scope := hs6Sc.trans (hs5Sc.trans hs4Sc)
  have hs6Nx' : s6.nextArr = s.nextArr + 5 := by omega
  have hs6Pres0 : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s6.mem aid j = s.mem aid j :=
    fun aid j hNA ↦
      (hs6Pres5 aid j fun hA ↦ by
        rw [hs5Sc, hs4Sc, hs5Nx, hs4Nx] at hA
        exact hNA (AllocUnder.mono (by omega) hA)).trans (hs5Pres0 aid j hNA)
  have hs6A9 : s6.arrEnv 9 = (s.nextArr + 3) :: s.scope := by
    rw [hs6AOth 9 (by omega), hs5A9, hs4Sc, hs4Nx]
  have hs6A10' : s6.arrEnv 10 = (s.nextArr + 4) :: s.scope := by
    rw [hs6A10, hs5Sc, hs4Sc, hs5Nx, hs4Nx]
  have hs6A4 : s6.arrEnv 4 = sb2.arrEnv 0 := by
    rw [hs6AOth 4 (by omega), hs5AOth 4 (by omega), hs4A.2.2.2.1]
  have hs6A5 : s6.arrEnv 5 = sb3.arrEnv 0 := by
    rw [hs6AOth 5 (by omega), hs5AOth 5 (by omega), hs4A.2.2.2.2.1]
  have hs6A8 : s6.arrEnv 8 = sb4.arrEnv 2 := by
    rw [hs6AOth 8 (by omega), hs5AOth 8 (by omega), hs4A.2.2.2.2.2]
  have hs6OwnEq : ∀ j, s6.mem (s6.arrEnv 8) j = s4.mem (sb4.arrEnv 2) j := fun j ↦ by
    have hA4 := hsb4A02 2 (by decide)
    rw [hs6A8,
      hs6Pres5 _ j (by
        rw [hs5Sc, hs4Sc, hs5Nx, hs4Nx]
        exact fun hA ↦ not_allocUnder_succ_of_child hA4 (AllocUnder.mono (by omega) hA)),
      hs5Pres4 _ j (by
        rw [hs4Sc, hs4Nx]
        exact not_allocUnder_succ_of_child hA4)]
  refine ⟨s6, _, _, _, _,
    Eval.seq hE1 (Eval.seq hCall2 (Eval.seq hCall3 (Eval.seq hCall4 (Eval.seq hE5 hE6)))),
    hs6Sc', by omega,
    by rw [hs6E, hs5E]; exact hs4E.1, by rw [hs6E, hs5E]; exact hs4E.2.1,
    by rw [hs6E, hs5E]; exact hs4E.2.2,
    by rw [hs6AOth 0 (by omega), hs5AOth 0 (by omega), hs4A.1],
    by rw [hs6AOth 1 (by omega), hs5AOth 1 (by omega), hs4A.2.1],
    by rw [hs6AOth 2 (by omega), hs5AOth 2 (by omega), hs4A.2.2.1],
    fun r hr ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rw [hs6Sc', hs6Nx']
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · rw [hs6A4]
        exact ⟨AllocUnder.of_child hsb2A0,
          fun hA ↦ not_allocUnder_succ_of_child hsb2A0 (AllocUnder.mono (by omega) hA)⟩
      · rw [hs6A5]
        exact ⟨AllocUnder.mono (by omega) (AllocUnder.of_child hsb3A0),
          fun hA ↦ not_allocUnder_succ_of_child hsb3A0 (AllocUnder.mono (by omega) hA)⟩
      · rw [hs6A8]
        have hA4 := hsb4A02 2 (by decide)
        exact ⟨AllocUnder.mono (by omega) (AllocUnder.of_child hA4),
          fun hA ↦ not_allocUnder_succ_of_child hA4 (AllocUnder.mono (by omega) hA)⟩
      · rw [hs6A9]
        exact ⟨AllocUnder.mono (by omega) (AllocUnder.self _ _),
          not_allocUnder_cons_of_lt (by omega)⟩
      · rw [hs6A10']
        exact ⟨AllocUnder.mono (by omega) (AllocUnder.self _ _),
          not_allocUnder_cons_of_lt (by omega)⟩,
    hs6Pres0,
    fun v hv ↦ by
      rw [hs6A4,
        hs6Pres5 _ v (by
          rw [hs5Sc, hs4Sc, hs5Nx, hs4Nx]
          exact fun hA ↦ not_allocUnder_succ_of_child hsb2A0 (AllocUnder.mono (by omega) hA)),
        hs5Pres4 _ v (by
          rw [hs4Sc, hs4Nx]
          exact fun hA ↦ not_allocUnder_succ_of_child hsb2A0 (AllocUnder.mono (by omega) hA))]
      exact hs4NewId v hv,
    fun k ↦ by
      rw [hs6A5,
        hs6Pres5 _ k.1 (by
          rw [hs5Sc, hs4Sc, hs5Nx, hs4Nx]
          exact fun hA ↦ not_allocUnder_succ_of_child hsb3A0 (AllocUnder.mono (by omega) hA)),
        hs5Pres4 _ k.1 (by
          rw [hs4Sc, hs4Nx]
          exact fun hA ↦ not_allocUnder_succ_of_child hsb3A0 (AllocUnder.mono (by omega) hA)),
        hs4Pres3 _ k.1 (by
          rw [hs3Sc, hs3Nx]; exact not_allocUnder_succ_of_child hsb3A0)]
      exact hs3OrigNew k,
    fun v j h1 h2 ↦ by rw [hs6OwnEq j]; exact hs4Own v j h1 h2,
    fun j hj ↦ by
      rw [hs6OwnEq j, hs6A9, hs6Pres5 _ j (by
        rw [hs5Sc, hs4Sc, hs5Nx, hs4Nx]; exact not_allocUnder_cons_of_lt (by omega))]
      exact hs5Keep j hj,
    fun j hj ↦ by
      rw [hs6A10', ← show s5.nextArr :: s5.scope = (s.nextArr + 4) :: s.scope by
            rw [hs5Sc, hs4Sc, hs5Nx, hs4Nx],
        hs6W j (by simpa [hs5E, hs4E.2.1] using hj)]
      simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self, hs5AOth 1 (by omega),
          hs5AOth 4 (by omega), hs4A.2.1, hs4A.2.2.2.1, hs5Pres0 _ j hFresh1]
      rw [hs5Pres4 _ _ (by
        rw [hs4Sc, hs4Nx]
        exact fun hA ↦ not_allocUnder_succ_of_child hsb2A0 (AllocUnder.mono (by omega) hA))]
      exact hs4NewId _ (le_of_lt (hs4AdjLt j hj)),
    ?_, ?_⟩
  · rw [hsc2_0] at hW2; rw [hsc3_0] at hW3
    have hL5 : (WExpr.reg 1).eval w s4.mem s4.arrEnv s4.env = 2 * m_r := hs4E.2.1
    have hL6 : (WExpr.reg 1).eval w s5.mem s5.arrEnv s5.env = 2 * m_r := by
      simp [hs5E, hs4E.2.1]
    rw [hL5, hL6]
    simp
    omega
  · rw [hsc2_0] at hD2; rw [hsc3_0] at hD3
    have hC1 : Nat.clog 2 n_r ≤ Nat.clog 2 (n_r + 2 * m_r + 2) := Nat.clog_mono_right 2 (by omega)
    have hC2 : Nat.clog 2 (2 * H.edgeFinset.card) ≤ Nat.clog 2 (n_r + 2 * m_r + 2) :=
      Nat.clog_mono_right 2 (by omega)
    simp
    omega

private theorem eval_lubyCompactGraphFinishProg {w n_r : ℕ} {H : SimpleGraph (Fin n_r)}
    [DecidableRel H.Adj] {s s6 : PRAMState}
    (hw : 4 ≤ w)
    (hBound : 16 * (n_r + 2 * H.edgeFinset.card + 2) < 2 ^ w)
    (hFresh : ∀ r ∈ [0, 1, 2, 3], ¬ AllocUnder s.scope s.nextArr (s.arrEnv r))
    (hCSR : CSRGraph H w s.mem (s.arrEnv 0) (s.arrEnv 1))
    (hDrop01 : ∀ v < n_r, s.mem (s.arrEnv 2) v ≤ 1)
    (hs6Sc : s6.scope = s.scope) (hs6Nx : s.nextArr < s6.nextArr)
    (hs6E0 : s6.env 0 = n_r) (hs6E1 : s6.env 1 = 2 * H.edgeFinset.card)
    (hs6E2 : s6.env 2 = filterCount (fun v ↦ decide (s.mem (s.arrEnv 2) v = 1)) n_r)
    (hs6A0 : s6.arrEnv 0 = s.arrEnv 0) (hs6A2 : s6.arrEnv 2 = s.arrEnv 2)
    (hs6Alloc : ∀ r ∈ [4, 5, 8, 9, 10],
      AllocUnder s.scope s.nextArr (s6.arrEnv r) ∧
      ¬ AllocUnder s6.scope s6.nextArr (s6.arrEnv r))
    (hs6Pres0 : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s6.mem aid j = s.mem aid j)
    (hs6NewId : ∀ v ≤ n_r, s6.mem (s6.arrEnv 4) v =
      filterCount (fun v ↦ decide (s.mem (s.arrEnv 2) v = 1)) v)
    (hs6OrigNew : ∀ k : Fin (filterCount (fun v ↦ decide (s.mem (s.arrEnv 2) v = 1)) n_r),
      s6.mem (s6.arrEnv 5) k.1 =
        s.mem (s.arrEnv 3) (dropEmb (fun v ↦ decide (s.mem (s.arrEnv 2) v = 1)) n_r k).1)
    (hs6Own : ∀ v : Fin n_r, ∀ j,
      s.mem (s.arrEnv 0) v.1 ≤ j → j < s.mem (s.arrEnv 0) (v.1 + 1) →
      s6.mem (s6.arrEnv 8) j = v.1)
    (hs6Keep : ∀ j < 2 * H.edgeFinset.card, s6.mem (s6.arrEnv 9) j =
      if (decide (s.mem (s.arrEnv 2) (s6.mem (s6.arrEnv 8) j) = 1) &&
          decide (s.mem (s.arrEnv 2) (s.mem (s.arrEnv 1) j) = 1)) then 1 else 0)
    (hs6Map : ∀ j < 2 * H.edgeFinset.card, s6.mem (s6.arrEnv 10) j =
      filterCount (fun v ↦ decide (s.mem (s.arrEnv 2) v = 1)) (s.mem (s.arrEnv 1) j)) :
    let m_r := H.edgeFinset.card
    let Pv : ℕ → Bool := fun v ↦ decide (s.mem (s.arrEnv 2) v = 1)
    let n_next := filterCount Pv n_r
    let emb := dropEmb Pv n_r
    ∃ s' W D R T,
      Eval .crew w lubyCompactGraphFinishProg s6 s' W D R T ∧
      s'.scope = s.scope ∧ s.nextArr < s'.nextArr ∧
      s'.env 0 = n_next ∧
      (∀ r ∈ [0, 1, 2, 3, 4, 5], AllocUnder s.scope s.nextArr (s'.arrEnv r)) ∧
      (∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s'.mem aid j = s.mem aid j) ∧
      CSRGraph (H.comap emb) w s'.mem (s'.arrEnv 0) (s'.arrEnv 1) ∧
      (∀ k : Fin n_next, s'.mem (s'.arrEnv 2) k.1 = s.mem (s.arrEnv 3) (emb k).1) ∧
      (∀ k : Fin n_next, s'.mem (s'.arrEnv 3) k.1 = (emb k).1) ∧
      (∀ v ≤ n_r, s'.mem (s'.arrEnv 4) v = filterCount Pv v) ∧
      (∀ v : Fin n_r, ∀ j, s.mem (s.arrEnv 0) v.1 ≤ j → j < s.mem (s.arrEnv 0) (v.1 + 1) →
        s'.mem (s'.arrEnv 5) j = v.1) ∧
      W ≤ 2000 * (n_r + 2 * m_r + 2) ∧
      D ≤ 800 * (Nat.clog 2 (n_r + 2 * m_r + 2) + 1) + 150 := by
  intro m_r Pv n_next emb
  have hEnd : s.mem (s.arrEnv 0) n_r = 2 * m_r := hCSR.off_end_eq_two_mul_edges
  have hNnextLe : n_next ≤ n_r := by
    rw [show n_next = filterCount Pv n_r from rfl, filterCount_eq_sum]
    calc _ ≤ ∑ _i ∈ Finset.range n_r, 1 := Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> omega
      _ = n_r := by simp
  have hFresh0 := hFresh 0 (by decide)
  have hFresh1 := hFresh 1 (by decide)
  have hFresh2 := hFresh 2 (by decide)
  have hAdjLt : ∀ j < 2 * m_r, s.mem (s.arrEnv 1) j < n_r := fun j hj ↦ by
    rcases (hCSR.existsUnique_owner (hEnd.symm ▸ hj)).exists with ⟨v, hv1, hv2⟩
    exact (hCSR.adj_mem v j hv1 hv2).1
  let Pe : ℕ → Bool := fun j ↦ Pv (s6.mem (s6.arrEnv 8) j) && Pv (s.mem (s.arrEnv 1) j)
  -- Step 7: `call filterProg` on `(mappedAdj, keepEdge)` → `arr 11 = adjDataNew`
  let sc7 : PRAMState :=
    { mem := s6.mem
      env := fun i ↦ ([WExpr.reg 1].map (WExpr.eval w s6.mem s6.arrEnv s6.env)).getD i 0
      arrEnv := fun i ↦ s6.arrEnv ([10, 9].getD i 0)
      scope := s6.nextArr :: s6.scope
      nextArr := 0 }
  have hsc7_0 : sc7.env 0 = 2 * m_r := by simp [sc7, hs6E1]; rfl
  rcases eval_filterProg (w := w) (s := sc7) hw (by rw [hsc7_0]; omega)
      (fun hA ↦ (hs6Alloc 10 (by decide)).2 (AllocUnder.of_child hA))
      (fun hA ↦ (hs6Alloc 9 (by decide)).2 (AllocUnder.of_child hA))
      (fun j hj ↦ by
        rw [hsc7_0] at hj; change s6.mem (s6.arrEnv 10) j < 2 ^ w
        rw [hs6Map j hj]
        change filterCount Pv (s.mem (s.arrEnv 1) j) < 2 ^ w
        have hLe : filterCount Pv (s.mem (s.arrEnv 1) j) ≤ n_next :=
          filterCount_mono Pv (le_of_lt (hAdjLt j hj))
        omega)
      (fun j hj ↦ by
        rw [hsc7_0] at hj; change s6.mem (s6.arrEnv 9) j ≤ 1
        rw [hs6Keep j hj]; split_ifs <;> omega) with
    ⟨sb7, W7, D7, _, _, hEb7, _, _, hsb7A0, hTb7, _, _, hsb7Out, hW7, hD7⟩
  have hCall7 := Eval.call (mode := .crew) (w := w) (argExprs := [.reg 1]) (arrArgs := [10, 9])
    (retRegs := [5]) (retArrs := [11]) (body := filterProg) (s := s6)
    (fun e he ↦ by
      simp only [List.mem_singleton] at he; subst he
      exact WExpr.fits_reg (by rw [hs6E1]; omega)) hEb7
  set s7 : PRAMState :=
    { s6 with
      mem := sb7.mem
      env := writeRegs s6.env [5] ((List.range 1).map sb7.env)
      arrEnv := writeRegs s6.arrEnv [11] ((List.range 1).map sb7.arrEnv)
      nextArr := s6.nextArr + 1 }
  have hs7Sc : s7.scope = s6.scope := rfl
  have hs7Nx : s7.nextArr = s6.nextArr + 1 := rfl
  have hs7Pres6 : ∀ aid j, ¬ AllocUnder s6.scope s6.nextArr aid → s7.mem aid j = s6.mem aid j :=
    fun aid j hNA ↦ Eval.mem_eq_of_not_writes hEb7 fun hT ↦
      hNA (AllocUnder.of_child (hTb7 aid j hT))
  -- Step 8: `call prefixSumProg` on `keepEdge[0..2*m_r)` → `arr 12 = edgePref`
  let sc8 : PRAMState :=
    { mem := s7.mem
      env := fun i ↦ ([WExpr.reg 1].map (WExpr.eval w s7.mem s7.arrEnv s7.env)).getD i 0
      arrEnv := fun i ↦ s7.arrEnv ([9].getD i 0)
      scope := s7.nextArr :: s7.scope
      nextArr := 0 }
  have hsc8_0 : sc8.env 0 = 2 * m_r := by
    simp [sc8, s7, List.range_one, hs6E1]; rfl
  have hs7Keep : ∀ j < 2 * m_r, s7.mem (s7.arrEnv 9) j = if Pe j then 1 else 0 := fun j hj ↦ by
    have ha9 : s7.arrEnv 9 = s6.arrEnv 9 := by simp [s7, List.range_one]
    rw [ha9, hs7Pres6 _ j (hs6Alloc 9 (by decide)).2]
    exact hs6Keep j hj
  have hSumKe : ∀ i ≤ 2 * m_r, ∑ j ∈ Finset.range i, s7.mem (s7.arrEnv 9) j = filterCount Pe i := by
    intro i hi; rw [filterCount_eq_sum]
    refine Finset.sum_congr rfl fun j hj ↦ hs7Keep j (lt_of_lt_of_le (Finset.mem_range.mp hj) hi)
  have hFcPeLe : ∀ i ≤ 2 * m_r, filterCount Pe i ≤ 2 * m_r := fun i hi ↦ by
    have h1 := filterCount_mono Pe hi
    have h2 : filterCount Pe (2 * m_r) ≤ 2 * m_r := by
      rw [filterCount_eq_sum]
      calc _ ≤ ∑ _j ∈ Finset.range (2 * m_r), 1 :=
            Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> omega
        _ = 2 * m_r := by simp
    omega
  rcases eval_prefixSumProg (w := w) (s := sc8) hw (by rw [hsc8_0]; omega)
      (by
        rw [hsc8_0]; change ∑ j ∈ Finset.range (2 * m_r), s7.mem (s7.arrEnv 9) j < 2 ^ w
        rw [hSumKe (2 * m_r) (le_refl _)]; have := hFcPeLe (2 * m_r) (le_refl _); omega) with
    ⟨sb8, W8, D8, _, _, hEb8, _, _, hsb8A0, hTb8, _, _, hsb8Pref, hW8, hD8⟩
  have hCall8 := Eval.call (mode := .crew) (w := w) (argExprs := [.reg 1]) (arrArgs := [9])
    (retRegs := [6]) (retArrs := [12]) (body := prefixSumProg) (s := s7)
    (fun e he ↦ by
      simp only [List.mem_singleton] at he; subst he
      exact WExpr.fits_reg (by simp [s7, List.range_one, hs6E1]; omega)) hEb8
  set s8 : PRAMState :=
    { s7 with
      mem := sb8.mem
      env := writeRegs s7.env [6] ((List.range 1).map sb8.env)
      arrEnv := writeRegs s7.arrEnv [12] ((List.range 1).map sb8.arrEnv)
      nextArr := s7.nextArr + 1 }
  have hs8Sc : s8.scope = s6.scope := rfl
  have hs8Nx : s8.nextArr = s6.nextArr + 2 := rfl
  have hs8Pres7 : ∀ aid j, ¬ AllocUnder s7.scope s7.nextArr aid → s8.mem aid j = s7.mem aid j :=
    fun aid j hNA ↦ Eval.mem_eq_of_not_writes hEb8 fun hT ↦
      hNA (AllocUnder.of_child (hTb8 aid j hT))
  have hs8Pres6 : ∀ aid j, ¬ AllocUnder s6.scope s6.nextArr aid → s8.mem aid j = s6.mem aid j :=
    fun aid j hNA ↦
      (hs8Pres7 aid j fun hA ↦ by
        rw [hs7Sc, hs7Nx] at hA; exact hNA (AllocUnder.mono (by omega) hA)).trans
          (hs7Pres6 aid j hNA)
  have hs8E0 : s8.env 0 = n_r := by simp [s8, s7, List.range_one, hs6E0]
  have hs8E1 : s8.env 1 = 2 * m_r := by simp [s8, s7, List.range_one, hs6E1]; rfl
  have hs8E2 : s8.env 2 = n_next := by simp [s8, s7, List.range_one, hs6E2]; rfl
  have hs8Pref : ∀ i ≤ 2 * m_r, s8.mem (sb8.arrEnv 0) i = filterCount Pe i := fun i hi ↦ by
    change sb8.mem (sb8.arrEnv 0) i = _
    rw [hsb8Pref i (by rw [hsc8_0]; exact hi)]
    exact hSumKe i hi
  -- Step 9: `allocFill 13` for `iota[v] := v` (length `n_r`)
  rcases allocFill_step (mode := .crew) (w := w) (arrReg := 13) (var := 15)
      (countExpr := .reg 0) (valExpr := .reg 15) (s := s8)
      (WExpr.fits_reg (by rw [hs8E0]; omega))
      (fun v hv ↦ by
        have hvn : v < n_r := by simpa [hs8E0] using hv
        exact ⟨by omega, WExpr.fits_reg (by simp; omega)⟩) with
    ⟨s9, hE9, hs9Sc, hs9Nx, hs9A13, hs9AOth, hs9E, hs9W, hs9O, _, _⟩
  have hs9Sc' : s9.scope = s6.scope := hs9Sc
  have hs9Nx' : s9.nextArr = s6.nextArr + 3 := by omega
  have hs9Pres8 : ∀ aid j, ¬ AllocUnder s8.scope s8.nextArr aid → s9.mem aid j = s8.mem aid j :=
    fun aid j hNA ↦ hs9O aid j (AllocUnder.ne_of_not hNA (AllocUnder.self _ _))
  have hs9Pres6 : ∀ aid j, ¬ AllocUnder s6.scope s6.nextArr aid → s9.mem aid j = s6.mem aid j :=
    fun aid j hNA ↦
      (hs9Pres8 aid j fun hA ↦ by
        rw [hs8Sc, hs8Nx] at hA; exact hNA (AllocUnder.mono (by omega) hA)).trans
          (hs8Pres6 aid j hNA)
  have hs9Pres0 : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s9.mem aid j = s.mem aid j :=
    fun aid j hNA ↦
      (hs9Pres6 aid j fun hA ↦ by
        rw [hs6Sc] at hA; exact hNA (AllocUnder.mono (by omega) hA)).trans (hs6Pres0 aid j hNA)
  -- Step 10: `call filterProg` on `(iota, drop)` → `arr 14 = oldId`
  let sc10 : PRAMState :=
    { mem := s9.mem
      env := fun i ↦ ([WExpr.reg 0].map (WExpr.eval w s9.mem s9.arrEnv s9.env)).getD i 0
      arrEnv := fun i ↦ s9.arrEnv ([13, 2].getD i 0)
      scope := s9.nextArr :: s9.scope
      nextArr := 0 }
  have hsc10_0 : sc10.env 0 = n_r := by simp [sc10, hs9E, hs8E0]
  have hs9A2 : s9.arrEnv 2 = s.arrEnv 2 := by
    rw [hs9AOth 2 (by omega)]; simp [s8, s7, List.range_one, hs6A2]
  have hs9Iota : ∀ v < n_r, s9.mem (s9.arrEnv 13) v = v := fun v hv ↦ by
    rw [hs9A13, hs9W v (by simpa [hs8E0] using hv)]
    simp
  rcases eval_filterProg (w := w) (s := sc10) hw (by rw [hsc10_0]; omega)
      (fun hA ↦ by
        have hL := AllocUnder.of_child hA
        change AllocUnder s9.scope s9.nextArr (s9.arrEnv 13) at hL
        rw [hs9A13, hs9Sc', hs9Nx', hs8Sc, hs8Nx] at hL
        exact not_allocUnder_cons_of_lt (by omega) hL)
      (fun hA ↦ by
        have hL := AllocUnder.of_child hA
        change AllocUnder s9.scope s9.nextArr (s9.arrEnv 2) at hL
        rw [hs9A2, hs9Sc', hs6Sc] at hL
        exact hFresh2 (AllocUnder.mono (by omega) hL))
      (fun v hv ↦ by
        rw [hsc10_0] at hv; change s9.mem (s9.arrEnv 13) v < 2 ^ w
        rw [hs9Iota v hv]; omega)
      (fun v hv ↦ by
        rw [hsc10_0] at hv; change s9.mem (s9.arrEnv 2) v ≤ 1
        rw [hs9A2, hs9Pres0 _ v hFresh2]; exact hDrop01 v hv) with
    ⟨sb10, W10, D10, _, _, hEb10, _, _, hsb10A0, hTb10, _, _, hsb10Out, hW10, hD10⟩
  have hCall10 := Eval.call (mode := .crew) (w := w) (argExprs := [.reg 0]) (arrArgs := [13, 2])
    (retRegs := [7]) (retArrs := [14]) (body := filterProg) (s := s9)
    (fun e he ↦ by
      simp only [List.mem_singleton] at he; subst he
      exact WExpr.fits_reg (by rw [hs9E, hs8E0]; omega)) hEb10
  set s10 : PRAMState :=
    { s9 with
      mem := sb10.mem
      env := writeRegs s9.env [7] ((List.range 1).map sb10.env)
      arrEnv := writeRegs s9.arrEnv [14] ((List.range 1).map sb10.arrEnv)
      nextArr := s9.nextArr + 1 }
  have hs10Sc : s10.scope = s6.scope := hs9Sc'
  have hs10Nx : s10.nextArr = s6.nextArr + 4 := by change s9.nextArr + 1 = _; omega
  have hs10Pres9 : ∀ aid j, ¬ AllocUnder s9.scope s9.nextArr aid → s10.mem aid j = s9.mem aid j :=
    fun aid j hNA ↦ Eval.mem_eq_of_not_writes hEb10 fun hT ↦
      hNA (AllocUnder.of_child (hTb10 aid j hT))
  have hs10Pres6 : ∀ aid j, ¬ AllocUnder s6.scope s6.nextArr aid → s10.mem aid j = s6.mem aid j :=
    fun aid j hNA ↦
      (hs10Pres9 aid j fun hA ↦ by
        rw [hs9Sc', hs9Nx'] at hA; exact hNA (AllocUnder.mono (by omega) hA)).trans
          (hs9Pres6 aid j hNA)
  have hs10Pres0 : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s10.mem aid j = s.mem aid j :=
    fun aid j hNA ↦
      (hs10Pres6 aid j fun hA ↦ by
        rw [hs6Sc] at hA; exact hNA (AllocUnder.mono (by omega) hA)).trans (hs6Pres0 aid j hNA)
  have hs10E1 : s10.env 1 = 2 * m_r := by simp [s10, List.range_one, hs9E, hs8E1]
  have hs10E2 : s10.env 2 = n_next := by simp [s10, List.range_one, hs9E, hs8E2]
  have hs10A0 : s10.arrEnv 0 = s.arrEnv 0 := by
    simp [s10, List.range_one, hs9AOth 0 (by omega), s8, s7, hs6A0]
  have hs10A12 : s10.arrEnv 12 = sb8.arrEnv 0 := by
    simp [s10, List.range_one, hs9AOth 12 (by omega), s8]
  have hs10A14 : s10.arrEnv 14 = sb10.arrEnv 0 := by simp [s10, List.range_one]
  have hs10OldId : ∀ k : Fin n_next, s10.mem (sb10.arrEnv 0) k.1 = (emb k).1 := fun k ↦ by
    change sb10.mem (sb10.arrEnv 0) k.1 = _
    have hFlEq : (List.range n_r).filter (fun v ↦ decide (sc10.mem (sc10.arrEnv 1) v ≠ 0)) =
        (List.range n_r).filter Pv := by
      refine List.filter_congr fun v hv ↦ ?_
      have hvn := List.mem_range.mp hv
      change decide (s9.mem (s9.arrEnv 2) v ≠ 0) = decide (s.mem (s.arrEnv 2) v = 1)
      rw [hs9A2, hs9Pres0 _ v hFresh2]
      have := hDrop01 v hvn; by_cases h1 : s.mem (s.arrEnv 2) v = 1 <;> simp [h1]; omega
    have hLt10 : k.1 < filterCount (fun v ↦ decide (sc10.mem (sc10.arrEnv 1) v ≠ 0)) (sc10.env 0) :=
      by rw [hsc10_0]; exact lt_of_lt_of_eq k.2 (congrArg List.length hFlEq.symm)
    rw [hsb10Out k.1 hLt10]
    have hIdxEq : ((List.range (sc10.env 0)).filter
        (fun v ↦ decide (sc10.mem (sc10.arrEnv 1) v ≠ 0)))[k.1]'hLt10 = (emb k).1 := by
      simp only [hsc10_0, hFlEq]; rfl
    rw [hIdxEq]
    exact hs9Iota (emb k).1 (emb k).isLt
  have hs10Pref : ∀ i ≤ 2 * m_r, s10.mem (sb8.arrEnv 0) i = filterCount Pe i := fun i hi ↦ by
    rw [hs10Pres9 _ i (by
          rw [hs9Sc', hs9Nx']
          exact fun hA ↦ not_allocUnder_succ_of_child hsb8A0 (AllocUnder.mono (by omega) hA)),
      hs9Pres8 _ i (not_allocUnder_succ_of_child hsb8A0)]
    exact hs8Pref i hi
  -- Step 11: `allocFill 15` for `adjOffNew` (length `n_next + 1`)
  rcases allocFill_step (mode := .crew) (w := w) (arrReg := 15) (var := 15)
      (countExpr := .add (.reg 2) (.const 1))
      (valExpr := .ite (.lt (.reg 15) (.reg 2))
        (.load 12 (.load 0 (.load 14 (.reg 15))))
        (.load 12 (.reg 1))) (s := s10)
      (WExpr.fits_add (WExpr.fits_reg (by rw [hs10E2]; omega))
        (WExpr.fits_const (c := 1) (by omega)) (by simp [hs10E2]; omega))
      (fun k hk ↦ by
        have hkn : k < n_next + 1 := by
          simpa [hs10E2] using hk
        refine ⟨by omega, WExpr.fits_ite
          (WExpr.fits_lt (by omega) (WExpr.fits_reg (by simp; omega))
            (WExpr.fits_reg (by
              rw [Function.update_of_ne (by decide : (2 : ℕ) ≠ 15), hs10E2]; omega)))
          (fun hlt ↦ by
            have hkLt : k < n_next := by
              simp only [WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_lt, Function.update_self,
                  Function.update_of_ne (by decide : (2 : ℕ) ≠ 15), hs10E2] at hlt
              split_ifs at hlt with h <;> omega
            have hL14 : (WExpr.load 14 (.reg 15)).Fits w s10.mem s10.arrEnv
                (Function.update s10.env 15 k) :=
              WExpr.fits_load (WExpr.fits_reg (by simp; omega))
                (by simp only [WExpr.eval_reg, Function.update_self, hs10A14, hs10OldId ⟨k, hkLt⟩]
                    have := (emb ⟨k, hkLt⟩).isLt; omega)
            have hOffLe : s.mem (s.arrEnv 0) (emb ⟨k, hkLt⟩).1 ≤ 2 * m_r :=
              hEnd ▸ hCSR.off_mono (le_of_lt (emb ⟨k, hkLt⟩).isLt) (le_refl n_r)
            have hL0 : (WExpr.load 0 (.load 14 (.reg 15))).Fits w s10.mem s10.arrEnv
                (Function.update s10.env 15 k) :=
              WExpr.fits_load hL14 (by
                simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self, hs10A0, hs10A14,
                    hs10OldId ⟨k, hkLt⟩, hs10Pres0 _ _ hFresh0]; omega)
            exact WExpr.fits_load hL0 (by
              simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self, hs10A0, hs10A12,
                  hs10A14, hs10OldId ⟨k, hkLt⟩, hs10Pres0 _ _ hFresh0, hs10Pref _ hOffLe]
              have := hFcPeLe _ hOffLe; omega))
          (fun _ ↦ WExpr.fits_load
            (WExpr.fits_reg (by
              rw [Function.update_of_ne (by decide : (1 : ℕ) ≠ 15), hs10E1]; omega))
            (by
              simp only [WExpr.eval_reg, Function.update_of_ne (by decide : (1 : ℕ) ≠ 15), hs10E1,
                  hs10A12, hs10Pref (2 * m_r) (le_refl _)]
              have := hFcPeLe (2 * m_r) (le_refl _); omega))⟩) with
    ⟨s11, hE11, hs11Sc, hs11Nx, hs11A15, hs11AOth, hs11E, hs11W, hs11O, _, _⟩
  -- Steps 12–18: copy arrays to `arr 0..5` and set `reg 0 := n_next`
  let s12 := s11.setArr 0 (s11.arrEnv 15)
  have hE12 : Eval .crew w (.copyArrReg 0 15) s11 s12 1 1 (fun _ ↦ False) (fun _ ↦ False) :=
    Eval.copyArrReg 0 15 s11
  let s13 := s12.setArr 1 (s12.arrEnv 11)
  have hE13 : Eval .crew w (.copyArrReg 1 11) s12 s13 1 1 (fun _ ↦ False) (fun _ ↦ False) :=
    Eval.copyArrReg 1 11 s12
  let s14 := s13.setArr 2 (s13.arrEnv 5)
  have hE14 : Eval .crew w (.copyArrReg 2 5) s13 s14 1 1 (fun _ ↦ False) (fun _ ↦ False) :=
    Eval.copyArrReg 2 5 s13
  let s15 := s14.setArr 3 (s14.arrEnv 14)
  have hE15 : Eval .crew w (.copyArrReg 3 14) s14 s15 1 1 (fun _ ↦ False) (fun _ ↦ False) :=
    Eval.copyArrReg 3 14 s14
  let s16 := s15.setArr 4 (s15.arrEnv 4)
  have hE16 : Eval .crew w (.copyArrReg 4 4) s15 s16 1 1 (fun _ ↦ False) (fun _ ↦ False) :=
    Eval.copyArrReg 4 4 s15
  let s17 := s16.setArr 5 (s16.arrEnv 8)
  have hE17 : Eval .crew w (.copyArrReg 5 8) s16 s17 1 1 (fun _ ↦ False) (fun _ ↦ False) :=
    Eval.copyArrReg 5 8 s16
  let s18 := s17.setReg 0 n_next
  have hE18 : Eval .crew w (.setReg 0 (.reg 2)) s17 s18 1 1 _ _ :=
    Eval.setReg_eq (WExpr.fits_reg (by change s11.env 2 < 2 ^ w; rw [hs11E, hs10E2]; omega))
      (by change s11.env 2 = n_next; rw [hs11E, hs10E2]) (by funext q; rfl)
  -- Consolidate output arrays & values on `s18`
  have hs11Pres10 : ∀ aid j, ¬ AllocUnder s10.scope s10.nextArr aid →
      s11.mem aid j = s10.mem aid j :=
    fun aid j hNA ↦ hs11O aid j (AllocUnder.ne_of_not hNA (AllocUnder.self _ _))
  have hs18Pres6 : ∀ aid j, ¬ AllocUnder s6.scope s6.nextArr aid → s18.mem aid j = s6.mem aid j :=
    fun aid j hNA ↦
      (hs11Pres10 aid j fun hA ↦ by
        rw [hs10Sc, hs10Nx] at hA; exact hNA (AllocUnder.mono (by omega) hA)).trans
          (hs10Pres6 aid j hNA)
  have hs18Pres0 : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s18.mem aid j = s.mem aid j :=
    fun aid j hNA ↦
      (hs18Pres6 aid j fun hA ↦ by
        rw [hs6Sc] at hA; exact hNA (AllocUnder.mono (by omega) hA)).trans (hs6Pres0 aid j hNA)
  have hs18A : s18.arrEnv 0 = (s6.nextArr + 4) :: s.scope ∧
      s18.arrEnv 1 = sb7.arrEnv 0 ∧ s18.arrEnv 2 = s6.arrEnv 5 ∧
      s18.arrEnv 3 = sb10.arrEnv 0 ∧ s18.arrEnv 4 = s6.arrEnv 4 ∧
      s18.arrEnv 5 = s6.arrEnv 8 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · change s11.arrEnv 15 = _; rw [hs11A15, hs10Sc, hs10Nx, hs6Sc]
    · change s11.arrEnv 11 = _
      rw [hs11AOth 11 (by omega)]; simp [s10, List.range_one, hs9AOth 11 (by omega), s8, s7]
    · change s11.arrEnv 5 = _
      rw [hs11AOth 5 (by omega)]; simp [s10, List.range_one, hs9AOth 5 (by omega), s8, s7]
    · change s11.arrEnv 14 = _; rw [hs11AOth 14 (by omega), hs10A14]
    · change s11.arrEnv 4 = _
      rw [hs11AOth 4 (by omega)]; simp [s10, List.range_one, hs9AOth 4 (by omega), s8, s7]
    · change s11.arrEnv 8 = _
      rw [hs11AOth 8 (by omega)]; simp [s10, List.range_one, hs9AOth 8 (by omega), s8, s7]
  have hOffNewVal : ∀ k ≤ n_next,
      s18.mem (s18.arrEnv 0) k =
        if hk : k < n_next then filterCount Pe (s.mem (s.arrEnv 0) (emb ⟨k, hk⟩).1)
        else filterCount Pe (2 * m_r) := fun k hk ↦ by
    rw [hs18A.1]; change s11.mem ((s6.nextArr + 4) :: s.scope) k = _
    have hIdEq : s10.nextArr :: s10.scope = (s6.nextArr + 4) :: s.scope := by
      rw [hs10Sc, hs10Nx, hs6Sc]
    rw [← hIdEq, hs11W k (by
      simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_add,
          hs10E2]; omega)]
    simp only [WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop, WExpr.eval_ite, WordBinOp.eval_lt,
        Function.update_self, Function.update_of_ne (by decide : (2 : ℕ) ≠ 15),
        Function.update_of_ne (by decide : (1 : ℕ) ≠ 15), hs10E1, hs10E2]
    by_cases hlt : k < n_next
    · simp only [hlt, ↓reduceIte, ↓reduceDIte, hs10A0, hs10A12, hs10A14,
        hs10OldId ⟨k, hlt⟩, hs10Pres0 _ _ hFresh0]
      have hOffLe : s.mem (s.arrEnv 0) (emb ⟨k, hlt⟩).1 ≤ 2 * m_r :=
        hEnd ▸ hCSR.off_mono (le_of_lt (emb ⟨k, hlt⟩).isLt) (le_refl n_r)
      exact hs10Pref _ hOffLe
    · simp only [hlt, ↓reduceIte, ↓reduceDIte, hs10A12]
      exact hs10Pref (2 * m_r) (le_refl _)
  have hAdjNewVal : ∀ p (hp : p < filterCount Pe (2 * m_r)),
      s18.mem (s18.arrEnv 1) p =
        filterCount Pv (s.mem (s.arrEnv 1)
          (((List.range (2 * m_r)).filter Pe)[p]'hp)) := by
    intro p hp
    rw [hs18A.2.1]; change s11.mem (sb7.arrEnv 0) p = _
    rw [hs11Pres10 _ p (by
          rw [hs10Sc, hs10Nx]
          exact fun hA ↦ not_allocUnder_succ_of_child hsb7A0 (AllocUnder.mono (by omega) hA)),
      hs10Pres9 _ p (by
          rw [hs9Sc', hs9Nx']
          exact fun hA ↦ not_allocUnder_succ_of_child hsb7A0 (AllocUnder.mono (by omega) hA)),
      hs9Pres8 _ p (by
          rw [hs8Sc, hs8Nx]
          exact fun hA ↦ not_allocUnder_succ_of_child hsb7A0 (AllocUnder.mono (by omega) hA)),
      hs8Pres7 _ p (not_allocUnder_succ_of_child hsb7A0)]
    change sb7.mem (sb7.arrEnv 0) p = _
    have hFl7 : (List.range (2 * m_r)).filter (fun j ↦ decide (sc7.mem (sc7.arrEnv 1) j ≠ 0)) =
        (List.range (2 * m_r)).filter Pe := by
      refine List.filter_congr fun j hj ↦ ?_
      have hjm := List.mem_range.mp hj
      change decide (s6.mem (s6.arrEnv 9) j ≠ 0) = Pe j
      have hK : s6.mem (s6.arrEnv 9) j = if Pe j then 1 else 0 := hs6Keep j hjm
      rw [hK]; cases Pe j <;> simp
    have hp7 : p < filterCount (fun j ↦ decide (sc7.mem (sc7.arrEnv 1) j ≠ 0)) (sc7.env 0) := by
      rw [hsc7_0]; exact lt_of_lt_of_eq hp (congrArg List.length hFl7.symm)
    rw [hsb7Out p hp7]
    have hJeq : ((List.range (sc7.env 0)).filter
        (fun j ↦ decide (sc7.mem (sc7.arrEnv 1) j ≠ 0)))[p]'hp7 =
        ((List.range (2 * m_r)).filter Pe)[p]'hp := by
      simp only [hsc7_0, hFl7]; rfl
    rw [hJeq]
    have hMem := List.getElem_mem hp
    rw [List.mem_filter, List.mem_range] at hMem
    exact hs6Map _ hMem.1
  -- Prove `CSRGraph (H.comap emb) w s18.mem (s18.arrEnv 0) (s18.arrEnv 1)`
  have hCSRNew : CSRGraph (H.comap emb) w s18.mem (s18.arrEnv 0) (s18.arrEnv 1) := by
    have hGap := dropEmb_gap_false Pv n_r
    have hOwnS : ∀ v : Fin n_r, ∀ j,
        s.mem (s.arrEnv 0) v.1 ≤ j → j < s.mem (s.arrEnv 0) (v.1 + 1) →
        s6.mem (s6.arrEnv 8) j = v.1 := hs6Own
    have hne0 : s.arrEnv 0 ≠ s6.arrEnv 8 := AllocUnder.ne_of_not hFresh0 (hs6Alloc 8 (by decide)).1
    have hne1 : s.arrEnv 1 ≠ s6.arrEnv 8 := AllocUnder.ne_of_not hFresh1 (hs6Alloc 8 (by decide)).1
    let memAux : Mem :=
      fun aid j ↦ if aid = s6.arrEnv 8 then s6.mem (s6.arrEnv 8) j else s.mem aid j
    have hG' : CSRGraph H w memAux (s.arrEnv 0) (s.arrEnv 1) :=
      ⟨by dsimp only [memAux]; simp [hne0, hCSR.off_zero],
       fun v ↦ by dsimp only [memAux]; simp [hne0, hCSR.off_succ v],
       by dsimp only [memAux]; simp [hne0, hCSR.total_lt],
       hCSR.n_lt,
       fun v k h1 h2 ↦ by
         dsimp only [memAux] at h1 h2 ⊢; simp only [hne0, hne1, ↓reduceIte] at h1 h2 ⊢
         exact hCSR.adj_mem v k h1 h2,
       fun v k₁ k₂ h1 h2 h3 h4 hEq ↦ by
         dsimp only [memAux] at h1 h2 h3 h4 hEq; simp only [hne0, hne1,
           ↓reduceIte] at h1 h2 h3 h4 hEq
         exact hCSR.adj_nodup v k₁ k₂ h1 h2 h3 h4 hEq⟩
    have hOwnAux : ∀ v : Fin n_r, ∀ j,
        memAux (s.arrEnv 0) v.1 ≤ j → j < memAux (s.arrEnv 0) (v.1 + 1) →
        memAux (s6.arrEnv 8) j = v.1 := fun v j h1 h2 ↦ by
      dsimp only [memAux] at h1 h2 ⊢; simp only [hne0, ↓reduceIte] at h1 h2 ⊢
      exact hOwnS v j h1 h2
    have hPeStep := induced_csr_step hG' hOwnAux Pv
    have hEdgeGap : ∀ a b, a ≤ b → b ≤ n_r → (∀ u, a ≤ u → u < b → Pv u = false) →
        filterCount Pe (s.mem (s.arrEnv 0) b) = filterCount Pe (s.mem (s.arrEnv 0) a) := by
      intro a b hab hb hFalse
      have hRes := filterCount_edge_gap hG' hOwnAux Pv hab hb hFalse
      simpa [memAux, hne0, hne1, Pe] using hRes
    have hPeStep2 : ∀ k : Fin n_next,
        filterCount Pe (s.mem (s.arrEnv 0) ((emb k).1 + 1)) =
          filterCount Pe (s.mem (s.arrEnv 0) (emb k).1) + (H.comap emb).degree k := fun k ↦ by
      simpa [memAux, hne0, hne1, Pe] using hPeStep.2 k
    refine ⟨?_, ?_, ?_, by omega, ?_, ?_⟩
    · rw [hOffNewVal 0 (Nat.zero_le _)]
      split_ifs with h0
      · have hFalse : ∀ u, 0 ≤ u → u < (emb ⟨0, h0⟩).1 → Pv u = false := fun u _ hu ↦
          hGap.1 u (lt_trans hu (emb ⟨0, h0⟩).isLt) fun k ↦
            lt_of_lt_of_le hu ((dropEmb_strictMono Pv n_r).monotone (Nat.zero_le k.1))
        have hEq := hEdgeGap 0 (emb ⟨0, h0⟩).1 (Nat.zero_le _) (le_of_lt (emb ⟨0, h0⟩).isLt) hFalse
        rw [hCSR.off_zero] at hEq
        exact hEq.trans (by simp [filterCount_eq_sum])
      · have hZero : n_next = 0 := by omega
        have hFalse : ∀ u, 0 ≤ u → u < n_r → Pv u = false := fun u _ hu ↦
          hGap.1 u hu fun k ↦ False.elim (by have := k.isLt; change k.1 < n_next at this; omega)
        have hEq := hEdgeGap 0 n_r (Nat.zero_le n_r) (le_refl n_r) hFalse
        rw [hEnd, hCSR.off_zero] at hEq
        exact hEq.trans (by simp [filterCount_eq_sum])
    · intro k
      have hkLt : k.1 < n_next := k.isLt
      rw [hOffNewVal (k.1 + 1) k.isLt, hOffNewVal k.1 (le_of_lt k.isLt)]
      simp only [hkLt, ↓reduceDIte]
      have hStep := hPeStep2 k
      split_ifs with hk1
      · have hFalse : ∀ u, (emb k).1 + 1 ≤ u → u < (emb ⟨k.1 + 1, hk1⟩).1 → Pv u = false :=
          fun u h1 h2 ↦ hGap.2 k u (by change (emb k).1 < u; omega)
            (lt_trans h2 (emb ⟨k.1 + 1, hk1⟩).isLt) (fun _ ↦ h2)
        have hGe := hEdgeGap ((emb k).1 + 1) (emb ⟨k.1 + 1, hk1⟩).1
          (show (emb k).1 + 1 ≤ (emb ⟨k.1 + 1, hk1⟩).1 by
            have hlt : (emb k).1 < (emb ⟨k.1 + 1, hk1⟩).1 :=
              dropEmb_strictMono Pv n_r (show k < ⟨k.1 + 1, hk1⟩ by simp [Fin.lt_def])
            omega)
          (le_of_lt (emb ⟨k.1 + 1, hk1⟩).isLt) hFalse
        rw [hGe, hStep]
      · have hFalse : ∀ u, (emb k).1 + 1 ≤ u → u < n_r → Pv u = false :=
          fun u h1 h2 ↦ hGap.2 k u (by change (emb k).1 < u; omega) h2
            (fun hk1' ↦ False.elim (hk1 hk1'))
        have hGe := hEdgeGap ((emb k).1 + 1) n_r (emb k).isLt (le_refl n_r) hFalse
        rw [hEnd] at hGe
        rw [hGe, hStep]
    · rw [hOffNewVal n_next (le_refl _)]
      simp only [lt_irrefl, ↓reduceDIte]
      have := hFcPeLe (2 * m_r) (le_refl _); omega
    · intro k p hp1 hp2
      have hkLt : k.1 < n_next := k.isLt
      have hpLt : p < filterCount Pe (2 * m_r) := by
        rw [hOffNewVal (k.1 + 1) k.isLt] at hp2
        split_ifs at hp2 with hk1
        · exact lt_of_lt_of_le hp2 (filterCount_mono Pe
            (hEnd ▸ hCSR.off_mono (le_of_lt (emb ⟨k.1 + 1, hk1⟩).isLt) (le_refl n_r)))
        · exact hp2
      rw [hOffNewVal k.1 (le_of_lt k.isLt)] at hp1
      simp only [hkLt, ↓reduceDIte] at hp1
      have hp1' : filterCount Pe (s.mem (s.arrEnv 0) (emb k).1) ≤ p := hp1
      have hp2' : p < filterCount Pe (s.mem (s.arrEnv 0) ((emb k).1 + 1)) := by
        rw [hOffNewVal (k.1 + 1) k.isLt] at hp2
        split_ifs at hp2 with hk1
        · have hFalse : ∀ u, (emb k).1 + 1 ≤ u → u < (emb ⟨k.1 + 1, hk1⟩).1 → Pv u = false :=
            fun u h1 h2 ↦ hGap.2 k u (by change (emb k).1 < u; omega)
              (lt_trans h2 (emb ⟨k.1 + 1, hk1⟩).isLt) (fun _ ↦ h2)
          have hGe := hEdgeGap ((emb k).1 + 1) (emb ⟨k.1 + 1, hk1⟩).1
            (show (emb k).1 + 1 ≤ (emb ⟨k.1 + 1, hk1⟩).1 by
              have hlt : (emb k).1 < (emb ⟨k.1 + 1, hk1⟩).1 :=
                dropEmb_strictMono Pv n_r (show k < ⟨k.1 + 1, hk1⟩ by simp [Fin.lt_def])
              omega)
            (le_of_lt (emb ⟨k.1 + 1, hk1⟩).isLt) hFalse
          omega
        · have hFalse : ∀ u, (emb k).1 + 1 ≤ u → u < n_r → Pv u = false :=
            fun u h1 h2 ↦ hGap.2 k u (by change (emb k).1 < u; omega) h2
              (fun hk1' ↦ False.elim (hk1 hk1'))
          have hGe := hEdgeGap ((emb k).1 + 1) n_r (emb k).isLt (le_refl n_r) hFalse
          rw [hEnd] at hGe; omega
      let j := ((List.range (2 * m_r)).filter Pe)[p]'hpLt
      have hMem := List.getElem_mem hpLt
      rw [List.mem_filter, List.mem_range] at hMem
      have hpEq : filterCount Pe j = p := by
        have hGet := getElem_filter_range hMem.1 hMem.2
        have hNd : ((List.range (2 * m_r)).filter Pe).Nodup := List.Nodup.filter Pe List.nodup_range
        exact (List.Nodup.getElem_inj_iff hNd).mp hGet
      have hj1 : s.mem (s.arrEnv 0) (emb k).1 ≤ j := by
        by_contra hlt; push Not at hlt
        have := filterCount_lt_of_true hlt hMem.2; omega
      have hj2 : j < s.mem (s.arrEnv 0) ((emb k).1 + 1) := by
        by_contra hge; push Not at hge
        have := filterCount_mono Pe hge; omega
      have hAd := hCSR.adj_mem (emb k) j hj1 hj2
      have hPe := hMem.2
      simp only [Pe, Bool.and_eq_true] at hPe
      have hValLt : filterCount Pv (s.mem (s.arrEnv 1) j) < n_next :=
        filterCount_lt_of_true hAd.1 hPe.2
      rw [hAdjNewVal p hpLt]
      refine ⟨hValLt, ?_⟩
      change H.Adj (emb k) (emb ⟨filterCount Pv (s.mem (s.arrEnv 1) j), hValLt⟩)
      have hEmbEq : emb ⟨filterCount Pv (s.mem (s.arrEnv 1) j), hValLt⟩ =
          ⟨s.mem (s.arrEnv 1) j, hAd.1⟩ := Fin.ext (dropEmb_filterCount Pv hAd.1 hPe.2)
      rw [hEmbEq]; exact hAd.2
    · intro k p₁ p₂ hp1a hp1b hp2a hp2b hEq
      have hkLt : k.1 < n_next := k.isLt
      have hEndOf : s18.mem (s18.arrEnv 0) (k.1 + 1) =
          filterCount Pe (s.mem (s.arrEnv 0) ((emb k).1 + 1)) := by
        rw [hOffNewVal (k.1 + 1) k.isLt]
        split_ifs with hk1
        · exact hEdgeGap ((emb k).1 + 1) (emb ⟨k.1 + 1, hk1⟩).1
            (show (emb k).1 + 1 ≤ (emb ⟨k.1 + 1, hk1⟩).1 by
              have hlt : (emb k).1 < (emb ⟨k.1 + 1, hk1⟩).1 :=
                dropEmb_strictMono Pv n_r (show k < ⟨k.1 + 1, hk1⟩ by simp [Fin.lt_def])
              omega)
            (le_of_lt (emb ⟨k.1 + 1, hk1⟩).isLt)
            (fun u h1 h2 ↦ hGap.2 k u (by change (emb k).1 < u; omega)
              (lt_trans h2 (emb ⟨k.1 + 1, hk1⟩).isLt) (fun _ ↦ h2))
        · have hGe := hEdgeGap ((emb k).1 + 1) n_r (emb k).isLt (le_refl n_r)
            (fun u h1 h2 ↦ hGap.2 k u (by change (emb k).1 < u; omega) h2
              (fun hk1' ↦ False.elim (hk1 hk1')))
          rwa [hEnd] at hGe
      have hEndLe : filterCount Pe (s.mem (s.arrEnv 0) ((emb k).1 + 1)) ≤
          filterCount Pe (2 * m_r) :=
        filterCount_mono Pe (hEnd ▸ hCSR.off_mono (emb k).isLt (le_refl n_r))
      have hp1Lt : p₁ < filterCount Pe (2 * m_r) := lt_of_lt_of_le (hEndOf ▸ hp1b) hEndLe
      have hp2Lt : p₂ < filterCount Pe (2 * m_r) := lt_of_lt_of_le (hEndOf ▸ hp2b) hEndLe
      rw [hOffNewVal k.1 (le_of_lt k.isLt)] at hp1a hp2a
      simp only [hkLt, ↓reduceDIte] at hp1a hp2a
      have hp1a' : filterCount Pe (s.mem (s.arrEnv 0) (emb k).1) ≤ p₁ := hp1a
      have hp2a' : filterCount Pe (s.mem (s.arrEnv 0) (emb k).1) ≤ p₂ := hp2a
      rw [hEndOf] at hp1b hp2b
      let j₁ := ((List.range (2 * m_r)).filter Pe)[p₁]'hp1Lt
      let j₂ := ((List.range (2 * m_r)).filter Pe)[p₂]'hp2Lt
      have hM1 := List.getElem_mem hp1Lt; rw [List.mem_filter, List.mem_range] at hM1
      have hM2 := List.getElem_mem hp2Lt; rw [List.mem_filter, List.mem_range] at hM2
      have hNd : ((List.range (2 * m_r)).filter Pe).Nodup := List.Nodup.filter Pe List.nodup_range
      have hF1 : filterCount Pe j₁ = p₁ :=
        (List.Nodup.getElem_inj_iff hNd).mp (getElem_filter_range hM1.1 hM1.2)
      have hF2 : filterCount Pe j₂ = p₂ :=
        (List.Nodup.getElem_inj_iff hNd).mp (getElem_filter_range hM2.1 hM2.2)
      have hj1a : s.mem (s.arrEnv 0) (emb k).1 ≤ j₁ := by
        by_contra hlt; push Not at hlt; have := filterCount_lt_of_true hlt hM1.2; omega
      have hj1b : j₁ < s.mem (s.arrEnv 0) ((emb k).1 + 1) := by
        by_contra hge; push Not at hge; have := filterCount_mono Pe hge; omega
      have hj2a : s.mem (s.arrEnv 0) (emb k).1 ≤ j₂ := by
        by_contra hlt; push Not at hlt; have := filterCount_lt_of_true hlt hM2.2; omega
      have hj2b : j₂ < s.mem (s.arrEnv 0) ((emb k).1 + 1) := by
        by_contra hge; push Not at hge; have := filterCount_mono Pe hge; omega
      rw [hAdjNewVal p₁ hp1Lt, hAdjNewVal p₂ hp2Lt] at hEq
      have hAd1 := hCSR.adj_mem (emb k) j₁ hj1a hj1b
      have hAd2 := hCSR.adj_mem (emb k) j₂ hj2a hj2b
      have hPe1 := hM1.2; have hPe2 := hM2.2
      simp only [Pe, Bool.and_eq_true] at hPe1 hPe2
      have hAdjEq : s.mem (s.arrEnv 1) j₁ = s.mem (s.arrEnv 1) j₂ := by
        have hFinEq : (⟨filterCount Pv (s.mem (s.arrEnv 1) j₁),
              filterCount_lt_of_true hAd1.1 hPe1.2⟩ : Fin n_next) =
            ⟨filterCount Pv (s.mem (s.arrEnv 1) j₂),
              filterCount_lt_of_true hAd2.1 hPe2.2⟩ := Fin.ext hEq
        have hE : (emb ⟨filterCount Pv (s.mem (s.arrEnv 1) j₁),
              filterCount_lt_of_true hAd1.1 hPe1.2⟩).1 =
            (emb ⟨filterCount Pv (s.mem (s.arrEnv 1) j₂),
              filterCount_lt_of_true hAd2.1 hPe2.2⟩).1 := congrArg (fun x ↦ (emb x).1) hFinEq
        rwa [dropEmb_filterCount Pv hAd1.1 hPe1.2, dropEmb_filterCount Pv hAd2.1 hPe2.2] at hE
      have hjEq : j₁ = j₂ := hCSR.adj_nodup (emb k) j₁ j₂ hj1a hj1b hj2a hj2b hAdjEq
      exact (List.Nodup.getElem_inj_iff hNd).mp hjEq
  refine ⟨s18, _, _, _, _,
    Eval.seq hCall7 (Eval.seq hCall8 (Eval.seq hE9 (Eval.seq hCall10
      (Eval.seq hE11 (Eval.seq hE12 (Eval.seq hE13 (Eval.seq hE14 (Eval.seq hE15
        (Eval.seq hE16 (Eval.seq hE17 hE18)))))))))),
    by change s11.scope = s.scope; rw [hs11Sc, hs10Sc, hs6Sc],
    by change s.nextArr < s11.nextArr; rw [hs11Nx, hs10Nx]; omega,
    by simp [s18],
    fun r hr ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hs18A.1]; exact AllocUnder.mono (by omega) (AllocUnder.self _ _)
      · rw [hs18A.2.1]; exact AllocUnder.mono (by omega) (hs6Sc ▸ AllocUnder.of_child hsb7A0)
      · rw [hs18A.2.2.1]; exact (hs6Alloc 5 (by decide)).1
      · rw [hs18A.2.2.2.1]
        have hA10 : AllocUnder s.scope s9.nextArr (sb10.arrEnv 0) :=
          (hs9Sc'.trans hs6Sc) ▸ AllocUnder.of_child hsb10A0
        exact AllocUnder.mono (by omega) hA10
      · rw [hs18A.2.2.2.2.1]; exact (hs6Alloc 4 (by decide)).1
      · rw [hs18A.2.2.2.2.2]; exact (hs6Alloc 8 (by decide)).1,
    hs18Pres0, hCSRNew,
    fun k ↦ by
      rw [hs18A.2.2.1, hs18Pres6 _ k.1 (hs6Alloc 5 (by decide)).2]
      exact hs6OrigNew k,
    fun k ↦ by
      rw [hs18A.2.2.2.1]; change s11.mem (sb10.arrEnv 0) k.1 = _
      rw [hs11Pres10 _ k.1 (by
        rw [hs10Sc, hs10Nx]
        exact fun hA ↦ not_allocUnder_succ_of_child hsb10A0
          (AllocUnder.mono (by rw [hs9Nx']) (hs9Sc'.symm ▸ hA)))]
      exact hs10OldId k,
    fun v hv ↦ by
      rw [hs18A.2.2.2.2.1, hs18Pres6 _ v (hs6Alloc 4 (by decide)).2]
      exact hs6NewId v hv,
    fun v j h1 h2 ↦ by
      rw [hs18A.2.2.2.2.2, hs18Pres6 _ j (hs6Alloc 8 (by decide)).2]
      exact hs6Own v j h1 h2,
    ?_, ?_⟩
  · rw [hsc7_0] at hW7; rw [hsc8_0] at hW8; rw [hsc10_0] at hW10
    have hL9 : (WExpr.reg 0).eval w s8.mem s8.arrEnv s8.env = n_r := hs8E0
    have hL11 : (WExpr.add (.reg 2) (.const 1)).eval w s10.mem s10.arrEnv s10.env = n_next + 1 := by
      simp [hs10E2]
    rw [hL9, hL11]
    simp
    omega
  · rw [hsc7_0] at hD7; rw [hsc8_0] at hD8; rw [hsc10_0] at hD10
    have hC1 : Nat.clog 2 n_r ≤ Nat.clog 2 (n_r + 2 * m_r + 2) := Nat.clog_mono_right 2 (by omega)
    have hC2 : Nat.clog 2 (2 * m_r) ≤ Nat.clog 2 (n_r + 2 * m_r + 2) :=
      Nat.clog_mono_right 2 (by omega)
    simp
    omega

/-- Exact CREW PRAM specification of `lubyCompactGraphProg`. -/
theorem eval_lubyCompactGraphProg {w n_r : ℕ} {H : SimpleGraph (Fin n_r)} [DecidableRel H.Adj]
    {s : PRAMState}
    (hw : 4 ≤ w)
    (hBound : 16 * (n_r + 2 * H.edgeFinset.card + 2) < 2 ^ w)
    (he0 : s.env 0 = n_r)
    (hFresh : ∀ r ∈ [0, 1, 2, 3], ¬ AllocUnder s.scope s.nextArr (s.arrEnv r))
    (hCSR : CSRGraph H w s.mem (s.arrEnv 0) (s.arrEnv 1))
    (hDrop01 : ∀ v < n_r, s.mem (s.arrEnv 2) v ≤ 1)
    (hOrigFit : ∀ v < n_r, s.mem (s.arrEnv 3) v < 2 ^ w) :
    let m_r := H.edgeFinset.card
    let Pv : ℕ → Bool := fun v ↦ decide (s.mem (s.arrEnv 2) v = 1)
    let n_next := filterCount Pv n_r
    let emb := dropEmb Pv n_r
    ∃ s' W D R T,
      Eval .crew w lubyCompactGraphProg s s' W D R T ∧
      s'.scope = s.scope ∧ s.nextArr < s'.nextArr ∧
      s'.env 0 = n_next ∧
      (∀ r ∈ [0, 1, 2, 3, 4, 5], AllocUnder s.scope s.nextArr (s'.arrEnv r)) ∧
      (∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s'.mem aid j = s.mem aid j) ∧
      CSRGraph (H.comap emb) w s'.mem (s'.arrEnv 0) (s'.arrEnv 1) ∧
      (∀ k : Fin n_next, s'.mem (s'.arrEnv 2) k.1 = s.mem (s.arrEnv 3) (emb k).1) ∧
      (∀ k : Fin n_next, s'.mem (s'.arrEnv 3) k.1 = (emb k).1) ∧
      (∀ v ≤ n_r, s'.mem (s'.arrEnv 4) v = filterCount Pv v) ∧
      (∀ v : Fin n_r, ∀ j, s.mem (s.arrEnv 0) v.1 ≤ j → j < s.mem (s.arrEnv 0) (v.1 + 1) →
        s'.mem (s'.arrEnv 5) j = v.1) ∧
      W ≤ 4500 * (n_r + 2 * m_r + 2) ∧
      D ≤ 1800 * (Nat.clog 2 (n_r + 2 * m_r + 2) + 1) + 300 := by
  intro m_r Pv n_next emb
  rcases eval_lubyCompactGraphSetupProg hw hBound he0 hFresh hCSR hDrop01 hOrigFit with
    ⟨s6, Ws, Ds, _, _, hEs, hs6Sc, hs6Nx, hs6E0, hs6E1, hs6E2, hs6A0, _, hs6A2, hs6Alloc,
      hs6Pres0, hs6NewId, hs6OrigNew, hs6Own, hs6Keep, hs6Map, hWs, hDs⟩
  rcases eval_lubyCompactGraphFinishProg hw hBound hFresh hCSR hDrop01 hs6Sc hs6Nx hs6E0 hs6E1
      hs6E2 hs6A0 hs6A2 hs6Alloc hs6Pres0 hs6NewId hs6OrigNew hs6Own hs6Keep hs6Map with
    ⟨s', Wf, Df, _, _, hEf, hSc, hNx, hE0, hAlloc, hPres0, hCSRNew, hOrig, hOld, hNewId, hOwn,
      hWf, hDf⟩
  change Ds ≤ 1000 * (Nat.clog 2 (n_r + 2 * m_r + 2) + 1) + 150 at hDs
  change Df ≤ 800 * (Nat.clog 2 (n_r + 2 * m_r + 2) + 1) + 150 at hDf
  exact ⟨s', _, _, _, _, Eval.seq hEs hEf, hSc, hNx, hE0, hAlloc, hPres0, hCSRNew, hOrig, hOld,
    hNewId, hOwn, by omega, by omega⟩

end Papers.arxiv_2608_08296
