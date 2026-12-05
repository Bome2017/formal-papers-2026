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

public import Papers.arxiv_2608_08296.GraphCSR
public import Papers.arxiv_2608_08296.Primitives
public import Mathlib.Basic.Real.Basic
import Papers.arxiv_2608_08296.LubyColoringStep
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# CSR Ordered Edge Extraction for Luby Coloring

This module provides CSR owner lookup, ordered undirected edge accounting, and the CREW PRAM
program `lubyExtractEdgesProg`, which extracts the `m_r` ordered undirected edges `(u < v)` and
the length-`2 * m_r` CSR owner array from `CSRGraph H` in `O(n_r + m_r + 1)` work and
`O(log (2 * m_r + 2))` depth.
-/

public section

namespace Papers.arxiv_2608_08296

/-! ### CSR Owner Lookup & Ordered Edge Accounting -/

/-- Every directed CSR edge position `j < mem adjOff n` has a unique owner vertex `v : Fin n`
with `mem adjOff v.1 ≤ j < mem adjOff (v.1 + 1)`. -/
theorem CSRGraph.existsUnique_owner {n w : ℕ} {H : SimpleGraph (Fin n)} [DecidableRel H.Adj]
    {mem : Mem} {adjOff adjData : ArrId}
    (hG : CSRGraph H w mem adjOff adjData) {j : ℕ} (hj : j < mem adjOff n) :
    ∃! v : Fin n, mem adjOff v.1 ≤ j ∧ j < mem adjOff (v.1 + 1) := by
  have hEx : ∀ b ≤ n, j < mem adjOff b →
      ∃ v : Fin n, v.1 < b ∧ mem adjOff v.1 ≤ j ∧ j < mem adjOff (v.1 + 1) := by
    intro b hb hjb
    induction b with
    | zero => rw [hG.off_zero] at hjb; omega
    | succ k ih =>
      by_cases hlt : j < mem adjOff k
      · rcases ih (by omega) hlt with ⟨v, hvk, h1, h2⟩
        exact ⟨v, by omega, h1, h2⟩
      · exact ⟨⟨k, Nat.lt_of_succ_le hb⟩, Nat.lt_succ_self k, Nat.le_of_not_lt hlt, hjb⟩
  rcases hEx n (le_refl n) hj with ⟨v, _, h1, h2⟩
  refine ⟨v, ⟨h1, h2⟩, fun u ⟨hu1, hu2⟩ ↦ ?_⟩
  by_contra hne
  have hneV : u.1 ≠ v.1 := fun h ↦ hne (Fin.ext h)
  rcases lt_or_gt_of_ne hneV with hlt | hgt
  · have hM := hG.off_mono (show u.1 + 1 ≤ v.1 by omega) (le_of_lt v.isLt)
    omega
  · have hM := hG.off_mono (show v.1 + 1 ≤ u.1 by omega) (le_of_lt u.isLt)
    omega

/-- Number of ordered adjacent pairs `(u, v)` (`u < v ∧ H.Adj u v`) equals `H.edgeFinset.card`. -/
theorem sum_card_ordered_adj {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] :
    ∑ u : Fin n, (Finset.univ.filter fun v : Fin n ↦ u.1 < v.1 ∧ H.Adj u v).card =
      H.edgeFinset.card := by
  have h1 : ∀ u : Fin n,
      (Finset.univ.filter fun v : Fin n ↦ u.1 < v.1 ∧ H.Adj u v).card +
      (Finset.univ.filter fun v : Fin n ↦ v.1 < u.1 ∧ H.Adj u v).card = H.degree u := fun u ↦ by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun v _ h1 h2 ↦ by omega)]
    rw [← H.card_neighborFinset_eq_degree]
    congr 1; ext v
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      SimpleGraph.mem_neighborFinset]
    constructor
    · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
    · intro h
      have hne : u.1 ≠ v.1 := fun hEq ↦ H.ne_of_adj h (Fin.ext hEq)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨hlt, h⟩
      · exact Or.inr ⟨hgt, h⟩
  have hSwap :
      ∑ u : Fin n, (Finset.univ.filter fun v : Fin n ↦ v.1 < u.1 ∧ H.Adj u v).card =
      ∑ u : Fin n, (Finset.univ.filter fun v : Fin n ↦ u.1 < v.1 ∧ H.Adj u v).card := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    simp only [H.adj_comm]
  have hSum : 2 * ∑ u : Fin n,
      (Finset.univ.filter fun v : Fin n ↦ u.1 < v.1 ∧ H.Adj u v).card =
      2 * H.edgeFinset.card := by
    rw [← SimpleGraph.sum_degrees_eq_twice_card_edges H, two_mul]
    conv_lhs => arg 2; rw [← hSwap]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ ↦ h1 u
  omega

/-- Number of filtered CSR entries with `owner[j] < adjData[j]` equals `H.edgeFinset.card`. -/
theorem filterCount_csr_ordered {n w : ℕ} {H : SimpleGraph (Fin n)} [DecidableRel H.Adj]
    {mem : Mem} {adjOff adjData owner : ArrId}
    (hG : CSRGraph H w mem adjOff adjData)
    (hOwn : ∀ v : Fin n, ∀ j, mem adjOff v.1 ≤ j → j < mem adjOff (v.1 + 1) → mem owner j = v.1) :
    filterCount (fun j ↦ decide (mem owner j < mem adjData j)) (2 * H.edgeFinset.card) =
      H.edgeFinset.card := by
  let P : ℕ → Bool := fun j ↦ decide (mem owner j < mem adjData j)
  have hEnd := hG.off_end_eq_two_mul_edges
  rw [filterCount_eq_sum]
  have hPart : ∀ k ≤ n,
      ∑ j ∈ Finset.range (mem adjOff k), (if P j then (1 : ℕ) else 0) =
      ∑ u ∈ Finset.univ.filter (fun u : Fin n ↦ u.1 < k),
        (Finset.univ.filter fun v : Fin n ↦ u.1 < v.1 ∧ H.Adj u v).card := by
    intro k hk
    induction k with
    | zero => simp [hG.off_zero]
    | succ k ih =>
      have hkLt : k < n := Nat.lt_of_succ_le hk
      let vk : Fin n := ⟨k, hkLt⟩
      have hStep := hG.off_succ vk
      dsimp only [vk] at hStep
      have hSplit : Finset.range (mem adjOff (k + 1)) =
          Finset.range (mem adjOff k) ∪ Finset.Ico (mem adjOff k) (mem adjOff (k + 1)) := by
        ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hDisj : Disjoint (Finset.range (mem adjOff k))
          (Finset.Ico (mem adjOff k) (mem adjOff (k + 1))) :=
        Finset.disjoint_left.mpr fun j h1 h2 ↦ by
          rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
      have hFilt : Finset.univ.filter (fun u : Fin n ↦ u.1 < k + 1) =
          insert vk (Finset.univ.filter fun u : Fin n ↦ u.1 < k) := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, vk]; omega
      have hNotMem : vk ∉ Finset.univ.filter (fun u : Fin n ↦ u.1 < k) := by simp [vk]
      rw [hSplit, Finset.sum_union hDisj, ih (by omega), hFilt, Finset.sum_insert hNotMem,
        add_comm]
      congr 1
      rw [← Finset.card_filter]
      refine Finset.card_bij
        (fun j hj ↦ (⟨mem adjData j,
          (hG.adj_mem vk j (Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1).1
            (Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1).2).1⟩ : Fin n)) ?_ ?_ ?_
      · intro j hj
        rcases Finset.mem_filter.mp hj with ⟨hjI, hPj⟩
        rcases Finset.mem_Ico.mp hjI with ⟨hj1, hj2⟩
        have hOw := hOwn vk j hj1 hj2
        simp only [P, decide_eq_true_eq, hOw] at hPj
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPj, (hG.adj_mem vk j hj1 hj2).2⟩
      · intro j₁ h1 j₂ h2 hEq
        rcases Finset.mem_Ico.mp (Finset.mem_filter.mp h1).1 with ⟨a1, b1⟩
        rcases Finset.mem_Ico.mp (Finset.mem_filter.mp h2).1 with ⟨a2, b2⟩
        exact hG.adj_nodup vk j₁ j₂ a1 b1 a2 b2 (congrArg Fin.val hEq)
      · intro v hv
        rcases (Finset.mem_filter.mp hv).2 with ⟨hkv, hadj⟩
        rcases hG.exists_pos_of_adj hadj with ⟨j, hj1, hj2, hjd⟩
        refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hj1, hj2⟩, ?_⟩, Fin.ext hjd⟩
        simp only [P, decide_eq_true_eq, hOwn vk j hj1 hj2, hjd]
        exact hkv
  rw [← hEnd, hPart n (le_refl n)]
  have hAll : Finset.univ.filter (fun u : Fin n ↦ u.1 < n) = Finset.univ := by ext u; simp
  rw [hAll, sum_card_ordered_adj H]

/-- Bijection summing any additive-monoid function over filtered CSR edges `owner[j] < adjData[j]`
into the ordered edge sum `∑ u, ∑ v ∈ {v | u < v ∧ H.Adj u v}, g u v`. -/
theorem sum_filtered_csr_edges {n w : ℕ} {H : SimpleGraph (Fin n)} [DecidableRel H.Adj]
    {mem : Mem} {adjOff adjData owner : ArrId}
    (hG : CSRGraph H w mem adjOff adjData)
    (hOwn : ∀ v : Fin n, ∀ j, mem adjOff v.1 ≤ j → j < mem adjOff (v.1 + 1) → mem owner j = v.1)
    {β : Type*} [AddCommMonoid β] (g : Fin n → Fin n → β)
    (uF vF : Fin H.edgeFinset.card → Fin n)
    (hUV : ∀ e : Fin H.edgeFinset.card,
      let P : ℕ → Bool := fun j ↦ decide (mem owner j < mem adjData j)
      let j := ((List.range (2 * H.edgeFinset.card)).filter P)[e.1]'(
        lt_of_lt_of_eq e.2 (filterCount_csr_ordered hG hOwn).symm)
      (uF e).1 = mem owner j ∧ (vF e).1 = mem adjData j) :
    ∑ e : Fin H.edgeFinset.card, g (uF e) (vF e) =
      ∑ u : Fin n, ∑ v ∈ Finset.univ.filter (fun v : Fin n ↦ u.1 < v.1 ∧ H.Adj u v), g u v := by
  let m := H.edgeFinset.card
  let P : ℕ → Bool := fun j ↦ decide (mem owner j < mem adjData j)
  have hCnt : filterCount P (2 * m) = m := filterCount_csr_ordered hG hOwn
  have hEnd := hG.off_end_eq_two_mul_edges
  let jOf : Fin m → ℕ := fun e ↦
    ((List.range (2 * m)).filter P)[e.1]'(lt_of_lt_of_eq e.2 hCnt.symm)
  have hJSpec : ∀ e : Fin m, jOf e < 2 * m ∧ P (jOf e) = true := fun e ↦ by
    have hMem := List.getElem_mem (lt_of_lt_of_eq e.2 hCnt.symm :
      e.1 < ((List.range (2 * m)).filter P).length)
    rw [List.mem_filter, List.mem_range] at hMem
    exact hMem
  have hJInj : Function.Injective jOf := fun e₁ e₂ hEq ↦ by
    have hNd : ((List.range (2 * m)).filter P).Nodup := List.Nodup.filter P List.nodup_range
    exact Fin.ext ((List.Nodup.getElem_inj_iff hNd).mp hEq)
  have hPairSpec : ∀ e : Fin m,
      (uF e).1 < (vF e).1 ∧ H.Adj (uF e) (vF e) ∧
      mem adjOff (uF e).1 ≤ jOf e ∧ jOf e < mem adjOff ((uF e).1 + 1) := fun e ↦ by
    have hJS := hJSpec e
    rcases (hG.existsUnique_owner (hEnd.symm ▸ hJS.1)).exists with ⟨u, hu1, hu2⟩
    have hO := hOwn u (jOf e) hu1 hu2
    have hAdj := hG.adj_mem u (jOf e) hu1 hu2
    have huEq : uF e = u := Fin.ext ((hUV e).1.trans hO)
    have hvEq : vF e = ⟨mem adjData (jOf e), hAdj.1⟩ := Fin.ext (hUV e).2
    have hLt : (uF e).1 < (vF e).1 := by
      have hP := hJS.2
      simp only [P, decide_eq_true_eq] at hP
      rw [(hUV e).1, (hUV e).2]; exact hP
    exact ⟨hLt, huEq ▸ hvEq ▸ hAdj.2, huEq ▸ hu1, huEq ▸ hu2⟩
  let S : Finset (Fin n × Fin n) :=
    (Finset.univ ×ˢ Finset.univ).filter fun p ↦ p.1.1 < p.2.1 ∧ H.Adj p.1 p.2
  have hSumS : ∑ e : Fin m, g (uF e) (vF e) = ∑ p ∈ S, g p.1 p.2 := by
    refine Finset.sum_bij (fun e _ ↦ (uF e, vF e)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro e _
      have hs := hPairSpec e
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
        hs.1, hs.2.1⟩
    · intro e₁ _ e₂ _ hEq
      have h1 := hPairSpec e₁; have h2 := hPairSpec e₂
      have huEq : uF e₁ = uF e₂ := congrArg Prod.fst hEq
      have hvEq : vF e₁ = vF e₂ := congrArg Prod.snd hEq
      have hJeq : jOf e₁ = jOf e₂ :=
        hG.adj_nodup (uF e₁) (jOf e₁) (jOf e₂) h1.2.2.1 h1.2.2.2
          (huEq ▸ h2.2.2.1) (huEq ▸ h2.2.2.2)
          (by rw [← (hUV e₁).2, ← (hUV e₂).2, hvEq])
      exact hJInj hJeq
    · intro ⟨u, v⟩ hp
      rcases (Finset.mem_filter.mp hp).2 with ⟨huv, hadj⟩
      rcases hG.exists_pos_of_adj hadj with ⟨j, hj1, hj2, hjd⟩
      have hjLt : j < 2 * m := by
        rw [← hEnd]; exact lt_of_lt_of_le hj2 (hG.off_mono (Nat.succ_le_of_lt u.isLt) (le_refl n))
      have hPj : P j = true := by
        simp only [P, decide_eq_true_eq, hOwn u j hj1 hj2, hjd]; exact huv
      have hPosLt : filterCount P j < m := by
        rw [← hCnt]; exact filterCount_lt_of_true hjLt hPj
      let e : Fin m := ⟨filterCount P j, hPosLt⟩
      have hje : jOf e = j := getElem_filter_range hjLt hPj
      refine ⟨e, Finset.mem_univ e, Prod.ext ?_ ?_⟩
      · exact Fin.ext ((hUV e).1.trans (by
          change mem owner (jOf e) = u.1; rw [hje, hOwn u j hj1 hj2]))
      · exact Fin.ext ((hUV e).2.trans (by change mem adjData (jOf e) = v.1; rw [hje, hjd]))
  rw [hSumS, Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.sum_filter]

/-! ### `lubyExtractEdgesProg`: CREW Ordered-Edge & Owner Extraction -/

/-- CREW PRAM program extracting ordered undirected edges `(edgeU[e] < edgeV[e])` and CSR owner
array `owner[0..2*m_r)` from `CSRGraph H`.
Inputs: `env 0 = n_r`, `arr 0 = adjOff`, `arr 1 = adjData`.
Outputs: `env 0 = m_r`, fresh `arr 0 = edgeU`, `arr 1 = edgeV`, `arr 2 = owner`. -/
def lubyExtractEdgesProg : PRAMProg :=
  .seq (.setReg 1 (.load 0 (.reg 0))) <|
  .seq (.allocFill 2 15 (.reg 1) (.const 0)) <|
  .seq (.parFor 14 (.reg 0)
    (.parWrite 15 (.sub (.load 0 (.add (.reg 14) (.const 1))) (.load 0 (.reg 14))) (.const 1)
      2 (.add (.load 0 (.reg 14)) (.reg 15)) (.reg 14))) <|
  .seq (.allocFill 3 15 (.reg 1) (.lt (.load 2 (.reg 15)) (.load 1 (.reg 15)))) <|
  .seq (.call [.reg 1] [2, 3] [2] [4] filterProg) <|
  .seq (.call [.reg 1] [1, 3] [3] [5] filterProg) <|
  .seq (.copyArrReg 0 4) <|
  .seq (.copyArrReg 1 5) <|
  .seq (.copyArrReg 2 2) <|
  .setReg 0 (.reg 2)

/-- Exact specification of `lubyExtractEdgesProg` on a CREW PRAM. -/
theorem eval_lubyExtractEdgesProg {w n_r : ℕ} {H : SimpleGraph (Fin n_r)} [DecidableRel H.Adj]
    {s : PRAMState}
    (hw : 4 ≤ w)
    (hBound : 8 * (n_r + 2 * H.edgeFinset.card + 2) < 2 ^ w)
    (he0 : s.env 0 = n_r)
    (hFresh0 : ¬ AllocUnder s.scope s.nextArr (s.arrEnv 0))
    (hFresh1 : ¬ AllocUnder s.scope s.nextArr (s.arrEnv 1))
    (hCSR : CSRGraph H w s.mem (s.arrEnv 0) (s.arrEnv 1)) :
    let m_r := H.edgeFinset.card
    ∃ s' W D R T,
      Eval .crew w lubyExtractEdgesProg s s' W D R T ∧
      s'.scope = s.scope ∧ s.nextArr < s'.nextArr ∧
      s'.env 0 = m_r ∧
      (∀ r ∈ [0, 1, 2], AllocUnder s.scope s.nextArr (s'.arrEnv r)) ∧
      (∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s'.mem aid j = s.mem aid j) ∧
      (∀ v : Fin n_r, ∀ j, s.mem (s.arrEnv 0) v.1 ≤ j → j < s.mem (s.arrEnv 0) (v.1 + 1) →
        s'.mem (s'.arrEnv 2) j = v.1) ∧
      (∀ e < m_r,
        s'.mem (s'.arrEnv 0) e < n_r ∧ s'.mem (s'.arrEnv 1) e < n_r ∧
        s'.mem (s'.arrEnv 0) e < s'.mem (s'.arrEnv 1) e) ∧
      (∀ (g : Fin n_r → Fin n_r → ℝ),
        ∑ e : Fin m_r,
          (if h : s'.mem (s'.arrEnv 0) e.1 < n_r ∧ s'.mem (s'.arrEnv 1) e.1 < n_r then
            g ⟨s'.mem (s'.arrEnv 0) e.1, h.1⟩ ⟨s'.mem (s'.arrEnv 1) e.1, h.2⟩
           else 0) =
        ∑ u : Fin n_r,
          ∑ v ∈ Finset.univ.filter (fun v : Fin n_r ↦ u.1 < v.1 ∧ H.Adj u v), g u v) ∧
      (∀ (g : Fin n_r → Fin n_r → ℕ),
        ∑ e : Fin m_r,
          (if h : s'.mem (s'.arrEnv 0) e.1 < n_r ∧ s'.mem (s'.arrEnv 1) e.1 < n_r then
            g ⟨s'.mem (s'.arrEnv 0) e.1, h.1⟩ ⟨s'.mem (s'.arrEnv 1) e.1, h.2⟩
           else 0) =
        ∑ u : Fin n_r,
          ∑ v ∈ Finset.univ.filter (fun v : Fin n_r ↦ u.1 < v.1 ∧ H.Adj u v), g u v) ∧
      W ≤ 1400 * (n_r + 2 * m_r + 2) ∧
      D ≤ 500 * (Nat.clog 2 (2 * m_r) + 1) + 100 := by
  intro m_r
  have hEnd : s.mem (s.arrEnv 0) n_r = 2 * m_r := hCSR.off_end_eq_two_mul_edges
  -- Step 1: `reg 1 := adjOff[n_r] = 2 * m_r`
  let s1 := s.setReg 1 (2 * m_r)
  have hE1 : Eval .crew w (.setReg 1 (.load 0 (.reg 0))) s s1 2 2 _ _ :=
    Eval.setReg_eq
      (WExpr.fits_load (WExpr.fits_reg (by rw [he0]; omega))
        (by rw [WExpr.eval_reg, he0, hEnd]; omega))
      (by simp [he0, hEnd]) (by funext q; rfl)
  -- Step 2: `allocFill 2` of length `2 * m_r` (`owner`)
  rcases allocFill_step (mode := .crew) (w := w) (arrReg := 2) (var := 15)
      (countExpr := .reg 1) (valExpr := .const 0) (s := s1)
      (WExpr.fits_reg (by simp [s1]; omega))
      (fun j hj ↦ by
        have hjm : j < 2 * m_r := by simpa [s1] using hj
        exact ⟨by omega, WExpr.fits_const (c := 0) (by omega)⟩) with
    ⟨s2, hE2, hs2Sc, hs2Nx, hs2A2, hs2AOth, hs2E, _, hs2O, _, _⟩
  simp only [s1, PRAMState.setReg_mem, PRAMState.setReg_arrEnv, PRAMState.setReg_scope,
      PRAMState.setReg_nextArr] at hs2Sc hs2Nx hs2A2 hs2AOth hs2O
  have hs2E0 : s2.env 0 = n_r := by rw [hs2E]; simp [s1, he0]
  have hs2E1 : s2.env 1 = 2 * m_r := by rw [hs2E]; simp [s1]
  have hs2A0 : s2.arrEnv 0 = s.arrEnv 0 := hs2AOth 0 (by omega)
  have hs2A1 : s2.arrEnv 1 = s.arrEnv 1 := hs2AOth 1 (by omega)
  have hs2M0 : ∀ j, s2.mem (s2.arrEnv 0) j = s.mem (s.arrEnv 0) j := fun j ↦ by
    rw [hs2A0]; exact hs2O _ j (AllocUnder.ne_of_not hFresh0 (AllocUnder.self _ _))
  have hs2M1 : ∀ j, s2.mem (s2.arrEnv 1) j = s.mem (s.arrEnv 1) j := fun j ↦ by
    rw [hs2A1]; exact hs2O _ j (AllocUnder.ne_of_not hFresh1 (AllocUnder.self _ _))
  have hA2Ne0 : s2.arrEnv 2 ≠ s.arrEnv 0 := by
    rw [hs2A2]; exact (AllocUnder.ne_of_not hFresh0 (AllocUnder.self _ _)).symm
  -- Step 3: `parFor 14` filling `owner[adjOff[v] + k] := v`
  let body := PRAMProg.parWrite 15
    (.sub (.load 0 (.add (.reg 14) (.const 1))) (.load 0 (.reg 14)))
    (.const 1) 2 (.add (.load 0 (.reg 14)) (.reg 15)) (.reg 14)
  let Post3 : ℕ → PRAMState → Prop := fun v stV ↦
    ∀ j, s.mem (s.arrEnv 0) v ≤ j → j < s.mem (s.arrEnv 0) (v + 1) →
      stV.mem (s2.arrEnv 2) j = v
  let Wb3 : ℕ → ℕ := fun v ↦
    if hv : v < n_r then 15 + 10 * H.degree ⟨v, hv⟩ else 0
  let Tb3 : ℕ → ArrId × ℕ → Prop := fun v p ↦
    p.1 = s2.arrEnv 2 ∧ s.mem (s.arrEnv 0) v ≤ p.2 ∧ p.2 < s.mem (s.arrEnv 0) (v + 1)
  rcases Eval.parFor_of_spec (mode := .crew) (w := w) (var := 14) (countExpr := .reg 0)
      (body := body) (s := s2) (WExpr.fits_reg (by rw [hs2E0]; omega))
      Post3 Wb3 (fun _ ↦ 20) (fun _ p ↦ p.1 = s.arrEnv 0) Tb3
      (fun v hv ↦ by
        have hvn : v < n_r := by simpa [hs2E0] using hv
        refine ⟨by omega, ?_⟩
        let stV : PRAMState :=
          { s2 with
            env := Function.update s2.env 14 v
            scope := v :: s2.nextArr :: s2.scope
            nextArr := 0 }
        have hOffV : s.mem (s.arrEnv 0) v ≤ 2 * m_r :=
          hEnd ▸ hCSR.off_mono (le_of_lt hvn) (le_refl n_r)
        have hOffV1 : s.mem (s.arrEnv 0) (v + 1) ≤ 2 * m_r :=
          hEnd ▸ hCSR.off_mono (Nat.succ_le_of_lt hvn) (le_refl n_r)
        have hDegEq : s.mem (s.arrEnv 0) (v + 1) - s.mem (s.arrEnv 0) v = H.degree ⟨v, hvn⟩ := by
          have hs := hCSR.off_succ ⟨v, hvn⟩; dsimp only at hs; omega
        have hCntFit : (WExpr.sub (.load 0 (.add (.reg 14) (.const 1))) (.load 0 (.reg 14))).Fits
            w stV.mem stV.arrEnv stV.env :=
          WExpr.fits_sub
            (WExpr.fits_load
              (WExpr.fits_add (WExpr.fits_reg (by simp [stV]; omega))
                (WExpr.fits_const (c := 1) (by omega)) (by simp [stV]; omega))
              (by simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_add,
                  stV, Function.update_self, hs2M0]
                  omega))
            (WExpr.fits_load (WExpr.fits_reg (by simp [stV]; omega))
              (by simp only [WExpr.eval_reg, stV, Function.update_self, hs2M0]; omega))
        have hCntEval : (WExpr.sub (.load 0 (.add (.reg 14) (.const 1))) (.load 0 (.reg 14))).eval
            w stV.mem stV.arrEnv stV.env = H.degree ⟨v, hvn⟩ := by
          simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop,
              WordBinOp.eval_sub, WordBinOp.eval_add, stV, Function.update_self, hs2M0]
          exact hDegEq
        rcases Eval.parWrite_exists (mode := .crew) (w := w) (var := 15) (arrReg := 2)
            (countExpr := .sub (.load 0 (.add (.reg 14) (.const 1))) (.load 0 (.reg 14)))
            (condExpr := .const 1) (idxExpr := .add (.load 0 (.reg 14)) (.reg 15))
            (valExpr := .reg 14) (s := stV) hCntFit
            (fun k hk ↦ by
              rw [hCntEval] at hk
              have hkLt : k < 2 ^ w := by
                have := hCSR.off_succ ⟨v, hvn⟩; dsimp only at this; omega
              refine ⟨hkLt, WExpr.fits_const (c := 1) (by omega), fun _ ↦ ⟨?_, ?_⟩⟩
              · exact WExpr.fits_add
                  (WExpr.fits_load
                    (WExpr.fits_reg (by
                      rw [Function.update_of_ne (by decide : (14 : ℕ) ≠ 15)]
                      simp [stV]; omega))
                    (by simp only [WExpr.eval_reg,
                        Function.update_of_ne (by decide : (14 : ℕ) ≠ 15), stV,
                        Function.update_self, hs2M0]; omega))
                  (WExpr.fits_reg (by simp [hkLt]))
                  (by simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self,
                      Function.update_of_ne (by decide : (14 : ℕ) ≠ 15), stV, hs2M0]
                      have := hCSR.off_succ ⟨v, hvn⟩; dsimp only at this; omega)
              · exact WExpr.fits_reg (by
                  rw [Function.update_of_ne (by decide : (14 : ℕ) ≠ 15)]; simp [stV]; omega))
            (fun k₁ _ k₂ _ _ _ hEq ↦ by
              simp only [WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop, WordBinOp.eval_add,
                  Function.update_self, Function.update_of_ne (by decide : (14 : ℕ) ≠ 15), stV,
                  hs2M0] at hEq
              omega) with
          ⟨memV, hEv, hWv, _⟩
        refine ⟨{ stV with mem := memV }, _, _, _, _, hEv, fun j hj1 hj2 ↦ ?_, ?_, ?_, ?_, ?_⟩
        · have hk : j - s.mem (s.arrEnv 0) v < H.degree ⟨v, hvn⟩ := by omega
          have hwj := hWv (j - s.mem (s.arrEnv 0) v) (by rw [hCntEval]; exact hk)
            (by simp)
          simp only [WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop, WordBinOp.eval_add,
              Function.update_self, Function.update_of_ne (by decide : (14 : ℕ) ≠ 15), stV,
              hs2M0] at hwj
          rwa [Nat.add_sub_of_le hj1] at hwj
        · rw [hCntEval]
          simp only [Wb3, hvn, ↓reduceDIte, WExpr.cost_const, WExpr.cost_reg, WExpr.cost_load,
              WExpr.cost_binop]; omega
        · simp
        · intro p hp
          rcases hp with h1 | ⟨t, _, h2 | ⟨_, h3 | h4⟩⟩
          · simp only [WExpr.reads_const, WExpr.reads_reg, WExpr.reads_load, WExpr.reads_binop, stV,
              hs2A0, or_false, false_or] at h1
            rcases h1 with h | h <;> rw [h]
          · simp at h2
          · simp only [WExpr.reads_reg, WExpr.reads_load, WExpr.reads_binop, stV, hs2A0, or_false,
              false_or] at h3
            rw [h3]
          · simp at h4
        · rintro ⟨aid, pos⟩ ⟨rfl, t, ht, _, hEq⟩
          rw [hCntEval] at ht
          simp only [WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop, WordBinOp.eval_add,
              Function.update_self, Function.update_of_ne (by decide : (14 : ℕ) ≠ 15), stV,
              hs2M0] at hEq
          have hs := hCSR.off_succ ⟨v, hvn⟩; dsimp only at hs
          exact ⟨rfl, by omega, by omega⟩)
      (fun t₁ ht₁ t₂ ht₂ hne p ⟨h1, h2⟩ ↦ by
        have h1n : t₁ < n_r := by simpa [hs2E0] using ht₁
        have h2n : t₂ < n_r := by simpa [hs2E0] using ht₂
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := hCSR.off_mono (show t₁ + 1 ≤ t₂ by omega) (le_of_lt h2n); omega
        · have := hCSR.off_mono (show t₂ + 1 ≤ t₁ by omega) (le_of_lt h1n); omega)
      (fun _ _ _ _ _ p ⟨hR, hT⟩ ↦ hA2Ne0 (hT.1.symm.trans hR)) with
    ⟨mem3, st3, W3, D3, R3, T3, hE3, hPost3, hWr3, hOth3, hW3, hD3, _, _⟩
  set s3 : PRAMState := { s2 with mem := mem3, nextArr := s2.nextArr + 1 }
  have hs3Sc : s3.scope = s.scope := hs2Sc
  have hs3Nx : s3.nextArr = s.nextArr + 2 := by change s2.nextArr + 1 = _; omega
  have hs3E1 : s3.env 1 = 2 * m_r := hs2E1
  have hs3Pres : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s3.mem aid j = s.mem aid j := by
    intro aid j hNA
    have hNe2 : aid ≠ s2.arrEnv 2 := by
      rw [hs2A2]; exact AllocUnder.ne_of_not hNA (AllocUnder.self _ _)
    change mem3 aid j = _
    rw [hOth3 aid j (fun t _ hT ↦ hNe2 hT.1)]
    exact hs2O aid j (by rw [← hs2A2]; exact hNe2)
  have hs3Own : ∀ v : Fin n_r, ∀ j,
      s.mem (s.arrEnv 0) v.1 ≤ j → j < s.mem (s.arrEnv 0) (v.1 + 1) →
      s3.mem (s3.arrEnv 2) j = v.1 := fun v j hj1 hj2 ↦ by
    change mem3 (s2.arrEnv 2) j = v.1
    rw [hWr3 v.1 (by simp [hs2E0]) (s2.arrEnv 2) j ⟨rfl, hj1, hj2⟩]
    exact hPost3 v.1 (by simp [hs2E0]) j hj1 hj2
  have hs3OwnLt : ∀ j < 2 * m_r, s3.mem (s3.arrEnv 2) j < n_r := fun j hj ↦ by
    rcases (hCSR.existsUnique_owner (hEnd.symm ▸ hj)).exists with ⟨v, hv1, hv2⟩
    rw [hs3Own v j hv1 hv2]; exact v.isLt
  have hs3AdjLt : ∀ j < 2 * m_r, s.mem (s.arrEnv 1) j < n_r := fun j hj ↦ by
    rcases (hCSR.existsUnique_owner (hEnd.symm ▸ hj)).exists with ⟨v, hv1, hv2⟩
    exact (hCSR.adj_mem v j hv1 hv2).1
  -- Step 4: `allocFill 3` for `flag[j] := (owner[j] < adjData[j])`
  rcases allocFill_step (mode := .crew) (w := w) (arrReg := 3) (var := 15)
      (countExpr := .reg 1) (valExpr := .lt (.load 2 (.reg 15)) (.load 1 (.reg 15))) (s := s3)
      (WExpr.fits_reg (by rw [hs3E1]; omega))
      (fun j hj ↦ by
        have hjm : j < 2 * m_r := by simpa [hs3E1] using hj
        have hL2 : (WExpr.load 2 (.reg 15)).Fits w s3.mem s3.arrEnv (Function.update s3.env 15 j) :=
          WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by simp only [WExpr.eval_reg, Function.update_self]; have := hs3OwnLt j hjm; omega)
        have hL1 : (WExpr.load 1 (.reg 15)).Fits w s3.mem s3.arrEnv (Function.update s3.env 15 j) :=
          WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by simp only [WExpr.eval_reg, Function.update_self,
                show s3.arrEnv 1 =
              s.arrEnv 1 from hs2A1,
                hs3Pres _ j hFresh1]; have := hs3AdjLt j hjm; omega)
        exact ⟨by omega, WExpr.fits_lt (by omega) hL2 hL1⟩) with
    ⟨s4, hE4, hs4Sc, hs4Nx, hs4A3, hs4AOth, hs4E, hs4W, hs4O, _, _⟩
  have hs4Sc' : s4.scope = s.scope := hs4Sc.trans hs3Sc
  have hs4Nx' : s4.nextArr = s.nextArr + 3 := by omega
  have hs4Pres3 : ∀ aid j, ¬ AllocUnder s3.scope s3.nextArr aid → s4.mem aid j = s3.mem aid j :=
    fun aid j hNA ↦ hs4O aid j (AllocUnder.ne_of_not hNA (AllocUnder.self _ _))
  have hs4Pres0 : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s4.mem aid j = s.mem aid j :=
    fun aid j hNA ↦
      (hs4Pres3 aid j fun hA ↦ by rw [hs3Sc] at hA; exact hNA (AllocUnder.mono (by omega) hA)).trans
        (hs3Pres aid j hNA)
  have hs4A1 : s4.arrEnv 1 = s.arrEnv 1 := (hs4AOth 1 (by omega)).trans hs2A1
  have hs4A2 : s4.arrEnv 2 = s.nextArr :: s.scope := (hs4AOth 2 (by omega)).trans hs2A2
  have hs4A3' : s4.arrEnv 3 = (s.nextArr + 2) :: s.scope := by rw [hs4A3, hs3Sc, hs3Nx]
  have hs4Own : ∀ j, s4.mem (s4.arrEnv 2) j = s3.mem (s3.arrEnv 2) j := fun j ↦ by
    rw [hs4AOth 2 (by omega), hs4Pres3 _ j (by
      change ¬ AllocUnder s3.scope s3.nextArr (s2.arrEnv 2)
      rw [hs2A2, hs3Sc, hs3Nx]; exact not_allocUnder_cons_of_lt (by omega))]
  let P : ℕ → Bool := fun j ↦ decide (s3.mem (s3.arrEnv 2) j < s.mem (s.arrEnv 1) j)
  have hCntP : filterCount P (2 * m_r) = m_r := by
    have hCSR3 : CSRGraph H w s3.mem (s.arrEnv 0) (s.arrEnv 1) :=
      { off_zero := by rw [hs3Pres _ 0 hFresh0]; exact hCSR.off_zero
        off_succ := fun v ↦ by rw [hs3Pres _ _ hFresh0, hs3Pres _ _ hFresh0]; exact hCSR.off_succ v
        total_lt := by rw [hs3Pres _ _ hFresh0]; exact hCSR.total_lt
        n_lt := hCSR.n_lt
        adj_mem := fun v k h1 h2 ↦ by
          rw [hs3Pres _ _ hFresh0] at h1 h2; rw [hs3Pres _ _ hFresh1]; exact hCSR.adj_mem v k h1 h2
        adj_nodup := fun v k₁ k₂ a1 b1 a2 b2 hEq ↦ by
          rw [hs3Pres _ _ hFresh0] at a1 b1 a2 b2; rw [hs3Pres _ _ hFresh1,
            hs3Pres _ _ hFresh1] at hEq
          exact hCSR.adj_nodup v k₁ k₂ a1 b1 a2 b2 hEq }
    have hEqP : P = fun j ↦ decide (s3.mem (s3.arrEnv 2) j < s3.mem (s.arrEnv 1) j) := by
      funext j; rw [hs3Pres _ j hFresh1]
    rw [hEqP]
    exact filterCount_csr_ordered hCSR3 (fun v j h1 h2 ↦ by
      rw [hs3Pres _ _ hFresh0] at h1 h2; exact hs3Own v j h1 h2)
  have hs4Flg : ∀ j < 2 * m_r, s4.mem (s4.arrEnv 3) j = if P j then 1 else 0 := fun j hj ↦ by
    rw [hs4A3, hs4W j (by simpa [hs3E1] using hj)]
    simp only [WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop, WordBinOp.eval_lt,
        Function.update_self, show s3.arrEnv 1 = s.arrEnv 1 from hs2A1, hs3Pres _ j hFresh1, P]
    by_cases hlt : s3.mem (s3.arrEnv 2) j < s.mem (s.arrEnv 1) j <;> simp [hlt]
  -- Step 5: call `filterProg` on `(owner, flag)` → `arr 4 = edgeU`, `reg 2 = m_r`
  let sc5 : PRAMState :=
    { mem := s4.mem
      env := fun i ↦ ([WExpr.reg 1].map (WExpr.eval w s4.mem s4.arrEnv s4.env)).getD i 0
      arrEnv := fun i ↦ s4.arrEnv ([2, 3].getD i 0)
      scope := s4.nextArr :: s4.scope
      nextArr := 0 }
  have hsc5_e0 : sc5.env 0 = 2 * m_r := by simp [sc5, hs4E, hs3E1]
  have hsc5_a0 : sc5.arrEnv 0 = s4.arrEnv 2 := rfl
  have hsc5_a1 : sc5.arrEnv 1 = s4.arrEnv 3 := rfl
  rcases eval_filterProg (w := w) (s := sc5) hw (by rw [hsc5_e0]; omega)
      (fun hA ↦ by
        have hL := AllocUnder.of_child hA; rw [hsc5_a0, hs4A2, hs4Sc', hs4Nx'] at hL
        exact not_allocUnder_cons_of_lt (by omega) hL)
      (fun hA ↦ by
        have hL := AllocUnder.of_child hA; rw [hsc5_a1, hs4A3', hs4Sc', hs4Nx'] at hL
        exact not_allocUnder_cons_of_lt (by omega) hL)
      (fun j hj ↦ by
        rw [hsc5_e0] at hj; change s4.mem (s4.arrEnv 2) j < 2 ^ w
        rw [hs4Own]; have := hs3OwnLt j hj; omega)
      (fun j hj ↦ by
        rw [hsc5_e0] at hj; change s4.mem (s4.arrEnv 3) j ≤ 1
        rw [hs4Flg j hj]; split_ifs <;> omega) with
    ⟨sb5, W5, D5, R5, T5, hEb5, _, _, hsb5A0, hTb5, _, hsb5E0, hsb5Mem, hW5, hD5⟩
  have hCall5 := Eval.call (mode := .crew) (w := w) (argExprs := [.reg 1]) (arrArgs := [2, 3])
    (retRegs := [2]) (retArrs := [4]) (body := filterProg) (s := s4)
    (fun e he ↦ by
      simp only [List.mem_singleton] at he; subst he
      exact WExpr.fits_reg (by rw [hs4E, hs3E1]; omega)) hEb5
  set s5 : PRAMState :=
    { s4 with
      mem := sb5.mem
      env := writeRegs s4.env [2] ((List.range 1).map sb5.env)
      arrEnv := writeRegs s4.arrEnv [4] ((List.range 1).map sb5.arrEnv)
      nextArr := s4.nextArr + 1 }
  have hs5Pres4 : ∀ aid j, ¬ AllocUnder s4.scope s4.nextArr aid → s5.mem aid j = s4.mem aid j :=
    fun aid j hNA ↦ Eval.mem_eq_of_not_writes hEb5 fun hT ↦
      hNA (AllocUnder.of_child (hTb5 aid j hT))
  have hs5Sc : s5.scope = s.scope := hs4Sc'
  have hs5Nx : s5.nextArr = s.nextArr + 4 := by change s4.nextArr + 1 = _; omega
  have hPred5 : ∀ j < 2 * m_r, decide (sc5.mem (sc5.arrEnv 1) j ≠ 0) = P j := fun j hj ↦ by
    change decide (s4.mem (s4.arrEnv 3) j ≠ 0) = P j
    rw [hs4Flg j hj]; cases P j <;> simp
  have hFiltEq5 : (List.range (2 * m_r)).filter (fun j ↦ decide (sc5.mem (sc5.arrEnv 1) j ≠ 0)) =
      (List.range (2 * m_r)).filter P :=
    List.filter_congr fun j hj ↦ hPred5 j (List.mem_range.mp hj)
  have hCnt5 : filterCount (fun j ↦ decide (sc5.mem (sc5.arrEnv 1) j ≠ 0)) (2 * m_r) = m_r := by
    change ((List.range (2 * m_r)).filter _).length = m_r
    rw [hFiltEq5]; exact hCntP
  have hs5E2 : s5.env 2 = m_r := by
    have h0 : sb5.env 0 = m_r := by rw [hsb5E0, hsc5_e0, hCnt5]
    simp [s5, List.range_one, h0]
  -- Step 6: call `filterProg` on `(adjData, flag)` → `arr 5 = edgeV`
  let sc6 : PRAMState :=
    { mem := s5.mem
      env := fun i ↦ ([WExpr.reg 1].map (WExpr.eval w s5.mem s5.arrEnv s5.env)).getD i 0
      arrEnv := fun i ↦ s5.arrEnv ([1, 3].getD i 0)
      scope := s5.nextArr :: s5.scope
      nextArr := 0 }
  have hsc6_e0 : sc6.env 0 = 2 * m_r := by
    simp [sc6, s5, List.range_one, hs4E, hs3E1]
  have hs5A1 : s5.arrEnv 1 = s.arrEnv 1 := by simp [s5, List.range_one, hs4A1]
  have hs5A3 : s5.arrEnv 3 = (s.nextArr + 2) :: s.scope := by
    simp [s5, List.range_one, hs4A3']
  have hsc6_a0 : sc6.arrEnv 0 = s.arrEnv 1 := hs5A1
  have hsc6_a1 : sc6.arrEnv 1 = (s.nextArr + 2) :: s.scope := hs5A3
  have hs5Pres0 : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s5.mem aid j = s.mem aid j :=
    fun aid j hNA ↦
      (hs5Pres4 aid j fun hA ↦ by
        rw [hs4Sc'] at hA; exact hNA (AllocUnder.mono (by omega) hA)).trans
        (hs4Pres0 aid j hNA)
  have hs5Flg : ∀ j < 2 * m_r, s5.mem ((s.nextArr + 2) :: s.scope) j = if P j then 1 else 0 :=
    fun j hj ↦ by
      rw [hs5Pres4 _ j (by rw [hs4Sc', hs4Nx']; exact not_allocUnder_cons_of_lt (by omega)),
        ← hs4A3']
      exact hs4Flg j hj
  rcases eval_filterProg (w := w) (s := sc6) hw (by rw [hsc6_e0]; omega)
      (fun hA ↦ by
        have hL := AllocUnder.of_child hA; rw [hsc6_a0, hs5Sc] at hL
        exact hFresh1 (AllocUnder.mono (by omega) hL))
      (fun hA ↦ by
        have hL := AllocUnder.of_child hA; rw [hsc6_a1, hs5Sc, hs5Nx] at hL
        exact not_allocUnder_cons_of_lt (by omega) hL)
      (fun j hj ↦ by
        rw [hsc6_e0] at hj; rw [hsc6_a0]; change s5.mem (s.arrEnv 1) j < 2 ^ w
        rw [hs5Pres0 _ j hFresh1]; have := hs3AdjLt j hj; omega)
      (fun j hj ↦ by
        rw [hsc6_e0] at hj; rw [hsc6_a1]; change s5.mem ((s.nextArr + 2) :: s.scope) j ≤ 1
        rw [hs5Flg j hj]; split_ifs <;> omega) with
    ⟨sb6, W6, D6, R6, T6, hEb6, _, _, hsb6A0, hTb6, _, _, hsb6Mem, hW6, hD6⟩
  have hCall6 := Eval.call (mode := .crew) (w := w) (argExprs := [.reg 1]) (arrArgs := [1, 3])
    (retRegs := [3]) (retArrs := [5]) (body := filterProg) (s := s5)
    (fun e he ↦ by
      simp only [List.mem_singleton] at he; subst he
      exact WExpr.fits_reg (by simp [s5, List.range_one, hs4E, hs3E1]; omega)) hEb6
  set s6 : PRAMState :=
    { s5 with
      mem := sb6.mem
      env := writeRegs s5.env [3] ((List.range 1).map sb6.env)
      arrEnv := writeRegs s5.arrEnv [5] ((List.range 1).map sb6.arrEnv)
      nextArr := s5.nextArr + 1 }
  have hs6Pres5 : ∀ aid j, ¬ AllocUnder s5.scope s5.nextArr aid → s6.mem aid j = s5.mem aid j :=
    fun aid j hNA ↦ Eval.mem_eq_of_not_writes hEb6 fun hT ↦
      hNA (AllocUnder.of_child (hTb6 aid j hT))
  have hs6Pres0 : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s6.mem aid j = s.mem aid j :=
    fun aid j hNA ↦
      (hs6Pres5 aid j fun hA ↦ by rw [hs5Sc] at hA; exact hNA (AllocUnder.mono (by omega) hA)).trans
        (hs5Pres0 aid j hNA)
  -- Steps 7–10: register/array moves
  let s7 := s6.setArr 0 (s6.arrEnv 4)
  have hE7 : Eval .crew w (.copyArrReg 0 4) s6 s7 1 1 (fun _ ↦ False) (fun _ ↦ False) :=
    Eval.copyArrReg 0 4 s6
  let s8 := s7.setArr 1 (s7.arrEnv 5)
  have hE8 : Eval .crew w (.copyArrReg 1 5) s7 s8 1 1 (fun _ ↦ False) (fun _ ↦ False) :=
    Eval.copyArrReg 1 5 s7
  let s9 := s8.setArr 2 (s8.arrEnv 2)
  have hE9 : Eval .crew w (.copyArrReg 2 2) s8 s9 1 1 (fun _ ↦ False) (fun _ ↦ False) :=
    Eval.copyArrReg 2 2 s8
  let s10 := s9.setReg 0 m_r
  have hE10 : Eval .crew w (.setReg 0 (.reg 2)) s9 s10 1 1 _ _ :=
    Eval.setReg_eq
      (WExpr.fits_reg (by
        change s6.env 2 < 2 ^ w; simp [s6, List.range_one, hs5E2]; omega))
      (by change s6.env 2 = m_r; simp [s6, List.range_one, hs5E2])
      (by funext q; rfl)
  -- Consolidate output arrays & values on `s10`
  have hs10A0 : s10.arrEnv 0 = sb5.arrEnv 0 := by
    simp [s10, s9, s8, s7, s6, s5, List.range_one]
  have hs10A1 : s10.arrEnv 1 = sb6.arrEnv 0 := by
    simp [s10, s9, s8, s7, s6, List.range_one]
  have hs10A2 : s10.arrEnv 2 = s.nextArr :: s.scope := by
    simp [s10, s9, s8, s7, s6, s5, List.range_one, hs4A2]
  have hOwnOut : ∀ v : Fin n_r, ∀ j,
      s.mem (s.arrEnv 0) v.1 ≤ j → j < s.mem (s.arrEnv 0) (v.1 + 1) →
      s10.mem (s10.arrEnv 2) j = v.1 := fun v j h1 h2 ↦ by
    rw [hs10A2]; change s6.mem (s.nextArr :: s.scope) j = v.1
    rw [hs6Pres5 _ j (by rw [hs5Sc, hs5Nx]; exact not_allocUnder_cons_of_lt (by omega)),
      hs5Pres4 _ j (by rw [hs4Sc', hs4Nx']; exact not_allocUnder_cons_of_lt (by omega)),
      ← hs4A2, hs4Own]
    exact hs3Own v j h1 h2
  have hEdgeUV : ∀ e (he : e < m_r),
      let j := ((List.range (2 * m_r)).filter P)[e]'(lt_of_lt_of_eq he hCntP.symm)
      s10.mem (s10.arrEnv 0) e = s3.mem (s3.arrEnv 2) j ∧
      s10.mem (s10.arrEnv 1) e = s.mem (s.arrEnv 1) j := fun e he ↦ by
    constructor
    · rw [hs10A0]; change s6.mem (sb5.arrEnv 0) e = _
      rw [hs6Pres5 _ e (by
        change ¬ AllocUnder s4.scope (s4.nextArr + 1) (sb5.arrEnv 0)
        exact not_allocUnder_succ_of_child hsb5A0)]
      change sb5.mem (sb5.arrEnv 0) e = _
      have hm := hsb5Mem e (by rw [hsc5_e0, hCnt5]; exact he)
      rw [hm]; simp only [hsc5_e0, hFiltEq5]; exact hs4Own _
    · rw [hs10A1]; change sb6.mem (sb6.arrEnv 0) e = _
      have hPred6 : ∀ j < 2 * m_r, decide (sc6.mem (sc6.arrEnv 1) j ≠ 0) = P j := fun j hj ↦ by
        rw [hsc6_a1]; change decide (s5.mem ((s.nextArr + 2) :: s.scope) j ≠ 0) = P j
        rw [hs5Flg j hj]; cases P j <;> simp
      have hFiltEq6 : (List.range (2 * m_r)).filter
          (fun j ↦ decide (sc6.mem (sc6.arrEnv 1) j ≠ 0)) = (List.range (2 * m_r)).filter P :=
        List.filter_congr fun j hj ↦ hPred6 j (List.mem_range.mp hj)
      have hCnt6 : filterCount (fun j ↦ decide (sc6.mem (sc6.arrEnv 1) j ≠ 0)) (2 * m_r) = m_r := by
        change ((List.range (2 * m_r)).filter _).length = m_r
        rw [hFiltEq6]; exact hCntP
      have hm := hsb6Mem e (by rw [hsc6_e0, hCnt6]; exact he)
      rw [hm]; simp only [hsc6_e0, hFiltEq6]
      rw [hsc6_a0]; change s5.mem (s.arrEnv 1) _ = _
      exact hs5Pres0 _ _ hFresh1
  have hEdgeLt : ∀ e < m_r,
      s10.mem (s10.arrEnv 0) e < n_r ∧ s10.mem (s10.arrEnv 1) e < n_r ∧
      s10.mem (s10.arrEnv 0) e < s10.mem (s10.arrEnv 1) e := fun e he ↦ by
    have huv := hEdgeUV e he
    let j := ((List.range (2 * m_r)).filter P)[e]'(lt_of_lt_of_eq he hCntP.symm)
    have hMem := List.getElem_mem (lt_of_lt_of_eq he hCntP.symm :
      e < ((List.range (2 * m_r)).filter P).length)
    rw [List.mem_filter, List.mem_range] at hMem
    have hP : s3.mem (s3.arrEnv 2) j < s.mem (s.arrEnv 1) j := by
      have hPm := hMem.2; simp only [P, decide_eq_true_eq] at hPm; exact hPm
    rw [huv.1, huv.2]
    exact ⟨hs3OwnLt j hMem.1, hs3AdjLt j hMem.1, hP⟩
  have hSumPoly : ∀ {β : Type} [AddCommMonoid β] (g : Fin n_r → Fin n_r → β),
      ∑ e : Fin m_r,
        (if h : s10.mem (s10.arrEnv 0) e.1 < n_r ∧ s10.mem (s10.arrEnv 1) e.1 < n_r then
          g ⟨s10.mem (s10.arrEnv 0) e.1, h.1⟩ ⟨s10.mem (s10.arrEnv 1) e.1, h.2⟩
         else 0) =
      ∑ u : Fin n_r,
        ∑ v ∈ Finset.univ.filter (fun v : Fin n_r ↦ u.1 < v.1 ∧ H.Adj u v), g u v := by
    intro β _ g
    have hCSR3 : CSRGraph H w s3.mem (s.arrEnv 0) (s.arrEnv 1) :=
      { off_zero := by rw [hs3Pres _ 0 hFresh0]; exact hCSR.off_zero
        off_succ := fun v ↦ by rw [hs3Pres _ _ hFresh0, hs3Pres _ _ hFresh0]; exact hCSR.off_succ v
        total_lt := by rw [hs3Pres _ _ hFresh0]; exact hCSR.total_lt
        n_lt := hCSR.n_lt
        adj_mem := fun v k h1 h2 ↦ by
          rw [hs3Pres _ _ hFresh0] at h1 h2; rw [hs3Pres _ _ hFresh1]; exact hCSR.adj_mem v k h1 h2
        adj_nodup := fun v k₁ k₂ a1 b1 a2 b2 hEq ↦ by
          rw [hs3Pres _ _ hFresh0] at a1 b1 a2 b2; rw [hs3Pres _ _ hFresh1,
            hs3Pres _ _ hFresh1] at hEq
          exact hCSR.adj_nodup v k₁ k₂ a1 b1 a2 b2 hEq }
    let uF : Fin m_r → Fin n_r := fun e ↦ ⟨s10.mem (s10.arrEnv 0) e.1, (hEdgeLt e.1 e.2).1⟩
    let vF : Fin m_r → Fin n_r := fun e ↦ ⟨s10.mem (s10.arrEnv 1) e.1, (hEdgeLt e.1 e.2).2.1⟩
    have hLHS : ∑ e : Fin m_r,
        (if h : s10.mem (s10.arrEnv 0) e.1 < n_r ∧ s10.mem (s10.arrEnv 1) e.1 < n_r then
          g ⟨s10.mem (s10.arrEnv 0) e.1, h.1⟩ ⟨s10.mem (s10.arrEnv 1) e.1, h.2⟩
         else 0) = ∑ e : Fin m_r, g (uF e) (vF e) := by
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      have hlt := hEdgeLt e.1 e.2
      simp only [hlt.1, hlt.2.1, and_self, ↓reduceDIte, uF, vF]
    rw [hLHS]
    exact sum_filtered_csr_edges hCSR3
      (fun v j h1 h2 ↦ by rw [hs3Pres _ _ hFresh0] at h1 h2; exact hs3Own v j h1 h2) g uF vF
      (fun e ↦ by
        have huv := hEdgeUV e.1 e.2
        dsimp only [uF, vF]
        simp only [hs3Pres _ _ hFresh1]
        exact huv)
  refine ⟨s10, _, _, _, _,
    Eval.seq hE1 (Eval.seq hE2 (Eval.seq hE3 (Eval.seq hE4 (Eval.seq hCall5 (Eval.seq hCall6
      (Eval.seq hE7 (Eval.seq hE8 (Eval.seq hE9 hE10)))))))),
    hs5Sc, by change s.nextArr < s5.nextArr + 1; omega,
    by simp [s10],
    fun r hr ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · rw [hs10A0]
        exact AllocUnder.mono (by omega) (hs4Sc' ▸ AllocUnder.of_child hsb5A0)
      · rw [hs10A1]
        exact AllocUnder.mono (by omega) (hs5Sc ▸ AllocUnder.of_child hsb6A0)
      · rw [hs10A2]; exact AllocUnder.self _ _,
    hs6Pres0, hOwnOut, hEdgeLt, fun g ↦ hSumPoly g, fun g ↦ hSumPoly g, ?_, ?_⟩
  · have hSumW3 : ∑ v ∈ Finset.range n_r, Wb3 v = 15 * n_r + 20 * m_r := by
      have hFin : ∑ v ∈ Finset.range n_r, Wb3 v = ∑ v : Fin n_r, (15 + 10 * H.degree v) := by
        rw [← Fin.sum_univ_eq_sum_range Wb3]
        refine Finset.sum_congr rfl fun v _ ↦ by simp [Wb3, v.isLt]
      rw [hFin, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, ← Finset.mul_sum, SimpleGraph.sum_degrees_eq_twice_card_edges H]
      ring
    rw [show (WExpr.reg 0).eval w s2.mem s2.arrEnv s2.env = n_r from hs2E0, hSumW3] at hW3
    rw [hsc5_e0] at hW5; rw [hsc6_e0] at hW6
    have hL1 : (WExpr.reg 1).eval w s1.mem s1.arrEnv s1.env = 2 * m_r := by
      simp [s1]
    have hL3 : (WExpr.reg 1).eval w s3.mem s3.arrEnv s3.env = 2 * m_r := hs3E1
    rw [hL1, hL3]
    simp only [WExpr.cost_const, WExpr.cost_reg, WExpr.cost_load, WExpr.cost_binop, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil]
      at hW3 hW5 hW6 ⊢
    omega
  · have hSupD3 : (Finset.range ((WExpr.reg 0).eval w s2.mem s2.arrEnv s2.env)).sup (fun _ ↦ 20) ≤
        20 := Finset.sup_le fun _ _ ↦ le_refl 20
    rw [hsc5_e0] at hD5; rw [hsc6_e0] at hD6
    simp only [WExpr.cost_const, WExpr.cost_reg, WExpr.cost_load, WExpr.cost_binop, List.map_cons,
        List.map_nil, List.foldr_cons, List.foldr_nil]
      at hD3 hD5 hD6 ⊢
    omega


end Papers.arxiv_2608_08296
