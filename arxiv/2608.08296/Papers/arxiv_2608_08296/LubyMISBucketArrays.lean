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

public import Papers.arxiv_2608_08296.LubyMISBucket
public import Papers.arxiv_2608_08296.ColeSort
import Papers.arxiv_2608_08296.LubyColoringStep
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Ring

/-!
# Strict-CREW Bucket Edge Arrays (`outDegT`, Sorted `E_ST`, `E_SS`) for Deterministic MIS

This module defines the invariant predicates `MISSortedST` and `MISDirectedSS` for the compacted
bipartite and internal edge arrays used by the deterministic bit-fixing MIS halving rounds, and
implements the strict-CREW PRAM program `lubyMISBucketArraysProg` that constructs `outDegT`,
lexicographically sorted `E_ST`, and directed `E_SS` from the 2D bucket selector output.

## Main definitions

- `MISSortedST`: strictly lexicographically sorted representation of `{(w, v) ∈ T × U | v ≺ w}`.
- `MISDirectedSS`: duplicate-free representation of directed edges `{(v, u) ∈ U × U | H.Adj v u}`.
- `lubyMISBucketArraysProg`: strict-CREW PRAM program computing `outDegT`, sorted `E_ST`, and
  `E_SS`.

## Main results

- `MISSortedST.len_eq_misA`, `MISDirectedSS.sum_eq`: exact summation and cardinality identities.
- `eval_lubyMISBucketArraysProg`: exact strict-CREW specification in `O((n_r + m_r + 1) log n_r)`
  work and `O(log n_r)` depth.
-/

public section

namespace Papers.arxiv_2608_08296

/-! ### Edge-List Invariants (`MISSortedST` and `MISDirectedSS`) -/

/-- `estW[0..lenST)` and `estV[0..lenST)` list every oriented edge `(v, w)` with `v ∈ U`, `w ∈ T`,
and `misEdgeLt H v w` exactly once, in strictly increasing lexicographic order of `(w, v)`
(encoded as `w * n_r + v`). -/
@[expose] def MISSortedST {n_r : ℕ} (H : SimpleGraph (Fin n_r)) [DecidableRel H.Adj]
    (T U : Finset (Fin n_r)) (lenST : ℕ) (mem : Mem) (estW estV : ArrId) : Prop :=
  (∀ i < lenST, ∃ (w v : Fin n_r), mem estW i = w.1 ∧ mem estV i = v.1 ∧
    w ∈ T ∧ v ∈ U ∧ misEdgeLt H v w) ∧
  (∀ i₁ i₂, i₁ < i₂ → i₂ < lenST →
    mem estW i₁ * n_r + mem estV i₁ < mem estW i₂ * n_r + mem estV i₂) ∧
  (∀ w ∈ T, ∀ v ∈ U, misEdgeLt H v w →
    ∃ i < lenST, mem estW i = w.1 ∧ mem estV i = v.1)

/-- `essV[0..lenSS)` and `essU[0..lenSS)` list every ordered adjacent pair `(v, u) ∈ U × U` with
`H.Adj v u` exactly once (no duplicates). -/
@[expose] def MISDirectedSS {n_r : ℕ} (H : SimpleGraph (Fin n_r))
    (U : Finset (Fin n_r)) (lenSS : ℕ) (mem : Mem) (essV essU : ArrId) : Prop :=
  (∀ i < lenSS, ∃ (v u : Fin n_r), mem essV i = v.1 ∧ mem essU i = u.1 ∧
    v ∈ U ∧ u ∈ U ∧ H.Adj v u) ∧
  (∀ i₁ i₂, i₁ < lenSS → i₂ < lenSS →
    mem essV i₁ = mem essV i₂ → mem essU i₁ = mem essU i₂ → i₁ = i₂) ∧
  (∀ v ∈ U, ∀ u ∈ U, H.Adj v u →
    ∃ i < lenSS, mem essV i = v.1 ∧ mem essU i = u.1)

/-- In a `MISSortedST` representation, `lenST = misA H T U`. -/
theorem MISSortedST.len_eq_misA {n_r lenST : ℕ} {H : SimpleGraph (Fin n_r)} [DecidableRel H.Adj]
    {T U : Finset (Fin n_r)} {mem : Mem} {estW estV : ArrId}
    (hST : MISSortedST H T U lenST mem estW estV) :
    lenST = misA H T U := by
  have hCard : (Finset.range lenST).card =
      (T.sigma fun w ↦ U.filter fun v ↦ misEdgeLt H v w).card := by
    refine Finset.card_bij
      (fun i hi ↦
        have hlt := Finset.mem_range.mp hi
        have hEx := hST.1 i hlt
        ⟨⟨mem estW i, by rcases hEx with ⟨w, _, hw, _⟩; rw [hw]; exact w.isLt⟩,
         ⟨mem estV i, by rcases hEx with ⟨_, v, _, hv, _⟩; rw [hv]; exact v.isLt⟩⟩)
      (fun i hi ↦ by
        rcases hST.1 i (Finset.mem_range.mp hi) with ⟨w, v, hw, hv, hwT, hvU, hori⟩
        simp only [Finset.mem_sigma, Finset.mem_filter]
        have hW : (⟨mem estW i, by rw [hw]; exact w.isLt⟩ : Fin n_r) = w := Fin.ext hw
        have hV : (⟨mem estV i, by rw [hv]; exact v.isLt⟩ : Fin n_r) = v := Fin.ext hv
        rw [hW, hV]; exact ⟨hwT, hvU, hori⟩)
      (fun i₁ h1 i₂ h2 hEq ↦ by
        have h1' := Finset.mem_range.mp h1
        have h2' := Finset.mem_range.mp h2
        have hw : mem estW i₁ = mem estW i₂ := by
          have := congrArg (fun p : Sigma (fun _ : Fin n_r ↦ Fin n_r) ↦ p.1.1) hEq
          simpa using this
        have hv : mem estV i₁ = mem estV i₂ := by
          have := congrArg (fun p : Sigma (fun _ : Fin n_r ↦ Fin n_r) ↦ p.2.1) hEq
          simpa using this
        rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
        · have := hST.2.1 i₁ i₂ hlt h2'; rw [hw, hv] at this; omega
        · rfl
        · have := hST.2.1 i₂ i₁ hgt h1'; rw [hw, hv] at this; omega)
      (fun p hp ↦ by
        simp only [Finset.mem_sigma, Finset.mem_filter] at hp
        rcases hST.2.2 p.1 hp.1 p.2 hp.2.1 hp.2.2 with ⟨i, hi, hw, hv⟩
        refine ⟨i, Finset.mem_range.mpr hi, ?_⟩
        cases p with
        | mk w v => exact Sigma.ext (Fin.ext hw) (heq_of_eq (Fin.ext hv)))
  rw [Finset.card_range, Finset.card_sigma] at hCard
  exact hCard

/-- Every `MISSortedST` has length at most `H.edgeFinset.card`. -/
theorem MISSortedST.len_le_edges {n_r lenST : ℕ} {H : SimpleGraph (Fin n_r)} [DecidableRel H.Adj]
    {T U : Finset (Fin n_r)} {mem : Mem} {estW estV : ArrId}
    (hST : MISSortedST H T U lenST mem estW estV) :
    lenST ≤ H.edgeFinset.card := by
  rw [hST.len_eq_misA, ← sum_card_misEdgeLt_eq_edges H]
  calc misA H T U
      = ∑ w ∈ T, (U.filter fun v ↦ misEdgeLt H v w).card := rfl
    _ ≤ ∑ w ∈ T, (Finset.univ.filter fun v ↦ misEdgeLt H v w).card :=
        Finset.sum_le_sum fun w _ ↦ Finset.card_le_card fun v hv ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ v, (Finset.mem_filter.mp hv).2⟩
    _ ≤ ∑ w : Fin n_r, (Finset.univ.filter fun v ↦ misEdgeLt H v w).card :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _

/-- Summing any `g v u` over `i < lenSS` in a `MISDirectedSS` equals the double sum over
`v ∈ U` and `u ∈ U.filter (H.Adj v)`. -/
theorem MISDirectedSS.sum_eq {n_r lenSS : ℕ} {H : SimpleGraph (Fin n_r)} [DecidableRel H.Adj]
    {U : Finset (Fin n_r)} {mem : Mem} {essV essU : ArrId}
    (hSS : MISDirectedSS H U lenSS mem essV essU) (g : Fin n_r → Fin n_r → ℕ) :
    ∑ i ∈ Finset.range lenSS,
      (if h : mem essV i < n_r ∧ mem essU i < n_r then
        g ⟨mem essV i, h.1⟩ ⟨mem essU i, h.2⟩ else 0) =
    ∑ v ∈ U, ∑ u ∈ U.filter (H.Adj v), g v u := by
  rw [Finset.sum_sigma']
  refine Finset.sum_bij
    (fun i hi ↦
      have hEx := hSS.1 i (Finset.mem_range.mp hi)
      ⟨⟨mem essV i, by rcases hEx with ⟨v, _, hv, _⟩; rw [hv]; exact v.isLt⟩,
       ⟨mem essU i, by rcases hEx with ⟨_, u, _, hu, _⟩; rw [hu]; exact u.isLt⟩⟩)
    (fun i hi ↦ by
      rcases hSS.1 i (Finset.mem_range.mp hi) with ⟨v, u, hv, hu, hvU, huU, hadj⟩
      simp only [Finset.mem_sigma, Finset.mem_filter]
      have hV : (⟨mem essV i, by rw [hv]; exact v.isLt⟩ : Fin n_r) = v := Fin.ext hv
      have hU : (⟨mem essU i, by rw [hu]; exact u.isLt⟩ : Fin n_r) = u := Fin.ext hu
      rw [hV, hU]; exact ⟨hvU, huU, hadj⟩)
    (fun i₁ h1 i₂ h2 hEq ↦ by
      have hv : mem essV i₁ = mem essV i₂ := by
        have := congrArg (fun p : Sigma (fun _ : Fin n_r ↦ Fin n_r) ↦ p.1.1) hEq
        simpa using this
      have hu : mem essU i₁ = mem essU i₂ := by
        have := congrArg (fun p : Sigma (fun _ : Fin n_r ↦ Fin n_r) ↦ p.2.1) hEq
        simpa using this
      exact hSS.2.1 i₁ i₂ (Finset.mem_range.mp h1) (Finset.mem_range.mp h2) hv hu)
    (fun p hp ↦ by
      simp only [Finset.mem_sigma, Finset.mem_filter] at hp
      rcases hSS.2.2 p.1 hp.1 p.2 hp.2.1 hp.2.2 with ⟨i, hi, hv, hu⟩
      refine ⟨i, Finset.mem_range.mpr hi, ?_⟩
      cases p with
      | mk v u => exact Sigma.ext (Fin.ext hv) (heq_of_eq (Fin.ext hu)))
    (fun i hi ↦ by
      rcases hSS.1 i (Finset.mem_range.mp hi) with ⟨v, u, hv, hu, _⟩
      have h1 : mem essV i < n_r := by rw [hv]; exact v.isLt
      have h2 : mem essU i < n_r := by rw [hu]; exact u.isLt
      simp only [h1, h2, and_self, ↓reduceDIte])

/-- Every `MISDirectedSS` has length at most `2 * H.edgeFinset.card`. -/
theorem MISDirectedSS.len_le_two_mul_edges {n_r lenSS : ℕ} {H : SimpleGraph (Fin n_r)}
    [DecidableRel H.Adj] {U : Finset (Fin n_r)} {mem : Mem} {essV essU : ArrId}
    (hSS : MISDirectedSS H U lenSS mem essV essU) :
    lenSS ≤ 2 * H.edgeFinset.card := by
  have h1 := hSS.sum_eq (fun _ _ ↦ 1)
  have hLHS : ∑ i ∈ Finset.range lenSS,
      (if h : mem essV i < n_r ∧ mem essU i < n_r then (1 : ℕ) else 0) = lenSS := by
    calc ∑ i ∈ Finset.range lenSS,
          (if h : mem essV i < n_r ∧ mem essU i < n_r then (1 : ℕ) else 0)
        = ∑ _i ∈ Finset.range lenSS, (1 : ℕ) := Finset.sum_congr rfl fun i hi ↦ by
            rcases hSS.1 i (Finset.mem_range.mp hi) with ⟨v, u, hv, hu, _⟩
            have ha : mem essV i < n_r := by rw [hv]; exact v.isLt
            have hb : mem essU i < n_r := by rw [hu]; exact u.isLt
            simp only [ha, hb, and_self, ↓reduceDIte]
      _ = lenSS := by simp
  rw [hLHS] at h1
  rw [h1, ← SimpleGraph.sum_degrees_eq_twice_card_edges H]
  calc ∑ v ∈ U, ∑ _u ∈ U.filter (H.Adj v), (1 : ℕ)
      = ∑ v ∈ U, (U.filter (H.Adj v)).card := Finset.sum_congr rfl fun _ _ ↦ by simp
    _ ≤ ∑ v ∈ U, (H.neighborFinset v).card := Finset.sum_le_sum fun v _ ↦
        Finset.card_le_card fun u hu ↦
          (SimpleGraph.mem_neighborFinset H v u).mpr (Finset.mem_filter.mp hu).2
    _ = ∑ v ∈ U, H.degree v := Finset.sum_congr rfl fun v _ ↦ H.card_neighborFinset_eq_degree v
    _ ≤ ∑ v : Fin n_r, H.degree v := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _

/-! ### Stage 1: Computing `outDegT` (`lubyMISOutDegTProg`) -/

private lemma mis_clog_two_mul_edges_le {n_r : ℕ} (H : SimpleGraph (Fin n_r))
    [DecidableRel H.Adj] :
    Nat.clog 2 (2 * H.edgeFinset.card) ≤ 2 * Nat.clog 2 (n_r + 2) := by
  refine (Nat.clog_le_iff_le_pow (by omega)).mpr ?_
  have h2mLe : 2 * H.edgeFinset.card ≤ n_r * n_r := by
    rw [← SimpleGraph.sum_degrees_eq_twice_card_edges H]
    calc ∑ v : Fin n_r, H.degree v ≤ ∑ _v : Fin n_r, n_r :=
          Finset.sum_le_sum fun v _ ↦ le_of_lt (by simpa using H.degree_lt_card_verts v)
      _ = n_r * n_r := by simp
  have hNLe : n_r + 2 ≤ 2 ^ Nat.clog 2 (n_r + 2) := Nat.le_pow_clog (by omega) (n_r + 2)
  calc 2 * H.edgeFinset.card ≤ n_r * n_r := h2mLe
    _ ≤ (n_r + 2) * (n_r + 2) := Nat.mul_le_mul (by omega) (by omega)
    _ ≤ 2 ^ Nat.clog 2 (n_r + 2) * 2 ^ Nat.clog 2 (n_r + 2) := Nat.mul_le_mul hNLe hNLe
    _ = 2 ^ (2 * Nat.clog 2 (n_r + 2)) := by rw [← pow_add, two_mul]

/-- Stage 1 of `lubyMISBucketArraysProg`: computes `outDegT[v] = misOutDegT H T v` (`arr 9`). -/
private def lubyMISOutDegTProg : PRAMProg :=
  .seq (.allocFill 7 15 (.reg 1) (.mul (.load 3 (.reg 15)) (.load 6 (.load 1 (.reg 15))))) <|
  .seq (.call [.reg 1] [7] [2] [8] prefixSumProg) <|
  .allocFill 9 15 (.reg 0)
    (.sub (.load 8 (.load 0 (.add (.reg 15) (.const 1)))) (.load 8 (.load 0 (.reg 15))))

private theorem eval_lubyMISOutDegTProg {w n_r : ℕ} {H : SimpleGraph (Fin n_r)}
    [DecidableRel H.Adj] {T : Finset (Fin n_r)} {s : PRAMState}
    (hw : 4 ≤ w)
    (hBound : 16 * (n_r + 2 * H.edgeFinset.card + 2) < 2 ^ w)
    (he0 : s.env 0 = n_r) (he1 : s.env 1 = 2 * H.edgeFinset.card)
    (hFresh : ∀ r ∈ [0, 1, 2, 3, 4, 5, 6], ¬ AllocUnder s.scope s.nextArr (s.arrEnv r))
    (hCSR : CSRGraph H w s.mem (s.arrEnv 0) (s.arrEnv 1))
    (hOri : ∀ v : Fin n_r, ∀ j (h1 : s.mem (s.arrEnv 0) v.1 ≤ j)
      (h2 : j < s.mem (s.arrEnv 0) (v.1 + 1)),
      s.mem (s.arrEnv 3) j =
        if misEdgeLt H v ⟨s.mem (s.arrEnv 1) j, (hCSR.adj_mem v j h1 h2).1⟩ then 1 else 0)
    (hInT : ∀ v : Fin n_r, s.mem (s.arrEnv 6) v.1 = if v ∈ T then 1 else 0) :
    let m_r := H.edgeFinset.card
    ∃ s3 W D R T_set,
      Eval .crew w lubyMISOutDegTProg s s3 W D R T_set ∧
      s3.scope = s.scope ∧ s3.nextArr = s.nextArr + 3 ∧
      s3.env 0 = n_r ∧ s3.env 1 = 2 * m_r ∧
      (∀ r ∈ [0, 1, 2, 3, 4, 5, 6], s3.arrEnv r = s.arrEnv r) ∧
      AllocUnder s.scope s.nextArr (s3.arrEnv 9) ∧
      ¬ AllocUnder s3.scope s3.nextArr (s3.arrEnv 9) ∧
      (∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s3.mem aid j = s.mem aid j) ∧
      (∀ v : Fin n_r, s3.mem (s3.arrEnv 9) v.1 = misOutDegT H T v) ∧
      W ≤ 500 * (n_r + 2 * m_r + 2) ∧
      D ≤ 350 * (Nat.clog 2 (n_r + 2) + 1) + 200 := by
  intro m_r
  have hEnd := hCSR.off_end_eq_two_mul_edges
  have h16 : 16 ≤ 2 ^ w := by simpa using two_pow_le_of_le hw
  have hClog2m : Nat.clog 2 (2 * m_r) ≤ 2 * Nat.clog 2 (n_r + 2) := mis_clog_two_mul_edges_le H
  -- Step 1: `allocFill 7` (`outFlag[j] = isOri[j] * inT[adjData[j]]`)
  rcases allocFill_step (mode := .crew) (w := w) (arrReg := 7) (var := 15) (countExpr := .reg 1)
      (valExpr := .mul (.load 3 (.reg 15)) (.load 6 (.load 1 (.reg 15)))) (s := s)
      (WExpr.fits_reg (by rw [he1]; omega))
      (fun j hj ↦ by
        have hjm : j < 2 * m_r := by simpa [he1] using hj
        rcases (hCSR.existsUnique_owner (hEnd.symm ▸ hjm)).exists with ⟨v, hv1, hv2⟩
        have huLt := (hCSR.adj_mem v j hv1 hv2).1
        let u : Fin n_r := ⟨s.mem (s.arrEnv 1) j, huLt⟩
        have hF3 : (WExpr.load 3 (.reg 15)).Fits w s.mem s.arrEnv (Function.update s.env 15 j) :=
          WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by simp only [WExpr.eval_reg, Function.update_self, hOri v j hv1 hv2]
                split_ifs <;> omega)
        have hF1 : (WExpr.load 1 (.reg 15)).Fits w s.mem s.arrEnv (Function.update s.env 15 j) :=
          WExpr.fits_load (WExpr.fits_reg (by simp; omega)) (by simp; omega)
        have hF6 : (WExpr.load 6 (.load 1 (.reg 15))).Fits w s.mem s.arrEnv
            (Function.update s.env 15 j) :=
          WExpr.fits_load hF1
            (by simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self]
                change s.mem (s.arrEnv 6) u.1 < 2 ^ w; rw [hInT u]; split_ifs <;> omega)
        exact ⟨by omega, WExpr.fits_mul hF3 hF6
          (by simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self, hOri v j hv1 hv2]
              change (if misEdgeLt H v u then 1 else 0) * s.mem (s.arrEnv 6) u.1 < 2 ^ w
              rw [hInT u]
              have h1 : (if misEdgeLt H v u then 1 else 0) ≤ 1 := by split_ifs <;> omega
              have h2 : (if u ∈ T then 1 else 0) ≤ 1 := by split_ifs <;> omega
              have hP := Nat.mul_le_mul h1 h2; omega)⟩) with
    ⟨s1, hE1, hs1Sc, hs1Nx, hs1A7, hs1AOth, hs1E, hs1W, hs1O, _, _⟩
  have hs1Pres0 : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s1.mem aid j = s.mem aid j :=
    fun aid j hNA ↦ hs1O aid j (AllocUnder.ne_of_not hNA (AllocUnder.self _ _))
  -- Step 2: `call prefixSumProg` on `outFlag`
  let sc2 : PRAMState :=
    { mem := s1.mem
      env := fun r ↦ ([WExpr.reg 1].map (WExpr.eval w s1.mem s1.arrEnv s1.env)).getD r 0
      arrEnv := fun r ↦ s1.arrEnv ([7].getD r 0)
      scope := s1.nextArr :: s1.scope
      nextArr := 0 }
  have hsc2_0 : sc2.env 0 = 2 * m_r := by simp [sc2, hs1E, he1, m_r]
  have hFlagLe : ∀ j < 2 * m_r, sc2.mem (sc2.arrEnv 0) j ≤ 1 := fun j hj ↦ by
    change s1.mem (s1.arrEnv 7) j ≤ 1
    rw [hs1A7, hs1W j (by rw [WExpr.eval_reg, he1]; exact hj)]
    rcases (hCSR.existsUnique_owner (hEnd.symm ▸ hj)).exists with ⟨v, hv1, hv2⟩
    have huLt := (hCSR.adj_mem v j hv1 hv2).1
    let u : Fin n_r := ⟨s.mem (s.arrEnv 1) j, huLt⟩
    simp only [WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop, WordBinOp.eval_mul,
        Function.update_self, hOri v j hv1 hv2]
    change _ * s.mem (s.arrEnv 6) u.1 ≤ 1; rw [hInT u]
    have h1 : (if misEdgeLt H v u then 1 else 0) ≤ 1 := by split_ifs <;> omega
    have h2 : (if u ∈ T then 1 else 0) ≤ 1 := by split_ifs <;> omega
    exact Nat.mul_le_mul h1 h2
  have hSumLe : ∑ j ∈ Finset.range (2 * m_r), sc2.mem (sc2.arrEnv 0) j ≤ 2 * m_r := by
    calc ∑ j ∈ Finset.range (2 * m_r), sc2.mem (sc2.arrEnv 0) j
        ≤ ∑ _j ∈ Finset.range (2 * m_r), 1 :=
          Finset.sum_le_sum fun j hj ↦ hFlagLe j (Finset.mem_range.mp hj)
      _ = 2 * m_r := by simp
  rcases eval_prefixSumProg (w := w) (s := sc2) hw (by rw [hsc2_0]; omega)
      (by rw [hsc2_0]; omega) with
    ⟨sb2, W2, D2, _, _, hEb2, _, _, _, hTb2, _, _, hsb2Mem, hW2, hD2⟩
  have hCall2 := Eval.call (mode := .crew) (w := w) (argExprs := [.reg 1]) (arrArgs := [7])
    (retRegs := [2]) (retArrs := [8]) (body := prefixSumProg) (s := s1)
    (fun e he ↦ by
      simp only [List.mem_singleton] at he; subst he
      exact WExpr.fits_reg (by rw [hs1E, he1]; omega)) hEb2
  set s2 : PRAMState :=
    { s1 with
      mem := sb2.mem
      env := writeRegs s1.env [2] ((List.range 1).map sb2.env)
      arrEnv := writeRegs s1.arrEnv [8] ((List.range 1).map sb2.arrEnv)
      nextArr := s1.nextArr + 1 }
  have hs2Sc : s2.scope = s.scope := hs1Sc
  have hs2Nx : s2.nextArr = s.nextArr + 2 := by change s1.nextArr + 1 = _; omega
  have hs2Pres0 : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s2.mem aid j = s.mem aid j :=
    fun aid j hNA ↦
      (Eval.mem_eq_of_not_writes hEb2 fun hT ↦
        hNA (AllocUnder.mono (by omega) (hs1Sc ▸ AllocUnder.of_child (hTb2 aid j hT)))).trans
        (hs1Pres0 aid j hNA)
  have hs2E0 : s2.env 0 = n_r := by simp [s2, List.range_one, hs1E, he0]
  have hs2E1 : s2.env 1 = 2 * m_r := by simp [s2, List.range_one, hs1E, he1, m_r]
  have hs2A0 : s2.arrEnv 0 = s.arrEnv 0 := by
    simp [s2, List.range_one, hs1AOth 0 (by omega)]
  have hs2M0 : ∀ i, s2.mem (s2.arrEnv 0) i = s.mem (s.arrEnv 0) i := fun i ↦ by
    rw [hs2A0]; exact hs2Pres0 _ i (hFresh 0 (by decide))
  have hs2Pref : ∀ idx ≤ 2 * m_r, s2.mem (s2.arrEnv 8) idx =
      ∑ j ∈ Finset.range idx, sc2.mem (sc2.arrEnv 0) j := fun idx hidx ↦ by
    have hA8 : s2.arrEnv 8 = sb2.arrEnv 0 := by simp [s2, List.range_one]
    rw [hA8]; exact hsb2Mem idx (by rw [hsc2_0]; exact hidx)
  -- Step 3: `allocFill 9` (`outDegT[v]`)
  rcases allocFill_step (mode := .crew) (w := w) (arrReg := 9) (var := 15) (countExpr := .reg 0)
      (valExpr := .sub (.load 8 (.load 0 (.add (.reg 15) (.const 1))))
        (.load 8 (.load 0 (.reg 15))))
      (s := s2) (WExpr.fits_reg (by rw [hs2E0]; omega))
      (fun v hv ↦ by
        have hvn : v < n_r := by simpa [hs2E0] using hv
        have hO1 : s.mem (s.arrEnv 0) (v + 1) ≤ 2 * m_r :=
          hEnd ▸ hCSR.off_mono (Nat.succ_le_of_lt hvn) (le_refl n_r)
        have hO0 : s.mem (s.arrEnv 0) v ≤ 2 * m_r :=
          hEnd ▸ hCSR.off_mono (le_of_lt hvn) (le_refl n_r)
        have hP1 : s2.mem (s2.arrEnv 8) (s.mem (s.arrEnv 0) (v + 1)) ≤ 2 * m_r := by
          rw [hs2Pref _ hO1]
          exact le_trans (Finset.sum_le_sum_of_subset (Finset.range_mono hO1)) hSumLe
        have hP0 : s2.mem (s2.arrEnv 8) (s.mem (s.arrEnv 0) v) ≤ 2 * m_r := by
          rw [hs2Pref _ hO0]
          exact le_trans (Finset.sum_le_sum_of_subset (Finset.range_mono hO0)) hSumLe
        exact ⟨by omega, WExpr.fits_sub
          (WExpr.fits_load
            (WExpr.fits_load
              (WExpr.fits_add (WExpr.fits_reg (by simp; omega))
                (WExpr.fits_const (c := 1) (by omega)) (by simp; omega))
              (by simp [hs2M0]; omega))
            (by simp [hs2M0]; omega))
          (WExpr.fits_load
            (WExpr.fits_load (WExpr.fits_reg (by simp; omega))
              (by simp [hs2M0]; omega))
            (by simp [hs2M0]; omega))⟩) with
    ⟨s3, hE3, hs3Sc, hs3Nx, hs3A9, hs3AOth, hs3E, hs3W, hs3O, _, _⟩
  refine ⟨s3, _, _, _, _, Eval.seq hE1 (Eval.seq hCall2 hE3),
    hs3Sc.trans hs2Sc, by omega, by rw [hs3E, hs2E0], by rw [hs3E, hs2E1],
    fun r hr ↦ by
      have hne7 : r ≠ 7 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; omega
      have hne8 : r ≠ 8 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; omega
      have hne9 : r ≠ 9 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; omega
      rw [hs3AOth r hne9]
      simp only [s2, writeRegs_cons, writeRegs_nil_left, List.range_one, List.map_cons,
          List.map_nil, Function.update_of_ne hne8]
      exact hs1AOth r hne7,
    by rw [hs3A9, hs2Sc, hs2Nx]; exact AllocUnder.mono (by omega) (AllocUnder.self _ _),
    by rw [hs3A9, hs3Sc, hs3Nx]; exact not_allocUnder_cons_of_lt (by omega),
    fun aid j hNA ↦
      (hs3O aid j (AllocUnder.ne_of_not hNA
        (by rw [hs2Sc, hs2Nx]; exact AllocUnder.mono (by omega) (AllocUnder.self _ _)))).trans
        (hs2Pres0 aid j hNA),
    fun v ↦ by
      rw [hs3A9, hs3W v.1 (by rw [WExpr.eval_reg, hs2E0]; exact v.isLt)]
      simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop,
          WordBinOp.eval_sub, WordBinOp.eval_add, Function.update_self, hs2M0]
      have hO1 : s.mem (s.arrEnv 0) (v.1 + 1) ≤ 2 * m_r :=
        hEnd ▸ hCSR.off_mono (Nat.succ_le_of_lt v.isLt) (le_refl n_r)
      have hO0 : s.mem (s.arrEnv 0) v.1 ≤ 2 * m_r :=
        hEnd ▸ hCSR.off_mono (le_of_lt v.isLt) (le_refl n_r)
      rw [hs2Pref _ hO1, hs2Pref _ hO0,
        sum_range_sub_eq_sum_Ico _ (hCSR.off_mono (le_of_lt (Nat.lt_succ_self v.1)) v.isLt)]
      have hEqIco : ∑ j ∈ Finset.Ico (s.mem (s.arrEnv 0) v.1) (s.mem (s.arrEnv 0) (v.1 + 1)),
            sc2.mem (sc2.arrEnv 0) j =
          ∑ j ∈ Finset.Ico (s.mem (s.arrEnv 0) v.1) (s.mem (s.arrEnv 0) (v.1 + 1)),
            (if h : s.mem (s.arrEnv 1) j < n_r then
              (if ⟨s.mem (s.arrEnv 1) j, h⟩ ∈ T ∧
                  misEdgeLt H v ⟨s.mem (s.arrEnv 1) j, h⟩ then (1 : ℕ) else 0)
             else 0) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rcases Finset.mem_Ico.mp hj with ⟨h1, h2⟩
        have hjLt : j < 2 * m_r := lt_of_lt_of_le h2 hO1
        have huLt := (hCSR.adj_mem v j h1 h2).1
        let u : Fin n_r := ⟨s.mem (s.arrEnv 1) j, huLt⟩
        change s1.mem (s1.arrEnv 7) j = _
        rw [hs1A7, hs1W j (by rw [WExpr.eval_reg, he1]; exact hjLt)]
        simp only [WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop, WordBinOp.eval_mul,
            Function.update_self, hOri v j h1 h2, huLt, ↓reduceDIte]
        change (if misEdgeLt H v u then 1 else 0) * s.mem (s.arrEnv 6) u.1 = _
        rw [hInT u]
        by_cases hA : u ∈ T <;> by_cases hB : misEdgeLt H v u <;> simp [u, hA, hB]
      rw [hEqIco, hCSR.sum_slice_eq_neighborFinset v
        (g := fun u ↦ if u ∈ T ∧ misEdgeLt H v u then 1 else 0), misOutDegT_eq_sum]
      rw [← Finset.sum_filter (s := T) (p := fun w ↦ misEdgeLt H v w)]
      have hSet : T.filter (fun w ↦ misEdgeLt H v w) =
          (H.neighborFinset v).filter (fun w ↦ w ∈ T ∧ misEdgeLt H v w) := by
        ext w; simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
        exact ⟨fun ⟨hT, hori⟩ ↦ ⟨hori.1, hT, hori⟩, fun ⟨_, hT, hori⟩ ↦ ⟨hT, hori⟩⟩
      rw [hSet, Finset.sum_filter],
    ?_, ?_⟩
  · rw [hsc2_0] at hW2
    have hL0 : (WExpr.reg 1).eval w s.mem s.arrEnv s.env = 2 * m_r := he1
    have hL2 : (WExpr.reg 0).eval w s2.mem s2.arrEnv s2.env = n_r := hs2E0
    rw [hL0, hL2]
    simp only [WExpr.cost_const, WExpr.cost_reg, WExpr.cost_load, WExpr.cost_binop, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil]
    have hMm : max 1 (2 * m_r) ≤ 2 * m_r + 1 := max_le (by omega) (by omega)
    have hMn : max 1 n_r ≤ n_r + 1 := max_le (by omega) (by omega)
    omega
  · rw [hsc2_0] at hD2
    simp
    omega

/-! ### Stage 2: Building Sorted `E_ST` (`lubyMISBuildSTProg`) -/

/-- Stage 2 of `lubyMISBucketArraysProg`: packs `rawKey[j] = own[j] * n_r + adjData[j]` (`arr 10`),
filters `(w, v) ∈ T × S` with `v ≺ w`, sorts by `rawKey` via `coleMergeSortProg`, and unpacks
`estW` (`arr 16`) and `estV` (`arr 17`) with length `lenST` (`env 3`). -/
private def lubyMISBuildSTProg : PRAMProg :=
  .seq (.allocFill 10 15 (.reg 1) (.add (.mul (.load 2 (.reg 15)) (.reg 0)) (.load 1 (.reg 15)))) <|
  .seq (.allocFill 11 15 (.reg 1)
    (.mul (.mul (.load 6 (.load 2 (.reg 15))) (.load 5 (.load 1 (.reg 15))))
      (.load 4 (.reg 15)))) <|
  .seq (.call [.reg 1] [10, 11] [3] [12] filterProg) <|
  .seq (.call [.reg 3] [12, 12] [] [13, 14, 15] coleMergeSortProg) <|
  .seq (.allocFill 16 15 (.reg 3) (.div (.load 13 (.reg 15)) (.reg 0))) <|
  .allocFill 17 15 (.reg 3) (.mod (.load 13 (.reg 15)) (.reg 0))

private theorem eval_lubyMISBuildSTProg {w n_r : ℕ} {H : SimpleGraph (Fin n_r)}
    [DecidableRel H.Adj] {S T : Finset (Fin n_r)} {s s3 : PRAMState}
    (hw : 4 ≤ w) (hnPos : 1 ≤ n_r)
    (hBound : n_r * n_r + 16 * (n_r + 2 * H.edgeFinset.card + 2) < 2 ^ w)
    (hs3Sc : s3.scope = s.scope) (hs3Nx : s.nextArr ≤ s3.nextArr)
    (hs3E0 : s3.env 0 = n_r) (hs3E1 : s3.env 1 = 2 * H.edgeFinset.card)
    (hs3Arr : ∀ r ∈ [0, 1, 2, 3, 4, 5, 6], s3.arrEnv r = s.arrEnv r)
    (hFresh : ∀ r ∈ [0, 1, 2, 3, 4, 5, 6], ¬ AllocUnder s.scope s.nextArr (s.arrEnv r))
    (hs3Pres0 : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s3.mem aid j = s.mem aid j)
    (hCSR : CSRGraph H w s.mem (s.arrEnv 0) (s.arrEnv 1))
    (hOwn : ∀ v : Fin n_r, ∀ j, s.mem (s.arrEnv 0) v.1 ≤ j → j < s.mem (s.arrEnv 0) (v.1 + 1) →
      s.mem (s.arrEnv 2) j = v.1)
    (hRevOri : ∀ v : Fin n_r, ∀ j (h1 : s.mem (s.arrEnv 0) v.1 ≤ j)
      (h2 : j < s.mem (s.arrEnv 0) (v.1 + 1)),
      s.mem (s.arrEnv 4) j =
        if misEdgeLt H ⟨s.mem (s.arrEnv 1) j, (hCSR.adj_mem v j h1 h2).1⟩ v then 1 else 0)
    (hInS : ∀ v : Fin n_r, s.mem (s.arrEnv 5) v.1 = if v ∈ S then 1 else 0)
    (hInT : ∀ v : Fin n_r, s.mem (s.arrEnv 6) v.1 = if v ∈ T then 1 else 0) :
    let m_r := H.edgeFinset.card
    let K := Nat.clog 2 (n_r + 2)
    ∃ s9 W D R T_set lenST,
      Eval .crew w lubyMISBuildSTProg s3 s9 W D R T_set ∧
      s9.scope = s.scope ∧ s3.nextArr < s9.nextArr ∧
      s9.env 0 = n_r ∧ s9.env 1 = 2 * m_r ∧ s9.env 3 = lenST ∧
      (∀ r ∈ [0, 1, 2, 3, 4, 5, 6, 9], s9.arrEnv r = s3.arrEnv r) ∧
      (∀ r ∈ [10, 16, 17], AllocUnder s3.scope s3.nextArr (s9.arrEnv r) ∧
        ¬ AllocUnder s9.scope s9.nextArr (s9.arrEnv r)) ∧
      (∀ aid j, ¬ AllocUnder s3.scope s3.nextArr aid → s9.mem aid j = s3.mem aid j) ∧
      (∀ v : Fin n_r, ∀ j, s.mem (s.arrEnv 0) v.1 ≤ j → j < s.mem (s.arrEnv 0) (v.1 + 1) →
        s9.mem (s9.arrEnv 10) j = v.1 * n_r + s.mem (s.arrEnv 1) j) ∧
      MISSortedST H T S lenST s9.mem (s9.arrEnv 16) (s9.arrEnv 17) ∧
      W ≤ 400000 * (n_r + 2 * m_r + 2) * (K + 1) ∧
      D ≤ 19000 * (K + 1) + 400 := by
  intro m_r K
  have hEnd := hCSR.off_end_eq_two_mul_edges
  have h16 : 16 ≤ 2 ^ w := by simpa using two_pow_le_of_le hw
  have hKpos : 1 ≤ K := Nat.clog_pos (by omega) (by omega)
  have hM3 : ∀ r ∈ [0, 1, 2, 3, 4, 5, 6], ∀ j, s3.mem (s3.arrEnv r) j = s.mem (s.arrEnv r) j :=
    fun r hr j ↦ by rw [hs3Arr r hr]; exact hs3Pres0 _ j (hFresh r hr)
  have hKeyLt : ∀ (a b : ℕ), a < n_r → b < n_r → a * n_r + b < n_r * n_r := fun a b ha hb ↦ by
    have h1 : a * n_r + n_r = (a + 1) * n_r := by ring
    have h2 : (a + 1) * n_r ≤ n_r * n_r := Nat.mul_le_mul_right n_r ha
    omega
  -- Step 1: `allocFill 10` (`rawKey[j] = own[j] * n_r + adjData[j]`)
  rcases allocFill_step (mode := .crew) (w := w) (arrReg := 10) (var := 15) (countExpr := .reg 1)
      (valExpr := .add (.mul (.load 2 (.reg 15)) (.reg 0)) (.load 1 (.reg 15))) (s := s3)
      (WExpr.fits_reg (by rw [hs3E1]; omega))
      (fun j hj ↦ by
        have hjm : j < 2 * m_r := by simpa [hs3E1] using hj
        rcases (hCSR.existsUnique_owner (hEnd.symm ▸ hjm)).exists with ⟨v, hv1, hv2⟩
        have huLt := (hCSR.adj_mem v j hv1 hv2).1
        have hF2 : (WExpr.load 2 (.reg 15)).Fits w s3.mem s3.arrEnv (Function.update s3.env 15 j) :=
          WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by simp only [WExpr.eval_reg, Function.update_self, hM3 2 (by decide),
                hOwn v j hv1 hv2]
                have := v.isLt; omega)
        have hF0 : (WExpr.reg 0).Fits w s3.mem s3.arrEnv (Function.update s3.env 15 j) :=
          WExpr.fits_reg (by simp [hs3E0]; omega)
        have hF1 : (WExpr.load 1 (.reg 15)).Fits w s3.mem s3.arrEnv (Function.update s3.env 15 j) :=
          WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by simp [hM3 1 (by decide)]; omega)
        have hKLt := hKeyLt v.1 (s.mem (s.arrEnv 1) j) v.isLt huLt
        exact ⟨by omega, WExpr.fits_add
          (WExpr.fits_mul hF2 hF0 (by
            simp [hs3E0, hM3 2 (by decide), hOwn v j hv1 hv2]; omega))
          hF1
          (by simp [hs3E0, hM3 2 (by decide), hM3 1 (by decide), hOwn v j hv1 hv2]; omega)⟩) with
    ⟨s4, hE4, hs4Sc, hs4Nx, hs4A10, hs4AOth, hs4E, hs4W, hs4O, _, _⟩
  have hs4Pres3 : ∀ aid j, ¬ AllocUnder s3.scope s3.nextArr aid → s4.mem aid j = s3.mem aid j :=
    fun aid j hNA ↦ hs4O aid j (AllocUnder.ne_of_not hNA (AllocUnder.self _ _))
  have hM4 : ∀ r ∈ [0, 1, 2, 3, 4, 5, 6], ∀ j, s4.mem (s4.arrEnv r) j = s.mem (s.arrEnv r) j :=
    fun r hr j ↦ by
      have hne10 : r ≠ 10 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; omega
      rw [hs4AOth r hne10, hs4Pres3 _ j (fun hA ↦ hFresh r hr
        (hs3Arr r hr ▸ hs3Sc ▸ AllocUnder.mono hs3Nx hA))]
      exact hM3 r hr j
  -- Step 2: `allocFill 11` (`flagST[j] = inT[own[j]] * inS[adjData[j]] * isRevOri[j]`)
  rcases allocFill_step (mode := .crew) (w := w) (arrReg := 11) (var := 15) (countExpr := .reg 1)
      (valExpr := .mul (.mul (.load 6 (.load 2 (.reg 15))) (.load 5 (.load 1 (.reg 15))))
        (.load 4 (.reg 15)))
      (s := s4) (WExpr.fits_reg (by rw [hs4E, hs3E1]; omega))
      (fun j hj ↦ by
        have hjm : j < 2 * m_r := by simpa [hs4E, hs3E1] using hj
        rcases (hCSR.existsUnique_owner (hEnd.symm ▸ hjm)).exists with ⟨v, hv1, hv2⟩
        have huLt := (hCSR.adj_mem v j hv1 hv2).1
        let u : Fin n_r := ⟨s.mem (s.arrEnv 1) j, huLt⟩
        have hF2 : (WExpr.load 2 (.reg 15)).Fits w s4.mem s4.arrEnv (Function.update s4.env 15 j) :=
          WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by simp only [WExpr.eval_reg, Function.update_self, hM4 2 (by decide),
                hOwn v j hv1 hv2]
                have := v.isLt; omega)
        have hF6 : (WExpr.load 6 (.load 2 (.reg 15))).Fits w s4.mem s4.arrEnv
            (Function.update s4.env 15 j) :=
          WExpr.fits_load hF2
            (by simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self, hM4 2 (by decide),
                hM4 6 (by decide), hOwn v j hv1 hv2, hInT v]; split_ifs <;> omega)
        have hF1 : (WExpr.load 1 (.reg 15)).Fits w s4.mem s4.arrEnv (Function.update s4.env 15 j) :=
          WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by simp [hM4 1 (by decide)]; omega)
        have hF5 : (WExpr.load 5 (.load 1 (.reg 15))).Fits w s4.mem s4.arrEnv
            (Function.update s4.env 15 j) :=
          WExpr.fits_load hF1
            (by simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self, hM4 1 (by decide),
                hM4 5 (by decide)]
                change s.mem (s.arrEnv 5) u.1 < 2 ^ w; rw [hInS u]; split_ifs <;> omega)
        have hF4 : (WExpr.load 4 (.reg 15)).Fits w s4.mem s4.arrEnv (Function.update s4.env 15 j) :=
          WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by simp only [WExpr.eval_reg, Function.update_self, hM4 4 (by decide),
                hRevOri v j hv1 hv2]; split_ifs <;> omega)
        have hF65 : (WExpr.mul (.load 6 (.load 2 (.reg 15))) (.load 5 (.load 1 (.reg 15)))).Fits
            w s4.mem s4.arrEnv (Function.update s4.env 15 j) :=
          WExpr.fits_mul hF6 hF5
            (by simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self, hM4 2 (by decide),
                hM4 6 (by decide), hM4 1 (by decide), hM4 5 (by decide), hOwn v j hv1 hv2, hInT v]
                change _ * s.mem (s.arrEnv 5) u.1 < 2 ^ w; rw [hInS u]
                have h1 : (if v ∈ T then 1 else 0) ≤ 1 := by split_ifs <;> omega
                have h2 : (if u ∈ S then 1 else 0) ≤ 1 := by split_ifs <;> omega
                have hP := Nat.mul_le_mul h1 h2; omega)
        exact ⟨by omega, WExpr.fits_mul hF65 hF4
          (by simp only [WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop, WordBinOp.eval_mul,
              Function.update_self, hM4 2 (by decide), hM4 6 (by decide), hM4 1 (by decide),
              hM4 5 (by decide), hM4 4 (by decide), hOwn v j hv1 hv2, hInT v, hRevOri v j hv1 hv2]
              change ((if v ∈ T then 1 else 0) * s.mem (s.arrEnv 5) u.1) *
                (if misEdgeLt H u v then 1 else 0) < 2 ^ w
              rw [hInS u]
              have h1 : (if v ∈ T then 1 else 0) ≤ 1 := by split_ifs <;> omega
              have h2 : (if u ∈ S then 1 else 0) ≤ 1 := by split_ifs <;> omega
              have h3 : (if misEdgeLt H u v then 1 else 0) ≤ 1 := by split_ifs <;> omega
              have h12 := Nat.mul_le_mul h1 h2
              have h123 := Nat.mul_le_mul h12 h3; omega)⟩) with
    ⟨s5, hE5, hs5Sc, hs5Nx, hs5A11, hs5AOth, hs5E, hs5W, hs5O, _, _⟩
  have hs5Pres4 : ∀ aid j, ¬ AllocUnder s4.scope s4.nextArr aid → s5.mem aid j = s4.mem aid j :=
    fun aid j hNA ↦ hs5O aid j (AllocUnder.ne_of_not hNA (AllocUnder.self _ _))
  have hs5Pres3 : ∀ aid j, ¬ AllocUnder s3.scope s3.nextArr aid → s5.mem aid j = s3.mem aid j :=
    fun aid j hNA ↦
      (hs5Pres4 aid j fun hA ↦ hNA (hs4Sc ▸ AllocUnder.mono (by omega) hA)).trans
        (hs4Pres3 aid j hNA)
  have hs5RawKey : ∀ v : Fin n_r, ∀ j, s.mem (s.arrEnv 0) v.1 ≤ j →
      j < s.mem (s.arrEnv 0) (v.1 + 1) →
      s5.mem (s5.arrEnv 10) j = v.1 * n_r + s.mem (s.arrEnv 1) j := fun v j h1 h2 ↦ by
    have hjLt : j < 2 * m_r := lt_of_lt_of_le h2
      (hEnd ▸ hCSR.off_mono (Nat.succ_le_of_lt v.isLt) (le_refl n_r))
    rw [hs5AOth 10 (by omega), hs4A10,
      hs5Pres4 _ j (by rw [hs4Sc, hs4Nx]; exact not_allocUnder_cons_of_lt (by omega)),
      hs4W j (by rw [WExpr.eval_reg, hs3E1]; exact hjLt)]
    simp only [WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop, WordBinOp.eval_add,
        WordBinOp.eval_mul, Function.update_self, Function.update_of_ne (by decide : (0 : ℕ) ≠ 15),
        hs3E0, hM3 2 (by decide), hM3 1 (by decide), hOwn v j h1 h2]
  have hs5Flag : ∀ v : Fin n_r, ∀ j (h1 : s.mem (s.arrEnv 0) v.1 ≤ j)
      (h2 : j < s.mem (s.arrEnv 0) (v.1 + 1)),
      s5.mem (s5.arrEnv 11) j =
        if v ∈ T ∧ ⟨s.mem (s.arrEnv 1) j, (hCSR.adj_mem v j h1 h2).1⟩ ∈ S ∧
            misEdgeLt H ⟨s.mem (s.arrEnv 1) j, (hCSR.adj_mem v j h1 h2).1⟩ v
        then 1 else 0 := fun v j h1 h2 ↦ by
    have hjLt : j < 2 * m_r := lt_of_lt_of_le h2
      (hEnd ▸ hCSR.off_mono (Nat.succ_le_of_lt v.isLt) (le_refl n_r))
    have huLt := (hCSR.adj_mem v j h1 h2).1
    let u : Fin n_r := ⟨s.mem (s.arrEnv 1) j, huLt⟩
    rw [hs5A11, hs5W j (by rw [WExpr.eval_reg, hs4E, hs3E1]; exact hjLt)]
    simp only [WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop, WordBinOp.eval_mul,
        Function.update_self, hM4 2 (by decide), hM4 6 (by decide), hM4 1 (by decide),
        hM4 5 (by decide), hM4 4 (by decide), hOwn v j h1 h2, hInT v, hRevOri v j h1 h2]
    change ((if v ∈ T then 1 else 0) * s.mem (s.arrEnv 5) u.1) * _ = _
    rw [hInS u]
    by_cases hA : v ∈ T <;> by_cases hB : u ∈ S <;> by_cases hC : misEdgeLt H u v <;>
      simp [u, hA, hB, hC]
  -- Step 3: `call filterProg` on `(rawKey, flagST)`
  let sc6 : PRAMState :=
    { mem := s5.mem
      env := fun r ↦ ([WExpr.reg 1].map (WExpr.eval w s5.mem s5.arrEnv s5.env)).getD r 0
      arrEnv := fun r ↦ s5.arrEnv ([10, 11].getD r 0)
      scope := s5.nextArr :: s5.scope
      nextArr := 0 }
  have hsc6_0 : sc6.env 0 = 2 * m_r := by simp [sc6, hs5E, hs4E, hs3E1, m_r]
  rcases eval_filterProg (w := w) (s := sc6) hw (by rw [hsc6_0]; omega)
      (fun hA ↦ by
        have h1 := AllocUnder.of_child hA
        change AllocUnder s5.scope s5.nextArr (s5.arrEnv 10) at h1
        rw [hs5AOth 10 (by omega), hs4A10, hs5Sc, hs4Sc, hs5Nx, hs4Nx] at h1
        exact not_allocUnder_cons_of_lt (by omega) h1)
      (fun hA ↦ by
        have h1 := AllocUnder.of_child hA
        change AllocUnder s5.scope s5.nextArr (s5.arrEnv 11) at h1
        rw [hs5A11, hs5Sc, hs5Nx] at h1
        exact not_allocUnder_cons_of_lt (by omega) h1)
      (fun j hj ↦ by
        rw [hsc6_0] at hj
        rcases (hCSR.existsUnique_owner (hEnd.symm ▸ hj)).exists with ⟨v, hv1, hv2⟩
        change s5.mem (s5.arrEnv 10) j < 2 ^ w
        rw [hs5RawKey v j hv1 hv2]
        have := hKeyLt v.1 (s.mem (s.arrEnv 1) j) v.isLt (hCSR.adj_mem v j hv1 hv2).1; omega)
      (fun j hj ↦ by
        rw [hsc6_0] at hj
        rcases (hCSR.existsUnique_owner (hEnd.symm ▸ hj)).exists with ⟨v, hv1, hv2⟩
        change s5.mem (s5.arrEnv 11) j ≤ 1
        rw [hs5Flag v j hv1 hv2]; split_ifs <;> omega) with
    ⟨sb6, W6, D6, _, _, hEb6, _, _, hsb6A0, hTb6, _, hsb6E0, hsb6Mem, hW6, hD6⟩
  have hCall6 := Eval.call (mode := .crew) (w := w) (argExprs := [.reg 1]) (arrArgs := [10, 11])
    (retRegs := [3]) (retArrs := [12]) (body := filterProg) (s := s5)
    (fun e he ↦ by
      simp only [List.mem_singleton] at he; subst he
      exact WExpr.fits_reg (by rw [hs5E, hs4E, hs3E1]; omega)) hEb6
  set s6 : PRAMState :=
    { s5 with
      mem := sb6.mem
      env := writeRegs s5.env [3] ((List.range 1).map sb6.env)
      arrEnv := writeRegs s5.arrEnv [12] ((List.range 1).map sb6.arrEnv)
      nextArr := s5.nextArr + 1 }
  let Pst : ℕ → Bool := fun j ↦ decide (sc6.mem (sc6.arrEnv 1) j ≠ 0)
  set lenST := filterCount Pst (2 * m_r)
  have hLenSTLe : lenST ≤ 2 * m_r := filterCount_le Pst (2 * m_r)
  have hs6E3 : s6.env 3 = lenST := by
    simp only [s6, writeRegs_cons, writeRegs_nil_left, List.range_one, List.map_cons, List.map_nil,
        Function.update_self]
    rw [hsb6E0, hsc6_0]
  have hs6E0 : s6.env 0 = n_r := by simp [s6, List.range_one, hs5E, hs4E, hs3E0]
  have hs6E1 : s6.env 1 = 2 * m_r := by simp [s6, List.range_one, hs5E, hs4E, hs3E1, m_r]
  have hs6Pres5 : ∀ aid j, ¬ AllocUnder s5.scope s5.nextArr aid → s6.mem aid j = s5.mem aid j :=
    fun aid j hNA ↦
      Eval.mem_eq_of_not_writes hEb6 fun hT ↦ hNA (AllocUnder.of_child (hTb6 aid j hT))
  have hs6A12 : s6.arrEnv 12 = sb6.arrEnv 0 := by simp [s6, List.range_one]
  have hs6Filt : ∀ i (hi : i < lenST),
      let j := ((List.range (2 * m_r)).filter Pst)[i]'(by change i < lenST; exact hi)
      j < 2 * m_r ∧ Pst j = true ∧ s6.mem (s6.arrEnv 12) i = s5.mem (s5.arrEnv 10) j := by
    intro i hi
    have hL : i < ((List.range (2 * m_r)).filter Pst).length := hi
    have hMem := List.getElem_mem (l := (List.range (2 * m_r)).filter Pst) hL
    rw [List.mem_filter, List.mem_range] at hMem
    refine ⟨hMem.1, hMem.2, ?_⟩
    rw [hs6A12]; change sb6.mem (sb6.arrEnv 0) i = _
    have hi' : i < filterCount Pst (sc6.env 0) := by rw [hsc6_0]; exact hi
    rw [hsb6Mem i hi']
    simp only [hsc6_0]; rfl
  -- Step 4: `call coleMergeSortProg` on `[12, 12]`
  let sc7 : PRAMState :=
    { mem := s6.mem
      env := fun r ↦ ([WExpr.reg 3].map (WExpr.eval w s6.mem s6.arrEnv s6.env)).getD r 0
      arrEnv := fun r ↦ s6.arrEnv ([12, 12].getD r 0)
      scope := s6.nextArr :: s6.scope
      nextArr := 0 }
  have hsc7_0 : sc7.env 0 = lenST := by simp [sc7, hs6E3]
  have hsc7NA : ¬ AllocUnder sc7.scope sc7.nextArr (s6.arrEnv 12) := fun hA ↦ by
    have h1 := AllocUnder.of_child hA
    rw [hs6A12] at h1
    exact not_allocUnder_succ_of_child hsb6A0 h1
  have hsc7Fit : ∀ i < lenST, s6.mem (s6.arrEnv 12) i < n_r * n_r := fun i hi ↦ by
    rcases hs6Filt i hi with ⟨hjLt, _, hEq⟩
    rcases (hCSR.existsUnique_owner (by rw [hEnd]; exact hjLt)).exists with ⟨v, hv1, hv2⟩
    rw [hEq, hs5RawKey v _ hv1 hv2]
    exact hKeyLt v.1 (s.mem (s.arrEnv 1) _) v.isLt (hCSR.adj_mem v _ hv1 hv2).1
  rcases eval_coleMergeSortProg (w := w) (s := sc7) hw (by rw [hsc7_0]; omega)
      hsc7NA hsc7NA
      (fun i hi ↦ by
        rw [hsc7_0] at hi; change s6.mem (s6.arrEnv 12) i < 2 ^ w; have := hsc7Fit i hi; omega)
      (fun i hi ↦ by
        rw [hsc7_0] at hi; change s6.mem (s6.arrEnv 12) i < 2 ^ w; have := hsc7Fit i hi; omega) with
    ⟨sb7, W7, D7, _, _, hEb7, _, _, hsb7A0, _, _, hTb7, _, hPerm7, hOutI7, _, hW7, hD7⟩
  have hCall7 := Eval.call (mode := .crew) (w := w) (argExprs := [.reg 3]) (arrArgs := [12, 12])
    (retRegs := []) (retArrs := [13, 14, 15]) (body := coleMergeSortProg) (s := s6)
    (fun e he ↦ by
      simp only [List.mem_singleton] at he; subst he
      exact WExpr.fits_reg (by rw [hs6E3]; omega)) hEb7
  set s7 : PRAMState :=
    { s6 with
      mem := sb7.mem
      env := writeRegs s6.env [] ((List.range 0).map sb7.env)
      arrEnv := writeRegs s6.arrEnv [13, 14, 15] ((List.range 3).map sb7.arrEnv)
      nextArr := s6.nextArr + 1 }
  have hs7Sc : s7.scope = s.scope := hs5Sc.trans (hs4Sc.trans hs3Sc)
  have hs7Nx : s7.nextArr = s3.nextArr + 4 := by
    change s5.nextArr + 1 + 1 = _; omega
  have hs7E0 : s7.env 0 = n_r := hs6E0
  have hs7E1 : s7.env 1 = 2 * m_r := hs6E1
  have hs7E3 : s7.env 3 = lenST := hs6E3
  have hs7A13 : s7.arrEnv 13 = sb7.arrEnv 0 := by simp [s7, List.range_succ]
  have hs7Pres6 : ∀ aid j, ¬ AllocUnder s6.scope s6.nextArr aid → s7.mem aid j = s6.mem aid j :=
    fun aid j hNA ↦
      Eval.mem_eq_of_not_writes hEb7 fun hT ↦ hNA (AllocUnder.of_child (hTb7 aid j hT))
  have hs7Key : ∀ p < lenST, s7.mem (s7.arrEnv 13) p =
      s6.mem (s6.arrEnv 12) (sb7.mem (sb7.arrEnv 2) p) := fun p hp ↦ by
    rw [hs7A13]; exact hOutI7 p (by rw [hsc7_0]; exact hp)
  have hs7KeyLt : ∀ p < lenST, s7.mem (s7.arrEnv 13) p < n_r * n_r := fun p hp ↦ by
    rw [hs7Key p hp]
    have hIdx := hPerm7.1 p (by rw [hsc7_0]; exact hp)
    rw [hsc7_0] at hIdx; exact hsc7Fit _ hIdx
  -- Step 5: `allocFill 16` (`estW[p] = sortKey[p] / n_r`)
  rcases allocFill_step (mode := .crew) (w := w) (arrReg := 16) (var := 15) (countExpr := .reg 3)
      (valExpr := .div (.load 13 (.reg 15)) (.reg 0)) (s := s7)
      (WExpr.fits_reg (by rw [hs7E3]; omega))
      (fun p hp ↦ by
        have hpl : p < lenST := by simpa [hs7E3] using hp
        exact ⟨by omega, WExpr.fits_div
          (WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by simp only [WExpr.eval_reg, Function.update_self]; have := hs7KeyLt p hpl; omega))
          (WExpr.fits_reg (by simp [hs7E0]; omega))
          (by simp [hs7E0]; omega)⟩) with
    ⟨s8, hE8, hs8Sc, hs8Nx, hs8A16, hs8AOth, hs8E, hs8W, hs8O, _, _⟩
  have hs8Pres7 : ∀ aid j, ¬ AllocUnder s7.scope s7.nextArr aid → s8.mem aid j = s7.mem aid j :=
    fun aid j hNA ↦ hs8O aid j (AllocUnder.ne_of_not hNA (AllocUnder.self _ _))
  -- Step 6: `allocFill 17` (`estV[p] = sortKey[p] % n_r`)
  have hs8Key : ∀ p < lenST, s8.mem (s8.arrEnv 13) p = s7.mem (s7.arrEnv 13) p := fun p _ ↦ by
    rw [hs8AOth 13 (by omega), hs7A13]
    exact hs8Pres7 _ p (not_allocUnder_succ_of_child hsb7A0)
  rcases allocFill_step (mode := .crew) (w := w) (arrReg := 17) (var := 15) (countExpr := .reg 3)
      (valExpr := .mod (.load 13 (.reg 15)) (.reg 0)) (s := s8)
      (WExpr.fits_reg (by rw [hs8E, hs7E3]; omega))
      (fun p hp ↦ by
        have hpl : p < lenST := by simpa [hs8E, hs7E3] using hp
        exact ⟨by omega, WExpr.fits_mod
          (WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by simp only [WExpr.eval_reg, Function.update_self, hs8Key p hpl]
                have := hs7KeyLt p hpl; omega))
          (WExpr.fits_reg (by simp [hs8E, hs7E0]; omega))
          (by simp [hs8E, hs7E0]; omega)⟩) with
    ⟨s9, hE9, hs9Sc, hs9Nx, hs9A17, hs9AOth, hs9E, hs9W, hs9O, _, _⟩
  have hs9Pres8 : ∀ aid j, ¬ AllocUnder s8.scope s8.nextArr aid → s9.mem aid j = s8.mem aid j :=
    fun aid j hNA ↦ hs9O aid j (AllocUnder.ne_of_not hNA (AllocUnder.self _ _))
  have hs9Pres3 : ∀ aid j, ¬ AllocUnder s3.scope s3.nextArr aid → s9.mem aid j = s3.mem aid j :=
    fun aid j hNA ↦
      (hs9Pres8 aid j fun hA ↦ hNA (by
        rw [hs8Sc, hs7Sc, ← hs3Sc] at hA; exact AllocUnder.mono (by omega) hA)).trans
      ((hs8Pres7 aid j fun hA ↦ hNA (by
        rw [hs7Sc, ← hs3Sc] at hA; exact AllocUnder.mono (by omega) hA)).trans
      ((hs7Pres6 aid j fun hA ↦ hNA (by
        change AllocUnder s5.scope (s5.nextArr + 1) aid at hA
        rw [hs5Sc, hs4Sc] at hA; exact AllocUnder.mono (by omega) hA)).trans
      ((hs6Pres5 aid j fun hA ↦ hNA (by
        rw [hs5Sc, hs4Sc] at hA; exact AllocUnder.mono (by omega) hA)).trans (hs5Pres3 aid j hNA))))
  have hs9Wval : ∀ p < lenST, s9.mem (s9.arrEnv 16) p = s7.mem (s7.arrEnv 13) p / n_r :=
    fun p hp ↦ by
      rw [hs9AOth 16 (by omega), hs8A16,
        hs9Pres8 _ p (by rw [hs8Sc, hs8Nx]; exact not_allocUnder_cons_of_lt (by omega)),
        hs8W p (by rw [WExpr.eval_reg, hs7E3]; exact hp)]
      simp only [WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop, WordBinOp.eval_div,
          Function.update_self, Function.update_of_ne (by decide : (0 : ℕ) ≠ 15), hs7E0]
  have hs9Vval : ∀ p < lenST, s9.mem (s9.arrEnv 17) p = s7.mem (s7.arrEnv 13) p % n_r :=
    fun p hp ↦ by
      rw [hs9A17, hs9W p (by rw [WExpr.eval_reg, hs8E, hs7E3]; exact hp)]
      simp only [WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop, WordBinOp.eval_mod,
          Function.update_self, Function.update_of_ne (by decide : (0 : ℕ) ≠ 15), hs8E, hs7E0,
          hs8Key p hp]
  -- Prove `MISSortedST H T S lenST s9.mem (s9.arrEnv 16) (s9.arrEnv 17)`
  have hKeyInj : ∀ j₁ < 2 * m_r, ∀ j₂ < 2 * m_r,
      s5.mem (s5.arrEnv 10) j₁ = s5.mem (s5.arrEnv 10) j₂ → j₁ = j₂ := fun j₁ h1 j₂ h2 hEq ↦ by
    rcases (hCSR.existsUnique_owner (hEnd.symm ▸ h1)).exists with ⟨v₁, ha1, hb1⟩
    rcases (hCSR.existsUnique_owner (hEnd.symm ▸ h2)).exists with ⟨v₂, ha2, hb2⟩
    rw [hs5RawKey v₁ j₁ ha1 hb1, hs5RawKey v₂ j₂ ha2 hb2] at hEq
    have hu1 := (hCSR.adj_mem v₁ j₁ ha1 hb1).1
    have hu2 := (hCSR.adj_mem v₂ j₂ ha2 hb2).1
    have hvEq : v₁.1 = v₂.1 := by
      have := congrArg (· / n_r) hEq
      rwa [mul_comm v₁.1, mul_comm v₂.1, Nat.mul_add_div hnPos, Nat.mul_add_div hnPos,
        Nat.div_eq_of_lt hu1, Nat.div_eq_of_lt hu2, add_zero, add_zero] at this
    have huEq : s.mem (s.arrEnv 1) j₁ = s.mem (s.arrEnv 1) j₂ := by
      rw [hvEq] at hEq; omega
    have hvFin : v₁ = v₂ := Fin.ext hvEq
    subst hvFin
    exact hCSR.adj_nodup v₁ j₁ j₂ ha1 hb1 ha2 hb2 huEq
  have hFiltInj : ∀ i₁ < lenST, ∀ i₂ < lenST,
      s6.mem (s6.arrEnv 12) i₁ = s6.mem (s6.arrEnv 12) i₂ → i₁ = i₂ := fun i₁ h1 i₂ h2 hEq ↦ by
    rcases hs6Filt i₁ h1 with ⟨hj1, _, heq1⟩
    rcases hs6Filt i₂ h2 with ⟨hj2, _, heq2⟩
    have hjEq := hKeyInj _ hj1 _ hj2 (heq1.symm.trans (hEq.trans heq2))
    have hNd : ((List.range (2 * m_r)).filter Pst).Nodup := List.Nodup.filter _ List.nodup_range
    exact (List.Nodup.getElem_inj_iff hNd).mp hjEq
  have hSortedST : MISSortedST H T S lenST s9.mem (s9.arrEnv 16) (s9.arrEnv 17) := by
    refine ⟨fun p hp ↦ ?_, fun p₁ p₂ hlt h2 ↦ ?_, fun w hwT v hvS hori ↦ ?_⟩
    · have hIdxLt := hPerm7.1 p (by rw [hsc7_0]; exact hp)
      rw [hsc7_0] at hIdxLt
      set j0 := ((List.range (2 * m_r)).filter Pst)[sb7.mem (sb7.arrEnv 2) p]'(by
        change sb7.mem (sb7.arrEnv 2) p < lenST; exact hIdxLt)
      rcases hs6Filt _ hIdxLt with ⟨hjLt, hPst, hFiltEq⟩
      rcases (hCSR.existsUnique_owner (by rw [hEnd]; exact hjLt)).exists with ⟨w', hw1, hw2⟩
      have huLt := (hCSR.adj_mem w' j0 hw1 hw2).1
      let v' : Fin n_r := ⟨s.mem (s.arrEnv 1) j0, huLt⟩
      have hKeyP : s7.mem (s7.arrEnv 13) p = w'.1 * n_r + v'.1 := by
        rw [hs7Key p hp, hFiltEq, hs5RawKey w' j0 hw1 hw2]
      have hFlag1 : s5.mem (s5.arrEnv 11) j0 ≠ 0 := by simpa [Pst, sc6, j0] using hPst
      rw [hs5Flag w' j0 hw1 hw2] at hFlag1
      have hCond : w' ∈ T ∧ v' ∈ S ∧ misEdgeLt H v' w' := by
        by_contra hNot; simp [v', hNot] at hFlag1
      refine ⟨w', v', ?_, ?_, hCond.1, hCond.2.1, hCond.2.2⟩
      · rw [hs9Wval p hp, hKeyP, mul_comm w'.1, Nat.mul_add_div hnPos,
          Nat.div_eq_of_lt v'.isLt, add_zero]
      · rw [hs9Vval p hp, hKeyP, mul_comm w'.1, Nat.mul_add_mod, Nat.mod_eq_of_lt v'.isLt]
    · have hLe := hPerm7.2.2.1 p₁ p₂ hlt (by rw [hsc7_0]; exact h2)
      have h1 : p₁ < lenST := lt_trans hlt h2
      have hRec1 : s9.mem (s9.arrEnv 16) p₁ * n_r + s9.mem (s9.arrEnv 17) p₁ =
          s7.mem (s7.arrEnv 13) p₁ := by
        rw [hs9Wval p₁ h1, hs9Vval p₁ h1, mul_comm, Nat.div_add_mod]
      have hRec2 : s9.mem (s9.arrEnv 16) p₂ * n_r + s9.mem (s9.arrEnv 17) p₂ =
          s7.mem (s7.arrEnv 13) p₂ := by
        rw [hs9Wval p₂ h2, hs9Vval p₂ h2, mul_comm, Nat.div_add_mod]
      rw [hRec1, hRec2, hs7Key p₁ h1, hs7Key p₂ h2]
      have hNe : s6.mem (s6.arrEnv 12) (sb7.mem (sb7.arrEnv 2) p₁) ≠
          s6.mem (s6.arrEnv 12) (sb7.mem (sb7.arrEnv 2) p₂) := fun hEq ↦ by
        have hI1Lt := hPerm7.1 p₁ (by rw [hsc7_0]; exact h1)
        have hI2Lt := hPerm7.1 p₂ (by rw [hsc7_0]; exact h2)
        rw [hsc7_0] at hI1Lt hI2Lt
        have hSame := hFiltInj _ hI1Lt _ hI2Lt hEq
        have hLtPerm := hPerm7.2.2.2 p₁ p₂ hlt (by rw [hsc7_0]; exact h2) hEq
        omega
      change s6.mem (s6.arrEnv 12) (sb7.mem (sb7.arrEnv 2) p₁) ≤
        s6.mem (s6.arrEnv 12) (sb7.mem (sb7.arrEnv 2) p₂) at hLe
      omega
    · have hadj : H.Adj w v := hori.1.symm
      rcases hCSR.exists_pos_of_adj hadj with ⟨j, hj1, hj2, hAdjEq⟩
      have hjLt : j < 2 * m_r := lt_of_lt_of_le hj2
        (hEnd ▸ hCSR.off_mono (Nat.succ_le_of_lt w.isLt) (le_refl n_r))
      have hPstJ : Pst j = true := by
        simp only [Pst, sc6, List.getD_cons_succ, List.getD_cons_zero, decide_eq_true_eq]
        rw [hs5Flag w j hj1 hj2]
        have hVeq : (⟨s.mem (s.arrEnv 1) j, (hCSR.adj_mem w j hj1 hj2).1⟩ : Fin n_r) = v :=
          Fin.ext hAdjEq
        rw [hVeq]; simp [hwT, hvS, hori]
      have hMemL : j ∈ (List.range (2 * m_r)).filter Pst :=
        List.mem_filter.mpr ⟨List.mem_range.mpr hjLt, hPstJ⟩
      rcases List.mem_iff_getElem.mp hMemL with ⟨i, hiL, hiEq⟩
      have hiLen : i < lenST := hiL
      rcases hPerm7.2.1 i (by rw [hsc7_0]; exact hiLen) with ⟨p, hpL, hpEq⟩
      rw [hsc7_0] at hpL
      have hKeyP : s7.mem (s7.arrEnv 13) p = w.1 * n_r + v.1 := by
        dsimp only at hpEq
        rw [hs7Key p hpL, hpEq, (hs6Filt i hiLen).2.2, hiEq, hs5RawKey w j hj1 hj2, hAdjEq]
      refine ⟨p, hpL,
        by rw [hs9Wval p hpL, hKeyP, mul_comm w.1, Nat.mul_add_div hnPos,
            Nat.div_eq_of_lt v.isLt, add_zero],
        by rw [hs9Vval p hpL, hKeyP, mul_comm w.1, Nat.mul_add_mod, Nat.mod_eq_of_lt v.isLt]⟩
  obtain ⟨Rall, Tall, hAll⟩ : ∃ R T, Eval .crew w lubyMISBuildSTProg s3 s9 _ _ R T :=
    ⟨_, _, Eval.seq hE4 (Eval.seq hE5 (Eval.seq hCall6 (Eval.seq hCall7 (Eval.seq hE8 hE9))))⟩
  have hs9A10 : s9.arrEnv 10 = s3.nextArr :: s3.scope := by
    rw [hs9AOth 10 (by omega), hs8AOth 10 (by omega)]
    change (writeRegs s6.arrEnv [13, 14, 15] _ 10) = _
    simp only [writeRegs_cons, writeRegs_nil_left, List.range_succ, List.range_zero, List.map_cons,
        List.map_nil, List.nil_append, List.cons_append,
        Function.update_of_ne (by decide : (10 : ℕ) ≠ 15),
        Function.update_of_ne (by decide : (10 : ℕ) ≠ 14),
        Function.update_of_ne (by decide : (10 : ℕ) ≠ 13)]
    change (writeRegs s5.arrEnv [12] _ 10) = _
    simp only [writeRegs_cons, writeRegs_nil_left, List.range_one, List.map_cons, List.map_nil,
        Function.update_of_ne (by decide : (10 : ℕ) ≠ 12)]
    rw [hs5AOth 10 (by omega), hs4A10]
  have hs9Nx' : s9.nextArr = s3.nextArr + 6 := by omega
  have hs9Sc' : s9.scope = s3.scope := by rw [hs9Sc, hs8Sc, hs7Sc, hs3Sc]
  refine ⟨s9, _, _, Rall, Tall, lenST, hAll, hs9Sc.trans (hs8Sc.trans hs7Sc), by omega,
    by rw [hs9E, hs8E, hs7E0], by rw [hs9E, hs8E, hs7E1], by rw [hs9E, hs8E, hs7E3],
    fun r hr ↦ by
      have h10 : r ≠ 10 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; omega
      have h11 : r ≠ 11 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; omega
      have h12 : r ≠ 12 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; omega
      have h13 : r ≠ 13 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; omega
      have h14 : r ≠ 14 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; omega
      have h15 : r ≠ 15 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; omega
      have h16 : r ≠ 16 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; omega
      have h17 : r ≠ 17 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; omega
      rw [hs9AOth r h17, hs8AOth r h16]
      simp only [s7, s6, writeRegs_cons, writeRegs_nil_left, List.range_succ, List.range_zero,
          List.map_cons, List.map_nil, List.nil_append, List.cons_append, Function.update_of_ne h15,
          Function.update_of_ne h14, Function.update_of_ne h13, Function.update_of_ne h12]
      rw [hs5AOth r h11, hs4AOth r h10],
    fun r hr ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rw [hs9Sc', hs9Nx']
      rcases hr with rfl | rfl | rfl
      · rw [hs9A10]
        exact ⟨AllocUnder.self _ _, not_allocUnder_cons_of_lt (by omega)⟩
      · rw [hs9AOth 16 (by omega), hs8A16, hs7Sc, ← hs3Sc, hs7Nx]
        exact ⟨AllocUnder.mono (by omega) (AllocUnder.self _ _),
          not_allocUnder_cons_of_lt (by omega)⟩
      · rw [hs9A17, hs8Sc, hs7Sc, ← hs3Sc, hs8Nx, hs7Nx]
        exact ⟨AllocUnder.mono (by omega) (AllocUnder.self _ _),
          not_allocUnder_cons_of_lt (by omega)⟩,
    hs9Pres3,
    fun v j h1 h2 ↦ by
      rw [hs9A10,
        hs9Pres8 _ j (by rw [hs8Sc, hs7Sc, ← hs3Sc, hs8Nx, hs7Nx]
                         exact not_allocUnder_cons_of_lt (by omega)),
        hs8Pres7 _ j (by rw [hs7Sc, ← hs3Sc, hs7Nx]; exact not_allocUnder_cons_of_lt (by omega)),
        hs7Pres6 _ j (by
          change ¬ AllocUnder s5.scope (s5.nextArr + 1) _
          rw [hs5Sc, hs4Sc, hs5Nx, hs4Nx]; exact not_allocUnder_cons_of_lt (by omega)),
        hs6Pres5 _ j (by
          rw [hs5Sc, hs4Sc, hs5Nx, hs4Nx]; exact not_allocUnder_cons_of_lt (by omega))]
      have hA10_5 : s5.arrEnv 10 = s3.nextArr :: s3.scope := by
        rw [hs5AOth 10 (by omega), hs4A10]
      rw [← hA10_5]; exact hs5RawKey v j h1 h2,
    hSortedST, ?_, ?_⟩
  · have hClog2m : Nat.clog 2 (2 * m_r) ≤ 2 * K := mis_clog_two_mul_edges_le H
    have hClogST : Nat.clog 2 lenST ≤ 2 * K := le_trans (Nat.clog_mono_right 2 hLenSTLe) hClog2m
    rw [hsc6_0] at hW6; rw [hsc7_0] at hW7
    have hW7' : W7 ≤ 360000 * ((n_r + 2 * m_r + 2) * (K + 1)) := by
      have h1 : (lenST + 1) * (Nat.clog 2 lenST + 1) ≤
          (n_r + 2 * m_r + 2) * (2 * (K + 1)) :=
        Nat.mul_le_mul (by omega) (by omega)
      have h2 : 180000 * ((n_r + 2 * m_r + 2) * (2 * (K + 1))) =
          360000 * ((n_r + 2 * m_r + 2) * (K + 1)) := by ring
      have h3 : 180000 * (lenST + 1) * (Nat.clog 2 lenST + 1) =
          180000 * ((lenST + 1) * (Nat.clog 2 lenST + 1)) := by ring
      rw [h3] at hW7
      exact le_trans hW7 (h2 ▸ Nat.mul_le_mul_left 180000 h1)
    have hBase : n_r + 2 * m_r + 2 ≤ (n_r + 2 * m_r + 2) * (K + 1) :=
      Nat.le_mul_of_pos_right _ (by omega)
    have hL3 : (WExpr.reg 1).eval w s3.mem s3.arrEnv s3.env = 2 * m_r := hs3E1
    have hL4 : (WExpr.reg 1).eval w s4.mem s4.arrEnv s4.env = 2 * m_r := by
      rw [WExpr.eval_reg, hs4E, hs3E1]
    have hL7 : (WExpr.reg 3).eval w s7.mem s7.arrEnv s7.env = lenST := hs7E3
    have hL8 : (WExpr.reg 3).eval w s8.mem s8.arrEnv s8.env = lenST := by
      rw [WExpr.eval_reg, hs8E, hs7E3]
    rw [hL3, hL4, hL7, hL8]
    simp only [WExpr.cost_reg, WExpr.cost_load, WExpr.cost_binop, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil]
    have hMm : max 1 (2 * m_r) ≤ 2 * m_r + 1 := max_le (by omega) (by omega)
    have hMs : max 1 lenST ≤ 2 * m_r + 1 := max_le (by omega) (by omega)
    have hEq : 400000 * (n_r + 2 * m_r + 2) * (K + 1) =
        400000 * ((n_r + 2 * m_r + 2) * (K + 1)) := by ring
    omega
  · have hClog2m : Nat.clog 2 (2 * m_r) ≤ 2 * K := mis_clog_two_mul_edges_le H
    have hClogST : Nat.clog 2 lenST ≤ 2 * K := le_trans (Nat.clog_mono_right 2 hLenSTLe) hClog2m
    rw [hsc6_0] at hD6; rw [hsc7_0] at hD7
    simp
    omega

/-! ### Stage 3: Building Directed `E_SS` (`lubyMISBuildSSProg`) & Full Assembly -/

/-- Stage 3 of `lubyMISBucketArraysProg`: filters directed edges `(v, u) ∈ S × S` from `rawKey`
(`arr 10`) via `filterProg` and unpacks `essV` (`arr 20`) and `essU` (`arr 21`) with length
`lenSS` (`env 4`). -/
private def lubyMISBuildSSProg : PRAMProg :=
  .seq (.allocFill 18 15 (.reg 1)
    (.mul (.load 5 (.load 2 (.reg 15))) (.load 5 (.load 1 (.reg 15))))) <|
  .seq (.call [.reg 1] [10, 18] [4] [19] filterProg) <|
  .seq (.allocFill 20 15 (.reg 4) (.div (.load 19 (.reg 15)) (.reg 0))) <|
  .allocFill 21 15 (.reg 4) (.mod (.load 19 (.reg 15)) (.reg 0))

/-- Complete strict-CREW bucket edge-array builder.
Inputs: `env 0 = n_r`, `env 1 = 2 * m_r`,
`arr 0..6 = [adjOff, adjData, own, isOri, isRevOri, inS, inT]`.
Outputs: `env 0 = lenST`, `env 1 = lenSS`,
`arr 0..4 = [outDegT, estW, estV, essV, essU]`. -/
def lubyMISBucketArraysProg : PRAMProg :=
  .seq lubyMISOutDegTProg <|
  .seq lubyMISBuildSTProg <|
  .seq lubyMISBuildSSProg <|
  .seq (.copyArrReg 0 9) <|
  .seq (.copyArrReg 1 16) <|
  .seq (.copyArrReg 2 17) <|
  .seq (.copyArrReg 3 20) <|
  .seq (.copyArrReg 4 21) <|
  .seq (.setReg 0 (.reg 3)) <|
  .setReg 1 (.reg 4)

private theorem eval_lubyMISBuildSSProg {w n_r : ℕ} {H : SimpleGraph (Fin n_r)}
    [DecidableRel H.Adj] {S : Finset (Fin n_r)} {s s9 : PRAMState}
    (hw : 4 ≤ w) (hnPos : 1 ≤ n_r)
    (hBound : n_r * n_r + 16 * (n_r + 2 * H.edgeFinset.card + 2) < 2 ^ w)
    (hs9Sc : s9.scope = s.scope) (_hs9Nx : s.nextArr ≤ s9.nextArr)
    (hs9E0 : s9.env 0 = n_r) (hs9E1 : s9.env 1 = 2 * H.edgeFinset.card)
    (hs9Arr : ∀ r ∈ [0, 1, 2, 5], s9.arrEnv r = s.arrEnv r)
    (hFresh : ∀ r ∈ [0, 1, 2, 5], ¬ AllocUnder s.scope s.nextArr (s.arrEnv r))
    (hs9A10NA : ¬ AllocUnder s9.scope s9.nextArr (s9.arrEnv 10))
    (hs9Pres0 : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s9.mem aid j = s.mem aid j)
    (hCSR : CSRGraph H w s.mem (s.arrEnv 0) (s.arrEnv 1))
    (hOwn : ∀ v : Fin n_r, ∀ j, s.mem (s.arrEnv 0) v.1 ≤ j → j < s.mem (s.arrEnv 0) (v.1 + 1) →
      s.mem (s.arrEnv 2) j = v.1)
    (hInS : ∀ v : Fin n_r, s.mem (s.arrEnv 5) v.1 = if v ∈ S then 1 else 0)
    (hs9RawKey : ∀ v : Fin n_r, ∀ j, s.mem (s.arrEnv 0) v.1 ≤ j →
      j < s.mem (s.arrEnv 0) (v.1 + 1) →
      s9.mem (s9.arrEnv 10) j = v.1 * n_r + s.mem (s.arrEnv 1) j) :
    let m_r := H.edgeFinset.card
    let K := Nat.clog 2 (n_r + 2)
    ∃ s13 W D R T_set lenSS,
      Eval .crew w lubyMISBuildSSProg s9 s13 W D R T_set ∧
      s13.scope = s.scope ∧ s9.nextArr < s13.nextArr ∧
      s13.env 3 = s9.env 3 ∧ s13.env 4 = lenSS ∧
      (∀ r ∈ [9, 16, 17], s13.arrEnv r = s9.arrEnv r) ∧
      AllocUnder s9.scope s9.nextArr (s13.arrEnv 20) ∧
      AllocUnder s9.scope s9.nextArr (s13.arrEnv 21) ∧
      (∀ aid j, ¬ AllocUnder s9.scope s9.nextArr aid → s13.mem aid j = s9.mem aid j) ∧
      MISDirectedSS H S lenSS s13.mem (s13.arrEnv 20) (s13.arrEnv 21) ∧
      W ≤ 500 * (n_r + 2 * m_r + 2) ∧
      D ≤ 450 * (K + 1) + 250 := by
  intro m_r K
  have hEnd := hCSR.off_end_eq_two_mul_edges
  have h16 : 16 ≤ 2 ^ w := by simpa using two_pow_le_of_le hw
  have hM9 : ∀ r ∈ [0, 1, 2, 5], ∀ j, s9.mem (s9.arrEnv r) j = s.mem (s.arrEnv r) j :=
    fun r hr j ↦ by rw [hs9Arr r hr]; exact hs9Pres0 _ j (hFresh r hr)
  have hKeyLt : ∀ (a b : ℕ), a < n_r → b < n_r → a * n_r + b < n_r * n_r := fun a b ha hb ↦ by
    have h1 : a * n_r + n_r = (a + 1) * n_r := by ring
    have h2 : (a + 1) * n_r ≤ n_r * n_r := Nat.mul_le_mul_right n_r ha
    omega
  -- Step 1: `allocFill 18` (`flagSS[j] = inS[own[j]] * inS[adjData[j]]`)
  rcases allocFill_step (mode := .crew) (w := w) (arrReg := 18) (var := 15) (countExpr := .reg 1)
      (valExpr := .mul (.load 5 (.load 2 (.reg 15))) (.load 5 (.load 1 (.reg 15))))
      (s := s9) (WExpr.fits_reg (by rw [hs9E1]; omega))
      (fun j hj ↦ by
        have hjm : j < 2 * m_r := by simpa [hs9E1] using hj
        rcases (hCSR.existsUnique_owner (hEnd.symm ▸ hjm)).exists with ⟨v, hv1, hv2⟩
        have huLt := (hCSR.adj_mem v j hv1 hv2).1
        let u : Fin n_r := ⟨s.mem (s.arrEnv 1) j, huLt⟩
        have hF2 : (WExpr.load 2 (.reg 15)).Fits w s9.mem s9.arrEnv (Function.update s9.env 15 j) :=
          WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by simp only [WExpr.eval_reg, Function.update_self, hM9 2 (by decide),
                hOwn v j hv1 hv2]
                have := v.isLt; omega)
        have hF5a : (WExpr.load 5 (.load 2 (.reg 15))).Fits w s9.mem s9.arrEnv
            (Function.update s9.env 15 j) :=
          WExpr.fits_load hF2
            (by simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self, hM9 2 (by decide),
                hM9 5 (by decide), hOwn v j hv1 hv2, hInS v]; split_ifs <;> omega)
        have hF1 : (WExpr.load 1 (.reg 15)).Fits w s9.mem s9.arrEnv (Function.update s9.env 15 j) :=
          WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by simp [hM9 1 (by decide)]; omega)
        have hF5b : (WExpr.load 5 (.load 1 (.reg 15))).Fits w s9.mem s9.arrEnv
            (Function.update s9.env 15 j) :=
          WExpr.fits_load hF1
            (by simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self, hM9 1 (by decide),
                hM9 5 (by decide)]
                change s.mem (s.arrEnv 5) u.1 < 2 ^ w; rw [hInS u]; split_ifs <;> omega)
        exact ⟨by omega, WExpr.fits_mul hF5a hF5b
          (by simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self, hM9 2 (by decide),
              hM9 5 (by decide), hM9 1 (by decide), hOwn v j hv1 hv2, hInS v]
              change _ * s.mem (s.arrEnv 5) u.1 < 2 ^ w; rw [hInS u]
              have h1 : (if v ∈ S then 1 else 0) ≤ 1 := by split_ifs <;> omega
              have h2 : (if u ∈ S then 1 else 0) ≤ 1 := by split_ifs <;> omega
              have hP := Nat.mul_le_mul h1 h2; omega)⟩) with
    ⟨s10, hE10, hs10Sc, hs10Nx, hs10A18, hs10AOth, hs10E, hs10W, hs10O, _, _⟩
  have hs10Pres9 : ∀ aid j, ¬ AllocUnder s9.scope s9.nextArr aid →
      s10.mem aid j = s9.mem aid j :=
    fun aid j hNA ↦ hs10O aid j (AllocUnder.ne_of_not hNA (AllocUnder.self _ _))
  have hs10RawKey : ∀ v : Fin n_r, ∀ j, s.mem (s.arrEnv 0) v.1 ≤ j →
      j < s.mem (s.arrEnv 0) (v.1 + 1) →
      s10.mem (s10.arrEnv 10) j = v.1 * n_r + s.mem (s.arrEnv 1) j := fun v j h1 h2 ↦ by
    rw [hs10AOth 10 (by omega), hs10Pres9 _ j hs9A10NA]; exact hs9RawKey v j h1 h2
  have hs10Flag : ∀ v : Fin n_r, ∀ j (h1 : s.mem (s.arrEnv 0) v.1 ≤ j)
      (h2 : j < s.mem (s.arrEnv 0) (v.1 + 1)),
      s10.mem (s10.arrEnv 18) j =
        if v ∈ S ∧ ⟨s.mem (s.arrEnv 1) j, (hCSR.adj_mem v j h1 h2).1⟩ ∈ S
        then 1 else 0 := fun v j h1 h2 ↦ by
    have hjLt : j < 2 * m_r := lt_of_lt_of_le h2
      (hEnd ▸ hCSR.off_mono (Nat.succ_le_of_lt v.isLt) (le_refl n_r))
    have huLt := (hCSR.adj_mem v j h1 h2).1
    let u : Fin n_r := ⟨s.mem (s.arrEnv 1) j, huLt⟩
    rw [hs10A18, hs10W j (by rw [WExpr.eval_reg, hs9E1]; exact hjLt)]
    simp only [WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop, WordBinOp.eval_mul,
        Function.update_self, hM9 2 (by decide), hM9 5 (by decide), hM9 1 (by decide),
        hOwn v j h1 h2, hInS v]
    change (if v ∈ S then 1 else 0) * s.mem (s.arrEnv 5) u.1 = _
    rw [hInS u]
    by_cases hA : v ∈ S <;> by_cases hB : u ∈ S <;> simp [u, hA, hB]
  -- Step 2: `call filterProg` on `(rawKey, flagSS)`
  let sc11 : PRAMState :=
    { mem := s10.mem
      env := fun r ↦ ([WExpr.reg 1].map (WExpr.eval w s10.mem s10.arrEnv s10.env)).getD r 0
      arrEnv := fun r ↦ s10.arrEnv ([10, 18].getD r 0)
      scope := s10.nextArr :: s10.scope
      nextArr := 0 }
  have hsc11_0 : sc11.env 0 = 2 * m_r := by simp [sc11, hs10E, hs9E1, m_r]
  rcases eval_filterProg (w := w) (s := sc11) hw (by rw [hsc11_0]; omega)
      (fun hA ↦ by
        have h1 := AllocUnder.of_child hA
        change AllocUnder s10.scope s10.nextArr (s10.arrEnv 10) at h1
        rw [hs10AOth 10 (by omega), hs10Sc, hs10Nx] at h1
        exact hs9A10NA (AllocUnder.mono (by omega) h1))
      (fun hA ↦ by
        have h1 := AllocUnder.of_child hA
        change AllocUnder s10.scope s10.nextArr (s10.arrEnv 18) at h1
        rw [hs10A18, hs10Sc, hs10Nx] at h1
        exact not_allocUnder_cons_of_lt (by omega) h1)
      (fun j hj ↦ by
        rw [hsc11_0] at hj
        rcases (hCSR.existsUnique_owner (hEnd.symm ▸ hj)).exists with ⟨v, hv1, hv2⟩
        change s10.mem (s10.arrEnv 10) j < 2 ^ w
        rw [hs10RawKey v j hv1 hv2]
        have := hKeyLt v.1 (s.mem (s.arrEnv 1) j) v.isLt (hCSR.adj_mem v j hv1 hv2).1; omega)
      (fun j hj ↦ by
        rw [hsc11_0] at hj
        rcases (hCSR.existsUnique_owner (hEnd.symm ▸ hj)).exists with ⟨v, hv1, hv2⟩
        change s10.mem (s10.arrEnv 18) j ≤ 1
        rw [hs10Flag v j hv1 hv2]; split_ifs <;> omega) with
    ⟨sb11, W11, D11, _, _, hEb11, _, _, hsb11A0, hTb11, _, hsb11E0, hsb11Mem, hW11, hD11⟩
  have hCall11 := Eval.call (mode := .crew) (w := w) (argExprs := [.reg 1]) (arrArgs := [10, 18])
    (retRegs := [4]) (retArrs := [19]) (body := filterProg) (s := s10)
    (fun e he ↦ by
      simp only [List.mem_singleton] at he; subst he
      exact WExpr.fits_reg (by rw [hs10E, hs9E1]; omega)) hEb11
  set s11 : PRAMState :=
    { s10 with
      mem := sb11.mem
      env := writeRegs s10.env [4] ((List.range 1).map sb11.env)
      arrEnv := writeRegs s10.arrEnv [19] ((List.range 1).map sb11.arrEnv)
      nextArr := s10.nextArr + 1 }
  let Pss : ℕ → Bool := fun j ↦ decide (sc11.mem (sc11.arrEnv 1) j ≠ 0)
  set lenSS := filterCount Pss (2 * m_r)
  have hLenSSLe : lenSS ≤ 2 * m_r := filterCount_le Pss (2 * m_r)
  have hs11E0 : s11.env 0 = n_r := by simp [s11, List.range_one, hs10E, hs9E0]
  have hs11E3 : s11.env 3 = s9.env 3 := by simp [s11, List.range_one, hs10E]
  have hs11E4 : s11.env 4 = lenSS := by
    simp only [s11, writeRegs_cons, writeRegs_nil_left, List.range_one, List.map_cons, List.map_nil,
        Function.update_self]
    rw [hsb11E0, hsc11_0]
  have hs11A19 : s11.arrEnv 19 = sb11.arrEnv 0 := by simp [s11, List.range_one]
  have hs11Pres10 : ∀ aid j, ¬ AllocUnder s10.scope s10.nextArr aid →
      s11.mem aid j = s10.mem aid j :=
    fun aid j hNA ↦
      Eval.mem_eq_of_not_writes hEb11 fun hT ↦ hNA (AllocUnder.of_child (hTb11 aid j hT))
  have hs11Filt : ∀ i (hi : i < lenSS),
      let j := ((List.range (2 * m_r)).filter Pss)[i]'(by change i < lenSS; exact hi)
      j < 2 * m_r ∧ Pss j = true ∧ s11.mem (s11.arrEnv 19) i = s10.mem (s10.arrEnv 10) j := by
    intro i hi
    have hL : i < ((List.range (2 * m_r)).filter Pss).length := hi
    have hMem := List.getElem_mem (l := (List.range (2 * m_r)).filter Pss) hL
    rw [List.mem_filter, List.mem_range] at hMem
    refine ⟨hMem.1, hMem.2, ?_⟩
    rw [hs11A19]; change sb11.mem (sb11.arrEnv 0) i = _
    have hi' : i < filterCount Pss (sc11.env 0) := by rw [hsc11_0]; exact hi
    rw [hsb11Mem i hi']; simp only [hsc11_0]; rfl
  have hs11KeyLt : ∀ i < lenSS, s11.mem (s11.arrEnv 19) i < n_r * n_r := fun i hi ↦ by
    rcases hs11Filt i hi with ⟨hjLt, _, hEq⟩
    rcases (hCSR.existsUnique_owner (by rw [hEnd]; exact hjLt)).exists with ⟨v, hv1, hv2⟩
    rw [hEq, hs10RawKey v _ hv1 hv2]
    exact hKeyLt v.1 (s.mem (s.arrEnv 1) _) v.isLt (hCSR.adj_mem v _ hv1 hv2).1
  -- Steps 3–4: `allocFill 20` (`essV`) and `allocFill 21` (`essU`)
  rcases allocFill_step (mode := .crew) (w := w) (arrReg := 20) (var := 15) (countExpr := .reg 4)
      (valExpr := .div (.load 19 (.reg 15)) (.reg 0)) (s := s11)
      (WExpr.fits_reg (by rw [hs11E4]; omega))
      (fun i hi ↦ by
        have hil : i < lenSS := by simpa [hs11E4] using hi
        exact ⟨by omega, WExpr.fits_div
          (WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by simp only [WExpr.eval_reg, Function.update_self]; have := hs11KeyLt i hil; omega))
          (WExpr.fits_reg (by simp [hs11E0]; omega))
          (by simp [hs11E0]; omega)⟩) with
    ⟨s12, hE12, hs12Sc, hs12Nx, hs12A20, hs12AOth, hs12E, hs12W, hs12O, _, _⟩
  have hs12Pres11 : ∀ aid j, ¬ AllocUnder s11.scope s11.nextArr aid →
      s12.mem aid j = s11.mem aid j :=
    fun aid j hNA ↦ hs12O aid j (AllocUnder.ne_of_not hNA (AllocUnder.self _ _))
  have hs12Key : ∀ i < lenSS, s12.mem (s12.arrEnv 19) i = s11.mem (s11.arrEnv 19) i := fun i _ ↦ by
    rw [hs12AOth 19 (by omega), hs11A19]
    exact hs12Pres11 _ i (not_allocUnder_succ_of_child hsb11A0)
  rcases allocFill_step (mode := .crew) (w := w) (arrReg := 21) (var := 15) (countExpr := .reg 4)
      (valExpr := .mod (.load 19 (.reg 15)) (.reg 0)) (s := s12)
      (WExpr.fits_reg (by rw [hs12E, hs11E4]; omega))
      (fun i hi ↦ by
        have hil : i < lenSS := by simpa [hs12E, hs11E4] using hi
        exact ⟨by omega, WExpr.fits_mod
          (WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by simp only [WExpr.eval_reg, Function.update_self, hs12Key i hil]
                have := hs11KeyLt i hil; omega))
          (WExpr.fits_reg (by simp [hs12E, hs11E0]; omega))
          (by simp [hs12E, hs11E0]; omega)⟩) with
    ⟨s13, hE13, hs13Sc, hs13Nx, hs13A21, hs13AOth, hs13E, hs13W, hs13O, _, _⟩
  have hs13Pres12 : ∀ aid j, ¬ AllocUnder s12.scope s12.nextArr aid →
      s13.mem aid j = s12.mem aid j :=
    fun aid j hNA ↦ hs13O aid j (AllocUnder.ne_of_not hNA (AllocUnder.self _ _))
  have hs13Pres9 : ∀ aid j, ¬ AllocUnder s9.scope s9.nextArr aid →
      s13.mem aid j = s9.mem aid j := fun aid j hNA ↦
    (hs13Pres12 aid j fun hA ↦ hNA (by
      rw [hs12Sc] at hA; change AllocUnder s10.scope _ aid at hA; rw [hs10Sc] at hA
      exact AllocUnder.mono
        (by rw [hs12Nx]; change s9.nextArr ≤ s10.nextArr + 1 + 1; omega) hA)).trans
    ((hs12Pres11 aid j fun hA ↦ hNA (by
      change AllocUnder s10.scope (s10.nextArr + 1) aid at hA
      rw [hs10Sc] at hA; exact AllocUnder.mono (by omega) hA)).trans
    ((hs11Pres10 aid j fun hA ↦
      hNA (by rw [hs10Sc] at hA; exact AllocUnder.mono (by omega) hA)).trans
      (hs10Pres9 aid j hNA)))
  have hs13Vval : ∀ i < lenSS, s13.mem (s13.arrEnv 20) i = s11.mem (s11.arrEnv 19) i / n_r :=
    fun i hi ↦ by
      rw [hs13AOth 20 (by omega), hs12A20,
        hs13Pres12 _ i (by rw [hs12Sc, hs12Nx]; exact not_allocUnder_cons_of_lt (by omega)),
        hs12W i (by rw [WExpr.eval_reg, hs11E4]; exact hi)]
      simp only [WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop, WordBinOp.eval_div,
          Function.update_self, Function.update_of_ne (by decide : (0 : ℕ) ≠ 15), hs11E0]
  have hs13Uval : ∀ i < lenSS, s13.mem (s13.arrEnv 21) i = s11.mem (s11.arrEnv 19) i % n_r :=
    fun i hi ↦ by
      rw [hs13A21, hs13W i (by rw [WExpr.eval_reg, hs12E, hs11E4]; exact hi)]
      simp only [WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop, WordBinOp.eval_mod,
          Function.update_self, Function.update_of_ne (by decide : (0 : ℕ) ≠ 15), hs12E, hs11E0,
          hs12Key i hi]
  -- Prove `MISDirectedSS H S lenSS s13.mem (s13.arrEnv 20) (s13.arrEnv 21)`
  have hDirSS : MISDirectedSS H S lenSS s13.mem (s13.arrEnv 20) (s13.arrEnv 21) := by
    refine ⟨fun i hi ↦ ?_, fun i₁ i₂ h1 h2 hV hU ↦ ?_, fun v hvS u huS hadj ↦ ?_⟩
    · set j0 := ((List.range (2 * m_r)).filter Pss)[i]'(by change i < lenSS; exact hi)
      rcases hs11Filt i hi with ⟨hjLt, hPss, hFiltEq⟩
      rcases (hCSR.existsUnique_owner (by rw [hEnd]; exact hjLt)).exists with ⟨v, hv1, hv2⟩
      have huLt := (hCSR.adj_mem v j0 hv1 hv2).1
      let u : Fin n_r := ⟨s.mem (s.arrEnv 1) j0, huLt⟩
      have hKeyI : s11.mem (s11.arrEnv 19) i = v.1 * n_r + u.1 := by
        rw [hFiltEq, hs10RawKey v j0 hv1 hv2]
      have hFlag1 : s10.mem (s10.arrEnv 18) j0 ≠ 0 := by simpa [Pss, sc11, j0] using hPss
      rw [hs10Flag v j0 hv1 hv2] at hFlag1
      have hCond : v ∈ S ∧ u ∈ S := by by_contra hNot; simp [u, hNot] at hFlag1
      refine ⟨v, u, ?_, ?_, hCond.1, hCond.2, (hCSR.adj_mem v _ hv1 hv2).2⟩
      · rw [hs13Vval i hi, hKeyI, mul_comm v.1, Nat.mul_add_div hnPos,
          Nat.div_eq_of_lt u.isLt, add_zero]
      · rw [hs13Uval i hi, hKeyI, mul_comm v.1, Nat.mul_add_mod, Nat.mod_eq_of_lt u.isLt]
    · have hKeyEq : s11.mem (s11.arrEnv 19) i₁ = s11.mem (s11.arrEnv 19) i₂ := by
        have hK1 : s13.mem (s13.arrEnv 20) i₁ * n_r + s13.mem (s13.arrEnv 21) i₁ =
            s11.mem (s11.arrEnv 19) i₁ := by
          rw [hs13Vval i₁ h1, hs13Uval i₁ h1, mul_comm, Nat.div_add_mod]
        have hK2 : s13.mem (s13.arrEnv 20) i₂ * n_r + s13.mem (s13.arrEnv 21) i₂ =
            s11.mem (s11.arrEnv 19) i₂ := by
          rw [hs13Vval i₂ h2, hs13Uval i₂ h2, mul_comm, Nat.div_add_mod]
        rw [← hK1, ← hK2, hV, hU]
      set j1 := ((List.range (2 * m_r)).filter Pss)[i₁]'(by change i₁ < lenSS; exact h1)
      set j2 := ((List.range (2 * m_r)).filter Pss)[i₂]'(by change i₂ < lenSS; exact h2)
      rcases hs11Filt i₁ h1 with ⟨hj1, _, hEq1⟩; rcases hs11Filt i₂ h2 with ⟨hj2, _, hEq2⟩
      rcases (hCSR.existsUnique_owner (by rw [hEnd]; exact hj1)).exists with ⟨v₁, ha1, hb1⟩
      rcases (hCSR.existsUnique_owner (by rw [hEnd]; exact hj2)).exists with ⟨v₂, ha2, hb2⟩
      have hRawEq : v₁.1 * n_r + s.mem (s.arrEnv 1) j1 = v₂.1 * n_r + s.mem (s.arrEnv 1) j2 := by
        rw [← hs10RawKey v₁ j1 ha1 hb1, ← hs10RawKey v₂ j2 ha2 hb2, ← hEq1, ← hEq2, hKeyEq]
      have hu1 := (hCSR.adj_mem v₁ j1 ha1 hb1).1; have hu2 := (hCSR.adj_mem v₂ j2 ha2 hb2).1
      have hvEq : v₁ = v₂ := Fin.ext (by
        have := congrArg (· / n_r) hRawEq
        rwa [mul_comm v₁.1, mul_comm v₂.1, Nat.mul_add_div hnPos, Nat.mul_add_div hnPos,
          Nat.div_eq_of_lt hu1, Nat.div_eq_of_lt hu2, add_zero, add_zero] at this)
      subst hvEq
      have hjSame := hCSR.adj_nodup v₁ j1 j2 ha1 hb1 ha2 hb2 (by omega)
      exact (List.Nodup.getElem_inj_iff (List.Nodup.filter _ List.nodup_range)).mp hjSame
    · rcases hCSR.exists_pos_of_adj hadj with ⟨j, hj1, hj2, hAdjEq⟩
      have hjLt : j < 2 * m_r := lt_of_lt_of_le hj2
        (hEnd ▸ hCSR.off_mono (Nat.succ_le_of_lt v.isLt) (le_refl n_r))
      have hPssJ : Pss j = true := by
        simp only [Pss, sc11, List.getD_cons_succ, List.getD_cons_zero, decide_eq_true_eq]
        rw [hs10Flag v j hj1 hj2]
        have hUeq : (⟨s.mem (s.arrEnv 1) j, (hCSR.adj_mem v j hj1 hj2).1⟩ : Fin n_r) = u :=
          Fin.ext hAdjEq
        rw [hUeq]; simp [hvS, huS]
      have hMemL : j ∈ (List.range (2 * m_r)).filter Pss :=
        List.mem_filter.mpr ⟨List.mem_range.mpr hjLt, hPssJ⟩
      rcases List.mem_iff_getElem.mp hMemL with ⟨i, hiL, hiEq⟩
      have hiLen : i < lenSS := hiL
      have hKeyI : s11.mem (s11.arrEnv 19) i = v.1 * n_r + u.1 := by
        have hF := (hs11Filt i hiLen).2.2
        rw [hF, hiEq, hs10RawKey v j hj1 hj2, hAdjEq]
      exact ⟨i, hiLen,
        by rw [hs13Vval i hiLen, hKeyI, mul_comm v.1, Nat.mul_add_div hnPos,
            Nat.div_eq_of_lt u.isLt, add_zero],
        by rw [hs13Uval i hiLen, hKeyI, mul_comm v.1, Nat.mul_add_mod, Nat.mod_eq_of_lt u.isLt]⟩
  obtain ⟨Rall, Tall, hAll⟩ : ∃ R T, Eval .crew w lubyMISBuildSSProg s9 s13 _ _ R T :=
    ⟨_, _, Eval.seq hE10 (Eval.seq hCall11 (Eval.seq hE12 hE13))⟩
  refine ⟨s13, _, _, Rall, Tall, lenSS, hAll,
    by rw [hs13Sc, hs12Sc]; exact hs10Sc.trans hs9Sc,
    by rw [hs13Nx, hs12Nx]; change s9.nextArr < s10.nextArr + 1 + 1 + 1; omega,
    by rw [hs13E, hs12E, hs11E3], by rw [hs13E, hs12E, hs11E4],
    fun r hr ↦ by
      have h18 : r ≠ 18 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; omega
      have h19 : r ≠ 19 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; omega
      have h20 : r ≠ 20 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; omega
      have h21 : r ≠ 21 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; omega
      rw [hs13AOth r h21, hs12AOth r h20]
      simp only [s11, writeRegs_cons, writeRegs_nil_left, List.range_one, List.map_cons,
          List.map_nil, Function.update_of_ne h19]
      exact hs10AOth r h18,
    by rw [hs13AOth 20 (by omega), hs12A20]
       change AllocUnder s9.scope s9.nextArr ((s10.nextArr + 1) :: s10.scope)
       rw [hs10Sc, hs10Nx]; exact AllocUnder.mono (by omega) (AllocUnder.self _ _),
    by rw [hs13A21, hs12Sc, hs12Nx]
       change AllocUnder s9.scope s9.nextArr ((s10.nextArr + 1 + 1) :: s10.scope)
       rw [hs10Sc, hs10Nx]; exact AllocUnder.mono (by omega) (AllocUnder.self _ _),
    hs13Pres9, hDirSS, ?_, ?_⟩
  · rw [hsc11_0] at hW11
    have hL9 : (WExpr.reg 1).eval w s9.mem s9.arrEnv s9.env = 2 * m_r := hs9E1
    have hL11 : (WExpr.reg 4).eval w s11.mem s11.arrEnv s11.env = lenSS := hs11E4
    have hL12 : (WExpr.reg 4).eval w s12.mem s12.arrEnv s12.env = lenSS := by
      rw [WExpr.eval_reg, hs12E, hs11E4]
    rw [hL9, hL11, hL12]
    simp only [WExpr.cost_reg, WExpr.cost_load, WExpr.cost_binop, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil]
    have hMm : max 1 (2 * m_r) ≤ 2 * m_r + 1 := max_le (by omega) (by omega)
    have hMs : max 1 lenSS ≤ 2 * m_r + 1 := max_le (by omega) (by omega)
    omega
  · have hClog2m : Nat.clog 2 (2 * m_r) ≤ 2 * K := mis_clog_two_mul_edges_le H
    rw [hsc11_0] at hD11
    simp
    omega

/-- Exact strict-CREW specification of `lubyMISBucketArraysProg`. -/
theorem eval_lubyMISBucketArraysProg {w n_r : ℕ} {H : SimpleGraph (Fin n_r)} [DecidableRel H.Adj]
    {S T : Finset (Fin n_r)} {s : PRAMState}
    (hw : 4 ≤ w) (hnPos : 1 ≤ n_r)
    (hBound : n_r * n_r + 16 * (n_r + 2 * H.edgeFinset.card + 2) < 2 ^ w)
    (he0 : s.env 0 = n_r) (he1 : s.env 1 = 2 * H.edgeFinset.card)
    (hFresh : ∀ r ∈ [0, 1, 2, 3, 4, 5, 6], ¬ AllocUnder s.scope s.nextArr (s.arrEnv r))
    (hCSR : CSRGraph H w s.mem (s.arrEnv 0) (s.arrEnv 1))
    (hOwn : ∀ v : Fin n_r, ∀ j, s.mem (s.arrEnv 0) v.1 ≤ j → j < s.mem (s.arrEnv 0) (v.1 + 1) →
      s.mem (s.arrEnv 2) j = v.1)
    (hOri : ∀ v : Fin n_r, ∀ j (h1 : s.mem (s.arrEnv 0) v.1 ≤ j)
      (h2 : j < s.mem (s.arrEnv 0) (v.1 + 1)),
      s.mem (s.arrEnv 3) j =
        if misEdgeLt H v ⟨s.mem (s.arrEnv 1) j, (hCSR.adj_mem v j h1 h2).1⟩ then 1 else 0)
    (hRevOri : ∀ v : Fin n_r, ∀ j (h1 : s.mem (s.arrEnv 0) v.1 ≤ j)
      (h2 : j < s.mem (s.arrEnv 0) (v.1 + 1)),
      s.mem (s.arrEnv 4) j =
        if misEdgeLt H ⟨s.mem (s.arrEnv 1) j, (hCSR.adj_mem v j h1 h2).1⟩ v then 1 else 0)
    (hInS : ∀ v : Fin n_r, s.mem (s.arrEnv 5) v.1 = if v ∈ S then 1 else 0)
    (hInT : ∀ v : Fin n_r, s.mem (s.arrEnv 6) v.1 = if v ∈ T then 1 else 0) :
    let m_r := H.edgeFinset.card
    let K := Nat.clog 2 (n_r + 2)
    ∃ s' W D R T_set lenST lenSS,
      Eval .crew w lubyMISBucketArraysProg s s' W D R T_set ∧
      s'.scope = s.scope ∧ s.nextArr < s'.nextArr ∧
      s'.env 0 = lenST ∧ s'.env 1 = lenSS ∧
      (∀ r ∈ [0, 1, 2, 3, 4], AllocUnder s.scope s.nextArr (s'.arrEnv r)) ∧
      (∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s'.mem aid j = s.mem aid j) ∧
      (∀ v : Fin n_r, s'.mem (s'.arrEnv 0) v.1 = misOutDegT H T v) ∧
      MISSortedST H T S lenST s'.mem (s'.arrEnv 1) (s'.arrEnv 2) ∧
      MISDirectedSS H S lenSS s'.mem (s'.arrEnv 3) (s'.arrEnv 4) ∧
      W ≤ 500000 * (n_r + 2 * m_r + 2) * (K + 1) ∧
      D ≤ 20000 * (K + 1) + 900 := by
  intro m_r K
  have hKpos : 1 ≤ K := Nat.clog_pos (by omega) (by omega)
  rcases eval_lubyMISOutDegTProg (T := T) hw (by omega) he0 he1 hFresh hCSR hOri hInT with
    ⟨s3, W1, D1, _, _, hE1, hs3Sc, hs3Nx, hs3E0, hs3E1, hs3Arr, hs3A9Alloc, hs3A9NA, hs3Pres0,
      hs3OutDeg, hW1, hD1⟩
  rcases eval_lubyMISBuildSTProg (S := S) (T := T) hw hnPos hBound hs3Sc (by omega) hs3E0 hs3E1
      hs3Arr hFresh hs3Pres0 hCSR hOwn hRevOri hInS hInT with
    ⟨s9, W2, D2, _, _, lenST, hE2, hs9Sc, hs9Nx, hs9E0, hs9E1, hs9E3, hs9Arr, hs9Alloc,
      hs9Pres3, hs9RawKey, hSortedST9, hW2, hD2⟩
  have hs9Pres0 : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s9.mem aid j = s.mem aid j :=
    fun aid j hNA ↦
      (hs9Pres3 aid j fun hA ↦
        hNA (by rw [hs3Sc, hs3Nx] at hA; exact AllocUnder.mono (by omega) hA)).trans
        (hs3Pres0 aid j hNA)
  rcases eval_lubyMISBuildSSProg (S := S) hw hnPos hBound hs9Sc (by omega) hs9E0 hs9E1
      (fun r hr ↦ by
        have hr' : r ∈ [0, 1, 2, 3, 4, 5, 6] := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; omega
        exact (hs9Arr r (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; omega)).trans
          (hs3Arr r hr'))
      (fun r hr ↦ hFresh r (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; omega))
      (hs9Alloc 10 (by decide)).2 hs9Pres0 hCSR hOwn hInS hs9RawKey with
    ⟨s13, W3, D3, _, _, lenSS, hE3, hs13Sc, hs13Nx, hs13E3, hs13E4, hs13Arr, hs13A20Alloc,
      hs13A21Alloc, hs13Pres9, hDirSS13, hW3, hD3⟩
  have hLenSTLe : lenST ≤ m_r := hSortedST9.len_le_edges
  have hLenSSLe : lenSS ≤ 2 * m_r := hDirSS13.len_le_two_mul_edges
  have hs13Pres0 : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s13.mem aid j = s.mem aid j :=
    fun aid j hNA ↦
      (hs13Pres9 aid j fun hA ↦ hNA (hs9Sc ▸ AllocUnder.mono (by omega) hA)).trans
        (hs9Pres0 aid j hNA)
  -- Copy outputs to canonical slots
  let p1 := s13.setArr 0 (s13.arrEnv 9)
  have hC1 : Eval .crew w (.copyArrReg 0 9) s13 p1 1 1 (fun _ ↦ False) (fun _ ↦ False) :=
    Eval.copyArrReg 0 9 s13
  let p2 := p1.setArr 1 (p1.arrEnv 16)
  have hC2 : Eval .crew w (.copyArrReg 1 16) p1 p2 1 1 (fun _ ↦ False) (fun _ ↦ False) :=
    Eval.copyArrReg 1 16 p1
  let p3 := p2.setArr 2 (p2.arrEnv 17)
  have hC3 : Eval .crew w (.copyArrReg 2 17) p2 p3 1 1 (fun _ ↦ False) (fun _ ↦ False) :=
    Eval.copyArrReg 2 17 p2
  let p4 := p3.setArr 3 (p3.arrEnv 20)
  have hC4 : Eval .crew w (.copyArrReg 3 20) p3 p4 1 1 (fun _ ↦ False) (fun _ ↦ False) :=
    Eval.copyArrReg 3 20 p3
  let p5 := p4.setArr 4 (p4.arrEnv 21)
  have hC5 : Eval .crew w (.copyArrReg 4 21) p4 p5 1 1 (fun _ ↦ False) (fun _ ↦ False) :=
    Eval.copyArrReg 4 21 p4
  let p6 := p5.setReg 0 lenST
  have hC6 : Eval .crew w (.setReg 0 (.reg 3)) p5 p6 1 1 _ _ :=
    Eval.setReg_eq (WExpr.fits_reg (by change s13.env 3 < 2 ^ w; rw [hs13E3, hs9E3]; omega))
      (by change s13.env 3 = lenST; rw [hs13E3, hs9E3]) (by funext r; rfl)
  let p7 := p6.setReg 1 lenSS
  have hC7 : Eval .crew w (.setReg 1 (.reg 4)) p6 p7 1 1 _ _ :=
    Eval.setReg_eq (WExpr.fits_reg (by
        simp only [p6, PRAMState.setReg_env, Function.update_of_ne (by decide : (4 : ℕ) ≠ 0)]
        change s13.env 4 < 2 ^ w; rw [hs13E4]; omega))
      (by simp only [WExpr.eval_reg, p6, PRAMState.setReg_mem, PRAMState.setReg_env,
          PRAMState.setReg_arrEnv, Function.update_of_ne (by decide : (4 : ℕ) ≠ 0)]
          exact hs13E4) (by funext r; rfl)
  have hp7A : p7.arrEnv 0 = s3.arrEnv 9 ∧ p7.arrEnv 1 = s9.arrEnv 16 ∧
      p7.arrEnv 2 = s9.arrEnv 17 ∧ p7.arrEnv 3 = s13.arrEnv 20 ∧ p7.arrEnv 4 = s13.arrEnv 21 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [p7, p6, p5, p4, p3, p2, p1, hs13Arr, hs9Arr]
  obtain ⟨Rall, Tall, hAll⟩ : ∃ R T, Eval .crew w lubyMISBucketArraysProg s p7 _ _ R T :=
    ⟨_, _, Eval.seq hE1 (Eval.seq hE2 (Eval.seq hE3
      (Eval.seq hC1 (Eval.seq hC2 (Eval.seq hC3
        (Eval.seq hC4 (Eval.seq hC5 (Eval.seq hC6 hC7))))))))⟩
  refine ⟨p7, _, _, Rall, Tall, lenST, lenSS, hAll, hs13Sc,
    by change s.nextArr < s13.nextArr; omega,
    by simp [p7, p6], by simp [p7],
    fun r hr ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · rw [hp7A.1]; exact hs3A9Alloc
      · rw [hp7A.2.1]
        exact hs3Sc ▸ AllocUnder.mono (by omega) (hs9Alloc 16 (by decide)).1
      · rw [hp7A.2.2.1]
        exact hs3Sc ▸ AllocUnder.mono (by omega) (hs9Alloc 17 (by decide)).1
      · rw [hp7A.2.2.2.1]
        exact hs9Sc ▸ AllocUnder.mono (by omega) hs13A20Alloc
      · rw [hp7A.2.2.2.2]
        exact hs9Sc ▸ AllocUnder.mono (by omega) hs13A21Alloc,
    hs13Pres0,
    fun v ↦ by
      change s13.mem (p7.arrEnv 0) v.1 = _
      rw [hp7A.1, hs13Pres9 _ v.1 (by
            rw [hs9Sc, ← hs3Sc]; exact fun hA ↦ hs3A9NA (AllocUnder.mono (le_of_lt hs9Nx) hA)),
          hs9Pres3 _ v.1 hs3A9NA]
      exact hs3OutDeg v,
    by change MISSortedST H T S lenST s13.mem (p7.arrEnv 1) (p7.arrEnv 2)
       rw [hp7A.2.1, hp7A.2.2.1]
       have hM16 : ∀ j, s13.mem (s9.arrEnv 16) j = s9.mem (s9.arrEnv 16) j := fun j ↦
         hs13Pres9 _ j (hs9Alloc 16 (by decide)).2
       have hM17 : ∀ j, s13.mem (s9.arrEnv 17) j = s9.mem (s9.arrEnv 17) j := fun j ↦
         hs13Pres9 _ j (hs9Alloc 17 (by decide)).2
       exact ⟨fun i hi ↦ by rw [hM16, hM17]; exact hSortedST9.1 i hi,
         fun i₁ i₂ hlt h2 ↦ by rw [hM16, hM16, hM17, hM17]; exact hSortedST9.2.1 i₁ i₂ hlt h2,
         fun w hwT v hvS hori ↦ by
           rcases hSortedST9.2.2 w hwT v hvS hori with ⟨i, hi, hw, hv⟩
           exact ⟨i, hi, (hM16 i).trans hw, (hM17 i).trans hv⟩⟩,
    by change MISDirectedSS H S lenSS s13.mem (p7.arrEnv 3) (p7.arrEnv 4)
       rw [hp7A.2.2.2.1, hp7A.2.2.2.2]; exact hDirSS13,
    ?_, ?_⟩
  · have hBase : n_r + 2 * m_r + 2 ≤ (n_r + 2 * m_r + 2) * (K + 1) :=
      Nat.le_mul_of_pos_right _ (by omega)
    change W1 ≤ 500 * (n_r + 2 * m_r + 2) at hW1
    change W3 ≤ 500 * (n_r + 2 * m_r + 2) at hW3
    have hW2' : W2 ≤ 400000 * ((n_r + 2 * m_r + 2) * (K + 1)) := by
      simpa only [mul_assoc] using (hW2 : W2 ≤ 400000 * (n_r + 2 * m_r + 2) * (K + 1))
    have hEq5 := mul_assoc 500000 (n_r + 2 * m_r + 2) (K + 1)
    omega
  · change D1 ≤ 350 * (K + 1) + 200 at hD1
    change D2 ≤ 19000 * (K + 1) + 400 at hD2
    change D3 ≤ 450 * (K + 1) + 250 at hD3
    omega

end Papers.arxiv_2608_08296
