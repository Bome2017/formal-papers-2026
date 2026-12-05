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

public import Papers.arxiv_2608_08296.LubyColoringCompactGraph
public import Papers.arxiv_2608_08296.LubyColoringCompactPal
public import Papers.arxiv_2608_08296.LubyColoringPalMark
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Strict-CREW Graph and Sorted-Palette Compaction for Luby Coloring

This module composes `lubyCompactGraphProg`, `lubyPalMarkProg`, and `lubyCompactPalProg` into
`lubyColorCompactProg`, implementing the complete strict-CREW compaction step between rounds of
Luby's deterministic `(deg + 1)`-list coloring algorithm in
`O((n_r + m_r + 1) log (n_r + 2 * m_r + 2))` work and `O(log (n_r + 2 * m_r + 2))` depth.

## Main definitions

- `lubyColorCompactProg`: full strict-CREW round compaction program.

## Main results

- `eval_lubyColorCompactProg`: full round compaction specification preserving `CSRGraph`,
  `SortedPalette`, `origId`, and palette validity against kept neighbors' colors.
-/

public section

namespace Papers.arxiv_2608_08296

/-- Full strict-CREW PRAM compaction between rounds of Luby's `(deg + 1)`-list coloring.
Inputs: `env 0 = n_r`, `arr 0 = adjOff`, `arr 1 = adjData`, `arr 2 = palOff`, `arr 3 = palData`,
`arr 4 = col`, `arr 5 = drop`, `arr 6 = origId`.
Outputs: `env 0 = n_next`, fresh `arr 0 = adjOffNew`, `arr 1 = adjDataNew`, `arr 2 = palOffNew`,
`arr 3 = palDataNew`, `arr 4 = origIdNew`. -/
def lubyColorCompactProg : PRAMProg :=
  .seq (.call [.reg 0] [0, 1, 5, 6] [1] [7, 8, 9, 10, 11, 12] lubyCompactGraphProg) <|
  .seq (.call [.reg 0] [0, 1, 2, 3, 4, 5, 12] [] [13] lubyPalMarkProg) <|
  .seq (.call [.reg 0, .reg 1] [2, 3, 5, 13, 7, 11] [] [14, 15] lubyCompactPalProg) <|
  .seq (.copyArrReg 0 7) <|
  .seq (.copyArrReg 1 8) <|
  .seq (.copyArrReg 2 14) <|
  .seq (.copyArrReg 3 15) <|
  .seq (.copyArrReg 4 9) <|
  .setReg 0 (.reg 1)

private theorem sortedPalette_congr_pred {n w colorBound : ℕ} {H : SimpleGraph (Fin n)}
    [DecidableRel H.Adj] {P Q : ℕ → Bool} {mem : Mem} {a0 a1 : ArrId}
    (hPQ : P = Q) (h : SortedPalette (H.comap (dropEmb P n)) w colorBound mem a0 a1) :
    SortedPalette (H.comap (dropEmb Q n)) w colorBound mem a0 a1 := by
  subst hPQ; exact h

private theorem palSrc_congr_pred {n : ℕ} {P Q : ℕ → Bool} {memA memB : Mem}
    {a0 a1 b0 b1 b3 : ArrId}
    (hPQ : P = Q)
    (h : ∀ k : Fin (filterCount P n), ∀ p,
      memA a0 k.1 ≤ p → p < memA a0 (k.1 + 1) →
      ∃ i, memB b0 (dropEmb P n k).1 ≤ i ∧ i < memB b0 ((dropEmb P n k).1 + 1) ∧
        memA a1 p = memB b1 i ∧ memB b3 i = 0) :
    ∀ k : Fin (filterCount Q n), ∀ p,
      memA a0 k.1 ≤ p → p < memA a0 (k.1 + 1) →
      ∃ i, memB b0 (dropEmb Q n k).1 ≤ i ∧ i < memB b0 ((dropEmb Q n k).1 + 1) ∧
        memA a1 p = memB b1 i ∧ memB b3 i = 0 := by
  subst hPQ; exact h

/-- Exact strict-CREW PRAM specification of `lubyColorCompactProg`. -/
theorem eval_lubyColorCompactProg {w n_r colorBound : ℕ}
    {H : SimpleGraph (Fin n_r)} [DecidableRel H.Adj]
    {s : PRAMState}
    (hw : 4 ≤ w)
    (hBound : 16 * (n_r + 2 * H.edgeFinset.card + 2) < 2 ^ w)
    (hColBnd : colorBound < 2 ^ w)
    (he0 : s.env 0 = n_r)
    (hFresh : ∀ r ∈ [0, 1, 2, 3, 4, 5, 6], ¬ AllocUnder s.scope s.nextArr (s.arrEnv r))
    (hCSR : CSRGraph H w s.mem (s.arrEnv 0) (s.arrEnv 1))
    (hPal : SortedPalette H w colorBound s.mem (s.arrEnv 2) (s.arrEnv 3))
    (hColFit : ∀ v < n_r, s.mem (s.arrEnv 4) v < colorBound)
    (hDrop01 : ∀ v < n_r, s.mem (s.arrEnv 5) v ≤ 1)
    (hOrigFit : ∀ v < n_r, s.mem (s.arrEnv 6) v < 2 ^ w) :
    let m_r := H.edgeFinset.card
    let Pv : ℕ → Bool := fun v ↦ decide (s.mem (s.arrEnv 5) v = 1)
    let n_next := filterCount Pv n_r
    let emb := dropEmb Pv n_r
    ∃ s' W D R T,
      Eval .crew w lubyColorCompactProg s s' W D R T ∧
      s'.scope = s.scope ∧ s.nextArr < s'.nextArr ∧
      s'.env 0 = n_next ∧
      (∀ r ∈ [0, 1, 2, 3, 4], AllocUnder s.scope s.nextArr (s'.arrEnv r)) ∧
      (∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s'.mem aid j = s.mem aid j) ∧
      CSRGraph (H.comap emb) w s'.mem (s'.arrEnv 0) (s'.arrEnv 1) ∧
      SortedPalette (H.comap emb) w colorBound s'.mem (s'.arrEnv 2) (s'.arrEnv 3) ∧
      (∀ k : Fin n_next, s'.mem (s'.arrEnv 4) k.1 = s.mem (s.arrEnv 6) (emb k).1) ∧
      (∀ k : Fin n_next, ∀ p,
        s'.mem (s'.arrEnv 2) k.1 ≤ p → p < s'.mem (s'.arrEnv 2) (k.1 + 1) →
        (∃ i, s.mem (s.arrEnv 2) (emb k).1 ≤ i ∧ i < s.mem (s.arrEnv 2) ((emb k).1 + 1) ∧
          s'.mem (s'.arrEnv 3) p = s.mem (s.arrEnv 3) i) ∧
        (∀ u : Fin n_r, H.Adj (emb k) u → s.mem (s.arrEnv 5) u.1 = 0 →
          s'.mem (s'.arrEnv 3) p ≠ s.mem (s.arrEnv 4) u.1)) ∧
      W ≤ 210000 * (Nat.clog 2 (n_r + 2 * m_r + 2) + 1) * (n_r + 2 * m_r + 2) ∧
      D ≤ 13000 * (Nat.clog 2 (n_r + 2 * m_r + 2) + 1) + 600 := by
  intro m_r Pv n_next emb
  have hF0 := hFresh 0 (by decide); have hF1 := hFresh 1 (by decide)
  have hF2 := hFresh 2 (by decide); have hF3 := hFresh 3 (by decide)
  have hF4 := hFresh 4 (by decide); have hF5 := hFresh 5 (by decide)
  have hF6 := hFresh 6 (by decide)
  -- Step 1: `call lubyCompactGraphProg`
  let sc1 : PRAMState :=
    { mem := s.mem
      env := fun i ↦ ([WExpr.reg 0].map (WExpr.eval w s.mem s.arrEnv s.env)).getD i 0
      arrEnv := fun i ↦ s.arrEnv ([0, 1, 5, 6].getD i 0)
      scope := s.nextArr :: s.scope
      nextArr := 0 }
  have hsc1_0 : sc1.env 0 = n_r := by simp [sc1, he0]
  rcases eval_lubyCompactGraphProg (w := w) (n_r := n_r) (H := H) (s := sc1) hw hBound hsc1_0
      (fun r hr hA ↦ by
        have hL := AllocUnder.of_child hA
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · exact hF0 hL
        · exact hF1 hL
        · exact hF5 hL
        · exact hF6 hL)
      hCSR hDrop01 hOrigFit with
    ⟨sb1, W1, D1, _, _, hEb1, _, _, hsb1E0, hsb1A, hsb1Pres, hCSRNew1, hOrig1, _, hNewId1,
      hOwn1, hW1, hD1⟩
  have hCall1 := Eval.call (mode := .crew) (w := w) (argExprs := [.reg 0])
    (arrArgs := [0, 1, 5, 6]) (retRegs := [1]) (retArrs := [7, 8, 9, 10, 11, 12])
    (body := lubyCompactGraphProg) (s := s)
    (fun e he ↦ by
      simp only [List.mem_singleton] at he; subst he
      exact WExpr.fits_reg (by rw [he0]; omega)) hEb1
  set s1 : PRAMState :=
    { s with
      mem := sb1.mem
      env := writeRegs s.env [1] ((List.range 1).map sb1.env)
      arrEnv := writeRegs s.arrEnv [7, 8, 9, 10, 11, 12] ((List.range 6).map sb1.arrEnv)
      nextArr := s.nextArr + 1 }
  have hs1Pres0 : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s1.mem aid j = s.mem aid j :=
    fun aid j hNA ↦ hsb1Pres aid j fun hA ↦ hNA (AllocUnder.of_child hA)
  have hs1E0 : s1.env 0 = n_r := by simp [s1, List.range_one, he0]
  have hs1E1 : s1.env 1 = n_next := by
    simpa [s1, List.range_one, sc1, Pv] using hsb1E0
  have hs1A06 : ∀ r ∈ [0, 1, 2, 3, 4, 5, 6], s1.arrEnv r = s.arrEnv r := fun r hr ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [s1, List.range_succ]
  have hs1A712 : s1.arrEnv 7 = sb1.arrEnv 0 ∧ s1.arrEnv 8 = sb1.arrEnv 1 ∧
      s1.arrEnv 9 = sb1.arrEnv 2 ∧ s1.arrEnv 11 = sb1.arrEnv 4 ∧ s1.arrEnv 12 = sb1.arrEnv 5 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [s1, List.range_succ]
  -- Step 2: `call lubyPalMarkProg`
  let sc2 : PRAMState :=
    { mem := s1.mem
      env := fun i ↦ ([WExpr.reg 0].map (WExpr.eval w s1.mem s1.arrEnv s1.env)).getD i 0
      arrEnv := fun i ↦ s1.arrEnv ([0, 1, 2, 3, 4, 5, 12].getD i 0)
      scope := s1.nextArr :: s1.scope
      nextArr := 0 }
  have hsc2_0 : sc2.env 0 = n_r := by simp [sc2, hs1E0]
  have hsc2_a : sc2.arrEnv 0 = s.arrEnv 0 ∧ sc2.arrEnv 1 = s.arrEnv 1 ∧
      sc2.arrEnv 2 = s.arrEnv 2 ∧ sc2.arrEnv 3 = s.arrEnv 3 ∧ sc2.arrEnv 4 = s.arrEnv 4 ∧
      sc2.arrEnv 5 = s.arrEnv 5 ∧ sc2.arrEnv 6 = sb1.arrEnv 5 := by
    refine ⟨hs1A06 0 (by decide), hs1A06 1 (by decide), hs1A06 2 (by decide),
      hs1A06 3 (by decide), hs1A06 4 (by decide), hs1A06 5 (by decide), hs1A712.2.2.2.2⟩
  have hCSR_s1 : CSRGraph H w sc2.mem (sc2.arrEnv 0) (sc2.arrEnv 1) := by
    rw [hsc2_a.1, hsc2_a.2.1]
    exact ⟨by rw [hs1Pres0 _ 0 hF0]; exact hCSR.off_zero,
      fun v ↦ by rw [hs1Pres0 _ _ hF0, hs1Pres0 _ _ hF0]; exact hCSR.off_succ v,
      by rw [hs1Pres0 _ _ hF0]; exact hCSR.total_lt,
      hCSR.n_lt,
      fun v k a b ↦ by
        rw [hs1Pres0 _ _ hF0] at a b; rw [hs1Pres0 _ _ hF1]; exact hCSR.adj_mem v k a b,
      fun v k₁ k₂ a b c d e ↦ by
        rw [hs1Pres0 _ _ hF0] at a b c d
        rw [hs1Pres0 _ _ hF1, hs1Pres0 _ _ hF1] at e
        exact hCSR.adj_nodup v k₁ k₂ a b c d e⟩
  have hPal_s1 : SortedPalette H w colorBound sc2.mem (sc2.arrEnv 2) (sc2.arrEnv 3) := by
    rw [hsc2_a.2.2.1, hsc2_a.2.2.2.1]
    exact ⟨by rw [hs1Pres0 _ 0 hF2]; exact hPal.off_zero,
      fun v ↦ by rw [hs1Pres0 _ _ hF2, hs1Pres0 _ _ hF2]; exact hPal.off_succ v,
      by rw [hs1Pres0 _ _ hF2]; exact hPal.total_lt,
      fun v i j a b c ↦ by
        rw [hs1Pres0 _ _ hF2] at a c; rw [hs1Pres0 _ _ hF3, hs1Pres0 _ _ hF3]
        exact hPal.strict_inc v i j a b c,
      fun v i a b ↦ by
        rw [hs1Pres0 _ _ hF2] at a b; rw [hs1Pres0 _ _ hF3]; exact hPal.color_lt v i a b⟩
  rcases eval_lubyPalMarkProg (w := w) (n_r := n_r) (colorBound := colorBound) (H := H) (s := sc2)
      hw hBound hColBnd hsc2_0
      (fun r hr hA ↦ by
        have hL := AllocUnder.of_child hA
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hF0 (AllocUnder.mono (by change s.nextArr ≤ s.nextArr + 1; omega) (hsc2_a.1 ▸ hL))
        · exact hF1 (AllocUnder.mono (by change s.nextArr ≤ s.nextArr + 1; omega) (hsc2_a.2.1 ▸ hL))
        · exact hF2 (AllocUnder.mono (by change s.nextArr ≤ s.nextArr + 1; omega)
            (hsc2_a.2.2.1 ▸ hL))
        · exact hF3 (AllocUnder.mono (by change s.nextArr ≤ s.nextArr + 1; omega)
            (hsc2_a.2.2.2.1 ▸ hL))
        · exact hF4 (AllocUnder.mono (by change s.nextArr ≤ s.nextArr + 1; omega)
            (hsc2_a.2.2.2.2.1 ▸ hL))
        · exact hF5 (AllocUnder.mono (by change s.nextArr ≤ s.nextArr + 1; omega)
            (hsc2_a.2.2.2.2.2.1 ▸ hL))
        · exact not_allocUnder_succ_of_child (hsb1A 5 (by decide)) (hsc2_a.2.2.2.2.2.2 ▸ hL))
      hCSR_s1 hPal_s1
      (fun v hv ↦ by rw [hsc2_a.2.2.2.2.1]; change s1.mem (s.arrEnv 4) v < _; rw [hs1Pres0 _ v hF4]
                     exact hColFit v hv)
      (fun v hv ↦ by rw [hsc2_a.2.2.2.2.2.1]; change s1.mem (s.arrEnv 5) v ≤ 1
                     rw [hs1Pres0 _ v hF5]; exact hDrop01 v hv)
      (fun v j h1 h2 ↦ by
        rw [hsc2_a.1] at h1 h2; rw [hsc2_a.2.2.2.2.2.2]
        change sb1.mem (sb1.arrEnv 5) j = v.1
        change s1.mem (s.arrEnv 0) v.1 ≤ j at h1; change j < s1.mem (s.arrEnv 0) (v.1 + 1) at h2
        rw [hs1Pres0 _ _ hF0] at h1 h2
        exact hOwn1 v j h1 h2) with
    ⟨sb2, W2, D2, _, _, hEb2, _, _, hsb2A0, hsb2Pres, hDel01_2, hDelIff2, hW2, hD2⟩
  have hCall2 := Eval.call (mode := .crew) (w := w) (argExprs := [.reg 0])
    (arrArgs := [0, 1, 2, 3, 4, 5, 12]) (retRegs := []) (retArrs := [13])
    (body := lubyPalMarkProg) (s := s1)
    (fun e he ↦ by
      simp only [List.mem_singleton] at he; subst he
      exact WExpr.fits_reg (by rw [hs1E0]; omega)) hEb2
  set s2 : PRAMState :=
    { s1 with
      mem := sb2.mem
      env := writeRegs s1.env [] ((List.range 0).map sb2.env)
      arrEnv := writeRegs s1.arrEnv [13] ((List.range 1).map sb2.arrEnv)
      nextArr := s1.nextArr + 1 }
  have hs2Pres1 : ∀ aid j, ¬ AllocUnder s1.scope s1.nextArr aid → s2.mem aid j = s1.mem aid j :=
    fun aid j hNA ↦ hsb2Pres aid j fun hA ↦ hNA (AllocUnder.of_child hA)
  have hs2Pres0 : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s2.mem aid j = s.mem aid j :=
    fun aid j hNA ↦
      (hs2Pres1 aid j fun hA ↦ hNA (AllocUnder.mono
        (by change s.nextArr ≤ s.nextArr + 1; omega) hA)).trans (hs1Pres0 aid j hNA)
  -- Step 3: `call lubyCompactPalProg`
  let sc3 : PRAMState :=
    { mem := s2.mem
      env := fun i ↦ ([WExpr.reg 0, .reg 1].map (WExpr.eval w s2.mem s2.arrEnv s2.env)).getD i 0
      arrEnv := fun i ↦ s2.arrEnv ([2, 3, 5, 13, 7, 11].getD i 0)
      scope := s2.nextArr :: s2.scope
      nextArr := 0 }
  have hsc3_e : sc3.env 0 = n_r ∧ sc3.env 1 = n_next := by
    refine ⟨?_, ?_⟩ <;> simp [sc3, s2, hs1E0, hs1E1]
  have hsc3_a : sc3.arrEnv 0 = s.arrEnv 2 ∧ sc3.arrEnv 1 = s.arrEnv 3 ∧
      sc3.arrEnv 2 = s.arrEnv 5 ∧ sc3.arrEnv 3 = sb2.arrEnv 0 ∧
      sc3.arrEnv 4 = sb1.arrEnv 0 ∧ sc3.arrEnv 5 = sb1.arrEnv 4 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [sc3, s2, List.range_one, hs1A06 2 (by decide), hs1A06 3 (by decide),
          hs1A06 5 (by decide), hs1A712.1, hs1A712.2.2.2.1]
  have hsc3_Pv : (fun v ↦ decide (sc3.mem (sc3.arrEnv 2) v = 1)) = Pv := by
    funext v; rw [hsc3_a.2.2.1]; change decide (s2.mem (s.arrEnv 5) v = 1) = _
    rw [hs2Pres0 _ v hF5]
  have hNA_sb1 : ∀ r ∈ [0, 1, 2, 3, 4, 5], ¬ AllocUnder s2.scope s2.nextArr (sb1.arrEnv r) :=
    fun r hr hA ↦ not_allocUnder_succ_of_child (hsb1A r hr)
      (AllocUnder.mono (by change s.nextArr + 1 ≤ s.nextArr + 1 + 1; omega) hA)
  have hCSRNew2 : CSRGraph (H.comap (dropEmb (fun v ↦ decide (sc3.mem (sc3.arrEnv 2) v = 1)) n_r))
      w sc3.mem (sc3.arrEnv 4) (sb1.arrEnv 1) := by
    rw [hsc3_Pv, hsc3_a.2.2.2.2.1]
    have hM0 : ∀ i, sc3.mem (sb1.arrEnv 0) i = sb1.mem (sb1.arrEnv 0) i := fun i ↦
      hs2Pres1 _ i (not_allocUnder_succ_of_child (hsb1A 0 (by decide)))
    have hM1 : ∀ j, sc3.mem (sb1.arrEnv 1) j = sb1.mem (sb1.arrEnv 1) j := fun j ↦
      hs2Pres1 _ j (not_allocUnder_succ_of_child (hsb1A 1 (by decide)))
    exact ⟨by rw [hM0 0]; exact hCSRNew1.off_zero,
      fun v ↦ by rw [hM0 _, hM0 _]; exact hCSRNew1.off_succ v,
      by rw [hM0 _]; exact hCSRNew1.total_lt,
      hCSRNew1.n_lt,
      fun v k a b ↦ by rw [hM0] at a b; rw [hM1 _]; exact hCSRNew1.adj_mem v k a b,
      fun v k₁ k₂ a b c d e ↦ by
        rw [hM0] at a b c d; rw [hM1 k₁, hM1 k₂] at e
        exact hCSRNew1.adj_nodup v k₁ k₂ a b c d e⟩
  have hPal_s2 : SortedPalette H w colorBound sc3.mem (sc3.arrEnv 0) (sc3.arrEnv 1) := by
    rw [hsc3_a.1, hsc3_a.2.1]
    exact ⟨by rw [hs2Pres0 _ 0 hF2]; exact hPal.off_zero,
      fun v ↦ by rw [hs2Pres0 _ _ hF2, hs2Pres0 _ _ hF2]; exact hPal.off_succ v,
      by rw [hs2Pres0 _ _ hF2]; exact hPal.total_lt,
      fun v i j a b c ↦ by
        rw [hs2Pres0 _ _ hF2] at a c; rw [hs2Pres0 _ _ hF3, hs2Pres0 _ _ hF3]
        exact hPal.strict_inc v i j a b c,
      fun v i a b ↦ by
        rw [hs2Pres0 _ _ hF2] at a b; rw [hs2Pres0 _ _ hF3]; exact hPal.color_lt v i a b⟩
  have hDelIff_s2 : ∀ v : Fin n_r, ∀ i,
      sc3.mem (sc3.arrEnv 0) v.1 ≤ i → i < sc3.mem (sc3.arrEnv 0) (v.1 + 1) →
      (sc3.mem (sc3.arrEnv 3) i = 1 ↔
        sc3.mem (sc3.arrEnv 2) v.1 = 1 ∧
        ∃ u : Fin n_r, H.Adj v u ∧ sc3.mem (sc3.arrEnv 2) u.1 = 0 ∧
          sc3.mem (sc3.arrEnv 1) i = s.mem (s.arrEnv 4) u.1) := fun v i h1 h2 ↦ by
    rw [hsc3_a.1] at h1 h2
    rw [hsc3_a.2.2.1, hsc3_a.2.2.2.1, hsc3_a.2.1]
    change s2.mem (s.arrEnv 2) v.1 ≤ i at h1; change i < s2.mem (s.arrEnv 2) (v.1 + 1) at h2
    rw [hs2Pres0 _ _ hF2] at h1 h2
    change sb2.mem (sb2.arrEnv 0) i = 1 ↔
      s2.mem (s.arrEnv 5) v.1 = 1 ∧
      ∃ u : Fin n_r, H.Adj v u ∧ s2.mem (s.arrEnv 5) u.1 = 0 ∧
        s2.mem (s.arrEnv 3) i = s.mem (s.arrEnv 4) u.1
    simp only [hs2Pres0 _ _ hF5, hs2Pres0 _ _ hF3]
    have h1' : sc2.mem (sc2.arrEnv 2) v.1 ≤ i := by
      rw [hsc2_a.2.2.1]; change s1.mem (s.arrEnv 2) v.1 ≤ i; rw [hs1Pres0 _ _ hF2]; exact h1
    have h2' : i < sc2.mem (sc2.arrEnv 2) (v.1 + 1) := by
      rw [hsc2_a.2.2.1]; change i < s1.mem (s.arrEnv 2) (v.1 + 1); rw [hs1Pres0 _ _ hF2]; exact h2
    have hIff := hDelIff2 v i h1' h2'
    rw [hsc2_a.2.2.2.2.2.1, hsc2_a.2.2.2.1, hsc2_a.2.2.2.2.1] at hIff
    change sb2.mem (sb2.arrEnv 0) i = 1 ↔
      s1.mem (s.arrEnv 5) v.1 = 1 ∧
      ∃ u : Fin n_r, H.Adj v u ∧ s1.mem (s.arrEnv 5) u.1 = 0 ∧
        s1.mem (s.arrEnv 3) i = s1.mem (s.arrEnv 4) u.1 at hIff
    simpa only [hs1Pres0 _ _ hF5, hs1Pres0 _ _ hF3, hs1Pres0 _ _ hF4] using hIff
  rcases eval_lubyCompactPalProg (w := w) (n_r := n_r) (colorBound := colorBound) (H := H)
      (s := sc3) hw hBound hColBnd hsc3_e.1 (by rw [hsc3_Pv]; exact hsc3_e.2)
      (fun r hr hA ↦ by
        have hL := AllocUnder.of_child hA
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hF2 (AllocUnder.mono (by change s.nextArr ≤ s.nextArr + 1 + 1; omega)
            (hsc3_a.1 ▸ hL))
        · exact hF3 (AllocUnder.mono (by change s.nextArr ≤ s.nextArr + 1 + 1; omega)
            (hsc3_a.2.1 ▸ hL))
        · exact hF5 (AllocUnder.mono (by change s.nextArr ≤ s.nextArr + 1 + 1; omega)
            (hsc3_a.2.2.1 ▸ hL))
        · exact not_allocUnder_succ_of_child hsb2A0 (hsc3_a.2.2.2.1 ▸ hL)
        · exact hNA_sb1 0 (by decide) (hsc3_a.2.2.2.2.1 ▸ hL)
        · exact hNA_sb1 4 (by decide) (hsc3_a.2.2.2.2.2 ▸ hL))
      hPal_s2
      (fun v hv ↦ by rw [hsc3_a.2.2.1]; change s2.mem (s.arrEnv 5) v ≤ 1; rw [hs2Pres0 _ v hF5]
                     exact hDrop01 v hv)
      (fun i hi ↦ by rw [hsc3_a.2.2.2.1]; exact hDel01_2 i hi)
      hDelIff_s2 hCSRNew2
      (fun v hv ↦ by
        rw [hsc3_Pv, hsc3_a.2.2.2.2.2]
        change s2.mem (sb1.arrEnv 4) v = _
        rw [hs2Pres1 _ v (not_allocUnder_succ_of_child (hsb1A 4 (by decide)))]
        exact hNewId1 v hv) with
    ⟨sb3, W3, D3, _, _, hEb3, _, _, hsb3A0, hsb3A1, hsb3Pres, hPalNew3, hPalSrc3, hW3, hD3⟩
  have hCall3 := Eval.call (mode := .crew) (w := w) (argExprs := [.reg 0, .reg 1])
    (arrArgs := [2, 3, 5, 13, 7, 11]) (retRegs := []) (retArrs := [14, 15])
    (body := lubyCompactPalProg) (s := s2)
    (fun e he ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact WExpr.fits_reg (by simp [s2, hs1E0]; omega)
      · exact WExpr.fits_reg (by
          simp only [s2, writeRegs_nil_left, hs1E1]
          have : n_next ≤ n_r := by
            rw [show n_next = filterCount Pv n_r from rfl, filterCount_eq_sum]
            calc _ ≤ ∑ _i ∈ Finset.range n_r, 1 :=
                  Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> omega
              _ = n_r := by simp
          omega)) hEb3
  set s3 : PRAMState :=
    { s2 with
      mem := sb3.mem
      env := writeRegs s2.env [] ((List.range 0).map sb3.env)
      arrEnv := writeRegs s2.arrEnv [14, 15] ((List.range 2).map sb3.arrEnv)
      nextArr := s2.nextArr + 1 }
  have hs3Pres2 : ∀ aid j, ¬ AllocUnder s2.scope s2.nextArr aid → s3.mem aid j = s2.mem aid j :=
    fun aid j hNA ↦ hsb3Pres aid j fun hA ↦ hNA (AllocUnder.of_child hA)
  have hs3Pres0 : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s3.mem aid j = s.mem aid j :=
    fun aid j hNA ↦
      (hs3Pres2 aid j fun hA ↦ hNA (AllocUnder.mono
        (by change s.nextArr ≤ s.nextArr + 1 + 1; omega) hA)).trans (hs2Pres0 aid j hNA)
  -- Steps 4–9: copy outputs to `arr 0..4` and set `reg 0 := n_next`
  let s4 := s3.setArr 0 (s3.arrEnv 7)
  have hE4 : Eval .crew w (.copyArrReg 0 7) s3 s4 1 1 (fun _ ↦ False) (fun _ ↦ False) :=
    Eval.copyArrReg 0 7 s3
  let s5 := s4.setArr 1 (s4.arrEnv 8)
  have hE5 : Eval .crew w (.copyArrReg 1 8) s4 s5 1 1 (fun _ ↦ False) (fun _ ↦ False) :=
    Eval.copyArrReg 1 8 s4
  let s6 := s5.setArr 2 (s5.arrEnv 14)
  have hE6 : Eval .crew w (.copyArrReg 2 14) s5 s6 1 1 (fun _ ↦ False) (fun _ ↦ False) :=
    Eval.copyArrReg 2 14 s5
  let s7 := s6.setArr 3 (s6.arrEnv 15)
  have hE7 : Eval .crew w (.copyArrReg 3 15) s6 s7 1 1 (fun _ ↦ False) (fun _ ↦ False) :=
    Eval.copyArrReg 3 15 s6
  let s8 := s7.setArr 4 (s7.arrEnv 9)
  have hE8 : Eval .crew w (.copyArrReg 4 9) s7 s8 1 1 (fun _ ↦ False) (fun _ ↦ False) :=
    Eval.copyArrReg 4 9 s7
  let s9 := s8.setReg 0 n_next
  have hE9 : Eval .crew w (.setReg 0 (.reg 1)) s8 s9 1 1 _ _ :=
    Eval.setReg_eq
      (WExpr.fits_reg (by
        change s3.env 1 < 2 ^ w; simp only [s3, s2, writeRegs_nil_left, hs1E1]
        have : n_next ≤ n_r := by
          rw [show n_next = filterCount Pv n_r from rfl, filterCount_eq_sum]
          calc _ ≤ ∑ _i ∈ Finset.range n_r, 1 :=
                Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> omega
            _ = n_r := by simp
        omega))
      (by change s3.env 1 = n_next; simp [s3, s2, hs1E1]) (by funext q; rfl)
  have hs9A : s9.arrEnv 0 = sb1.arrEnv 0 ∧ s9.arrEnv 1 = sb1.arrEnv 1 ∧
      s9.arrEnv 2 = sb3.arrEnv 0 ∧ s9.arrEnv 3 = sb3.arrEnv 1 ∧ s9.arrEnv 4 = sb1.arrEnv 2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [s9, s8, s7, s6, s5, s4, s3, s2, List.range_succ, hs1A712.1, hs1A712.2.1, hs1A712.2.2.1]
  have hs9_sb1 : ∀ r ∈ [0, 1, 2], ∀ j, s9.mem (sb1.arrEnv r) j = sb1.mem (sb1.arrEnv r) j := by
    intro r hr j
    have hr6 : r ∈ [0, 1, 2, 3, 4, 5] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      rcases hr with rfl | rfl | rfl <;> simp
    change s3.mem (sb1.arrEnv r) j = _
    rw [hs3Pres2 _ j (hNA_sb1 r hr6),
      hs2Pres1 _ j (not_allocUnder_succ_of_child (hsb1A r hr6))]
  have hPalNew3' : SortedPalette (H.comap emb) w colorBound sb3.mem (sb3.arrEnv 0) (sb3.arrEnv 1) :=
    sortedPalette_congr_pred hsc3_Pv hPalNew3
  have hPalSrc3' : ∀ k : Fin n_next, ∀ p,
      sb3.mem (sb3.arrEnv 0) k.1 ≤ p → p < sb3.mem (sb3.arrEnv 0) (k.1 + 1) →
      ∃ i, sc3.mem (sc3.arrEnv 0) (emb k).1 ≤ i ∧ i < sc3.mem (sc3.arrEnv 0) ((emb k).1 + 1) ∧
        sb3.mem (sb3.arrEnv 1) p = sc3.mem (sc3.arrEnv 1) i ∧ sc3.mem (sc3.arrEnv 3) i = 0 :=
    palSrc_congr_pred hsc3_Pv hPalSrc3
  obtain ⟨_, _, hE49⟩ : ∃ R T, Eval .crew w
      (.seq (.copyArrReg 0 7) (.seq (.copyArrReg 1 8) (.seq (.copyArrReg 2 14)
        (.seq (.copyArrReg 3 15) (.seq (.copyArrReg 4 9) (.setReg 0 (.reg 1)))))))
      s3 s9 _ _ R T :=
    ⟨_, _, Eval.seq hE4 (Eval.seq hE5 (Eval.seq hE6 (Eval.seq hE7 (Eval.seq hE8 hE9))))⟩
  obtain ⟨Rall, Tall, hAll⟩ : ∃ R T, Eval .crew w lubyColorCompactProg s s9 _ _ R T :=
    ⟨_, _, Eval.seq hCall1 (Eval.seq hCall2 (Eval.seq hCall3 hE49))⟩
  refine ⟨s9, _, _, Rall, Tall, hAll,
    rfl, by change s.nextArr < s.nextArr + 1 + 1 + 1; omega,
    by simp [s9],
    fun r hr ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · rw [hs9A.1]; exact AllocUnder.of_child (hsb1A 0 (by decide))
      · rw [hs9A.2.1]; exact AllocUnder.of_child (hsb1A 1 (by decide))
      · rw [hs9A.2.2.1]
        exact AllocUnder.mono (by change s.nextArr ≤ s.nextArr + 1 + 1; omega)
          (AllocUnder.of_child hsb3A0)
      · rw [hs9A.2.2.2.1]
        exact AllocUnder.mono (by change s.nextArr ≤ s.nextArr + 1 + 1; omega)
          (AllocUnder.of_child hsb3A1)
      · rw [hs9A.2.2.2.2]; exact AllocUnder.of_child (hsb1A 2 (by decide)),
    hs3Pres0,
    by rw [hs9A.1, hs9A.2.1]
       have hM0 := hs9_sb1 0 (by decide); have hM1 := hs9_sb1 1 (by decide)
       exact ⟨by rw [hM0 0]; exact hCSRNew1.off_zero,
         fun v ↦ by rw [hM0 _, hM0 _]; exact hCSRNew1.off_succ v,
         by rw [hM0 _]; exact hCSRNew1.total_lt,
         hCSRNew1.n_lt,
         fun v k a b ↦ by rw [hM0] at a b; rw [hM1 _]; exact hCSRNew1.adj_mem v k a b,
         fun v k₁ k₂ a b c d e ↦ by
           rw [hM0] at a b c d; rw [hM1 k₁, hM1 k₂] at e
           exact hCSRNew1.adj_nodup v k₁ k₂ a b c d e⟩,
    by rw [hs9A.2.2.1, hs9A.2.2.2.1]; exact hPalNew3',
    fun k ↦ by rw [hs9A.2.2.2.2, hs9_sb1 2 (by decide)]; exact hOrig1 k,
    fun k p hp1 hp2 ↦ by
      rw [hs9A.2.2.1] at hp1 hp2; rw [hs9A.2.2.2.1]
      rcases hPalSrc3' k p hp1 hp2 with ⟨i, hi1, hi2, hEq, hDel0⟩
      rw [hsc3_a.1] at hi1 hi2; rw [hsc3_a.2.1] at hEq; rw [hsc3_a.2.2.2.1] at hDel0
      change s2.mem (s.arrEnv 2) (emb k).1 ≤ i at hi1
      change i < s2.mem (s.arrEnv 2) ((emb k).1 + 1) at hi2
      rw [hs2Pres0 _ _ hF2] at hi1 hi2
      have hEq' : sb3.mem (sb3.arrEnv 1) p = s.mem (s.arrEnv 3) i := by
        rw [hEq]; exact hs2Pres0 _ i hF3
      refine ⟨⟨i, hi1, hi2, hEq'⟩, fun u hadj hdu hColEq ↦ ?_⟩
      have hDel1 : sc3.mem (sc3.arrEnv 3) i = 1 := by
        rw [hDelIff_s2 (emb k) i
          (by rw [hsc3_a.1]; change s2.mem (s.arrEnv 2) (emb k).1 ≤ i
              rw [hs2Pres0 _ _ hF2]; exact hi1)
          (by rw [hsc3_a.1]; change i < s2.mem (s.arrEnv 2) ((emb k).1 + 1)
              rw [hs2Pres0 _ _ hF2]; exact hi2)]
        rw [hsc3_a.2.2.1, hsc3_a.2.1]
        change s2.mem (s.arrEnv 5) (emb k).1 = 1 ∧
          ∃ u' : Fin n_r, H.Adj (emb k) u' ∧ s2.mem (s.arrEnv 5) u'.1 = 0 ∧
            s2.mem (s.arrEnv 3) i = s.mem (s.arrEnv 4) u'.1
        simp only [hs2Pres0 _ _ hF5, hs2Pres0 _ _ hF3]
        have hPk : Pv (emb k).1 = true := dropEmb_pred Pv n_r k
        simp only [Pv, decide_eq_true_eq] at hPk
        exact ⟨hPk, u, hadj, hdu, hEq'.symm.trans hColEq⟩
      rw [hsc3_a.2.2.2.1] at hDel1
      change sb2.mem (sb2.arrEnv 0) i = 0 at hDel0
      change sb2.mem (sb2.arrEnv 0) i = 1 at hDel1
      omega,
    ?_, ?_⟩
  · simp only [WExpr.cost_reg, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    set L := Nat.clog 2 (n_r + 2 * m_r + 2) + 1
    set N := n_r + 2 * m_r + 2
    have hW1' : W1 ≤ 4500 * N := hW1
    have hW2' : W2 ≤ 200000 * L * N := hW2
    have hW3' : W3 ≤ 3000 * N := hW3
    have hNLe : N ≤ L * N := Nat.le_mul_of_pos_left N (by omega)
    have h1 : 4500 * N + 3000 * N + 50 ≤ 7550 * (L * N) := by omega
    have h2 : 200000 * L * N = 200000 * (L * N) := by ring
    have h3 : 210000 * L * N = 210000 * (L * N) := by ring
    omega
  · simp only [WExpr.cost_reg, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
    set L := Nat.clog 2 (n_r + 2 * m_r + 2) + 1
    have hD1' : D1 ≤ 1800 * L + 300 := hD1
    have hD2' : D2 ≤ 9500 * L := hD2
    have hD3' : D3 ≤ 1200 * L + 200 := hD3
    omega

end Papers.arxiv_2608_08296
