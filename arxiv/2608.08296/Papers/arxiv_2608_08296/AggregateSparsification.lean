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

public import Papers.arxiv_2608_08296.AggregateInit
public import Papers.arxiv_2608_08296.AggregateFlatten
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Deterministic Aggregate Sparsification (`Theorem~\ref{cor:aggregate-sparsification}`)

This module assembles `aggInitProg`, the `t = 4 * Nat.clog 2 k`-level bisection loop
`forLoop 5 (.reg 4) aggLevelStepProg`, and `aggFlattenIsoProg` into `aggregateSparsificationProg`,
proving **Theorem~\ref{cor:aggregate-sparsification}** (`main.tex` L273–306) unconditionally on a
CREW PRAM under standard Lean axioms.

## Main definitions

- `aggregateSparsificationProg`: CREW PRAM program computing an ordered `k`-sparse
  `(2 ^ (4 * Nat.clog 2 k))`-partition of any graph `G` in CSR format.

## Main results

- `aggregate_sparsification` (`Theorem~\ref{cor:aggregate-sparsification}`, `main.tex` L273–306):
  computes an `OrderedSparsePartition` with `P = 2 ^ (4 * Nat.clog 2 k) ≤ 16 * k ^ 4` and
  `k * ∑_p |E(G[V_p])| ≤ |E(G)|` in `O(n + m + k^5 + 1)` work and
  `O((log k + 1) * (log n * log m + log k + 1))` depth on a CREW PRAM.
-/

public section

namespace Papers.arxiv_2608_08296

/-- Full deterministic CREW PRAM algorithm for `Theorem~\ref{cor:aggregate-sparsification}`
(`main.tex` L273–306).
Inputs: `env 0 = n`, `env 1 = k` (`1 ≤ k`), `arr 0 = adjOff`, `arr 1 = adjData` (CSR of `G`).
Outputs: `env 2 = P = 2 ^ (4 * Nat.clog 2 k)`, `arr 10 = adjOff`, `arr 1 = adjData'`,
`arr 2 = leftDel`, `arr 3 = rightDel`, `arr 7 = actOff`, `arr 0 = actData`, `arr 15 = isoOff`,
`arr 16 = isoData` forming an `OrderedSparsePartition` of `G` with sparsity parameter `k`. -/
def aggregateSparsificationProg : PRAMProg :=
  .seq aggInitProg <|
  .seq (.forLoop 5 (.reg 4) aggLevelStepProg) <|
  aggFlattenIsoProg

private theorem sum_pow_two_range (t : ℕ) : ∑ j ∈ Finset.range t, 2 ^ j + 1 = 2 ^ t := by
  induction t with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, pow_succ]; omega

/-- **Theorem~\ref{cor:aggregate-sparsification}** (`main.tex` L273–306):
For any graph `G` on `Fin n` in CSR format and any sparsity parameter `k ≥ 1`, an ordered
`k`-sparse `P`-partition with `P = 2 ^ (4 * Nat.clog 2 k) ≤ 16 * k ^ 4` can be computed
deterministically on a CREW PRAM in `O(n + m + k ^ 5 + 1)` work and
`O((log k + 1) * (log n * log m + log k + 1))` depth. -/
theorem aggregate_sparsification {w n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {s : PRAMState}
    (hw : 4 ≤ w) (hk : 1 ≤ k)
    (hBound : 64 * (n + 2 * G.edgeFinset.card + 80 * k ^ 5 + 2) < 2 ^ w)
    (he0 : s.env 0 = n) (he1 : s.env 1 = k)
    (hFresh0 : ¬ AllocUnder s.scope s.nextArr (s.arrEnv 0))
    (hCSR : CSRGraph G w s.mem (s.arrEnv 0) (s.arrEnv 1)) :
    let P := 2 ^ (4 * Nat.clog 2 k)
    ∃ s' W D R T,
      Eval .crew w aggregateSparsificationProg s s' W D R T ∧
      s'.scope = s.scope ∧ s.nextArr < s'.nextArr ∧
      s'.env 2 = P ∧ P ≤ 16 * k ^ 4 ∧
      s'.arrEnv 10 = s.arrEnv 0 ∧
      (∀ aid idx, ¬ AllocUnder s.scope s.nextArr aid → s'.mem aid idx = s.mem aid idx) ∧
      (∀ r ∈ [0, 1, 2, 3, 7, 15, 16],
        AllocUnder s.scope s.nextArr (s'.arrEnv r) ∧
        ¬ AllocUnder s'.scope s'.nextArr (s'.arrEnv r)) ∧
      Nonempty (OrderedSparsePartition G w s'.mem (s'.arrEnv 10) (s'.arrEnv 1) (s'.arrEnv 2)
        (s'.arrEnv 3) (s'.arrEnv 7) (s'.arrEnv 0) (s'.arrEnv 15) (s'.arrEnv 16) P k) ∧
      W ≤ 25000000 * (n + G.edgeFinset.card + k ^ 5 + 1) ∧
      D ≤ 70000 * (Nat.clog 2 k + 1) *
        ((Nat.clog 2 (n + 1) + 1) * (Nat.clog 2 (2 * G.edgeFinset.card + 1) + 1) +
          Nat.clog 2 k + 1) := by
  intro P
  set c := Nat.clog 2 k
  set t := 4 * c
  set m := G.edgeFinset.card
  set slots := P * (t + 1)
  have hPLe : P ≤ 16 * k ^ 4 := two_pow_four_clog_le hk
  have hClogLeK : c ≤ k :=
    (Nat.clog_le_iff_le_pow (by omega)).mpr (le_of_lt (Nat.lt_pow_self (by omega)))
  have hK4LeK5 : k ^ 4 ≤ k ^ 5 := Nat.pow_le_pow_right hk (by omega)
  have hKLeK5 : k ≤ k ^ 5 := by
    calc k = k ^ 1 := (pow_one k).symm
      _ ≤ k ^ 5 := Nat.pow_le_pow_right hk (by omega)
  have hSlotsLe : slots ≤ 80 * k ^ 5 := by
    have h1 : t + 1 ≤ 5 * k := by omega
    calc slots = P * (t + 1) := rfl
      _ ≤ (16 * k ^ 4) * (5 * k) := Nat.mul_le_mul hPLe h1
      _ = 80 * k ^ 5 := by ring
  have hBnd32 : 32 * (n + 2 * m + 2 ^ t * (t + 1) + 2) < 2 ^ w := by
    change 32 * (n + 2 * m + slots + 2) < 2 ^ w; omega
  -- Step 1: `aggInitProg`
  rcases eval_aggInitProg (w := w) (n := n) (k := k) (G := G) (s := s) hw hk hBnd32
      he0 he1 hFresh0 hCSR with
    ⟨s1, W1, D1, R1, T1, isoPoolEnd0, hE1, hs1Sc, hs1Nx, hs1E2, hs1E3, hs1E4, hs1E6, hs1E7,
      hs1A10, hs1Disj, hs1Fresh, hs1Alloc0, hs1Pres, hInv0, hIso0, hW1, hD1⟩
  -- Step 2: `forLoop 5 (.reg 4) aggLevelStepProg`
  let M_cap : ℕ → ℕ := fun j ↦ (5 ^ j * m) / 6 ^ j
  let Inv : ℕ → PRAMState → Prop := fun j st ↦
    j ≤ t ∧ st.scope = s.scope ∧ s1.nextArr ≤ st.nextArr ∧
    st.env 2 = 2 ^ j ∧ st.env 4 = t ∧ st.env 6 = t + 1 ∧ st.env 7 = P ∧
    st.arrEnv 10 = s.arrEnv 0 ∧
    (∀ a ∈ [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13],
      ∀ b ∈ [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13], a ≠ b → st.arrEnv a ≠ st.arrEnv b) ∧
    (∀ reg ∈ [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13],
      ¬ AllocUnder st.scope st.nextArr (st.arrEnv reg)) ∧
    (∀ reg ∈ [0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 13],
      AllocUnder s.scope s.nextArr (st.arrEnv reg)) ∧
    (∀ aid idx, ¬ AllocUnder s.scope s.nextArr aid → st.mem aid idx = s.mem aid idx) ∧
    ∃ (partOf : Fin n → Fin (2 ^ j)) (isoPoolEnd : ℕ),
      st.env 3 = isoPoolEnd ∧
      LevelPartitionInv G w st.mem (st.arrEnv 10) (st.arrEnv 1) (st.arrEnv 2) (st.arrEnv 3)
        (st.arrEnv 7) (st.arrEnv 0) (2 ^ j) partOf ∧
      IsoPoolInv st.mem (st.arrEnv 2) (st.arrEnv 3) (st.arrEnv 11) (st.arrEnv 12) (st.arrEnv 13)
        t j isoPoolEnd partOf ∧
      6 ^ j * (∑ p : Fin (2 ^ j), inducedEdgeCount G (partSet partOf p)) ≤ 5 ^ j * m
  have hInvInit : Inv 0 s1 := by
    refine ⟨Nat.zero_le t, hs1Sc, le_refl _, hs1E2, hs1E4, hs1E6, hs1E7, hs1A10,
      hs1Disj, hs1Fresh, hs1Alloc0, hs1Pres, fun _ ↦ ⟨0, by omega⟩, isoPoolEnd0, hs1E3, hInv0,
      hIso0, ?_⟩
    simp only [pow_zero, one_mul]
    have hEq0 :
        ∑ p : Fin (2 ^ 0),
          inducedEdgeCount G (partSet (fun _ : Fin n ↦ (⟨0, by omega⟩ : Fin (2 ^ 0))) p) =
        inducedEdgeCount G Finset.univ := by
      rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (2 ^ 0))
        (fun b _ hb ↦ absurd (Fin.ext (by omega)) hb) (fun h ↦ absurd (Finset.mem_univ _) h)]
      congr 1; ext v; simp [mem_partSet]
    rw [hEq0, inducedEdgeCount_univ G]
  let dStep : ℕ → ℕ := fun j ↦
    16000 * (Nat.clog 2 (n + 1) + 1) * (Nat.clog 2 (2 * m + 1) + 1) + 400 * (j + 2)
  have htLt : t < 2 ^ w := by
    have : t + 1 ≤ slots := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega)); omega
  rcases Eval.forLoop_of_inv (mode := .crew) (w := w) (var := 5) (countExpr := .reg 4)
      (body := aggLevelStepProg) (s := s1) (WExpr.fits_reg (by rw [hs1E4]; exact htLt))
      Inv (fun j ↦ 1170000 * (M_cap j + 2 ^ j + 1)) dStep (fun _ _ ↦ True) (fun _ _ ↦ True)
      hInvInit
      (fun j hj st hI ↦ by
        have hjt : j < t := by simpa [hs1E4] using hj
        rcases hI with ⟨_, hSc, hNx, hE2, hE4, hE6, hE7, hA10, hDisj, hFresh, hAlloc0, hPres,
          partOf, isoPoolEnd, hE3, hLvl, hIso, hDecay⟩
        let stIn : PRAMState := st.setReg 5 j
        have hStInEnv : ∀ r, r ≠ 5 → stIn.env r = st.env r := fun r hr ↦
          Function.update_of_ne hr _ _
        rcases eval_aggLevelStepProg (w := w) (n := n) (t := t) (j := j)
            (isoPoolEnd := isoPoolEnd) (G := G) (partOf := partOf) (s := stIn) hw hjt hBnd32
            (by rw [hStInEnv 2 (by omega), hE2]) (by rw [hStInEnv 3 (by omega), hE3])
            (by rw [hStInEnv 4 (by omega), hE4]) (by simp [stIn])
            (by rw [hStInEnv 6 (by omega), hE6]) (by rw [hStInEnv 7 (by omega), hE7])
            hDisj hFresh hLvl hIso with
          ⟨stOut, Wj, Dj, Rj, Tj, partOf', isoPoolEnd', hEj, hoSc, hoNx, hoE2, hoE3, hoE4, _,
            hoE6, hoE7, hoArrO, hoAu0, hoAu7, hoDisj, hoFresh, hoPres, hLvl', hIso',
            hDecayStep, hWj, hDj⟩
        have hScOut : stOut.scope = s.scope := hoSc.trans hSc
        have hNxOut : s1.nextArr ≤ stOut.nextArr := le_trans hNx (le_of_lt hoNx)
        have hMjLe : (∑ p : Fin (2 ^ j), inducedEdgeCount G (partSet partOf p)) ≤ M_cap j := by
          refine (Nat.le_div_iff_mul_le (Nat.pow_pos (a := 6) (n := j) (by omega))).mpr ?_
          rw [mul_comm]; exact hDecay
        have hDecay' : 6 ^ (j + 1) *
            (∑ q : Fin (2 ^ (j + 1)), inducedEdgeCount G (partSet partOf' q)) ≤
            5 ^ (j + 1) * m := by
          rw [show 6 ^ (j + 1) = 6 ^ j * 6 from pow_succ 6 j,
            show 5 ^ (j + 1) = 5 ^ j * 5 from pow_succ 5 j]
          calc (6 ^ j * 6) * (∑ q : Fin (2 ^ (j + 1)), inducedEdgeCount G (partSet partOf' q))
              = 6 ^ j * (6 * ∑ q : Fin (2 ^ (j + 1)), inducedEdgeCount G (partSet partOf' q)) := by
                ring
            _ ≤ 6 ^ j * (5 * ∑ p : Fin (2 ^ j), inducedEdgeCount G (partSet partOf p)) :=
                Nat.mul_le_mul_left _ hDecayStep
            _ = 5 * (6 ^ j * ∑ p : Fin (2 ^ j), inducedEdgeCount G (partSet partOf p)) := by ring
            _ ≤ 5 * (5 ^ j * m) := Nat.mul_le_mul_left 5 hDecay
            _ = 5 ^ j * 5 * m := by ring
        have hAlloc0' : ∀ reg ∈ [0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 13],
            AllocUnder s.scope s.nextArr (stOut.arrEnv reg) := fun reg hreg ↦ by
          have hLift : s.nextArr ≤ st.nextArr := le_trans (le_of_lt hs1Nx) hNx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
          rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact AllocUnder.mono hLift (hSc ▸ hoAu0)
          · rw [hoArrO 1 (by decide)]; exact hAlloc0 1 (by decide)
          · rw [hoArrO 2 (by decide)]; exact hAlloc0 2 (by decide)
          · rw [hoArrO 3 (by decide)]; exact hAlloc0 3 (by decide)
          · rw [hoArrO 4 (by decide)]; exact hAlloc0 4 (by decide)
          · rw [hoArrO 5 (by decide)]; exact hAlloc0 5 (by decide)
          · rw [hoArrO 6 (by decide)]; exact hAlloc0 6 (by decide)
          · exact AllocUnder.mono hLift (hSc ▸ hoAu7)
          · rw [hoArrO 11 (by decide)]; exact hAlloc0 11 (by decide)
          · rw [hoArrO 12 (by decide)]; exact hAlloc0 12 (by decide)
          · rw [hoArrO 13 (by decide)]; exact hAlloc0 13 (by decide)
        refine ⟨by omega, stOut, Wj, Dj, Rj, Tj, hEj, ?_, by omega, hDj,
          fun _ _ ↦ trivial, fun _ _ ↦ trivial⟩
        refine ⟨hjt, hScOut, hNxOut, hoE2, hoE4, hoE6, hoE7,
          (hoArrO 10 (by decide)).trans hA10, hoDisj, hoFresh, hAlloc0',
          fun aid idx hNA ↦ by
            have hNAst : ¬ AllocUnder st.scope st.nextArr aid := fun hA ↦
              hNA (AllocUnder.mono (le_trans (le_of_lt hs1Nx) hNx) (hSc ▸ hA))
            have hNeO : ∀ r ∈ [1, 2, 3, 4, 5, 6, 11, 12, 13], aid ≠ st.arrEnv r := fun r hr ↦
              AllocUnder.ne_of_not hNA (hAlloc0 r (by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
                rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp))
            exact (hoPres aid idx hNAst hNeO).trans (hPres aid idx hNA),
          partOf', isoPoolEnd', hoE3, hLvl', hIso', hDecay'⟩) with
    ⟨s2, W2, D2, R2, T2, hE2, hInv2, hW2, hD2, _, _⟩
  have hCnt2 : (WExpr.reg 4).eval w s1.mem s1.arrEnv s1.env = t := hs1E4
  rw [hCnt2] at hInv2 hW2 hD2
  rcases hInv2 with ⟨_, hs2Sc, hs2Nx, hs2E2, _, hs2E6, hs2E7, hs2A10, _, hs2Fresh, hs2Alloc0,
    hs2Pres, partOfF, isoPoolEndF, _, hLvlF, hIsoF, hDecayF⟩
  -- Step 3: `aggFlattenIsoProg`
  rcases eval_aggFlattenIsoProg (w := w) (n := n) (t := t) (isoPoolEnd := isoPoolEndF)
      (partOf := partOfF) (s := s2) hw (by omega) hs2E6 hs2E7
      (fun reg hreg ↦ hs2Fresh reg (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg ⊢
        rcases hreg with rfl | rfl | rfl <;> simp))
      hIsoF with
    ⟨s3, W3, D3, R3, T3, hE3, hs3Sc, hs3Nx, hs3Env, hs3Arr, hAu15, hAu16, hNA15, hNA16,
      hs3Pres, hIsoMono, hIsoEnd, hIsoNodup, hIsoMem, hIsoLt, hW3, hD3⟩
  -- Assemble `OrderedSparsePartition` at `s3`
  have hs3ArrKeep : ∀ r ∈ [0, 1, 2, 3, 7, 10], s3.arrEnv r = s2.arrEnv r := fun r hr ↦
    hs3Arr r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
      (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
      (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
  have hs3MemKeep : ∀ r ∈ [0, 1, 2, 3, 7, 10], ∀ idx,
      s3.mem (s2.arrEnv r) idx = s2.mem (s2.arrEnv r) idx := fun r hr idx ↦
    hs3Pres (s2.arrEnv r) idx (hs2Fresh r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp))
  have hSparseF : k * (∑ p : Fin P, inducedEdgeCount G (Finset.univ.filter fun v ↦ partOfF v = p)) ≤
      G.edgeFinset.card := by
    have hEq : ∑ p : Fin P, inducedEdgeCount G (Finset.univ.filter fun v ↦ partOfF v = p) =
        ∑ p : Fin P, inducedEdgeCount G (partSet partOfF p) :=
      Finset.sum_congr rfl fun p _ ↦ by congr 1; ext v; simp [mem_partSet]
    rw [hEq]; exact five_sixths_pow_four_mul_clog hDecayF
  have hOSP : OrderedSparsePartition G w s3.mem (s3.arrEnv 10) (s3.arrEnv 1) (s3.arrEnv 2)
      (s3.arrEnv 3) (s3.arrEnv 7) (s3.arrEnv 0) (s3.arrEnv 15) (s3.arrEnv 16) P k := by
    rw [hs3ArrKeep 10 (by decide), hs3ArrKeep 1 (by decide), hs3ArrKeep 2 (by decide),
      hs3ArrKeep 3 (by decide), hs3ArrKeep 7 (by decide), hs3ArrKeep 0 (by decide)]
    have hM10 := hs3MemKeep 10 (by decide); have hM1 := hs3MemKeep 1 (by decide)
    have hM2 := hs3MemKeep 2 (by decide); have hM3 := hs3MemKeep 3 (by decide)
    have hM7 := hs3MemKeep 7 (by decide); have hM0 := hs3MemKeep 0 (by decide)
    refine ⟨partOfF,
      ⟨by rw [hM10]; exact hLvlF.csr.off_zero,
       fun v ↦ by rw [hM10, hM10]; exact hLvlF.csr.off_succ v,
       by rw [hM10]; exact hLvlF.csr.total_lt, hLvlF.csr.n_lt,
       fun v j h1 h2 ↦ by rw [hM10] at h1 h2; rw [hM1]; exact hLvlF.csr.adj_mem v j h1 h2,
       fun v j₁ j₂ h1 h2 h3 h4 hEq ↦ by
         rw [hM10] at h1 h2 h3 h4; rw [hM1, hM1] at hEq
         exact hLvlF.csr.adj_nodup v j₁ j₂ h1 h2 h3 h4 hEq⟩,
      fun v ↦ by rw [hM10, hM10, hM2, hM3]; exact hLvlF.del_bounds v,
      fun v j h1 h2 ↦ by
        rw [hM10] at h1; rw [hM2] at h2; rw [hM1]; exact hLvlF.left_ordered v j h1 h2,
      fun v j h1 h2 ↦ by
        rw [hM2] at h1; rw [hM3] at h2; rw [hM1]; exact hLvlF.internal_ordered v j h1 h2,
      fun v j h1 h2 ↦ by
        rw [hM3] at h1; rw [hM10] at h2; rw [hM1]; exact hLvlF.right_ordered v j h1 h2,
      fun p hp ↦ by rw [hM7, hM7]; exact hLvlF.act_off_mono p hp,
      by rw [hM7]; exact hLvlF.act_off_end,
      fun p i₁ i₂ h1 h2 h3 h4 hEq ↦ by
        rw [hM7] at h1 h2 h3 h4; rw [hM0, hM0] at hEq
        exact hLvlF.act_nodup p i₁ i₂ h1 h2 h3 h4 hEq,
      fun p v ↦ by
        simp only [hM7, hM0, hM2, hM3]; exact hLvlF.act_mem p v,
      fun p i h1 h2 ↦ by rw [hM7] at h1 h2; rw [hM0]; exact hLvlF.act_lt p i h1 h2,
      hIsoMono, hIsoEnd, hIsoNodup,
      fun p v ↦ by simp only [hM2, hM3]; exact hIsoMem p v,
      hIsoLt, hSparseF⟩
  -- Total work bound via geometric series
  have hSumCap : ∑ j ∈ Finset.range t, M_cap j ≤ 6 * m :=
    geometric_five_sixths_sum_le fun j _ ↦ Nat.mul_div_le (5 ^ j * m) (6 ^ j)
  have hSumW2 : ∑ j ∈ Finset.range t, 1170000 * (M_cap j + 2 ^ j + 1) ≤
      1170000 * (6 * m + P + t) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    have hPowSum : ∑ j ∈ Finset.range t, 2 ^ j + 1 = P := sum_pow_two_range t
    exact Nat.mul_le_mul_left 1170000 (by omega)
  -- Total depth bound
  set L := (Nat.clog 2 (n + 1) + 1) * (Nat.clog 2 (2 * m + 1) + 1)
  have hLPos : 1 ≤ L := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hClogNLe : Nat.clog 2 n + 1 ≤ L :=
    le_trans (Nat.add_le_add_right (Nat.clog_mono_right 2 (Nat.le_succ n)) 1)
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have hSumD2 : ∑ j ∈ Finset.range t, dStep j ≤ t * (16000 * L + 400 * (t + 2)) := by
    calc ∑ j ∈ Finset.range t, dStep j
        ≤ ∑ _j ∈ Finset.range t, (16000 * L + 400 * (t + 2)) :=
          Finset.sum_le_sum fun j hj ↦ by
            have hjt := Finset.mem_range.mp hj
            dsimp only [dStep, L]
            rw [Nat.mul_assoc]; omega
      _ = t * (16000 * L + 400 * (t + 2)) := by simp
  have hDTotal : D1 + D2 + D3 ≤ 70000 * (c + 1) * (L + c + 1) := by
    have hD2' : D2 ≤ 2 + t * (16000 * L + 400 * (t + 2)) := by
      simp at hD2; omega
    have hTBound : t * (16000 * L + 400 * (t + 2)) ≤ 64000 * (c + 1) * (L + c + 1) := by
      have h1 : 16000 * L + 400 * (t + 2) ≤ 16000 * (L + c + 1) := by omega
      have h2 : t * (16000 * L + 400 * (t + 2)) ≤ (4 * (c + 1)) * (16000 * (L + c + 1)) :=
        Nat.mul_le_mul (by omega) h1
      have h3 : (4 * (c + 1)) * (16000 * (L + c + 1)) = 64000 * (c + 1) * (L + c + 1) := by ring
      omega
    have hRem : D1 + 2 + D3 ≤ 6000 * (c + 1) * (L + c + 1) := by
      have h1 : D1 + 2 + D3 ≤ 3000 * (L + c + 1) := by omega
      have h2 : 3000 * (L + c + 1) ≤ 6000 * (c + 1) * (L + c + 1) := by
        calc 3000 * (L + c + 1)
            = 1 * (3000 * (L + c + 1)) := (one_mul _).symm
          _ ≤ (2 * (c + 1)) * (3000 * (L + c + 1)) := Nat.mul_le_mul_right _ (by omega)
          _ = 6000 * (c + 1) * (L + c + 1) := by ring
      exact le_trans h1 h2
    have hEq : 64000 * (c + 1) * (L + c + 1) + 6000 * (c + 1) * (L + c + 1) =
        70000 * (c + 1) * (L + c + 1) := by ring
    omega
  refine ⟨s3, _, _, _, _, Eval.seq hE1 (Eval.seq hE2 hE3),
    hs3Sc.trans hs2Sc, lt_trans (lt_of_lt_of_le hs1Nx hs2Nx) hs3Nx,
    by rw [hs3Env 2 (by omega) (by omega), hs2E2], hPLe,
    (hs3ArrKeep 10 (by decide)).trans hs2A10,
    fun aid idx hNA ↦
      (hs3Pres aid idx (fun hA ↦ hNA (AllocUnder.mono (le_trans (le_of_lt hs1Nx) hs2Nx)
        (hs2Sc ▸ hA)))).trans (hs2Pres aid idx hNA),
    fun r hr ↦ by
      have hLift2 : s.nextArr ≤ s2.nextArr := le_trans (le_of_lt hs1Nx) hs2Nx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hs3ArrKeep 0 (by decide)]
        exact ⟨hs2Alloc0 0 (by decide),
          fun hA ↦ hs2Fresh 0 (by decide) (AllocUnder.mono (le_of_lt hs3Nx) (hs3Sc ▸ hA))⟩
      · rw [hs3ArrKeep 1 (by decide)]
        exact ⟨hs2Alloc0 1 (by decide),
          fun hA ↦ hs2Fresh 1 (by decide) (AllocUnder.mono (le_of_lt hs3Nx) (hs3Sc ▸ hA))⟩
      · rw [hs3ArrKeep 2 (by decide)]
        exact ⟨hs2Alloc0 2 (by decide),
          fun hA ↦ hs2Fresh 2 (by decide) (AllocUnder.mono (le_of_lt hs3Nx) (hs3Sc ▸ hA))⟩
      · rw [hs3ArrKeep 3 (by decide)]
        exact ⟨hs2Alloc0 3 (by decide),
          fun hA ↦ hs2Fresh 3 (by decide) (AllocUnder.mono (le_of_lt hs3Nx) (hs3Sc ▸ hA))⟩
      · rw [hs3ArrKeep 7 (by decide)]
        exact ⟨hs2Alloc0 7 (by decide),
          fun hA ↦ hs2Fresh 7 (by decide) (AllocUnder.mono (le_of_lt hs3Nx) (hs3Sc ▸ hA))⟩
      · exact ⟨AllocUnder.mono hLift2 (hs2Sc ▸ hAu15), hNA15⟩
      · exact ⟨AllocUnder.mono hLift2 (hs2Sc ▸ hAu16), hNA16⟩,
    ⟨hOSP⟩,
    by
      simp only [WExpr.cost_reg] at hW2
      have hW1' : W1 ≤ 1000 * (n + m + slots + 1) := hW1
      have hW3' : W3 ≤ 500 * (slots + n + 1) := hW3
      have hW2' : W2 ≤ 1170000 * (6 * m + 16 * k ^ 4 + 4 * k) + 10 := by omega
      omega,
    by omega⟩

end Papers.arxiv_2608_08296
