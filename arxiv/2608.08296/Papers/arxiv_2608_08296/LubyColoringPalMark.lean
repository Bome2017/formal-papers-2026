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

public import Papers.arxiv_2608_08296.LubyColoringMath
public import Papers.arxiv_2608_08296.LubyColoringExtract
public import Papers.arxiv_2608_08296.ColeSort
import Papers.arxiv_2608_08296.LubyColoringStep
import Mathlib.Tactic.Ring

/-!
# Strict-CREW Palette Deletion Marking for Luby Coloring Compaction

This module builds and verifies `lubyPalMarkProg`: a strict CREW PRAM program that locates, for
every surviving vertex `v` (`drop[v] = 1`) and every kept neighbor `u` (`drop[u] = 0`), the index
of `col[u]` in `v`'s sorted palette slice via parallel binary search (`lubyPalHitProg`), sorts and
deduplicates the hit indices via Cole's CREW merge sort (`coleMergeSortProg`), and marks deleted
palette positions in `delMark[0..totalPal)` using injective CREW writes.

## Main definitions

- `lubyPalHitProg`: parallel binary search computing hit palette index per directed CSR edge.
- `lubyPalMarkProg`: strict CREW PRAM program producing the 0/1 deletion mask `delMark`.

## Main results

- `eval_lubyPalHitProg`: exact binary search specification for `lubyPalHitProg`.
- `eval_lubyPalMarkProg`: exact CREW PRAM specification of `lubyPalMarkProg`.
-/

public section

namespace Papers.arxiv_2608_08296

/-! ### Phase 1: Parallel Binary Search for Deleted Palette Entries -/

/-- Parallel CREW binary search computing for each directed CSR edge `e < 2 * m_r` the exact
palette index `hitIdx[e] < totalPal` where `col[adjData[e]]` appears in `owner[e]`'s sorted
palette (when `drop[owner[e]] = 1 ∧ drop[adjData[e]] = 0`), or sentinel `totalPal` otherwise.
Inputs: `env 0 = n_r`, `arr 0 = adjOff`, `arr 1 = adjData`, `arr 2 = palOff`, `arr 3 = palData`,
`arr 4 = col`, `arr 5 = drop`, `arr 6 = owner`.
Outputs: `env 0 = 2 * m_r`, `env 1 = totalPal`, fresh `arr 0 = hitIdx`. -/
def lubyPalHitProg : PRAMProg :=
  .seq (.setReg 2 (.load 0 (.reg 0))) <|
  .seq (.setReg 3 (.load 2 (.reg 0))) <|
  .seq (.call [.add (.reg 0) (.const 2)] [] [4, 5] [] ceilLog2Prog) <|
  .seq (.allocFill 7 15 (.reg 2) (.load 2 (.load 6 (.reg 15)))) <|
  .seq (.allocFill 8 15 (.reg 2) (.load 2 (.add (.load 6 (.reg 15)) (.const 1)))) <|
  .seq (.forLoop 10 (.reg 4)
    (.seq (.allocFill 9 15 (.reg 2)
        (.div (.add (.load 7 (.reg 15)) (.load 8 (.reg 15))) (.const 2))) <|
     .seq (.allocFill 10 15 (.reg 2)
        (.ite (.lt (.load 7 (.reg 15)) (.load 8 (.reg 15)))
          (.ite (.lt (.load 3 (.load 9 (.reg 15))) (.load 4 (.load 1 (.reg 15))))
            (.add (.load 9 (.reg 15)) (.const 1))
            (.load 7 (.reg 15)))
          (.load 7 (.reg 15)))) <|
     .seq (.allocFill 11 15 (.reg 2)
        (.ite (.lt (.load 7 (.reg 15)) (.load 8 (.reg 15)))
          (.ite (.lt (.load 3 (.load 9 (.reg 15))) (.load 4 (.load 1 (.reg 15))))
            (.load 8 (.reg 15))
            (.load 9 (.reg 15)))
          (.load 8 (.reg 15)))) <|
     .seq (.copyArrReg 7 10) <|
     .copyArrReg 8 11)) <|
  .seq (.allocFill 12 15 (.reg 2)
    (.ite (.load 5 (.load 6 (.reg 15)))
      (.ite (.load 5 (.load 1 (.reg 15)))
        (.reg 3)
        (.ite (.lt (.load 7 (.reg 15)) (.load 2 (.add (.load 6 (.reg 15)) (.const 1))))
          (.ite (.eq (.load 3 (.load 7 (.reg 15))) (.load 4 (.load 1 (.reg 15))))
            (.load 7 (.reg 15))
            (.reg 3))
          (.reg 3)))
      (.reg 3))) <|
  .seq (.copyArrReg 0 12) <|
  .seq (.setReg 0 (.reg 2)) <|
  .setReg 1 (.reg 3)

/-- Exact CREW PRAM specification of `lubyPalHitProg`. -/
theorem eval_lubyPalHitProg {w n_r colorBound : ℕ} {H : SimpleGraph (Fin n_r)} [DecidableRel H.Adj]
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
    (hOwn : ∀ v : Fin n_r, ∀ j, s.mem (s.arrEnv 0) v.1 ≤ j → j < s.mem (s.arrEnv 0) (v.1 + 1) →
      s.mem (s.arrEnv 6) j = v.1) :
    let m_r := H.edgeFinset.card
    let totalPal := n_r + 2 * m_r
    ∃ s' W D R T,
      Eval .crew w lubyPalHitProg s s' W D R T ∧
      s'.scope = s.scope ∧ s.nextArr < s'.nextArr ∧
      s'.env 0 = 2 * m_r ∧ s'.env 1 = totalPal ∧
      AllocUnder s.scope s.nextArr (s'.arrEnv 0) ∧
      (∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s'.mem aid j = s.mem aid j) ∧
      (∀ e < 2 * m_r, s'.mem (s'.arrEnv 0) e ≤ totalPal) ∧
      (∀ e < 2 * m_r, ∀ i < totalPal,
        s'.mem (s'.arrEnv 0) e = i ↔
          s.mem (s.arrEnv 5) (s.mem (s.arrEnv 6) e) = 1 ∧
          s.mem (s.arrEnv 5) (s.mem (s.arrEnv 1) e) = 0 ∧
          s.mem (s.arrEnv 2) (s.mem (s.arrEnv 6) e) ≤ i ∧
          i < s.mem (s.arrEnv 2) (s.mem (s.arrEnv 6) e + 1) ∧
          s.mem (s.arrEnv 3) i = s.mem (s.arrEnv 4) (s.mem (s.arrEnv 1) e)) ∧
      W ≤ 140 * (Nat.clog 2 (n_r + 2) + 1) * (2 * m_r + 2) ∧
      D ≤ 100 * (Nat.clog 2 (n_r + 2) + 1) := by
  intro m_r totalPal
  have hEndCSR : s.mem (s.arrEnv 0) n_r = 2 * m_r := hCSR.off_end_eq_two_mul_edges
  have hEndPal : s.mem (s.arrEnv 2) n_r = totalPal := hPal.off_end
  have hOwnV : ∀ e (he : e < 2 * m_r),
      ∃ v : Fin n_r, s.mem (s.arrEnv 6) e = v.1 ∧
        s.mem (s.arrEnv 1) e < n_r ∧ H.Adj v ⟨s.mem (s.arrEnv 1) e, by
          rcases (hCSR.existsUnique_owner (hEndCSR.symm ▸ he)).exists with ⟨u, h1, h2⟩
          exact (hCSR.adj_mem u e h1 h2).1⟩ := fun e he ↦ by
    rcases (hCSR.existsUnique_owner (hEndCSR.symm ▸ he)).exists with ⟨v, h1, h2⟩
    exact ⟨v, hOwn v e h1 h2, (hCSR.adj_mem v e h1 h2).1, (hCSR.adj_mem v e h1 h2).2⟩
  have hOwnLt : ∀ e < 2 * m_r, s.mem (s.arrEnv 6) e < n_r := fun e he ↦ by
    rcases hOwnV e he with ⟨v, hv, _, _⟩; rw [hv]; exact v.isLt
  have hAdjLt : ∀ e < 2 * m_r, s.mem (s.arrEnv 1) e < n_r := fun e he ↦ by
    rcases hOwnV e he with ⟨_, _, ha, _⟩; exact ha
  let steps := Nat.clog 2 (n_r + 2)
  have hStepsPow : n_r + 2 ≤ 2 ^ steps := Nat.le_pow_clog (by omega) (n_r + 2)
  have hStepsLe : steps ≤ n_r + 2 :=
    (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).mpr (le_of_lt Nat.lt_two_pow_self)
  -- Steps 1–2: `reg 2 := 2 * m_r`, `reg 3 := totalPal`
  let s1 := s.setReg 2 (2 * m_r)
  have hE1 : Eval .crew w (.setReg 2 (.load 0 (.reg 0))) s s1 2 2 _ _ :=
    Eval.setReg_eq
      (WExpr.fits_load (WExpr.fits_reg (by rw [he0]; omega))
        (by rw [WExpr.eval_reg, he0, hEndCSR]; omega))
      (by simp [he0, hEndCSR]) (by funext q; rfl)
  let s2 := s1.setReg 3 totalPal
  have hE2 : Eval .crew w (.setReg 3 (.load 2 (.reg 0))) s1 s2 2 2 _ _ :=
    Eval.setReg_eq
      (WExpr.fits_load (WExpr.fits_reg (by simp [s1, he0]; omega))
        (by simp [s1, he0, hEndPal]; omega))
      (by simp [s1, he0, hEndPal]) (by funext q; rfl)
  -- Step 3: `call ceilLog2Prog` on `n_r + 2` → `reg 4 = steps`
  let sc3 : PRAMState :=
    { mem := s2.mem
      env := fun i ↦ ([WExpr.add (.reg 0) (.const 2)].map
        (WExpr.eval w s2.mem s2.arrEnv s2.env)).getD i 0
      arrEnv := fun i ↦ s2.arrEnv (([] : List ℕ).getD i 0)
      scope := s2.nextArr :: s2.scope
      nextArr := 0 }
  have hsc3_0 : sc3.env 0 = n_r + 2 := by
    simp [sc3, s2, s1, he0]
  rcases eval_ceilLog2Prog (mode := .crew) (w := w) (s := sc3) (by omega)
      (by rw [hsc3_0]; omega) with
    ⟨sb3, W3, D3, _, _, hEb3, hM3, _, _, _, hStEq, _, hW3, hD3, _, _⟩
  rw [hsc3_0] at hStEq hW3 hD3
  have hCall3 := Eval.call (mode := .crew) (w := w) (argExprs := [.add (.reg 0) (.const 2)])
    (arrArgs := []) (retRegs := [4, 5]) (retArrs := []) (body := ceilLog2Prog) (s := s2)
    (fun e he ↦ by
      simp only [List.mem_singleton] at he; subst he
      exact WExpr.fits_add (WExpr.fits_reg (by simp [s2, s1, he0]; omega))
        (WExpr.fits_const (c := 2) (by omega))
        (by simp [s2, s1, he0]; omega)) hEb3
  set s3 : PRAMState :=
    { s2 with
      mem := sb3.mem
      env := writeRegs s2.env [4, 5] ((List.range 2).map sb3.env)
      arrEnv := writeRegs s2.arrEnv [] ((List.range 0).map sb3.arrEnv)
      nextArr := s2.nextArr + 1 }
  have hs3Mem : s3.mem = s.mem := hM3
  have hs3Arr : s3.arrEnv = s.arrEnv := rfl
  have hs3E : s3.env 2 = 2 * m_r ∧ s3.env 3 = totalPal ∧ s3.env 4 = steps := by
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [s3, List.range_succ, s2, s1, hStEq, steps]
  -- Steps 4–5: `allocFill 7` (`lo`) and `allocFill 8` (`hi`) of length `2 * m_r`
  rcases allocFill_step (mode := .crew) (w := w) (arrReg := 7) (var := 15)
      (countExpr := .reg 2) (valExpr := .load 2 (.load 6 (.reg 15))) (s := s3)
      (WExpr.fits_reg (by rw [hs3E.1]; omega))
      (fun e he ↦ by
        have hem : e < 2 * m_r := by simpa [hs3E.1] using he
        have ho := hOwnLt e hem
        have hPl := hPal.off_mono (le_of_lt ho) (le_refl n_r)
        exact ⟨by omega, WExpr.fits_load
          (WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by simp only [WExpr.eval_reg, Function.update_self, hs3Mem, hs3Arr]; omega))
          (by simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self, hs3Mem,
              hs3Arr]; omega)⟩) with
    ⟨s4, hE4, hs4Sc, hs4Nx, hs4A7, hs4AOth, hs4E, hs4W, hs4O, _, _⟩
  have hs4Pres0 : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s4.mem aid j = s.mem aid j :=
    fun aid j hNA ↦
      (hs4O aid j (AllocUnder.ne_of_not hNA
        (AllocUnder.mono (by change s.nextArr ≤ s.nextArr + 1; omega)
          (AllocUnder.self _ _)))).trans (congrFun (congrFun hs3Mem aid) j)
  rcases allocFill_step (mode := .crew) (w := w) (arrReg := 8) (var := 15)
      (countExpr := .reg 2) (valExpr := .load 2 (.add (.load 6 (.reg 15)) (.const 1))) (s := s4)
      (WExpr.fits_reg (by rw [hs4E, hs3E.1]; omega))
      (fun e he ↦ by
        have hem : e < 2 * m_r := by simpa [hs4E, hs3E.1] using he
        have ho := hOwnLt e hem
        have hPl : s.mem (s.arrEnv 2) (s.mem (s.arrEnv 6) e + 1) ≤ totalPal :=
          hEndPal ▸ hPal.off_mono (Nat.succ_le_of_lt ho) (le_refl n_r)
        have hL6 : (WExpr.load 6 (.reg 15)).Fits w s4.mem s4.arrEnv (Function.update s4.env 15 e) :=
          WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by simp only [WExpr.eval_reg, Function.update_self, hs4AOth 6 (by omega), hs3Arr,
                hs4Pres0 _ e (hFresh 6 (by decide))]; omega)
        exact ⟨by omega, WExpr.fits_load
          (WExpr.fits_add hL6 (WExpr.fits_const (c := 1) (by omega))
            (by simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_load, Function.update_self,
                hs4AOth 6 (by omega), hs3Arr, hs4Pres0 _ e (hFresh 6 (by decide))]; omega))
          (by simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop,
              WordBinOp.eval_add, Function.update_self, hs4AOth 2 (by omega), hs4AOth 6 (by omega),
              hs3Arr, hs4Pres0 _ _ (hFresh 2 (by decide)),
              hs4Pres0 _ _ (hFresh 6 (by decide))]; omega)⟩) with
    ⟨s5, hE5, hs5Sc, hs5Nx, hs5A8, hs5AOth, hs5E, hs5W, hs5O, _, _⟩
  have hs3Nx : s3.nextArr = s.nextArr + 1 := rfl
  have hs5Sc' : s5.scope = s.scope := hs5Sc.trans hs4Sc
  have hs5Nx' : s5.nextArr = s.nextArr + 3 := by omega
  have hs5Pres0 : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s5.mem aid j = s.mem aid j :=
    fun aid j hNA ↦
      (hs5O aid j (AllocUnder.ne_of_not hNA (by
        rw [hs4Sc]; exact AllocUnder.mono (by omega)
          (AllocUnder.self _ _)))).trans (hs4Pres0 aid j hNA)
  -- Step 6: `forLoop 10 (.reg 4)` performing `steps` binary search iterations
  let lo0F : ℕ → ℕ := fun e ↦ s.mem (s.arrEnv 2) (s.mem (s.arrEnv 6) e)
  let hi0F : ℕ → ℕ := fun e ↦ s.mem (s.arrEnv 2) (s.mem (s.arrEnv 6) e + 1)
  let tgtF : ℕ → ℕ := fun e ↦ s.mem (s.arrEnv 4) (s.mem (s.arrEnv 1) e)
  let Inv : ℕ → PRAMState → Prop := fun j st ↦
    j ≤ steps ∧ st.scope = s.scope ∧ s.nextArr + 3 ≤ st.nextArr ∧
    st.env 2 = 2 * m_r ∧ st.env 3 = totalPal ∧ st.env 4 = steps ∧
    (∀ r ∈ [0, 1, 2, 3, 4, 5, 6], st.arrEnv r = s.arrEnv r) ∧
    (∀ aid idx, ¬ AllocUnder s.scope s.nextArr aid → st.mem aid idx = s.mem aid idx) ∧
    ¬ AllocUnder st.scope st.nextArr (st.arrEnv 7) ∧
    ¬ AllocUnder st.scope st.nextArr (st.arrEnv 8) ∧
    (∀ e < 2 * m_r,
      let lo := st.mem (st.arrEnv 7) e
      let hi := st.mem (st.arrEnv 8) e
      lo0F e ≤ lo ∧ lo ≤ hi ∧ hi ≤ hi0F e ∧ hi - lo < 2 ^ (steps - j) ∧
      (∀ i, lo0F e ≤ i → i < lo → s.mem (s.arrEnv 3) i < tgtF e) ∧
      (∀ i, hi ≤ i → i < hi0F e → tgtF e ≤ s.mem (s.arrEnv 3) i))
  have hInv0 : Inv 0 s5 := by
    refine ⟨Nat.zero_le _, hs5Sc', by omega,
      by rw [hs5E, hs4E]; exact hs3E.1, by rw [hs5E, hs4E]; exact hs3E.2.1,
      by rw [hs5E, hs4E]; exact hs3E.2.2,
      fun r hr ↦ by
        have hne7 : r ≠ 7 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
        have hne8 : r ≠ 8 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
        rw [hs5AOth r hne8, hs4AOth r hne7, hs3Arr],
      hs5Pres0,
      by rw [hs5AOth 7 (by omega), hs4A7, hs5Sc', hs5Nx']
         exact not_allocUnder_cons_of_lt (by change s.nextArr + 1 < _; omega),
      by rw [hs5A8, hs4Sc, hs5Sc', hs5Nx']
         exact not_allocUnder_cons_of_lt (by omega),
      fun e he ↦ by
        have hLo5 : s5.mem (s5.arrEnv 7) e = lo0F e := by
          rw [hs5AOth 7 (by omega), hs5O _ e (by
            rw [hs4A7, hs4Sc]; exact AllocUnder.ne_of_not
              (not_allocUnder_cons_of_lt (by change s.nextArr + 1 < s4.nextArr; omega))
              (AllocUnder.self _ _)),
            hs4A7, hs4W e (by simpa [hs3E.1] using he)]
          simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self, hs3Mem, hs3Arr, lo0F]
        have hHi5 : s5.mem (s5.arrEnv 8) e = hi0F e := by
          rw [hs5A8, hs5W e (by simpa [hs4E, hs3E.1] using he)]
          simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop,
              WordBinOp.eval_add, Function.update_self, hs4AOth 2 (by omega), hs4AOth 6 (by omega),
              hs3Arr, hs4Pres0 _ _ (hFresh 2 (by decide)), hs4Pres0 _ _ (hFresh 6 (by decide)),
              hi0F]
        have ho := hOwnLt e he
        have hSucc := hPal.off_succ ⟨s.mem (s.arrEnv 6) e, ho⟩; dsimp only at hSucc
        have hDegLt : H.degree ⟨s.mem (s.arrEnv 6) e, ho⟩ < n_r := by
          have := H.degree_lt_card_verts ⟨s.mem (s.arrEnv 6) e, ho⟩
          simpa using this
        refine ⟨by rw [hLo5], by rw [hLo5, hHi5]; dsimp only [lo0F, hi0F]; omega, by rw [hHi5],
          by rw [Nat.sub_zero, hLo5, hHi5]; dsimp only [lo0F, hi0F]; omega,
          fun i h1 h2 ↦ by rw [hLo5] at h2; omega,
          fun i h1 h2 ↦ by rw [hHi5] at h1; omega⟩⟩
  let body :=
    PRAMProg.seq (.allocFill 9 15 (.reg 2)
        (.div (.add (.load 7 (.reg 15)) (.load 8 (.reg 15))) (.const 2))) <|
    .seq (.allocFill 10 15 (.reg 2)
        (.ite (.lt (.load 7 (.reg 15)) (.load 8 (.reg 15)))
          (.ite (.lt (.load 3 (.load 9 (.reg 15))) (.load 4 (.load 1 (.reg 15))))
            (.add (.load 9 (.reg 15)) (.const 1))
            (.load 7 (.reg 15)))
          (.load 7 (.reg 15)))) <|
    .seq (.allocFill 11 15 (.reg 2)
        (.ite (.lt (.load 7 (.reg 15)) (.load 8 (.reg 15)))
          (.ite (.lt (.load 3 (.load 9 (.reg 15))) (.load 4 (.load 1 (.reg 15))))
            (.load 8 (.reg 15))
            (.load 9 (.reg 15)))
          (.load 8 (.reg 15)))) <|
    .seq (.copyArrReg 7 10) <|
    .copyArrReg 8 11
  rcases Eval.forLoop_of_inv (mode := .crew) (w := w) (var := 10) (countExpr := .reg 4)
      (body := body) (s := s5) (WExpr.fits_reg (by rw [hs5E, hs4E, hs3E.2.2]; omega))
      Inv (fun _ ↦ 60 * (2 * m_r + 2)) (fun _ ↦ 60) (fun _ _ ↦ True) (fun _ _ ↦ True) hInv0
      (fun j hj st hI ↦ by
        have hjs : j < steps := by simpa [hs5E, hs4E, hs3E.2.2] using hj
        rcases hI with ⟨_, hSc, hNx, hE2, hE3, hE4, hA06, hPres0, hNA7, hNA8, hBS⟩
        have h06M : ∀ r ∈ [0, 1, 2, 3, 4, 5, 6], ∀ idx,
            st.mem (st.arrEnv r) idx = s.mem (s.arrEnv r) idx := fun r hr idx ↦ by
          rw [hA06 r hr]; exact hPres0 _ idx (hFresh r hr)
        let st0 := st.setReg 10 j
        have hst0E2 : st0.env 2 = 2 * m_r := by simp [st0, hE2]
        -- Step 6a: `allocFill 9` for `mid[e] := (lo[e] + hi[e]) / 2`
        rcases allocFill_step (mode := .crew) (w := w) (arrReg := 9) (var := 15)
            (countExpr := .reg 2)
            (valExpr := .div (.add (.load 7 (.reg 15)) (.load 8 (.reg 15))) (.const 2)) (s := st0)
            (WExpr.fits_reg (by rw [hst0E2]; omega))
            (fun e he ↦ by
              have hem : e < 2 * m_r := by simpa [hst0E2] using he
              have hb := hBS e hem
              have hHiLe : hi0F e ≤ totalPal :=
                hEndPal ▸ hPal.off_mono (Nat.succ_le_of_lt (hOwnLt e hem)) (le_refl n_r)
              refine ⟨by omega, WExpr.fits_div
                (WExpr.fits_add
                  (WExpr.fits_load (WExpr.fits_reg (by simp; omega))
                    (by simp only [WExpr.eval_reg,
                        Function.update_self]; change st.mem (st.arrEnv 7) e < _
                        omega))
                  (WExpr.fits_load (WExpr.fits_reg (by simp; omega))
                    (by simp only [WExpr.eval_reg,
                        Function.update_self]; change st.mem (st.arrEnv 8) e < _
                        omega))
                  (by simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self]
                      change st.mem (st.arrEnv 7) e + st.mem (st.arrEnv 8) e < 2 ^ w; omega))
                (WExpr.fits_const (c := 2) (by omega)) (by simp)⟩) with
          ⟨st1, hEb1, hst1Sc, hst1Nx, hst1A9, hst1AOth, hst1E, hst1W, hst1O, _, _⟩
        simp only [st0, PRAMState.setReg_mem, PRAMState.setReg_env, PRAMState.setReg_arrEnv,
            PRAMState.setReg_scope,
            PRAMState.setReg_nextArr] at hst1Sc hst1Nx hst1A9 hst1AOth hst1W hst1O
        have hst1Pres : ∀ aid idx, ¬ AllocUnder st.scope st.nextArr aid →
            st1.mem aid idx = st.mem aid idx := fun aid idx hNA ↦
          hst1O aid idx (AllocUnder.ne_of_not hNA (AllocUnder.self _ _))
        have hst1M7 : ∀ e, st1.mem (st1.arrEnv 7) e = st.mem (st.arrEnv 7) e := fun e ↦ by
          rw [hst1AOth 7 (by omega)]; exact hst1Pres _ e hNA7
        have hst1M8 : ∀ e, st1.mem (st1.arrEnv 8) e = st.mem (st.arrEnv 8) e := fun e ↦ by
          rw [hst1AOth 8 (by omega)]; exact hst1Pres _ e hNA8
        have hst1M06 : ∀ r ∈ [0, 1, 2, 3, 4, 5, 6], ∀ idx,
            st1.mem (st1.arrEnv r) idx = s.mem (s.arrEnv r) idx := fun r hr idx ↦ by
          have hne9 : r ≠ 9 := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
          rw [hst1AOth r hne9, hst1Pres _ idx (by
            rw [hA06 r hr, hSc]; exact fun hA ↦ hFresh r hr (AllocUnder.mono (by omega) hA))]
          exact h06M r hr idx
        have hst1Mid : ∀ e < 2 * m_r,
            st1.mem (st1.arrEnv 9) e = (st.mem (st.arrEnv 7) e + st.mem (st.arrEnv 8) e) / 2 :=
          fun e he ↦ by
            rw [hst1A9, hst1W e (by simpa [hE2] using he)]
            simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop,
                WordBinOp.eval_div, WordBinOp.eval_add, Function.update_self]
        -- Common fitting check for `palData[mid[e]] < col[adjData[e]]` on `st1` and `st2`
        have hCmpFit : ∀ (sa : PRAMState),
            sa.env = st0.env →
            (∀ e, sa.mem (sa.arrEnv 7) e = st.mem (st.arrEnv 7) e) →
            (∀ e, sa.mem (sa.arrEnv 8) e = st.mem (st.arrEnv 8) e) →
            (∀ e < 2 * m_r, sa.mem (sa.arrEnv 9) e =
              (st.mem (st.arrEnv 7) e + st.mem (st.arrEnv 8) e) / 2) →
            (∀ r ∈ [1, 3, 4], ∀ idx, sa.mem (sa.arrEnv r) idx = s.mem (s.arrEnv r) idx) →
            ∀ e < 2 * m_r,
              (WExpr.lt (.load 7 (.reg 15)) (.load 8 (.reg 15))).Fits w sa.mem sa.arrEnv
                (Function.update sa.env 15 e) ∧
              (st.mem (st.arrEnv 7) e < st.mem (st.arrEnv 8) e →
                (WExpr.lt (.load 3 (.load 9 (.reg 15))) (.load 4 (.load 1 (.reg 15)))).Fits w
                  sa.mem sa.arrEnv (Function.update sa.env 15 e) ∧
                (WExpr.add (.load 9 (.reg 15)) (.const 1)).Fits w
                  sa.mem sa.arrEnv (Function.update sa.env 15 e)) := by
          intro sa hsaE hsa7 hsa8 hsa9 hsa134 e hem
          have hb := hBS e hem
          have ho := hOwnLt e hem; have ha := hAdjLt e hem
          have hHiLe : hi0F e ≤ totalPal :=
            hEndPal ▸ hPal.off_mono (Nat.succ_le_of_lt ho) (le_refl n_r)
          have hL7 : (WExpr.load 7 (.reg 15)).Fits w sa.mem sa.arrEnv (Function.update sa.env 15 e)
            :=
            WExpr.fits_load (WExpr.fits_reg (by simp; omega))
              (by simp only [WExpr.eval_reg, Function.update_self, hsa7]; omega)
          have hL8 : (WExpr.load 8 (.reg 15)).Fits w sa.mem sa.arrEnv (Function.update sa.env 15 e)
            :=
            WExpr.fits_load (WExpr.fits_reg (by simp; omega))
              (by simp only [WExpr.eval_reg, Function.update_self, hsa8]; omega)
          refine ⟨WExpr.fits_lt (by omega) hL7 hL8, fun hlt ↦ ?_⟩
          have hMidLt : (st.mem (st.arrEnv 7) e + st.mem (st.arrEnv 8) e) / 2 < hi0F e := by omega
          have hMidGe : lo0F e ≤ (st.mem (st.arrEnv 7) e + st.mem (st.arrEnv 8) e) / 2 := by omega
          have hL9 : (WExpr.load 9 (.reg 15)).Fits w sa.mem sa.arrEnv (Function.update sa.env 15 e)
            :=
            WExpr.fits_load (WExpr.fits_reg (by simp; omega))
              (by simp only [WExpr.eval_reg, Function.update_self, hsa9 e hem]; omega)
          have hL1 : (WExpr.load 1 (.reg 15)).Fits w sa.mem sa.arrEnv (Function.update sa.env 15 e)
            :=
            WExpr.fits_load (WExpr.fits_reg (by simp; omega))
              (by simp only [WExpr.eval_reg, Function.update_self, hsa134 1 (by decide)]; omega)
          have hPalLt := hPal.color_lt ⟨s.mem (s.arrEnv 6) e, ho⟩ _ hMidGe hMidLt
          have hColLt := hColFit _ ha
          refine ⟨WExpr.fits_lt (by omega)
            (WExpr.fits_load hL9 (by
              simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self, hsa9 e hem,
                  hsa134 3 (by decide)]
              omega))
            (WExpr.fits_load hL1 (by
              simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self,
                  hsa134 1 (by decide), hsa134 4 (by decide)]
              omega)),
            WExpr.fits_add hL9 (WExpr.fits_const (c := 1) (by omega))
              (by simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_load,
                  Function.update_self, hsa9 e hem]; omega)⟩
        -- Step 6b: `allocFill 10` (`loNew`)
        rcases allocFill_step (mode := .crew) (w := w) (arrReg := 10) (var := 15)
            (countExpr := .reg 2)
            (valExpr := .ite (.lt (.load 7 (.reg 15)) (.load 8 (.reg 15)))
              (.ite (.lt (.load 3 (.load 9 (.reg 15))) (.load 4 (.load 1 (.reg 15))))
                (.add (.load 9 (.reg 15)) (.const 1)) (.load 7 (.reg 15)))
              (.load 7 (.reg 15))) (s := st1)
            (WExpr.fits_reg (by rw [hst1E, hst0E2]; omega))
            (fun e he ↦ by
              have hem : e < 2 * m_r := by simpa [hst1E, hst0E2] using he
              have hb := hBS e hem
              have hHiLe : hi0F e ≤ totalPal :=
                hEndPal ▸ hPal.off_mono (Nat.succ_le_of_lt (hOwnLt e hem)) (le_refl n_r)
              have hCF := hCmpFit st1 hst1E hst1M7 hst1M8 hst1Mid
                (fun r hr idx ↦ hst1M06 r (by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
                  rcases hr with rfl | rfl | rfl <;> simp) idx) e hem
              have hL7 : (WExpr.load 7 (.reg 15)).Fits w st1.mem st1.arrEnv
                  (Function.update st1.env 15 e) :=
                WExpr.fits_load (WExpr.fits_reg (by simp; omega))
                  (by simp only [WExpr.eval_reg, Function.update_self, hst1M7]; omega)
              refine ⟨by omega, WExpr.fits_ite hCF.1 (fun hlt ↦ ?_) (fun _ ↦ hL7)⟩
              have hlt' : st.mem (st.arrEnv 7) e < st.mem (st.arrEnv 8) e := by
                simp only [WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop, WordBinOp.eval_lt,
                    Function.update_self, hst1M7, hst1M8] at hlt
                split_ifs at hlt with h <;> omega
              exact WExpr.fits_ite (hCF.2 hlt').1 (fun _ ↦ (hCF.2 hlt').2) (fun _ ↦ hL7)) with
          ⟨st2, hEb2, hst2Sc, hst2Nx, hst2A10, hst2AOth, hst2E, hst2W, hst2O, _, _⟩
        have hst2Pres1 : ∀ aid idx, ¬ AllocUnder st1.scope st1.nextArr aid →
            st2.mem aid idx = st1.mem aid idx := fun aid idx hNA ↦
          hst2O aid idx (AllocUnder.ne_of_not hNA (AllocUnder.self _ _))
        have hst2M7 : ∀ e, st2.mem (st2.arrEnv 7) e = st.mem (st.arrEnv 7) e := fun e ↦ by
          rw [hst2AOth 7 (by omega), hst2Pres1 _ e (by
            rw [hst1AOth 7 (by omega), hst1Sc, hst1Nx]
            exact fun hA ↦ hNA7 (AllocUnder.mono (Nat.le_succ st.nextArr) hA))]
          exact hst1M7 e
        have hst2M8 : ∀ e, st2.mem (st2.arrEnv 8) e = st.mem (st.arrEnv 8) e := fun e ↦ by
          rw [hst2AOth 8 (by omega), hst2Pres1 _ e (by
            rw [hst1AOth 8 (by omega), hst1Sc, hst1Nx]
            exact fun hA ↦ hNA8 (AllocUnder.mono (Nat.le_succ st.nextArr) hA))]
          exact hst1M8 e
        have hst2M9 : ∀ e < 2 * m_r,
            st2.mem (st2.arrEnv 9) e = (st.mem (st.arrEnv 7) e + st.mem (st.arrEnv 8) e) / 2 :=
          fun e he ↦ by
            rw [hst2AOth 9 (by omega), hst2Pres1 _ e (by
              rw [hst1A9, hst1Sc, hst1Nx]
              exact not_allocUnder_cons_of_lt (by omega))]
            exact hst1Mid e he
        have hst2M06 : ∀ r ∈ [0, 1, 2, 3, 4, 5, 6], ∀ idx,
            st2.mem (st2.arrEnv r) idx = s.mem (s.arrEnv r) idx := fun r hr idx ↦ by
          have hne10 : r ≠ 10 := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
          have hne9 : r ≠ 9 := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
          rw [hst2AOth r hne10, hst2Pres1 _ idx (by
            rw [hst1AOth r hne9, hA06 r hr, hst1Sc, hSc]
            exact fun hA ↦ hFresh r hr (AllocUnder.mono (by omega) hA))]
          exact hst1M06 r hr idx
        -- Step 6c: `allocFill 11` (`hiNew`)
        rcases allocFill_step (mode := .crew) (w := w) (arrReg := 11) (var := 15)
            (countExpr := .reg 2)
            (valExpr := .ite (.lt (.load 7 (.reg 15)) (.load 8 (.reg 15)))
              (.ite (.lt (.load 3 (.load 9 (.reg 15))) (.load 4 (.load 1 (.reg 15))))
                (.load 8 (.reg 15)) (.load 9 (.reg 15)))
              (.load 8 (.reg 15))) (s := st2)
            (WExpr.fits_reg (by rw [hst2E, hst1E, hst0E2]; omega))
            (fun e he ↦ by
              have hem : e < 2 * m_r := by simpa [hst2E, hst1E, hst0E2] using he
              have hb := hBS e hem
              have hHiLe : hi0F e ≤ totalPal :=
                hEndPal ▸ hPal.off_mono (Nat.succ_le_of_lt (hOwnLt e hem)) (le_refl n_r)
              have hCF := hCmpFit st2 (hst2E.trans hst1E) hst2M7 hst2M8 hst2M9
                (fun r hr idx ↦ hst2M06 r (by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
                  rcases hr with rfl | rfl | rfl <;> simp) idx) e hem
              have hL8 : (WExpr.load 8 (.reg 15)).Fits w st2.mem st2.arrEnv
                  (Function.update st2.env 15 e) :=
                WExpr.fits_load (WExpr.fits_reg (by simp; omega))
                  (by simp only [WExpr.eval_reg, Function.update_self, hst2M8]; omega)
              have hL9 : (WExpr.load 9 (.reg 15)).Fits w st2.mem st2.arrEnv
                  (Function.update st2.env 15 e) :=
                WExpr.fits_load (WExpr.fits_reg (by simp; omega))
                  (by simp only [WExpr.eval_reg, Function.update_self, hst2M9 e hem]; omega)
              refine ⟨by omega, WExpr.fits_ite hCF.1 (fun hlt ↦ ?_) (fun _ ↦ hL8)⟩
              have hlt' : st.mem (st.arrEnv 7) e < st.mem (st.arrEnv 8) e := by
                simp only [WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop, WordBinOp.eval_lt,
                    Function.update_self, hst2M7, hst2M8] at hlt
                split_ifs at hlt with h <;> omega
              exact WExpr.fits_ite (hCF.2 hlt').1 (fun _ ↦ hL8) (fun _ ↦ hL9)) with
          ⟨st3, hEb3, hst3Sc, hst3Nx, hst3A11, hst3AOth, hst3E, hst3W, hst3O, _, _⟩
        let st4 := st3.setArr 7 (st3.arrEnv 10)
        have hEb4 : Eval .crew w (.copyArrReg 7 10) st3 st4 1 1 (fun _ ↦ False) (fun _ ↦ False) :=
          Eval.copyArrReg 7 10 st3
        let st5 := st4.setArr 8 (st4.arrEnv 11)
        have hEb5 : Eval .crew w (.copyArrReg 8 11) st4 st5 1 1 (fun _ ↦ False) (fun _ ↦ False) :=
          Eval.copyArrReg 8 11 st4
        have hst3Sc' : st3.scope = s.scope := hst3Sc.trans (hst2Sc.trans (hst1Sc.trans hSc))
        have hst3Nx' : st3.nextArr = st.nextArr + 3 := by omega
        have hst5Pres0 : ∀ aid idx, ¬ AllocUnder s.scope s.nextArr aid →
            st5.mem aid idx = s.mem aid idx := fun aid idx hNA ↦ by
          change st3.mem aid idx = _
          rw [hst3O aid idx (AllocUnder.ne_of_not hNA (by
                rw [hst2Sc, hst1Sc, hSc]; exact AllocUnder.mono (by omega) (AllocUnder.self _ _))),
              hst2O aid idx (AllocUnder.ne_of_not hNA (by
                rw [hst1Sc, hSc]; exact AllocUnder.mono (by omega) (AllocUnder.self _ _))),
              hst1O aid idx (AllocUnder.ne_of_not hNA (by
                rw [hSc]; exact AllocUnder.mono (by omega) (AllocUnder.self _ _)))]
          exact hPres0 aid idx hNA
        have hst5A7 : st5.arrEnv 7 = (st.nextArr + 1) :: s.scope := by
          change st3.arrEnv 10 = _
          rw [hst3AOth 10 (by omega), hst2A10, hst1Sc, hSc, hst1Nx]
        have hst5A8 : st5.arrEnv 8 = (st.nextArr + 2) :: s.scope := by
          change st3.arrEnv 11 = _
          rw [hst3A11, hst2Sc, hst1Sc, hSc, hst2Nx, hst1Nx]
        refine ⟨by omega, st5, _, _, _, _,
          Eval.seq hEb1 (Eval.seq hEb2 (Eval.seq hEb3 (Eval.seq hEb4 hEb5))),
          ⟨hjs, hst3Sc', by change s.nextArr + 3 ≤ st3.nextArr; omega,
            by change st3.env 2 = _; rw [hst3E, hst2E, hst1E, hst0E2],
            by change st3.env 3 = _; rw [hst3E, hst2E, hst1E]; simp [st0, hE3],
            by change st3.env 4 = _; rw [hst3E, hst2E, hst1E]; simp [st0, hE4],
            fun r hr ↦ by
              have hne : r ≠ 7 ∧ r ≠ 8 ∧ r ≠ 9 ∧ r ≠ 10 ∧ r ≠ 11 := by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
              simp only [st5, st4, PRAMState.setArr_arrEnv, Function.update_of_ne hne.1,
                  Function.update_of_ne hne.2.1, hst3AOth r hne.2.2.2.2, hst2AOth r hne.2.2.2.1,
                  hst1AOth r hne.2.2.1]
              exact hA06 r hr,
            hst5Pres0,
            by rw [hst5A7]; change ¬ AllocUnder st3.scope st3.nextArr _; rw [hst3Sc', hst3Nx']
               exact not_allocUnder_cons_of_lt (by omega),
            by rw [hst5A8]; change ¬ AllocUnder st3.scope st3.nextArr _; rw [hst3Sc', hst3Nx']
               exact not_allocUnder_cons_of_lt (by omega),
            fun e he ↦ by
              have hb := hBS e he
              dsimp only [lo0F, hi0F, tgtF] at hb
              let lo := st.mem (st.arrEnv 7) e
              let hi := st.mem (st.arrEnv 8) e
              let mid := (lo + hi) / 2
              have hLoNew : st5.mem (st5.arrEnv 7) e =
                  if lo < hi then if s.mem (s.arrEnv 3) mid < tgtF e then mid + 1 else lo
                  else lo := by
                rw [hst5A7]; change st3.mem ((st.nextArr + 1) :: s.scope) e = _
                rw [hst3O _ e (AllocUnder.ne_of_not (by
                      rw [hst2Sc, hst1Sc, hSc, hst2Nx, hst1Nx]
                      exact not_allocUnder_cons_of_lt (by omega))
                      (AllocUnder.self _ _)),
                  ← show st1.nextArr :: st1.scope = (st.nextArr + 1) :: s.scope by
                      rw [hst1Sc, hSc, hst1Nx],
                  hst2W e (by simpa [hst1E, hst0E2] using he)]
                simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop,
                    WExpr.eval_ite, WordBinOp.eval_lt, WordBinOp.eval_add, Function.update_self,
                    hst1M7, hst1M8, hst1Mid e he, hst1M06 1 (by decide), hst1M06 3 (by decide),
                    hst1M06 4 (by decide)]
                dsimp only [lo, hi, mid, tgtF]
                split_ifs <;> omega
              have hHiNew : st5.mem (st5.arrEnv 8) e =
                  if lo < hi then if s.mem (s.arrEnv 3) mid < tgtF e then hi else mid else hi := by
                rw [hst5A8]; change st3.mem ((st.nextArr + 2) :: s.scope) e = _
                rw [← show st2.nextArr :: st2.scope = (st.nextArr + 2) :: s.scope by
                      rw [hst2Sc, hst1Sc, hSc, hst2Nx, hst1Nx],
                  hst3W e (by simpa [hst2E, hst1E, hst0E2] using he)]
                simp only [WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop, WExpr.eval_ite,
                    WordBinOp.eval_lt, Function.update_self, hst2M7, hst2M8, hst2M9 e he,
                    hst2M06 1 (by decide), hst2M06 3 (by decide), hst2M06 4 (by decide)]
                dsimp only [lo, hi, mid, tgtF]
                split_ifs <;> omega
              have hPowStep : 2 ^ (steps - j) = 2 * 2 ^ (steps - (j + 1)) := by
                rw [show steps - j = (steps - (j + 1)) + 1 by omega, pow_succ, mul_comm]
              have ho := hOwnLt e he
              rw [hLoNew, hHiNew]
              by_cases hlt : lo < hi
              · by_cases hc : s.mem (s.arrEnv 3) mid < tgtF e
                · simp only [hlt, hc, ↓reduceIte]
                  refine ⟨by dsimp only [lo0F, lo, hi, mid]; omega,
                    by dsimp only [lo, hi, mid]; omega, hb.2.2.1,
                    by dsimp only [lo, hi, mid]; omega, fun i h1 h2 ↦ ?_, hb.2.2.2.2.2⟩
                  by_cases hiEq : i = mid
                  · subst hiEq; exact hc
                  · exact lt_trans
                      (hPal.strict_inc ⟨s.mem (s.arrEnv 6) e, ho⟩ i mid h1
                        (by dsimp only [lo, hi, mid] at h2 ⊢; omega)
                        (by dsimp only [lo, hi, mid]; omega)) hc
                · simp only [hlt, hc, ↓reduceIte]
                  refine ⟨hb.1, by dsimp only [lo, hi, mid]; omega,
                    by dsimp only [hi0F, lo, hi, mid]; omega,
                    by dsimp only [lo, hi, mid]; omega, hb.2.2.2.2.1, fun i h1 h2 ↦ ?_⟩
                  by_cases hiEq : i = mid
                  · subst hiEq; dsimp only [tgtF] at hc ⊢; omega
                  · have hltM := hPal.strict_inc ⟨s.mem (s.arrEnv 6) e, ho⟩ mid i
                      (by dsimp only [lo, hi, mid]; omega)
                      (by dsimp only [lo, hi, mid] at h1 ⊢; omega) h2
                    dsimp only [tgtF] at hc ⊢; omega
              · simp only [hlt, ↓reduceIte]
                have hEqLH : lo = hi := by dsimp only [lo, hi] at hlt ⊢; omega
                have hPosPow : 0 < 2 ^ (steps - (j + 1)) := Nat.two_pow_pos _
                exact ⟨hb.1, by dsimp only [lo, hi] at hEqLH ⊢; omega, hb.2.2.1,
                  by dsimp only [lo, hi] at hEqLH ⊢; omega, hb.2.2.2.2.1, hb.2.2.2.2.2⟩⟩,
          by
            have hL1 : (WExpr.reg 2).eval w st0.mem st0.arrEnv st0.env = 2 * m_r := hst0E2
            have hL2 : (WExpr.reg 2).eval w st1.mem st1.arrEnv st1.env = 2 * m_r := by
              rw [WExpr.eval_reg, hst1E, hst0E2]
            have hL3 : (WExpr.reg 2).eval w st2.mem st2.arrEnv st2.env = 2 * m_r := by
              rw [WExpr.eval_reg, hst2E, hst1E, hst0E2]
            rw [hL1, hL2, hL3]
            simp; omega,
          by simp,
          fun _ _ ↦ trivial, fun _ _ ↦ trivial⟩) with
    ⟨s6, W6, D6, _, _, hE6, hInv6, hW6, hD6, _, _⟩
  have hCnt6 : (WExpr.reg 4).eval w s5.mem s5.arrEnv s5.env = steps := by
    rw [WExpr.eval_reg, hs5E, hs4E]; exact hs3E.2.2
  rw [hCnt6] at hInv6 hW6 hD6
  rcases hInv6 with ⟨_, hs6Sc, hs6Nx, hs6E2, hs6E3, _, hs6A06, hs6Pres0, _, _, hs6BS⟩
  simp only [Nat.sub_self, pow_zero] at hs6BS
  have hs6M06 : ∀ r ∈ [0, 1, 2, 3, 4, 5, 6], ∀ idx,
      s6.mem (s6.arrEnv r) idx = s.mem (s.arrEnv r) idx := fun r hr idx ↦ by
    rw [hs6A06 r hr]; exact hs6Pres0 _ idx (hFresh r hr)
  -- Step 7: `allocFill 12` for `hitIdx`
  let hitExpr := WExpr.ite (.load 5 (.load 6 (.reg 15)))
    (.ite (.load 5 (.load 1 (.reg 15))) (.reg 3)
      (.ite (.lt (.load 7 (.reg 15)) (.load 2 (.add (.load 6 (.reg 15)) (.const 1))))
        (.ite (.eq (.load 3 (.load 7 (.reg 15))) (.load 4 (.load 1 (.reg 15))))
          (.load 7 (.reg 15)) (.reg 3)) (.reg 3))) (.reg 3)
  rcases allocFill_step (mode := .crew) (w := w) (arrReg := 12) (var := 15)
      (countExpr := .reg 2) (valExpr := hitExpr) (s := s6)
      (WExpr.fits_reg (by rw [hs6E2]; omega))
      (fun e he ↦ by
        have hem : e < 2 * m_r := by simpa [hs6E2] using he
        have hb := hs6BS e hem
        have ho := hOwnLt e hem; have ha := hAdjLt e hem
        have hHiLe : hi0F e ≤ totalPal :=
          hEndPal ▸ hPal.off_mono (Nat.succ_le_of_lt ho) (le_refl n_r)
        have hL6 : (WExpr.load 6 (.reg 15)).Fits w s6.mem s6.arrEnv (Function.update s6.env 15 e) :=
          WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by simp only [WExpr.eval_reg, Function.update_self, hs6M06 6 (by decide)]; omega)
        have hL1 : (WExpr.load 1 (.reg 15)).Fits w s6.mem s6.arrEnv (Function.update s6.env 15 e) :=
          WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by simp only [WExpr.eval_reg, Function.update_self, hs6M06 1 (by decide)]; omega)
        have hL7 : (WExpr.load 7 (.reg 15)).Fits w s6.mem s6.arrEnv (Function.update s6.env 15 e) :=
          WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by simp only [WExpr.eval_reg, Function.update_self]; omega)
        have hR3 : (WExpr.reg 3).Fits w s6.mem s6.arrEnv (Function.update s6.env 15 e) :=
          WExpr.fits_reg (by rw [Function.update_of_ne (by decide : (3 : ℕ) ≠ 15), hs6E3]; omega)
        have hHiF : (WExpr.load 2 (.add (.load 6 (.reg 15)) (.const 1))).Fits w s6.mem s6.arrEnv
            (Function.update s6.env 15 e) :=
          WExpr.fits_load
            (WExpr.fits_add hL6 (WExpr.fits_const (c := 1) (by omega))
              (by simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_load,
                  Function.update_self, hs6M06 6 (by decide)]; omega))
            (by simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop,
                WordBinOp.eval_add, Function.update_self, hs6M06 2 (by decide),
                hs6M06 6 (by decide)]
                dsimp only [hi0F] at hHiLe; omega)
        refine ⟨by omega, WExpr.fits_ite
          (WExpr.fits_load hL6 (by
            simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self, hs6M06 5 (by decide),
                hs6M06 6 (by decide)]; have := hDrop01 _ ho; omega))
          (fun _ ↦ WExpr.fits_ite
            (WExpr.fits_load hL1 (by
              simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self,
                  hs6M06 1 (by decide), hs6M06 5 (by decide)]; have := hDrop01 _ ha; omega))
            (fun _ ↦ hR3)
            (fun _ ↦ WExpr.fits_ite (WExpr.fits_lt (by omega) hL7 hHiF)
              (fun hlt ↦ by
                have hLoLt : s6.mem (s6.arrEnv 7) e < hi0F e := by
                  simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop,
                      WordBinOp.eval_lt, WordBinOp.eval_add, Function.update_self,
                      hs6M06 2 (by decide), hs6M06 6 (by decide)] at hlt
                  dsimp only [hi0F]; split_ifs at hlt with h <;> omega
                have hPalLt := hPal.color_lt ⟨s.mem (s.arrEnv 6) e, ho⟩ _ hb.1 hLoLt
                have hColLt := hColFit _ ha
                exact WExpr.fits_ite
                  (WExpr.fits_eq (by omega)
                    (WExpr.fits_load hL7 (by
                      simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self,
                        hs6M06 3 (by decide)]; omega))
                    (WExpr.fits_load hL1 (by
                      simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self,
                        hs6M06 1 (by decide), hs6M06 4 (by decide)]; omega)))
                  (fun _ ↦ hL7) (fun _ ↦ hR3))
              (fun _ ↦ hR3)))
          (fun _ ↦ hR3)⟩) with
    ⟨s7, hE7, hs7Sc, hs7Nx, hs7A12, _, hs7E, hs7W, hs7O, _, _⟩
  let s8 := s7.setArr 0 (s7.arrEnv 12)
  have hE8 : Eval .crew w (.copyArrReg 0 12) s7 s8 1 1 (fun _ ↦ False) (fun _ ↦ False) :=
    Eval.copyArrReg 0 12 s7
  let s9 := s8.setReg 0 (2 * m_r)
  have hE9 : Eval .crew w (.setReg 0 (.reg 2)) s8 s9 1 1 _ _ :=
    Eval.setReg_eq (WExpr.fits_reg (by change s7.env 2 < 2 ^ w; rw [hs7E, hs6E2]; omega))
      (by change s7.env 2 = 2 * m_r; rw [hs7E, hs6E2]) (by funext q; rfl)
  let s10 := s9.setReg 1 totalPal
  have hE10 : Eval .crew w (.setReg 1 (.reg 3)) s9 s10 1 1 _ _ :=
    Eval.setReg_eq
      (WExpr.fits_reg (by
        change s7.env 3 < 2 ^ w; rw [hs7E, hs6E3]; omega))
      (by change s7.env 3 = totalPal; rw [hs7E, hs6E3])
      (by funext q; rfl)
  have hs10Hit : ∀ e < 2 * m_r,
      s10.mem (s10.arrEnv 0) e =
        if s.mem (s.arrEnv 5) (s.mem (s.arrEnv 6) e) = 1 ∧
           s.mem (s.arrEnv 5) (s.mem (s.arrEnv 1) e) = 0 ∧
           s6.mem (s6.arrEnv 7) e < hi0F e ∧
           s.mem (s.arrEnv 3) (s6.mem (s6.arrEnv 7) e) = tgtF e
        then s6.mem (s6.arrEnv 7) e else totalPal := fun e he ↦ by
    change s7.mem (s7.arrEnv 12) e = _
    rw [hs7A12, hs7W e (by simpa [hs6E2] using he)]
    have hdo := hDrop01 _ (hOwnLt e he); have hda := hDrop01 _ (hAdjLt e he)
    simp only [hitExpr, WExpr.eval_const, WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop,
        WExpr.eval_ite, WordBinOp.eval_lt, WordBinOp.eval_eq, WordBinOp.eval_add,
        Function.update_self, Function.update_of_ne (by decide : (3 : ℕ) ≠ 15), hs6E3,
        hs6M06 1 (by decide), hs6M06 2 (by decide), hs6M06 3 (by decide), hs6M06 4 (by decide),
        hs6M06 5 (by decide), hs6M06 6 (by decide), hi0F, tgtF]
    have h1' : s.mem (s.arrEnv 5) (s.mem (s.arrEnv 6) e) = 0 ↔
        s.mem (s.arrEnv 5) (s.mem (s.arrEnv 6) e) ≠ 1 := by omega
    by_cases h1 : s.mem (s.arrEnv 5) (s.mem (s.arrEnv 6) e) = 1 <;>
      by_cases h2 : s.mem (s.arrEnv 5) (s.mem (s.arrEnv 1) e) = 0 <;>
      by_cases h3 : s6.mem (s6.arrEnv 7) e < s.mem (s.arrEnv 2) (s.mem (s.arrEnv 6) e + 1) <;>
      by_cases h4 : s.mem (s.arrEnv 3) (s6.mem (s6.arrEnv 7) e) =
        s.mem (s.arrEnv 4) (s.mem (s.arrEnv 1) e) <;>
      simp [h1, h2, h3, h4, h1']
  refine ⟨s10, _, _, _, _,
    Eval.seq hE1 (Eval.seq hE2 (Eval.seq hCall3 (Eval.seq hE4 (Eval.seq hE5
      (Eval.seq hE6 (Eval.seq hE7 (Eval.seq hE8 (Eval.seq hE9 hE10)))))))),
    by change s7.scope = s.scope; exact hs7Sc.trans hs6Sc,
    by change s.nextArr < s7.nextArr; omega,
    by simp [s10, s9], by simp [s10],
    by change AllocUnder s.scope s.nextArr (s7.arrEnv 12); rw [hs7A12, hs6Sc]
       exact AllocUnder.mono (by omega) (AllocUnder.self _ _),
    fun aid j hNA ↦
      (hs7O aid j (AllocUnder.ne_of_not hNA (by
        rw [hs6Sc]; exact AllocUnder.mono (by omega) (AllocUnder.self _ _)))).trans
        (hs6Pres0 aid j hNA),
    fun e he ↦ by
      rw [hs10Hit e he]; split_ifs with h
      · have hHiLe : hi0F e ≤ totalPal :=
          hEndPal ▸ hPal.off_mono (Nat.succ_le_of_lt (hOwnLt e he)) (le_refl n_r)
        omega
      · exact le_refl totalPal,
    fun e he i hi ↦ by
      have hb := hs6BS e he
      have hEqLH : s6.mem (s6.arrEnv 7) e = s6.mem (s6.arrEnv 8) e := by omega
      have ho := hOwnLt e he
      rw [hs10Hit e he]
      constructor
      · intro hEq
        split_ifs at hEq with h
        · subst hEq; exact ⟨h.1, h.2.1, hb.1, h.2.2.1, h.2.2.2⟩
        · omega
      · rintro ⟨hd1, hd2, hi1, hi2, hci⟩
        have hLoEq : s6.mem (s6.arrEnv 7) e = i := by
          dsimp only [lo0F, hi0F, tgtF] at hb
          rcases lt_trichotomy i (s6.mem (s6.arrEnv 7) e) with hlt | heq | hgt
          · have := hb.2.2.2.2.1 i hi1 hlt; omega
          · exact heq.symm
          · have hgt' : s6.mem (s6.arrEnv 8) e < i := by omega
            have hge := hb.2.2.2.2.2 (s6.mem (s6.arrEnv 8) e) (le_refl _) (lt_trans hgt' hi2)
            have hinc := hPal.strict_inc ⟨s.mem (s.arrEnv 6) e, ho⟩ (s6.mem (s6.arrEnv 8) e) i
              (by dsimp only; omega) hgt' hi2
            omega
        rw [hLoEq]; simp [hd1, hd2, hi2, hci, hi0F, tgtF],
    ?_, ?_⟩
  · have hSumW6 : ∑ _i ∈ Finset.range steps, (60 * (2 * m_r + 2)) =
        steps * (60 * (2 * m_r + 2)) := by simp
    rw [hSumW6] at hW6
    have hL4 : (WExpr.reg 2).eval w s3.mem s3.arrEnv s3.env = 2 * m_r := hs3E.1
    have hL5 : (WExpr.reg 2).eval w s4.mem s4.arrEnv s4.env = 2 * m_r := by
      rw [WExpr.eval_reg, hs4E, hs3E.1]
    have hL7 : (WExpr.reg 2).eval w s6.mem s6.arrEnv s6.env = 2 * m_r := hs6E2
    rw [hL4, hL5, hL7]
    simp only [hitExpr, WExpr.cost_const, WExpr.cost_reg, WExpr.cost_load, WExpr.cost_binop,
        WExpr.cost_ite, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hW6 ⊢
    change W3 ≤ 12 * (steps + 1) at hW3
    have h3Le : 12 * (steps + 1) ≤ 20 * (steps + 1) * (2 * m_r + 2) := by
      have h1 : steps + 1 ≤ (steps + 1) * (2 * m_r + 2) := Nat.le_mul_of_pos_right _ (by omega)
      have h2 : 20 * (steps + 1) ≤ 20 * ((steps + 1) * (2 * m_r + 2)) :=
        Nat.mul_le_mul_left 20 h1
      have h3 : 20 * (steps + 1) * (2 * m_r + 2) = 20 * ((steps + 1) * (2 * m_r + 2)) := by ring
      omega
    have hBig : 60 * steps * (2 * m_r + 2) + 60 * (2 * m_r + 2) +
        20 * (steps + 1) * (2 * m_r + 2) ≤ 140 * (steps + 1) * (2 * m_r + 2) := by
      have h1 : 60 * steps * (2 * m_r + 2) + 60 * (2 * m_r + 2) +
          20 * (steps + 1) * (2 * m_r + 2) = (80 * steps + 80) * (2 * m_r + 2) := by ring
      have h2 : (80 * steps + 80) * (2 * m_r + 2) ≤ (140 * (steps + 1)) * (2 * m_r + 2) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    have hMul : steps * (60 * (2 * m_r + 2)) = 60 * steps * (2 * m_r + 2) := by ring
    change _ ≤ 140 * (steps + 1) * (2 * m_r + 2)
    omega
  · have hSumD6 : ∑ _i ∈ Finset.range steps, (60 : ℕ) = steps * 60 := by simp
    rw [hSumD6] at hD6
    simp only [hitExpr, WExpr.cost_const, WExpr.cost_reg, WExpr.cost_load, WExpr.cost_binop,
        WExpr.cost_ite, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil] at hD6 ⊢
    omega

/-! ### Phase 2: Strict-CREW Sort, Deduplication, and Deletion Marking -/

/-- Strict CREW PRAM program marking every palette position `i < totalPal` whose color equals the
kept color `col[u]` of some kept neighbor `u` of `v` (`drop[v] = 1 ∧ drop[u] = 0`).
Inputs: `env 0 = n_r`, `arr 0 = adjOff`, `arr 1 = adjData`, `arr 2 = palOff`, `arr 3 = palData`,
`arr 4 = col`, `arr 5 = drop`, `arr 6 = owner`.
Outputs: fresh `arr 0 = delMark` (length `totalPal = n_r + 2 * m_r`). -/
def lubyPalMarkProg : PRAMProg :=
  .seq (.call [.reg 0] [0, 1, 2, 3, 4, 5, 6] [1, 2] [7] lubyPalHitProg) <|
  .seq (.call [.reg 1] [7, 7] [] [8, 9, 10] coleMergeSortProg) <|
  .seq (.allocFill 11 15 (.reg 2) (.const 0)) <|
  .seq (.parWrite 15 (.reg 1)
    (.ite (.lt (.load 8 (.reg 15)) (.reg 2))
      (.ite (.eq (.reg 15) (.const 0))
        (.const 1)
        (.lt (.load 8 (.sub (.reg 15) (.const 1))) (.load 8 (.reg 15))))
      (.const 0))
    11 (.load 8 (.reg 15)) (.const 1)) <|
  .copyArrReg 0 11

/-- Exact strict-CREW PRAM specification of `lubyPalMarkProg`. -/
theorem eval_lubyPalMarkProg {w n_r colorBound : ℕ} {H : SimpleGraph (Fin n_r)} [DecidableRel H.Adj]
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
    (hOwn : ∀ v : Fin n_r, ∀ j, s.mem (s.arrEnv 0) v.1 ≤ j → j < s.mem (s.arrEnv 0) (v.1 + 1) →
      s.mem (s.arrEnv 6) j = v.1) :
    let m_r := H.edgeFinset.card
    let totalPal := n_r + 2 * m_r
    ∃ s' W D R T,
      Eval .crew w lubyPalMarkProg s s' W D R T ∧
      s'.scope = s.scope ∧ s.nextArr < s'.nextArr ∧
      AllocUnder s.scope s.nextArr (s'.arrEnv 0) ∧
      (∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s'.mem aid j = s.mem aid j) ∧
      (∀ i < totalPal, s'.mem (s'.arrEnv 0) i ≤ 1) ∧
      (∀ v : Fin n_r, ∀ i,
        s.mem (s.arrEnv 2) v.1 ≤ i → i < s.mem (s.arrEnv 2) (v.1 + 1) →
        (s'.mem (s'.arrEnv 0) i = 1 ↔
          s.mem (s.arrEnv 5) v.1 = 1 ∧
          ∃ u : Fin n_r, H.Adj v u ∧ s.mem (s.arrEnv 5) u.1 = 0 ∧
            s.mem (s.arrEnv 3) i = s.mem (s.arrEnv 4) u.1)) ∧
      W ≤ 200000 * (Nat.clog 2 (n_r + 2 * m_r + 2) + 1) * (n_r + 2 * m_r + 2) ∧
      D ≤ 9500 * (Nat.clog 2 (n_r + 2 * m_r + 2) + 1) := by
  intro m_r totalPal
  have hEndCSR : s.mem (s.arrEnv 0) n_r = 2 * m_r := hCSR.off_end_eq_two_mul_edges
  have hEndPal : s.mem (s.arrEnv 2) n_r = totalPal := hPal.off_end
  -- Step 1: `call lubyPalHitProg` → `reg 1 = 2 * m_r`, `reg 2 = totalPal`, `arr 7 = hitIdx`
  let sc1 : PRAMState :=
    { mem := s.mem
      env := fun i ↦ ([WExpr.reg 0].map (WExpr.eval w s.mem s.arrEnv s.env)).getD i 0
      arrEnv := fun i ↦ s.arrEnv ([0, 1, 2, 3, 4, 5, 6].getD i 0)
      scope := s.nextArr :: s.scope
      nextArr := 0 }
  have hsc1_0 : sc1.env 0 = n_r := by simp [sc1, he0]
  have hsc1_a : ∀ r ∈ [0, 1, 2, 3, 4, 5, 6], sc1.arrEnv r = s.arrEnv r := fun r hr ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  rcases eval_lubyPalHitProg (w := w) (n_r := n_r) (colorBound := colorBound) (H := H) (s := sc1)
      hw hBound hColBnd hsc1_0
      (fun r hr hA ↦ hFresh r hr (hsc1_a r hr ▸ AllocUnder.of_child hA))
      hCSR hPal hColFit hDrop01 hOwn with
    ⟨sb1, W1, D1, _, _, hEb1, _, _, hsb1E0, hsb1E1, hsb1A0, hsb1Pres, hHitLe, hHitIff, hW1, hD1⟩
  have hCall1 := Eval.call (mode := .crew) (w := w) (argExprs := [.reg 0])
    (arrArgs := [0, 1, 2, 3, 4, 5, 6]) (retRegs := [1, 2]) (retArrs := [7])
    (body := lubyPalHitProg) (s := s)
    (fun e he ↦ by
      simp only [List.mem_singleton] at he; subst he
      exact WExpr.fits_reg (by rw [he0]; omega)) hEb1
  set s1 : PRAMState :=
    { s with
      mem := sb1.mem
      env := writeRegs s.env [1, 2] ((List.range 2).map sb1.env)
      arrEnv := writeRegs s.arrEnv [7] ((List.range 1).map sb1.arrEnv)
      nextArr := s.nextArr + 1 }
  have hs1Pres0 : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s1.mem aid j = s.mem aid j :=
    fun aid j hNA ↦ hsb1Pres aid j fun hA ↦ hNA (AllocUnder.of_child hA)
  have hs1E : s1.env 1 = 2 * m_r ∧ s1.env 2 = totalPal := by
    refine ⟨?_, ?_⟩
    · simp only [s1, writeRegs_cons, writeRegs_nil_left, List.range_succ, List.range_zero,
        List.map_cons, List.map_nil, List.nil_append, List.cons_append,
        Function.update_of_ne (by decide : (1 : ℕ) ≠ 2), Function.update_self, hsb1E0]; rfl
    · simp only [s1, writeRegs_cons, writeRegs_nil_left, List.range_succ, List.range_zero,
        List.map_cons, List.map_nil, List.nil_append, List.cons_append, Function.update_self,
        hsb1E1]; rfl
  have hs1A7 : s1.arrEnv 7 = sb1.arrEnv 0 := by simp [s1, List.range_one]
  -- Step 2: `call coleMergeSortProg` on `hitIdx` (`2 * m_r` items) → `arr 8 = sorted`
  let sc2 : PRAMState :=
    { mem := s1.mem
      env := fun i ↦ ([WExpr.reg 1].map (WExpr.eval w s1.mem s1.arrEnv s1.env)).getD i 0
      arrEnv := fun i ↦ s1.arrEnv ([7, 7].getD i 0)
      scope := s1.nextArr :: s1.scope
      nextArr := 0 }
  have hsc2_0 : sc2.env 0 = 2 * m_r := by simp [sc2, hs1E.1]
  have hsc2_a0 : sc2.arrEnv 0 = sb1.arrEnv 0 := hs1A7
  have hsc2_a1 : sc2.arrEnv 1 = sb1.arrEnv 0 := hs1A7
  have hNA1_7 : ¬ AllocUnder s1.scope s1.nextArr (sb1.arrEnv 0) :=
    not_allocUnder_succ_of_child hsb1A0
  rcases eval_coleMergeSortProg (w := w) (s := sc2) hw (by rw [hsc2_0]; omega)
      (fun hA ↦ hNA1_7 (hsc2_a0 ▸ AllocUnder.of_child hA))
      (fun hA ↦ hNA1_7 (hsc2_a1 ▸ AllocUnder.of_child hA))
      (fun e he ↦ by
        rw [hsc2_0] at he; rw [hsc2_a0]; change sb1.mem (sb1.arrEnv 0) e < 2 ^ w
        have := hHitLe e he; omega)
      (fun e he ↦ by
        rw [hsc2_0] at he; rw [hsc2_a1]; change sb1.mem (sb1.arrEnv 0) e < 2 ^ w
        have := hHitLe e he; omega) with
    ⟨sb2, W2, D2, _, _, hEb2, _, _, hsb2A0, _, _, hTb2, _, hPerm2, hOutI2, _, hW2, hD2⟩
  rw [hsc2_0] at hPerm2 hOutI2 hW2 hD2
  have hCall2 := Eval.call (mode := .crew) (w := w) (argExprs := [.reg 1]) (arrArgs := [7, 7])
    (retRegs := []) (retArrs := [8, 9, 10]) (body := coleMergeSortProg) (s := s1)
    (fun e he ↦ by
      simp only [List.mem_singleton] at he; subst he
      exact WExpr.fits_reg (by rw [hs1E.1]; omega)) hEb2
  set s2 : PRAMState :=
    { s1 with
      mem := sb2.mem
      env := writeRegs s1.env [] ((List.range 0).map sb2.env)
      arrEnv := writeRegs s1.arrEnv [8, 9, 10] ((List.range 3).map sb2.arrEnv)
      nextArr := s1.nextArr + 1 }
  have hs2Pres1 : ∀ aid j, ¬ AllocUnder s1.scope s1.nextArr aid → s2.mem aid j = s1.mem aid j :=
    fun aid j hNA ↦ Eval.mem_eq_of_not_writes hEb2 fun hT ↦
      hNA (AllocUnder.of_child (hTb2 aid j hT))
  have hs2Pres0 : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s2.mem aid j = s.mem aid j :=
    fun aid j hNA ↦
      (hs2Pres1 aid j fun hA ↦ hNA (AllocUnder.mono (by change s.nextArr ≤ s.nextArr + 1; omega)
        hA)).trans (hs1Pres0 aid j hNA)
  have hs2Nx : s2.nextArr = s.nextArr + 2 := rfl
  have hs2Sc : s2.scope = s.scope := rfl
  have hs2E : s2.env 1 = 2 * m_r ∧ s2.env 2 = totalPal := hs1E
  have hs2A8 : s2.arrEnv 8 = sb2.arrEnv 0 := by simp [s2, List.range_succ]
  -- Step 3: `allocFill 11` (`delMark := 0` of length `totalPal`)
  rcases allocFill_step (mode := .crew) (w := w) (arrReg := 11) (var := 15)
      (countExpr := .reg 2) (valExpr := .const 0) (s := s2)
      (WExpr.fits_reg (by rw [hs2E.2]; omega))
      (fun i hi ↦ by
        have hit : i < totalPal := by simpa [hs2E.2] using hi
        exact ⟨by omega, WExpr.fits_const (c := 0) (by omega)⟩) with
    ⟨s3, hE3, hs3Sc, hs3Nx, hs3A11, hs3AOth, hs3E, hs3W, hs3O, _, _⟩
  have hs3Pres2 : ∀ aid j, ¬ AllocUnder s2.scope s2.nextArr aid → s3.mem aid j = s2.mem aid j :=
    fun aid j hNA ↦ hs3O aid j (AllocUnder.ne_of_not hNA (AllocUnder.self _ _))
  have hs3Pres0 : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s3.mem aid j = s.mem aid j :=
    fun aid j hNA ↦
      (hs3Pres2 aid j fun hA ↦ hNA (AllocUnder.mono
        (by change s.nextArr ≤ s.nextArr + 1 + 1; omega) hA)).trans (hs2Pres0 aid j hNA)
  have hs3Sorted : ∀ k < 2 * m_r,
      s3.mem (s3.arrEnv 8) k = sb1.mem (sb1.arrEnv 0) (sb2.mem (sb2.arrEnv 2) k) := fun k hk ↦ by
    rw [hs3AOth 8 (by omega), hs2A8, hs3Pres2 _ k (not_allocUnder_succ_of_child hsb2A0)]
    change sb2.mem (sb2.arrEnv 0) k = _
    rw [hOutI2 k hk, hsc2_a0]
  have hs3SortedLe : ∀ k < 2 * m_r, s3.mem (s3.arrEnv 8) k ≤ totalPal := fun k hk ↦ by
    rw [hs3Sorted k hk]; exact hHitLe _ (hPerm2.1 k hk)
  have hs3SortedMono : ∀ k₁ k₂, k₁ < k₂ → k₂ < 2 * m_r →
      s3.mem (s3.arrEnv 8) k₁ ≤ s3.mem (s3.arrEnv 8) k₂ := fun k₁ k₂ h12 h2 ↦ by
    rw [hs3Sorted k₁ (lt_trans h12 h2), hs3Sorted k₂ h2]
    have hm := hPerm2.2.2.1 k₁ k₂ h12 h2
    rw [hsc2_a1] at hm; exact hm
  -- Step 4: strict-CREW `parWrite` marking `delMark[sorted[k]] := 1` on unique entries `< totalPal`
  let guardExpr := WExpr.ite (.lt (.load 8 (.reg 15)) (.reg 2))
    (.ite (.eq (.reg 15) (.const 0)) (.const 1)
      (.lt (.load 8 (.sub (.reg 15) (.const 1))) (.load 8 (.reg 15))))
    (.const 0)
  have hGuardEval : ∀ k < 2 * m_r,
      guardExpr.Fits w s3.mem s3.arrEnv (Function.update s3.env 15 k) ∧
      (guardExpr.eval w s3.mem s3.arrEnv (Function.update s3.env 15 k) ≠ 0 ↔
        s3.mem (s3.arrEnv 8) k < totalPal ∧
          (k = 0 ∨ s3.mem (s3.arrEnv 8) (k - 1) < s3.mem (s3.arrEnv 8) k)) := fun k hk ↦ by
    have hSk := hs3SortedLe k hk
    have hL8k : (WExpr.load 8 (.reg 15)).Fits w s3.mem s3.arrEnv (Function.update s3.env 15 k) :=
      WExpr.fits_load (WExpr.fits_reg (by simp; omega))
        (by simp only [WExpr.eval_reg, Function.update_self]; omega)
    have hR2 : (WExpr.reg 2).Fits w s3.mem s3.arrEnv (Function.update s3.env 15 k) :=
      WExpr.fits_reg (by rw [Function.update_of_ne (by decide : (2 : ℕ) ≠ 15), hs3E, hs2E.2]; omega)
    have hFit : guardExpr.Fits w s3.mem s3.arrEnv (Function.update s3.env 15 k) :=
      WExpr.fits_ite (WExpr.fits_lt (by omega) hL8k hR2)
        (fun _ ↦ WExpr.fits_ite
          (WExpr.fits_eq (by omega) (WExpr.fits_reg (by simp; omega))
            (WExpr.fits_const (c := 0) (by omega)))
          (fun _ ↦ WExpr.fits_const (c := 1) (by omega))
          (fun hne0 ↦ by
            have hkPos : 0 < k := by
              simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_eq,
                  Function.update_self] at hne0
              split_ifs at hne0 with h; omega
            have hSk1 := hs3SortedLe (k - 1) (by omega)
            have hL8p : (WExpr.load 8 (.sub (.reg 15) (.const 1))).Fits w s3.mem s3.arrEnv
                (Function.update s3.env 15 k) :=
              WExpr.fits_load
                (WExpr.fits_sub (WExpr.fits_reg (by simp; omega))
                  (WExpr.fits_const (c := 1) (by omega)))
                (by simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop,
                    WordBinOp.eval_sub, Function.update_self]; omega)
            exact WExpr.fits_lt (by omega) hL8p hL8k))
        (fun _ ↦ WExpr.fits_const (c := 0) (by omega))
    refine ⟨hFit, ?_⟩
    simp only [guardExpr, WExpr.eval_const, WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop,
        WExpr.eval_ite, WordBinOp.eval_lt, WordBinOp.eval_eq, WordBinOp.eval_sub,
        Function.update_self, Function.update_of_ne (by decide : (2 : ℕ) ≠ 15), hs3E, hs2E.2]
    by_cases hlt : s3.mem (s3.arrEnv 8) k < totalPal
    · by_cases hk0 : k = 0
      · subst hk0; simp [hlt]
      · by_cases hinc : s3.mem (s3.arrEnv 8) (k - 1) < s3.mem (s3.arrEnv 8) k <;>
          simp [hlt, hk0, hinc]
    · simp [hlt]
  rcases Eval.parWrite_exists (mode := .crew) (w := w) (var := 15) (countExpr := .reg 1)
      (condExpr := guardExpr) (arrReg := 11) (idxExpr := .load 8 (.reg 15))
      (valExpr := .const 1) (s := s3)
      (WExpr.fits_reg (by rw [hs3E, hs2E.1]; omega))
      (fun k hk ↦ by
        have hkm : k < 2 * m_r := by simpa [hs3E, hs2E.1] using hk
        exact ⟨by omega, (hGuardEval k hkm).1, fun _ ↦
          ⟨WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by simp only [WExpr.eval_reg, Function.update_self]; have := hs3SortedLe k hkm; omega),
           WExpr.fits_const (c := 1) (by omega)⟩⟩)
      (fun k₁ hk₁ k₂ hk₂ hg1 hg2 hEq ↦ by
        by_contra hne
        have h1m : k₁ < 2 * m_r := by simpa [hs3E, hs2E.1] using hk₁
        have h2m : k₂ < 2 * m_r := by simpa [hs3E, hs2E.1] using hk₂
        have hg1' := (hGuardEval k₁ h1m).2.mp hg1
        have hg2' := (hGuardEval k₂ h2m).2.mp hg2
        simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self] at hEq
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rcases hg2'.2 with rfl | hinc
          · omega
          · have hMono : s3.mem (s3.arrEnv 8) k₁ ≤ s3.mem (s3.arrEnv 8) (k₂ - 1) := by
              by_cases hEq' : k₁ = k₂ - 1
              · rw [hEq']
              · exact hs3SortedMono k₁ (k₂ - 1) (by omega) (by omega)
            omega
        · rcases hg1'.2 with rfl | hinc
          · omega
          · have hMono : s3.mem (s3.arrEnv 8) k₂ ≤ s3.mem (s3.arrEnv 8) (k₁ - 1) := by
              by_cases hEq' : k₂ = k₁ - 1
              · rw [hEq']
              · exact hs3SortedMono k₂ (k₁ - 1) (by omega) (by omega)
            omega) with
    ⟨mem4, hE4, hWr4, hOth4⟩
  set s4 : PRAMState := { s3 with mem := mem4 }
  let s5 := s4.setArr 0 (s4.arrEnv 11)
  have hE5 : Eval .crew w (.copyArrReg 0 11) s4 s5 1 1 (fun _ ↦ False) (fun _ ↦ False) :=
    Eval.copyArrReg 0 11 s4
  have hDelVal : ∀ i < totalPal,
      s5.mem (s5.arrEnv 0) i ≤ 1 ∧
      (s5.mem (s5.arrEnv 0) i = 1 ↔ ∃ e < 2 * m_r, sb1.mem (sb1.arrEnv 0) e = i) := fun i hi ↦ by
    change mem4 (s3.arrEnv 11) i ≤ 1 ∧ (mem4 (s3.arrEnv 11) i = 1 ↔ _)
    by_cases hEx : ∃ k < 2 * m_r, s3.mem (s3.arrEnv 8) k = i
    · have hSNonempty : ((Finset.range (2 * m_r)).filter fun k ↦
          s3.mem (s3.arrEnv 8) k = i).Nonempty := by
        rcases hEx with ⟨k, hk, heq⟩
        exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, heq⟩⟩
      let k₀ := ((Finset.range (2 * m_r)).filter fun k ↦ s3.mem (s3.arrEnv 8) k = i).min' hSNonempty
      have hk₀Mem := Finset.min'_mem _ hSNonempty
      rcases Finset.mem_filter.mp hk₀Mem with ⟨hk₀R, hk₀Eq⟩
      have hk₀Lt : k₀ < 2 * m_r := Finset.mem_range.mp hk₀R
      have hg₀ : guardExpr.eval w s3.mem s3.arrEnv (Function.update s3.env 15 k₀) ≠ 0 := by
        rw [(hGuardEval k₀ hk₀Lt).2]
        refine ⟨by rw [hk₀Eq]; exact hi, ?_⟩
        by_cases hk0 : k₀ = 0
        · exact Or.inl hk0
        · right
          have hLe := hs3SortedMono (k₀ - 1) k₀ (by omega) hk₀Lt
          have hNe : s3.mem (s3.arrEnv 8) (k₀ - 1) ≠ i := fun hEq' ↦ by
            have hMem' : k₀ - 1 ∈ (Finset.range (2 * m_r)).filter
                (fun k ↦ s3.mem (s3.arrEnv 8) k = i) :=
              Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hEq'⟩
            have := Finset.min'_le _ (k₀ - 1) hMem'
            omega
          rw [hk₀Eq] at hLe ⊢; omega
      have hW := hWr4 k₀ (by simpa [hs3E, hs2E.1] using hk₀Lt) hg₀
      simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_load, Function.update_self] at hW
      rw [hk₀Eq] at hW
      rw [hW]
      refine ⟨le_refl 1, ⟨fun _ ↦ ⟨sb2.mem (sb2.arrEnv 2) k₀, hPerm2.1 k₀ hk₀Lt,
        (hs3Sorted k₀ hk₀Lt).symm.trans hk₀Eq⟩, fun _ ↦ rfl⟩⟩
    · have hNotW : ¬ ∃ k < (WExpr.reg 1).eval w s3.mem s3.arrEnv s3.env,
          guardExpr.eval w s3.mem s3.arrEnv (Function.update s3.env 15 k) ≠ 0 ∧
          (WExpr.load 8 (.reg 15)).eval w s3.mem s3.arrEnv (Function.update s3.env 15 k) = i := by
        rintro ⟨k, hk, _, hEq⟩
        have hkm : k < 2 * m_r := by simpa [hs3E, hs2E.1] using hk
        simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self] at hEq
        exact hEx ⟨k, hkm, hEq⟩
      rw [hOth4 (s3.arrEnv 11) i (Or.inr fun k hk hg hEq ↦ hNotW ⟨k, hk, hg, hEq⟩),
        hs3A11, hs3W i (by simpa [hs2E.2] using hi)]
      simp only [WExpr.eval_const]
      refine ⟨Nat.zero_le 1, ⟨by omega, fun ⟨e, he, hHit⟩ ↦ ?_⟩⟩
      rcases hPerm2.2.1 e he with ⟨k, hk, hpk⟩
      dsimp only at hpk
      exact False.elim (hEx ⟨k, hk, by rw [hs3Sorted k hk, hpk, hHit]⟩)
  refine ⟨s5, _, _, _, _,
    Eval.seq hCall1 (Eval.seq hCall2 (Eval.seq hE3 (Eval.seq hE4 hE5))),
    by change s3.scope = s.scope; rw [hs3Sc, hs2Sc],
    by change s.nextArr < s3.nextArr; rw [hs3Nx, hs2Nx]; omega,
    by change AllocUnder s.scope s.nextArr (s3.arrEnv 11); rw [hs3A11, hs2Sc, hs2Nx]
       exact AllocUnder.mono (by omega) (AllocUnder.self _ _),
    fun aid j hNA ↦ by
      have hNe11 : aid ≠ s3.arrEnv 11 := by
        rw [hs3A11, hs2Sc, hs2Nx]
        exact AllocUnder.ne_of_not hNA (AllocUnder.mono (by omega) (AllocUnder.self _ _))
      change mem4 aid j = _
      rw [hOth4 aid j (Or.inl hNe11)]
      exact hs3Pres0 aid j hNA,
    fun i hi ↦ (hDelVal i hi).1,
    fun v i hi1 hi2 ↦ by
      have hiLt : i < totalPal :=
        lt_of_lt_of_le hi2 (hEndPal ▸ hPal.off_mono (Nat.succ_le_of_lt v.isLt) (le_refl n_r))
      rw [(hDelVal i hiLt).2]
      constructor
      · rintro ⟨e, he, hEq⟩
        have hH := (hHitIff e he i hiLt).mp hEq
        rw [hsc1_a 1 (by decide), hsc1_a 2 (by decide), hsc1_a 3 (by decide),
          hsc1_a 4 (by decide), hsc1_a 5 (by decide), hsc1_a 6 (by decide)] at hH
        dsimp only [sc1] at hH
        rcases hH with ⟨hd1, hd2, hlo, hhi, hcol⟩
        rcases (hCSR.existsUnique_owner (hEndCSR.symm ▸ he)).exists with ⟨v', hv1, hv2⟩
        have hOv : s.mem (s.arrEnv 6) e = v'.1 := hOwn v' e hv1 hv2
        rw [hOv] at hd1 hlo hhi
        have hvEq : v' = v := by
          by_contra hne
          have hneV : v'.1 ≠ v.1 := fun h ↦ hne (Fin.ext h)
          rcases lt_or_gt_of_ne hneV with hlt | hgt
          · have := hPal.off_mono (show v'.1 + 1 ≤ v.1 by omega) (le_of_lt v.isLt); omega
          · have := hPal.off_mono (show v.1 + 1 ≤ v'.1 by omega) (le_of_lt v'.isLt); omega
        rw [hvEq] at hv1 hv2 hd1
        have hAd := hCSR.adj_mem v e hv1 hv2
        exact ⟨hd1, ⟨s.mem (s.arrEnv 1) e, hAd.1⟩, hAd.2, hd2, hcol⟩
      · rintro ⟨hd1, u, hadj, hd2, hcol⟩
        rcases hCSR.exists_pos_of_adj hadj with ⟨e, he1, he2, hed⟩
        have heLt : e < 2 * m_r :=
          lt_of_lt_of_le he2 (hEndCSR ▸ hCSR.off_mono (Nat.succ_le_of_lt v.isLt) (le_refl n_r))
        refine ⟨e, heLt, (hHitIff e heLt i hiLt).mpr ?_⟩
        rw [hsc1_a 1 (by decide), hsc1_a 2 (by decide), hsc1_a 3 (by decide),
          hsc1_a 4 (by decide), hsc1_a 5 (by decide), hsc1_a 6 (by decide)]
        dsimp only [sc1]
        rw [hOwn v e he1 he2, hed]
        exact ⟨hd1, hd2, hi1, hi2, hcol⟩,
    ?_, ?_⟩
  · have hL3 : (WExpr.reg 2).eval w s2.mem s2.arrEnv s2.env = totalPal := hs2E.2
    have hL4 : (WExpr.reg 1).eval w s3.mem s3.arrEnv s3.env = 2 * m_r := by
      rw [WExpr.eval_reg, hs3E, hs2E.1]
    rw [hL3, hL4]
    simp only [guardExpr, WExpr.cost_const, WExpr.cost_reg, WExpr.cost_load, WExpr.cost_binop,
        WExpr.cost_ite, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    set L := Nat.clog 2 (n_r + 2 * m_r + 2) + 1
    set N := n_r + 2 * m_r + 2
    have hL1 : Nat.clog 2 (n_r + 2) + 1 ≤ L := by
      have := Nat.clog_mono_right 2 (show n_r + 2 ≤ n_r + 2 * m_r + 2 by omega); omega
    have hL2 : Nat.clog 2 (2 * m_r) + 1 ≤ L := by
      have := Nat.clog_mono_right 2 (show 2 * m_r ≤ n_r + 2 * m_r + 2 by omega); omega
    have hW1' : W1 ≤ 140 * L * N :=
      le_trans hW1 (Nat.mul_le_mul (Nat.mul_le_mul_left 140 hL1) (by omega))
    have hW2' : W2 ≤ 180000 * L * N := by
      have h1 : 180000 * (2 * m_r + 1) * (Nat.clog 2 (2 * m_r) + 1) ≤ 180000 * N * L :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 180000 (by omega)) hL2
      calc W2 ≤ 180000 * (2 * m_r + 1) * (Nat.clog 2 (2 * m_r) + 1) := hW2
        _ ≤ 180000 * N * L := h1
        _ = 180000 * L * N := by ring
    have hNLeLN : N ≤ L * N := Nat.le_mul_of_pos_left N (by omega)
    have hSum : 140 * L * N + 180000 * L * N + 100 * (L * N) ≤ 200000 * L * N := by
      have h1 : 140 * L * N + 180000 * L * N + 100 * (L * N) = 180240 * (L * N) := by ring
      have h2 : 180240 * (L * N) ≤ 200000 * (L * N) := Nat.mul_le_mul_right _ (by omega)
      have h3 : 200000 * L * N = 200000 * (L * N) := by ring
      omega
    omega
  · simp only [guardExpr, WExpr.cost_const, WExpr.cost_reg, WExpr.cost_load, WExpr.cost_binop,
      WExpr.cost_ite, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
    have hL1 : Nat.clog 2 (n_r + 2) ≤ Nat.clog 2 (n_r + 2 * m_r + 2) :=
      Nat.clog_mono_right 2 (by omega)
    have hL2 : Nat.clog 2 (2 * m_r) ≤ Nat.clog 2 (n_r + 2 * m_r + 2) :=
      Nat.clog_mono_right 2 (by omega)
    omega

end Papers.arxiv_2608_08296
