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

public import Papers.arxiv_2608_08296.AggregateCounts
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Aggregate Sparsification Parallel Scatter and Slot-Table Update Pass

This module implements the parallel vertex-scatter and isolated-pool slot-table update passes of
`Theorem~\ref{cor:aggregate-sparsification}` (`main.tex` L273–306):

1. `aggScatterTwoBucketsProg`: scatters two mutually exclusive `{0, 1}`-flagged buckets of a single
   parent part `p` into a target array using precomputed global child offsets (`nextActOff` or
   `isoPoolEnd + newIsoOff`) in `O(len + 1)` work and `O(1)` depth.
2. `aggScatterPartProg`: runs `aggScatterTwoBucketsProg` for both `nextActData` (`arr 26`) and
   `isoPool` (`arr 11`) within part `p`.
3. `aggLevelScatterProg`: runs `parFor 13 (.reg 2) aggScatterPartProg` across all `P` parts in
   `O(N_act + P + 1)` work and `O(1)` depth, then writes the level-`j + 1` slot descriptors into
   `isoStart` (`arr 12`) and `isoLen` (`arr 13`).

## Main definitions

- `aggScatterTwoBucketsProg`: two-bucket CREW scatter primitive for one parent part.
- `aggScatterPartProg`: per-part active + newly-isolated scatter subroutine.
- `aggLevelScatterProg`: level-wide parallel scatter and `(isoStart, isoLen)` slot-table update.

## Main results

- `eval_aggScatterTwoBucketsProg`: exact bijection onto `[base + off0, base + off1)` and
  `[base + off1, base + off2)` with tight CREW read/write footprints.
- `eval_aggLevelScatterProg`: exact contents of `nextActData`, `isoPool`, `isoStart`, and `isoLen`
  in `O(N_act + P + 1)` work and `O(1)` depth on a CREW PRAM.
-/

public section

namespace Papers.arxiv_2608_08296

/-! ### Reusable Per-Part Two-Bucket Scatter Primitive (`aggScatterTwoBucketsProg`) -/

/-- Scatters two mutually exclusive `{0, 1}`-flagged buckets of parent part `p = env 13`
(range `[lo, lo + len)` where `lo = env 16`, `len = env 17`) from `arr 0` (`actData`) into
`arr rDst` starting at `shiftExpr + rOff[2 * p]` (for `rF0`) and `shiftExpr + rOff[2 * p + 1]`
(for `rF1`). -/
def aggScatterTwoBucketsProg (rDst rF0 rP0 rF1 rP1 rOff : ℕ) (shiftExpr : WExpr) : PRAMProg :=
  .parWrite 15 (.reg 17)
    (.add (.load rF0 (.add (.reg 16) (.reg 15))) (.load rF1 (.add (.reg 16) (.reg 15))))
    rDst
    (.add shiftExpr
      (.ite (.load rF0 (.add (.reg 16) (.reg 15)))
        (.add (.load rOff (.mul (.const 2) (.reg 13)))
          (.sub (.load rP0 (.add (.reg 16) (.reg 15))) (.load rP0 (.reg 16))))
        (.add (.load rOff (.add (.mul (.const 2) (.reg 13)) (.const 1)))
          (.sub (.load rP1 (.add (.reg 16) (.reg 15))) (.load rP1 (.reg 16))))))
    (.load 0 (.add (.reg 16) (.reg 15)))

/-- Exact specification of `aggScatterTwoBucketsProg`: scatters `f0`-flagged items onto
`[base + off0, base + off1)` and `f1`-flagged items onto `[base + off1, base + off2)` with strict
CREW write footprint inside `[base + off0, base + off2)` and reads restricted to the six input
arrays. -/
theorem eval_aggScatterTwoBucketsProg {w n P p lo hi base off0 off1 off2 : ℕ}
    {rDst rF0 rP0 rF1 rP1 rOff : ℕ} {shiftExpr : WExpr} {s : PRAMState}
    {f0 f1 : ℕ → ℕ}
    (hp : p < P) (hlo : lo ≤ hi)
    (hBound : 8 * (n + hi + 2 * P + base + off2 + 2) < 2 ^ w)
    (he13 : s.env 13 = p) (he16 : s.env 16 = lo) (he17 : s.env 17 = hi - lo)
    (hShiftCost : shiftExpr.cost ≤ 2)
    (hShiftSpec : ∀ i < hi - lo,
      shiftExpr.Fits w s.mem s.arrEnv (Function.update s.env 15 i) ∧
      shiftExpr.eval w s.mem s.arrEnv (Function.update s.env 15 i) = base ∧
      ∀ q, ¬ shiftExpr.Reads w s.mem s.arrEnv (Function.update s.env 15 i) q)
    (hActLt : ∀ idx, lo ≤ idx → idx < hi → s.mem (s.arrEnv 0) idx < n)
    (hFDisj : ∀ idx, lo ≤ idx → idx < hi → f0 idx + f1 idx ≤ 1)
    (hFlg : ∀ idx, lo ≤ idx → idx < hi →
      s.mem (s.arrEnv rF0) idx = f0 idx ∧ s.mem (s.arrEnv rF1) idx = f1 idx)
    (hPre : ∀ idx, lo ≤ idx → idx ≤ hi →
      s.mem (s.arrEnv rP0) idx = ∑ i ∈ Finset.range idx, f0 i ∧
      s.mem (s.arrEnv rP1) idx = ∑ i ∈ Finset.range idx, f1 i)
    (hPreLe : (∑ i ∈ Finset.range hi, f0 i) ≤ hi ∧ (∑ i ∈ Finset.range hi, f1 i) ≤ hi)
    (hOff0 : s.mem (s.arrEnv rOff) (2 * p) = off0)
    (hOff1 : s.mem (s.arrEnv rOff) (2 * p + 1) = off1)
    (hOff1Eq : off1 = off0 + ((∑ i ∈ Finset.range hi, f0 i) - ∑ i ∈ Finset.range lo, f0 i))
    (hOff2Eq : off2 = off1 + ((∑ i ∈ Finset.range hi, f1 i) - ∑ i ∈ Finset.range lo, f1 i)) :
    ∃ mem' W D R T,
      Eval .crew w (aggScatterTwoBucketsProg rDst rF0 rP0 rF1 rP1 rOff shiftExpr)
        s { s with mem := mem' } W D R T ∧
      (∀ idx, lo ≤ idx → idx < hi → f0 idx = 1 →
        mem' (s.arrEnv rDst)
          (base + off0 + ((∑ i ∈ Finset.range idx, f0 i) - ∑ i ∈ Finset.range lo, f0 i)) =
          s.mem (s.arrEnv 0) idx) ∧
      (∀ idx, lo ≤ idx → idx < hi → f1 idx = 1 →
        mem' (s.arrEnv rDst)
          (base + off1 + ((∑ i ∈ Finset.range idx, f1 i) - ∑ i ∈ Finset.range lo, f1 i)) =
          s.mem (s.arrEnv 0) idx) ∧
      (∀ k, base + off0 ≤ k → k < base + off1 →
        ∃ idx, lo ≤ idx ∧ idx < hi ∧ f0 idx = 1 ∧
          base + off0 + ((∑ i ∈ Finset.range idx, f0 i) - ∑ i ∈ Finset.range lo, f0 i) = k ∧
          mem' (s.arrEnv rDst) k = s.mem (s.arrEnv 0) idx) ∧
      (∀ k, base + off1 ≤ k → k < base + off2 →
        ∃ idx, lo ≤ idx ∧ idx < hi ∧ f1 idx = 1 ∧
          base + off1 + ((∑ i ∈ Finset.range idx, f1 i) - ∑ i ∈ Finset.range lo, f1 i) = k ∧
          mem' (s.arrEnv rDst) k = s.mem (s.arrEnv 0) idx) ∧
      (∀ aid k, (aid ≠ s.arrEnv rDst ∨ k < base + off0 ∨ base + off2 ≤ k) →
        mem' aid k = s.mem aid k) ∧
      (∀ q, T q → q.1 = s.arrEnv rDst ∧ base + off0 ≤ q.2 ∧ q.2 < base + off2) ∧
      (∀ q, R q → q.1 = s.arrEnv 0 ∨ q.1 = s.arrEnv rF0 ∨ q.1 = s.arrEnv rP0 ∨
        q.1 = s.arrEnv rF1 ∨ q.1 = s.arrEnv rP1 ∨ q.1 = s.arrEnv rOff) ∧
      W ≤ 60 * (hi - lo + 1) ∧ D ≤ 50 := by
  let condE : WExpr :=
    .add (.load rF0 (.add (.reg 16) (.reg 15))) (.load rF1 (.add (.reg 16) (.reg 15)))
  let idxE : WExpr :=
    .add shiftExpr
      (.ite (.load rF0 (.add (.reg 16) (.reg 15)))
        (.add (.load rOff (.mul (.const 2) (.reg 13)))
          (.sub (.load rP0 (.add (.reg 16) (.reg 15))) (.load rP0 (.reg 16))))
        (.add (.load rOff (.add (.mul (.const 2) (.reg 13)) (.const 1)))
          (.sub (.load rP1 (.add (.reg 16) (.reg 15))) (.load rP1 (.reg 16)))))
  let valE : WExpr := .load 0 (.add (.reg 16) (.reg 15))
  have hCostC : condE.cost = 9 := rfl
  have hCostV : valE.cost = 4 := rfl
  have hCostI : idxE.cost = 1 + shiftExpr.cost + 31 := rfl
  have hSumIdx : ∀ i < hi - lo,
      (WExpr.add (.reg 16) (.reg 15)).Fits w s.mem s.arrEnv (Function.update s.env 15 i) ∧
      (WExpr.add (.reg 16) (.reg 15)).eval w s.mem s.arrEnv (Function.update s.env 15 i) = lo + i :=
    fun i hi' ↦ ⟨WExpr.fits_add (WExpr.fits_reg (by simp [he16]; omega))
      (WExpr.fits_reg (by simp; omega)) (by simp [he16]; omega),
      by simp [he16]⟩
  have hCondSpec : ∀ i < hi - lo,
      condE.Fits w s.mem s.arrEnv (Function.update s.env 15 i) ∧
      condE.eval w s.mem s.arrEnv (Function.update s.env 15 i) = f0 (lo + i) + f1 (lo + i) := by
    intro i hi'
    have hS := hSumIdx i hi'
    have hFl := hFlg (lo + i) (by omega) (by omega)
    have hD := hFDisj (lo + i) (by omega) (by omega)
    have hL0 := WExpr.fits_load (a := rF0) hS.1 (by rw [hS.2, hFl.1]; omega)
    have hL1 := WExpr.fits_load (a := rF1) hS.1 (by rw [hS.2, hFl.2]; omega)
    refine ⟨WExpr.fits_add hL0 hL1 (by
      change s.mem (s.arrEnv rF0) ((WExpr.add (.reg 16) (.reg 15)).eval _ _ _ _) +
        s.mem (s.arrEnv rF1) ((WExpr.add (.reg 16) (.reg 15)).eval _ _ _ _) < 2 ^ w
      rw [hS.2, hFl.1, hFl.2]; omega), ?_⟩
    change s.mem (s.arrEnv rF0) ((WExpr.add (.reg 16) (.reg 15)).eval _ _ _ _) +
      s.mem (s.arrEnv rF1) ((WExpr.add (.reg 16) (.reg 15)).eval _ _ _ _) = _
    rw [hS.2, hFl.1, hFl.2]
  have hIdxSpec : ∀ i < hi - lo, f0 (lo + i) + f1 (lo + i) ≠ 0 →
      idxE.Fits w s.mem s.arrEnv (Function.update s.env 15 i) ∧
      idxE.eval w s.mem s.arrEnv (Function.update s.env 15 i) =
        (if f0 (lo + i) = 1 then
          base + off0 + ((∑ j ∈ Finset.range (lo + i), f0 j) - ∑ j ∈ Finset.range lo, f0 j)
        else
          base + off1 + ((∑ j ∈ Finset.range (lo + i), f1 j) - ∑ j ∈ Finset.range lo, f1 j)) ∧
      (base + off0 ≤ idxE.eval w s.mem s.arrEnv (Function.update s.env 15 i) ∧
       idxE.eval w s.mem s.arrEnv (Function.update s.env 15 i) < base + off2) := by
    intro i hi' hNz
    have hS := hSumIdx i hi'
    have hFl := hFlg (lo + i) (by omega) (by omega)
    have hD := hFDisj (lo + i) (by omega) (by omega)
    have hPrIdx := hPre (lo + i) (by omega) (by omega)
    have hPrLo := hPre lo (le_refl lo) hlo
    have hSh := hShiftSpec i hi'
    have h2pF : (WExpr.mul (.const 2) (.reg 13)).Fits w s.mem s.arrEnv
        (Function.update s.env 15 i) :=
      WExpr.fits_mul (WExpr.fits_const (c := 2) (by omega))
        (WExpr.fits_reg (by simp [he13]; omega)) (by simp [he13]; omega)
    have h2pEv : (WExpr.mul (.const 2) (.reg 13)).eval w s.mem s.arrEnv
        (Function.update s.env 15 i) = 2 * p := by
      simp [he13]
    have h2p1F : (WExpr.add (.mul (.const 2) (.reg 13)) (.const 1)).Fits w s.mem s.arrEnv
        (Function.update s.env 15 i) :=
      WExpr.fits_add h2pF (WExpr.fits_const (c := 1) (by omega))
        (by rw [h2pEv]; simp; omega)
    have h2p1Ev : (WExpr.add (.mul (.const 2) (.reg 13)) (.const 1)).eval w s.mem s.arrEnv
        (Function.update s.env 15 i) = 2 * p + 1 := by
      simp [he13]
    have hOff0F : (WExpr.load rOff (.mul (.const 2) (.reg 13))).Fits w s.mem s.arrEnv
        (Function.update s.env 15 i) :=
      WExpr.fits_load h2pF (by rw [h2pEv, hOff0]; omega)
    have hOff1F : (WExpr.load rOff (.add (.mul (.const 2) (.reg 13)) (.const 1))).Fits w s.mem
        s.arrEnv (Function.update s.env 15 i) :=
      WExpr.fits_load h2p1F (by rw [h2p1Ev, hOff1]; omega)
    have hP0LoF : (WExpr.load rP0 (.reg 16)).Fits w s.mem s.arrEnv (Function.update s.env 15 i) :=
      WExpr.fits_load (WExpr.fits_reg (by simp [he16]; omega))
        (by simp [he16, hPrLo.1]; have := prefixSum_mono (f := f0) hlo; omega)
    have hP0IdxF : (WExpr.load rP0 (.add (.reg 16) (.reg 15))).Fits w s.mem s.arrEnv
        (Function.update s.env 15 i) :=
      WExpr.fits_load hS.1 (by
        rw [hS.2, hPrIdx.1]
        have := prefixSum_mono (f := f0) (show lo + i ≤ hi by omega); omega)
    have hP1LoF : (WExpr.load rP1 (.reg 16)).Fits w s.mem s.arrEnv (Function.update s.env 15 i) :=
      WExpr.fits_load (WExpr.fits_reg (by simp [he16]; omega))
        (by simp [he16, hPrLo.2]; have := prefixSum_mono (f := f1) hlo; omega)
    have hP1IdxF : (WExpr.load rP1 (.add (.reg 16) (.reg 15))).Fits w s.mem s.arrEnv
        (Function.update s.env 15 i) :=
      WExpr.fits_load hS.1 (by
        rw [hS.2, hPrIdx.2]
        have := prefixSum_mono (f := f1) (show lo + i ≤ hi by omega); omega)
    have hL0F : (WExpr.load rF0 (.add (.reg 16) (.reg 15))).Fits w s.mem s.arrEnv
        (Function.update s.env 15 i) :=
      WExpr.fits_load hS.1 (by rw [hS.2, hFl.1]; omega)
    have hMono0 := prefixSum_mono (f := f0) (show lo ≤ lo + i by omega)
    have hMono1 := prefixSum_mono (f := f1) (show lo ≤ lo + i by omega)
    have hBr0Ev : (WExpr.add (.load rOff (.mul (.const 2) (.reg 13)))
        (.sub (.load rP0 (.add (.reg 16) (.reg 15))) (.load rP0 (.reg 16)))).eval w s.mem
        s.arrEnv (Function.update s.env 15 i) =
        off0 + ((∑ j ∈ Finset.range (lo + i), f0 j) - ∑ j ∈ Finset.range lo, f0 j) := by
      simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop,
          WordBinOp.eval_add, WordBinOp.eval_sub, WordBinOp.eval_mul,
          Function.update_of_ne (by decide : (13 : ℕ) ≠ 15),
          Function.update_of_ne (by decide : (16 : ℕ) ≠ 15), Function.update_self, he13, he16,
          hOff0, hPrIdx.1, hPrLo.1]
    have hBr1Ev : (WExpr.add (.load rOff (.add (.mul (.const 2) (.reg 13)) (.const 1)))
        (.sub (.load rP1 (.add (.reg 16) (.reg 15))) (.load rP1 (.reg 16)))).eval w s.mem
        s.arrEnv (Function.update s.env 15 i) =
        off1 + ((∑ j ∈ Finset.range (lo + i), f1 j) - ∑ j ∈ Finset.range lo, f1 j) := by
      simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop,
          WordBinOp.eval_add, WordBinOp.eval_sub, WordBinOp.eval_mul,
          Function.update_of_ne (by decide : (13 : ℕ) ≠ 15),
          Function.update_of_ne (by decide : (16 : ℕ) ≠ 15), Function.update_self, he13, he16,
          hOff1, hPrIdx.2, hPrLo.2]
    have hC0Ev : (WExpr.load rF0 (.add (.reg 16) (.reg 15))).eval w s.mem s.arrEnv
        (Function.update s.env 15 i) = f0 (lo + i) := by
      change s.mem (s.arrEnv rF0) ((WExpr.add (.reg 16) (.reg 15)).eval _ _ _ _) = _
      rw [hS.2, hFl.1]
    have hIteF : (WExpr.ite (.load rF0 (.add (.reg 16) (.reg 15)))
        (.add (.load rOff (.mul (.const 2) (.reg 13)))
          (.sub (.load rP0 (.add (.reg 16) (.reg 15))) (.load rP0 (.reg 16))))
        (.add (.load rOff (.add (.mul (.const 2) (.reg 13)) (.const 1)))
          (.sub (.load rP1 (.add (.reg 16) (.reg 15))) (.load rP1 (.reg 16))))).Fits w s.mem
        s.arrEnv (Function.update s.env 15 i) :=
      WExpr.fits_ite hL0F
        (fun hT ↦ WExpr.fits_add hOff0F (WExpr.fits_sub hP0IdxF hP0LoF) (by
          have hf01 : f0 (lo + i) = 1 := by rw [hC0Ev] at hT; omega
          have hLt0 := prefixSum_lt_of_one (f := f0) (show lo + i < hi by omega) hf01
          change (WExpr.add (.load rOff (.mul (.const 2) (.reg 13)))
            (.sub (.load rP0 (.add (.reg 16) (.reg 15))) (.load rP0 (.reg 16)))).eval w s.mem
            s.arrEnv (Function.update s.env 15 i) < 2 ^ w
          rw [hBr0Ev]; omega))
        (fun hF ↦ WExpr.fits_add hOff1F (WExpr.fits_sub hP1IdxF hP1LoF) (by
          have hf11 : f1 (lo + i) = 1 := by rw [hC0Ev] at hF; omega
          have hLt1 := prefixSum_lt_of_one (f := f1) (show lo + i < hi by omega) hf11
          change (WExpr.add (.load rOff (.add (.mul (.const 2) (.reg 13)) (.const 1)))
            (.sub (.load rP1 (.add (.reg 16) (.reg 15))) (.load rP1 (.reg 16)))).eval w s.mem
            s.arrEnv (Function.update s.env 15 i) < 2 ^ w
          rw [hBr1Ev]; omega))
    have hValEq : idxE.eval w s.mem s.arrEnv (Function.update s.env 15 i) =
        if f0 (lo + i) = 1 then
          base + off0 + ((∑ j ∈ Finset.range (lo + i), f0 j) - ∑ j ∈ Finset.range lo, f0 j)
        else
          base + off1 + ((∑ j ∈ Finset.range (lo + i), f1 j) - ∑ j ∈ Finset.range lo, f1 j) := by
      change shiftExpr.eval _ _ _ _ +
        (if (WExpr.load rF0 (.add (.reg 16) (.reg 15))).eval _ _ _ _ ≠ 0 then _ else _) = _
      rw [hSh.2.1, hC0Ev, hBr0Ev, hBr1Ev]
      by_cases h0 : f0 (lo + i) = 1
      · simp [h0, add_assoc]
      · have h0z : f0 (lo + i) = 0 := by omega
        simp [h0z, add_assoc]
    have hRange : base + off0 ≤ idxE.eval w s.mem s.arrEnv (Function.update s.env 15 i) ∧
        idxE.eval w s.mem s.arrEnv (Function.update s.env 15 i) < base + off2 := by
      rw [hValEq]
      by_cases h0 : f0 (lo + i) = 1
      · simp only [h0, ite_true]
        have hLt0 := prefixSum_lt_of_one (f := f0) (show lo + i < hi by omega) h0
        omega
      · simp only [h0, ite_false]
        have hf11 : f1 (lo + i) = 1 := by omega
        have hLt1 := prefixSum_lt_of_one (f := f1) (show lo + i < hi by omega) hf11
        omega
    refine ⟨WExpr.fits_add hSh.1 hIteF (by
      have hEv : shiftExpr.eval w s.mem s.arrEnv (Function.update s.env 15 i) +
          (WExpr.ite (.load rF0 (.add (.reg 16) (.reg 15))) _ _).eval w s.mem s.arrEnv
            (Function.update s.env 15 i) =
          idxE.eval w s.mem s.arrEnv (Function.update s.env 15 i) := rfl
      rw [hEv]; omega), hValEq, hRange⟩
  rcases Eval.parWrite_exists (mode := .crew) (w := w) (var := 15) (arrReg := rDst)
      (countExpr := .reg 17) (condExpr := condE) (idxExpr := idxE) (valExpr := valE) (s := s)
      (WExpr.fits_reg (by rw [he17]; omega))
      (fun i hi' ↦ by
        have hlt : i < hi - lo := by simpa [he17] using hi'
        have hC := hCondSpec i hlt
        refine ⟨by omega, hC.1, fun hNz ↦ ?_⟩
        have hNz' : f0 (lo + i) + f1 (lo + i) ≠ 0 := by rw [← hC.2]; exact hNz
        have hS := hSumIdx i hlt
        have hV : valE.Fits w s.mem s.arrEnv (Function.update s.env 15 i) :=
          WExpr.fits_load hS.1 (by rw [hS.2]; have := hActLt (lo + i) (by omega) (by omega); omega)
        exact ⟨(hIdxSpec i hlt hNz').1, hV⟩)
      (fun i₁ h1 i₂ h2 hc1 hc2 hEq ↦ by
        have h1' : i₁ < hi - lo := by simpa [he17] using h1
        have h2' : i₂ < hi - lo := by simpa [he17] using h2
        have hNz1 : f0 (lo + i₁) + f1 (lo + i₁) ≠ 0 := by rw [← (hCondSpec i₁ h1').2]; exact hc1
        have hNz2 : f0 (lo + i₂) + f1 (lo + i₂) ≠ 0 := by rw [← (hCondSpec i₂ h2').2]; exact hc2
        rw [(hIdxSpec i₁ h1' hNz1).2.1, (hIdxSpec i₂ h2' hNz2).2.1] at hEq
        have hD1 := hFDisj (lo + i₁) (by omega) (by omega)
        have hD2 := hFDisj (lo + i₂) (by omega) (by omega)
        by_contra hne
        by_cases a1 : f0 (lo + i₁) = 1 <;> by_cases a2 : f0 (lo + i₂) = 1
        · simp only [a1, a2, ite_true] at hEq
          have m1 := prefixSum_mono (f := f0) (show lo ≤ lo + i₁ by omega)
          have m2 := prefixSum_mono (f := f0) (show lo ≤ lo + i₂ by omega)
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have := prefixSum_lt_of_one (f := f0) (show lo + i₁ < lo + i₂ by omega) a1; omega
          · have := prefixSum_lt_of_one (f := f0) (show lo + i₂ < lo + i₁ by omega) a2; omega
        · simp only [a1, a2, ite_true, ite_false] at hEq
          have := prefixSum_lt_of_one (f := f0) (show lo + i₁ < hi by omega) a1
          have := prefixSum_mono (f := f0) (show lo ≤ lo + i₁ by omega)
          omega
        · simp only [a1, a2, ite_true, ite_false] at hEq
          have := prefixSum_lt_of_one (f := f0) (show lo + i₂ < hi by omega) a2
          have := prefixSum_mono (f := f0) (show lo ≤ lo + i₂ by omega)
          omega
        · simp only [a1, a2, ite_false] at hEq
          have b1 : f1 (lo + i₁) = 1 := by omega
          have b2 : f1 (lo + i₂) = 1 := by omega
          have m1 := prefixSum_mono (f := f1) (show lo ≤ lo + i₁ by omega)
          have m2 := prefixSum_mono (f := f1) (show lo ≤ lo + i₂ by omega)
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have := prefixSum_lt_of_one (f := f1) (show lo + i₁ < lo + i₂ by omega) b1; omega
          · have := prefixSum_lt_of_one (f := f1) (show lo + i₂ < lo + i₁ by omega) b2; omega) with
    ⟨mem', hEval, hw', ho'⟩
  have hCnt : (WExpr.reg 17).eval w s.mem s.arrEnv s.env = hi - lo := he17
  have hValEv : ∀ i < hi - lo,
      valE.eval w s.mem s.arrEnv (Function.update s.env 15 i) = s.mem (s.arrEnv 0) (lo + i) :=
    fun i hi' ↦ by
      change s.mem (s.arrEnv 0) ((WExpr.add (.reg 16) (.reg 15)).eval _ _ _ _) = _
      rw [(hSumIdx i hi').2]
  have hW0 : ∀ idx, lo ≤ idx → idx < hi → f0 idx = 1 →
      mem' (s.arrEnv rDst)
        (base + off0 + ((∑ j ∈ Finset.range idx, f0 j) - ∑ j ∈ Finset.range lo, f0 j)) =
        s.mem (s.arrEnv 0) idx := fun idx h1 h2 hf0 ↦ by
    have hi' : idx - lo < hi - lo := by omega
    have hEqIdx : lo + (idx - lo) = idx := by omega
    have hNz : f0 (lo + (idx - lo)) + f1 (lo + (idx - lo)) ≠ 0 := by rw [hEqIdx]; omega
    have hCondNz : condE.eval w s.mem s.arrEnv (Function.update s.env 15 (idx - lo)) ≠ 0 := by
      rw [(hCondSpec _ hi').2]; exact hNz
    have hPos : idxE.eval w s.mem s.arrEnv (Function.update s.env 15 (idx - lo)) =
        base + off0 + ((∑ j ∈ Finset.range idx, f0 j) - ∑ j ∈ Finset.range lo, f0 j) := by
      rw [(hIdxSpec _ hi' hNz).2.1, hEqIdx]; simp [hf0]
    rw [← hPos, hw' (idx - lo) (by rw [hCnt]; exact hi') hCondNz, hValEv _ hi', hEqIdx]
  have hW1 : ∀ idx, lo ≤ idx → idx < hi → f1 idx = 1 →
      mem' (s.arrEnv rDst)
        (base + off1 + ((∑ j ∈ Finset.range idx, f1 j) - ∑ j ∈ Finset.range lo, f1 j)) =
        s.mem (s.arrEnv 0) idx := fun idx h1 h2 hf1 ↦ by
    have hi' : idx - lo < hi - lo := by omega
    have hEqIdx : lo + (idx - lo) = idx := by omega
    have hD := hFDisj idx h1 h2
    have hf0z : f0 idx ≠ 1 := by omega
    have hNz : f0 (lo + (idx - lo)) + f1 (lo + (idx - lo)) ≠ 0 := by rw [hEqIdx]; omega
    have hCondNz : condE.eval w s.mem s.arrEnv (Function.update s.env 15 (idx - lo)) ≠ 0 := by
      rw [(hCondSpec _ hi').2]; exact hNz
    have hPos : idxE.eval w s.mem s.arrEnv (Function.update s.env 15 (idx - lo)) =
        base + off1 + ((∑ j ∈ Finset.range idx, f1 j) - ∑ j ∈ Finset.range lo, f1 j) := by
      rw [(hIdxSpec _ hi' hNz).2.1, hEqIdx]; simp [hf0z]
    rw [← hPos, hw' (idx - lo) (by rw [hCnt]; exact hi') hCondNz, hValEv _ hi', hEqIdx]
  refine ⟨mem', _, _, _, _, hEval, hW0, hW1,
    fun k hk1 hk2 ↦ by
      have hf0le : ∀ i, (if lo ≤ i ∧ i < hi then f0 i else 0) ≤ 1 := fun i ↦ by
        split_ifs with h
        · have := hFDisj i h.1 h.2; omega
        · omega
      -- Use `prefixSum_surj_range` on a masked copy `g0` agreeing with `f0` on `[lo, hi)`
      let g0 : ℕ → ℕ := fun i ↦ if i < hi then (if lo ≤ i then f0 i else 0) else 0
      have hg0_le : ∀ i, g0 i ≤ 1 := fun i ↦ by
        dsimp [g0]; split_ifs with h1 h2
        · have := hFDisj i h2 h1; omega
        · omega
        · omega
      have hDiffEq : ∀ m, lo ≤ m → m ≤ hi →
          (∑ j ∈ Finset.range m, g0 j) - ∑ j ∈ Finset.range lo, g0 j =
          (∑ j ∈ Finset.range m, f0 j) - ∑ j ∈ Finset.range lo, f0 j := by
        intro m hm1 hm2
        induction m with
        | zero =>
          have h0 : lo = 0 := by omega
          rw [h0]; simp
        | succ k ih =>
          by_cases hEq : lo = k + 1
          · rw [hEq]; simp
          · have h1 := ih (by omega) (by omega)
            have hm0 := prefixSum_mono (f := g0) (show lo ≤ k by omega)
            have hm1' := prefixSum_mono (f := f0) (show lo ≤ k by omega)
            rw [Finset.sum_range_succ, Finset.sum_range_succ]
            have hgk : g0 k = f0 k := by simp [g0, show k < hi by omega, show lo ≤ k by omega]
            omega
      rcases prefixSum_surj_range hg0_le hlo
          (by rw [hDiffEq hi hlo (le_refl hi)]; omega :
            k - (base + off0) < (∑ j ∈ Finset.range hi, g0 j) - ∑ j ∈ Finset.range lo, g0 j) with
        ⟨idx, h1, h2, h3, h4⟩
      have hf0Eq : f0 idx = 1 := by simpa [g0, h1, h2] using h3
      rw [hDiffEq idx h1 (le_of_lt h2)] at h4
      refine ⟨idx, h1, h2, hf0Eq, by omega, ?_⟩
      have hPos : base + off0 +
          ((∑ j ∈ Finset.range idx, f0 j) - ∑ j ∈ Finset.range lo, f0 j) = k := by omega
      rw [← hPos]; exact hW0 idx h1 h2 hf0Eq,
    fun k hk1 hk2 ↦ by
      let g1 : ℕ → ℕ := fun i ↦ if i < hi then (if lo ≤ i then f1 i else 0) else 0
      have hg1_le : ∀ i, g1 i ≤ 1 := fun i ↦ by
        dsimp [g1]; split_ifs with h1 h2
        · have := hFDisj i h2 h1; omega
        · omega
        · omega
      have hDiffEq : ∀ m, lo ≤ m → m ≤ hi →
          (∑ j ∈ Finset.range m, g1 j) - ∑ j ∈ Finset.range lo, g1 j =
          (∑ j ∈ Finset.range m, f1 j) - ∑ j ∈ Finset.range lo, f1 j := by
        intro m hm1 hm2
        induction m with
        | zero =>
          have h0 : lo = 0 := by omega
          rw [h0]; simp
        | succ k ih =>
          by_cases hEq : lo = k + 1
          · rw [hEq]; simp
          · have h1 := ih (by omega) (by omega)
            have hm0 := prefixSum_mono (f := g1) (show lo ≤ k by omega)
            have hm1' := prefixSum_mono (f := f1) (show lo ≤ k by omega)
            rw [Finset.sum_range_succ, Finset.sum_range_succ]
            have hgk : g1 k = f1 k := by simp [g1, show k < hi by omega, show lo ≤ k by omega]
            omega
      rcases prefixSum_surj_range hg1_le hlo
          (by rw [hDiffEq hi hlo (le_refl hi)]; omega :
            k - (base + off1) < (∑ j ∈ Finset.range hi, g1 j) - ∑ j ∈ Finset.range lo, g1 j) with
        ⟨idx, h1, h2, h3, h4⟩
      have hf1Eq : f1 idx = 1 := by simpa [g1, h1, h2] using h3
      rw [hDiffEq idx h1 (le_of_lt h2)] at h4
      refine ⟨idx, h1, h2, hf1Eq, by omega, ?_⟩
      have hPos : base + off1 +
          ((∑ j ∈ Finset.range idx, f1 j) - ∑ j ∈ Finset.range lo, f1 j) = k := by omega
      rw [← hPos]; exact hW1 idx h1 h2 hf1Eq,
    fun aid k hOut ↦ ho' aid k (by
      rcases hOut with hNe | hLt | hGe
      · exact Or.inl hNe
      · exact Or.inr fun i hi' hCondNz hIdxEq ↦ by
          rw [hCnt] at hi'
          have hNz : f0 (lo + i) + f1 (lo + i) ≠ 0 := by rw [← (hCondSpec i hi').2]; exact hCondNz
          have hR := (hIdxSpec i hi' hNz).2.2
          omega
      · exact Or.inr fun i hi' hCondNz hIdxEq ↦ by
          rw [hCnt] at hi'
          have hNz : f0 (lo + i) + f1 (lo + i) ≠ 0 := by rw [← (hCondSpec i hi').2]; exact hCondNz
          have hR := (hIdxSpec i hi' hNz).2.2
          omega),
    fun q ⟨hEq, i, hi', hCondNz, hIdxEq⟩ ↦ by
      rw [hCnt] at hi'
      have hNz : f0 (lo + i) + f1 (lo + i) ≠ 0 := by rw [← (hCondSpec i hi').2]; exact hCondNz
      have hR := (hIdxSpec i hi' hNz).2.2
      exact ⟨hEq, by omega, by omega⟩,
    fun q hR ↦ by
      rcases hR with hC | ⟨i, hi', hRc | ⟨_, hRi | hRv⟩⟩
      · simp at hC
      · simp only [condE, WExpr.reads_reg, WExpr.reads_load, WExpr.reads_binop] at hRc
        rcases hRc with (h | h) | (h | h)
        · simp at h
        · rw [h]; right; left; rfl
        · simp at h
        · rw [h]; right; right; right; left; rfl
      · rw [hCnt] at hi'
        simp only [idxE, WExpr.reads_const, WExpr.reads_reg, WExpr.reads_load, WExpr.reads_binop,
            WExpr.reads_ite] at hRi
        rcases hRi with hSh | (hC0 | hBr)
        · exact False.elim ((hShiftSpec i hi').2.2 q hSh)
        · rcases hC0 with h | h
          · simp at h
          · rw [h]; right; left; rfl
        · split_ifs at hBr
          · rcases hBr with (h | h) | ((h | h) | (h | h))
            · simp at h
            · rw [h]; right; right; right; right; right; rfl
            · simp at h
            · rw [h]; right; right; left; rfl
            · simp at h
            · rw [h]; right; right; left; rfl
          · rcases hBr with (h | h) | ((h | h) | (h | h))
            · simp at h
            · rw [h]; right; right; right; right; right; rfl
            · simp at h
            · rw [h]; right; right; right; right; left; rfl
            · simp at h
            · rw [h]; right; right; right; right; left; rfl
      · simp only [valE, WExpr.reads_reg, WExpr.reads_load, WExpr.reads_binop] at hRv
        rcases hRv with h | h
        · simp at h
        · rw [h]; left; rfl,
    by
      rw [hCnt, hCostC, hCostI, hCostV]
      simp only [WExpr.cost_reg]
      have hStep : 1 + 9 + (1 + shiftExpr.cost + 31) + 4 ≤ 48 := by omega
      have hMul : max 1 (hi - lo) * (1 + 9 + (1 + shiftExpr.cost + 31) + 4) ≤
          (hi - lo + 1) * 48 := Nat.mul_le_mul (by omega) hStep
      omega,
    by rw [hCostC, hCostI, hCostV]; simp; omega⟩

/-! ### Per-Part Scatter (`aggScatterPartProg`) and Level-Wide Scatter (`aggLevelScatterProg`) -/

/-- Per-part scatter subroutine executed inside `parFor 13 (.reg 2)`: scatters the active vertices
of part `p = env 13` into `nextActData` (`arr 26`) and the newly isolated vertices into `isoPool`
(`arr 11`, shifted by `isoPoolEnd = env 3`). -/
def aggScatterPartProg : PRAMProg :=
  .seq (.setReg 16 (.load 7 (.reg 13))) <|
  .seq (.setReg 17 (.sub (.load 7 (.add (.reg 13) (.const 1))) (.reg 16))) <|
  .seq (aggScatterTwoBucketsProg 26 14 15 16 17 24 (.const 0)) <|
  aggScatterTwoBucketsProg 11 18 19 20 21 25 (.reg 3)

/-- Level-wide scatter and `(isoStart, isoLen)` slot-table update pass:
1. Runs `aggScatterPartProg` in parallel across all `P = env 2` parts.
2. Computes `remShift = env 12 := P_final / (2 * P) = 2 ^ (t - (j + 1))`.
3. Writes `isoStart[(c * remShift) * (t + 1) + (j + 1)] := isoPoolEnd + newIsoOff[c]` and
   `isoLen[(c * remShift) * (t + 1) + (j + 1)] := childIsoLen[c]` for all `c < 2 * P`. -/
def aggLevelScatterProg : PRAMProg :=
  .seq (.parFor 13 (.reg 2) aggScatterPartProg) <|
  .seq (.setReg 12 (.div (.reg 7) (.reg 9))) <|
  .seq (.parWrite 15 (.reg 9) (.const 1) 12
    (.add (.mul (.mul (.reg 15) (.reg 12)) (.reg 6)) (.add (.reg 5) (.const 1)))
    (.add (.reg 3) (.load 25 (.reg 15)))) <|
  .parWrite 15 (.reg 9) (.const 1) 13
    (.add (.mul (.mul (.reg 15) (.reg 12)) (.reg 6)) (.add (.reg 5) (.const 1)))
    (.load 23 (.reg 15))

/-- Exact specification of `aggLevelScatterProg` on a CREW PRAM. -/
theorem eval_aggLevelScatterProg {w n t j P N_act isoPoolEnd nextNAct newIsoTotal : ℕ}
    {s : PRAMState} {f01 f11 f00 f10 actLen isoLenFn : ℕ → ℕ}
    (hjt : j < t) (hP : P = 2 ^ j)
    (hBound : 16 * (n + N_act + isoPoolEnd + 2 ^ t * (t + 1) + 2) < 2 ^ w)
    (he2 : s.env 2 = P) (he3 : s.env 3 = isoPoolEnd) (he5 : s.env 5 = j)
    (he6 : s.env 6 = t + 1) (he7 : s.env 7 = 2 ^ t) (he9 : s.env 9 = 2 * P)
    (hDisj : ∀ a ∈ [11, 12, 13, 26],
      ∀ b ∈ [0, 7, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26],
      a ≠ b → s.arrEnv a ≠ s.arrEnv b)
    (hOff0 : s.mem (s.arrEnv 7) 0 = 0)
    (hOffMono : ∀ p < P, s.mem (s.arrEnv 7) p ≤ s.mem (s.arrEnv 7) (p + 1))
    (hOffEnd : s.mem (s.arrEnv 7) P = N_act)
    (hActLt : ∀ idx < N_act, s.mem (s.arrEnv 0) idx < n)
    (hPart1 : ∀ idx < N_act, f01 idx + f11 idx + f00 idx + f10 idx = 1)
    (hFlg : ∀ idx < N_act,
      s.mem (s.arrEnv 14) idx = f01 idx ∧ s.mem (s.arrEnv 16) idx = f11 idx ∧
      s.mem (s.arrEnv 18) idx = f00 idx ∧ s.mem (s.arrEnv 20) idx = f10 idx)
    (hPre : ∀ i ≤ N_act,
      s.mem (s.arrEnv 15) i = ∑ idx ∈ Finset.range i, f01 idx ∧
      s.mem (s.arrEnv 17) i = ∑ idx ∈ Finset.range i, f11 idx ∧
      s.mem (s.arrEnv 19) i = ∑ idx ∈ Finset.range i, f00 idx ∧
      s.mem (s.arrEnv 21) i = ∑ idx ∈ Finset.range i, f10 idx)
    (hLens : ∀ p < P,
      let lo := s.mem (s.arrEnv 7) p
      let hi := s.mem (s.arrEnv 7) (p + 1)
      actLen (2 * p) = (∑ idx ∈ Finset.range hi, f01 idx) - ∑ idx ∈ Finset.range lo, f01 idx ∧
      actLen (2 * p + 1) = (∑ idx ∈ Finset.range hi, f11 idx) - ∑ idx ∈ Finset.range lo, f11 idx ∧
      isoLenFn (2 * p) = (∑ idx ∈ Finset.range hi, f00 idx) - ∑ idx ∈ Finset.range lo, f00 idx ∧
      isoLenFn (2 * p + 1) =
        (∑ idx ∈ Finset.range hi, f10 idx) - ∑ idx ∈ Finset.range lo, f10 idx)
    (hArr23 : ∀ c < 2 * P, s.mem (s.arrEnv 23) c = isoLenFn c)
    (hArrOff : ∀ c ≤ 2 * P,
      s.mem (s.arrEnv 24) c = ∑ i ∈ Finset.range c, actLen i ∧
      s.mem (s.arrEnv 25) c = ∑ i ∈ Finset.range c, isoLenFn i)
    (hTotAct : ∑ c ∈ Finset.range (2 * P), actLen c = nextNAct)
    (hTotIso : ∑ c ∈ Finset.range (2 * P), isoLenFn c = newIsoTotal)
    (hCons : nextNAct + newIsoTotal = N_act) :
    ∃ s' W D R T,
      Eval .crew w aggLevelScatterProg s s' W D R T ∧
      s'.scope = s.scope ∧ s'.nextArr = s.nextArr + 1 ∧
      (∀ r, r ≠ 12 → s'.env r = s.env r) ∧
      s'.arrEnv = s.arrEnv ∧
      (∀ aid k, aid ≠ s.arrEnv 26 → aid ≠ s.arrEnv 11 → aid ≠ s.arrEnv 12 → aid ≠ s.arrEnv 13 →
        s'.mem aid k = s.mem aid k) ∧
      (∀ k < isoPoolEnd, s'.mem (s.arrEnv 11) k = s.mem (s.arrEnv 11) k) ∧
      (∀ k, isoPoolEnd + newIsoTotal ≤ k → s'.mem (s.arrEnv 11) k = s.mem (s.arrEnv 11) k) ∧
      (∀ p < P,
        let lo := s.mem (s.arrEnv 7) p
        let hi := s.mem (s.arrEnv 7) (p + 1)
        let o0 := ∑ i ∈ Finset.range (2 * p), actLen i
        let o1 := ∑ i ∈ Finset.range (2 * p + 1), actLen i
        let o2 := ∑ i ∈ Finset.range (2 * p + 2), actLen i
        (∀ idx, lo ≤ idx → idx < hi → f01 idx = 1 →
          s'.mem (s.arrEnv 26)
            (o0 + ((∑ i ∈ Finset.range idx, f01 i) - ∑ i ∈ Finset.range lo, f01 i)) =
            s.mem (s.arrEnv 0) idx) ∧
        (∀ idx, lo ≤ idx → idx < hi → f11 idx = 1 →
          s'.mem (s.arrEnv 26)
            (o1 + ((∑ i ∈ Finset.range idx, f11 i) - ∑ i ∈ Finset.range lo, f11 i)) =
            s.mem (s.arrEnv 0) idx) ∧
        (∀ k, o0 ≤ k → k < o1 →
          ∃ idx, lo ≤ idx ∧ idx < hi ∧ f01 idx = 1 ∧
            o0 + ((∑ i ∈ Finset.range idx, f01 i) - ∑ i ∈ Finset.range lo, f01 i) = k ∧
            s'.mem (s.arrEnv 26) k = s.mem (s.arrEnv 0) idx) ∧
        (∀ k, o1 ≤ k → k < o2 →
          ∃ idx, lo ≤ idx ∧ idx < hi ∧ f11 idx = 1 ∧
            o1 + ((∑ i ∈ Finset.range idx, f11 i) - ∑ i ∈ Finset.range lo, f11 i) = k ∧
            s'.mem (s.arrEnv 26) k = s.mem (s.arrEnv 0) idx)) ∧
      (∀ p < P,
        let lo := s.mem (s.arrEnv 7) p
        let hi := s.mem (s.arrEnv 7) (p + 1)
        let o0 := isoPoolEnd + ∑ i ∈ Finset.range (2 * p), isoLenFn i
        let o1 := isoPoolEnd + ∑ i ∈ Finset.range (2 * p + 1), isoLenFn i
        let o2 := isoPoolEnd + ∑ i ∈ Finset.range (2 * p + 2), isoLenFn i
        (∀ idx, lo ≤ idx → idx < hi → f00 idx = 1 →
          s'.mem (s.arrEnv 11)
            (o0 + ((∑ i ∈ Finset.range idx, f00 i) - ∑ i ∈ Finset.range lo, f00 i)) =
            s.mem (s.arrEnv 0) idx) ∧
        (∀ idx, lo ≤ idx → idx < hi → f10 idx = 1 →
          s'.mem (s.arrEnv 11)
            (o1 + ((∑ i ∈ Finset.range idx, f10 i) - ∑ i ∈ Finset.range lo, f10 i)) =
            s.mem (s.arrEnv 0) idx) ∧
        (∀ k, o0 ≤ k → k < o1 →
          ∃ idx, lo ≤ idx ∧ idx < hi ∧ f00 idx = 1 ∧
            o0 + ((∑ i ∈ Finset.range idx, f00 i) - ∑ i ∈ Finset.range lo, f00 i) = k ∧
            s'.mem (s.arrEnv 11) k = s.mem (s.arrEnv 0) idx) ∧
        (∀ k, o1 ≤ k → k < o2 →
          ∃ idx, lo ≤ idx ∧ idx < hi ∧ f10 idx = 1 ∧
            o1 + ((∑ i ∈ Finset.range idx, f10 i) - ∑ i ∈ Finset.range lo, f10 i) = k ∧
            s'.mem (s.arrEnv 11) k = s.mem (s.arrEnv 0) idx)) ∧
      (∀ c < 2 * P,
        let slot := (c * 2 ^ (t - (j + 1))) * (t + 1) + (j + 1)
        s'.mem (s.arrEnv 12) slot = isoPoolEnd + ∑ i ∈ Finset.range c, isoLenFn i ∧
        s'.mem (s.arrEnv 13) slot = isoLenFn c) ∧
      (∀ idx, (∀ c < 2 * P, idx ≠ (c * 2 ^ (t - (j + 1))) * (t + 1) + (j + 1)) →
        s'.mem (s.arrEnv 12) idx = s.mem (s.arrEnv 12) idx ∧
        s'.mem (s.arrEnv 13) idx = s.mem (s.arrEnv 13) idx) ∧
      W ≤ 150 * (N_act + 2 * P + 1) ∧ D ≤ 200 := by
  have h2PPos : 1 ≤ 2 * P := by have := Nat.one_le_pow j 2 (by omega); omega
  have hPowDiv : 2 ^ t / (2 * P) = 2 ^ (t - (j + 1)) := by
    rw [hP, show 2 * 2 ^ j = 2 ^ (j + 1) by rw [pow_succ, mul_comm]]
    exact Nat.pow_div (by omega) (by omega)
  have hPowMul : 2 * P * 2 ^ (t - (j + 1)) = 2 ^ t := by
    rw [hP, show 2 * 2 ^ j = 2 ^ (j + 1) by rw [pow_succ, mul_comm], ← pow_add,
      show j + 1 + (t - (j + 1)) = t by omega]
  have h2PLe : 2 * P ≤ 2 ^ t := by
    have := Nat.one_le_pow (t - (j + 1)) 2 (by omega)
    nlinarith
  have h2PLeSlots : 2 * P ≤ 2 ^ t * (t + 1) :=
    le_trans h2PLe (Nat.le_mul_of_pos_right _ (by omega))
  -- Monotonicity of `actOff`
  have hOffLe : ∀ p ≤ P, s.mem (s.arrEnv 7) p ≤ N_act := fun p hp ↦ by
    have hM : ∀ q ≤ P, p ≤ q → s.mem (s.arrEnv 7) p ≤ s.mem (s.arrEnv 7) q := by
      intro q hq hpq
      induction q with
      | zero =>
        have hp0 : p = 0 := by omega
        rw [hp0]
      | succ k ih =>
        by_cases hEq : p = k + 1
        · subst hEq; exact le_refl _
        · exact le_trans (ih (by omega) (by omega)) (hOffMono k (by omega))
    exact hOffEnd ▸ hM P (le_refl P) hp
  have hPreLeN : ∀ (g : ℕ → ℕ), (∀ idx < N_act, g idx ≤ 1) → ∀ i ≤ N_act,
      ∑ idx ∈ Finset.range i, g idx ≤ i := fun g hg i hi ↦ by
    calc ∑ idx ∈ Finset.range i, g idx
        ≤ ∑ _idx ∈ Finset.range i, 1 := Finset.sum_le_sum fun idx hidx ↦
          hg idx (lt_of_lt_of_le (Finset.mem_range.mp hidx) hi)
      _ = i := by simp
  -- Step 1: `parFor 13 (.reg 2) aggScatterPartProg`
  let loP : ℕ → ℕ := fun p ↦ s.mem (s.arrEnv 7) p
  let hiP : ℕ → ℕ := fun p ↦ s.mem (s.arrEnv 7) (p + 1)
  let actOffP : ℕ → ℕ := fun c ↦ ∑ i ∈ Finset.range c, actLen i
  let isoOffP : ℕ → ℕ := fun c ↦ ∑ i ∈ Finset.range c, isoLenFn i
  let Post : ℕ → PRAMState → Prop := fun p st ↦
    p < P →
      let lo := loP p; let hi := hiP p
      (∀ idx, lo ≤ idx → idx < hi → f01 idx = 1 →
        st.mem (s.arrEnv 26)
          (actOffP (2 * p) + ((∑ i ∈ Finset.range idx, f01 i) - ∑ i ∈ Finset.range lo, f01 i)) =
          s.mem (s.arrEnv 0) idx) ∧
      (∀ idx, lo ≤ idx → idx < hi → f11 idx = 1 →
        st.mem (s.arrEnv 26)
          (actOffP (2 * p + 1) + ((∑ i ∈ Finset.range idx, f11 i) - ∑ i ∈ Finset.range lo, f11 i)) =
          s.mem (s.arrEnv 0) idx) ∧
      (∀ k, actOffP (2 * p) ≤ k → k < actOffP (2 * p + 1) →
        ∃ idx, lo ≤ idx ∧ idx < hi ∧ f01 idx = 1 ∧
          actOffP (2 * p) + ((∑ i ∈ Finset.range idx, f01 i) - ∑ i ∈ Finset.range lo, f01 i) = k ∧
          st.mem (s.arrEnv 26) k = s.mem (s.arrEnv 0) idx) ∧
      (∀ k, actOffP (2 * p + 1) ≤ k → k < actOffP (2 * p + 2) →
        ∃ idx, lo ≤ idx ∧ idx < hi ∧ f11 idx = 1 ∧
          actOffP (2 * p + 1) +
            ((∑ i ∈ Finset.range idx, f11 i) - ∑ i ∈ Finset.range lo, f11 i) = k ∧
          st.mem (s.arrEnv 26) k = s.mem (s.arrEnv 0) idx) ∧
      (∀ idx, lo ≤ idx → idx < hi → f00 idx = 1 →
        st.mem (s.arrEnv 11)
          (isoPoolEnd + isoOffP (2 * p) +
            ((∑ i ∈ Finset.range idx, f00 i) - ∑ i ∈ Finset.range lo, f00 i)) =
          s.mem (s.arrEnv 0) idx) ∧
      (∀ idx, lo ≤ idx → idx < hi → f10 idx = 1 →
        st.mem (s.arrEnv 11)
          (isoPoolEnd + isoOffP (2 * p + 1) +
            ((∑ i ∈ Finset.range idx, f10 i) - ∑ i ∈ Finset.range lo, f10 i)) =
          s.mem (s.arrEnv 0) idx) ∧
      (∀ k, isoPoolEnd + isoOffP (2 * p) ≤ k → k < isoPoolEnd + isoOffP (2 * p + 1) →
        ∃ idx, lo ≤ idx ∧ idx < hi ∧ f00 idx = 1 ∧
          isoPoolEnd + isoOffP (2 * p) +
            ((∑ i ∈ Finset.range idx, f00 i) - ∑ i ∈ Finset.range lo, f00 i) = k ∧
          st.mem (s.arrEnv 11) k = s.mem (s.arrEnv 0) idx) ∧
      (∀ k, isoPoolEnd + isoOffP (2 * p + 1) ≤ k → k < isoPoolEnd + isoOffP (2 * p + 2) →
        ∃ idx, lo ≤ idx ∧ idx < hi ∧ f10 idx = 1 ∧
          isoPoolEnd + isoOffP (2 * p + 1) +
            ((∑ i ∈ Finset.range idx, f10 i) - ∑ i ∈ Finset.range lo, f10 i) = k ∧
          st.mem (s.arrEnv 11) k = s.mem (s.arrEnv 0) idx)
  let Tb : ℕ → ArrId × ℕ → Prop := fun p q ↦
    (q.1 = s.arrEnv 26 ∧ actOffP (2 * p) ≤ q.2 ∧ q.2 < actOffP (2 * p + 2)) ∨
    (q.1 = s.arrEnv 11 ∧ isoPoolEnd + isoOffP (2 * p) ≤ q.2 ∧
      q.2 < isoPoolEnd + isoOffP (2 * p + 2))
  let Rb : ℕ → ArrId × ℕ → Prop := fun _ q ↦
    q.1 = s.arrEnv 0 ∨ q.1 = s.arrEnv 7 ∨ q.1 = s.arrEnv 14 ∨ q.1 = s.arrEnv 15 ∨
    q.1 = s.arrEnv 16 ∨ q.1 = s.arrEnv 17 ∨ q.1 = s.arrEnv 18 ∨ q.1 = s.arrEnv 19 ∨
    q.1 = s.arrEnv 20 ∨ q.1 = s.arrEnv 21 ∨ q.1 = s.arrEnv 24 ∨ q.1 = s.arrEnv 25
  rcases Eval.parFor_of_spec (mode := .crew) (w := w) (var := 13) (countExpr := .reg 2)
      (body := aggScatterPartProg) (s := s) (WExpr.fits_reg (by rw [he2]; omega))
      Post (fun p ↦ 130 * (hiP p - loP p + 1)) (fun _ ↦ 120) Rb Tb
      (fun p hp ↦ by
        have hpP : p < P := by simpa [he2] using hp
        have hloHi : loP p ≤ hiP p := hOffMono p hpP
        have hhiN : hiP p ≤ N_act := hOffLe (p + 1) (by omega)
        let st0 : PRAMState :=
          { s with
            env := Function.update s.env 13 p
            scope := p :: s.nextArr :: s.scope
            nextArr := 0 }
        let st1 : PRAMState := st0.setReg 16 (loP p)
        have hS1 : Eval .crew w (.setReg 16 (.load 7 (.reg 13))) st0 st1 2 2 _ _ :=
          Eval.setReg_eq
            (WExpr.fits_load (WExpr.fits_reg (by simp [st0]; omega))
              (by
                simp only [WExpr.eval_reg, st0, Function.update_self]
                change loP p < 2 ^ w; omega))
            (by simp [st0, loP]) (by funext q; rfl)
        let st2 : PRAMState := st1.setReg 17 (hiP p - loP p)
        have hS2 : Eval .crew w (.setReg 17 (.sub (.load 7 (.add (.reg 13) (.const 1))) (.reg 16)))
            st1 st2 6 6 _ _ :=
          Eval.setReg_eq
            (WExpr.fits_sub
              (WExpr.fits_load
                (WExpr.fits_add (WExpr.fits_reg (by simp [st1, st0]; omega))
                  (WExpr.fits_const (c := 1) (by omega))
                  (by simp [st1, st0]; omega))
                (by
                  simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_add,
                      st1, PRAMState.setReg_mem, PRAMState.setReg_env, PRAMState.setReg_arrEnv, st0,
                      Function.update_of_ne (by decide : (13 : ℕ) ≠ 16), Function.update_self]
                  change hiP p < 2 ^ w; omega))
              (WExpr.fits_reg (by simp [st1]; omega)))
            (by simp [st1, st0, hiP, loP])
            (by funext q; rfl)
        have hActOff2Le : actOffP (2 * p + 2) ≤ nextNAct := by
          rw [← hTotAct]; exact prefixSum_mono (show 2 * p + 2 ≤ 2 * P by omega)
        have hIsoOff2Le : isoOffP (2 * p + 2) ≤ newIsoTotal := by
          rw [← hTotIso]; exact prefixSum_mono (show 2 * p + 2 ≤ 2 * P by omega)
        have hAct1Eq : actOffP (2 * p + 1) = actOffP (2 * p) +
            ((∑ i ∈ Finset.range (hiP p), f01 i) - ∑ i ∈ Finset.range (loP p), f01 i) := by
          dsimp only [actOffP]; rw [Finset.sum_range_succ, (hLens p hpP).1]
        have hAct2Eq : actOffP (2 * p + 2) = actOffP (2 * p + 1) +
            ((∑ i ∈ Finset.range (hiP p), f11 i) - ∑ i ∈ Finset.range (loP p), f11 i) := by
          dsimp only [actOffP]; rw [Finset.sum_range_succ, (hLens p hpP).2.1]
        have hIso1Eq : isoOffP (2 * p + 1) = isoOffP (2 * p) +
            ((∑ i ∈ Finset.range (hiP p), f00 i) - ∑ i ∈ Finset.range (loP p), f00 i) := by
          dsimp only [isoOffP]; rw [Finset.sum_range_succ, (hLens p hpP).2.2.1]
        have hIso2Eq : isoOffP (2 * p + 2) = isoOffP (2 * p + 1) +
            ((∑ i ∈ Finset.range (hiP p), f10 i) - ∑ i ∈ Finset.range (loP p), f10 i) := by
          dsimp only [isoOffP]; rw [Finset.sum_range_succ, (hLens p hpP).2.2.2]
        rcases eval_aggScatterTwoBucketsProg (w := w) (n := n) (P := P) (p := p) (lo := loP p)
            (hi := hiP p) (base := 0) (off0 := actOffP (2 * p)) (off1 := actOffP (2 * p + 1))
            (off2 := actOffP (2 * p + 2)) (rDst := 26) (rF0 := 14) (rP0 := 15) (rF1 := 16)
            (rP1 := 17) (rOff := 24) (shiftExpr := .const 0) (s := st2) (f0 := f01) (f1 := f11)
            hpP hloHi (by omega)
            (by simp [st2, st1, st0])
            (by simp [st2, st1]) (by simp [st2])
            (by decide)
            (fun i _ ↦ ⟨WExpr.fits_const (c := 0) (by omega), rfl,
              fun _ h ↦ by simp at h⟩)
            (fun idx _ h2 ↦ hActLt idx (by omega))
            (fun idx _ h2 ↦ by have := hPart1 idx (by omega); omega)
            (fun idx _ h2 ↦ ⟨(hFlg idx (by omega)).1, (hFlg idx (by omega)).2.1⟩)
            (fun idx _ h2 ↦ ⟨(hPre idx (by omega)).1, (hPre idx (by omega)).2.1⟩)
            ⟨hPreLeN f01 (fun idx hi ↦ by have := hPart1 idx hi; omega) (hiP p) hhiN,
             hPreLeN f11 (fun idx hi ↦ by have := hPart1 idx hi; omega) (hiP p) hhiN⟩
            (hArrOff (2 * p) (by omega)).1 (hArrOff (2 * p + 1) (by omega)).1
            hAct1Eq hAct2Eq with
          ⟨mem3, W3, D3, R3, T3, hS3, hA0, hA1, hAs0, hAs1, hPres3, hT3, hR3, hW3, hD3⟩
        let st3 : PRAMState := { st2 with mem := mem3 }
        have hPres3Reg : ∀ r ∈ [0, 11, 18, 19, 20, 21, 25], ∀ k,
            mem3 (s.arrEnv r) k = s.mem (s.arrEnv r) k := fun r hr k ↦
          hPres3 (s.arrEnv r) k (Or.inl (hDisj 26 (by decide) r (by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
            rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp) (by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)).symm)
        rcases eval_aggScatterTwoBucketsProg (w := w) (n := n) (P := P) (p := p) (lo := loP p)
            (hi := hiP p) (base := isoPoolEnd) (off0 := isoOffP (2 * p))
            (off1 := isoOffP (2 * p + 1)) (off2 := isoOffP (2 * p + 2))
            (rDst := 11) (rF0 := 18) (rP0 := 19) (rF1 := 20) (rP1 := 21) (rOff := 25)
            (shiftExpr := .reg 3) (s := st3) (f0 := f00) (f1 := f10)
            hpP hloHi (by omega)
            (by simp [st3, st2, st1, st0])
            (by simp [st3, st2, st1]) (by simp [st3, st2])
            (by decide)
            (fun i _ ↦ ⟨WExpr.fits_reg (by simp [st3, st2, st1, st0, he3]; omega),
              by simp [st3, st2, st1, st0, he3],
              fun _ h ↦ by simp at h⟩)
            (fun idx _ h2 ↦ by
              change mem3 (s.arrEnv 0) idx < n
              rw [hPres3Reg 0 (by decide)]; exact hActLt idx (by omega))
            (fun idx _ h2 ↦ by have := hPart1 idx (by omega); omega)
            (fun idx _ h2 ↦ by
              change mem3 (s.arrEnv 18) idx = _ ∧ mem3 (s.arrEnv 20) idx = _
              rw [hPres3Reg 18 (by decide), hPres3Reg 20 (by decide)]
              exact ⟨(hFlg idx (by omega)).2.2.1, (hFlg idx (by omega)).2.2.2⟩)
            (fun idx _ h2 ↦ by
              change mem3 (s.arrEnv 19) idx = _ ∧ mem3 (s.arrEnv 21) idx = _
              rw [hPres3Reg 19 (by decide), hPres3Reg 21 (by decide)]
              exact ⟨(hPre idx (by omega)).2.2.1, (hPre idx (by omega)).2.2.2⟩)
            ⟨hPreLeN f00 (fun idx hi ↦ by have := hPart1 idx hi; omega) (hiP p) hhiN,
             hPreLeN f10 (fun idx hi ↦ by have := hPart1 idx hi; omega) (hiP p) hhiN⟩
            (by
              change mem3 (s.arrEnv 25) (2 * p) = _
              rw [hPres3Reg 25 (by decide)]; exact (hArrOff (2 * p) (by omega)).2)
            (by
              change mem3 (s.arrEnv 25) (2 * p + 1) = _
              rw [hPres3Reg 25 (by decide)]; exact (hArrOff (2 * p + 1) (by omega)).2)
            hIso1Eq hIso2Eq with
          ⟨mem4, W4, D4, R4, T4, hS4, hI0, hI1, hIs0, hIs1, hPres4, hT4, hR4, hW4, hD4⟩
        let st4 : PRAMState := { st3 with mem := mem4 }
        have hPres4_26 : ∀ k, mem4 (s.arrEnv 26) k = mem3 (s.arrEnv 26) k := fun k ↦
          hPres4 (s.arrEnv 26) k
            (Or.inl (hDisj 11 (by decide) 26 (by decide) (by omega)).symm)
        have h0_eq3 : ∀ idx, mem3 (s.arrEnv 0) idx = s.mem (s.arrEnv 0) idx :=
          fun idx ↦ hPres3Reg 0 (by decide) idx
        refine ⟨by omega, st4, _, _, _, _, Eval.seq hS1 (Eval.seq hS2 (Eval.seq hS3 hS4)),
          fun _ ↦ ⟨
            fun idx h1 h2 hf ↦ by
              change mem4 (s.arrEnv 26) _ = _; rw [hPres4_26]
              have h := hA0 idx h1 h2 hf
              simpa [st2, st1, st0] using h,
            fun idx h1 h2 hf ↦ by
              change mem4 (s.arrEnv 26) _ = _; rw [hPres4_26]
              have h := hA1 idx h1 h2 hf
              simpa [st2, st1, st0] using h,
            fun k hk1 hk2 ↦ by
              rcases hAs0 k (by omega) (by omega) with ⟨idx, a1, a2, a3, a4, a5⟩
              exact ⟨idx, a1, a2, a3, by omega, by
                change mem4 (s.arrEnv 26) k = _; rw [hPres4_26]; exact a5⟩,
            fun k hk1 hk2 ↦ by
              rcases hAs1 k (by omega) (by omega) with ⟨idx, a1, a2, a3, a4, a5⟩
              exact ⟨idx, a1, a2, a3, by omega, by
                change mem4 (s.arrEnv 26) k = _; rw [hPres4_26]; exact a5⟩,
            fun idx h1 h2 hf ↦ (hI0 idx h1 h2 hf).trans (h0_eq3 idx),
            fun idx h1 h2 hf ↦ (hI1 idx h1 h2 hf).trans (h0_eq3 idx),
            fun k hk1 hk2 ↦ by
              rcases hIs0 k hk1 hk2 with ⟨idx, a1, a2, a3, a4, a5⟩
              exact ⟨idx, a1, a2, a3, a4, a5.trans (h0_eq3 idx)⟩,
            fun k hk1 hk2 ↦ by
              rcases hIs1 k hk1 hk2 with ⟨idx, a1, a2, a3, a4, a5⟩
              exact ⟨idx, a1, a2, a3, a4, a5.trans (h0_eq3 idx)⟩⟩,
          by omega, by omega,
          fun q hRq ↦ by
            rcases hRq with h1 | h2 | h3 | h4
            · simp only [WExpr.reads_reg, WExpr.reads_load] at h1
              rcases h1 with h | h
              · simp at h
              · rw [h]; right; left; rfl
            · simp only [WExpr.reads_const, WExpr.reads_reg, WExpr.reads_load,
                WExpr.reads_binop] at h2
              rcases h2 with (h | h) | h
              · simp at h
              · rw [h]; right; left; rfl
              · simp at h
            · rcases hR3 q h3 with h | h | h | h | h | h
              · exact Or.inl h
              · exact Or.inr (Or.inr (Or.inl h))
              · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                  (Or.inr (Or.inr (Or.inl h))))))))))
            · rcases hR4 q h4 with h | h | h | h | h | h
              · exact Or.inl h
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                  (Or.inr (Or.inl h))))))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                  (Or.inr (Or.inl h)))))))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                  (Or.inr (Or.inr (Or.inr h))))))))))
          ,
          fun q hTq ↦ by
            rcases hTq with h1 | h2 | h3 | h4
            · exact False.elim h1
            · exact False.elim h2
            · rcases hT3 q h3 with ⟨ha, hb, hc⟩
              exact Or.inl ⟨ha, by omega, by omega⟩
            · exact Or.inr (hT4 q h4)⟩)
      (fun p₁ h1 p₂ h2 hne q ⟨hT1, hT2⟩ ↦ by
        rcases hT1 with ⟨ha1, hb1, hc1⟩ | ⟨ha1, hb1, hc1⟩ <;>
          rcases hT2 with ⟨ha2, hb2, hc2⟩ | ⟨ha2, hb2, hc2⟩
        · dsimp only [actOffP] at hb1 hc1 hb2 hc2
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have := prefixSum_mono (f := actLen) (show 2 * p₁ + 2 ≤ 2 * p₂ by omega); omega
          · have := prefixSum_mono (f := actLen) (show 2 * p₂ + 2 ≤ 2 * p₁ by omega); omega
        · exact hDisj 26 (by decide) 11 (by decide) (by omega) (ha1.symm.trans ha2)
        · exact hDisj 11 (by decide) 26 (by decide) (by omega) (ha1.symm.trans ha2)
        · dsimp only [isoOffP] at hb1 hc1 hb2 hc2
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have := prefixSum_mono (f := isoLenFn) (show 2 * p₁ + 2 ≤ 2 * p₂ by omega); omega
          · have := prefixSum_mono (f := isoLenFn) (show 2 * p₂ + 2 ≤ 2 * p₁ by omega); omega)
      (fun _ _ _ _ _ q ⟨hR1, hT2⟩ ↦ by
        have hNotEq : ∀ a ∈ [11, 26], ∀ b ∈ [0, 7, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25],
            s.arrEnv a ≠ s.arrEnv b := fun a ha b hb ↦
          hDisj a (by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at ha ⊢
            rcases ha with rfl | rfl <;> simp)
            b (by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hb ⊢
            rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              simp)
            (by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
            rcases ha with rfl | rfl <;>
              rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                rfl <;>
              omega)
        rcases hT2 with ⟨ha2, _⟩ | ⟨ha2, _⟩ <;>
          rcases hR1 with h | h | h | h | h | h | h | h | h | h | h | h
        all_goals first
          | exact hNotEq 26 (by decide) _ (by decide) (ha2.symm.trans h)
          | exact hNotEq 11 (by decide) _ (by decide) (ha2.symm.trans h)) with
    ⟨mem1, stP, W1, D1, R1, T1, hE1, hPost, hw1, ho1, hW1, hD1, _, _⟩
  have hCnt1 : (WExpr.reg 2).eval w s.mem s.arrEnv s.env = P := he2
  rw [hCnt1] at hPost hw1 ho1 hW1 hD1
  let s1 : PRAMState := { s with mem := mem1, nextArr := s.nextArr + 1 }
  have hPres1Other : ∀ aid k, aid ≠ s.arrEnv 26 → aid ≠ s.arrEnv 11 → mem1 aid k = s.mem aid k :=
    fun aid k h26 h11 ↦ ho1 aid k fun p _ ht ↦ by
      rcases ht with ⟨ha, _⟩ | ⟨ha, _⟩
      · exact h26 ha
      · exact h11 ha
  have hPres1IsoLo : ∀ k < isoPoolEnd, mem1 (s.arrEnv 11) k = s.mem (s.arrEnv 11) k := fun k hk ↦
    ho1 (s.arrEnv 11) k fun p _ ht ↦ by
      rcases ht with ⟨ha, _⟩ | ⟨_, hb, _⟩
      · exact hDisj 11 (by decide) 26 (by decide) (by omega) ha
      · omega
  have hPres1IsoHi : ∀ k, isoPoolEnd + newIsoTotal ≤ k →
      mem1 (s.arrEnv 11) k = s.mem (s.arrEnv 11) k := fun k hk ↦
    ho1 (s.arrEnv 11) k fun p hp ht ↦ by
      rcases ht with ⟨ha, _⟩ | ⟨_, _, hc⟩
      · exact hDisj 11 (by decide) 26 (by decide) (by omega) ha
      · dsimp only [isoOffP] at hc
        have := prefixSum_mono (f := isoLenFn) (show 2 * p + 2 ≤ 2 * P by omega)
        rw [hTotIso] at this; omega
  -- Step 2: `setReg 12 := P_final / (2 * P) = 2 ^ (t - (j + 1))`
  let remShift := 2 ^ (t - (j + 1))
  let s2 : PRAMState := s1.setReg 12 remShift
  have h2tLe : 2 ^ t ≤ 2 ^ t * (t + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hE2 : Eval .crew w (.setReg 12 (.div (.reg 7) (.reg 9))) s1 s2 3 3 _ _ :=
    Eval.setReg_eq
      (WExpr.fits_div (WExpr.fits_reg (by simp [s1, he7]; omega))
        (WExpr.fits_reg (by simp [s1, he9]; omega)) (by simp [s1, he9]; omega))
      (by simp [s1, he7, he9, hPowDiv, remShift])
      (by funext q; rfl)
  -- Helper for the slot index expression `(c * remShift) * (t + 1) + (j + 1)`
  let slotE : WExpr := .add (.mul (.mul (.reg 15) (.reg 12)) (.reg 6)) (.add (.reg 5) (.const 1))
  have hSlotCost : slotE.cost = 9 := rfl
  have hSlotSpec : ∀ (st : PRAMState),
      st.env 12 = remShift → st.env 6 = t + 1 → st.env 5 = j →
      ∀ c < 2 * P,
        slotE.Fits w st.mem st.arrEnv (Function.update st.env 15 c) ∧
        slotE.eval w st.mem st.arrEnv (Function.update st.env 15 c) =
          (c * remShift) * (t + 1) + (j + 1) := by
    intro st h12 h6 h5 c hc
    have hCR : c * remShift < 2 ^ t := by
      have h1 : (c + 1) * remShift ≤ 2 * P * remShift := Nat.mul_le_mul_right remShift hc
      have hPos : 1 ≤ remShift := Nat.one_le_pow _ 2 (by omega)
      rw [hPowMul, Nat.add_mul, one_mul] at h1; omega
    have hBoundSlot : (c * remShift) * (t + 1) + (j + 1) < 2 ^ t * (t + 1) := by
      have h1 : (c * remShift + 1) * (t + 1) ≤ 2 ^ t * (t + 1) := Nat.mul_le_mul_right (t + 1) hCR
      rw [Nat.add_mul, one_mul] at h1; omega
    have hM1F : (WExpr.mul (.reg 15) (.reg 12)).Fits w st.mem st.arrEnv
        (Function.update st.env 15 c) :=
      WExpr.fits_mul (WExpr.fits_reg (by simp; omega))
        (WExpr.fits_reg (by
          simp only [Function.update_of_ne (by decide : (12 : ℕ) ≠ 15), h12]
          have hLe := Nat.le_mul_of_pos_left remShift h2PPos
          rw [hPowMul] at hLe; omega))
        (by
          simp only [WExpr.eval_reg, Function.update_self,
              Function.update_of_ne (by decide : (12 : ℕ) ≠ 15), h12]; omega)
    have hM2F : (WExpr.mul (.mul (.reg 15) (.reg 12)) (.reg 6)).Fits w st.mem st.arrEnv
        (Function.update st.env 15 c) :=
      WExpr.fits_mul hM1F
        (WExpr.fits_reg (by
          simp only [Function.update_of_ne (by decide : (6 : ℕ) ≠ 15), h6]
          have := Nat.le_mul_of_pos_left (t + 1) (Nat.pow_pos (a := 2) (n := t) (by omega))
          omega))
        (by
          simp only [WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_mul, Function.update_self,
              Function.update_of_ne (by decide : (12 : ℕ) ≠ 15),
              Function.update_of_ne (by decide : (6 : ℕ) ≠ 15), h12, h6]; omega)
    have hA1F : (WExpr.add (.reg 5) (.const 1)).Fits w st.mem st.arrEnv
        (Function.update st.env 15 c) :=
      WExpr.fits_add
        (WExpr.fits_reg (by
          simp only [Function.update_of_ne (by decide : (5 : ℕ) ≠ 15), h5]
          have := Nat.le_mul_of_pos_left (t + 1) (Nat.pow_pos (a := 2) (n := t) (by omega))
          omega))
        (WExpr.fits_const (c := 1) (by omega))
        (by
          simp only [WExpr.eval_const, WExpr.eval_reg,
              Function.update_of_ne (by decide : (5 : ℕ) ≠ 15), h5]
          have := Nat.le_mul_of_pos_left (t + 1) (Nat.pow_pos (a := 2) (n := t) (by omega))
          omega)
    refine ⟨WExpr.fits_add hM2F hA1F (by
      simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_mul,
          WordBinOp.eval_add, Function.update_self,
          Function.update_of_ne (by decide : (12 : ℕ) ≠ 15),
          Function.update_of_ne (by decide : (6 : ℕ) ≠ 15),
          Function.update_of_ne (by decide : (5 : ℕ) ≠ 15), h12, h6, h5]; omega),
      by simp [slotE, h12, h6, h5]⟩
  have hSlotInj : ∀ c₁ c₂ : ℕ,
      (c₁ * remShift) * (t + 1) + (j + 1) = (c₂ * remShift) * (t + 1) + (j + 1) → c₁ = c₂ := by
    intro c₁ c₂ hEq
    have h1 : (c₁ * remShift) * (t + 1) = (c₂ * remShift) * (t + 1) := by omega
    have h2 : c₁ * remShift = c₂ * remShift := Nat.eq_of_mul_eq_mul_right (by omega) h1
    exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by omega)) h2
  -- Step 3: write `isoStart` (`arr 12`)
  have hPres1_25 : ∀ c ≤ 2 * P, mem1 (s.arrEnv 25) c = isoOffP c := fun c hc ↦
    (hPres1Other _ c (hDisj 26 (by decide) 25 (by decide) (by omega)).symm
      (hDisj 11 (by decide) 25 (by decide) (by omega)).symm).trans (hArrOff c hc).2
  have hPres1_23 : ∀ c < 2 * P, mem1 (s.arrEnv 23) c = isoLenFn c := fun c hc ↦
    (hPres1Other _ c (hDisj 26 (by decide) 23 (by decide) (by omega)).symm
      (hDisj 11 (by decide) 23 (by decide) (by omega)).symm).trans (hArr23 c hc)
  rcases Eval.parWrite_exists (mode := .crew) (w := w) (var := 15) (arrReg := 12)
      (countExpr := .reg 9) (condExpr := .const 1) (idxExpr := slotE)
      (valExpr := .add (.reg 3) (.load 25 (.reg 15))) (s := s2)
      (WExpr.fits_reg (by simp [s2, s1, he9]; omega))
      (fun c hc ↦ by
        have hc' : c < 2 * P := by simpa [s2, s1, he9] using hc
        have hIsoLe : isoOffP c ≤ newIsoTotal := by
          rw [← hTotIso]; exact prefixSum_mono (by omega)
        refine ⟨by omega, WExpr.fits_const (c := 1) (by omega), fun _ ↦
          ⟨(hSlotSpec s2 (by simp [s2]) (by simp [s2, s1, he6])
            (by simp [s2, s1, he5]) c hc').1,
           WExpr.fits_add (WExpr.fits_reg (by simp [s2, s1, he3]; omega))
            (WExpr.fits_load (WExpr.fits_reg (by simp; omega)) (by
              simp only [WExpr.eval_reg, Function.update_self, s2, PRAMState.setReg_mem,
                  PRAMState.setReg_env, PRAMState.setReg_arrEnv, s1]
              rw [hPres1_25 c (le_of_lt hc')]; omega))
            (by
              simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self,
                  Function.update_of_ne (by decide : (3 : ℕ) ≠ 15), s2, PRAMState.setReg_mem,
                  PRAMState.setReg_env, PRAMState.setReg_arrEnv, s1]
              change s.env 3 + mem1 (s.arrEnv 25) c < 2 ^ w
              rw [he3, hPres1_25 c (le_of_lt hc')]; omega)⟩⟩)
      (fun c₁ h1 c₂ h2 _ _ hEq ↦ by
        have h1' : c₁ < 2 * P := by simpa [s2, s1, he9] using h1
        have h2' : c₂ < 2 * P := by simpa [s2, s1, he9] using h2
        rw [(hSlotSpec s2 (by simp [s2]) (by simp [s2, s1, he6])
            (by simp [s2, s1, he5]) c₁ h1').2,
          (hSlotSpec s2 (by simp [s2]) (by simp [s2, s1, he6])
            (by simp [s2, s1, he5]) c₂ h2').2] at hEq
        exact hSlotInj c₁ c₂ hEq) with
    ⟨mem3, hE3, hw3, ho3⟩
  let s3 : PRAMState := { s2 with mem := mem3 }
  have hPres3_ne12 : ∀ aid k, aid ≠ s.arrEnv 12 → mem3 aid k = mem1 aid k := fun aid k hne ↦
    ho3 aid k (Or.inl hne)
  -- Step 4: write `isoLen` (`arr 13`)
  rcases Eval.parWrite_exists (mode := .crew) (w := w) (var := 15) (arrReg := 13)
      (countExpr := .reg 9) (condExpr := .const 1) (idxExpr := slotE)
      (valExpr := .load 23 (.reg 15)) (s := s3)
      (WExpr.fits_reg (by simp [s3, s2, s1, he9]; omega))
      (fun c hc ↦ by
        have hc' : c < 2 * P := by simpa [s3, s2, s1, he9] using hc
        have hLenLe : isoLenFn c ≤ newIsoTotal := by
          rw [← hTotIso]
          exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr hc')
        refine ⟨by omega, WExpr.fits_const (c := 1) (by omega), fun _ ↦
          ⟨(hSlotSpec s3 (by simp [s3, s2])
            (by simp [s3, s2, s1, he6])
            (by simp [s3, s2, s1, he5]) c hc').1,
           WExpr.fits_load (WExpr.fits_reg (by simp; omega)) (by
              simp only [WExpr.eval_reg, Function.update_self, s3, s2, PRAMState.setReg_env,
                  PRAMState.setReg_arrEnv, s1]
              rw [hPres3_ne12 _ c (hDisj 12 (by decide) 23 (by decide) (by omega)).symm,
                hPres1_23 c hc']; omega)⟩⟩)
      (fun c₁ h1 c₂ h2 _ _ hEq ↦ by
        have h1' : c₁ < 2 * P := by simpa [s3, s2, s1, he9] using h1
        have h2' : c₂ < 2 * P := by simpa [s3, s2, s1, he9] using h2
        rw [(hSlotSpec s3 (by simp [s3, s2])
            (by simp [s3, s2, s1, he6])
            (by simp [s3, s2, s1, he5]) c₁ h1').2,
          (hSlotSpec s3 (by simp [s3, s2])
            (by simp [s3, s2, s1, he6])
            (by simp [s3, s2, s1, he5]) c₂ h2').2] at hEq
        exact hSlotInj c₁ c₂ hEq) with
    ⟨mem4, hE4, hw4, ho4⟩
  let s4 : PRAMState := { s3 with mem := mem4 }
  have hPres4_ne13 : ∀ aid k, aid ≠ s.arrEnv 13 → mem4 aid k = mem3 aid k := fun aid k hne ↦
    ho4 aid k (Or.inl hne)
  have hMem4_26 : ∀ k, mem4 (s.arrEnv 26) k = mem1 (s.arrEnv 26) k := fun k ↦
    (hPres4_ne13 _ k (hDisj 13 (by decide) 26 (by decide) (by omega)).symm).trans
      (hPres3_ne12 _ k (hDisj 12 (by decide) 26 (by decide) (by omega)).symm)
  have hMem4_11 : ∀ k, mem4 (s.arrEnv 11) k = mem1 (s.arrEnv 11) k := fun k ↦
    (hPres4_ne13 _ k (hDisj 13 (by decide) 11 (by decide) (by omega)).symm).trans
      (hPres3_ne12 _ k (hDisj 12 (by decide) 11 (by decide) (by omega)).symm)
  have hSumW1 : ∑ p ∈ Finset.range P, 130 * (hiP p - loP p + 1) = 130 * (N_act + P) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      smul_eq_mul, mul_one, sum_telescoping_sub hOffMono, hOff0, hOffEnd]
    omega
  have hSupD1 : (Finset.range P).sup (fun _ ↦ (120 : ℕ)) ≤ 120 := Finset.sup_le fun _ _ ↦ le_refl _
  have hCnt3 : (WExpr.reg 9).eval w s2.mem s2.arrEnv s2.env = 2 * P := by
    simp [s2, s1, he9]
  have hCnt4 : (WExpr.reg 9).eval w s3.mem s3.arrEnv s3.env = 2 * P := by
    simp [s3, s2, s1, he9]
  refine ⟨s4, _, _, _, _, Eval.seq hE1 (Eval.seq hE2 (Eval.seq hE3 hE4)),
    rfl, rfl, fun r hr ↦ by simp [s4, s3, s2, s1, Function.update_of_ne hr], rfl,
    fun aid k h26 h11 h12 h13 ↦
      (hPres4_ne13 aid k h13).trans ((hPres3_ne12 aid k h12).trans (hPres1Other aid k h26 h11)),
    fun k hk ↦ (hMem4_11 k).trans (hPres1IsoLo k hk),
    fun k hk ↦ (hMem4_11 k).trans (hPres1IsoHi k hk),
    fun p hp ↦ by
      have hPst := hPost p hp hp
      have hW26 : ∀ k, actOffP (2 * p) ≤ k → k < actOffP (2 * p + 2) →
          mem4 (s.arrEnv 26) k = (stP p).mem (s.arrEnv 26) k := fun k hk1 hk2 ↦
        (hMem4_26 k).trans (hw1 p hp (s.arrEnv 26) k (Or.inl ⟨rfl, hk1, hk2⟩))
      have hActMono1 : actOffP (2 * p) ≤ actOffP (2 * p + 1) :=
        prefixSum_mono (show 2 * p ≤ 2 * p + 1 by omega)
      have hActMono2 : actOffP (2 * p + 1) ≤ actOffP (2 * p + 2) :=
        prefixSum_mono (show 2 * p + 1 ≤ 2 * p + 2 by omega)
      refine ⟨
        fun idx h1 h2 hf ↦ by
          have hLt0 := prefixSum_lt_of_one (f := f01) h2 hf
          have hMo0 := prefixSum_mono (f := f01) h1
          have hEq1 : actOffP (2 * p + 1) = actOffP (2 * p) +
              ((∑ i ∈ Finset.range (hiP p), f01 i) - ∑ i ∈ Finset.range (loP p), f01 i) := by
            dsimp only [actOffP]; rw [Finset.sum_range_succ, (hLens p hp).1]
          change mem4 (s.arrEnv 26) _ = _
          have hkLo : actOffP (2 * p) ≤
              (∑ i ∈ Finset.range (2 * p), actLen i) +
                ((∑ i ∈ Finset.range idx, f01 i) - ∑ i ∈ Finset.range (loP p), f01 i) := by
            dsimp only [actOffP]; omega
          have hkHi : (∑ i ∈ Finset.range (2 * p), actLen i) +
                ((∑ i ∈ Finset.range idx, f01 i) - ∑ i ∈ Finset.range (loP p), f01 i) <
              actOffP (2 * p + 2) := by
            dsimp only [actOffP, loP, hiP] at hEq1 hActMono2 ⊢; omega
          rw [hW26 _ hkLo hkHi]
          exact hPst.1 idx h1 h2 hf,
        fun idx h1 h2 hf ↦ by
          have hLt1 := prefixSum_lt_of_one (f := f11) h2 hf
          have hMo1 := prefixSum_mono (f := f11) h1
          have hEq2 : actOffP (2 * p + 2) = actOffP (2 * p + 1) +
              ((∑ i ∈ Finset.range (hiP p), f11 i) - ∑ i ∈ Finset.range (loP p), f11 i) := by
            dsimp only [actOffP]; rw [Finset.sum_range_succ, (hLens p hp).2.1]
          change mem4 (s.arrEnv 26) _ = _
          have hkLo : actOffP (2 * p) ≤
              (∑ i ∈ Finset.range (2 * p + 1), actLen i) +
                ((∑ i ∈ Finset.range idx, f11 i) - ∑ i ∈ Finset.range (loP p), f11 i) := by
            dsimp only [actOffP, loP] at hActMono1 ⊢; omega
          have hkHi : (∑ i ∈ Finset.range (2 * p + 1), actLen i) +
                ((∑ i ∈ Finset.range idx, f11 i) - ∑ i ∈ Finset.range (loP p), f11 i) <
              actOffP (2 * p + 2) := by
            dsimp only [actOffP, loP, hiP] at hEq2 ⊢; omega
          rw [hW26 _ hkLo hkHi]
          exact hPst.2.1 idx h1 h2 hf,
        fun k hk1 hk2 ↦ by
          rcases hPst.2.2.1 k hk1 hk2 with ⟨idx, a1, a2, a3, a4, a5⟩
          exact ⟨idx, a1, a2, a3, a4, (hW26 k hk1 (lt_of_lt_of_le hk2 hActMono2)).trans a5⟩,
        fun k hk1 hk2 ↦ by
          rcases hPst.2.2.2.1 k hk1 hk2 with ⟨idx, a1, a2, a3, a4, a5⟩
          exact ⟨idx, a1, a2, a3, a4, (hW26 k (le_trans hActMono1 hk1) hk2).trans a5⟩⟩,
    fun p hp ↦ by
      have hPst := hPost p hp hp
      have hW11 : ∀ k, isoPoolEnd + isoOffP (2 * p) ≤ k → k < isoPoolEnd + isoOffP (2 * p + 2) →
          mem4 (s.arrEnv 11) k = (stP p).mem (s.arrEnv 11) k := fun k hk1 hk2 ↦
        (hMem4_11 k).trans (hw1 p hp (s.arrEnv 11) k (Or.inr ⟨rfl, hk1, hk2⟩))
      have hIsoMono1 : isoOffP (2 * p) ≤ isoOffP (2 * p + 1) :=
        prefixSum_mono (show 2 * p ≤ 2 * p + 1 by omega)
      have hIsoMono2 : isoOffP (2 * p + 1) ≤ isoOffP (2 * p + 2) :=
        prefixSum_mono (show 2 * p + 1 ≤ 2 * p + 2 by omega)
      refine ⟨
        fun idx h1 h2 hf ↦ by
          have hLt0 := prefixSum_lt_of_one (f := f00) h2 hf
          have hMo0 := prefixSum_mono (f := f00) h1
          have hEq1 : isoOffP (2 * p + 1) = isoOffP (2 * p) +
              ((∑ i ∈ Finset.range (hiP p), f00 i) - ∑ i ∈ Finset.range (loP p), f00 i) := by
            dsimp only [isoOffP]; rw [Finset.sum_range_succ, (hLens p hp).2.2.1]
          change mem4 (s.arrEnv 11) _ = _
          have hkLo : isoPoolEnd + isoOffP (2 * p) ≤
              isoPoolEnd + (∑ i ∈ Finset.range (2 * p), isoLenFn i) +
                ((∑ i ∈ Finset.range idx, f00 i) - ∑ i ∈ Finset.range (loP p), f00 i) := by
            dsimp only [isoOffP]; omega
          have hkHi : isoPoolEnd + (∑ i ∈ Finset.range (2 * p), isoLenFn i) +
                ((∑ i ∈ Finset.range idx, f00 i) - ∑ i ∈ Finset.range (loP p), f00 i) <
              isoPoolEnd + isoOffP (2 * p + 2) := by
            dsimp only [isoOffP, loP, hiP] at hEq1 hIsoMono2 ⊢; omega
          rw [hW11 _ hkLo hkHi]
          exact hPst.2.2.2.2.1 idx h1 h2 hf,
        fun idx h1 h2 hf ↦ by
          have hLt1 := prefixSum_lt_of_one (f := f10) h2 hf
          have hMo1 := prefixSum_mono (f := f10) h1
          have hEq2 : isoOffP (2 * p + 2) = isoOffP (2 * p + 1) +
              ((∑ i ∈ Finset.range (hiP p), f10 i) - ∑ i ∈ Finset.range (loP p), f10 i) := by
            dsimp only [isoOffP]; rw [Finset.sum_range_succ, (hLens p hp).2.2.2]
          change mem4 (s.arrEnv 11) _ = _
          have hkLo : isoPoolEnd + isoOffP (2 * p) ≤
              isoPoolEnd + (∑ i ∈ Finset.range (2 * p + 1), isoLenFn i) +
                ((∑ i ∈ Finset.range idx, f10 i) - ∑ i ∈ Finset.range (loP p), f10 i) := by
            dsimp only [isoOffP, loP] at hIsoMono1 ⊢; omega
          have hkHi : isoPoolEnd + (∑ i ∈ Finset.range (2 * p + 1), isoLenFn i) +
                ((∑ i ∈ Finset.range idx, f10 i) - ∑ i ∈ Finset.range (loP p), f10 i) <
              isoPoolEnd + isoOffP (2 * p + 2) := by
            dsimp only [isoOffP, loP, hiP] at hEq2 ⊢; omega
          rw [hW11 _ hkLo hkHi]
          exact hPst.2.2.2.2.2.1 idx h1 h2 hf,
        fun k hk1 hk2 ↦ by
          rcases hPst.2.2.2.2.2.2.1 k hk1 hk2 with ⟨idx, a1, a2, a3, a4, a5⟩
          have hkHi : k < isoPoolEnd + isoOffP (2 * p + 2) := by
            dsimp only [isoOffP] at hIsoMono2 ⊢; omega
          exact ⟨idx, a1, a2, a3, a4, (hW11 k hk1 hkHi).trans a5⟩,
        fun k hk1 hk2 ↦ by
          rcases hPst.2.2.2.2.2.2.2 k hk1 hk2 with ⟨idx, a1, a2, a3, a4, a5⟩
          have hkLo : isoPoolEnd + isoOffP (2 * p) ≤ k := by
            dsimp only [isoOffP] at hIsoMono1 ⊢; omega
          exact ⟨idx, a1, a2, a3, a4, (hW11 k hkLo hk2).trans a5⟩⟩,
    fun c hc ↦
      ⟨by
        change mem4 (s.arrEnv 12) ((c * remShift) * (t + 1) + (j + 1)) = _
        rw [hPres4_ne13 _ _ (hDisj 13 (by decide) 12 (by decide) (by omega)).symm]
        have hPos := (hSlotSpec s2 (by simp [s2])
          (by simp [s2, s1, he6])
          (by simp [s2, s1, he5]) c hc).2
        change mem3 (s2.arrEnv 12) ((c * remShift) * (t + 1) + (j + 1)) = _
        rw [← hPos, hw3 c (by rw [hCnt3]; exact hc) (by simp)]
        simp only [WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop, WordBinOp.eval_add,
            Function.update_self, Function.update_of_ne (by decide : (3 : ℕ) ≠ 15), s2,
            PRAMState.setReg_mem, PRAMState.setReg_env, PRAMState.setReg_arrEnv, s1,
            Function.update_of_ne (by decide : (3 : ℕ) ≠ 12), he3]
        exact congrArg (isoPoolEnd + ·) (hPres1_25 c (le_of_lt hc)),
       by
        change mem4 (s3.arrEnv 13) ((c * remShift) * (t + 1) + (j + 1)) = _
        have hPos := (hSlotSpec s3 (by simp [s3, s2])
          (by simp [s3, s2, s1, he6])
          (by simp [s3, s2, s1, he5]) c hc).2
        rw [← hPos, hw4 c (by rw [hCnt4]; exact hc) (by simp)]
        simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self, s3, s2,
            PRAMState.setReg_env, PRAMState.setReg_arrEnv, s1]
        exact (hPres3_ne12 _ c (hDisj 12 (by decide) 23 (by decide) (by omega)).symm).trans
          (hPres1_23 c hc)⟩,
    fun idx hNot ↦
      ⟨(hPres4_ne13 _ idx (hDisj 13 (by decide) 12 (by decide) (by omega)).symm).trans
        ((ho3 (s.arrEnv 12) idx (Or.inr fun c hc _ hEq ↦ by
          rw [hCnt3] at hc
          have hPos := (hSlotSpec s2 (by simp [s2])
            (by simp [s2, s1, he6])
            (by simp [s2, s1, he5]) c hc).2
          exact hNot c hc (hEq.symm.trans hPos))).trans
          (hPres1Other _ idx (hDisj 26 (by decide) 12 (by decide) (by omega)).symm
            (hDisj 11 (by decide) 12 (by decide) (by omega)).symm)),
       (ho4 (s.arrEnv 13) idx (Or.inr fun c hc _ hEq ↦ by
          rw [hCnt4] at hc
          have hPos := (hSlotSpec s3 (by simp [s3, s2])
            (by simp [s3, s2, s1, he6])
            (by simp [s3, s2, s1, he5]) c hc).2
          exact hNot c hc (hEq.symm.trans hPos))).trans
        ((hPres3_ne12 _ idx (hDisj 12 (by decide) 13 (by decide) (by omega)).symm).trans
          (hPres1Other _ idx (hDisj 26 (by decide) 13 (by decide) (by omega)).symm
            (hDisj 11 (by decide) 13 (by decide) (by omega)).symm))⟩,
    by
      rw [hSumW1] at hW1
      rw [hCnt3, hCnt4, hSlotCost]
      simp at hW1 ⊢
      omega,
    by
      rw [hSlotCost]
      simp at hD1 ⊢
      omega⟩

end Papers.arxiv_2608_08296
