module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander S. Kulikov, Ivan Mihajlin, "If
   Edge Coloring is Hard under SETH, then SETH is False", arXiv:2607.21276,
   https://arxiv.org/abs/2607.21276, DOI: https://doi.org/10.1137/1.9781611977936.12. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_21276.Theorem1Arithmetic
import CslibFrontier.Computability.WordRAM.Call
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theorem 1: If Edge Coloring is Hard under SETH, then SETH is False

This module formalizes Theorem 1 (`\label{thm:edgecoloringhardness}`, `arxiv.tex:95–104`, proof
`arxiv.tex:345–400`) from Kulikov and Mihajlin, *If Edge Coloring is Hard under SETH, then SETH is
False* (`arXiv:2607.21276`):

1. `theorem1Prog`: combined Word-RAM program branching on formula size `L`:
   - **Large-formula branch** (`n ≤ B_L · ⌊log₂(L+1)⌋`): solves SAT directly via
     `bruteForceSATCode` in `O(2^n · L) = O((L+1)^{B_L + 1}) = O^*(1)` steps.
   - **Small-formula branch** (`B_L · ⌊log₂(L+1)⌋ < n`): precomputes `χ'(G)` for all graphs on
     `2 ≤ r ≤ k = ⌊√(n/6)⌋ + t₀` vertices via `buildEdgeColoringTableCode` in
     `O((n + 1) · 6^{k.choose 2}) ≤ O^*(2^{n/2})` steps, then runs `satBranchOracleCode b`
     compiled against `wrapStampedOracle c_A out_A edgeColoringTableLookupCode`.
2. `edgeColoringHardness_refutes_SETH` (**Theorem 1**): if there exists `α > 1` with an `O^*`
   fine-grained reduction `(SAT, 2^n) ≤^* (EdgeColoring, α^{n^2})`, then `¬ WordRAMSETH`.
3. `ksat_edgeColoringHardness_implies_faster_ksat`: the corresponding fixed-`k` `k`-SAT variant.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2607_21276

open Cslib.WordRAM PaperLib.SimpleGraph

private theorem list_sum_map_const {α : Type*} (l : List α) (c : ℕ) :
    (l.map fun _ => c).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons _ t _ => simp [Nat.succ_mul, Nat.add_comm]

/-! ### Register Maps and Helper Lemmas -/

private def th1LogReg {r_A : ℕ} (j : Fin 5) :
    Fin (73 + ((24 + 1) + (((r_A + 6) + 28 + 18) + 3))) := ⟨10 + j.val, by omega⟩

private def th1BfReg {r_A : ℕ} (j : Fin 16) :
    Fin (73 + ((24 + 1) + (((r_A + 6) + 28 + 18) + 3))) := ⟨15 + j.val, by omega⟩

private def th1SqrtReg {r_A : ℕ} (j : Fin 6) :
    Fin (73 + ((24 + 1) + (((r_A + 6) + 28 + 18) + 3))) := ⟨31 + j.val, by omega⟩

private def th1BuildReg {r_A : ℕ} (j : Fin 36) :
    Fin (73 + ((24 + 1) + (((r_A + 6) + 28 + 18) + 3))) := ⟨37 + j.val, by omega⟩

private def th1CompReg {r_A : ℕ} (j : Fin ((24 + 1) + (((r_A + 6) + 28 + 18) + 3))) :
    Fin (73 + ((24 + 1) + (((r_A + 6) + 28 + 18) + 3))) := ⟨73 + j.val, by omega⟩

private theorem th1LogReg_inj {r_A : ℕ} : Function.Injective (th1LogReg (r_A := r_A)) := by
  intro a b h; have hv := congrArg Fin.val h; simp only [th1LogReg] at hv; exact Fin.ext (by omega)

private theorem th1BfReg_inj {r_A : ℕ} : Function.Injective (th1BfReg (r_A := r_A)) := by
  intro a b h; have hv := congrArg Fin.val h; simp only [th1BfReg] at hv; exact Fin.ext (by omega)

private theorem th1SqrtReg_inj {r_A : ℕ} : Function.Injective (th1SqrtReg (r_A := r_A)) := by
  intro a b h; have hv := congrArg Fin.val h; simp only [th1SqrtReg] at hv; exact Fin.ext (by omega)

private theorem th1BuildReg_inj {r_A : ℕ} : Function.Injective (th1BuildReg (r_A := r_A)) := by
  intro a b h
  have hv := congrArg Fin.val h; simp only [th1BuildReg] at hv; exact Fin.ext (by omega)

private theorem th1CompReg_inj {r_A : ℕ} : Function.Injective (th1CompReg (r_A := r_A)) := by
  intro a b h; have hv := congrArg Fin.val h; simp only [th1CompReg] at hv; exact Fin.ext (by omega)

private theorem th1_set_regs_ne {r_A a b : ℕ}
    {ha : a < 73 + ((24 + 1) + (((r_A + 6) + 28 + 18) + 3))}
    {hb : b < 73 + ((24 + 1) + (((r_A + 6) + 28 + 18) + 3))}
    (x : Data (73 + ((24 + 1) + (((r_A + 6) + 28 + 18) + 3)))) (v : ℕ) (h : b ≠ a) :
    (x.set ⟨a, ha⟩ v).regs ⟨b, hb⟩ = x.regs ⟨b, hb⟩ :=
  Function.update_of_ne (Fin.ne_of_val_ne h) _ _

private theorem th1_set_regs_eq {r_A a : ℕ}
    {ha : a < 73 + ((24 + 1) + (((r_A + 6) + 28 + 18) + 3))}
    (x : Data (73 + ((24 + 1) + (((r_A + 6) + 28 + 18) + 3)))) (v : ℕ) :
    (x.set ⟨a, ha⟩ v).regs ⟨a, ha⟩ = v :=
  Function.update_self _ _ _

private theorem th1_set_comp_ne {r_A a : ℕ}
    {ha : a < 73 + ((24 + 1) + (((r_A + 6) + 28 + 18) + 3))}
    (x : Data (73 + ((24 + 1) + (((r_A + 6) + 28 + 18) + 3)))) (v : ℕ)
    (q : Fin ((24 + 1) + (((r_A + 6) + 28 + 18) + 3))) (h : a < 73) :
    (x.set ⟨a, ha⟩ v).regs (th1CompReg q) = x.regs (th1CompReg q) :=
  Function.update_of_ne (Fin.ne_of_val_ne (by simp only [th1CompReg]; omega)) _ _

private theorem th1_set_bf_ne {r_A a : ℕ}
    {ha : a < 73 + ((24 + 1) + (((r_A + 6) + 28 + 18) + 3))}
    (x : Data (73 + ((24 + 1) + (((r_A + 6) + 28 + 18) + 3)))) (v : ℕ)
    (j : Fin 16) (h : a < 15) :
    (x.set ⟨a, ha⟩ v).regs (th1BfReg j) = x.regs (th1BfReg j) :=
  Function.update_of_ne (Fin.ne_of_val_ne (by simp only [th1BfReg]; omega)) _ _

/-! ### Combined Theorem 1 Word-RAM Program (`theorem1Prog`) -/

private def th1Stage0Code {r_A : ℕ} (B_L : ℕ) :
    Code .standard (73 + ((24 + 1) + (((r_A + 6) + 28 + 18) + 3))) :=
  let rTot := 73 + ((24 + 1) + (((r_A + 6) + 28 + 18) + 3))
  let rH : Fin rTot := ⟨0, by omega⟩; let rW : Fin rTot := ⟨1, by omega⟩
  let rL : Fin rTot := ⟨2, by omega⟩; let rN : Fin rTot := ⟨3, by omega⟩
  let r5 : Fin rTot := ⟨5, by omega⟩; let r6 : Fin rTot := ⟨6, by omega⟩
  let r8 : Fin rTot := ⟨8, by omega⟩; let rOne : Fin rTot := ⟨9, by omega⟩
  let logR := th1LogReg (r_A := r_A)
  let stage0 : Code .standard rTot := ram[
    rOne ← #1; rW ← width%; r5 ← #3; rW ← rW - r5; rH ← rOne <<< rW;
    r5 ← #0; rL ← *r5; rN ← *rOne; r5 ← rL + rOne ]
  .seq stage0
    (.seq (.op (.copy (logR 0) r5))
      (.seq (natLog2Code.rename logR)
        (.seq (.op (.const r8 B_L)) (.op (.bin .mul r6 r8 (logR 1))))))

private def th1BranchBBuildCode {r_A : ℕ} (t₀ : ℕ) :
    Code .standard (73 + ((24 + 1) + (((r_A + 6) + 28 + 18) + 3))) :=
  let rTot := 73 + ((24 + 1) + (((r_A + 6) + 28 + 18) + 3))
  let rH : Fin rTot := ⟨0, by omega⟩; let rW : Fin rTot := ⟨1, by omega⟩
  let rN : Fin rTot := ⟨3, by omega⟩; let rK : Fin rTot := ⟨4, by omega⟩
  let r5 : Fin rTot := ⟨5, by omega⟩; let r6 : Fin rTot := ⟨6, by omega⟩
  let sqrtR := th1SqrtReg (r_A := r_A); let buildR := th1BuildReg (r_A := r_A)
  .seq (ram[ r5 ← #6; r6 ← rN / r5 ])
    (.seq (.op (.copy (sqrtR 0) r6))
      (.seq (natSqrtCode.rename sqrtR)
        (.seq (.op (.const r5 t₀))
          (.seq (.op (.bin .add rK (sqrtR 1) r5))
            (.seq (ram[ r5 ← rH + rH; r6 ← r5 + r5; r5 ← r5 + r6; *r5 ← rK ])
              (.seq (.op (.copy (buildR 0) rH))
                (.seq (.op (.copy (buildR 1) rW))
                  (.seq (.op (.copy (buildR 2) rK))
                    (buildEdgeColoringTableCode.rename buildR)))))))))

private def th1BranchBCompileCode {r_A : ℕ} (b : ℕ)
    (c_A : OracleCode .standard r_A) (out_A : Fin r_A) :
    Code .standard (73 + ((24 + 1) + (((r_A + 6) + 28 + 18) + 3))) :=
  let rTot := 73 + ((24 + 1) + (((r_A + 6) + 28 + 18) + 3))
  let rH : Fin rTot := ⟨0, by omega⟩; let rW : Fin rTot := ⟨1, by omega⟩
  let rOut : Fin rTot := ⟨7, by omega⟩
  let compR := th1CompReg (r_A := r_A)
  let subA := wrapStampedOracle c_A out_A edgeColoringTableLookupCode
  .seq (.op (.copy (compR callerWidthReg) rW))
    (.seq (.op (.copy (compR (subReg ⟨3, by omega⟩)) rH))
      (.seq (.op (.copy (compR (subReg ⟨4, by omega⟩)) rW))
        (.seq ((compileOracle (satBranchOracleCode b) subA).rename compR)
          (.op (.copy rOut (compR (callerReg 8)))))))

private def th1BranchACode {r_A : ℕ} :
    Code .standard (73 + ((24 + 1) + (((r_A + 6) + 28 + 18) + 3))) :=
  let rTot := 73 + ((24 + 1) + (((r_A + 6) + 28 + 18) + 3))
  let rOut : Fin rTot := ⟨7, by omega⟩
  let bfR := th1BfReg (r_A := r_A)
  .seq (bruteForceSATCode.rename bfR) (.op (.copy rOut (bfR 4)))

/-- Combined Word-RAM SAT decider for Theorem 1, branching between `bruteForceSATCode` (large
formulas) and Method-of-Four-Russians Edge Coloring table compilation (small formulas). -/
def theorem1Prog {r_A : ℕ} (B_L b t₀ : ℕ) (c_A : OracleCode .standard r_A) (out_A : Fin r_A) :
    Code .standard (73 + ((24 + 1) + (((r_A + 6) + 28 + 18) + 3))) :=
  .seq (th1Stage0Code B_L)
    (.branch (.lt ⟨6, by omega⟩ ⟨3, by omega⟩)
      (.seq (th1BranchBBuildCode t₀) (th1BranchBCompileCode b c_A out_A))
      (th1BranchACode (r_A := r_A)))

theorem isRandFree_theorem1Prog {r_A : ℕ} (B_L b t₀ : ℕ)
    (c_A : OracleCode .standard r_A) (out_A : Fin r_A) :
    (theorem1Prog B_L b t₀ c_A out_A).IsRandFree :=
  ⟨⟨⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩, trivial,
      isRandFree_rename isRandFree_natLog2Code, trivial, trivial⟩,
    ⟨⟨⟨trivial, trivial⟩, trivial, isRandFree_rename isRandFree_natSqrtCode, trivial, trivial,
        ⟨trivial, trivial, trivial, trivial⟩, trivial, trivial, trivial,
        isRandFree_rename isRandFree_buildEdgeColoringTableCode⟩,
      trivial, trivial, trivial,
      isRandFree_rename (isRandFree_compileOracle _
        (isRandFree_wrapStampedOracle c_A out_A isRandFree_edgeColoringTableLookupCode)),
      trivial⟩,
    ⟨isRandFree_rename isRandFree_bruteForceSATCode, trivial⟩⟩

/-! ### Modular Execution Proofs for the Four Stages of `theorem1Prog` -/

private theorem theorem1_stage0 {r_A B_L W : ℕ} (x : FinCNF)
    (hW_ge4 : 4 ≤ W) (h6H : 6 * 2 ^ (W - 3) < 2 ^ W)
    (hL_lt : (encFinCNF x).length + 1 < 2 ^ W) (hBL_f : Fits W B_L)
    (hmul_f : Fits W (B_L * Nat.log 2 ((encFinCNF x).length + 1))) :
    let rTot := 73 + ((24 + 1) + (((r_A + 6) + 28 + 18) + 3))
    let w_log := W - 3
    let H := 2 ^ w_log
    let n := x.1
    let L := (encFinCNF x).length
    let x0 : Data rTot := .init (encFinCNF x)
    ∃ s9 s13 : Data rTot,
      ExecWithin W (th1Stage0Code B_L) x0 s13 (9 + (1 + (4 * Nat.log 2 (L + 1) + 6) + 2)) ∧
      s13.mem = x0.mem ∧
      s13.regs ⟨6, by omega⟩ = B_L * Nat.log 2 (L + 1) ∧
      (∀ j : Fin rTot, j.val < 6 → s13.regs j = s9.regs j) ∧
      (∀ q, s13.regs (th1CompReg q) = 0) ∧
      (∀ j, s13.regs (th1BfReg j) = 0) ∧
      s9.regs ⟨0, by omega⟩ = H ∧ s9.regs ⟨1, by omega⟩ = w_log ∧ s9.regs ⟨3, by omega⟩ = n := by
  intro rTot w_log H n L x0
  change 6 * H < 2 ^ W at h6H
  have hH_pos : 1 ≤ H := Nat.one_le_two_pow
  have h1_f : Fits W 1 := by change 1 < 2 ^ W; omega
  have h3_f : Fits W 3 := by
    have : 3 ≤ 6 * H := by omega
    change 3 < 2 ^ W; omega
  have hw_f : Fits W w_log := Fits.of_le (fits_self W) (Nat.sub_le W 3)
  have hH_f : Fits W H := by change H < 2 ^ W; omega
  have hmem0 : x0.mem 0 = L := by simp [x0, Data.init_mem_zero, L]
  have hmem1 : x0.mem 1 = n := by
    change x0.mem (0 + 1) = n; simp [x0, Data.init_mem_succ, encFinCNF_eq_cons, n]
  let logR := th1LogReg (r_A := r_A)
  let s1 := x0.set ⟨9, by omega⟩ 1; let s2 := s1.set ⟨1, by omega⟩ W
  let s3 := s2.set ⟨5, by omega⟩ 3; let s4 := s3.set ⟨1, by omega⟩ w_log
  let s5 := s4.set ⟨0, by omega⟩ H; let s6 := s5.set ⟨5, by omega⟩ 0
  let s7 := s6.set ⟨2, by omega⟩ L; let s8 := s7.set ⟨3, by omega⟩ n
  let s9 := s8.set ⟨5, by omega⟩ (L + 1)
  have hs3_1 : s3.regs ⟨1, by omega⟩ = W := by
    dsimp only [s3, s2]; rw [th1_set_regs_ne _ _ (by decide), th1_set_regs_eq]
  have hs3_5 : s3.regs ⟨5, by omega⟩ = 3 := th1_set_regs_eq s2 3
  have hs4_9 : s4.regs ⟨9, by omega⟩ = 1 := by
    dsimp only [s4, s3, s2, s1]
    repeat (first | rw [th1_set_regs_eq] | rw [th1_set_regs_ne _ _ (by decide)])
  have hs4_1 : s4.regs ⟨1, by omega⟩ = w_log := th1_set_regs_eq s3 w_log
  have hs6_5 : s6.regs ⟨5, by omega⟩ = 0 := th1_set_regs_eq s5 0
  have hs7_9 : s7.regs ⟨9, by omega⟩ = 1 := by
    dsimp only [s7, s6, s5]; repeat rw [th1_set_regs_ne _ _ (by decide)]; exact hs4_9
  have hs8_2 : s8.regs ⟨2, by omega⟩ = L := by
    dsimp only [s8, s7]; rw [th1_set_regs_ne _ _ (by decide), th1_set_regs_eq]
  have hs8_9 : s8.regs ⟨9, by omega⟩ = 1 := by
    dsimp only [s8]; rw [th1_set_regs_ne _ _ (by decide)]; exact hs7_9
  have hs9_3 : s9.regs ⟨3, by omega⟩ = n := by
    dsimp only [s9, s8]; rw [th1_set_regs_ne _ _ (by decide), th1_set_regs_eq]
  have hs9_0 : s9.regs ⟨0, by omega⟩ = H := by
    dsimp only [s9, s8, s7, s6, s5]
    repeat (first | rw [th1_set_regs_eq] | rw [th1_set_regs_ne _ _ (by decide)])
  have hs9_1 : s9.regs ⟨1, by omega⟩ = w_log := by
    dsimp only [s9, s8, s7, s6, s5, s4]
    repeat (first | rw [th1_set_regs_eq] | rw [th1_set_regs_ne _ _ (by decide)])
  have hstage0 : ExecWithin W
      (.seq (.op (.const ⟨9, by omega⟩ 1)) (.seq (.op (.width ⟨1, by omega⟩))
        (.seq (.op (.const ⟨5, by omega⟩ 3)) (.seq (.op (.bin .sub ⟨1, by omega⟩ ⟨1, by omega⟩ ⟨5,
          by omega⟩))
          (.seq (.op (.bin .shiftLeft ⟨0, by omega⟩ ⟨9, by omega⟩ ⟨1, by omega⟩))
            (.seq (.op (.const ⟨5, by omega⟩ 0)) (.seq (.op (.load ⟨2, by omega⟩ ⟨5, by omega⟩))
              (.seq (.op (.load ⟨3, by omega⟩ ⟨9, by omega⟩)) (.op (.bin .add ⟨5, by omega⟩ ⟨2,
                by omega⟩ ⟨9, by omega⟩))))))))))
      x0 s9 9 := by
    have e1 := ExecWithin.const (B := .standard) (w := W) (x := x0) (d := ⟨9, by omega⟩) h1_f
    have e2 := ExecWithin.width (w := W) (x := s1) (d := ⟨1, by omega⟩)
    have e3 := ExecWithin.const (B := .standard) (w := W) (x := s2) (d := ⟨5, by omega⟩) h3_f
    have e4 : ExecWithin W (.op (.bin .sub ⟨1, by omega⟩ ⟨1, by omega⟩ ⟨5, by omega⟩)) s3 s4 1 := by
      have he := ExecWithin.bin (w := W) (x := s3) (f := .sub)
        (d := ⟨1, by omega⟩) (i := ⟨1, by omega⟩) (j := ⟨5, by omega⟩)
        (by rw [hs3_1, hs3_5]; exact hw_f)
      rw [hs3_1, hs3_5] at he; exact he
    have e5 : ExecWithin W (.op (.bin .shiftLeft ⟨0, by omega⟩ ⟨9, by omega⟩ ⟨1,
        by omega⟩)) s4 s5 1 := by
      have hs : 1 <<< w_log = H := by simp [Nat.shiftLeft_eq, H]
      have he := ExecWithin.bin (w := W) (x := s4) (f := .shiftLeft)
        (d := ⟨0, by omega⟩) (i := ⟨9, by omega⟩) (j := ⟨1, by omega⟩)
        (by dsimp only [BinOp.eval]; rw [hs4_9, hs4_1, hs]; exact hH_f)
      dsimp only [BinOp.eval] at he; rw [hs4_9, hs4_1, hs] at he; exact he
    have e6 := ExecWithin.const (B := .standard) (w := W) (x := s5) (d := ⟨5, by omega⟩)
      (fits_zero W)
    have hs6_m : s6.mem = x0.mem := rfl
    have e7 : ExecWithin (B := .standard) W (.op (.load ⟨2, by omega⟩ ⟨5, by omega⟩)) s6 s7 1 := by
      simpa [s7, hs6_5, hs6_m, hmem0] using
        ExecWithin.load (B := .standard) (w := W) (x := s6) (d := ⟨2, by omega⟩)
          (a := ⟨5, by omega⟩)
    have hs7_m : s7.mem = x0.mem := rfl
    have e8 : ExecWithin (B := .standard) W (.op (.load ⟨3, by omega⟩ ⟨9, by omega⟩)) s7 s8 1 := by
      simpa [s8, hs7_9, hs7_m, hmem1] using
        ExecWithin.load (B := .standard) (w := W) (x := s7) (d := ⟨3, by omega⟩)
          (a := ⟨9, by omega⟩)
    have e9 : ExecWithin W (.op (.bin .add ⟨5, by omega⟩ ⟨2, by omega⟩ ⟨9, by omega⟩)) s8 s9 1 := by
      simpa [s9, hs8_2, hs8_9] using ExecWithin.bin (w := W) (x := s8) (f := .add)
        (d := ⟨5, by omega⟩) (i := ⟨2, by omega⟩) (j := ⟨9, by omega⟩)
        (by simpa [hs8_2, hs8_9] using (show Fits W (L + 1) from hL_lt))
    exact e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq (e7.seq (e8.seq e9)))))))
  let s10 := s9.set (logR 0) (L + 1)
  have hcopy_log : ExecWithin (B := .standard) W (.op (.copy (logR 0) ⟨5, by omega⟩)) s9 s10 1 := by
    simpa [s10, s9] using
      ExecWithin.copy (B := .standard) (w := W) (x := s9) (d := logR 0) (s := ⟨5, by omega⟩)
  obtain ⟨l_out, hl_out, hl_1, _, hl_mem⟩ :=
    natLog2Code_exec (W := W) (by omega) (x := s10.comap logR)
      (by simpa [s10, logR, th1LogReg, Fin.ext_iff] using (show Fits W (L + 1) from hL_lt))
  obtain ⟨s11, hs11_raw, hs11_eq, hs11_fr⟩ :=
    ExecWithin.rename_post th1LogReg_inj ⟨l_out, hl_out, rfl⟩
  have hs11 : ExecWithin W (natLog2Code.rename logR) s10 s11 (4 * Nat.log 2 (L + 1) + 6) :=
    hs11_raw.mono (by simp [s10, logR, th1LogReg])
  have hs11_mem : s11.mem = x0.mem := by
    simpa [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1] using
      (congrArg Data.mem hs11_eq.symm).trans hl_mem
  have hs11_low : ∀ j : Fin rTot, j.val < 10 → s11.regs j = s9.regs j := fun j hj => by
    have hne : ∀ q : Fin 5, logR q ≠ j := fun q h => by
      have hv := congrArg Fin.val h; simp [logR, th1LogReg] at hv; omega
    rw [hs11_fr j hne]; simp [s10, (hne 0).symm]
  have hs11_log : s11.regs (logR 1) = Nat.log 2 (L + 1) := by
    have h1 := (congrFun (congrArg Data.regs hs11_eq.symm) 1).trans hl_1
    simpa [s10, logR, th1LogReg, Fin.ext_iff] using h1
  let s12 := s11.set ⟨8, by omega⟩ B_L
  let s13 := s12.set ⟨6, by omega⟩ (B_L * Nat.log 2 (L + 1))
  have hs11_13 : ExecWithin W
      (.seq (.op (.const ⟨8, by omega⟩ B_L)) (.op (.bin .mul ⟨6, by omega⟩ ⟨8,
        by omega⟩ (logR 1)))) s11 s13 2 := by
    have e1 := ExecWithin.const (B := .standard) (w := W) (x := s11) (d := ⟨8, by omega⟩) hBL_f
    have hne : logR 1 ≠ ⟨8, by omega⟩ := Fin.ne_of_val_ne (by simp [logR, th1LogReg])
    have e2 : ExecWithin W (.op (.bin .mul ⟨6, by omega⟩ ⟨8, by omega⟩ (logR 1))) s12 s13 1 := by
      simpa [s13, s12, hne, hs11_log] using ExecWithin.bin (w := W) (x := s12) (f := .mul)
        (d := ⟨6, by omega⟩) (i := ⟨8, by omega⟩) (j := logR 1)
        (by simpa [s12, hne, hs11_log] using hmul_f)
    exact e1.seq e2
  have hs13_comp : ∀ q, s13.regs (th1CompReg q) = 0 := fun q => by
    have hne : ∀ j : Fin 5, logR j ≠ th1CompReg q := fun j h => by
      have hv := congrArg Fin.val h; simp [logR, th1LogReg, th1CompReg] at hv; omega
    dsimp only [s13, s12]
    rw [th1_set_comp_ne _ _ _ (by decide), th1_set_comp_ne _ _ _ (by decide), hs11_fr _ hne]
    dsimp only [s10]; rw [Data.set_regs, Function.update_of_ne (hne 0).symm]
    dsimp only [s9, s8, s7, s6, s5, s4, s3, s2, s1]
    repeat rw [th1_set_comp_ne _ _ _ (by decide)]
    simp [x0, Data.init_regs]
  have hs13_bf : ∀ j, s13.regs (th1BfReg j) = 0 := fun j => by
    have hne : ∀ q : Fin 5, logR q ≠ th1BfReg j := fun q h => by
      have hv := congrArg Fin.val h; simp [logR, th1LogReg, th1BfReg] at hv; omega
    dsimp only [s13, s12]
    rw [th1_set_bf_ne _ _ _ (by decide), th1_set_bf_ne _ _ _ (by decide), hs11_fr _ hne]
    dsimp only [s10]; rw [Data.set_regs, Function.update_of_ne (hne 0).symm]
    dsimp only [s9, s8, s7, s6, s5, s4, s3, s2, s1]
    repeat rw [th1_set_bf_ne _ _ _ (by decide)]
    simp [x0, Data.init_regs]
  refine ⟨s9, s13, (hstage0.seq (hcopy_log.seq (hs11.seq hs11_13))).mono (by omega),
    by simp [s13, s12, hs11_mem], th1_set_regs_eq s12 _, fun j hj => ?_, hs13_comp, hs13_bf,
    hs9_0, hs9_1, hs9_3⟩
  have hne6 : j ≠ ⟨6, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
  have hne8 : j ≠ ⟨8, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
  simp only [s13, s12, Data.set_regs, Function.update_of_ne hne6, Function.update_of_ne hne8]
  exact hs11_low j (by omega)

private theorem theorem1_branchB_build {r_A t₀ W n L : ℕ} {L_in : List ℕ}
    (s9 s13 : Data (73 + ((24 + 1) + (((r_A + 6) + 28 + 18) + 3))))
    (hmem_eq : s13.mem = (Data.init (r := 73 + ((24 + 1) + (((r_A + 6) + 28 + 18) + 3)))
      (L_in)).mem)
    (hL_len : L_in.length = L)
    (hs13_low : ∀ j : Fin (73 + ((24 + 1) + (((r_A + 6) + 28 + 18) + 3))), j.val < 6 →
      s13.regs j = s9.regs j)
    (hs13_comp : ∀ q, s13.regs (th1CompReg q) = 0)
    (hs9_0 : s9.regs ⟨0, by omega⟩ = 2 ^ (W - 3))
    (hs9_1 : s9.regs ⟨1, by omega⟩ = W - 3)
    (hs9_3 : s9.regs ⟨3, by omega⟩ = n)
    (h6H : 6 * 2 ^ (W - 3) < 2 ^ W)
    (hH_ge : 16 ≤ 2 ^ (W - 3))
    (hL_lt_H : L < 2 ^ (W - 3))
    (hn_lt_H : n < 2 ^ (W - 3))
    (ht0_lt_H : t₀ < 2 ^ (W - 3))
    (hkth_lt_H : Nat.sqrt (n / 6) + t₀ < 2 ^ (W - 3))
    (hpow_k : 2 ^ ((Nat.sqrt (n / 6) + t₀).choose 2 + 1) ≤ 2 ^ (W - 3))
    (hw_k : 2 ≤ Nat.sqrt (n / 6) + t₀ → (Nat.sqrt (n / 6) + t₀).choose 2 + 4 ≤ W - 3) :
    let w_log := W - 3
    let H := 2 ^ w_log
    let k_th := Nat.sqrt (n / 6) + t₀
    let rTot := 73 + ((24 + 1) + (((r_A + 6) + 28 + 18) + 3))
    ∃ s27 : Data rTot,
      ExecWithin W (th1BranchBBuildCode t₀) s13 s27
        (2 + 1 + (5 * (n / 6) + 12) + 2 + 4 + 3 +
          (2 ^ (k_th.choose 2 + 1) * (420 * (k_th.choose 2 + 1) * 3 ^ (k_th.choose 2) + 420) +
            25)) ∧
      s27.regs ⟨0, by omega⟩ = H ∧ s27.regs ⟨1, by omega⟩ = w_log ∧
      (∀ q, s27.regs (th1CompReg q) = 0) ∧
      (∀ a < H, s27.mem a = s13.mem a) ∧
      (∀ a, 2 * H ≤ a → a < 4 * H → s27.mem a = s13.mem a) ∧
      s27.mem (6 * H) = k_th ∧
      (∀ r mask, 2 ≤ r → r ≤ k_th → mask < 2 ^ (r.choose 2) →
        s27.mem (H + (2 ^ (r.choose 2) + mask)) =
          matchingCoverDP (denseGraphOfMask r mask).toSimpleGraph
            (denseGraphOfMask r mask).toSimpleGraph.edgeFinset) := by
  intro w_log H k_th rTot
  change 6 * H < 2 ^ W at h6H
  change 16 ≤ H at hH_ge
  change L < H at hL_lt_H
  change n < H at hn_lt_H
  change t₀ < H at ht0_lt_H
  change k_th < H at hkth_lt_H
  change 2 ^ (k_th.choose 2 + 1) ≤ H at hpow_k
  change 2 ≤ k_th → k_th.choose 2 + 4 ≤ w_log at hw_k
  have hH_pos : 1 ≤ H := Nat.one_le_two_pow
  have h6_f : Fits W 6 := by change 6 < 2 ^ W; omega
  have h2H_f : Fits W (2 * H) := by change 2 * H < 2 ^ W; omega
  have h4H_f : Fits W (4 * H) := by change 4 * H < 2 ^ W; omega
  have hn6_f : Fits W (n / 6) := by change n / 6 < 2 ^ W; omega
  have ht0_f : Fits W t₀ := by change t₀ < 2 ^ W; omega
  have hkth_f : Fits W k_th := by change k_th < 2 ^ W; omega
  let sqrtR := th1SqrtReg (r_A := r_A); let buildR := th1BuildReg (r_A := r_A)
  let s14 := s13.set ⟨5, by omega⟩ 6
  let s15 := s14.set ⟨6, by omega⟩ (n / 6)
  let s16 := s15.set (sqrtR 0) (n / 6)
  obtain ⟨sq_out, hsq_out, hsq_1, hsq_mem⟩ :=
    natSqrtCode_exec (W := W) (x := s16.comap sqrtR)
      (by have hsq_f : Fits W (2 * (n / 6) + 10) := by change 2 * (n / 6) + 10 < 2 ^ W; omega
          simpa [s16, sqrtR, th1SqrtReg, Fin.ext_iff] using hsq_f)
  obtain ⟨s17, hs17_raw, hs17_eq, hs17_fr⟩ :=
    ExecWithin.rename_post th1SqrtReg_inj ⟨sq_out, hsq_out, rfl⟩
  have hs17 : ExecWithin W (natSqrtCode.rename sqrtR) s16 s17 (5 * (n / 6) + 12) :=
    hs17_raw.mono (by simp [s16, sqrtR, th1SqrtReg])
  have hs17_mem : s17.mem = s13.mem := by
    simpa [s16, s15, s14] using (congrArg Data.mem hs17_eq.symm).trans hsq_mem
  have hs17_1 : s17.regs (sqrtR 1) = Nat.sqrt (n / 6) := by
    have := (congrFun (congrArg Data.regs hs17_eq.symm) 1).trans hsq_1
    simpa [s16, sqrtR, th1SqrtReg, Fin.ext_iff] using this
  have hs17_low : ∀ j : Fin rTot, j.val < 5 → s17.regs j = s9.regs j := fun j hj => by
    have hne : ∀ q : Fin 6, sqrtR q ≠ j := fun q h => by
      have hv := congrArg Fin.val h; simp [sqrtR, th1SqrtReg] at hv; omega
    have hne6 : j ≠ ⟨6, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
    have hne5 : j ≠ ⟨5, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
    rw [hs17_fr j hne]
    simp only [s16, s15, s14, Data.set_regs, Function.update_of_ne (hne 0).symm,
      Function.update_of_ne hne6, Function.update_of_ne hne5]
    exact hs13_low j (by omega)
  have hs17_comp : ∀ q, s17.regs (th1CompReg q) = 0 := fun q => by
    have hne : ∀ j : Fin 6, sqrtR j ≠ th1CompReg q := fun j h => by
      have hv := congrArg Fin.val h; simp [sqrtR, th1SqrtReg, th1CompReg] at hv; omega
    rw [hs17_fr _ hne]
    dsimp only [s16]; rw [Data.set_regs, Function.update_of_ne (hne 0).symm]
    dsimp only [s15, s14]
    rw [th1_set_comp_ne _ _ _ (by decide), th1_set_comp_ne _ _ _ (by decide), hs13_comp q]
  let s18 := s17.set ⟨5, by omega⟩ t₀; let s19 := s18.set ⟨4, by omega⟩ k_th
  let s20 := s19.set ⟨5, by omega⟩ (2 * H); let s21 := s20.set ⟨6, by omega⟩ (4 * H)
  let s22 := s21.set ⟨5, by omega⟩ (6 * H); let s23 := s22.write (6 * H) k_th
  let s24 := s23.set (buildR 0) H; let s25 := s24.set (buildR 1) w_log
  let s26 := s25.set (buildR 2) k_th
  have hst4_0 : StampLe (4 * H) H 0 (s26.comap buildR).mem := fun a _ => by
    have hne : 4 * H + 2 * a ≠ 6 * H := by omega
    obtain ⟨u, hu⟩ := Nat.exists_eq_succ_of_ne_zero (show 4 * H + 2 * a ≠ 0 by omega)
    simp only [Data.comap_mem, s26, s25, s24, s23, s22, s21, s20, s19, s18, Data.set_mem,
      Data.write_mem, Function.update_of_ne hne, hs17_mem, hmem_eq]
    rw [hu, Data.init_mem_succ, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
  obtain ⟨bt_out, hbt_out, hbt_tab, hbt_lo, hbt_mid, hbt_6H⟩ :=
    buildEdgeColoringTableCode_exec (W := W) (w_log := w_log) (H := H) (k := k_th)
      (x := s26.comap buildR) rfl (by omega) hpow_k hw_k
      (by simp [s26, s25, s24, buildR, th1BuildReg, Fin.ext_iff])
      (by simp [s26, s25, buildR, th1BuildReg, Fin.ext_iff])
      (by simp [s26, buildR, th1BuildReg]) hst4_0
  obtain ⟨s27, hs27, hs27_eq, hs27_fr⟩ :=
    ExecWithin.rename_post th1BuildReg_inj ⟨bt_out, hbt_out, rfl⟩
  have hs27_mem : s27.mem = bt_out.mem := by simpa using congrArg Data.mem hs27_eq.symm
  have hs19_0 : s19.regs ⟨0, by omega⟩ = H := by
    dsimp only [s19, s18]; repeat rw [th1_set_regs_ne _ _ (by decide)]
    exact (hs17_low ⟨0, by omega⟩ (by dsimp; omega)).trans hs9_0
  have hs19_1 : s19.regs ⟨1, by omega⟩ = w_log := by
    dsimp only [s19, s18]; repeat rw [th1_set_regs_ne _ _ (by decide)]
    exact (hs17_low ⟨1, by omega⟩ (show 1 < 5 by decide)).trans hs9_1
  have hs19_4 : s19.regs ⟨4, by omega⟩ = k_th := th1_set_regs_eq s18 k_th
  have h14 : ExecWithin (B := .standard) W (.op (.const ⟨5, by omega⟩ 6)) s13 s14 1 :=
    ExecWithin.const h6_f
  have h15 : ExecWithin W (.op (.bin .div ⟨6, by omega⟩ ⟨3, by omega⟩ ⟨5, by omega⟩))
      s14 s15 1 := by
    have hs14_3 : s14.regs ⟨3, by omega⟩ = n := by
      dsimp only [s14]; rw [th1_set_regs_ne _ _ (by decide)]
      exact (hs13_low ⟨3, by omega⟩ (by dsimp; omega)).trans hs9_3
    have hs14_5 : s14.regs ⟨5, by omega⟩ = 6 := th1_set_regs_eq s13 6
    simpa [s15, hs14_3, hs14_5] using ExecWithin.bin (w := W) (x := s14) (f := .div)
      (d := ⟨6, by omega⟩) (i := ⟨3, by omega⟩) (j := ⟨5, by omega⟩)
      (by simpa [hs14_3, hs14_5] using hn6_f)
  have h16 : ExecWithin (B := .standard) W (.op (.copy (sqrtR 0) ⟨6, by omega⟩)) s15 s16 1 := by
    simpa [s16, s15] using
      ExecWithin.copy (B := .standard) (w := W) (x := s15) (d := sqrtR 0) (s := ⟨6, by omega⟩)
  have h18 : ExecWithin (B := .standard) W (.op (.const ⟨5, by omega⟩ t₀)) s17 s18 1 :=
    ExecWithin.const ht0_f
  have h19 : ExecWithin W (.op (.bin .add ⟨4, by omega⟩ (sqrtR 1) ⟨5, by omega⟩)) s18 s19 1 := by
    have hne : sqrtR 1 ≠ ⟨5, by omega⟩ := Fin.ne_of_val_ne (by simp [sqrtR, th1SqrtReg])
    simpa [s19, s18, hne, hs17_1, k_th] using ExecWithin.bin (w := W) (x := s18) (f := .add)
      (d := ⟨4, by omega⟩) (i := sqrtR 1) (j := ⟨5, by omega⟩)
      (by simpa [s18, hne, hs17_1, k_th] using hkth_f)
  have h20 : ExecWithin W (.op (.bin .add ⟨5, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩))
      s19 s20 1 := by
    have ha : H + H = 2 * H := by omega
    have he := ExecWithin.bin (w := W) (x := s19) (f := .add)
      (d := ⟨5, by omega⟩) (i := ⟨0, by omega⟩) (j := ⟨0, by omega⟩)
      (by dsimp only [BinOp.eval]; rw [hs19_0, ha]; exact h2H_f)
    dsimp only [BinOp.eval] at he; rw [hs19_0, ha] at he; exact he
  have h21 : ExecWithin W (.op (.bin .add ⟨6, by omega⟩ ⟨5, by omega⟩ ⟨5, by omega⟩))
      s20 s21 1 := by
    have ha : 2 * H + 2 * H = 4 * H := by omega
    simpa [s21, s20, ha] using ExecWithin.bin (w := W) (x := s20) (f := .add)
      (d := ⟨6, by omega⟩) (i := ⟨5, by omega⟩) (j := ⟨5, by omega⟩)
      (by simpa [s20, ha] using h4H_f)
  have h22 : ExecWithin W (.op (.bin .add ⟨5, by omega⟩ ⟨5, by omega⟩ ⟨6, by omega⟩))
      s21 s22 1 := by
    have ha : 2 * H + 4 * H = 6 * H := by omega
    have hs21_5 : s21.regs ⟨5, by omega⟩ = 2 * H := by
      dsimp only [s21, s20]; rw [th1_set_regs_ne _ _ (by decide), th1_set_regs_eq]
    have hs21_6 : s21.regs ⟨6, by omega⟩ = 4 * H := th1_set_regs_eq s20 (4 * H)
    have h6H_f : Fits W (6 * H) := h6H
    simpa [s22, hs21_5, hs21_6, ha] using ExecWithin.bin (w := W) (x := s21) (f := .add)
      (d := ⟨5, by omega⟩) (i := ⟨5, by omega⟩) (j := ⟨6, by omega⟩)
      (by simpa [hs21_5, hs21_6, ha] using h6H_f)
  have h23 : ExecWithin (B := .standard) W (.op (.store ⟨5, by omega⟩ ⟨4, by omega⟩))
      s22 s23 1 := by
    have hs22_5 : s22.regs ⟨5, by omega⟩ = 6 * H := th1_set_regs_eq s21 (6 * H)
    have hs22_4 : s22.regs ⟨4, by omega⟩ = k_th := by
      dsimp only [s22, s21, s20]; repeat rw [th1_set_regs_ne _ _ (by decide)]; exact hs19_4
    simpa [s23, hs22_5, hs22_4] using
      ExecWithin.store (B := .standard) (w := W) (x := s22) (a := ⟨5, by omega⟩)
        (s := ⟨4, by omega⟩)
  have hs23_0 : s23.regs ⟨0, by omega⟩ = H := by
    dsimp only [s23, s22, s21, s20]; rw [Data.write_regs]
    repeat rw [th1_set_regs_ne _ _ (by decide)]; exact hs19_0
  have hs23_1 : s23.regs ⟨1, by omega⟩ = w_log := by
    dsimp only [s23, s22, s21, s20]; rw [Data.write_regs]
    repeat rw [th1_set_regs_ne _ _ (by decide)]; exact hs19_1
  have hs23_4 : s23.regs ⟨4, by omega⟩ = k_th := by
    dsimp only [s23, s22, s21, s20]; rw [Data.write_regs]
    repeat rw [th1_set_regs_ne _ _ (by decide)]; exact hs19_4
  have h24 : ExecWithin (B := .standard) W (.op (.copy (buildR 0) ⟨0, by omega⟩)) s23 s24 1 := by
    have he := ExecWithin.copy (B := .standard) (w := W) (x := s23) (d := buildR 0)
      (s := ⟨0, by omega⟩)
    rw [hs23_0] at he; exact he
  have h25 : ExecWithin (B := .standard) W (.op (.copy (buildR 1) ⟨1, by omega⟩)) s24 s25 1 := by
    have hne : (⟨1, by omega⟩ : Fin rTot) ≠ buildR 0 :=
      Fin.ne_of_val_ne (by simp [buildR, th1BuildReg])
    have hs24_1 : s24.regs ⟨1, by omega⟩ = w_log := by
      simp only [s24, Data.set_regs, Function.update_of_ne hne, hs23_1]
    have he := ExecWithin.copy (B := .standard) (w := W) (x := s24) (d := buildR 1)
      (s := ⟨1, by omega⟩)
    rw [hs24_1] at he; exact he
  have h26 : ExecWithin (B := .standard) W (.op (.copy (buildR 2) ⟨4, by omega⟩)) s25 s26 1 := by
    have hne0 : (⟨4, by omega⟩ : Fin rTot) ≠ buildR 0 :=
      Fin.ne_of_val_ne (by simp [buildR, th1BuildReg])
    have hne1 : (⟨4, by omega⟩ : Fin rTot) ≠ buildR 1 :=
      Fin.ne_of_val_ne (by simp [buildR, th1BuildReg])
    have hs25_4 : s25.regs ⟨4, by omega⟩ = k_th := by
      simp only [s25, s24, Data.set_regs, Function.update_of_ne hne1, Function.update_of_ne hne0,
        hs23_4]
    simpa [s26, hs25_4] using
      ExecWithin.copy (B := .standard) (w := W) (x := s25) (d := buildR 2) (s := ⟨4, by omega⟩)
  have h27_0 : s27.regs ⟨0, by omega⟩ = H := by
    have hne : ∀ j : Fin 36, buildR j ≠ ⟨0, by omega⟩ := fun j h => by
      have hv := congrArg Fin.val h; simp [buildR, th1BuildReg] at hv
    rw [hs27_fr _ hne]
    simp only [s26, s25, s24, Data.set_regs, Function.update_of_ne (hne _).symm, hs23_0]
  have h27_1 : s27.regs ⟨1, by omega⟩ = w_log := by
    have hne : ∀ j : Fin 36, buildR j ≠ ⟨1, by omega⟩ := fun j h => by
      have hv := congrArg Fin.val h; simp [buildR, th1BuildReg] at hv; omega
    rw [hs27_fr _ hne]
    simp only [s26, s25, s24, Data.set_regs, Function.update_of_ne (hne _).symm, hs23_1]
  have hs27_comp : ∀ q, s27.regs (th1CompReg q) = 0 := fun q => by
    have hne : ∀ j : Fin 36, buildR j ≠ th1CompReg q := fun j h => by
      have hv := congrArg Fin.val h; simp [buildR, th1BuildReg, th1CompReg] at hv; omega
    rw [hs27_fr _ hne]
    simp only [s26, s25, s24, Data.set_regs, Function.update_of_ne (hne _).symm]
    dsimp only [s23, s22, s21, s20, s19, s18]; rw [Data.write_regs]
    repeat rw [th1_set_comp_ne _ _ _ (by decide)]
    exact hs17_comp q
  refine ⟨s27, ((h14.seq h15).seq (h16.seq (hs17.seq (h18.seq (h19.seq
    ((h20.seq (h21.seq (h22.seq h23))).seq
      (h24.seq (h25.seq (h26.seq hs27))))))))).mono (by omega),
    h27_0, h27_1, hs27_comp,
    fun a ha => by
      rw [hs27_mem, hbt_lo a ha]
      simp only [Data.comap_mem, s26, s25, s24, s23, s22, s21, s20, s19, s18, Data.set_mem,
        Data.write_mem, Function.update_of_ne (show a ≠ 6 * H by omega), hs17_mem],
    fun a ha1 ha2 => by
      rw [hs27_mem, hbt_mid a ha1 ha2]
      simp only [Data.comap_mem, s26, s25, s24, s23, s22, s21, s20, s19, s18, Data.set_mem,
        Data.write_mem, Function.update_of_ne (show a ≠ 6 * H by omega), hs17_mem],
    by rw [hs27_mem, hbt_6H]; simp [s26, s25, s24, s23],
    fun r mask hr2 hrk hmsk => by rw [hs27_mem]; exact hbt_tab r mask hr2 hrk hmsk⟩

/-! ### Core Theorem 1 Compilation (`theorem1_core`) -/

/-- Core compilation for Theorem 1 parameterized by a predicate `P_sub : FinCNF → Prop` closed under
`restrictCNF` (instantiated with `fun _ => True` for `FinSAT` and with `k`-CNF for `FinKSAT k`). -/
theorem theorem1_core {P_sub : FinCNF → Prop} {α : ℝ} (hα : 1 < α)
    (hP_closed : ∀ (x : FinCNF) (m r : ℕ), P_sub x → P_sub ⟨m, restrictCNF m r x.2⟩)
    (hRed_step : ∃ (r_A : ℕ) (c_A : OracleCode .standard r_A) (out_A : Fin r_A)
        (C_A e_A k_A : ℕ) (d_A : ℝ),
        0 < C_A ∧ 0 < k_A ∧ 0 < d_A ∧
        ∀ (x : FinCNF) (w : ℕ), P_sub x →
          logWidth k_A (⌈(2 : ℝ) ^ x.1⌉₊ + (encFinCNF x).length) ≤ w → InputFits w (encFinCNF x) →
          ∃ y t qs,
            OracleExec w (oracleOf EdgeColoring encEdgeColoring) c_A (.init (encFinCNF x)) y t qs ∧
            y.regs out_A ≤ 1 ∧ (y.regs out_A = 1 ↔ x ∈ FinSAT) ∧
            (∀ qi ∈ qs, qi ∈ Set.range encEdgeColoring) ∧
            (t : ℝ) ≤ (C_A : ℝ) * (((encFinCNF x).length + 1 : ℕ) : ℝ) ^ e_A *
              ((2 : ℝ) ^ x.1) ^ (1 - d_A) + (C_A : ℝ) * (((encFinCNF x).length + 1 : ℕ) : ℝ) ^ e_A ∧
            ((qs.map fun qi => (α ^ ((querySize encEdgeColoring (·.graph.numVertices) qi) ^ 2)) ^
                (1 - (1 / 2 : ℝ))).sum : ℝ) ≤
              (C_A : ℝ) * (((encFinCNF x).length + 1 : ℕ) : ℝ) ^ e_A *
                ((2 : ℝ) ^ x.1) ^ (1 - d_A) +
              (C_A : ℝ) * (((encFinCNF x).length + 1 : ℕ) : ℝ) ^ e_A) :
    ∃ (σ : ℝ) (C e kw r : ℕ) (prog : Code .standard r) (out : Fin r),
      0 < σ ∧ 0 < C ∧ 0 < kw ∧ prog.IsRandFree ∧
      ∀ (x : FinCNF) (W : ℕ), P_sub x →
        logWidth kw (C * ((encFinCNF x).length + 1) ^ e *
          ⌈(2 : ℝ) ^ ((1 - σ) * (x.1 : ℝ))⌉₊ + C + (encFinCNF x).length) ≤ W →
        InputFits W (encFinCNF x) →
        prog.Answers out W (encFinCNF x) (x ∈ FinSAT)
          (C * ((encFinCNF x).length + 1) ^ e * ⌈(2 : ℝ) ^ ((1 - σ) * (x.1 : ℝ))⌉₊ + C) := by
  obtain ⟨r_A, c_A, out_A, C_A, e_A, k_A, d_A, hC_A, hk_A, hd_A, hA⟩ := hRed_step
  have hlogα : 0 < Real.log α := Real.log_pos hα
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set ε_B : ℝ := min d_A (1 / 2)
  have hε_B : 0 < ε_B := lt_min hd_A (by norm_num)
  let B_L : ℕ := ⌈48 * ((e_A : ℝ) + 1) * Real.log 2 / Real.log α⌉₊ + 8
  let b : ℕ := ⌈48 * Real.log 2 / Real.log α⌉₊ + 8
  let t₀ : ℕ := ⌈Real.sqrt (2 * (Real.log (3 * (C_A : ℝ)) + (e_A : ℝ) * Real.log 2) /
    Real.log α + 2)⌉₊ + 4
  have hBL_ge : 48 * ((e_A : ℝ) + 1) * Real.log 2 / Real.log α ≤ (B_L : ℝ) := by
    have := Nat.le_ceil (48 * ((e_A : ℝ) + 1) * Real.log 2 / Real.log α)
    dsimp only [B_L]; push_cast; linarith
  have hb_ge : 48 * Real.log 2 / Real.log α ≤ (b : ℝ) := by
    have := Nat.le_ceil (48 * Real.log 2 / Real.log α)
    dsimp only [b]; push_cast; linarith
  have ht0_ge : Real.sqrt (2 * (Real.log (3 * (C_A : ℝ)) + (e_A : ℝ) * Real.log 2) /
      Real.log α + 2) ≤ ((t₀ - 2 : ℕ) : ℝ) := by
    have := Nat.le_ceil (Real.sqrt (2 * (Real.log (3 * (C_A : ℝ)) + (e_A : ℝ) * Real.log 2) /
      Real.log α + 2))
    have ht0_ge2 : 2 ≤ t₀ := by omega
    rw [Nat.cast_sub ht0_ge2]; dsimp only [t₀]; push_cast; linarith
  have hBL_pos : 0 < B_L := by omega
  have hb_pos : 0 < b := by omega
  set σ : ℝ := min (1 / 4 : ℝ) (ε_B / (2 * (b : ℝ)))
  have hσ_pos : 0 < σ := lt_min (by norm_num) (by positivity)
  have hσ_le : σ ≤ 1 / 4 := min_le_left _ _
  let e_fin : ℕ := max (B_L + 2) (e_A + 2)
  let K_α : ℕ := ⌈36 / Real.log α + 96⌉₊ + 1
  have hK_α_ge : (36 / Real.log α + 96 : ℝ) ≤ (K_α : ℝ) := by
    have := Nat.le_ceil (36 / Real.log α + 96); dsimp only [K_α]; push_cast; linarith
  let K_step : ℕ := (7 + K_α) * (2 * C_A) + r_A + 60
  let C_bf : ℕ := 30 * 2 ^ B_L + 40
  let C_tab : ℕ := 6 ^ (t₀ ^ 2) * (900 * (t₀ ^ 2 + 2) + 900) + 100
  let C_fin : ℕ := C_bf + C_tab + 40 * K_step * 2 ^ b + 200
  let kw_fin : ℕ := 4 * (k_A + B_L + b + t₀ ^ 2 + 20)
  let prog := theorem1Prog B_L b t₀ c_A out_A
  have hC_fin_ge : 200 ≤ C_fin := by dsimp only [C_fin]; omega
  have hkw_ge : 20 ≤ kw_fin := by dsimp only [kw_fin]; omega
  have he_fin_ge2 : 2 ≤ e_fin := by dsimp only [e_fin]; omega
  have he_fin_BL : B_L + 2 ≤ e_fin := by dsimp only [e_fin]; omega
  have he_fin_eA : e_A + 1 ≤ e_fin := by dsimp only [e_fin]; omega
  have hK_step_ge2 : 2 ≤ K_step := by dsimp only [K_step]; omega
  have hC_fin_bf : C_bf + 200 ≤ C_fin := by dsimp only [C_fin]; omega
  have hC_fin_tab : C_tab + 40 * K_step * 2 ^ b + 200 ≤ C_fin := by dsimp only [C_fin]; omega
  have hkw_t0 : 4 * (t₀ ^ 2 + 10) ≤ kw_fin := by dsimp only [kw_fin]; omega
  have hkw_b : 4 * (b + 10) ≤ kw_fin := by dsimp only [kw_fin]; omega
  have hkw_BL : B_L ≤ kw_fin := by dsimp only [kw_fin]; omega
  have hkw_kA : 2 * k_A + 3 ≤ kw_fin := by dsimp only [kw_fin]; omega
  refine ⟨σ, C_fin, e_fin, kw_fin, _, prog, ⟨7, by omega⟩, hσ_pos, by omega, by omega,
    isRandFree_theorem1Prog B_L b t₀ c_A out_A, fun x W hPx hW _ => ?_⟩
  set n := x.1; set L := (encFinCNF x).length; set m := n / b
  set T_fin := C_fin * (L + 1) ^ e_fin * ⌈(2 : ℝ) ^ ((1 - σ) * (n : ℝ))⌉₊ + C_fin
  have hW_ge : kw_fin * (Nat.log 2 (T_fin + L) + 1) ≤ W := hW
  have hW_ge_kw : kw_fin ≤ W := (Nat.le_mul_of_pos_right kw_fin (Nat.succ_pos _)).trans hW_ge
  set w_log := W - 3; set H := 2 ^ w_log
  have hL_pos : 1 ≤ L := encFinCNF_length_pos x
  obtain ⟨hceil_pos, hH_gt, h6H, h2pow_n, hlog_2n, hlog_ge_n, hw_ge_n, hW_lt_H⟩ :=
    th1_width_bounds (by omega : 0 < C_fin) hL_pos hσ_le hkw_ge hW_ge
  change T_fin + L < H at hH_gt
  change 6 * H < 2 ^ W at h6H
  change 2 ^ n ≤ (T_fin + L) ^ 2 at h2pow_n
  change Nat.log 2 (⌈(2 : ℝ) ^ n⌉₊ + L) + 1 ≤ 2 * (Nat.log 2 (T_fin + L) + 1) at hlog_2n
  change n ≤ 2 * (Nat.log 2 (T_fin + L) + 1) at hlog_ge_n
  change n + 10 ≤ w_log at hw_ge_n
  change W < H at hW_lt_H
  have h2L_lt_H : 2 * L + 2 < H := by
    have hL1_le : L + 1 ≤ (L + 1) ^ e_fin := le_self_pow₀ (by omega) (by omega)
    have hmul : 2 * (L + 1) ≤ C_fin * (L + 1) ^ e_fin * ⌈(2 : ℝ) ^ ((1 - σ) * (n : ℝ))⌉₊ := by
      calc 2 * (L + 1) ≤ C_fin * (L + 1) ^ e_fin := Nat.mul_le_mul (by omega) hL1_le
        _ = C_fin * (L + 1) ^ e_fin * 1 := (Nat.mul_one _).symm
        _ ≤ C_fin * (L + 1) ^ e_fin * ⌈(2 : ℝ) ^ ((1 - σ) * (n : ℝ))⌉₊ :=
          Nat.mul_le_mul_left _ hceil_pos
    have : 2 * (L + 1) ≤ T_fin := by dsimp only [T_fin]; omega
    omega
  have hlogL1_le : B_L * Nat.log 2 (L + 1) < H := by
    have h3 : Nat.log 2 (L + 1) ≤ Nat.log 2 (T_fin + L) + 1 := by
      have : L + 1 ≤ T_fin + L := by dsimp only [T_fin]; omega
      exact (Nat.log_mono_right this).trans (Nat.le_succ _)
    have h4 : B_L * (Nat.log 2 (T_fin + L) + 1) ≤ W :=
      (Nat.mul_le_mul_right _ hkw_BL).trans hW_ge
    have := Nat.mul_le_mul_left B_L h3; omega
  have hBL_f : Fits W B_L := by
    have hBL_le : B_L ≤ W :=
      le_trans (Nat.le_mul_of_pos_right _ (by omega : 1 ≤ Nat.log 2 (T_fin + L) + 1))
        ((Nat.mul_le_mul_right _ hkw_BL).trans hW_ge)
    change B_L < 2 ^ W; omega
  have hmul_f : Fits W (B_L * Nat.log 2 (L + 1)) := by
    change B_L * Nat.log 2 (L + 1) < 2 ^ W; omega
  obtain ⟨s9, s13, hstage0, hs13_mem, hs13_6, hs13_low, hs13_comp, hs13_bf,
    hs9_0, hs9_1, hs9_3⟩ :=
    theorem1_stage0 (r_A := r_A) (B_L := B_L) x (by omega) h6H (by omega) hBL_f hmul_f
  let rTot := 73 + ((24 + 1) + (((r_A + 6) + 28 + 18) + 3))
  let x0 : Data rTot := .init (encFinCNF x)
  let compR := th1CompReg (r_A := r_A); let bfR := th1BfReg (r_A := r_A)
  -- Branch split: small formula (Branch B) vs large formula (Branch A)
  by_cases hsmall : B_L * Nat.log 2 (L + 1) < n
  · -- BRANCH B: Method of Four Russians
    have hc_br : (Cond.lt ⟨6, by omega⟩ ⟨3, by omega⟩).Holds s13 := by
      have hs13_3 : s13.regs ⟨3, by omega⟩ = n :=
        (hs13_low ⟨3, by omega⟩ (by dsimp; omega)).trans hs9_3
      simp only [Cond.Holds, hs13_6, hs13_3]; exact hsmall
    set k_th := Nat.sqrt (n / 6) + t₀
    have hk_sq_le : k_th.choose 2 ≤ n / 6 + t₀ ^ 2 := th1_k_choose_le n t₀
    have ht0_w : 4 * (t₀ ^ 2 + 10) ≤ W := hkw_t0.trans hW_ge_kw
    have hpow_k : 2 ^ (k_th.choose 2 + 1) ≤ H :=
      Nat.pow_le_pow_right Nat.two_pos (by omega)
    have hw_k : 2 ≤ k_th → k_th.choose 2 + 4 ≤ w_log := fun _ => by omega
    have hbuild_le := th1_build_time_le n t₀
    have ht0_lt_H : t₀ < H := by
      have ht0_le : t₀ ≤ t₀ ^ 2 := Nat.le_self_pow (by omega) _
      exact lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right Nat.two_pos (by omega))
    have hkth_lt_H : k_th < H := by
      have hsq : Nat.sqrt (n / 6) ≤ n := (Nat.sqrt_le_self _).trans (Nat.div_le_self _ _)
      have ht0_le : t₀ ≤ t₀ ^ 2 := Nat.le_self_pow (by omega) _
      have h8log : 8 * (Nat.log 2 (T_fin + L) + 1) ≤ W :=
        (Nat.mul_le_mul_right _ (by omega : 8 ≤ kw_fin)).trans hW_ge
      have hnt_w : n + t₀ ^ 2 ≤ w_log := by omega
      have hnt_H : n + t₀ ^ 2 < H :=
        lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right Nat.two_pos hnt_w)
      omega
    have hn_lt_H : n < H :=
      lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right Nat.two_pos (by omega))
    have hL_lt_H : L < 2 ^ (W - 3) := by dsimp only [H, w_log] at h2L_lt_H; omega
    have hH_ge16 : 16 ≤ 2 ^ (W - 3) := by dsimp only [H, w_log] at hW_lt_H; omega
    obtain ⟨s27, hbrB_build, hs27_0, hs27_1, hs27_comp, hs27_lo, hs27_mid, hs27_6H, hs27_tab⟩ :=
      theorem1_branchB_build (r_A := r_A) (t₀ := t₀) (W := W) (n := n) (L := L)
        s9 s13 hs13_mem rfl hs13_low hs13_comp hs9_0 hs9_1 hs9_3 h6H hH_ge16 hL_lt_H hn_lt_H
        ht0_lt_H hkth_lt_H hpow_k hw_k
    -- Query size bound and step time bound via Theorem1Arithmetic
    have hA_on_q : ∀ (r_idx : ℕ), r_idx < 2 ^ (n - m) →
        let x' : FinCNF := ⟨m, restrictCNF m r_idx x.2⟩
        ∃ (y_A : Data r_A) (t_A : ℕ) (qs_A : List (List ℕ)),
          OracleExec w_log (oracleOf EdgeColoring encEdgeColoring)
            c_A (.init (encFinCNF x')) y_A t_A qs_A ∧
          y_A.regs out_A = (oracleOf FinSAT encFinCNF (encFinCNF x')).toNat ∧
          (∀ qi ∈ qs_A, ∃ inst : EdgeColoringInstance, encEdgeColoring inst = qi ∧
            inst.graph.numVertices ≤ k_th) ∧
          11 * (encFinCNF x').length + 7 * t_A +
              (qs_A.map fun qi => (18 * qi.length + 55) + 5).sum + r_A + 20 ≤
            11 * (encFinCNF x').length + K_step * (L + 1) ^ e_A * ⌈((2 : ℝ) ^ m) ^ (1 - ε_B)⌉₊ +
              K_step * (L + 1) ^ e_A := by
      intro r_idx _
      let x' : FinCNF := ⟨m, restrictCNF m r_idx x.2⟩
      have hPx' : P_sub x' := hP_closed x m r_idx hPx
      have hL'_le : (encFinCNF x').length ≤ L := by
        have := length_encodeClauses_restrictCNF_le m r_idx x.2
        have h1 := encFinCNF_length x'; have h2 := encFinCNF_length x
        dsimp only [L, x'] at *; omega
      have hw_log_A : logWidth k_A (⌈(2 : ℝ) ^ m⌉₊ + (encFinCNF x').length) ≤ w_log := by
        have h1 : Nat.log 2 (⌈(2 : ℝ) ^ m⌉₊ + (encFinCNF x').length) + 1 ≤
            Nat.log 2 (⌈(2 : ℝ) ^ n⌉₊ + L) + 1 :=
          Nat.add_le_add_right (Nat.log_mono_right (by
            have : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ n :=
              pow_le_pow_right₀ (by norm_num) (Nat.div_le_self n b)
            have := Nat.ceil_mono this; omega)) 1
        have h2 : k_A * (Nat.log 2 (⌈(2 : ℝ) ^ m⌉₊ + (encFinCNF x').length) + 1) ≤
            2 * k_A * (Nat.log 2 (T_fin + L) + 1) := by
          calc k_A * (Nat.log 2 (⌈(2 : ℝ) ^ m⌉₊ + (encFinCNF x').length) + 1)
              ≤ k_A * (2 * (Nat.log 2 (T_fin + L) + 1)) := Nat.mul_le_mul_left _ (h1.trans hlog_2n)
            _ = 2 * k_A * (Nat.log 2 (T_fin + L) + 1) := by ring
        have h3 : (2 * k_A + 3) * (Nat.log 2 (T_fin + L) + 1) ≤ W :=
          (Nat.mul_le_mul_right _ hkw_kA).trans hW_ge
        have h4 : 2 * k_A * (Nat.log 2 (T_fin + L) + 1) + 3 ≤
            (2 * k_A + 3) * (Nat.log 2 (T_fin + L) + 1) := by
          have : 1 ≤ Nat.log 2 (T_fin + L) + 1 := by omega
          rw [add_mul]; have := Nat.mul_le_mul_left 3 this; omega
        dsimp only [logWidth, w_log]; omega
      have hfits_x' : InputFits w_log (encFinCNF x') :=
        inputFits_encFinCNF (by
          have hlog_mL : Nat.log 2 (m + (encFinCNF x').length) + 1 ≤
              2 * (Nat.log 2 (T_fin + L) + 1) := by
            have hle' : m + (encFinCNF x').length ≤ ⌈(2 : ℝ) ^ n⌉₊ + L := by
              have h2n : 2 ^ n ≤ ⌈(2 : ℝ) ^ n⌉₊ := by exact_mod_cast Nat.le_ceil ((2 : ℝ) ^ n)
              have : m ≤ n := Nat.div_le_self n b
              have : n < 2 ^ n := Nat.lt_two_pow_self
              omega
            exact (Nat.add_le_add_right (Nat.log_mono_right hle') 1).trans hlog_2n
          have h3 : 4 * (Nat.log 2 (T_fin + L) + 1) ≤ w_log := by
            have : 8 * (Nat.log 2 (T_fin + L) + 1) ≤ W :=
              (Nat.mul_le_mul_right _ (by omega : 8 ≤ kw_fin)).trans hW_ge
            omega
          change 2 * (Nat.log 2 (m + (encFinCNF x').length) + 1) ≤ w_log; omega)
      obtain ⟨y_A, t_A, qs_A, hex_A, hyA_le, hyA_iff, hvalid_A, ht_A, hsum_A⟩ :=
        hA x' w_log hPx' hw_log_A hfits_x'
      have hyA_out : y_A.regs out_A = (oracleOf FinSAT encFinCNF (encFinCNF x')).toNat := by
        by_cases hxS : x' ∈ FinSAT
        · rw [hyA_iff.mpr hxS, (oracleOf_enc FinSAT encFinCNF x').mpr hxS]; rfl
        · have hne : y_A.regs out_A ≠ 1 := fun h => hxS (hyA_iff.mp h)
          have h0 : y_A.regs out_A = 0 := by omega
          have hf : oracleOf FinSAT encFinCNF (encFinCNF x') = false := by
            cases h : oracleOf FinSAT encFinCNF (encFinCNF x')
            · rfl
            · exact absurd ((oracleOf_enc FinSAT encFinCNF x').mp h) hxS
          rw [h0, hf]; rfl
      have hcov : ∀ qi ∈ qs_A, ∃ inst : EdgeColoringInstance, encEdgeColoring inst = qi ∧
          inst.graph.numVertices ≤ k_th := by
        intro qi hqi
        obtain ⟨inst, rfl⟩ := hvalid_A qi hqi
        refine ⟨inst, rfl, ?_⟩
        set t := inst.graph.numVertices
        have hterm : (α ^ (t ^ 2)) ^ (1 - (1 / 2 : ℝ)) ≤
            (qs_A.map fun r =>
              (α ^ ((querySize encEdgeColoring (·.graph.numVertices) r) ^ 2)) ^
                (1 - (1 / 2 : ℝ))).sum := by
          have hmem : (α ^ (t ^ 2)) ^ (1 - (1 / 2 : ℝ)) ∈ qs_A.map (fun r =>
              (α ^ ((querySize encEdgeColoring (·.graph.numVertices) r) ^ 2)) ^
                (1 - (1 / 2 : ℝ))) :=
            List.mem_map.mpr ⟨encEdgeColoring inst, hqi, by rw [querySize_enc]⟩
          exact List.single_le_sum (fun v hv => by
            obtain ⟨r, -, rfl⟩ := List.mem_map.mp hv
            exact Real.rpow_nonneg (by positivity) _) _ hmem
        have h1 : (α ^ (t ^ 2)) ^ (1 / 2 : ℝ) ≤
            3 * (C_A : ℝ) * (((L + 1 : ℕ) : ℝ) ^ e_A) * (2 : ℝ) ^ m := by
          have hL'r : (((encFinCNF x').length + 1 : ℕ) : ℝ) ^ e_A ≤ ((L + 1 : ℕ) : ℝ) ^ e_A :=
            pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hL'_le 1) e_A
          have h2m1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
          have hpow_m_le : ((2 : ℝ) ^ m) ^ (1 - d_A) ≤ (2 : ℝ) ^ m :=
            (Real.rpow_le_rpow_of_exponent_le h2m1 (by linarith : 1 - d_A ≤ 1)).trans
              (by rw [Real.rpow_one])
          have hsub : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
          rw [← hsub]
          have hsum_A' := hterm.trans hsum_A
          have hmul1 : (C_A : ℝ) * (((encFinCNF x').length + 1 : ℕ) : ℝ) ^ e_A *
              ((2 : ℝ) ^ m) ^ (1 - d_A) ≤
              (C_A : ℝ) * ((L + 1 : ℕ) : ℝ) ^ e_A * (2 : ℝ) ^ m :=
            mul_le_mul (mul_le_mul_of_nonneg_left hL'r (by positivity)) hpow_m_le
              (Real.rpow_nonneg (by positivity) _) (by positivity)
          have hmul2 : (C_A : ℝ) * (((encFinCNF x').length + 1 : ℕ) : ℝ) ^ e_A ≤
              (C_A : ℝ) * ((L + 1 : ℕ) : ℝ) ^ e_A * (2 : ℝ) ^ m :=
            (mul_le_mul_of_nonneg_left hL'r (show 0 ≤ (C_A : ℝ) by positivity)).trans
              (le_mul_of_one_le_right (by positivity) h2m1)
          have hX_nn : (0 : ℝ) ≤ (C_A : ℝ) * ((L + 1 : ℕ) : ℝ) ^ e_A * (2 : ℝ) ^ m := by
            positivity
          linarith
        exact th1_query_numVertices_le hα hC_A hBL_pos hb_pos (by omega) hsmall hBL_ge hb_ge
          ht0_ge h1
      have htime_n := th1_step_time_le (r_A := r_A) (K_step := K_step) (ε_B := ε_B)
        hα hK_α_ge rfl (min_le_left _ _) hL'_le ht_A hsum_A hvalid_A
      exact ⟨y_A, t_A, qs_A, hex_A, hyA_out, hcov, by dsimp only [x'] at htime_n ⊢; omega⟩
    -- Execute satBranchOracleCode b compiled against wrapStampedOracle
    have hw_b : Fits w_log b := by
      have hb_w : b + 10 ≤ w_log := by
        have : 4 * (b + 10) ≤ W := hkw_b.trans hW_ge_kw
        omega
      exact lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right Nat.two_pos (by omega))
    have hw_pow : Fits w_log (2 ^ (n - m)) :=
      Nat.pow_lt_pow_right Nat.one_lt_two (by have := Nat.sub_le n m; omega)
    have hw_mem : Fits w_log (2 * L + 2) := by change 2 * L + 2 < H; omega
    have hw_n : Fits w_log (2 * n + 2) := by
      have h1 : 2 * n + 2 < 2 ^ (n + 2) := by
        have := Nat.lt_two_pow_self (n := n); rw [pow_add]; norm_num; omega
      exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right Nat.two_pos (by omega))
    obtain ⟨y_B, t_B, qs_B, hex_B, hyB_le, hyB_iff, hqs_B, ht_B⟩ :=
      satBranchOracleCode_exec (w := w_log) (O := oracleOf FinSAT encFinCNF) (x := x) (by omega)
        (fun r _ => by rw [Bool.eq_iff_iff, oracleOf_enc, mem_finSAT_iff]; simp) hw_b hw_pow
        hw_mem hw_n
    let s28 := s27.set (compR callerWidthReg) w_log
    let s29 := s28.set (compR (subReg ⟨3, by omega⟩)) H
    let s30 := s29.set (compR (subReg ⟨4, by omega⟩)) w_log
    let subA := wrapStampedOracle c_A out_A edgeColoringTableLookupCode
    let r_sub_A := (r_A + 6) + 28 + 18
    let T_wso : List ℕ → ℕ := fun q =>
      11 * q.length + K_step * (L + 1) ^ e_A * ⌈((2 : ℝ) ^ m) ^ (1 - ε_B)⌉₊ +
        K_step * (L + 1) ^ e_A
    let Inv (mem : ℕ → ℕ) (rs : Fin (r_sub_A + 3) → ℕ) (k : ℕ) : Prop :=
      rs ⟨3, by omega⟩ = H ∧ rs ⟨4, by omega⟩ = w_log ∧ rs ⟨5, by omega⟩ + k ≤ qs_B.length ∧
        StampLe (2 * H) H (rs ⟨5, by omega⟩) mem ∧ mem (6 * H) = k_th ∧
        ∀ r mask, 2 ≤ r → r ≤ k_th → mask < 2 ^ (r.choose 2) →
          mem (H + (2 ^ (r.choose 2) + mask)) =
            matchingCoverDP (denseGraphOfMask r mask).toSimpleGraph
              (denseGraphOfMask r mask).toSimpleGraph.edgeFinset
    have hInv0 : Inv (s30.comap compR).mem ((s30.comap compR).regs ∘ subReg) qs_B.length := by
      have hW3 : (callerWidthReg (r_c := 24) (r_s := r_sub_A + 3)) ≠ subReg ⟨3, by omega⟩ :=
        callerWidthReg_ne_subReg _
      have hW4 : (callerWidthReg (r_c := 24) (r_s := r_sub_A + 3)) ≠ subReg ⟨4, by omega⟩ :=
        callerWidthReg_ne_subReg _
      have hW5 : (callerWidthReg (r_c := 24) (r_s := r_sub_A + 3)) ≠ subReg ⟨5, by omega⟩ :=
        callerWidthReg_ne_subReg _
      have h34 : (subReg ⟨3, by omega⟩ : Fin ((24 + 1) + (r_sub_A + 3))) ≠ subReg ⟨4, by omega⟩ :=
        subReg_injective.ne (Fin.ne_of_val_ne (by dsimp; decide))
      have h35 : (subReg ⟨3, by omega⟩ : Fin ((24 + 1) + (r_sub_A + 3))) ≠ subReg ⟨5, by omega⟩ :=
        subReg_injective.ne (Fin.ne_of_val_ne (by dsimp; decide))
      have h45 : (subReg ⟨4, by omega⟩ : Fin ((24 + 1) + (r_sub_A + 3))) ≠ subReg ⟨5, by omega⟩ :=
        subReg_injective.ne (Fin.ne_of_val_ne (by dsimp; decide))
      refine ⟨by
          dsimp only [Data.comap_regs, Function.comp_apply, s30, s29, s28, compR]
          rw [Data.set_regs, Function.update_of_ne (th1CompReg_inj.ne h34), Data.set_regs,
            Function.update_self],
        by simp only [Data.comap_regs, Function.comp_apply, s30, Data.set_regs,
          Function.update_self],
        by
          dsimp only [Data.comap_regs, Function.comp_apply, s30, s29, s28, compR]
          rw [Data.set_regs, Function.update_of_ne (th1CompReg_inj.ne h45.symm),
            Data.set_regs, Function.update_of_ne (th1CompReg_inj.ne h35.symm),
            Data.set_regs, Function.update_of_ne (th1CompReg_inj.ne hW5.symm),
            hs27_comp, Nat.zero_add],
        fun a ha => by
          have hm : (s30.comap compR).mem (2 * H + 2 * a) = x0.mem (2 * H + 2 * a) := by
            simp only [Data.comap_mem, s30, s29, s28, Data.set_mem]
            rw [hs27_mid _ (by dsimp only [H, w_log] at ha ⊢; omega)
              (by dsimp only [H, w_log] at ha ⊢; omega), hs13_mem]
          rw [hm]
          obtain ⟨u, hu⟩ := Nat.exists_eq_succ_of_ne_zero (show 2 * H + 2 * a ≠ 0 by omega)
          have hmem_zero : x0.mem (2 * H + 2 * a) = 0 := by
            simp only [x0, hu, Data.init_mem_succ, List.getD_eq_getElem?_getD]
            rw [List.getElem?_eq_none (by change L ≤ u; omega)]; rfl
          rw [hmem_zero]; exact Nat.zero_le _,
        by simp only [Data.comap_mem, s30, s29, s28, Data.set_mem]; exact hs27_6H,
        fun r mask hr2 hrk hmsk => by
          simp only [Data.comap_mem, s30, s29, s28, Data.set_mem]
          exact hs27_tab r mask hr2 hrk hmsk⟩
    have hcomp_W : (s30.comap compR).regs callerWidthReg = w_log := by
      have hW3 : (callerWidthReg (r_c := 24) (r_s := r_sub_A + 3)) ≠ subReg ⟨3, by omega⟩ :=
        callerWidthReg_ne_subReg _
      have hW4 : (callerWidthReg (r_c := 24) (r_s := r_sub_A + 3)) ≠ subReg ⟨4, by omega⟩ :=
        callerWidthReg_ne_subReg _
      dsimp only [Data.comap_regs, s30, s29, s28, compR]
      rw [Data.set_regs, Function.update_of_ne (th1CompReg_inj.ne hW4),
        Data.set_regs, Function.update_of_ne (th1CompReg_inj.ne hW3),
        Data.set_regs, Function.update_self]
    have hcomp_regs : (s30.comap compR).regs ∘ callerReg =
        (Data.init (encFinCNF x) (r := 24)).regs := by
      funext i
      dsimp only [Data.comap_regs, Function.comp_apply, s30, s29, s28, compR]
      rw [Data.set_regs, Function.update_of_ne (th1CompReg_inj.ne (callerReg_ne_subReg i _)),
        Data.set_regs, Function.update_of_ne (th1CompReg_inj.ne (callerReg_ne_subReg i _)),
        Data.set_regs, Function.update_of_ne (th1CompReg_inj.ne (callerReg_ne_callerWidthReg i)),
        hs27_comp, Data.init_regs]
    have hcomp_mem : ∀ a < H, (s30.comap compR).mem a =
        (Data.init (encFinCNF x) (r := 24)).mem a := fun a ha => by
      simp only [Data.comap_mem, s30, s29, s28, Data.set_mem, hs27_lo a ha, hs13_mem]
      rfl
    have hqsB_fits : ∀ k_rem, k_rem ≤ qs_B.length → ∀ gen₀, gen₀ + k_rem ≤ qs_B.length →
        1 ≤ k_rem → Fits W (gen₀ + 1) := by
      intro k_rem _ gen₀ hgk hk1
      have h1 : qs_B.length = 2 ^ (n - m) := by rw [hqs_B]; simp [m, n]
      have h2 : 2 ^ (n - m) < H := by exact_mod_cast hw_pow
      change gen₀ + 1 < 2 ^ W; omega
    obtain ⟨comp_out, hcomp_out, _, hcomp_regs_out, _, _⟩ :=
      compileOracle_exec (W := W) (w := w_log) (c := satBranchOracleCode b) (sub := subA)
        (T_sub := T_wso) (Inv := Inv) (by omega)
        (Data.Bounded.init (inputFits_encFinCNF (by
          have h1 : Nat.log 2 (n + L) + 1 ≤ 2 * (Nat.log 2 (T_fin + L) + 1) := by
            have : n + L ≤ ⌈(2 : ℝ) ^ n⌉₊ + L := by
              have h2n : 2 ^ n ≤ ⌈(2 : ℝ) ^ n⌉₊ := by exact_mod_cast Nat.le_ceil ((2 : ℝ) ^ n)
              have : n < 2 ^ n := Nat.lt_two_pow_self; omega
            exact (Nat.add_le_add_right (Nat.log_mono_right this) 1).trans hlog_2n
          have h2 : 4 * (Nat.log 2 (T_fin + L) + 1) ≤ w_log := by
            have : 8 * (Nat.log 2 (T_fin + L) + 1) ≤ W :=
              (Nat.mul_le_mul_right _ (by omega : 8 ≤ kw_fin)).trans hW_ge
            omega
          change 2 * (Nat.log 2 (n + L) + 1) ≤ w_log; omega))) hex_B
        (fun m₁ m₂ rs k hagree ⟨h3, h4, h5, hst, h6, htab⟩ =>
          ⟨h3, h4, h5, fun a ha => by rw [← hagree _ (by omega)]; exact hst a ha,
            by rw [← hagree _ (by omega)]; exact h6,
            fun r mask hr2 hrk hmsk => by
              have : 1 ≤ 2 ^ (r.choose 2) := Nat.one_le_two_pow
              rw [← hagree _ (by omega)]; exact htab r mask hr2 hrk hmsk⟩)
        (fun m rs k u v ⟨h3, h4, h5, hst, h6, htab⟩ => ⟨by simp [h3], by simp [h4], by simp [h5],
          by simpa using hst, h6, htab⟩)
        (fun q k xs hq hk hbl hq_eq h1 ⟨h3, h4, h5, hst, h6, htab⟩ => by
          rw [hqs_B] at hq
          obtain ⟨r_idx, hr_mem, hr_eq⟩ := List.mem_map.mp hq
          rw [List.mem_range] at hr_mem
          obtain ⟨y_A, t_A, qs_A, hex_A, hyA_out, hcov, ht_wso⟩ := hA_on_q r_idx hr_mem
          have hq_fits_log : InputFits w_log q := by
            rw [← hr_eq]
            exact inputFits_encFinCNF (by
              have hL' : (encFinCNF ⟨m, restrictCNF m r_idx x.2⟩).length ≤ L := by
                have := length_encodeClauses_restrictCNF_le m r_idx x.2
                have h1 := encFinCNF_length ⟨m, restrictCNF m r_idx x.2⟩
                have h2 := encFinCNF_length x; dsimp only [L] at *; omega
              have h1' : Nat.log 2 (m + (encFinCNF ⟨m, restrictCNF m r_idx x.2⟩).length) + 1 ≤
                  2 * (Nat.log 2 (T_fin + L) + 1) := by
                have : m + (encFinCNF ⟨m, restrictCNF m r_idx x.2⟩).length ≤
                    ⌈(2 : ℝ) ^ n⌉₊ + L := by
                  have h2n : 2 ^ n ≤ ⌈(2 : ℝ) ^ n⌉₊ := by exact_mod_cast Nat.le_ceil ((2 : ℝ) ^ n)
                  have : m ≤ n := Nat.div_le_self n b
                  have : n < 2 ^ n := Nat.lt_two_pow_self; omega
                exact (Nat.add_le_add_right (Nat.log_mono_right this) 1).trans hlog_2n
              have h2' : 4 * (Nat.log 2 (T_fin + L) + 1) ≤ w_log := by
                have : 8 * (Nat.log 2 (T_fin + L) + 1) ≤ W :=
                  (Nat.mul_le_mul_right _ (by omega : 8 ≤ kw_fin)).trans hW_ge
                omega
              change 2 * (Nat.log 2 (m + (encFinCNF ⟨m, restrictCNF m r_idx x.2⟩).length) + 1) ≤
                w_log
              omega)
          obtain ⟨zo, hzo, hzo2, hzo3, hzo4, hzo5, hzo_st, hzo_fr⟩ :=
            wrapStampedOracle_exec (W := W) (w_log := w_log) (H := H)
              (gen₀ := xs.regs ⟨5, by omega⟩) (O := oracleOf EdgeColoring encEdgeColoring)
              (c_A := c_A) (out_A := out_A) (sub := edgeColoringTableLookupCode)
              (T_sub := fun qi => 18 * qi.length + 55) le_rfl (by omega)
              (hqsB_fits k (by omega) _ h5 hk) hq_fits_log (hr_eq ▸ hex_A)
              (fun qi xs_i hqi hbl_i hql_i hqb_i hqg_i hqrep_i hfr_i => by
                obtain ⟨inst, hinst, hinst_v⟩ := hcov qi hqi
                have hmem_k : xs_i.mem (6 * H) = k_th := (hfr_i (6 * H) (by omega)).trans h6
                have htab_i : ∀ r msk, 2 ≤ r → r ≤ k_th → msk < 2 ^ (r.choose 2) →
                    xs_i.mem (H + (2 ^ (r.choose 2) + msk)) =
                      matchingCoverDP (denseGraphOfMask r msk).toSimpleGraph
                        (denseGraphOfMask r msk).toSimpleGraph.edgeFinset := by
                  intro r msk hr2 hrk hmsk
                  have hlt_p : 2 ^ (r.choose 2) + msk < 2 ^ (r.choose 2 + 1) := by
                    rw [pow_succ]; omega
                  have h2p : 2 ^ (r.choose 2 + 1) ≤ 2 ^ (k_th.choose 2 + 1) :=
                    Nat.pow_le_pow_right Nat.two_pos
                      (Nat.add_le_add_right (Nat.choose_le_choose 2 hrk) 1)
                  exact (hfr_i _ (by omega)).trans (htab r msk hr2 hrk hmsk)
                obtain ⟨z_e, hz_e, hz_e4, hz_emem⟩ :=
                  edgeColoringTableLookupCode_exec (W := W) (H := H) (k := k_th) (base := 2 * H)
                    (gen := xs.regs ⟨5, by omega⟩ + 1) (x := xs_i) (inst := inst) rfl h6H
                    (by have h21 : 2 ^ 1 ≤ 2 ^ (k_th.choose 2 + 1) :=
                          Nat.pow_le_pow_right Nat.two_pos (by omega)
                        rw [pow_one] at h21; omega)
                    hpow_k hmem_k htab_i (by rw [hinst]; exact hbl_i) (by rw [hinst]; exact hql_i)
                    hqb_i hqg_i (by rw [hinst]; exact hqrep_i) hinst_v
                exact ⟨z_e, hz_e.mono (by rw [hinst]), by rw [← hinst]; exact hz_e4, hz_emem⟩)
              hbl h1 hq_eq h3 h4 rfl hst
          have hT_eq : 11 * q.length + 7 * t_A +
              (qs_A.map fun qi => 18 * qi.length + 55 + 5).sum + r_A + 20 ≤ T_wso q := by
            dsimp only [T_wso]; rw [← hr_eq]; exact ht_wso
          refine ⟨zo, hzo.mono hT_eq, hzo2.trans (hr_eq ▸ hyA_out), fun a ha => hzo_fr a (by omega),
            hzo3, hzo4, by omega, by rw [hzo5]; exact hzo_st, (hzo_fr (6 * H) (by omega)).trans h6,
            fun r msk hr2 hrk hmsk => by
              have hlt_p : 2 ^ (r.choose 2) + msk < 2 ^ (r.choose 2 + 1) := by rw [pow_succ]; omega
              have h2p : 2 ^ (r.choose 2 + 1) ≤ 2 ^ (k_th.choose 2 + 1) :=
                Nat.pow_le_pow_right Nat.two_pos
                  (Nat.add_le_add_right (Nat.choose_le_choose 2 hrk) 1)
              have hpos : 1 ≤ 2 ^ (r.choose 2) := Nat.one_le_two_pow
              exact (hzo_fr _ (by omega)).trans (htab r msk hr2 hrk hmsk)⟩)
        le_rfl hcomp_W hcomp_regs hcomp_mem hInv0
    obtain ⟨s31, hs31, hs31_eq, _⟩ :=
      ExecWithin.rename_post th1CompReg_inj ⟨comp_out, hcomp_out, rfl⟩
    let y_fin := s31.set ⟨7, by omega⟩ (s31.regs (compR (callerReg 8)))
    have hy_out : y_fin.regs ⟨7, by omega⟩ = y_B.regs 8 := by
      have h1 := (congrFun (congrArg Data.regs hs31_eq.symm)
        (callerReg 8)).trans (congrFun hcomp_regs_out 8)
      simpa [y_fin] using h1
    have hcomp_sum : (qs_B.map fun q => T_wso q + 3).sum ≤
        2 ^ (n - m) * (11 * L + K_step * (L + 1) ^ e_A * ⌈((2 : ℝ) ^ m) ^ (1 - ε_B)⌉₊ +
          K_step * (L + 1) ^ e_A + 3) := by
      rw [hqs_B, List.map_map]
      have hle : ∀ r_idx ∈ List.range (2 ^ (n - m)),
          T_wso (encFinCNF ⟨m, restrictCNF m r_idx x.2⟩) + 3 ≤
            11 * L + K_step * (L + 1) ^ e_A * ⌈((2 : ℝ) ^ m) ^ (1 - ε_B)⌉₊ +
              K_step * (L + 1) ^ e_A + 3 := by
        intro r_idx _
        have hL' : (encFinCNF ⟨m, restrictCNF m r_idx x.2⟩).length ≤ L := by
          have := length_encodeClauses_restrictCNF_le m r_idx x.2
          have h1 := encFinCNF_length ⟨m, restrictCNF m r_idx x.2⟩
          have h2 := encFinCNF_length x; dsimp only [L] at *; omega
        dsimp only [T_wso]; omega
      calc ((List.range (2 ^ (n - m))).map fun r_idx =>
            T_wso (encFinCNF ⟨m, restrictCNF m r_idx x.2⟩) + 3).sum
          ≤ ((List.range (2 ^ (n - m))).map fun _ => 11 * L + K_step * (L + 1) ^ e_A *
              ⌈((2 : ℝ) ^ m) ^ (1 - ε_B)⌉₊ + K_step * (L + 1) ^ e_A + 3).sum :=
            List.sum_le_sum fun r_idx hr => hle r_idx hr
        _ = 2 ^ (n - m) * (11 * L + K_step * (L + 1) ^ e_A * ⌈((2 : ℝ) ^ m) ^ (1 - ε_B)⌉₊ +
            K_step * (L + 1) ^ e_A + 3) := by rw [list_sum_map_const, List.length_range]
    have h2branch_le := th1_branch_time_le (e_A := e_A) (e_fin := e_fin) (K_step := K_step)
      (L := L) (n := n) (σ := σ) hb_pos hε_B.le (min_le_right _ _) (min_le_right _ _) he_fin_eA
      hK_step_ge2
    have hB_plus : t_B + (qs_B.map fun q => T_wso q + 3).sum ≤
        40 * K_step * 2 ^ b * (L + 1) ^ e_fin * ⌈(2 : ℝ) ^ ((1 - σ) * (n : ℝ))⌉₊ + 20 := by
      have hmul : 2 ^ (n - m) * (20 * L + 25) +
          2 ^ (n - m) * (11 * L + K_step * (L + 1) ^ e_A * ⌈((2 : ℝ) ^ m) ^ (1 - ε_B)⌉₊ +
            K_step * (L + 1) ^ e_A + 3) =
          2 ^ (n - m) * (20 * L + 25 + (11 * L + K_step * (L + 1) ^ e_A *
            ⌈((2 : ℝ) ^ m) ^ (1 - ε_B)⌉₊ + K_step * (L + 1) ^ e_A + 3)) := by ring
      change t_B ≤ 2 ^ (n - m) * (20 * L + 25) + 20 at ht_B
      linarith only [ht_B, hcomp_sum, hmul, h2branch_le]
    have htab_fin := th1_tab_fin_le (e_fin := e_fin) (n := n) (L := L) hσ_le hL_pos he_fin_ge2
    have htotal_B := th1_branchB_total_le (C_tab := C_tab) (C_fin := C_fin) (K_step := K_step)
      (b := b) (e_fin := e_fin) (n := n) (L := L) (t_B := t_B)
      (qsum := (qs_B.map fun q => T_wso q + 3).sum)
      (ceil_pow := ⌈(2 : ℝ) ^ ((1 - σ) * (n : ℝ))⌉₊) hL_pos he_fin_ge2 hceil_pos
      hC_fin_tab hbuild_le htab_fin hB_plus
    have h28 : ExecWithin (B := .standard) W (.op (.copy (compR callerWidthReg) ⟨1, by omega⟩))
        s27 s28 1 := by
      have he := ExecWithin.copy (B := .standard) (w := W) (x := s27) (d := compR callerWidthReg)
        (s := ⟨1, by omega⟩)
      rw [hs27_1] at he; exact he
    have h29 : ExecWithin (B := .standard) W (.op (.copy (compR (subReg ⟨3, by omega⟩))
        ⟨0, by omega⟩)) s28 s29 1 := by
      have hne : (⟨0, by omega⟩ : Fin rTot) ≠ compR callerWidthReg :=
        Fin.ne_of_val_ne (by simp [compR, th1CompReg])
      have hs28_0 : s28.regs ⟨0, by omega⟩ = H := by
        simp only [s28, Data.set_regs, Function.update_of_ne hne, hs27_0]; rfl
      have he := ExecWithin.copy (B := .standard) (w := W) (x := s28)
        (d := compR (subReg ⟨3, by omega⟩)) (s := ⟨0, by omega⟩)
      rw [hs28_0] at he; exact he
    have h30 : ExecWithin (B := .standard) W (.op (.copy (compR (subReg ⟨4, by omega⟩))
        ⟨1, by omega⟩)) s29 s30 1 := by
      have hneW : (⟨1, by omega⟩ : Fin rTot) ≠ compR callerWidthReg :=
        Fin.ne_of_val_ne (by simp [compR, th1CompReg])
      have hne3 : (⟨1, by omega⟩ : Fin rTot) ≠ compR (subReg ⟨3, by omega⟩) :=
        Fin.ne_of_val_ne (by simp [compR, th1CompReg])
      have hs29_1 : s29.regs ⟨1, by omega⟩ = w_log := by
        simp only [s29, s28, Data.set_regs, Function.update_of_ne hne3, Function.update_of_ne hneW,
          hs27_1]; rfl
      have he := ExecWithin.copy (B := .standard) (w := W) (x := s29)
        (d := compR (subReg ⟨4, by omega⟩)) (s := ⟨1, by omega⟩)
      rw [hs29_1] at he; exact he
    have hbrB_comp : ExecWithin W (th1BranchBCompileCode b c_A out_A) s27 y_fin
        (3 + (t_B + (qs_B.map fun q => T_wso q + 3).sum) + 1) :=
      (h28.seq (h29.seq (h30.seq (hs31.seq ExecWithin.copy)))).mono (by omega)
    refine ⟨y_fin, (hstage0.seq (ExecWithin.branch_pos hc_br
      (hbrB_build.seq hbrB_comp))).mono (by
        dsimp only [T_fin, n, L] at htotal_B ⊢; linarith only [htotal_B]),
      by rw [hy_out]; exact hyB_le, by rw [hy_out]; exact hyB_iff⟩
  · -- BRANCH A: Brute-Force SAT Solver (2^n ≤ (2*(L+1))^B_L)
    have hc_br : ¬(Cond.lt ⟨6, by omega⟩ ⟨3, by omega⟩).Holds s13 := by
      have hs13_3 : s13.regs ⟨3, by omega⟩ = n :=
        (hs13_low ⟨3, by omega⟩ (by dsimp; omega)).trans hs9_3
      simp only [Cond.Holds, hs13_6, hs13_3]; exact hsmall
    have hn_le_log : n ≤ B_L * Nat.log 2 (L + 1) := by omega
    have hw_pow_bf : Fits W (2 ^ n) := Nat.pow_lt_pow_right Nat.one_lt_two (by omega)
    have hw_mem_bf : Fits W (L + 2) := by change L + 2 < 2 ^ W; omega
    have hw_n_bf : Fits W (2 * n + 2) := by
      have h1 : 2 * n + 2 < 2 ^ (n + 2) := by
        have := Nat.lt_two_pow_self (n := n); rw [pow_add]; norm_num; omega
      exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right Nat.two_pos (by omega))
    obtain ⟨bf_out, hbf_out, hbf_le, hbf_iff, _⟩ :=
      bruteForceSATCode_exec (w := W) (x := x) hw_pow_bf hw_mem_bf hw_n_bf
    have hbf_eq_init : s13.comap bfR = .init (encFinCNF x) := by
      ext j
      · exact hs13_bf j
      · exact congrFun hs13_mem j
    obtain ⟨s14, hs14, hs14_eq, _⟩ :=
      ExecWithin.rename_post th1BfReg_inj ⟨bf_out, hbf_eq_init.symm ▸ hbf_out, rfl⟩
    let y_fin := s14.set ⟨7, by omega⟩ (s14.regs (bfR 4))
    have hy_out : y_fin.regs ⟨7, by omega⟩ = bf_out.regs 4 := by
      have := congrFun (congrArg Data.regs hs14_eq.symm) 4; simpa [y_fin] using this
    have htotal_A := th1_bf_total_le (C_bf := C_bf) (C_fin := C_fin) (e_fin := e_fin)
      (ceil_pow := ⌈(2 : ℝ) ^ ((1 - σ) * (n : ℝ))⌉₊) hL_pos he_fin_BL hceil_pos
      rfl hC_fin_bf hn_le_log
    refine ⟨y_fin, (hstage0.seq (ExecWithin.branch_neg hc_br
      (hs14.seq ExecWithin.copy))).mono (by
        dsimp only [T_fin, n, L] at htotal_A ⊢; linarith only [htotal_A]),
      by rw [hy_out]; exact hbf_le, by rw [hy_out]; exact hbf_iff⟩

/-! ### Theorem 1 and `k`-SAT Formulations -/

/-- **Theorem 1** (`\label{thm:edgecoloringhardness}`, `arxiv.tex:95–104`,
proof `arxiv.tex:345–400`):
If there exists `α > 1` and an `O^*` fine-grained reduction from `(SAT, 2^n)` to
`(EdgeColoring, α^{n^2})`, then SETH (`WordRAMSETH`) is false. -/
theorem edgeColoringHardness_refutes_SETH {α : ℝ} (hα : 1 < α)
    (hRed : FineGrainedStarReducible FinSAT encFinCNF (·.1) (fun n => (2 : ℝ) ^ n)
      EdgeColoring encEdgeColoring (·.graph.numVertices) (fun n => α ^ (n ^ 2))) :
    ¬ WordRAMSETH := by
  obtain ⟨δ_A, _, _, _, _, hδA_pos, hfg⟩ := hRed
  obtain ⟨r_A, c_A, out_A, C_A, e_A, k_A, hC_A, hk_A, hA⟩ := hfg (1 / 2 : ℝ) (by norm_num)
  obtain ⟨σ, C, e, kw, r, prog, out, hσ, hC, hkw, hrf, hdec⟩ :=
    theorem1_core (P_sub := fun _ => True) hα (fun _ _ _ _ => trivial)
      ⟨r_A, c_A, out_A, C_A, e_A, k_A, δ_A (1 / 2), hC_A, hk_A, hδA_pos _ (by norm_num),
        fun x w _ hw hi => hA x w hw hi⟩
  have hsat_fast : WordRAMDecidableInExpStar FinSAT encFinCNF (·.1) (1 - σ) :=
    ⟨C, e, hC, r, prog, out, kw, hrf, hkw, fun x W hW hi => hdec x W trivial hW hi⟩
  intro hSETH
  obtain ⟨k, hk⟩ := hSETH σ hσ
  exact hk (wordRAMDecidableInExpStar_ksat_of_sat hsat_fast k)

/-- Fixed-`k` variant of Theorem 1: if `(k-SAT, 2^n) ≤^* (EdgeColoring, α^{n^2})` (`α > 1`),
then `k`-SAT is solvable in time `O^*(2^{(1 - σ) n})` for some `σ > 0`. -/
theorem ksat_edgeColoringHardness_implies_faster_ksat {k : ℕ} {α : ℝ} (hα : 1 < α)
    (hRed : FineGrainedStarReducible (FinKSAT k) (encFinKCNF k) (fun x => x.1.1)
      (fun n => (2 : ℝ) ^ n)
      EdgeColoring encEdgeColoring (·.graph.numVertices) (fun n => α ^ (n ^ 2))) :
    ∃ σ : ℝ, 0 < σ ∧
      WordRAMDecidableInExpStar (FinKSAT k) (encFinKCNF k) (fun x => x.1.1) (1 - σ) := by
  obtain ⟨δ_A, _, _, _, _, hδA_pos, hfg⟩ := hRed
  obtain ⟨r_A, c_A, out_A, C_A, e_A, k_A, hC_A, hk_A, hA⟩ := hfg (1 / 2 : ℝ) (by norm_num)
  obtain ⟨σ, C, e, kw, r, prog, out, hσ, hC, hkw, hrf, hdec⟩ :=
    theorem1_core (P_sub := fun x => ∀ c ∈ x.2, c.length ≤ k) hα
      (fun _ m r' hx => restrictCNF_kcnf m r' hx)
      ⟨r_A, c_A, out_A, C_A, e_A, k_A, δ_A (1 / 2), hC_A, hk_A, hδA_pos _ (by norm_num),
        fun x w hx hw hi => hA ⟨x, hx⟩ w hw hi⟩
  exact ⟨σ, hσ, C, e, hC, r, prog, out, kw, hrf, hkw, fun x W hW hi => hdec x.1 W x.2 hW hi⟩

end Papers.arxiv_2607_21276
