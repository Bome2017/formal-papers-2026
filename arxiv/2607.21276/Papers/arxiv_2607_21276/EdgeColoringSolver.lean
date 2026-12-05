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

public import Papers.arxiv_2607_21276.EdgeColoring
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.CountingLoop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Standalone Exponential-Time Word-RAM Edge Coloring Solver and Non-Vacuity Witnesses

Proves `edgeColoring_decidable_in_exp_time` (`O((n^2 + 1) · 3^{n.choose 2})`) and concrete
non-vacuity witnesses on `K₃` and `K₄`.
-/

public section

namespace Papers.arxiv_2607_21276

open Cslib.WordRAM PaperLib.SimpleGraph

/-! ### Standalone Exponential-Time Word-RAM Decider (`edgeColoring_decidable_in_exp_time`) -/

private def ecsDPReg (j : Fin (18 + 6)) : Fin 36 := ⟨12 + j.val, by omega⟩

private theorem ecsDPReg_injective : Function.Injective ecsDPReg := by
  intro a b h; have hv := congrArg Fin.val h; simp only [ecsDPReg] at hv; exact Fin.ext (by omega)

/-- Standalone `O((n^2 + 1) · 3^{n.choose 2})` Word-RAM decider for `EdgeColoring`.
Reads `(n, c, edgeBits)` from `Data.init (encEdgeColoring x)`, packs `E`, runs
`stampCode chromaticIndexDPCode` in bank `[2*H, 4*H)`, and outputs `decide (χ'(G) ≤
  c)` in reg `4`. -/
def edgeColoringSolverCode : Code .standard 36 :=
  let rH : Fin 36 := 0; let rW : Fin 36 := 1; let rN : Fin 36 := 2
  let rC : Fin 36 := 3; let rOut : Fin 36 := 4; let rM : Fin 36 := 5
  let rE : Fin 36 := 6; let rI : Fin 36 := 7; let rOne : Fin 36 := 8
  let rTwo : Fin 36 := 9; let rAddr : Fin 36 := 10; let rTmp : Fin 36 := 11
  let zeroDP : Code .standard (18 + 6) :=
    zeroPrefixRegs (r := 18) (m := 6) (.op (.const (stampVirtReg 0) 0))
  let packBody : Code .standard 36 := ram[
    rAddr ← rI + rTwo; rAddr ← rAddr + rOne; rTmp ← *rAddr;
    rTmp ← rTmp <<< rI; rE ← rE + rTmp; rI ← rI + rOne ]
  let setup : Code .standard 36 := ram[
    rOne ← #1; rTwo ← #2; rW ← width%; rTmp ← #3; rW ← rW - rTmp; rH ← rOne <<< rW;
    rN ← *rOne; rC ← *rTwo; rTmp ← rN - rOne; rM ← rN * rTmp; rM ← rM >>> rOne ]
  let solveBig : Code .standard 36 :=
    .seq (ram[ rE ← #0; rI ← #0 ])
      (.seq (.loop (.lt rI rM) packBody)
        (.seq (ram[ rAddr ← rH + rH; rTmp ← #1 ])
          (.seq (zeroDP.rename ecsDPReg)
            (.seq
              (.seq (.op (.copy (ecsDPReg (stampVirtReg 0)) rN))
                (.seq (.op (.copy (ecsDPReg (stampVirtReg 1)) rE))
                  (.seq (.op (.copy (ecsDPReg stampBaseReg) rAddr))
                    (.seq (.op (.copy (ecsDPReg stampGenReg) rTmp))
                      (.op (.copy (ecsDPReg stampWidthReg) rW))))))
              (.seq ((stampCode chromaticIndexDPCode).rename ecsDPReg)
                (.branch (.lt rC (ecsDPReg (stampVirtReg 2)))
                  (.op (.const rOut 0)) (.op (.const rOut 1))))))))
  .seq setup
    (.branch (.lt rN rTwo) (.op (.const rOut 1))
      (.branch (.lt rC rM) solveBig (.op (.const rOut 1))))

theorem isRandFree_edgeColoringSolverCode : edgeColoringSolverCode.IsRandFree := by
  simp [edgeColoringSolverCode, Code.IsRandFree, isRandFree_rename,
    isRandFree_zeroPrefixRegs (base := .op (.const (stampVirtReg 0) 0)) trivial,
    isRandFree_stampCode, isRandFree_chromaticIndexDPCode]

/-- `EdgeColoring` is decidable on the standard Word RAM in time `O((n^2 + 1) · 3^{n.choose 2})`. -/
theorem edgeColoring_decidable_in_exp_time :
    ∃ C : ℕ, 0 < C ∧
      WordRAMDecidableInTime EdgeColoring encEdgeColoring
        (fun x => C * ((x.graph.numVertices ^ 2 + 1) * 3 ^ (x.graph.numVertices.choose 2)) +
          C) := by
  let C_ec : ℕ := 600
  refine ⟨C_ec, by positivity, 36, edgeColoringSolverCode, 4, 12,
    isRandFree_edgeColoringSolverCode, by positivity, fun x W hW hfits => ?_⟩
  set n := x.graph.numVertices
  set c := x.colors
  set m := n.choose 2
  set T_x := C_ec * ((n ^ 2 + 1) * 3 ^ m) + C_ec
  have hW_ge : 12 * (Nat.log 2 (T_x + (m + 2)) + 1) ≤ W := by
    simpa [logWidth, encEdgeColoring_length, T_x, m, n] using hW
  have hlog_ge_m : m ≤ Nat.log 2 (T_x + (m + 2)) := by
    have h23 : 2 ^ m ≤ 3 ^ m := Nat.pow_le_pow_left (by omega) m
    have hle : 2 ^ m ≤ T_x + (m + 2) := by
      have h3 : 3 ^ m ≤ (n ^ 2 + 1) * 3 ^ m := Nat.le_mul_of_pos_left _ (by positivity)
      dsimp only [T_x, C_ec]; omega
    exact Nat.le_log_of_pow_le Nat.one_lt_two hle
  set w_log := W - 3
  set H := 2 ^ w_log
  have hw_log_ge : m + 4 ≤ w_log := by
    have : 12 * (m + 1) ≤ W :=
      le_trans (Nat.mul_le_mul_left 12 (Nat.add_le_add_right hlog_ge_m 1)) hW_ge
    omega
  have hH_gt : T_x + (m + 2) < H := by
    have hlt := Nat.lt_pow_succ_log_self Nat.one_lt_two (T_x + (m + 2))
    have hle : Nat.log 2 (T_x + (m + 2)) + 1 ≤ w_log := by
      have : 1 ≤ Nat.log 2 (T_x + (m + 2)) + 1 := by omega
      omega
    exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right Nat.two_pos hle)
  have h4H : 4 * H ≤ 2 ^ W := by
    have h8 : 2 ^ W = 8 * H := by rw [show W = w_log + 3 by omega, pow_add]; simp [H]; ring
    omega
  have h1_f : Fits W 1 := by change 1 < 2 ^ W; have := Nat.one_le_two_pow (n := w_log); omega
  have h2_f : Fits W 2 := by
    have h2H : 2 ≤ H := by omega
    change 2 < 2 ^ W; omega
  have h3_f : Fits W 3 := by
    have h3H : 3 ≤ H := by omega
    change 3 < 2 ^ W; omega
  have hw_f : Fits W w_log := Fits.of_le (fits_self W) (Nat.sub_le W 3)
  have hH_f : Fits W H := by change H < 2 ^ W; have := Nat.one_le_two_pow (n := w_log); omega
  have h2H_f : Fits W (2 * H) := by
    change 2 * H < 2 ^ W; have := Nat.one_le_two_pow (n := w_log); omega
  have hn_lt_H : n < H := by
    have : n ≤ T_x := by
      have h1 : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by omega)
      have h2 : n ≤ n ^ 2 + 1 := by nlinarith
      dsimp only [T_x, C_ec]; nlinarith
    omega
  -- Execute setup
  let x0 : Data 36 := .init (encEdgeColoring x)
  have hm0 : x0.mem 1 = n := by
    change x0.mem (0 + 1) = n
    dsimp only [x0]; rw [Data.init_mem_succ, encEdgeColoring_getD_zero]
  have hm1 : x0.mem 2 = c := by
    change x0.mem (1 + 1) = c
    dsimp only [x0]; rw [Data.init_mem_succ, encEdgeColoring_getD_one]
  have hm_bit : ∀ i (hi : i < m), x0.mem (i + 3) =
    (x.graph.edgeBits[i]'(by rw [x.graph.length_edgeBits]; exact hi)).toNat := by
    intro i hi
    have hi' : i < x.graph.edgeBits.length := by rw [x.graph.length_edgeBits]; exact hi
    change x0.mem ((i + 2) + 1) = _
    dsimp only [x0]; rw [Data.init_mem_succ, encEdgeColoring_getD_add_two x hi']
  let rH : Fin 36 := 0; let rW : Fin 36 := 1; let rN : Fin 36 := 2
  let rC : Fin 36 := 3; let rOut : Fin 36 := 4; let rM : Fin 36 := 5
  let rE : Fin 36 := 6; let rI : Fin 36 := 7; let rOne : Fin 36 := 8
  let rTwo : Fin 36 := 9; let rAddr : Fin 36 := 10; let rTmp : Fin 36 := 11
  let s1 := x0.set 8 1; let s2 := s1.set 9 2; let s3 := s2.set 1 W; let s4 := s3.set 11 3
  let s5 := s4.set 1 w_log; let s6 := s5.set 0 H; let s7 := s6.set 2 n; let s8 := s7.set 3 c
  let s9 := s8.set 11 (n - 1); let s10 := s9.set 5 (n * (n - 1)); let s11 := s10.set 5 m
  have hnn1_f : Fits W (n * (n - 1)) := by
    have hmul : n * (n - 1) = 2 * m := by
      have := Nat.choose_two_right n; obtain ⟨q, hq⟩ := Nat.even_mul_pred_self n; omega
    change n * (n - 1) < 2 ^ W; rw [hmul]; omega
  have hsetup : ExecWithin W (ram[ rOne ← #1; rTwo ← #2; rW ← width%; rTmp ← #3; rW ← rW - rTmp;
      rH ← rOne <<< rW; rN ← *rOne; rC ← *rTwo; rTmp ← rN - rOne; rM ← rN * rTmp;
      rM ← rM >>> rOne ]) x0 s11 11 := by
    have e1 := ExecWithin.const (B := .standard) (w := W) (x := x0) (d := 8) h1_f
    have e2 := ExecWithin.const (B := .standard) (w := W) (x := s1) (d := 9) h2_f
    have e3 := ExecWithin.width (w := W) (x := s2) (d := 1)
    have e4 := ExecWithin.const (B := .standard) (w := W) (x := s3) (d := 11) h3_f
    have e5 : ExecWithin W (.op (.bin .sub 1 1 11)) s4 s5 1 := by
      simpa [s5, s4, s3, w_log] using ExecWithin.bin (w := W) (x := s4) (f := .sub) (d := 1) (i :=
        1) (j := 11)
        (by simpa [s4, s3, w_log] using hw_f)
    have e6 : ExecWithin W (.op (.bin .shiftLeft 0 8 1)) s5 s6 1 := by
      have hs : 1 <<< w_log = H := by simp [Nat.shiftLeft_eq, H]
      simpa [s6, s5, s4, s3, s2, s1, hs] using ExecWithin.bin (w := W) (x := s5) (f := .shiftLeft)
        (d := 0) (i := 8) (j := 1) (by simpa [s5, s4, s3, s2, s1, hs] using hH_f)
    have e7 : ExecWithin (B := .standard) W (.op (.load 2 8)) s6 s7 1 := by
      simpa [s7, s6, s5, s4, s3, s2, s1, hm0] using
        ExecWithin.load (B := .standard) (w := W) (x := s6) (d := 2) (a := 8)
    have e8 : ExecWithin (B := .standard) W (.op (.load 3 9)) s7 s8 1 := by
      simpa [s8, s7, s6, s5, s4, s3, s2, s1, hm1] using
        ExecWithin.load (B := .standard) (w := W) (x := s7) (d := 3) (a := 9)
    have hn1_f : Fits W (n - 1) := by change n - 1 < 2 ^ W; omega
    have hm_f : Fits W m := by change m < 2 ^ W; omega
    have e9 : ExecWithin W (.op (.bin .sub 11 2 8)) s8 s9 1 := by
      simpa [s9, s8, s7, s6, s5, s4, s3, s2, s1] using ExecWithin.bin (w := W) (x := s8) (f := .sub)
        (d := 11) (i := 2) (j := 8) (by simpa [s8, s7, s6, s5, s4, s3, s2, s1] using hn1_f)
    have e10 : ExecWithin W (.op (.bin .mul 5 2 11)) s9 s10 1 := by
      simpa [s10, s9, s8, s7] using ExecWithin.bin (w := W) (x := s9) (f := .mul) (d := 5) (i :=
        2) (j := 11) (by simpa [s9, s8, s7] using hnn1_f)
    have e11 : ExecWithin W (.op (.bin .shiftRight 5 5 8)) s10 s11 1 := by
      have hs : (n * (n - 1)) >>> 1 = m := by
        rw [Nat.shiftRight_eq_div_pow, pow_one, ← Nat.choose_two_right n]
      simpa [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, hs] using ExecWithin.bin (w := W) (x :=
        s10) (f := .shiftRight) (d := 5) (i := 5) (j := 8)
        (by simpa [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, hs] using hm_f)
    exact e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq
      (e7.seq (e8.seq (e9.seq (e10.seq e11)))))))))
  by_cases hn2 : n < 2
  · have hc1 : (Cond.lt 2 9).Holds s11 := by
      simp [Cond.Holds, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, hn2]
    have hmem_ec : x ∈ EdgeColoring := DenseGraph.edgeColorable_of_choose_le (by
      have : m = 0 := by rcases (show n = 0 ∨ n = 1 by omega) with h | h <;> simp [m, h]
      change m ≤ c; omega)
    refine ⟨s11.set 4 1,
      (hsetup.seq (ExecWithin.branch_pos hc1 (ExecWithin.const h1_f))).mono
        (by dsimp only [T_x, C_ec]; omega),
      by simp, by simp [hmem_ec]⟩
  · have hn_ge2 : 2 ≤ n := by omega
    have hc1 : ¬(Cond.lt 2 9).Holds s11 := by
      simp [Cond.Holds, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, hn2]
    by_cases hcm : c < m
    · have hc2 : (Cond.lt 3 5).Holds s11 := by simp [Cond.Holds, s11, s10, s9, s8, hcm]
      let p0 := (s11.set 6 0).set 7 0
      -- Pack edgeBits into r6 = bitStringMask x.graph.edgeBits
      let PackI (i : ℕ) (u : Data 36) : Prop :=
        u.regs 0 = H ∧ u.regs 1 = w_log ∧ u.regs 2 = n ∧ u.regs 3 = c ∧ u.regs 5 = m ∧
          u.regs 8 = 1 ∧ u.regs 9 = 2 ∧ u.mem = x0.mem ∧
          u.regs 6 = ((List.range i).map fun j => x0.mem (j + 3) * 2 ^ j).sum
      have hPI0 : PackI 0 p0 := ⟨by simp [p0, s11, s10, s9, s8, s7, s6],
        by simp [p0, s11, s10, s9, s8, s7, s6, s5], by simp [p0, s11, s10, s9, s8, s7],
        by simp [p0, s11, s10, s9, s8], by simp [p0, s11],
        by simp [p0, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1],
        by simp [p0, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2], rfl, by simp [p0]⟩
      obtain ⟨p1, hp1, hPI_end, _⟩ := ExecWithin.loop_count (w := W) (N := m) (T := 6)
        (index := 7) (limit := 5) (x := p0) PackI (fun u hu => hu.2.2.2.2.1)
        (fun u hu hilt => by
          obtain ⟨hu0, hu1, hu2, hu3, hu5, hu8, hu9, humem, hu6⟩ := hu
          set i := u.regs 7
          have hi_lt : i < m := hilt
          have hbit_le : x0.mem (i + 3) ≤ 1 := by
            rw [hm_bit i hi_lt]
            cases x.graph.edgeBits[i]'(by rw [x.graph.length_edgeBits]; exact hi_lt) <;> decide
          have hsh_le : x0.mem (i + 3) * 2 ^ i < 2 ^ (i + 1) := by
            rw [pow_succ]; have := Nat.one_le_two_pow (n := i); nlinarith
          have hsum_lt : u.regs 6 < 2 ^ i := by
            rw [hu6]
            suffices ∀ j ≤ m,
                ((List.range j).map fun t => x0.mem (t + 3) * 2 ^ t).sum < 2 ^ j from
              this i (by omega)
            intro j hj
            induction j with
            | zero => simp
            | succ k ih =>
              rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
                List.sum_singleton]
              have hk : k < m := by omega
              have hb : x0.mem (k + 3) ≤ 1 := by
                rw [hm_bit k hk]
                cases x.graph.edgeBits[k]'(by rw [x.graph.length_edgeBits]; exact hk) <;> decide
              have h1 := ih (by omega)
              have h2 : x0.mem (k + 3) * 2 ^ k ≤ 2 ^ k := by
                have := Nat.mul_le_mul_right (2 ^ k) hb; simpa using this
              rw [pow_succ]; omega
          have hadd_lt : u.regs 6 + x0.mem (i + 3) * 2 ^ i < 2 ^ m := by
            have hmul_le : x0.mem (i + 3) * 2 ^ i ≤ 2 ^ i := by
              have := Nat.mul_le_mul_right (2 ^ i) hbit_le; simpa using this
            have := Nat.pow_le_pow_right Nat.two_pos (show i + 1 ≤ m by omega)
            rw [pow_succ] at this; omega
          have h2m_lt_H : 2 ^ m ≤ H := Nat.pow_le_pow_right Nat.two_pos (by omega)
          let u1 := u.set 10 (i + 2); let u2 := u1.set 10 (i + 3)
          let u3 := u2.set 11 (x0.mem (i + 3))
          let u4 := u3.set 11 (x0.mem (i + 3) * 2 ^ i)
          let u5 := u4.set 6 (u.regs 6 + x0.mem (i + 3) * 2 ^ i)
          let u6 := u5.set 7 (i + 1)
          have hex : ExecWithin W (ram[ rAddr ← rI + rTwo; rAddr ← rAddr + rOne; rTmp ← *rAddr;
              rTmp ← rTmp <<< rI; rE ← rE + rTmp; rI ← rI + rOne ]) u u6 6 := by
            have hf1 : Fits W (i + 2) := by change i + 2 < 2 ^ W; omega
            have hf2 : Fits W (i + 3) := by change i + 3 < 2 ^ W; omega
            have hf3 : Fits W (x0.mem (i + 3) * 2 ^ i) := by
              change x0.mem (i + 3) * 2 ^ i < 2 ^ W
              have := Nat.pow_le_pow_right Nat.two_pos (show i + 1 ≤ m by omega); omega
            have hf4 : Fits W (u.regs 6 + x0.mem (i + 3) * 2 ^ i) := by
              change u.regs 6 + x0.mem (i + 3) * 2 ^ i < 2 ^ W; omega
            have hf5 : Fits W (i + 1) := by change i + 1 < 2 ^ W; omega
            have e1 : ExecWithin W (.op (.bin .add 10 7 9)) u u1 1 := by
              simpa [u1, hu9, i] using ExecWithin.bin (w := W) (x := u) (f := .add) (d := 10) (i :=
                7) (j := 9) (by simpa [hu9, i] using hf1)
            have e2 : ExecWithin W (.op (.bin .add 10 10 8)) u1 u2 1 := by
              simpa [u2, u1, hu8] using ExecWithin.bin (w := W) (x := u1) (f := .add) (d :=
                10) (i := 10) (j := 8) (by simpa [u1, hu8] using hf2)
            have e3 : ExecWithin (B := .standard) W (.op (.load 11 10)) u2 u3 1 := by
              simpa [u3, u2, u1, humem] using
                ExecWithin.load (B := .standard) (w := W) (x := u2) (d := 11) (a := 10)
            have e4 : ExecWithin W (.op (.bin .shiftLeft 11 11 7)) u3 u4 1 := by
              simpa [u4, u3, u2, u1, Nat.shiftLeft_eq, i] using ExecWithin.bin (w := W) (x :=
                u3) (f := .shiftLeft) (d := 11) (i := 11) (j := 7)
                (by simpa [u3, u2, u1, Nat.shiftLeft_eq, i] using hf3)
            have e5 : ExecWithin W (.op (.bin .add 6 6 11)) u4 u5 1 := by
              simpa [u5, u4, u3, u2, u1] using ExecWithin.bin (w := W) (x := u4) (f := .add) (d :=
                6) (i := 6) (j := 11) (by simpa [u4, u3, u2, u1] using hf4)
            have e6 : ExecWithin W (.op (.bin .add 7 7 8)) u5 u6 1 := by
              simpa [u6, u5, u4, u3, u2, u1, hu8, i] using ExecWithin.bin (w := W) (x := u5) (f :=
                .add) (d := 7) (i := 7) (j := 8) (by simpa [u5, u4, u3, u2, u1, hu8, i] using hf5)
            exact e1.seq (e2.seq (e3.seq (e4.seq (e5.seq e6))))
          refine ⟨u6, hex, ⟨by simp [u6, u5, u4, u3, u2, u1, hu0], by simp [u6, u5, u4, u3, u2, u1,
            hu1],
            by simp [u6, u5, u4, u3, u2, u1, hu2], by simp [u6, u5, u4, u3, u2, u1, hu3],
            by simp [u6, u5, u4, u3, u2, u1, hu5], by simp [u6, u5, u4, u3, u2, u1, hu8],
            by simp [u6, u5, u4, u3, u2, u1, hu9], by simp [u6, u5, u4, u3, u2, u1, humem], ?_⟩,
              by simp [u6]⟩
          simp only [u6, u5, Data.set_regs, Function.update_of_ne (by decide : (6 : Fin 36) ≠ 7),
            Function.update_self, hu6, List.range_succ, List.map_append, List.sum_append,
            List.map_singleton, List.sum_singleton])
        (by simp [p0]) (by simpa [p0] using hPI0)
      obtain ⟨hp1_0, hp1_1, hp1_2, hp1_3, hp1_5, hp1_8, hp1_9, hp1_mem, hp1_6⟩ := hPI_end
      have hE_eq : p1.regs 6 = bitStringMask x.graph.edgeBits := by
        rw [hp1_6]; dsimp only [m, n]; rw [← x.graph.length_edgeBits]
        have h := bitStringCode_eq_of_mem (z := x.graph.edgeBits) (mem :=
          fun a => x0.mem (a + 3)) (base := 0)
          (fun i hi => by
            have hi' : i < m := by rw [x.graph.length_edgeBits] at hi; exact hi
            simpa using hm_bit i hi')
        rw [bitStringCode_eq_two_pow_add_mask] at h; simp only [Nat.zero_add] at h; omega
      have hE_lt : p1.regs 6 < 2 ^ m := by
        dsimp only [m, n]; rw [hE_eq, ← x.graph.length_edgeBits]; exact bitStringMask_lt _
      -- Run stampCode chromaticIndexDPCode in bank [2*H, 4*H) with gen = 1
      let p2 := p1.set 10 (2 * H)
      let p3 := p2.set 11 1
      have hp23 : ExecWithin W (ram[ rAddr ← rH + rH; rTmp ← #1 ]) p1 p3 2 := by
        have e1 : ExecWithin W (.op (.bin .add 10 0 0)) p1 p2 1 := by
          have ha : H + H = 2 * H := by omega
          simpa [p2, hp1_0, ha] using ExecWithin.bin (w := W) (x := p1) (f := .add) (d := 10) (i :=
            0) (j := 0)
            (by simpa [hp1_0, ha] using h2H_f)
        exact e1.seq (ExecWithin.const h1_f)
      let zeroDP : Code .standard (18 + 6) :=
        zeroPrefixRegs (r := 18) (m := 6) (.op (.const (stampVirtReg 0) 0))
      let z_dp : Data (18 + 6) :=
        ⟨fun q => if q.val < 18 then 0 else (p3.comap ecsDPReg).regs q, p3.mem⟩
      have hz_dp_ex : ExecWithin W zeroDP (p3.comap ecsDPReg) (z_dp.set (stampVirtReg 0) 0) 19 :=
        zeroPrefixRegs_exec (r := 18) (m := 6) (ExecWithin.const (fits_zero W))
      obtain ⟨p4, hp4_ex, hp4_eq, hp4_fr⟩ :=
        ExecWithin.rename_post ecsDPReg_injective ⟨z_dp.set (stampVirtReg 0) 0, hz_dp_ex, rfl⟩
      have hp4_mem : p4.mem = x0.mem := by
        simpa [z_dp, p3, p2, hp1_mem] using congrArg Data.mem hp4_eq.symm
      have hp4_low : ∀ j : Fin 36, j.val < 12 → p4.regs j = p3.regs j := fun j hj =>
        hp4_fr j (fun q h => by have := congrArg Fin.val h; simp [ecsDPReg] at this; omega)
      have hp4_virt : ∀ i : Fin 18, p4.regs (ecsDPReg (stampVirtReg i)) = 0 := fun i => by
        have := congrFun (congrArg Data.regs hp4_eq.symm) (stampVirtReg i)
        change p4.regs (ecsDPReg (stampVirtReg i)) = _ at this
        rw [this]; simp only [z_dp, Data.set_regs]
        by_cases h0' : stampVirtReg i = stampVirtReg 0
        · rw [h0', Function.update_self]
        · simp [Function.update_of_ne h0']
      let p5 := p4.set (ecsDPReg (stampVirtReg 0)) n
      let p6 := p5.set (ecsDPReg (stampVirtReg 1)) (p1.regs 6)
      let p7 := p6.set (ecsDPReg stampBaseReg) (2 * H)
      let p8 := p7.set (ecsDPReg stampGenReg) 1
      let p9 := p8.set (ecsDPReg stampWidthReg) w_log
      let x_dp : Data 18 := ⟨fun i => (p9.comap ecsDPReg).regs (stampVirtReg i), fun _ => 0⟩
      have hx_dp_0 : x_dp.regs 0 = n := by
        have hne : ∀ q : Fin 24, q ≠ stampVirtReg 0 → ecsDPReg (stampVirtReg 0) ≠ ecsDPReg q :=
          fun q h => ecsDPReg_injective.ne h.symm
        simp [x_dp, p9, p8, p7, p6, p5, hne (stampVirtReg 1) (by decide),
          hne stampBaseReg (by decide), hne stampGenReg (by decide), hne stampWidthReg (by decide)]
      have hx_dp_1 : x_dp.regs 1 = p1.regs 6 := by
        have hne : ∀ q : Fin 24, q ≠ stampVirtReg 1 → ecsDPReg (stampVirtReg 1) ≠ ecsDPReg q :=
          fun q h => ecsDPReg_injective.ne h.symm
        simp [x_dp, p9, p8, p7, p6, hne stampBaseReg (by decide), hne stampGenReg (by decide),
          hne stampWidthReg (by decide)]
      have hx_dp_bd : x_dp.Bounded w_log := by
        refine ⟨fun i => ?_, fun _ => Nat.pos_of_ne_zero (by positivity)⟩
        by_cases hi0 : i = 0
        · subst hi0; rw [hx_dp_0]; exact hn_lt_H
        · by_cases hi1 : i = 1
          · subst hi1; rw [hx_dp_1]
            exact lt_of_lt_of_le hE_lt (Nat.pow_le_pow_right Nat.two_pos (by omega))
          · have h0' : x_dp.regs i = 0 := by
              have hne0 : ecsDPReg (stampVirtReg i) ≠ ecsDPReg (stampVirtReg 0) :=
                ecsDPReg_injective.ne (fun h => hi0 (Fin.castAdd_injective _ _ h))
              have hne1 : ecsDPReg (stampVirtReg i) ≠ ecsDPReg (stampVirtReg 1) :=
                ecsDPReg_injective.ne (fun h => hi1 (Fin.castAdd_injective _ _ h))
              have hneb : ecsDPReg (stampVirtReg i) ≠ ecsDPReg stampBaseReg :=
                ecsDPReg_injective.ne (Fin.ne_of_val_ne (by simp; omega))
              have hneg : ecsDPReg (stampVirtReg i) ≠ ecsDPReg stampGenReg :=
                ecsDPReg_injective.ne (Fin.ne_of_val_ne (by simp; omega))
              have hnew : ecsDPReg (stampVirtReg i) ≠ ecsDPReg stampWidthReg :=
                ecsDPReg_injective.ne (Fin.ne_of_val_ne (by simp; omega))
              simp [x_dp, p9, p8, p7, p6, p5, hne0, hne1, hneb, hneg, hnew, hp4_virt i]
            rw [h0']; exact Nat.pos_of_ne_zero (by positivity)
      obtain ⟨dp_y, ⟨t_dp, ht_dp, hex_dp⟩, hdp_y2⟩ :=
        chromaticIndexDPCode_exec (n := n) (E := p1.regs 6) (w :=
          w_log) hn_ge2 hE_lt hw_log_ge hx_dp_0 hx_dp_1
      have hp9_rep : MemRepresents (2 * H) H 1 (p9.comap ecsDPReg).mem x_dp.mem := fun a _ => by
        obtain ⟨u, hu⟩ := Nat.exists_eq_succ_of_ne_zero (show 2 * H + 2 * a ≠ 0 by omega)
        have hm' : (p9.comap ecsDPReg).mem (2 * H + 2 * a) = 0 := by
          simp only [Data.comap_mem, p9, p8, p7, p6, p5, Data.set_mem, hp4_mem, x0, hu,
            Data.init_mem_succ, List.getD_eq_getElem?_getD]
          rw [List.getElem?_eq_none (by rw [encEdgeColoring_length]; change m + 2 ≤ u; omega)]
          rfl
        exact stampedRead_eq_zero_of_ne (by rw [hm']; omega)
      have hp9_st : StampLe (2 * H) H 1 (p9.comap ecsDPReg).mem := fun a _ => by
        obtain ⟨u, hu⟩ := Nat.exists_eq_succ_of_ne_zero (show 2 * H + 2 * a ≠ 0 by omega)
        have hm' : (p9.comap ecsDPReg).mem (2 * H + 2 * a) = 0 := by
          simp only [Data.comap_mem, p9, p8, p7, p6, p5, Data.set_mem, hp4_mem, x0, hu,
            Data.init_mem_succ, List.getD_eq_getElem?_getD]
          rw [List.getElem?_eq_none (by rw [encEdgeColoring_length]; change m + 2 ≤ u; omega)]
          rfl
        rw [hm']; omega
      obtain ⟨y_s, hy_s, _, _, _, hy_s_virt, _, _, _⟩ :=
        stampCode_exec (W := W) (base := 2 * H) (H := H) (gen := 1)
          isRandFree_chromaticIndexDPCode hx_dp_bd le_rfl (by omega) hex_dp
          (by have hne : ∀ q : Fin 24, q ≠ stampBaseReg → ecsDPReg stampBaseReg ≠ ecsDPReg q :=
                fun q h => ecsDPReg_injective.ne h.symm
              simp [p9, p8, p7, hne stampGenReg (by decide), hne stampWidthReg (by decide)])
          (by have hne : ecsDPReg stampGenReg ≠ ecsDPReg stampWidthReg :=
                ecsDPReg_injective.ne (by decide)
              simp [p9, p8, hne])
          (by simp [p9]) rfl hp9_rep hp9_st
      obtain ⟨p10, hp10_ex, hp10_eq, hp10_fr⟩ :=
        ExecWithin.rename_post ecsDPReg_injective ⟨y_s, hy_s, rfl⟩
      have hp10_chi : p10.regs (ecsDPReg (stampVirtReg 2)) =
          matchingCoverDP x.graph.toSimpleGraph x.graph.toSimpleGraph.edgeFinset := by
        have h1' := ((congrFun (congrArg Data.regs hp10_eq.symm) (stampVirtReg 2)).trans
          (congrFun hy_s_virt 2)).trans hdp_y2
        rw [hE_eq, denseGraphOfMask_eq] at h1'; exact h1'
      have hp10_C : p10.regs 3 = c := by
        have hne : ∀ q : Fin 24, (3 : Fin 36) ≠ ecsDPReg q := fun q h => by
          have hv := congrArg Fin.val h; simp [ecsDPReg] at hv; omega
        rw [hp10_fr 3 (fun q h => (hne q h.symm).elim)]
        simp [p9, p8, p7, p6, p5, hne, hp4_low 3 (by simp), p3, p2, hp1_3]
      let outBit : Bool :=
        decide (matchingCoverDP x.graph.toSimpleGraph x.graph.toSimpleGraph.edgeFinset ≤ c)
      let y := p10.set 4 outBit.toNat
      have hbr_out : ExecWithin (B := .standard) W
          (.branch (.lt 3 (ecsDPReg (stampVirtReg 2))) (.op (.const 4 0)) (.op (.const 4 1)))
          p10 y 3 := by
        by_cases hchi : c < matchingCoverDP x.graph.toSimpleGraph x.graph.toSimpleGraph.edgeFinset
        · have hc3 : (Cond.lt 3 (ecsDPReg (stampVirtReg 2))).Holds p10 := by
            simp [Cond.Holds, hp10_C, hp10_chi, hchi]
          have hv : outBit = false := by simp [outBit]; omega
          simpa [y, hv] using
            (ExecWithin.branch_pos hc3 (ExecWithin.const (fits_zero W))).mono (by omega)
        · have hc3 : ¬(Cond.lt 3 (ecsDPReg (stampVirtReg 2))).Holds p10 := by
            simp [Cond.Holds, hp10_C, hp10_chi, hchi]
          have hv : outBit = true := by simp [outBit]; omega
          simpa [y, hv] using (ExecWithin.branch_neg hc3 (ExecWithin.const h1_f)).mono (by omega)
      have hcopy5 : ExecWithin (B := .standard) W
          (.seq (.op (.copy (ecsDPReg (stampVirtReg 0)) 2))
            (.seq (.op (.copy (ecsDPReg (stampVirtReg 1)) 6))
              (.seq (.op (.copy (ecsDPReg stampBaseReg) 10))
                (.seq (.op (.copy (ecsDPReg stampGenReg) 11))
                  (.op (.copy (ecsDPReg stampWidthReg) 1)))))) p4 p9 5 := by
        have h4_2 : p4.regs 2 = n := by rw [hp4_low 2 (by simp)]; simp [p3, p2, hp1_2]
        have h4_6 : p4.regs 6 = p1.regs 6 := by rw [hp4_low 6 (by simp)]; simp [p3, p2]
        have h4_10 : p4.regs 10 = 2 * H := by rw [hp4_low 10 (by simp)]; simp [p3, p2]
        have h4_11 : p4.regs 11 = 1 := by rw [hp4_low 11 (by simp)]; simp [p3]
        have h4_1 : p4.regs 1 = w_log := by rw [hp4_low 1 (by simp)]; simp [p3, p2, hp1_1]
        have hne : ∀ (a : Fin 36) (q : Fin 24), a.val < 12 → a ≠ ecsDPReg q := fun a q ha h => by
          have := congrArg Fin.val h; simp [ecsDPReg] at this; omega
        have e1 : ExecWithin (B := .standard) W
            (.op (.copy (ecsDPReg (stampVirtReg 0)) 2)) p4 p5 1 := by
          simpa [p5, h4_2] using
            ExecWithin.copy (B := .standard) (w := W) (x := p4)
              (d := ecsDPReg (stampVirtReg 0)) (s := 2)
        have e2 : ExecWithin (B := .standard) W
            (.op (.copy (ecsDPReg (stampVirtReg 1)) 6)) p5 p6 1 := by
          simpa [p6, p5, hne 6 _ (by simp), h4_6] using
            ExecWithin.copy (B := .standard) (w := W) (x := p5)
              (d := ecsDPReg (stampVirtReg 1)) (s := 6)
        have e3 : ExecWithin (B := .standard) W
            (.op (.copy (ecsDPReg stampBaseReg) 10)) p6 p7 1 := by
          simpa [p7, p6, p5, hne 10 _ (by simp), h4_10] using
            ExecWithin.copy (B := .standard) (w := W) (x := p6)
              (d := ecsDPReg stampBaseReg) (s := 10)
        have e4 : ExecWithin (B := .standard) W
            (.op (.copy (ecsDPReg stampGenReg) 11)) p7 p8 1 := by
          simpa [p8, p7, p6, p5, hne 11 _ (by simp), h4_11] using
            ExecWithin.copy (B := .standard) (w := W) (x := p7)
              (d := ecsDPReg stampGenReg) (s := 11)
        have e5 : ExecWithin (B := .standard) W
            (.op (.copy (ecsDPReg stampWidthReg) 1)) p8 p9 1 := by
          simpa [p9, p8, p7, p6, p5, hne 1 _ (by simp), h4_1] using
            ExecWithin.copy (B := .standard) (w := W) (x := p8)
              (d := ecsDPReg stampWidthReg) (s := 1)
        exact e1.seq (e2.seq (e3.seq (e4.seq e5)))
      have htime : 11 + (1 + 1 + ((m - p0.regs 7) * (6 + 2) + 2 +
          (2 + (19 + (5 + (7 * t_dp + 3))))) + 1 + 2) ≤ T_x := by
        simp only [p0, Data.set_regs, Function.update_self, Nat.sub_zero]
        have hm_le : m ≤ n ^ 2 := by
          have := Nat.choose_two_right n
          have : n * (n - 1) ≤ n ^ 2 := by
            calc n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
              _ = n ^ 2 := (sq n).symm
          omega
        have h3_ge1 : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by omega)
        change t_dp ≤ (16 * m + 60) * 3 ^ m + 50 at ht_dp
        have h1 : (16 * m + 60) * 3 ^ m ≤ (60 * (n ^ 2 + 1)) * 3 ^ m :=
          Nat.mul_le_mul_right _ (by omega)
        have h2 : m * 8 ≤ 8 * ((n ^ 2 + 1) * 3 ^ m) := by
          calc m * 8 ≤ (n ^ 2 + 1) * 8 := Nat.mul_le_mul_right 8 (by omega)
            _ = 8 * (n ^ 2 + 1) := Nat.mul_comm _ _
            _ = 8 * ((n ^ 2 + 1) * 1) := by rw [Nat.mul_one]
            _ ≤ 8 * ((n ^ 2 + 1) * 3 ^ m) :=
              Nat.mul_le_mul_left 8 (Nat.mul_le_mul_left _ h3_ge1)
        have h7 : 7 * ((60 * (n ^ 2 + 1)) * 3 ^ m) = 420 * ((n ^ 2 + 1) * 3 ^ m) := by ring
        dsimp only [T_x, C_ec]; linarith only [ht_dp, h1, h2, h7]
      refine ⟨y, (hsetup.seq (ExecWithin.branch_neg hc1 (ExecWithin.branch_pos hc2
        (((ExecWithin.const (fits_zero W)).seq (ExecWithin.const (fits_zero W))).seq
          (hp1.seq (hp23.seq (hp4_ex.seq (hcopy5.seq (hp10_ex.seq hbr_out))))))))).mono htime,
        by simp only [y, Data.set_regs, Function.update_self]; cases outBit <;> decide,
        by simp [y, outBit, mem_edgeColoring_iff, DenseGraph.edgeColorable_iff_dp_le, c]⟩
    · have hc2 : ¬(Cond.lt 3 5).Holds s11 := by simp [Cond.Holds, s11, s10, s9, s8, hcm]
      have hmem_ec : x ∈ EdgeColoring :=
        DenseGraph.edgeColorable_of_choose_le (by change m ≤ c; omega)
      refine ⟨s11.set 4 1, (hsetup.seq (ExecWithin.branch_neg hc1 (ExecWithin.branch_neg hc2
        (ExecWithin.const h1_f)))).mono (by dsimp [T_x, C_ec]; omega), by simp, by simp [hmem_ec]⟩

/-! ### Non-Vacuity Witnesses (`K₃` and `K₄`) -/

/-- `K₃` as a `DenseGraph` on 3 vertices with all 3 edges present. -/
def k3Graph : DenseGraph where
  numVertices := 3
  edgeBits := [true, true, true]
  length_edgeBits := by decide

/-- `K₄` as a `DenseGraph` on 4 vertices with all 6 edges present. -/
def k4Graph : DenseGraph where
  numVertices := 4
  edgeBits := [true, true, true, true, true, true]
  length_edgeBits := by decide

/-- Non-vacuity witness: `K₃` is 3-edge-colorable. -/
theorem k3_three_edgeColorable : (⟨k3Graph, 3⟩ : EdgeColoringInstance) ∈ EdgeColoring :=
  DenseGraph.edgeColorable_of_choose_le (by decide)

/-- Non-vacuity witness: `K₃` is NOT 2-edge-colorable (all 3 edges pairwise share a vertex). -/
theorem k3_not_two_edgeColorable : (⟨k3Graph, 2⟩ : EdgeColoringInstance) ∉ EdgeColoring := by
  intro ⟨col⟩
  let v0 : Fin k3Graph.numVertices := ⟨0, by decide⟩
  let v1 : Fin k3Graph.numVertices := ⟨1, by decide⟩
  let v2 : Fin k3Graph.numVertices := ⟨2, by decide⟩
  have h01 : k3Graph.toSimpleGraph.Adj v0 v1 := by decide
  have h02 : k3Graph.toSimpleGraph.Adj v0 v2 := by decide
  have h12 : k3Graph.toSimpleGraph.Adj v1 v2 := by decide
  let e01 : k3Graph.toSimpleGraph.edgeSet := ⟨s(v0, v1), h01⟩
  let e02 : k3Graph.toSimpleGraph.edgeSet := ⟨s(v0, v2), h02⟩
  let e12 : k3Graph.toSimpleGraph.edgeSet := ⟨s(v1, v2), h12⟩
  have hne1 : col e01 ≠ col e02 :=
    SimpleGraph.EdgeColoring.ne_of_mem col
      (by intro h; have hv := congrArg Subtype.val h
          simp only [e01, e02, v0, v1, v2, Sym2.eq_iff, Fin.mk.injEq] at hv; omega)
      (x := v0) (by simp [e01]) (by simp [e02])
  have hne2 : col e01 ≠ col e12 :=
    SimpleGraph.EdgeColoring.ne_of_mem col
      (by intro h; have hv := congrArg Subtype.val h
          simp only [e01, e12, v0, v1, v2, Sym2.eq_iff, Fin.mk.injEq] at hv; omega)
      (x := v1) (by simp [e01]) (by simp [e12])
  have hne3 : col e02 ≠ col e12 :=
    SimpleGraph.EdgeColoring.ne_of_mem col
      (by intro h; have hv := congrArg Subtype.val h
          simp only [e02, e12, v0, v1, v2, Sym2.eq_iff, Fin.mk.injEq] at hv; omega)
      (x := v2) (by simp [e02]) (by simp [e12])
  have h1 : (col e01).val < 2 := (col e01).isLt
  have h2 : (col e02).val < 2 := (col e02).isLt
  have h3 : (col e12).val < 2 := (col e12).isLt
  have : (col e01).val ≠ (col e02).val := fun h => hne1 (Fin.ext h)
  have : (col e01).val ≠ (col e12).val := fun h => hne2 (Fin.ext h)
  have : (col e02).val ≠ (col e12).val := fun h => hne3 (Fin.ext h)
  omega

/-- Non-vacuity witness: `K₄` is 3-edge-colorable (via the 3 canonical perfect matchings). -/
theorem k4_three_edgeColorable : (⟨k4Graph, 3⟩ : EdgeColoringInstance) ∈ EdgeColoring := by
  let colFn : Sym2 (Fin 4) → Fin 3 := fun e =>
    if e = s(0, 1) ∨ e = s(2, 3) then 0
    else if e = s(0, 2) ∨ e = s(1, 3) then 1
    else 2
  have hvalid : ∀ (a₁ b₁ a₂ b₂ v : Fin 4),
      k4Graph.toSimpleGraph.Adj ⟨a₁.val, a₁.isLt⟩ ⟨b₁.val, b₁.isLt⟩ →
      k4Graph.toSimpleGraph.Adj ⟨a₂.val, a₂.isLt⟩ ⟨b₂.val, b₂.isLt⟩ →
      s(a₁, b₁) ≠ s(a₂, b₂) → v ∈ s(a₁, b₁) → v ∈ s(a₂, b₂) →
      colFn s(a₁, b₁) ≠ colFn s(a₂, b₂) := by decide
  refine ⟨SimpleGraph.EdgeColoring.mk (fun e => colFn e.1) ?_⟩
  intro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ v hne hv₁ hv₂
  induction e₁ using Sym2.ind with
  | _ a₁ b₁ =>
    induction e₂ using Sym2.ind with
    | _ a₂ b₂ =>
      exact hvalid a₁ b₁ a₂ b₂ v he₁ he₂ (fun h => hne (Subtype.ext h)) hv₁ hv₂

end Papers.arxiv_2607_21276
