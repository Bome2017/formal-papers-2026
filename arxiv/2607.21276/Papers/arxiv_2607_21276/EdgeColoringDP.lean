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

public import Papers.arxiv_2607_21276.EdgeColoringDefs
import CslibFrontier.Computability.WordRAM.CountingLoop
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Word-RAM Lawler DP for Edge Coloring

Implements `chromaticIndexDPCode` and proves `chromaticIndexDPCode_exec` in
`O((n^2 + 1) · 3^{n.choose 2})` Word-RAM instructions via `PaperLib.SimpleGraph.matchingCoverDP`.
-/

public section

namespace Papers.arxiv_2607_21276

open Cslib.WordRAM PaperLib.SimpleGraph

/-! ### Word-RAM Lawler DP (`chromaticIndexDPCode`) -/

private abbrev r0 : Fin 18 := 0
private abbrev r1 : Fin 18 := 1
private abbrev r2 : Fin 18 := 2
private abbrev r3 : Fin 18 := 3
private abbrev r4 : Fin 18 := 4
private abbrev r5 : Fin 18 := 5
private abbrev r6 : Fin 18 := 6
private abbrev r7 : Fin 18 := 7
private abbrev r8 : Fin 18 := 8
private abbrev r9 : Fin 18 := 9
private abbrev r10 : Fin 18 := 10
private abbrev r11 : Fin 18 := 11
private abbrev r12 : Fin 18 := 12
private abbrev r13 : Fin 18 := 13
private abbrev r14 : Fin 18 := 14
private abbrev r15 : Fin 18 := 15
private abbrev r16 : Fin 18 := 16

private def dpPhaseA_inner : Code .standard 18 :=
  ram[ r12 ← r6 <<< r9; r13 ← r6 <<< r8; r12 ← r12 ||| r13;
    *r10 ← r12; r10 ← r10 + r6; r9 ← r9 + r6 ]

private def dpPhaseA : Code .standard 18 :=
  let outer : Code .standard 18 :=
    .seq (.op (.const r9 0)) (.seq (.loop (.lt r9 r8) dpPhaseA_inner) (.op (.bin .add r8 r8 r6)))
  .seq (ram[ r10 ← #0; r8 ← #1 ]) (.loop (.lt r8 r0) outer)

private def dpPhaseB_idxBody : Code .standard 18 :=
  .seq (ram[ r12 ← r8 >>> r9; r12 ← r12 &&& r6 ])
    (.seq (.branch (.eq r12 r6)
      (.seq (ram[ r14 ← r1 >>> r9; r14 ← r14 &&& r6 ])
        (.branch (.eq r14 r6)
          (.seq (ram[ r15 ← *r9; r16 ← r10 &&& r15 ])
            (.branch (.eq r16 r7)
              (.op (.bin .or r10 r10 r15))
              (.op (.const r11 0))))
          (.op (.const r11 0))))
      (.op (.const r12 0)))
      (.op (.bin .add r9 r9 r6)))

private def dpPhaseB_outer : Code .standard 18 :=
  .seq (ram[ r10 ← #0; r11 ← #1; r9 ← #0 ])
    (.seq (.loop (.lt r9 r3) dpPhaseB_idxBody)
      (ram[ r13 ← r3 + r8; *r13 ← r11; r8 ← r8 + r6 ]))

private def dpPhaseB : Code .standard 18 :=
  .seq (.op (.const 8 0)) (.loop (.lt 8 4) dpPhaseB_outer)

private def dpPhaseC_subBody : Code .standard 18 :=
  .seq (ram[ r13 ← r3 + r9; r14 ← *r13 ])
    (.seq (.branch (.eq r14 r6)
      (.seq (ram[ r11 ← r8 ^^^ r9; r13 ← r5 + r11; r12 ← *r13; r12 ← r12 + r6 ])
        (.branch (.lt r12 r10) (.op (.copy r10 r12)) (.op (.const r12 0))))
      (.op (.const r12 0)))
      (ram[ r9 ← r9 - r6; r9 ← r9 &&& r8 ]))

private def dpPhaseC_outer : Code .standard 18 :=
  .seq (.op (.bin .and r12 r8 r1))
    (.seq (.branch (.eq r12 r8)
      (.seq (ram[ r10 ← r3; r9 ← r8 ])
        (.seq (.loop (.lt r7 r9) dpPhaseC_subBody)
          (ram[ r13 ← r5 + r8; *r13 ← r10 ])))
      (.op (.const r12 0)))
      (.op (.bin .add r8 r8 r6)))

private def dpPhaseC : Code .standard 18 :=
  .seq (ram[ *r5 ← r7; r8 ← #1 ])
    (.seq (.loop (.lt r8 r4) dpPhaseC_outer)
      (ram[ r13 ← r5 + r1; r2 ← *r13 ]))

/-- Lawler's exact matching-cover DP on the standard Word RAM.
Inputs: `r0 = n` (`2 ≤ n`), `r1 = E` (`E < 2 ^ (n.choose 2)`).
Output: `r2 = matchingCoverDP G.toSimpleGraph G.toSimpleGraph.edgeFinset`. -/
def chromaticIndexDPCode : Code .standard 18 :=
  let phase0 : Code .standard 18 := ram[
    r6 ← #1; r7 ← #0; r12 ← r0 - r6; r3 ← r0 * r12;
    r3 ← r3 >>> r6; r4 ← r6 <<< r3; r5 ← r3 + r4 ]
  .seq phase0 (.seq dpPhaseA (.seq dpPhaseB dpPhaseC))

theorem isRandFree_chromaticIndexDPCode : chromaticIndexDPCode.IsRandFree := by
  simp [chromaticIndexDPCode, dpPhaseA, dpPhaseA_inner, dpPhaseB, dpPhaseB_outer,
    dpPhaseB_idxBody, dpPhaseC, dpPhaseC_outer, dpPhaseC_subBody, Code.IsRandFree]

private theorem exec_bin {w r : ℕ} {x : Data r} {f : BinOp} {d i j : Fin r} {v : ℕ}
    (hv : f.eval (x.regs i) (x.regs j) = v) (hf : Fits w v) :
    ExecWithin (B := .standard) w (.op (.bin f d i j)) x (x.set d v) 1 := by
  rw [← hv]; exact ExecWithin.bin (hv ▸ hf)

private theorem exec_load {w r : ℕ} {x : Data r} {d a : Fin r} {v : ℕ}
    (hv : x.mem (x.regs a) = v) :
    ExecWithin (B := .standard) w (.op (.load d a)) x (x.set d v) 1 := by
  rw [← hv]; exact ExecWithin.load

private theorem exec_store {w r : ℕ} {x : Data r} {a s : Fin r} {addr val : ℕ}
    (ha : x.regs a = addr) (hs : x.regs s = val) :
    ExecWithin (B := .standard) w (.op (.store a s)) x (x.write addr val) 1 := by
  rw [← ha, ← hs]; exact ExecWithin.store

private theorem fin18_ne {k : Fin 18} {m : ℕ} (h : k.val < m) (c : Fin 18) (hc : m ≤ c.val) :
    k ≠ c :=
  Fin.ne_of_val_ne (by omega)

private theorem dp_fits {m w : ℕ} (v : ℕ) (hw : m + 4 ≤ w)
    (hv : v ≤ m + 2 ^ (m + 1) + 2) : Fits w v := by
  change v < 2 ^ w
  have hpow : 2 ^ (m + 4) ≤ 2 ^ w := Nat.pow_le_pow_right Nat.two_pos hw
  have h16 : 16 * 2 ^ m = 2 ^ (m + 4) := by rw [pow_add]; norm_num; ring
  have hm_lt : m < 2 ^ m := Nat.lt_two_pow_self
  rw [pow_succ] at hv; omega

private theorem dp_n_le_choose_add_one {n : ℕ} (hn : 2 ≤ n) : n ≤ n.choose 2 + 1 := by
  have hm_eq : n.choose 2 = n * (n - 1) / 2 := Nat.choose_two_right n
  rcases eq_or_lt_of_le hn with rfl | hgt
  · norm_num
  · have h3' : 2 ≤ n - 1 := by omega
    have : 2 * n ≤ n * (n - 1) := (mul_comm 2 n).trans_le (Nat.mul_le_mul_left n h3')
    omega

private theorem dp_two_pow_n_le {n : ℕ} (hn : 2 ≤ n) : 2 ^ n ≤ 2 ^ (n.choose 2 + 1) :=
  Nat.pow_le_pow_right Nat.two_pos (dp_n_le_choose_add_one hn)

private theorem dp_phaseA_pot_step {m n j c : ℕ} (hch : c + j ≤ m) (hj : j < n) :
    j * 8 + 4 + 2 + ((m - (c + j)) * 8 + (n - (j + 1)) * 6) ≤ (m - c) * 8 + (n - j) * 6 := by
  omega

private theorem dpPhaseA_inner_exec {n E w j i : ℕ} {u : Data 18}
    (hn : 2 ≤ n) (hw : n.choose 2 + 4 ≤ w) (hj_lt : j < n) (hi_lt : i < j)
    (hu0 : u.regs 0 = n) (hu1 : u.regs 1 = E) (hu3 : u.regs 3 = n.choose 2)
    (hu4 : u.regs 4 = 2 ^ n.choose 2) (hu5 : u.regs 5 = n.choose 2 + 2 ^ n.choose 2)
    (hu6 : u.regs 6 = 1) (hu7 : u.regs 7 = 0) (hu8 : u.regs 8 = j) (hu9 : u.regs 9 = i)
    (hu10 : u.regs 10 = j.choose 2 + i)
    (hum1 : ∀ a b, a < b → b < j → u.mem (pairIndex a b) = (1 <<< a) ||| (1 <<< b))
    (hum2 : ∀ a < i, u.mem (pairIndex a j) = (1 <<< a) ||| (1 <<< j)) :
    ∃ u_end : Data 18, ExecWithin w dpPhaseA_inner u u_end 6 ∧
      u_end.regs 0 = n ∧ u_end.regs 1 = E ∧ u_end.regs 3 = n.choose 2 ∧
      u_end.regs 4 = 2 ^ n.choose 2 ∧ u_end.regs 5 = n.choose 2 + 2 ^ n.choose 2 ∧
      u_end.regs 6 = 1 ∧ u_end.regs 7 = 0 ∧ u_end.regs 8 = j ∧ u_end.regs 9 = i + 1 ∧
      u_end.regs 10 = j.choose 2 + (i + 1) ∧
      (∀ a b, a < b → b < j → u_end.mem (pairIndex a b) = (1 <<< a) ||| (1 <<< b)) ∧
      (∀ a < i + 1, u_end.mem (pairIndex a j) = (1 <<< a) ||| (1 <<< j)) := by
  have h2n_le := dp_two_pow_n_le hn
  have hsh_i : Fits w (1 <<< i) := by
    rw [Nat.shiftLeft_eq, one_mul]
    have : 2 ^ i ≤ 2 ^ n := Nat.pow_le_pow_right Nat.two_pos (by omega)
    exact dp_fits (2 ^ i) hw (by omega)
  have hsh_j : Fits w (1 <<< j) := by
    rw [Nat.shiftLeft_eq, one_mul]
    have : 2 ^ j ≤ 2 ^ n := Nat.pow_le_pow_right Nat.two_pos (by omega)
    exact dp_fits (2 ^ j) hw (by omega)
  have hor_f : Fits w ((1 <<< i) ||| (1 <<< j)) := Nat.or_lt_two_pow hsh_i hsh_j
  have hidx_f : Fits w (j.choose 2 + i + 1) := by
    have := pairIndex_lt hi_lt hj_lt; rw [pairIndex_eq_choose_add] at this
    exact dp_fits (j.choose 2 + i + 1) hw (by omega)
  have hi1_f : Fits w (i + 1) := by
    have := pairIndex_lt hi_lt hj_lt; rw [pairIndex_eq_choose_add] at this
    exact dp_fits (i + 1) hw (by omega)
  let u1 := u.set 12 (1 <<< i)
  let u2 := u1.set 13 (1 <<< j)
  let u3 := u2.set 12 ((1 <<< i) ||| (1 <<< j))
  let u4 := u3.write (j.choose 2 + i) ((1 <<< i) ||| (1 <<< j))
  let u5 := u4.set 10 (j.choose 2 + i + 1)
  let u6 := u5.set 9 (i + 1)
  have hex : ExecWithin (B := .standard) w dpPhaseA_inner u u6 6 := by
    have e1 := exec_bin (w := w) (x := u) (f := .shiftLeft) (d := 12) (i := 6) (j := 9)
      (by rw [hu6, hu9]; rfl) hsh_i
    have e2 := exec_bin (w := w) (x := u1) (f := .shiftLeft) (d := 13) (i := 6) (j := 8)
      (by simp only [u1, Data.set_regs,
        Function.update_of_ne (by decide : (6 : Fin 18) ≠ 12),
        Function.update_of_ne (by decide : (8 : Fin 18) ≠ 12), hu6, hu8]; rfl) hsh_j
    have e3 := exec_bin (w := w) (x := u2) (f := .or) (d := 12) (i := 12) (j := 13)
      (by simp only [u2, u1, Data.set_regs,
        Function.update_of_ne (by decide : (12 : Fin 18) ≠ 13), Function.update_self]; rfl)
      hor_f
    have e4 := exec_store (w := w) (x := u3) (a := 10) (s := 12)
      (by simp only [u3, u2, u1, Data.set_regs,
        Function.update_of_ne (by decide : (10 : Fin 18) ≠ 12),
        Function.update_of_ne (by decide : (10 : Fin 18) ≠ 13), hu10]; rfl)
      (by simp only [u3, Data.set_regs, Function.update_self]; rfl)
    have e5 := exec_bin (w := w) (x := u4) (f := .add) (d := 10) (i := 10) (j := 6)
      (by simp only [u4, u3, u2, u1, Data.write_regs, Data.set_regs,
        Function.update_of_ne (by decide : (10 : Fin 18) ≠ 12),
        Function.update_of_ne (by decide : (10 : Fin 18) ≠ 13),
        Function.update_of_ne (by decide : (6 : Fin 18) ≠ 12),
        Function.update_of_ne (by decide : (6 : Fin 18) ≠ 13), hu10, hu6]; rfl) hidx_f
    have e6 := exec_bin (w := w) (x := u5) (f := .add) (d := 9) (i := 9) (j := 6)
      (by simp only [u5, u4, u3, u2, u1, Data.write_regs, Data.set_regs,
        Function.update_of_ne (by decide : (9 : Fin 18) ≠ 10),
        Function.update_of_ne (by decide : (9 : Fin 18) ≠ 12),
        Function.update_of_ne (by decide : (9 : Fin 18) ≠ 13),
        Function.update_of_ne (by decide : (6 : Fin 18) ≠ 10),
        Function.update_of_ne (by decide : (6 : Fin 18) ≠ 12),
        Function.update_of_ne (by decide : (6 : Fin 18) ≠ 13), hu9, hu6]; rfl) hi1_f
    exact (e1.seq (e2.seq (e3.seq (e4.seq (e5.seq e6))))).mono (by omega)
  have hu6_lo : ∀ k : Fin 18, k.val < 9 → u6.regs k = u.regs k := fun k hk => by
    simp only [u6, u5, u4, u3, u2, u1, Data.write_regs, Data.set_regs,
      Function.update_of_ne (fin18_ne hk 9 (by decide)),
      Function.update_of_ne (fin18_ne hk 10 (by decide)),
      Function.update_of_ne (fin18_ne hk 12 (by decide)),
      Function.update_of_ne (fin18_ne hk 13 (by decide))]
  refine ⟨u6, hex, (hu6_lo 0 (by decide)).trans hu0, (hu6_lo 1 (by decide)).trans hu1,
    (hu6_lo 3 (by decide)).trans hu3, (hu6_lo 4 (by decide)).trans hu4,
    (hu6_lo 5 (by decide)).trans hu5, (hu6_lo 6 (by decide)).trans hu6,
    (hu6_lo 7 (by decide)).trans hu7, (hu6_lo 8 (by decide)).trans hu8,
    by simp only [u6, Data.set_regs, Function.update_self],
    by simp only [u6, u5, Data.set_regs,
      Function.update_of_ne (by decide : (10 : Fin 18) ≠ 9), Function.update_self]; omega,
    ?_, ?_⟩
  · intro a b hab hbj
    have hne : pairIndex a b ≠ j.choose 2 + i := by
      have := pairIndex_lt hab hbj; rw [pairIndex_eq_choose_add] at *; omega
    simp only [u6, u5, u4, Data.set_mem, Data.write_mem, Function.update_of_ne hne]
    exact hum1 a b hab hbj
  · intro a ha
    by_cases hai : a = i
    · subst hai
      simp only [u6, u5, u4, Data.set_mem, Data.write_mem,
        pairIndex_eq_choose_add, Function.update_self]
    · have hne : pairIndex a j ≠ j.choose 2 + i := by rw [pairIndex_eq_choose_add]; omega
      simp only [u6, u5, u4, Data.set_mem, Data.write_mem, Function.update_of_ne hne]
      exact hum2 a (by omega)

private theorem dpPhaseA_exec {n E w : ℕ} {p7 : Data 18}
    (hn : 2 ≤ n) (hE : E < 2 ^ (n.choose 2)) (hw : n.choose 2 + 4 ≤ w)
    (h0 : p7.regs 0 = n) (h1 : p7.regs 1 = E) (h3 : p7.regs 3 = n.choose 2)
    (h4 : p7.regs 4 = 2 ^ n.choose 2) (h5 : p7.regs 5 = n.choose 2 + 2 ^ n.choose 2)
    (h6 : p7.regs 6 = 1) (h7 : p7.regs 7 = 0) :
    ∃ yA : Data 18, ExecWithin w dpPhaseA p7 yA (14 * n.choose 2 + 10) ∧
      yA.regs 0 = n ∧ yA.regs 1 = E ∧ yA.regs 3 = n.choose 2 ∧
      yA.regs 4 = 2 ^ n.choose 2 ∧ yA.regs 5 = n.choose 2 + 2 ^ n.choose 2 ∧
      yA.regs 6 = 1 ∧ yA.regs 7 = 0 ∧
      ∀ i j, i < j → j < n → yA.mem (pairIndex i j) = (1 <<< i) ||| (1 <<< j) := by
  set m := n.choose 2
  have hm_pos : 1 ≤ m := by simpa using Nat.choose_le_choose 2 hn
  have h1_fits : Fits w 1 := dp_fits 1 hw (by omega)
  let InvA (d : Data 18) : Prop :=
    d.regs 0 = n ∧ d.regs 1 = E ∧ d.regs 3 = m ∧ d.regs 4 = 2 ^ m ∧ d.regs 5 = m + 2 ^ m ∧
      d.regs 6 = 1 ∧ d.regs 7 = 0 ∧ 1 ≤ d.regs 8 ∧ d.regs 8 ≤ n ∧
      d.regs 10 = (d.regs 8).choose 2 ∧
      ∀ i j, i < j → j < d.regs 8 → d.mem (pairIndex i j) = (1 <<< i) ||| (1 <<< j)
  have hInvA0 : InvA ((p7.set 10 0).set 8 1) := by
    have hlo : ∀ k : Fin 18, k.val < 8 → ((p7.set 10 0).set 8 1).regs k = p7.regs k :=
      fun k hk => by
        simp only [Data.set_regs, Function.update_of_ne (fin18_ne hk 8 (by decide)),
          Function.update_of_ne (fin18_ne hk 10 (by decide))]
    refine ⟨(hlo 0 (by decide)).trans h0, (hlo 1 (by decide)).trans h1,
      (hlo 3 (by decide)).trans h3, (hlo 4 (by decide)).trans h4,
      (hlo 5 (by decide)).trans h5, (hlo 6 (by decide)).trans h6,
      (hlo 7 (by decide)).trans h7, le_rfl,
      by simp only [Data.set_regs, Function.update_self]; omega,
      by simp only [Data.set_regs, Function.update_of_ne (by decide : (10 : Fin 18) ≠ 8),
        Function.update_self]; rfl,
      fun i j hij hjl => by
        simp only [Data.set_regs, Function.update_self] at hjl; omega⟩
  let ΦA (d : Data 18) : ℕ := (m - (d.regs 8).choose 2) * 8 + (n - d.regs 8) * 6
  obtain ⟨yA, hyA, hIyA, hstopA⟩ := ExecWithin.loop_potential (w := w) (cond := .lt 8 0)
    (body := .seq (.op (.const 9 0)) (.seq (.loop (.lt 9 8) dpPhaseA_inner)
      (.op (.bin .add 8 8 6)))) InvA ΦA
    (fun d hd hcond => by
      obtain ⟨hd0, hd1, hd3, hd4, hd5, hd6, hd7, hd8_1, hd8_le, hd10, hdmem⟩ := hd
      set j := d.regs 8
      have hj_lt : j < n := by simp only [Cond.Holds, hd0] at hcond; exact hcond
      let InnerA (i : ℕ) (u : Data 18) : Prop :=
        u.regs 0 = n ∧ u.regs 1 = E ∧ u.regs 3 = m ∧ u.regs 4 = 2 ^ m ∧ u.regs 5 = m + 2 ^ m ∧
          u.regs 6 = 1 ∧ u.regs 7 = 0 ∧ u.regs 8 = j ∧ u.regs 10 = j.choose 2 + i ∧
          (∀ a b, a < b → b < j → u.mem (pairIndex a b) = (1 <<< a) ||| (1 <<< b)) ∧
          (∀ a < i, u.mem (pairIndex a j) = (1 <<< a) ||| (1 <<< j))
      let d1 := d.set 9 0
      have hd1_lo : ∀ k : Fin 18, k.val < 9 → d1.regs k = d.regs k := fun k hk => by
        simp only [d1, Data.set_regs, Function.update_of_ne (fin18_ne hk 9 (by decide))]
      have hIA0 : InnerA 0 d1 :=
        ⟨(hd1_lo 0 (by decide)).trans hd0, (hd1_lo 1 (by decide)).trans hd1,
          (hd1_lo 3 (by decide)).trans hd3, (hd1_lo 4 (by decide)).trans hd4,
          (hd1_lo 5 (by decide)).trans hd5, (hd1_lo 6 (by decide)).trans hd6,
          (hd1_lo 7 (by decide)).trans hd7, (hd1_lo 8 (by decide)),
          by simp only [d1, Data.set_regs, Function.update_of_ne (by decide : (10 : Fin 18) ≠ 9),
            hd10, Nat.add_zero],
          hdmem, fun _ ha => (Nat.not_lt_zero _ ha).elim⟩
      obtain ⟨d2, hd2, hIA_end, _⟩ := ExecWithin.loop_count (w := w) (N := j) (T := 6)
        (index := 9) (limit := 8) (x := d1) InnerA (fun u hu => hu.2.2.2.2.2.2.2.1)
        (fun u hu hilt => by
          obtain ⟨hu0, hu1, hu3, hu4, hu5, hu6, hu7, hu8, hu10, hum1, hum2⟩ := hu
          obtain ⟨u_end, hex, h0', h1', h3', h4', h5', h6', h7', h8', h9', h10', hm1', hm2'⟩ :=
            dpPhaseA_inner_exec hn hw hj_lt hilt hu0 hu1 hu3 hu4 hu5 hu6 hu7 hu8 rfl hu10 hum1 hum2
          exact ⟨u_end, hex, ⟨h0', h1', h3', h4', h5', h6', h7', h8', h10', hm1', hm2'⟩, h9'⟩)
        (by simp only [d1, Data.set_regs, Function.update_self]; exact Nat.zero_le _)
        (by simp only [d1, Data.set_regs, Function.update_self]; exact hIA0)
      obtain ⟨h20, h21, h23, h24, h25, h26, h27, h28, h210, h2m1, h2m2⟩ := hIA_end
      let d3 := d2.set 8 (j + 1)
      have hchoose_succ : (j + 1).choose 2 = j.choose 2 + j := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
      have hch_le : j.choose 2 + j ≤ m := by
        rw [← hchoose_succ]; exact Nat.choose_le_choose 2 (by omega)
      have he_inc := exec_bin (w := w) (x := d2) (f := .add) (d := 8) (i := 8) (j := 6)
        (by rw [h28, h26]; rfl)
        (dp_fits (j + 1) hw (by
          have : 2 ^ n ≤ 2 ^ (m + 1) := dp_two_pow_n_le hn
          have := Nat.lt_two_pow_self (n := n); omega))
      have hd3_lo : ∀ k : Fin 18, k.val < 8 → d3.regs k = d2.regs k := fun k hk => by
        simp only [d3, Data.set_regs, Function.update_of_ne (fin18_ne hk 8 (by decide))]
      refine ⟨d3, j * 8 + 4,
        ((ExecWithin.const (fits_zero w)).seq (hd2.seq he_inc)).mono (by
          simp only [d1, Data.set_regs, Function.update_self, Nat.sub_zero]; omega),
        ⟨(hd3_lo 0 (by decide)).trans h20, (hd3_lo 1 (by decide)).trans h21,
          (hd3_lo 3 (by decide)).trans h23, (hd3_lo 4 (by decide)).trans h24,
          (hd3_lo 5 (by decide)).trans h25, (hd3_lo 6 (by decide)).trans h26,
          (hd3_lo 7 (by decide)).trans h27,
          by simp only [d3, Data.set_regs, Function.update_self]; omega,
          by simp only [d3, Data.set_regs, Function.update_self]; omega,
          by simp only [d3, Data.set_regs, Function.update_of_ne (by decide : (10 : Fin 18) ≠ 8),
            Function.update_self, h210, hchoose_succ],
          fun a b hab hbl => by
            simp only [d3, Data.set_regs, Function.update_self] at hbl
            by_cases hbj : b < j
            · exact h2m1 a b hab hbj
            · have hb : b = j := by omega
              subst hb; exact h2m2 a hab⟩, ?_⟩
      · have hdj : d.regs 8 = j := rfl
        simp only [ΦA, d3, Data.set_regs, Function.update_self, hdj, hchoose_succ]
        exact dp_phaseA_pot_step hch_le hj_lt) hInvA0
  obtain ⟨hA0, hA1, hA3, hA4, hA5, hA6, hA7, _, hA8le, _, hAmem⟩ := hIyA
  have hA8 : yA.regs 8 = n := by simp only [Cond.Holds, hA0] at hstopA; omega
  have hA_time : 2 + (ΦA ((p7.set 10 0).set 8 1) + 2) ≤ 14 * m + 10 := by
    simp only [ΦA, Data.set_regs, Function.update_self]
    have : (1 : ℕ).choose 2 = 0 := rfl
    have hn_le_m1 : n ≤ m + 1 := dp_n_le_choose_add_one hn
    omega
  have hphaseA : ExecWithin w dpPhaseA p7 yA (14 * m + 10) :=
    (((ExecWithin.const (fits_zero w)).seq (ExecWithin.const h1_fits)).seq hyA).mono hA_time
  exact ⟨yA, hphaseA, hA0, hA1, hA3, hA4, hA5, hA6, hA7,
    fun i j hij hjn => hAmem i j hij (hA8 ▸ hjn)⟩

private theorem dpPhaseB_idxBody_exec {n E w M idx : ℕ} {d u : Data 18}
    (hn : 2 ≤ n) (hE : E < 2 ^ (n.choose 2)) (hw : n.choose 2 + 4 ≤ w)
    (hM_lt : M < 2 ^ (n.choose 2)) (hidx_lt : idx < n.choose 2)
    (hdvm : ∀ i j, i < j → j < n → d.mem (pairIndex i j) = (1 <<< i) ||| (1 <<< j))
    (hu0 : u.regs 0 = n) (hu1 : u.regs 1 = E) (hu3 : u.regs 3 = n.choose 2)
    (hu4 : u.regs 4 = 2 ^ n.choose 2) (hu5 : u.regs 5 = n.choose 2 + 2 ^ n.choose 2)
    (hu6 : u.regs 6 = 1) (hu7 : u.regs 7 = 0) (hu8 : u.regs 8 = M) (hu9 : u.regs 9 = idx)
    (humem : u.mem = d.mem) (hu11le : u.regs 11 ≤ 1)
    (hu11iff : u.regs 11 = 1 ↔
      (∀ k < idx, (M >>> k) % 2 = 1 → (E >>> k) % 2 = 1) ∧
      ∀ k₁ < idx, ∀ k₂ < idx, k₁ ≠ k₂ → (M >>> k₁) % 2 = 1 → (M >>> k₂) % 2 = 1 →
        (d.mem k₁ &&& d.mem k₂) = 0)
    (hu10spec : u.regs 11 = 1 → ∀ v : ℕ, (u.regs 10).testBit v = true ↔
      ∃ k < idx, (M >>> k) % 2 = 1 ∧ (d.mem k).testBit v = true)
    (hu10lt : u.regs 10 < 2 ^ n) :
    ∃ u_end : Data 18, ExecWithin w dpPhaseB_idxBody u u_end 12 ∧
      u_end.regs 0 = n ∧ u_end.regs 1 = E ∧ u_end.regs 3 = n.choose 2 ∧
      u_end.regs 4 = 2 ^ n.choose 2 ∧ u_end.regs 5 = n.choose 2 + 2 ^ n.choose 2 ∧
      u_end.regs 6 = 1 ∧ u_end.regs 7 = 0 ∧ u_end.regs 8 = M ∧ u_end.regs 9 = idx + 1 ∧
      u_end.mem = d.mem ∧ u_end.regs 11 ≤ 1 ∧
      (u_end.regs 11 = 1 ↔
        (∀ k < idx + 1, (M >>> k) % 2 = 1 → (E >>> k) % 2 = 1) ∧
        ∀ k₁ < idx + 1, ∀ k₂ < idx + 1, k₁ ≠ k₂ → (M >>> k₁) % 2 = 1 → (M >>> k₂) % 2 = 1 →
          (d.mem k₁ &&& d.mem k₂) = 0) ∧
      (u_end.regs 11 = 1 → ∀ v : ℕ, (u_end.regs 10).testBit v = true ↔
        ∃ k < idx + 1, (M >>> k) % 2 = 1 ∧ (d.mem k).testBit v = true) ∧
      u_end.regs 10 < 2 ^ n := by
  set m := n.choose 2
  have h2n_le : 2 ^ n ≤ 2 ^ (m + 1) := dp_two_pow_n_le hn
  have h1_fits : Fits w 1 := dp_fits 1 hw (by omega)
  have hM_f : Fits w (M >>> idx) :=
    Fits.of_le (dp_fits M hw (by rw [pow_succ]; omega))
      (by rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_le_self _ _)
  have hbit_f : Fits w ((M >>> idx) &&& 1) := Fits.of_le h1_fits Nat.and_le_right
  have hE_f : Fits w (E >>> idx) :=
    Fits.of_le (dp_fits E hw (by rw [pow_succ]; omega))
      (by rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_le_self _ _)
  have hebit_f : Fits w ((E >>> idx) &&& 1) := Fits.of_le h1_fits Nat.and_le_right
  have hidx1_f : Fits w (idx + 1) := dp_fits (idx + 1) hw (by omega)
  have hbit_eq : (M >>> idx) &&& 1 = (M >>> idx) % 2 := Nat.and_one_is_mod _
  have hebit_eq : (E >>> idx) &&& 1 = (E >>> idx) % 2 := Nat.and_one_is_mod _
  let u1 := u.set 12 (M >>> idx)
  let u2 := u1.set 12 ((M >>> idx) % 2)
  have he12 : ExecWithin (B := .standard) w
      (ram[ r12 ← r8 >>> r9;
        r12 ← r12 &&& r6 ]) u u2 2 := by
    have e1 := exec_bin (w := w) (x := u) (f := .shiftRight) (d := 12) (i := 8) (j := 9)
      (by rw [hu8, hu9]; rfl) hM_f
    have e2 := exec_bin (w := w) (x := u1) (f := .and) (d := 12) (i := 12) (j := 6)
      (by simp only [u1, Data.set_regs, Function.update_self,
        Function.update_of_ne (by decide : (6 : Fin 18) ≠ 12), hu6]; exact hbit_eq)
      (hbit_eq ▸ hbit_f)
    exact e1.seq e2
  obtain ⟨i₀, j₀, hij₀, hpi₀⟩ := pairIndex_surjective hidx_lt
  have hmem_idx : d.mem idx = (1 <<< i₀.val) ||| (1 <<< j₀.val) := by
    rw [← hpi₀]; exact hdvm i₀.val j₀.val hij₀ j₀.isLt
  have hmem_idx_lt : d.mem idx < 2 ^ n := by
    rw [hmem_idx]
    refine Nat.or_lt_two_pow ?_ ?_
    · rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right Nat.one_lt_two i₀.isLt
    · rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right Nat.one_lt_two j₀.isLt
  have hu10_or_lt : (u.regs 10 ||| d.mem idx) < 2 ^ n := Nat.or_lt_two_pow hu10lt hmem_idx_lt
  have hu2_lo : ∀ k : Fin 18, k.val < 12 → u2.regs k = u.regs k := fun k hk => by
    simp only [u2, u1, Data.set_regs,
      Function.update_of_ne (fin18_ne hk 12 (by decide))]
  by_cases hMbit : (M >>> idx) % 2 = 1
  · have hc1 : (Cond.eq 12 6).Holds u2 := by
      simp only [Cond.Holds, u2, Data.set_regs, Function.update_self, hu2_lo 6 (by decide), hu6]
      exact hMbit
    let u3 := u2.set 14 (E >>> idx)
    let u4 := u3.set 14 ((E >>> idx) % 2)
    have he34 : ExecWithin (B := .standard) w
        (ram[ r14 ← r1 >>> r9;
          r14 ← r14 &&& r6 ]) u2 u4 2 := by
      have e3 := exec_bin (w := w) (x := u2) (f := .shiftRight) (d := 14) (i := 1) (j := 9)
        (by rw [hu2_lo 1 (by decide), hu2_lo 9 (by decide), hu1, hu9]; rfl) hE_f
      have e4 := exec_bin (w := w) (x := u3) (f := .and) (d := 14) (i := 14) (j := 6)
        (by simp only [u3, Data.set_regs, Function.update_self,
          Function.update_of_ne (by decide : (6 : Fin 18) ≠ 14), hu2_lo 6 (by decide), hu6]
            exact hebit_eq)
        (hebit_eq ▸ hebit_f)
      exact e3.seq e4
    have hu4_lo : ∀ k : Fin 18, k.val < 12 → u4.regs k = u.regs k := fun k hk => by
      simp only [u4, u3, Data.set_regs,
        Function.update_of_ne (fin18_ne hk 14 (by decide)), hu2_lo k hk]
    by_cases hEbit : (E >>> idx) % 2 = 1
    · have hc2 : (Cond.eq 14 6).Holds u4 := by
        simp only [Cond.Holds, u4, Data.set_regs, Function.update_self, hu4_lo 6 (by decide), hu6]
        exact hEbit
      let u5 := u4.set 15 (d.mem idx)
      let u6 := u5.set 16 (u.regs 10 &&& d.mem idx)
      have he56 : ExecWithin (B := .standard) w
          (ram[ r15 ← *r9;
            r16 ← r10 &&& r15 ]) u4 u6 2 := by
        have e5 := exec_load (w := w) (x := u4) (d := 15) (a := 9) (v := d.mem idx)
          (by rw [hu4_lo 9 (by decide), hu9]; simp only [u4, u3, u2, u1, Data.set_mem, humem])
        have h6f : Fits w (u.regs 10 &&& d.mem idx) :=
          Fits.of_le (dp_fits (u.regs 10) hw (by omega)) Nat.and_le_left
        have e6 := exec_bin (w := w) (x := u5) (f := .and) (d := 16) (i := 10) (j := 15)
          (by simp only [u5, Data.set_regs, Function.update_self,
            Function.update_of_ne (by decide : (10 : Fin 18) ≠ 15), hu4_lo 10 (by decide)]; rfl)
          h6f
        exact e5.seq e6
      have hu6_lo : ∀ k : Fin 18, k.val < 12 → u6.regs k = u.regs k := fun k hk => by
        simp only [u6, u5, Data.set_regs,
          Function.update_of_ne (fin18_ne hk 16 (by decide)),
          Function.update_of_ne (fin18_ne hk 15 (by decide)), hu4_lo k hk]
      by_cases hov : (u.regs 10 &&& d.mem idx) = 0
      · have hc3 : (Cond.eq 16 7).Holds u6 := by
          simp only [Cond.Holds, u6, Data.set_regs, Function.update_self, hu6_lo 7 (by decide), hu7]
          exact hov
        let u7 := u6.set 10 (u.regs 10 ||| d.mem idx)
        let u8 := u7.set 9 (idx + 1)
        have he7 := exec_bin (w := w) (x := u6) (f := .or) (d := 10) (i := 10) (j := 15)
          (by simp only [hu6_lo 10 (by decide), u6, u5, Data.set_regs,
            Function.update_of_ne (by decide : (15 : Fin 18) ≠ 16), Function.update_self]; rfl)
          (dp_fits (u.regs 10 ||| d.mem idx) hw (by omega))
        have he8 := exec_bin (w := w) (x := u7) (f := .add) (d := 9) (i := 9) (j := 6)
          (by simp only [u7, Data.set_regs,
            Function.update_of_ne (by decide : (9 : Fin 18) ≠ 10),
            Function.update_of_ne (by decide : (6 : Fin 18) ≠ 10),
            hu6_lo 9 (by decide), hu6_lo 6 (by decide), hu9, hu6]; rfl) hidx1_f
        have hbr : ExecWithin w dpPhaseB_idxBody u u8 12 :=
          (he12.seq ((ExecWithin.branch_pos hc1 (he34.seq (ExecWithin.branch_pos hc2
            (he56.seq (ExecWithin.branch_pos hc3 he7))))).seq he8)).mono (by omega)
        have hu8_lo : ∀ k : Fin 18, k.val < 9 → u8.regs k = u.regs k := fun k hk => by
          simp only [u8, u7, Data.set_regs,
            Function.update_of_ne (fin18_ne hk 9 (by decide)),
            Function.update_of_ne (fin18_ne hk 10 (by decide)),
            hu6_lo k (by omega)]
        have hu8_11 : u8.regs 11 = u.regs 11 := by
          simp only [u8, u7, Data.set_regs,
            Function.update_of_ne (by decide : (11 : Fin 18) ≠ 9),
            Function.update_of_ne (by decide : (11 : Fin 18) ≠ 10), hu6_lo 11 (by decide)]
        have hu8_10 : u8.regs 10 = u.regs 10 ||| d.mem idx := by
          simp only [u8, u7, Data.set_regs,
            Function.update_of_ne (by decide : (10 : Fin 18) ≠ 9), Function.update_self]
        refine ⟨u8, hbr, (hu8_lo 0 (by decide)).trans hu0, (hu8_lo 1 (by decide)).trans hu1,
          (hu8_lo 3 (by decide)).trans hu3, (hu8_lo 4 (by decide)).trans hu4,
          (hu8_lo 5 (by decide)).trans hu5, (hu8_lo 6 (by decide)).trans hu6,
          (hu8_lo 7 (by decide)).trans hu7, (hu8_lo 8 (by decide)).trans hu8,
          by simp only [u8, Data.set_regs, Function.update_self],
          humem, hu8_11 ▸ hu11le, ?_, ?_, hu8_10 ▸ hu10_or_lt⟩
        · rw [hu8_11, hu11iff]
          constructor
          · rintro ⟨hEa, hdisj⟩
            refine ⟨fun k hk hMk => ?_, fun k₁ hk₁ k₂ hk₂ hne hM1 hM2 => ?_⟩
            · by_cases hki : k = idx
              · subst hki; exact hEbit
              · exact hEa k (by omega) hMk
            · by_cases h1i : k₁ = idx
              · have hk₂' : k₂ < idx := by omega
                apply Nat.eq_of_testBit_eq; intro v
                rw [Nat.testBit_and, Nat.zero_testBit]
                cases h1b : (d.mem k₁).testBit v <;> cases h2b : (d.mem k₂).testBit v <;>
                  simp
                have h10 := (hu10spec (hu11iff.mpr ⟨hEa, hdisj⟩) v).mpr ⟨k₂, hk₂', hM2, h2b⟩
                have := congrArg (fun x => x.testBit v) hov
                rw [Nat.testBit_and, h10, ← h1i, h1b] at this; simp at this
              · by_cases h2i : k₂ = idx
                · have hk₁' : k₁ < idx := by omega
                  apply Nat.eq_of_testBit_eq; intro v
                  rw [Nat.testBit_and, Nat.zero_testBit]
                  cases h1b : (d.mem k₁).testBit v <;> cases h2b : (d.mem k₂).testBit v <;>
                    simp
                  have h10 := (hu10spec (hu11iff.mpr ⟨hEa, hdisj⟩) v).mpr ⟨k₁, hk₁', hM1, h1b⟩
                  have := congrArg (fun x => x.testBit v) hov
                  rw [Nat.testBit_and, h10, ← h2i, h2b] at this; simp at this
                · exact hdisj k₁ (by omega) k₂ (by omega) hne hM1 hM2
          · rintro ⟨hEa, hdisj⟩
            exact ⟨fun k hk => hEa k (by omega),
              fun k₁ hk₁ k₂ hk₂ => hdisj k₁ (by omega) k₂ (by omega)⟩
        · intro h11 v
          rw [hu8_11] at h11; rw [hu8_10, Nat.testBit_or, Bool.or_eq_true, hu10spec h11 v]
          constructor
          · rintro (⟨k, hk, hMk, hvk⟩ | hv)
            · exact ⟨k, by omega, hMk, hvk⟩
            · exact ⟨idx, by omega, hMbit, hv⟩
          · rintro ⟨k, hk, hMk, hvk⟩
            by_cases hki : k = idx
            · subst hki; exact Or.inr hvk
            · exact Or.inl ⟨k, by omega, hMk, hvk⟩
      · have hc3 : ¬(Cond.eq 16 7).Holds u6 := by
          simp only [Cond.Holds, u6, Data.set_regs, Function.update_self, hu6_lo 7 (by decide), hu7]
          exact hov
        let u7 := u6.set 11 0; let u8 := u7.set 9 (idx + 1)
        have he8 := exec_bin (w := w) (x := u7) (f := .add) (d := 9) (i := 9) (j := 6)
          (by simp only [u7, Data.set_regs,
            Function.update_of_ne (by decide : (9 : Fin 18) ≠ 11),
            Function.update_of_ne (by decide : (6 : Fin 18) ≠ 11),
            hu6_lo 9 (by decide), hu6_lo 6 (by decide), hu9, hu6]; rfl) hidx1_f
        have hbr : ExecWithin w dpPhaseB_idxBody u u8 12 :=
          (he12.seq ((ExecWithin.branch_pos hc1 (he34.seq (ExecWithin.branch_pos hc2
            (he56.seq (ExecWithin.branch_neg hc3
              (ExecWithin.const (fits_zero w))))))).seq he8)).mono (by omega)
        have hu8_lo : ∀ k : Fin 18, k.val < 9 → u8.regs k = u.regs k := fun k hk => by
          simp only [u8, u7, Data.set_regs,
            Function.update_of_ne (fin18_ne hk 9 (by decide)),
            Function.update_of_ne (fin18_ne hk 11 (by decide)),
            hu6_lo k (by omega)]
        have hu8_11 : u8.regs 11 = 0 := by
          simp only [u8, u7, Data.set_regs,
            Function.update_of_ne (by decide : (11 : Fin 18) ≠ 9), Function.update_self]
        have hu8_10 : u8.regs 10 = u.regs 10 := by
          simp only [u8, u7, Data.set_regs,
            Function.update_of_ne (by decide : (10 : Fin 18) ≠ 9),
            Function.update_of_ne (by decide : (10 : Fin 18) ≠ 11), hu6_lo 10 (by decide)]
        refine ⟨u8, hbr, (hu8_lo 0 (by decide)).trans hu0, (hu8_lo 1 (by decide)).trans hu1,
          (hu8_lo 3 (by decide)).trans hu3, (hu8_lo 4 (by decide)).trans hu4,
          (hu8_lo 5 (by decide)).trans hu5, (hu8_lo 6 (by decide)).trans hu6,
          (hu8_lo 7 (by decide)).trans hu7, (hu8_lo 8 (by decide)).trans hu8,
          by simp only [u8, Data.set_regs, Function.update_self],
          humem, by omega, ?_, fun h => by omega, hu8_10 ▸ hu10lt⟩
        rw [hu8_11]; simp only [Nat.zero_ne_one, false_iff, not_and, not_forall]
        intro hEa
        by_cases hu11 : u.regs 11 = 1
        · have hne0 : ∃ v, ((u.regs 10 &&& d.mem idx).testBit v) = true := by
            by_contra hall; push Not at hall
            apply hov; apply Nat.eq_of_testBit_eq; intro v
            rw [Nat.zero_testBit]; exact Bool.eq_false_iff.mpr (hall v)
          obtain ⟨v, hv⟩ := hne0
          rw [Nat.testBit_and, Bool.and_eq_true] at hv
          obtain ⟨k, hk, hMk, hvk⟩ := (hu10spec hu11 v).mp hv.1
          refine ⟨k, by omega, idx, by omega, by omega, hMk, hMbit, fun h0 => ?_⟩
          have := congrArg (fun x => x.testBit v) h0
          rw [Nat.testBit_and, hvk, hv.2] at this; simp at this
        · have hnot := (not_iff_not.mpr hu11iff).mp hu11
          simp only [not_and, not_forall] at hnot
          obtain ⟨k₁, hk₁, k₂, hk₂, hne, hM1, hM2, h0⟩ := hnot (fun k hk => hEa k (by omega))
          exact ⟨k₁, by omega, k₂, by omega, hne, hM1, hM2, h0⟩
    · have hc2 : ¬(Cond.eq 14 6).Holds u4 := by
        simp only [Cond.Holds, u4, Data.set_regs, Function.update_self, hu4_lo 6 (by decide), hu6]
        exact hEbit
      let u5 := u4.set 11 0; let u6 := u5.set 9 (idx + 1)
      have he6 := exec_bin (w := w) (x := u5) (f := .add) (d := 9) (i := 9) (j := 6)
        (by simp only [u5, Data.set_regs,
          Function.update_of_ne (by decide : (9 : Fin 18) ≠ 11),
          Function.update_of_ne (by decide : (6 : Fin 18) ≠ 11),
          hu4_lo 9 (by decide), hu4_lo 6 (by decide), hu9, hu6]; rfl) hidx1_f
      have hbr : ExecWithin w dpPhaseB_idxBody u u6 12 :=
        (he12.seq ((ExecWithin.branch_pos hc1 (he34.seq (ExecWithin.branch_neg hc2
          (ExecWithin.const (fits_zero w))))).seq he6)).mono (by omega)
      have hu6_lo : ∀ k : Fin 18, k.val < 9 → u6.regs k = u.regs k := fun k hk => by
        simp only [u6, u5, Data.set_regs,
          Function.update_of_ne (fin18_ne hk 9 (by decide)),
          Function.update_of_ne (fin18_ne hk 11 (by decide)),
          hu4_lo k (by omega)]
      have hu6_11 : u6.regs 11 = 0 := by
        simp only [u6, u5, Data.set_regs,
          Function.update_of_ne (by decide : (11 : Fin 18) ≠ 9), Function.update_self]
      have hu6_10 : u6.regs 10 = u.regs 10 := by
        simp only [u6, u5, Data.set_regs,
          Function.update_of_ne (by decide : (10 : Fin 18) ≠ 9),
          Function.update_of_ne (by decide : (10 : Fin 18) ≠ 11), hu4_lo 10 (by decide)]
      refine ⟨u6, hbr, (hu6_lo 0 (by decide)).trans hu0, (hu6_lo 1 (by decide)).trans hu1,
        (hu6_lo 3 (by decide)).trans hu3, (hu6_lo 4 (by decide)).trans hu4,
        (hu6_lo 5 (by decide)).trans hu5, (hu6_lo 6 (by decide)).trans hu6,
        (hu6_lo 7 (by decide)).trans hu7, (hu6_lo 8 (by decide)).trans hu8,
        by simp only [u6, Data.set_regs, Function.update_self],
        humem, by omega, ?_, fun h => by omega, hu6_10 ▸ hu10lt⟩
      rw [hu6_11]; simp only [Nat.zero_ne_one, false_iff, not_and, not_forall]
      intro hEa; exfalso; exact hEbit (hEa idx (by omega) hMbit)
  · have hc1 : ¬(Cond.eq 12 6).Holds u2 := by
      simp only [Cond.Holds, u2, Data.set_regs, Function.update_self, hu2_lo 6 (by decide), hu6]
      exact hMbit
    let u3 := u2.set 12 0; let u4 := u3.set 9 (idx + 1)
    have he4 := exec_bin (w := w) (x := u3) (f := .add) (d := 9) (i := 9) (j := 6)
      (by simp only [u3, Data.set_regs,
        Function.update_of_ne (by decide : (9 : Fin 18) ≠ 12),
        Function.update_of_ne (by decide : (6 : Fin 18) ≠ 12),
        hu2_lo 9 (by decide), hu2_lo 6 (by decide), hu9, hu6]; rfl) hidx1_f
    have hbr : ExecWithin w dpPhaseB_idxBody u u4 12 :=
      (he12.seq ((ExecWithin.branch_neg hc1
        (ExecWithin.const (fits_zero w))).seq he4)).mono (by omega)
    have hu4_lo : ∀ k : Fin 18, k.val < 9 → u4.regs k = u.regs k := fun k hk => by
      simp only [u4, u3, Data.set_regs,
        Function.update_of_ne (fin18_ne hk 9 (by decide)),
        Function.update_of_ne (fin18_ne hk 12 (by decide)),
        hu2_lo k (by omega)]
    have hu4_11 : u4.regs 11 = u.regs 11 := by
      simp only [u4, u3, Data.set_regs,
        Function.update_of_ne (by decide : (11 : Fin 18) ≠ 9),
        Function.update_of_ne (by decide : (11 : Fin 18) ≠ 12), hu2_lo 11 (by decide)]
    have hu4_10 : u4.regs 10 = u.regs 10 := by
      simp only [u4, u3, Data.set_regs,
        Function.update_of_ne (by decide : (10 : Fin 18) ≠ 9),
        Function.update_of_ne (by decide : (10 : Fin 18) ≠ 12), hu2_lo 10 (by decide)]
    refine ⟨u4, hbr, (hu4_lo 0 (by decide)).trans hu0, (hu4_lo 1 (by decide)).trans hu1,
      (hu4_lo 3 (by decide)).trans hu3, (hu4_lo 4 (by decide)).trans hu4,
      (hu4_lo 5 (by decide)).trans hu5, (hu4_lo 6 (by decide)).trans hu6,
      (hu4_lo 7 (by decide)).trans hu7, (hu4_lo 8 (by decide)).trans hu8,
      by simp only [u4, Data.set_regs, Function.update_self],
      humem, hu4_11 ▸ hu11le, ?_, ?_, hu4_10 ▸ hu10lt⟩
    · rw [hu4_11, hu11iff]
      constructor
      · rintro ⟨hEa, hdisj⟩
        refine ⟨fun k hk hMk => hEa k
            (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) fun h => hMbit (h ▸ hMk)) hMk,
          fun k₁ hk₁ k₂ hk₂ hne hM1 hM2 => hdisj k₁
            (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk₁) fun h => hMbit (h ▸ hM1)) k₂
            (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk₂) fun h => hMbit (h ▸ hM2))
            hne hM1 hM2⟩
      · rintro ⟨hEa, hdisj⟩
        exact ⟨fun k hk => hEa k (by omega),
          fun k₁ hk₁ k₂ hk₂ => hdisj k₁ (by omega) k₂ (by omega)⟩
    · intro h11 v
      rw [hu4_11] at h11; rw [hu4_10, hu10spec h11 v]
      constructor
      · rintro ⟨k, hk, hMk, hvk⟩; exact ⟨k, by omega, hMk, hvk⟩
      · rintro ⟨k, hk, hMk, hvk⟩
        exact ⟨k, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) fun h => hMbit (h ▸ hMk), hMk, hvk⟩

private theorem dpPhaseB_exec {n E w : ℕ} {yA : Data 18}
    (hn : 2 ≤ n) (hE : E < 2 ^ (n.choose 2)) (hw : n.choose 2 + 4 ≤ w)
    (hA0 : yA.regs 0 = n) (hA1 : yA.regs 1 = E) (hA3 : yA.regs 3 = n.choose 2)
    (hA4 : yA.regs 4 = 2 ^ n.choose 2) (hA5 : yA.regs 5 = n.choose 2 + 2 ^ n.choose 2)
    (hA6 : yA.regs 6 = 1) (hA7 : yA.regs 7 = 0)
    (hAmem : ∀ i j, i < j → j < n → yA.mem (pairIndex i j) = (1 <<< i) ||| (1 <<< j)) :
    ∃ yB : Data 18, ExecWithin w dpPhaseB yA yB ((14 * n.choose 2 + 12) * 3 ^ n.choose 2 + 5) ∧
      yB.regs 0 = n ∧ yB.regs 1 = E ∧ yB.regs 3 = n.choose 2 ∧
      yB.regs 4 = 2 ^ n.choose 2 ∧ yB.regs 5 = n.choose 2 + 2 ^ n.choose 2 ∧
      yB.regs 6 = 1 ∧ yB.regs 7 = 0 ∧
      ∀ K < 2 ^ n.choose 2,
        (yB.mem (n.choose 2 + K) = 1 ↔
          IsMatchingEdgeSet (denseGraphOfMask n E).toSimpleGraph (edgeSetOfMask n K)) ∧
        yB.mem (n.choose 2 + K) ≤ 1 := by
  set m := n.choose 2
  have h1_fits : Fits w 1 := dp_fits 1 hw (by omega)
  let G := (denseGraphOfMask n E).toSimpleGraph
  let InvB (M : ℕ) (d : Data 18) : Prop :=
    d.regs 0 = n ∧ d.regs 1 = E ∧ d.regs 3 = m ∧ d.regs 4 = 2 ^ m ∧ d.regs 5 = m + 2 ^ m ∧
      d.regs 6 = 1 ∧ d.regs 7 = 0 ∧
      (∀ i j, i < j → j < n → d.mem (pairIndex i j) = (1 <<< i) ||| (1 <<< j)) ∧
      ∀ K < M, (d.mem (m + K) = 1 ↔ IsMatchingEdgeSet G (edgeSetOfMask n K)) ∧ d.mem (m + K) ≤ 1
  have hInvB0 : InvB 0 (yA.set 8 0) := by
    have hlo : ∀ k : Fin 18, k.val < 8 → (yA.set 8 0).regs k = yA.regs k := fun k hk => by
      simp only [Data.set_regs, Function.update_of_ne (fin18_ne hk 8 (by decide))]
    exact ⟨(hlo 0 (by decide)).trans hA0, (hlo 1 (by decide)).trans hA1,
      (hlo 3 (by decide)).trans hA3, (hlo 4 (by decide)).trans hA4,
      (hlo 5 (by decide)).trans hA5, (hlo 6 (by decide)).trans hA6,
      (hlo 7 (by decide)).trans hA7, hAmem, fun _ hK => (Nat.not_lt_zero _ hK).elim⟩
  obtain ⟨yB, hyB, hIB_end, _⟩ := ExecWithin.loop_count (w := w) (N := 2 ^ m) (T := 14 * m + 8)
    (index := 8) (limit := 4) (body := dpPhaseB_outer) (x := yA.set 8 0) InvB
    (fun d hd => hd.2.2.2.1)
    (fun d hd hMlt => by
      obtain ⟨hd0, hd1, hd3, hd4, hd5, hd6, hd7, hdvm, hdmat⟩ := hd
      set M := d.regs 8
      have hM_lt : M < 2 ^ m := hMlt
      let InnerB (idx : ℕ) (u : Data 18) : Prop :=
        u.regs 0 = n ∧ u.regs 1 = E ∧ u.regs 3 = m ∧ u.regs 4 = 2 ^ m ∧ u.regs 5 = m + 2 ^ m ∧
          u.regs 6 = 1 ∧ u.regs 7 = 0 ∧ u.regs 8 = M ∧ u.mem = d.mem ∧ u.regs 11 ≤ 1 ∧
          (u.regs 11 = 1 ↔
            (∀ k < idx, (M >>> k) % 2 = 1 → (E >>> k) % 2 = 1) ∧
            ∀ k₁ < idx, ∀ k₂ < idx, k₁ ≠ k₂ → (M >>> k₁) % 2 = 1 → (M >>> k₂) % 2 = 1 →
              (d.mem k₁ &&& d.mem k₂) = 0) ∧
          (u.regs 11 = 1 → ∀ v : ℕ, (u.regs 10).testBit v = true ↔
            ∃ k < idx, (M >>> k) % 2 = 1 ∧ (d.mem k).testBit v = true) ∧
          u.regs 10 < 2 ^ n
      let d1 := d.set 10 0; let d2 := d1.set 11 1; let d3 := d2.set 9 0
      have hd3_lo : ∀ k : Fin 18, k.val < 9 → d3.regs k = d.regs k := fun k hk => by
        simp only [d3, d2, d1, Data.set_regs,
          Function.update_of_ne (fin18_ne hk 9 (by decide)),
          Function.update_of_ne (fin18_ne hk 11 (by decide)),
          Function.update_of_ne (fin18_ne hk 10 (by decide))]
      have hIB0 : InnerB 0 d3 :=
        ⟨(hd3_lo 0 (by decide)).trans hd0, (hd3_lo 1 (by decide)).trans hd1,
          (hd3_lo 3 (by decide)).trans hd3, (hd3_lo 4 (by decide)).trans hd4,
          (hd3_lo 5 (by decide)).trans hd5, (hd3_lo 6 (by decide)).trans hd6,
          (hd3_lo 7 (by decide)).trans hd7, hd3_lo 8 (by decide), rfl,
          by simp only [d3, d2, Data.set_regs,
            Function.update_of_ne (by decide : (11 : Fin 18) ≠ 9), Function.update_self]
             exact le_rfl,
          by simp only [d3, d2, Data.set_regs,
            Function.update_of_ne (by decide : (11 : Fin 18) ≠ 9), Function.update_self,
            true_iff]; exact ⟨fun _ h => by omega, fun _ h => by omega⟩,
          by intro _ v; simp only [d3, d2, d1, Data.set_regs,
            Function.update_of_ne (by decide : (10 : Fin 18) ≠ 9),
            Function.update_of_ne (by decide : (10 : Fin 18) ≠ 11), Function.update_self,
            Nat.zero_testBit, Bool.false_eq_true, false_iff, not_exists, not_and]
             intro _ h; omega,
          by simp only [d3, d2, d1, Data.set_regs,
            Function.update_of_ne (by decide : (10 : Fin 18) ≠ 9),
            Function.update_of_ne (by decide : (10 : Fin 18) ≠ 11), Function.update_self]
             exact Nat.two_pow_pos _⟩
      obtain ⟨d4, hd4_ex, hIB_end_i, _⟩ := ExecWithin.loop_count (w := w) (N := m) (T := 12)
        (index := 9) (limit := 3) (x := d3) InnerB (fun u hu => hu.2.2.1)
        (fun u hu hik => by
          obtain ⟨hu0, hu1, hu3, hu4, hu5, hu6, hu7, hu8, humem, hu11le, hu11iff, hu10spec,
            hu10lt⟩ := hu
          obtain ⟨u_end, hex, h0', h1', h3', h4', h5', h6', h7', h8', h9', hmem', h11le',
            h11iff', h10spec', h10lt'⟩ :=
            dpPhaseB_idxBody_exec hn hE hw hM_lt hik hdvm hu0 hu1 hu3 hu4 hu5 hu6 hu7 hu8 rfl
              humem hu11le hu11iff hu10spec hu10lt
          exact ⟨u_end, hex, ⟨h0', h1', h3', h4', h5', h6', h7', h8', hmem', h11le', h11iff',
            h10spec', h10lt'⟩, h9'⟩)
        (by simp only [d3, Data.set_regs, Function.update_self]; exact Nat.zero_le _)
        (by simp only [d3, Data.set_regs, Function.update_self]; exact hIB0)
      obtain ⟨h40, h41, h43, h44, h45, h46, h47, h48, h4mem, h411le, h411iff, _, _⟩ := hIB_end_i
      have hmatch_iff : d4.regs 11 = 1 ↔ IsMatchingEdgeSet G (edgeSetOfMask n M) :=
        h411iff.trans (isMatchingEdgeSet_iff_bitTests hdvm)
      let d5 := d4.set 13 (m + M)
      let d6 := d5.write (m + M) (d4.regs 11)
      let d7 := d6.set 8 (M + 1)
      have he_tail : ExecWithin (B := .standard) w
          (ram[ r13 ← r3 + r8; *r13 ← r11;
            r8 ← r8 + r6 ]) d4 d7 3 := by
        have e1 := exec_bin (w := w) (x := d4) (f := .add) (d := 13) (i := 3) (j := 8)
          (by rw [h43, h48]; rfl) (dp_fits (m + M) hw (by rw [pow_succ]; omega))
        have e2 := exec_store (w := w) (x := d5) (a := 13) (s := 11)
          (by simp only [d5, Data.set_regs, Function.update_self]; rfl)
          (by simp only [d5, Data.set_regs,
            Function.update_of_ne (by decide : (11 : Fin 18) ≠ 13)]; rfl)
        have e3 := exec_bin (w := w) (x := d6) (f := .add) (d := 8) (i := 8) (j := 6)
          (by simp only [d6, d5, Data.write_regs, Data.set_regs,
            Function.update_of_ne (by decide : (8 : Fin 18) ≠ 13),
            Function.update_of_ne (by decide : (6 : Fin 18) ≠ 13), h48, h46]; rfl)
          (dp_fits (M + 1) hw (by rw [pow_succ]; omega))
        exact e1.seq (e2.seq e3)
      have hbody : ExecWithin w dpPhaseB_outer d d7 (14 * m + 8) :=
        (((ExecWithin.const (d := 10) (fits_zero w)).seq
          ((ExecWithin.const (d := 11) h1_fits).seq
            (ExecWithin.const (d := 9) (fits_zero w)))).seq (hd4_ex.seq he_tail)).mono (by
          simp only [d3, Data.set_regs, Function.update_self, Nat.sub_zero]; omega)
      have hd7_lo : ∀ k : Fin 18, k.val < 8 → d7.regs k = d4.regs k := fun k hk => by
        simp only [d7, d6, d5, Data.write_regs, Data.set_regs,
          Function.update_of_ne (fin18_ne hk 8 (by decide)),
          Function.update_of_ne (fin18_ne hk 13 (by decide))]
      refine ⟨d7, hbody, ⟨(hd7_lo 0 (by decide)).trans h40, (hd7_lo 1 (by decide)).trans h41,
        (hd7_lo 3 (by decide)).trans h43, (hd7_lo 4 (by decide)).trans h44,
        (hd7_lo 5 (by decide)).trans h45, (hd7_lo 6 (by decide)).trans h46,
        (hd7_lo 7 (by decide)).trans h47,
        fun i j hij hjn => by
          have hne : pairIndex i j ≠ m + M :=
            ne_of_lt (Nat.lt_of_lt_of_le (pairIndex_lt hij hjn) (Nat.le_add_right m M))
          simp only [d7, d6, d5, Data.set_mem, Data.write_mem, Function.update_of_ne hne, h4mem]
          exact hdvm i j hij hjn,
        fun K hK => by
          by_cases hKM : K = M
          · subst hKM
            simp only [d7, d6, Data.set_mem, Data.write_mem, Function.update_self]
            exact ⟨hmatch_iff, h411le⟩
          · have hne : m + K ≠ m + M := by omega
            simp only [d7, d6, d5, Data.set_mem, Data.write_mem, Function.update_of_ne hne, h4mem]
            exact hdmat K (by omega)⟩, by simp only [d7, Data.set_regs, Function.update_self]⟩)
    (by simp only [Data.set_regs, Function.update_self]; exact Nat.zero_le _)
    (by simp only [Data.set_regs, Function.update_self]; exact hInvB0)
  obtain ⟨hB0, hB1, hB3, hB4, hB5, hB6, hB7, _, hBmat⟩ := hIB_end
  have hB_time : 1 + ((2 ^ m - (yA.set 8 0).regs 8) * (14 * m + 8 + 2) + 2) ≤
      (14 * m + 12) * 3 ^ m + 5 := by
    simp only [Data.set_regs, Function.update_self, Nat.sub_zero]
    have hmul : 2 ^ m * (14 * m + 10) ≤ 3 ^ m * (14 * m + 10) :=
      Nat.mul_le_mul_right (14 * m + 10) (Nat.pow_le_pow_left (by omega) m)
    have hle2 : 3 ^ m * (14 * m + 10) ≤ 3 ^ m * (14 * m + 12) :=
      Nat.mul_le_mul_left (3 ^ m) (by omega)
    rw [mul_comm (14 * m + 12)]; linarith only [hmul, hle2]
  have hphaseB : ExecWithin w dpPhaseB yA yB ((14 * m + 12) * 3 ^ m + 5) :=
    ((ExecWithin.const (d := 8) (fits_zero w)).seq hyB).mono hB_time
  exact ⟨yB, hphaseB, hB0, hB1, hB3, hB4, hB5, hB6, hB7, hBmat⟩

private theorem mem_nonemptyMatchings_iff {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S M : Finset (Sym2 V)} :
    M ∈ nonemptyMatchings G S ↔ M ⊆ S ∧ M.Nonempty ∧ IsMatchingEdgeSet G M :=
  mem_nonemptyMatchings

private theorem xor_add_eq_of_and_eq : ∀ {a b : ℕ}, b &&& a = b → (a ^^^ b) + b = a := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b hba
    by_cases ha : a = 0
    · subst ha; rw [Nat.and_zero] at hba; subst hba; rfl
    · have hmod : b % 2 ≤ a % 2 := by
        have h0 := congrArg (fun x => x.testBit 0) hba
        rw [Nat.testBit_and, Nat.testBit_zero, Nat.testBit_zero] at h0
        rcases Nat.mod_two_eq_zero_or_one a with ha0 | ha0 <;>
          rcases Nat.mod_two_eq_zero_or_one b with hb0 | hb0 <;> simp_all
      have hdiv : (b / 2) &&& (a / 2) = b / 2 := by
        apply Nat.eq_of_testBit_eq; intro k
        have hk := congrArg (fun x => x.testBit (k + 1)) hba
        rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ] at hk
        rw [Nat.testBit_and]; exact hk
      have hih := ih (a / 2) (by omega) hdiv
      have hxor_div : (a ^^^ b) / 2 = (a / 2) ^^^ (b / 2) := by
        apply Nat.eq_of_testBit_eq; intro k
        rw [Nat.testBit_xor, ← Nat.testBit_succ, Nat.testBit_xor, Nat.testBit_succ,
          Nat.testBit_succ]
      have hxor_mod : (a ^^^ b) % 2 = a % 2 - b % 2 := by
        have h0 : (a ^^^ b).testBit 0 = ((a.testBit 0) ^^ (b.testBit 0)) := Nat.testBit_xor a b 0
        rw [Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero] at h0
        rcases Nat.mod_two_eq_zero_or_one a with ha0 | ha0 <;>
          rcases Nat.mod_two_eq_zero_or_one b with hb0 | hb0 <;> simp_all
      have := Nat.div_add_mod a 2
      have := Nat.div_add_mod b 2
      have := Nat.div_add_mod (a ^^^ b) 2
      omega

private theorem dpPhaseC_subBody_exec {n E w S sub : ℕ} {d u : Data 18}
    (hw : n.choose 2 + 4 ≤ w)
    (hS_lt : S < 2 ^ (n.choose 2)) (hSE : S &&& E = S)
    (hSG : edgeSetOfMask n S ⊆ (denseGraphOfMask n E).toSimpleGraph.edgeFinset)
    (hSne : (edgeSetOfMask n S).Nonempty)
    (hsub_pos : 0 < sub) (hu9le : sub ≤ S) (hu9S : sub &&& S = sub)
    (hdmat : ∀ K < 2 ^ n.choose 2,
      (d.mem (n.choose 2 + K) = 1 ↔
        IsMatchingEdgeSet (denseGraphOfMask n E).toSimpleGraph (edgeSetOfMask n K)) ∧
      d.mem (n.choose 2 + K) ≤ 1)
    (hddp : ∀ S' < S, S' &&& E = S' →
      d.mem (n.choose 2 + 2 ^ n.choose 2 + S') =
        matchingCoverDP (denseGraphOfMask n E).toSimpleGraph (edgeSetOfMask n S'))
    (hu0 : u.regs 0 = n) (hu1 : u.regs 1 = E) (hu3 : u.regs 3 = n.choose 2)
    (hu4 : u.regs 4 = 2 ^ n.choose 2) (hu5 : u.regs 5 = n.choose 2 + 2 ^ n.choose 2)
    (hu6 : u.regs 6 = 1) (hu7 : u.regs 7 = 0) (hu8 : u.regs 8 = S) (hu9 : u.regs 9 = sub)
    (humem : u.mem = d.mem)
    (hubest_ge : matchingCoverDP (denseGraphOfMask n E).toSimpleGraph (edgeSetOfMask n S) ≤
      u.regs 10)
    (hubest_le : ∀ T, T &&& S = T → sub < T → T ≤ S →
      IsMatchingEdgeSet (denseGraphOfMask n E).toSimpleGraph (edgeSetOfMask n T) →
      u.regs 10 ≤
        matchingCoverDP (denseGraphOfMask n E).toSimpleGraph (edgeSetOfMask n (S ^^^ T)) + 1) :
    ∃ u_end : Data 18, ExecWithin w dpPhaseC_subBody u u_end 12 ∧
      u_end.regs 0 = n ∧ u_end.regs 1 = E ∧ u_end.regs 3 = n.choose 2 ∧
      u_end.regs 4 = 2 ^ n.choose 2 ∧ u_end.regs 5 = n.choose 2 + 2 ^ n.choose 2 ∧
      u_end.regs 6 = 1 ∧ u_end.regs 7 = 0 ∧ u_end.regs 8 = S ∧
      u_end.regs 9 = (sub - 1) &&& S ∧ u_end.mem = d.mem ∧
      matchingCoverDP (denseGraphOfMask n E).toSimpleGraph (edgeSetOfMask n S) ≤ u_end.regs 10 ∧
      ∀ T, T &&& S = T → (sub - 1) &&& S < T → T ≤ S →
        IsMatchingEdgeSet (denseGraphOfMask n E).toSimpleGraph (edgeSetOfMask n T) →
        u_end.regs 10 ≤
          matchingCoverDP (denseGraphOfMask n E).toSimpleGraph (edgeSetOfMask n (S ^^^ T)) + 1 := by
  set m := n.choose 2
  have hsub_lt_pow : sub < 2 ^ m := lt_of_le_of_lt hu9le hS_lt
  let u1 := u.set 13 (m + sub)
  let u2 := u1.set 14 (d.mem (m + sub))
  have he12 : ExecWithin (B := .standard) w
      (ram[ r13 ← r3 + r9; r14 ← *r13 ])
      u u2 2 := by
    have e1' := exec_bin (w := w) (x := u) (f := .add) (d := 13) (i := 3) (j := 9)
      (by rw [hu3, hu9]; rfl) (dp_fits (m + sub) hw (by rw [pow_succ]; omega))
    have e2' := exec_load (w := w) (x := u1) (d := 14) (a := 13)
      (by simp only [u1, Data.set_regs, Data.set_mem, Function.update_self, humem]; rfl)
    exact e1'.seq e2'
  have hu2_lo : ∀ k : Fin 18, k.val < 13 → u2.regs k = u.regs k := fun k hk => by
    simp only [u2, u1, Data.set_regs,
      Function.update_of_ne (fin18_ne hk 14 (by decide)),
      Function.update_of_ne (fin18_ne hk 13 (by decide))]
  have htail_exec : ∀ (u_mid : Data 18),
      u_mid.regs 6 = 1 → u_mid.regs 8 = S → u_mid.regs 9 = sub →
      ∃ u_end : Data 18,
        ExecWithin (B := .standard) w
          (ram[ r9 ← r9 - r6;
            r9 ← r9 &&& r8 ]) u_mid u_end 2 ∧
        u_end.regs 9 = (sub - 1) &&& S ∧
        (∀ k : Fin 18, k ≠ 9 → u_end.regs k = u_mid.regs k) ∧
        u_end.mem = u_mid.mem := by
    intro um hm6 hm8 hm9
    let v1 := um.set 9 (sub - 1)
    let v2 := v1.set 9 ((sub - 1) &&& S)
    have eA := exec_bin (w := w) (x := um) (f := .sub) (d := 9) (i := 9) (j := 6)
      (by rw [hm9, hm6]; rfl) (dp_fits (sub - 1) hw (by rw [pow_succ]; omega))
    have eB := exec_bin (w := w) (x := v1) (f := .and) (d := 9) (i := 9) (j := 8)
      (by simp only [v1, Data.set_regs, Function.update_self,
        Function.update_of_ne (by decide : (8 : Fin 18) ≠ 9), hm8]; rfl)
      (dp_fits ((sub - 1) &&& S) hw (by
        have := Nat.and_le_right (n := sub - 1) (m := S); rw [pow_succ]; omega))
    exact ⟨v2, eA.seq eB, by simp only [v2, Data.set_regs, Function.update_self],
      fun k hk => by simp only [v2, v1, Data.set_regs, Function.update_of_ne hk], rfl⟩
  have hrem_lt_S : S ^^^ sub < S := by
    have := xor_add_eq_of_and_eq hu9S; omega
  have hrem_sub_E : (S ^^^ sub) &&& E = S ^^^ sub := by
    apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_and, Nat.testBit_xor]
    have h1 := congrArg (fun x => x.testBit k) hSE
    have h2 := congrArg (fun x => x.testBit k) hu9S
    rw [Nat.testBit_and] at h1 h2
    cases hS' : S.testBit k <;> cases hsb' : sub.testBit k <;>
      cases hE' : E.testBit k <;> simp_all
  by_cases hmat_sub : d.mem (m + sub) = 1
  · have hc2 : (Cond.eq 14 6).Holds u2 := by
      simp only [Cond.Holds, u2, Data.set_regs, Function.update_self, hu2_lo 6 (by decide), hu6]
      exact hmat_sub
    have hM_match : IsMatchingEdgeSet (denseGraphOfMask n E).toSimpleGraph
        (edgeSetOfMask n sub) :=
      (hdmat sub hsub_lt_pow).1.mp hmat_sub
    have hdp_rem : d.mem (m + 2 ^ m + (S ^^^ sub)) =
        matchingCoverDP (denseGraphOfMask n E).toSimpleGraph (edgeSetOfMask n (S ^^^ sub)) :=
      hddp (S ^^^ sub) hrem_lt_S hrem_sub_E
    have hcand_le : matchingCoverDP (denseGraphOfMask n E).toSimpleGraph (edgeSetOfMask n S) ≤
        matchingCoverDP (denseGraphOfMask n E).toSimpleGraph (edgeSetOfMask n (S ^^^ sub)) + 1 := by
      rw [matchingCoverDP_eq_succ_inf' (denseGraphOfMask n E).toSimpleGraph hSG hSne]
      have hmem_nm : (edgeSetOfMask n sub :
            Finset (Sym2 (Fin (denseGraphOfMask n E).numVertices))) ∈
          nonemptyMatchings (denseGraphOfMask n E).toSimpleGraph (edgeSetOfMask n S) :=
        (mem_nonemptyMatchings_iff (G := (denseGraphOfMask n E).toSimpleGraph)).mpr
          ⟨(edgeSetOfMask_subset_iff hsub_lt_pow).mpr hu9S,
            (edgeSetOfMask_nonempty_iff hsub_lt_pow).mpr hsub_pos, hM_match⟩
      have hinf := Finset.inf'_le
        (f := fun M => matchingCoverDP (denseGraphOfMask n E).toSimpleGraph (edgeSetOfMask n S \ M))
        hmem_nm
      have hsd : matchingCoverDP (denseGraphOfMask n E).toSimpleGraph
          (edgeSetOfMask n S \ edgeSetOfMask n sub) =
        matchingCoverDP (denseGraphOfMask n E).toSimpleGraph (edgeSetOfMask n (S ^^^ sub)) :=
        congrArg _ (edgeSetOfMask_sdiff hu9S).symm
      omega
    have hcand_fits : Fits w (matchingCoverDP (denseGraphOfMask n E).toSimpleGraph
        (edgeSetOfMask n (S ^^^ sub)) + 1) := by
      have hsub_rem : edgeSetOfMask n (S ^^^ sub) ⊆
          (denseGraphOfMask n E).toSimpleGraph.edgeFinset := by
        rw [← edgeSetOfMask_eq_edgeFinset]
        exact (edgeSetOfMask_subset_iff (lt_trans hrem_lt_S hS_lt)).mpr hrem_sub_E
      have hle_m : matchingCoverDP (denseGraphOfMask n E).toSimpleGraph
          (edgeSetOfMask n (S ^^^ sub)) ≤ m := matchingCoverDP_edgeSetOfMask_le hsub_rem
      exact dp_fits _ hw (by omega)
    let u3 := u2.set 11 (S ^^^ sub)
    let u4 := u3.set 13 (m + 2 ^ m + (S ^^^ sub))
    let u5 := u4.set 12 (matchingCoverDP (denseGraphOfMask n E).toSimpleGraph
      (edgeSetOfMask n (S ^^^ sub)))
    let u6 := u5.set 12 (matchingCoverDP (denseGraphOfMask n E).toSimpleGraph
      (edgeSetOfMask n (S ^^^ sub)) + 1)
    have he36 : ExecWithin (B := .standard) w
        (ram[ r11 ← r8 ^^^ r9;
          r13 ← r5 + r11;
          r12 ← *r13;
          r12 ← r12 + r6 ]) u2 u6 4 := by
      have e3 := exec_bin (w := w) (x := u2) (f := .xor) (d := 11) (i := 8) (j := 9)
        (by rw [hu2_lo 8 (by decide), hu2_lo 9 (by decide), hu8, hu9]; rfl)
        (dp_fits (S ^^^ sub) hw (by rw [pow_succ]; omega))
      have e4 := exec_bin (w := w) (x := u3) (f := .add) (d := 13) (i := 5) (j := 11)
        (by simp only [u3, Data.set_regs, Function.update_self,
          Function.update_of_ne (by decide : (5 : Fin 18) ≠ 11), hu2_lo 5 (by decide), hu5]; rfl)
        (dp_fits (m + 2 ^ m + (S ^^^ sub)) hw (by rw [pow_succ]; omega))
      have e5 := exec_load (w := w) (x := u4) (d := 12) (a := 13)
        (by simp only [u4, u3, u2, u1, Data.set_regs, Data.set_mem, Function.update_self, humem,
          hdp_rem]; rfl)
      have e6 := exec_bin (w := w) (x := u5) (f := .add) (d := 12) (i := 12) (j := 6)
        (by simp only [u5, u4, u3, Data.set_regs, Function.update_self,
          Function.update_of_ne (by decide : (6 : Fin 18) ≠ 12),
          Function.update_of_ne (by decide : (6 : Fin 18) ≠ 13),
          Function.update_of_ne (by decide : (6 : Fin 18) ≠ 11), hu2_lo 6 (by decide), hu6]; rfl)
        hcand_fits
      exact (e3.seq (e4.seq (e5.seq e6))).mono (by omega)
    have hu6_lo : ∀ k : Fin 18, k.val < 11 → u6.regs k = u.regs k := fun k hk => by
      simp only [u6, u5, u4, u3, Data.set_regs,
        Function.update_of_ne (fin18_ne hk 12 (by decide)),
        Function.update_of_ne (fin18_ne hk 13 (by decide)),
        Function.update_of_ne (fin18_ne hk 11 (by decide)), hu2_lo k (by omega)]
    let newBest := min (u.regs 10)
      (matchingCoverDP (denseGraphOfMask n E).toSimpleGraph (edgeSetOfMask n (S ^^^ sub)) + 1)
    let u7 := if matchingCoverDP (denseGraphOfMask n E).toSimpleGraph
        (edgeSetOfMask n (S ^^^ sub)) + 1 < u.regs 10
      then u6.set 10 (matchingCoverDP (denseGraphOfMask n E).toSimpleGraph
        (edgeSetOfMask n (S ^^^ sub)) + 1) else u6.set 12 0
    have he7 : ExecWithin (B := .standard) w
        (.branch (.lt 12 10) (.op (.copy 10 12)) (.op (.const 12 0))) u6 u7 3 := by
      have hu6_12 : u6.regs 12 = matchingCoverDP (denseGraphOfMask n E).toSimpleGraph
          (edgeSetOfMask n (S ^^^ sub)) + 1 := by
        simp only [u6, Data.set_regs, Function.update_self]
      by_cases hlt_b : matchingCoverDP (denseGraphOfMask n E).toSimpleGraph
          (edgeSetOfMask n (S ^^^ sub)) + 1 < u.regs 10
      · have hc3 : (Cond.lt 12 10).Holds u6 := by
          simp only [Cond.Holds, hu6_12, hu6_lo 10 (by decide)]; exact hlt_b
        simpa only [u7, hlt_b, ↓reduceIte, hu6_12] using
          (ExecWithin.branch_pos hc3 (ExecWithin.copy (B := .standard) (w := w) (x := u6)
            (d := 10) (s := 12))).mono (by omega : 1 + 1 ≤ 3)
      · have hc3 : ¬(Cond.lt 12 10).Holds u6 := by
          simp only [Cond.Holds, hu6_12, hu6_lo 10 (by decide)]; exact hlt_b
        simpa only [u7, hlt_b, ↓reduceIte] using
          (ExecWithin.branch_neg hc3
            (ExecWithin.const (B := .standard) (fits_zero w))).mono (by omega : 1 + 2 ≤ 3)
    have hu7_lo : ∀ k : Fin 18, k.val < 10 → u7.regs k = u.regs k := fun k hk => by
      dsimp only [u7]; split_ifs <;>
        simp only [Data.set_regs,
          Function.update_of_ne (fin18_ne hk 10 (by decide)),
          Function.update_of_ne (fin18_ne hk 12 (by decide)), hu6_lo k (by omega)]
    have hu7_mem : u7.mem = d.mem := by
      dsimp only [u7]; split_ifs <;> simp only [Data.set_mem, u6, u5, u4, u3, u2, u1, humem]
    obtain ⟨u8, hu8_ex, hu8_9, hu8_other, hu8_mem⟩ :=
      htail_exec u7 ((hu7_lo 6 (by decide)).trans hu6) ((hu7_lo 8 (by decide)).trans hu8)
        ((hu7_lo 9 (by decide)).trans hu9)
    have hu8_10 : u8.regs 10 = newBest := by
      rw [hu8_other 10 (by decide)]; dsimp only [u7, newBest]
      split_ifs with hlt_b
      · simp only [Data.set_regs, Function.update_self, Nat.min_eq_right (le_of_lt hlt_b)]
      · simp only [Data.set_regs, Function.update_of_ne (by decide : (10 : Fin 18) ≠ 12),
          hu6_lo 10 (by decide), Nat.min_eq_left (Nat.le_of_not_lt hlt_b)]
    have hu8_lo : ∀ k : Fin 18, k.val < 9 → u8.regs k = u.regs k := fun k hk =>
      (hu8_other k (fin18_ne hk 9 (by decide))).trans (hu7_lo k (by omega))
    refine ⟨u8, (he12.seq ((ExecWithin.branch_pos hc2 (he36.seq he7)).seq hu8_ex)).mono (by omega),
      (hu8_lo 0 (by decide)).trans hu0, (hu8_lo 1 (by decide)).trans hu1,
      (hu8_lo 3 (by decide)).trans hu3, (hu8_lo 4 (by decide)).trans hu4,
      (hu8_lo 5 (by decide)).trans hu5, (hu8_lo 6 (by decide)).trans hu6,
      (hu8_lo 7 (by decide)).trans hu7, (hu8_lo 8 (by decide)).trans hu8,
      hu8_9, hu8_mem.trans hu7_mem, hu8_10 ▸ le_min hubest_ge hcand_le,
      fun T hTS hTgt hTle hTmat => by
        rw [hu8_10]
        by_cases hTsub : T < sub
        · exact (min_le_left _ _).trans (hubest_le T hTS
            (by have := submask_next_spec hsub_pos hu9S hTS hTsub; omega) hTle hTmat)
        · by_cases hTeq : T = sub
          · subst hTeq; exact min_le_right _ _
          · exact (min_le_left _ _).trans (hubest_le T hTS (by omega) hTle hTmat)⟩
  · have hc2 : ¬(Cond.eq 14 6).Holds u2 := by
      simp only [Cond.Holds, u2, Data.set_regs, Function.update_self, hu2_lo 6 (by decide), hu6]
      exact hmat_sub
    have hnot_mat : ¬IsMatchingEdgeSet (denseGraphOfMask n E).toSimpleGraph
        (edgeSetOfMask n sub) := fun hm =>
      hmat_sub ((hdmat sub hsub_lt_pow).1.mpr hm)
    let u3 := u2.set 12 0
    have hu3_lo : ∀ k : Fin 18, k.val < 12 → u3.regs k = u.regs k := fun k hk => by
      simp only [u3, Data.set_regs,
        Function.update_of_ne (fin18_ne hk 12 (by decide)), hu2_lo k (by omega)]
    obtain ⟨u4, hu4_ex, hu4_9, hu4_other, hu4_mem⟩ :=
      htail_exec u3 ((hu3_lo 6 (by decide)).trans hu6) ((hu3_lo 8 (by decide)).trans hu8)
        ((hu3_lo 9 (by decide)).trans hu9)
    have hu4_lo : ∀ k : Fin 18, k.val < 9 → u4.regs k = u.regs k := fun k hk =>
      (hu4_other k (fin18_ne hk 9 (by decide))).trans (hu3_lo k (by omega))
    have hu4_10 : u4.regs 10 = u.regs 10 :=
      (hu4_other 10 (by decide)).trans (hu3_lo 10 (by decide))
    refine ⟨u4, (he12.seq ((ExecWithin.branch_neg hc2
      (ExecWithin.const (fits_zero w))).seq hu4_ex)).mono (by omega),
      (hu4_lo 0 (by decide)).trans hu0, (hu4_lo 1 (by decide)).trans hu1,
      (hu4_lo 3 (by decide)).trans hu3, (hu4_lo 4 (by decide)).trans hu4,
      (hu4_lo 5 (by decide)).trans hu5, (hu4_lo 6 (by decide)).trans hu6,
      (hu4_lo 7 (by decide)).trans hu7, (hu4_lo 8 (by decide)).trans hu8,
      hu4_9, by rw [hu4_mem]; exact humem, hu4_10 ▸ hubest_ge,
      fun T hTS hTgt hTle hTmat => by
        rw [hu4_10]
        by_cases hTsub : T < sub
        · exact hubest_le T hTS
            (by have := submask_next_spec hsub_pos hu9S hTS hTsub; omega) hTle hTmat
        · by_cases hTeq : T = sub
          · subst hTeq; exact (hnot_mat hTmat).elim
          · exact hubest_le T hTS (by omega) hTle hTmat⟩

private theorem dpPhaseC_exec {n E w : ℕ} {yB : Data 18}
    (hE : E < 2 ^ (n.choose 2)) (hw : n.choose 2 + 4 ≤ w)
    (hB0 : yB.regs 0 = n) (hB1 : yB.regs 1 = E) (hB3 : yB.regs 3 = n.choose 2)
    (hB4 : yB.regs 4 = 2 ^ n.choose 2) (hB5 : yB.regs 5 = n.choose 2 + 2 ^ n.choose 2)
    (hB6 : yB.regs 6 = 1) (hB7 : yB.regs 7 = 0)
    (hBmat : ∀ K < 2 ^ n.choose 2,
      (yB.mem (n.choose 2 + K) = 1 ↔
        IsMatchingEdgeSet (denseGraphOfMask n E).toSimpleGraph (edgeSetOfMask n K)) ∧
      yB.mem (n.choose 2 + K) ≤ 1) :
    ∃ y2 : Data 18, ExecWithin w dpPhaseC yB y2 (29 * 3 ^ n.choose 2 + 15) ∧
      y2.regs 2 = matchingCoverDP (denseGraphOfMask n E).toSimpleGraph
        (denseGraphOfMask n E).toSimpleGraph.edgeFinset := by
  set m := n.choose 2
  have h1_fits : Fits w 1 := dp_fits 1 hw (by omega)
  let dC0 := yB.write (m + 2 ^ m) 0
  let dC1 := dC0.set 8 1
  let InvC (d : Data 18) : Prop :=
    d.regs 0 = n ∧ d.regs 1 = E ∧ d.regs 3 = m ∧ d.regs 4 = 2 ^ m ∧ d.regs 5 = m + 2 ^ m ∧
      d.regs 6 = 1 ∧ d.regs 7 = 0 ∧ 1 ≤ d.regs 8 ∧ d.regs 8 ≤ 2 ^ m ∧
      (∀ K < 2 ^ m, (d.mem (m + K) = 1 ↔
        IsMatchingEdgeSet (denseGraphOfMask n E).toSimpleGraph (edgeSetOfMask n K)) ∧
        d.mem (m + K) ≤ 1) ∧
      ∀ S < d.regs 8, S &&& E = S →
        d.mem (m + 2 ^ m + S) =
          matchingCoverDP (denseGraphOfMask n E).toSimpleGraph (edgeSetOfMask n S)
  let ΦC (d : Data 18) : ℕ :=
    ((Finset.range (2 ^ m)).filter (fun S => d.regs 8 ≤ S)).sum
      (fun S => 14 * submaskCount S S + 15)
  have hdC1_lo : ∀ k : Fin 18, k.val < 8 → dC1.regs k = yB.regs k := fun k hk => by
    simp only [dC1, dC0, Data.write_regs, Data.set_regs,
      Function.update_of_ne (fin18_ne hk 8 (by decide))]
  have hInvC0 : InvC dC1 := by
    refine ⟨(hdC1_lo 0 (by decide)).trans hB0, (hdC1_lo 1 (by decide)).trans hB1,
      (hdC1_lo 3 (by decide)).trans hB3, (hdC1_lo 4 (by decide)).trans hB4,
      (hdC1_lo 5 (by decide)).trans hB5, (hdC1_lo 6 (by decide)).trans hB6,
      (hdC1_lo 7 (by decide)).trans hB7,
      by simp only [dC1, Data.set_regs, Function.update_self]; exact le_rfl,
      by simp only [dC1, Data.set_regs, Function.update_self]; exact Nat.one_le_two_pow,
      fun K hK => by
        have hne : m + K ≠ m + 2 ^ m := by omega
        simp only [dC1, dC0, Data.set_mem, Data.write_mem, Function.update_of_ne hne]
        exact hBmat K hK,
      fun S hS _ => by
        simp only [dC1, Data.set_regs, Function.update_self] at hS
        have hS0 : S = 0 := by omega
        subst hS0
        simp only [dC1, dC0, Data.set_mem, Data.write_mem, Nat.add_zero, Function.update_self,
          edgeSetOfMask_empty]
        exact (matchingCoverDP_empty (denseGraphOfMask n E).toSimpleGraph).symm⟩
  obtain ⟨yC, hyC, hIC_end, hstopC⟩ := ExecWithin.loop_potential (w := w) (cond := .lt 8 4)
    (body := dpPhaseC_outer) InvC ΦC
    (fun d hd hcond => by
      obtain ⟨hd0, hd1, hd3, hd4, hd5, hd6, hd7, hd8_1, hd8_le, hdmat, hddp⟩ := hd
      set S := d.regs 8
      have hS_lt : S < 2 ^ m := by simp only [Cond.Holds, hd4] at hcond; exact hcond
      have hS_pos : 0 < S := by omega
      have hand_f : Fits w (S &&& E) :=
        Fits.of_le (dp_fits S hw (by rw [pow_succ]; omega)) Nat.and_le_left
      let d1 := d.set 12 (S &&& E)
      have he1 := exec_bin (w := w) (x := d) (f := .and) (d := 12) (i := 8) (j := 1)
        (by rw [hd1]; rfl) hand_f
      have hΦ_step : ΦC (d.set 8 (S + 1)) + (14 * submaskCount S S + 15) = ΦC d := by
        dsimp only [ΦC]; simp only [Data.set_regs, Function.update_self]
        have hpart : (Finset.range (2 ^ m)).filter (fun X => S ≤ X) =
            insert S ((Finset.range (2 ^ m)).filter (fun X => S + 1 ≤ X)) := by
          ext X; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_range]; omega
        rw [hpart, Finset.sum_insert (by simp)]
        omega
      by_cases hSE : S &&& E = S
      · have hSG : edgeSetOfMask n S ⊆ (denseGraphOfMask n E).toSimpleGraph.edgeFinset := by
          rw [← edgeSetOfMask_eq_edgeFinset]; exact (edgeSetOfMask_subset_iff hS_lt).mpr hSE
        have hSne : (edgeSetOfMask n S).Nonempty := (edgeSetOfMask_nonempty_iff hS_lt).mpr hS_pos
        have hc1 : (Cond.eq 12 8).Holds d1 := by
          simp only [Cond.Holds, d1, Data.set_regs, Function.update_self,
            Function.update_of_ne (by decide : (8 : Fin 18) ≠ 12)]; exact hSE
        let d2 := d1.set 10 m
        let d3 := d2.set 9 S
        let SubI (u : Data 18) : Prop :=
          u.regs 0 = n ∧ u.regs 1 = E ∧ u.regs 3 = m ∧ u.regs 4 = 2 ^ m ∧ u.regs 5 = m + 2 ^ m ∧
            u.regs 6 = 1 ∧ u.regs 7 = 0 ∧ u.regs 8 = S ∧ u.mem = d.mem ∧
            u.regs 9 ≤ S ∧ u.regs 9 &&& S = u.regs 9 ∧
            matchingCoverDP (denseGraphOfMask n E).toSimpleGraph (edgeSetOfMask n S) ≤ u.regs 10 ∧
            ∀ T, T &&& S = T → u.regs 9 < T → T ≤ S →
              IsMatchingEdgeSet (denseGraphOfMask n E).toSimpleGraph (edgeSetOfMask n T) →
              u.regs 10 ≤ matchingCoverDP (denseGraphOfMask n E).toSimpleGraph
                (edgeSetOfMask n (S ^^^ T)) + 1
        have hdp_le_m : matchingCoverDP (denseGraphOfMask n E).toSimpleGraph
            (edgeSetOfMask n S) ≤ m := matchingCoverDP_edgeSetOfMask_le hSG
        have hd3_lo : ∀ k : Fin 18, k.val < 9 → d3.regs k = d.regs k := fun k hk => by
          simp only [d3, d2, d1, Data.set_regs,
            Function.update_of_ne (fin18_ne hk 9 (by decide)),
            Function.update_of_ne (fin18_ne hk 10 (by decide)),
            Function.update_of_ne (fin18_ne hk 12 (by decide))]
        have hSubI0 : SubI d3 :=
          ⟨(hd3_lo 0 (by decide)).trans hd0, (hd3_lo 1 (by decide)).trans hd1,
            (hd3_lo 3 (by decide)).trans hd3, (hd3_lo 4 (by decide)).trans hd4,
            (hd3_lo 5 (by decide)).trans hd5, (hd3_lo 6 (by decide)).trans hd6,
            (hd3_lo 7 (by decide)).trans hd7, hd3_lo 8 (by decide), rfl,
            by simp only [d3, Data.set_regs, Function.update_self]; exact le_rfl,
            by simp only [d3, Data.set_regs, Function.update_self]; exact Nat.and_self S,
            by simp only [d3, d2, Data.set_regs,
              Function.update_of_ne (by decide : (10 : Fin 18) ≠ 9), Function.update_self]
               exact hdp_le_m,
            fun _ _ hgt hle => by
              simp only [d3, Data.set_regs, Function.update_self] at hgt; omega⟩
        obtain ⟨d4, hd4_ex, hSubI_end, hSub_stop⟩ := ExecWithin.loop_invariant (w := w)
          (cond := .lt 7 9) (body := dpPhaseC_subBody) SubI (fun u => submaskCount S (u.regs 9))
          (fun u hu hsub_cond => by
            obtain ⟨hu0, hu1, hu3, hu4, hu5, hu6, hu7, hu8, humem, hu9le, hu9S, hubest_ge,
              hubest_le⟩ := hu
            have hsub_pos : 0 < u.regs 9 := by
              simp only [Cond.Holds, hu7] at hsub_cond; exact hsub_cond
            have hstep_dec : submaskCount S ((u.regs 9 - 1) &&& S) < submaskCount S (u.regs 9) :=
              Nat.lt_of_succ_le (submaskCount_step hsub_pos hu9S)
            obtain ⟨u_end, hex, h0', h1', h3', h4', h5', h6', h7', h8', h9', hmem', hge',
              hle'⟩ :=
              dpPhaseC_subBody_exec hw hS_lt hSE hSG hSne hsub_pos hu9le hu9S hdmat hddp
                hu0 hu1 hu3 hu4 hu5 hu6 hu7 hu8 rfl humem hubest_ge hubest_le
            exact ⟨u_end, hex, ⟨h0', h1', h3', h4', h5', h6', h7', h8', hmem',
              h9' ▸ Nat.and_le_right,
              by rw [h9', Nat.and_assoc, Nat.and_self], hge',
              fun T hTS hTgt => hle' T hTS (h9' ▸ hTgt)⟩, h9' ▸ hstep_dec⟩) hSubI0
        obtain ⟨h40, h41, h43, h44, h45, h46, h47, h48, h4mem, _, _, h4ge, h4le⟩ := hSubI_end
        have h49 : d4.regs 9 = 0 := by simp only [Cond.Holds, h47] at hSub_stop; omega
        have hbest_eq : d4.regs 10 =
            matchingCoverDP (denseGraphOfMask n E).toSimpleGraph (edgeSetOfMask n S) := by
          apply le_antisymm _ h4ge
          rw [matchingCoverDP_eq_succ_inf' (denseGraphOfMask n E).toSimpleGraph hSG hSne]
          obtain ⟨M₀, hM₀_mem, hM₀_eq⟩ := Finset.exists_mem_eq_inf'
            (nonemptyMatchings_nonempty (G := (denseGraphOfMask n E).toSimpleGraph) hSG hSne)
            (fun M => matchingCoverDP (denseGraphOfMask n E).toSimpleGraph (edgeSetOfMask n S \ M))
          obtain ⟨hM₀_sub, hM₀_ne, hM₀_mat⟩ := mem_nonemptyMatchings.mp hM₀_mem
          obtain ⟨T₀, hT₀_lt, hT₀_eq⟩ := exists_mask_of_edgeSet M₀ (fun e he => by
            have he' := hM₀_sub he
            induction e using Sym2.ind with
            | _ u v =>
              have hmem := (mem_edgeSetOfMask_mk (n := n) (S := S) (u := u) (v := v)).mp he'
              rw [Sym2.mk_isDiag_iff]
              exact fun h => hmem.1 (congrArg Fin.val h))
          have hT₀_S : T₀ &&& S = T₀ := (edgeSetOfMask_subset_iff hT₀_lt).mp (hT₀_eq ▸ hM₀_sub)
          have hT₀_pos : 0 < T₀ := (edgeSetOfMask_nonempty_iff hT₀_lt).mp (hT₀_eq ▸ hM₀_ne)
          have hT₀_le : T₀ ≤ S := by rw [← hT₀_S]; exact Nat.and_le_right
          have hstep := h4le T₀ hT₀_S (by omega) hT₀_le (hT₀_eq ▸ hM₀_mat)
          have hstep_eq : matchingCoverDP (denseGraphOfMask n E).toSimpleGraph
              (edgeSetOfMask n (S ^^^ T₀)) =
            (nonemptyMatchings (denseGraphOfMask n E).toSimpleGraph (edgeSetOfMask n S)).inf'
              (nonemptyMatchings_nonempty (G := (denseGraphOfMask n E).toSimpleGraph) hSG hSne)
              (fun M => matchingCoverDP (denseGraphOfMask n E).toSimpleGraph
                (edgeSetOfMask n S \ M)) := by
            rw [hM₀_eq]
            exact congrArg (matchingCoverDP (denseGraphOfMask n E).toSimpleGraph)
              ((edgeSetOfMask_sdiff hT₀_S).trans (congrArg (edgeSetOfMask n S \ ·) hT₀_eq))
          omega
        let d5 := d4.set 13 (m + 2 ^ m + S)
        let d6 := d5.write (m + 2 ^ m + S) (d4.regs 10)
        let d7 := d6.set 8 (S + 1)
        have he_tail : ExecWithin (B := .standard) w
            (ram[ r13 ← r5 + r8; *r13 ← r10 ])
            d4 d6 2 := by
          have e1' := exec_bin (w := w) (x := d4) (f := .add) (d := 13) (i := 5) (j := 8)
            (by rw [h45, h48]; rfl) (dp_fits (m + 2 ^ m + S) hw (by rw [pow_succ]; omega))
          have e2' := exec_store (w := w) (x := d5) (a := 13) (s := 10)
            (by simp only [d5, Data.set_regs, Function.update_self]; rfl)
            (by simp only [d5, Data.set_regs,
              Function.update_of_ne (by decide : (10 : Fin 18) ≠ 13)]; rfl)
          exact e1'.seq e2'
        have he_inc := exec_bin (w := w) (x := d6) (f := .add) (d := 8) (i := 8) (j := 6)
          (by simp only [d6, d5, Data.write_regs, Data.set_regs,
            Function.update_of_ne (by decide : (8 : Fin 18) ≠ 13),
            Function.update_of_ne (by decide : (6 : Fin 18) ≠ 13), h48, h46]; rfl)
          (dp_fits (S + 1) hw (by rw [pow_succ]; omega))
        have hd1_3 : d1.regs 3 = m := by
          simp only [d1, Data.set_regs, Function.update_of_ne (by decide : (3 : Fin 18) ≠ 12), hd3]
        have hd2_8 : d2.regs 8 = S := by
          simp only [d2, d1, Data.set_regs, Function.update_of_ne (by decide : (8 : Fin 18) ≠ 10),
            Function.update_of_ne (by decide : (8 : Fin 18) ≠ 12)]; rfl
        have hcp1 : ExecWithin (B := .standard) w (.op (.copy 10 3)) d1 d2 1 := by
          simpa only [d2, hd1_3] using ExecWithin.copy (w := w) (x := d1) (d := 10) (s := 3)
        have hcp2 : ExecWithin (B := .standard) w (.op (.copy 9 8)) d2 d3 1 := by
          simpa only [d3, hd2_8] using ExecWithin.copy (w := w) (x := d2) (d := 9) (s := 8)
        have hbody : ExecWithin w dpPhaseC_outer d d7 (14 * submaskCount S S + 13) :=
          (he1.seq ((ExecWithin.branch_pos hc1 (((hcp1.seq hcp2).seq
            (hd4_ex.seq he_tail)))).seq he_inc)).mono (by
            have hmu_d3 : submaskCount S (d3.regs 9) = submaskCount S S := by
              simp only [d3, Data.set_regs, Function.update_self]
            rw [hmu_d3]; omega)
        have hd7_lo : ∀ k : Fin 18, k.val < 8 → d7.regs k = d4.regs k := fun k hk => by
          simp only [d7, d6, d5, Data.write_regs, Data.set_regs,
            Function.update_of_ne (fin18_ne hk 8 (by decide)),
            Function.update_of_ne (fin18_ne hk 13 (by decide))]
        refine ⟨d7, 14 * submaskCount S S + 13, hbody,
          ⟨(hd7_lo 0 (by decide)).trans h40, (hd7_lo 1 (by decide)).trans h41,
            (hd7_lo 3 (by decide)).trans h43, (hd7_lo 4 (by decide)).trans h44,
            (hd7_lo 5 (by decide)).trans h45, (hd7_lo 6 (by decide)).trans h46,
            (hd7_lo 7 (by decide)).trans h47,
            by simp only [d7, Data.set_regs, Function.update_self]; exact Nat.succ_pos S,
            by simp only [d7, Data.set_regs, Function.update_self]; exact hS_lt,
            fun K hK => by
              have hne : m + K ≠ m + 2 ^ m + S := ne_of_lt (by
                rw [add_assoc]
                exact Nat.add_lt_add_left (lt_of_lt_of_le hK (Nat.le_add_right _ _)) m)
              simp only [d7, d6, d5, Data.set_mem, Data.write_mem, Function.update_of_ne hne, h4mem]
              exact hdmat K hK,
            fun S' hS' hS'E => by
              simp only [d7, Data.set_regs, Function.update_self] at hS'
              by_cases hS'S : S' = S
              · subst hS'S
                simp only [d7, d6, Data.set_mem, Data.write_mem, Function.update_self, hbest_eq]
              · have hne : m + 2 ^ m + S' ≠ m + 2 ^ m + S := fun h => hS'S (Nat.add_left_cancel h)
                simp only [d7, d6, d5, Data.set_mem, Data.write_mem, Function.update_of_ne hne,
                  h4mem]
                exact hddp S' (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hS') hS'S) hS'E⟩,
          by rw [show ΦC d7 = ΦC (d.set 8 (S + 1)) by
            simp only [ΦC, d7, Data.set_regs, Function.update_self]]; linarith only [hΦ_step]⟩
      · have hc1 : ¬(Cond.eq 12 8).Holds d1 := by
          simp only [Cond.Holds, d1, Data.set_regs, Function.update_self,
            Function.update_of_ne (by decide : (8 : Fin 18) ≠ 12)]; exact hSE
        let d2 := d1.set 12 0
        let d3 := d2.set 8 (S + 1)
        have he_inc := exec_bin (w := w) (x := d2) (f := .add) (d := 8) (i := 8) (j := 6)
          (by simp only [d2, d1, Data.set_regs,
            Function.update_of_ne (by decide : (8 : Fin 18) ≠ 12),
            Function.update_of_ne (by decide : (6 : Fin 18) ≠ 12), hd6]; rfl)
          (dp_fits (S + 1) hw (by rw [pow_succ]; omega))
        have hd3_lo : ∀ k : Fin 18, k.val < 8 → d3.regs k = d.regs k := fun k hk => by
          simp only [d3, d2, d1, Data.set_regs,
            Function.update_of_ne (fin18_ne hk 8 (by decide)),
            Function.update_of_ne (fin18_ne hk 12 (by decide))]
        refine ⟨d3, 5,
          (he1.seq ((ExecWithin.branch_neg hc1
            (ExecWithin.const (fits_zero w))).seq he_inc)).mono (by omega),
          ⟨(hd3_lo 0 (by decide)).trans hd0, (hd3_lo 1 (by decide)).trans hd1,
            (hd3_lo 3 (by decide)).trans hd3, (hd3_lo 4 (by decide)).trans hd4,
            (hd3_lo 5 (by decide)).trans hd5, (hd3_lo 6 (by decide)).trans hd6,
            (hd3_lo 7 (by decide)).trans hd7,
            by simp only [d3, Data.set_regs, Function.update_self]; omega,
            by simp only [d3, Data.set_regs, Function.update_self]; omega,
            fun K hK => by simp only [d3, d2, d1, Data.set_mem]; exact hdmat K hK,
            fun S' hS' hS'E => by
              simp only [d3, Data.set_regs, Function.update_self] at hS'
              by_cases hS'S : S' = S
              · subst hS'S; exact (hSE hS'E).elim
              · simp only [d3, d2, d1, Data.set_mem]; exact hddp S' (by omega) hS'E⟩,
          by rw [show ΦC d3 = ΦC (d.set 8 (S + 1)) by
            simp only [ΦC, d3, Data.set_regs, Function.update_self]]; omega⟩) hInvC0
  obtain ⟨hC0, hC1, hC3, hC4, hC5, hC6, hC7, _, hC8le, _, hCdp⟩ := hIC_end
  have hC8 : yC.regs 8 = 2 ^ m := by simp only [Cond.Holds, hC4] at hstopC; omega
  let y1 := yC.set 13 (m + 2 ^ m + E)
  let y2 := y1.set 2 (yC.mem (m + 2 ^ m + E))
  have hload_out : ExecWithin (B := .standard) w
      (ram[ r13 ← r5 + r1; r2 ← *r13 ])
      yC y2 2 := by
    have e1' := exec_bin (w := w) (x := yC) (f := .add) (d := 13) (i := 5) (j := 1)
      (by rw [hC5, hC1]; rfl) (dp_fits (m + 2 ^ m + E) hw (by rw [pow_succ]; omega))
    have e2' := exec_load (w := w) (x := y1) (d := 2) (a := 13)
      (by simp only [y1, Data.set_regs, Data.set_mem, Function.update_self]; rfl)
    exact e1'.seq e2'
  have hphaseC : ExecWithin w dpPhaseC yB y2 (29 * 3 ^ m + 15) := by
    have hΦ0 : ΦC dC1 ≤ 14 * 3 ^ m + 15 * 2 ^ m := by
      dsimp only [ΦC]
      calc ((Finset.range (2 ^ m)).filter (fun S => dC1.regs 8 ≤ S)).sum
              (fun S => 14 * submaskCount S S + 15)
          ≤ (Finset.range (2 ^ m)).sum (fun S => 14 * submaskCount S S + 15) :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        _ = 14 * (Finset.range (2 ^ m)).sum (fun S => submaskCount S S) +
            15 * (Finset.range (2 ^ m)).card := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul,
              mul_comm _ 15]
        _ = 14 * 3 ^ m + 15 * 2 ^ m := by rw [sum_submaskCount, Finset.card_range]
    have h23 : 2 ^ m ≤ 3 ^ m := Nat.pow_le_pow_left (by omega) m
    exact (((exec_store hB5 hB7).seq (ExecWithin.const h1_fits)).seq
      (hyC.seq hload_out)).mono (by omega)
  refine ⟨y2, hphaseC, ?_⟩
  simp only [y2, Data.set_regs, Function.update_self]
  rw [hCdp E (hC8 ▸ hE) (Nat.and_self E), edgeSetOfMask_eq_edgeFinset]

/-- Execution specification of `chromaticIndexDPCode`: computes
`matchingCoverDP G.toSimpleGraph G.toSimpleGraph.edgeFinset` in `≤ (16 * m + 60) * 3^m + 50`
instructions for any `2 ≤ n`, `E < 2 ^ (n.choose 2)`, and word width `w ≥ n.choose 2 + 4`. -/
theorem chromaticIndexDPCode_exec {n E w : ℕ} {x : Data 18}
    (hn : 2 ≤ n) (hE : E < 2 ^ (n.choose 2)) (hw : n.choose 2 + 4 ≤ w)
    (h0 : x.regs 0 = n) (h1 : x.regs 1 = E) :
    ∃ y : Data 18,
      ExecWithin w chromaticIndexDPCode x y ((16 * n.choose 2 + 60) * 3 ^ (n.choose 2) + 50) ∧
      y.regs 2 = matchingCoverDP (denseGraphOfMask n E).toSimpleGraph
        (denseGraphOfMask n E).toSimpleGraph.edgeFinset := by
  set m := n.choose 2
  have hm_pos : 1 ≤ m := by simpa using Nat.choose_le_choose 2 hn
  have h1_fits : Fits w 1 := dp_fits 1 hw (by omega)
  have hn_fits : Fits w n := by
    have : 2 ^ n ≤ 2 ^ (m + 1) := dp_two_pow_n_le hn
    have := Nat.lt_two_pow_self (n := n)
    exact dp_fits n hw (by omega)
  have hnm_fits : Fits w (n * (n - 1)) := by
    have hmul : n * (n - 1) = 2 * m := by
      have hm_eq := Nat.choose_two_right n
      obtain ⟨k, hk⟩ := Nat.even_mul_pred_self n; omega
    exact dp_fits (n * (n - 1)) hw (by have := Nat.lt_two_pow_self (n := m); rw [pow_succ]; omega)
  let p1 := x.set 6 1
  let p2 := p1.set 7 0
  let p3 := p2.set 12 (n - 1)
  let p4 := p3.set 3 (n * (n - 1))
  let p5 := p4.set 3 m
  let p6 := p5.set 4 (2 ^ m)
  let p7 := p6.set 5 (m + 2 ^ m)
  have hphase0 : ExecWithin (B := .standard) w
      (ram[ r6 ← #1; r7 ← #0; r12 ← r0 - r6;
        r3 ← r0 * r12; r3 ← r3 >>> r6;
        r4 ← r6 <<< r3;
        r5 ← r3 + r4 ]) x p7 7 := by
    have e1 : ExecWithin (B := .standard) w (.op (.const 6 1)) x p1 1 := ExecWithin.const h1_fits
    have e2 : ExecWithin (B := .standard) w (.op (.const 7 0)) p1 p2 1 :=
      ExecWithin.const (fits_zero w)
    have e3 := exec_bin (w := w) (x := p2) (f := .sub) (d := 12) (i := 0) (j := 6)
      (by simp only [p2, p1, Data.set_regs, Function.update_of_ne (by decide : (0 : Fin 18) ≠ 7),
        Function.update_of_ne (by decide : (0 : Fin 18) ≠ 6),
        Function.update_of_ne (by decide : (6 : Fin 18) ≠ 7), Function.update_self, h0]; rfl)
      (Fits.of_le hn_fits (Nat.sub_le n 1))
    have e4 := exec_bin (w := w) (x := p3) (f := .mul) (d := 3) (i := 0) (j := 12)
      (by simp only [p3, p2, p1, Data.set_regs,
        Function.update_of_ne (by decide : (0 : Fin 18) ≠ 12),
        Function.update_of_ne (by decide : (0 : Fin 18) ≠ 7),
        Function.update_of_ne (by decide : (0 : Fin 18) ≠ 6), Function.update_self, h0]; rfl)
      hnm_fits
    have e5 := exec_bin (w := w) (x := p4) (f := .shiftRight) (d := 3) (i := 3) (j := 6)
      (by simp only [p4, p3, p2, p1, Data.set_regs,
        Function.update_of_ne (by decide : (6 : Fin 18) ≠ 3),
        Function.update_of_ne (by decide : (6 : Fin 18) ≠ 12),
        Function.update_of_ne (by decide : (6 : Fin 18) ≠ 7), Function.update_self]
          change (n * (n - 1)) >>> 1 = m
          rw [Nat.shiftRight_eq_div_pow, pow_one, ← Nat.choose_two_right n])
      (dp_fits m hw (by omega))
    have e6 := exec_bin (w := w) (x := p5) (f := .shiftLeft) (d := 4) (i := 6) (j := 3)
      (by simp only [p5, p4, p3, p2, p1, Data.set_regs,
        Function.update_of_ne (by decide : (6 : Fin 18) ≠ 3),
        Function.update_of_ne (by decide : (6 : Fin 18) ≠ 12),
        Function.update_of_ne (by decide : (6 : Fin 18) ≠ 7), Function.update_self]
          change 1 <<< m = 2 ^ m
          rw [Nat.shiftLeft_eq, one_mul])
      (dp_fits (2 ^ m) hw (by rw [pow_succ]; omega))
    have e7 := exec_bin (w := w) (x := p6) (f := .add) (d := 5) (i := 3) (j := 4)
      (by simp only [p6, p5, Data.set_regs, Function.update_of_ne (by decide : (3 : Fin 18) ≠ 4),
        Function.update_self]; rfl)
      (dp_fits (m + 2 ^ m) hw (by rw [pow_succ]; omega))
    exact (e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq e7)))))).mono (by omega)
  have hp7_01 : ∀ k : Fin 18, k.val < 2 → p7.regs k = x.regs k := fun k hk => by
    simp only [p7, p6, p5, p4, p3, p2, p1, Data.set_regs,
      Function.update_of_ne (fin18_ne hk 5 (by decide)),
      Function.update_of_ne (fin18_ne hk 4 (by decide)),
      Function.update_of_ne (fin18_ne hk 3 (by decide)),
      Function.update_of_ne (fin18_ne hk 12 (by decide)),
      Function.update_of_ne (fin18_ne hk 7 (by decide)),
      Function.update_of_ne (fin18_ne hk 6 (by decide))]
  have hp7_3 : p7.regs 3 = m := by
    simp only [p7, p6, p5, Data.set_regs, Function.update_of_ne (by decide : (3 : Fin 18) ≠ 5),
      Function.update_of_ne (by decide : (3 : Fin 18) ≠ 4), Function.update_self]
  have hp7_4 : p7.regs 4 = 2 ^ m := by
    simp only [p7, p6, Data.set_regs, Function.update_of_ne (by decide : (4 : Fin 18) ≠ 5),
      Function.update_self]
  have hp7_5 : p7.regs 5 = m + 2 ^ m := by simp only [p7, Data.set_regs, Function.update_self]
  have hp7_6 : p7.regs 6 = 1 := by
    simp only [p7, p6, p5, p4, p3, p2, p1, Data.set_regs,
      Function.update_of_ne (by decide : (6 : Fin 18) ≠ 5),
      Function.update_of_ne (by decide : (6 : Fin 18) ≠ 4),
      Function.update_of_ne (by decide : (6 : Fin 18) ≠ 3),
      Function.update_of_ne (by decide : (6 : Fin 18) ≠ 12),
      Function.update_of_ne (by decide : (6 : Fin 18) ≠ 7), Function.update_self]
  have hp7_7 : p7.regs 7 = 0 := by
    simp only [p7, p6, p5, p4, p3, p2, Data.set_regs,
      Function.update_of_ne (by decide : (7 : Fin 18) ≠ 5),
      Function.update_of_ne (by decide : (7 : Fin 18) ≠ 4),
      Function.update_of_ne (by decide : (7 : Fin 18) ≠ 3),
      Function.update_of_ne (by decide : (7 : Fin 18) ≠ 12), Function.update_self]
  obtain ⟨yA, hphaseA, hA0, hA1, hA3, hA4, hA5, hA6, hA7, hAmem⟩ :=
    dpPhaseA_exec hn hE hw ((hp7_01 0 (by decide)).trans h0) ((hp7_01 1 (by decide)).trans h1)
      hp7_3 hp7_4 hp7_5 hp7_6 hp7_7
  obtain ⟨yB, hphaseB, hB0, hB1, hB3, hB4, hB5, hB6, hB7, hBmat⟩ :=
    dpPhaseB_exec hn hE hw hA0 hA1 hA3 hA4 hA5 hA6 hA7 hAmem
  obtain ⟨y2, hphaseC, hy2_out⟩ :=
    dpPhaseC_exec hE hw hB0 hB1 hB3 hB4 hB5 hB6 hB7 hBmat
  have htotal :
      7 + ((14 * m + 10) + (((14 * m + 12) * 3 ^ m + 5) + (29 * 3 ^ m + 15))) ≤
        (16 * m + 60) * 3 ^ m + 50 := by
    have h3 : 3 ≤ 3 ^ m := by
      simpa using Nat.pow_le_pow_right (by omega : 0 < 3) hm_pos
    have hm3 : m ≤ 3 ^ m :=
      le_trans (le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_left (by omega) m)
    nlinarith
  exact ⟨y2, (hphase0.seq (hphaseA.seq (hphaseB.seq hphaseC))).mono htotal, hy2_out⟩

end Papers.arxiv_2607_21276
