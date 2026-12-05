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

public import Papers.arxiv_2607_21276.EdgeColoringDP
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.CountingLoop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Edge Coloring Lookup Table

Building on the exact Word-RAM Lawler DP in `EdgeColoringDP`, this module provides the
Method-of-Four-Russians preprocessing and lookup primitives for Edge Coloring used in Theorem 1:

1. `buildEdgeColoringTableCode`, `buildEdgeColoringTableCode_exec`: precomputes `χ'(G)` for every
   dense simple graph on `2 ≤ r ≤ k` vertices in bank `[H, 2*H)` using stamped scratch bank
   `[4*H, 6*H)`.
2. `edgeColoringTableLookupCode`, `edgeColoringTableLookupCode_exec`: answers any stamped
   `EdgeColoring` query on `t ≤ k` vertices in `≤ 18 * qLen + 55` steps without changing memory.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2607_21276

open Cslib.WordRAM PaperLib.SimpleGraph

/-! ### Chromatic Index Characterization on `DenseGraph` -/

/-- Every `DenseGraph` on `n` vertices has at most `n.choose 2` edges. -/
theorem DenseGraph.card_edgeFinset_le (G : DenseGraph) :
    G.toSimpleGraph.edgeFinset.card ≤ G.numVertices.choose 2 := by
  let f : Sym2 (Fin G.numVertices) → ℕ := fun e =>
    pairIndex (e.out.1.val ⊓ e.out.2.val) (e.out.1.val ⊔ e.out.2.val)
  have hpi : ∀ (a b : Fin G.numVertices),
      f s(a, b) = pairIndex (min a.val b.val) (max a.val b.val) := fun a b => by
    dsimp only [f]
    have hout : s((Quot.out s(a, b)).1, (Quot.out s(a, b)).2) = s(a, b) := Quot.out_eq s(a, b)
    rcases Sym2.eq_iff.mp hout with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [ha, hb]
    · rw [ha, hb, min_comm, max_comm]
  have hmap : G.toSimpleGraph.edgeFinset.image f ⊆ Finset.range (G.numVertices.choose 2) := by
    intro k hk
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hk
    induction e using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      have hne := Fin.val_ne_of_ne (G.toSimpleGraph.ne_of_adj he)
      rw [hpi, Finset.mem_range]
      exact pairIndex_lt (min_lt_max.mpr hne) (max_lt a.isLt b.isLt)
  have hinj : Set.InjOn f G.toSimpleGraph.edgeFinset := by
    intro e₁ he₁ e₂ he₂ hfeq
    induction e₁ using Sym2.ind with
    | _ a₁ b₁ =>
      induction e₂ using Sym2.ind with
      | _ a₂ b₂ =>
        rw [Finset.mem_coe, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he₁ he₂
        have h1ne := Fin.val_ne_of_ne (G.toSimpleGraph.ne_of_adj he₁)
        have h2ne := Fin.val_ne_of_ne (G.toSimpleGraph.ne_of_adj he₂)
        rw [hpi, hpi] at hfeq
        obtain ⟨h1', h2'⟩ := pairIndex_injective (min_lt_max.mpr h1ne) (min_lt_max.mpr h2ne) hfeq
        rcases le_total a₁.val b₁.val with h1l | h1r <;>
          rcases le_total a₂.val b₂.val with h2l | h2r
        · rw [min_eq_left h1l, min_eq_left h2l] at h1'
          rw [max_eq_right h1l, max_eq_right h2l] at h2'
          rw [Fin.ext h1', Fin.ext h2']
        · rw [min_eq_left h1l, min_eq_right h2r] at h1'
          rw [max_eq_right h1l, max_eq_left h2r] at h2'
          rw [Fin.ext h1', Fin.ext h2', Sym2.eq_swap]
        · rw [min_eq_right h1r, min_eq_left h2l] at h1'
          rw [max_eq_left h1r, max_eq_right h2l] at h2'
          rw [Fin.ext h1', Fin.ext h2', Sym2.eq_swap]
        · rw [min_eq_right h1r, min_eq_right h2r] at h1'
          rw [max_eq_left h1r, max_eq_left h2r] at h2'
          rw [Fin.ext h1', Fin.ext h2']
  calc G.toSimpleGraph.edgeFinset.card
      = (G.toSimpleGraph.edgeFinset.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (G.numVertices.choose 2)).card := Finset.card_le_card hmap
    _ = G.numVertices.choose 2 := Finset.card_range _

/-- Every `DenseGraph` is `c`-edge-colorable whenever `n.choose 2 ≤ c`. -/
theorem DenseGraph.edgeColorable_of_choose_le {G : DenseGraph} {c : ℕ}
    (hc : G.numVertices.choose 2 ≤ c) : G.toSimpleGraph.EdgeColorable c :=
  (edgeColorable_card_edgeFinset G.toSimpleGraph).mono (G.card_edgeFinset_le.trans hc)

/-- Exact characterization of `EdgeColorable` via `matchingCoverDP`. -/
theorem DenseGraph.edgeColorable_iff_dp_le (G : DenseGraph) (c : ℕ) :
    G.toSimpleGraph.EdgeColorable c ↔
      matchingCoverDP G.toSimpleGraph G.toSimpleGraph.edgeFinset ≤ c := by
  rw [← SimpleGraph.chromaticIndex_le_iff_edgeColorable,
    ← matchingCoverDP_edgeFinset_eq_chromaticIndex]
  exact Nat.cast_le

theorem denseGraphOfMask_eq {G : DenseGraph} :
    denseGraphOfMask G.numVertices (bitStringMask G.edgeBits) = G := by
  apply DenseGraph.ext
  · rfl
  · simp only [denseGraphOfMask_edgeBits, ← G.length_edgeBits]
    apply bitStringCode_injective
    rw [bitStringCode_bitsOfMaskBool _ _ (bitStringMask_lt G.edgeBits),
      bitStringCode_eq_two_pow_add_mask]

/-! ### Edge Coloring Lookup-Table Builder (`buildEdgeColoringTableCode`) -/

private def bectDPReg (j : Fin (18 + 6)) : Fin 36 := ⟨12 + j.val, by omega⟩

private theorem bectDPReg_injective : Function.Injective bectDPReg := by
  intro a b h; have hv := congrArg Fin.val h; simp only [bectDPReg] at hv; exact Fin.ext (by omega)

private def bectZeroDP : Code .standard (18 + 6) :=
  zeroPrefixRegs (r := 18) (m := 6) (.op (.const (stampVirtReg 0) 0))

private def bectInnerBody : Code .standard 36 :=
  .seq (.op (.bin .add 7 7 8))
    (.seq (bectZeroDP.rename bectDPReg)
      (.seq (.op (.copy (bectDPReg (stampVirtReg 0)) 3))
        (.seq (.op (.copy (bectDPReg (stampVirtReg 1)) 4))
          (.seq (.op (.copy (bectDPReg stampBaseReg) 6))
            (.seq (.op (.copy (bectDPReg stampGenReg) 7))
              (.seq (.op (.copy (bectDPReg stampWidthReg) 1))
                (.seq ((stampCode chromaticIndexDPCode).rename bectDPReg)
                  (.seq (.op (.bin .add 9 5 4))
                    (.seq (.op (.bin .add 9 0 9))
                      (.seq (.op (.store 9 (bectDPReg (stampVirtReg 2))))
                        (.op (.bin .add 4 4 8))))))))))))

private def bectOuterBody : Code .standard 36 :=
  let r3 : Fin 36 := 3; let r4 : Fin 36 := 4; let r5 : Fin 36 := 5
  let r8 : Fin 36 := 8; let r9 : Fin 36 := 9; let r11 : Fin 36 := 11
  .seq (ram[ r9 ← r3 - r8; r11 ← r3 * r9; r11 ← r11 >>> r8;
    r5 ← r8 <<< r11; r4 ← #0 ])
    (.seq (.loop (.lt 4 5) bectInnerBody)
      (.op (.bin .add 3 3 8)))

/-- Build the Edge Coloring lookup table `mem[H + 2^(r.choose 2) + mask] = χ'(G)` for all
`2 ≤ r ≤ k` and `mask < 2^(r.choose 2)` using generation-stamped scratch bank `[4*H, 6*H)`.
Inputs: `0 = H`, `1 = w_log`, `2 = k`. Preserves `[0, H)`, `[2*H, 4*H)`, and `mem[6*H]`. -/
def buildEdgeColoringTableCode : Code .standard 36 :=
  let rH : Fin 36 := 0; let rK : Fin 36 := 2; let rR : Fin 36 := 3
  let rBase : Fin 36 := 6; let rGen : Fin 36 := 7; let rOne : Fin 36 := 8; let rK1 : Fin 36 := 10
  .seq
    (ram[ rOne ← #1; rBase ← rH + rH; rBase ← rBase + rBase;
      rGen ← #0; rK1 ← rK + rOne; rR ← #2 ])
    (.loop (.lt rR rK1) bectOuterBody)

theorem isRandFree_buildEdgeColoringTableCode : buildEdgeColoringTableCode.IsRandFree := by
  refine ⟨⟨trivial, trivial, trivial, trivial, trivial, trivial⟩,
    ⟨⟨trivial, trivial, trivial, trivial, trivial⟩,
      ⟨trivial, isRandFree_rename (isRandFree_zeroPrefixRegs trivial),
        trivial, trivial, trivial, trivial, trivial,
        isRandFree_rename (isRandFree_stampCode isRandFree_chromaticIndexDPCode),
        trivial, trivial, trivial, trivial⟩, trivial⟩⟩

private theorem le_choose_two_add_one {k : ℕ} (hk : 2 ≤ k) : k ≤ k.choose 2 + 1 := by
  rw [Nat.choose_two_right]
  rcases eq_or_lt_of_le hk with rfl | hgt
  · decide
  · have h2 : 2 ≤ k - 1 := by omega
    have hm : k * 2 ≤ k * (k - 1) := Nat.mul_le_mul_left k h2
    omega

private theorem sum_two_pow_choose_le (k : ℕ) :
    ((Finset.range (k + 1)).filter (fun r => 2 ≤ r)).sum (fun r => 2 ^ (r.choose 2)) ≤
      2 ^ (k.choose 2 + 1) - 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; decide
    · have hpart : (Finset.range (k + 2)).filter (fun r => 2 ≤ r) =
          insert (k + 1) ((Finset.range (k + 1)).filter (fun r => 2 ≤ r)) := by
        ext r; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_range]; omega
      rw [hpart, Finset.sum_insert (by simp)]
      have hch_lt : k.choose 2 + 1 ≤ (k + 1).choose 2 := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right]
        change k.choose 2 + 1 ≤ k + k.choose 2; omega
      have hpow_le : 2 ^ (k.choose 2 + 1) ≤ 2 ^ ((k + 1).choose 2) :=
        Nat.pow_le_pow_right Nat.two_pos hch_lt
      have h1 : 1 ≤ 2 ^ (k.choose 2 + 1) := Nat.one_le_two_pow
      rw [pow_succ]; omega

/-- Specification of `buildEdgeColoringTableCode`: stores `χ'(G)` at
`mem[H + 2^(r.choose 2) + mask]`
for all `2 ≤ r ≤ k` and `mask < 2^(r.choose 2)`. -/
theorem buildEdgeColoringTableCode_exec {W w_log H k : ℕ} {x : Data 36}
    (hH : H = 2 ^ w_log) (h6H : 6 * H ≤ 2 ^ W)
    (hpow_k : 2 ^ (k.choose 2 + 1) ≤ H)
    (hw_k : 2 ≤ k → k.choose 2 + 4 ≤ w_log)
    (h0 : x.regs 0 = H) (h1 : x.regs 1 = w_log) (h2 : x.regs 2 = k)
    (hst0 : StampLe (4 * H) H 0 x.mem) :
    ∃ y : Data 36,
      ExecWithin W buildEdgeColoringTableCode x y
        (2 ^ (k.choose 2 + 1) * (420 * (k.choose 2 + 1) * 3 ^ (k.choose 2) + 420) + 25) ∧
      (∀ r mask, 2 ≤ r → r ≤ k → mask < 2 ^ (r.choose 2) →
        y.mem (H + (2 ^ (r.choose 2) + mask)) =
          matchingCoverDP (denseGraphOfMask r mask).toSimpleGraph
            (denseGraphOfMask r mask).toSimpleGraph.edgeFinset) ∧
      (∀ a < H, y.mem a = x.mem a) ∧
      (∀ a, 2 * H ≤ a → a < 4 * H → y.mem a = x.mem a) ∧
      y.mem (6 * H) = x.mem (6 * H) := by
  have hH_le : 2 ^ w_log ≤ H := by omega
  have h1_fits : Fits W 1 := by
    have := Nat.one_le_two_pow (n := w_log); change 1 < 2 ^ W; omega
  have h2_fits : Fits W 2 := by
    have hpow2 : 2 ≤ 2 ^ (k.choose 2 + 1) :=
      Nat.pow_le_pow_right Nat.two_pos (by omega : 1 ≤ k.choose 2 + 1)
    change 2 < 2 ^ W; omega
  have h2H_fits : Fits W (2 * H) := by
    have := Nat.one_le_two_pow (n := w_log); change 2 * H < 2 ^ W; omega
  have h4H_fits : Fits W (4 * H) := by
    have := Nat.one_le_two_pow (n := w_log); change 4 * H < 2 ^ W; omega
  have hk_lt : k < 2 ^ (k.choose 2 + 1) := by
    rcases le_or_gt k 1 with hk1 | hk2
    · have : 2 ≤ 2 ^ (k.choose 2 + 1) :=
        Nat.pow_le_pow_right Nat.two_pos (by omega : 1 ≤ k.choose 2 + 1)
      omega
    · exact lt_of_le_of_lt (le_choose_two_add_one (by omega)) Nat.lt_two_pow_self
  have hk1_fits : Fits W (k + 1) := by change k + 1 < 2 ^ W; omega
  let r3 : Fin 36 := 3; let r4 : Fin 36 := 4; let r5 : Fin 36 := 5; let r8 : Fin 36 := 8
  let r9 : Fin 36 := 9; let r11 : Fin 36 := 11
  let s1 := x.set 8 1; let s2 := s1.set 6 (2 * H); let s3 := s2.set 6 (4 * H)
  let s4 := s3.set 7 0; let s5 := s4.set 10 (k + 1); let s6 := s5.set 3 2
  have hsetup : ExecWithin W
      (.seq (.op (.const 8 1)) (.seq (.op (.bin .add 6 0 0)) (.seq (.op (.bin .add 6 6 6))
        (.seq (.op (.const 7 0)) (.seq (.op (.bin .add 10 2 8)) (.op (.const 3 2))))))) x s6 6 := by
    have e1 : ExecWithin (B := .standard) W (.op (.const 8 1)) x s1 1 := ExecWithin.const h1_fits
    have e2 : ExecWithin W (.op (.bin .add 6 0 0)) s1 s2 1 := by
      have ha : H + H = 2 * H := by omega
      simpa [s2, s1, h0, ha] using ExecWithin.bin (w := W) (x := s1) (f := .add) (d := 6) (i :=
        0) (j := 0)
        (by simpa [s1, h0, ha] using h2H_fits)
    have e3 : ExecWithin W (.op (.bin .add 6 6 6)) s2 s3 1 := by
      have ha : 2 * H + 2 * H = 4 * H := by omega
      simpa [s3, s2, ha] using ExecWithin.bin (w := W) (x := s2) (f := .add) (d := 6) (i := 6) (j :=
        6)
        (by simpa [s2, ha] using h4H_fits)
    have e4 : ExecWithin (B := .standard) W (.op (.const 7 0)) s3 s4 1 :=
      ExecWithin.const (fits_zero W)
    have e5 : ExecWithin W (.op (.bin .add 10 2 8)) s4 s5 1 := by
      simpa [s5, s4, s3, s2, s1, h2] using ExecWithin.bin (w := W) (x := s4) (f := .add) (d :=
        10) (i := 2) (j := 8)
        (by simpa [s4, s3, s2, s1, h2] using hk1_fits)
    have e6 : ExecWithin (B := .standard) W (.op (.const 3 2)) s5 s6 1 := ExecWithin.const h2_fits
    exact e1.seq (e2.seq (e3.seq (e4.seq (e5.seq e6))))
  let B_step := 420 * (k.choose 2 + 1) * 3 ^ (k.choose 2) + 390
  let sumDone (R : ℕ) : ℕ :=
    ((Finset.range R).filter (fun r => 2 ≤ r)).sum (fun r => 2 ^ (r.choose 2))
  let OuterI (d : Data 36) : Prop :=
    d.regs 0 = H ∧ d.regs 1 = w_log ∧ d.regs 2 = k ∧ d.regs 6 = 4 * H ∧ d.regs 8 = 1 ∧
      d.regs 10 = k + 1 ∧ 2 ≤ d.regs 3 ∧ d.regs 3 ≤ max 2 (k + 1) ∧
      d.regs 7 = sumDone (d.regs 3) ∧
      StampLe (4 * H) H (d.regs 7) d.mem ∧
      (∀ r mask, 2 ≤ r → r < d.regs 3 → mask < 2 ^ (r.choose 2) →
        d.mem (H + (2 ^ (r.choose 2) + mask)) =
          matchingCoverDP (denseGraphOfMask r mask).toSimpleGraph
            (denseGraphOfMask r mask).toSimpleGraph.edgeFinset) ∧
      (∀ a < H, d.mem a = x.mem a) ∧
      (∀ a, 2 * H ≤ a → a < 4 * H → d.mem a = x.mem a) ∧
      d.mem (6 * H) = x.mem (6 * H)
  let OuterΦ (d : Data 36) : ℕ :=
    (sumDone (k + 1) - sumDone (d.regs 3)) * (B_step + 4) + (max 2 (k + 1) - d.regs 3) * 12
  have hI_s6 : OuterI s6 :=
    ⟨by simp [s6, s5, s4, s3, s2, s1, h0], by simp [s6, s5, s4, s3, s2, s1, h1],
      by simp [s6, s5, s4, s3, s2, s1, h2], by simp [s6, s5, s4, s3],
      by simp [s6, s5, s4, s3, s2, s1], by simp [s6, s5], by simp [s6], by simp [s6],
      by simp only [s6, s5, s4, sumDone, Data.set_regs,
          Function.update_of_ne (by decide : (7 : Fin 36) ≠ 3),
          Function.update_of_ne (by decide : (7 : Fin 36) ≠ 10),
          Function.update_self]; decide,
      by simpa [s6, s5, s4, s3, s2, s1] using hst0,
      fun r _ hr hlt => by simp [s6] at hlt; omega, fun _ _ => rfl, fun _ _ _ => rfl, rfl⟩
  obtain ⟨y, hy, hIy, hstop⟩ := ExecWithin.loop_potential (w := W) (cond := .lt 3 10)
    (body := bectOuterBody) OuterI OuterΦ
    (fun d hd hcond => by
      obtain ⟨hd0, hd1, hd2, hd6, hd8, hd10, hd3_2, hd3_le, hd7, hdst, hdtab, hdlo, hdmid, hd6H⟩ :=
        hd
      set r := d.regs 3
      have hr_le : r ≤ k := by simp [Cond.Holds, hd10] at hcond; omega
      have hk_ge2 : 2 ≤ k := by omega
      have hw_r : r.choose 2 + 4 ≤ w_log :=
        (Nat.add_le_add_right (Nat.choose_le_choose 2 hr_le) 4).trans (hw_k hk_ge2)
      set m := r.choose 2
      have hm_le : m ≤ k.choose 2 := Nat.choose_le_choose 2 hr_le
      have h2m_le : 2 ^ (m + 1) ≤ 2 ^ (k.choose 2 + 1) :=
        Nat.pow_le_pow_right Nat.two_pos (by omega)
      have hrr1_f : Fits W (r * (r - 1)) := by
        have hmul : r * (r - 1) = 2 * m := by
          have := Nat.choose_two_right r; obtain ⟨q, hq⟩ := Nat.even_mul_pred_self r; omega
        have : m < 2 ^ (m + 1) := lt_trans (Nat.lt_succ_self m) Nat.lt_two_pow_self
        change r * (r - 1) < 2 ^ W; rw [hmul]; omega
      let d1 := d.set 9 (r - 1); let d2 := d1.set 11 (r * (r - 1))
      let d3 := d2.set 11 m; let d4 := d3.set 5 (2 ^ m); let d5 := d4.set 4 0
      have hd15 : ExecWithin W (ram[ r9 ← r3 - r8; r11 ← r3 * r9; r11 ← r11 >>> r8;
          r5 ← r8 <<< r11; r4 ← #0 ]) d d5 5 := by
        have hr1_f : Fits W (r - 1) := by change r - 1 < 2 ^ W; omega
        have hm_f : Fits W m := by
          change m < 2 ^ W; have := Nat.lt_two_pow_self (n := m); rw [pow_succ] at h2m_le; omega
        have h2m_f : Fits W (2 ^ m) := by change 2 ^ m < 2 ^ W; rw [pow_succ] at h2m_le; omega
        have e1 : ExecWithin W (.op (.bin .sub 9 3 8)) d d1 1 := by
          simpa [d1, hd8, r] using ExecWithin.bin (w := W) (x := d) (f := .sub) (d := 9) (i :=
            3) (j := 8) (by simpa [hd8, r] using hr1_f)
        have e2 : ExecWithin W (.op (.bin .mul 11 3 9)) d1 d2 1 := by
          simpa [d2, d1, r] using ExecWithin.bin (w := W) (x := d1) (f := .mul) (d := 11) (i :=
            3) (j := 9) (by simpa [d1, r] using hrr1_f)
        have e3 : ExecWithin W (.op (.bin .shiftRight 11 11 8)) d2 d3 1 := by
          have hs : (r * (r - 1)) >>> 1 = m := by
            rw [Nat.shiftRight_eq_div_pow, pow_one, ← Nat.choose_two_right r]
          simpa [d3, d2, d1, hd8, hs] using ExecWithin.bin (w := W) (x := d2) (f :=
            .shiftRight) (d := 11) (i := 11) (j := 8) (by simpa [d2, d1, hd8, hs] using hm_f)
        have e4 : ExecWithin W (.op (.bin .shiftLeft 5 8 11)) d3 d4 1 := by
          have hs : 1 <<< m = 2 ^ m := by simp [Nat.shiftLeft_eq]
          simpa [d4, d3, d2, d1, hd8, hs] using ExecWithin.bin (w := W) (x := d3) (f :=
            .shiftLeft) (d := 5) (i := 8) (j := 11) (by simpa [d3, d2, d1, hd8, hs] using h2m_f)
        exact e1.seq (e2.seq (e3.seq (e4.seq (ExecWithin.const (fits_zero W)))))
      have hsum_step : sumDone (r + 1) = sumDone r + 2 ^ m := by
        dsimp only [sumDone]
        have hp : (Finset.range (r + 1)).filter (fun q => 2 ≤ q) =
            insert r ((Finset.range r).filter (fun q => 2 ≤ q)) := by
          ext q; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_range]; omega
        rw [hp, Finset.sum_insert (by simp), Nat.add_comm]
      have hsum_le : sumDone (r + 1) ≤ sumDone (k + 1) := by
        dsimp only [sumDone]
        exact Finset.sum_le_sum_of_subset (fun q hq => by
          simp only [Finset.mem_filter, Finset.mem_range] at hq ⊢; exact ⟨by omega, hq.2⟩)
      have hsum_k_lt : sumDone (k + 1) ≤ 2 ^ (k.choose 2 + 1) - 1 := sum_two_pow_choose_le k
      let InnerI (mask : ℕ) (u : Data 36) : Prop :=
        u.regs 0 = H ∧ u.regs 1 = w_log ∧ u.regs 2 = k ∧ u.regs 3 = r ∧ u.regs 5 = 2 ^ m ∧
          u.regs 6 = 4 * H ∧ u.regs 8 = 1 ∧ u.regs 10 = k + 1 ∧ u.regs 7 = sumDone r + mask ∧
          StampLe (4 * H) H (u.regs 7) u.mem ∧
          (∀ r' msk, 2 ≤ r' → r' < r → msk < 2 ^ (r'.choose 2) →
            u.mem (H + (2 ^ (r'.choose 2) + msk)) =
              matchingCoverDP (denseGraphOfMask r' msk).toSimpleGraph
                (denseGraphOfMask r' msk).toSimpleGraph.edgeFinset) ∧
          (∀ msk < mask, u.mem (H + (2 ^ m + msk)) =
            matchingCoverDP (denseGraphOfMask r msk).toSimpleGraph
              (denseGraphOfMask r msk).toSimpleGraph.edgeFinset) ∧
          (∀ a < H, u.mem a = x.mem a) ∧
          (∀ a, 2 * H ≤ a → a < 4 * H → u.mem a = x.mem a) ∧
          u.mem (6 * H) = x.mem (6 * H)
      have hII0 : InnerI 0 d5 :=
        ⟨by simp [d5, d4, d3, d2, d1, hd0], by simp [d5, d4, d3, d2, d1, hd1],
          by simp [d5, d4, d3, d2, d1, hd2], by simp [d5, d4, d3, d2, d1, r],
          by simp [d5, d4], by simp [d5, d4, d3, d2, d1, hd6], by simp [d5, d4, d3, d2, d1, hd8],
          by simp [d5, d4, d3, d2, d1, hd10], by simp [d5, d4, d3, d2, d1, hd7],
          by simpa [d5, d4, d3, d2, d1] using hdst, hdtab, fun _ hm => (Nat.not_lt_zero _ hm).elim,
          hdlo, hdmid, hd6H⟩
      obtain ⟨d6, hd6_ex, hII_end, _⟩ := ExecWithin.loop_count (w := W) (N := 2 ^ m) (T := B_step)
        (index := 4) (limit := 5) (body := bectInnerBody) (x := d5) InnerI
        (fun u hu => hu.2.2.2.2.1)
        (fun u hu hmlt => by
          obtain ⟨hu0, hu1, hu2, hu3, hu5, hu6, hu8, hu10, hu7, hust, hutab, humsk, hulo, humid,
            hu6H⟩ := hu
          set mask := u.regs 4
          have hm_lt : mask < 2 ^ m := hmlt
          have hgen_new : u.regs 7 + 1 = sumDone r + mask + 1 := by omega
          have hgen_fits : Fits W (u.regs 7 + 1) := by change u.regs 7 + 1 < 2 ^ W; omega
          let u1 := u.set 7 (u.regs 7 + 1)
          have he1 : ExecWithin W (.op (.bin .add 7 7 8)) u u1 1 := by
            simpa [u1, hu8] using ExecWithin.bin (w := W) (x := u) (f := .add) (d := 7) (i :=
              7) (j := 8) (by simpa [hu8] using hgen_fits)
          -- Zero virtual regs 0..17 inside bectDPReg via bectZeroDP
          let z_dp : Data (18 + 6) :=
            ⟨fun q => if q.val < 18 then 0 else (u1.comap bectDPReg).regs q, u1.mem⟩
          have hz_dp_ex : ExecWithin W bectZeroDP (u1.comap bectDPReg)
            (z_dp.set (stampVirtReg 0) 0) 19 :=
            zeroPrefixRegs_exec (r := 18) (m := 6) (ExecWithin.const (fits_zero W))
          obtain ⟨u2, hu2_ex, hu2_eq, hu2_fr⟩ :=
            ExecWithin.rename_post bectDPReg_injective ⟨z_dp.set (stampVirtReg 0) 0, hz_dp_ex, rfl⟩
          have hu2_mem : u2.mem = u.mem := by simpa [z_dp, u1] using congrArg Data.mem hu2_eq.symm
          have hu2_low : ∀ j : Fin 36, j.val < 12 → u2.regs j = u1.regs j := fun j hj =>
            hu2_fr j (fun q h => by have := congrArg Fin.val h; simp [bectDPReg] at this; omega)
          have hu2_virt : ∀ i : Fin 18, u2.regs (bectDPReg (stampVirtReg i)) = 0 := fun i => by
            have := congrFun (congrArg Data.regs hu2_eq.symm) (stampVirtReg i)
            change u2.regs (bectDPReg (stampVirtReg i)) = _ at this
            rw [this]; simp only [z_dp, Data.set_regs]
            by_cases h0' : stampVirtReg i = stampVirtReg 0
            · rw [h0', Function.update_self]
            · simp [Function.update_of_ne h0']
          -- Copy r, mask, 4*H, gen, w_log into bectDPReg
          let u3 := u2.set (bectDPReg (stampVirtReg 0)) (u2.regs 3)
          let u4 := u3.set (bectDPReg (stampVirtReg 1)) (u3.regs 4)
          let u5 := u4.set (bectDPReg stampBaseReg) (u4.regs 6)
          let u6 := u5.set (bectDPReg stampGenReg) (u5.regs 7)
          let u7 := u6.set (bectDPReg stampWidthReg) (u6.regs 1)
          have hu7_low : ∀ j : Fin 36, j.val < 12 → u7.regs j = u1.regs j := fun j hj => by
            have hne : ∀ q : Fin 24, j ≠ bectDPReg q := fun q h => by
              have := congrArg Fin.val h; simp [bectDPReg] at this; omega
            simp [u7, u6, u5, u4, u3, hne, hu2_low j hj]
          let x_dp : Data 18 := ⟨fun i => (u7.comap bectDPReg).regs (stampVirtReg i), fun _ => 0⟩
          have hx_dp_0 : x_dp.regs 0 = r := by
            have hne : ∀ q : Fin 24, q ≠ stampVirtReg 0 →
              bectDPReg (stampVirtReg 0) ≠ bectDPReg q :=
              fun q h => bectDPReg_injective.ne h.symm
            simp [x_dp, u7, u6, u5, u4, u3, hne (stampVirtReg 1) (by decide),
              hne stampBaseReg (by decide), hne stampGenReg (by decide),
              hne stampWidthReg (by decide), hu2_low 3 (by simp), u1, hu3]
          have hx_dp_1 : x_dp.regs 1 = mask := by
            have hne : ∀ q : Fin 24, q ≠ stampVirtReg 1 →
              bectDPReg (stampVirtReg 1) ≠ bectDPReg q :=
              fun q h => bectDPReg_injective.ne h.symm
            have hne3 : (4 : Fin 36) ≠ bectDPReg (stampVirtReg 0) :=
              Fin.ne_of_val_ne (by simp [bectDPReg])
            simp [x_dp, u7, u6, u5, u4, u3, hne stampBaseReg (by decide),
              hne stampGenReg (by decide), hne stampWidthReg (by decide), hne3,
              hu2_low 4 (by simp), u1, mask]
          have hx_dp_bd : x_dp.Bounded w_log := by
            refine ⟨fun i => ?_,
              fun _ => by change 0 < 2 ^ w_log; exact Nat.pos_of_ne_zero (by positivity)⟩
            have hr_lt_w : r < 2 ^ w_log := by
              have h1' : r ≤ m + 1 := le_choose_two_add_one hd3_2
              have h2' : m + 1 < 2 ^ (m + 4) := by
                have := Nat.lt_two_pow_self (n := m + 1)
                have : 2 ^ (m + 1) ≤ 2 ^ (m + 4) := Nat.pow_le_pow_right Nat.two_pos (by omega)
                omega
              exact lt_of_le_of_lt h1' (lt_of_lt_of_le h2' (Nat.pow_le_pow_right Nat.two_pos hw_r))
            have hmask_lt_w : mask < 2 ^ w_log :=
              lt_of_lt_of_le hm_lt (Nat.pow_le_pow_right Nat.two_pos (by omega))
            by_cases hi0 : i = 0
            · subst hi0; rw [hx_dp_0]; exact hr_lt_w
            · by_cases hi1 : i = 1
              · subst hi1; rw [hx_dp_1]; exact hmask_lt_w
              · have h0' : x_dp.regs i = 0 := by
                  have hne0 : bectDPReg (stampVirtReg i) ≠ bectDPReg (stampVirtReg 0) :=
                    bectDPReg_injective.ne (fun h => hi0 (Fin.castAdd_injective _ _ h))
                  have hne1 : bectDPReg (stampVirtReg i) ≠ bectDPReg (stampVirtReg 1) :=
                    bectDPReg_injective.ne (fun h => hi1 (Fin.castAdd_injective _ _ h))
                  have hneb : bectDPReg (stampVirtReg i) ≠ bectDPReg stampBaseReg :=
                    bectDPReg_injective.ne (Fin.ne_of_val_ne (by simp; omega))
                  have hneg : bectDPReg (stampVirtReg i) ≠ bectDPReg stampGenReg :=
                    bectDPReg_injective.ne (Fin.ne_of_val_ne (by simp; omega))
                  have hnew : bectDPReg (stampVirtReg i) ≠ bectDPReg stampWidthReg :=
                    bectDPReg_injective.ne (Fin.ne_of_val_ne (by simp; omega))
                  simp [x_dp, u7, u6, u5, u4, u3, hne0, hne1, hneb, hneg, hnew, hu2_virt i]
                rw [h0']; exact Nat.pos_of_ne_zero (by positivity)
          obtain ⟨dp_y, ⟨t_dp, ht_dp, hex_dp⟩, hdp_y2⟩ :=
            chromaticIndexDPCode_exec (n := r) (E := mask) (w :=
              w_log) hd3_2 hm_lt hw_r hx_dp_0 hx_dp_1
          have hu7_B : (u7.comap bectDPReg).regs stampBaseReg = 4 * H := by
            have hne : ∀ q : Fin 24, q ≠ stampBaseReg → bectDPReg stampBaseReg ≠ bectDPReg q :=
              fun q h => bectDPReg_injective.ne h.symm
            have hne6 : ∀ q : Fin 24, (6 : Fin 36) ≠ bectDPReg q := fun q h => by
              have := congrArg Fin.val h; simp [bectDPReg] at this; omega
            simp [u7, u6, u5, u4, u3, hne stampGenReg (by decide), hne stampWidthReg (by decide),
              hne6, hu2_low 6 (by simp), u1, hu6]
          have hu7_G : (u7.comap bectDPReg).regs stampGenReg = u.regs 7 + 1 := by
            have hne : bectDPReg stampGenReg ≠ bectDPReg stampWidthReg :=
              bectDPReg_injective.ne (by decide)
            have hne7 : ∀ q : Fin 24, (7 : Fin 36) ≠ bectDPReg q := fun q h => by
              have := congrArg Fin.val h; simp [bectDPReg] at this; omega
            simp [u7, u6, u5, u4, u3, hne, hne7, hu2_low 7 (by simp), u1]
          have hu7_W : (u7.comap bectDPReg).regs stampWidthReg = w_log := by
            have hne1 : ∀ q : Fin 24, (1 : Fin 36) ≠ bectDPReg q := fun q h => by
              have := congrArg Fin.val h; simp [bectDPReg] at this; omega
            simp [u7, u6, u5, u4, u3, hne1, hu2_low 1 (by simp), u1, hu1]
          have hu7_rep : MemRepresents (4 * H) H (u.regs 7 + 1) (u7.comap bectDPReg).mem x_dp.mem :=
            fun a ha => by
              have hlt : u.mem (4 * H + 2 * a) < u.regs 7 + 1 := Nat.lt_succ_of_le (hust a ha)
              have hne : (u7.comap bectDPReg).mem (4 * H + 2 * a) ≠ u.regs 7 + 1 := by
                simp only [Data.comap_mem, u7, u6, u5, u4, u3, Data.set_mem, hu2_mem]; omega
              exact stampedRead_eq_zero_of_ne hne
          have hu7_st : StampLe (4 * H) H (u.regs 7 + 1) (u7.comap bectDPReg).mem :=
            fun a ha => by
              simp only [Data.comap_mem, u7, u6, u5, u4, u3, Data.set_mem, hu2_mem]
              exact le_trans (hust a ha) (Nat.le_succ _)
          obtain ⟨y_s, hy_s, _, _, _, hy_s_virt, _, hy_s_st, hy_s_fr⟩ :=
            stampCode_exec (W := W) (base := 4 * H) (H := H) (gen := u.regs 7 + 1)
              isRandFree_chromaticIndexDPCode hx_dp_bd hH_le (by omega) hex_dp
              hu7_B hu7_G hu7_W rfl hu7_rep hu7_st
          obtain ⟨u8, hu8_ex, hu8_eq, hu8_fr⟩ :=
            ExecWithin.rename_post bectDPReg_injective ⟨y_s, hy_s, rfl⟩
          have hu8_mem_fr : ∀ p, ¬(4 * H ≤ p ∧ p < 6 * H) → u8.mem p = u.mem p := fun p hp => by
            have hm : u8.mem = y_s.mem := congrArg Data.mem hu8_eq.symm
            rw [hm, hy_s_fr p (by omega)]; simp [u7, u6, u5, u4, u3, hu2_mem]
          have hu8_low : ∀ j : Fin 36, j.val < 12 → u8.regs j = u1.regs j := fun j hj =>
            (hu8_fr j (fun q h => by
              have hv := congrArg Fin.val h; simp [bectDPReg] at hv; omega)).trans
              (hu7_low j hj)
          have hu8_out : u8.regs (bectDPReg (stampVirtReg 2)) =
              matchingCoverDP (denseGraphOfMask r mask).toSimpleGraph
                (denseGraphOfMask r mask).toSimpleGraph.edgeFinset :=
            ((congrFun (congrArg Data.regs hu8_eq.symm) (stampVirtReg 2)).trans
              (congrFun hy_s_virt 2)).trans hdp_y2
          -- Store into mem[H + (2^m + mask)] and increment mask
          let u9 := u8.set 9 (2 ^ m + mask)
          let u10 := u9.set 9 (H + (2 ^ m + mask))
          let u11 := u10.write (H + (2 ^ m + mask)) (u8.regs (bectDPReg (stampVirtReg 2)))
          let u12 := u11.set 4 (mask + 1)
          have he_tail : ExecWithin W
              (.seq (.op (.bin .add 9 5 4)) (.seq (.op (.bin .add 9 0 9))
                (.seq (.op (.store 9 (bectDPReg (stampVirtReg 2))))
                  (.op (.bin .add 4 4 8))))) u8 u12 4 := by
            have hidx_f : Fits W (2 ^ m + mask) := by
              have : 2 ^ m + mask < 2 ^ (m + 1) := by rw [pow_succ]; omega
              change 2 ^ m + mask < 2 ^ W; omega
            have haddr_f : Fits W (H + (2 ^ m + mask)) := by
              have : 2 ^ m + mask < 2 ^ (m + 1) := by rw [pow_succ]; omega
              change H + (2 ^ m + mask) < 2 ^ W; omega
            have hmask1_f : Fits W (mask + 1) := by
              change mask + 1 < 2 ^ W; rw [pow_succ] at h2m_le; omega
            have eA : ExecWithin W (.op (.bin .add 9 5 4)) u8 u9 1 := by
              simpa [u9, hu8_low 5 (by simp), hu8_low 4 (by simp), u1, hu5, mask] using
                ExecWithin.bin (w := W) (x := u8) (f := .add) (d := 9) (i := 5) (j := 4)
                  (by simpa [hu8_low 5 (by simp), hu8_low 4 (by simp), u1, hu5, mask] using hidx_f)
            have eB : ExecWithin W (.op (.bin .add 9 0 9)) u9 u10 1 := by
              simpa [u10, u9, hu8_low 0 (by simp), u1, hu0] using
                ExecWithin.bin (w := W) (x := u9) (f := .add) (d := 9) (i := 0) (j := 9)
                  (by simpa [u9, hu8_low 0 (by simp), u1, hu0] using haddr_f)
            have hne9 : bectDPReg (stampVirtReg 2) ≠ (9 : Fin 36) :=
              Fin.ne_of_val_ne (by simp [bectDPReg])
            have eC : ExecWithin (B := .standard) W (.op (.store 9 (bectDPReg (stampVirtReg 2))))
                u10 u11 1 := by
              simpa [u11, u10, u9, hne9] using ExecWithin.store (w := W) (x := u10) (a := 9)
                (s := bectDPReg (stampVirtReg 2))
            have eD : ExecWithin W (.op (.bin .add 4 4 8)) u11 u12 1 := by
              simpa [u12, u11, u10, u9, hu8_low 4 (by simp), hu8_low 8 (by simp), u1, hu8,
                mask] using
                ExecWithin.bin (w := W) (x := u11) (f := .add) (d := 4) (i := 4) (j := 8)
                  (by simpa [u11, u10, u9, hu8_low 4 (by simp), hu8_low 8 (by simp), u1, hu8,
                    mask] using hmask1_f)
            exact eA.seq (eB.seq (eC.seq eD))
          have hstep_time : 1 + (19 + (1 + (1 + (1 + (1 + (1 + (7 * t_dp + 4))))))) ≤ B_step := by
            have h3pow : 3 ^ m ≤ 3 ^ (k.choose 2) := Nat.pow_le_pow_right (by omega) hm_le
            have hmul : (16 * m + 60) * 3 ^ m ≤ (16 * k.choose 2 + 60) * 3 ^ (k.choose 2) :=
              Nat.mul_le_mul (by omega) h3pow
            have hdp_le : t_dp ≤ (16 * k.choose 2 + 60) * 3 ^ (k.choose 2) + 50 :=
              ht_dp.trans (Nat.add_le_add_right hmul 50)
            have h7 : 7 * (16 * k.choose 2 + 60) ≤ 420 * (k.choose 2 + 1) := by omega
            have h7' : 7 * ((16 * k.choose 2 + 60) * 3 ^ (k.choose 2)) ≤
                420 * (k.choose 2 + 1) * 3 ^ (k.choose 2) := by
              rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ h7
            dsimp only [B_step]; linarith only [hdp_le, h7']
          have hbody_ex : ExecWithin W bectInnerBody u u12 B_step :=
            (he1.seq (hu2_ex.seq (ExecWithin.copy.seq (ExecWithin.copy.seq (ExecWithin.copy.seq
              (ExecWithin.copy.seq (ExecWithin.copy.seq (hu8_ex.seq he_tail)))))))).mono hstep_time
          have hidx_lt : 2 ^ m + mask < 2 ^ (m + 1) := by rw [pow_succ]; omega
          refine ⟨u12, hbody_ex, ⟨by simp [u12, u11, u10, u9, hu8_low 0 (by simp), u1, hu0],
            by simp [u12, u11, u10, u9, hu8_low 1 (by simp), u1, hu1],
            by simp [u12, u11, u10, u9, hu8_low 2 (by simp), u1, hu2],
            by simp [u12, u11, u10, u9, hu8_low 3 (by simp), u1, hu3],
            by simp [u12, u11, u10, u9, hu8_low 5 (by simp), u1, hu5],
            by simp [u12, u11, u10, u9, hu8_low 6 (by simp), u1, hu6],
            by simp [u12, u11, u10, u9, hu8_low 8 (by simp), u1, hu8],
            by simp [u12, u11, u10, u9, hu8_low 10 (by simp), u1, hu10],
            by simp [u12, u11, u10, u9, hu8_low 7 (by simp), u1, hu7]; omega,
            ?_, ?_, ?_, ?_, ?_, ?_⟩, by simp [u12]⟩
          · intro a ha
            have hne : 4 * H + 2 * a ≠ H + (2 ^ m + mask) := by omega
            have hm' : u12.mem (4 * H + 2 * a) = y_s.mem (4 * H + 2 * a) := by
              have hu8m : u8.mem = y_s.mem := congrArg Data.mem hu8_eq.symm
              simp only [u12, u11, u10, u9, Data.set_mem, Data.write_mem,
                Function.update_of_ne hne, hu8m]
            rw [hm', show u12.regs 7 = u.regs 7 + 1 by
              simp [u12, u11, u10, u9, hu8_low 7 (by simp), u1]]
            exact hy_s_st a ha
          · intro r' msk hr'2 hr'lt hmsk
            have hm'_lt : r'.choose 2 < m := by
              have h1' : r'.choose 2 + 1 ≤ (r' + 1).choose 2 := by
                rw [Nat.choose_succ_succ, Nat.choose_one_right]
                change r'.choose 2 + 1 ≤ r' + r'.choose 2; omega
              have h2' := Nat.choose_le_choose 2 (show r' + 1 ≤ r by omega)
              omega
            have hpow_lt : 2 ^ (r'.choose 2) + msk < 2 ^ m := by
              have h1' : 2 ^ (r'.choose 2) + msk < 2 ^ (r'.choose 2 + 1) := by rw [pow_succ]; omega
              exact lt_of_lt_of_le h1' (Nat.pow_le_pow_right Nat.two_pos (by omega))
            have hne : H + (2 ^ (r'.choose 2) + msk) ≠ H + (2 ^ m + mask) := by omega
            simp only [u12, u11, u10, u9, Data.set_mem, Data.write_mem, Function.update_of_ne hne]
            rw [hu8_mem_fr _ (by omega)]; exact hutab r' msk hr'2 hr'lt hmsk
          · intro msk hmsk
            by_cases hm' : msk = mask
            · subst hm'; simp [u12, u11, hu8_out]
            · have hne : H + (2 ^ m + msk) ≠ H + (2 ^ m + mask) := by omega
              have hmsk_lt : 2 ^ m + msk < 2 ^ (m + 1) := by rw [pow_succ]; omega
              simp only [u12, u11, u10, u9, Data.set_mem, Data.write_mem, Function.update_of_ne hne]
              rw [hu8_mem_fr _ (by omega)]
              exact humsk msk (by omega)
          · intro a ha
            have hne : a ≠ H + (2 ^ m + mask) := by omega
            simp only [u12, u11, u10, u9, Data.set_mem, Data.write_mem, Function.update_of_ne hne]
            rw [hu8_mem_fr _ (by omega)]; exact hulo a ha
          · intro a ha1 ha2
            have hne : a ≠ H + (2 ^ m + mask) := by omega
            simp only [u12, u11, u10, u9, Data.set_mem, Data.write_mem, Function.update_of_ne hne]
            rw [hu8_mem_fr _ (by omega)]; exact humid a ha1 ha2
          · have hne : 6 * H ≠ H + (2 ^ m + mask) := by omega
            simp only [u12, u11, u10, u9, Data.set_mem, Data.write_mem, Function.update_of_ne hne]
            rw [hu8_mem_fr _ (by omega)]; exact hu6H)
        (by simp [d5]) (by simpa [d5] using hII0)
      obtain ⟨h60, h61, h62, h63, _, h66, h68, h610, h67, h6st, h6tab, h6msk, h6lo, h6mid, h66H⟩ :=
        hII_end
      let d7 := d6.set 3 (r + 1)
      have hr1_f' : Fits W (r + 1) := by change r + 1 < 2 ^ W; omega
      have he_inc : ExecWithin W (.op (.bin .add 3 3 8)) d6 d7 1 := by
        simpa [d7, h63, h68] using ExecWithin.bin (w := W) (x := d6) (f := .add) (d := 3) (i :=
          3) (j := 8) (by simpa [h63, h68] using hr1_f')
      refine ⟨d7, 2 ^ m * (B_step + 2) + 8,
        (hd15.seq (hd6_ex.seq he_inc)).mono (by simp [d5]; omega),
        ⟨by simp [d7, h60], by simp [d7, h61], by simp [d7, h62], by simp [d7, h66],
          by simp [d7, h68], by simp [d7, h610], by simp [d7]; omega, by simp [d7]; omega,
          by simp [d7, h67, hsum_step], by simpa [d7] using h6st,
          fun r' msk hr'2 hr'lt hmsk => by
            simp only [d7, Data.set_regs, Function.update_self] at hr'lt
            by_cases hrr' : r' < r
            · exact h6tab r' msk hr'2 hrr' hmsk
            · have heq : r' = r := by omega
              subst heq; exact h6msk msk hmsk,
          by simpa [d7] using h6lo, by simpa [d7] using h6mid, by simpa [d7] using h66H⟩, ?_⟩
      · dsimp only [OuterΦ, d7, Data.set_regs]; simp only [Function.update_self, hsum_step]
        have hsub : sumDone (k + 1) - sumDone r =
          (sumDone (k + 1) - (sumDone r + 2 ^ m)) + 2 ^ m := by omega
        rw [hsub, Nat.add_mul]
        have hsub2 : max 2 (k + 1) - r = (max 2 (k + 1) - (r + 1)) + 1 := by omega
        rw [hsub2, Nat.add_mul, Nat.one_mul]
        have hle_m : 2 ^ m * (B_step + 2) ≤ 2 ^ m * (B_step + 4) := Nat.mul_le_mul_left _ (by omega)
        linarith only [hle_m]) hI_s6
  obtain ⟨_, _, _, _, _, hy10, hy3_2, hy3_le, _, _, hytab, hylo, hymid, hy6H⟩ := hIy
  have hy3 : k + 1 ≤ y.regs 3 := by simp only [Cond.Holds, hy10] at hstop; omega
  have htime : 6 + (OuterΦ s6 + 2) ≤
      2 ^ (k.choose 2 + 1) * (420 * (k.choose 2 + 1) * 3 ^ (k.choose 2) + 420) + 25 := by
    dsimp only [OuterΦ, s6, B_step]
    simp only [Data.set_regs, Function.update_self, show sumDone 2 = 0 by decide]
    have hsum_le' := sum_two_pow_choose_le k
    have hsum_sub : sumDone (k + 1) - 0 ≤ 2 ^ (k.choose 2 + 1) := by dsimp only [sumDone]; omega
    have hk_le_pow : max 2 (k + 1) - 2 ≤ 2 ^ (k.choose 2 + 1) := by omega
    have h1 : (sumDone (k + 1) - 0) * (420 * (k.choose 2 + 1) * 3 ^ (k.choose 2) + 390 + 4) ≤
        2 ^ (k.choose 2 + 1) * (420 * (k.choose 2 + 1) * 3 ^ (k.choose 2) + 394) :=
      Nat.mul_le_mul_right _ hsum_sub
    have h2 : (max 2 (k + 1) - 2) * 12 ≤ 2 ^ (k.choose 2 + 1) * 12 :=
      Nat.mul_le_mul_right _ hk_le_pow
    have h3 : 2 ^ (k.choose 2 + 1) * (420 * (k.choose 2 + 1) * 3 ^ (k.choose 2) + 394) +
        2 ^ (k.choose 2 + 1) * 12 ≤
        2 ^ (k.choose 2 + 1) * (420 * (k.choose 2 + 1) * 3 ^ (k.choose 2) + 420) := by
      rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
    linarith only [h1, h2, h3]
  refine ⟨y, (hsetup.seq hy).mono htime,
    fun r mask hr2 hrk hmask => hytab r mask hr2 (by omega) hmask,
    hylo, hymid, hy6H⟩

/-! ### Stamped Edge Coloring Table Lookup (`edgeColoringTableLookupCode`) -/

private def eclBscReg (j : Fin 12) : Fin 28 := ⟨16 + j.val, by omega⟩

private theorem eclBscReg_injective : Function.Injective eclBscReg := by
  intro a b h; have hv := congrArg Fin.val h; simp only [eclBscReg] at hv; exact Fin.ext (by omega)

/-- Stamped oracle subroutine answering `EdgeColoring` queries on `t ≤ k = mem[3 * base]` vertices
from the precomputed table at `[H, 2*H)` (`H = base / 2`) in `≤ 18 * qLen + 55` steps without
modifying memory. Args: `0 = qBase, 1 = qLen, 2 = base, 3 = gen`; output: `4 = ans`. -/
def edgeColoringTableLookupCode : Code .standard 28 :=
  let r0 : Fin 28 := 0; let r1 : Fin 28 := 1; let r2 : Fin 28 := 2
  let r3 : Fin 28 := 3; let r4 : Fin 28 := 4
  let rH : Fin 28 := 5; let rK : Fin 28 := 6; let rT : Fin 28 := 7
  let rC : Fin 28 := 8; let rM : Fin 28 := 9; let rOne : Fin 28 := 10
  let rTwo : Fin 28 := 11; let rAddr : Fin 28 := 12; let rSt : Fin 28 := 13
  let rTmp : Fin 28 := 14; let rZero : Fin 28 := 15
  -- Helper: load stampedRead(base, gen, mem, rAddr) into rTmp (4 instructions, leaves mem
  -- unchanged)
  let stampedLoad (dst addrReg : Fin 28) : Code .standard 28 :=
    .seq (ram[ rSt ← addrReg + addrReg; rSt ← r2 + rSt; rTmp ← *rSt ])
      (.branch (.eq rTmp r3)
        (ram[ rSt ← rSt + rOne; dst ← *rSt ])
        (.op (.const dst 0)))
  let setup : Code .standard 28 := ram[
    rZero ← #0; rOne ← #1; rTwo ← #2;
    rH ← r2 >>> rOne; rAddr ← r2 + r2; rAddr ← rAddr + r2; rK ← *rAddr ]
  let checkAndLookup : Code .standard 28 :=
    .seq (stampedLoad rT r0)
      (.branch (.lt rK rT) (.op (.const r4 0))
        (.seq (ram[ rAddr ← r0 + rOne ])
          (.seq (stampedLoad rC rAddr)
            (.seq (ram[ rTmp ← rT - rOne; rM ← rT * rTmp; rM ← rM >>> rOne; rTmp ← rM + rTwo ])
              (.branch (.eq r1 rTmp)
                (.branch (.lt rT rTwo) (.op (.const r4 1))
                  (.seq (ram[ rAddr ← r0 + rTwo ])
                    (.seq
                      (.seq (.op (.copy (eclBscReg 0) rAddr))
                        (.seq (.op (.copy (eclBscReg 1) rM))
                          (.seq (.op (.copy (eclBscReg 2) r2))
                            (.seq (.op (.copy (eclBscReg 3) r3))
                              (bitStringCodeStamped.rename eclBscReg)))))
                      (.branch (.eq (eclBscReg 8) rOne)
                        (.branch (.lt rC rM)
                          (.seq
                            (.seq (.op (.bin .add rAddr rH (eclBscReg 7)))
                              (.op (.load rTmp rAddr)))
                            (.branch (.lt rC rTmp) (.op (.const r4 0)) (.op (.const r4 1))))
                          (.op (.const r4 1)))
                        (.op (.const r4 0))))))
                (.op (.const r4 0)))))))
  .seq setup (.branch (.lt r1 rTwo) (.op (.const r4 0)) checkAndLookup)

theorem isRandFree_edgeColoringTableLookupCode : edgeColoringTableLookupCode.IsRandFree := by
  simp [edgeColoringTableLookupCode, Code.IsRandFree, isRandFree_rename,
    isRandFree_bitStringCodeStamped]

/-- Specification of `edgeColoringTableLookupCode`: on any valid `EdgeColoringInstance` query
`q = encEdgeColoring x` with `x.graph.numVertices ≤ k`, returns
`(oracleOf EdgeColoring encEdgeColoring q).toNat` in `≤ 18 * q.length + 55` instructions without
changing memory. -/
theorem edgeColoringTableLookupCode_exec {W H k base gen : ℕ} {x : Data 28}
    {inst : EdgeColoringInstance}
    (hbase : base = 2 * H) (h6H : 6 * H < 2 ^ W) (hH_pos : 2 ≤ H)
    (hpow_k : 2 ^ (k.choose 2 + 1) ≤ H)
    (hmem_k : x.mem (6 * H) = k)
    (htab : ∀ r mask, 2 ≤ r → r ≤ k → mask < 2 ^ (r.choose 2) →
      x.mem (H + (2 ^ (r.choose 2) + mask)) =
        matchingCoverDP (denseGraphOfMask r mask).toSimpleGraph
          (denseGraphOfMask r mask).toSimpleGraph.edgeFinset)
    (h0 : x.regs 0 + (encEdgeColoring inst).length < H)
    (h1 : x.regs 1 = (encEdgeColoring inst).length)
    (h2 : x.regs 2 = base) (h3 : x.regs 3 = gen)
    (hrep : encEdgeColoring inst = (List.range (encEdgeColoring inst).length).map
      (fun i => stampedRead base gen x.mem (x.regs 0 + i)))
    (ht_le : inst.graph.numVertices ≤ k) :
    ∃ y : Data 28,
      ExecWithin W edgeColoringTableLookupCode x y (18 * (encEdgeColoring inst).length + 55) ∧
      y.regs 4 = (oracleOf EdgeColoring encEdgeColoring (encEdgeColoring inst)).toNat ∧
      y.mem = x.mem := by
  set qBase := x.regs 0
  set qLen := (encEdgeColoring inst).length
  set t := inst.graph.numVertices
  set c := inst.colors
  set m := t.choose 2
  have hqLen_eq : qLen = m + 2 := encEdgeColoring_length inst
  have h1_f : Fits W 1 := by change 1 < 2 ^ W; omega
  have h2_f : Fits W 2 := by change 2 < 2 ^ W; omega
  have hH_f : Fits W H := by change H < 2 ^ W; omega
  have h4H_f : Fits W (4 * H) := by change 4 * H < 2 ^ W; omega
  have h6H_f : Fits W (6 * H) := h6H
  -- Readback of q[0] = t, q[1] = c, q[2 + i] = edgeBits[i].toNat from stampedRead
  have hread_0 : stampedRead base gen x.mem qBase = t := by
    have hget := congrArg (fun l => l[0]?) hrep
    rw [encEdgeColoring_getElem?_zero] at hget
    simp only [List.getElem?_map, List.getElem?_range (show 0 < qLen by omega), Option.map_some,
      Option.some.injEq, Nat.add_zero] at hget
    exact hget.symm
  have hread_1 : stampedRead base gen x.mem (qBase + 1) = c := by
    have hget := congrArg (fun l => l[1]?) hrep
    rw [encEdgeColoring_getElem?_one] at hget
    simp only [List.getElem?_map, List.getElem?_range (show 1 < qLen by omega),
      Option.map_some, Option.some.injEq] at hget
    exact hget.symm
  have hread_bit : ∀ i (hi : i < m),
      stampedRead base gen x.mem (qBase + 2 + i) =
        (inst.graph.edgeBits[i]'(by rw [inst.graph.length_edgeBits]; exact hi)).toNat := by
    intro i hi
    have hget := congrArg (fun l => l[i + 2]?) hrep
    have hi_q : i + 2 < qLen := by omega
    have hi_eb : i < inst.graph.edgeBits.length := by rw [inst.graph.length_edgeBits]; exact hi
    rw [encEdgeColoring_getElem?_add_two] at hget
    simp only [List.getElem?_map, List.getElem?_range hi_q, List.getElem?_eq_getElem hi_eb,
      Option.map_some, Option.some.injEq] at hget
    simpa [Nat.add_assoc, Nat.add_comm] using hget.symm
  -- Helper proof for executing stampedLoad without ram[...] literal syntax
  let r0 : Fin 28 := 0; let r1 : Fin 28 := 1; let r2 : Fin 28 := 2; let r3 : Fin 28 := 3
  let r4 : Fin 28 := 4; let rH : Fin 28 := 5; let rK : Fin 28 := 6; let rT : Fin 28 := 7
  let rC : Fin 28 := 8; let rM : Fin 28 := 9; let rOne : Fin 28 := 10; let rTwo : Fin 28 := 11
  let rAddr : Fin 28 := 12; let rSt : Fin 28 := 13; let rTmp : Fin 28 := 14; let rZero : Fin 28 :=
    15
  have hexec_sload : ∀ (d : Data 28) (dst addrReg : Fin 28),
      d.regs 2 = base → d.regs 3 = gen → d.regs 10 = 1 → d.mem = x.mem →
      d.regs addrReg < H → dst ≠ 2 → dst ≠ 3 → dst ≠ 10 → dst ≠ 13 → dst ≠ 14 →
      ∃ d' : Data 28,
        ExecWithin W (.seq (ram[ rSt ← addrReg + addrReg; rSt ← r2 + rSt; rTmp ← *rSt ])
          (.branch (.eq rTmp r3) (ram[ rSt ← rSt +
            rOne; dst ← *rSt ]) (.op (.const dst 0)))) d d' 6 ∧
        d'.regs dst = stampedRead base gen x.mem (d.regs addrReg) ∧
        (∀ j : Fin 28, j ≠ dst → j ≠ 13 → j ≠ 14 → d'.regs j = d.regs j) ∧
        d'.mem = x.mem := by
    intro d dst addrReg hd2 hd3 hd10 hdmem hlt hne2 hne3 hne10 hne13 hne14
    set a := d.regs addrReg
    have h2a_f : Fits W (a + a) := by change a + a < 2 ^ W; omega
    have hb2a_f : Fits W (base + (a + a)) := by change base + (a + a) < 2 ^ W; omega
    have hb2a1_f : Fits W (base + (a + a) + 1) := by change base + (a + a) + 1 < 2 ^ W; omega
    let d1 := d.set 13 (a + a)
    let d2 := d1.set 13 (base + (a + a))
    let d3 := d2.set 14 (x.mem (base + (a + a)))
    have hpre : ExecWithin W (ram[ rSt ← addrReg + addrReg; rSt ← r2 +
      rSt; rTmp ← *rSt ]) d d3 3 := by
      have e1 : ExecWithin W (.op (.bin .add 13 addrReg addrReg)) d d1 1 :=
        ExecWithin.bin (by simpa [a] using h2a_f)
      have e2 : ExecWithin W (.op (.bin .add 13 2 13)) d1 d2 1 := by
        have hne_a : (2 : Fin 28) ≠ 13 := by decide
        simpa [d2, d1, hne_a, hd2] using ExecWithin.bin (w := W) (x := d1) (f := .add) (d :=
          13) (i := 2) (j := 13)
          (by simpa [d1, hne_a, hd2] using hb2a_f)
      have e3 : ExecWithin (B := .standard) W (.op (.load 14 13)) d2 d3 1 := by
        simpa [d3, d2, d1, hdmem] using
          ExecWithin.load (B := .standard) (w := W) (x := d2) (d := 14) (a := 13)
      exact e1.seq (e2.seq e3)
    have hmul : base + (a + a) = base + 2 * a := by omega
    by_cases hst : x.mem (base + 2 * a) = gen
    · have hc : (Cond.eq 14 3).Holds d3 := by simp [Cond.Holds, d3, d2, d1, hd3, hmul, hst]
      let d4 := d3.set 13 (base + (a + a) + 1)
      let d5 := d4.set dst (x.mem (base + (a + a) + 1))
      have hbr : ExecWithin W (.branch (.eq 14 3) (ram[ rSt ← rSt + rOne; dst ← *rSt ])
          (.op (.const dst 0))) d3 d5 3 := by
        have e4 : ExecWithin W (.op (.bin .add 13 13 10)) d3 d4 1 := by
          simpa [d4, d3, d2, d1, hd10] using ExecWithin.bin (w := W) (x := d3) (f := .add) (d :=
            13) (i := 13) (j := 10)
            (by simpa [d3, d2, d1, hd10] using hb2a1_f)
        have e5 : ExecWithin (B := .standard) W (.op (.load dst 13)) d4 d5 1 := by
          simpa [d5, d4, d3, d2, d1, hdmem] using
            ExecWithin.load (B := .standard) (w := W) (x := d4) (d := dst) (a := 13)
        exact (ExecWithin.branch_pos hc (e4.seq e5)).mono (by omega)
      refine ⟨d5, (hpre.seq hbr).mono (by omega), ?_, ?_, ?_⟩
      · simp only [d5, Data.set_regs, Function.update_self]
        rw [stampedRead_eq_of_eq hst, show base + (a + a) + 1 = base + 2 * a + 1 by omega]
      · intro j hj1 hj2 hj3; simp [d5, d4, d3, d2, d1, hj1, hj2, hj3]
      · simp [d5, d4, d3, d2, d1, hdmem]
    · have hc : ¬(Cond.eq 14 3).Holds d3 := by simp [Cond.Holds, d3, d2, d1, hd3, hmul, hst]
      let d4 := d3.set dst 0
      refine ⟨d4,
        (hpre.seq (ExecWithin.branch_neg hc (ExecWithin.const (fits_zero W)))).mono (by omega),
        ?_, fun j hj1 hj2 hj3 => by simp [d4, d3, d2, d1, hj1, hj2, hj3], by simp [d4, d3, d2, d1,
          hdmem]⟩
      simp only [d4, Data.set_regs, Function.update_self]
      exact (stampedRead_eq_zero_of_ne hst).symm
  -- Step 1: setup
  let x1 := x.set 15 0; let x2 := x1.set 10 1; let x3 := x2.set 11 2; let x4 := x3.set 5 H
  let x5 := x4.set 12 (4 * H); let x6 := x5.set 12 (6 * H); let x7 := x6.set 6 k
  have hsetup : ExecWithin W (ram[ rZero ← #0; rOne ← #1; rTwo ← #2;
      rH ← r2 >>> rOne; rAddr ← r2 + r2; rAddr ← rAddr + r2; rK ← *rAddr ]) x x7 7 := by
    have e1 := ExecWithin.const (B := .standard) (w := W) (x := x) (d := 15) (fits_zero W)
    have e2 := ExecWithin.const (B := .standard) (w := W) (x := x1) (d := 10) h1_f
    have e3 := ExecWithin.const (B := .standard) (w := W) (x := x2) (d := 11) h2_f
    have e4 : ExecWithin W (.op (.bin .shiftRight 5 2 10)) x3 x4 1 := by
      have hs : (2 * H) >>> 1 = H := by rw [Nat.shiftRight_eq_div_pow, pow_one]; omega
      simpa [x4, x3, x2, x1, h2, hbase, hs] using ExecWithin.bin (w := W) (x := x3) (f :=
        .shiftRight)
        (d := 5) (i := 2) (j := 10) (by simpa [x3, x2, x1, h2, hbase, hs] using hH_f)
    have e5 : ExecWithin W (.op (.bin .add 12 2 2)) x4 x5 1 := by
      have ha : 2 * H + 2 * H = 4 * H := by omega
      simpa [x5, x4, x3, x2, x1, h2, hbase, ha] using ExecWithin.bin (w := W) (x := x4) (f := .add)
        (d := 12) (i := 2) (j := 2) (by simpa [x4, x3, x2, x1, h2, hbase, ha] using h4H_f)
    have e6 : ExecWithin W (.op (.bin .add 12 12 2)) x5 x6 1 := by
      have ha : 4 * H + 2 * H = 6 * H := by omega
      simpa [x6, x5, x4, x3, x2, x1, h2, hbase, ha] using ExecWithin.bin (w := W) (x := x5) (f :=
        .add)
        (d := 12) (i := 12) (j := 2) (by simpa [x5, x4, x3, x2, x1, h2, hbase, ha] using h6H_f)
    have e7 : ExecWithin (B := .standard) W (.op (.load 6 12)) x6 x7 1 := by
      simpa [x7, x6, x5, x4, x3, x2, x1, hmem_k] using
        ExecWithin.load (B := .standard) (w := W) (x := x6) (d := 6) (a := 12)
    exact e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq e7)))))
  have hc_len : ¬(Cond.lt 1 11).Holds x7 := by
    simp [Cond.Holds, x7, x6, x5, x4, x3, x2, x1, h1, hqLen_eq]
  -- Step 2: load t = stampedRead qBase, check t ≤ k
  obtain ⟨x8, hx8, hx8_7, hx8_other, hx8_mem⟩ := hexec_sload x7 7 0
    (by simp [x7, x6, x5, x4, x3, x2, x1, h2]) (by simp [x7, x6, x5, x4, x3, x2, x1, h3])
    (by simp [x7, x6, x5, x4, x3, x2, x1]) rfl (by simp [x7, x6, x5, x4, x3, x2, x1]; omega)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hx8_T : x8.regs 7 = t := by rw [hx8_7]; simp [x7, x6, x5, x4, x3, x2, x1, qBase, hread_0]
  have hc_tk : ¬(Cond.lt 6 7).Holds x8 := by
    have h6 : x8.regs 6 = k := by rw [hx8_other 6 (by decide) (by decide) (by decide)]; simp [x7]
    simp [Cond.Holds, h6, hx8_T, ht_le]
  -- Step 3: load c = stampedRead (qBase + 1)
  let x9 := x8.set 12 (qBase + 1)
  have he9 : ExecWithin W (.op (.bin .add 12 0 10)) x8 x9 1 := by
    have h0' : x8.regs 0 = qBase := by
      rw [hx8_other 0 (by decide) (by decide) (by decide)]; simp [x7, x6, x5, x4, x3, x2, x1, qBase]
    have h10' : x8.regs 10 = 1 := by
      rw [hx8_other 10 (by decide) (by decide) (by decide)]; simp [x7, x6, x5, x4, x3, x2, x1]
    have hq1_f : Fits W (qBase + 1) := by change qBase + 1 < 2 ^ W; omega
    simpa [x9, h0', h10'] using ExecWithin.bin (w := W) (x := x8) (f := .add) (d := 12) (i :=
      0) (j := 10) (by simpa [h0', h10'] using hq1_f)
  obtain ⟨x10, hx10, hx10_8, hx10_other, hx10_mem⟩ := hexec_sload x9 8 12
    (by simp [x9, hx8_other 2 (by decide) (by decide) (by decide), x7, x6, x5, x4, x3, x2, x1, h2])
    (by simp [x9, hx8_other 3 (by decide) (by decide) (by decide), x7, x6, x5, x4, x3, x2, x1, h3])
    (by simp [x9, hx8_other 10 (by decide) (by decide) (by decide), x7, x6, x5, x4, x3, x2, x1])
    (by simp [x9, hx8_mem]) (by simp [x9]; omega)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hx10_C : x10.regs 8 = c := by rw [hx10_8]; simp [x9, hread_1]
  have hx10_r : ∀ j : Fin 28, j ≠ 7 → j ≠ 8 → j ≠ 12 → j ≠ 13 → j ≠ 14 → x10.regs j = x7.regs j :=
    fun j h7 h8 h12 h13 h14 => by
      rw [hx10_other j h8 h13 h14]
      simp [x9, h12, hx8_other j h7 h13 h14]
  have hx10_T : x10.regs 7 = t := by
    rw [hx10_other 7 (by decide) (by decide) (by decide)]; simp [x9, hx8_T]
  -- Step 4: compute m = t * (t - 1) / 2 and m + 2 = qLen
  have ht_lt_H : t < H := by
    have hk_lt : k < 2 ^ (k.choose 2 + 1) := by
      rcases le_or_gt k 1 with hk1 | hk2
      · have : 2 ≤ 2 ^ (k.choose 2 + 1) :=
          Nat.pow_le_pow_right Nat.two_pos (by omega : 1 ≤ k.choose 2 + 1)
        omega
      · exact lt_of_le_of_lt (le_choose_two_add_one (by omega)) Nat.lt_two_pow_self
    omega
  have htt1_f : Fits W (t * (t - 1)) := by
    have hmul : t * (t - 1) = 2 * m := by
      have := Nat.choose_two_right t; obtain ⟨q, hq⟩ := Nat.even_mul_pred_self t; omega
    have hm_le : m ≤ k.choose 2 := Nat.choose_le_choose 2 ht_le
    have h2m : 2 * m < 2 ^ (k.choose 2 + 1) := by
      have := Nat.lt_two_pow_self (n := m)
      have := Nat.pow_le_pow_right Nat.two_pos (show m + 1 ≤ k.choose 2 + 1 by omega)
      rw [pow_succ] at this; omega
    change t * (t - 1) < 2 ^ W; rw [hmul]; omega
  let x11 := x10.set 14 (t - 1); let x12 := x11.set 9 (t * (t - 1))
  let x13 := x12.set 9 m; let x14 := x13.set 14 (m + 2)
  have hm_calc : ExecWithin W (ram[ rTmp ← rT - rOne; rM ← rT * rTmp; rM ← rM >>> rOne;
      rTmp ← rM + rTwo ]) x10 x14 4 := by
    have h10' := hx10_r 10 (by decide) (by decide) (by decide) (by decide) (by decide)
    have h11' := hx10_r 11 (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [x7, x6, x5, x4, x3, x2, x1, Data.set_regs,
      Function.update_of_ne (by decide : (10 : Fin 28) ≠ 6),
      Function.update_of_ne (by decide : (10 : Fin 28) ≠ 12),
      Function.update_of_ne (by decide : (10 : Fin 28) ≠ 5),
      Function.update_of_ne (by decide : (10 : Fin 28) ≠ 11),
      Function.update_self,
      Function.update_of_ne (by decide : (11 : Fin 28) ≠ 6),
      Function.update_of_ne (by decide : (11 : Fin 28) ≠ 12),
      Function.update_of_ne (by decide : (11 : Fin 28) ≠ 5)] at h10' h11'
    have ht1_f : Fits W (t - 1) := by change t - 1 < 2 ^ W; omega
    have hm_f : Fits W m := by change m < 2 ^ W; omega
    have hm2_f : Fits W (m + 2) := by change m + 2 < 2 ^ W; omega
    have e1 : ExecWithin W (.op (.bin .sub 14 7 10)) x10 x11 1 := by
      simpa [x11, hx10_T, h10'] using ExecWithin.bin (w := W) (x := x10) (f := .sub) (d := 14) (i :=
        7) (j := 10) (by simpa [hx10_T, h10'] using ht1_f)
    have e2 : ExecWithin W (.op (.bin .mul 9 7 14)) x11 x12 1 := by
      simpa [x12, x11, hx10_T] using ExecWithin.bin (w := W) (x := x11) (f := .mul) (d := 9) (i :=
        7) (j := 14) (by simpa [x11, hx10_T] using htt1_f)
    have e3 : ExecWithin W (.op (.bin .shiftRight 9 9 10)) x12 x13 1 := by
      have hs : (t * (t - 1)) >>> 1 = m := by
        rw [Nat.shiftRight_eq_div_pow, pow_one, ← Nat.choose_two_right t]
      simpa [x13, x12, x11, h10', hs] using ExecWithin.bin (w := W) (x := x12) (f := .shiftRight)
        (d := 9) (i := 9) (j := 10) (by simpa [x12, x11, h10', hs] using hm_f)
    have e4 : ExecWithin W (.op (.bin .add 14 9 11)) x13 x14 1 := by
      simpa [x14, x13, x12, x11, h11'] using ExecWithin.bin (w := W) (x := x13) (f := .add)
        (d := 14) (i := 9) (j := 11) (by simpa [x13, x12, x11, h11'] using hm2_f)
    exact e1.seq (e2.seq (e3.seq e4))
  have hc_eq : (Cond.eq 1 14).Holds x14 := by
    have h1' := hx10_r 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    simp [Cond.Holds, x14, x13, x12, x11, h1', x7, x6, x5, x4, x3, x2, x1, h1, hqLen_eq]
  have hmem_oracle : ∀ (v : Bool),
      (v = true ↔ inst ∈ EdgeColoring) →
      v.toNat = (oracleOf EdgeColoring encEdgeColoring (encEdgeColoring inst)).toNat := by
    intro v hv
    have hor : oracleOf EdgeColoring encEdgeColoring (encEdgeColoring inst) = v := by
      rw [Bool.eq_iff_iff, oracleOf_enc]; exact hv.symm
    rw [hor]
  -- Case split on t < 2 vs 2 ≤ t
  by_cases ht2 : t < 2
  · have hc_t : (Cond.lt 7 11).Holds x14 := by
      have h11' := hx10_r 11 (by decide) (by decide) (by decide) (by decide) (by decide)
      simp [Cond.Holds, x14, x13, x12, x11, hx10_T, h11', x7, x6, x5, x4, x3, x2, x1, ht2]
    have hmem_ec : inst ∈ EdgeColoring :=
      DenseGraph.edgeColorable_of_choose_le (by
        have : m = 0 := by rcases (show t = 0 ∨ t = 1 by omega) with h | h <;> simp [m, h]
        change m ≤ c; omega)
    let y := x14.set 4 1
    refine ⟨y, (hsetup.seq (ExecWithin.branch_neg hc_len (hx8.seq (ExecWithin.branch_neg hc_tk
      (he9.seq (hx10.seq (hm_calc.seq (ExecWithin.branch_pos hc_eq
        (ExecWithin.branch_pos hc_t (ExecWithin.const h1_f)))))))))).mono (by omega),
      by simp [y, ← hmem_oracle true ⟨fun _ => hmem_ec, fun _ => rfl⟩],
      by simp [y, x14, x13, x12, x11, hx10_mem]⟩
  · have ht_ge2 : 2 ≤ t := by omega
    have hc_t : ¬(Cond.lt 7 11).Holds x14 := by
      have h11' := hx10_r 11 (by decide) (by decide) (by decide) (by decide) (by decide)
      simp [Cond.Holds, x14, x13, x12, x11, hx10_T, h11', x7, x6, x5, x4, x3, x2, x1, ht2]
    let x15 := x14.set 12 (qBase + 2)
    have he15 : ExecWithin W (.op (.bin .add 12 0 11)) x14 x15 1 := by
      have h0' := hx10_r 0 (by decide) (by decide) (by decide) (by decide) (by decide)
      have h11' := hx10_r 11 (by decide) (by decide) (by decide) (by decide) (by decide)
      simp only [x7, x6, x5, x4, x3, x2, x1, Data.set_regs,
        Function.update_of_ne (by decide : (0 : Fin 28) ≠ 6),
        Function.update_of_ne (by decide : (0 : Fin 28) ≠ 12),
        Function.update_of_ne (by decide : (0 : Fin 28) ≠ 5),
        Function.update_of_ne (by decide : (0 : Fin 28) ≠ 11),
        Function.update_of_ne (by decide : (0 : Fin 28) ≠ 10),
        Function.update_of_ne (by decide : (0 : Fin 28) ≠ 15),
        Function.update_of_ne (by decide : (11 : Fin 28) ≠ 6),
        Function.update_of_ne (by decide : (11 : Fin 28) ≠ 12),
        Function.update_of_ne (by decide : (11 : Fin 28) ≠ 5),
        Function.update_self] at h0' h11'
      have hq2_f : Fits W (qBase + 2) := by change qBase + 2 < 2 ^ W; omega
      simpa [x15, x14, x13, x12, x11, h0', h11', qBase] using ExecWithin.bin (w := W) (x := x14)
        (f := .add) (d := 12) (i := 0) (j := 11)
        (by simpa [x14, x13, x12, x11, h0', h11', qBase] using hq2_f)
    let x16 := x15.set (eclBscReg 0) (qBase + 2)
    let x17 := x16.set (eclBscReg 1) m
    let x18 := x17.set (eclBscReg 2) base
    let x19 := x18.set (eclBscReg 3) gen
    have hpow_m : 2 ^ (m + 1) ≤ 2 ^ W := by
      have := Nat.pow_le_pow_right Nat.two_pos (show m + 1 ≤ k.choose 2 + 1 by
        exact Nat.add_le_add_right (Nat.choose_le_choose 2 ht_le) 1)
      omega
    obtain ⟨b_out, hb_out, hb_mem, hb_iff, _, hb_code⟩ :=
      bitStringCodeStamped_exec (W := W) (base := base) (H := H) (gen := gen)
        (x := x19.comap eclBscReg)
        (by simp [x19, x18, x17, x16, eclBscReg, Fin.ext_iff]; omega)
        (by simpa [x19, x18, x17, x16, eclBscReg, Fin.ext_iff] using hpow_m)
        (by omega) (by simp [x19, x18, x17, x16, eclBscReg, Fin.ext_iff])
        (by simp [x19, x18, x17, x16, eclBscReg])
    obtain ⟨x20, hx20, hx20_eq, hx20_fr⟩ :=
      ExecWithin.rename_post eclBscReg_injective ⟨b_out, hb_out, rfl⟩
    have hx20_mem : x20.mem = x.mem := (congrArg Data.mem hx20_eq.symm).trans (hb_mem.trans (by
      simp [x19, x18, x17, x16, x15, x14, x13, x12, x11, hx10_mem]))
    have hx20_low : ∀ j : Fin 28, j.val < 16 → x20.regs j = x15.regs j := fun j hj => by
      have hne : ∀ q : Fin 12, eclBscReg q ≠ j := fun q h => by
        have := congrArg Fin.val h; simp [eclBscReg] at this; omega
      rw [hx20_fr j hne]; simp [x19, x18, x17, x16, (hne _).symm]
    have hbits_le : ∀ i < m, stampedRead base gen x.mem (qBase + 2 + i) ≤ 1 := fun i hi => by
      rw [hread_bit i hi]
      cases inst.graph.edgeBits[i]'(by rw [inst.graph.length_edgeBits]; exact hi) <;> simp
    have hb8 : b_out.regs 8 = 1 := by
      rw [hb_iff]
      simpa only [Data.comap_mem, show (x19.comap eclBscReg).regs 0 = qBase + 2 by
        simp [x19, x18, x17, x16, eclBscReg, Fin.ext_iff],
        show (x19.comap eclBscReg).regs 1 = m by simp [x19, x18, x17, x16, eclBscReg, Fin.ext_iff],
        show x19.mem = x.mem by
          simp [x19, x18, x17, x16, x15, x14, x13, x12, x11, hx10_mem]] using hbits_le
    have hbits_eq : ((List.range m).map fun i =>
        decide (stampedRead base gen x.mem (qBase + 2 + i) = 1)) = inst.graph.edgeBits := by
      refine List.ext_getElem (by simp [inst.graph.length_edgeBits, m, t]) fun i hi₁ hi₂ => ?_
      have hi : i < m := by simpa using hi₁
      simp only [List.getElem_map, List.getElem_range, hread_bit i hi]
      cases inst.graph.edgeBits[i] <;> rfl
    have hb7 : b_out.regs 7 = 2 ^ m + bitStringMask inst.graph.edgeBits := by
      have h := hb_code hb8
      simp only [Data.comap_mem, show (x19.comap eclBscReg).regs 0 = qBase + 2 by
        simp [x19, x18, x17, x16, eclBscReg, Fin.ext_iff],
        show (x19.comap eclBscReg).regs 1 = m by simp [x19, x18, x17, x16, eclBscReg, Fin.ext_iff],
        show x19.mem = x.mem by
          simp [x19, x18, x17, x16, x15, x14, x13, x12, x11, hx10_mem]] at h
      rw [h, hbits_eq, bitStringCode_eq_two_pow_add_mask, inst.graph.length_edgeBits]
    have hx20_8 : x20.regs (eclBscReg 8) = 1 :=
      (congrFun (congrArg Data.regs hx20_eq.symm) 8).trans hb8
    have hx20_7 : x20.regs (eclBscReg 7) = 2 ^ m + bitStringMask inst.graph.edgeBits :=
      (congrFun (congrArg Data.regs hx20_eq.symm) 7).trans hb7
    have hx20_10 : x20.regs 10 = 1 := by
      rw [hx20_low 10 (by simp)]
      simp [x15, x14, x13, x12, x11,
        hx10_r 10 (by decide) (by decide) (by decide) (by decide) (by decide),
        x7, x6, x5, x4, x3, x2, x1]
    have hx20_C : x20.regs 8 = c := by
      rw [hx20_low 8 (by simp)]; simp [x15, x14, x13, x12, x11, hx10_C]
    have hx20_M : x20.regs 9 = m := by rw [hx20_low 9 (by simp)]; simp [x15, x14, x13]
    have hx20_H : x20.regs 5 = H := by
      rw [hx20_low 5 (by simp)]
      simp [x15, x14, x13, x12, x11,
        hx10_r 5 (by decide) (by decide) (by decide) (by decide) (by decide), x7, x6, x5, x4]
    have hc_b8 : (Cond.eq (eclBscReg 8) 10).Holds x20 := by simp [Cond.Holds, hx20_8, hx20_10]
    have hcopy_bsc : ExecWithin W
        (.seq (.op (.copy (eclBscReg 0) 12)) (.seq (.op (.copy (eclBscReg 1) 9))
          (.seq (.op (.copy (eclBscReg 2) 2)) (.seq (.op (.copy (eclBscReg 3) 3))
            (bitStringCodeStamped.rename eclBscReg))))) x15 x20 (18 * m + 12) := by
      have h15_12 : x15.regs 12 = qBase + 2 := by simp [x15]
      have h15_9 : x15.regs 9 = m := by simp [x15, x14, x13]
      have h15_2 : x15.regs 2 = base := by
        simp [x15, x14, x13, x12, x11,
          hx10_r 2 (by decide) (by decide) (by decide) (by decide) (by decide),
          x7, x6, x5, x4, x3, x2, x1, h2]
      have h15_3 : x15.regs 3 = gen := by
        simp [x15, x14, x13, x12, x11,
          hx10_r 3 (by decide) (by decide) (by decide) (by decide) (by decide),
          x7, x6, x5, x4, x3, x2, x1, h3]
      have ec1 : ExecWithin (B := .standard) W (.op (.copy (eclBscReg 0) 12)) x15 x16 1 := by
        simpa [x16, h15_12] using
          ExecWithin.copy (B := .standard) (w := W) (x := x15) (d := eclBscReg 0) (s := 12)
      have ec2 : ExecWithin (B := .standard) W (.op (.copy (eclBscReg 1) 9)) x16 x17 1 := by
        have hne : (9 : Fin 28) ≠ eclBscReg 0 := Fin.ne_of_val_ne (by simp [eclBscReg])
        simpa [x17, x16, hne, h15_9] using
          ExecWithin.copy (B := .standard) (w := W) (x := x16) (d := eclBscReg 1) (s := 9)
      have ec3 : ExecWithin (B := .standard) W (.op (.copy (eclBscReg 2) 2)) x17 x18 1 := by
        have hne0 : (2 : Fin 28) ≠ eclBscReg 0 := Fin.ne_of_val_ne (by simp [eclBscReg])
        have hne1 : (2 : Fin 28) ≠ eclBscReg 1 := Fin.ne_of_val_ne (by simp [eclBscReg])
        simpa [x18, x17, x16, hne0, hne1, h15_2] using
          ExecWithin.copy (B := .standard) (w := W) (x := x17) (d := eclBscReg 2) (s := 2)
      have ec4 : ExecWithin (B := .standard) W (.op (.copy (eclBscReg 3) 3)) x18 x19 1 := by
        have hne0 : (3 : Fin 28) ≠ eclBscReg 0 := Fin.ne_of_val_ne (by simp [eclBscReg])
        have hne1 : (3 : Fin 28) ≠ eclBscReg 1 := Fin.ne_of_val_ne (by simp [eclBscReg])
        have hne2 : (3 : Fin 28) ≠ eclBscReg 2 := Fin.ne_of_val_ne (by simp [eclBscReg])
        simpa [x19, x18, x17, x16, hne0, hne1, hne2, h15_3] using
          ExecWithin.copy (B := .standard) (w := W) (x := x18) (d := eclBscReg 3) (s := 3)
      exact (ec1.seq (ec2.seq (ec3.seq (ec4.seq hx20)))).mono (by
        simp [x19, x18, x17, x16, eclBscReg, Fin.ext_iff]; omega)
    by_cases hcm : c < m
    · have hc_cm : (Cond.lt 8 9).Holds x20 := by simp [Cond.Holds, hx20_C, hx20_M, hcm]
      have htab_val : x.mem (H + (2 ^ m + bitStringMask inst.graph.edgeBits)) =
          matchingCoverDP inst.graph.toSimpleGraph inst.graph.toSimpleGraph.edgeFinset := by
        have h := htab t (bitStringMask inst.graph.edgeBits) ht_ge2 ht_le
          (by simpa [inst.graph.length_edgeBits] using bitStringMask_lt inst.graph.edgeBits)
        rw [denseGraphOfMask_eq] at h; exact h
      have haddr_f : Fits W (H + (2 ^ m + bitStringMask inst.graph.edgeBits)) := by
        have hlt : bitStringMask inst.graph.edgeBits < 2 ^ m := by
          dsimp only [m, t]
          rw [← inst.graph.length_edgeBits]; exact bitStringMask_lt inst.graph.edgeBits
        have : 2 ^ m + bitStringMask inst.graph.edgeBits < 2 ^ (m + 1) := by rw [pow_succ]; omega
        have := Nat.pow_le_pow_right Nat.two_pos (show m + 1 ≤ k.choose 2 + 1 by
          exact Nat.add_le_add_right (Nat.choose_le_choose 2 ht_le) 1)
        change H + (2 ^ m + bitStringMask inst.graph.edgeBits) < 2 ^ W; omega
      let x21 := x20.set 12 (H + (2 ^ m + bitStringMask inst.graph.edgeBits))
      let x22 := x21.set 14
        (matchingCoverDP inst.graph.toSimpleGraph inst.graph.toSimpleGraph.edgeFinset)
      have hload : ExecWithin W
          (.seq (.op (.bin .add 12 5 (eclBscReg 7))) (.op (.load 14 12))) x20 x22 2 := by
        have e1 : ExecWithin W (.op (.bin .add 12 5 (eclBscReg 7))) x20 x21 1 := by
          simpa [x21, hx20_H, hx20_7] using ExecWithin.bin (w := W) (x := x20) (f := .add) (d :=
            12) (i := 5)
            (j := eclBscReg 7) (by simpa [hx20_H, hx20_7] using haddr_f)
        have e2 : ExecWithin (B := .standard) W (.op (.load 14 12)) x21 x22 1 := by
          simpa [x22, x21, hx20_mem, htab_val] using
            ExecWithin.load (B := .standard) (w := W) (x := x21) (d := 14) (a := 12)
        exact e1.seq e2
      let outBit : Bool :=
        decide (matchingCoverDP inst.graph.toSimpleGraph inst.graph.toSimpleGraph.edgeFinset ≤ c)
      let y := x22.set 4 outBit.toNat
      have hbr_chi : ExecWithin (B := .standard) W
          (.branch (.lt 8 14) (.op (.const 4 0)) (.op (.const 4 1))) x22 y 3 := by
        by_cases hchi :
            c < matchingCoverDP inst.graph.toSimpleGraph inst.graph.toSimpleGraph.edgeFinset
        · have hc3 : (Cond.lt 8 14).Holds x22 := by simp [Cond.Holds, x22, x21, hx20_C, hchi]
          have hv : outBit = false := by simp [outBit]; omega
          simpa [y, hv] using
            (ExecWithin.branch_pos hc3 (ExecWithin.const (fits_zero W))).mono (by omega)
        · have hc3 : ¬(Cond.lt 8 14).Holds x22 := by simp [Cond.Holds, x22, x21, hx20_C, hchi]
          have hv : outBit = true := by simp [outBit]; omega
          simpa [y, hv] using (ExecWithin.branch_neg hc3 (ExecWithin.const h1_f)).mono (by omega)
      refine ⟨y, (hsetup.seq (ExecWithin.branch_neg hc_len (hx8.seq (ExecWithin.branch_neg hc_tk
        (he9.seq (hx10.seq (hm_calc.seq (ExecWithin.branch_pos hc_eq (ExecWithin.branch_neg hc_t
          (he15.seq (hcopy_bsc.seq (ExecWithin.branch_pos hc_b8 (ExecWithin.branch_pos hc_cm
            (hload.seq hbr_chi)))))))))))))).mono (by omega),
        ?_, by simp [y, x22, x21, hx20_mem]⟩
      simp only [y, Data.set_regs, Function.update_self]
      exact hmem_oracle outBit (by simp [outBit, mem_edgeColoring_iff,
        DenseGraph.edgeColorable_iff_dp_le, c])
    · have hc_cm : ¬(Cond.lt 8 9).Holds x20 := by simp [Cond.Holds, hx20_C, hx20_M, hcm]
      have hmem_ec : inst ∈ EdgeColoring :=
        DenseGraph.edgeColorable_of_choose_le (by change m ≤ c; omega)
      let y := x20.set 4 1
      refine ⟨y, (hsetup.seq (ExecWithin.branch_neg hc_len (hx8.seq (ExecWithin.branch_neg hc_tk
        (he9.seq (hx10.seq (hm_calc.seq (ExecWithin.branch_pos hc_eq (ExecWithin.branch_neg hc_t
          (he15.seq (hcopy_bsc.seq (ExecWithin.branch_pos hc_b8 (ExecWithin.branch_neg hc_cm
            (ExecWithin.const h1_f)))))))))))))).mono (by omega),
        by simp [y, ← hmem_oracle true ⟨fun _ => hmem_ec, fun _ => rfl⟩],
        by simp [y, hx20_mem]⟩


end Papers.arxiv_2607_21276
