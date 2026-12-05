module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael A. Bekos, Giordano Da Lozzo, Petr
   Hliněný, Michael Kaufmann, "Product Structure Meets Track Layouts", arXiv:2608.27096,
   https://arxiv.org/abs/2608.27096. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_27096.WordRAMPhase2Spec

import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Tactic.Linarith

/-!
# Word-RAM Verification of Algorithm 1, Phase 2

This module defines and verifies Phase 2 (`phase2Code`) of our fixed-program `Cslib.WordRAM`
realization of Algorithm 1 (`\label{alg:path-track-layout}`, `main.tex:497-500`), showing that
scanning each input track `T_a`, each vertex `y ∈ T_a`, and each vertex `v ∈ C_y` constructs all
nonempty buckets `B_{i,a}` and active-track lists `𝒜_i` in at most
`38 * n + 9 * m + 10 * t + 4` instructions.

## Main definitions

- `phase2InnerBody`, `phase2MidBody`, `phase2OuterBody`, `phase2Code`: structured Word-RAM code
  for Phase 2 bucket construction.

## Main results

- `phase2Code_exec`: complete correctness and exact linear-time contract for `phase2Code`.
-/

public section

open Cslib.WordRAM

namespace Papers.arxiv_2608_27096

/-! ### 0. Phase 2 Word-RAM Code -/

section Phase2Program

/-- Phase 2 innermost body: process one vertex `v = rS4 - 1` in `C_y` during outer iteration
`a = rS0` (`rS1 = a + 1`), creating or appending to bucket `B_{i,a}` (`L498-500`). -/
@[expose] def phase2InnerBody : Code .standard 40 := ram[
  rS6 ← rS4 - rOne;
  rS9 ← rVx + rS6; rS7 ← *rS9;
  rS10 ← rS6 + rOne;
  rS9 ← rVNext + rS6; *rS9 ← rZero;
  rS9 ← rLastA + rS7; rS11 ← *rS9;
  if rS11 = rS1 then [
    rS9 ← rATail + rS7; rS8 ← *rS9;
    rS8 ← rS8 - rOne;
    rS9 ← rBTail + rS8; rS11 ← *rS9;
    *rS9 ← rS10;
    rS11 ← rS11 - rOne;
    rS9 ← rVNext + rS11; *rS9 ← rS10
  ] else [
    *rS9 ← rS1;
    rS8 ← rS5; rS5 ← rS5 + rOne;
    rS9 ← rBTrack + rS8; *rS9 ← rS0;
    rS9 ← rBHead + rS8; *rS9 ← rS10;
    rS9 ← rBTail + rS8; *rS9 ← rS10;
    rS9 ← rBNext + rS8; *rS9 ← rZero;
    rS11 ← rS8 + rOne;
    rS9 ← rAHead + rS7; rS10 ← *rS9;
    if rS10 = rZero then [
      *rS9 ← rS11;
      rS9 ← rATail + rS7; *rS9 ← rS11
    ] else [
      rS9 ← rATail + rS7; rS10 ← *rS9;
      *rS9 ← rS11;
      rS10 ← rS10 - rOne;
      rS9 ← rBNext + rS10; *rS9 ← rS11
    ]
  ];
  rS9 ← rCNext + rS6; rS4 ← *rS9
]

/-- Phase 2 middle loop body: process one vertex `y = tVert[rS2]` of track `T_a` (`L497-500`). -/
@[expose] def phase2MidBody : Code .standard 40 := ram[
  rS9 ← rTVert + rS2; rS6 ← *rS9;
  rS9 ← rCHead + rS6; rS4 ← *rS9;
  while rZero < rS4 do [ ⟪phase2InnerBody⟫ ];
  rS2 ← rS2 + rOne
]

/-- Phase 2 outer loop body: process track `a = rS0` of `L` (`L497-500`). -/
@[expose] def phase2OuterBody : Code .standard 40 := ram[
  rS1 ← rS0 + rOne;
  rS9 ← rTOff + rS0; rS2 ← *rS9;
  rS9 ← rTOff + rS1; rS3 ← *rS9;
  while rS2 < rS3 do [ ⟪phase2MidBody⟫ ];
  rS0 ← rS0 + rOne
]

/-- Phase 2: construct all nonempty buckets `B_{i,a}` and active lists `𝒜_i` (`L497-500`). -/
@[expose] def phase2Code : Code .standard 40 :=
  ram[ rS0 ← #0; rS5 ← #0; while rS0 < rT do [ ⟪phase2OuterBody⟫ ] ]

end Phase2Program

/-! ### 1. Isolated Symbolic-Execution Steps for `phase2InnerBody` -/

section Phase2Steps

/-- Any base register (`idx < 28`) is distinct from the Phase 2 inner scratch registers
`rS4..rS11`. -/
private theorem phase2_ne_scratch {idx : Fin 40} (hidx : idx.val < 28) :
    idx ≠ rS4 ∧ idx ≠ rS5 ∧ idx ≠ rS6 ∧ idx ≠ rS7 ∧
    idx ≠ rS8 ∧ idx ≠ rS9 ∧ idx ≠ rS10 ∧ idx ≠ rS11 := by
  refine ⟨fun h ↦ by subst h; simp at hidx, fun h ↦ by subst h; simp at hidx,
    fun h ↦ by subst h; simp at hidx, fun h ↦ by subst h; simp at hidx,
    fun h ↦ by subst h; simp at hidx, fun h ↦ by subst h; simp at hidx,
    fun h ↦ by subst h; simp at hidx, fun h ↦ by subst h; simp at hidx⟩

/-- Raw symbolic-execution step for Branch 1 (existing bucket `b₀` at `lastV`). -/
private theorem phase2Inner_append_step {w : ℕ} (inst : Alg1Instance) {d : Data 40}
    {a v i₀ b₀ lastV s2 s3 s5 : ℕ}
    (hregs : BaseRegs (MemLayout.ofInstance inst) d)
    (hrS0 : d.regs rS0 = a) (hrS1 : d.regs rS1 = a + 1)
    (hrS2 : d.regs rS2 = s2) (hrS3 : d.regs rS3 = s3)
    (hrS4 : d.regs rS4 = v + 1) (hrS5 : d.regs rS5 = s5)
    (hvx : d.mem ((MemLayout.ofInstance inst).vxBase + v) = i₀)
    (hR1 : Function.update d.mem ((MemLayout.ofInstance inst).vNextBase + v) 0
      ((MemLayout.ofInstance inst).lastABase + i₀) = a + 1)
    (hR2 : Function.update d.mem ((MemLayout.ofInstance inst).vNextBase + v) 0
      ((MemLayout.ofInstance inst).aTailBase + i₀) = b₀ + 1)
    (hR3 : Function.update d.mem ((MemLayout.ofInstance inst).vNextBase + v) 0
      ((MemLayout.ofInstance inst).bTailBase + b₀) = lastV + 1)
    (hFv : Fits w v) (hFv1 : Fits w (v + 1))
    (hFvx : Fits w ((MemLayout.ofInstance inst).vxBase + v))
    (hFvN : Fits w ((MemLayout.ofInstance inst).vNextBase + v))
    (hFlA : Fits w ((MemLayout.ofInstance inst).lastABase + i₀))
    (hFaT : Fits w ((MemLayout.ofInstance inst).aTailBase + i₀))
    (hFb0 : Fits w b₀) (hFbT : Fits w ((MemLayout.ofInstance inst).bTailBase + b₀))
    (hFlV : Fits w lastV) (hFvNl : Fits w ((MemLayout.ofInstance inst).vNextBase + lastV))
    (hFcN : Fits w ((MemLayout.ofInstance inst).cNextBase + v)) :
    ∃ z, ExecWithin w phase2InnerBody d z 36 ∧
      BaseRegs (MemLayout.ofInstance inst) z ∧
      z.regs rS0 = a ∧ z.regs rS1 = a + 1 ∧ z.regs rS2 = s2 ∧ z.regs rS3 = s3 ∧
      z.regs rS5 = s5 ∧
      z.mem = Function.update (Function.update
        (Function.update d.mem ((MemLayout.ofInstance inst).vNextBase + v) 0)
        ((MemLayout.ofInstance inst).bTailBase + b₀) (v + 1))
        ((MemLayout.ofInstance inst).vNextBase + lastV) (v + 1) ∧
      z.regs rS4 = z.mem ((MemLayout.ofInstance inst).cNextBase + v) := by
  refine WP.exists_execWithin ?_
  unfold phase2InnerBody
  wram_exec [hregs.hZero, hregs.hOne, hregs.hVx, hregs.hVNext, hregs.hLastA,
    hregs.hATail, hregs.hBTail, hregs.hCNext, hrS0, hrS1, hrS2, hrS3, hrS4, hrS5,
    hvx, hR1, hR2, hR3]
  all_goals try (exfalso; simp only [Data.set_mem, Data.write_mem, hR1] at *; contradiction)
  all_goals try (simpa only [Data.set_mem, Data.write_mem, hR2, hR3, Nat.add_sub_cancel] using
    hFb0)
  all_goals try (simpa only [Data.set_mem, Data.write_mem, hR2, hR3, Nat.add_sub_cancel] using
    hFbT)
  all_goals try (simpa only [Data.set_mem, Data.write_mem, hR2, hR3, Nat.add_sub_cancel] using
    hFlV)
  all_goals try (simpa only [Data.set_mem, Data.write_mem, hR2, hR3, Nat.add_sub_cancel] using
    hFvNl)
  refine ⟨hregs.of_eq fun idx hidx ↦ by
      obtain ⟨h7, _, h1, h3, h6, h2, h4, h5⟩ := phase2_ne_scratch hidx
      wram_simp [h1, h2, h3, h4, h5, h6, h7],
    by wram_simp [hrS0], by wram_simp [hrS1], by wram_simp [hrS2], by wram_simp [hrS3],
    by wram_simp [hrS5],
    by simp only [Data.set_mem, Data.write_mem, hR2, hR3, Nat.add_sub_cancel],
    by wram_simp⟩

/-- Raw symbolic-execution step for Branch 2a (new bucket, `aHead[i₀] = 0`). -/
private theorem phase2Inner_new_empty_step {w : ℕ} (inst : Alg1Instance) {d : Data 40}
    {a v i₀ bNew s2 s3 : ℕ}
    (hregs : BaseRegs (MemLayout.ofInstance inst) d)
    (hrS0 : d.regs rS0 = a) (hrS1 : d.regs rS1 = a + 1)
    (hrS2 : d.regs rS2 = s2) (hrS3 : d.regs rS3 = s3)
    (hrS4 : d.regs rS4 = v + 1) (hrS5 : d.regs rS5 = bNew)
    (hvx : d.mem ((MemLayout.ofInstance inst).vxBase + v) = i₀)
    (hlastA_ne : d.mem ((MemLayout.ofInstance inst).lastABase + i₀) ≠ a + 1)
    (hR1 : Function.update d.mem ((MemLayout.ofInstance inst).vNextBase + v) 0
      ((MemLayout.ofInstance inst).lastABase + i₀) =
        d.mem ((MemLayout.ofInstance inst).lastABase + i₀))
    (hR2 : Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update d.mem ((MemLayout.ofInstance inst).vNextBase + v) 0)
        ((MemLayout.ofInstance inst).lastABase + i₀) (a + 1))
      ((MemLayout.ofInstance inst).bTrackBase + bNew) a)
      ((MemLayout.ofInstance inst).bHeadBase + bNew) (v + 1))
      ((MemLayout.ofInstance inst).bTailBase + bNew) (v + 1))
      ((MemLayout.ofInstance inst).bNextBase + bNew) 0
      ((MemLayout.ofInstance inst).aHeadBase + i₀) = 0)
    (hFv : Fits w v) (hFv1 : Fits w (v + 1))
    (hFvx : Fits w ((MemLayout.ofInstance inst).vxBase + v))
    (hFvN : Fits w ((MemLayout.ofInstance inst).vNextBase + v))
    (hFlA : Fits w ((MemLayout.ofInstance inst).lastABase + i₀))
    (hFbN1 : Fits w (bNew + 1))
    (hFbTr : Fits w ((MemLayout.ofInstance inst).bTrackBase + bNew))
    (hFbH : Fits w ((MemLayout.ofInstance inst).bHeadBase + bNew))
    (hFbT : Fits w ((MemLayout.ofInstance inst).bTailBase + bNew))
    (hFbN : Fits w ((MemLayout.ofInstance inst).bNextBase + bNew))
    (hFaH : Fits w ((MemLayout.ofInstance inst).aHeadBase + i₀))
    (hFaT : Fits w ((MemLayout.ofInstance inst).aTailBase + i₀))
    (hFcN : Fits w ((MemLayout.ofInstance inst).cNextBase + v)) :
    ∃ z, ExecWithin w phase2InnerBody d z 36 ∧
      BaseRegs (MemLayout.ofInstance inst) z ∧
      z.regs rS0 = a ∧ z.regs rS1 = a + 1 ∧ z.regs rS2 = s2 ∧ z.regs rS3 = s3 ∧
      z.regs rS5 = bNew + 1 ∧
      z.mem = Function.update (Function.update (Function.update (Function.update (Function.update
        (Function.update (Function.update (Function.update d.mem
          ((MemLayout.ofInstance inst).vNextBase + v) 0)
          ((MemLayout.ofInstance inst).lastABase + i₀) (a + 1))
        ((MemLayout.ofInstance inst).bTrackBase + bNew) a)
        ((MemLayout.ofInstance inst).bHeadBase + bNew) (v + 1))
        ((MemLayout.ofInstance inst).bTailBase + bNew) (v + 1))
        ((MemLayout.ofInstance inst).bNextBase + bNew) 0)
        ((MemLayout.ofInstance inst).aHeadBase + i₀) (bNew + 1))
        ((MemLayout.ofInstance inst).aTailBase + i₀) (bNew + 1) ∧
      z.regs rS4 = z.mem ((MemLayout.ofInstance inst).cNextBase + v) := by
  refine WP.exists_execWithin ?_
  unfold phase2InnerBody
  wram_exec [hregs.hZero, hregs.hOne, hregs.hVx, hregs.hVNext, hregs.hLastA,
    hregs.hBTrack, hregs.hBHead, hregs.hBTail, hregs.hBNext, hregs.hAHead,
    hregs.hATail, hregs.hCNext, hrS0, hrS1, hrS2, hrS3, hrS4, hrS5,
    hvx, hR1, hlastA_ne, hR2]
  all_goals try (exfalso; simp only [Data.set_mem, Data.write_mem, hR1] at hc; exact hlastA_ne hc)
  all_goals try (exfalso; simp only [Data.set_mem, Data.write_mem, hR2] at hc; exact hc trivial)
  refine ⟨hregs.of_eq fun idx hidx ↦ by
      obtain ⟨h8, h7, h1, h3, h6, h2, h4, h5⟩ := phase2_ne_scratch hidx
      wram_simp [h1, h2, h3, h4, h5, h6, h7, h8],
    by wram_simp [hrS0], by wram_simp [hrS1], by wram_simp [hrS2], by wram_simp [hrS3],
    by wram_simp, by simp only [Data.set_mem, Data.write_mem], by wram_simp⟩

/-- Raw symbolic-execution step for Branch 2b (new bucket, `aHead[i₀] ≠ 0`). -/
private theorem phase2Inner_new_nonempty_step {w : ℕ} (inst : Alg1Instance) {d : Data 40}
    {a v i₀ bNew lastB s2 s3 : ℕ}
    (hregs : BaseRegs (MemLayout.ofInstance inst) d)
    (hrS0 : d.regs rS0 = a) (hrS1 : d.regs rS1 = a + 1)
    (hrS2 : d.regs rS2 = s2) (hrS3 : d.regs rS3 = s3)
    (hrS4 : d.regs rS4 = v + 1) (hrS5 : d.regs rS5 = bNew)
    (hvx : d.mem ((MemLayout.ofInstance inst).vxBase + v) = i₀)
    (hlastA_ne : d.mem ((MemLayout.ofInstance inst).lastABase + i₀) ≠ a + 1)
    (ha0 : d.mem ((MemLayout.ofInstance inst).aHeadBase + i₀) ≠ 0)
    (hR1 : Function.update d.mem ((MemLayout.ofInstance inst).vNextBase + v) 0
      ((MemLayout.ofInstance inst).lastABase + i₀) =
        d.mem ((MemLayout.ofInstance inst).lastABase + i₀))
    (hR2 : Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update d.mem ((MemLayout.ofInstance inst).vNextBase + v) 0)
        ((MemLayout.ofInstance inst).lastABase + i₀) (a + 1))
      ((MemLayout.ofInstance inst).bTrackBase + bNew) a)
      ((MemLayout.ofInstance inst).bHeadBase + bNew) (v + 1))
      ((MemLayout.ofInstance inst).bTailBase + bNew) (v + 1))
      ((MemLayout.ofInstance inst).bNextBase + bNew) 0
      ((MemLayout.ofInstance inst).aHeadBase + i₀) =
        d.mem ((MemLayout.ofInstance inst).aHeadBase + i₀))
    (hR3 : Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update d.mem ((MemLayout.ofInstance inst).vNextBase + v) 0)
        ((MemLayout.ofInstance inst).lastABase + i₀) (a + 1))
      ((MemLayout.ofInstance inst).bTrackBase + bNew) a)
      ((MemLayout.ofInstance inst).bHeadBase + bNew) (v + 1))
      ((MemLayout.ofInstance inst).bTailBase + bNew) (v + 1))
      ((MemLayout.ofInstance inst).bNextBase + bNew) 0
      ((MemLayout.ofInstance inst).aTailBase + i₀) = lastB + 1)
    (hFv : Fits w v) (hFv1 : Fits w (v + 1))
    (hFvx : Fits w ((MemLayout.ofInstance inst).vxBase + v))
    (hFvN : Fits w ((MemLayout.ofInstance inst).vNextBase + v))
    (hFlA : Fits w ((MemLayout.ofInstance inst).lastABase + i₀))
    (hFbN1 : Fits w (bNew + 1))
    (hFbTr : Fits w ((MemLayout.ofInstance inst).bTrackBase + bNew))
    (hFbH : Fits w ((MemLayout.ofInstance inst).bHeadBase + bNew))
    (hFbT : Fits w ((MemLayout.ofInstance inst).bTailBase + bNew))
    (hFbN : Fits w ((MemLayout.ofInstance inst).bNextBase + bNew))
    (hFaH : Fits w ((MemLayout.ofInstance inst).aHeadBase + i₀))
    (hFaT : Fits w ((MemLayout.ofInstance inst).aTailBase + i₀))
    (hFlB : Fits w lastB)
    (hFbNl : Fits w ((MemLayout.ofInstance inst).bNextBase + lastB))
    (hFcN : Fits w ((MemLayout.ofInstance inst).cNextBase + v)) :
    ∃ z, ExecWithin w phase2InnerBody d z 36 ∧
      BaseRegs (MemLayout.ofInstance inst) z ∧
      z.regs rS0 = a ∧ z.regs rS1 = a + 1 ∧ z.regs rS2 = s2 ∧ z.regs rS3 = s3 ∧
      z.regs rS5 = bNew + 1 ∧
      z.mem = Function.update (Function.update (Function.update (Function.update (Function.update
        (Function.update (Function.update (Function.update d.mem
          ((MemLayout.ofInstance inst).vNextBase + v) 0)
          ((MemLayout.ofInstance inst).lastABase + i₀) (a + 1))
        ((MemLayout.ofInstance inst).bTrackBase + bNew) a)
        ((MemLayout.ofInstance inst).bHeadBase + bNew) (v + 1))
        ((MemLayout.ofInstance inst).bTailBase + bNew) (v + 1))
        ((MemLayout.ofInstance inst).bNextBase + bNew) 0)
        ((MemLayout.ofInstance inst).aTailBase + i₀) (bNew + 1))
        ((MemLayout.ofInstance inst).bNextBase + lastB) (bNew + 1) ∧
      z.regs rS4 = z.mem ((MemLayout.ofInstance inst).cNextBase + v) := by
  refine WP.exists_execWithin ?_
  unfold phase2InnerBody
  wram_exec [hregs.hZero, hregs.hOne, hregs.hVx, hregs.hVNext, hregs.hLastA,
    hregs.hBTrack, hregs.hBHead, hregs.hBTail, hregs.hBNext, hregs.hAHead,
    hregs.hATail, hregs.hCNext, hrS0, hrS1, hrS2, hrS3, hrS4, hrS5,
    hvx, hR1, hlastA_ne, hR2, ha0, hR3]
  all_goals try (exfalso; simp only [Data.set_mem, Data.write_mem, hR1] at hc; exact hlastA_ne hc)
  all_goals try (exfalso; simp only [Data.set_mem, Data.write_mem, hR2] at hc; exact ha0 hc)
  all_goals try (simpa only [Data.set_mem, Data.write_mem, hR3, Nat.add_sub_cancel] using hFlB)
  all_goals try (simpa only [Data.set_mem, Data.write_mem, hR3, Nat.add_sub_cancel] using hFbNl)
  refine ⟨hregs.of_eq fun idx hidx ↦ by
      obtain ⟨h8, h7, h1, h3, h6, h2, h4, h5⟩ := phase2_ne_scratch hidx
      wram_simp [h1, h2, h3, h4, h5, h6, h7, h8],
    by wram_simp [hrS0], by wram_simp [hrS1], by wram_simp [hrS2], by wram_simp [hrS3],
    by wram_simp,
    by simp only [Data.set_mem, Data.write_mem, hR3, Nat.add_sub_cancel],
    by wram_simp⟩

end Phase2Steps

/-! ### 2. Invariant Preservation for `phase2InnerBody` (Three Cases) -/

section Phase2Inner

/-- Branch 1 of `phase2InnerBody`: `curTrackBucket ≠ []`, append `v` to the existing last bucket
`b₀` of `𝒜_{i₀}`. -/
private theorem phase2Inner_append {w : ℕ} (inst : Alg1Instance) {a : ℕ} (ha : a < inst.t)
    {j : ℕ} (hj : j < (inst.tracksH.tracks ⟨a, ha⟩).length)
    {pref rest : List (Fin inst.n)} {v : Fin inst.n}
    (hsplit : vertexList inst.vy ((inst.tracksH.tracks ⟨a, ha⟩)[j]'hj) = pref ++ v :: rest)
    {g : Phase2Ghost inst} {d : Data 40} (hfit : Fits w (MemLayout.ofInstance inst).wordBound)
    (hI : Phase2Inv inst a j pref g d)
    (hrS0 : d.regs rS0 = a) (hrS1 : d.regs rS1 = a + 1)
    (hrS2 : d.regs rS2 = csrTrackOffset inst.tracksH.tracks a + j)
    (hrS3 : d.regs rS3 = csrTrackOffset inst.tracksH.tracks (a + 1))
    (hrS4 : d.regs rS4 = v.val + 1)
    (hcur : curTrackBucket inst a j pref (inst.vx v) ≠ []) :
    ∃ g' z, ExecWithin w phase2InnerBody d z 36 ∧
      Phase2Inv inst a j (pref ++ [v]) g' z ∧
      z.regs rS0 = a ∧ z.regs rS1 = a + 1 ∧
      z.regs rS2 = csrTrackOffset inst.tracksH.tracks a + j ∧
      z.regs rS3 = csrTrackOffset inst.tracksH.tracks (a + 1) ∧
      z.regs rS4 = d.mem ((MemLayout.ofInstance inst).cNextBase + v.val) := by
  let i₀ : Fin inst.p := inst.vx v
  have hv_lt : v.val < inst.n := v.isLt
  have hi0_lt : i₀.val < inst.p := i₀.isLt
  have hfresh : ∀ b < g.numB, v ∉ g.bVerts b := hI.fresh_vertex ha hj hsplit
  have hnumB_lt : g.numB < inst.n := numB_lt_of_fresh hI.hb_nonempty hI.hb_disj hfresh
  have hvx_read : d.mem ((MemLayout.ofInstance inst).vxBase + v.val) = i₀.val := hI.hin.hvx v
  have hlastA_eq : d.mem ((MemLayout.ofInstance inst).lastABase + i₀.val) = a + 1 :=
    (hI.hlastA i₀).2.mpr hcur
  obtain ⟨b₀, hb0_last, hb0_lt, hb0_tr, hb0_verts⟩ := hI.last_bucket_eq ha hcur
  have hb0_lt_n : b₀ < inst.n := Nat.lt_trans hb0_lt hnumB_lt
  have haB_ne : g.aBuckets i₀ ≠ [] := by
    intro hnil; rw [hnil] at hb0_last; simp at hb0_last
  have hb0_mem : b₀ ∈ g.aBuckets i₀ := by
    rw [List.getLast?_eq_some_getLast haB_ne] at hb0_last
    rw [← Option.some.inj hb0_last]
    exact List.getLast_mem haB_ne
  have haTail_eq : d.mem ((MemLayout.ofInstance inst).aTailBase + i₀.val) = b₀ + 1 := by
    have h1 := holdsLinkedList_tail_eq_getLast (hI.haBuckets i₀) haB_ne
    rw [List.getLast?_eq_some_getLast haB_ne] at hb0_last
    rw [h1, Option.some.inj hb0_last]
  have hb0_verts_ne : (g.bVerts b₀).map Fin.val ≠ [] := by simp [hI.hb_nonempty b₀ hb0_lt]
  obtain ⟨lastV, hlastV_mem, hbTail_eq, _⟩ :=
    (hI.hbVerts b₀ hb0_lt).tail_mem_of_ne_nil hb0_verts_ne
  have hlastV_lt : lastV < inst.n := by
    rw [List.mem_map] at hlastV_mem; obtain ⟨u, _, rfl⟩ := hlastV_mem; exact u.isLt
  have hlastV_ne_v : lastV ≠ v.val := fun heq ↦ by
    rw [List.mem_map] at hlastV_mem; obtain ⟨u, hu, huv⟩ := hlastV_mem
    exact hfresh b₀ hb0_lt (Fin.ext (huv.trans heq) ▸ hu)
  obtain ⟨hFv, hFv1, hFvx, hFvN, hFlA, hFaT, hFb0, hFbT, hFlV, hFvNl, hFcN⟩ :=
    phase2_fits_append inst hfit hv_lt hi0_lt hb0_lt_n hlastV_lt
  obtain ⟨hlow, hbOther, hmbT_self, hmbT_ne, hmvN_last, hmvN_v, hmvN_other, hR1, hR2, hR3⟩ :=
    phase2_mem_append inst d.mem hv_lt hi0_lt hb0_lt_n hlastV_lt hlastV_ne_v
  obtain ⟨z, hexec, hzregs, hzs0, hzs1, hzs2, hzs3, hzs5, hzmem, hzs4⟩ :=
    phase2Inner_append_step inst hI.hregs hrS0 hrS1 hrS2 hrS3 hrS4 hI.hrS5
      hvx_read (hR1.trans hlastA_eq) (hR2.trans haTail_eq)
      (hR3.trans hbTail_eq) hFv hFv1 hFvx hFvN hFlA hFaT hFb0 hFbT hFlV hFvNl hFcN
  have hlow_z : ∀ addr, addr < (MemLayout.ofInstance inst).vNextBase → z.mem addr = d.mem addr :=
    fun addr hlt ↦ by rw [hzmem]; exact hlow addr hlt
  have hro : InputInMem inst z.mem ∧
      (∀ yv : Fin inst.m,
        HoldsLinkedList (MemLayout.ofInstance inst).cNextBase
          (z.mem ((MemLayout.ofInstance inst).cHeadBase + yv.val))
          (z.mem ((MemLayout.ofInstance inst).cTailBase + yv.val))
          ((vertexList inst.vy yv).map Fin.val) z.mem) ∧
      (∀ addr, (MemLayout.ofInstance inst).lHeadBase ≤ addr →
        addr < (MemLayout.ofInstance inst).cHeadBase → z.mem addr = 0) := by
    have hlt_a : (MemLayout.ofInstance inst).aHeadBase ≤ (MemLayout.ofInstance inst).vNextBase := by
      obtain ⟨_, _, _, _, _, _, _, h8, h9, h10, h11, _, _, _, _, _, _, _, _, _, _⟩ :=
        phase2_block_bounds inst
      omega
    exact frame_read_only hI fun addr hor ↦ hlow_z addr (by rcases hor with h | h <;> omega)
  have hcNext_lt : (MemLayout.ofInstance inst).cNextBase + v.val <
      (MemLayout.ofInstance inst).vNextBase := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, h11, _, _, _, _, _, _, _, _, _, _⟩ :=
      phase2_block_bounds inst
    omega
  have haHead_lt : ∀ i : Fin inst.p,
      (MemLayout.ofInstance inst).aHeadBase + i.val < (MemLayout.ofInstance inst).vNextBase ∧
      (MemLayout.ofInstance inst).aTailBase + i.val < (MemLayout.ofInstance inst).vNextBase ∧
      (MemLayout.ofInstance inst).lastABase + i.val < (MemLayout.ofInstance inst).vNextBase := by
    intro i
    obtain ⟨_, _, _, _, _, _, _, h8, h9, h10, h11, _, _, _, _, _, _, _, _, _, _⟩ :=
      phase2_block_bounds inst
    have := i.isLt; exact ⟨by omega, by omega, by omega⟩
  let g' : Phase2Ghost inst :=
    { numB := g.numB
      bTrack := g.bTrack
      bVerts := Function.update g.bVerts b₀ (g.bVerts b₀ ++ [v])
      aBuckets := g.aBuckets }
  refine ⟨g', z, hexec, ?_, hzs0, hzs1, hzs2, hzs3, hzs4.trans (hlow_z _ hcNext_lt)⟩
  refine
    { hregs := hzregs
      hin := hro.1
      hC := hro.2.1
      hzL := hro.2.2
      hrS5 := hzs5
      hbTrack_lt := hI.hbTrack_lt
      hbTrack := fun b hb ↦ by
        rw [hzmem, (hbOther b (Nat.lt_trans hb hnumB_lt)).1]; exact hI.hbTrack b hb
      hbVerts := fun b hb ↦ by
        have hb_n : b < inst.n := Nat.lt_trans hb hnumB_lt
        by_cases hbb : b = b₀
        · subst hbb
          simp only [g', Function.update_self, List.map_append, List.map_cons, List.map_nil]
          rw [hzmem, (hbOther b hb_n).2.1, hmbT_self]
          have hfr_map : v.val ∉ (g.bVerts b).map Fin.val := by
            rw [List.mem_map]; rintro ⟨u, hu, huv⟩; exact hfresh b hb (Fin.ext huv ▸ hu)
          have happ := (hI.hbVerts b hb).append_one_nonempty hb0_verts_ne hfr_map
            (List.Nodup.map Fin.val_injective (hI.hb_nodup b hb))
          have hsub : d.mem ((MemLayout.ofInstance inst).bTailBase + b) - 1 = lastV := by omega
          rw [hsub] at happ
          refine happ.frame fun u hu ↦ ?_
          have hu_lt : u < inst.n := by
            rw [List.mem_append, List.mem_map, List.mem_singleton] at hu
            rcases hu with ⟨w', _, rfl⟩ | rfl
            · exact w'.isLt
            · exact hv_lt
          by_cases hul : u = lastV
          · subst hul; rw [hmvN_last, Function.update_self]
          · by_cases huv : u = v.val
            · subst huv
              rw [hmvN_v, Function.update_of_ne (by omega), Function.update_self]
            · rw [hmvN_other u hu_lt hul huv, Function.update_of_ne (by omega),
                Function.update_of_ne (by omega)]
        · simp only [g', Function.update_of_ne hbb]
          rw [hzmem, (hbOther b hb_n).2.1, hmbT_ne b hb_n hbb]
          refine (hI.hbVerts b hb).frame fun u hu ↦ ?_
          rw [List.mem_map] at hu; obtain ⟨u', hu', rfl⟩ := hu
          have hu_ne_lastV : u'.val ≠ lastV := fun heq ↦ by
            rw [List.mem_map] at hlastV_mem; obtain ⟨w', hw', hweq⟩ := hlastV_mem
            exact hI.hb_disj b hb b₀ hb0_lt hbb u' hu' (Fin.ext (heq.trans hweq.symm) ▸ hw')
          have hu_ne_v : u'.val ≠ v.val := fun heq ↦ hfresh b hb (Fin.ext heq ▸ hu')
          exact hmvN_other u'.val u'.isLt hu_ne_lastV hu_ne_v
      haBuckets := fun i ↦ by
        rw [hlow_z _ (haHead_lt i).1, hlow_z _ (haHead_lt i).2.1]
        refine (hI.haBuckets i).frame fun b hb ↦ ?_
        rw [hzmem]; exact (hbOther b (Nat.lt_trans (hI.ha_lt i b hb) hnumB_lt)).2.2
      hlastA := fun i ↦ by
        rw [hlow_z _ (haHead_lt i).2.2]
        refine ⟨(hI.hlastA i).1, ?_⟩
        rw [curTrackBucket_append_singleton inst ha]
        by_cases hi : i₀ = i
        · subst hi; simp [i₀, hlastA_eq]
        · have hne_i : inst.vx v ≠ i := hi
          simp only [hne_i, ↓reduceIte]
          exact (hI.hlastA i).2
      hb_nonempty := fun b hb ↦ by
        by_cases hbb : b = b₀
        · subst hbb; simp [g']
        · simp only [g', Function.update_of_ne hbb]; exact hI.hb_nonempty b hb
      hb_nodup := fun b hb ↦ by
        by_cases hbb : b = b₀
        · subst hbb
          simp only [g', Function.update_self, List.nodup_append, List.nodup_singleton,
            List.mem_singleton, forall_eq, true_and]
          exact ⟨hI.hb_nodup b hb, fun u hu heq ↦ hfresh b hb (heq ▸ hu)⟩
        · simp only [g', Function.update_of_ne hbb]; exact hI.hb_nodup b hb
      hb_disj := fun b₁ hb₁ b₂ hb₂ hne u hu₁ hu₂ ↦ by
        by_cases h1 : b₁ = b₀
        · subst h1
          have h2 : b₂ ≠ b₁ := Ne.symm hne
          simp only [g', Function.update_self, Function.update_of_ne h2, List.mem_append,
            List.mem_singleton] at hu₁ hu₂
          rcases hu₁ with hu₁ | rfl
          · exact hI.hb_disj b₁ hb₁ b₂ hb₂ hne u hu₁ hu₂
          · exact hfresh b₂ hb₂ hu₂
        · by_cases h2 : b₂ = b₀
          · subst h2
            simp only [g', Function.update_self, Function.update_of_ne h1, List.mem_append,
              List.mem_singleton] at hu₁ hu₂
            rcases hu₂ with hu₂ | rfl
            · exact hI.hb_disj b₁ hb₁ b₂ hb₂ hne u hu₁ hu₂
            · exact hfresh b₁ hb₁ hu₁
          · simp only [g', Function.update_of_ne h1, Function.update_of_ne h2] at hu₁ hu₂
            exact hI.hb_disj b₁ hb₁ b₂ hb₂ hne u hu₁ hu₂
      ha_lt := hI.ha_lt
      ha_nodup := hI.ha_nodup
      ha_disj := hI.ha_disj
      hseen := hI.hseen
      hactive := fun i ↦ by
        by_cases hi : i = i₀
        · subst hi
          rw [expectedActive_append_self inst ha]
          simp only [hcur, ↓reduceIte]
          exact hI.hactive i₀
        · rw [expectedActive_append_of_ne inst ha j pref v hi]
          exact hI.hactive i
      hbucket := fun i b hb htr_lt ↦ by
        by_cases hbb : b = b₀
        · subst hbb
          have hi : i = i₀ := by
            by_contra hne_i; exact hI.ha_disj i i₀ hne_i b hb hb0_mem
          subst hi
          simp only [g', Function.update_self]
          rw [expectedBucket_eq_cur inst hb0_tr, curTrackBucket_append_singleton inst ha]
          simp [i₀, hb0_verts]
        · simp only [g', Function.update_of_ne hbb]
          rw [hI.hbucket i b hb htr_lt]
          have hne_or : i ≠ inst.vx v ∨ g.bTrack b ≠ a := by
            by_cases hi : i = i₀
            · subst hi; right; intro heq
              have hnd_act : ((g.aBuckets i₀).map g.bTrack).Nodup := by
                rw [hI.hactive i₀]
                exact List.Nodup.map Fin.val_injective (expectedActive_nodup inst a j pref i₀)
              change b ∈ g.aBuckets i₀ at hb
              obtain ⟨ix, hix, hgx⟩ := List.mem_iff_getElem.mp hb
              obtain ⟨iy, hiy, hgy⟩ := List.mem_iff_getElem.mp hb0_mem
              have hne_idx : ix ≠ iy := fun he ↦ hbb (by subst he; exact hgx.symm.trans hgy)
              have hpw := List.pairwise_iff_getElem.mp hnd_act
              rcases lt_or_gt_of_ne hne_idx with hlt | hgt
              · exact hpw ix iy (by simp [hix]) (by simp [hiy]) hlt
                  (by simp [hgx, hgy, heq, hb0_tr])
              · exact hpw iy ix (by simp [hiy]) (by simp [hix]) hgt
                  (by simp [hgx, hgy, heq, hb0_tr])
            · exact Or.inl hi
          exact (expectedBucket_append_of_ne inst ha j pref v i ⟨g.bTrack b, htr_lt⟩ hne_or).symm }

/-- Assemble `Phase2Inv` for Branches 2a and 2b from `NewBucketGhostOk` and the updated memory
fields. -/
private theorem phase2Inv_mk_new {inst : Alg1Instance} {a j : ℕ} {pref : List (Fin inst.n)}
    {v : Fin inst.n} {g' : Phase2Ghost inst} {z : Data 40}
    (hgok : NewBucketGhostOk inst a j pref v g')
    (hzregs : BaseRegs (MemLayout.ofInstance inst) z)
    (hro : InputInMem inst z.mem ∧
      (∀ yv : Fin inst.m,
        HoldsLinkedList (MemLayout.ofInstance inst).cNextBase
          (z.mem ((MemLayout.ofInstance inst).cHeadBase + yv.val))
          (z.mem ((MemLayout.ofInstance inst).cTailBase + yv.val))
          ((vertexList inst.vy yv).map Fin.val) z.mem) ∧
      (∀ addr, (MemLayout.ofInstance inst).lHeadBase ≤ addr →
        addr < (MemLayout.ofInstance inst).cHeadBase → z.mem addr = 0))
    (hzs5 : z.regs rS5 = g'.numB)
    (hbTrack : ∀ b < g'.numB, z.mem ((MemLayout.ofInstance inst).bTrackBase + b) = g'.bTrack b)
    (hbVerts : ∀ b < g'.numB,
      HoldsLinkedList (MemLayout.ofInstance inst).vNextBase
        (z.mem ((MemLayout.ofInstance inst).bHeadBase + b))
        (z.mem ((MemLayout.ofInstance inst).bTailBase + b))
        ((g'.bVerts b).map Fin.val) z.mem)
    (haBuckets : ∀ i : Fin inst.p,
      HoldsLinkedList (MemLayout.ofInstance inst).bNextBase
        (z.mem ((MemLayout.ofInstance inst).aHeadBase + i.val))
        (z.mem ((MemLayout.ofInstance inst).aTailBase + i.val))
        (g'.aBuckets i) z.mem)
    (hlastA : ∀ i : Fin inst.p,
      z.mem ((MemLayout.ofInstance inst).lastABase + i.val) ≤ a + 1 ∧
      (z.mem ((MemLayout.ofInstance inst).lastABase + i.val) = a + 1 ↔
        curTrackBucket inst a j (pref ++ [v]) i ≠ [])) :
    Phase2Inv inst a j (pref ++ [v]) g' z :=
  { hregs := hzregs, hin := hro.1, hC := hro.2.1, hzL := hro.2.2, hrS5 := hzs5,
    hbTrack_lt := hgok.hbTrack_lt, hbTrack := hbTrack, hbVerts := hbVerts,
    haBuckets := haBuckets, hlastA := hlastA,
    hb_nonempty := hgok.hb_nonempty, hb_nodup := hgok.hb_nodup, hb_disj := hgok.hb_disj,
    ha_lt := hgok.ha_lt, ha_nodup := hgok.ha_nodup, ha_disj := hgok.ha_disj,
    hseen := hgok.hseen, hactive := hgok.hactive, hbucket := hgok.hbucket }

/-- Branch 2a of `phase2InnerBody`: `curTrackBucket = []` and `aHead[i₀] = 0`. -/
private theorem phase2Inner_new_empty {w : ℕ} (inst : Alg1Instance) {a : ℕ} (ha : a < inst.t)
    {j : ℕ} (hj : j < (inst.tracksH.tracks ⟨a, ha⟩).length)
    {pref rest : List (Fin inst.n)} {v : Fin inst.n}
    (hsplit : vertexList inst.vy ((inst.tracksH.tracks ⟨a, ha⟩)[j]'hj) = pref ++ v :: rest)
    {g : Phase2Ghost inst} {d : Data 40} (hfit : Fits w (MemLayout.ofInstance inst).wordBound)
    (hI : Phase2Inv inst a j pref g d)
    (hrS0 : d.regs rS0 = a) (hrS1 : d.regs rS1 = a + 1)
    (hrS2 : d.regs rS2 = csrTrackOffset inst.tracksH.tracks a + j)
    (hrS3 : d.regs rS3 = csrTrackOffset inst.tracksH.tracks (a + 1))
    (hrS4 : d.regs rS4 = v.val + 1)
    (hcur : curTrackBucket inst a j pref (inst.vx v) = [])
    (ha0 : d.mem ((MemLayout.ofInstance inst).aHeadBase + (inst.vx v).val) = 0) :
    ∃ g' z, ExecWithin w phase2InnerBody d z 36 ∧
      Phase2Inv inst a j (pref ++ [v]) g' z ∧
      z.regs rS0 = a ∧ z.regs rS1 = a + 1 ∧
      z.regs rS2 = csrTrackOffset inst.tracksH.tracks a + j ∧
      z.regs rS3 = csrTrackOffset inst.tracksH.tracks (a + 1) ∧
      z.regs rS4 = d.mem ((MemLayout.ofInstance inst).cNextBase + v.val) := by
  let i₀ : Fin inst.p := inst.vx v
  let bNew : ℕ := g.numB
  have hv_lt : v.val < inst.n := v.isLt
  have hi0_lt : i₀.val < inst.p := i₀.isLt
  have hfresh : ∀ b < g.numB, v ∉ g.bVerts b := hI.fresh_vertex ha hj hsplit
  have hnumB_lt : bNew < inst.n := numB_lt_of_fresh hI.hb_nonempty hI.hb_disj hfresh
  have hvx_read : d.mem ((MemLayout.ofInstance inst).vxBase + v.val) = i₀.val := hI.hin.hvx v
  have hlastA_ne : d.mem ((MemLayout.ofInstance inst).lastABase + i₀.val) ≠ a + 1 := fun heq ↦
    (hI.hlastA i₀).2.mp heq hcur
  have hempty_a : g.aBuckets i₀ = [] := (hI.haBuckets i₀).head_eq_zero_iff.mp ha0
  have hgok := newBucketGhost_ok ha hI hfresh hcur
  obtain ⟨hFv, hFv1, hFvx, hFvN, hFlA, hFbN1, hFbTr, hFbH, hFbT, hFbN, hFaH, hFaT, _, _, hFcN⟩ :=
    phase2_fits_new inst hfit hv_lt hi0_lt hnumB_lt hnumB_lt
  obtain ⟨hR1, hR2, _⟩ := phase2_mid_reads_new inst d.mem (a := a) hv_lt hi0_lt hnumB_lt
  obtain ⟨hro_mem, ⟨hm_aT, hm_aH, hm_bN, hm_bT, hm_bH, hm_bTr, hm_lA, hm_vN⟩,
    hm_bOther, hm_vOther, hm_iOther⟩ :=
    phase2_mem_new_empty inst d.mem (a := a) hv_lt hi0_lt hnumB_lt
  obtain ⟨z, hexec, hzregs, hzs0, hzs1, hzs2, hzs3, hzs5, hzmem, hzs4⟩ :=
    phase2Inner_new_empty_step inst hI.hregs hrS0 hrS1 hrS2 hrS3 hrS4 hI.hrS5
      hvx_read hlastA_ne hR1 (hR2.trans ha0)
      hFv hFv1 hFvx hFvN hFlA hFbN1 hFbTr hFbH hFbT hFbN hFaH hFaT hFcN
  have hro := frame_read_only hI (mem' := z.mem) fun addr hor ↦ by
    rw [hzmem]; exact hro_mem addr hor
  have hcNext_in : (MemLayout.ofInstance inst).cNextBase ≤
      (MemLayout.ofInstance inst).cNextBase + v.val ∧
      (MemLayout.ofInstance inst).cNextBase + v.val < (MemLayout.ofInstance inst).vNextBase := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, h11, _, _, _, _, _, _, _, _, _, _⟩ :=
      phase2_block_bounds inst
    exact ⟨Nat.le_add_right _ _, by omega⟩
  let g' : Phase2Ghost inst :=
    { numB := bNew + 1
      bTrack := Function.update g.bTrack bNew a
      bVerts := Function.update g.bVerts bNew [v]
      aBuckets := Function.update g.aBuckets i₀ (g.aBuckets i₀ ++ [bNew]) }
  refine ⟨g', z, hexec, ?_, hzs0, hzs1, hzs2, hzs3,
    hzs4.trans (by rw [hzmem]; exact hro_mem _ (Or.inr hcNext_in))⟩
  refine phase2Inv_mk_new hgok hzregs hro hzs5 ?_ ?_ ?_ ?_
  · intro b hb
    change b < bNew + 1 at hb
    by_cases hbb : b = bNew
    · subst hbb; simp only [g', Function.update_self]; rw [hzmem, hm_bTr]
    · simp only [g', Function.update_of_ne hbb]
      rw [hzmem, (hm_bOther b (by omega) hbb).1]
      exact hI.hbTrack b (by omega)
  · intro b hb
    change b < bNew + 1 at hb
    by_cases hbb : b = bNew
    · subst hbb
      simp only [g', Function.update_self, List.map_cons, List.map_nil]
      rw [hzmem]; exact ⟨hm_bH, hm_bT, hm_vN⟩
    · simp only [g', Function.update_of_ne hbb]
      have hb_old : b < bNew := by omega
      rw [hzmem, (hm_bOther b (by omega) hbb).2.1, (hm_bOther b (by omega) hbb).2.2.1]
      refine (hI.hbVerts b hb_old).frame fun u hu ↦ ?_
      rw [List.mem_map] at hu; obtain ⟨u', hu', rfl⟩ := hu
      have hu_ne : u'.val ≠ v.val := fun heq ↦ hfresh b hb_old (Fin.ext heq ▸ hu')
      exact hm_vOther u'.val u'.isLt hu_ne
  · intro i
    by_cases hi : i = i₀
    · subst hi
      simp only [g', Function.update_self, hempty_a, List.nil_append]
      rw [hzmem]; exact ⟨hm_aH, hm_aT, hm_bN⟩
    · have hne_val : i.val ≠ i₀.val := fun hv' ↦ hi (Fin.ext hv')
      simp only [g', Function.update_of_ne hi]
      rw [hzmem, (hm_iOther i.val i.isLt hne_val).1, (hm_iOther i.val i.isLt hne_val).2.1]
      refine (hI.haBuckets i).frame fun b hb ↦ ?_
      have hb_lt := hI.ha_lt i b hb
      exact (hm_bOther b (Nat.lt_trans hb_lt hnumB_lt) (by omega)).2.2.2
  · intro i
    by_cases hi : i = i₀
    · subst hi
      rw [hzmem, hm_lA, curTrackBucket_append_singleton inst ha]; simp [i₀]
    · have hne_val : i.val ≠ i₀.val := fun hv' ↦ hi (Fin.ext hv')
      rw [hzmem, (hm_iOther i.val i.isLt hne_val).2.2, curTrackBucket_append_singleton inst ha]
      have hne_i : inst.vx v ≠ i := Ne.symm hi
      simp only [hne_i, ↓reduceIte]
      exact hI.hlastA i

/-- Branch 2b of `phase2InnerBody`: `curTrackBucket = []` and `aHead[i₀] ≠ 0`. -/
private theorem phase2Inner_new_nonempty {w : ℕ} (inst : Alg1Instance) {a : ℕ} (ha : a < inst.t)
    {j : ℕ} (hj : j < (inst.tracksH.tracks ⟨a, ha⟩).length)
    {pref rest : List (Fin inst.n)} {v : Fin inst.n}
    (hsplit : vertexList inst.vy ((inst.tracksH.tracks ⟨a, ha⟩)[j]'hj) = pref ++ v :: rest)
    {g : Phase2Ghost inst} {d : Data 40} (hfit : Fits w (MemLayout.ofInstance inst).wordBound)
    (hI : Phase2Inv inst a j pref g d)
    (hrS0 : d.regs rS0 = a) (hrS1 : d.regs rS1 = a + 1)
    (hrS2 : d.regs rS2 = csrTrackOffset inst.tracksH.tracks a + j)
    (hrS3 : d.regs rS3 = csrTrackOffset inst.tracksH.tracks (a + 1))
    (hrS4 : d.regs rS4 = v.val + 1)
    (hcur : curTrackBucket inst a j pref (inst.vx v) = [])
    (ha0 : d.mem ((MemLayout.ofInstance inst).aHeadBase + (inst.vx v).val) ≠ 0) :
    ∃ g' z, ExecWithin w phase2InnerBody d z 36 ∧
      Phase2Inv inst a j (pref ++ [v]) g' z ∧
      z.regs rS0 = a ∧ z.regs rS1 = a + 1 ∧
      z.regs rS2 = csrTrackOffset inst.tracksH.tracks a + j ∧
      z.regs rS3 = csrTrackOffset inst.tracksH.tracks (a + 1) ∧
      z.regs rS4 = d.mem ((MemLayout.ofInstance inst).cNextBase + v.val) := by
  let i₀ : Fin inst.p := inst.vx v
  let bNew : ℕ := g.numB
  have hv_lt : v.val < inst.n := v.isLt
  have hi0_lt : i₀.val < inst.p := i₀.isLt
  have hfresh : ∀ b < g.numB, v ∉ g.bVerts b := hI.fresh_vertex ha hj hsplit
  have hnumB_lt : bNew < inst.n := numB_lt_of_fresh hI.hb_nonempty hI.hb_disj hfresh
  have hvx_read : d.mem ((MemLayout.ofInstance inst).vxBase + v.val) = i₀.val := hI.hin.hvx v
  have hlastA_ne : d.mem ((MemLayout.ofInstance inst).lastABase + i₀.val) ≠ a + 1 := fun heq ↦
    (hI.hlastA i₀).2.mp heq hcur
  have hne_a : g.aBuckets i₀ ≠ [] := fun hempty ↦
    ha0 ((hI.haBuckets i₀).head_eq_zero_iff.mpr hempty)
  obtain ⟨lastB, hlastB_mem, haTail_eq, _⟩ := (hI.haBuckets i₀).tail_mem_of_ne_nil hne_a
  have hlastB_lt : lastB < bNew := hI.ha_lt i₀ lastB hlastB_mem
  have hgok := newBucketGhost_ok ha hI hfresh hcur
  obtain ⟨hFv, hFv1, hFvx, hFvN, hFlA, hFbN1, hFbTr, hFbH, hFbT, hFbN, hFaH, hFaT, hFlB, hFbNl,
    hFcN⟩ := phase2_fits_new inst hfit hv_lt hi0_lt hnumB_lt (Nat.lt_trans hlastB_lt hnumB_lt)
  obtain ⟨hR1, hR2, hR3⟩ := phase2_mid_reads_new inst d.mem (a := a) hv_lt hi0_lt hnumB_lt
  obtain ⟨hro_mem, ⟨hm_bN_last, hm_aT, hm_bN, hm_bT, hm_bH, hm_bTr, hm_lA, hm_vN⟩,
    hm_bOther, hm_bN_other, hm_vOther, hm_aH_all, hm_iOther⟩ :=
    phase2_mem_new_nonempty inst d.mem (a := a) hv_lt hi0_lt hnumB_lt hlastB_lt
  obtain ⟨z, hexec, hzregs, hzs0, hzs1, hzs2, hzs3, hzs5, hzmem, hzs4⟩ :=
    phase2Inner_new_nonempty_step inst hI.hregs hrS0 hrS1 hrS2 hrS3 hrS4 hI.hrS5
      hvx_read hlastA_ne ha0 hR1 hR2 (hR3.trans haTail_eq)
      hFv hFv1 hFvx hFvN hFlA hFbN1 hFbTr hFbH hFbT hFbN hFaH hFaT hFlB hFbNl hFcN
  have hro := frame_read_only hI (mem' := z.mem) fun addr hor ↦ by
    rw [hzmem]; exact hro_mem addr hor
  have hcNext_in : (MemLayout.ofInstance inst).cNextBase ≤
      (MemLayout.ofInstance inst).cNextBase + v.val ∧
      (MemLayout.ofInstance inst).cNextBase + v.val < (MemLayout.ofInstance inst).vNextBase := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, h11, _, _, _, _, _, _, _, _, _, _⟩ :=
      phase2_block_bounds inst
    exact ⟨Nat.le_add_right _ _, by omega⟩
  let g' : Phase2Ghost inst :=
    { numB := bNew + 1
      bTrack := Function.update g.bTrack bNew a
      bVerts := Function.update g.bVerts bNew [v]
      aBuckets := Function.update g.aBuckets i₀ (g.aBuckets i₀ ++ [bNew]) }
  refine ⟨g', z, hexec, ?_, hzs0, hzs1, hzs2, hzs3,
    hzs4.trans (by rw [hzmem]; exact hro_mem _ (Or.inr hcNext_in))⟩
  refine phase2Inv_mk_new hgok hzregs hro hzs5 ?_ ?_ ?_ ?_
  · intro b hb
    change b < bNew + 1 at hb
    by_cases hbb : b = bNew
    · subst hbb; simp only [g', Function.update_self]; rw [hzmem, hm_bTr]
    · simp only [g', Function.update_of_ne hbb]
      rw [hzmem, (hm_bOther b (by omega) hbb).1]
      exact hI.hbTrack b (by omega)
  · intro b hb
    change b < bNew + 1 at hb
    by_cases hbb : b = bNew
    · subst hbb
      simp only [g', Function.update_self, List.map_cons, List.map_nil]
      rw [hzmem]; exact ⟨hm_bH, hm_bT, hm_vN⟩
    · simp only [g', Function.update_of_ne hbb]
      have hb_old : b < bNew := by omega
      rw [hzmem, (hm_bOther b (by omega) hbb).2.1, (hm_bOther b (by omega) hbb).2.2]
      refine (hI.hbVerts b hb_old).frame fun u hu ↦ ?_
      rw [List.mem_map] at hu; obtain ⟨u', hu', rfl⟩ := hu
      have hu_ne : u'.val ≠ v.val := fun heq ↦ hfresh b hb_old (Fin.ext heq ▸ hu')
      exact hm_vOther u'.val u'.isLt hu_ne
  · intro i
    by_cases hi : i = i₀
    · subst hi
      simp only [g', Function.update_self]
      rw [hzmem, hm_aH_all i₀.val hi0_lt, hm_aT]
      have hfresh_b : bNew ∉ g.aBuckets i₀ := fun hm ↦ by
        have := hI.ha_lt i₀ bNew hm; omega
      have happ := (hI.haBuckets i₀).append_one_nonempty hne_a hfresh_b (hI.ha_nodup i₀)
      have hsub : d.mem ((MemLayout.ofInstance inst).aTailBase + i₀.val) - 1 = lastB := by
        omega
      rw [hsub] at happ
      refine happ.frame fun b hb ↦ ?_
      have hb_le : b ≤ bNew := by
        rw [List.mem_append, List.mem_singleton] at hb
        rcases hb with hb | rfl
        · have := hI.ha_lt i₀ b hb; omega
        · exact le_rfl
      by_cases hbl : b = lastB
      · subst hbl; rw [hm_bN_last, Function.update_self]
      · by_cases hbn : b = bNew
        · subst hbn
          rw [hm_bN, Function.update_of_ne (by omega), Function.update_self]
        · rw [hm_bN_other b (by omega) hbn hbl, Function.update_of_ne (by omega),
            Function.update_of_ne (by omega)]
    · have hne_val : i.val ≠ i₀.val := fun hv' ↦ hi (Fin.ext hv')
      simp only [g', Function.update_of_ne hi]
      rw [hzmem, hm_aH_all i.val i.isLt, (hm_iOther i.val i.isLt hne_val).1]
      refine (hI.haBuckets i).frame fun b hb ↦ ?_
      have hb_lt := hI.ha_lt i b hb
      have hb_ne_lastB : b ≠ lastB := fun heq ↦
        hI.ha_disj i i₀ hi b hb (heq ▸ hlastB_mem)
      exact hm_bN_other b (Nat.lt_trans hb_lt hnumB_lt) (by omega) hb_ne_lastB
  · intro i
    by_cases hi : i = i₀
    · subst hi
      rw [hzmem, hm_lA, curTrackBucket_append_singleton inst ha]; simp [i₀]
    · have hne_val : i.val ≠ i₀.val := fun hv' ↦ hi (Fin.ext hv')
      rw [hzmem, (hm_iOther i.val i.isLt hne_val).2, curTrackBucket_append_singleton inst ha]
      have hne_i : inst.vx v ≠ i := Ne.symm hi
      simp only [hne_i, ↓reduceIte]
      exact hI.hlastA i

/-- Unified single-step contract for `phase2InnerBody`. -/
private theorem phase2InnerBody_exec {w : ℕ} (inst : Alg1Instance) {a : ℕ} (ha : a < inst.t)
    {j : ℕ} (hj : j < (inst.tracksH.tracks ⟨a, ha⟩).length)
    {pref rest : List (Fin inst.n)} {v : Fin inst.n}
    (hsplit : vertexList inst.vy ((inst.tracksH.tracks ⟨a, ha⟩)[j]'hj) = pref ++ v :: rest)
    {g : Phase2Ghost inst} {d : Data 40} (hfit : Fits w (MemLayout.ofInstance inst).wordBound)
    (hI : Phase2Inv inst a j pref g d)
    (hrS0 : d.regs rS0 = a) (hrS1 : d.regs rS1 = a + 1)
    (hrS2 : d.regs rS2 = csrTrackOffset inst.tracksH.tracks a + j)
    (hrS3 : d.regs rS3 = csrTrackOffset inst.tracksH.tracks (a + 1))
    (hrS4 : d.regs rS4 = v.val + 1) :
    ∃ g' z, ExecWithin w phase2InnerBody d z 36 ∧
      Phase2Inv inst a j (pref ++ [v]) g' z ∧
      z.regs rS0 = a ∧ z.regs rS1 = a + 1 ∧
      z.regs rS2 = csrTrackOffset inst.tracksH.tracks a + j ∧
      z.regs rS3 = csrTrackOffset inst.tracksH.tracks (a + 1) ∧
      z.regs rS4 = d.mem ((MemLayout.ofInstance inst).cNextBase + v.val) := by
  by_cases hcur : curTrackBucket inst a j pref (inst.vx v) ≠ []
  · exact phase2Inner_append inst ha hj hsplit hfit hI hrS0 hrS1 hrS2 hrS3 hrS4 hcur
  · push Not at hcur
    by_cases ha0 : d.mem ((MemLayout.ofInstance inst).aHeadBase + (inst.vx v).val) = 0
    · exact phase2Inner_new_empty inst ha hj hsplit hfit hI hrS0 hrS1 hrS2 hrS3 hrS4 hcur ha0
    · exact phase2Inner_new_nonempty inst ha hj hsplit hfit hI hrS0 hrS1 hrS2 hrS3 hrS4 hcur ha0

end Phase2Inner

/-! ### 3. Nested Loops and Full Phase 2 Contract (`phase2Code_exec`) -/

section Phase2Loops

/-- Inner `while rZero < rS4` loop walking the suffix `rem` of `C_{T_a[j]}` in `38 * rem.length + 2`
instructions. -/
private theorem phase2InnerLoop_exec {w : ℕ} (inst : Alg1Instance) {a : ℕ} (ha : a < inst.t)
    {j : ℕ} (hj : j < (inst.tracksH.tracks ⟨a, ha⟩).length)
    (hfit : Fits w (MemLayout.ofInstance inst).wordBound) :
    ∀ (rem pref : List (Fin inst.n)) (tl : ℕ) (g : Phase2Ghost inst) (d : Data 40),
      vertexList inst.vy ((inst.tracksH.tracks ⟨a, ha⟩)[j]'hj) = pref ++ rem →
      Phase2Inv inst a j pref g d →
      HoldsLinkedList (MemLayout.ofInstance inst).cNextBase (d.regs rS4) tl
        (rem.map Fin.val) d.mem →
      d.regs rS0 = a → d.regs rS1 = a + 1 →
      d.regs rS2 = csrTrackOffset inst.tracksH.tracks a + j →
      d.regs rS3 = csrTrackOffset inst.tracksH.tracks (a + 1) →
      ∃ z, ExecWithin w (Code.loop (.lt rZero rS4) phase2InnerBody) d z (38 * rem.length + 2) ∧
        ∃ g', Phase2Inv inst a j (pref ++ rem) g' z ∧
          z.regs rS0 = a ∧ z.regs rS1 = a + 1 ∧
          z.regs rS2 = csrTrackOffset inst.tracksH.tracks a + j ∧
          z.regs rS3 = csrTrackOffset inst.tracksH.tracks (a + 1) := by
  intro rem
  induction rem with
  | nil =>
    intro pref tl g d _ hI hrem hrS0 hrS1 hrS2 hrS3
    have hrS4 : d.regs rS4 = 0 := hrem.1
    have hnot : ¬ (Cond.lt rZero rS4).Holds d := by
      simp [Cond.holds_lt, hI.hregs.hZero, hrS4]
    exact ⟨d, ExecWithin.loop_exit hnot, g, by simpa using hI, hrS0, hrS1, hrS2, hrS3⟩
  | cons v rest ih =>
    intro pref tl g d hsplit hI hrem hrS0 hrS1 hrS2 hrS3
    obtain ⟨hrS4, tl', hrest, _, _⟩ := hrem.cons_head
    have hcond : (Cond.lt rZero rS4).Holds d := by
      simp [Cond.holds_lt, hI.hregs.hZero, hrS4]
    obtain ⟨g₁, z₁, he₁, hI₁, hs0₁, hs1₁, hs2₁, hs3₁, hs4₁⟩ :=
      phase2InnerBody_exec inst ha hj hsplit hfit hI hrS0 hrS1 hrS2 hrS3 hrS4
    have hrest₁ : HoldsLinkedList (MemLayout.ofInstance inst).cNextBase
        (z₁.regs rS4) tl' (rest.map Fin.val) z₁.mem := by
      rw [hs4₁]
      have hagree : ∀ (l : List ℕ) (hd₁ tl₁ hd₂ tl₂ : ℕ) (m₁ m₂ : ℕ → ℕ),
          HoldsLinkedList (MemLayout.ofInstance inst).cNextBase hd₁ tl₁ l m₁ →
          HoldsLinkedList (MemLayout.ofInstance inst).cNextBase hd₂ tl₂ l m₂ →
          ∀ u ∈ l, m₁ ((MemLayout.ofInstance inst).cNextBase + u) =
            m₂ ((MemLayout.ofInstance inst).cNextBase + u) := by
        intro l
        induction l with
        | nil => intro _ _ _ _ _ _ _ _ u hu; simp at hu
        | cons x xs ihx =>
          intro hd₁ tl₁ hd₂ tl₂ m₁ m₂ h1 h2 u hu
          cases xs with
          | nil =>
            simp only [List.mem_singleton] at hu; subst hu
            exact h1.2.2.trans h2.2.2.symm
          | cons x' xs' =>
            simp only [List.mem_cons] at hu
            rcases hu with rfl | hu'
            · exact h1.2.1.trans h2.2.1.symm
            · exact ihx _ _ _ _ m₁ m₂ h1.2.2 h2.2.2 u (List.mem_cons.mpr hu')
      refine hrest.frame fun u hu ↦ ?_
      let y := (inst.tracksH.tracks ⟨a, ha⟩)[j]'hj
      have hu_full : u ∈ (vertexList inst.vy y).map Fin.val := by
        rw [hsplit, List.map_append, List.map_cons]
        exact List.mem_append_right _ (List.mem_cons_of_mem _ hu)
      exact hagree _ _ _ _ _ z₁.mem d.mem (hI₁.hC y) (hI.hC y) u hu_full
    have hsplit' : vertexList inst.vy ((inst.tracksH.tracks ⟨a, ha⟩)[j]'hj) =
        (pref ++ [v]) ++ rest := by simpa [List.append_assoc] using hsplit
    obtain ⟨z₂, he₂, g₂, hI₂, hs0₂, hs1₂, hs2₂, hs3₂⟩ :=
      ih (pref ++ [v]) tl' g₁ z₁ hsplit' hI₁ hrest₁ hs0₁ hs1₁ hs2₁ hs3₁
    refine ⟨z₂, (ExecWithin.loop_iter hcond he₁ he₂).mono ?_, g₂, ?_, hs0₂, hs1₂, hs2₂, hs3₂⟩
    · simp only [List.length_cons]; omega
    · simpa [List.append_assoc] using hI₂

/-- Middle loop body (`phase2MidBody`) on vertex `y = T_a[j]` runs in `38 * |C_y| + 7` instructions.
-/
private theorem phase2MidBody_exec {w : ℕ} (inst : Alg1Instance) {a : ℕ} (ha : a < inst.t)
    {j : ℕ} (hj : j < (inst.tracksH.tracks ⟨a, ha⟩).length)
    {g : Phase2Ghost inst} {d : Data 40} (hfit : Fits w (MemLayout.ofInstance inst).wordBound)
    (hI : Phase2Inv inst a j [] g d)
    (hrS0 : d.regs rS0 = a) (hrS1 : d.regs rS1 = a + 1)
    (hrS2 : d.regs rS2 = csrTrackOffset inst.tracksH.tracks a + j)
    (hrS3 : d.regs rS3 = csrTrackOffset inst.tracksH.tracks (a + 1)) :
    let y := (inst.tracksH.tracks ⟨a, ha⟩)[j]'hj
    ∃ g' z, ExecWithin w phase2MidBody d z (38 * (vertexList inst.vy y).length + 7) ∧
      Phase2Inv inst a (j + 1) [] g' z ∧
      z.regs rS0 = a ∧ z.regs rS1 = a + 1 ∧
      z.regs rS2 = csrTrackOffset inst.tracksH.tracks a + (j + 1) ∧
      z.regs rS3 = csrTrackOffset inst.tracksH.tracks (a + 1) := by
  let y : Fin inst.m := (inst.tracksH.tracks ⟨a, ha⟩)[j]'hj
  have hpos_lt : csrTrackOffset inst.tracksH.tracks a + j < inst.m := by
    have h1 := csrTrackOffset_succ inst.tracksH.tracks ha
    have hend := csrTrackOffset_end inst.tracksH
    have hle := csrTrackOffset_mono inst.tracksH.tracks (Nat.succ_le_of_lt ha) (Nat.le_refl _)
    rw [Nat.succ_eq_add_one] at hle
    omega
  have hy_lt : y.val < inst.m := y.isLt
  have htVert_read :
      d.mem ((MemLayout.ofInstance inst).tVertBase + (csrTrackOffset inst.tracksH.tracks a + j)) =
        y.val :=
    (hI.hin.htVert _ hpos_lt).trans (getElem_csrTrackVerts inst.tracksH.tracks ⟨a, ha⟩ hj _)
  have hfits :
      Fits w ((MemLayout.ofInstance inst).tVertBase + (csrTrackOffset inst.tracksH.tracks a + j)) ∧
      Fits w ((MemLayout.ofInstance inst).cHeadBase + y.val) ∧
      Fits w (csrTrackOffset inst.tracksH.tracks a + j + 1) := by
    obtain ⟨_, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, _, _, h20,
      _⟩ := phase2_block_bounds inst
    exact ⟨hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega)⟩
  obtain ⟨hF_tVert, hF_cHead, hF_pos1⟩ := hfits
  have hmain : ∃ z, ExecWithin w phase2MidBody d z (38 * (vertexList inst.vy y).length + 7) ∧
      (∃ g', Phase2Inv inst a (j + 1) [] g' z ∧
        z.regs rS0 = a ∧ z.regs rS1 = a + 1 ∧
        z.regs rS2 = csrTrackOffset inst.tracksH.tracks a + (j + 1) ∧
        z.regs rS3 = csrTrackOffset inst.tracksH.tracks (a + 1)) := by
    refine WP.exists_execWithin ?_
    unfold phase2MidBody
    wram_exec [hI.hregs.hTVert, hI.hregs.hCHead, hrS2, htVert_read]
    wram_call (phase2InnerLoop_exec inst ha hj hfit (vertexList inst.vy y) []
      (d.mem ((MemLayout.ofInstance inst).cTailBase + y.val)) g _ (by simp [y])
      ⟨hI.hregs.of_eq fun idx hidx ↦ by
        have h1 : idx ≠ rS9 := fun h ↦ by subst h; simp at hidx
        have h2 : idx ≠ rS6 := fun h ↦ by subst h; simp at hidx
        have h3 : idx ≠ rS4 := fun h ↦ by subst h; simp at hidx
        wram_simp [h1, h2, h3],
        hI.hin, hI.hC, hI.hzL, by wram_simp [hI.hrS5], hI.hbTrack_lt, hI.hbTrack,
        hI.hbVerts, hI.haBuckets, hI.hlastA, hI.hb_nonempty, hI.hb_nodup, hI.hb_disj, hI.ha_lt,
        hI.ha_nodup, hI.ha_disj, hI.hseen, hI.hactive, hI.hbucket⟩
      (by wram_simp; exact hI.hC y)
      (by wram_simp [hrS0]) (by wram_simp [hrS1]) (by wram_simp [hrS2]) (by wram_simp [hrS3]))
      with z₂ ⟨g₂, hI₂, hs0₂, hs1₂, hs2₂, hs3₂⟩
    have hI₂' : Phase2Inv inst a (j + 1) [] g₂ z₂ :=
      { hregs := hI₂.hregs
        hin := hI₂.hin
        hC := hI₂.hC
        hzL := hI₂.hzL
        hrS5 := hI₂.hrS5
        hbTrack_lt := hI₂.hbTrack_lt
        hbTrack := hI₂.hbTrack
        hbVerts := hI₂.hbVerts
        haBuckets := hI₂.haBuckets
        hlastA := fun i ↦ by
          have h := hI₂.hlastA i
          rwa [List.nil_append, curTrackBucket_succ_j inst ha hj i] at h
        hb_nonempty := hI₂.hb_nonempty
        hb_nodup := hI₂.hb_nodup
        hb_disj := hI₂.hb_disj
        ha_lt := hI₂.ha_lt
        ha_nodup := hI₂.ha_nodup
        ha_disj := hI₂.ha_disj
        hseen := hI₂.hseen
        hactive := fun i ↦ by
          have h := hI₂.hactive i
          rw [List.nil_append] at h
          rw [h, expectedActive_succ_j inst ha hj i]
        hbucket := fun i b hb htr ↦ by
          have h := hI₂.hbucket i b hb htr
          rw [List.nil_append] at h
          rw [h, expectedBucket_succ_j inst ha hj i] }
    wram_exec [hI₂'.hregs.hOne, hs2₂]
    refine ⟨g₂, ⟨hI₂'.hregs.of_eq fun idx hidx ↦ by
        have h1 : idx ≠ rS2 := fun h ↦ by subst h; simp at hidx
        wram_simp [h1],
        hI₂'.hin, hI₂'.hC, hI₂'.hzL, by wram_simp [hI₂'.hrS5], hI₂'.hbTrack_lt,
        hI₂'.hbTrack, hI₂'.hbVerts, hI₂'.haBuckets, hI₂'.hlastA, hI₂'.hb_nonempty, hI₂'.hb_nodup,
        hI₂'.hb_disj, hI₂'.ha_lt, hI₂'.ha_nodup, hI₂'.ha_disj, hI₂'.hseen, hI₂'.hactive,
        hI₂'.hbucket⟩,
      by wram_simp [hs0₂], by wram_simp [hs1₂], by wram_simp; omega, by wram_simp [hs3₂]⟩
  obtain ⟨z, hfull, g', hI', hs0', hs1', hs2', hs3'⟩ := hmain
  exact ⟨g', z, hfull, hI', hs0', hs1', hs2', hs3'⟩

/-- Middle `while rS2 < rS3` loop scanning the remaining `k` vertices of track `T_a` starting at
index `j` (`j + k = |T_a|`). -/
private theorem phase2MidLoop_exec {w : ℕ} (inst : Alg1Instance) {a : ℕ} (ha : a < inst.t)
    (hfit : Fits w (MemLayout.ofInstance inst).wordBound) :
    ∀ (k j : ℕ), j + k = (inst.tracksH.tracks ⟨a, ha⟩).length →
      ∀ (g : Phase2Ghost inst) (d : Data 40),
      Phase2Inv inst a j [] g d →
      d.regs rS0 = a → d.regs rS1 = a + 1 →
      d.regs rS2 = csrTrackOffset inst.tracksH.tracks a + j →
      d.regs rS3 = csrTrackOffset inst.tracksH.tracks (a + 1) →
      ∃ z, ExecWithin w (Code.loop (.lt rS2 rS3) phase2MidBody) d z
          (38 * (((inst.tracksH.tracks ⟨a, ha⟩).drop j).map
              fun y ↦ (vertexList inst.vy y).length).sum + 9 * k + 2) ∧
        ∃ g', Phase2Inv inst a (inst.tracksH.tracks ⟨a, ha⟩).length [] g' z ∧
          z.regs rS0 = a := by
  intro k
  induction k with
  | zero =>
    intro j hjk g d hI hrS0 _ hrS2 hrS3
    have hj_eq : j = (inst.tracksH.tracks ⟨a, ha⟩).length := by omega
    have hnot : ¬ (Cond.lt rS2 rS3).Holds d := by
      simp only [Cond.holds_lt, hrS2, hrS3, csrTrackOffset_succ _ ha, hj_eq]; omega
    exact ⟨d, (ExecWithin.loop_exit hnot).mono (by omega), g, hj_eq ▸ hI, hrS0⟩
  | succ k ih =>
    intro j hjk g d hI hrS0 hrS1 hrS2 hrS3
    have hj : j < (inst.tracksH.tracks ⟨a, ha⟩).length := by omega
    have hcond : (Cond.lt rS2 rS3).Holds d := by
      simp only [Cond.holds_lt, hrS2, hrS3, csrTrackOffset_succ _ ha]; omega
    obtain ⟨g₁, z₁, he₁, hI₁, hs0₁, hs1₁, hs2₁, hs3₁⟩ :=
      phase2MidBody_exec inst ha hj hfit hI hrS0 hrS1 hrS2 hrS3
    obtain ⟨z₂, he₂, g₂, hI₂, hs0₂⟩ :=
      ih (j + 1) (by omega) g₁ z₁ hI₁ hs0₁ hs1₁ hs2₁ hs3₁
    have hdrop : ((inst.tracksH.tracks ⟨a, ha⟩).drop j) =
        ((inst.tracksH.tracks ⟨a, ha⟩)[j]'hj) :: ((inst.tracksH.tracks ⟨a, ha⟩).drop (j + 1)) :=
      List.drop_eq_getElem_cons hj
    refine ⟨z₂, (ExecWithin.loop_iter hcond he₁ he₂).mono ?_, g₂, hI₂, hs0₂⟩
    rw [hdrop, List.map_cons, List.sum_cons]; omega

/-- Outer loop body (`phase2OuterBody`) on track `a < t`. -/
private theorem phase2OuterBody_exec {w : ℕ} (inst : Alg1Instance) {a : ℕ} (ha : a < inst.t)
    {g : Phase2Ghost inst} {d : Data 40} (hfit : Fits w (MemLayout.ofInstance inst).wordBound)
    (hI : Phase2Inv inst a 0 [] g d) (hrS0 : d.regs rS0 = a) :
    ∃ g' z, ExecWithin w phase2OuterBody d z
        (38 * ((inst.tracksH.tracks ⟨a, ha⟩).map fun y ↦ (vertexList inst.vy y).length).sum +
          9 * (inst.tracksH.tracks ⟨a, ha⟩).length + 8) ∧
      Phase2Inv inst (a + 1) 0 [] g' z ∧ z.regs rS0 = a + 1 := by
  have hfits : Fits w (a + 1) ∧ Fits w ((MemLayout.ofInstance inst).tOffBase + a) ∧
      Fits w ((MemLayout.ofInstance inst).tOffBase + (a + 1)) := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, _, h19, _,
      _⟩ := phase2_block_bounds inst
    exact ⟨hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega)⟩
  obtain ⟨hF_ap1, hF_tOff0, hF_tOff1⟩ := hfits
  have htOff0 : d.mem ((MemLayout.ofInstance inst).tOffBase + a) =
      csrTrackOffset inst.tracksH.tracks a := hI.hin.htOff a (by omega)
  have htOff1 : d.mem ((MemLayout.ofInstance inst).tOffBase + (a + 1)) =
      csrTrackOffset inst.tracksH.tracks (a + 1) := hI.hin.htOff (a + 1) (by omega)
  have hmain : ∃ z, ExecWithin w phase2OuterBody d z
      (38 * ((inst.tracksH.tracks ⟨a, ha⟩).map fun y ↦ (vertexList inst.vy y).length).sum +
        9 * (inst.tracksH.tracks ⟨a, ha⟩).length + 8) ∧
      ∃ g', Phase2Inv inst (a + 1) 0 [] g' z ∧ z.regs rS0 = a + 1 := by
    refine WP.exists_execWithin ?_
    unfold phase2OuterBody
    wram_exec [hI.hregs.hOne, hI.hregs.hTOff, hrS0, htOff0, htOff1]
    wram_call (phase2MidLoop_exec inst ha hfit (inst.tracksH.tracks ⟨a, ha⟩).length 0 (by omega) g _
      ⟨hI.hregs.of_eq fun idx hidx ↦ by
        have h1 : idx ≠ rS1 := fun h ↦ by subst h; simp at hidx
        have h2 : idx ≠ rS9 := fun h ↦ by subst h; simp at hidx
        have h3 : idx ≠ rS2 := fun h ↦ by subst h; simp at hidx
        have h4 : idx ≠ rS3 := fun h ↦ by subst h; simp at hidx
        wram_simp [h1, h2, h3, h4],
        hI.hin, hI.hC, hI.hzL, by wram_simp [hI.hrS5], hI.hbTrack_lt, hI.hbTrack,
        hI.hbVerts, hI.haBuckets, hI.hlastA, hI.hb_nonempty, hI.hb_nodup, hI.hb_disj, hI.ha_lt,
        hI.ha_nodup, hI.ha_disj, hI.hseen, hI.hactive, hI.hbucket⟩
      (by wram_simp [hrS0]) (by wram_simp) (by wram_simp) (by wram_simp))
      with z₂ ⟨g₂, hI₂, hs0₂⟩
    have hI₂' : Phase2Inv inst (a + 1) 0 [] g₂ z₂ :=
      { hregs := hI₂.hregs
        hin := hI₂.hin
        hC := hI₂.hC
        hzL := hI₂.hzL
        hrS5 := hI₂.hrS5
        hbTrack_lt := hI₂.hbTrack_lt
        hbTrack := hI₂.hbTrack
        hbVerts := hI₂.hbVerts
        haBuckets := hI₂.haBuckets
        hlastA := fun i ↦ by
          have hle := (hI₂.hlastA i).1
          refine ⟨by omega, ?_⟩
          simp only [curTrackBucket_zero, ne_eq, not_true_eq_false, iff_false]; omega
        hb_nonempty := hI₂.hb_nonempty
        hb_nodup := hI₂.hb_nodup
        hb_disj := hI₂.hb_disj
        ha_lt := hI₂.ha_lt
        ha_nodup := hI₂.ha_nodup
        ha_disj := hI₂.ha_disj
        hseen := hI₂.hseen
        hactive := fun i ↦ by rw [hI₂.hactive i, expectedActive_succ_a inst ha i]
        hbucket := fun i b hb htr ↦
          (hI₂.hbucket i b hb htr).trans (expectedBucket_succ_a inst ha i _) }
    wram_exec [hI₂'.hregs.hOne, hs0₂]
    simp only [List.drop_zero]
    refine ⟨by omega, g₂, ⟨hI₂'.hregs.of_eq fun idx hidx ↦ by
        have h1 : idx ≠ rS0 := fun h ↦ by subst h; simp at hidx
        wram_simp [h1],
        hI₂'.hin, hI₂'.hC, hI₂'.hzL, by wram_simp [hI₂'.hrS5], hI₂'.hbTrack_lt,
        hI₂'.hbTrack, hI₂'.hbVerts, hI₂'.haBuckets, hI₂'.hlastA, hI₂'.hb_nonempty, hI₂'.hb_nodup,
        hI₂'.hb_disj, hI₂'.ha_lt, hI₂'.ha_nodup, hI₂'.ha_disj, hI₂'.hseen, hI₂'.hactive,
        hI₂'.hbucket⟩, by wram_simp⟩
  obtain ⟨z, hfull, g', hI', hs0'⟩ := hmain
  exact ⟨g', z, hfull, hI', hs0'⟩

/-- Outer `while rS0 < rT` loop scanning the remaining `k` tracks starting at `a` (`a + k = t`). -/
private theorem phase2OuterLoop_exec {w : ℕ} (inst : Alg1Instance)
    (hfit : Fits w (MemLayout.ofInstance inst).wordBound) :
    ∀ (k a : ℕ), a + k = inst.t → ∀ (g : Phase2Ghost inst) (d : Data 40),
      Phase2Inv inst a 0 [] g d → d.regs rS0 = a →
      ∃ z, ExecWithin w (Code.loop (.lt rS0 rT) phase2OuterBody) d z
          (38 * (((List.finRange inst.t).drop a).map fun tr ↦
              ((inst.tracksH.tracks tr).map fun y ↦ (vertexList inst.vy y).length).sum).sum +
            9 * (((List.finRange inst.t).drop a).map fun tr ↦ (inst.tracksH.tracks tr).length).sum +
            10 * k + 2) ∧
        ∃ g', Phase2Inv inst inst.t 0 [] g' z := by
  intro k
  induction k with
  | zero =>
    intro a hak g d hI hrS0
    have ha_eq : a = inst.t := by omega
    have hnot : ¬ (Cond.lt rS0 rT).Holds d := by
      simp only [Cond.holds_lt, hrS0, hI.hregs.hT, MemLayout.ofInstance_t, ha_eq]; omega
    exact ⟨d, (ExecWithin.loop_exit hnot).mono (by omega), g, ha_eq ▸ hI⟩
  | succ k ih =>
    intro a hak g d hI hrS0
    have ha : a < inst.t := by omega
    have hcond : (Cond.lt rS0 rT).Holds d := by
      simp only [Cond.holds_lt, hrS0, hI.hregs.hT, MemLayout.ofInstance_t]; exact ha
    obtain ⟨g₁, z₁, he₁, hI₁, hs0₁⟩ := phase2OuterBody_exec inst ha hfit hI hrS0
    obtain ⟨z₂, he₂, g₂, hI₂⟩ := ih (a + 1) (by omega) g₁ z₁ hI₁ hs0₁
    have hdrop : (List.finRange inst.t).drop a =
        ⟨a, ha⟩ :: (List.finRange inst.t).drop (a + 1) := by
      rw [List.drop_eq_getElem_cons (by simp [ha])]; simp
    refine ⟨z₂, (ExecWithin.loop_iter hcond he₁ he₂).mono ?_, g₂, hI₂⟩
    rw [hdrop, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]; omega

/-- **Phase 2 contract (`phase2Code`)**: starting from the postcondition of Phase 1, `phase2Code`
constructs all nonempty buckets `B_{i,a}` and active lists `𝒜_i` in at most
`38 * n + 9 * m + 10 * t + 4` instructions. -/
theorem phase2Code_exec {w : ℕ} (inst : Alg1Instance) (x : Data 40)
    (hfit : Fits w (MemLayout.ofInstance inst).wordBound)
    (hregs : BaseRegs (MemLayout.ofInstance inst) x)
    (hin : InputInMem inst x.mem)
    (hC : ∀ yv : Fin inst.m,
      HoldsLinkedList (MemLayout.ofInstance inst).cNextBase
        (x.mem ((MemLayout.ofInstance inst).cHeadBase + yv.val))
        (x.mem ((MemLayout.ofInstance inst).cTailBase + yv.val))
        ((vertexList inst.vy yv).map Fin.val) x.mem)
    (hzL : ∀ a, (MemLayout.ofInstance inst).lHeadBase ≤ a →
      a < (MemLayout.ofInstance inst).cHeadBase → x.mem a = 0)
    (hzA : ∀ a, (MemLayout.ofInstance inst).aHeadBase ≤ a →
      a < (MemLayout.ofInstance inst).cNextBase → x.mem a = 0) :
    ∃ g y, ExecWithin w phase2Code x y (38 * inst.n + 9 * inst.m + 10 * inst.t + 4) ∧
      Phase2Post inst g y := by
  have hF0 : Fits w 0 := hfit.of_le (Nat.zero_le _)
  let g₀ : Phase2Ghost inst :=
    { numB := 0
      bTrack := fun _ ↦ 0
      bVerts := fun _ ↦ []
      aBuckets := fun _ ↦ [] }
  have hmain : ∃ y, ExecWithin w phase2Code x y (38 * inst.n + 9 * inst.m + 10 * inst.t + 4) ∧
      ∃ g, Phase2Post inst g y := by
    obtain ⟨_, _, _, _, _, _, _, h8, h9, h10, _, _, _, _, _, _, _, _, _, _, _⟩ :=
      phase2_block_bounds inst
    refine WP.exists_execWithin ?_
    unfold phase2Code
    wram_exec
    wram_call (phase2OuterLoop_exec inst hfit inst.t 0 (by omega) g₀ _
      { hregs := hregs.of_eq fun idx hidx ↦ by
          have h1 : idx ≠ rS0 := fun h ↦ by subst h; simp at hidx
          have h2 : idx ≠ rS5 := fun h ↦ by subst h; simp at hidx
          wram_simp [h1, h2]
        hin := hin
        hC := hC
        hzL := hzL
        hrS5 := by wram_simp [g₀]
        hbTrack_lt := fun _ hb ↦ absurd hb (Nat.not_lt_zero _)
        hbTrack := fun _ hb ↦ absurd hb (Nat.not_lt_zero _)
        hbVerts := fun _ hb ↦ absurd hb (Nat.not_lt_zero _)
        haBuckets := fun i ↦ by
          have hi_lt : i.val < inst.p := i.isLt
          have h1 : x.mem ((MemLayout.ofInstance inst).aHeadBase + i.val) = 0 :=
            hzA _ (by omega) (by omega)
          have h2 : x.mem ((MemLayout.ofInstance inst).aTailBase + i.val) = 0 :=
            hzA _ (by omega) (by omega)
          wram_simp [h1, h2]
          exact HoldsLinkedList.nil _ _
        hlastA := fun i ↦ by
          have hi_lt : i.val < inst.p := i.isLt
          have h1 : x.mem ((MemLayout.ofInstance inst).lastABase + i.val) = 0 :=
            hzA _ (by omega) (by omega)
          simp [h1, curTrackBucket_zero]
        hb_nonempty := fun _ hb ↦ absurd hb (Nat.not_lt_zero _)
        hb_nodup := fun _ hb ↦ absurd hb (Nat.not_lt_zero _)
        hb_disj := fun _ hb ↦ absurd hb (Nat.not_lt_zero _)
        ha_lt := fun _ _ hb ↦ by simp [g₀] at hb
        ha_nodup := fun _ ↦ List.nodup_nil
        ha_disj := fun _ _ _ _ hb ↦ by simp [g₀] at hb
        hseen := fun _ hb ↦ absurd hb (Nat.not_lt_zero _)
        hactive := fun i ↦ by simp [g₀, expectedActive_zero]
        hbucket := fun _ _ hb ↦ by simp [g₀] at hb }
      (by wram_simp))
      with y ⟨g, hIf⟩
    have hsum_v : (((List.finRange inst.t).drop 0).map fun tr ↦
        ((inst.tracksH.tracks tr).map fun yv ↦ (vertexList inst.vy yv).length).sum).sum =
        inst.n := by
      simpa only [List.drop_zero] using sum_vertexList_tracksH inst
    have hsum_m : (((List.finRange inst.t).drop 0).map fun tr ↦
        (inst.tracksH.tracks tr).length).sum = inst.m := by
      simpa only [List.drop_zero] using sum_tracksH_length_eq inst
    rw [hsum_v, hsum_m]
    exact ⟨by omega, g,
      { hregs := hIf.hregs
        hin := hIf.hin
        hzL := hIf.hzL
        hnumB_le := numB_le_of_disj hIf.hb_nonempty hIf.hb_disj
        hbTrack_lt := hIf.hbTrack_lt
        hbTrack := hIf.hbTrack
        hbVerts := hIf.hbVerts
        haBuckets := hIf.haBuckets
        hb_nonempty := hIf.hb_nonempty
        hb_nodup := hIf.hb_nodup
        hb_disj := hIf.hb_disj
        ha_lt := hIf.ha_lt
        ha_nodup := hIf.ha_nodup
        ha_disj := hIf.ha_disj
        hactive := fun i ↦ by rw [hIf.hactive i, expectedActive_end]
        hbucket := fun i b hb htr ↦ (hIf.hbucket i b hb htr).trans (expectedBucket_end inst i _) }⟩
  obtain ⟨y, hfull, g, hpost⟩ := hmain
  exact ⟨g, y, hfull, hpost⟩

end Phase2Loops

end Papers.arxiv_2608_27096
