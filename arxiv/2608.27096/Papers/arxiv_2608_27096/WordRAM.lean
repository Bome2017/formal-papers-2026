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

public import Papers.arxiv_2608_27096.WordRAMPhase2
public import Papers.arxiv_2608_27096.WordRAMPhase3
public import CslibFrontier.Computability.WordRAM.ListOutput

import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.PreservesMask
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Tactic.Linarith

/-!
# End-to-End Word-RAM Verification of Algorithm 1 (Section 4)

This module defines Phase 4 (`phase4Code`), assembles the complete fixed Word-RAM program
`alg1Program` for Algorithm 1 (`\label{alg:path-track-layout}`, `main.tex:486-540`), and verifies
its end-to-end correctness and linear time/space bounds:

- **Phase 4 (`phase4Code_exec`)**: streaming all `(2h + 1) * t` linked-list tracks into the
  contiguous length-prefixed CSR output array at `outHdrBase` in at most
  `8 * n + 9 * (2h + 1) * t + 9` instructions.
- **End-to-end contract (`alg1Program_computesListInTime`)**: the fixed width-independent program
  `alg1Program` (`¬ alg1Code.ReadsWidth`) computes `encodeAlg1Output inst` on every valid
  `Alg1Instance` in `alg1TimeBound inst + 1` instructions, matching the exact `O((2h + 1)t + p + m
  + n)` / `O(h * t + n)` time and space bounds (`main.tex:532`) and yielding the two-stage
  `O(n + h * r * t + f_t)` Theorem 1 bound (`main.tex:221, 271, 534-540`).

## Main definitions

- `phase4InnerBody`, `phase4OuterBody`, `phase4Code`: structured Word-RAM code for Phase 4.
- `alg1Code`, `alg1Program`: complete 40-register standard-basis Word-RAM program for Algorithm 1.
- `alg1TimeBound`: exact instruction budget across Phases 0–4 of `alg1Code`.

## Main results

- `phase4Code_exec`: verified contract for Phase 4.
- `alg1Code_exec`, `not_readsWidth_alg1Code`, `alg1Program_computesListInTime`,
  `alg1Program_computes_valid_trackLayout`: end-to-end fixed Word-RAM execution and track-layout
  correctness contracts for Algorithm 1.
- `alg1_time_space_linear`, `alg1_linear_time_space_of_nonempty`: explicit `O((2h + 1)t + p + m +
  n)` and `O(h * t + n)` time and space bounds (`main.tex:532`).
- `twoStage_wordRAM_time_bound`: two-stage `O(n + h * r * t + f_t)` Word-RAM time bound for
  Theorem 1 (`main.tex:221, 271, 534-540`).
-/

public section

open Cslib.WordRAM

namespace Papers.arxiv_2608_27096

/-! ### 0. Phase 4 and Complete Algorithm 1 Word-RAM Code -/

section Phase4Program

/-- Phase 4 inner loop body: emit vertex `v = rS4 - 1` into `outVert[rS5]` (`L502-503`). -/
@[expose] def phase4InnerBody : Code .standard 40 := ram[
  rS6 ← rS4 - rOne;
  rS9 ← rOutVert + rS5; *rS9 ← rS6;
  rS5 ← rS5 + rOne;
  rS9 ← rVNext + rS6; rS4 ← *rS9
]

/-- Phase 4 outer loop body: record `outOff[ℓ]` and emit track `L_ℓ` (`L502-503`). -/
@[expose] def phase4OuterBody : Code .standard 40 := ram[
  rS9 ← rOutOff + rS0; *rS9 ← rS5;
  rS9 ← rLHead + rS0; rS4 ← *rS9;
  while rZero < rS4 do [ ⟪phase4InnerBody⟫ ];
  rS0 ← rS0 + rOne
]

/-- Phase 4: scan tracks `L_0, ..., L_{(2h+1)t - 1}` into the CSR output array and write the
length prefix at `outHdr` (`L502-507`). -/
@[expose] def phase4Code : Code .standard 40 := ram[
  rS0 ← #0; rS5 ← #0;
  while rS0 < rNumL do [ ⟪phase4OuterBody⟫ ];
  rS9 ← rOutOff + rNumL; *rS9 ← rS5;
  rS10 ← rNumL + rOne;
  rS10 ← rS10 + rS5;
  *rOutHdr ← rS10
]

/-- Complete structured Word-RAM program implementing Algorithm 1. -/
@[expose] def alg1Code : Code .standard 40 :=
  .seq setupCode (.seq phase1Code (.seq phase2Code (.seq phase3Code phase4Code)))

/-- Fixed flat Word-RAM program implementing Algorithm 1 and returning the address `rOutHdr` of
the length-prefixed CSR output track layout. -/
@[expose] def alg1Program : Program .standard 40 :=
  alg1Code.program rOutHdr

end Phase4Program

/-! ### 1. Phase 4 Verification (`phase4Code_exec`) -/

section Phase4Proofs

/-- Output tracks function `algPathTrackLayout` specialized to `inst`. -/
private abbrev outTracksOf (inst : Alg1Instance) :
    Fin ((2 * inst.h + 1) * inst.t) → List (Fin inst.n) :=
  algPathTrackLayout inst.h inst.tracksH.tracks inst.vx inst.vy

/-- Total vertex count across all output tracks `L_ℓ` equals `inst.n`. -/
private theorem csrTrackOffset_out_end (inst : Alg1Instance) :
    csrTrackOffset (outTracksOf inst) ((2 * inst.h + 1) * inst.t) = inst.n := by
  let T := algPathTrackLayoutOrderedLists inst.h inst.tracksH inst.vx inst.vy
  simpa only [T, outTracksOf, algPathTrackLayoutOrderedLists_tracks] using csrTrackOffset_end T

/-- Sum of output track lengths over `List.finRange ((2h + 1) * t)` equals `inst.n`. -/
private theorem sum_outTracks_length_eq (inst : Alg1Instance) :
    ((List.finRange ((2 * inst.h + 1) * inst.t)).map fun ℓ ↦
        (outTracksOf inst ℓ).length).sum = inst.n := by
  have htake : ∀ k ≤ (2 * inst.h + 1) * inst.t,
      (((List.finRange ((2 * inst.h + 1) * inst.t)).take k).map fun ℓ ↦
          (outTracksOf inst ℓ).length).sum =
        csrTrackOffset (outTracksOf inst) k := by
    intro k
    induction k with
    | zero => intro _; simp [csrTrackOffset_zero]
    | succ k ih =>
      intro hk
      have hlt : k < (2 * inst.h + 1) * inst.t := by omega
      rw [List.take_succ_eq_append_getElem (by simp [hlt])]
      simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, Nat.add_zero, List.getElem_finRange, Fin.cast_mk, ih (Nat.le_of_lt hlt),
        csrTrackOffset_succ (outTracksOf inst) hlt]
  have hfull := htake ((2 * inst.h + 1) * inst.t) (Nat.le_refl _)
  rw [List.take_of_length_le (by simp)] at hfull
  exact hfull.trans (csrTrackOffset_out_end inst)

/-- Loop invariant for Phase 4 outer loop at track `ℓ ≤ (2h + 1) * t`. -/
private structure Phase4Inv (inst : Alg1Instance) (x₀ : Data 40) (ℓ : ℕ) (d : Data 40) : Prop where
  hregs : BaseRegs (MemLayout.ofInstance inst) d
  hkeep : ∀ addr, addr < (MemLayout.ofInstance inst).outHdrBase → d.mem addr = x₀.mem addr
  houtOff : ∀ k < ℓ,
    d.mem ((MemLayout.ofInstance inst).outOffBase + k) = csrTrackOffset (outTracksOf inst) k
  houtVert : ∀ j < csrTrackOffset (outTracksOf inst) ℓ,
    d.mem ((MemLayout.ofInstance inst).outVertBase + j) =
      (csrTrackVerts (outTracksOf inst)).getD j 0

/-- Inner `while rZero < rS4` loop of Phase 4 emitting suffix `rem` of track `L_ℓ` into
`outVert[pos .. pos + rem.length)` in `8 * rem.length + 2` instructions. -/
private theorem phase4InnerLoop_exec {w : ℕ} (inst : Alg1Instance) (x₀ : Data 40)
    (hfit : Fits w (MemLayout.ofInstance inst).wordBound)
    {ℓ : ℕ} (hℓ : ℓ < (2 * inst.h + 1) * inst.t) :
    ∀ (rem pref : List (Fin inst.n)) (tl : ℕ) (d : Data 40),
      outTracksOf inst ⟨ℓ, hℓ⟩ = pref ++ rem →
      BaseRegs (MemLayout.ofInstance inst) d →
      (∀ addr, addr < (MemLayout.ofInstance inst).outHdrBase → d.mem addr = x₀.mem addr) →
      (∀ k ≤ ℓ, d.mem ((MemLayout.ofInstance inst).outOffBase + k) =
        csrTrackOffset (outTracksOf inst) k) →
      (∀ j < csrTrackOffset (outTracksOf inst) ℓ + pref.length,
        d.mem ((MemLayout.ofInstance inst).outVertBase + j) =
          (csrTrackVerts (outTracksOf inst)).getD j 0) →
      HoldsLinkedList (MemLayout.ofInstance inst).vNextBase (d.regs rS4) tl
        (rem.map Fin.val) x₀.mem →
      d.regs rS0 = ℓ →
      d.regs rS5 = csrTrackOffset (outTracksOf inst) ℓ + pref.length →
      ∃ z, ExecWithin w (Code.loop (.lt rZero rS4) phase4InnerBody) d z (8 * rem.length + 2) ∧
        BaseRegs (MemLayout.ofInstance inst) z ∧
        (∀ addr, addr < (MemLayout.ofInstance inst).outHdrBase → z.mem addr = x₀.mem addr) ∧
        (∀ k ≤ ℓ, z.mem ((MemLayout.ofInstance inst).outOffBase + k) =
          csrTrackOffset (outTracksOf inst) k) ∧
        (∀ j < csrTrackOffset (outTracksOf inst) ℓ + (pref ++ rem).length,
          z.mem ((MemLayout.ofInstance inst).outVertBase + j) =
            (csrTrackVerts (outTracksOf inst)).getD j 0) ∧
        z.regs rS0 = ℓ ∧
        z.regs rS5 = csrTrackOffset (outTracksOf inst) ℓ + (pref ++ rem).length := by
  intro rem
  induction rem with
  | nil =>
    intro pref tl d _ hregs hkeep hoff hvert hrem hrS0 hrS5
    have hrS4 : d.regs rS4 = 0 := hrem.1
    have hnot : ¬ (Cond.lt rZero rS4).Holds d := by
      simp [Cond.holds_lt, hregs.hZero, hrS4]
    exact ⟨d, ExecWithin.loop_exit hnot, hregs, hkeep, hoff, by simpa using hvert, hrS0,
      by simpa using hrS5⟩
  | cons v rest ih =>
    intro pref tl d hsplit hregs hkeep hoff hvert hrem hrS0 hrS5
    obtain ⟨hrS4, tl', hrest, _, _⟩ := hrem.cons_head
    have hcond : (Cond.lt rZero rS4).Holds d := by
      simp [Cond.holds_lt, hregs.hZero, hrS4]
    have hpos_lt : csrTrackOffset (outTracksOf inst) ℓ + pref.length < inst.n := by
      have hlen : (outTracksOf inst ⟨ℓ, hℓ⟩).length = pref.length + 1 + rest.length := by
        rw [hsplit]; simp; omega
      have h1 := csrTrackOffset_succ (outTracksOf inst) hℓ
      have h2 := csrTrackOffset_mono (outTracksOf inst) (Nat.succ_le_of_lt hℓ) (Nat.le_refl _)
      rw [Nat.succ_eq_add_one, csrTrackOffset_out_end inst] at h2
      omega
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, _, hnL⟩ :=
      phase34_block_bounds inst
    have hv_lt : v.val < inst.n := v.isLt
    have hFv : Fits w v.val := hfit.of_le (by omega)
    have hF_ov : Fits w ((MemLayout.ofInstance inst).outVertBase +
        (csrTrackOffset (outTracksOf inst) ℓ + pref.length)) := hfit.of_le (by omega)
    have hF_pos1 : Fits w (csrTrackOffset (outTracksOf inst) ℓ + pref.length + 1) :=
      hfit.of_le (by omega)
    have hF_vN : Fits w ((MemLayout.ofInstance inst).vNextBase + v.val) := hfit.of_le (by omega)
    have hvN_eq : Function.update d.mem
        ((MemLayout.ofInstance inst).outVertBase +
          (csrTrackOffset (outTracksOf inst) ℓ + pref.length)) v.val
        ((MemLayout.ofInstance inst).vNextBase + v.val) =
        x₀.mem ((MemLayout.ofInstance inst).vNextBase + v.val) := by
      rw [Function.update_of_ne (by omega), hkeep _ (by omega)]
    have hstep : ∃ z₁, ExecWithin w phase4InnerBody d z₁ 6 ∧
        BaseRegs (MemLayout.ofInstance inst) z₁ ∧
        (∀ addr, addr < (MemLayout.ofInstance inst).outHdrBase → z₁.mem addr = x₀.mem addr) ∧
        (∀ k ≤ ℓ, z₁.mem ((MemLayout.ofInstance inst).outOffBase + k) =
          csrTrackOffset (outTracksOf inst) k) ∧
        (∀ j < csrTrackOffset (outTracksOf inst) ℓ + (pref ++ [v]).length,
          z₁.mem ((MemLayout.ofInstance inst).outVertBase + j) =
            (csrTrackVerts (outTracksOf inst)).getD j 0) ∧
        z₁.regs rS0 = ℓ ∧
        z₁.regs rS5 = csrTrackOffset (outTracksOf inst) ℓ + (pref ++ [v]).length ∧
        z₁.regs rS4 = x₀.mem ((MemLayout.ofInstance inst).vNextBase + v.val) := by
      refine WP.exists_execWithin ?_
      unfold phase4InnerBody
      wram_exec [hregs.hOne, hregs.hOutVert, hregs.hVNext, hrS0, hrS4, hrS5, hvN_eq]
      refine ⟨hregs.of_eq fun idx hidx ↦ by
          have h1' : idx ≠ rS6 := fun h ↦ by subst h; simp at hidx
          have h2' : idx ≠ rS9 := fun h ↦ by subst h; simp at hidx
          have h3' : idx ≠ rS5 := fun h ↦ by subst h; simp at hidx
          have h4' : idx ≠ rS4 := fun h ↦ by subst h; simp at hidx
          wram_simp [h1', h2', h3', h4'],
        fun addr hlt ↦ by
          simp only [Data.set_mem, Data.write_mem]
          rw [Function.update_of_ne (by omega), hkeep addr hlt],
        fun k hk ↦ by
          simp only [Data.set_mem, Data.write_mem]
          rw [Function.update_of_ne (by omega), hoff k hk],
        fun j hj ↦ by
          simp only [List.length_append, List.length_singleton] at hj
          simp only [Data.set_mem, Data.write_mem]
          by_cases hjeq : j = csrTrackOffset (outTracksOf inst) ℓ + pref.length
          · subst hjeq
            rw [Function.update_self]
            have hT_len : (csrTrackVerts (outTracksOf inst)).length = inst.n := by
              let T := algPathTrackLayoutOrderedLists inst.h inst.tracksH inst.vx inst.vy
              simpa only [T, outTracksOf, algPathTrackLayoutOrderedLists_tracks] using
                length_csrTrackVerts T
            have hj_len : csrTrackOffset (outTracksOf inst) ℓ + pref.length <
                (csrTrackVerts (outTracksOf inst)).length := hT_len.symm ▸ hpos_lt
            have hget_len : pref.length < (outTracksOf inst ⟨ℓ, hℓ⟩).length := by
              rw [hsplit]; simp
            have hget_v : (outTracksOf inst ⟨ℓ, hℓ⟩)[pref.length]'hget_len = v := by
              simp [hsplit]
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_len, Option.getD_some,
              getElem_csrTrackVerts (outTracksOf inst) ⟨ℓ, hℓ⟩ hget_len hj_len, hget_v]
          · rw [Function.update_of_ne (by omega), hvert j (by omega)],
        by wram_simp [hrS0], by wram_simp; simp; omega,
        by wram_simp [hvN_eq]; exact hkeep _ (by omega)⟩
    obtain ⟨z₁, he₁, hr₁, hk₁, ho₁, hv₁, hs0₁, hs5₁, hs4₁⟩ := hstep
    have hsplit' : outTracksOf inst ⟨ℓ, hℓ⟩ = (pref ++ [v]) ++ rest := by
      simpa [List.append_assoc] using hsplit
    obtain ⟨z₂, he₂, hr₂, hk₂, ho₂, hv₂, hs0₂, hs5₂⟩ :=
      ih (pref ++ [v]) tl' z₁ hsplit' hr₁ hk₁ ho₁ hv₁ (hs4₁ ▸ hrest) hs0₁ hs5₁
    refine ⟨z₂, (ExecWithin.loop_iter hcond he₁ he₂).mono ?_, hr₂, hk₂, ho₂, ?_, hs0₂, ?_⟩
    · simp only [List.length_cons]; omega
    · simpa [List.append_assoc] using hv₂
    · simpa [List.append_assoc] using hs5₂

/-- Outer loop body (`phase4OuterBody`) emitting track `L_ℓ`. -/
private theorem phase4OuterBody_exec {w : ℕ} (inst : Alg1Instance) (x₀ : Data 40)
    (hP : Phase3Post inst x₀) (hfit : Fits w (MemLayout.ofInstance inst).wordBound)
    {ℓ : ℕ} (hℓ : ℓ < (2 * inst.h + 1) * inst.t) {d : Data 40}
    (hI : Phase4Inv inst x₀ ℓ d) (hrS0 : d.regs rS0 = ℓ)
    (hrS5 : d.regs rS5 = csrTrackOffset (outTracksOf inst) ℓ) :
    ∃ z, ExecWithin w phase4OuterBody d z (8 * (outTracksOf inst ⟨ℓ, hℓ⟩).length + 7) ∧
      Phase4Inv inst x₀ (ℓ + 1) z ∧ z.regs rS0 = ℓ + 1 ∧
      z.regs rS5 = csrTrackOffset (outTracksOf inst) (ℓ + 1) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, _, hnL⟩ :=
    phase34_block_bounds inst
  have hF_oo : Fits w ((MemLayout.ofInstance inst).outOffBase + ℓ) := hfit.of_le (by omega)
  have hF_lH : Fits w ((MemLayout.ofInstance inst).lHeadBase + ℓ) := hfit.of_le (by omega)
  have hF_l1 : Fits w (ℓ + 1) := hfit.of_le (by omega)
  have hlH_eq : Function.update d.mem ((MemLayout.ofInstance inst).outOffBase + ℓ)
      (csrTrackOffset (outTracksOf inst) ℓ) ((MemLayout.ofInstance inst).lHeadBase + ℓ) =
      x₀.mem ((MemLayout.ofInstance inst).lHeadBase + ℓ) := by
    rw [Function.update_of_ne (by omega), hI.hkeep _ (by omega)]
  refine WP.exists_execWithin ?_
  unfold phase4OuterBody
  wram_exec [hI.hregs.hOne, hI.hregs.hOutOff, hI.hregs.hLHead, hrS0, hrS5, hlH_eq]
  wram_call (phase4InnerLoop_exec inst x₀ hfit hℓ (outTracksOf inst ⟨ℓ, hℓ⟩) []
    (x₀.mem ((MemLayout.ofInstance inst).lTailBase + ℓ)) _ rfl
    (hI.hregs.of_eq fun idx hidx ↦ by
      have h1' : idx ≠ rS9 := fun h ↦ by subst h; simp at hidx
      have h2' : idx ≠ rS4 := fun h ↦ by subst h; simp at hidx
      wram_simp [h1', h2'])
    (fun addr hlt ↦ by
      simp only [Data.set_mem, Data.write_mem]
      rw [Function.update_of_ne (by omega), hI.hkeep addr hlt])
    (fun k hk ↦ by
      simp only [Data.set_mem, Data.write_mem]
      by_cases hkeq : k = ℓ
      · subst hkeq; rw [Function.update_self]
      · rw [Function.update_of_ne (by omega), hI.houtOff k (by omega)])
    (fun j hj ↦ by
      simp only [List.length_nil, Nat.add_zero] at hj
      simp only [Data.set_mem, Data.write_mem]
      rw [Function.update_of_ne (by omega), hI.houtVert j hj])
    (by
      wram_simp [hlH_eq]
      rw [hI.hkeep _ (by omega)]
      exact hP.hL ⟨ℓ, hℓ⟩)
    (by wram_simp [hrS0]) (by wram_simp [hrS5]; simp))
    with z₂ ⟨hr₂, hk₂, ho₂, hv₂, hs0₂, hs5₂⟩
  wram_exec [hr₂.hOne, hs0₂]
  have hsucc := csrTrackOffset_succ (outTracksOf inst) hℓ
  refine ⟨?_, by wram_simp, by wram_simp [hs5₂]; simp [hsucc]⟩
  exact
    { hregs := hr₂.of_eq fun idx hidx ↦ by
        have h1' : idx ≠ rS0 := fun h ↦ by subst h; simp at hidx
        wram_simp [h1']
      hkeep := hk₂
      houtOff := fun k hk ↦ ho₂ k (Nat.le_of_lt_succ hk)
      houtVert := fun j hj ↦ by
        rw [hsucc] at hj
        exact hv₂ j (by simpa using hj) }

/-- Outer `while rS0 < rNumL` loop of Phase 4. -/
private theorem phase4OuterLoop_exec {w : ℕ} (inst : Alg1Instance) (x₀ : Data 40)
    (hP : Phase3Post inst x₀) (hfit : Fits w (MemLayout.ofInstance inst).wordBound) :
    ∀ (k ℓ : ℕ), ℓ + k = (2 * inst.h + 1) * inst.t → ∀ (d : Data 40),
      Phase4Inv inst x₀ ℓ d → d.regs rS0 = ℓ →
      d.regs rS5 = csrTrackOffset (outTracksOf inst) ℓ →
      ∃ z, ExecWithin w (Code.loop (.lt rS0 rNumL) phase4OuterBody) d z
          (8 * (((List.finRange ((2 * inst.h + 1) * inst.t)).drop ℓ).map fun tr ↦
              (outTracksOf inst tr).length).sum + 9 * k + 2) ∧
        Phase4Inv inst x₀ ((2 * inst.h + 1) * inst.t) z ∧
        z.regs rS5 = csrTrackOffset (outTracksOf inst) ((2 * inst.h + 1) * inst.t) := by
  intro k
  induction k with
  | zero =>
    intro ℓ hℓk d hI hrS0 hrS5
    have hℓ_eq : ℓ = (2 * inst.h + 1) * inst.t := by omega
    have hnot : ¬ (Cond.lt rS0 rNumL).Holds d := by
      have hnL : (MemLayout.ofInstance inst).numL = (2 * inst.h + 1) * inst.t := by
        rw [MemLayout.numL_eq, MemLayout.modK_eq]; rfl
      simp only [Cond.holds_lt, hrS0, hI.hregs.hNumL, hnL, hℓ_eq]; omega
    exact ⟨d, (ExecWithin.loop_exit hnot).mono (by omega), hℓ_eq ▸ hI, hℓ_eq ▸ hrS5⟩
  | succ k ih =>
    intro ℓ hℓk d hI hrS0 hrS5
    have hℓ : ℓ < (2 * inst.h + 1) * inst.t := by omega
    have hcond : (Cond.lt rS0 rNumL).Holds d := by
      have hnL : (MemLayout.ofInstance inst).numL = (2 * inst.h + 1) * inst.t := by
        rw [MemLayout.numL_eq, MemLayout.modK_eq]; rfl
      simp only [Cond.holds_lt, hrS0, hI.hregs.hNumL, hnL]; exact hℓ
    obtain ⟨z₁, he₁, hI₁, hs0₁, hs5₁⟩ := phase4OuterBody_exec inst x₀ hP hfit hℓ hI hrS0 hrS5
    obtain ⟨z₂, he₂, hI₂, hs5₂⟩ := ih (ℓ + 1) (by omega) z₁ hI₁ hs0₁ hs5₁
    have hdrop : (List.finRange ((2 * inst.h + 1) * inst.t)).drop ℓ =
        ⟨ℓ, hℓ⟩ :: (List.finRange ((2 * inst.h + 1) * inst.t)).drop (ℓ + 1) := by
      rw [List.drop_eq_getElem_cons (by simp [hℓ])]; simp
    refine ⟨z₂, (ExecWithin.loop_iter hcond he₁ he₂).mono ?_, hI₂, hs5₂⟩
    rw [hdrop, List.map_cons, List.sum_cons]; omega

/-- **Phase 4 contract (`phase4Code`)**: starting from `Phase3Post`, `phase4Code` emits the
length-prefixed CSR output track layout `encodeAlg1Output inst` at `rOutHdr` in at most
`8 * n + 9 * (2h + 1) * t + 9` instructions. -/
theorem phase4Code_exec {w : ℕ} (inst : Alg1Instance) (x : Data 40)
    (hfit : Fits w (MemLayout.ofInstance inst).wordBound) (hP : Phase3Post inst x) :
    ∃ y, ExecWithin w phase4Code x y (8 * inst.n + 9 * ((2 * inst.h + 1) * inst.t) + 9) ∧
      outputList y.mem (y.regs rOutHdr) = encodeAlg1Output inst ∧
      Fits w (y.regs rOutHdr + (encodeAlg1Output inst).length) := by
  have hF0 : Fits w 0 := hfit.of_le (Nat.zero_le _)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, _, hnL⟩ :=
    phase34_block_bounds inst
  have hF_end : Fits w ((MemLayout.ofInstance inst).outOffBase +
      (MemLayout.ofInstance inst).numL) := hfit.of_le (by omega)
  have hF_n1 : Fits w ((MemLayout.ofInstance inst).numL + 1) := hfit.of_le (by omega)
  have hF_len : Fits w ((MemLayout.ofInstance inst).numL + 1 + inst.n) := hfit.of_le (by omega)
  refine WP.exists_execWithin ?_
  unfold phase4Code
  wram_exec
  wram_call (phase4OuterLoop_exec inst x hP hfit ((2 * inst.h + 1) * inst.t) 0 (by omega) _
    { hregs := hP.hregs.of_eq fun idx hidx ↦ by
        have h1' : idx ≠ rS0 := fun h ↦ by subst h; simp at hidx
        have h2' : idx ≠ rS5 := fun h ↦ by subst h; simp at hidx
        wram_simp [h1', h2']
      hkeep := fun _ _ ↦ rfl
      houtOff := fun _ hk ↦ absurd hk (Nat.not_lt_zero _)
      houtVert := fun _ hj ↦ by simp [csrTrackOffset_zero] at hj }
    (by wram_simp) (by wram_simp [csrTrackOffset_zero]))
    with z ⟨hIz, hs5z⟩
  rw [csrTrackOffset_out_end inst] at hs5z
  wram_exec [hIz.hregs.hOne, hIz.hregs.hOutOff, hIz.hregs.hNumL, hIz.hregs.hOutHdr, hs5z]
  have hsum := sum_outTracks_length_eq inst
  simp only [List.drop_zero, hsum]
  have hrOut : ((((z.set rS9 ((MemLayout.ofInstance inst).outOffBase +
      (MemLayout.ofInstance inst).numL)).write
        ((MemLayout.ofInstance inst).outOffBase + (MemLayout.ofInstance inst).numL) inst.n).set
      rS10 ((MemLayout.ofInstance inst).numL + 1)).set
      rS10 ((MemLayout.ofInstance inst).numL + 1 + inst.n) |>.write
        (MemLayout.ofInstance inst).outHdrBase
        ((MemLayout.ofInstance inst).numL + 1 + inst.n)).regs rOutHdr =
      (MemLayout.ofInstance inst).outHdrBase := by
    wram_simp [hIz.hregs.hOutHdr]
  refine ⟨by omega, ?_, ?_⟩
  · rw [outputList_eq_iff, hrOut]
    refine ⟨?_, ?_⟩
    · simp only [Data.set_mem, Data.write_mem, Function.update_self, length_encodeAlg1Output, hnL]
    · rw [encodeAlg1Output_eq, h14]
      refine Block.HoldsList.append ?_ ?_
      · intro ⟨k, hk⟩
        simp only [List.length_map, List.length_range] at hk
        simp only [Block.read, Data.set_mem, Data.write_mem]
        change Function.update
            (Function.update z.mem
              ((MemLayout.ofInstance inst).outOffBase + (MemLayout.ofInstance inst).numL) inst.n)
            (MemLayout.ofInstance inst).outHdrBase ((MemLayout.ofInstance inst).numL + 1 + inst.n)
            ((MemLayout.ofInstance inst).outOffBase + k) =
          ((List.range ((2 * inst.h + 1) * inst.t + 1)).map
            (csrTrackOffset (outTracksOf inst)))[k]'(by simp [hk])
        simp only [List.getElem_map, List.getElem_range]
        rw [Function.update_of_ne (by omega)]
        by_cases hkl : k = (2 * inst.h + 1) * inst.t
        · subst hkl
          rw [hnL, Function.update_self, csrTrackOffset_out_end inst]
        · rw [Function.update_of_ne (by omega)]
          exact hIz.houtOff k (by omega)
      · have hbase : (MemLayout.ofInstance inst).outOffBase +
            ((List.range ((2 * inst.h + 1) * inst.t + 1)).map
              (csrTrackOffset (outTracksOf inst))).length =
            (MemLayout.ofInstance inst).outVertBase := by
          simp only [List.length_map, List.length_range]; omega
        rw [hbase]
        intro ⟨j, hj⟩
        have hT_len : (csrTrackVerts (outTracksOf inst)).length = inst.n := by
          let T := algPathTrackLayoutOrderedLists inst.h inst.tracksH inst.vx inst.vy
          simpa only [T, outTracksOf, algPathTrackLayoutOrderedLists_tracks] using
            length_csrTrackVerts T
        have hj_n : j < inst.n := hT_len ▸ hj
        simp only [Block.read, Data.set_mem, Data.write_mem]
        change Function.update
            (Function.update z.mem
              ((MemLayout.ofInstance inst).outOffBase + (MemLayout.ofInstance inst).numL) inst.n)
            (MemLayout.ofInstance inst).outHdrBase ((MemLayout.ofInstance inst).numL + 1 + inst.n)
            ((MemLayout.ofInstance inst).outVertBase + j) =
          (csrTrackVerts (outTracksOf inst))[j]'hj
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        have hv := hIz.houtVert j (by rw [csrTrackOffset_out_end inst]; exact hj_n)
        simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] using
          hv
  · rw [hrOut, length_encodeAlg1Output]
    exact hfit.of_le (by omega)

end Phase4Proofs

/-! ### 4. End-to-End Word-RAM Contracts and Asymptotic Bounds (Section 4) -/

section EndToEnd

/-- Exact worst-case Word-RAM instruction budget of `alg1Code` across Phases 0–4. -/
@[expose] def alg1TimeBound (inst : Alg1Instance) : ℕ :=
  17 * ((2 * inst.h + 1) * inst.t) + 10 * inst.t + 21 * inst.p + 17 * inst.m + 90 * inst.n + 61

/-- `alg1Code` never executes the word-width query instruction (`Op.width`). -/
theorem not_readsWidth_alg1Code : ¬ alg1Code.ReadsWidth := by
  rw [← Code.readsWidthBool_eq_true_iff]
  decide

/-- **End-to-end execution contract for `alg1Code`**: starting from the flat CSR input
`encodeAlg1Input inst`, `alg1Code` runs in at most `alg1TimeBound inst` instructions and outputs
`encodeAlg1Output inst` at `rOutHdr`. -/
theorem alg1Code_exec {w : ℕ} (inst : Alg1Instance)
    (hfit : Fits w (MemLayout.ofInstance inst).wordBound) :
    ∃ y, ExecWithin w alg1Code (.init (encodeAlg1Input inst)) y (alg1TimeBound inst) ∧
      outputList y.mem (y.regs rOutHdr) = encodeAlg1Output inst ∧
      Fits w (y.regs rOutHdr + (encodeAlg1Output inst).length) := by
  refine WP.exists_execWithin ?_
  unfold alg1Code
  wram_call (setupCode_exec inst hfit) with y₀ ⟨hr₀, hin₀, hz₀⟩
  wram_call (phase1Code_exec inst y₀ hfit hr₀ hin₀ hz₀) with y₁ ⟨hr₁, hin₁, hC₁, hzL₁, hzA₁⟩
  have hph2 : ∃ y₂, ExecWithin w phase2Code y₁ y₂ (38 * inst.n + 9 * inst.m + 10 * inst.t + 4) ∧
      ∃ g, Phase2Post inst g y₂ := by
    obtain ⟨g, y₂, he₂, hP₂⟩ := phase2Code_exec inst y₁ hfit hr₁ hin₁ hC₁ hzL₁ hzA₁
    exact ⟨y₂, he₂, g, hP₂⟩
  wram_call hph2 with y₂ ⟨g, hP₂⟩
  wram_call (phase3Code_exec inst g y₂ hfit hP₂) with y₃ hP₃
  wram_call (phase4Code_exec inst y₃ hfit hP₃) with y₄ ⟨hout, hfit_out⟩
  have hnL : (MemLayout.ofInstance inst).numL = (2 * inst.h + 1) * inst.t := by
    rw [MemLayout.numL_eq, MemLayout.modK_eq]; rfl
  have hm : (MemLayout.ofInstance inst).m = inst.m := rfl
  have hp : (MemLayout.ofInstance inst).p = inst.p := rfl
  refine ⟨?_, hout, hfit_out⟩
  simp only [alg1TimeBound, hnL, hm, hp]
  omega

/-- **Fixed-program `Cslib.WordRAM` list-computation contract for Algorithm 1**
(`\label{alg:path-track-layout}`, `main.tex:486-533`): the single fixed width-independent program
`alg1Program` computes `encodeAlg1Output inst` on every valid `Alg1Instance` in at most
`alg1TimeBound inst + 1` instructions whenever the memory layout fits in `w`-bit words. -/
theorem alg1Program_computesListInTime :
    alg1Program.ComputesListInTime (fun _ inst ↦ encodeAlg1Input inst)
      (fun inst _ ↦ alg1TimeBound inst + 1)
      (fun inst w ↦ Fits w (MemLayout.ofInstance inst).wordBound)
      encodeAlg1Output :=
  alg1Code.computesListInTime_program rOutHdr fun inst _ hfit _ ↦ alg1Code_exec inst hfit

/-- **Combined algorithmic correctness + Word-RAM realization of Algorithm 1**: for every graph
copy `f : G.Copy (P_p^h ⊠ H)` together with an ordered track-list representation `T` of a
`t`-track layout of `H`, `alg1Code` computes in `alg1TimeBound inst` instructions the CSR encoding
of a valid `((2h + 1) * t)`-track layout of `G` with no X-crossings. -/
theorem alg1Program_computes_valid_trackLayout {p m t n : ℕ}
    {G : SimpleGraph (Fin n)} {H : SimpleGraph (Fin m)} (h : ℕ)
    (f : G.Copy (SimpleGraph.strongProd (graphPower (SimpleGraph.pathGraph p) h) H))
    (T : OrderedTrackLists m t)
    (hvalidH : ∀ ⦃u v : Fin m⦄, H.Adj u v → T.trackOf u ≠ T.trackOf v)
    (hnoXH : ¬ (T.toTrackAssignment H hvalidH).HasXCrossing)
    {w : ℕ}
    (hfit : Fits w (MemLayout.ofInstance
      ⟨p, m, t, h, n, T, fun v ↦ (f v).1, fun v ↦ (f v).2⟩).wordBound) :
    let inst : Alg1Instance := ⟨p, m, t, h, n, T, fun v ↦ (f v).1, fun v ↦ (f v).2⟩
    ∃ L_G : TrackLayout G ((2 * h + 1) * t),
      (∀ v : Fin n, v ∈ algPathTrackLayout h T.tracks inst.vx inst.vy (L_G.track v)) ∧
      ∃ y, ExecWithin w alg1Code (.init (encodeAlg1Input inst)) y (alg1TimeBound inst) ∧
        outputList y.mem (y.regs rOutHdr) = encodeAlg1Output inst ∧
        Fits w (y.regs rOutHdr + (encodeAlg1Output inst).length) := by
  let inst : Alg1Instance := ⟨p, m, t, h, n, T, fun v ↦ (f v).1, fun v ↦ (f v).2⟩
  let L_G := algPathTrackLayoutToTrackLayout h f T hvalidH hnoXH
  refine ⟨L_G, fun v ↦ ?_, alg1Code_exec inst hfit⟩
  rw [algPathTrackLayoutToTrackLayout_track]
  have hmem := (algPathTrackLayoutOrderedLists h T inst.vx inst.vy).mem_tracks_iff.mpr
    (algPathTrackLayoutOrderedLists_trackOf h T inst.vx inst.vy v)
  simpa only [algPathTrackLayoutOrderedLists_tracks] using hmem

/-- **General linear time and space bound (`main.tex:532`)**: without any restriction on `p, m, t`,
Algorithm 1 runs in `O((2h + 1)t + p + m + n)` Word-RAM instructions and `O((2h + 1)t + p + m + n)`
words of memory. -/
theorem alg1_time_space_linear (inst : Alg1Instance) :
    alg1TimeBound inst + 1 ≤
      90 * ((2 * inst.h + 1) * inst.t + inst.p + inst.m + inst.n + 1) ∧
    (MemLayout.ofInstance inst).totalWords ≤
      9 * ((2 * inst.h + 1) * inst.t + inst.p + inst.m + inst.n + 1) := by
  have htw : (MemLayout.ofInstance inst).totalWords =
      3 * ((2 * inst.h + 1) * inst.t) + inst.t + 3 * inst.p + 3 * inst.m + 9 * inst.n + 9 :=
    MemLayout.totalWords_eq _
  have ht_le : inst.t ≤ (2 * inst.h + 1) * inst.t :=
    Nat.le_mul_of_pos_left _ (by omega)
  simp only [alg1TimeBound, htw]
  omega

/-- **Paper's `O(h * t + n)` time and space bound (`main.tex:532`)**: when every input track `T_a`
is nonempty (so `t ≤ m`), `p + m ≤ K * n`, and `1 ≤ h`, Algorithm 1 uses at most
`(90 + 21 * K) * (h * t + n + 1)` instructions and `(9 + 4 * K) * (h * t + n + 1)` words. -/
theorem alg1_linear_time_space_of_nonempty (inst : Alg1Instance) (K : ℕ)
    (hnonempty : ∀ a : Fin inst.t, inst.tracksH.tracks a ≠ [])
    (hpm : inst.p + inst.m ≤ K * inst.n) (hh : 1 ≤ inst.h) :
    alg1TimeBound inst + 1 ≤ (90 + 21 * K) * (inst.h * inst.t + inst.n + 1) ∧
    (MemLayout.ofInstance inst).totalWords ≤ (9 + 4 * K) * (inst.h * inst.t + inst.n + 1) := by
  have ht_le_m : inst.t ≤ inst.m := inst.tracksH.tracks_le_of_nonempty hnonempty
  have htw : (MemLayout.ofInstance inst).totalWords =
      3 * ((2 * inst.h + 1) * inst.t) + inst.t + 3 * inst.p + 3 * inst.m + 9 * inst.n + 9 :=
    MemLayout.totalWords_eq _
  have h2h1 : (2 * inst.h + 1) * inst.t ≤ 3 * (inst.h * inst.t) := by
    have : 2 * inst.h + 1 ≤ 3 * inst.h := by omega
    simpa [Nat.mul_assoc] using Nat.mul_le_mul_right inst.t this
  have h1 : alg1TimeBound inst + 1 ≤ 61 * (inst.h * inst.t) + 21 * (inst.p + inst.m) +
      90 * inst.n + 62 := by
    have ht_ht : inst.t ≤ inst.h * inst.t := Nat.le_mul_of_pos_left _ hh
    simp only [alg1TimeBound]; omega
  have h2 : (MemLayout.ofInstance inst).totalWords ≤ 9 * (inst.h * inst.t) +
      4 * (inst.p + inst.m) + 9 * inst.n + 9 := by
    rw [htw]; omega
  constructor
  · calc alg1TimeBound inst + 1
        ≤ 61 * (inst.h * inst.t) + 21 * (K * inst.n) + 90 * inst.n + 62 := by
          have := Nat.mul_le_mul_left 21 hpm; omega
      _ ≤ (90 + 21 * K) * (inst.h * inst.t + inst.n + 1) := by
          have hK0 : 0 ≤ 21 * K * (inst.h * inst.t) := Nat.zero_le _
          have hK1 : 0 ≤ 21 * K := Nat.zero_le _
          nlinarith
  · calc (MemLayout.ofInstance inst).totalWords
        ≤ 9 * (inst.h * inst.t) + 4 * (K * inst.n) + 9 * inst.n + 9 := by
          have := Nat.mul_le_mul_left 4 hpm; omega
      _ ≤ (9 + 4 * K) * (inst.h * inst.t + inst.n + 1) := by
          have hK0 : 0 ≤ 4 * K * (inst.h * inst.t) := Nat.zero_le _
          have hK1 : 0 ≤ 4 * K := Nat.zero_le _
          nlinarith

/-- **Two-stage Word-RAM time bound for Theorem 1 (`main.tex:221, 271, 534-540`)**:
given an `f_t`-step algorithm producing a `t`-track layout of `H`, Stage 1 (`alg1Program` on
`D ⊆ K_r ⊠ H` at `p = r, h = r - 1` followed by `O(r * t + nD)` empty-track compression via
`compressCompleteIndex` yielding `t₂ ≤ r * t` tracks of `D`) plus Stage 2 (`alg1Program` on
`G ⊆ P_p^h ⊠ D` with `t₂` tracks) runs in total time `O(n + h * r * t + f_t)` whenever
`inst₁.p = r`, `inst₁.h ≤ r`, `inst₂.t ≤ r * t`, `1 ≤ h`, `1 ≤ r`, and the input graphs satisfy
`inst₁.p + inst₁.m + inst₁.n + inst₂.p + inst₂.m ≤ K * n`. -/
theorem twoStage_wordRAM_time_bound (f_t r t h n K : ℕ)
    (inst₁ inst₂ : Alg1Instance)
    (hp₁ : inst₁.p = r) (hh₁ : inst₁.h ≤ r) (ht₁ : inst₁.t = t)
    (ht₂ : inst₂.t ≤ r * t) (hh₂ : inst₂.h = h) (hn₂ : inst₂.n = n)
    (hr : 1 ≤ r) (hh : 1 ≤ h)
    (hsize : inst₁.p + inst₁.m + inst₁.n + inst₂.p + inst₂.m ≤ K * n) :
    f_t + (alg1TimeBound inst₁ + 1) + (r * t + inst₁.n) + (alg1TimeBound inst₂ + 1) ≤
      f_t + (123 + 91 * K) * (h * r * t + n + 1) := by
  have hst1_tracks : (2 * inst₁.h + 1) * t ≤ 3 * (r * t) := by
    have : 2 * inst₁.h + 1 ≤ 3 * r := by omega
    simpa [Nat.mul_assoc] using Nat.mul_le_mul_right t this
  have hst2_tracks : (2 * inst₂.h + 1) * inst₂.t ≤ 3 * (h * r * t) := by
    rw [hh₂]
    have h1 : 2 * h + 1 ≤ 3 * h := by omega
    calc (2 * h + 1) * inst₂.t ≤ (3 * h) * (r * t) := Nat.mul_le_mul h1 ht₂
      _ = 3 * (h * r * t) := by ring
  have hrt_le : r * t ≤ h * r * t := by
    calc r * t = 1 * (r * t) := (Nat.one_mul _).symm
      _ ≤ h * (r * t) := Nat.mul_le_mul_right _ hh
      _ = h * r * t := (Nat.mul_assoc _ _ _).symm
  have ht_le_rt : t ≤ r * t := Nat.le_mul_of_pos_left t hr
  have hraw :
      (alg1TimeBound inst₁ + 1) + (r * t + inst₁.n) + (alg1TimeBound inst₂ + 1) ≤
        123 * (h * r * t) + 91 * (inst₁.p + inst₁.m + inst₁.n + inst₂.p + inst₂.m) +
          90 * n + 124 := by
    simp only [alg1TimeBound, ht₁, hn₂]
    omega
  have hkn : 91 * (inst₁.p + inst₁.m + inst₁.n + inst₂.p + inst₂.m) ≤ 91 * (K * n) :=
    Nat.mul_le_mul_left 91 hsize
  have hcomb : (alg1TimeBound inst₁ + 1) + (r * t + inst₁.n) + (alg1TimeBound inst₂ + 1) ≤
      (123 + 91 * K) * (h * r * t + n + 1) := by
    have h0 : 0 ≤ 91 * K * (h * r * t) := Nat.zero_le _
    have h1 : 0 ≤ 91 * K := Nat.zero_le _
    have h2 : 124 ≤ 123 + 91 * K ∨ K = 0 := by omega
    rcases h2 with hge | rfl
    · nlinarith
    · -- When `K = 0`, `inst₁.p = 0`, contradicting `hp₁` and `hr : 1 ≤ r`!
      omega
  omega

end EndToEnd

end Papers.arxiv_2608_27096
