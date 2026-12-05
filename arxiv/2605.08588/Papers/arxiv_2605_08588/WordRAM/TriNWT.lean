module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shyan Akmal, Nick Fischer, "Node-Weighted
   Triangles: Faster and Simpler", arXiv:2605.08588, https://arxiv.org/abs/2605.08588. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_08588.WordRAM.ExactNWT

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Word-RAM Section 4 Reduction (`main.tex:484-493`): `NWT` in `O(Tri(n))` Time

Formalizes the executable Word-RAM reduction from **Node-Weighted Triangle** (`NWT`) to unweighted
triangle detection (`TriCallee r`, Section 4, "Reduction to Unweighted Triangle Detection",
`main.tex:484-493`):

* `TriNWT.code`, `TriNWT.program`: pure computable standard Word-RAM algorithm built from any
  unweighted triangle-detection subroutine `tri : TriCallee r` via `TriBlock.toFilteredBlockCallee`
  and `ExactNWT.programBlock` (with zero monotonicity proof argument in the program definition).
* `theorem_tri_reduction_wordRAM`: proves that under Assumption 2 (`IsMMMonotone tri.time`),
  `TriNWT.program tri` decides `HasZeroTriangle G wt` on every `n`-vertex graph (`1 ≤ n`) with
  integer weights `|wt v| ≤ W` in at most `73100 * tri.time n` (`O(Tri(n))`) charged Word-RAM
  instructions.
* `theorem_tri_reduction_naive_witness`: concrete non-vacuity witness instantiating
  `theorem_tri_reduction_wordRAM` with `naiveTriCallee` on `K₃` with weights `(-1, 2, -1)`.
-/

public section

namespace Papers.arxiv_2605_08588

open Cslib.WordRAM

namespace TriNWT

/-- Structured standard Word-RAM algorithm for **Node-Weighted Triangle** reduced to any unweighted
triangle-detection subroutine `tri : TriCallee r` (`main.tex:484-493`). -/
def code {r : ℕ} (tri : TriCallee r) : Code .standard (ExactNWT.totalRegs (r + 28)) :=
  ExactNWT.codeBlock (TriBlock.toFilteredBlockCallee tri)

/-- Compiled flat Word-RAM program for the Section 4 `O(Tri(n))` reduction (`main.tex:484-493`). -/
def program {r : ℕ} (tri : TriCallee r) : Program .standard (ExactNWT.totalRegs (r + 28)) :=
  ExactNWT.programBlock (TriBlock.toFilteredBlockCallee tri)

end TriNWT

/-- **Section 4 — Reduction to Unweighted Triangle Detection (`main.tex:484-493`) on the Standard
Word RAM**: given any unweighted triangle-detection subroutine `tri : TriCallee r` satisfying
Assumption 2 (`IsMMMonotone tri.time`), the compiled deterministic Word-RAM program
`TriNWT.program tri` decides **Node-Weighted Triangle (`HasZeroTriangle G wt`)** on every
`n`-vertex graph (`1 ≤ n`) with integer weights `|wt v| ≤ W` at logarithmic word width
`w ≥ max 2 tri.widthCoeff * ⌈log₂ (4 n² + 10 n + 6 W + 10)⌉` in at most `73100 * tri.time n`
charged Word-RAM instructions (`O(Tri(n))`). -/
theorem theorem_tri_reduction_wordRAM {r : ℕ} (tri : TriCallee r) (hTri : IsMMMonotone tri.time)
    {n W w : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n)) (wt : Fin n → ℤ)
    (hW : ∀ v, |wt v| ≤ W)
    (hw : max 2 tri.widthCoeff * Nat.clog 2 (4 * (n * n) + 10 * n + 6 * W + 10) ≤ w) :
    Program.Answers (TriNWT.program tri) w (encodeNWT n G wt) (HasZeroTriangle G wt)
      (73100 * tri.time n) := by
  obtain ⟨B, d, mem, wg, hans⟩ := ExactNWT.exec_block_unconditional
    (TriBlock.toFilteredBlockCallee tri) (w := w) hn G wt hW
    (by rw [TriBlock.toFilteredBlockCallee_widthCoeff]; exact hw)
  have hsplit : (Finset.range d).sum (fun i =>
      if hi : i < d then
        let f := wg.freq[i]'(by rw [wg.freq_len]; exact hi)
        (n / f) * (TriBlock.toFilteredBlockCallee tri).time f
      else 0) =
      125 * ((Finset.range d).sum fun i =>
        if hi : i < d then
          let f := wg.freq[i]'(by rw [wg.freq_len]; exact hi)
          (n / f) * tri.time f
        else 0) +
      18000 * ((Finset.range d).sum fun i =>
        if hi : i < d then
          let f := wg.freq[i]'(by rw [wg.freq_len]; exact hi)
          (n / f) * (f * f)
        else 0) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hid : i < d := Finset.mem_range.mp hi
    have hf1 : 1 ≤ wg.freq[i]'(by rw [wg.freq_len]; exact hid) := wg.freq_pos i hid
    simp only [hid, ↓reduceDIte, TriBlock.toFilteredBlockCallee_time,
      sup_Icc_eq_of_isMMMonotone hTri hf1]
    ring
  have htri_sum := UnsignedNWT.sum_range_mm_monotone wg hTri hn
  have hsq_sum := UnsignedNWT.sum_range_div_mul_sq_le wg
  have hsq : n * n ≤ tri.time n := by simpa only [sq] using tri.sq_le_time hTri hn
  have hle : 4 * ((Finset.range d).sum fun i =>
        if hi : i < d then
          let f := wg.freq[i]'(by rw [wg.freq_len]; exact hi)
          (n / f) * (TriBlock.toFilteredBlockCallee tri).time f
        else 0) + 460 * (n * n) ≤ 73100 * tri.time n := by
    rw [hsplit]
    dsimp only at htri_sum hsq_sum ⊢
    omega
  unfold TriNWT.program
  exact hans.mono hle

/-- Concrete non-vacuity witness for **Section 4 — Reduction to Unweighted Triangle Detection**
(`theorem_tri_reduction_wordRAM`), instantiated unconditionally with `naiveTriCallee` on `K₃` with
zero-sum node weights `(-1, 2, -1)`. -/
theorem theorem_tri_reduction_naive_witness :
    let G : SimpleGraph (Fin 3) := ⊤
    let wt : Fin 3 → ℤ := fun i => if i.val = 1 then 2 else -1
    HasZeroTriangle G wt ∧
    Program.Answers (TriNWT.program naiveTriCallee) 20 (encodeNWT 3 G wt)
      (HasZeroTriangle G wt) (73100 * naiveTriCallee.time 3) := by
  refine ⟨⟨0, 1, 2, by decide, by decide, by decide, by decide⟩, ?_⟩
  refine theorem_tri_reduction_wordRAM naiveTriCallee naiveTriCallee_isMMMonotone
    (n := 3) (W := 2) (w := 20) (by decide) ⊤ (fun i => if i.val = 1 then 2 else -1) ?_ ?_
  · intro v; fin_cases v <;> decide
  · rw [naiveTriCallee_widthCoeff]; decide

end Papers.arxiv_2605_08588
