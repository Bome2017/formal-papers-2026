module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Korsky, "An Improved Lower Bound for
   the de Bruijn–Erdős Consecutive Gap Problem", arXiv:2605.30959 (v1),
   https://arxiv.org/abs/2605.30959v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_30959.IntervalRefinement

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Protected Blocks After Slow Splits

This module formalizes Section 3 (Lemma 3.1, `lem:protected-block`, and equations `(3.1)`–`(3.4)`)
of Samuel Korsky, *An Improved Lower Bound for the de Bruijn–Erdős Consecutive Gap Problem*
(`arXiv:2605.30959v1`) under standard Lean axioms.

Given a slow step `n → n + 1` satisfying `M_{n+1} ≥ (1 - η) M_n` and `R_{n+1} ≤ ρ`, we index the
`2r` consecutive marked gaps surrounding the split gap at step `n + 1` (`markedGapIdx`,
`markedGap`, `markedInterval`), establish the lower bound `W_i ≥ q M_n` on marked `r`-blocks
(`marked_rblock_ge`) and the upper bound `U_i ≤ M_n` on merged `(r + 1)`-windows
(`marked_merged_window_le`), deduce the uniform gap bound `h_j ≤ α M_n` (`markedGap_le`), and prove
that the first subsequent time `T` at which any marked interval is split forces
`m_T ≤ (r - 1) α M_n` (`minBlockSum_le_of_first_marked_split`) and, when `R_T ≤ ρ`,
`M_T ≤ β M_n` (`maxBlockSum_le_releaseFactor_of_first_marked_split`).

## Main declarations

* `Papers.arxiv_2605_30959.lowerBlockFactor`, `Papers.arxiv_2605_30959.gapBoundFactor`,
  `Papers.arxiv_2605_30959.releaseFactor`: scalar factors `q = (1 - η) / ρ`,
  `α = (ρ - 1 + η) / ρ`, and `β = (r - 1)(ρ - 1 + η)`.
* `Papers.arxiv_2605_30959.markedGapIdx`, `Papers.arxiv_2605_30959.markedGap`,
  `Papers.arxiv_2605_30959.markedInterval`: cyclic indexing, gap lengths, and intervals of the
  `2r` consecutive marked gaps after a split at step `n → n + 1`.
* `Papers.arxiv_2605_30959.marked_rblock_ge`,
  `Papers.arxiv_2605_30959.marked_merged_window_le`: lower bounds on marked `r`-blocks and upper
  bounds on merged `(r + 1)`-windows.
* `Papers.arxiv_2605_30959.markedGap_le`: uniform upper bound `h_j ≤ α M_n` on all `2r` marked
  gaps.
* `Papers.arxiv_2605_30959.minBlockSum_le_of_first_marked_split`,
  `Papers.arxiv_2605_30959.maxBlockSum_le_releaseFactor_of_first_marked_split`,
  `Papers.arxiv_2605_30959.maxBlockSum_succ_le_releaseFactor_of_first_marked_split`: release
  bounds when one of the marked intervals is first split at a later time.

## Source correspondence

* Section 3 (`Stick_Breaking.tex`, lines 154–281):
  - Factors `q`, `α`, `β`: `lowerBlockFactor`, `gapBoundFactor`, `releaseFactor`.
  - Equation `(3.3)` (`eq:W-lower`): `marked_rblock_ge`.
  - Equation `(3.4)` (`eq:U-upper`): `marked_merged_window_le`.
  - Lemma 3.1 (`lem:protected-block`), equation `(3.1)` (`eq:gap-bound`): `markedGap_le`.
  - Lemma 3.1 (`lem:protected-block`), equation `(3.2)` (`eq:release-factor`):
    `minBlockSum_le_of_first_marked_split`, `maxBlockSum_le_releaseFactor_of_first_marked_split`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_30959

/-! ### Protected-Block Scalar Factors -/

/-- The lower-bound factor `q = (1 - η) / ρ` for `r`-blocks immediately after a slow split. -/
def lowerBlockFactor (η ρ : ℝ) : ℝ := (1 - η) / ρ

/-- Definitional unfolding lemma for `lowerBlockFactor`. -/
theorem lowerBlockFactor_def (η ρ : ℝ) : lowerBlockFactor η ρ = (1 - η) / ρ := by rfl

/-- The marked-gap upper-bound factor `α = (ρ - 1 + η) / ρ = 1 - q`. -/
def gapBoundFactor (η ρ : ℝ) : ℝ := (ρ - 1 + η) / ρ

/-- Definitional unfolding lemma for `gapBoundFactor`. -/
theorem gapBoundFactor_def (η ρ : ℝ) : gapBoundFactor η ρ = (ρ - 1 + η) / ρ := by rfl

/-- The release factor `β = (r - 1)(ρ - 1 + η)` controlling `M_T / M_n` when a protected block is
first broken. -/
def releaseFactor (r : ℕ) (η ρ : ℝ) : ℝ := ((r : ℝ) - 1) * (ρ - 1 + η)

/-- Definitional unfolding lemma for `releaseFactor`. -/
theorem releaseFactor_def (r : ℕ) (η ρ : ℝ) :
    releaseFactor r η ρ = ((r : ℝ) - 1) * (ρ - 1 + η) := by rfl

/-- Algebraic identity `1 - q = α` for `ρ ≠ 0`. -/
theorem one_sub_lowerBlockFactor {η ρ : ℝ} (hρ : ρ ≠ 0) :
    1 - lowerBlockFactor η ρ = gapBoundFactor η ρ := by
  rw [lowerBlockFactor_def, gapBoundFactor_def]
  field_simp
  ring

/-- Algebraic identity `ρ * ((r - 1) * α) = β` for `ρ ≠ 0`. -/
theorem mul_gapBoundFactor_eq_releaseFactor (r : ℕ) {η ρ : ℝ} (hρ : ρ ≠ 0) :
    ρ * (((r : ℝ) - 1) * gapBoundFactor η ρ) = releaseFactor r η ρ := by
  rw [gapBoundFactor_def, releaseFactor_def]
  field_simp

/-- Positivity of the release factor `β = (r - 1)(ρ - 1 + η)` for `2 ≤ r`, `0 < η`, and
`1 ≤ ρ`. -/
theorem releaseFactor_pos {r : ℕ} (hr : 2 ≤ r) {η ρ : ℝ} (hη : 0 < η) (hρ : 1 ≤ ρ) :
    0 < releaseFactor r η ρ := by
  rw [releaseFactor_def]
  have hr' : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  exact mul_pos (by linarith) (by linarith)

/-! ### Marked Consecutive Gaps Around a Split -/

/-- The cyclic index in `Fin (n + 1)` of the `j`-th marked gap (`j : Fin (2 * r)`) at step `n + 1`,
placing `r - 1` gaps to the left of the left split child `s.castSucc`, followed by `s.castSucc`,
`s.succ`, and `r - 1` gaps to the right of `s.succ`. -/
def markedGapIdx (x : ℕ → UnitAddCircle) (hx : Function.Injective x) (r : ℕ) {n : ℕ}
    (hn : 1 ≤ n) (j : Fin (2 * r)) : Fin (n + 1) :=
  ⟨((splitIdx x hx n hn).val + (r * (n + 1) - (r - 1)) + j.val) % (n + 1),
    Nat.mod_lt _ (Nat.succ_pos n)⟩

/-- Definitional unfolding lemma for `markedGapIdx`. -/
theorem markedGapIdx_def (x : ℕ → UnitAddCircle) (hx : Function.Injective x) (r : ℕ) {n : ℕ}
    (hn : 1 ≤ n) (j : Fin (2 * r)) :
    markedGapIdx x hx r hn j =
      ⟨((splitIdx x hx n hn).val + (r * (n + 1) - (r - 1)) + j.val) % (n + 1),
        Nat.mod_lt _ (Nat.succ_pos n)⟩ := by rfl

/-- For `1 ≤ r`, the `(r - 1)`-th marked gap index is the left child `s.castSucc` of the split
gap. -/
theorem markedGapIdx_left_split {x : ℕ → UnitAddCircle} (hx : Function.Injective x)
    {r n : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) :
    markedGapIdx x hx r hn ⟨r - 1, by omega⟩ = (splitIdx x hx n hn).castSucc := by
  ext
  rw [markedGapIdx_def]
  dsimp
  have hle : r - 1 ≤ r * (n + 1) :=
    le_trans (Nat.sub_le r 1) (Nat.le_mul_of_pos_right r (Nat.succ_pos n))
  have hsum : (splitIdx x hx n hn).val + (r * (n + 1) - (r - 1)) + (r - 1) =
      (splitIdx x hx n hn).val + r * (n + 1) := by omega
  rw [hsum, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt (Nat.lt_succ_of_lt (splitIdx x hx n hn).isLt)]

/-- For `1 ≤ r`, the `r`-th marked gap index is the right child `s.succ` of the split gap. -/
theorem markedGapIdx_right_split {x : ℕ → UnitAddCircle} (hx : Function.Injective x)
    {r n : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) :
    markedGapIdx x hx r hn ⟨r, by omega⟩ = (splitIdx x hx n hn).succ := by
  ext
  rw [markedGapIdx_def]
  dsimp
  have hle : r - 1 ≤ r * (n + 1) :=
    le_trans (Nat.sub_le r 1) (Nat.le_mul_of_pos_right r (Nat.succ_pos n))
  have hsum : (splitIdx x hx n hn).val + (r * (n + 1) - (r - 1)) + r =
      ((splitIdx x hx n hn).val + 1) + r * (n + 1) := by omega
  rw [hsum, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt (Nat.add_lt_add_right (splitIdx x hx n hn).isLt 1)]

/-- Advancing the index inside the marked block by `k` shifts `markedGapIdx` cyclically by `k`
modulo `n + 1`. -/
theorem markedGapIdx_add {x : ℕ → UnitAddCircle} (hx : Function.Injective x)
    {r n : ℕ} (hn : 1 ≤ n) (j : Fin (2 * r)) {k : ℕ} (hjk : j.val + k < 2 * r) :
    markedGapIdx x hx r hn ⟨j.val + k, hjk⟩ =
      ⟨((markedGapIdx x hx r hn j).val + k) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ := by
  ext
  rw [markedGapIdx_def, markedGapIdx_def]
  dsimp
  rw [Nat.mod_add_mod]
  congr 1
  omega

/-- Adjacent marked gaps are cyclic successors in `Fin (n + 1)`. -/
theorem markedGapIdx_succ {x : ℕ → UnitAddCircle} (hx : Function.Injective x)
    {r n : ℕ} (hn : 1 ≤ n) (j : Fin (2 * r)) (hj : j.val + 1 < 2 * r) :
    markedGapIdx x hx r hn ⟨j.val + 1, hj⟩ =
      ⟨((markedGapIdx x hx r hn j).val + 1) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ :=
  markedGapIdx_add hx hn j hj

/-- When `2 * r ≤ n + 1`, the `2 * r` marked gap indices are pairwise distinct. -/
theorem markedGapIdx_injective {x : ℕ → UnitAddCircle} (hx : Function.Injective x)
    {r n : ℕ} (hn : 1 ≤ n) (h2r : 2 * r ≤ n + 1) :
    Function.Injective (markedGapIdx x hx r hn) := by
  intro j₁ j₂ h
  have hval : ((splitIdx x hx n hn).val + (r * (n + 1) - (r - 1)) + j₁.val) % (n + 1) =
      ((splitIdx x hx n hn).val + (r * (n + 1) - (r - 1)) + j₂.val) % (n + 1) := by
    simpa [markedGapIdx_def] using congrArg Fin.val h
  have hmod : j₁.val ≡ j₂.val [MOD n + 1] :=
    Nat.ModEq.add_left_cancel' ((splitIdx x hx n hn).val + (r * (n + 1) - (r - 1))) hval
  rw [Nat.ModEq, Nat.mod_eq_of_lt (lt_of_lt_of_le j₁.isLt h2r),
    Nat.mod_eq_of_lt (lt_of_lt_of_le j₂.isLt h2r)] at hmod
  exact Fin.ext hmod

/-- When `n + 1 ≤ 2 * r`, every gap at step `n + 1` appears among the marked gaps. -/
theorem markedGapIdx_surjective {x : ℕ → UnitAddCircle} (hx : Function.Injective x)
    {r n : ℕ} (hn : 1 ≤ n) (h2r : n + 1 ≤ 2 * r) :
    Function.Surjective (markedGapIdx x hx r hn) := by
  intro i
  set B := (splitIdx x hx n hn).val + (r * (n + 1) - (r - 1))
  let k : ℕ := (i.val + (n + 1 - B % (n + 1))) % (n + 1)
  have hk_lt : k < n + 1 := Nat.mod_lt _ (Nat.succ_pos n)
  refine ⟨⟨k, lt_of_lt_of_le hk_lt h2r⟩, ?_⟩
  ext
  rw [markedGapIdx_def]
  change (B + k) % (n + 1) = i.val
  have hB_lt : B % (n + 1) < n + 1 := Nat.mod_lt _ (Nat.succ_pos n)
  dsimp [k]
  rw [Nat.add_mod_mod, ← Nat.mod_add_mod]
  have hsum : B % (n + 1) + (i.val + (n + 1 - B % (n + 1))) = i.val + 1 * (n + 1) := by omega
  rw [hsum, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]

/-- The length of the `j`-th marked gap at step `n + 1`. -/
def markedGap (x : ℕ → UnitAddCircle) (hx : Function.Injective x) (r : ℕ) {n : ℕ}
    (hn : 1 ≤ n) (j : Fin (2 * r)) : ℝ :=
  shiftedGap x hx (n + 1) (markedGapIdx x hx r hn j)

/-- Definitional unfolding lemma for `markedGap`. -/
theorem markedGap_def (x : ℕ → UnitAddCircle) (hx : Function.Injective x) (r : ℕ) {n : ℕ}
    (hn : 1 ≤ n) (j : Fin (2 * r)) :
    markedGap x hx r hn j = shiftedGap x hx (n + 1) (markedGapIdx x hx r hn j) := by rfl

/-- Every marked gap has strictly positive length. -/
theorem markedGap_pos {x : ℕ → UnitAddCircle} (hx : Function.Injective x) (r : ℕ) {n : ℕ}
    (hn : 1 ≤ n) (j : Fin (2 * r)) : 0 < markedGap x hx r hn j :=
  shiftedGap_pos hx _

/-- The half-open interval in `[0, 1)` corresponding to the `j`-th marked gap at step `n + 1`. -/
def markedInterval (x : ℕ → UnitAddCircle) (hx : Function.Injective x) (r : ℕ) {n : ℕ}
    (hn : 1 ≤ n) (j : Fin (2 * r)) : Set ℝ :=
  shiftedInterval x hx (n + 1) (markedGapIdx x hx r hn j)

/-- Definitional unfolding lemma for `markedInterval`. -/
theorem markedInterval_def (x : ℕ → UnitAddCircle) (hx : Function.Injective x) (r : ℕ) {n : ℕ}
    (hn : 1 ≤ n) (j : Fin (2 * r)) :
    markedInterval x hx r hn j = shiftedInterval x hx (n + 1) (markedGapIdx x hx r hn j) := by rfl

/-! ### Marked `r`-Block Lower Bounds and Merged `(r + 1)`-Window Upper Bounds -/

/-- After a slow step `n → n + 1` with `M_{n+1} ≥ (1 - η) M_n` and `R_{n+1} ≤ ρ`, each of the
`r + 1` marked `r`-blocks has length at least `lowerBlockFactor η ρ * M_n`. -/
theorem marked_rblock_ge {x : ℕ → UnitAddCircle} (hx : Function.Injective x)
    {r n : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) {η ρ : ℝ}
    (hslow : (1 - η) * maxBlockSum x r n ≤ maxBlockSum x r (n + 1))
    (hρ : blockRatio x r (n + 1) ≤ ρ) (i : Fin (r + 1)) :
    lowerBlockFactor η ρ * maxBlockSum x r n ≤
      shiftedBlockSum x hx r (n + 1) (markedGapIdx x hx r hn ⟨i.val, by omega⟩) := by
  have hn1 : 1 ≤ n + 1 := Nat.le_succ_of_le hn
  have hρ_pos : 0 < ρ := lt_of_lt_of_le zero_lt_one ((one_le_blockRatio hx hr hn1).trans hρ)
  have hM_le : maxBlockSum x r (n + 1) ≤ ρ * minBlockSum x r (n + 1) :=
    (blockRatio_le_iff hx hr hn1).mp hρ
  have hq_le_min : lowerBlockFactor η ρ * maxBlockSum x r n ≤ minBlockSum x r (n + 1) := by
    rw [lowerBlockFactor_def, div_mul_eq_mul_div, div_le_iff₀ hρ_pos]
    linarith
  exact hq_le_min.trans (minBlockSum_le_shiftedBlockSum hx r hn1 _)

/-- Each of the `r` consecutive `(r + 1)`-windows inside the marked block contains both children of
the split gap and therefore has total length at most `maxBlockSum x r n`. -/
theorem marked_merged_window_le {x : ℕ → UnitAddCircle} (hx : Function.Injective x)
    {r n : ℕ} (hn : 1 ≤ n) (i : Fin r) :
    shiftedBlockSum x hx (r + 1) (n + 1)
        (markedGapIdx x hx r hn ⟨i.val, by omega⟩) ≤
      maxBlockSum x r n := by
  have hr : 1 ≤ r := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 i)
  let d : Fin r := ⟨r - 1 - i.val, by omega⟩
  have hstart : markedGapIdx x hx r hn ⟨i.val, by omega⟩ =
      ⟨((splitIdx x hx n hn).val + (r * (n + 1) - d.val)) % (n + 1),
        Nat.mod_lt _ (Nat.succ_pos n)⟩ := by
    ext
    rw [markedGapIdx_def]
    dsimp [d]
    have hle : r - 1 ≤ r * (n + 1) :=
      le_trans (Nat.sub_le r 1) (Nat.le_mul_of_pos_right r (Nat.succ_pos n))
    congr 1
    omega
  rw [hstart]
  exact merged_window_sum_le_maxBlockSum hx hn d

/-! ### Uniform Marked-Gap Bound and Protected-Block Release Lemma -/

private theorem shiftedBlockSum_succ_left {x : ℕ → UnitAddCircle} (hx : Function.Injective x)
    (r : ℕ) {n : ℕ} (i : Fin n) :
    shiftedBlockSum x hx (r + 1) n i =
      shiftedGap x hx n i +
        shiftedBlockSum x hx r n ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ := by
  rw [shiftedBlockSum_def, shiftedBlockSum_def, Finset.sum_range_succ', add_comm]
  congr 1
  · congr 1
    ext
    dsimp
    exact Nat.mod_eq_of_lt i.isLt
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    ext
    dsimp
    rw [Nat.mod_add_mod]
    congr 1
    omega

private theorem shiftedBlockSum_succ_right {x : ℕ → UnitAddCircle} (hx : Function.Injective x)
    (r : ℕ) {n : ℕ} (i : Fin n) :
    shiftedBlockSum x hx (r + 1) n i =
      shiftedBlockSum x hx r n i +
        shiftedGap x hx n ⟨(i.val + r) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ := by
  rw [shiftedBlockSum_def, shiftedBlockSum_def, Finset.sum_range_succ]

/-- Uniform upper bound on all `2 * r` marked gaps created by a slow split: each marked gap has
length at most `gapBoundFactor η ρ * maxBlockSum x r n`. -/
theorem markedGap_le {x : ℕ → UnitAddCircle} (hx : Function.Injective x)
    {r n : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) {η ρ : ℝ}
    (hslow : (1 - η) * maxBlockSum x r n ≤ maxBlockSum x r (n + 1))
    (hρ : blockRatio x r (n + 1) ≤ ρ) (j : Fin (2 * r)) :
    markedGap x hx r hn j ≤ gapBoundFactor η ρ * maxBlockSum x r n := by
  have hn1 : 1 ≤ n + 1 := Nat.le_succ_of_le hn
  have hρ_pos : 0 < ρ := lt_of_lt_of_le zero_lt_one ((one_le_blockRatio hx hr hn1).trans hρ)
  have hα : gapBoundFactor η ρ * maxBlockSum x r n =
      maxBlockSum x r n - lowerBlockFactor η ρ * maxBlockSum x r n := by
    rw [← one_sub_lowerBlockFactor hρ_pos.ne']
    ring
  rw [hα]
  by_cases hj : j.val < r
  · have hU := marked_merged_window_le hx hn (⟨j.val, hj⟩ : Fin r)
    have hW := marked_rblock_ge hx hr hn hslow hρ (⟨j.val + 1, by omega⟩ : Fin (r + 1))
    have hdecomp := shiftedBlockSum_succ_left hx r (markedGapIdx x hx r hn j)
    have hnext : ⟨((markedGapIdx x hx r hn j).val + 1) % (n + 1),
        Nat.mod_lt _ (Nat.succ_pos n)⟩ =
        markedGapIdx x hx r hn ⟨j.val + 1, by omega⟩ :=
      (markedGapIdx_succ hx hn j (by omega)).symm
    have hjeq : (⟨j.val, by omega⟩ : Fin (2 * r)) = j := by ext; rfl
    rw [hjeq] at hU
    rw [hnext, ← markedGap_def] at hdecomp
    linarith
  · have hU := marked_merged_window_le hx hn (⟨j.val - r, by omega⟩ : Fin r)
    have hW := marked_rblock_ge hx hr hn hslow hρ (⟨j.val - r, by omega⟩ : Fin (r + 1))
    let j' : Fin (2 * r) := ⟨j.val - r, by omega⟩
    have hdecomp := shiftedBlockSum_succ_right hx r (markedGapIdx x hx r hn j')
    have hlast : ⟨((markedGapIdx x hx r hn j').val + r) % (n + 1),
        Nat.mod_lt _ (Nat.succ_pos n)⟩ = markedGapIdx x hx r hn j := by
      have hj'lt : j'.val + r < 2 * r := by dsimp [j']; omega
      have hadd := markedGapIdx_add hx hn j' hj'lt
      have hfin : (⟨j'.val + r, hj'lt⟩ : Fin (2 * r)) = j := by ext; dsimp [j']; omega
      rw [hfin] at hadd
      exact hadd.symm
    rw [hlast, ← markedGap_def] at hdecomp
    linarith

private theorem shiftedGap_succ_rot_of_pos {x : ℕ → UnitAddCircle} (hx : Function.Injective x)
    {t : ℕ} (ht : 1 ≤ t) {u : ℕ} (hu1 : 1 ≤ u) (hut : u < t) :
    let s := splitIdx x hx t ht
    shiftedGap x hx (t + 1) ⟨(s.val + (u + 1)) % (t + 1), Nat.mod_lt _ (Nat.succ_pos t)⟩ =
      shiftedGap x hx t ⟨(s.val + u) % t, Nat.mod_lt _ ht⟩ := by
  intro s
  have hs_lt : s.val < t := s.isLt
  by_cases hsum : s.val + u < t
  · have hnew : (⟨(s.val + (u + 1)) % (t + 1), Nat.mod_lt _ (Nat.succ_pos t)⟩ : Fin (t + 1)) =
        (⟨s.val + u, hsum⟩ : Fin t).succ := by
      ext
      dsimp
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    have hold : (⟨(s.val + u) % t, Nat.mod_lt _ ht⟩ : Fin t) = ⟨s.val + u, hsum⟩ := by
      ext
      dsimp
      exact Nat.mod_eq_of_lt hsum
    have hgt : s < ⟨s.val + u, hsum⟩ := by change s.val < s.val + u; omega
    rw [hnew, hold, shiftedGap_succ_succ_of_gt hx ht hgt]
  · have hsub_lt : s.val + u - t < s.val := by omega
    have hsub_t : s.val + u - t < t := hsub_lt.trans hs_lt
    have hnew : (⟨(s.val + (u + 1)) % (t + 1), Nat.mod_lt _ (Nat.succ_pos t)⟩ : Fin (t + 1)) =
        (⟨s.val + u - t, hsub_t⟩ : Fin t).castSucc := by
      ext
      dsimp
      rw [mod_eq_sub_of_ge_of_lt_two (a := s.val + (u + 1)) (n := t + 1) (by omega) (by omega)]
      omega
    have hold : (⟨(s.val + u) % t, Nat.mod_lt _ ht⟩ : Fin t) = ⟨s.val + u - t, hsub_t⟩ := by
      ext
      dsimp
      exact mod_eq_sub_of_ge_of_lt_two (by omega) (by omega)
    have hlt : (⟨s.val + u - t, hsub_t⟩ : Fin t) < s := hsub_lt
    rw [hnew, hold, shiftedGap_succ_castSucc_of_lt hx ht hlt]

private theorem shiftedGap_succ_le_of_all_le {x : ℕ → UnitAddCircle} (hx : Function.Injective x)
    {t : ℕ} (ht : 1 ≤ t) {B : ℝ} (hall : ∀ i : Fin t, shiftedGap x hx t i ≤ B)
    (j : Fin (t + 1)) : shiftedGap x hx (t + 1) j ≤ B := by
  let s := splitIdx x hx t ht
  rcases lt_trichotomy j.val s.val with hlt | heq | hgt
  · have hj : j = (⟨j.val, hlt.trans s.isLt⟩ : Fin t).castSucc := by ext; rfl
    rw [hj, shiftedGap_succ_castSucc_of_lt hx ht hlt]
    exact hall _
  · have hj : j = s.castSucc := by ext; exact heq
    rw [hj]
    have hsum := shiftedGap_splitIdx_eq_add hx ht
    have hpos := shiftedGap_pos hx s.succ
    linarith [hall s]
  · by_cases hsucc : j.val = s.val + 1
    · have hj : j = s.succ := by ext; exact hsucc
      rw [hj]
      have hsum := shiftedGap_splitIdx_eq_add hx ht
      have hpos := shiftedGap_pos hx s.castSucc
      linarith [hall s]
    · have hj : j = (⟨j.val - 1, by omega⟩ : Fin t).succ := by ext; dsimp; omega
      have hgt' : s < (⟨j.val - 1, by omega⟩ : Fin t) := by change s.val < j.val - 1; omega
      rw [hj, shiftedGap_succ_succ_of_gt hx ht hgt']
      exact hall _

private theorem shiftedBlockSum_split_head {x : ℕ → UnitAddCircle} (hx : Function.Injective x)
    {r t : ℕ} (hr : 2 ≤ r) (ht : 1 ≤ t) :
    let s := splitIdx x hx t ht
    shiftedBlockSum x hx r (t + 1) s.castSucc =
      shiftedGap x hx t s +
        ∑ m ∈ Finset.range (r - 2),
          shiftedGap x hx (t + 1)
            ⟨(s.val + (m + 2)) % (t + 1), Nat.mod_lt _ (Nat.succ_pos t)⟩ := by
  intro s
  have hr_eq : r = (r - 2 + 1) + 1 := by omega
  rw [hr_eq, shiftedBlockSum_succ_left hx (r - 2 + 1) s.castSucc]
  have h1 : (⟨(s.castSucc.val + 1) % (t + 1), Nat.mod_lt _ (Nat.succ_pos t)⟩ : Fin (t + 1)) =
      s.succ := by
    ext
    dsimp
    exact Nat.mod_eq_of_lt (Nat.add_lt_add_right s.isLt 1)
  rw [h1, shiftedBlockSum_succ_left hx (r - 2) s.succ, ← add_assoc,
    ← shiftedGap_splitIdx_eq_add hx ht, shiftedBlockSum_def]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  congr 1
  ext
  dsimp
  rw [Nat.mod_add_mod]
  congr 1
  omega

/-- If no marked gap created at a slow step `n → n + 1` is split during `[n + 1, t)` and one of
the marked gaps is split at step `t → t + 1`, then the minimum `r`-block sum at time `t + 1` is at
most `(r - 1) * gapBoundFactor η ρ * maxBlockSum x r n`. -/
theorem minBlockSum_succ_le_of_first_marked_split {x : ℕ → UnitAddCircle}
    (hx : Function.Injective x) {r n t : ℕ} (hr : 2 ≤ r) (hn : 1 ≤ n) (ht : n + 1 ≤ t)
    {η ρ : ℝ}
    (hslow : (1 - η) * maxBlockSum x r n ≤ maxBlockSum x r (n + 1))
    (hρ : blockRatio x r (n + 1) ≤ ρ)
    (hsplit : ∃ j₀ : Fin (2 * r), shiftedPt x t ∈ markedInterval x hx r hn j₀)
    (hfirst : ∀ u ∈ Finset.Ico (n + 1) t, ∀ j : Fin (2 * r),
      shiftedPt x u ∉ markedInterval x hx r hn j) :
    minBlockSum x r (t + 1) ≤ ((r : ℝ) - 1) * (gapBoundFactor η ρ * maxBlockSum x r n) := by
  have hr1 : 1 ≤ r := le_trans (by omega) hr
  have ht1 : 1 ≤ t := by omega
  have ht2 : 1 ≤ t + 1 := Nat.succ_pos t
  set B : ℝ := gapBoundFactor η ρ * maxBlockSum x r n
  have hB_marked : ∀ j : Fin (2 * r), markedGap x hx r hn j ≤ B :=
    markedGap_le hx hr1 hn hslow hρ
  have hr_cast : (1 : ℝ) + ((r - 2 : ℕ) : ℝ) = (r : ℝ) - 1 := by
    rw [Nat.cast_sub hr]
    norm_num
    ring
  let sT := splitIdx x hx t ht1
  by_cases h2r : 2 * r ≤ n + 1
  · have h2r_t : 2 * r ≤ t := h2r.trans ht
    have hsurv_ex : ∀ j : Fin (2 * r),
        ∃! k : Fin t, shiftedInterval x hx t k = markedInterval x hx r hn j := fun j ↦
      existsUnique_intact_shiftedInterval_of_disjoint hx ht (markedGapIdx x hx r hn j)
        (fun u hu ↦ hfirst u hu j)
    let surv : Fin (2 * r) → Fin t := fun j ↦ Classical.choose (hsurv_ex j)
    have hsurv : ∀ j : Fin (2 * r),
        shiftedInterval x hx t (surv j) = markedInterval x hx r hn j := fun j ↦
      (Classical.choose_spec (hsurv_ex j)).1
    have hsurv_gap : ∀ j : Fin (2 * r), shiftedGap x hx t (surv j) ≤ B := fun j ↦ by
      rw [shiftedGap_eq_of_shiftedInterval_eq hx (hsurv j), ← markedGap_def]
      exact hB_marked j
    have hsurv_succ : ∀ (j : Fin (2 * r)) (hj : j.val + 1 < 2 * r),
        (surv ⟨j.val + 1, hj⟩).val = ((surv j).val + 1) % t := fun j hj ↦ by
      have h2 := hsurv ⟨j.val + 1, hj⟩
      rw [markedInterval_def, markedGapIdx_succ hx hn j hj] at h2
      exact intact_cyclic_succ_of_shiftedInterval_eq hx (Nat.succ_pos n) ht (hsurv j) h2
    have hsurv_add : ∀ (k : ℕ) (j : Fin (2 * r)) (hjk : j.val + k < 2 * r),
        (surv ⟨j.val + k, hjk⟩).val = ((surv j).val + k) % t := by
      intro k
      induction k with
      | zero =>
        intro j _
        dsimp
        exact (Nat.mod_eq_of_lt (surv j).isLt).symm
      | succ k ih =>
        intro j hjk
        have hstep := hsurv_succ ⟨j.val + k, by omega⟩ (by omega)
        have hfin : (⟨j.val + k + 1, by omega⟩ : Fin (2 * r)) = ⟨j.val + (k + 1), hjk⟩ := by
          ext; dsimp; omega
        rw [hfin] at hstep
        rw [hstep, ih j (by omega), Nat.mod_add_mod, Nat.add_assoc]
    obtain ⟨j₀, hj₀_mem⟩ := hsplit
    have hsT_eq : surv j₀ = sT :=
      eq_splitIdx_of_mem hx ht1 (by rw [hsurv j₀]; exact hj₀_mem)
    by_cases hj₀_le : j₀.val ≤ r
    · refine (minBlockSum_le_shiftedBlockSum hx r ht2 sT.castSucc).trans ?_
      rw [shiftedBlockSum_split_head hx hr ht1]
      have hhead : shiftedGap x hx t sT ≤ B := hsT_eq ▸ hsurv_gap j₀
      have htail :
          (∑ m ∈ Finset.range (r - 2),
            shiftedGap x hx (t + 1)
              ⟨(sT.val + (m + 2)) % (t + 1), Nat.mod_lt _ (Nat.succ_pos t)⟩) ≤
          ∑ _ ∈ Finset.range (r - 2), B := by
        refine Finset.sum_le_sum fun m hm ↦ ?_
        have hm_lt : m < r - 2 := Finset.mem_range.mp hm
        have hrot := shiftedGap_succ_rot_of_pos hx ht1 (u := m + 1) (by omega) (by omega)
        have hidx : (⟨(sT.val + (m + 1)) % t, Nat.mod_lt _ ht1⟩ : Fin t) =
            surv ⟨j₀.val + (m + 1), by omega⟩ := by
          ext
          dsimp
          rw [hsurv_add (m + 1) j₀ (by omega), hsT_eq]
        rw [hrot, hidx]
        exact hsurv_gap _
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at htail
      calc shiftedGap x hx t sT +
              ∑ m ∈ Finset.range (r - 2),
                shiftedGap x hx (t + 1)
                  ⟨(sT.val + (m + 2)) % (t + 1), Nat.mod_lt _ (Nat.succ_pos t)⟩
          ≤ B + ((r - 2 : ℕ) : ℝ) * B := add_le_add hhead htail
        _ = ((1 : ℝ) + ((r - 2 : ℕ) : ℝ)) * B := by ring
        _ = ((r : ℝ) - 1) * B := by rw [hr_cast]
    · set d : ℕ := r - 2
      have hd_le_t : d ≤ t := by omega
      have hd_le_j₀ : d ≤ j₀.val := by omega
      let start : Fin (t + 1) :=
        ⟨(sT.val + (t + 1 - d)) % (t + 1), Nat.mod_lt _ (Nat.succ_pos t)⟩
      refine (minBlockSum_le_shiftedBlockSum hx r ht2 start).trans ?_
      have hr_eq : r = (d + 1) + 1 := by omega
      have hblock_decomp : shiftedBlockSum x hx r (t + 1) start =
          shiftedBlockSum x hx d (t + 1) start +
            (shiftedGap x hx (t + 1) ⟨(start.val + d) % (t + 1), Nat.mod_lt _ (Nat.succ_pos t)⟩ +
              shiftedGap x hx (t + 1)
                ⟨(start.val + (d + 1)) % (t + 1), Nat.mod_lt _ (Nat.succ_pos t)⟩) := by
        rw [hr_eq, shiftedBlockSum_succ_right hx (d + 1) start,
          shiftedBlockSum_succ_right hx d start, add_assoc]
      rw [hblock_decomp]
      have hfd : (⟨(start.val + d) % (t + 1), Nat.mod_lt _ (Nat.succ_pos t)⟩ : Fin (t + 1)) =
          sT.castSucc := by
        ext
        dsimp [start]
        rw [Nat.mod_add_mod]
        have hsum : sT.val + (t + 1 - d) + d = sT.val + 1 * (t + 1) := by omega
        rw [hsum, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (Nat.lt_succ_of_lt sT.isLt)]
      have hfd1 : (⟨(start.val + (d + 1)) % (t + 1),
          Nat.mod_lt _ (Nat.succ_pos t)⟩ : Fin (t + 1)) = sT.succ := by
        ext
        dsimp [start]
        rw [Nat.mod_add_mod]
        have hsum : sT.val + (t + 1 - d) + (d + 1) = (sT.val + 1) + 1 * (t + 1) := by omega
        rw [hsum, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (Nat.add_lt_add_right sT.isLt 1)]
      rw [hfd, hfd1, ← shiftedGap_splitIdx_eq_add hx ht1, shiftedBlockSum_def]
      have hsplit_le : shiftedGap x hx t sT ≤ B := hsT_eq ▸ hsurv_gap j₀
      have hleft_le :
          (∑ k ∈ Finset.range d,
            shiftedGap x hx (t + 1)
              ⟨(start.val + k) % (t + 1), Nat.mod_lt _ (Nat.succ_pos t)⟩) ≤
          ∑ _ ∈ Finset.range d, B := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hk_lt : k < d := Finset.mem_range.mp hk
        let u : ℕ := t - d + k
        have hstart_eq :
            (⟨(start.val + k) % (t + 1), Nat.mod_lt _ (Nat.succ_pos t)⟩ : Fin (t + 1)) =
            ⟨(sT.val + (u + 1)) % (t + 1), Nat.mod_lt _ (Nat.succ_pos t)⟩ := by
          ext
          dsimp [start, u]
          rw [Nat.mod_add_mod]
          congr 1
          omega
        have hrot := shiftedGap_succ_rot_of_pos hx ht1 (u := u) (by omega) (by omega)
        let j : Fin (2 * r) := ⟨j₀.val - d + k, by omega⟩
        have hidx : (⟨(sT.val + u) % t, Nat.mod_lt _ ht1⟩ : Fin t) = surv j := by
          ext
          dsimp [u]
          have hj_lt : j.val + (d - k) < 2 * r := by dsimp [j]; omega
          have hadd := hsurv_add (d - k) j hj_lt
          have hfin : (⟨j.val + (d - k), hj_lt⟩ : Fin (2 * r)) = j₀ := by
            ext; dsimp [j]; omega
          rw [hfin, hsT_eq] at hadd
          rw [hadd, Nat.mod_add_mod]
          have hsum : (surv j).val + (d - k) + (t - d + k) = (surv j).val + 1 * t := by omega
          rw [hsum, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (surv j).isLt]
        rw [hstart_eq, hrot, hidx]
        exact hsurv_gap j
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hleft_le
      calc (∑ k ∈ Finset.range d,
              shiftedGap x hx (t + 1)
                ⟨(start.val + k) % (t + 1), Nat.mod_lt _ (Nat.succ_pos t)⟩) +
              shiftedGap x hx t sT
          ≤ ((r - 2 : ℕ) : ℝ) * B + B := add_le_add hleft_le hsplit_le
        _ = ((1 : ℝ) + ((r - 2 : ℕ) : ℝ)) * B := by ring
        _ = ((r : ℝ) - 1) * B := by rw [hr_cast]
  · have hsurj := markedGapIdx_surjective hx (r := r) hn (by omega)
    have ht_eq : t = n + 1 := by
      by_contra hne
      have hlt : n + 1 < t := lt_of_le_of_ne ht (Ne.symm hne)
      obtain ⟨i, hi, _⟩ :=
        existsUnique_mem_shiftedInterval hx (Nat.succ_pos n) (shiftedPt_mem_Ico x (n + 1))
      obtain ⟨j, hj⟩ := hsurj i
      have hmem : shiftedPt x (n + 1) ∈ markedInterval x hx r hn j := by
        rw [markedInterval_def, hj]
        exact hi
      exact hfirst (n + 1) (Finset.mem_Ico.mpr ⟨le_rfl, hlt⟩) j hmem
    have hall_t : ∀ i : Fin t, shiftedGap x hx t i ≤ B := by
      subst ht_eq
      intro i
      obtain ⟨j, rfl⟩ := hsurj i
      exact hB_marked j
    refine (minBlockSum_le_shiftedBlockSum hx r ht2 sT.castSucc).trans ?_
    rw [shiftedBlockSum_split_head hx hr ht1]
    have hhead : shiftedGap x hx t sT ≤ B := hall_t sT
    have htail :
        (∑ m ∈ Finset.range (r - 2),
          shiftedGap x hx (t + 1)
            ⟨(sT.val + (m + 2)) % (t + 1), Nat.mod_lt _ (Nat.succ_pos t)⟩) ≤
        ∑ _ ∈ Finset.range (r - 2), B :=
      Finset.sum_le_sum fun _ _ ↦ shiftedGap_succ_le_of_all_le hx ht1 hall_t _
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at htail
    calc shiftedGap x hx t sT +
            ∑ m ∈ Finset.range (r - 2),
              shiftedGap x hx (t + 1)
                ⟨(sT.val + (m + 2)) % (t + 1), Nat.mod_lt _ (Nat.succ_pos t)⟩
        ≤ B + ((r - 2 : ℕ) : ℝ) * B := add_le_add hhead htail
      _ = ((1 : ℝ) + ((r - 2 : ℕ) : ℝ)) * B := by ring
      _ = ((r : ℝ) - 1) * B := by rw [hr_cast]

/-- If no marked gap created at a slow step `n → n + 1` is split before time `T ≥ n + 2` and one
of the marked gaps is split at step `T - 1 → T`, then the minimum `r`-block sum at time `T` is at
most `(r - 1) * gapBoundFactor η ρ * maxBlockSum x r n`. -/
theorem minBlockSum_le_of_first_marked_split {x : ℕ → UnitAddCircle}
    (hx : Function.Injective x) {r n T : ℕ} (hr : 2 ≤ r) (hn : 1 ≤ n) (hT : n + 2 ≤ T)
    {η ρ : ℝ}
    (hslow : (1 - η) * maxBlockSum x r n ≤ maxBlockSum x r (n + 1))
    (hρ : blockRatio x r (n + 1) ≤ ρ)
    (hsplit : ∃ j₀ : Fin (2 * r), shiftedPt x (T - 1) ∈ markedInterval x hx r hn j₀)
    (hfirst : ∀ t ∈ Finset.Ico (n + 1) (T - 1), ∀ j : Fin (2 * r),
      shiftedPt x t ∉ markedInterval x hx r hn j) :
    minBlockSum x r T ≤ ((r : ℝ) - 1) * (gapBoundFactor η ρ * maxBlockSum x r n) := by
  have hTeq : T - 1 + 1 = T := by omega
  simpa [hTeq] using minBlockSum_succ_le_of_first_marked_split hx hr hn (t := T - 1) (by omega)
    hslow hρ hsplit hfirst

/-- Release-factor upper bound at time `t + 1`: if a marked gap from a slow step `n → n + 1` is
first split at step `t → t + 1` and `R_{t + 1} ≤ ρ`, then
`maxBlockSum x r (t + 1) ≤ releaseFactor r η ρ * maxBlockSum x r n`. -/
theorem maxBlockSum_succ_le_releaseFactor_of_first_marked_split {x : ℕ → UnitAddCircle}
    (hx : Function.Injective x) {r n t : ℕ} (hr : 2 ≤ r) (hn : 1 ≤ n) (ht : n + 1 ≤ t)
    {η ρ : ℝ}
    (hslow : (1 - η) * maxBlockSum x r n ≤ maxBlockSum x r (n + 1))
    (hρ_n : blockRatio x r (n + 1) ≤ ρ) (hρ_t : blockRatio x r (t + 1) ≤ ρ)
    (hsplit : ∃ j₀ : Fin (2 * r), shiftedPt x t ∈ markedInterval x hx r hn j₀)
    (hfirst : ∀ u ∈ Finset.Ico (n + 1) t, ∀ j : Fin (2 * r),
      shiftedPt x u ∉ markedInterval x hx r hn j) :
    maxBlockSum x r (t + 1) ≤ releaseFactor r η ρ * maxBlockSum x r n := by
  have hr1 : 1 ≤ r := le_trans (by omega) hr
  have ht2 : 1 ≤ t + 1 := Nat.succ_pos t
  have hρ_pos : 0 < ρ :=
    lt_of_lt_of_le zero_lt_one ((one_le_blockRatio hx hr1 (Nat.le_succ_of_le hn)).trans hρ_n)
  have hM_le : maxBlockSum x r (t + 1) ≤ ρ * minBlockSum x r (t + 1) :=
    (blockRatio_le_iff hx hr1 ht2).mp hρ_t
  have hmin_le := minBlockSum_succ_le_of_first_marked_split hx hr hn ht hslow hρ_n hsplit hfirst
  calc maxBlockSum x r (t + 1)
      ≤ ρ * minBlockSum x r (t + 1) := hM_le
    _ ≤ ρ * (((r : ℝ) - 1) * (gapBoundFactor η ρ * maxBlockSum x r n)) :=
        mul_le_mul_of_nonneg_left hmin_le hρ_pos.le
    _ = (ρ * (((r : ℝ) - 1) * gapBoundFactor η ρ)) * maxBlockSum x r n := by ring
    _ = releaseFactor r η ρ * maxBlockSum x r n := by
        rw [mul_gapBoundFactor_eq_releaseFactor r hρ_pos.ne']

/-- Release-factor upper bound at time `T ≥ n + 2`: if a marked gap from a slow step `n → n + 1` is
first split at step `T - 1 → T` and `R_T ≤ ρ`, then
`maxBlockSum x r T ≤ releaseFactor r η ρ * maxBlockSum x r n`. -/
theorem maxBlockSum_le_releaseFactor_of_first_marked_split {x : ℕ → UnitAddCircle}
    (hx : Function.Injective x) {r n T : ℕ} (hr : 2 ≤ r) (hn : 1 ≤ n) (hT : n + 2 ≤ T)
    {η ρ : ℝ}
    (hslow : (1 - η) * maxBlockSum x r n ≤ maxBlockSum x r (n + 1))
    (hρ_n : blockRatio x r (n + 1) ≤ ρ) (hρ_T : blockRatio x r T ≤ ρ)
    (hsplit : ∃ j₀ : Fin (2 * r), shiftedPt x (T - 1) ∈ markedInterval x hx r hn j₀)
    (hfirst : ∀ t ∈ Finset.Ico (n + 1) (T - 1), ∀ j : Fin (2 * r),
      shiftedPt x t ∉ markedInterval x hx r hn j) :
    maxBlockSum x r T ≤ releaseFactor r η ρ * maxBlockSum x r n := by
  have hTeq : T - 1 + 1 = T := by omega
  have hρ_T' : blockRatio x r (T - 1 + 1) ≤ ρ := by rwa [hTeq]
  simpa [hTeq] using maxBlockSum_succ_le_releaseFactor_of_first_marked_split hx hr hn (t := T - 1)
    (by omega) hslow hρ_n hρ_T' hsplit hfirst

end Papers.arxiv_2605_30959
