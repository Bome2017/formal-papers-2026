module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qihao Cheng, Qichen Liao, Hao Wu, Shuai
   Yang, "FINOM: Fast Sinkhorn on Non-uniform Meshes", arXiv:2605.26659v1,
   https://arxiv.org/abs/2605.26659v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Order.Interval.Finset.Fin

/-!
# Dividing Index and Quasi-Collinear Block Representation for 1D FINOM

This module formalizes Sections 2.1--2.2 of Qihao Cheng, Qichen Liao, Hao Wu, and Shuai Yang,
*FINOM: Fast Sinkhorn on Non-uniform Meshes* (`arXiv:2605.26659`), in rectangular generality
`N M : ℕ`. Given ascending 1D meshes `x : Fin N → ℝ` and `y : Fin M → ℝ` and entropic
regularization parameter `ε : ℝ`, we define the 1D `W_1` kernel matrix `K`, the dividing index
`ζ(i)`, the complementary lower and upper sub-blocks `K_L` and `K_U`, and their `O(N)`
quasi-collinear vector representations via ratio vectors and block-edge vectors.

## Main declarations

* `Papers.«arxiv-2605.26659».kernel1D`: the 1D kernel matrix `K i j = Real.exp (-|x i - y j| / ε)`.
* `Papers.«arxiv-2605.26659».dividingIndex`: the dividing index `ζ(i)` counting mesh points
  `y j ≤ x i`, together with boundary characterizations, monotonicity, and block-edge bounds
  `lowerLo`, `lowerHi`, `upperLo`, `upperHi` and their telescoping length sums.
* `Papers.«arxiv-2605.26659».lowerKernel`, `Papers.«arxiv-2605.26659».upperKernel`: the
  complementary staircase blocks partitioning `kernel1D` and satisfying the constant-ratio
  relations.
* `Papers.«arxiv-2605.26659».lowerRatio`, `Papers.«arxiv-2605.26659».lowerBlockEdge`,
  `Papers.«arxiv-2605.26659».upperRatio`, `Papers.«arxiv-2605.26659».upperBlockEdge`: the
  quasi-collinear vector representations and exact reconstruction theorems for `K_L` and `K_U`.
* `Papers.«arxiv-2605.26659».exX`, `Papers.«arxiv-2605.26659».exY`: the 5-point benchmark meshes
  and verified dividing indices, ratio vectors, and block-edge vectors.

## Source correspondence

* Kernel matrix `K`: Section 2.1 of `FINOM.tex`.
* Dividing index `ζ`: Definition 2.1 (Section 2.2) of `FINOM.tex`, generalized from `N × N` to
  `N × M` per Footnote 2.
* Partition `K = K_L + K_U` and constant-ratio relation: Equation (2.3) of `FINOM.tex`.
* Vector representations of `K_L` and `K_U`: Theorems 2.1 and 2.2 (Equations (2.4)--(2.9)) of
  `FINOM.tex`.
* Worked 5 × 5 example: Example 2.1 of `FINOM.tex`.
-/

@[expose] public section

open Finset
open scoped Matrix

namespace Papers.arxiv_2605_26659

/-! ### 1D Kernel Matrix -/

section Kernel1D

/-- The 1D entropic `W_1` kernel matrix `K` with entries `exp (-|x i - y j| / ε)`. -/
noncomputable def kernel1D {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ) (ε : ℝ) :
    Matrix (Fin N) (Fin M) ℝ :=
  Matrix.of fun i j ↦ Real.exp (-|x i - y j| / ε)

/-- Definitional formula for the 1D kernel matrix. -/
theorem kernel1D_def {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ) (ε : ℝ) :
    kernel1D x y ε = Matrix.of fun i j ↦ Real.exp (-|x i - y j| / ε) := rfl

/-- Entrywise evaluation of the 1D kernel matrix. -/
@[simp]
theorem kernel1D_apply {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ) (ε : ℝ)
    (i : Fin N) (j : Fin M) :
    kernel1D x y ε i j = Real.exp (-|x i - y j| / ε) := rfl

/-- Every entry of the 1D kernel matrix is strictly positive. -/
theorem kernel1D_pos {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ) (ε : ℝ)
    (i : Fin N) (j : Fin M) :
    0 < kernel1D x y ε i j := Real.exp_pos _

/-- Transposing the 1D kernel matrix swaps the source and target meshes `x` and `y`. -/
@[simp]
theorem kernel1D_transpose {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ) (ε : ℝ) :
    (kernel1D x y ε)ᵀ = kernel1D y x ε := by
  ext i j; simp [abs_sub_comm]

end Kernel1D

/-! ### Dividing Index and Block-Edge Bounds -/

section DividingIndex

/-- The dividing index `ζ(i)` of `x i` relative to `y`: the number of target nodes `y j` with
`y j ≤ x i`. -/
noncomputable def dividingIndex {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ) (i : Fin N) : ℕ :=
  (Finset.univ.filter fun j : Fin M ↦ y j ≤ x i).card

/-- Definitional formula for `dividingIndex`. -/
theorem dividingIndex_def {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ) (i : Fin N) :
    dividingIndex x y i = (Finset.univ.filter fun j : Fin M ↦ y j ≤ x i).card := rfl

/-- The dividing index is bounded above by the target mesh size `M`. -/
theorem dividingIndex_le {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ) (i : Fin N) :
    dividingIndex x y i ≤ M := by
  simpa [dividingIndex_def] using
    (Finset.card_filter_le (Finset.univ : Finset (Fin M)) fun j ↦ y j ≤ x i)

/-- For a strictly increasing target mesh `y`, `j.val < dividingIndex x y i` holds if and only
if `y j ≤ x i`. -/
theorem lt_dividingIndex_iff {N M : ℕ} {x : Fin N → ℝ} {y : Fin M → ℝ}
    (hy : StrictMono y) (i : Fin N) (j : Fin M) :
    j.val < dividingIndex x y i ↔ y j ≤ x i := by
  classical
  set S : Finset (Fin M) := Finset.univ.filter fun k : Fin M ↦ y k ≤ x i
  have himg_card : (S.image Fin.val).card = dividingIndex x y i := by
    rw [Finset.card_image_of_injective _ Fin.val_injective]; rfl
  have himg : S.image Fin.val = Finset.range (dividingIndex x y i) := by
    apply Finset.eq_of_subset_of_card_le
    · intro a ha
      rcases Finset.mem_image.mp ha with ⟨k, hk, rfl⟩
      have hsub : Finset.range (k.val + 1) ⊆ S.image Fin.val := by
        intro b hb
        have hbM : b < M := lt_of_le_of_lt (Finset.mem_range.mp hb |> Nat.lt_succ_iff.mp) k.isLt
        refine Finset.mem_image.mpr ⟨⟨b, hbM⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        exact le_trans (hy.monotone (Finset.mem_range.mp hb |> Nat.lt_succ_iff.mp))
          (Finset.mem_filter.mp hk).2
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_range, himg_card] at hcard
      exact Finset.mem_range.mpr (Nat.lt_of_succ_le hcard)
    · rw [Finset.card_range, himg_card]
  have hmem : j.val ∈ S.image Fin.val ↔ j.val ∈ Finset.range (dividingIndex x y i) := by
    rw [himg]
  simpa [S, Finset.mem_image, Finset.mem_filter, Finset.mem_range, Fin.val_inj] using hmem.symm

/-- For a strictly increasing target mesh `y`, `dividingIndex x y i ≤ j.val` holds if and only
if `x i < y j`. -/
theorem dividingIndex_le_iff {N M : ℕ} {x : Fin N → ℝ} {y : Fin M → ℝ}
    (hy : StrictMono y) (i : Fin N) (j : Fin M) :
    dividingIndex x y i ≤ j.val ↔ x i < y j := by
  rw [← not_lt, lt_dividingIndex_iff hy, not_le]

/-- Boundary case: `dividingIndex x y i = 0` iff `x i < y 0`. -/
theorem dividingIndex_eq_zero_iff {N M : ℕ} [NeZero M] {x : Fin N → ℝ} {y : Fin M → ℝ}
    (hy : StrictMono y) (i : Fin N) :
    dividingIndex x y i = 0 ↔ x i < y 0 := by
  rw [← Nat.le_zero, ← Fin.val_zero (n := M), dividingIndex_le_iff hy]

/-- Boundary case: `dividingIndex x y i = M` iff `y ⟨M - 1, ...⟩ ≤ x i`. -/
theorem dividingIndex_eq_card_iff {N M : ℕ} [NeZero M] {x : Fin N → ℝ} {y : Fin M → ℝ}
    (hy : StrictMono y) (i : Fin N) :
    dividingIndex x y i = M ↔ y ⟨M - 1, Nat.sub_lt (NeZero.pos M) Nat.one_pos⟩ ≤ x i := by
  rw [← lt_dividingIndex_iff hy i ⟨M - 1, Nat.sub_lt (NeZero.pos M) Nat.one_pos⟩]
  constructor
  · intro h; rw [h]; exact Nat.sub_lt (NeZero.pos M) Nat.one_pos
  · intro h
    have hle : M ≤ dividingIndex x y i := by
      have hsucc : M - 1 + 1 ≤ dividingIndex x y i := Nat.succ_le_of_lt h
      omega
    exact Nat.le_antisymm (dividingIndex_le x y i) hle

/-- When `y 0 ≤ x i` and `x i < y ⟨M - 1, ...⟩`, the dividing index `ζ = dividingIndex x y i`
lies strictly between `0` and `M`, satisfies `y ⟨ζ - 1, ...⟩ ≤ x i < y ⟨ζ, ...⟩`, and is the
unique index in `1 ≤ k < M` with `y ⟨k - 1, ...⟩ ≤ x i < y ⟨k, ...⟩`. -/
theorem dividingIndex_between_spec {N M : ℕ} [NeZero M] {x : Fin N → ℝ} {y : Fin M → ℝ}
    (hy : StrictMono y) (i : Fin N)
    (hlo : y 0 ≤ x i) (hhi : x i < y ⟨M - 1, Nat.sub_lt (NeZero.pos M) Nat.one_pos⟩) :
    ∃ (hpos : 0 < dividingIndex x y i) (hlt : dividingIndex x y i < M),
      y ⟨dividingIndex x y i - 1, Nat.lt_trans (Nat.sub_lt hpos Nat.one_pos) hlt⟩ ≤ x i ∧
        x i < y ⟨dividingIndex x y i, hlt⟩ ∧
        ∀ k (hk1 : 1 ≤ k) (hkM : k < M),
          y ⟨k - 1, Nat.lt_trans (Nat.sub_lt hk1 Nat.one_pos) hkM⟩ ≤ x i →
            x i < y ⟨k, hkM⟩ → k = dividingIndex x y i := by
  have hpos : 0 < dividingIndex x y i := by
    rw [Nat.pos_iff_ne_zero, ne_eq, dividingIndex_eq_zero_iff hy]; exact not_lt.mpr hlo
  have hlt : dividingIndex x y i < M := by
    refine lt_of_le_of_ne (dividingIndex_le x y i) ?_
    rw [ne_eq, dividingIndex_eq_card_iff hy]; exact not_le.mpr hhi
  refine ⟨hpos, hlt, ?_, ?_, ?_⟩
  · exact (lt_dividingIndex_iff hy i
      ⟨dividingIndex x y i - 1, Nat.lt_trans (Nat.sub_lt hpos Nat.one_pos) hlt⟩).mp
      (Nat.sub_lt hpos Nat.one_pos)
  · exact (dividingIndex_le_iff hy i ⟨dividingIndex x y i, hlt⟩).mp le_rfl
  · intro k hk1 hkM hklo hkhi
    have hlt_k : k - 1 < dividingIndex x y i :=
      (lt_dividingIndex_iff hy i ⟨k - 1, Nat.lt_trans (Nat.sub_lt hk1 Nat.one_pos) hkM⟩).mpr hklo
    have hle_k : dividingIndex x y i ≤ k := (dividingIndex_le_iff hy i ⟨k, hkM⟩).mpr hkhi
    omega

/-- Monotonicity of `dividingIndex` for a monotone source mesh `x`. -/
theorem dividingIndex_mono {N M : ℕ} {x : Fin N → ℝ} {y : Fin M → ℝ} (hx : Monotone x) :
    Monotone (dividingIndex x y) := by
  intro i₁ i₂ hi
  apply Finset.card_le_card
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact le_trans hj (hx hi)

/-- Lower column bound `ζ(i - 1)` (with `0` for `i = 0`) for the `i`-th lower block-edge. -/
noncomputable def lowerLo {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ) (i : Fin N) : ℕ :=
  if i.val = 0 then 0
  else dividingIndex x y ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩

/-- Upper column bound `ζ(i)` for the `i`-th lower block-edge. -/
noncomputable def lowerHi {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ) (i : Fin N) : ℕ :=
  dividingIndex x y i

/-- Lower column bound `ζ(i)` for the `i`-th upper block-edge. -/
noncomputable def upperLo {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ) (i : Fin N) : ℕ :=
  dividingIndex x y i

/-- Upper column bound `ζ(i + 1)` (with `M` for `i + 1 = N`) for the `i`-th upper block-edge. -/
noncomputable def upperHi {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ) (i : Fin N) : ℕ :=
  if h : i.val + 1 < N then dividingIndex x y ⟨i.val + 1, h⟩ else M

/-- Definitional formula for `lowerLo`. -/
theorem lowerLo_def {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ) (i : Fin N) :
    lowerLo x y i =
      if i.val = 0 then 0
      else dividingIndex x y ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ := rfl

/-- At `i = 0`, `lowerLo` equals `0`. -/
@[simp]
theorem lowerLo_zero {N M : ℕ} [NeZero N] (x : Fin N → ℝ) (y : Fin M → ℝ) :
    lowerLo x y 0 = 0 := by simp [lowerLo_def]

/-- At `i + 1`, `lowerLo` equals `dividingIndex x y i.castSucc`. -/
@[simp]
theorem lowerLo_succ {N M : ℕ} (x : Fin (N + 1) → ℝ) (y : Fin M → ℝ) (i : Fin N) :
    lowerLo x y i.succ = dividingIndex x y i.castSucc := by
  simp only [lowerLo_def, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false,
    ↓reduceIte, Nat.add_sub_cancel]; rfl

/-- Definitional formula for `lowerHi`. -/
theorem lowerHi_def {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ) (i : Fin N) :
    lowerHi x y i = dividingIndex x y i := rfl

/-- Definitional formula for `upperLo`. -/
theorem upperLo_def {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ) (i : Fin N) :
    upperLo x y i = dividingIndex x y i := rfl

/-- Definitional formula for `upperHi`. -/
theorem upperHi_def {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ) (i : Fin N) :
    upperHi x y i = if h : i.val + 1 < N then dividingIndex x y ⟨i.val + 1, h⟩ else M := rfl

/-- At `i.castSucc`, `upperHi` equals `dividingIndex x y i.succ`. -/
@[simp]
theorem upperHi_castSucc {N M : ℕ} (x : Fin (N + 1) → ℝ) (y : Fin M → ℝ) (i : Fin N) :
    upperHi x y i.castSucc = dividingIndex x y i.succ := by
  simp only [upperHi_def, Fin.val_castSucc, Nat.add_lt_add_iff_right, i.isLt, ↓reduceDIte]; rfl

/-- At the last row `N - 1`, `upperHi` equals `M`. -/
@[simp]
theorem upperHi_last {N M : ℕ} [NeZero N] (x : Fin N → ℝ) (y : Fin M → ℝ) :
    upperHi x y ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩ = M := by
  have hnot : ¬ (N - 1 + 1 < N) := by rw [Nat.sub_add_cancel (NeZero.pos N)]; exact lt_irrefl N
  simp [upperHi_def, hnot]

/-- `lowerLo x y i ≤ lowerHi x y i` for monotone `x`. -/
theorem lowerLo_le_lowerHi {N M : ℕ} {x : Fin N → ℝ} {y : Fin M → ℝ}
    (hx : Monotone x) (i : Fin N) : lowerLo x y i ≤ lowerHi x y i := by
  rw [lowerLo_def, lowerHi_def]
  split_ifs with h0
  · exact Nat.zero_le _
  · exact dividingIndex_mono hx (Nat.sub_le _ _)

/-- `lowerHi x y i ≤ M`. -/
theorem lowerHi_le {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ) (i : Fin N) :
    lowerHi x y i ≤ M := dividingIndex_le x y i

/-- `upperLo x y i ≤ upperHi x y i` for monotone `x`. -/
theorem upperLo_le_upperHi {N M : ℕ} {x : Fin N → ℝ} {y : Fin M → ℝ}
    (hx : Monotone x) (i : Fin N) : upperLo x y i ≤ upperHi x y i := by
  rw [upperLo_def, upperHi_def]
  split_ifs with h1
  · exact dividingIndex_mono hx (Nat.le_succ _)
  · exact dividingIndex_le x y i

/-- `upperHi x y i ≤ M`. -/
theorem upperHi_le {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ) (i : Fin N) :
    upperHi x y i ≤ M := by
  rw [upperHi_def]; split_ifs
  · exact dividingIndex_le x y _
  · exact le_rfl

private theorem sum_monotone_fin_diff {N : ℕ} (f : ℕ → ℕ)
    (hf : ∀ k, k < N → f k ≤ f (k + 1)) :
    ∑ i : Fin N, (f (i.val + 1) - f i.val) = f N - f 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Fin.sum_univ_castSucc]
      have hih := ih fun k hk ↦ hf k (Nat.lt_succ_of_lt hk)
      have hlast := hf N (Nat.lt_succ_self N)
      have h0N : f 0 ≤ f N := by
        suffices ∀ m, m ≤ N → f 0 ≤ f m from this N le_rfl
        intro m hm
        induction m with
        | zero => exact le_rfl
        | succ k ihk => exact le_trans (ihk (Nat.le_of_succ_le hm)) (hf k (Nat.lt_succ_of_lt hm))
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [hih]
      omega

/-- Telescoping sum of lower block-edge lengths equals `dividingIndex x y ⟨N - 1, ...⟩`. -/
theorem sum_lowerHi_sub_lowerLo {N M : ℕ} [NeZero N] {x : Fin N → ℝ} {y : Fin M → ℝ}
    (hx : Monotone x) :
    ∑ i : Fin N, (lowerHi x y i - lowerLo x y i) =
      dividingIndex x y ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩ := by
  let f : ℕ → ℕ := fun k ↦
    if k = 0 then 0
    else if hk : k - 1 < N then dividingIndex x y ⟨k - 1, hk⟩
    else dividingIndex x y ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩
  have hf : ∀ k, k < N → f k ≤ f (k + 1) := by
    intro k hkN
    by_cases h0 : k = 0
    · simp [f, h0]
    · have hk_sub : k - 1 < N := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hkN
      simp only [f, h0, ↓reduceIte, hk_sub, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        Nat.add_sub_cancel, hkN, ↓reduceDIte]
      exact dividingIndex_mono hx (Nat.sub_le _ _)
  have hterm : ∀ i : Fin N, lowerHi x y i - lowerLo x y i = f (i.val + 1) - f i.val := by
    intro i
    rw [lowerHi_def, lowerLo_def]
    by_cases h0 : i.val = 0
    · have hf0 : f i.val = 0 := by simp [f, h0]
      have hf1 : f (i.val + 1) = dividingIndex x y i := by simp [f, i.isLt]
      rw [ite_eq_left h0, hf0, hf1]
    · have hi_sub : i.val - 1 < N := Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt
      simp [f, h0, hi_sub, i.isLt]
  simp_rw [hterm]
  rw [sum_monotone_fin_diff f hf]
  simp [f, NeZero.ne N, Nat.sub_lt (NeZero.pos N) Nat.one_pos]

/-- Telescoping sum of upper block-edge lengths equals `M - dividingIndex x y 0`. -/
theorem sum_upperHi_sub_upperLo {N M : ℕ} [NeZero N] {x : Fin N → ℝ} {y : Fin M → ℝ}
    (hx : Monotone x) :
    ∑ i : Fin N, (upperHi x y i - upperLo x y i) = M - dividingIndex x y 0 := by
  let f : ℕ → ℕ := fun k ↦ if hk : k < N then dividingIndex x y ⟨k, hk⟩ else M
  have hf : ∀ k, k < N → f k ≤ f (k + 1) := by
    intro k hkN
    by_cases h1 : k + 1 < N
    · simp only [f, hkN, ↓reduceDIte, h1]; exact dividingIndex_mono hx (Nat.le_succ _)
    · simp only [f, hkN, ↓reduceDIte, h1]; exact dividingIndex_le x y ⟨k, hkN⟩
  have hterm : ∀ i : Fin N, upperHi x y i - upperLo x y i = f (i.val + 1) - f i.val := by
    intro i; rw [upperHi_def, upperLo_def]; simp [f, i.isLt]
  simp_rw [hterm]
  rw [sum_monotone_fin_diff f hf]
  have hNpos : 0 < N := NeZero.pos N
  have hNnot : ¬ (N < N) := lt_irrefl N
  simp only [f, hNnot, ↓reduceDIte, hNpos]; rfl

end DividingIndex

/-! ### Sub-blocks `K_L` and `K_U` and Constant-Ratio Identities -/

section SubBlocks

/-- Lower sub-block `K_L` induced by the dividing index. -/
noncomputable def lowerKernel {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ) (ε : ℝ) :
    Matrix (Fin N) (Fin M) ℝ :=
  Matrix.of fun i j ↦
    if j.val < dividingIndex x y i then Real.exp (-(x i - y j) / ε) else 0

/-- Upper sub-block `K_U` induced by the dividing index. -/
noncomputable def upperKernel {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ) (ε : ℝ) :
    Matrix (Fin N) (Fin M) ℝ :=
  Matrix.of fun i j ↦
    if dividingIndex x y i ≤ j.val then Real.exp (-(y j - x i) / ε) else 0

/-- Definitional formula for `lowerKernel`. -/
theorem lowerKernel_def {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ) (ε : ℝ) :
    lowerKernel x y ε = Matrix.of fun i j ↦
      if j.val < dividingIndex x y i then Real.exp (-(x i - y j) / ε) else 0 := rfl

/-- Entrywise evaluation of `lowerKernel`. -/
@[simp]
theorem lowerKernel_apply {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ) (ε : ℝ)
    (i : Fin N) (j : Fin M) :
    lowerKernel x y ε i j =
      if j.val < dividingIndex x y i then Real.exp (-(x i - y j) / ε) else 0 := rfl

/-- Definitional formula for `upperKernel`. -/
theorem upperKernel_def {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ) (ε : ℝ) :
    upperKernel x y ε = Matrix.of fun i j ↦
      if dividingIndex x y i ≤ j.val then Real.exp (-(y j - x i) / ε) else 0 := rfl

/-- Entrywise evaluation of `upperKernel`. -/
@[simp]
theorem upperKernel_apply {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ) (ε : ℝ)
    (i : Fin N) (j : Fin M) :
    upperKernel x y ε i j =
      if dividingIndex x y i ≤ j.val then Real.exp (-(y j - x i) / ε) else 0 := rfl

/-- Nonnegativity of `lowerKernel` entries. -/
theorem lowerKernel_nonneg {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ) (ε : ℝ)
    (i : Fin N) (j : Fin M) : 0 ≤ lowerKernel x y ε i j := by
  rw [lowerKernel_apply]; split_ifs
  · exact (Real.exp_pos _).le
  · exact le_rfl

/-- Nonnegativity of `upperKernel` entries. -/
theorem upperKernel_nonneg {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ) (ε : ℝ)
    (i : Fin N) (j : Fin M) : 0 ≤ upperKernel x y ε i j := by
  rw [upperKernel_apply]; split_ifs
  · exact (Real.exp_pos _).le
  · exact le_rfl

/-- `lowerKernel x y ε i j ≠ 0` iff `j.val < dividingIndex x y i`. -/
theorem lowerKernel_ne_zero_iff {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ) (ε : ℝ)
    (i : Fin N) (j : Fin M) :
    lowerKernel x y ε i j ≠ 0 ↔ j.val < dividingIndex x y i := by
  rw [lowerKernel_apply]; split_ifs with h <;> simp [h, (Real.exp_pos _).ne']

/-- `upperKernel x y ε i j ≠ 0` iff `dividingIndex x y i ≤ j.val`. -/
theorem upperKernel_ne_zero_iff {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ) (ε : ℝ)
    (i : Fin N) (j : Fin M) :
    upperKernel x y ε i j ≠ 0 ↔ dividingIndex x y i ≤ j.val := by
  rw [upperKernel_apply]; split_ifs with h <;> simp [h, (Real.exp_pos _).ne']

/-- Partition of the 1D kernel matrix: `K = K_L + K_U`. -/
theorem kernel1D_eq_lowerKernel_add_upperKernel {N M : ℕ} {x : Fin N → ℝ} {y : Fin M → ℝ}
    (hy : StrictMono y) (ε : ℝ) :
    kernel1D x y ε = lowerKernel x y ε + upperKernel x y ε := by
  ext i j
  simp only [Matrix.add_apply, kernel1D_apply, lowerKernel_apply, upperKernel_apply]
  by_cases hj : j.val < dividingIndex x y i
  · have hyj : y j ≤ x i := (lt_dividingIndex_iff hy i j).mp hj
    have hnot : ¬ dividingIndex x y i ≤ j.val := not_le.mpr hj
    simp only [hj, ↓reduceIte, hnot, add_zero]
    rw [abs_of_nonneg (sub_nonneg.mpr hyj)]
  · have hyj : x i < y j := (dividingIndex_le_iff hy i j).mp (not_lt.mp hj)
    have hle : dividingIndex x y i ≤ j.val := not_lt.mp hj
    simp only [hj, ↓reduceIte, hle, zero_add]
    rw [abs_of_neg (sub_neg.mpr hyj), neg_sub]

/-- Row-wise constant-ratio relation for `K_L`: for `i₁ ≤ i₂` and `j.val < dividingIndex x y i₁`,
`check_k i₁ j / check_k i₂ j = exp (-(x i₁ - x i₂) / ε)`. -/
theorem lowerKernel_div_eq {N M : ℕ} {x : Fin N → ℝ} {y : Fin M → ℝ}
    (hx : Monotone x) (ε : ℝ) {i₁ i₂ : Fin N} (hi : i₁ ≤ i₂) {j : Fin M}
    (hj : j.val < dividingIndex x y i₁) :
    lowerKernel x y ε i₁ j / lowerKernel x y ε i₂ j = Real.exp (-(x i₁ - x i₂) / ε) := by
  have hj₂ : j.val < dividingIndex x y i₂ := lt_of_lt_of_le hj (dividingIndex_mono hx hi)
  simp only [lowerKernel_apply, hj, hj₂, ↓reduceIte, ← Real.exp_sub]; congr 1; ring

/-- Row-wise constant-ratio relation for `K_U`: for `i₁ ≤ i₂` and
`dividingIndex x y i₂ ≤ j.val`, `hat_k i₁ j / hat_k i₂ j = exp (-(x i₂ - x i₁) / ε)`. -/
theorem upperKernel_div_eq {N M : ℕ} {x : Fin N → ℝ} {y : Fin M → ℝ}
    (hx : Monotone x) (ε : ℝ) {i₁ i₂ : Fin N} (hi : i₁ ≤ i₂) {j : Fin M}
    (hj : dividingIndex x y i₂ ≤ j.val) :
    upperKernel x y ε i₁ j / upperKernel x y ε i₂ j = Real.exp (-(x i₂ - x i₁) / ε) := by
  have hj₁ : dividingIndex x y i₁ ≤ j.val := le_trans (dividingIndex_mono hx hi) hj
  simp only [upperKernel_apply, hj₁, hj, ↓reduceIte, ← Real.exp_sub]; congr 1; ring

end SubBlocks

/-! ### Vector Representations of `K_L` and `K_U` -/

section VectorRepresentation

/-- The `i`-th ratio entry `r_i` of the lower block `K_L`, defaulting to `1` when
`check_k i 0 = 0`. -/
noncomputable def lowerRatio {N M : ℕ} [NeZero M] (x : Fin N → ℝ) (y : Fin M → ℝ) (ε : ℝ)
    (i : Fin (N - 1)) : ℝ :=
  let hi0 : i.val < N := lt_of_lt_of_le i.isLt (Nat.sub_le N 1)
  let hi1 : i.val + 1 < N := Nat.add_lt_of_lt_sub i.isLt
  if lowerKernel x y ε ⟨i.val, hi0⟩ 0 = 0 then 1
  else lowerKernel x y ε ⟨i.val + 1, hi1⟩ 0 / lowerKernel x y ε ⟨i.val, hi0⟩ 0

/-- Definitional formula for `lowerRatio`. -/
theorem lowerRatio_def {N M : ℕ} [NeZero M] (x : Fin N → ℝ) (y : Fin M → ℝ) (ε : ℝ)
    (i : Fin (N - 1)) :
    lowerRatio x y ε i =
      if lowerKernel x y ε ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le N 1)⟩ 0 = 0 then 1
      else lowerKernel x y ε ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ 0 /
        lowerKernel x y ε ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le N 1)⟩ 0 := rfl

/-- Explicit exponential formula for `lowerRatio` when `0 < dividingIndex x y i`. -/
theorem lowerRatio_eq_exp {N M : ℕ} [NeZero M] {x : Fin N → ℝ} {y : Fin M → ℝ}
    (hx : Monotone x) (ε : ℝ) (i : Fin (N - 1))
    (hpos : 0 < dividingIndex x y ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le N 1)⟩) :
    lowerRatio x y ε i =
      Real.exp (-(x ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ -
        x ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le N 1)⟩) / ε) := by
  have hi0 : i.val < N := lt_of_lt_of_le i.isLt (Nat.sub_le N 1)
  have hi1 : i.val + 1 < N := Nat.add_lt_of_lt_sub i.isLt
  have hne : lowerKernel x y ε ⟨i.val, hi0⟩ 0 ≠ 0 := (lowerKernel_ne_zero_iff x y ε _ 0).mpr hpos
  rw [lowerRatio_def, ite_eq_right hne]
  have hpos1 : 0 < dividingIndex x y ⟨i.val + 1, hi1⟩ :=
    lt_of_lt_of_le hpos (dividingIndex_mono hx (Nat.le_succ _ : (⟨i.val, hi0⟩ : Fin N) ≤ _))
  simp only [lowerKernel_apply, Fin.val_zero, hpos, hpos1, ↓reduceIte, ← Real.exp_sub]
  congr 1; ring

/-- The `i`-th block-edge vector `η_i` of the lower block `K_L`. -/
noncomputable def lowerBlockEdge {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ) (ε : ℝ) (i : Fin N) :
    Fin (lowerHi x y i - lowerLo x y i) → ℝ :=
  fun k ↦ lowerKernel x y ε i
    ⟨lowerLo x y i + k.val,
      lt_of_lt_of_le (Nat.add_lt_of_lt_sub' k.isLt) (lowerHi_le x y i)⟩

/-- Definitional formula for `lowerBlockEdge`. -/
theorem lowerBlockEdge_def {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ) (ε : ℝ) (i : Fin N)
    (k : Fin (lowerHi x y i - lowerLo x y i)) :
    lowerBlockEdge x y ε i k =
      lowerKernel x y ε i
        ⟨lowerLo x y i + k.val,
          lt_of_lt_of_le (Nat.add_lt_of_lt_sub' k.isLt) (lowerHi_le x y i)⟩ := rfl

/-- The `i`-th ratio entry `r'_i` of the upper block `K_U`, defaulting to `1` when
`hat_k (i + 1) (M - 1) = 0`. -/
noncomputable def upperRatio {N M : ℕ} [NeZero M] (x : Fin N → ℝ) (y : Fin M → ℝ) (ε : ℝ)
    (i : Fin (N - 1)) : ℝ :=
  let hi0 : i.val < N := lt_of_lt_of_le i.isLt (Nat.sub_le N 1)
  let hi1 : i.val + 1 < N := Nat.add_lt_of_lt_sub i.isLt
  let lastM : Fin M := ⟨M - 1, Nat.sub_lt (NeZero.pos M) Nat.one_pos⟩
  if upperKernel x y ε ⟨i.val + 1, hi1⟩ lastM = 0 then 1
  else upperKernel x y ε ⟨i.val, hi0⟩ lastM / upperKernel x y ε ⟨i.val + 1, hi1⟩ lastM

/-- Definitional formula for `upperRatio`. -/
theorem upperRatio_def {N M : ℕ} [NeZero M] (x : Fin N → ℝ) (y : Fin M → ℝ) (ε : ℝ)
    (i : Fin (N - 1)) :
    upperRatio x y ε i =
      let hi0 : i.val < N := lt_of_lt_of_le i.isLt (Nat.sub_le N 1)
      let hi1 : i.val + 1 < N := Nat.add_lt_of_lt_sub i.isLt
      let lastM : Fin M := ⟨M - 1, Nat.sub_lt (NeZero.pos M) Nat.one_pos⟩
      if upperKernel x y ε ⟨i.val + 1, hi1⟩ lastM = 0 then 1
      else upperKernel x y ε ⟨i.val, hi0⟩ lastM / upperKernel x y ε ⟨i.val + 1, hi1⟩ lastM :=
  rfl

/-- Explicit exponential formula for `upperRatio` when `dividingIndex x y (i + 1) < M`. -/
theorem upperRatio_eq_exp {N M : ℕ} [NeZero M] {x : Fin N → ℝ} {y : Fin M → ℝ}
    (hx : Monotone x) (ε : ℝ) (i : Fin (N - 1))
    (hlt : dividingIndex x y ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ < M) :
    upperRatio x y ε i =
      Real.exp (-(x ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ -
        x ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le N 1)⟩) / ε) := by
  have hi1 : i.val + 1 < N := Nat.add_lt_of_lt_sub i.isLt
  let lastM : Fin M := ⟨M - 1, Nat.sub_lt (NeZero.pos M) Nat.one_pos⟩
  have hle1 : dividingIndex x y ⟨i.val + 1, hi1⟩ ≤ lastM.val := Nat.le_pred_of_lt hlt
  have hne : upperKernel x y ε ⟨i.val + 1, hi1⟩ lastM ≠ 0 :=
    (upperKernel_ne_zero_iff x y ε _ lastM).mpr hle1
  rw [upperRatio_def, ite_eq_right hne]
  exact upperKernel_div_eq hx ε (Nat.le_succ _) hle1

/-- The `i`-th block-edge vector `η'_i` of the upper block `K_U`. -/
noncomputable def upperBlockEdge {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ) (ε : ℝ) (i : Fin N) :
    Fin (upperHi x y i - upperLo x y i) → ℝ :=
  fun k ↦ upperKernel x y ε i
    ⟨upperLo x y i + k.val,
      lt_of_lt_of_le (Nat.add_lt_of_lt_sub' k.isLt) (upperHi_le x y i)⟩

/-- Definitional formula for `upperBlockEdge`. -/
theorem upperBlockEdge_def {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ) (ε : ℝ) (i : Fin N)
    (k : Fin (upperHi x y i - upperLo x y i)) :
    upperBlockEdge x y ε i k =
      upperKernel x y ε i
        ⟨upperLo x y i + k.val,
          lt_of_lt_of_le (Nat.add_lt_of_lt_sub' k.isLt) (upperHi_le x y i)⟩ := rfl

/-- Uniqueness and existence of the lower block `s ≤ i` containing column `j`. -/
theorem existsUnique_lowerBlock {N M : ℕ} {x : Fin N → ℝ} {y : Fin M → ℝ}
    (hx : Monotone x) {i : Fin N} {j : Fin M} (hj : j.val < dividingIndex x y i) :
    ∃! s : Fin N, s ≤ i ∧ lowerLo x y s ≤ j.val ∧ j.val < lowerHi x y s := by
  let S : Finset (Fin N) := Finset.univ.filter fun t : Fin N ↦ j.val < dividingIndex x y t
  have hS : S.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  let s := S.min' hS
  have hs_le : s ≤ i := Finset.min'_le S i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
  have hs_hi : j.val < lowerHi x y s := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
  have hs_lo : lowerLo x y s ≤ j.val := by
    rw [lowerLo_def]; split_ifs with h0
    · exact Nat.zero_le _
    · by_contra hnot
      have hs_pred : s.val - 1 < N := Nat.lt_of_le_of_lt (Nat.sub_le _ _) s.isLt
      have hmem : (⟨s.val - 1, hs_pred⟩ : Fin N) ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp hnot⟩
      have : s.val ≤ s.val - 1 := Finset.min'_le S _ hmem
      omega
  refine ⟨s, ⟨hs_le, hs_lo, hs_hi⟩, ?_⟩
  rintro t ⟨_, ht_lo, ht_hi⟩
  apply le_antisymm
  · by_contra hlt
    have hst : s < t := not_le.mp hlt
    have hpred : dividingIndex x y s ≤ lowerLo x y t := by
      rw [lowerLo_def, ite_eq_right (Nat.ne_zero_of_lt hst)]
      exact dividingIndex_mono hx (Nat.le_sub_one_of_lt hst)
    exact (not_le.mpr (lt_of_lt_of_le hs_hi hpred)) ht_lo
  · exact Finset.min'_le S t (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht_hi⟩)

/-- Uniqueness and existence of the upper block `i ≤ s` containing column `j`. -/
theorem existsUnique_upperBlock {N M : ℕ} {x : Fin N → ℝ} {y : Fin M → ℝ}
    (hx : Monotone x) {i : Fin N} {j : Fin M} (hj : dividingIndex x y i ≤ j.val) :
    ∃! s : Fin N, i ≤ s ∧ upperLo x y s ≤ j.val ∧ j.val < upperHi x y s := by
  let S : Finset (Fin N) := Finset.univ.filter fun t : Fin N ↦ dividingIndex x y t ≤ j.val
  have hS : S.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  let s := S.max' hS
  have hs_le : i ≤ s := Finset.le_max' S i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
  have hs_lo : upperLo x y s ≤ j.val := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
  have hs_hi : j.val < upperHi x y s := by
    rw [upperHi_def]; split_ifs with h1
    · by_contra hnot
      have hmem : (⟨s.val + 1, h1⟩ : Fin N) ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hnot⟩
      have : s.val + 1 ≤ s.val := Finset.le_max' S _ hmem
      omega
    · exact j.isLt
  refine ⟨s, ⟨hs_le, hs_lo, hs_hi⟩, ?_⟩
  rintro t ⟨_, ht_lo, ht_hi⟩
  apply le_antisymm
  · exact Finset.le_max' S t (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht_lo⟩)
  · by_contra hlt
    have hts : t < s := not_le.mp hlt
    have hsucc : upperHi x y t ≤ dividingIndex x y s := by
      rw [upperHi_def, dite_eq_left (lt_of_le_of_lt (hts : t.val + 1 ≤ s.val) s.isLt)]
      exact dividingIndex_mono hx (hts : t.val + 1 ≤ s.val)
    exact (not_le.mpr (lt_of_lt_of_le ht_hi hsucc)) hs_lo

private theorem prod_Ico_exp_diff {N : ℕ} (x : Fin N → ℝ) (ε : ℝ) {a b : Fin N}
    (hab : a ≤ b) :
    (∏ t ∈ Finset.Ico a.val b.val,
      if ht : t + 1 < N then
        Real.exp (-(x ⟨t + 1, ht⟩ - x ⟨t, Nat.lt_of_succ_lt ht⟩) / ε)
      else 1) = Real.exp (-(x b - x a) / ε) := by
  suffices ∀ k (hkN : k < N) (hak : a.val ≤ k),
      (∏ t ∈ Finset.Ico a.val k,
        if ht : t + 1 < N then
          Real.exp (-(x ⟨t + 1, ht⟩ - x ⟨t, Nat.lt_of_succ_lt ht⟩) / ε)
        else 1) = Real.exp (-(x ⟨k, hkN⟩ - x a) / ε) from this b.val b.isLt hab
  intro k hkN hak
  induction k with
  | zero =>
      have ha_eq : a = ⟨0, hkN⟩ := Fin.ext (Nat.le_zero.mp hak)
      simp [ha_eq]
  | succ k ih =>
      rcases eq_or_lt_of_le hak with h_eq | h_lt
      · have ha_eq : a = ⟨k + 1, hkN⟩ := Fin.ext h_eq
        simp [ha_eq]
      · have hk_le : a.val ≤ k := Nat.lt_succ_iff.mp h_lt
        rw [Finset.prod_Ico_succ_top hk_le, ih (Nat.lt_of_succ_lt hkN) hk_le, dite_eq_left hkN,
          ← Real.exp_add]
        congr 1; ring

/-- On the unique lower block `s ≤ i` with `lowerLo x y s ≤ j.val < lowerHi x y s`,
`lowerKernel x y ε i j` factors as the product of `lowerRatio` over `Finset.Ico s.val i.val`
times `lowerBlockEdge x y ε s`. -/
theorem lowerKernel_eq_prod_lowerRatio_mul_lowerBlockEdge_of_mem {N M : ℕ} [NeZero M]
    {x : Fin N → ℝ} {y : Fin M → ℝ} (hx : Monotone x) (ε : ℝ)
    {i s : Fin N} {j : Fin M} (hsi : s ≤ i)
    (hlo : lowerLo x y s ≤ j.val) (hhi : j.val < lowerHi x y s) :
    lowerKernel x y ε i j =
      (∏ t ∈ Finset.Ico s.val i.val,
        if ht : t < N - 1 then lowerRatio x y ε ⟨t, ht⟩ else 1) *
        lowerBlockEdge x y ε s ⟨j.val - lowerLo x y s, Nat.sub_lt_sub_right hlo hhi⟩ := by
  have hj_lt_s : j.val < dividingIndex x y s := hhi
  have hj : j.val < dividingIndex x y i := lt_of_lt_of_le hj_lt_s (dividingIndex_mono hx hsi)
  have hdiv : lowerKernel x y ε s j / lowerKernel x y ε i j = Real.exp (-(x s - x i) / ε) :=
    lowerKernel_div_eq hx ε hsi hj_lt_s
  have hne_i : lowerKernel x y ε i j ≠ 0 := (lowerKernel_ne_zero_iff x y ε i j).mpr hj
  have hk_eq : lowerKernel x y ε i j = Real.exp (-(x i - x s) / ε) * lowerKernel x y ε s j := by
    have hmul : lowerKernel x y ε s j = Real.exp (-(x s - x i) / ε) * lowerKernel x y ε i j := by
      rw [← hdiv, div_mul_cancel₀ _ hne_i]
    have hrec : Real.exp (-(x i - x s) / ε) * Real.exp (-(x s - x i) / ε) = 1 := by
      rw [← Real.exp_add]; convert Real.exp_zero using 2; ring
    calc lowerKernel x y ε i j = 1 * lowerKernel x y ε i j := (one_mul _).symm
      _ = (Real.exp (-(x i - x s) / ε) * Real.exp (-(x s - x i) / ε)) *
          lowerKernel x y ε i j := by rw [hrec]
      _ = Real.exp (-(x i - x s) / ε) *
          (Real.exp (-(x s - x i) / ε) * lowerKernel x y ε i j) := by ring
      _ = Real.exp (-(x i - x s) / ε) * lowerKernel x y ε s j := by rw [hmul]
  have hprod :
      (∏ t ∈ Finset.Ico s.val i.val,
        if ht : t < N - 1 then lowerRatio x y ε ⟨t, ht⟩ else 1) =
        Real.exp (-(x i - x s) / ε) := by
    rw [← prod_Ico_exp_diff x ε hsi]
    refine Finset.prod_congr rfl fun t ht ↦ ?_
    have ht1N : t + 1 < N := lt_of_le_of_lt (Finset.mem_Ico.mp ht).2 i.isLt
    have htN1 : t < N - 1 := Nat.lt_sub_of_add_lt ht1N
    rw [dite_eq_left htN1, dite_eq_left ht1N]
    have hpos_t : 0 < dividingIndex x y ⟨t, Nat.lt_of_succ_lt ht1N⟩ :=
      lt_of_lt_of_le (lt_of_le_of_lt (Nat.zero_le _) hj_lt_s)
        (dividingIndex_mono hx (Finset.mem_Ico.mp ht).1)
    exact lowerRatio_eq_exp hx ε ⟨t, htN1⟩ hpos_t
  rw [hk_eq, hprod, lowerBlockEdge_def]
  congr 2; ext; exact (Nat.add_sub_of_le hlo).symm

/-- Vector representation of `K_L`: for `j.val < dividingIndex x y i`, there is a unique
`s ≤ i` with `lowerLo x y s ≤ j.val < lowerHi x y s`, and for that `s` we have
`lowerKernel x y ε i j` expressed as the product of `lowerRatio` times `lowerBlockEdge`. -/
theorem lowerKernel_eq_prod_lowerRatio_mul_lowerBlockEdge {N M : ℕ} [NeZero M]
    {x : Fin N → ℝ} {y : Fin M → ℝ} (hx : Monotone x) (ε : ℝ)
    {i : Fin N} {j : Fin M} (hj : j.val < dividingIndex x y i) :
    ∃! s : Fin N, ∃ (_hsi : s ≤ i) (hlo : lowerLo x y s ≤ j.val) (hhi : j.val < lowerHi x y s),
      lowerKernel x y ε i j =
        (∏ t ∈ Finset.Ico s.val i.val,
          if ht : t < N - 1 then lowerRatio x y ε ⟨t, ht⟩ else 1) *
          lowerBlockEdge x y ε s ⟨j.val - lowerLo x y s, Nat.sub_lt_sub_right hlo hhi⟩ := by
  rcases existsUnique_lowerBlock hx hj with ⟨s, ⟨hsi, hlo, hhi⟩, hs_uniq⟩
  refine ⟨s, ⟨hsi, hlo, hhi,
    lowerKernel_eq_prod_lowerRatio_mul_lowerBlockEdge_of_mem hx ε hsi hlo hhi⟩, ?_⟩
  rintro t ⟨ht_le, ht_lo, ht_hi, _⟩
  exact hs_uniq t ⟨ht_le, ht_lo, ht_hi⟩

/-- On the unique upper block `i ≤ s` with `upperLo x y s ≤ j.val < upperHi x y s`,
`upperKernel x y ε i j` factors as the product of `upperRatio` over `Finset.Ico i.val s.val`
times `upperBlockEdge x y ε s`. -/
theorem upperKernel_eq_prod_upperRatio_mul_upperBlockEdge_of_mem {N M : ℕ} [NeZero M]
    {x : Fin N → ℝ} {y : Fin M → ℝ} (hx : Monotone x) (ε : ℝ)
    {i s : Fin N} {j : Fin M} (his : i ≤ s)
    (hlo : upperLo x y s ≤ j.val) (hhi : j.val < upperHi x y s) :
    upperKernel x y ε i j =
      (∏ t ∈ Finset.Ico i.val s.val,
        if ht : t < N - 1 then upperRatio x y ε ⟨t, ht⟩ else 1) *
        upperBlockEdge x y ε s ⟨j.val - upperLo x y s, Nat.sub_lt_sub_right hlo hhi⟩ := by
  have hj_ge_s : dividingIndex x y s ≤ j.val := hlo
  have hdiv : upperKernel x y ε i j / upperKernel x y ε s j = Real.exp (-(x s - x i) / ε) :=
    upperKernel_div_eq hx ε his hj_ge_s
  have hne_s : upperKernel x y ε s j ≠ 0 := (upperKernel_ne_zero_iff x y ε s j).mpr hj_ge_s
  have hk_eq : upperKernel x y ε i j = Real.exp (-(x s - x i) / ε) * upperKernel x y ε s j := by
    rw [← hdiv, div_mul_cancel₀ _ hne_s]
  have hprod :
      (∏ t ∈ Finset.Ico i.val s.val,
        if ht : t < N - 1 then upperRatio x y ε ⟨t, ht⟩ else 1) =
        Real.exp (-(x s - x i) / ε) := by
    rw [← prod_Ico_exp_diff x ε his]
    refine Finset.prod_congr rfl fun t ht ↦ ?_
    have hts : t < s.val := (Finset.mem_Ico.mp ht).2
    have ht1N : t + 1 < N := lt_of_le_of_lt hts s.isLt
    have htN1 : t < N - 1 := Nat.lt_sub_of_add_lt ht1N
    rw [dite_eq_left htN1, dite_eq_left ht1N]
    have hlt_t1 : dividingIndex x y ⟨t + 1, ht1N⟩ < M :=
      lt_of_le_of_lt (le_trans (dividingIndex_mono hx (Nat.succ_le_of_lt hts)) hj_ge_s) j.isLt
    exact upperRatio_eq_exp hx ε ⟨t, htN1⟩ hlt_t1
  rw [hk_eq, hprod, upperBlockEdge_def]
  congr 2; ext; exact (Nat.add_sub_of_le hlo).symm

/-- Vector representation of `K_U`: for `dividingIndex x y i ≤ j.val`, there is a unique
`s ≥ i` with `upperLo x y s ≤ j.val < upperHi x y s`, and for that `s` we have
`upperKernel x y ε i j` expressed as the product of `upperRatio` times `upperBlockEdge`. -/
theorem upperKernel_eq_prod_upperRatio_mul_upperBlockEdge {N M : ℕ} [NeZero M]
    {x : Fin N → ℝ} {y : Fin M → ℝ} (hx : Monotone x) (ε : ℝ)
    {i : Fin N} {j : Fin M} (hj : dividingIndex x y i ≤ j.val) :
    ∃! s : Fin N, ∃ (_his : i ≤ s) (hlo : upperLo x y s ≤ j.val) (hhi : j.val < upperHi x y s),
      upperKernel x y ε i j =
        (∏ t ∈ Finset.Ico i.val s.val,
          if ht : t < N - 1 then upperRatio x y ε ⟨t, ht⟩ else 1) *
          upperBlockEdge x y ε s ⟨j.val - upperLo x y s, Nat.sub_lt_sub_right hlo hhi⟩ := by
  rcases existsUnique_upperBlock hx hj with ⟨s, ⟨his, hlo, hhi⟩, hs_uniq⟩
  refine ⟨s, ⟨his, hlo, hhi,
    upperKernel_eq_prod_upperRatio_mul_upperBlockEdge_of_mem hx ε his hlo hhi⟩, ?_⟩
  rintro t ⟨ht_le, ht_lo, ht_hi, _⟩
  exact hs_uniq t ⟨ht_le, ht_lo, ht_hi⟩

/-- Iterative row reconstruction for `K_L` (shared prefix): for `i : Fin N` and
`j.val < dividingIndex x y i.castSucc`, row `i.succ` is `lowerRatio i` times row `i.castSucc`. -/
theorem lowerKernel_succ_row_prefix {N M : ℕ} [NeZero M] {x : Fin (N + 1) → ℝ}
    {y : Fin M → ℝ} (hx : Monotone x) (ε : ℝ) (i : Fin N) {j : Fin M}
    (hj : j.val < dividingIndex x y i.castSucc) :
    lowerKernel x y ε i.succ j =
      lowerRatio x y ε ⟨i.val, Nat.lt_of_lt_of_eq i.isLt (Nat.add_sub_cancel N 1).symm⟩ *
        lowerKernel x y ε i.castSucc j := by
  have hj_succ : j.val < dividingIndex x y i.succ :=
    lt_of_lt_of_le hj (dividingIndex_mono hx (Fin.castSucc_le_succ i))
  have hpos : 0 < dividingIndex x y ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ :=
    lt_of_le_of_lt (Nat.zero_le _) hj
  rw [lowerRatio_eq_exp hx ε ⟨i.val, Nat.lt_of_lt_of_eq i.isLt (Nat.add_sub_cancel N 1).symm⟩ hpos]
  simp only [lowerKernel_apply, hj, hj_succ, ↓reduceIte, ← Real.exp_add]
  congr 1
  rw [(Fin.ext rfl : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (N + 1)) = i.castSucc),
    (Fin.ext rfl : (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (N + 1)) = i.succ)]
  ring

/-- On row `i`, columns in `[lowerLo x y i, lowerHi x y i)` equal `lowerBlockEdge x y ε i`. -/
theorem lowerKernel_eq_lowerBlockEdge {N M : ℕ} {x : Fin N → ℝ} {y : Fin M → ℝ} (ε : ℝ)
    {i : Fin N} {j : Fin M} (hlo : lowerLo x y i ≤ j.val) (hhi : j.val < lowerHi x y i) :
    lowerKernel x y ε i j =
      lowerBlockEdge x y ε i ⟨j.val - lowerLo x y i, Nat.sub_lt_sub_right hlo hhi⟩ := by
  rw [lowerBlockEdge_def]; congr 1; ext; exact (Nat.add_sub_of_le hlo).symm

/-- Iterative row reconstruction for `K_U` (shared suffix): for `i : Fin N` and
`dividingIndex x y i.succ ≤ j.val`, row `i.castSucc` is `upperRatio i` times row `i.succ`. -/
theorem upperKernel_castSucc_row_suffix {N M : ℕ} [NeZero M] {x : Fin (N + 1) → ℝ}
    {y : Fin M → ℝ} (hx : Monotone x) (ε : ℝ) (i : Fin N) {j : Fin M}
    (hj : dividingIndex x y i.succ ≤ j.val) :
    upperKernel x y ε i.castSucc j =
      upperRatio x y ε ⟨i.val, Nat.lt_of_lt_of_eq i.isLt (Nat.add_sub_cancel N 1).symm⟩ *
        upperKernel x y ε i.succ j := by
  have hj_cast : dividingIndex x y i.castSucc ≤ j.val :=
    le_trans (dividingIndex_mono hx (Fin.castSucc_le_succ i)) hj
  have hlt : dividingIndex x y ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ < M :=
    lt_of_le_of_lt hj j.isLt
  rw [upperRatio_eq_exp hx ε ⟨i.val, Nat.lt_of_lt_of_eq i.isLt (Nat.add_sub_cancel N 1).symm⟩ hlt]
  simp only [upperKernel_apply, hj, hj_cast, ↓reduceIte, ← Real.exp_add]
  congr 1
  rw [(Fin.ext rfl : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (N + 1)) = i.castSucc),
    (Fin.ext rfl : (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (N + 1)) = i.succ)]
  ring

/-- On row `i`, columns in `[upperLo x y i, upperHi x y i)` equal `upperBlockEdge x y ε i`. -/
theorem upperKernel_eq_upperBlockEdge {N M : ℕ} {x : Fin N → ℝ} {y : Fin M → ℝ} (ε : ℝ)
    {i : Fin N} {j : Fin M} (hlo : upperLo x y i ≤ j.val) (hhi : j.val < upperHi x y i) :
    upperKernel x y ε i j =
      upperBlockEdge x y ε i ⟨j.val - upperLo x y i, Nat.sub_lt_sub_right hlo hhi⟩ := by
  rw [upperBlockEdge_def]; congr 1; ext; exact (Nat.add_sub_of_le hlo).symm

end VectorRepresentation

/-! ### Worked 5 × 5 Example -/

section Example

/-- Benchmark source mesh `x = (1, 3, 7, 9, 12)`. -/
def exX : Fin 5 → ℝ := ![1, 3, 7, 9, 12]

/-- Benchmark target mesh `y = (2, 5, 6, 9, 10)`. -/
def exY : Fin 5 → ℝ := ![2, 5, 6, 9, 10]

/-- `exX` is strictly increasing. -/
theorem exX_strictMono : StrictMono exX := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [exX] at hij ⊢ <;> norm_num at hij ⊢

/-- `exY` is strictly increasing. -/
theorem exY_strictMono : StrictMono exY := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [exY] at hij ⊢ <;> norm_num at hij ⊢

/-- The dividing index of `(exX, exY)` is `(0, 1, 3, 4, 5)`. -/
theorem ex_dividingIndex : dividingIndex exX exY = ![0, 1, 3, 4, 5] := by
  ext i; fin_cases i
  all_goals
    simp only [dividingIndex_def, exX, exY]; rw [Finset.card_filter]
    simp only [Fin.sum_univ_five, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four]
    norm_num

/-- Exact lower ratio vector `r = [1, λ^4, λ^2, λ^3]` for `λ = exp (-1 / ε)` on `(exX, exY)`. -/
theorem ex_lowerRatio (ε : ℝ) :
    let lam := Real.exp (-1 / ε)
    lowerRatio exX exY ε = ![1, lam ^ 4, lam ^ 2, lam ^ 3] := by
  intro lam; ext i
  have hx := exX_strictMono.monotone
  have h0 : dividingIndex exX exY 0 = 0 := by simp [ex_dividingIndex]
  have h1 : dividingIndex exX exY 1 = 1 := by simp [ex_dividingIndex]
  have h2 : dividingIndex exX exY 2 = 3 := by simp [ex_dividingIndex]
  have h3 : dividingIndex exX exY 3 = 4 := by simp [ex_dividingIndex]
  fin_cases i
  · simp [lowerRatio_def, lowerKernel_apply, h0]
  · change lowerRatio exX exY ε 1 = lam ^ 4
    rw [lowerRatio_eq_exp (y := exY) hx ε 1 (by simpa using Nat.zero_lt_one.trans_eq h1.symm)]
    simp [exX, lam, ← Real.exp_nat_mul]; ring
  · change lowerRatio exX exY ε 2 = lam ^ 2
    rw [lowerRatio_eq_exp (y := exY) hx ε 2 (by simpa using (by omega : 0 < 3).trans_eq h2.symm)]
    simp [exX, lam, ← Real.exp_nat_mul]; ring
  · change lowerRatio exX exY ε 3 = lam ^ 3
    rw [lowerRatio_eq_exp (y := exY) hx ε 3 (by simpa using (by omega : 0 < 4).trans_eq h3.symm)]
    simp [exX, lam, ← Real.exp_nat_mul]; ring

/-- Exact upper ratio vector `r' = [λ^2, λ^4, λ^2, 1]` for `λ = exp (-1 / ε)` on `(exX, exY)`. -/
theorem ex_upperRatio (ε : ℝ) :
    let lam := Real.exp (-1 / ε)
    upperRatio exX exY ε = ![lam ^ 2, lam ^ 4, lam ^ 2, 1] := by
  intro lam; ext i
  have hx := exX_strictMono.monotone
  have h1 : dividingIndex exX exY 1 = 1 := by simp [ex_dividingIndex]
  have h2 : dividingIndex exX exY 2 = 3 := by simp [ex_dividingIndex]
  have h3 : dividingIndex exX exY 3 = 4 := by simp [ex_dividingIndex]
  have h4 : dividingIndex exX exY 4 = 5 := by simp [ex_dividingIndex]
  fin_cases i
  · change upperRatio exX exY ε 0 = lam ^ 2
    rw [upperRatio_eq_exp (y := exY) hx ε 0 (by simp [h1])]
    simp [exX, lam, ← Real.exp_nat_mul]; ring
  · change upperRatio exX exY ε 1 = lam ^ 4
    rw [upperRatio_eq_exp (y := exY) hx ε 1 (by simp [h2])]
    simp [exX, lam, ← Real.exp_nat_mul]; ring
  · change upperRatio exX exY ε 2 = lam ^ 2
    rw [upperRatio_eq_exp (y := exY) hx ε 2 (by simp [h3])]
    simp [exX, lam, ← Real.exp_nat_mul]; ring
  · simp [upperRatio_def, upperKernel_apply, h4]

private theorem ex_lowerBlockEdge_entry (ε : ℝ) (i j : Fin 5) (hlo : lowerLo exX exY i ≤ j.val)
    (hhi : j.val < lowerHi exX exY i) (k : Fin (lowerHi exX exY i - lowerLo exX exY i))
    (hk : k.val = j.val - lowerLo exX exY i) :
    lowerBlockEdge exX exY ε i k = Real.exp (-(exX i - exY j) / ε) := by
  have hidx : k = ⟨j.val - lowerLo exX exY i, Nat.sub_lt_sub_right hlo hhi⟩ := Fin.ext hk
  rw [hidx, ← lowerKernel_eq_lowerBlockEdge ε hlo hhi, lowerKernel_apply]; exact ite_eq_left hhi

private theorem ex_upperBlockEdge_entry (ε : ℝ) (i j : Fin 5) (hlo : upperLo exX exY i ≤ j.val)
    (hhi : j.val < upperHi exX exY i) (k : Fin (upperHi exX exY i - upperLo exX exY i))
    (hk : k.val = j.val - upperLo exX exY i) :
    upperBlockEdge exX exY ε i k = Real.exp (-(exY j - exX i) / ε) := by
  have hidx : k = ⟨j.val - upperLo exX exY i, Nat.sub_lt_sub_right hlo hhi⟩ := Fin.ext hk
  rw [hidx, ← upperKernel_eq_upperBlockEdge ε hlo hhi, upperKernel_apply]; exact ite_eq_left hlo

/-- Exact lower block-edge lengths and entries on `(exX, exY)`: `η_1 = []`, `η_2 = [λ]`,
`η_3 = [λ^2, λ]`, `η_4 = [1]`, `η_5 = [λ^2]`. -/
theorem ex_lowerBlockEdge_list (ε : ℝ) :
    let lam := Real.exp (-1 / ε)
    (List.ofFn (lowerBlockEdge exX exY ε 0) = []) ∧
      (List.ofFn (lowerBlockEdge exX exY ε 1) = [lam]) ∧
      (List.ofFn (lowerBlockEdge exX exY ε 2) = [lam ^ 2, lam]) ∧
      (List.ofFn (lowerBlockEdge exX exY ε 3) = [1]) ∧
      (List.ofFn (lowerBlockEdge exX exY ε 4) = [lam ^ 2]) := by
  intro lam
  have h0 : dividingIndex exX exY 0 = 0 := by simp [ex_dividingIndex]
  have h1 : dividingIndex exX exY 1 = 1 := by simp [ex_dividingIndex]
  have h2 : dividingIndex exX exY 2 = 3 := by simp [ex_dividingIndex]
  have h3 : dividingIndex exX exY 3 = 4 := by simp [ex_dividingIndex]
  have h4 : dividingIndex exX exY 4 = 5 := by simp [ex_dividingIndex]
  have hlo0 : lowerLo exX exY 0 = 0 := by simp [lowerLo_def]
  have hlo1 : lowerLo exX exY 1 = 0 := by simp [lowerLo_def, h0]
  have hlo2 : lowerLo exX exY 2 = 1 := by simp [lowerLo_def, h1]
  have hlo3 : lowerLo exX exY 3 = 3 := by simp [lowerLo_def, h2]
  have hlo4 : lowerLo exX exY 4 = 4 := by simp [lowerLo_def, h3]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact List.eq_nil_of_length_eq_zero (by simp [hlo0, lowerHi_def, h0])
  · apply List.ext_getElem (by simp [hlo1, lowerHi_def, h1]); intro n hn1 _
    obtain rfl : n = 0 := by simpa [hlo1, lowerHi_def, h1] using hn1
    rw [List.getElem_ofFn, List.getElem_singleton,
      ex_lowerBlockEdge_entry ε 1 0 (by simp [hlo1]) (by simp [lowerHi_def, h1]) _
        (by simp [hlo1])]
    simp [exX, exY, lam]; ring
  · apply List.ext_getElem (by simp [hlo2, lowerHi_def, h2]); intro n hn1 _
    rcases (by simp [hlo2, lowerHi_def, h2] at hn1; omega : n = 0 ∨ n = 1) with rfl | rfl
    · rw [List.getElem_ofFn, List.getElem_cons_zero,
        ex_lowerBlockEdge_entry ε 2 1 (by simp [hlo2]) (by simp [lowerHi_def, h2]) _
          (by simp [hlo2])]
      simp [exX, exY, lam, ← Real.exp_nat_mul]; ring
    · rw [List.getElem_ofFn, List.getElem_cons_succ, List.getElem_cons_zero,
        ex_lowerBlockEdge_entry ε 2 2 (by simp [hlo2]) (by simp [lowerHi_def, h2]) _
          (by simp [hlo2])]
      simp [exX, exY, lam]; ring
  · apply List.ext_getElem (by simp [hlo3, lowerHi_def, h3]); intro n hn1 _
    obtain rfl : n = 0 := by simpa [hlo3, lowerHi_def, h3] using hn1
    rw [List.getElem_ofFn, List.getElem_singleton,
      ex_lowerBlockEdge_entry ε 3 3 (by simp [hlo3]) (by simp [lowerHi_def, h3]) _
        (by simp [hlo3])]
    simp [exX, exY]
  · apply List.ext_getElem (by simp [hlo4, lowerHi_def, h4]); intro n hn1 _
    obtain rfl : n = 0 := by simpa [hlo4, lowerHi_def, h4] using hn1
    rw [List.getElem_ofFn, List.getElem_singleton,
      ex_lowerBlockEdge_entry ε 4 4 (by simp [hlo4]) (by simp [lowerHi_def, h4]) _
        (by simp [hlo4])]
    simp [exX, exY, lam, ← Real.exp_nat_mul]; ring

/-- Exact upper block-edge lengths and entries on `(exX, exY)`: `η'_1 = [λ]`,
`η'_2 = [λ^2, λ^3]`, `η'_3 = [λ^2]`, `η'_4 = [λ]`, `η'_5 = []`. -/
theorem ex_upperBlockEdge_list (ε : ℝ) :
    let lam := Real.exp (-1 / ε)
    (List.ofFn (upperBlockEdge exX exY ε 0) = [lam]) ∧
      (List.ofFn (upperBlockEdge exX exY ε 1) = [lam ^ 2, lam ^ 3]) ∧
      (List.ofFn (upperBlockEdge exX exY ε 2) = [lam ^ 2]) ∧
      (List.ofFn (upperBlockEdge exX exY ε 3) = [lam]) ∧
      (List.ofFn (upperBlockEdge exX exY ε 4) = []) := by
  intro lam
  have h0 : dividingIndex exX exY 0 = 0 := by simp [ex_dividingIndex]
  have h1 : dividingIndex exX exY 1 = 1 := by simp [ex_dividingIndex]
  have h2 : dividingIndex exX exY 2 = 3 := by simp [ex_dividingIndex]
  have h3 : dividingIndex exX exY 3 = 4 := by simp [ex_dividingIndex]
  have h4 : dividingIndex exX exY 4 = 5 := by simp [ex_dividingIndex]
  have hhi0 : upperHi exX exY 0 = 1 := by simp [upperHi_def, h1]
  have hhi1 : upperHi exX exY 1 = 3 := by simp [upperHi_def, h2]
  have hhi2 : upperHi exX exY 2 = 4 := by simp [upperHi_def, h3]
  have hhi3 : upperHi exX exY 3 = 5 := by simp [upperHi_def, h4]
  have hhi4 : upperHi exX exY 4 = 5 := by simp [upperHi_def]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply List.ext_getElem (by simp [upperLo_def, h0, hhi0]); intro n hn1 _
    obtain rfl : n = 0 := by simpa [upperLo_def, h0, hhi0] using hn1
    rw [List.getElem_ofFn, List.getElem_singleton,
      ex_upperBlockEdge_entry ε 0 0 (by simp [upperLo_def, h0]) (by simp [hhi0]) _
        (by simp [upperLo_def, h0])]
    simp [exX, exY, lam]; ring
  · apply List.ext_getElem (by simp [upperLo_def, h1, hhi1]); intro n hn1 _
    rcases (by simp [upperLo_def, h1, hhi1] at hn1; omega : n = 0 ∨ n = 1) with rfl | rfl
    · rw [List.getElem_ofFn, List.getElem_cons_zero,
        ex_upperBlockEdge_entry ε 1 1 (by simp [upperLo_def, h1]) (by simp [hhi1]) _
          (by simp [upperLo_def, h1])]
      simp [exX, exY, lam, ← Real.exp_nat_mul]; ring
    · rw [List.getElem_ofFn, List.getElem_cons_succ, List.getElem_cons_zero,
        ex_upperBlockEdge_entry ε 1 2 (by simp [upperLo_def, h1]) (by simp [hhi1]) _
          (by simp [upperLo_def, h1])]
      simp [exX, exY, lam, ← Real.exp_nat_mul]; ring
  · apply List.ext_getElem (by simp [upperLo_def, h2, hhi2]); intro n hn1 _
    obtain rfl : n = 0 := by simpa [upperLo_def, h2, hhi2] using hn1
    rw [List.getElem_ofFn, List.getElem_singleton,
      ex_upperBlockEdge_entry ε 2 3 (by simp [upperLo_def, h2]) (by simp [hhi2]) _
        (by simp [upperLo_def, h2])]
    simp [exX, exY, lam, ← Real.exp_nat_mul]; ring
  · apply List.ext_getElem (by simp [upperLo_def, h3, hhi3]); intro n hn1 _
    obtain rfl : n = 0 := by simpa [upperLo_def, h3, hhi3] using hn1
    rw [List.getElem_ofFn, List.getElem_singleton,
      ex_upperBlockEdge_entry ε 3 4 (by simp [upperLo_def, h3]) (by simp [hhi3]) _
        (by simp [upperLo_def, h3])]
    simp [exX, exY, lam]; ring
  · exact List.eq_nil_of_length_eq_zero (by simp [upperLo_def, h4, hhi4])

end Example

end Papers.arxiv_2605_26659
