module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Agnijo Banerjee and Lawrence Hollom,
"Uniformly balanced $H$-factors in multicoloured complete graphs", arXiv:2601.18789 (v1),
https://arxiv.org/abs/2601.18789. Original paper copyright (c) 2026 Agnijo Banerjee and
Lawrence Hollom, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Swap Difference Space, Swap Classification, and Angle Cones (`arXiv:2601.18789v1`)

This module formalizes the finite color-count space $Y$, swap difference space $X$, swap vectors
$g(x)$, swap classification predicates, swap angles $\theta(x)$, and angle cones $W_\theta$ from
Section 3 ( and ) of Agnijo Banerjee and
Lawrence Hollom, *Uniformly balanced $H$-factors in multicoloured complete graphs*
(`arXiv:2601.18789v1`). All theorems are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2601_18789.swapCountSet`, `Papers.arxiv_2601_18789.swapDiffSet`,
  `Papers.arxiv_2601_18789.swapCountSet_def`, `Papers.arxiv_2601_18789.swapDiffSet_def`,
  `Papers.arxiv_2601_18789.mem_swapCountSet_iff`,
  `Papers.arxiv_2601_18789.mem_swapDiffSet_iff`,
  `Papers.arxiv_2601_18789.sub_mem_swapDiffSet`,
  `Papers.arxiv_2601_18789.neg_mem_swapDiffSet`,
  `Papers.arxiv_2601_18789.neg_mem_swapDiffSet_iff`,
  `Papers.arxiv_2601_18789.zero_mem_swapDiffSet`,
  `Papers.arxiv_2601_18789.single_sub_single_mem_swapDiffSet`,
  `Papers.arxiv_2601_18789.one_le_of_mem_swapDiffSet`,
  `Papers.arxiv_2601_18789.card_swapDiffSet_lt`:
  finite sets $Y$ and $X$ of edge color counts and swap differences, closure properties, and the
  cardinality bound $|X| < (4r)^k$.
- `Papers.arxiv_2601_18789.swapVec`, `Papers.arxiv_2601_18789.swapVec_def`,
  `Papers.arxiv_2601_18789.swapVec_zero`, `Papers.arxiv_2601_18789.swapVec_single`,
  `Papers.arxiv_2601_18789.swapVec_add`, `Papers.arxiv_2601_18789.map_swapVec`,
  `Papers.arxiv_2601_18789.swapVec_neg`, `Papers.arxiv_2601_18789.swapVec_sub`,
  `Papers.arxiv_2601_18789.swapVec_single_sub_single`,
  `Papers.arxiv_2601_18789.exists_ne_zero_swapVec`,
  `Papers.arxiv_2601_18789.norm_swapVec_le`,
  `Papers.arxiv_2601_18789.norm_swapVec_le_four_mul_sub_one`,
  `Papers.arxiv_2601_18789.norm_swapVec_le_four_mul`:
  the swap vector map $g(x) = \sum_{i=1}^k x_i s_i$, linearity, norm bounds, and existence of
  non-zero swap vectors.
- `Papers.arxiv_2601_18789.IsSmallSwap`, `Papers.arxiv_2601_18789.IsIncreasingSwap`,
  `Papers.arxiv_2601_18789.IsDecreasingSwap`, `Papers.arxiv_2601_18789.isSmallSwap_def`,
  `Papers.arxiv_2601_18789.isIncreasingSwap_def`,
  `Papers.arxiv_2601_18789.isDecreasingSwap_def`,
  `Papers.arxiv_2601_18789.isSmallSwap_iff`, `Papers.arxiv_2601_18789.isIncreasingSwap_iff`,
  `Papers.arxiv_2601_18789.isDecreasingSwap_iff`,
  `Papers.arxiv_2601_18789.isDecreasingSwap_neg_iff`,
  `Papers.arxiv_2601_18789.isIncreasingSwap_neg_iff`,
  `Papers.arxiv_2601_18789.isSmallSwap_neg_iff`,
  `Papers.arxiv_2601_18789.isSmallSwap_or_isIncreasingSwap_or_isDecreasingSwap`:
  classification and trichotomy of swaps relative to $L = 8(r - 1)^2$.
- `Papers.arxiv_2601_18789.swapAngle`, `Papers.arxiv_2601_18789.swapAngle_def`,
  `Papers.arxiv_2601_18789.swapAngle_of_swapVec_eq_zero`,
  `Papers.arxiv_2601_18789.swapAngle_of_eq_zero`,
  `Papers.arxiv_2601_18789.swapAngle_of_ne_zero`,
  `Papers.arxiv_2601_18789.swapAngle_nonneg`,
  `Papers.arxiv_2601_18789.swapAngle_le_pi_div_two`,
  `Papers.arxiv_2601_18789.swapAngle_neg`,
  `Papers.arxiv_2601_18789.sin_swapAngle_eq`,
  `Papers.arxiv_2601_18789.sin_swapAngle_mul_norm_eq`,
  `Papers.arxiv_2601_18789.angleCone`, `Papers.arxiv_2601_18789.angleCone_def`,
  `Papers.arxiv_2601_18789.mem_angleCone_iff`,
  `Papers.arxiv_2601_18789.angleCone_subset_swapDiffSet`,
  `Papers.arxiv_2601_18789.zero_mem_angleCone`,
  `Papers.arxiv_2601_18789.angleCone_mono`,
  `Papers.arxiv_2601_18789.mem_angleCone_iff_swapAngle_lt`,
  `Papers.arxiv_2601_18789.swapAngle_lt_of_mem_angleCone`,
  `Papers.arxiv_2601_18789.neg_mem_angleCone_iff`,
  `Papers.arxiv_2601_18789.abs_inner_lt_of_mem_angleCone`:
  swap angles $\theta(x) \in [0, \pi / 2]$ and the angle-cone filter $W_\theta \subseteq X$.

## Source correspondence

Corresponds to `main.tex`, Section 3 (
lines 384–436 and `\eqref{eq:max-g-dist}`, line 673):
- Lines 384, 391: `swapCountSet`, `swapDiffSet`, `card_swapDiffSet_lt`.
- `\eqref{eq:define-g}` (line 401), `\eqref{eq:max-g-dist}` (line 673): `swapVec`,
  `norm_swapVec_le_four_mul`.
- Lines 404–412: `IsSmallSwap`, `IsIncreasingSwap`, `IsDecreasingSwap`,
  `isSmallSwap_or_isIncreasingSwap_or_isDecreasingSwap`.
-  (line 423), `\eqref{eq:def_w_theta}` (line 432): `swapAngle`, `angleCone`.

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace

namespace Papers.arxiv_2601_18789

section SwapSets

/-- The finite set $Y$ of $k$-color edge-count vectors summing to $2(r - 1)$, representing the
color multiplicities of edges incident to one side of a vertex swap. -/
def swapCountSet (k r : ℕ) : Finset (Fin k → ℤ) :=
  (Fintype.piFinset fun _ : Fin k ↦ Finset.Icc (0 : ℤ) (2 * ((r : ℤ) - 1))).filter
    fun y ↦ ∑ i, y i = 2 * ((r : ℤ) - 1)

/-- Definitional expansion of `swapCountSet`. -/
theorem swapCountSet_def (k r : ℕ) :
    swapCountSet k r =
      (Fintype.piFinset fun _ : Fin k ↦ Finset.Icc (0 : ℤ) (2 * ((r : ℤ) - 1))).filter
        fun y ↦ ∑ i, y i = 2 * ((r : ℤ) - 1) := by
  rfl

/-- Membership characterization for `swapCountSet`. -/
@[simp, grind =]
theorem mem_swapCountSet_iff {k r : ℕ} {y : Fin k → ℤ} :
    y ∈ swapCountSet k r ↔
      (∀ i, 0 ≤ y i ∧ y i ≤ 2 * ((r : ℤ) - 1)) ∧ ∑ i, y i = 2 * ((r : ℤ) - 1) := by
  simp [swapCountSet_def, Fintype.mem_piFinset, Finset.mem_Icc]

/-- The finite set $X$ of swap color-count difference vectors with zero sum and $\ell_1$-norm
at most $4(r - 1)$. -/
def swapDiffSet (k r : ℕ) : Finset (Fin k → ℤ) :=
  (Fintype.piFinset fun _ : Fin k ↦
    Finset.Icc (-(2 * ((r : ℤ) - 1))) (2 * ((r : ℤ) - 1))).filter
    fun x ↦ ∑ i, x i = 0 ∧ ∑ i, |x i| ≤ 4 * ((r : ℤ) - 1)

/-- Definitional expansion of `swapDiffSet`. -/
theorem swapDiffSet_def (k r : ℕ) :
    swapDiffSet k r =
      (Fintype.piFinset fun _ : Fin k ↦
        Finset.Icc (-(2 * ((r : ℤ) - 1))) (2 * ((r : ℤ) - 1))).filter
        fun x ↦ ∑ i, x i = 0 ∧ ∑ i, |x i| ≤ 4 * ((r : ℤ) - 1) := by
  rfl

/-- Membership characterization for `swapDiffSet`. -/
@[simp, grind =]
theorem mem_swapDiffSet_iff {k r : ℕ} {x : Fin k → ℤ} :
    x ∈ swapDiffSet k r ↔
      (∀ i, -(2 * ((r : ℤ) - 1)) ≤ x i ∧ x i ≤ 2 * ((r : ℤ) - 1)) ∧
        ∑ i, x i = 0 ∧ ∑ i, |x i| ≤ 4 * ((r : ℤ) - 1) := by
  simp [swapDiffSet_def, Fintype.mem_piFinset, Finset.mem_Icc]

/-- The difference of any two vectors in `swapCountSet k r` lies in `swapDiffSet k r`. -/
theorem sub_mem_swapDiffSet {k r : ℕ} {y₁ y₂ : Fin k → ℤ}
    (hy₁ : y₁ ∈ swapCountSet k r) (hy₂ : y₂ ∈ swapCountSet k r) :
    y₁ - y₂ ∈ swapDiffSet k r := by
  rw [mem_swapCountSet_iff] at hy₁ hy₂
  rw [mem_swapDiffSet_iff]
  refine ⟨fun i ↦ ?_, ?_, ?_⟩
  · have h₁ := hy₁.1 i
    have h₂ := hy₂.1 i
    simp only [Pi.sub_apply]
    omega
  · simp only [Pi.sub_apply, Finset.sum_sub_distrib, hy₁.2, hy₂.2, sub_self]
  · calc
      ∑ i, |(y₁ - y₂) i| ≤ ∑ i, (y₁ i + y₂ i) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have h₁ := (hy₁.1 i).1
        have h₂ := (hy₂.1 i).1
        calc
          |(y₁ - y₂) i| = |y₁ i - y₂ i| := rfl
          _ ≤ |y₁ i| + |y₂ i| := abs_sub (y₁ i) (y₂ i)
          _ = y₁ i + y₂ i := by rw [abs_of_nonneg h₁, abs_of_nonneg h₂]
      _ = ∑ i, y₁ i + ∑ i, y₂ i := Finset.sum_add_distrib
      _ = 4 * ((r : ℤ) - 1) := by
        rw [hy₁.2, hy₂.2]
        ring

/-- `swapDiffSet k r` is closed under negation. -/
theorem neg_mem_swapDiffSet {k r : ℕ} {x : Fin k → ℤ} (hx : x ∈ swapDiffSet k r) :
    -x ∈ swapDiffSet k r := by
  rw [mem_swapDiffSet_iff] at hx ⊢
  refine ⟨fun i ↦ ?_, ?_, ?_⟩
  · have hi := hx.1 i
    simp only [Pi.neg_apply]
    omega
  · simp only [Pi.neg_apply, Finset.sum_neg_distrib, hx.2.1, neg_zero]
  · simpa only [Pi.neg_apply, abs_neg] using hx.2.2

/-- Negation equivalence for membership in `swapDiffSet k r`. -/
theorem neg_mem_swapDiffSet_iff {k r : ℕ} {x : Fin k → ℤ} :
    -x ∈ swapDiffSet k r ↔ x ∈ swapDiffSet k r :=
  ⟨fun h ↦ by simpa only [neg_neg] using neg_mem_swapDiffSet h, neg_mem_swapDiffSet⟩

/-- The zero vector belongs to `swapDiffSet k r` whenever `1 ≤ r`. -/
theorem zero_mem_swapDiffSet {k r : ℕ} (hr : 1 ≤ r) : (0 : Fin k → ℤ) ∈ swapDiffSet k r := by
  rw [mem_swapDiffSet_iff]
  refine ⟨fun _ ↦ ?_, by simp, ?_⟩
  · simp only [Pi.zero_apply]
    omega
  · simp only [Pi.zero_apply, abs_zero, Finset.sum_const_zero]
    omega

/-- The elementary difference vector `Pi.single i 1 - Pi.single j 1` belongs to `swapDiffSet k r`
whenever `2 ≤ r` and `i ≠ j`. -/
theorem single_sub_single_mem_swapDiffSet {k r : ℕ} (hr : 2 ≤ r) {i j : Fin k} (hij : i ≠ j) :
    Pi.single i (1 : ℤ) - Pi.single j 1 ∈ swapDiffSet k r := by
  classical
  rw [mem_swapDiffSet_iff]
  refine ⟨fun m ↦ ?_, ?_, ?_⟩
  · simp only [Pi.sub_apply, Pi.single_apply]
    split_ifs <;> omega
  · simp only [Pi.sub_apply, Finset.sum_sub_distrib, Finset.sum_pi_single',
      Finset.mem_univ, ite_true, sub_self]
  · have hsum : ∑ m : Fin k,
        |(Pi.single i (1 : ℤ) : Fin k → ℤ) m - (Pi.single j (1 : ℤ) : Fin k → ℤ) m| = 2 := by
      have hpoint : ∀ m : Fin k,
          |(Pi.single i (1 : ℤ) : Fin k → ℤ) m - (Pi.single j (1 : ℤ) : Fin k → ℤ) m| =
            (if m = i then (1 : ℤ) else 0) + (if m = j then (1 : ℤ) else 0) := by
        intro m
        simp only [Pi.single_apply]
        split_ifs with h1 h2
        · exact absurd (h1.symm.trans h2) hij
        · simp
        · simp
        · simp
      simp_rw [hpoint, Finset.sum_add_distrib]
      simp
    have hle : (2 : ℤ) ≤ 4 * ((r : ℤ) - 1) := by omega
    simpa [Pi.sub_apply] using hsum.le.trans hle

/-- Membership in `swapDiffSet k r` forces `1 ≤ r`. -/
theorem one_le_of_mem_swapDiffSet {k r : ℕ} {x : Fin k → ℤ} (hx : x ∈ swapDiffSet k r) :
    1 ≤ r := by
  have hsum := (mem_swapDiffSet_iff.mp hx).2.2
  have hnonneg : (0 : ℤ) ≤ ∑ i : Fin k, |x i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  omega

/-- Cardinality upper bound `|swapDiffSet k r| < (4 * r) ^ k` for `1 ≤ k` and `1 ≤ r`. -/
theorem card_swapDiffSet_lt {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) :
    (swapDiffSet k r).card < (4 * r) ^ k := by
  let B : Finset ℤ := Finset.Icc (-(2 * ((r : ℤ) - 1))) (2 * ((r : ℤ) - 1))
  have hsub : swapDiffSet k r ⊆ Fintype.piFinset fun _ : Fin k ↦ B := Finset.filter_subset _ _
  have hcardB : B.card = 4 * r - 3 := by
    rw [Int.card_Icc]
    omega
  calc
    (swapDiffSet k r).card ≤ (Fintype.piFinset fun _ : Fin k ↦ B).card := Finset.card_le_card hsub
    _ = B.card ^ k := by simp
    _ = (4 * r - 3) ^ k := by rw [hcardB]
    _ < (4 * r) ^ k := Nat.pow_lt_pow_left (by omega) (by omega)

end SwapSets

section SwapVec

/-- The swap vector $g(x) = \sum_{i=1}^k x_i s_i$ associated to an integer difference vector
$x : \mathrm{Fin}\,k \to \mathbb{Z}$ and color family $s : \mathrm{Fin}\,k \to E$. -/
def swapVec {k : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (s : Fin k → E) (x : Fin k → ℤ) : E :=
  ∑ i : Fin k, (x i : ℝ) • s i

/-- Definitional expansion of `swapVec`. -/
theorem swapVec_def {k : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (s : Fin k → E) (x : Fin k → ℤ) :
    swapVec s x = ∑ i : Fin k, (x i : ℝ) • s i := by
  rfl

/-- Evaluating `swapVec` at `0` gives `0`. -/
@[simp]
theorem swapVec_zero {k : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E] (s : Fin k → E) :
    swapVec s 0 = 0 := by
  simp [swapVec_def]

/-- Evaluating `swapVec` at a single coordinate impulse `Pi.single i a` gives `(a : ℝ) • s i`. -/
@[simp]
theorem swapVec_single {k : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (s : Fin k → E) (i : Fin k) (a : ℤ) :
    swapVec s (Pi.single i a) = (a : ℝ) • s i := by
  classical
  simp [swapVec_def, Pi.single_apply, ite_smul]

/-- `swapVec` preserves addition in the difference vector. -/
theorem swapVec_add {k : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (s : Fin k → E) (x y : Fin k → ℤ) :
    swapVec s (x + y) = swapVec s x + swapVec s y := by
  simp [swapVec_def, add_smul, Finset.sum_add_distrib]

/-- Linear maps commute with `swapVec` by post-composing the color family. -/
theorem map_swapVec {k : ℕ} {E F : Type*} [AddCommMonoid E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] (f : E →ₗ[ℝ] F) (s : Fin k → E) (x : Fin k → ℤ) :
    f (swapVec s x) = swapVec (f ∘ s) x := by
  simp [swapVec_def, map_sum, map_smul]

section AddCommGroup

variable {k : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- `swapVec` preserves negation in the difference vector. -/
@[simp]
theorem swapVec_neg (s : Fin k → E) (x : Fin k → ℤ) :
    swapVec s (-x) = -swapVec s x := by
  simp [swapVec_def, Finset.sum_neg_distrib]

/-- `swapVec` preserves subtraction in the difference vector. -/
theorem swapVec_sub (s : Fin k → E) (x y : Fin k → ℤ) :
    swapVec s (x - y) = swapVec s x - swapVec s y := by
  simp [swapVec_def, sub_smul, Finset.sum_sub_distrib]

/-- Evaluating `swapVec` at `Pi.single i 1 - Pi.single j 1` yields `s i - s j`. -/
theorem swapVec_single_sub_single (s : Fin k → E) (i j : Fin k) :
    swapVec s (Pi.single i (1 : ℤ) - Pi.single j 1) = s i - s j := by
  rw [swapVec_sub, swapVec_single, swapVec_single, Int.cast_one, one_smul, one_smul]

/-- When `2 ≤ k`, `2 ≤ r`, and `s` is injective, there exists a swap difference vector
$x \in X$ with $g(x) \neq 0$. -/
theorem exists_ne_zero_swapVec {r : ℕ} {s : Fin k → E}
    (hk : 2 ≤ k) (hr : 2 ≤ r) (hs : Function.Injective s) :
    ∃ x ∈ swapDiffSet k r, swapVec s x ≠ 0 := by
  let i₀ : Fin k := ⟨0, by omega⟩
  let i₁ : Fin k := ⟨1, by omega⟩
  have hij : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  refine ⟨Pi.single i₀ 1 - Pi.single i₁ 1, single_sub_single_mem_swapDiffSet hr hij, ?_⟩
  rw [swapVec_single_sub_single, sub_ne_zero]
  exact hs.ne hij

end AddCommGroup

section Normed

variable {k : ℕ} {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Triangle-inequality norm bound for `swapVec` when all color vectors have norm at most `1`. -/
theorem norm_swapVec_le {s : Fin k → E} (hs : ∀ i, ‖s i‖ ≤ 1) (x : Fin k → ℤ) :
    ‖swapVec s x‖ ≤ ∑ i : Fin k, |(x i : ℝ)| := by
  calc
    ‖swapVec s x‖ ≤ ∑ i : Fin k, ‖(x i : ℝ) • s i‖ := norm_sum_le _ _
    _ = ∑ i : Fin k, |(x i : ℝ)| * ‖s i‖ := by
      simp_rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ i : Fin k, |(x i : ℝ)| * 1 :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hs i) (abs_nonneg _)
    _ = ∑ i : Fin k, |(x i : ℝ)| := by simp

/-- Sharp norm bound `‖swapVec s x‖ ≤ 4 * (r - 1)` for `x ∈ swapDiffSet k r` when all color
vectors have norm at most `1`. -/
theorem norm_swapVec_le_four_mul_sub_one {r : ℕ} {s : Fin k → E}
    (hs : ∀ i, ‖s i‖ ≤ 1) {x : Fin k → ℤ} (hx : x ∈ swapDiffSet k r) :
    ‖swapVec s x‖ ≤ 4 * ((r : ℝ) - 1) := by
  have hx1 := (mem_swapDiffSet_iff.mp hx).2.2
  have hcast : ((∑ i : Fin k, |x i| : ℤ) : ℝ) ≤ ((4 * ((r : ℤ) - 1) : ℤ) : ℝ) := by
    exact_mod_cast hx1
  calc
    ‖swapVec s x‖ ≤ ∑ i : Fin k, |(x i : ℝ)| := norm_swapVec_le hs x
    _ = ((∑ i : Fin k, |x i| : ℤ) : ℝ) := by simp [Int.cast_abs]
    _ ≤ 4 * ((r : ℝ) - 1) := by simpa using hcast

/-- Norm bound `‖swapVec s x‖ ≤ 4 * r` for `x ∈ swapDiffSet k r` when all color vectors have
norm at most `1`. -/
theorem norm_swapVec_le_four_mul {r : ℕ} {s : Fin k → E}
    (hs : ∀ i, ‖s i‖ ≤ 1) {x : Fin k → ℤ} (hx : x ∈ swapDiffSet k r) :
    ‖swapVec s x‖ ≤ 4 * (r : ℝ) :=
  (norm_swapVec_le_four_mul_sub_one hs hx).trans (by linarith)

end Normed

end SwapVec

section SwapClassification

variable {k : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A swap difference vector $x \in X$ is *small* with respect to $(r, s, w)$ if
$|\langle w, g(x) \rangle| \le 8(r - 1)^2$. -/
def IsSmallSwap (r : ℕ) (s : Fin k → E) (w : E) (x : Fin k → ℤ) : Prop :=
  x ∈ swapDiffSet k r ∧ |⟪w, swapVec s x⟫_ℝ| ≤ 8 * ((r : ℝ) - 1) ^ 2

/-- Definitional expansion of `IsSmallSwap`. -/
theorem isSmallSwap_def (r : ℕ) (s : Fin k → E) (w : E) (x : Fin k → ℤ) :
    IsSmallSwap r s w x =
      (x ∈ swapDiffSet k r ∧ |⟪w, swapVec s x⟫_ℝ| ≤ 8 * ((r : ℝ) - 1) ^ 2) := by
  rfl

/-- Logical characterization of `IsSmallSwap`. -/
@[simp, grind =]
theorem isSmallSwap_iff (r : ℕ) (s : Fin k → E) (w : E) (x : Fin k → ℤ) :
    IsSmallSwap r s w x ↔
      x ∈ swapDiffSet k r ∧ |⟪w, swapVec s x⟫_ℝ| ≤ 8 * ((r : ℝ) - 1) ^ 2 := by
  rfl

/-- A swap difference vector $x \in X$ is *increasing* with respect to $(r, s, w)$ if
$\langle w, g(x) \rangle > 8(r - 1)^2$. -/
def IsIncreasingSwap (r : ℕ) (s : Fin k → E) (w : E) (x : Fin k → ℤ) : Prop :=
  x ∈ swapDiffSet k r ∧ 8 * ((r : ℝ) - 1) ^ 2 < ⟪w, swapVec s x⟫_ℝ

/-- Definitional expansion of `IsIncreasingSwap`. -/
theorem isIncreasingSwap_def (r : ℕ) (s : Fin k → E) (w : E) (x : Fin k → ℤ) :
    IsIncreasingSwap r s w x =
      (x ∈ swapDiffSet k r ∧ 8 * ((r : ℝ) - 1) ^ 2 < ⟪w, swapVec s x⟫_ℝ) := by
  rfl

/-- Logical characterization of `IsIncreasingSwap`. -/
@[simp, grind =]
theorem isIncreasingSwap_iff (r : ℕ) (s : Fin k → E) (w : E) (x : Fin k → ℤ) :
    IsIncreasingSwap r s w x ↔
      x ∈ swapDiffSet k r ∧ 8 * ((r : ℝ) - 1) ^ 2 < ⟪w, swapVec s x⟫_ℝ := by
  rfl

/-- A swap difference vector $x \in X$ is *decreasing* with respect to $(r, s, w)$ if
$\langle w, g(x) \rangle < -8(r - 1)^2$. -/
def IsDecreasingSwap (r : ℕ) (s : Fin k → E) (w : E) (x : Fin k → ℤ) : Prop :=
  x ∈ swapDiffSet k r ∧ ⟪w, swapVec s x⟫_ℝ < -(8 * ((r : ℝ) - 1) ^ 2)

/-- Definitional expansion of `IsDecreasingSwap`. -/
theorem isDecreasingSwap_def (r : ℕ) (s : Fin k → E) (w : E) (x : Fin k → ℤ) :
    IsDecreasingSwap r s w x =
      (x ∈ swapDiffSet k r ∧ ⟪w, swapVec s x⟫_ℝ < -(8 * ((r : ℝ) - 1) ^ 2)) := by
  rfl

/-- Logical characterization of `IsDecreasingSwap`. -/
@[simp, grind =]
theorem isDecreasingSwap_iff (r : ℕ) (s : Fin k → E) (w : E) (x : Fin k → ℤ) :
    IsDecreasingSwap r s w x ↔
      x ∈ swapDiffSet k r ∧ ⟪w, swapVec s x⟫_ℝ < -(8 * ((r : ℝ) - 1) ^ 2) := by
  rfl

/-- Negating a swap difference exchanges decreasing and increasing swaps. -/
theorem isDecreasingSwap_neg_iff (r : ℕ) (s : Fin k → E) (w : E) (x : Fin k → ℤ) :
    IsDecreasingSwap r s w (-x) ↔ IsIncreasingSwap r s w x := by
  simp only [isDecreasingSwap_iff, isIncreasingSwap_iff, neg_mem_swapDiffSet_iff, swapVec_neg,
    inner_neg_right, neg_lt_neg_iff]

/-- Negating a swap difference exchanges increasing and decreasing swaps. -/
theorem isIncreasingSwap_neg_iff (r : ℕ) (s : Fin k → E) (w : E) (x : Fin k → ℤ) :
    IsIncreasingSwap r s w (-x) ↔ IsDecreasingSwap r s w x := by
  simp only [isIncreasingSwap_iff, isDecreasingSwap_iff, neg_mem_swapDiffSet_iff, swapVec_neg,
    inner_neg_right, lt_neg]

/-- Negating a swap difference preserves smallness. -/
theorem isSmallSwap_neg_iff (r : ℕ) (s : Fin k → E) (w : E) (x : Fin k → ℤ) :
    IsSmallSwap r s w (-x) ↔ IsSmallSwap r s w x := by
  simp only [isSmallSwap_iff, neg_mem_swapDiffSet_iff, swapVec_neg, inner_neg_right, abs_neg]

/-- Every swap difference `x ∈ swapDiffSet k r` is small, increasing, or decreasing with respect
to `(r, s, w)`. -/
theorem isSmallSwap_or_isIncreasingSwap_or_isDecreasingSwap {r : ℕ} (s : Fin k → E) (w : E)
    {x : Fin k → ℤ} (hx : x ∈ swapDiffSet k r) :
    IsSmallSwap r s w x ∨ IsIncreasingSwap r s w x ∨ IsDecreasingSwap r s w x := by
  rcases le_or_gt |⟪w, swapVec s x⟫_ℝ| (8 * ((r : ℝ) - 1) ^ 2) with hle | hgt
  · exact Or.inl ⟨hx, hle⟩
  · rcases lt_abs.mp hgt with hpos | hneg
    · exact Or.inr (Or.inl ⟨hx, hpos⟩)
    · exact Or.inr (Or.inr ⟨hx, lt_neg.mp hneg⟩)

end SwapClassification

section SwapAngle

variable {k : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The swap angle $\theta(x) \in [0, \pi / 2]$ between $g(x)$ and the hyperplane orthogonal to
$w$, defined as $\arcsin(|\langle g(x), w \rangle| / (\|g(x)\| \|w\|))$ when $g(x) \neq 0$ and
$w \neq 0$, and $0$ otherwise. -/
noncomputable def swapAngle (s : Fin k → E) (w : E) (x : Fin k → ℤ) : ℝ := by
  classical
  exact if swapVec s x = 0 ∨ w = 0 then 0
  else Real.arcsin (|⟪swapVec s x, w⟫_ℝ| / (‖swapVec s x‖ * ‖w‖))

/-- Definitional expansion of `swapAngle`. -/
theorem swapAngle_def (s : Fin k → E) (w : E) (x : Fin k → ℤ) :
    swapAngle s w x = by
      classical
      exact if swapVec s x = 0 ∨ w = 0 then 0
      else Real.arcsin (|⟪swapVec s x, w⟫_ℝ| / (‖swapVec s x‖ * ‖w‖)) := by
  rfl

/-- If `swapVec s x = 0`, then `swapAngle s w x = 0`. -/
@[simp]
theorem swapAngle_of_swapVec_eq_zero {s : Fin k → E} (w : E) {x : Fin k → ℤ}
    (h : swapVec s x = 0) : swapAngle s w x = 0 := by
  classical
  simp [swapAngle_def, h]

/-- If `w = 0`, then `swapAngle s w x = 0`. -/
@[simp]
theorem swapAngle_of_eq_zero (s : Fin k → E) (x : Fin k → ℤ) : swapAngle s 0 x = 0 := by
  classical
  simp [swapAngle_def]

/-- Explicit `arcsin` formula for `swapAngle` when `swapVec s x ≠ 0` and `w ≠ 0`. -/
theorem swapAngle_of_ne_zero {s : Fin k → E} {w : E} {x : Fin k → ℤ}
    (hgx : swapVec s x ≠ 0) (hw : w ≠ 0) :
    swapAngle s w x = Real.arcsin (|⟪swapVec s x, w⟫_ℝ| / (‖swapVec s x‖ * ‖w‖)) := by
  classical
  have hnot : ¬ (swapVec s x = 0 ∨ w = 0) := by tauto
  rw [swapAngle_def]
  split_ifs
  rfl

/-- Every swap angle is non-negative. -/
theorem swapAngle_nonneg (s : Fin k → E) (w : E) (x : Fin k → ℤ) : 0 ≤ swapAngle s w x := by
  classical
  rw [swapAngle_def]
  split_ifs
  · exact le_rfl
  · exact Real.arcsin_nonneg.mpr
      (div_nonneg (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))

/-- Every swap angle is at most $\pi / 2$. -/
theorem swapAngle_le_pi_div_two (s : Fin k → E) (w : E) (x : Fin k → ℤ) :
    swapAngle s w x ≤ Real.pi / 2 := by
  classical
  rw [swapAngle_def]
  split_ifs
  · positivity
  · exact Real.arcsin_le_pi_div_two _

/-- Negating a swap difference preserves its swap angle. -/
@[simp]
theorem swapAngle_neg (s : Fin k → E) (w : E) (x : Fin k → ℤ) :
    swapAngle s w (-x) = swapAngle s w x := by
  classical
  simp only [swapAngle_def, swapVec_neg, neg_eq_zero, inner_neg_left, abs_neg, norm_neg]

/-- When `swapVec s x ≠ 0` and `w ≠ 0`, `Real.sin (swapAngle s w x)` equals the normalized
absolute inner product `|⟪swapVec s x, w⟫_ℝ| / (‖swapVec s x‖ * ‖w‖)`. -/
theorem sin_swapAngle_eq {s : Fin k → E} {w : E} {x : Fin k → ℤ}
    (hgx : swapVec s x ≠ 0) (hw : w ≠ 0) :
    Real.sin (swapAngle s w x) = |⟪swapVec s x, w⟫_ℝ| / (‖swapVec s x‖ * ‖w‖) := by
  classical
  have hnot : ¬ (swapVec s x = 0 ∨ w = 0) := by tauto
  rw [swapAngle_def]
  split_ifs
  have hpos : 0 < ‖swapVec s x‖ * ‖w‖ := mul_pos (norm_pos_iff.mpr hgx) (norm_pos_iff.mpr hw)
  have h0 : 0 ≤ |⟪swapVec s x, w⟫_ℝ| / (‖swapVec s x‖ * ‖w‖) :=
    div_nonneg (abs_nonneg _) hpos.le
  have h1 : |⟪swapVec s x, w⟫_ℝ| / (‖swapVec s x‖ * ‖w‖) ≤ 1 :=
    (div_le_one hpos).mpr (abs_real_inner_le_norm (swapVec s x) w)
  exact Real.sin_arcsin (by linarith) h1

/-- Product identity `Real.sin (swapAngle s w x) * (‖swapVec s x‖ * ‖w‖) = |⟪swapVec s x, w⟫_ℝ|`.
-/
theorem sin_swapAngle_mul_norm_eq (s : Fin k → E) (w : E) (x : Fin k → ℤ) :
    Real.sin (swapAngle s w x) * (‖swapVec s x‖ * ‖w‖) = |⟪swapVec s x, w⟫_ℝ| := by
  by_cases hgx : swapVec s x = 0
  · simp [hgx]
  · by_cases hw : w = 0
    · simp [hw]
    · have hne : ‖swapVec s x‖ * ‖w‖ ≠ 0 :=
        mul_ne_zero (norm_ne_zero_iff.mpr hgx) (norm_ne_zero_iff.mpr hw)
      rw [sin_swapAngle_eq hgx hw, div_mul_cancel₀ _ hne]

/-- The angle-cone subset $W_\theta \subseteq X$ of swap differences $x \in X$ satisfying
$\sin(\theta(x)) < \sin(\theta)$. -/
noncomputable def angleCone (k r : ℕ) (s : Fin k → E) (w : E) (θ : ℝ) : Finset (Fin k → ℤ) := by
  classical
  exact (swapDiffSet k r).filter fun x ↦ Real.sin (swapAngle s w x) < Real.sin θ

/-- Definitional expansion of `angleCone`. -/
theorem angleCone_def (k r : ℕ) (s : Fin k → E) (w : E) (θ : ℝ) :
    angleCone k r s w θ = by
      classical
      exact (swapDiffSet k r).filter fun x ↦ Real.sin (swapAngle s w x) < Real.sin θ := by
  rfl

/-- Membership characterization for `angleCone`. -/
@[simp, grind =]
theorem mem_angleCone_iff {k r : ℕ} {s : Fin k → E} {w : E} {θ : ℝ} {x : Fin k → ℤ} :
    x ∈ angleCone k r s w θ ↔
      x ∈ swapDiffSet k r ∧ Real.sin (swapAngle s w x) < Real.sin θ := by
  classical
  rw [angleCone_def]
  simp only [Finset.mem_filter]

/-- Every angle cone is a subset of `swapDiffSet k r`. -/
theorem angleCone_subset_swapDiffSet {k r : ℕ} {s : Fin k → E} {w : E} {θ : ℝ} :
    angleCone k r s w θ ⊆ swapDiffSet k r := by
  intro x hx
  exact (mem_angleCone_iff.mp hx).1

/-- Whenever `1 ≤ r` and `0 < Real.sin θ`, the zero vector belongs to `angleCone k r s w θ`. -/
theorem zero_mem_angleCone {k r : ℕ} {s : Fin k → E} {w : E} {θ : ℝ}
    (hr : 1 ≤ r) (hθ : 0 < Real.sin θ) :
    (0 : Fin k → ℤ) ∈ angleCone k r s w θ := by
  rw [mem_angleCone_iff]
  refine ⟨zero_mem_swapDiffSet hr, ?_⟩
  rw [swapAngle_of_swapVec_eq_zero w (swapVec_zero s), Real.sin_zero]
  exact hθ

/-- `angleCone` is monotone in $\theta \in [0, \pi / 2]$. -/
theorem angleCone_mono (k r : ℕ) (s : Fin k → E) (w : E) {θ₁ θ₂ : ℝ}
    (hθ₁ : 0 ≤ θ₁) (h₁₂ : θ₁ ≤ θ₂) (hθ₂ : θ₂ ≤ Real.pi / 2) :
    angleCone k r s w θ₁ ⊆ angleCone k r s w θ₂ := by
  intro x hx
  rw [mem_angleCone_iff] at hx ⊢
  have ha : θ₁ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], h₁₂.trans hθ₂⟩
  have hb : θ₂ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], hθ₂⟩
  have hsin : Real.sin θ₁ ≤ Real.sin θ₂ := Real.strictMonoOn_sin.monotoneOn ha hb h₁₂
  exact ⟨hx.1, hx.2.trans_le hsin⟩

/-- Equivalence between `x ∈ angleCone k r s w θ` and `x ∈ swapDiffSet k r ∧ swapAngle s w x < θ`
when `θ ∈ [0, π / 2]`. -/
theorem mem_angleCone_iff_swapAngle_lt {k r : ℕ} {s : Fin k → E} {w : E} {θ : ℝ} {x : Fin k → ℤ}
    (hθ₀ : 0 ≤ θ) (hθ : θ ≤ Real.pi / 2) :
    x ∈ angleCone k r s w θ ↔ x ∈ swapDiffSet k r ∧ swapAngle s w x < θ := by
  rw [mem_angleCone_iff]
  refine and_congr_right fun _ ↦ ?_
  have ha : swapAngle s w x ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [swapAngle_nonneg s w x, Real.pi_pos], swapAngle_le_pi_div_two s w x⟩
  have hb : θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], hθ⟩
  exact Real.strictMonoOn_sin.lt_iff_lt ha hb

/-- Every element of `angleCone k r s w θ` (for $\theta \in [0, \pi / 2]$) has swap angle
strictly less than $\theta$. -/
theorem swapAngle_lt_of_mem_angleCone {k r : ℕ} {s : Fin k → E} {w : E} {θ : ℝ} {x : Fin k → ℤ}
    (hθ₀ : 0 ≤ θ) (hθ : θ ≤ Real.pi / 2) (hx : x ∈ angleCone k r s w θ) :
    swapAngle s w x < θ :=
  ((mem_angleCone_iff_swapAngle_lt hθ₀ hθ).mp hx).2

/-- Negation equivalence for membership in `angleCone k r s w θ`. -/
theorem neg_mem_angleCone_iff {k r : ℕ} {s : Fin k → E} {w : E} {θ : ℝ} {x : Fin k → ℤ} :
    -x ∈ angleCone k r s w θ ↔ x ∈ angleCone k r s w θ := by
  simp only [mem_angleCone_iff, neg_mem_swapDiffSet_iff, swapAngle_neg]

/-- Strict inner-product bound `|⟪swapVec s x, w⟫_ℝ| < ‖swapVec s x‖ * ‖w‖ * Real.sin θ` for
non-zero swap vectors in `angleCone k r s w θ`. -/
theorem abs_inner_lt_of_mem_angleCone {k r : ℕ} {s : Fin k → E} {w : E} {θ : ℝ} {x : Fin k → ℤ}
    (hw : w ≠ 0) (hx : x ∈ angleCone k r s w θ) (hgx : swapVec s x ≠ 0) :
    |⟪swapVec s x, w⟫_ℝ| < ‖swapVec s x‖ * ‖w‖ * Real.sin θ := by
  have hsin : Real.sin (swapAngle s w x) < Real.sin θ := (mem_angleCone_iff.mp hx).2
  have hpos : 0 < ‖swapVec s x‖ * ‖w‖ := mul_pos (norm_pos_iff.mpr hgx) (norm_pos_iff.mpr hw)
  calc
    |⟪swapVec s x, w⟫_ℝ| = Real.sin (swapAngle s w x) * (‖swapVec s x‖ * ‖w‖) :=
      (sin_swapAngle_mul_norm_eq s w x).symm
    _ < Real.sin θ * (‖swapVec s x‖ * ‖w‖) := mul_lt_mul_of_pos_right hsin hpos
    _ = ‖swapVec s x‖ * ‖w‖ * Real.sin θ := by ring

end SwapAngle

end Papers.arxiv_2601_18789
