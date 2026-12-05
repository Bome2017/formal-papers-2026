module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joan Claramunt, "Combinatorial
   approximations of dynamical systems: a separated graph approach", arXiv:2603.14540v1,
   https://arxiv.org/abs/2603.14540v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Dynamics.SymbolicDynamics.Basic
public import Mathlib.Data.Int.Interval
public import Papers.arxiv_2603_14540.GlobalPeriodicity

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Examples: The Two-Sided Shift and the Bit-Wise NOT Map

This module formalizes the first two running examples from Joan Claramunt, *Combinatorial
approximations of dynamical systems: a separated graph approach* (`arXiv:2603.14540v1`),
under standard Lean axioms:

1. **The two-sided shift** `(X, σ)` on $X = \{0, 1\}^{\mathbb{Z}}$ (`ℤ → Bool`):
   - Symmetric first-difference ultrametric `twoSidedShiftMetric` whose topology is definitionally
     `Pi.topologicalSpace`, symmetric cylinder blocks `twoSidedCylinder`, and the refined sequence
     of clopen partitions `twoSidedPartition` with `#\mathcal{P}_0 = 1`,
     `#\mathcal{P}_n = 2^{2n-1}` ($n \ge 1$), block diameter $2^{-n}$, and splitting factor $4$.
   - The shift homeomorphism `twoSidedShiftHomeomorph`, cylinder transport formulas,
     $\sigma$-refinement `isHRefinedPartitionSeq_twoSidedShift`, vertex and edge cardinalities,
     explicit blue and parity-dependent red outgoing edge rules, and the characterization of the
     two fixed points via parallel red and blue infinite paths.
2. **The bit-wise NOT map** `(X, τ)` on $X = \{0, 1\}^{\mathbb{Z}}$:
   - The involution `bitwiseNotHomeomorph`, invariance of `twoSidedPartition` under `τ`,
     $\tau$-refinement `isHRefinedPartitionSeq_bitwiseNot`, edge counts and complemented red
     routing, and combinatorial detection of period `2` (and failure of period `1`) via
     `HasGlobalPeriodicity`.

## Main declarations

* `Papers.arxiv_2603_14540.twoSidedFirstDiff`,
  `Papers.arxiv_2603_14540.twoSidedShiftMetric`,
  `Papers.arxiv_2603_14540.twoSidedCylinder`,
  `Papers.arxiv_2603_14540.twoSidedPartition`,
  `Papers.arxiv_2603_14540.isRefinedPartitionSeq_twoSidedPartition`.
* `Papers.arxiv_2603_14540.twoSidedShiftHomeomorph`,
  `Papers.arxiv_2603_14540.twoSidedShift_image_twoSidedCylinder`,
  `Papers.arxiv_2603_14540.isHRefinedPartitionSeq_twoSidedShift`,
  `Papers.arxiv_2603_14540.parallel_red_along_pointToBlueInfPath_iff`.
* `Papers.arxiv_2603_14540.bitwiseNotHomeomorph`,
  `Papers.arxiv_2603_14540.isHRefinedPartitionSeq_bitwiseNot`,
  `Papers.arxiv_2603_14540.hasGlobalPeriodicity_bitwiseNot_two`,
  `Papers.arxiv_2603_14540.not_hasGlobalPeriodicity_bitwiseNot_one`,
  `Papers.arxiv_2603_14540.hasGlobalPeriodicity_bitwiseNot_iff`.

## Source correspondence

* `sep_graphs_dynam_syst.tex`:
  - `\label{example:two_sided_shift}` (lines 601–760): `twoSidedFirstDiff`, `twoSidedShiftMetric`,
    `twoSidedCylinder`, `twoSidedPartition`, `diam_mem_twoSidedPartition`,
    `isRefinedPartitionSeq_twoSidedPartition`, `card_filter_le_twoSidedPartition_succ`,
    `twoSidedShiftHomeomorph`, `twoSidedShift_image_twoSidedCylinder`,
    `isHRefinedPartitionSeq_twoSidedShift`.
  - `\label{example:bitwise_NOT}` (lines 764–770): `bitwiseNotHomeomorph`,
    `bitwiseNotHomeomorph_sq_eq_one`, `mapClopenPartition_bitwiseNot`,
    `isHRefinedPartitionSeq_bitwiseNot`.
  - `\label{example-two.sided.shift}` and `\label{figure-fixed.points}` (lines 1295–1399):
    `card_hDiagramVertexLevel_twoSidedShift_zero`, `card_hDiagramVertexLevel_twoSidedShift_pos`,
    `card_blueLevelEdges_twoSidedShift`, `card_redLevelEdges_twoSidedShift`,
    `card_hDiagramEdgeLevel_twoSidedShift`, `uniqueBlueOutgoing_twoSidedShift_right_part`,
    `uniqueRedOutgoing_twoSidedShift_right_part_of_even`,
    `uniqueRedOutgoing_twoSidedShift_right_part_of_odd`, `twoSidedShiftHomeomorph_fix_iff`,
    `parallel_red_along_pointToBlueInfPath_iff`.
  - `\label{example-bitwise.NOT}` (lines 1402–1462): `card_blueLevelEdges_bitwiseNot`,
    `card_redLevelEdges_bitwiseNot`, `card_hDiagramEdgeLevel_bitwiseNot`,
    `uniqueRedOutgoing_bitwiseNot_right_part`, `hasGlobalPeriodicity_bitwiseNot_two`,
    `not_hasGlobalPeriodicity_bitwiseNot_one`, `hasGlobalPeriodicity_bitwiseNot_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_14540

open Filter Function Set TopologicalSpace
open SymbolicDynamics.FullShift
open scoped Clopens Finset Topology

/-! ### 1. Symmetric first-difference metric, cylinders, and clopen partitions -/

section MetricAndCylinders

private theorem exists_natAbs_diff {x y : ℤ → Bool} (h : x ≠ y) :
    ∃ n : ℕ, x (n : ℤ) ≠ y (n : ℤ) ∨ x (-(n : ℤ)) ≠ y (-(n : ℤ)) := by
  have hex : ∃ i : ℤ, x i ≠ y i := by
    by_contra! hall
    exact h (funext hall)
  obtain ⟨i, hi⟩ := hex
  refine ⟨i.natAbs, ?_⟩
  rcases Int.natAbs_eq i with heq | heq
  · exact Or.inl (by rw [← heq]; exact hi)
  · exact Or.inr (by rw [← heq]; exact hi)

/-- Least non-negative integer `n` such that `x` and `y` differ at index `n` or `-n` (defaulting
to `0` when `x = y`). -/
noncomputable def twoSidedFirstDiff (x y : ℤ → Bool) : ℕ := by
  classical
  exact if h : ∃ n : ℕ, x (n : ℤ) ≠ y (n : ℤ) ∨ x (-(n : ℤ)) ≠ y (-(n : ℤ)) then
    Nat.find h else 0

theorem twoSidedFirstDiff_def (x y : ℤ → Bool) :
    twoSidedFirstDiff x y = (by
      classical
      exact if h : ∃ n : ℕ, x (n : ℤ) ≠ y (n : ℤ) ∨ x (-(n : ℤ)) ≠ y (-(n : ℤ)) then
        Nat.find h else 0) := by
  rfl

/-- If `x ≠ y`, then `x` and `y` differ at `n` or `-n` where `n = twoSidedFirstDiff x y`. -/
theorem apply_twoSidedFirstDiff_ne {x y : ℤ → Bool} (h : x ≠ y) :
    x (twoSidedFirstDiff x y : ℤ) ≠ y (twoSidedFirstDiff x y : ℤ) ∨
      x (-(twoSidedFirstDiff x y : ℤ)) ≠ y (-(twoSidedFirstDiff x y : ℤ)) := by
  classical
  rw [twoSidedFirstDiff_def]
  split_ifs with hex
  · exact Nat.find_spec hex
  · exact (hex (exists_natAbs_diff h)).elim

/-- Coordinates of absolute value strictly less than `twoSidedFirstDiff x y` agree on `x` and
`y`. -/
theorem apply_eq_of_natAbs_lt_twoSidedFirstDiff {x y : ℤ → Bool} {i : ℤ}
    (hi : i.natAbs < twoSidedFirstDiff x y) : x i = y i := by
  classical
  rw [twoSidedFirstDiff_def] at hi
  split_ifs at hi with hex
  · have hnot := Nat.find_min hex hi
    push Not at hnot
    rcases Int.natAbs_eq i with heq | heq
    · rw [heq]; exact hnot.1
    · rw [heq]; exact hnot.2
  · omega

/-- For distinct sequences `x ≠ y`, `n ≤ twoSidedFirstDiff x y` holds iff `x` and `y` agree on
all coordinates of absolute value strictly less than `n`. -/
theorem le_twoSidedFirstDiff_iff {x y : ℤ → Bool} (h : x ≠ y) (n : ℕ) :
    n ≤ twoSidedFirstDiff x y ↔ ∀ i : ℤ, i.natAbs < n → x i = y i := by
  refine ⟨fun hn i hi ↦ apply_eq_of_natAbs_lt_twoSidedFirstDiff (hi.trans_le hn), fun hall ↦ ?_⟩
  by_contra! hlt
  rcases apply_twoSidedFirstDiff_ne h with hne | hne
  · exact hne (hall (twoSidedFirstDiff x y : ℤ) (by simpa using hlt))
  · exact hne (hall (-(twoSidedFirstDiff x y : ℤ)) (by simpa using hlt))

/-- `twoSidedFirstDiff` is symmetric. -/
theorem twoSidedFirstDiff_comm (x y : ℤ → Bool) :
    twoSidedFirstDiff x y = twoSidedFirstDiff y x := by
  classical
  simp only [twoSidedFirstDiff_def]
  split_ifs with h1 h2 h3
  · exact Nat.find_congr' (fun {n} ↦ by simp only [ne_comm])
  · exfalso; apply h2
    obtain ⟨n, hn⟩ := h1
    exact ⟨n, by simpa only [ne_comm] using hn⟩
  · exfalso; apply h1
    obtain ⟨n, hn⟩ := h3
    exact ⟨n, by simpa only [ne_comm] using hn⟩
  · rfl

/-- Ultrametric inequality for `twoSidedFirstDiff`. -/
theorem min_twoSidedFirstDiff_le (x y z : ℤ → Bool) (h : x ≠ z) :
    min (twoSidedFirstDiff x y) (twoSidedFirstDiff y z) ≤ twoSidedFirstDiff x z := by
  by_contra! hlt
  rw [lt_min_iff] at hlt
  rcases apply_twoSidedFirstDiff_ne h with hne | hne
  · apply hne
    have h1 : (twoSidedFirstDiff x z : ℤ).natAbs < twoSidedFirstDiff x y := by simpa using hlt.1
    have h2 : (twoSidedFirstDiff x z : ℤ).natAbs < twoSidedFirstDiff y z := by simpa using hlt.2
    exact (apply_eq_of_natAbs_lt_twoSidedFirstDiff h1).trans
      (apply_eq_of_natAbs_lt_twoSidedFirstDiff h2)
  · apply hne
    have h1 : (-(twoSidedFirstDiff x z : ℤ)).natAbs < twoSidedFirstDiff x y := by
      simpa using hlt.1
    have h2 : (-(twoSidedFirstDiff x z : ℤ)).natAbs < twoSidedFirstDiff y z := by
      simpa using hlt.2
    exact (apply_eq_of_natAbs_lt_twoSidedFirstDiff h1).trans
      (apply_eq_of_natAbs_lt_twoSidedFirstDiff h2)

/-- Distance function `d(x, y) = 2 ^ (-twoSidedFirstDiff x y)` for `x ≠ y` and `0` for `x = y`,
compatible with the product topology `Pi.topologicalSpace` on `ℤ → Bool`. Not registered as a
global instance. -/
@[expose, instance_reducible]
noncomputable def twoSidedShiftMetric : MetricSpace (ℤ → Bool) := by
  classical
  exact MetricSpace.ofDistTopology
    (fun x y ↦ if x ≠ y then (1 / 2 : ℝ) ^ twoSidedFirstDiff x y else 0)
    (fun x ↦ by simp)
    (fun x y ↦ by simp only [ne_comm, twoSidedFirstDiff_comm])
    (fun x y z ↦ by
      by_cases hxz : x = z
      · subst hxz
        simp only [ne_eq, not_true_eq_false, ↓reduceIte]
        positivity
      · by_cases hxy : x = y
        · subst hxy; simp [hxz]
        · by_cases hyz : y = z
          · subst hyz; simp [hxz]
          · simp only [ne_eq, hxz, not_false_eq_true, ↓reduceIte, hxy, hyz]
            have hmin := min_twoSidedFirstDiff_le x y z hxz
            have hle : (1 / 2 : ℝ) ^ twoSidedFirstDiff x z ≤
                max ((1 / 2 : ℝ) ^ twoSidedFirstDiff x y)
                  ((1 / 2 : ℝ) ^ twoSidedFirstDiff y z) := by
              rcases min_le_iff.mp hmin with h1 | h2
              · exact le_max_of_le_left
                  (pow_le_pow_of_le_one (by norm_num) (by norm_num) h1)
              · exact le_max_of_le_right
                  (pow_le_pow_of_le_one (by norm_num) (by norm_num) h2)
            refine hle.trans (max_le ?_ ?_) <;> linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
              (twoSidedFirstDiff x y), pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
              (twoSidedFirstDiff y z)])
    (fun s ↦ by
      refine ⟨fun hs x hx ↦ ?_, fun hs ↦ ?_⟩
      · obtain ⟨I, u, hu, hIu⟩ := isOpen_pi_iff.mp hs x hx
        let n : ℕ := I.sup Int.natAbs + 1
        refine ⟨(1 / 2 : ℝ) ^ n, by positivity, fun y hy ↦ hIu fun i hi ↦ ?_⟩
        by_cases hxy : x = y
        · rw [← hxy]; exact (hu i hi).2
        · simp only [ne_eq, hxy, not_false_eq_true, ↓reduceIte] at hy
          have hn : n < twoSidedFirstDiff x y := by
            by_contra! hle
            have hpow : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ twoSidedFirstDiff x y :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) hle
            linarith
          have hi_lt : i.natAbs < twoSidedFirstDiff x y :=
            (Nat.lt_succ_of_le (Finset.le_sup hi)).trans hn
          rw [← apply_eq_of_natAbs_lt_twoSidedFirstDiff hi_lt]
          exact (hu i hi).2
      · refine isOpen_iff_forall_mem_open.mpr fun x hx ↦ ?_
        obtain ⟨ε, hεpos, hε⟩ := hs x hx
        obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
        have hpow_lt : (1 / 2 : ℝ) ^ n < ε := by
          have h2n : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self
          have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
          rw [one_div, inv_pow, inv_lt_comm₀ h2n_pos hεpos]
          exact (one_div (ε) ▸ hn).trans h2n
        let I : Finset ℤ :=
          (Finset.range n).image Int.ofNat ∪ (Finset.range n).image (fun k : ℕ ↦ -(k : ℤ))
        refine ⟨cylinder I x, fun y hy ↦ hε y ?_, isOpen_cylinder I x, fun _ _ ↦ rfl⟩
        by_cases hxy : x = y
        · simpa [hxy] using hεpos
        · simp only [ne_eq, hxy, not_false_eq_true, ↓reduceIte]
          have hle : n ≤ twoSidedFirstDiff x y := by
            rw [le_twoSidedFirstDiff_iff hxy n]
            intro i hi
            have hiI : i ∈ I := by
              rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
              rcases Int.natAbs_eq i with heq | heq
              · exact Or.inl ⟨i.natAbs, Finset.mem_range.mpr hi, heq.symm⟩
              · exact Or.inr ⟨i.natAbs, Finset.mem_range.mpr hi, heq.symm⟩
            exact (hy i hiI).symm
          exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) hle).trans_lt hpow_lt)
    (fun x y h ↦ by
      by_contra hxy
      simp only [ne_eq, hxy, not_false_eq_true, ↓reduceIte] at h
      exact absurd h (pow_ne_zero _ (by norm_num)))

theorem twoSidedShiftMetric_dist (x y : ℤ → Bool) :
    (let _ : MetricSpace (ℤ → Bool) := twoSidedShiftMetric; dist x y) =
      (by classical exact if x ≠ y then (1 / 2 : ℝ) ^ twoSidedFirstDiff x y else 0) := by
  rfl

theorem twoSidedShiftMetric_dist_eq_of_ne {x y : ℤ → Bool} (h : x ≠ y) :
    (let _ : MetricSpace (ℤ → Bool) := twoSidedShiftMetric; dist x y) =
      (1 / 2 : ℝ) ^ twoSidedFirstDiff x y := by
  classical
  rw [twoSidedShiftMetric_dist]
  split_ifs
  rfl

theorem twoSidedShiftMetric_dist_triangle_nonarch (x y z : ℤ → Bool) :
    let _ : MetricSpace (ℤ → Bool) := twoSidedShiftMetric
    dist x z ≤ max (dist x y) (dist y z) := by
  let _ : MetricSpace (ℤ → Bool) := twoSidedShiftMetric
  dsimp only
  by_cases hxz : x = z
  · subst hxz; simp [dist_self, dist_nonneg]
  by_cases hxy : x = y
  · subst hxy; simp
  by_cases hyz : y = z
  · subst hyz; simp
  rw [show dist x z = (1 / 2 : ℝ) ^ twoSidedFirstDiff x z from
      twoSidedShiftMetric_dist_eq_of_ne hxz,
    show dist x y = (1 / 2 : ℝ) ^ twoSidedFirstDiff x y from
      twoSidedShiftMetric_dist_eq_of_ne hxy,
    show dist y z = (1 / 2 : ℝ) ^ twoSidedFirstDiff y z from
      twoSidedShiftMetric_dist_eq_of_ne hyz]
  rcases min_le_iff.mp (min_twoSidedFirstDiff_le x y z hxz) with h1 | h2
  · exact le_max_of_le_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) h1)
  · exact le_max_of_le_right (pow_le_pow_of_le_one (by norm_num) (by norm_num) h2)

theorem twoSidedShiftMetric_dist_le_iff (x y : ℤ → Bool) (n : ℕ) :
    (let _ : MetricSpace (ℤ → Bool) := twoSidedShiftMetric; dist x y ≤ (1 / 2 : ℝ) ^ n) ↔
      ∀ i : ℤ, i.natAbs < n → x i = y i := by
  let _ : MetricSpace (ℤ → Bool) := twoSidedShiftMetric
  dsimp only
  by_cases hxy : x = y
  · subst hxy
    simp [dist_self, pow_nonneg]
  · rw [show dist x y = (1 / 2 : ℝ) ^ twoSidedFirstDiff x y from
        twoSidedShiftMetric_dist_eq_of_ne hxy,
      ← le_twoSidedFirstDiff_iff hxy n]
    constructor
    · intro hle
      by_contra! hlt
      have hpow : (1 / 2 : ℝ) ^ n < (1 / 2 : ℝ) ^ twoSidedFirstDiff x y := by
        rw [one_div, inv_pow, inv_pow, inv_lt_inv₀ (by positivity) (by positivity)]
        exact pow_lt_pow_right₀ (by norm_num) hlt
      linarith
    · exact pow_le_pow_of_le_one (by norm_num) (by norm_num)

theorem twoSidedShiftMetric_apply_eq_of_dist_lt {x y : ℤ → Bool} {n : ℕ}
    (h : (let _ : MetricSpace (ℤ → Bool) := twoSidedShiftMetric; dist x y) < (1 / 2 : ℝ) ^ n)
    {i : ℤ} (hi : i.natAbs ≤ n) : x i = y i := by
  let _ : MetricSpace (ℤ → Bool) := twoSidedShiftMetric
  by_cases hxy : x = y
  · rw [hxy]
  · rw [twoSidedShiftMetric_dist_eq_of_ne hxy] at h
    have hlt : n < twoSidedFirstDiff x y := by
      by_contra! hle
      have hpow : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ twoSidedFirstDiff x y :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hle
      linarith
    exact apply_eq_of_natAbs_lt_twoSidedFirstDiff (hi.trans_lt hlt)

/-- Symmetric clopen cylinder set `[\epsilon_{-l} \cdots \underline{\epsilon_0} \cdots \epsilon_r]`
in `ℤ → Bool`. -/
def twoSidedCylinder (l r : ℕ) (ε : ℤ → Bool) : TopologicalSpace.Clopens (ℤ → Bool) :=
  ⟨cylinder (Finset.Icc (-(l : ℤ)) r) ε,
    ⟨isClosed_cylinder (Finset.Icc (-(l : ℤ)) r) ε,
      isOpen_cylinder (Finset.Icc (-(l : ℤ)) r) ε⟩⟩

theorem twoSidedCylinder_def (l r : ℕ) (ε : ℤ → Bool) :
    twoSidedCylinder l r ε =
      ⟨cylinder (Finset.Icc (-(l : ℤ)) r) ε,
        ⟨isClosed_cylinder (Finset.Icc (-(l : ℤ)) r) ε,
          isOpen_cylinder (Finset.Icc (-(l : ℤ)) r) ε⟩⟩ := by
  rfl

@[simp] theorem mem_twoSidedCylinder_iff {l r : ℕ} {ε x : ℤ → Bool} :
    x ∈ twoSidedCylinder l r ε ↔ ∀ i : ℤ, -(l : ℤ) ≤ i → i ≤ (r : ℤ) → x i = ε i := by
  change x ∈ cylinder (Finset.Icc (-(l : ℤ)) r) ε ↔ _
  simp only [mem_cylinder, Finset.mem_Icc, and_imp]

theorem self_mem_twoSidedCylinder (l r : ℕ) (ε : ℤ → Bool) :
    ε ∈ twoSidedCylinder l r ε :=
  mem_twoSidedCylinder_iff.mpr fun _ _ _ ↦ rfl

theorem twoSidedCylinder_ne_bot (l r : ℕ) (ε : ℤ → Bool) :
    twoSidedCylinder l r ε ≠ ⊥ := fun h ↦ by
  have hbot : ε ∈ (⊥ : TopologicalSpace.Clopens (ℤ → Bool)) := h ▸ self_mem_twoSidedCylinder l r ε
  exact hbot

theorem twoSidedCylinder_eq_iff {l r : ℕ} {ε₁ ε₂ : ℤ → Bool} :
    twoSidedCylinder l r ε₁ = twoSidedCylinder l r ε₂ ↔
      ∀ i : ℤ, -(l : ℤ) ≤ i → i ≤ (r : ℤ) → ε₁ i = ε₂ i := by
  refine ⟨fun h i h1 h2 ↦ mem_twoSidedCylinder_iff.mp
    (h ▸ self_mem_twoSidedCylinder l r ε₁) i h1 h2, fun hall ↦ ?_⟩
  ext x
  simp only [SetLike.mem_coe, mem_twoSidedCylinder_iff]
  exact ⟨fun hx i h1 h2 ↦ (hx i h1 h2).trans (hall i h1 h2),
    fun hx i h1 h2 ↦ (hx i h1 h2).trans (hall i h1 h2).symm⟩

private def extendInterval (k : ℕ) (α : Finset.Icc (-(k : ℤ)) k → Bool) : ℤ → Bool :=
  fun i ↦ if hi : i ∈ Finset.Icc (-(k : ℤ)) k then α ⟨i, hi⟩ else false

private noncomputable def twoSidedPartitionSucc (k : ℕ) :
    Finpartition (⊤ : TopologicalSpace.Clopens (ℤ → Bool)) := by
  classical
  let f : (Finset.Icc (-(k : ℤ)) k → Bool) → TopologicalSpace.Clopens (ℤ → Bool) :=
    fun α ↦ twoSidedCylinder k k (extendInterval k α)
  refine Finpartition.ofErase (Finset.univ.image f) ?_ ?_
  · refine Set.PairwiseDisjoint.supIndep fun Z₁ hZ₁ Z₂ hZ₂ hne ↦ ?_
    obtain ⟨α₁, -, rfl⟩ := Finset.mem_image.mp hZ₁
    obtain ⟨α₂, -, rfl⟩ := Finset.mem_image.mp hZ₂
    have hα : α₁ ≠ α₂ := fun heq ↦ hne (by rw [heq])
    have hex : ∃ i : Finset.Icc (-(k : ℤ)) k, α₁ i ≠ α₂ i := by
      by_contra! hall
      exact hα (funext hall)
    obtain ⟨⟨i, hi⟩, hi_ne⟩ := hex
    dsimp only [Function.onFun, id_eq]
    rw [disjoint_iff]
    ext x
    simp only [TopologicalSpace.Clopens.coe_inf, TopologicalSpace.Clopens.coe_bot,
      Set.mem_inter_iff, SetLike.mem_coe, Set.mem_empty_iff_false, iff_false, not_and]
    intro hx₁ hx₂
    rw [Finset.mem_Icc] at hi
    have h1 := mem_twoSidedCylinder_iff.mp hx₁ i hi.1 hi.2
    have h2 := mem_twoSidedCylinder_iff.mp hx₂ i hi.1 hi.2
    simp only [extendInterval, Finset.mem_Icc.mpr hi, ↓reduceDIte] at h1 h2
    exact hi_ne (h1.symm.trans h2)
  · ext x
    simp only [TopologicalSpace.Clopens.coe_finset_sup, id_eq, TopologicalSpace.Clopens.coe_top,
      Set.mem_iUnion, Finset.mem_image, Finset.mem_univ, true_and, SetLike.mem_coe,
      Set.mem_univ, iff_true]
    refine ⟨f (fun i ↦ x i.1), ⟨fun i ↦ x i.1, rfl⟩, mem_twoSidedCylinder_iff.mpr fun i h1 h2 ↦ ?_⟩
    simp [extendInterval, Finset.mem_Icc.mpr ⟨h1, h2⟩]

private theorem parts_twoSidedPartitionSucc (k : ℕ) :
    (twoSidedPartitionSucc k).parts = (by
      classical
      exact Finset.univ.image (fun α : Finset.Icc (-(k : ℤ)) k → Bool ↦
        twoSidedCylinder k k (extendInterval k α))) := by
  classical
  dsimp only [twoSidedPartitionSucc, Finpartition.ofErase_parts]
  refine Finset.erase_eq_of_notMem ?_
  simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
  intro α hbot
  exact twoSidedCylinder_ne_bot k k (extendInterval k α) hbot

/-- The canonical sequence of symmetric cylinder clopen partitions on `ℤ → Bool`, with
`twoSidedPartition 0 = {⊤}` and `twoSidedPartition (k + 1)` consisting of the $2^{2k+1}$
cylinders on `[-k, k]`. -/
noncomputable def twoSidedPartition :
    ℕ → Finpartition (⊤ : TopologicalSpace.Clopens (ℤ → Bool))
  | 0 => Finpartition.indiscrete top_ne_bot
  | k + 1 => twoSidedPartitionSucc k

theorem twoSidedPartition_zero :
    twoSidedPartition 0 = Finpartition.indiscrete top_ne_bot := by rfl

theorem mem_twoSidedPartition_succ_iff {k : ℕ} {Z : TopologicalSpace.Clopens (ℤ → Bool)} :
    Z ∈ (twoSidedPartition (k + 1)).parts ↔ ∃ ε : ℤ → Bool, Z = twoSidedCylinder k k ε := by
  classical
  rw [twoSidedPartition, parts_twoSidedPartitionSucc, Finset.mem_image]
  refine ⟨fun ⟨α, _, hα⟩ ↦ ⟨extendInterval k α, hα.symm⟩, fun ⟨ε, hε⟩ ↦ ?_⟩
  refine ⟨fun i ↦ ε i.1, Finset.mem_univ _, ?_⟩
  rw [hε, twoSidedCylinder_eq_iff]
  intro i h1 h2
  simp [extendInterval, Finset.mem_Icc.mpr ⟨h1, h2⟩]

@[simp] theorem partOf_twoSidedPartition_zero (x : ℤ → Bool) :
    Clopens.partOf (twoSidedPartition 0) x = ⊤ :=
  (Clopens.partOf_eq_iff (by simp [twoSidedPartition_zero])).mpr trivial

@[simp] theorem partOf_twoSidedPartition_succ (k : ℕ) (x : ℤ → Bool) :
    Clopens.partOf (twoSidedPartition (k + 1)) x = twoSidedCylinder k k x :=
  (Clopens.partOf_eq_iff (mem_twoSidedPartition_succ_iff.mpr ⟨x, rfl⟩)).mpr
    (self_mem_twoSidedCylinder k k x)

theorem card_twoSidedPartition_zero : #(twoSidedPartition 0).parts = 1 := by
  simp [twoSidedPartition_zero]

theorem card_twoSidedPartition_pos {n : ℕ} (hn : 1 ≤ n) :
    #(twoSidedPartition n).parts = 2 ^ (2 * n - 1) := by
  classical
  rcases n with _ | k
  · omega
  · rw [twoSidedPartition, parts_twoSidedPartitionSucc, Finset.card_image_of_injective]
    · rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, Int.card_Icc]
      have hcard : ((k : ℤ) + 1 - -(k : ℤ)).toNat = 2 * (k + 1) - 1 := by omega
      rw [hcard]
    · intro α₁ α₂ heq
      ext ⟨i, hi⟩
      rw [Finset.mem_Icc] at hi
      have h := twoSidedCylinder_eq_iff.mp heq i hi.1 hi.2
      simpa [extendInterval, Finset.mem_Icc.mpr hi] using h

theorem diam_mem_twoSidedPartition {n : ℕ} (hn : 1 ≤ n)
    {Z : TopologicalSpace.Clopens (ℤ → Bool)} (hZ : Z ∈ (twoSidedPartition n).parts) :
    (let _ : MetricSpace (ℤ → Bool) := twoSidedShiftMetric
     Metric.diam (Z : Set (ℤ → Bool)) = (1 / 2 : ℝ) ^ n) := by
  let _ : MetricSpace (ℤ → Bool) := twoSidedShiftMetric
  rcases n with _ | k
  · omega
  · obtain ⟨ε, rfl⟩ := mem_twoSidedPartition_succ_iff.mp hZ
    refine le_antisymm ?_ ?_
    · refine Metric.diam_le_of_forall_dist_le (by positivity) fun x hx y hy ↦ ?_
      rw [twoSidedShiftMetric_dist_le_iff]
      intro i hi
      have hbounds : -(k : ℤ) ≤ i ∧ i ≤ (k : ℤ) := by omega
      have h1 := mem_twoSidedCylinder_iff.mp hx i hbounds.1 hbounds.2
      have h2 := mem_twoSidedCylinder_iff.mp hy i hbounds.1 hbounds.2
      exact h1.trans h2.symm
    · let y : ℤ → Bool := Function.update ε ((k + 1 : ℕ) : ℤ) (!(ε ((k + 1 : ℕ) : ℤ)))
      have hxZ : ε ∈ (twoSidedCylinder k k ε : Set (ℤ → Bool)) :=
        self_mem_twoSidedCylinder k k ε
      have hyZ : y ∈ (twoSidedCylinder k k ε : Set (ℤ → Bool)) :=
        mem_twoSidedCylinder_iff.mpr fun i h1 h2 ↦ by
          dsimp only [y]; rw [Function.update_of_ne (by omega)]
      have hne : ε ≠ y := fun heq ↦ by
        have hval := congrFun heq ((k + 1 : ℕ) : ℤ)
        simp [y] at hval
      have hfd : twoSidedFirstDiff ε y = k + 1 := by
        refine le_antisymm ?_ ?_
        · by_contra! hgt
          have hlt : (((k + 1 : ℕ) : ℤ)).natAbs < twoSidedFirstDiff ε y := by
            rw [Int.natAbs_natCast]; exact hgt
          have hval := apply_eq_of_natAbs_lt_twoSidedFirstDiff hlt
          dsimp only [y] at hval; simp at hval
        · rw [le_twoSidedFirstDiff_iff hne]
          intro i hi
          dsimp only [y]; rw [Function.update_of_ne (by omega)]
      calc
        (1 / 2 : ℝ) ^ (k + 1) = dist ε y := by
          rw [twoSidedShiftMetric_dist_eq_of_ne hne, hfd]
        _ ≤ Metric.diam (twoSidedCylinder k k ε : Set (ℤ → Bool)) :=
          Metric.dist_le_diam_of_mem (twoSidedCylinder k k ε).isClosed.isCompact.isBounded hxZ hyZ

theorem maxBlockDiam_twoSidedPartition_pos {n : ℕ} (hn : 1 ≤ n) :
    (let _ : MetricSpace (ℤ → Bool) := twoSidedShiftMetric
     Clopens.maxBlockDiam (twoSidedPartition n) = (1 / 2 : ℝ) ^ n) := by
  let _ : MetricSpace (ℤ → Bool) := twoSidedShiftMetric
  obtain ⟨Z, hZ, hEq⟩ := Clopens.exists_mem_diam_eq_maxBlockDiam (twoSidedPartition n)
  dsimp only
  rw [← hEq, show Metric.diam (Z : Set (ℤ → Bool)) = (1 / 2 : ℝ) ^ n from
    diam_mem_twoSidedPartition hn hZ]

theorem isRefinedPartitionSeq_twoSidedPartition :
    let _ : MetricSpace (ℤ → Bool) := twoSidedShiftMetric
    Clopens.IsRefinedPartitionSeq twoSidedPartition := by
  let _ : MetricSpace (ℤ → Bool) := twoSidedShiftMetric
  refine Clopens.isRefinedPartitionSeq_iff.mpr
    ⟨fun n Z hZ ↦ ?_, isTopologicalBasis_of_isOpen_of_nhds ?_ fun x V hxV hV ↦ ?_, ?_⟩
  · rcases n with _ | k
    · exact ⟨⊤, by simp [twoSidedPartition_zero], le_top⟩
    · obtain ⟨ε, rfl⟩ := mem_twoSidedPartition_succ_iff.mp hZ
      refine ⟨twoSidedCylinder k k ε, mem_twoSidedPartition_succ_iff.mpr ⟨ε, rfl⟩, ?_⟩
      intro x hx
      rw [mem_twoSidedCylinder_iff] at hx ⊢
      exact fun i h1 h2 ↦ hx i (by omega) (by omega)
  · rintro _ ⟨_, ⟨n, rfl⟩, Z, _, rfl⟩
    exact Z.isOpen
  · obtain ⟨I, u, hu, hIu⟩ := isOpen_pi_iff.mp hV x hxV
    let k : ℕ := I.sup Int.natAbs
    refine ⟨(twoSidedCylinder k k x : Set (ℤ → Bool)),
      mem_iUnion.mpr ⟨k + 1, twoSidedCylinder k k x,
        mem_twoSidedPartition_succ_iff.mpr ⟨x, rfl⟩, rfl⟩,
      self_mem_twoSidedCylinder k k x, fun y hy ↦ hIu fun i hi ↦ ?_⟩
    have hbounds : -(k : ℤ) ≤ i ∧ i ≤ (k : ℤ) := by
      have hk : i.natAbs ≤ k := Finset.le_sup hi
      omega
    rw [mem_twoSidedCylinder_iff.mp hy i hbounds.1 hbounds.2]
    exact (hu i hi).2
  · refine (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
        (by norm_num) (by norm_num)).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact (maxBlockDiam_twoSidedPartition_pos hn).symm

theorem card_filter_le_twoSidedPartition_succ {n : ℕ} (hn : 1 ≤ n)
    {Z : TopologicalSpace.Clopens (ℤ → Bool)} (hZ : Z ∈ (twoSidedPartition n).parts) :
    (by classical exact #{W ∈ (twoSidedPartition (n + 1)).parts | W ≤ Z}) = 4 := by
  classical
  rcases n with _ | k
  · omega
  · obtain ⟨ε, rfl⟩ := mem_twoSidedPartition_succ_iff.mp hZ
    let mkChild : Bool × Bool → TopologicalSpace.Clopens (ℤ → Bool) := fun p ↦
      twoSidedCylinder (k + 1) (k + 1)
        (fun i ↦ if i = -((k + 1 : ℕ) : ℤ) then p.1 else
          if i = ((k + 1 : ℕ) : ℤ) then p.2 else ε i)
    have hmk_inj : Function.Injective mkChild := by
      rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ heq
      have h1 := twoSidedCylinder_eq_iff.mp heq (-((k + 1 : ℕ) : ℤ)) (by omega) (by omega)
      have h2 := twoSidedCylinder_eq_iff.mp heq ((k + 1 : ℕ) : ℤ) (by omega) (by omega)
      have hne1 : ((k + 1 : ℕ) : ℤ) ≠ -((k + 1 : ℕ) : ℤ) := by omega
      simp only [↓reduceIte, hne1] at h1 h2
      exact Prod.ext h1 h2
    have hfilter :
        (twoSidedPartition (k + 2)).parts.filter (· ≤ twoSidedCylinder k k ε) =
          Finset.univ.image mkChild := by
      ext W
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
        mem_twoSidedPartition_succ_iff]
      constructor
      · rintro ⟨⟨δ, rfl⟩, hle⟩
        refine ⟨(δ (-((k + 1 : ℕ) : ℤ)), δ ((k + 1 : ℕ) : ℤ)), ?_⟩
        rw [twoSidedCylinder_eq_iff]
        intro i h1 h2
        dsimp only
        split_ifs with h1' h2'
        · rw [h1']
        · rw [h2']
        · exact (mem_twoSidedCylinder_iff.mp (hle (self_mem_twoSidedCylinder (k + 1) (k + 1) δ))
            i (by omega) (by omega)).symm
      · rintro ⟨p, rfl⟩
        refine ⟨⟨_, rfl⟩, fun x hx ↦ mem_twoSidedCylinder_iff.mpr fun i h1 h2 ↦ ?_⟩
        have hmem := mem_twoSidedCylinder_iff.mp hx i (by omega) (by omega)
        have hne1 : i ≠ -((k + 1 : ℕ) : ℤ) := by omega
        have hne2 : i ≠ ((k + 1 : ℕ) : ℤ) := by omega
        rw [ite_eq_right_iff.mpr (fun h ↦ (hne1 h).elim),
          ite_eq_right_iff.mpr (fun h ↦ (hne2 h).elim)] at hmem
        exact hmem
    rw [hfilter, Finset.card_image_of_injective _ hmk_inj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_bool]

end MetricAndCylinders

/-! ### 2. The two-sided shift `σ` and its `h`-diagram -/

section TwoSidedShift

/-- The two-sided shift homeomorphism `σ : (ℤ → Bool) ≃ₜ (ℤ → Bool)` given by
`σ(x)_i = x_{i+1}`. -/
def twoSidedShiftHomeomorph : (ℤ → Bool) ≃ₜ (ℤ → Bool) where
  toFun := shift (1 : ℤ)
  invFun := shift (-1 : ℤ)
  left_inv x := by ext i; simp [shift_apply]
  right_inv x := by ext i; simp [shift_apply]
  continuous_toFun := continuous_shift 1
  continuous_invFun := continuous_shift (-1)

@[simp] theorem twoSidedShiftHomeomorph_apply (x : ℤ → Bool) (i : ℤ) :
    twoSidedShiftHomeomorph x i = x (i + 1) := by
  change shift (1 : ℤ) x i = x (i + 1)
  rw [shift_apply, add_comm]

@[simp] theorem twoSidedShiftHomeomorph_symm_apply (x : ℤ → Bool) (i : ℤ) :
    twoSidedShiftHomeomorph.symm x i = x (i - 1) := by
  change shift (-1 : ℤ) x i = x (i - 1)
  rw [shift_apply, neg_add_eq_sub]

theorem clopensOrderIso_twoSidedShift_twoSidedCylinder (l r : ℕ) (ε : ℤ → Bool) :
    clopensOrderIso twoSidedShiftHomeomorph (twoSidedCylinder l (r + 1) ε) =
      twoSidedCylinder (l + 1) r (fun i ↦ ε (i + 1)) := by
  ext x
  simp only [SetLike.mem_coe, mem_clopensOrderIso_iff, mem_twoSidedCylinder_iff,
    twoSidedShiftHomeomorph_symm_apply]
  refine ⟨fun h i h1 h2 ↦ ?_, fun h i h1 h2 ↦ ?_⟩
  · simpa [sub_add_cancel] using h (i + 1) (by omega) (by omega)
  · simpa using h (i - 1) (by omega) (by omega)

theorem clopensOrderIso_twoSidedShift_symm_twoSidedCylinder (l r : ℕ) (ε : ℤ → Bool) :
    clopensOrderIso twoSidedShiftHomeomorph.symm (twoSidedCylinder (l + 1) r ε) =
      twoSidedCylinder l (r + 1) (fun i ↦ ε (i - 1)) := by
  ext x
  simp only [SetLike.mem_coe, mem_clopensOrderIso_iff, Homeomorph.symm_symm,
    mem_twoSidedCylinder_iff, twoSidedShiftHomeomorph_apply]
  refine ⟨fun h i h1 h2 ↦ ?_, fun h i h1 h2 ↦ ?_⟩
  · simpa [sub_add_cancel] using h (i - 1) (by omega) (by omega)
  · simpa using h (i + 1) (by omega) (by omega)

theorem twoSidedShift_image_twoSidedCylinder {k : ℕ} (hk : 1 ≤ k) (ε : ℤ → Bool) :
    (clopensOrderIso twoSidedShiftHomeomorph (twoSidedCylinder k k ε) =
        twoSidedCylinder (k + 1) (k - 1) (fun i ↦ ε (i + 1)) ∧
      twoSidedCylinder (k + 1) (k - 1) (fun i ↦ ε (i + 1)) ≤
        twoSidedCylinder (k - 1) (k - 1) (fun i ↦ ε (i + 1))) ∧
    (clopensOrderIso twoSidedShiftHomeomorph.symm (twoSidedCylinder k k ε) =
        twoSidedCylinder (k - 1) (k + 1) (fun i ↦ ε (i - 1)) ∧
      twoSidedCylinder (k - 1) (k + 1) (fun i ↦ ε (i - 1)) ≤
        twoSidedCylinder (k - 1) (k - 1) (fun i ↦ ε (i - 1))) := by
  rcases k with _ | m
  · omega
  · refine ⟨⟨clopensOrderIso_twoSidedShift_twoSidedCylinder (m + 1) m ε, fun x hx ↦ ?_⟩,
      ⟨clopensOrderIso_twoSidedShift_symm_twoSidedCylinder m (m + 1) ε, fun x hx ↦ ?_⟩⟩
    · rw [mem_twoSidedCylinder_iff] at hx ⊢
      exact fun i h1 h2 ↦ hx i (by omega) h2
    · rw [mem_twoSidedCylinder_iff] at hx ⊢
      exact fun i h1 h2 ↦ hx i h1 (by omega)

theorem isHRefinedPartitionSeq_twoSidedShift :
    let _ : MetricSpace (ℤ → Bool) := twoSidedShiftMetric
    IsHRefinedPartitionSeq twoSidedShiftHomeomorph twoSidedPartition := by
  let _ : MetricSpace (ℤ → Bool) := twoSidedShiftMetric
  refine isHRefinedPartitionSeq_iff.mpr
    ⟨isRefinedPartitionSeq_twoSidedPartition, fun n ↦ Clopens.le_wedge_iff.mpr ?_⟩
  rcases n with _ | k
  · refine ⟨fun Z _ ↦ ⟨⊤, ?_, le_top⟩, fun Z _ ↦ ⟨⊤, ?_, le_top⟩⟩ <;>
    · simp only [mem_parts_mapClopenPartition_iff, twoSidedPartition_zero,
        Finpartition.indiscrete_parts, Finset.mem_singleton]
      exact OrderIso.map_top _
  · refine ⟨fun Z hZ ↦ ?_, fun Z hZ ↦ ?_⟩
    · obtain ⟨ε, rfl⟩ := mem_twoSidedPartition_succ_iff.mp hZ
      let V := twoSidedCylinder k k (fun i ↦ ε (i - 1))
      refine ⟨clopensOrderIso twoSidedShiftHomeomorph V,
        mem_parts_mapClopenPartition_iff.mpr ?_, fun x hx ↦ ?_⟩
      · rw [clopensOrderIso_symm_apply]
        exact mem_twoSidedPartition_succ_iff.mpr ⟨_, rfl⟩
      · rw [mem_clopensOrderIso_iff, mem_twoSidedCylinder_iff]
        intro i h1 h2
        rw [twoSidedShiftHomeomorph_symm_apply]
        exact mem_twoSidedCylinder_iff.mp hx (i - 1) (by omega) (by omega)
    · obtain ⟨ε, rfl⟩ := mem_twoSidedPartition_succ_iff.mp hZ
      let V := twoSidedCylinder k k (fun i ↦ ε (i + 1))
      refine ⟨clopensOrderIso twoSidedShiftHomeomorph.symm V,
        mem_parts_mapClopenPartition_iff.mpr ?_, fun x hx ↦ ?_⟩
      · rw [Homeomorph.symm_symm, clopensOrderIso_apply_symm]
        exact mem_twoSidedPartition_succ_iff.mpr ⟨_, rfl⟩
      · rw [mem_clopensOrderIso_iff, Homeomorph.symm_symm, mem_twoSidedCylinder_iff]
        intro i h1 h2
        rw [twoSidedShiftHomeomorph_apply]
        exact mem_twoSidedCylinder_iff.mp hx (i + 1) (by omega) (by omega)

theorem card_hDiagramVertexLevel_twoSidedShift_zero :
    Nat.card (hDiagramVertexLevel twoSidedShiftHomeomorph twoSidedPartition 0) = 1 := by
  rw [card_hDiagramVertexLevel, card_twoSidedPartition_zero]

theorem card_hDiagramVertexLevel_twoSidedShift_pos {n : ℕ} (hn : 1 ≤ n) :
    Nat.card (hDiagramVertexLevel twoSidedShiftHomeomorph twoSidedPartition n) =
      2 ^ (2 * n - 1) := by
  rw [card_hDiagramVertexLevel, card_twoSidedPartition_pos hn]

theorem card_blueLevelEdges_twoSidedShift (n : ℕ) :
    Nat.card (blueLevelEdges twoSidedShiftHomeomorph twoSidedPartition n) = 2 ^ (2 * n + 1) := by
  let _ : MetricSpace (ℤ → Bool) := twoSidedShiftMetric
  rw [card_blueLevelEdges isHRefinedPartitionSeq_twoSidedShift.toIsRefinedPartitionSeq.step_le,
    card_twoSidedPartition_pos (by omega)]
  rfl

theorem card_redLevelEdges_twoSidedShift (n : ℕ) :
    Nat.card (redLevelEdges twoSidedShiftHomeomorph twoSidedPartition n) = 2 ^ (2 * n + 1) := by
  let _ : MetricSpace (ℤ → Bool) := twoSidedShiftMetric
  rw [card_redLevelEdges isHRefinedPartitionSeq_twoSidedShift.le_wedge_map,
    card_twoSidedPartition_pos (by omega)]
  rfl

theorem card_hDiagramEdgeLevel_twoSidedShift (n : ℕ) :
    Nat.card (hDiagramEdgeLevel twoSidedShiftHomeomorph twoSidedPartition n) =
      2 * 2 ^ (2 * n + 1) := by
  let _ : MetricSpace (ℤ → Bool) := twoSidedShiftMetric
  rw [card_hDiagramEdgeLevel_eq_two_mul
      isHRefinedPartitionSeq_twoSidedShift.toIsRefinedPartitionSeq.step_le
      isHRefinedPartitionSeq_twoSidedShift.le_wedge_map,
    card_twoSidedPartition_pos (by omega)]
  rfl

theorem uniqueBlueOutgoing_twoSidedShift_right_part {n : ℕ} (hn : 1 ≤ n)
    {w : HDiagramVertex twoSidedShiftHomeomorph twoSidedPartition} (hlvl : w.level = n + 1)
    (x : ℤ → Bool) (hw : w.part = twoSidedCylinder n n x) :
    (let _ : MetricSpace (ℤ → Bool) := twoSidedShiftMetric
     (uniqueBlueOutgoing isHRefinedPartitionSeq_twoSidedShift.toIsRefinedPartitionSeq.step_le
       (by omega : 1 ≤ w.level)).right.part) =
      twoSidedCylinder (n - 1) (n - 1) x := by
  let _ : MetricSpace (ℤ → Bool) := twoSidedShiftMetric
  rcases n with _ | k
  · omega
  · have hmem : twoSidedCylinder k k x ∈ (twoSidedPartition (k + 1)).parts :=
      mem_twoSidedPartition_succ_iff.mpr ⟨x, rfl⟩
    let v : HDiagramVertex twoSidedShiftHomeomorph twoSidedPartition :=
      ⟨k + 1, twoSidedCylinder k k x, hmem⟩
    have hle : w.part ≤ v.part := by
      rw [hw]
      intro y hy
      rw [mem_twoSidedCylinder_iff] at hy ⊢
      exact fun i h1 h2 ↦ hy i (by omega) (by omega)
    let e : w ⟶ v := blueHom (by omega) hle
    have huniq := eq_uniqueBlueOutgoing_of_blue
      isHRefinedPartitionSeq_twoSidedShift.toIsRefinedPartitionSeq.step_le
      (by omega : 1 ≤ w.level) (g := ⟨w, v, e⟩) rfl (blueHom_color _ _)
    exact (congrArg (fun g ↦ g.right.part) huniq).symm

theorem uniqueRedOutgoing_twoSidedShift_right_part_of_even {n : ℕ} (hn : 1 ≤ n) (heven : Even n)
    {w : HDiagramVertex twoSidedShiftHomeomorph twoSidedPartition} (hlvl : w.level = n + 1)
    (x : ℤ → Bool) (hw : w.part = twoSidedCylinder n n x) :
    (let _ : MetricSpace (ℤ → Bool) := twoSidedShiftMetric
     (uniqueRedOutgoing isHRefinedPartitionSeq_twoSidedShift.le_wedge_map
       (by omega : 1 ≤ w.level)).right.part) =
      twoSidedCylinder (n - 1) (n - 1) (fun i ↦ x (i - 1)) := by
  let _ : MetricSpace (ℤ → Bool) := twoSidedShiftMetric
  rcases n with _ | k
  · omega
  · have hmem : twoSidedCylinder k k (fun i ↦ x (i - 1)) ∈ (twoSidedPartition (k + 1)).parts :=
      mem_twoSidedPartition_succ_iff.mpr ⟨_, rfl⟩
    let v : HDiagramVertex twoSidedShiftHomeomorph twoSidedPartition :=
      ⟨k + 1, twoSidedCylinder k k (fun i ↦ x (i - 1)), hmem⟩
    have hle : w.part ≤
        clopensOrderIso (twoSidedShiftHomeomorph ^ ((-1 : ℤ) ^ v.level)) v.part := by
      change w.part ≤ clopensOrderIso (twoSidedShiftHomeomorph ^ ((-1 : ℤ) ^ (k + 1))) v.part
      rw [heven.neg_one_pow, zpow_one, hw]
      intro y hy
      rw [mem_clopensOrderIso_iff, mem_twoSidedCylinder_iff]
      intro i h1 h2
      rw [twoSidedShiftHomeomorph_symm_apply]
      exact mem_twoSidedCylinder_iff.mp hy (i - 1) (by omega) (by omega)
    let f : w ⟶ v := redHom (by omega) hle
    have huniq := eq_uniqueRedOutgoing_of_red
      isHRefinedPartitionSeq_twoSidedShift.le_wedge_map
      (by omega : 1 ≤ w.level) (g := ⟨w, v, f⟩) rfl (redHom_color _ _)
    exact (congrArg (fun g ↦ g.right.part) huniq).symm

theorem uniqueRedOutgoing_twoSidedShift_right_part_of_odd {n : ℕ} (hn : 1 ≤ n) (hodd : Odd n)
    {w : HDiagramVertex twoSidedShiftHomeomorph twoSidedPartition} (hlvl : w.level = n + 1)
    (x : ℤ → Bool) (hw : w.part = twoSidedCylinder n n x) :
    (let _ : MetricSpace (ℤ → Bool) := twoSidedShiftMetric
     (uniqueRedOutgoing isHRefinedPartitionSeq_twoSidedShift.le_wedge_map
       (by omega : 1 ≤ w.level)).right.part) =
      twoSidedCylinder (n - 1) (n - 1) (fun i ↦ x (i + 1)) := by
  let _ : MetricSpace (ℤ → Bool) := twoSidedShiftMetric
  rcases n with _ | k
  · omega
  · have hmem : twoSidedCylinder k k (fun i ↦ x (i + 1)) ∈ (twoSidedPartition (k + 1)).parts :=
      mem_twoSidedPartition_succ_iff.mpr ⟨_, rfl⟩
    let v : HDiagramVertex twoSidedShiftHomeomorph twoSidedPartition :=
      ⟨k + 1, twoSidedCylinder k k (fun i ↦ x (i + 1)), hmem⟩
    have hle : w.part ≤
        clopensOrderIso (twoSidedShiftHomeomorph ^ ((-1 : ℤ) ^ v.level)) v.part := by
      change w.part ≤ clopensOrderIso (twoSidedShiftHomeomorph ^ ((-1 : ℤ) ^ (k + 1))) v.part
      rw [hodd.neg_one_pow, zpow_neg_one, hw]
      intro y hy
      rw [mem_clopensOrderIso_iff]
      change twoSidedShiftHomeomorph y ∈ v.part
      rw [mem_twoSidedCylinder_iff]
      intro i h1 h2
      rw [twoSidedShiftHomeomorph_apply]
      exact mem_twoSidedCylinder_iff.mp hy (i + 1) (by omega) (by omega)
    let f : w ⟶ v := redHom (by omega) hle
    have huniq := eq_uniqueRedOutgoing_of_red
      isHRefinedPartitionSeq_twoSidedShift.le_wedge_map
      (by omega : 1 ≤ w.level) (g := ⟨w, v, f⟩) rfl (redHom_color _ _)
    exact (congrArg (fun g ↦ g.right.part) huniq).symm

theorem twoSidedShiftHomeomorph_fix_iff (x : ℤ → Bool) :
    twoSidedShiftHomeomorph x = x ↔ x = Function.const ℤ false ∨ x = Function.const ℤ true := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hstep : ∀ i : ℤ, x (i + 1) = x i := fun i ↦
      (twoSidedShiftHomeomorph_apply x i).symm.trans (congrFun h i)
    have hconst : ∀ i : ℤ, x i = x 0 := by
      intro i
      induction i using Int.induction_on with
      | zero => rfl
      | succ k ih => rw [hstep (k : ℤ), ih]
      | pred k ih =>
        have hp := hstep (-(k : ℤ) - 1)
        rw [sub_add_cancel] at hp
        rw [← hp, ih]
    cases hx0 : x 0
    · exact Or.inl (funext fun i ↦ (hconst i).trans hx0)
    · exact Or.inr (funext fun i ↦ (hconst i).trans hx0)
  · rcases h with rfl | rfl <;> ext i <;> rfl

theorem parallel_red_along_pointToBlueInfPath_iff (x : ℤ → Bool) :
    (let _ : MetricSpace (ℤ → Bool) := twoSidedShiftMetric
     let γ := pointToBlueInfPath twoSidedShiftHomeomorph
       isHRefinedPartitionSeq_twoSidedShift.toIsRefinedPartitionSeq.step_le x
     ∀ i : ℕ, ∃ f : (γ.edge i).left ⟶ (γ.edge i).right, f.color = .red) ↔
      x = Function.const ℤ false ∨ x = Function.const ℤ true := by
  let _ : MetricSpace (ℤ → Bool) := twoSidedShiftMetric
  let γ := pointToBlueInfPath twoSidedShiftHomeomorph
    isHRefinedPartitionSeq_twoSidedShift.toIsRefinedPartitionSeq.step_le x
  refine ⟨fun hpar ↦ (twoSidedShiftHomeomorph_fix_iff x).mp ?_, fun hconst i ↦ ?_⟩
  · ext k
    rw [twoSidedShiftHomeomorph_apply]
    let n : ℕ := k.natAbs + 1
    obtain ⟨f, hf⟩ := hpar (n + 1)
    have htarget := f.le_target_of_red hf
    simp only [pointToBlueInfPath_edge_left, pointToBlueInfPath_edge_right,
      partOf_twoSidedPartition_succ] at htarget
    have hx_mem : x ∈ clopensOrderIso (twoSidedShiftHomeomorph ^ ((-1 : ℤ) ^ (n + 1)))
        (twoSidedCylinder n n x) :=
      htarget (self_mem_twoSidedCylinder (n + 1) (n + 1) x)
    rcases Nat.even_or_odd (n + 1) with heven | hodd
    · rw [heven.neg_one_pow, zpow_one, mem_clopensOrderIso_iff, mem_twoSidedCylinder_iff] at hx_mem
      have hk1 : -(n : ℤ) ≤ k + 1 := by omega
      have hk2 : k + 1 ≤ (n : ℤ) := by omega
      simpa [twoSidedShiftHomeomorph_symm_apply] using (hx_mem (k + 1) hk1 hk2).symm
    · rw [hodd.neg_one_pow, zpow_neg_one, mem_clopensOrderIso_iff] at hx_mem
      change twoSidedShiftHomeomorph x ∈ twoSidedCylinder n n x at hx_mem
      rw [mem_twoSidedCylinder_iff] at hx_mem
      have hk1 : -(n : ℤ) ≤ k := by omega
      have hk2 : k ≤ (n : ℤ) := by omega
      simpa [twoSidedShiftHomeomorph_apply] using hx_mem k hk1 hk2
  · refine ⟨redHom (γ.edge i).hom.level_eq ?_, redHom_color _ _⟩
    rcases i with _ | k
    · simp only [pointToBlueInfPath_edge_right, partOf_twoSidedPartition_zero, clopensOrderIso_top,
        le_top]
    · simp only [pointToBlueInfPath_edge_left, pointToBlueInfPath_edge_right,
        partOf_twoSidedPartition_succ]
      intro y hy
      rw [mem_clopensOrderIso_iff, mem_twoSidedCylinder_iff]
      intro j h1 h2
      have hconst_xy : ∀ m : ℤ, x m = x 0 := fun m ↦ by
        rcases hconst with rfl | rfl <;> rfl
      have hyj : y j = x j := mem_twoSidedCylinder_iff.mp hy j (by omega) (by omega)
      rcases Nat.even_or_odd (k + 1) with heven | hodd
      · rw [heven.neg_one_pow, zpow_one]
        change (twoSidedShiftHomeomorph.symm y) j = x j
        rw [twoSidedShiftHomeomorph_symm_apply]
        have hyj' : y (j - 1) = x (j - 1) :=
          mem_twoSidedCylinder_iff.mp hy (j - 1) (by omega) (by omega)
        rw [hyj', hconst_xy (j - 1), hconst_xy j]
      · rw [hodd.neg_one_pow, zpow_neg_one]
        change (twoSidedShiftHomeomorph y) j = x j
        rw [twoSidedShiftHomeomorph_apply]
        have hyj' : y (j + 1) = x (j + 1) :=
          mem_twoSidedCylinder_iff.mp hy (j + 1) (by omega) (by omega)
        rw [hyj', hconst_xy (j + 1), hconst_xy j]

end TwoSidedShift

/-! ### 3. The bit-wise NOT map `τ`, its `h`-diagram, and global periodicity `2` -/

section BitwiseNot

/-- The bit-wise NOT homeomorphism `τ : (ℤ → Bool) ≃ₜ (ℤ → Bool)` given by
`τ(x)_i = !x_i`. -/
def bitwiseNotHomeomorph : (ℤ → Bool) ≃ₜ (ℤ → Bool) where
  toFun x i := !(x i)
  invFun x i := !(x i)
  left_inv x := funext fun i ↦ Bool.not_not (x i)
  right_inv x := funext fun i ↦ Bool.not_not (x i)
  continuous_toFun := continuous_pi fun i ↦
    continuous_of_discreteTopology.comp (continuous_apply i)
  continuous_invFun := continuous_pi fun i ↦
    continuous_of_discreteTopology.comp (continuous_apply i)

@[simp] theorem bitwiseNotHomeomorph_apply (x : ℤ → Bool) (i : ℤ) :
    bitwiseNotHomeomorph x i = !(x i) := by rfl

@[simp] theorem bitwiseNotHomeomorph_symm :
    bitwiseNotHomeomorph.symm = bitwiseNotHomeomorph := by rfl

theorem bitwiseNotHomeomorph_sq_eq_one : bitwiseNotHomeomorph ^ 2 = 1 := by
  rw [pow_two]
  ext x i
  change bitwiseNotHomeomorph (bitwiseNotHomeomorph x) i = x i
  simp

theorem bitwiseNotHomeomorph_pow_one_ne_one : bitwiseNotHomeomorph ^ 1 ≠ 1 := by
  intro h
  have h0 := congrFun (DFunLike.congr_fun h (Function.const ℤ false)) 0
  simp at h0

theorem bitwiseNotHomeomorph_pow_eq_one_iff {m : ℕ} :
    bitwiseNotHomeomorph ^ m = 1 ↔ Even m := by
  refine ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩
  · have hdiv := Nat.div_add_mod m 2
    rw [← hdiv, pow_add, pow_mul, bitwiseNotHomeomorph_sq_eq_one, one_pow, one_mul] at hm
    rcases Nat.mod_two_eq_zero_or_one m with hmod | hmod
    · exact Nat.even_iff.mpr hmod
    · rw [hmod] at hm
      exact absurd hm bitwiseNotHomeomorph_pow_one_ne_one
  · obtain ⟨k, rfl⟩ := even_iff_exists_two_mul.mp hm
    rw [pow_mul, bitwiseNotHomeomorph_sq_eq_one, one_pow]

@[simp] theorem clopensOrderIso_bitwiseNot_twoSidedCylinder (l r : ℕ) (ε : ℤ → Bool) :
    clopensOrderIso bitwiseNotHomeomorph (twoSidedCylinder l r ε) =
      twoSidedCylinder l r (fun i ↦ !(ε i)) := by
  ext x
  simp only [SetLike.mem_coe, mem_clopensOrderIso_iff, bitwiseNotHomeomorph_symm,
    mem_twoSidedCylinder_iff, bitwiseNotHomeomorph_apply]
  refine ⟨fun h i h1 h2 ↦ ?_, fun h i h1 h2 ↦ ?_⟩
  · rw [← Bool.not_not (x i), h i h1 h2]
  · rw [h i h1 h2, Bool.not_not]

theorem mapClopenPartition_bitwiseNot (n : ℕ) :
    mapClopenPartition bitwiseNotHomeomorph (twoSidedPartition n) = twoSidedPartition n := by
  rcases n with _ | k
  · ext Z
    simp only [mem_parts_mapClopenPartition_iff, bitwiseNotHomeomorph_symm, twoSidedPartition_zero,
      Finpartition.indiscrete_parts, Finset.mem_singleton]
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, clopensOrderIso_top]⟩
    have hcon := congrArg (clopensOrderIso bitwiseNotHomeomorph) h
    simpa [clopensOrderIso_top] using
      (clopensOrderIso_apply_symm bitwiseNotHomeomorph Z).symm.trans hcon
  · ext Z
    simp only [mem_parts_mapClopenPartition_iff, bitwiseNotHomeomorph_symm,
      mem_twoSidedPartition_succ_iff]
    refine ⟨fun ⟨ε, hε⟩ ↦ ⟨fun i ↦ !(ε i), ?_⟩, fun ⟨ε, hε⟩ ↦ ⟨fun i ↦ !(ε i), ?_⟩⟩
    · have hcon := congrArg (clopensOrderIso bitwiseNotHomeomorph) hε
      rw [clopensOrderIso_bitwiseNot_twoSidedCylinder] at hcon
      exact (clopensOrderIso_apply_symm bitwiseNotHomeomorph Z).symm.trans hcon
    · rw [hε, clopensOrderIso_bitwiseNot_twoSidedCylinder]

theorem isHRefinedPartitionSeq_bitwiseNot :
    let _ : MetricSpace (ℤ → Bool) := twoSidedShiftMetric
    IsHRefinedPartitionSeq bitwiseNotHomeomorph twoSidedPartition := by
  let _ : MetricSpace (ℤ → Bool) := twoSidedShiftMetric
  refine isHRefinedPartitionSeq_iff.mpr ⟨isRefinedPartitionSeq_twoSidedPartition, fun n ↦ ?_⟩
  rw [bitwiseNotHomeomorph_symm, mapClopenPartition_bitwiseNot n, Clopens.wedge_idem]
  exact isRefinedPartitionSeq_twoSidedPartition.step_le n

theorem card_blueLevelEdges_bitwiseNot (n : ℕ) :
    Nat.card (blueLevelEdges bitwiseNotHomeomorph twoSidedPartition n) = 2 ^ (2 * n + 1) := by
  let _ : MetricSpace (ℤ → Bool) := twoSidedShiftMetric
  rw [card_blueLevelEdges isHRefinedPartitionSeq_bitwiseNot.toIsRefinedPartitionSeq.step_le,
    card_twoSidedPartition_pos (by omega)]
  rfl

theorem card_redLevelEdges_bitwiseNot (n : ℕ) :
    Nat.card (redLevelEdges bitwiseNotHomeomorph twoSidedPartition n) = 2 ^ (2 * n + 1) := by
  let _ : MetricSpace (ℤ → Bool) := twoSidedShiftMetric
  rw [card_redLevelEdges isHRefinedPartitionSeq_bitwiseNot.le_wedge_map,
    card_twoSidedPartition_pos (by omega)]
  rfl

theorem card_hDiagramEdgeLevel_bitwiseNot (n : ℕ) :
    Nat.card (hDiagramEdgeLevel bitwiseNotHomeomorph twoSidedPartition n) =
      2 * 2 ^ (2 * n + 1) := by
  let _ : MetricSpace (ℤ → Bool) := twoSidedShiftMetric
  rw [card_hDiagramEdgeLevel_eq_two_mul
      isHRefinedPartitionSeq_bitwiseNot.toIsRefinedPartitionSeq.step_le
      isHRefinedPartitionSeq_bitwiseNot.le_wedge_map,
    card_twoSidedPartition_pos (by omega)]
  rfl

theorem uniqueRedOutgoing_bitwiseNot_right_part
    {w : HDiagramVertex bitwiseNotHomeomorph twoSidedPartition} (hw : 1 ≤ w.level) :
    (let _ : MetricSpace (ℤ → Bool) := twoSidedShiftMetric
     (uniqueRedOutgoing isHRefinedPartitionSeq_bitwiseNot.le_wedge_map hw).right.part) =
      clopensOrderIso bitwiseNotHomeomorph
        (let _ : MetricSpace (ℤ → Bool) := twoSidedShiftMetric
         (uniqueBlueOutgoing
           isHRefinedPartitionSeq_bitwiseNot.toIsRefinedPartitionSeq.step_le hw).right.part) := by
  let _ : MetricSpace (ℤ → Bool) := twoSidedShiftMetric
  let b := uniqueBlueOutgoing isHRefinedPartitionSeq_bitwiseNot.toIsRefinedPartitionSeq.step_le hw
  let V := clopensOrderIso bitwiseNotHomeomorph b.right.part
  have hV_mem : V ∈ (twoSidedPartition (w.level - 1)).parts := by
    rw [← mapClopenPartition_bitwiseNot (w.level - 1)]
    refine mem_parts_mapClopenPartition_iff.mpr ?_
    dsimp only [V]
    rw [clopensOrderIso_symm_apply]
    have hlvl_b : b.right.level = w.level - 1 := by simp [b]
    exact hlvl_b ▸ b.right.part_mem
  let v : HDiagramVertex bitwiseNotHomeomorph twoSidedPartition := ⟨w.level - 1, V, hV_mem⟩
  have hle_blue : w.part ≤ b.right.part := by
    simpa [b] using le_uniqueBlueOutgoing_right_part
      isHRefinedPartitionSeq_bitwiseNot.toIsRefinedPartitionSeq.step_le hw
  have hzpow : bitwiseNotHomeomorph ^ ((-1 : ℤ) ^ v.level) = bitwiseNotHomeomorph := by
    rcases neg_one_pow_eq_or ℤ v.level with heq | heq
    · rw [heq, zpow_one]
    · rw [heq, zpow_neg_one]; exact bitwiseNotHomeomorph_symm
  have hle_red : w.part ≤
      clopensOrderIso (bitwiseNotHomeomorph ^ ((-1 : ℤ) ^ v.level)) v.part := by
    change w.part ≤ clopensOrderIso (bitwiseNotHomeomorph ^ ((-1 : ℤ) ^ v.level)) V
    rw [hzpow, show clopensOrderIso bitwiseNotHomeomorph V = b.right.part from
      clopensOrderIso_apply_symm bitwiseNotHomeomorph b.right.part]
    exact hle_blue
  let f : w ⟶ v := redHom (show w.level = v.level + 1 by dsimp only [v]; omega) hle_red
  have huniq := eq_uniqueRedOutgoing_of_red isHRefinedPartitionSeq_bitwiseNot.le_wedge_map hw
    (g := ⟨w, v, f⟩) rfl (redHom_color _ _)
  exact (congrArg (fun g ↦ g.right.part) huniq).symm

theorem hasGlobalPeriodicity_bitwiseNot_iff {m : ℕ} :
    HasGlobalPeriodicity bitwiseNotHomeomorph twoSidedPartition m ↔ Even m := by
  let _ : MetricSpace (ℤ → Bool) := twoSidedShiftMetric
  exact (hasGlobalPeriodicity_iff_pow_eq_one isHRefinedPartitionSeq_bitwiseNot m).trans
    bitwiseNotHomeomorph_pow_eq_one_iff

theorem hasGlobalPeriodicity_bitwiseNot_two :
    HasGlobalPeriodicity bitwiseNotHomeomorph twoSidedPartition 2 :=
  hasGlobalPeriodicity_bitwiseNot_iff.mpr even_two

theorem not_hasGlobalPeriodicity_bitwiseNot_one :
    ¬ HasGlobalPeriodicity bitwiseNotHomeomorph twoSidedPartition 1 := by
  rw [hasGlobalPeriodicity_bitwiseNot_iff]
  exact Nat.not_even_one

end BitwiseNot

end Papers.arxiv_2603_14540
