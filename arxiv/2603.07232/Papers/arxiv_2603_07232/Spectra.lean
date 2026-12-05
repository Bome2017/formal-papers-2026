/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Pirzada, Ummer Mushtaq, Leonardo de
   Lima, "On distance integral and distance Laplacian integral graphs", arXiv:2603.07232,
   https://arxiv.org/abs/2603.07232. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2603_07232/README.md.
-/

public import PaperLib.Combinatorics.DistanceSpectrum.NormalizedLaplacian
public import PaperLib.Combinatorics.SpectralGraph.CanonicalGraphSpectra
public import PaperLib.Combinatorics.WeightedSpectrum.Equitable
public import PaperLib.LinearAlgebra.Matrix.EquitablePartition
public import Papers.arxiv_2603_07232.Graphs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Spectral Factorizations and Preliminary Lemmas for `arXiv:2603.07232`

This module formalizes the spectral preliminaries and exact distance characteristic polynomial
factorizations for generalized wheel graphs and extended generalized wheel graphs from
`arXiv:2603.07232` (*On distance integral and distance Laplacian integral graphs* by S. Pirzada,
Ummer Mushtaq, and Leonardo de Lima):

- **Preliminary lemmas**:
  - Repaired `C_n` adjacency characteristic polynomial and root characterization
    (`charpoly_adjMatrix_cycleGraph`, `roots_charpoly_adjMatrix_cycleGraph`), including the `k = 0`
    eigenvalue `2` omitted in source `\ref{l1}`.
  - Equitable partition eigenvalue containment (`equitable_isRoot_charpoly`,
    `equitable_fromSigmaBlocks_isRoot_charpoly`, delegating to
    `Matrix.IsEquitablePartition.isRoot_charpoly` under the surjectivity hypothesis of `\ref{l2}`).
  - Shifted block-equitable spectrum factorization (`shiftedBlockEquitable_charpoly`,
    `shiftedBlockEquitable_roots`, delegating to `Matrix.charpoly_shiftedBlockEquitableMatrix` and
    `Matrix.roots_charpoly_shiftedBlockEquitableMatrix` under `\ref{l3}`).
  - Trigonometric integrality criteria: for `n \ge 3`, `2 * \cos(2 k \pi / n) \in \mathbb{Z}` for
    all `k` (or for `1 \le k < n`) if and only if `n \in \{3, 4, 6\}`
    (`forall_two_mul_cos_isInt_iff`, `forall_Ico_two_mul_cos_isInt_iff`).
- **Structural block-spectral helpers**:
  - Block-equitable-plus-cycle factorization (`charpoly_fromBlocks_shiftedBlockEquitable_cycle`),
    symmetric-block and `2 × 2` reductions (`charpoly_fromBlocks_symm_eq`, `charpoly_fin_two_eq`),
    index equivalences (`sigmaUnitEquiv`, `sigmaFinTwoEquiv`, `finTwoEquivUnitSum`), quadratic root
    characterization (`isRoot_quadratic_iff`), and integer-root parity
    (`even_add_abs_and_sub_abs_of_sq_sub_eq_four_mul`).
- **Exact distance characteristic polynomials and integrality criteria**:
  - `W_{m,n}` distance matrix `D(W_{m,n})` (`charpoly_distanceMatrix_generalizedWheelGraph`,
    `hasIntegralSpectrum_distanceMatrix_generalizedWheelGraph_iff`, corresponding to `\ref{l4}`).
  - `EGW(a, m, n)` distance matrix `D(EGW(a, m, n))`
    (`charpoly_distanceMatrix_extendedGeneralizedWheelGraph`,
    `hasIntegralSpectrum_distanceMatrix_extendedGeneralizedWheelGraph_iff`, `\ref{l5}`).

## Source correspondence

Corresponds to Lemmas `\ref{l1}`, `\ref{l2}`, `\ref{l3}`, `\ref{l4}`, and `\ref{l5}` of
`main_after_referee.tex`.
-/

@[expose] public section

open scoped Polynomial Matrix

namespace Papers.arxiv_2603_07232

/-! ### 1. Trigonometric Integrality and Preliminary Lemmas -/

section TrigAndPrelim

/-- Cosine value at `2 * k * π / n` satisfies `2 * cos(2 * k * π / n) ∈ ℤ` for all `k : ℕ`
(with `3 ≤ n`) if and only if `n ∈ ({3, 4, 6} : Finset ℕ)`. -/
theorem forall_two_mul_cos_isInt_iff {n : ℕ} (hn : 3 ≤ n) :
    (∀ k : ℕ, ∃ z : ℤ, 2 * Real.cos (2 * Real.pi * (k : ℝ) / (n : ℝ)) = (z : ℝ)) ↔
      n = 3 ∨ n = 4 ∨ n = 6 := by
  constructor
  · intro h
    obtain ⟨z, hz⟩ := h 1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hθ_pos : 0 < 2 * Real.pi * ((1 : ℕ) : ℝ) / (n : ℝ) := by positivity
    have hθ_le : 2 * Real.pi * ((1 : ℕ) : ℝ) / (n : ℝ) ≤ 2 * Real.pi / 3 := by
      simp only [Nat.cast_one, mul_one]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hn3
    have hθ_lt_pi : 2 * Real.pi * ((1 : ℕ) : ℝ) / (n : ℝ) < Real.pi := by
      linarith [Real.pi_pos]
    have hcos_lt : Real.cos (2 * Real.pi * ((1 : ℕ) : ℝ) / (n : ℝ)) < 1 := by
      rw [← Real.cos_zero]
      exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
        ⟨hθ_pos.le, hθ_lt_pi.le⟩ hθ_pos
    have hcos_ge : (-1 / 2 : ℝ) ≤ Real.cos (2 * Real.pi * ((1 : ℕ) : ℝ) / (n : ℝ)) := by
      have h23 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
        rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
          Real.cos_pi_div_three]
        ring
      rw [← h23]
      exact Real.strictAntiOn_cos.antitoneOn ⟨hθ_pos.le, hθ_lt_pi.le⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ hθ_le
    have hz_ge : (-1 : ℤ) ≤ z := by
      have : ((-1 : ℤ) : ℝ) ≤ (z : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have hz_lt : z < 2 := by
      have : (z : ℝ) < ((2 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have hz_cases : z = -1 ∨ z = 0 ∨ z = 1 := by omega
    rcases hz_cases with rfl | rfl | rfl
    · left
      have hcos_eq : Real.cos (2 * Real.pi / (n : ℝ)) = Real.cos (2 * Real.pi / 3) := by
        have h23 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
          rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
            Real.cos_pi_div_three]
          ring
        have h1 : 2 * Real.pi * ((1 : ℕ) : ℝ) / (n : ℝ) = 2 * Real.pi / (n : ℝ) := by simp
        rw [h1] at hz
        linarith
      have hinj := Real.strictAntiOn_cos.injOn
        ⟨by positivity, by linarith [hθ_lt_pi, show 2 * Real.pi * ((1 : ℕ) : ℝ) / (n : ℝ) =
          2 * Real.pi / (n : ℝ) by simp]⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ hcos_eq
      have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      have hn_eq : (n : ℝ) = 3 := by
        have := congrArg (fun x ↦ x / (2 * Real.pi)) hinj
        simp only [div_div_cancel_left₀ hpi_ne] at this
        have hinv := congrArg Inv.inv this
        simpa using hinv
      exact_mod_cast hn_eq
    · right; left
      have hcos_eq : Real.cos (2 * Real.pi / (n : ℝ)) = Real.cos (Real.pi / 2) := by
        rw [Real.cos_pi_div_two]
        have h1 : 2 * Real.pi * ((1 : ℕ) : ℝ) / (n : ℝ) = 2 * Real.pi / (n : ℝ) := by simp
        rw [h1] at hz
        linarith
      have hinj := Real.strictAntiOn_cos.injOn
        ⟨by positivity, by linarith [hθ_lt_pi, show 2 * Real.pi * ((1 : ℕ) : ℝ) / (n : ℝ) =
          2 * Real.pi / (n : ℝ) by simp]⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ hcos_eq
      have hn_eq : (n : ℝ) = 4 := by
        have hmul := congrArg (fun x ↦ x * (2 * (n : ℝ))) hinj
        have hA : 2 * Real.pi / (n : ℝ) * (2 * (n : ℝ)) = 4 * Real.pi := by
          field_simp [hn_pos.ne']
          norm_num
        have hB : Real.pi / 2 * (2 * (n : ℝ)) = Real.pi * (n : ℝ) := by ring
        have hpi : Real.pi * (n : ℝ) = Real.pi * 4 := by linarith
        exact mul_left_cancel₀ Real.pi_ne_zero hpi
      exact_mod_cast hn_eq
    · right; right
      have hcos_eq : Real.cos (2 * Real.pi / (n : ℝ)) = Real.cos (Real.pi / 3) := by
        rw [Real.cos_pi_div_three]
        have h1 : 2 * Real.pi * ((1 : ℕ) : ℝ) / (n : ℝ) = 2 * Real.pi / (n : ℝ) := by simp
        rw [h1] at hz
        linarith
      have hinj := Real.strictAntiOn_cos.injOn
        ⟨by positivity, by linarith [hθ_lt_pi, show 2 * Real.pi * ((1 : ℕ) : ℝ) / (n : ℝ) =
          2 * Real.pi / (n : ℝ) by simp]⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ hcos_eq
      have hn_eq : (n : ℝ) = 6 := by
        have hmul := congrArg (fun x ↦ x * (3 * (n : ℝ))) hinj
        have hA : 2 * Real.pi / (n : ℝ) * (3 * (n : ℝ)) = 6 * Real.pi := by
          field_simp [hn_pos.ne']
          norm_num
        have hB : Real.pi / 3 * (3 * (n : ℝ)) = Real.pi * (n : ℝ) := by ring
        have hpi : Real.pi * (n : ℝ) = Real.pi * 6 := by linarith
        exact mul_left_cancel₀ Real.pi_ne_zero hpi
      exact_mod_cast hn_eq
  · rintro (rfl | rfl | rfl) k
    · have hk3 : k = 3 * (k / 3) + k % 3 := (Nat.div_add_mod k 3).symm
      have hmod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
      have harg : 2 * Real.pi * (k : ℝ) / ((3 : ℕ) : ℝ) =
          2 * Real.pi * ((k % 3 : ℕ) : ℝ) / 3 + ((k / 3 : ℕ) : ℝ) * (2 * Real.pi) := by
        conv_lhs => rw [hk3]
        push_cast; ring
      rw [harg, Real.cos_add_nat_mul_two_pi]
      rcases hmod with h | h | h <;> rw [h]
      · exact ⟨2, by simp⟩
      · refine ⟨-1, ?_⟩
        rw [show (2 : ℝ) * Real.pi * ((1 : ℕ) : ℝ) / 3 = Real.pi - Real.pi / 3 by push_cast; ring,
          Real.cos_pi_sub, Real.cos_pi_div_three]
        norm_num
      · refine ⟨-1, ?_⟩
        rw [show (2 : ℝ) * Real.pi * ((2 : ℕ) : ℝ) / 3 = Real.pi / 3 + Real.pi by push_cast; ring,
          Real.cos_add_pi, Real.cos_pi_div_three]
        norm_num
    · have hk4 : k = 4 * (k / 4) + k % 4 := (Nat.div_add_mod k 4).symm
      have hmod : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
      have harg : 2 * Real.pi * (k : ℝ) / ((4 : ℕ) : ℝ) =
          2 * Real.pi * ((k % 4 : ℕ) : ℝ) / 4 + ((k / 4 : ℕ) : ℝ) * (2 * Real.pi) := by
        conv_lhs => rw [hk4]
        push_cast; ring
      rw [harg, Real.cos_add_nat_mul_two_pi]
      rcases hmod with h | h | h | h <;> rw [h]
      · exact ⟨2, by simp⟩
      · refine ⟨0, ?_⟩
        rw [show (2 : ℝ) * Real.pi * ((1 : ℕ) : ℝ) / 4 = Real.pi / 2 by push_cast; ring,
          Real.cos_pi_div_two]
        norm_num
      · refine ⟨-2, ?_⟩
        rw [show (2 : ℝ) * Real.pi * ((2 : ℕ) : ℝ) / 4 = Real.pi by push_cast; ring,
          Real.cos_pi]
        norm_num
      · refine ⟨0, ?_⟩
        rw [show (2 : ℝ) * Real.pi * ((3 : ℕ) : ℝ) / 4 = Real.pi / 2 + Real.pi by push_cast; ring,
          Real.cos_add_pi, Real.cos_pi_div_two]
        norm_num
    · have hk6 : k = 6 * (k / 6) + k % 6 := (Nat.div_add_mod k 6).symm
      have hmod : k % 6 = 0 ∨ k % 6 = 1 ∨ k % 6 = 2 ∨ k % 6 = 3 ∨ k % 6 = 4 ∨ k % 6 = 5 := by
        omega
      have harg : 2 * Real.pi * (k : ℝ) / ((6 : ℕ) : ℝ) =
          2 * Real.pi * ((k % 6 : ℕ) : ℝ) / 6 + ((k / 6 : ℕ) : ℝ) * (2 * Real.pi) := by
        conv_lhs => rw [hk6]
        push_cast; ring
      rw [harg, Real.cos_add_nat_mul_two_pi]
      rcases hmod with h | h | h | h | h | h <;> rw [h]
      · exact ⟨2, by simp⟩
      · refine ⟨1, ?_⟩
        rw [show (2 : ℝ) * Real.pi * ((1 : ℕ) : ℝ) / 6 = Real.pi / 3 by push_cast; ring,
          Real.cos_pi_div_three]
        norm_num
      · refine ⟨-1, ?_⟩
        rw [show (2 : ℝ) * Real.pi * ((2 : ℕ) : ℝ) / 6 = Real.pi - Real.pi / 3 by push_cast; ring,
          Real.cos_pi_sub, Real.cos_pi_div_three]
        norm_num
      · refine ⟨-2, ?_⟩
        rw [show (2 : ℝ) * Real.pi * ((3 : ℕ) : ℝ) / 6 = Real.pi by push_cast; ring,
          Real.cos_pi]
        norm_num
      · refine ⟨-1, ?_⟩
        rw [show (2 : ℝ) * Real.pi * ((4 : ℕ) : ℝ) / 6 = Real.pi / 3 + Real.pi by push_cast; ring,
          Real.cos_add_pi, Real.cos_pi_div_three]
        norm_num
      · refine ⟨1, ?_⟩
        rw [show (2 : ℝ) * Real.pi * ((5 : ℕ) : ℝ) / 6 = 2 * Real.pi - Real.pi / 3 by
            push_cast; ring,
          Real.cos_two_pi_sub, Real.cos_pi_div_three]
        norm_num

/-- Weakened interior-index version of `forall_two_mul_cos_isInt_iff`: integrality of
`2 * cos(2 * k * π / n)` for `1 ≤ k ≤ n - 1` (`3 ≤ n`) is equivalent to `n ∈ {3, 4, 6}`. -/
theorem forall_Ico_two_mul_cos_isInt_iff {n : ℕ} (hn : 3 ≤ n) :
    (∀ k : ℕ, 1 ≤ k → k < n →
      ∃ z : ℤ, 2 * Real.cos (2 * Real.pi * (k : ℝ) / (n : ℝ)) = (z : ℝ)) ↔
      n = 3 ∨ n = 4 ∨ n = 6 := by
  constructor
  · intro h
    refine (forall_two_mul_cos_isInt_iff hn).mp fun k ↦ ?_
    have hn_pos : 0 < n := by omega
    have hk_mod : k = n * (k / n) + k % n := (Nat.div_add_mod k n).symm
    have harg : 2 * Real.pi * (k : ℝ) / (n : ℝ) =
        2 * Real.pi * ((k % n : ℕ) : ℝ) / (n : ℝ) + ((k / n : ℕ) : ℝ) * (2 * Real.pi) := by
      conv_lhs => rw [hk_mod]
      push_cast
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
      field_simp [hn_ne]
      ring
    rw [harg, Real.cos_add_nat_mul_two_pi]
    by_cases hk0 : k % n = 0
    · exact ⟨2, by simp [hk0]⟩
    · exact h (k % n) (Nat.pos_of_ne_zero hk0) (Nat.mod_lt k hn_pos)
  · intro hn' k _ _
    exact (forall_two_mul_cos_isInt_iff hn).mpr hn' k

private lemma cos_two_pi_cycleFourierFreq {n : ℕ} (hn : 3 ≤ n) (k : Fin n) :
    Real.cos (2 * Real.pi * ((SimpleGraph.cycleFourierFreq n k : ℕ) : ℝ) / (n : ℝ)) =
      Real.cos (2 * Real.pi * (k.val : ℝ) / (n : ℝ)) := by
  rw [SimpleGraph.cycleFourierFreq_apply]
  split_ifs with hk
  · rfl
  · have hklt : k.val ≤ n := k.isLt.le
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have harg : 2 * Real.pi * ((n - k.val : ℕ) : ℝ) / (n : ℝ) =
        2 * Real.pi - 2 * Real.pi * (k.val : ℝ) / (n : ℝ) := by
      rw [Nat.cast_sub hklt]
      field_simp [hn_ne]
    rw [harg, Real.cos_two_pi_sub]

/-- Preliminary Lemma 1 (repaired `\ref{l1}`): full adjacency characteristic polynomial of
`SimpleGraph.cycleGraph n` (`3 ≤ n`), including the `k = 0` eigenvalue `2` omitted in the source
statement. -/
theorem charpoly_adjMatrix_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    ((SimpleGraph.cycleGraph n).adjMatrix ℝ).charpoly =
      ∏ k : Fin n,
        (Polynomial.X - Polynomial.C (2 * Real.cos (2 * Real.pi * (k.val : ℝ) / (n : ℝ)))) := by
  let e := (WithLp.linearEquiv 2 ℝ (Fin n → ℝ))
  let b : Module.Basis (Fin n) ℝ (Fin n → ℝ) := (SimpleGraph.cycleFourierBasis n).toBasis.map e
  let A : Matrix (Fin n) (Fin n) ℝ := (SimpleGraph.cycleGraph n).adjMatrix ℝ
  let μ : Fin n → ℝ := fun k ↦ 2 * Real.cos (2 * Real.pi * (k.val : ℝ) / (n : ℝ))
  have hb_eig : ∀ k : Fin n, A.mulVecLin (b k) = μ k • b k := by
    intro k
    have hvec := SimpleGraph.adjMatrix_mulVec_cycleFourierVec hn k
    have hb_eq : b k = ⇑(SimpleGraph.cycleFourierBasis n k) := rfl
    have hscale :
        A *ᵥ ⇑(SimpleGraph.cycleFourierBasis n k) =
          μ k • ⇑(SimpleGraph.cycleFourierBasis n k) := by
      rw [SimpleGraph.cycleFourierBasis_apply]
      change A *ᵥ ((_ : ℝ) • ⇑(SimpleGraph.cycleFourierVec n k)) =
        μ k • ((_ : ℝ) • ⇑(SimpleGraph.cycleFourierVec n k))
      rw [Matrix.mulVec_smul, hvec, cos_two_pi_cycleFourierFreq hn k, smul_comm]
    simpa [hb_eq, Matrix.mulVecLin_apply] using hscale
  have hmat : LinearMap.toMatrix b b A.mulVecLin = Matrix.diagonal μ := by
    ext i j
    rw [LinearMap.toMatrix_apply, hb_eig j, map_smul, Finsupp.smul_apply, smul_eq_mul,
      b.repr_self, Finsupp.single_apply, Matrix.diagonal_apply]
    by_cases hij : j = i
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  rw [← Matrix.charpoly_mulVecLin A, ← LinearMap.charpoly_toMatrix A.mulVecLin b, hmat,
    Matrix.charpoly_diagonal]

/-- Exact root multiset of the adjacency matrix of `SimpleGraph.cycleGraph n` (`3 ≤ n`). -/
theorem roots_charpoly_adjMatrix_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    ((SimpleGraph.cycleGraph n).adjMatrix ℝ).charpoly.roots =
      Finset.univ.val.map fun k : Fin n ↦
        2 * Real.cos (2 * Real.pi * (k.val : ℝ) / (n : ℝ)) := by
  have hne :
      (∏ k : Fin n,
        (Polynomial.X - Polynomial.C (2 * Real.cos (2 * Real.pi * (k.val : ℝ) / (n : ℝ))))) ≠
      0 :=
    (Polynomial.monic_prod_of_monic Finset.univ _
      fun _ _ ↦ Polynomial.monic_X_sub_C _).ne_zero
  rw [charpoly_adjMatrix_cycleGraph hn, Polynomial.roots_prod _ Finset.univ hne]
  simp_rw [Polynomial.roots_X_sub_C]
  rw [Multiset.bind_singleton]

/-- Preliminary Lemma 2 (`\ref{l2}`, equitable partition version): every eigenvalue of an equitable
quotient matrix under a surjective partition `π : n → k` is an eigenvalue of `A`. -/
theorem equitable_isRoot_charpoly {n k K : Type*} [Fintype n] [DecidableEq n]
    [Fintype k] [DecidableEq k] [Field K] {π : n → k} (hπ : Function.Surjective π)
    {M : Matrix k k K} {A : Matrix n n K} (h : Matrix.IsEquitablePartition π M A)
    {μ : K} (hμ : M.charpoly.IsRoot μ) : A.charpoly.IsRoot μ :=
  h.isRoot_charpoly hπ hμ

/-- Preliminary Lemma 2 (`\ref{l2}`, block-matrix version): for a block matrix assembled from
nonempty blocks `B i j` with constant row sums `M i j`, every eigenvalue of `M` is an eigenvalue
of `Matrix.fromSigmaBlocks B`. -/
theorem equitable_fromSigmaBlocks_isRoot_charpoly {k K : Type*} {β : k → Type*}
    [Fintype k] [DecidableEq k] [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
    [∀ i, Nonempty (β i)] [Field K]
    {B : ∀ i j : k, Matrix (β i) (β j) K} {M : Matrix k k K}
    (hrow : ∀ (i : k) (x : β i) (j : k), ∑ y : β j, B i j x y = M i j)
    {μ : K} (hμ : M.charpoly.IsRoot μ) :
    (Matrix.fromSigmaBlocks B).charpoly.IsRoot μ :=
  (Matrix.isEquitablePartition_fromSigmaBlocks hrow).isRoot_charpoly
    (fun i ↦ ⟨⟨i, Classical.arbitrary (β i)⟩, rfl⟩) hμ

/-- Preliminary Lemma 3 (`\ref{l3}`, characteristic polynomial form): for a shifted
block-equitable matrix whose `(i, j)`-block is `s i j • J` (`i ≠ j`) and whose `(i, i)`-block is
`s i i • J + pDiag i • I` (with `1 ≤ n i`), the characteristic polynomial factors into the
quotient matrix `Q` (`Q i j = n j * s i j` for `i ≠ j`, `Q i i = n i * s i i + pDiag i`) times
`∏ i, (X - C (pDiag i)) ^ (n i - 1)`. -/
theorem shiftedBlockEquitable_charpoly {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ι → ℕ) (hn : ∀ i, 1 ≤ n i) (s : Matrix ι ι ℝ) (pDiag : ι → ℝ) :
    (Matrix.shiftedBlockEquitableMatrix n (fun i ↦ s i i + pDiag i) (fun i ↦ s i i) s).charpoly =
      (Matrix.of fun i j : ι ↦
          if i = j then (n i : ℝ) * s i i + pDiag i else (n j : ℝ) * s i j).charpoly *
        ∏ i : ι, (Polynomial.X - Polynomial.C (pDiag i)) ^ (n i - 1) := by
  have hQ :
      Matrix.shiftedBlockEquitableQuotient n (fun i ↦ s i i + pDiag i) (fun i ↦ s i i) s =
        Matrix.of fun i j : ι ↦
          if i = j then (n i : ℝ) * s i i + pDiag i else (n j : ℝ) * s i j := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.shiftedBlockEquitableQuotient_apply, ↓reduceIte, Matrix.of_apply]
      rw [Nat.cast_sub (hn i), Nat.cast_one]
      ring
    · simp [hij]
  rw [Matrix.charpoly_shiftedBlockEquitableMatrix n hn, hQ]
  refine congrArg (_ * ·) (Finset.prod_congr rfl fun i _ ↦ ?_)
  simp [add_sub_cancel_left]

/-- Preliminary Lemma 3 (`\ref{l3}`, root-multiset form): exact spectrum with multiplicities for
the shifted block-equitable matrix of `\ref{l3}`. -/
theorem shiftedBlockEquitable_roots {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ι → ℕ) (hn : ∀ i, 1 ≤ n i) (s : Matrix ι ι ℝ) (pDiag : ι → ℝ) :
    (Matrix.shiftedBlockEquitableMatrix n
        (fun i ↦ s i i + pDiag i) (fun i ↦ s i i) s).charpoly.roots =
      (Matrix.of fun i j : ι ↦
          if i = j then (n i : ℝ) * s i i + pDiag i else (n j : ℝ) * s i j).charpoly.roots +
        ∑ i : ι, Multiset.replicate (n i - 1) (pDiag i) := by
  have h :=
    Matrix.roots_charpoly_shiftedBlockEquitableMatrix n hn (fun i ↦ s i i + pDiag i)
      (fun i ↦ s i i) s
  have hQ :
      Matrix.shiftedBlockEquitableQuotient n (fun i ↦ s i i + pDiag i) (fun i ↦ s i i) s =
        Matrix.of fun i j : ι ↦
          if i = j then (n i : ℝ) * s i i + pDiag i else (n j : ℝ) * s i j := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.shiftedBlockEquitableQuotient_apply, ↓reduceIte, Matrix.of_apply]
      rw [Nat.cast_sub (hn i), Nat.cast_one]
      ring
    · simp [hij]
  rw [hQ] at h
  simpa only [add_sub_cancel_left] using h

end TrigAndPrelim

/-! ### 2. Structural Characteristic Polynomial Reductions -/

section CharpolyHelpers

private lemma charpoly_fin_two (A : Matrix (Fin 2) (Fin 2) ℝ) :
    A.charpoly =
      Polynomial.X ^ 2 - Polynomial.C (A 0 0 + A 1 1) * Polynomial.X +
        Polynomial.C (A 0 0 * A 1 1 - A 0 1 * A 1 0) := by
  rw [Matrix.charpoly, Matrix.det_fin_two]
  simp only [Matrix.charmatrix_apply_eq,
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 2) ≠ 1),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 2) ≠ 0)]
  simp only [map_add, map_sub, map_mul]
  ring

private lemma charpoly_fromBlocks_symm {α : Type*} [Fintype α] [DecidableEq α]
    (A B : Matrix α α ℝ) :
    (Matrix.fromBlocks A B B A).charpoly = (A + B).charpoly * (A - B).charpoly := by
  let P : ((α ⊕ α) → ℝ) ≃ₗ[ℝ] (α → ℝ) × (α → ℝ) :=
    { toFun := fun x ↦ (fun i ↦ x (.inl i) + x (.inr i), fun i ↦ x (.inl i) - x (.inr i))
      invFun := fun y ↦ Sum.elim (fun i ↦ (y.1 i + y.2 i) / 2) (fun i ↦ (y.1 i - y.2 i) / 2)
      map_add' := fun x₁ x₂ ↦ by ext i <;> simp <;> ring
      map_smul' := fun r x ↦ by ext i <;> simp <;> ring
      left_inv := fun x ↦ by
        ext u
        rcases u with i | i <;> simp
      right_inv := fun y ↦ by
        ext i <;> simp <;> ring }
  have hconj :
      P.conj (Matrix.fromBlocks A B B A).mulVecLin =
        (A + B).mulVecLin.prodMap (A - B).mulVecLin := by
    apply LinearMap.ext
    intro y
    have hPsymm : ⇑P.symm y =
        Sum.elim (fun i ↦ (y.1 i + y.2 i) / 2) (fun i ↦ (y.1 i - y.2 i) / 2) := rfl
    ext i
    · simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        Matrix.mulVecLin_apply, LinearMap.prodMap_apply, Matrix.add_mulVec, Pi.add_apply]
      change (Matrix.fromBlocks A B B A *ᵥ ⇑P.symm y) (.inl i) +
          (Matrix.fromBlocks A B B A *ᵥ ⇑P.symm y) (.inr i) =
        (A *ᵥ y.1) i + (B *ᵥ y.1) i
      rw [hPsymm]
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Sum.elim_inl, Sum.elim_inr, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    · simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        Matrix.mulVecLin_apply, LinearMap.prodMap_apply, Matrix.sub_mulVec, Pi.sub_apply]
      change (Matrix.fromBlocks A B B A *ᵥ ⇑P.symm y) (.inl i) -
          (Matrix.fromBlocks A B B A *ᵥ ⇑P.symm y) (.inr i) =
        (A *ᵥ y.2) i - (B *ᵥ y.2) i
      rw [hPsymm]
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Sum.elim_inl, Sum.elim_inr]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
  rw [← Matrix.charpoly_mulVecLin (Matrix.fromBlocks A B B A),
    ← LinearMap.charpoly_eq_of_conj P, hconj, LinearMap.charpoly_prodMap,
    Matrix.charpoly_mulVecLin, Matrix.charpoly_mulVecLin]

private def cycleZeroSumSubspace (n : ℕ) : Submodule ℝ (Fin n → ℝ) where
  carrier := {v | ∑ u : Fin n, v u = 0}
  add_mem' {a b} ha hb := by
    change ∑ u : Fin n, a u = 0 at ha
    change ∑ u : Fin n, b u = 0 at hb
    change ∑ u : Fin n, (a u + b u) = 0
    rw [Finset.sum_add_distrib, ha, hb, add_zero]
  zero_mem' := by simp
  smul_mem' r a ha := by
    change ∑ u : Fin n, a u = 0 at ha
    change ∑ u : Fin n, r * a u = 0
    rw [← Finset.mul_sum, ha, mul_zero]

private lemma mem_cycleZeroSumSubspace_iff (n : ℕ) (v : Fin n → ℝ) :
    v ∈ cycleZeroSumSubspace n ↔ ∑ u : Fin n, v u = 0 := Iff.rfl

private def cycleConstSubspace (n : ℕ) : Submodule ℝ (Fin n → ℝ) where
  carrier := {v | ∀ u u' : Fin n, v u = v u'}
  add_mem' hx hy u u' := by simp [hx u u', hy u u']
  zero_mem' _ _ := rfl
  smul_mem' r x hx u u' := by simp [hx u u']

private lemma sum_cycleFourierBasis_ne_zero {n : ℕ} (hn : 1 ≤ n) {k : Fin n} (hk : k.val ≠ 0) :
    ∑ u : Fin n, (SimpleGraph.cycleFourierBasis n k) u = 0 := by
  let k₀ : Fin n := ⟨0, hn⟩
  have hk0_ne : k₀ ≠ k := fun h ↦ hk (congrArg Fin.val h).symm
  have hinner :
      inner ℝ (SimpleGraph.cycleFourierBasis n k₀) (SimpleGraph.cycleFourierBasis n k) = 0 := by
    rw [(SimpleGraph.cycleFourierBasis n).orthonormal.2 hk0_ne]
  have hbasis0 :
      ∀ u : Fin n, (SimpleGraph.cycleFourierBasis n k₀) u = 1 / Real.sqrt (n : ℝ) := fun u ↦ by
    rw [SimpleGraph.cycleFourierBasis_apply]
    have h0 : k₀.val = 0 := rfl
    simp [h0, SimpleGraph.cycleFourierVec_apply]
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at hinner
  have hsum_eq :
      ∑ u : Fin n, (SimpleGraph.cycleFourierBasis n k) u * (1 / Real.sqrt (n : ℝ)) = 0 := by
    rw [← hinner]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [star_trivial, hbasis0 u]
  rw [← Finset.sum_mul] at hsum_eq
  have hne : (1 / Real.sqrt (n : ℝ)) ≠ 0 := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    positivity
  exact (mul_eq_zero.mp hsum_eq).resolve_right hne

private noncomputable def cycleZeroSumEquiv {n : ℕ} (hn : 3 ≤ n) :
    ({k : Fin n // k.val ≠ 0} → ℝ) ≃ₗ[ℝ] cycleZeroSumSubspace n where
  toFun c :=
    ⟨∑ k : {k : Fin n // k.val ≠ 0}, c k • ⇑(SimpleGraph.cycleFourierBasis n k.1), by
      rw [mem_cycleZeroSumSubspace_iff]
      simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [← Finset.mul_sum, sum_cycleFourierBasis_ne_zero (by omega) k.2, mul_zero]⟩
  invFun v k := (SimpleGraph.cycleFourierBasis n).repr (WithLp.toLp 2 v.1) k.1
  map_add' c₁ c₂ := by
    apply Subtype.ext
    simp [add_smul, Finset.sum_add_distrib]
  map_smul' r c := by
    apply Subtype.ext
    simp [smul_smul, Finset.smul_sum, mul_comm]
  left_inv c := by
    ext k
    have hcoe :
        WithLp.toLp 2
            (∑ j : {j : Fin n // j.val ≠ 0}, c j • ⇑(SimpleGraph.cycleFourierBasis n j.1)) =
          ∑ j : {j : Fin n // j.val ≠ 0}, c j • SimpleGraph.cycleFourierBasis n j.1 := by
      apply WithLp.ofLp_injective 2
      ext u
      rw [WithLp.ofLp_toLp, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_apply]
      rfl
    dsimp
    rw [hcoe, map_sum, WithLp.ofLp_sum]
    simp only [map_smul, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      (SimpleGraph.cycleFourierBasis n).repr_self]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk
      have hjne : j.1 ≠ k.1 := fun h ↦ hjk (Subtype.ext h)
      simp [hjne.symm]
    · intro hkmem
      exact absurd (Finset.mem_univ k) hkmem
  right_inv v := by
    apply Subtype.ext
    have h0_lt : 0 < n := by omega
    have hv_sum :
        (SimpleGraph.cycleFourierBasis n).repr (WithLp.toLp 2 v.1) ⟨0, h0_lt⟩ = 0 := by
      rw [(SimpleGraph.cycleFourierBasis n).repr_apply_apply]
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      have h0 : ∀ u : Fin n,
          (SimpleGraph.cycleFourierBasis n ⟨0, h0_lt⟩) u = 1 / Real.sqrt (n : ℝ) := fun u ↦ by
        rw [SimpleGraph.cycleFourierBasis_apply]
        simp
      simp only [star_trivial, h0]
      rw [← Finset.sum_mul, show ∑ u : Fin n, v.1 u = 0 from v.2, zero_mul]
    have hrepr := (SimpleGraph.cycleFourierBasis n).sum_repr' (WithLp.toLp 2 v.1)
    have hfun :
        (∑ k : Fin n,
            ((SimpleGraph.cycleFourierBasis n).repr (WithLp.toLp 2 v.1) k) •
              ⇑(SimpleGraph.cycleFourierBasis n k)) = v.1 := by
      ext u
      have hu := congrFun (congrArg WithLp.ofLp hrepr) u
      simp_rw [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        (SimpleGraph.cycleFourierBasis n).repr_apply_apply] at hu ⊢
      exact hu
    rw [← hfun, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, h0_lt⟩ : Fin n)),
      hv_sum, zero_smul, zero_add]
    change (∑ k : {k : Fin n // k.val ≠ 0},
        ((SimpleGraph.cycleFourierBasis n).repr (WithLp.toLp 2 v.1) k.1) •
          ⇑(SimpleGraph.cycleFourierBasis n k.1)) = _
    refine Finset.sum_bij (fun k _ ↦ k.1)
      (fun k _ ↦ Finset.mem_erase.mpr
        ⟨fun h ↦ k.2 (congrArg Fin.val h), Finset.mem_univ k.1⟩)
      (fun k₁ _ k₂ _ h ↦ Subtype.ext h)
      (fun k hk ↦ ⟨⟨k, fun h0 ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h0)⟩,
        Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)

private lemma cycleZeroSumEquiv_apply {n : ℕ} (hn : 3 ≤ n)
    (c : {k : Fin n // k.val ≠ 0} → ℝ) (u : Fin n) :
    (cycleZeroSumEquiv hn c : Fin n → ℝ) u =
      ∑ k : {k : Fin n // k.val ≠ 0}, c k * (SimpleGraph.cycleFourierBasis n k.1) u := by
  change (∑ k : {k : Fin n // k.val ≠ 0}, c k • ⇑(SimpleGraph.cycleFourierBasis n k.1)) u = _
  simp [Finset.sum_apply]

private lemma prod_subtype_ne_zero_eq_Ico {n : ℕ} (f : ℕ → ℝ[X]) :
    (∏ k : {k : Fin n // k.val ≠ 0}, f k.1.val) = ∏ k ∈ Finset.Ico 1 n, f k := by
  refine Finset.prod_bij (fun k _ ↦ k.1.val)
    (fun k _ ↦ Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero k.2, k.1.isLt⟩)
    (fun k₁ _ k₂ _ h ↦ Subtype.ext (Fin.ext h))
    (fun k hk ↦ ⟨⟨⟨k, (Finset.mem_Ico.mp hk).2⟩,
      Nat.pos_iff_ne_zero.mp (Finset.mem_Ico.mp hk).1⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

private theorem charpoly_blockEquitableWithCycle {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℕ) (hp : ∀ i, 1 ≤ p i) {n : ℕ} (hn : 3 ≤ n)
    (d c : ι → ℝ) (b : Matrix ι ι ℝ) (r l : ι → ℝ) (α β γ : ℝ) :
    (Matrix.fromBlocks
      (Matrix.shiftedBlockEquitableMatrix p d c b)
      (Matrix.of fun u (_ : Fin n) ↦ r u.1)
      (Matrix.of fun (_ : Fin n) v ↦ l v.1)
      (α • (1 : Matrix (Fin n) (Fin n) ℝ) + β • (Matrix.of fun _ _ ↦ 1) +
        γ • (SimpleGraph.cycleGraph n).adjMatrix ℝ)).charpoly =
      (Matrix.fromBlocks
        (Matrix.shiftedBlockEquitableQuotient p d c b)
        (Matrix.of fun i (_ : Unit) ↦ (n : ℝ) * r i)
        (Matrix.of fun (_ : Unit) j ↦ (p j : ℝ) * l j)
        (Matrix.of fun (_ _ : Unit) ↦ α + (n : ℝ) * β + 2 * γ)).charpoly *
        (∏ i : ι, (Polynomial.X - Polynomial.C (d i - c i)) ^ (p i - 1)) *
        ∏ k ∈ Finset.Ico 1 n,
          (Polynomial.X -
            Polynomial.C (α + γ * (2 * Real.cos (2 * Real.pi * (k : ℝ) / (n : ℝ))))) := by
  let A₁₁ := Matrix.shiftedBlockEquitableMatrix p d c b
  let A₁₂ : Matrix (Σ i : ι, Fin (p i)) (Fin n) ℝ := Matrix.of fun u _ ↦ r u.1
  let A₂₁ : Matrix (Fin n) (Σ i : ι, Fin (p i)) ℝ := Matrix.of fun _ v ↦ l v.1
  let A₂₂ : Matrix (Fin n) (Fin n) ℝ :=
    α • (1 : Matrix (Fin n) (Fin n) ℝ) + β • (Matrix.of fun _ _ ↦ 1) +
      γ • (SimpleGraph.cycleGraph n).adjMatrix ℝ
  let M := Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂
  let Q := Matrix.fromBlocks
    (Matrix.shiftedBlockEquitableQuotient p d c b)
    (Matrix.of fun i (_ : Unit) ↦ (n : ℝ) * r i)
    (Matrix.of fun (_ : Unit) j ↦ (p j : ℝ) * l j)
    (Matrix.of fun (_ _ : Unit) ↦ α + (n : ℝ) * β + 2 * γ)
  let S : Submodule ℝ (((Σ i : ι, Fin (p i)) ⊕ Fin n) → ℝ) :=
    { carrier := {x | (fun u ↦ x (.inl u)) ∈ Matrix.blockConstSubspace p ∧
        (fun u ↦ x (.inr u)) ∈ cycleConstSubspace n}
      add_mem' hx hy := ⟨(Matrix.blockConstSubspace p).add_mem hx.1 hy.1,
        (cycleConstSubspace n).add_mem hx.2 hy.2⟩
      zero_mem' := ⟨(Matrix.blockConstSubspace p).zero_mem, (cycleConstSubspace n).zero_mem⟩
      smul_mem' s x hx := ⟨(Matrix.blockConstSubspace p).smul_mem s hx.1,
        (cycleConstSubspace n).smul_mem s hx.2⟩ }
  let T : Submodule ℝ (((Σ i : ι, Fin (p i)) ⊕ Fin n) → ℝ) :=
    { carrier := {x | (fun u ↦ x (.inl u)) ∈ Matrix.blockZeroSumSubspace p ∧
        (fun u ↦ x (.inr u)) ∈ cycleZeroSumSubspace n}
      add_mem' hx hy := ⟨(Matrix.blockZeroSumSubspace p).add_mem hx.1 hy.1,
        (cycleZeroSumSubspace n).add_mem hx.2 hy.2⟩
      zero_mem' := ⟨(Matrix.blockZeroSumSubspace p).zero_mem, (cycleZeroSumSubspace n).zero_mem⟩
      smul_mem' s x hx := ⟨(Matrix.blockZeroSumSubspace p).smul_mem s hx.1,
        (cycleZeroSumSubspace n).smul_mem s hx.2⟩ }
  have hn_pos : 0 < n := by omega
  have hST : IsCompl S T := by
    constructor
    · rw [Submodule.disjoint_def]
      intro x hxS hxT
      have hL : (fun u ↦ x (.inl u)) = 0 := by
        have hdisj := (Matrix.isCompl_blockConstSubspace_blockZeroSumSubspace p hp).disjoint
        exact (Submodule.disjoint_def.mp hdisj) _ hxS.1 hxT.1
      have hR : (fun u ↦ x (.inr u)) = 0 := by
        ext u
        have hsum : ∑ v : Fin n, x (.inr v) = (n : ℝ) * x (.inr u) := by
          have hc : ∑ v : Fin n, x (.inr v) = ∑ _v : Fin n, x (.inr u) :=
            Finset.sum_congr rfl fun v _ ↦ hxS.2 v u
          rw [hc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have h0 : (n : ℝ) * x (.inr u) = 0 := by
          rw [← hsum]
          exact hxT.2
        have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
        exact (mul_eq_zero.mp h0).resolve_left hn_ne
      ext (u | u)
      · exact congrFun hL u
      · exact congrFun hR u
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      have htop := (Matrix.isCompl_blockConstSubspace_blockZeroSumSubspace p hp).codisjoint
      have hxL : (fun u ↦ x (.inl u)) ∈
          Matrix.blockConstSubspace p ⊔ Matrix.blockZeroSumSubspace p := by
        rw [codisjoint_iff.mp htop]
        trivial
      obtain ⟨yL, hyL, zL, hzL, hyzL⟩ := Submodule.mem_sup.mp hxL
      let yR : Fin n → ℝ := fun _ ↦ (∑ v : Fin n, x (.inr v)) / (n : ℝ)
      let zR : Fin n → ℝ := (fun u ↦ x (.inr u)) - yR
      have hyR : yR ∈ cycleConstSubspace n := fun _ _ ↦ rfl
      have hzR : zR ∈ cycleZeroSumSubspace n := by
        rw [mem_cycleZeroSumSubspace_iff]
        have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
        simp only [zR, Pi.sub_apply, Finset.sum_sub_distrib, yR, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hn_ne, sub_self]
      let y := Sum.elim yL yR
      let z := Sum.elim zL zR
      have hyS : y ∈ S := ⟨hyL, hyR⟩
      have hzT : z ∈ T := ⟨hzL, hzR⟩
      have hxyz : x = y + z := by
        ext (u | u)
        · exact (congrFun hyzL u).symm
        · simp [y, z, zR]
      rw [hxyz]
      exact Submodule.add_mem_sup hyS hzT
  have hA11_const : ∀ (yL : (Σ i : ι, Fin (p i)) → ℝ),
      yL ∈ Matrix.blockConstSubspace p → ∀ i a,
      (A₁₁ *ᵥ yL) ⟨i, a⟩ =
        (Matrix.shiftedBlockEquitableQuotient p d c b *ᵥ fun j ↦ yL ⟨j, ⟨0, hp j⟩⟩) i := by
    intro yL hyL i a
    simp only [A₁₁, Matrix.mulVec, dotProduct, Fintype.sum_sigma,
      Matrix.shiftedBlockEquitableQuotient_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i = j
    · subst hij
      have hterm :
          ∑ a' : Fin (p i), Matrix.shiftedBlockEquitableMatrix p d c b ⟨i, a⟩ ⟨i, a'⟩ * yL ⟨i, a'⟩ =
            (d i + ((p i - 1 : ℕ) : ℝ) * c i) * yL ⟨i, ⟨0, hp i⟩⟩ := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a)]
        have hrest :
            ∑ a' ∈ Finset.univ.erase a,
                Matrix.shiftedBlockEquitableMatrix p d c b ⟨i, a⟩ ⟨i, a'⟩ * yL ⟨i, a'⟩ =
              ∑ _a' ∈ Finset.univ.erase a, c i * yL ⟨i, ⟨0, hp i⟩⟩ :=
          Finset.sum_congr rfl fun a' ha' ↦ by
            have hne : (⟨i, a⟩ : Σ k : ι, Fin (p k)) ≠ ⟨i, a'⟩ := fun h ↦
              (Finset.mem_erase.mp ha').1.symm (eq_of_heq (Sigma.mk.inj h).2)
            simp [hne, hyL i a' ⟨0, hp i⟩]
        rw [hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        simp only [Matrix.shiftedBlockEquitableMatrix_apply, ↓reduceIte, hyL i a ⟨0, hp i⟩]
        ring
      simpa [mul_comm] using hterm
    · have hterm :
          ∑ a' : Fin (p j), Matrix.shiftedBlockEquitableMatrix p d c b ⟨i, a⟩ ⟨j, a'⟩ * yL ⟨j, a'⟩ =
            ∑ _a' : Fin (p j), b i j * yL ⟨j, ⟨0, hp j⟩⟩ :=
        Finset.sum_congr rfl fun a' _ ↦ by
          have hne : (⟨i, a⟩ : Σ k : ι, Fin (p k)) ≠ ⟨j, a'⟩ := fun h ↦
            hij (congrArg Sigma.fst h)
          simp [hne, hij, hyL j a' ⟨0, hp j⟩]
      rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      simp [hij, mul_left_comm, mul_comm, mul_assoc]
  have hA11_zero : ∀ (zL : (Σ i : ι, Fin (p i)) → ℝ),
      zL ∈ Matrix.blockZeroSumSubspace p → ∀ i a,
      (A₁₁ *ᵥ zL) ⟨i, a⟩ = (d i - c i) * zL ⟨i, a⟩ := by
    intro zL hzL i a
    dsimp [A₁₁]
    rw [Matrix.shiftedBlockEquitableMatrix_eq_diagonal_add_blockEquitableMatrix,
      Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal,
      Matrix.mulVec_blockEquitableMatrix_of_mem_blockZeroSumSubspace p c b hzL i a]
    ring
  have hA12_const : ∀ (yR : Fin n → ℝ), yR ∈ cycleConstSubspace n →
      ∀ u, (A₁₂ *ᵥ yR) u = (n : ℝ) * r u.1 * yR ⟨0, hn_pos⟩ := by
    intro yR hyR u
    rw [Matrix.mulVec, dotProduct]
    have hc : ∑ v : Fin n, A₁₂ u v * yR v = ∑ _v : Fin n, r u.1 * yR ⟨0, hn_pos⟩ :=
      Finset.sum_congr rfl fun v _ ↦ by simp [A₁₂, hyR v ⟨0, hn_pos⟩]
    rw [hc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hA12_zero : ∀ (zR : Fin n → ℝ), zR ∈ cycleZeroSumSubspace n → A₁₂ *ᵥ zR = 0 := by
    intro zR hzR
    ext u
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
    simp only [A₁₂, Matrix.of_apply, ← Finset.mul_sum,
      show ∑ v : Fin n, zR v = 0 from hzR, mul_zero]
  have hA21_const : ∀ (yL : (Σ i : ι, Fin (p i)) → ℝ),
      yL ∈ Matrix.blockConstSubspace p → ∀ u,
      (A₂₁ *ᵥ yL) u = ∑ j : ι, (p j : ℝ) * l j * yL ⟨j, ⟨0, hp j⟩⟩ := by
    intro yL hyL u
    rw [Matrix.mulVec, dotProduct, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hc : ∑ a : Fin (p j), A₂₁ u ⟨j, a⟩ * yL ⟨j, a⟩ =
        ∑ _a : Fin (p j), l j * yL ⟨j, ⟨0, hp j⟩⟩ :=
      Finset.sum_congr rfl fun a _ ↦ by simp [A₂₁, hyL j a ⟨0, hp j⟩]
    rw [hc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hA21_zero : ∀ (zL : (Σ i : ι, Fin (p i)) → ℝ),
      zL ∈ Matrix.blockZeroSumSubspace p → A₂₁ *ᵥ zL = 0 := by
    intro zL hzL
    ext u
    rw [Matrix.mulVec, dotProduct, Fintype.sum_sigma, Pi.zero_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp only [A₂₁, Matrix.of_apply, ← Finset.mul_sum, hzL j, mul_zero]
  have hA22_const : ∀ (yR : Fin n → ℝ), yR ∈ cycleConstSubspace n →
      ∀ u, (A₂₂ *ᵥ yR) u = (α + (n : ℝ) * β + 2 * γ) * yR ⟨0, hn_pos⟩ := by
    intro yR hyR u
    have hconst_vec : yR = fun _ ↦ yR ⟨0, hn_pos⟩ := funext fun v ↦ hyR v ⟨0, hn_pos⟩
    have hJ : ((Matrix.of fun _ _ : Fin n ↦ (1 : ℝ)) *ᵥ yR) u = (n : ℝ) * yR ⟨0, hn_pos⟩ := by
      rw [Matrix.mulVec, dotProduct]
      have hsum : ∑ v : Fin n, Matrix.of (fun _ _ : Fin n ↦ (1 : ℝ)) u v * yR v =
          ∑ _v : Fin n, yR ⟨0, hn_pos⟩ :=
        Finset.sum_congr rfl fun v _ ↦ by simp [hyR v ⟨0, hn_pos⟩]
      rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hC : ((SimpleGraph.cycleGraph n).adjMatrix ℝ *ᵥ yR) u = 2 * yR ⟨0, hn_pos⟩ := by
      have hvec : yR = yR ⟨0, hn_pos⟩ • SimpleGraph.cycleCosVec n 0 := by
        ext v; rw [Pi.smul_apply, smul_eq_mul, SimpleGraph.cycleCosVec_zero, mul_one]
        exact hyR v ⟨0, hn_pos⟩
      rw [hvec, Matrix.mulVec_smul, SimpleGraph.adjMatrix_mulVec_cycleCosVec hn 0]
      simp [mul_comm]
    rw [Matrix.add_mulVec, Matrix.add_mulVec, Pi.add_apply, Pi.add_apply, Matrix.smul_mulVec,
      Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, Pi.smul_apply,
      Pi.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul, hJ, hC, hyR u ⟨0, hn_pos⟩]
    ring
  have hA22_zero : ∀ (zR : Fin n → ℝ), zR ∈ cycleZeroSumSubspace n →
      A₂₂ *ᵥ zR = α • zR + γ • ((SimpleGraph.cycleGraph n).adjMatrix ℝ *ᵥ zR) := by
    intro zR hzR
    ext u
    have hJ : ((Matrix.of fun _ _ : Fin n ↦ (1 : ℝ)) *ᵥ zR) u = 0 := by
      rw [Matrix.mulVec, dotProduct]
      simp [show ∑ v : Fin n, zR v = 0 from hzR]
    simp only [A₂₂, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    rw [hJ, mul_zero, add_zero]
  have hA22_zero_mem : ∀ (zR : Fin n → ℝ), zR ∈ cycleZeroSumSubspace n →
      A₂₂ *ᵥ zR ∈ cycleZeroSumSubspace n := by
    intro zR hzR
    rw [hA22_zero zR hzR, mem_cycleZeroSumSubspace_iff]
    have hC_sum : ∑ u : Fin n, ((SimpleGraph.cycleGraph n).adjMatrix ℝ *ᵥ zR) u = 0 := by
      have hsum_adj : ∀ v : Fin n,
          ∑ u : Fin n, (SimpleGraph.cycleGraph n).adjMatrix ℝ u v = 2 := fun v ↦ by
        have hdeg := SimpleGraph.isRegularOfDegree_cycleGraph hn v
        have hboole : ∑ u : Fin n, (if (SimpleGraph.cycleGraph n).Adj u v then (1 : ℝ) else 0) =
            ((SimpleGraph.cycleGraph n).degree v : ℝ) := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.sum_filter,
            Finset.sum_const, nsmul_eq_mul, mul_one]
          congr 2
          ext u
          simp [SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm]
        simp_rw [SimpleGraph.adjMatrix_apply]
        rw [hboole, hdeg]
        norm_num
      simp only [Matrix.mulVec, dotProduct]
      rw [Finset.sum_comm]
      calc
        ∑ v : Fin n, ∑ u : Fin n, (SimpleGraph.cycleGraph n).adjMatrix ℝ u v * zR v
            = ∑ v : Fin n, (∑ u : Fin n, (SimpleGraph.cycleGraph n).adjMatrix ℝ u v) * zR v :=
              Finset.sum_congr rfl fun v _ ↦ (Finset.sum_mul _ _ _).symm
        _ = ∑ v : Fin n, 2 * zR v := Finset.sum_congr rfl fun v _ ↦ by rw [hsum_adj v]
        _ = 2 * ∑ v : Fin n, zR v := (Finset.mul_sum _ _ _).symm
        _ = 0 := by rw [show ∑ v : Fin n, zR v = 0 from hzR, mul_zero]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      show ∑ v : Fin n, zR v = 0 from hzR, hC_sum, mul_zero, add_zero]
  have hSInv : ∀ x ∈ S, M.mulVecLin x ∈ S := by
    intro x hx
    have hL : (fun u ↦ (M *ᵥ x) (.inl u)) =
        A₁₁ *ᵥ (fun u ↦ x (.inl u)) + A₁₂ *ᵥ (fun u ↦ x (.inr u)) := by
      ext u
      simp [M, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    have hR : (fun u ↦ (M *ᵥ x) (.inr u)) =
        A₂₁ *ᵥ (fun u ↦ x (.inl u)) + A₂₂ *ᵥ (fun u ↦ x (.inr u)) := by
      ext u
      simp [M, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    constructor
    · intro i a a'
      simp only [Matrix.mulVecLin_apply, congrFun hL, Pi.add_apply, hA11_const _ hx.1,
        hA12_const _ hx.2]
    · intro u u'
      simp only [Matrix.mulVecLin_apply, congrFun hR, Pi.add_apply, hA21_const _ hx.1,
        hA22_const _ hx.2]
  have hTInv : ∀ x ∈ T, M.mulVecLin x ∈ T := by
    intro x hx
    have hL : (fun u ↦ (M *ᵥ x) (.inl u)) =
        A₁₁ *ᵥ (fun u ↦ x (.inl u)) + A₁₂ *ᵥ (fun u ↦ x (.inr u)) := by
      ext u
      simp [M, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    have hR : (fun u ↦ (M *ᵥ x) (.inr u)) =
        A₂₁ *ᵥ (fun u ↦ x (.inl u)) + A₂₂ *ᵥ (fun u ↦ x (.inr u)) := by
      ext u
      simp [M, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    constructor
    · rw [Matrix.mem_blockZeroSumSubspace_iff]
      intro i
      have hcongr : ∑ a : Fin (p i), (M *ᵥ x) (.inl ⟨i, a⟩) =
          ∑ a : Fin (p i), (d i - c i) * x (.inl ⟨i, a⟩) := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [congrFun hL ⟨i, a⟩, Pi.add_apply, hA12_zero _ hx.2, Pi.zero_apply, add_zero,
          hA11_zero _ hx.1 i a]
      simp only [Matrix.mulVecLin_apply, hcongr, ← Finset.mul_sum, hx.1 i, mul_zero]
    · rw [mem_cycleZeroSumSubspace_iff]
      have hcongr : (fun u ↦ (M *ᵥ x) (.inr u)) = A₂₂ *ᵥ (fun u ↦ x (.inr u)) := by
        rw [hR, hA21_zero _ hx.1, zero_add]
      simp only [Matrix.mulVecLin_apply, hcongr]
      exact hA22_zero_mem _ hx.2
  have hfactor : M.charpoly =
      (M.mulVecLin.restrict hSInv).charpoly * (M.mulVecLin.restrict hTInv).charpoly := by
    rw [← Matrix.charpoly_mulVecLin M]
    exact LinearMap.charpoly_eq_mul_of_isCompl_invariant M.mulVecLin hST hSInv hTInv
  let eS : ((ι ⊕ Unit) → ℝ) ≃ₗ[ℝ] S :=
    { toFun := fun y ↦
        ⟨Sum.elim (fun u ↦ y (.inl u.1)) (fun _ ↦ y (.inr ())),
          ⟨fun _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩⟩
      invFun := fun x ↦
        Sum.elim (fun i ↦ x.1 (.inl ⟨i, ⟨0, hp i⟩⟩)) (fun _ ↦ x.1 (.inr ⟨0, hn_pos⟩))
      map_add' := fun y₁ y₂ ↦ Subtype.ext <| funext fun u ↦ by rcases u with u | u <;> simp
      map_smul' := fun s y ↦ Subtype.ext <| funext fun u ↦ by rcases u with u | u <;> simp
      left_inv := fun y ↦ funext fun i ↦ by rcases i with i | ⟨⟩ <;> rfl
      right_inv := fun x ↦ Subtype.ext <| funext fun u ↦ by
        rcases u with ⟨i, a⟩ | u
        · exact x.2.1 i ⟨0, hp i⟩ a
        · exact x.2.2 ⟨0, hn_pos⟩ u }
  have hS_charpoly : (M.mulVecLin.restrict hSInv).charpoly = Q.charpoly := by
    have hconj : eS.conj Q.mulVecLin = M.mulVecLin.restrict hSInv := by
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      funext u
      simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearMap.restrict_apply, Matrix.mulVecLin_apply]
      have hL : (fun v ↦ (M *ᵥ x.1) (.inl v)) =
          A₁₁ *ᵥ (fun v ↦ x.1 (.inl v)) + A₁₂ *ᵥ (fun v ↦ x.1 (.inr v)) := by
        ext v; simp [M, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
      have hR : (fun v ↦ (M *ᵥ x.1) (.inr v)) =
          A₂₁ *ᵥ (fun v ↦ x.1 (.inl v)) + A₂₂ *ᵥ (fun v ↦ x.1 (.inr v)) := by
        ext v; simp [M, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
      rcases u with ⟨i, a⟩ | u
      · change (Q *ᵥ (eS.symm x)) (.inl i) = (M *ᵥ x.1) (.inl ⟨i, a⟩)
        rw [congrFun hL ⟨i, a⟩, Pi.add_apply, hA11_const _ x.2.1 i a, hA12_const _ x.2.2 ⟨i, a⟩]
        simp only [Q, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique]
        simp [eS]
      · change (Q *ᵥ (eS.symm x)) (.inr ()) = (M *ᵥ x.1) (.inr u)
        rw [congrFun hR u, Pi.add_apply, hA21_const _ x.2.1 u, hA22_const _ x.2.2 u]
        simp only [Q, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique]
        simp [eS]
    rw [← hconj, LinearMap.charpoly_eq_of_conj, Matrix.charpoly_mulVecLin]
  let eT : (((Σ i : ι, Fin (p i - 1)) ⊕ {k : Fin n // k.val ≠ 0}) → ℝ) ≃ₗ[ℝ] T :=
    { toFun := fun w ↦
        ⟨Sum.elim
            (fun u ↦ (Matrix.blockZeroSumEquiv p hp (fun x ↦ w (.inl x)) :
              (Σ i : ι, Fin (p i)) → ℝ) u)
            (fun u ↦ (cycleZeroSumEquiv hn (fun k ↦ w (.inr k)) : Fin n → ℝ) u),
          ⟨(Matrix.blockZeroSumEquiv p hp _).2, (cycleZeroSumEquiv hn _).2⟩⟩
      invFun := fun x ↦
        Sum.elim
          (fun u ↦ (Matrix.blockZeroSumEquiv p hp).symm ⟨fun v ↦ x.1 (.inl v), x.2.1⟩ u)
          (fun k ↦ (cycleZeroSumEquiv hn).symm ⟨fun v ↦ x.1 (.inr v), x.2.2⟩ k)
      map_add' := fun w₁ w₂ ↦ Subtype.ext <| funext fun u ↦ by
        rcases u with u | u
        · have h := (Matrix.blockZeroSumEquiv p hp).map_add (fun x ↦ w₁ (.inl x))
            (fun x ↦ w₂ (.inl x))
          exact congrFun (congrArg Subtype.val h) u
        · have h := (cycleZeroSumEquiv hn).map_add (fun k ↦ w₁ (.inr k)) (fun k ↦ w₂ (.inr k))
          exact congrFun (congrArg Subtype.val h) u
      map_smul' := fun s w ↦ Subtype.ext <| funext fun u ↦ by
        rcases u with u | u
        · have h := (Matrix.blockZeroSumEquiv p hp).map_smul s (fun x ↦ w (.inl x))
          exact congrFun (congrArg Subtype.val h) u
        · have h := (cycleZeroSumEquiv hn).map_smul s (fun k ↦ w (.inr k))
          exact congrFun (congrArg Subtype.val h) u
      left_inv := fun w ↦ funext fun x ↦ by
        rcases x with x | k
        · exact congrFun ((Matrix.blockZeroSumEquiv p hp).left_inv (fun y ↦ w (.inl y))) x
        · exact congrFun ((cycleZeroSumEquiv hn).left_inv (fun j ↦ w (.inr j))) k
      right_inv := fun x ↦ Subtype.ext <| funext fun u ↦ by
        rcases u with u | u
        · exact congrFun (congrArg Subtype.val
            ((Matrix.blockZeroSumEquiv p hp).right_inv ⟨fun v ↦ x.1 (.inl v), x.2.1⟩)) u
        · exact congrFun (congrArg Subtype.val
            ((cycleZeroSumEquiv hn).right_inv ⟨fun v ↦ x.1 (.inr v), x.2.2⟩)) u }
  let D : Matrix ((Σ i : ι, Fin (p i - 1)) ⊕ {k : Fin n // k.val ≠ 0})
      ((Σ i : ι, Fin (p i - 1)) ⊕ {k : Fin n // k.val ≠ 0}) ℝ :=
    Matrix.diagonal (Sum.elim (fun u ↦ d u.1 - c u.1)
      (fun k ↦ α + γ * (2 * Real.cos (2 * Real.pi * (k.1.val : ℝ) / (n : ℝ)))))
  have hT_charpoly :
      (M.mulVecLin.restrict hTInv).charpoly =
        (∏ i : ι, (Polynomial.X - Polynomial.C (d i - c i)) ^ (p i - 1)) *
          ∏ k ∈ Finset.Ico 1 n,
            (Polynomial.X -
              Polynomial.C (α + γ * (2 * Real.cos (2 * Real.pi * (k : ℝ) / (n : ℝ))))) := by
    have hconj : eT.conj D.mulVecLin = M.mulVecLin.restrict hTInv := by
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      have hL_eq : (fun v ↦ (M *ᵥ x.1) (.inl v)) =
          fun v ↦ (d v.1 - c v.1) * x.1 (.inl v) := by
        ext ⟨i, a⟩
        have hL : (fun v ↦ (M *ᵥ x.1) (.inl v)) =
            A₁₁ *ᵥ (fun v ↦ x.1 (.inl v)) + A₁₂ *ᵥ (fun v ↦ x.1 (.inr v)) := by
          ext v; simp [M, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
        rw [congrFun hL ⟨i, a⟩, Pi.add_apply, hA12_zero _ x.2.2, Pi.zero_apply, add_zero,
          hA11_zero _ x.2.1 i a]
      have hR_eq : (fun v ↦ (M *ᵥ x.1) (.inr v)) =
          α • (fun v ↦ x.1 (.inr v)) +
            γ • ((SimpleGraph.cycleGraph n).adjMatrix ℝ *ᵥ (fun v ↦ x.1 (.inr v))) := by
        have hR : (fun v ↦ (M *ᵥ x.1) (.inr v)) =
            A₂₁ *ᵥ (fun v ↦ x.1 (.inl v)) + A₂₂ *ᵥ (fun v ↦ x.1 (.inr v)) := by
          ext v; simp [M, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
        rw [hR, hA21_zero _ x.2.1, zero_add, hA22_zero _ x.2.2]
      have heT_symm : (eT.symm x) =
          Sum.elim
            (fun u ↦ (Matrix.blockZeroSumEquiv p hp).symm ⟨fun v ↦ x.1 (.inl v), x.2.1⟩ u)
            (fun k ↦ (cycleZeroSumEquiv hn).symm ⟨fun v ↦ x.1 (.inr v), x.2.2⟩ k) := rfl
      funext u
      simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearMap.restrict_apply, Matrix.mulVecLin_apply]
      rcases u with ⟨i, a⟩ | u
      · rw [congrFun hL_eq ⟨i, a⟩]
        have hdiag_L : ∀ u : Σ i : ι, Fin (p i - 1),
            (D *ᵥ eT.symm x) (.inl u) =
              (d u.1 - c u.1) *
                ((Matrix.blockZeroSumEquiv p hp).symm ⟨fun v ↦ x.1 (.inl v), x.2.1⟩ u) :=
          fun u ↦ by simp [D, Matrix.mulVec_diagonal, heT_symm]
        change (Matrix.blockZeroSumEquiv p hp (fun u ↦ (D *ᵥ eT.symm x) (.inl u)) :
          (Σ j : ι, Fin (p j)) → ℝ) ⟨i, a⟩ = _
        have hlin : (fun u : Σ i : ι, Fin (p i - 1) ↦ (D *ᵥ eT.symm x) (.inl u)) =
            (fun u ↦ (d u.1 - c u.1) *
              ((Matrix.blockZeroSumEquiv p hp).symm ⟨fun v ↦ x.1 (.inl v), x.2.1⟩ u)) :=
          funext hdiag_L
        rw [hlin]
        let xL : Matrix.blockZeroSumSubspace p := ⟨fun v ↦ x.1 (.inl v), x.2.1⟩
        by_cases ha : a.1 = 0
        · have ha0 : a = ⟨0, hp i⟩ := Fin.ext ha
          rw [ha0, Matrix.blockZeroSumEquiv_apply_zero]
          have hsum_xL :
              -(∑ k : Fin (p i - 1),
                  xL.1 ⟨i, ⟨k.1 + 1, by have := k.2; have := hp i; omega⟩⟩) =
                xL.1 ⟨i, ⟨0, hp i⟩⟩ := by
            have heq_sum :
                ∑ b : Fin (p i), xL.1 ⟨i, b⟩ =
                  xL.1 ⟨i, ⟨0, hp i⟩⟩ +
                    ∑ k : Fin (p i - 1),
                      xL.1 ⟨i, ⟨k.1 + 1, by have := k.2; have := hp i; omega⟩⟩ := by
              have hlen : p i - 1 + 1 = p i := Nat.sub_add_cancel (hp i)
              rw [← (finCongr hlen).sum_comp, Fin.sum_univ_succ]
              congr 1
            have h0 := xL.2 i
            rw [heq_sum] at h0
            linarith
          simp only [Matrix.blockZeroSumEquiv_symm_apply]
          rw [← Finset.mul_sum, ← mul_neg, hsum_xL]
        · rw [Matrix.blockZeroSumEquiv_apply_of_ne_zero p hp _ i ha,
            Matrix.blockZeroSumEquiv_symm_apply]
          have ha1 : (⟨a.1 - 1 + 1, by have := a.2; omega⟩ : Fin (p i)) = a :=
            Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero ha))
          rw [ha1]
      · rw [congrFun hR_eq u]
        have hdiag_R : ∀ k : {k : Fin n // k.val ≠ 0},
            (D *ᵥ eT.symm x) (.inr k) =
              (α + γ * (2 * Real.cos (2 * Real.pi * (k.1.val : ℝ) / (n : ℝ)))) *
                ((cycleZeroSumEquiv hn).symm ⟨fun v ↦ x.1 (.inr v), x.2.2⟩ k) := fun k ↦ by
          simp [D, Matrix.mulVec_diagonal, heT_symm]
        change (cycleZeroSumEquiv hn (fun k ↦ (D *ᵥ eT.symm x) (.inr k)) : Fin n → ℝ) u = _
        have hlin : (fun k : {k : Fin n // k.val ≠ 0} ↦ (D *ᵥ eT.symm x) (.inr k)) =
            (fun k ↦ (α + γ * (2 * Real.cos (2 * Real.pi * (k.1.val : ℝ) / (n : ℝ)))) *
              ((cycleZeroSumEquiv hn).symm ⟨fun v ↦ x.1 (.inr v), x.2.2⟩ k)) :=
          funext hdiag_R
        rw [hlin, cycleZeroSumEquiv_apply hn]
        let xR : cycleZeroSumSubspace n := ⟨fun v ↦ x.1 (.inr v), x.2.2⟩
        have hxR_eq :
            xR.1 = ∑ k : {k : Fin n // k.val ≠ 0},
              ((cycleZeroSumEquiv hn).symm xR k) • ⇑(SimpleGraph.cycleFourierBasis n k.1) := by
          have hr_inv : ((cycleZeroSumEquiv hn ((cycleZeroSumEquiv hn).symm xR) : Fin n → ℝ)) =
              xR.1 := congrArg Subtype.val ((cycleZeroSumEquiv hn).right_inv xR)
          change xR.1 =
            (cycleZeroSumEquiv hn ((cycleZeroSumEquiv hn).symm xR) : Fin n → ℝ)
          exact hr_inv.symm
        have hC_act :
            ((SimpleGraph.cycleGraph n).adjMatrix ℝ *ᵥ xR.1) =
              ∑ k : {k : Fin n // k.val ≠ 0},
                (((cycleZeroSumEquiv hn).symm xR k) *
                  (2 * Real.cos (2 * Real.pi * (k.1.val : ℝ) / (n : ℝ)))) •
                  ⇑(SimpleGraph.cycleFourierBasis n k.1) := by
          rw [hxR_eq, Matrix.mulVec_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Matrix.mulVec_smul]
          have hbf :
              (SimpleGraph.cycleGraph n).adjMatrix ℝ *ᵥ
                  ⇑(SimpleGraph.cycleFourierBasis n k.1) =
                (2 * Real.cos (2 * Real.pi * (k.1.val : ℝ) / (n : ℝ))) •
                  ⇑(SimpleGraph.cycleFourierBasis n k.1) := by
            rw [SimpleGraph.cycleFourierBasis_apply]
            change (SimpleGraph.cycleGraph n).adjMatrix ℝ *ᵥ
                ((_ : ℝ) • ⇑(SimpleGraph.cycleFourierVec n k.1)) =
              (2 * Real.cos (2 * Real.pi * (k.1.val : ℝ) / (n : ℝ))) •
                ((_ : ℝ) • ⇑(SimpleGraph.cycleFourierVec n k.1))
            rw [Matrix.mulVec_smul, SimpleGraph.adjMatrix_mulVec_cycleFourierVec hn k.1,
              cos_two_pi_cycleFourierFreq hn k.1, smul_comm]
          rw [hbf, smul_smul]
        change (∑ k : {k : Fin n // k.val ≠ 0},
            (α + γ * (2 * Real.cos (2 * Real.pi * (k.1.val : ℝ) / (n : ℝ)))) *
              ((cycleZeroSumEquiv hn).symm xR k) * (SimpleGraph.cycleFourierBasis n k.1) u) =
          (α • xR.1 + γ • ((SimpleGraph.cycleGraph n).adjMatrix ℝ *ᵥ xR.1)) u
        rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hC_act, hxR_eq]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
    rw [← hconj, LinearMap.charpoly_eq_of_conj, Matrix.charpoly_mulVecLin,
      Matrix.charpoly_diagonal, Fintype.prod_sum_type, Fintype.prod_sigma]
    congr 1
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp
    · exact prod_subtype_ne_zero_eq_Ico fun k ↦
        Polynomial.X - Polynomial.C (α + γ * (2 * Real.cos (2 * Real.pi * (k : ℝ) / (n : ℝ))))
  rw [hfactor, hS_charpoly, hT_charpoly, mul_assoc]

/-- Public block-equitable-plus-cycle characteristic polynomial factorization used across the
spectral modules of `arXiv:2603.07232`. -/
theorem charpoly_fromBlocks_shiftedBlockEquitable_cycle {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℕ) (hp : ∀ i, 1 ≤ p i) {n : ℕ} (hn : 3 ≤ n)
    (d c : ι → ℝ) (b : Matrix ι ι ℝ) (r l : ι → ℝ) (α β γ : ℝ) :
    (Matrix.fromBlocks
      (Matrix.shiftedBlockEquitableMatrix p d c b)
      (Matrix.of fun u (_ : Fin n) ↦ r u.1)
      (Matrix.of fun (_ : Fin n) v ↦ l v.1)
      (α • (1 : Matrix (Fin n) (Fin n) ℝ) + β • (Matrix.of fun _ _ ↦ 1) +
        γ • (SimpleGraph.cycleGraph n).adjMatrix ℝ)).charpoly =
      (Matrix.fromBlocks
        (Matrix.shiftedBlockEquitableQuotient p d c b)
        (Matrix.of fun i (_ : Unit) ↦ (n : ℝ) * r i)
        (Matrix.of fun (_ : Unit) j ↦ (p j : ℝ) * l j)
        (Matrix.of fun (_ _ : Unit) ↦ α + (n : ℝ) * β + 2 * γ)).charpoly *
        (∏ i : ι, (Polynomial.X - Polynomial.C (d i - c i)) ^ (p i - 1)) *
        ∏ k ∈ Finset.Ico 1 n,
          (Polynomial.X -
            Polynomial.C (α + γ * (2 * Real.cos (2 * Real.pi * (k : ℝ) / (n : ℝ))))) :=
  charpoly_blockEquitableWithCycle p hp hn d c b r l α β γ

/-- Equivalence identifying `Σ _ : Unit, α` with `α`. -/
def sigmaUnitEquiv (α : Type*) : (Σ _ : Unit, α) ≃ α where
  toFun u := u.2
  invFun a := ⟨(), a⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem sigmaUnitEquiv_apply {α : Type*} (u : Σ _ : Unit, α) : sigmaUnitEquiv α u = u.2 := rfl

@[simp]
theorem sigmaUnitEquiv_symm_apply {α : Type*} (a : α) : (sigmaUnitEquiv α).symm a = ⟨(), a⟩ := rfl

/-- Equivalence identifying `Σ _ : Fin 2, α` with `α ⊕ α`. -/
def sigmaFinTwoEquiv (α : Type*) : (Σ _ : Fin 2, α) ≃ α ⊕ α where
  toFun u := if u.1 = 0 then .inl u.2 else .inr u.2
  invFun x := match x with | .inl a => ⟨0, a⟩ | .inr a => ⟨1, a⟩
  left_inv := fun ⟨i, a⟩ ↦ by fin_cases i <;> rfl
  right_inv := fun x ↦ by rcases x with a | a <;> rfl

@[simp]
theorem sigmaFinTwoEquiv_symm_inl {α : Type*} (a : α) :
    (sigmaFinTwoEquiv α).symm (.inl a) = ⟨0, a⟩ := rfl

@[simp]
theorem sigmaFinTwoEquiv_symm_inr {α : Type*} (a : α) :
    (sigmaFinTwoEquiv α).symm (.inr a) = ⟨1, a⟩ := rfl

/-- Equivalence identifying `Fin 2` with `Unit ⊕ Unit`. -/
def finTwoEquivUnitSum : Fin 2 ≃ Unit ⊕ Unit where
  toFun i := if i = 0 then .inl () else .inr ()
  invFun := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
  left_inv i := by fin_cases i <;> rfl
  right_inv x := by rcases x with ⟨⟩ | ⟨⟩ <;> rfl

@[simp]
theorem finTwoEquivUnitSum_symm_inl : finTwoEquivUnitSum.symm (.inl ()) = 0 := rfl

@[simp]
theorem finTwoEquivUnitSum_symm_inr : finTwoEquivUnitSum.symm (.inr ()) = 1 := rfl

/-- Explicit `2 × 2` characteristic polynomial formula over `ℝ`. -/
theorem charpoly_fin_two_eq (A : Matrix (Fin 2) (Fin 2) ℝ) :
    A.charpoly =
      Polynomial.X ^ 2 - Polynomial.C (A 0 0 + A 1 1) * Polynomial.X +
        Polynomial.C (A 0 0 * A 1 1 - A 0 1 * A 1 0) :=
  charpoly_fin_two A

/-- Symmetric-block characteristic polynomial factorization `(fromBlocks A B B A).charpoly`. -/
theorem charpoly_fromBlocks_symm_eq {α : Type*} [Fintype α] [DecidableEq α]
    (A B : Matrix α α ℝ) :
    (Matrix.fromBlocks A B B A).charpoly = (A + B).charpoly * (A - B).charpoly :=
  charpoly_fromBlocks_symm A B

/-- Quadratic root characterization when `0 ≤ b ^ 2 - 4 * c`. -/
theorem isRoot_quadratic_iff {b c r : ℝ} (hd : 0 ≤ b ^ 2 - 4 * c) :
    (Polynomial.X ^ 2 - Polynomial.C b * Polynomial.X + Polynomial.C c).IsRoot r ↔
      r = (b + Real.sqrt (b ^ 2 - 4 * c)) / 2 ∨ r = (b - Real.sqrt (b ^ 2 - 4 * c)) / 2 := by
  rw [Polynomial.IsRoot.def]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_mul, Polynomial.eval_C]
  have hsq : Real.sqrt (b ^ 2 - 4 * c) ^ 2 = b ^ 2 - 4 * c := Real.sq_sqrt hd
  have hfac :
      r ^ 2 - b * r + c =
        (r - (b + Real.sqrt (b ^ 2 - 4 * c)) / 2) * (r - (b - Real.sqrt (b ^ 2 - 4 * c)) / 2) := by
    linear_combination (1 / 4 : ℝ) * hsq
  rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Shared integer parity lemma for quadratic roots `(b ± |s|) / 2` when `b^2 - s^2` is a
multiple of `4`. -/
theorem even_add_abs_and_sub_abs_of_sq_sub_eq_four_mul (b s k : ℤ) (h : b ^ 2 - s ^ 2 = 4 * k) :
    Even (b + |s|) ∧ Even (b - |s|) := by
  have heven : Even (b ^ 2 - s ^ 2) := ⟨2 * k, by rw [h]; ring⟩
  have hdiff_even : Even (b - |s|) := by
    by_contra hodd
    rw [Int.not_even_iff_odd] at hodd
    obtain ⟨t, ht⟩ := hodd
    have hsum_odd : Odd (b + |s|) := ⟨t + |s|, by omega⟩
    have hprod : b ^ 2 - s ^ 2 = (b - |s|) * (b + |s|) := by
      nlinarith [sq_abs s]
    rw [hprod] at heven
    exact (Int.not_even_iff_odd.mpr (Odd.mul ⟨t, ht⟩ hsum_odd)) heven
  obtain ⟨q', hq'⟩ := hdiff_even
  exact ⟨⟨q' + |s|, by omega⟩, ⟨q', hq'⟩⟩

end CharpolyHelpers

/-! ### 3. Exact Distance Spectra of `W_{m,n}` and `EGW(a,m,n)` -/

section GraphSpectra

private lemma dist_generalizedWheel_eq_block {m n : ℕ} (hm : 1 ≤ m) (hn : 3 ≤ n) :
    (generalizedWheelGraph m n).distanceMatrix ℝ =
      Matrix.reindex (Equiv.sumCongr (sigmaUnitEquiv (Fin m)) (Equiv.refl (Fin n)))
        (Equiv.sumCongr (sigmaUnitEquiv (Fin m)) (Equiv.refl (Fin n)))
        (Matrix.fromBlocks
          (Matrix.shiftedBlockEquitableMatrix (fun _ : Unit ↦ m) (fun _ ↦ 0) (fun _ ↦ 2) 0)
          (Matrix.of fun _ _ ↦ 1)
          (Matrix.of fun _ _ ↦ 1)
          ((-2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) +
            (2 : ℝ) • (Matrix.of fun _ _ ↦ 1) +
            (-1 : ℝ) • (SimpleGraph.cycleGraph n).adjMatrix ℝ)) := by
  ext x y
  rcases x with i | u <;> rcases y with j | v
  · rw [Matrix.reindex_apply, Matrix.submatrix_apply]
    simp only [Equiv.sumCongr_symm, Equiv.sumCongr_apply, Sum.map_inl, sigmaUnitEquiv_symm_apply,
      Matrix.fromBlocks_apply₁₁, Matrix.shiftedBlockEquitableMatrix_apply]
    rw [SimpleGraph.distanceMatrix_apply, dist_generalizedWheelGraph hm (by omega)]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : (⟨(), i⟩ : Σ _ : Unit, Fin m) ≠ ⟨(), j⟩ := fun h ↦
        hij (eq_of_heq (Sigma.mk.inj h).2)
      simp [hij, hne]
  · rw [Matrix.reindex_apply, Matrix.submatrix_apply, SimpleGraph.distanceMatrix_apply,
      dist_generalizedWheelGraph hm (by omega)]
    simp
  · rw [Matrix.reindex_apply, Matrix.submatrix_apply, SimpleGraph.distanceMatrix_apply,
      dist_generalizedWheelGraph hm (by omega)]
    simp
  · rw [Matrix.reindex_apply, Matrix.submatrix_apply, SimpleGraph.distanceMatrix_apply,
      dist_generalizedWheelGraph hm (by omega)]
    simp only [Equiv.sumCongr_symm, Equiv.sumCongr_apply, Equiv.refl_symm, Equiv.refl_apply,
      Sum.map_inr, Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.of_apply, smul_eq_mul]
    by_cases huv : u = v
    · subst huv
      simp [SimpleGraph.adjMatrix_apply]
    · by_cases hadj : (SimpleGraph.cycleGraph n).Adj u v
      · have hadj' : (generalizedWheelGraph m n).Adj (.inr u) (.inr v) := hadj
        simp [huv, hadj, hadj', SimpleGraph.adjMatrix_apply]
        norm_num
      · have hadj' : ¬ (generalizedWheelGraph m n).Adj (.inr u) (.inr v) := hadj
        simp [huv, hadj, hadj', SimpleGraph.adjMatrix_apply]

/-- Lemma `\ref{l4}`: exact characteristic polynomial factorization of `D(W_{m,n})` for `1 ≤ m`
and `3 ≤ n`. -/
theorem charpoly_distanceMatrix_generalizedWheelGraph {m n : ℕ} (hm : 1 ≤ m) (hn : 3 ≤ n) :
    ((generalizedWheelGraph m n).distanceMatrix ℝ).charpoly =
      (Polynomial.X ^ 2 - Polynomial.C (2 * (m : ℝ) + 2 * (n : ℝ) - 6) * Polynomial.X +
        Polynomial.C (3 * (m : ℝ) * (n : ℝ) - 8 * (m : ℝ) - 4 * (n : ℝ) + 8)) *
        (Polynomial.X + Polynomial.C 2) ^ (m - 1) *
        ∏ k ∈ Finset.Ico 1 n,
          (Polynomial.X + Polynomial.C (2 + 2 * Real.cos (2 * Real.pi * (k : ℝ) / (n : ℝ)))) := by
  rw [dist_generalizedWheel_eq_block hm hn, Matrix.charpoly_reindex]
  rw [charpoly_blockEquitableWithCycle (fun _ : Unit ↦ m) (fun _ ↦ hm) hn
    (fun _ ↦ 0) (fun _ ↦ 2) 0 (fun _ ↦ 1) (fun _ ↦ 1) (-2) 2 (-1)]
  let Q : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℝ :=
    Matrix.fromBlocks
      (Matrix.shiftedBlockEquitableQuotient (fun _ : Unit ↦ m) (fun _ ↦ 0) (fun _ ↦ 2) 0)
      (Matrix.of fun _ (_ : Unit) ↦ (n : ℝ) * 1)
      (Matrix.of fun (_ : Unit) _ ↦ (m : ℝ) * 1)
      (Matrix.of fun (_ _ : Unit) ↦ (-2 : ℝ) + (n : ℝ) * 2 + 2 * (-1))
  let Q2 : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦
      match i, j with
      | 0, 0 => 2 * (m : ℝ) - 2
      | 0, 1 => (n : ℝ)
      | 1, 0 => (m : ℝ)
      | 1, 1 => 2 * (n : ℝ) - 4
  have hQ_re : Matrix.reindex finTwoEquivUnitSum finTwoEquivUnitSum Q2 = Q := by
    ext x y
    rcases x with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;> rcases y with ⟨⟨⟩⟩ | ⟨⟨⟩⟩
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, finTwoEquivUnitSum_symm_inl,
        Q2, Matrix.of_apply, Q, Matrix.fromBlocks_apply₁₁,
        Matrix.shiftedBlockEquitableQuotient_apply, ↓reduceIte, zero_add]
      rw [Nat.cast_sub hm, Nat.cast_one]
      ring
    · simp [Q2, Q]
    · simp [Q2, Q]
    · simp [Q2, Q]; ring
  have hQ_cp : Q.charpoly =
      Polynomial.X ^ 2 - Polynomial.C (2 * (m : ℝ) + 2 * (n : ℝ) - 6) * Polynomial.X +
        Polynomial.C (3 * (m : ℝ) * (n : ℝ) - 8 * (m : ℝ) - 4 * (n : ℝ) + 8) := by
    rw [← hQ_re, Matrix.charpoly_reindex, charpoly_fin_two]
    simp only [Q2, Matrix.of_apply]
    ring_nf
  rw [hQ_cp, Fintype.prod_unique]
  have h0 : Polynomial.X - Polynomial.C ((0 : ℝ) - 2) = Polynomial.X + Polynomial.C 2 := by
    simp [sub_eq_add_neg]
  rw [h0]
  congr 1
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  simp [sub_eq_add_neg]
  ring

/-- Helper quadratic root equivalence for real discriminants `0 ≤ b^2 - 4c`. -/
private lemma isRoot_quad_iff {b c r : ℝ} (hd : 0 ≤ b ^ 2 - 4 * c) :
    (Polynomial.X ^ 2 - Polynomial.C b * Polynomial.X + Polynomial.C c).IsRoot r ↔
      r = (b + Real.sqrt (b ^ 2 - 4 * c)) / 2 ∨ r = (b - Real.sqrt (b ^ 2 - 4 * c)) / 2 :=
  isRoot_quadratic_iff hd

/-- Necessary and sufficient integrality condition for the distance spectrum of `W_{m,n}`
(`1 ≤ m`, `3 ≤ n`). -/
theorem hasIntegralSpectrum_distanceMatrix_generalizedWheelGraph_iff {m n : ℕ} (hm : 1 ≤ m)
    (hn : 3 ≤ n) :
    ((generalizedWheelGraph m n).distanceMatrix ℝ).HasIntegralSpectrum ↔
      (n = 3 ∨ n = 4 ∨ n = 6) ∧
        ∃ c : ℤ, ((m : ℝ) + (n : ℝ) - 3) ^ 2 -
          (3 * (m : ℝ) * (n : ℝ) - 8 * (m : ℝ) - 4 * (n : ℝ) + 8) = (c : ℝ) ^ 2 := by
  let b : ℝ := 2 * (m : ℝ) + 2 * (n : ℝ) - 6
  let c : ℝ := 3 * (m : ℝ) * (n : ℝ) - 8 * (m : ℝ) - 4 * (n : ℝ) + 8
  let q : ℝ[X] := Polynomial.X ^ 2 - Polynomial.C b * Polynomial.X + Polynomial.C c
  have hcp := charpoly_distanceMatrix_generalizedWheelGraph hm hn
  have hcp_ne : ((generalizedWheelGraph m n).distanceMatrix ℝ).charpoly ≠ 0 :=
    (Matrix.charpoly_monic _).ne_zero
  have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hn_real : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hd_pos : 0 ≤ b ^ 2 - 4 * c := by
    have hid : b ^ 2 - 4 * c =
        4 * (((m : ℝ) + (n : ℝ) - 3) ^ 2 -
          (3 * (m : ℝ) * (n : ℝ) - 8 * (m : ℝ) - 4 * (n : ℝ) + 8)) := by
      dsimp [b, c]; ring
    rw [hid]
    nlinarith [sq_nonneg ((m : ℝ) - (n : ℝ) - 1)]
  have hroots :
      ∀ r : ℝ, r ∈ ((generalizedWheelGraph m n).distanceMatrix ℝ).charpoly.roots ↔
        q.IsRoot r ∨ (1 < m ∧ r = -2) ∨
          ∃ k : ℕ, 1 ≤ k ∧ k < n ∧
            r = -(2 + 2 * Real.cos (2 * Real.pi * (k : ℝ) / (n : ℝ))) := by
    intro r
    rw [Polynomial.mem_roots hcp_ne, Polynomial.IsRoot.def, hcp, Polynomial.eval_mul,
      Polynomial.eval_mul, mul_eq_zero, mul_eq_zero]
    have hpow :
        ((Polynomial.X + Polynomial.C (2 : ℝ)) ^ (m - 1)).eval r = 0 ↔ r = -2 ∧ 1 < m := by
      rw [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
        pow_eq_zero_iff', add_eq_zero_iff_eq_neg, Nat.sub_ne_zero_iff_lt]
    have hprod :
        (∏ k ∈ Finset.Ico 1 n,
          (Polynomial.X + Polynomial.C (2 + 2 * Real.cos (2 * Real.pi * (k : ℝ) / (n : ℝ))))).eval
            r = 0 ↔
          ∃ k : ℕ, 1 ≤ k ∧ k < n ∧
            r = -(2 + 2 * Real.cos (2 * Real.pi * (k : ℝ) / (n : ℝ))) := by
      rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff]
      simp only [Finset.mem_Ico, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
        add_eq_zero_iff_eq_neg]
      exact ⟨fun ⟨k, ⟨hk1, hkn⟩, hr⟩ ↦ ⟨k, hk1, hkn, hr⟩,
        fun ⟨k, hk1, hkn, hr⟩ ↦ ⟨k, ⟨hk1, hkn⟩, hr⟩⟩
    have hq_eval : q.eval r =
        (Polynomial.X ^ 2 - Polynomial.C (2 * (m : ℝ) + 2 * (n : ℝ) - 6) * Polynomial.X +
          Polynomial.C (3 * (m : ℝ) * (n : ℝ) - 8 * (m : ℝ) - 4 * (n : ℝ) + 8)).eval r := rfl
    rw [← hq_eval, hpow, hprod]
    constructor
    · rintro ((hq | ⟨hr, hm1⟩) | hcyc)
      · exact Or.inl hq
      · exact Or.inr (Or.inl ⟨hm1, hr⟩)
      · exact Or.inr (Or.inr hcyc)
    · rintro (hq | ⟨hm1, hr⟩ | hcyc)
      · exact Or.inl (Or.inl hq)
      · exact Or.inl (Or.inr ⟨hr, hm1⟩)
      · exact Or.inr hcyc
  rw [Matrix.hasIntegralSpectrum_iff]
  constructor
  · intro hint
    have hcos : n = 3 ∨ n = 4 ∨ n = 6 := by
      refine (forall_Ico_two_mul_cos_isInt_iff hn).mp fun k hk1 hkn ↦ ?_
      have hmem := (hroots (-(2 + 2 * Real.cos (2 * Real.pi * (k : ℝ) / (n : ℝ))))).mpr
        (Or.inr (Or.inr ⟨k, hk1, hkn, rfl⟩))
      obtain ⟨z, hz⟩ := hint _ hmem
      exact ⟨-z - 2, by push_cast; linarith⟩
    refine ⟨hcos, ?_⟩
    let r₁ : ℝ := (b + Real.sqrt (b ^ 2 - 4 * c)) / 2
    let r₂ : ℝ := (b - Real.sqrt (b ^ 2 - 4 * c)) / 2
    have hr₁_root : q.IsRoot r₁ := (isRoot_quad_iff hd_pos).mpr (Or.inl rfl)
    have hr₂_root : q.IsRoot r₂ := (isRoot_quad_iff hd_pos).mpr (Or.inr rfl)
    obtain ⟨z₁, hz₁⟩ := hint r₁ ((hroots r₁).mpr (Or.inl hr₁_root))
    obtain ⟨z₂, hz₂⟩ := hint r₂ ((hroots r₂).mpr (Or.inl hr₂_root))
    have hdiff_int : Real.sqrt (b ^ 2 - 4 * c) = ((z₁ - z₂ : ℤ) : ℝ) := by
      have : r₁ - r₂ = Real.sqrt (b ^ 2 - 4 * c) := by dsimp [r₁, r₂]; ring
      push_cast; linarith
    have hsum_even : Even (z₁ - z₂) := by
      have hsum : ((z₁ + z₂ : ℤ) : ℝ) = b := by
        have : r₁ + r₂ = b := by dsimp [r₁, r₂]; ring
        push_cast; linarith
      have hb_even : ((z₁ + z₂ : ℤ) : ℝ) = ((2 * (m : ℤ) + 2 * (n : ℤ) - 6 : ℤ) : ℝ) := by
        dsimp [b] at hsum
        rw [hsum]
        push_cast
        ring
      have hzi : z₁ + z₂ = 2 * (m : ℤ) + 2 * (n : ℤ) - 6 := by exact_mod_cast hb_even
      exact ⟨(m : ℤ) + (n : ℤ) - 3 - z₂, by omega⟩
    obtain ⟨s, hs⟩ := hsum_even
    have hsq_eq : 4 * (((m : ℝ) + (n : ℝ) - 3) ^ 2 -
        (3 * (m : ℝ) * (n : ℝ) - 8 * (m : ℝ) - 4 * (n : ℝ) + 8)) = (2 * (s : ℝ)) ^ 2 := by
      have hid : b ^ 2 - 4 * c =
          4 * (((m : ℝ) + (n : ℝ) - 3) ^ 2 -
            (3 * (m : ℝ) * (n : ℝ) - 8 * (m : ℝ) - 4 * (n : ℝ) + 8)) := by
        dsimp [b, c]; ring
      rw [← hid, ← Real.sq_sqrt hd_pos, hdiff_int, hs]
      push_cast; ring
    exact ⟨s, by linarith⟩
  · rintro ⟨hn', ⟨s, hs⟩⟩ r hr
    rcases (hroots r).mp hr with hq | ⟨_, rfl⟩ | ⟨k, _, _, rfl⟩
    · have hdisc : b ^ 2 - 4 * c = (2 * (s : ℝ)) ^ 2 := by
        have hid : b ^ 2 - 4 * c =
            4 * (((m : ℝ) + (n : ℝ) - 3) ^ 2 -
              (3 * (m : ℝ) * (n : ℝ) - 8 * (m : ℝ) - 4 * (n : ℝ) + 8)) := by
          dsimp [b, c]; ring
        rw [hid, hs]; ring
      rw [isRoot_quad_iff hd_pos, hdisc, Real.sqrt_sq_eq_abs] at hq
      have habs : |(2 * (s : ℝ))| = 2 * ((|s| : ℤ) : ℝ) := by
        rw [abs_mul, abs_of_nonneg (by positivity), Int.cast_abs.symm]
      rcases hq with h | h
      · refine ⟨(m : ℤ) + (n : ℤ) - 3 + |s|, ?_⟩
        dsimp [b] at h
        rw [habs] at h
        have hgoal : (((m : ℤ) + (n : ℤ) - 3 + |s| : ℤ) : ℝ) =
            (m : ℝ) + (n : ℝ) - 3 + ((|s| : ℤ) : ℝ) := by
          push_cast; rfl
        rw [hgoal]
        linarith
      · refine ⟨(m : ℤ) + (n : ℤ) - 3 - |s|, ?_⟩
        dsimp [b] at h
        rw [habs] at h
        have hgoal : (((m : ℤ) + (n : ℤ) - 3 - |s| : ℤ) : ℝ) =
            (m : ℝ) + (n : ℝ) - 3 - ((|s| : ℤ) : ℝ) := by
          push_cast; rfl
        rw [hgoal]
        linarith
    · exact ⟨-2, by norm_num⟩
    · obtain ⟨z, hz⟩ := (forall_two_mul_cos_isInt_iff hn).mpr hn' k
      exact ⟨-(2 + z), by push_cast; linarith⟩

/-- Lemma `\ref{l5}`: exact characteristic polynomial of `D(EGW(a,m,n))` for `1 ≤ a`, `1 ≤ m`,
and `3 ≤ n`. -/
theorem charpoly_distanceMatrix_extendedGeneralizedWheelGraph {a m n : ℕ} (ha : 1 ≤ a)
    (hm : 1 ≤ m) (hn : 3 ≤ n) :
    ((extendedGeneralizedWheelGraph a m n).distanceMatrix ℝ).charpoly =
      (Polynomial.X ^ 2 - Polynomial.C (2 * ((a * m : ℕ) : ℝ) + 2 * (n : ℝ) - 6) * Polynomial.X +
        Polynomial.C (3 * ((a * m : ℕ) : ℝ) * (n : ℝ) - 8 * ((a * m : ℕ) : ℝ) -
          4 * (n : ℝ) + 8)) *
        (Polynomial.X + Polynomial.C 2) ^ (a * m - 1) *
        ∏ k ∈ Finset.Ico 1 n,
          (Polynomial.X + Polynomial.C (2 + 2 * Real.cos (2 * Real.pi * (k : ℝ) / (n : ℝ)))) := by
  have hre :
      ((extendedGeneralizedWheelGraph a m n).distanceMatrix ℝ).reindex
          (extendedGeneralizedWheelIso a m n) (extendedGeneralizedWheelIso a m n) =
        (generalizedWheelGraph (a * m) n).distanceMatrix ℝ :=
    (extendedGeneralizedWheelIso a m n).reindex_distanceMatrix ℝ
  rw [← charpoly_distanceMatrix_generalizedWheelGraph (Nat.mul_pos ha hm) hn, ← hre,
    Matrix.charpoly_reindex]

/-- Integral-spectrum equivalence for `D(EGW(a,m,n))` (`1 ≤ a`, `1 ≤ m`, `3 ≤ n`). -/
theorem hasIntegralSpectrum_distanceMatrix_extendedGeneralizedWheelGraph_iff {a m n : ℕ}
    (ha : 1 ≤ a) (hm : 1 ≤ m) (hn : 3 ≤ n) :
    ((extendedGeneralizedWheelGraph a m n).distanceMatrix ℝ).HasIntegralSpectrum ↔
      ((generalizedWheelGraph (a * m) n).distanceMatrix ℝ).HasIntegralSpectrum := by
  have hcp :
      ((extendedGeneralizedWheelGraph a m n).distanceMatrix ℝ).charpoly =
        ((generalizedWheelGraph (a * m) n).distanceMatrix ℝ).charpoly := by
    rw [charpoly_distanceMatrix_extendedGeneralizedWheelGraph ha hm hn,
      charpoly_distanceMatrix_generalizedWheelGraph (Nat.mul_pos ha hm) hn]
  exact Matrix.hasIntegralSpectrum_iff_of_charpoly_eq hcp

end GraphSpectra

end Papers.arxiv_2603_07232
