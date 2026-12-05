module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marc Aurèle Gilles and Heather Wilber, "Low-Rank Approximation by Randomly Pivoted LU",
arXiv:2601.22344, https://arxiv.org/abs/2601.22344. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2601_22344.Defs
public import Papers.arxiv_2601_22344.SimplexDynamics

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Spectral Reduction and Asymptotic Trace Ratio of Iterated `phiMap`

This module links the matrix-valued iteration `phiMap^[k] C` for a complex positive semidefinite
matrix `C : Matrix n n ℂ` to the diagonal simplex dynamical system of `SimplexDynamics.lean`,
proving Proposition `prop:trace_ratio`, the rank `≥ 3` exponential
bound blowup (`2 ^ k * tr (Phi^[k] C) → +∞`), and the rank `≤ 1` extinction behavior.

## Main declarations

- `phiMap_diagonal`: exact diagonal matrix action of `phiMap` on real vectors.
- `phiMap_iter_diagonal`: exact diagonal action of `phiMap^[k]` via `diagPhiStep^[k]`.
- `phiMap_iter_posSemidef`: `phiMap^[k]` preserves positive semidefiniteness.
- `phiMap_iter_spectral`: spectral unitary conjugation of `phiMap^[k] C`.
- `trace_phiMap_iter_eq`: exact trace equality
  `((phiMap^[k] C).trace).re = ∑ i, diagPhiStep^[k] eig i`.
- `tendsto_trace_phiMap_iter_ratio`: asymptotic trace ratio
  `((phiMap^[k+1] C).trace).re / ((phiMap^[k] C).trace).re → 1 - 1 / (C.rank : ℝ)` for
  `2 ≤ C.rank`.
- `tendsto_complex_trace_phiMap_iter_ratio`: complex trace ratio limit.
- `tendsto_two_pow_mul_trace_phiMap_iter_of_three_le`: divergence of
  `2 ^ k * ((phiMap^[k] C).trace).re` to `+∞` for `3 ≤ C.rank`.
- `phiMap_eq_zero_of_rank_le_one`: rank `≤ 1` extinction `phiMap C = 0`.

## Source correspondence

- `\label{prop:trace_ratio}` / `\label{eq:trace_ratio_2}` / `\label{sec:dynamics_proofs}`
  (`paper.tex`, lines 486–498 and 1271–1325, `arXiv:2601.22344v1`):
  `tendsto_trace_phiMap_iter_ratio`, `tendsto_complex_trace_phiMap_iter_ratio`,
  `tendsto_two_pow_mul_trace_phiMap_iter_of_three_le`, `phiMap_eq_zero_of_rank_le_one`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter
open scoped ComplexOrder Matrix MatrixOrder Topology

namespace Papers.arxiv_2601_22344

section SpectralReduction

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- On a real diagonal matrix `Matrix.diagonal (fun i ↦ (d i : ℂ))`, `phiMap` acts by
`diagPhiStep` on the diagonal vector `d`. -/
theorem phiMap_diagonal (d : n → ℝ) :
    phiMap (Matrix.diagonal fun i ↦ (d i : ℂ)) =
      Matrix.diagonal fun i ↦ (diagPhiStep d i : ℂ) := by
  have htr : (Matrix.diagonal fun i ↦ (d i : ℂ)).trace = ((∑ i, d i : ℝ) : ℂ) := by
    simp [Matrix.trace_diagonal]
  by_cases hsum : ∑ i, d i = 0
  · have htr0 : (Matrix.diagonal fun i ↦ (d i : ℂ)).trace = 0 := by rw [htr, hsum]; simp
    rw [phiMap_eq_zero_of_trace_eq_zero htr0, diagPhiStep_of_sum_eq_zero hsum]
    ext i j; simp
  · have htr_ne : (Matrix.diagonal fun i ↦ (d i : ℂ)).trace ≠ 0 := by
      rw [htr]; exact Complex.ofReal_ne_zero.mpr hsum
    rw [phiMap_eq_sub htr_ne, htr, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq,
        smul_eq_mul, diagPhiStep_apply_of_sum_ne_zero hsum]
      push_cast
      ring
    · simp [hij]

/-- Iterating `phiMap` `k` times on a real diagonal matrix equals the diagonal matrix of
`diagPhiStep^[k] d`. -/
theorem phiMap_iter_diagonal (d : n → ℝ) (k : ℕ) :
    phiMap^[k] (Matrix.diagonal fun i ↦ (d i : ℂ)) =
      Matrix.diagonal fun i ↦ (diagPhiStep^[k] d i : ℂ) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, phiMap_diagonal]
    simp only [Function.iterate_succ_apply']

/-- Iterates of `phiMap` commute with conjugation by any unitary matrix. -/
theorem phiMap_iter_conj_unitary (U : Matrix.unitaryGroup n ℂ) (C : Matrix n n ℂ) (k : ℕ) :
    phiMap^[k] ((U : Matrix n n ℂ) * C * (U : Matrix n n ℂ)ᴴ) =
      (U : Matrix n n ℂ) * phiMap^[k] C * (U : Matrix n n ℂ)ᴴ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, phiMap_conj_unitary]
    simp only [Function.iterate_succ_apply']

omit [DecidableEq n] in
/-- Iterates of `phiMap` preserve positive semidefiniteness. -/
theorem phiMap_iter_posSemidef {C : Matrix n n ℂ} (hC : C.PosSemidef) (k : ℕ) :
    (phiMap^[k] C).PosSemidef := by
  induction k with
  | zero => exact hC
  | succ k ih => rw [Function.iterate_succ_apply']; exact phiMap_posSemidef ih

/-- Spectral reduction of `phiMap^[k] C`: if `C` is positive semidefinite with eigenvector unitary
`U = hC.isHermitian.eigenvectorUnitary` and eigenvalues `eig = hC.isHermitian.eigenvalues`, then
`phiMap^[k] C = U * diagonal (diagPhiStep^[k] eig) * Uᴴ`. -/
theorem phiMap_iter_spectral {C : Matrix n n ℂ} (hC : C.PosSemidef) (k : ℕ) :
    phiMap^[k] C =
      (hC.isHermitian.eigenvectorUnitary : Matrix n n ℂ) *
        (Matrix.diagonal fun i ↦ (diagPhiStep^[k] hC.isHermitian.eigenvalues i : ℂ)) *
        (hC.isHermitian.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
  have hspec :
      C = (hC.isHermitian.eigenvectorUnitary : Matrix n n ℂ) *
        (Matrix.diagonal fun i ↦ (hC.isHermitian.eigenvalues i : ℂ)) *
        (hC.isHermitian.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
    conv_lhs => rw [hC.isHermitian.spectral_theorem, Unitary.conjStarAlgAut_apply]
    rfl
  conv_lhs => rw [hspec]
  rw [phiMap_iter_conj_unitary, phiMap_iter_diagonal]

/-- Exact complex trace identity for `phiMap^[k] C`. -/
theorem trace_phiMap_iter_eq_ofReal {C : Matrix n n ℂ} (hC : C.PosSemidef) (k : ℕ) :
    (phiMap^[k] C).trace = ((∑ i, diagPhiStep^[k] hC.isHermitian.eigenvalues i : ℝ) : ℂ) := by
  have hU :
      (hC.isHermitian.eigenvectorUnitary : Matrix n n ℂ)ᴴ *
        (hC.isHermitian.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp hC.isHermitian.eigenvectorUnitary.property
  rw [phiMap_iter_spectral hC k, Matrix.trace_mul_cycle, hU, Matrix.one_mul, Matrix.trace_diagonal]
  push_cast
  rfl

/-- Exact real-part trace identity:
`((phiMap^[k] C).trace).re = ∑ i, diagPhiStep^[k] hC.isHermitian.eigenvalues i`. -/
theorem trace_phiMap_iter_eq {C : Matrix n n ℂ} (hC : C.PosSemidef) (k : ℕ) :
    ((phiMap^[k] C).trace).re = ∑ i, diagPhiStep^[k] hC.isHermitian.eigenvalues i := by
  rw [trace_phiMap_iter_eq_ofReal hC k, Complex.ofReal_re]

private lemma card_pos_eigenvalues_eq_rank {C : Matrix n n ℂ} (hC : C.PosSemidef) :
    (Finset.univ.filter (fun i : n ↦ 0 < hC.isHermitian.eigenvalues i)).card = C.rank := by
  rw [hC.isHermitian.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨ne_of_gt, fun hne ↦ lt_of_le_of_ne (hC.eigenvalues_nonneg i) (Ne.symm hne)⟩

end SpectralReduction

section MainResults

variable {n : Type*} [Fintype n]

/-- **Asymptotic trace ratio**:
for any complex positive semidefinite matrix `C : Matrix n n ℂ` with `2 ≤ C.rank`,
`((phiMap^[k + 1] C).trace).re / ((phiMap^[k] C).trace).re → 1 - 1 / (C.rank : ℝ)` as `k → ∞`. -/
theorem tendsto_trace_phiMap_iter_ratio {C : Matrix n n ℂ} (hC : C.PosSemidef) (hr : 2 ≤ C.rank) :
    Tendsto (fun k ↦ ((phiMap^[k + 1] C).trace).re / ((phiMap^[k] C).trace).re)
      atTop (𝓝 (1 - 1 / (C.rank : ℝ))) := by
  classical
  have hlim := tendsto_diagPhiStep_sum_ratio_of_nonneg (hC.eigenvalues_nonneg)
    (by simpa only [card_pos_eigenvalues_eq_rank hC] using hr)
  rw [card_pos_eigenvalues_eq_rank hC] at hlim
  simpa only [trace_phiMap_iter_eq hC] using hlim

/-- **Complex trace ratio limit**:
for any complex positive semidefinite matrix `C : Matrix n n ℂ` with `2 ≤ C.rank`,
`(phiMap^[k + 1] C).trace / (phiMap^[k] C).trace → (1 - 1 / (C.rank : ℝ) : ℝ)` in `ℂ`. -/
theorem tendsto_complex_trace_phiMap_iter_ratio {C : Matrix n n ℂ} (hC : C.PosSemidef)
    (hr : 2 ≤ C.rank) :
    Tendsto (fun k ↦ (phiMap^[k + 1] C).trace / (phiMap^[k] C).trace)
      atTop (𝓝 ((1 - 1 / (C.rank : ℝ) : ℝ) : ℂ)) := by
  have hlim := (Complex.continuous_ofReal.tendsto (1 - 1 / (C.rank : ℝ))).comp
    (tendsto_trace_phiMap_iter_ratio hC hr)
  refine hlim.congr fun k ↦ ?_
  classical
  dsimp only [Function.comp_def]
  rw [trace_phiMap_iter_eq_ofReal hC (k + 1), trace_phiMap_iter_eq_ofReal hC k,
    Complex.ofReal_re, Complex.ofReal_re, Complex.ofReal_div]

/-- **Rank `≥ 3` exponential bound blowup** (Section 3.3, line 498): for any complex positive
semidefinite matrix `C : Matrix n n ℂ` with `3 ≤ C.rank`, `2 ^ k * ((phiMap^[k] C).trace).re → +∞`
as `k → ∞`. -/
theorem tendsto_two_pow_mul_trace_phiMap_iter_of_three_le {C : Matrix n n ℂ} (hC : C.PosSemidef)
    (hr : 3 ≤ C.rank) :
    Tendsto (fun k ↦ (2 : ℝ) ^ k * ((phiMap^[k] C).trace).re) atTop atTop := by
  classical
  have hdiv := tendsto_two_pow_mul_sum_diagPhiStep_of_three_le (hC.eigenvalues_nonneg)
    (by simpa only [card_pos_eigenvalues_eq_rank hC] using hr)
  simpa only [trace_phiMap_iter_eq hC] using hdiv

/-- **Rank `≤ 1` extinction**: for any complex positive semidefinite matrix `C : Matrix n n ℂ`
with `C.rank ≤ 1`, `phiMap C = 0`. -/
theorem phiMap_eq_zero_of_rank_le_one {C : Matrix n n ℂ} (hC : C.PosSemidef) (hr : C.rank ≤ 1) :
    phiMap C = 0 := by
  classical
  have hspec :
      C = (hC.isHermitian.eigenvectorUnitary : Matrix n n ℂ) *
        (Matrix.diagonal fun i ↦ (hC.isHermitian.eigenvalues i : ℂ)) *
        (hC.isHermitian.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
    conv_lhs => rw [hC.isHermitian.spectral_theorem, Unitary.conjStarAlgAut_apply]
    rfl
  have hcard : (Finset.univ.filter (fun i : n ↦ 0 < hC.isHermitian.eigenvalues i)).card ≤ 1 := by
    rwa [card_pos_eigenvalues_eq_rank hC]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
  · have hzero : ∀ i : n, hC.isHermitian.eigenvalues i = 0 := fun i ↦ by
      have hnot : i ∉ Finset.univ.filter (fun j : n ↦ 0 < hC.isHermitian.eigenvalues j) := by
        rw [Finset.card_eq_zero.mp h0]; exact Finset.notMem_empty i
      exact le_antisymm (not_lt.mp fun hlt ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩))
        (hC.eigenvalues_nonneg i)
    have hC0 : C = 0 := by rw [hspec]; simp [hzero]
    rw [hC0, phiMap_zero]
  · have hdiag : diagPhiStep hC.isHermitian.eigenvalues = 0 :=
      diagPhiStep_eq_zero_of_card_pos_eq_one hC.eigenvalues_nonneg h1
    conv_lhs => rw [hspec]
    rw [phiMap_conj_unitary, phiMap_diagonal, hdiag]
    ext i j
    simp

end MainResults

end Papers.arxiv_2601_22344

end
