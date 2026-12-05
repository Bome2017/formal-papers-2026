/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald R. Coifman, Jacques Peyrière,
   "Blaschke products and unwinding in higher dimensions", arXiv:2603.07258,
   https://arxiv.org/abs/2603.07258. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_07258.BlaschkeProducts
public import Papers.arxiv_2603_07258.MalmquistTakenaka
public import Papers.arxiv_2603_07258.MobiusProjections

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact

/-!
# First Unwinding Expansion and Topologies on Admissible Polynomials

Formalization of Section 6.1 ("A first expansion") and the topological continuity lemmas on `𝒫_d`
used by the adaptive and less-greedy unwinding algorithms of Section 6.2–6.3 in Ronald R. Coifman
and Jacques Peyrière, *Blaschke products and unwinding in higher dimensions* (`arXiv:2603.07258`),
under standard Lean axioms.

## Main declarations

* `hasSum_of_pairwise_orthogonal_of_tendsto`, `summable_of_pairwise_orthogonal_of_norm_sq`:
  Hilbert-space unconditional summability from pairwise orthogonality and `ℓ²` norm bounds.
* `firstUnwindingRem`, `firstUnwindingPiece`, `firstUnwindingTerm`,
  `firstUnwinding_telescoping`, `firstUnwinding_pairwise_orthogonal`, `firstUnwinding_hasSum`:
  Section 6.1 recursive unwinding, finite telescoping identity, pairwise orthogonality, and `H²_d`
  convergence `f = ∑_{n ≥ 0} (∏_{j < n} B_j) g_n` whenever `∑ (1 - ‖α(P_n)‖) = ∞`.
* `mvPolyCoeffTopology`, `admissiblePolyCoeffTopology`, `admissiblePolyStratifiedTopology`:
  coefficientwise and multidegree-stratified topologies on `𝒫_d`.
* `continuous_alpha_stratified`, `continuous_blaschkeBoundary_stratified`,
  `continuous_invPolyBoundary_stratified`, `continuous_blaschkeMulOp_stratified`,
  `continuous_norm_starProjection_blaschkeSubspace_stratified`,
  `continuous_invPolyElem_stratified`, `continuous_nu_stratified`,
  `not_summable_of_range_subset_compact`: continuity and compactness consequences on `𝒫_d`.

## Source correspondence

Corresponds to Section 6.1 and the compactness setup of Sections 6.2–6.3 of `Blaschke-nD.tex`
(`arXiv:2603.07258`, lines 410–435).

## Formalization Notes

None in Section 6.1; see `Papers/arxiv_2603_07258/Unwindings.lean` and
`README.md#formalization-notes` for discrepancies in Sections 6.2–6.3.
-/

public section

open Filter MeasureTheory Topology
open scoped ComplexConjugate ENNReal InnerProductSpace

namespace Papers.arxiv_2603_07258

/-! ### Section 1: Hilbert-space orthogonality helpers -/

/-- Pythagorean identity for a finite sum of pairwise orthogonal vectors in a complex inner product
space. -/
theorem norm_sq_sum_of_pairwise_orthogonal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {ι : Type*} {u : ι → E}
    (horth : Pairwise fun i j ↦ ⟪u i, u j⟫_ℂ = 0) (s : Finset ι) :
    ‖∑ i ∈ s, u i‖ ^ 2 = ∑ i ∈ s, ‖u i‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, norm_add_sq (𝕜 := ℂ), ih]
    have h0 : ⟪u a, ∑ i ∈ s, u i⟫_ℂ = 0 := by
      rw [inner_sum]
      exact Finset.sum_eq_zero fun i hi ↦ horth (fun h : a = i ↦ ha (h ▸ hi))
    rw [h0, map_zero, mul_zero, add_zero]

/-- For a pairwise orthogonal sequence `u : ℕ → E` whose partial sums converge to `f`, `HasSum u f`
holds unconditionally in the Hilbert space `E`. -/
theorem hasSum_of_pairwise_orthogonal_of_tendsto {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {u : ℕ → E} {f : E}
    (horth : Pairwise fun m n ↦ ⟪u m, u n⟫_ℂ = 0)
    (htend : Tendsto (fun n ↦ ∑ j ∈ Finset.range n, u j) atTop (𝓝 f)) :
    HasSum u f := by
  have hbound : ∀ n : ℕ, ∑ j ∈ Finset.range n, ‖u j‖ ^ 2 ≤ ‖f‖ ^ 2 := fun n ↦ by
    have hdiff : ∀ k : ℕ, n ≤ k → ‖∑ j ∈ Finset.range n, u j‖ ^ 2 ≤
        ‖∑ j ∈ Finset.range k, u j‖ ^ 2 := fun k hnk ↦ by
      rw [norm_sq_sum_of_pairwise_orthogonal horth, norm_sq_sum_of_pairwise_orthogonal horth]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hnk) fun _ _ _ ↦ sq_nonneg _
    have hlim : Tendsto (fun k ↦ ‖∑ j ∈ Finset.range k, u j‖ ^ 2) atTop (𝓝 (‖f‖ ^ 2)) :=
      (continuous_norm.pow 2).continuousAt.tendsto.comp htend
    rw [← norm_sq_sum_of_pairwise_orthogonal horth]
    exact ge_of_tendsto hlim (eventually_atTop.mpr ⟨n, hdiff⟩)
  have hsum_sq : Summable (fun j : ℕ ↦ ‖u j‖ ^ 2) :=
    summable_of_sum_range_le (fun _ ↦ sq_nonneg _) hbound
  rw [HasSum]
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  have hε2 : 0 < (ε / 2) ^ 2 := sq_pos_of_pos (half_pos hε)
  obtain ⟨s₀, hs₀⟩ := Metric.tendsto_atTop.mp hsum_sq.hasSum ((ε / 2) ^ 2) hε2
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp htend (ε / 2) (half_pos hε)
  let N : ℕ := max N₁ (s₀.sup id + 1)
  have hs₀_sub : s₀ ⊆ Finset.range N := fun j hj ↦ by
    rw [Finset.mem_range]
    have hle : j ≤ s₀.sup id := Finset.le_sup (f := id) hj
    omega
  refine ⟨Finset.range N, fun s hs ↦ ?_⟩
  have hdist1 : dist (∑ j ∈ Finset.range N, u j) f < ε / 2 := hN₁ N (le_max_left _ _)
  have hdiff_sub : ∑ j ∈ s, u j - ∑ j ∈ Finset.range N, u j = ∑ j ∈ s \ Finset.range N, u j := by
    rw [← Finset.sum_sdiff hs, add_sub_cancel_right]
  have hdist2 : dist (∑ j ∈ s, u j) (∑ j ∈ Finset.range N, u j) < ε / 2 := by
    rw [dist_eq_norm, hdiff_sub]
    have hsq : ‖∑ j ∈ s \ Finset.range N, u j‖ ^ 2 < (ε / 2) ^ 2 := by
      rw [norm_sq_sum_of_pairwise_orthogonal horth]
      have hsub_s : ∑ j ∈ s \ Finset.range N, ‖u j‖ ^ 2 =
          (∑ j ∈ s, ‖u j‖ ^ 2) - ∑ j ∈ Finset.range N, ‖u j‖ ^ 2 := by
        rw [← Finset.sum_sdiff hs, add_sub_cancel_right]
      have hle_tsum : ∑ j ∈ s, ‖u j‖ ^ 2 ≤ ∑' j, ‖u j‖ ^ 2 :=
        hsum_sq.sum_le_tsum s fun _ _ ↦ sq_nonneg _
      have hclose := hs₀ (Finset.range N) hs₀_sub
      rw [Real.dist_eq, abs_lt] at hclose
      linarith
    nlinarith [norm_nonneg (∑ j ∈ s \ Finset.range N, u j), half_pos hε]
  calc dist (∑ j ∈ s, u j) f
      ≤ dist (∑ j ∈ s, u j) (∑ j ∈ Finset.range N, u j) +
          dist (∑ j ∈ Finset.range N, u j) f := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hdist2 hdist1
    _ = ε := add_halves ε

/-- In a complete complex inner product space, a pairwise orthogonal sequence `u : ℕ → E` with
`Summable (fun n ↦ ‖u n‖ ^ 2)` is unconditionally summable. -/
theorem summable_of_pairwise_orthogonal_of_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {u : ℕ → E}
    (horth : Pairwise fun m n ↦ ⟪u m, u n⟫_ℂ = 0)
    (hsum_sq : Summable (fun n : ℕ ↦ ‖u n‖ ^ 2)) :
    Summable u := by
  have hcauchy : CauchySeq (fun n ↦ ∑ j ∈ Finset.range n, u j) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hsum_sq.hasSum.tendsto_sum_nat (ε ^ 2 / 2)
      (half_pos (sq_pos_of_pos hε))
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    wlog hmn : m ≤ n generalizing m n
    · rw [dist_comm]; exact this n hn m hm (le_of_not_ge hmn)
    rw [dist_eq_norm, show ∑ j ∈ Finset.range m, u j - ∑ j ∈ Finset.range n, u j =
        -(∑ j ∈ Finset.Ico m n, u j) by rw [← Finset.sum_range_add_sum_Ico _ hmn]; abel,
      norm_neg]
    have hsq : ‖∑ j ∈ Finset.Ico m n, u j‖ ^ 2 < ε ^ 2 := by
      rw [norm_sq_sum_of_pairwise_orthogonal horth,
        show ∑ j ∈ Finset.Ico m n, ‖u j‖ ^ 2 =
          (∑ j ∈ Finset.range n, ‖u j‖ ^ 2) - ∑ j ∈ Finset.range m, ‖u j‖ ^ 2 by
            rw [← Finset.sum_range_add_sum_Ico _ hmn, add_sub_cancel_left]]
      have h1 := hN m hm; have h2 := hN n hn
      rw [Real.dist_eq, abs_lt] at h1 h2; linarith
    nlinarith [norm_nonneg (∑ j ∈ Finset.Ico m n, u j)]
  obtain ⟨S, hS⟩ := cauchySeq_tendsto_of_complete hcauchy
  exact (hasSum_of_pairwise_orthogonal_of_tendsto horth hS).summable

/-- For a closed subspace `V = range S` of a linear isometry `S`, if `x ∈ V` then `S (S* x) = x`. -/
theorem eq_isometry_adjoint_of_mem_range {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {S : E →L[ℂ] E} (hS : Isometry S)
    {x : E} (hx : x ∈ LinearMap.range S.toLinearMap) :
    S (ContinuousLinearMap.adjoint S x) = x := by
  rcases hx with ⟨y, rfl⟩
  have hSy : ContinuousLinearMap.adjoint S (S y) = y := by
    simpa [ContinuousLinearMap.comp_apply] using congrArg (fun T : E →L[ℂ] E ↦ T y)
      ((ContinuousLinearMap.isometry_iff_adjoint_comp_self S).mp hS)
  simp only [ContinuousLinearMap.coe_coe, hSy]

/-! ### Section 2: Section 6.1 ("A first expansion") -/

/-- Section 6.1 ("A first expansion"): recursive remainder sequence `(f_n)` given by `f_0 = f` and
`f_{n+1} = B_n* (f_n - g_n)` (equivalently `(f_n - g_n) / B_n`). -/
noncomputable def firstUnwindingRem {d : ℕ} (P : ℕ → AdmissiblePoly d)
    (f : HardyPolydisk d) : ℕ → HardyPolydisk d
  | 0 => f
  | n + 1 => ContinuousLinearMap.adjoint (blaschkeMulOp (P n))
      (firstUnwindingRem P f n -
        (blaschkeSubspace (P n))ᗮ.starProjection (firstUnwindingRem P f n))

/-- Section 6.1 ("A first expansion"): projected pieces `g_n = proj(f_n, (B_n H²_d)ᗮ)`. -/
noncomputable def firstUnwindingPiece {d : ℕ} (P : ℕ → AdmissiblePoly d)
    (f : HardyPolydisk d) (n : ℕ) : HardyPolydisk d :=
  (blaschkeSubspace (P n))ᗮ.starProjection (firstUnwindingRem P f n)

/-- Section 6.1 ("A first expansion"): the `n`-th orthogonal summand `(∏_{j < n} B_j) g_n`. -/
noncomputable def firstUnwindingTerm {d : ℕ} (P : ℕ → AdmissiblePoly d)
    (f : HardyPolydisk d) (n : ℕ) : HardyPolydisk d :=
  partialBlaschkeOp P n (firstUnwindingPiece P f n)

@[simp]
theorem firstUnwindingRem_zero {d : ℕ} (P : ℕ → AdmissiblePoly d) (f : HardyPolydisk d) :
    firstUnwindingRem P f 0 = f := by rfl

theorem firstUnwindingRem_succ {d : ℕ} (P : ℕ → AdmissiblePoly d) (f : HardyPolydisk d) (n : ℕ) :
    firstUnwindingRem P f (n + 1) =
      ContinuousLinearMap.adjoint (blaschkeMulOp (P n))
        (firstUnwindingRem P f n - firstUnwindingPiece P f n) := by rfl

theorem firstUnwindingPiece_def {d : ℕ} (P : ℕ → AdmissiblePoly d) (f : HardyPolydisk d) (n : ℕ) :
    firstUnwindingPiece P f n =
      (blaschkeSubspace (P n))ᗮ.starProjection (firstUnwindingRem P f n) := by rfl

theorem firstUnwindingTerm_def {d : ℕ} (P : ℕ → AdmissiblePoly d) (f : HardyPolydisk d) (n : ℕ) :
    firstUnwindingTerm P f n = partialBlaschkeOp P n (firstUnwindingPiece P f n) := by rfl

/-- Step identity `f_n = g_n + B_n f_{n+1}` in Section 6.1. -/
theorem firstUnwinding_step {d : ℕ} (P : ℕ → AdmissiblePoly d) (f : HardyPolydisk d) (n : ℕ) :
    firstUnwindingRem P f n =
      firstUnwindingPiece P f n + blaschkeMulOp (P n) (firstUnwindingRem P f (n + 1)) := by
  have hmem : firstUnwindingRem P f n - firstUnwindingPiece P f n ∈
      LinearMap.range (blaschkeMulOp (P n)).toLinearMap := by
    have hsub : firstUnwindingRem P f n - firstUnwindingPiece P f n =
        (blaschkeSubspace (P n)).starProjection (firstUnwindingRem P f n) := by
      rw [firstUnwindingPiece_def, Submodule.starProjection_orthogonal_val, sub_sub_cancel]
    rw [hsub]
    exact (mem_blaschkeSubspace_iff (P n) _).mp (Submodule.starProjection_apply_mem _ _)
  rw [firstUnwindingRem_succ, eq_isometry_adjoint_of_mem_range (blaschkeMulOp_isometry (P n)) hmem,
    add_sub_cancel]

/-- Finite telescoping identity of Section 6.1:
`f = ∑_{j < n} (∏_{i < j} B_i) g_j + (∏_{i < n} B_i) f_n`. -/
theorem firstUnwinding_telescoping {d : ℕ} (P : ℕ → AdmissiblePoly d)
    (f : HardyPolydisk d) (n : ℕ) :
    f = (∑ j ∈ Finset.range n, firstUnwindingTerm P f j) +
      partialBlaschkeOp P n (firstUnwindingRem P f n) := by
  induction n with
  | zero => simp [partialBlaschkeOp_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ, add_assoc, firstUnwindingTerm_def, partialBlaschkeOp_succ,
      ContinuousLinearMap.comp_apply, ← map_add, ← firstUnwinding_step P f n]
    exact ih

/-- Each term `firstUnwindingTerm P f n` belongs to `B_n H²_d`. -/
theorem firstUnwindingTerm_mem_partialBlaschkeSubspace {d : ℕ} (P : ℕ → AdmissiblePoly d)
    (f : HardyPolydisk d) (n : ℕ) :
    firstUnwindingTerm P f n ∈ partialBlaschkeSubspace P n :=
  (mem_partialBlaschkeSubspace_iff P n _).mpr ⟨firstUnwindingPiece P f n, rfl⟩

/-- Each term `firstUnwindingTerm P f n` is orthogonal to `B_{n+1} H²_d`. -/
theorem firstUnwindingTerm_mem_orthogonal_succ {d : ℕ} (P : ℕ → AdmissiblePoly d)
    (f : HardyPolydisk d) (n : ℕ) :
    firstUnwindingTerm P f n ∈ (partialBlaschkeSubspace P (n + 1))ᗮ := by
  rw [Submodule.mem_orthogonal]; intro u hu
  rcases (mem_partialBlaschkeSubspace_iff P (n + 1) u).mp hu with ⟨g, rfl⟩
  rw [partialBlaschkeOp_succ, ContinuousLinearMap.comp_apply, firstUnwindingTerm_def,
    inner_partialBlaschkeOp, firstUnwindingPiece_def]
  exact (Submodule.mem_orthogonal _ _).mp
    (Submodule.starProjection_apply_mem (blaschkeSubspace (P n))ᗮ (firstUnwindingRem P f n))
    _ (blaschkeMulOp_mem_blaschkeSubspace (P n) g)

/-- Pairwise orthogonality of the summands `(∏_{i < n} B_i) g_n` in Section 6.1. -/
theorem firstUnwinding_pairwise_orthogonal {d : ℕ} (P : ℕ → AdmissiblePoly d)
    (f : HardyPolydisk d) :
    Pairwise fun m n ↦ ⟪firstUnwindingTerm P f m, firstUnwindingTerm P f n⟫_ℂ = 0 := by
  intro m n hmn
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · exact inner_eq_zero_symm.mp ((Submodule.mem_orthogonal _ _).mp
      (firstUnwindingTerm_mem_orthogonal_succ P f m) _
      (partialBlaschkeSubspace_antitone P (Nat.succ_le_of_lt hlt)
        (firstUnwindingTerm_mem_partialBlaschkeSubspace P f n)))
  · exact (Submodule.mem_orthogonal _ _).mp
      (firstUnwindingTerm_mem_orthogonal_succ P f n) _
      (partialBlaschkeSubspace_antitone P (Nat.succ_le_of_lt hgt)
        (firstUnwindingTerm_mem_partialBlaschkeSubspace P f m))

/-- The remainder `(∏_{i < n} B_i) f_n` is orthogonal to the partial sum `∑_{j < n} B_j g_j`. -/
theorem firstUnwinding_rem_orthogonal_partialSum {d : ℕ} (P : ℕ → AdmissiblePoly d)
    (f : HardyPolydisk d) (n : ℕ) :
    ⟪∑ j ∈ Finset.range n, firstUnwindingTerm P f j,
      partialBlaschkeOp P n (firstUnwindingRem P f n)⟫_ℂ = 0 := by
  rw [sum_inner]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hlt : j < n := Finset.mem_range.mp hj
  exact inner_eq_zero_symm.mp ((Submodule.mem_orthogonal _ _).mp
    (firstUnwindingTerm_mem_orthogonal_succ P f j) _
    (partialBlaschkeSubspace_antitone P (Nat.succ_le_of_lt hlt)
      ((mem_partialBlaschkeSubspace_iff P n _).mpr ⟨firstUnwindingRem P f n, rfl⟩)))

/-- Pythagorean identity `‖f‖² = ∑_{j < n} ‖g_j‖² + ‖f_n‖²` for the Section 6.1 expansion. -/
theorem firstUnwinding_norm_sq {d : ℕ} (P : ℕ → AdmissiblePoly d)
    (f : HardyPolydisk d) (n : ℕ) :
    ‖f‖ ^ 2 = (∑ j ∈ Finset.range n, ‖firstUnwindingTerm P f j‖ ^ 2) +
      ‖partialBlaschkeOp P n (firstUnwindingRem P f n)‖ ^ 2 := by
  have htele := firstUnwinding_telescoping P f n
  conv_lhs => rw [htele]
  rw [norm_add_sq (𝕜 := ℂ), firstUnwinding_rem_orthogonal_partialSum P f n, map_zero, mul_zero,
    add_zero, norm_sq_sum_of_pairwise_orthogonal (firstUnwinding_pairwise_orthogonal P f)]

/-- Section 6.1 main convergence theorem: if `∑ (1 - ‖α(P_n)‖) = ∞`, then the orthogonal expansion
`f = ∑_{n ≥ 0} (∏_{j < n} B_j) g_n` converges unconditionally in `H²_d`. -/
theorem firstUnwinding_hasSum {d : ℕ} (P : ℕ → AdmissiblePoly d)
    (hdiv : ¬ Summable (fun n ↦ 1 - ‖alpha (P n)‖)) (f : HardyPolydisk d) :
    HasSum (firstUnwindingTerm P f) f := by
  have hsum_sq : Summable (fun j : ℕ ↦ ‖firstUnwindingTerm P f j‖ ^ 2) :=
    summable_of_sum_range_le (c := ‖f‖ ^ 2) (fun _ ↦ sq_nonneg _) fun n ↦ by
      linarith [firstUnwinding_norm_sq P f n,
        sq_nonneg ‖partialBlaschkeOp P n (firstUnwindingRem P f n)‖]
  have hsum := summable_of_pairwise_orthogonal_of_norm_sq
    (firstUnwinding_pairwise_orthogonal P f) hsum_sq
  obtain ⟨S, hS⟩ := hsum
  have hS_nat : Tendsto (fun n ↦ ∑ j ∈ Finset.range n, firstUnwindingTerm P f j) atTop (𝓝 S) :=
    hS.tendsto_sum_nat
  have hrem_tend : Tendsto (fun n ↦ partialBlaschkeOp P n (firstUnwindingRem P f n)) atTop
      (𝓝 (f - S)) := by
    have hsub : (fun n ↦ partialBlaschkeOp P n (firstUnwindingRem P f n)) =
        fun n ↦ f - ∑ j ∈ Finset.range n, firstUnwindingTerm P f j := funext fun n ↦
      eq_sub_of_add_eq' (firstUnwinding_telescoping P f n).symm
    rw [hsub]
    exact tendsto_const_nhds.sub hS_nat
  have hmem_all : ∀ k : ℕ, f - S ∈ partialBlaschkeSubspace P k := fun k ↦ by
    have hclosed := isClosed_partialBlaschkeSubspace P k
    have hev : ∀ᶠ n in atTop,
        partialBlaschkeOp P n (firstUnwindingRem P f n) ∈ partialBlaschkeSubspace P k :=
      eventually_atTop.mpr ⟨k, fun n hkn ↦
        partialBlaschkeSubspace_antitone P hkn
          ((mem_partialBlaschkeSubspace_iff P n _).mpr ⟨firstUnwindingRem P f n, rfl⟩)⟩
    exact hclosed.mem_of_tendsto hrem_tend hev
  have hSf : S = f := (sub_eq_zero.mp (eq_zero_of_forall_mem_partialBlaschkeSubspace P hdiv
    hmem_all)).symm
  exact hSf ▸ hS

/-! ### Section 3: Topologies on `𝒫_d` and continuity of Blaschke operators -/

/-- The coefficientwise product topology on `MvPolynomial (Fin d) ℂ`, induced by
`P ↦ (m ↦ P.coeff m)` into `Π m : Fin d →₀ ℕ, ℂ`. -/
noncomputable abbrev mvPolyCoeffTopology (d : ℕ) : TopologicalSpace (MvPolynomial (Fin d) ℂ) :=
  TopologicalSpace.induced (fun P (m : Fin d →₀ ℕ) ↦ P.coeff m) Pi.topologicalSpace

theorem mvPolyCoeffTopology_def (d : ℕ) :
    mvPolyCoeffTopology d =
      TopologicalSpace.induced (fun P (m : Fin d →₀ ℕ) ↦ P.coeff m) Pi.topologicalSpace := by rfl

/-- The coefficientwise topology on `AdmissiblePoly d`, induced by `P ↦ P.poly` into
`mvPolyCoeffTopology d`. -/
noncomputable abbrev admissiblePolyCoeffTopology (d : ℕ) : TopologicalSpace (AdmissiblePoly d) :=
  TopologicalSpace.induced (fun P : AdmissiblePoly d ↦ P.poly) (mvPolyCoeffTopology d)

theorem admissiblePolyCoeffTopology_def (d : ℕ) :
    admissiblePolyCoeffTopology d =
      TopologicalSpace.induced (fun P : AdmissiblePoly d ↦ P.poly) (mvPolyCoeffTopology d) := by rfl

/-- The multidegree-stratified topology on `AdmissiblePoly d`, induced by
`P ↦ (polyMultiDeg P.poly, (m ↦ P.poly.coeff m))` into `(Fin d →₀ ℕ) × (Π m, ℂ)` with discrete
topology `⊥` on multidegrees `Fin d →₀ ℕ` and product topology on coefficients.
On each fixed-multidegree stratum, this coincides with the standard finite-dimensional Euclidean
coefficient topology. -/
noncomputable abbrev admissiblePolyStratifiedTopology (d : ℕ) :
    TopologicalSpace (AdmissiblePoly d) :=
  TopologicalSpace.induced
    (fun P : AdmissiblePoly d ↦ (polyMultiDeg P.poly, fun m : Fin d →₀ ℕ ↦ P.poly.coeff m))
    (@instTopologicalSpaceProd (Fin d →₀ ℕ) ((Fin d →₀ ℕ) → ℂ) ⊥ Pi.topologicalSpace)

private theorem continuous_polyMultiDeg_stratified (d : ℕ) :
    @Continuous (AdmissiblePoly d) (Fin d →₀ ℕ) (admissiblePolyStratifiedTopology d) ⊥
      (fun P ↦ polyMultiDeg P.poly) := by
  let _ : TopologicalSpace (Fin d →₀ ℕ) := ⊥
  let _ : TopologicalSpace (AdmissiblePoly d) := admissiblePolyStratifiedTopology d
  exact continuous_fst.comp (continuous_induced_dom (f := fun P : AdmissiblePoly d ↦
    (polyMultiDeg P.poly, fun m : Fin d →₀ ℕ ↦ P.poly.coeff m)))

private theorem continuous_coeff_stratified (d : ℕ) (m : Fin d →₀ ℕ) :
    @Continuous (AdmissiblePoly d) ℂ (admissiblePolyStratifiedTopology d) inferInstance
      (fun P ↦ P.poly.coeff m) := by
  let _ : TopologicalSpace (Fin d →₀ ℕ) := ⊥
  let _ : TopologicalSpace (AdmissiblePoly d) := admissiblePolyStratifiedTopology d
  exact (continuous_apply m).comp (continuous_snd.comp (continuous_induced_dom
    (f := fun P : AdmissiblePoly d ↦
      (polyMultiDeg P.poly, fun m : Fin d →₀ ℕ ↦ P.poly.coeff m))))

private noncomputable def multiIndexBox {d : ℕ} (M : Fin d →₀ ℕ) : Finset (Fin d →₀ ℕ) :=
  (Fintype.piFinset fun i : Fin d ↦ Finset.Iic (M i)).map
    ⟨Finsupp.equivFunOnFinite.symm, Finsupp.equivFunOnFinite.symm.injective⟩

private theorem mem_multiIndexBox_iff {d : ℕ} {M m : Fin d →₀ ℕ} :
    m ∈ multiIndexBox M ↔ m ≤ M := by
  simp only [multiIndexBox, Finset.mem_map, Fintype.mem_piFinset, Finset.mem_Iic,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨f, hf, rfl⟩ i; exact hf i
  · intro hm; refine ⟨fun i ↦ m i, fun i ↦ hm i, Finsupp.ext fun _ ↦ rfl⟩

private theorem eval_eq_sum_multiIndexBox {d : ℕ} (P : MvPolynomial (Fin d) ℂ)
    {M : Fin d →₀ ℕ} (hM : polyMultiDeg P ≤ M) (z : Fin d → ℂ) :
    MvPolynomial.eval z P =
      ∑ m ∈ multiIndexBox M, P.coeff m * ∏ i : Fin d, z i ^ m i := by
  rw [MvPolynomial.eval_eq']
  refine Finset.sum_subset (fun m hm ↦ mem_multiIndexBox_iff.mpr
      ((le_polyMultiDeg_of_mem_support hm).trans hM)) fun m _ hm ↦ ?_
  rw [MvPolynomial.notMem_support_iff.mp hm, zero_mul]

private theorem recipPoly_eval_eq_sum_multiIndexBox {d : ℕ} (P : MvPolynomial (Fin d) ℂ)
    (z : Fin d → ℂ) :
    MvPolynomial.eval z (recipPoly P) =
      ∑ m ∈ multiIndexBox (polyMultiDeg P),
        conj (P.coeff (polyMultiDeg P - m)) * ∏ i : Fin d, z i ^ m i := by
  let Q : MvPolynomial (Fin d) ℂ :=
    ∑ m ∈ multiIndexBox (polyMultiDeg P),
      MvPolynomial.monomial m (conj (P.coeff (polyMultiDeg P - m)))
  have hQ_eq : recipPoly P = Q := by
    refine mvPolynomial_eq_of_eval_distinguishedBoundary fun w hw ↦ ?_
    rw [recipPoly_eval_on_distinguishedBoundary P hw, eval_eq_sum_multiIndexBox P le_rfl w,
      map_sum, Finset.mul_sum]
    have hQeval : MvPolynomial.eval w Q =
        ∑ m ∈ multiIndexBox (polyMultiDeg P),
          conj (P.coeff (polyMultiDeg P - m)) * ∏ i : Fin d, w i ^ m i := by
      simp only [Q, map_sum, MvPolynomial.eval_monomial]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      congr 1; rw [Finsupp.prod]
      exact Finset.prod_subset (Finset.subset_univ m.support) fun i _ hi ↦ by
        rw [Finsupp.notMem_support_iff.mp hi, pow_zero]
    rw [hQeval]
    refine Finset.sum_bij (fun m _ ↦ polyMultiDeg P - m)
      (fun m hm ↦ mem_multiIndexBox_iff.mpr fun i ↦ by
        simp only [Finsupp.tsub_apply]; exact Nat.sub_le _ _)
      (fun m₁ hm₁ m₂ hm₂ heq ↦ by
        have h1 := mem_multiIndexBox_iff.mp hm₁
        have h2 := mem_multiIndexBox_iff.mp hm₂
        ext i
        have hi := congrArg (fun f : Fin d →₀ ℕ ↦ f i) heq
        simp only [Finsupp.tsub_apply] at hi
        have := h1 i; have := h2 i; omega)
      (fun m hm ↦ ⟨polyMultiDeg P - m, mem_multiIndexBox_iff.mpr fun i ↦ by
          simp only [Finsupp.tsub_apply]; exact Nat.sub_le _ _,
        Finsupp.ext fun i ↦ by
          simp only [Finsupp.tsub_apply]
          exact Nat.sub_sub_self (mem_multiIndexBox_iff.mp hm i)⟩)
      fun m hm ↦ ?_
    have hsub : polyMultiDeg P - (polyMultiDeg P - m) = m := Finsupp.ext fun i ↦ by
      simp only [Finsupp.tsub_apply]
      exact Nat.sub_sub_self (mem_multiIndexBox_iff.mp hm i)
    rw [hsub, map_mul, map_prod, mul_left_comm]
    congr 1
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hwi : w i * conj (w i) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, (mem_distinguishedBoundary_iff.mp hw) i]
      norm_num
    have hmi : m i ≤ polyMultiDeg P i := mem_multiIndexBox_iff.mp hm i
    rw [map_pow, Finsupp.tsub_apply]
    calc w i ^ polyMultiDeg P i * conj (w i) ^ m i
        = w i ^ (polyMultiDeg P i - m i) * (w i ^ m i * conj (w i) ^ m i) := by
          rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hmi]
      _ = w i ^ (polyMultiDeg P i - m i) * (w i * conj (w i)) ^ m i := by rw [← mul_pow]
      _ = w i ^ (polyMultiDeg P i - m i) := by rw [hwi, one_pow, mul_one]
  rw [hQ_eq]
  simp only [Q, map_sum, MvPolynomial.eval_monomial]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  congr 1; rw [Finsupp.prod]
  exact Finset.prod_subset (Finset.subset_univ m.support) fun i _ hi ↦ by
    rw [Finsupp.notMem_support_iff.mp hi, pow_zero]

private theorem isOpen_multiDeg_eq_stratified {d : ℕ} (M : Fin d →₀ ℕ) :
    @IsOpen (AdmissiblePoly d) (admissiblePolyStratifiedTopology d)
      {P : AdmissiblePoly d | polyMultiDeg P.poly = M} := by
  let _ : TopologicalSpace (Fin d →₀ ℕ) := ⊥
  have _ : DiscreteTopology (Fin d →₀ ℕ) := ⟨rfl⟩
  let _ : TopologicalSpace (AdmissiblePoly d) := admissiblePolyStratifiedTopology d
  exact (isOpen_discrete ({M} : Set (Fin d →₀ ℕ))).preimage (continuous_polyMultiDeg_stratified d)

private theorem continuous_eval_poly_torus_stratified (d : ℕ) :
    @Continuous (AdmissiblePoly d × UnitAddTorus (Fin d)) ℂ
      (@instTopologicalSpaceProd _ _ (admissiblePolyStratifiedTopology d) inferInstance)
      inferInstance
      (fun p ↦ MvPolynomial.eval (toTorusPoint p.2) p.1.poly) := by
  let _ : TopologicalSpace (AdmissiblePoly d) := admissiblePolyStratifiedTopology d
  rw [continuous_iff_continuousAt]
  rintro ⟨P₀, θ₀⟩
  let M := polyMultiDeg P₀.poly
  have hopen : IsOpen {p : AdmissiblePoly d × UnitAddTorus (Fin d) | polyMultiDeg p.1.poly = M} :=
    (isOpen_multiDeg_eq_stratified M).preimage continuous_fst
  let F : AdmissiblePoly d × UnitAddTorus (Fin d) → ℂ :=
    fun p ↦ ∑ m ∈ multiIndexBox M, p.1.poly.coeff m * ∏ i : Fin d, toTorusPoint p.2 i ^ m i
  have hF_cont : Continuous F := by
    have hterm : ∀ m : Fin d →₀ ℕ, Continuous (fun p : AdmissiblePoly d × UnitAddTorus (Fin d) ↦
        p.1.poly.coeff m * ∏ i : Fin d, toTorusPoint p.2 i ^ m i) := fun m ↦ by
      refine ((continuous_coeff_stratified d m).comp continuous_fst).mul ?_
      have hprod : ∀ S : Finset (Fin d),
          Continuous (fun p : AdmissiblePoly d × UnitAddTorus (Fin d) ↦
            ∏ i ∈ S, toTorusPoint p.2 i ^ m i) := fun S ↦ by
        classical
        induction S using Finset.induction_on with
        | empty => simpa using continuous_const
        | insert i S hi ih =>
          have hi_c : Continuous (fun p : AdmissiblePoly d × UnitAddTorus (Fin d) ↦
              toTorusPoint p.2 i ^ m i) :=
            (((continuous_apply i).comp (continuous_toTorusPoint d)).comp continuous_snd).pow (m i)
          refine (continuous_mul.comp (hi_c.prodMk ih)).congr fun p ↦ ?_
          exact (Finset.prod_insert (f := fun j : Fin d ↦ toTorusPoint p.2 j ^ m j) hi).symm
      exact hprod Finset.univ
    have hsum : ∀ s : Finset (Fin d →₀ ℕ),
        Continuous (fun p : AdmissiblePoly d × UnitAddTorus (Fin d) ↦
          ∑ m ∈ s, p.1.poly.coeff m * ∏ i : Fin d, toTorusPoint p.2 i ^ m i) := fun s ↦ by
      classical
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert m s hm ih =>
        refine (continuous_add.comp ((hterm m).prodMk ih)).congr fun p ↦ ?_
        exact (Finset.sum_insert (f := fun k : Fin d →₀ ℕ ↦
          p.1.poly.coeff k * ∏ i : Fin d, toTorusPoint p.2 i ^ k i) hm).symm
    exact hsum (multiIndexBox M)
  have heq : (fun p : AdmissiblePoly d × UnitAddTorus (Fin d) ↦
      MvPolynomial.eval (toTorusPoint p.2) p.1.poly) =ᶠ[𝓝 (P₀, θ₀)] F := by
    filter_upwards [hopen.mem_nhds rfl] with p hp
    exact eval_eq_sum_multiIndexBox p.1.poly (le_of_eq hp) (toTorusPoint p.2)
  exact hF_cont.continuousAt.congr heq.symm

private theorem continuous_eval_recipPoly_torus_stratified (d : ℕ) :
    @Continuous (AdmissiblePoly d × UnitAddTorus (Fin d)) ℂ
      (@instTopologicalSpaceProd _ _ (admissiblePolyStratifiedTopology d) inferInstance)
      inferInstance
      (fun p ↦ MvPolynomial.eval (toTorusPoint p.2) (recipPoly p.1.poly)) := by
  let _ : TopologicalSpace (AdmissiblePoly d) := admissiblePolyStratifiedTopology d
  rw [continuous_iff_continuousAt]
  rintro ⟨P₀, θ₀⟩
  let M := polyMultiDeg P₀.poly
  have hopen : IsOpen {p : AdmissiblePoly d × UnitAddTorus (Fin d) | polyMultiDeg p.1.poly = M} :=
    (isOpen_multiDeg_eq_stratified M).preimage continuous_fst
  let F : AdmissiblePoly d × UnitAddTorus (Fin d) → ℂ := fun p ↦
    ∑ m ∈ multiIndexBox M, conj (p.1.poly.coeff (M - m)) * ∏ i : Fin d, toTorusPoint p.2 i ^ m i
  have hF_cont : Continuous F := by
    have hterm : ∀ m : Fin d →₀ ℕ, Continuous (fun p : AdmissiblePoly d × UnitAddTorus (Fin d) ↦
        conj (p.1.poly.coeff (M - m)) * ∏ i : Fin d, toTorusPoint p.2 i ^ m i) := fun m ↦ by
      refine (Complex.continuous_conj.comp
          ((continuous_coeff_stratified d (M - m)).comp continuous_fst)).mul ?_
      have hprod : ∀ S : Finset (Fin d),
          Continuous (fun p : AdmissiblePoly d × UnitAddTorus (Fin d) ↦
            ∏ i ∈ S, toTorusPoint p.2 i ^ m i) := fun S ↦ by
        classical
        induction S using Finset.induction_on with
        | empty => simpa using continuous_const
        | insert i S hi ih =>
          have hi_c : Continuous (fun p : AdmissiblePoly d × UnitAddTorus (Fin d) ↦
              toTorusPoint p.2 i ^ m i) :=
            (((continuous_apply i).comp (continuous_toTorusPoint d)).comp continuous_snd).pow (m i)
          refine (continuous_mul.comp (hi_c.prodMk ih)).congr fun p ↦ ?_
          exact (Finset.prod_insert (f := fun j : Fin d ↦ toTorusPoint p.2 j ^ m j) hi).symm
      exact hprod Finset.univ
    have hsum : ∀ s : Finset (Fin d →₀ ℕ),
        Continuous (fun p : AdmissiblePoly d × UnitAddTorus (Fin d) ↦
          ∑ m ∈ s, conj (p.1.poly.coeff (M - m)) * ∏ i : Fin d, toTorusPoint p.2 i ^ m i) :=
      fun s ↦ by
        classical
        induction s using Finset.induction_on with
        | empty => simpa using continuous_const
        | insert m s hm ih =>
          refine (continuous_add.comp ((hterm m).prodMk ih)).congr fun p ↦ ?_
          exact (Finset.sum_insert (f := fun k : Fin d →₀ ℕ ↦
            conj (p.1.poly.coeff (M - k)) * ∏ i : Fin d, toTorusPoint p.2 i ^ k i) hm).symm
    exact hsum (multiIndexBox M)
  have heq : (fun p : AdmissiblePoly d × UnitAddTorus (Fin d) ↦
      MvPolynomial.eval (toTorusPoint p.2) (recipPoly p.1.poly)) =ᶠ[𝓝 (P₀, θ₀)] F := by
    filter_upwards [hopen.mem_nhds rfl] with p hp
    have h1 := recipPoly_eval_eq_sum_multiIndexBox p.1.poly (toTorusPoint p.2)
    simpa [F, hp] using h1
  exact hF_cont.continuousAt.congr heq.symm

private theorem continuous_curry_compact {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace Y] (F : X → Y → ℂ) (hF : Continuous (fun p : X × Y ↦ F p.1 p.2)) :
    Continuous (fun x : X ↦ (⟨fun y ↦ F x y,
      hF.comp (continuous_const.prodMk continuous_id)⟩ : C(Y, ℂ))) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [Metric.continuousAt_iff']
  intro ε hε
  have hcover : ∀ y : Y, ∃ U ∈ 𝓝 x₀, ∃ V ∈ 𝓝 y, ∀ x ∈ U, ∀ y' ∈ V,
      dist (F x y') (F x₀ y') < ε / 2 := fun y ↦ by
    have hcont : ∀ᶠ p : X × Y in 𝓝 (x₀, y), dist (F p.1 p.2) (F x₀ y) < ε / 4 :=
      Metric.tendsto_nhds.mp (hF.continuousAt (x := (x₀, y))) (ε / 4) (by linarith)
    rw [nhds_prod_eq, Filter.eventually_prod_iff] at hcont
    rcases hcont with ⟨pU, hU, pV, hV, hUV⟩
    refine ⟨{x | pU x}, hU, {y' | pV y'}, hV, fun x hx y' hy' ↦ ?_⟩
    have h1 : dist (F x y') (F x₀ y) < ε / 4 := hUV hx hy'
    have h2 : dist (F x₀ y') (F x₀ y) < ε / 4 := hUV (mem_of_mem_nhds hU) hy'
    calc dist (F x y') (F x₀ y')
        ≤ dist (F x y') (F x₀ y) + dist (F x₀ y) (F x₀ y') := dist_triangle _ _ _
      _ = dist (F x y') (F x₀ y) + dist (F x₀ y') (F x₀ y) := by rw [dist_comm (F x₀ y)]
      _ < ε / 4 + ε / 4 := add_lt_add h1 h2
      _ = ε / 2 := by ring
  choose U hU V hV hUV using hcover
  have hVopen : ∀ y : Y, ∃ W : Set Y, W ⊆ V y ∧ IsOpen W ∧ y ∈ W := fun y ↦
    mem_nhds_iff.mp (hV y)
  choose W hWsub hWopen hWmem using hVopen
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover W hWopen fun y _ ↦
    Set.mem_iUnion.mpr ⟨y, hWmem y⟩
  have hUfin : (⋂ y ∈ s, U y) ∈ 𝓝 x₀ := (Filter.biInter_finset_mem s).mpr fun y _ ↦ hU y
  filter_upwards [hUfin] with x hx
  have hle : dist (⟨fun y ↦ F x y, hF.comp (continuous_const.prodMk continuous_id)⟩ : C(Y, ℂ))
      ⟨fun y ↦ F x₀ y, hF.comp (continuous_const.prodMk continuous_id)⟩ ≤ ε / 2 := by
    rw [ContinuousMap.dist_le (by linarith)]
    intro y
    have hy : y ∈ ⋃ y' ∈ s, W y' := hs (Set.mem_univ y)
    rcases Set.mem_iUnion₂.mp hy with ⟨y', hy's, hy'W⟩
    exact (hUV y' x (Set.mem_iInter₂.mp hx y' hy's) y (hWsub y' hy'W)).le
  linarith

/-- Continuity of `P ↦ α(P)` on `AdmissiblePoly d` with the multidegree-stratified topology. -/
theorem continuous_alpha_stratified (d : ℕ) :
    @Continuous (AdmissiblePoly d) ℂ (admissiblePolyStratifiedTopology d) inferInstance alpha := by
  let _ : TopologicalSpace (AdmissiblePoly d) := admissiblePolyStratifiedTopology d
  have hden : Continuous (fun P : AdmissiblePoly d ↦ MvPolynomial.eval 0 P.poly) := by
    have heq : (fun P : AdmissiblePoly d ↦ MvPolynomial.eval 0 P.poly) = fun P ↦ P.poly.coeff 0 :=
      funext fun P ↦ by rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
    rw [heq]; exact continuous_coeff_stratified d 0
  have hnum : Continuous (fun P : AdmissiblePoly d ↦ MvPolynomial.eval 0 (recipPoly P.poly)) := by
    rw [continuous_iff_continuousAt]
    intro P₀
    let M := polyMultiDeg P₀.poly
    have hopen : IsOpen {P : AdmissiblePoly d | polyMultiDeg P.poly = M} :=
      isOpen_multiDeg_eq_stratified M
    have heq : (fun P : AdmissiblePoly d ↦ MvPolynomial.eval 0 (recipPoly P.poly)) =ᶠ[𝓝 P₀]
        fun P ↦ conj (P.poly.coeff M) := by
      filter_upwards [hopen.mem_nhds rfl] with P hP
      rw [recipPoly_eval_zero, hP]
    exact (Complex.continuous_conj.comp (continuous_coeff_stratified d M)).continuousAt.congr
      heq.symm
  have halpha : alpha (d := d) =
      fun P ↦ MvPolynomial.eval 0 (recipPoly P.poly) / MvPolynomial.eval 0 P.poly :=
    funext fun P ↦ alpha_def P
  rw [halpha]
  exact hnum.div hden fun P ↦ P.eval_zero_ne_zero

/-- Continuity of `P ↦ blaschkeBoundary P` into `C(𝕋^d, ℂ)` in the multidegree-stratified
topology. -/
theorem continuous_blaschkeBoundary_stratified (d : ℕ) :
    @Continuous (AdmissiblePoly d) C(UnitAddTorus (Fin d), ℂ)
      (admissiblePolyStratifiedTopology d) inferInstance blaschkeBoundary := by
  let _ : TopologicalSpace (AdmissiblePoly d) := admissiblePolyStratifiedTopology d
  have hjoint : Continuous (fun p : AdmissiblePoly d × UnitAddTorus (Fin d) ↦
      blaschkeFun p.1 (toTorusPoint p.2)) := by
    have heq : (fun p : AdmissiblePoly d × UnitAddTorus (Fin d) ↦
        blaschkeFun p.1 (toTorusPoint p.2)) =
        fun p ↦ MvPolynomial.eval (toTorusPoint p.2) (recipPoly p.1.poly) /
          MvPolynomial.eval (toTorusPoint p.2) p.1.poly :=
      funext fun p ↦ blaschkeFun_def p.1 (toTorusPoint p.2)
    rw [heq]
    exact (continuous_eval_recipPoly_torus_stratified d).div
      (continuous_eval_poly_torus_stratified d) fun p ↦
        p.1.no_zero_boundary _ (toTorusPoint_mem_distinguishedBoundary p.2)
  exact (continuous_curry_compact (fun P θ ↦ blaschkeFun P (toTorusPoint θ)) hjoint).congr
    fun P ↦ ContinuousMap.ext fun θ ↦ (blaschkeBoundary_apply P θ).symm

/-- Continuity of `P ↦ invPolyBoundary P` into `C(𝕋^d, ℂ)` in the multidegree-stratified
topology. -/
theorem continuous_invPolyBoundary_stratified (d : ℕ) :
    @Continuous (AdmissiblePoly d) C(UnitAddTorus (Fin d), ℂ)
      (admissiblePolyStratifiedTopology d) inferInstance invPolyBoundary := by
  let _ : TopologicalSpace (AdmissiblePoly d) := admissiblePolyStratifiedTopology d
  have hjoint : Continuous (fun p : AdmissiblePoly d × UnitAddTorus (Fin d) ↦
      (MvPolynomial.eval (toTorusPoint p.2) p.1.poly)⁻¹) :=
    (continuous_eval_poly_torus_stratified d).inv₀ fun p ↦
      p.1.no_zero_boundary _ (toTorusPoint_mem_distinguishedBoundary p.2)
  exact (continuous_curry_compact
      (fun P θ ↦ (MvPolynomial.eval (toTorusPoint θ) P.poly)⁻¹) hjoint).congr
    fun P ↦ ContinuousMap.ext fun θ ↦ (invPolyBoundary_apply P θ).symm

private theorem norm_op_sub_le_of_toTorusL2 {d : ℕ}
    (T₁ T₂ : HardyPolydisk d →L[ℂ] HardyPolydisk d) (u v : C(UnitAddTorus (Fin d), ℂ))
    (hT₁ : ∀ f, toTorusL2 d (T₁ f) =
      MeasureTheory.Lp.multiplicationOperator (contToLinfty u) (toTorusL2 d f))
    (hT₂ : ∀ f, toTorusL2 d (T₂ f) =
      MeasureTheory.Lp.multiplicationOperator (contToLinfty v) (toTorusL2 d f)) :
    ‖T₁ - T₂‖ ≤ ‖u - v‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f ↦ ?_
  rw [sub_apply, ← (toTorusL2 d).norm_map, map_sub, hT₁ f, hT₂ f]
  have hsub : MeasureTheory.Lp.multiplicationOperator (contToLinfty u) (toTorusL2 d f) -
      MeasureTheory.Lp.multiplicationOperator (contToLinfty v) (toTorusL2 d f) =
      MeasureTheory.Lp.multiplicationOperator (contToLinfty (u - v)) (toTorusL2 d f) := by
    apply MeasureTheory.Lp.ext
    filter_upwards [MeasureTheory.Lp.coeFn_sub
        (MeasureTheory.Lp.multiplicationOperator (contToLinfty u) (toTorusL2 d f))
        (MeasureTheory.Lp.multiplicationOperator (contToLinfty v) (toTorusL2 d f)),
      MeasureTheory.Lp.multiplicationOperator_ae (contToLinfty u) (toTorusL2 d f),
      MeasureTheory.Lp.multiplicationOperator_ae (contToLinfty v) (toTorusL2 d f),
      MeasureTheory.Lp.multiplicationOperator_ae (contToLinfty (u - v)) (toTorusL2 d f),
      contToLinfty_ae u, contToLinfty_ae v, contToLinfty_ae (u - v)] with θ h1 h2 h3 h4 h5 h6 h7
    rw [h1, Pi.sub_apply, h2, h3, h4, smul_eq_mul, smul_eq_mul, smul_eq_mul, h5, h6, h7,
      ContinuousMap.sub_apply, sub_mul]
  rw [hsub]
  have hmul_le : ‖MeasureTheory.Lp.multiplicationOperator (contToLinfty (u - v)) (toTorusL2 d f)‖ ≤
      ‖contToLinfty (u - v)‖ * ‖toTorusL2 d f‖ :=
    MeasureTheory.Lp.norm_multiplicationOperator_apply_le (contToLinfty (u - v)) (toTorusL2 d f)
  have hlinf_le : ‖contToLinfty (u - v)‖ ≤ ‖u - v‖ := by
    rw [MeasureTheory.Lp.norm_def]
    refine ENNReal.toReal_le_of_le_ofReal (norm_nonneg _) ?_
    rw [MeasureTheory.eLpNorm_exponent_top]
    · refine MeasureTheory.eLpNormEssSup_le_of_ae_bound (C := ‖u - v‖) ?_
      filter_upwards [contToLinfty_ae (u - v)] with θ hθ
      rw [hθ]
      exact ContinuousMap.norm_coe_le_norm (u - v) θ
    · exact MeasureTheory.Lp.aestronglyMeasurable _
  calc ‖MeasureTheory.Lp.multiplicationOperator (contToLinfty (u - v)) (toTorusL2 d f)‖
      ≤ ‖contToLinfty (u - v)‖ * ‖toTorusL2 d f‖ := hmul_le
    _ ≤ ‖u - v‖ * ‖toTorusL2 d f‖ :=
      mul_le_mul_of_nonneg_right hlinf_le (norm_nonneg _)
    _ = ‖u - v‖ * ‖f‖ := by rw [(toTorusL2 d).norm_map]

private theorem norm_blaschkeMulOp_sub_le {d : ℕ} (P Q : AdmissiblePoly d) :
    ‖blaschkeMulOp P - blaschkeMulOp Q‖ ≤ ‖blaschkeBoundary P - blaschkeBoundary Q‖ :=
  norm_op_sub_le_of_toTorusL2 (blaschkeMulOp P) (blaschkeMulOp Q)
    (blaschkeBoundary P) (blaschkeBoundary Q)
    (toTorusL2_blaschkeMulOp P) (toTorusL2_blaschkeMulOp Q)

private theorem norm_invPolyMulOp_sub_le {d : ℕ} (P Q : AdmissiblePoly d) :
    ‖invPolyMulOp P - invPolyMulOp Q‖ ≤ ‖invPolyBoundary P - invPolyBoundary Q‖ :=
  norm_op_sub_le_of_toTorusL2 (invPolyMulOp P) (invPolyMulOp Q)
    (invPolyBoundary P) (invPolyBoundary Q)
    (toTorusL2_invPolyMulOp P) (toTorusL2_invPolyMulOp Q)

/-- Operator-norm continuity of `P ↦ blaschkeMulOp P` on `(AdmissiblePoly d, stratified)`. -/
theorem continuous_blaschkeMulOp_stratified (d : ℕ) :
    @Continuous (AdmissiblePoly d) (HardyPolydisk d →L[ℂ] HardyPolydisk d)
      (admissiblePolyStratifiedTopology d) inferInstance blaschkeMulOp := by
  let _ : TopologicalSpace (AdmissiblePoly d) := admissiblePolyStratifiedTopology d
  rw [continuous_iff_continuousAt]
  intro P₀
  rw [Metric.continuousAt_iff']
  intro ε hε
  have hcont := Metric.continuousAt_iff'.mp
    ((continuous_blaschkeBoundary_stratified d).continuousAt (x := P₀)) ε hε
  filter_upwards [hcont] with P hP
  rw [dist_eq_norm] at hP ⊢
  exact (norm_blaschkeMulOp_sub_le P P₀).trans_lt hP

/-- Continuity of `P ↦ ‖proj(f, (P*/P) H²_d)‖` on `(AdmissiblePoly d, stratified)` for every
`f ∈ H²_d`. -/
theorem continuous_norm_starProjection_blaschkeSubspace_stratified {d : ℕ}
    (f : HardyPolydisk d) :
    @Continuous (AdmissiblePoly d) ℝ (admissiblePolyStratifiedTopology d) inferInstance
      (fun P ↦ ‖(blaschkeSubspace P).starProjection f‖) := by
  let _ : TopologicalSpace (AdmissiblePoly d) := admissiblePolyStratifiedTopology d
  have heq : (fun P : AdmissiblePoly d ↦ ‖(blaschkeSubspace P).starProjection f‖) =
      fun P ↦ ‖ContinuousLinearMap.adjoint (blaschkeMulOp P) f‖ := funext fun P ↦ by
    rw [starProjection_blaschkeSubspace_eq P, ContinuousLinearMap.comp_apply,
      (blaschkeMulOp_isometry P).norm_map_of_map_zero (map_zero _)]
  rw [heq]
  have hadj : Continuous (fun P : AdmissiblePoly d ↦
      ContinuousLinearMap.adjoint (blaschkeMulOp P)) :=
    (ContinuousLinearMap.adjoint (E := HardyPolydisk d) (F := HardyPolydisk d)).continuous.comp
      (continuous_blaschkeMulOp_stratified d)
  exact continuous_norm.comp ((ContinuousLinearMap.apply ℂ (HardyPolydisk d) f).continuous.comp
    hadj)

/-- Continuity of `P ↦ invPolyElem P` on `(AdmissiblePoly d, stratified)`. -/
theorem continuous_invPolyElem_stratified (d : ℕ) :
    @Continuous (AdmissiblePoly d) (HardyPolydisk d) (admissiblePolyStratifiedTopology d)
      inferInstance invPolyElem := by
  let _ : TopologicalSpace (AdmissiblePoly d) := admissiblePolyStratifiedTopology d
  have hop : Continuous (fun P : AdmissiblePoly d ↦ invPolyMulOp P) := by
    rw [continuous_iff_continuousAt]
    intro P₀
    rw [Metric.continuousAt_iff']
    intro ε hε
    have hcont := Metric.continuousAt_iff'.mp
      ((continuous_invPolyBoundary_stratified d).continuousAt (x := P₀)) ε hε
    filter_upwards [hcont] with P hP
    rw [dist_eq_norm] at hP ⊢
    exact (norm_invPolyMulOp_sub_le P P₀).trans_lt hP
  have heq : invPolyElem (d := d) = fun P ↦ invPolyMulOp P (HardyMultidisk.constVec (Fin d) 1) :=
    funext fun P ↦ invPolyElem_def P
  rw [heq]
  exact (ContinuousLinearMap.apply ℂ (HardyPolydisk d)
    (HardyMultidisk.constVec (Fin d) 1)).continuous.comp hop

/-- Continuity of `P ↦ nu P` on `(AdmissiblePoly d, stratified)`. -/
theorem continuous_nu_stratified (d : ℕ) :
    @Continuous (AdmissiblePoly d) ℝ (admissiblePolyStratifiedTopology d) inferInstance nu := by
  let _ : TopologicalSpace (AdmissiblePoly d) := admissiblePolyStratifiedTopology d
  have heq : nu (d := d) = fun P ↦ ‖invPolyElem P‖⁻¹ := funext fun P ↦ nu_def P
  rw [heq]
  exact (continuous_norm.comp (continuous_invPolyElem_stratified d)).inv₀ fun P ↦
    norm_ne_zero_iff.mpr (invPolyElem_ne_zero P)

/-- On any nonempty compact set `K ⊆ 𝒫_d` (in the multidegree-stratified topology),
`sup_{P ∈ K} ‖α(P)‖ < 1`, so any sequence `(P_n)` in `K` satisfies `∑ (1 - ‖α(P_n)‖) = ∞`. -/
theorem not_summable_of_range_subset_compact {d : ℕ}
    {K : Set (AdmissiblePoly d)} (hK : @IsCompact _ (admissiblePolyStratifiedTopology d) K)
    {P : ℕ → AdmissiblePoly d} (hP : ∀ n, P n ∈ K) :
    ¬ Summable (fun n ↦ 1 - ‖alpha (P n)‖) := by
  let _ : TopologicalSpace (AdmissiblePoly d) := admissiblePolyStratifiedTopology d
  have hKne : K.Nonempty := ⟨P 0, hP 0⟩
  have hcont : ContinuousOn (fun Q : AdmissiblePoly d ↦ ‖alpha Q‖) K :=
    (continuous_norm.comp (continuous_alpha_stratified d)).continuousOn
  obtain ⟨Q₀, _, hQ₀max⟩ := hK.exists_isMaxOn hKne hcont
  have hgap : 0 < 1 - ‖alpha Q₀‖ := sub_pos.mpr (norm_alpha_lt_one Q₀)
  intro hsum
  have htend := hsum.tendsto_atTop_zero
  have hle : ∀ n : ℕ, 1 - ‖alpha Q₀‖ ≤ 1 - ‖alpha (P n)‖ := fun n ↦
    sub_le_sub_left (hQ₀max (hP n)) 1
  have hlim_ge : 1 - ‖alpha Q₀‖ ≤ 0 := ge_of_tendsto htend (Eventually.of_forall hle)
  linarith

end Papers.arxiv_2603_07258
