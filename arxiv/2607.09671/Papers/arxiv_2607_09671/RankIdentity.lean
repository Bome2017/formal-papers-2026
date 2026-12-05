module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Horvat, Alen Orbanić, Iztok Kavkler,
   "Completing the rank identity for Hadamard powers of Euclidean distance matrices",
   arXiv:2607.09671v1, https://arxiv.org/abs/2607.09671v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2607_09671.BlockPositivity

import Mathlib.Algebra.Order.Star.Real
import TauCeti.RingTheory.MvPolynomial.Finrank

/-!
# The Rank Identity for Hadamard Powers of Euclidean Distance Matrices

Completes the rank identity for `D^{(n)} = [‖X i - X j‖ ^ (2 * n)]`: proves the preliminary
dimension formulas for `\Hk^k_{\R^d}` and `\Pk^n_{\R^d}`, the image inclusion
`\mathrm{im}\, D^{(n)} \subseteq \mathrm{ev}_X(V)`, the Loewner diagonal lower bound for the
scaled blocks `(-1)^k M^{(k)}`, and the full equivalence characterizing
`\mathrm{rank}\, D^{(n)} = R_d^n` and `\mathrm{rank}\, D^{(n)} < R_d^n` via annihilating
polynomials in `V` and Kelvin-extended pairs `(p, q) ∈ \Pk^n_{\R^d} × \Pk^{n-1}_{\R^d}`.

## Main declarations

* **Dimension identities and evaluation range**:
  `Papers.«arxiv-2607.09671».finrank_homogeneousSubmodule_eq_dimH`,
  `Papers.«arxiv-2607.09671».finrank_restrictTotalDegree_eq_dimP`,
  `Papers.«arxiv-2607.09671».range_evalMatrix_eq_map_spaceV`,
  `Papers.«arxiv-2607.09671».range_edmHadamardPow_le_evalVec_spaceV`.
* **Quadratic form, universal factorisation, and Loewner lower bound**:
  `Papers.«arxiv-2607.09671».weightedGram_dotProduct_mulVec`,
  `Papers.«arxiv-2607.09671».edmHadamardPow_exists_factorisation`,
  `Papers.«arxiv-2607.09671».negOnePow_smul_blockKernelMatrix_sub_diag_posSemidef`.
* **Rank identity (`thm:main`)**:
  `Papers.«arxiv-2607.09671».rank_evalMatrix_le`,
  `Papers.«arxiv-2607.09671».rank_edmHadamardPow_le_evalMatrix`,
  `Papers.«arxiv-2607.09671».rank_edmHadamardPow_le`,
  `Papers.«arxiv-2607.09671».card_le_of_ker_evalMatrix_eq_bot`,
  `Papers.«arxiv-2607.09671».rank_evalMatrix_eq_of_ker_eq_bot`,
  `Papers.«arxiv-2607.09671».ker_edmHadamardPow_eq_ker_transpose_evalMatrix`,
  `Papers.«arxiv-2607.09671».rank_edmHadamardPow_eq_of_ker_eq_bot`,
  `Papers.«arxiv-2607.09671».rank_edmHadamardPow_lt_of_ker_ne_bot`,
  `Papers.«arxiv-2607.09671».rank_edmHadamardPow_eq_iff`,
  `Papers.«arxiv-2607.09671».rank_edmHadamardPow_eq_iff_no_annihilating`,
  `Papers.«arxiv-2607.09671».rank_edmHadamardPow_lt_iff_exists_annihilating`,
  `Papers.«arxiv-2607.09671».rank_edmHadamardPow_lt_iff_exists_pair_ext`,
  `Papers.«arxiv-2607.09671».rank_edmHadamardPow_lt_iff_exists_pair`.

## Source correspondence

* `paper.tex`:
  - Section 1 & Section 2 (`\label{sec:intro}`, `\label{sec:prelim}`):
    `Papers.«arxiv-2607.09671».finrank_homogeneousSubmodule_eq_dimH`,
    `Papers.«arxiv-2607.09671».finrank_restrictTotalDegree_eq_dimP`,
    `Papers.«arxiv-2607.09671».range_edmHadamardPow_le_evalVec_spaceV`.
  - Section 3.2 (`\label{lem:factorisation}`):
    `Papers.«arxiv-2607.09671».edmHadamardPow_exists_factorisation`.
  - Section 3.4 (`\label{lem:gram}`, `\label{lem:block-positive}`):
    `Papers.«arxiv-2607.09671».weightedGram_dotProduct_mulVec`,
    `Papers.«arxiv-2607.09671».negOnePow_smul_blockKernelMatrix_sub_diag_posSemidef`.
  - Section 3.5 (`\label{thm:main}`):
    `Papers.«arxiv-2607.09671».rank_edmHadamardPow_le`,
    `Papers.«arxiv-2607.09671».rank_edmHadamardPow_eq_of_ker_eq_bot`,
    `Papers.«arxiv-2607.09671».rank_edmHadamardPow_lt_iff_exists_annihilating`,
    `Papers.«arxiv-2607.09671».rank_edmHadamardPow_lt_iff_exists_pair_ext`,
    `Papers.«arxiv-2607.09671».rank_edmHadamardPow_lt_iff_exists_pair`.
-/

public section

namespace Papers.arxiv_2607_09671

open scoped Matrix

section PreliminariesAndBounds

/-- For `d > 0`, the space `\Hk^k_{\R^d}` of homogeneous degree-`k` polynomials in `d`
variables has dimension `dimH d k = \binom{k + d - 1}{d - 1}`. -/
theorem finrank_homogeneousSubmodule_eq_dimH (d k : ℕ) (hd : 0 < d) :
    Module.finrank ℝ (MvPolynomial.homogeneousSubmodule (Fin d) ℝ k) = dimH d k := by
  rw [TauCeti.finrank_homogeneousSubmodule_eq_multichoose, Fintype.card_fin,
    dimH_eq_multichoose hd]

/-- The space `\Pk^n_{\R^d}` of polynomials of total degree at most `n` in `d` variables has
dimension `dimP d n = \binom{n + d}{d}`. -/
theorem finrank_restrictTotalDegree_eq_dimP (d n : ℕ) :
    Module.finrank ℝ (MvPolynomial.restrictTotalDegree (Fin d) ℝ n) = dimP d n := by
  rw [TauCeti.finrank_restrictTotalDegree, Fintype.card_fin, dimP_def]

/-- The column space of `\Phi_V` coincides with the evaluation image `\mathrm{ev}_X(V)`. -/
theorem range_evalMatrix_eq_map_spaceV {m : ℕ} (d n : ℕ)
    (X : Fin m → EuclideanSpace ℝ (Fin d)) :
    LinearMap.range (Matrix.mulVecLin (evalMatrix d n X)) =
      (spaceV d n).map (evalVecLin X) := by
  ext y
  rw [LinearMap.mem_range, Submodule.mem_map]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨∑ j : BasisIdx d n, c j • basisFun d n j, ?_, ?_⟩
    · rw [← span_basisFun]
      exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · rw [evalVecLin_apply, Matrix.mulVecLin_apply, evalMatrix_mulVec_eq_evalVec]
  · rintro ⟨f, hf, rfl⟩
    have hspan : f ∈ Submodule.span ℝ (Set.range (basisFun d n)) := by
      rwa [span_basisFun]
    rw [Submodule.mem_span_range_iff_exists_fun] at hspan
    obtain ⟨c, rfl⟩ := hspan
    refine ⟨c, ?_⟩
    rw [Matrix.mulVecLin_apply, evalMatrix_mulVec_eq_evalVec, evalVecLin_apply]

/-- For every point configuration `X`, the column space of `D^{(n)}` is contained in
`\mathrm{ev}_X(V)`. -/
theorem range_edmHadamardPow_le_evalVec_spaceV {m : ℕ} (d n : ℕ)
    (X : Fin m → EuclideanSpace ℝ (Fin d)) :
    LinearMap.range (Matrix.mulVecLin (edmHadamardPow X n)) ≤
      (spaceV d n).map (evalVecLin X) := by
  rw [← range_evalMatrix_eq_map_spaceV]
  rintro _ ⟨v, rfl⟩
  refine ⟨kernelMatrix d n *ᵥ ((evalMatrix d n X)ᵀ *ᵥ v), ?_⟩
  rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
    edmHadamardPow_eq_evalMatrix_mul_kernelMatrix, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]

/-- Existential formulation of `\label{lem:factorisation}`: there exists a matrix `M` depending
only on `d` and `n` such that `D^{(n)} = \Phi_V M \Phi_V^T` for every configuration `X`. -/
theorem edmHadamardPow_exists_factorisation (d n : ℕ) :
    ∃ M : Matrix (BasisIdx d n) (BasisIdx d n) ℝ,
      ∀ (m : ℕ) (X : Fin m → EuclideanSpace ℝ (Fin d)),
        edmHadamardPow X n = evalMatrix d n X * M * (evalMatrix d n X)ᵀ :=
  ⟨kernelMatrix d n, fun _ X ↦ edmHadamardPow_eq_evalMatrix_mul_kernelMatrix d n X⟩

/-- Quadratic form identity `v^T P v = \sum_\rho w_\rho (u_\rho \cdot v)^2` for a weighted
Gram matrix (`\label{lem:gram}`). -/
theorem weightedGram_dotProduct_mulVec {I J : Type*} [Fintype I] [Fintype J]
    (w : I → ℝ) (u : I → J → ℝ) (v : J → ℝ) :
    dotProduct v (weightedGram w u *ᵥ v) = ∑ ρ : I, w ρ * (dotProduct (u ρ) v) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, weightedGram_apply, sq]
  calc
    ∑ α : J, v α * ∑ β : J, (∑ ρ : I, w ρ * u ρ α * u ρ β) * v β
        = ∑ α : J, ∑ ρ : I, ∑ β : J, w ρ * (u ρ α * v α) * (u ρ β * v β) := by
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ρ _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
          ring
    _ = ∑ ρ : I, ∑ α : J, ∑ β : J, w ρ * (u ρ α * v α) * (u ρ β * v β) := Finset.sum_comm
    _ = ∑ ρ : I, w ρ * ((∑ α : J, u ρ α * v α) * ∑ β : J, u ρ β * v β) := by
          refine Finset.sum_congr rfl fun ρ _ ↦ ?_
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
          ring

/-- Explicit Loewner diagonal lower bound from `\label{lem:block-positive}`: for `k ≤ n`,
`(-1)^k M^{(k)} - 2^k \binom{n}{k} \mathrm{diag}(\binom{k}{\alpha})` is positive semidefinite. -/
theorem negOnePow_smul_blockKernelMatrix_sub_diag_posSemidef (d : ℕ) {n k : ℕ} (hk : k ≤ n) :
    ((-1 : ℝ) ^ k • blockKernelMatrix d n k -
        ((n.choose k : ℝ) * (2 : ℝ) ^ k) •
          Matrix.diagonal (fun α : HomogIdx d k ↦ (α.1.multinomial : ℝ))).PosSemidef := by
  rw [negOnePow_smul_blockKernelMatrix_eq, Finset.sum_range_succ,
    negOnePow_mul_blockCoeff_self hk, pbMatrix_self_eq_diagonal, add_sub_cancel_right]
  refine Matrix.posSemidef_sum (Finset.range k) fun b _ ↦ ?_
  exact (pbMatrix_posSemidef d k b).smul (negOnePow_mul_blockCoeff_nonneg n k b)

end PreliminariesAndBounds

section RankIdentity

/-- For `d > 0`, the evaluation matrix `\Phi_V` has rank at most `R_d^n`. -/
theorem rank_evalMatrix_le {m : ℕ} (d n : ℕ) (hd : 0 < d)
    (X : Fin m → EuclideanSpace ℝ (Fin d)) :
    (evalMatrix d n X).rank ≤ rankBound d n :=
  (Matrix.rank_le_card_width (evalMatrix d n X)).trans_eq (card_basisIdx d n hd)

/-- For every configuration `X`, `\mathrm{rank}\, D^{(n)} \le \mathrm{rank}\, \Phi_V`. -/
theorem rank_edmHadamardPow_le_evalMatrix {m : ℕ} (d n : ℕ)
    (X : Fin m → EuclideanSpace ℝ (Fin d)) :
    (edmHadamardPow X n).rank ≤ (evalMatrix d n X).rank := by
  rw [edmHadamardPow_eq_evalMatrix_mul_kernelMatrix, Matrix.mul_assoc]
  exact Matrix.rank_mul_le_left _ _

/-- Upper rank bound `\mathrm{rank}\, D^{(n)} \le R_d^n` for `d > 0` (`\label{thm:main}`). -/
theorem rank_edmHadamardPow_le {m : ℕ} (d n : ℕ) (hd : 0 < d)
    (X : Fin m → EuclideanSpace ℝ (Fin d)) :
    (edmHadamardPow X n).rank ≤ rankBound d n :=
  (rank_edmHadamardPow_le_evalMatrix d n X).trans (rank_evalMatrix_le d n hd X)

/-- `ker (\Phi_V) = ⊥` iff `(evalMatrix d n X).mulVec` is injective. -/
theorem mulVec_injective_evalMatrix_iff_ker_eq_bot {m : ℕ} (d n : ℕ)
    (X : Fin m → EuclideanSpace ℝ (Fin d)) :
    Function.Injective (evalMatrix d n X).mulVec ↔
      LinearMap.ker (Matrix.mulVecLin (evalMatrix d n X)) = ⊥ :=
  (LinearMap.ker_eq_bot (f := Matrix.mulVecLin (evalMatrix d n X))).symm

/-- If `ker (\Phi_V) = ⊥` and `d > 0`, then `R_d^n ≤ m`. -/
theorem card_le_of_ker_evalMatrix_eq_bot {m d n : ℕ} (hd : 0 < d)
    {X : Fin m → EuclideanSpace ℝ (Fin d)}
    (hker : LinearMap.ker (Matrix.mulVecLin (evalMatrix d n X)) = ⊥) :
    rankBound d n ≤ m := by
  have hfin : Module.finrank ℝ (BasisIdx d n → ℝ) ≤ Module.finrank ℝ (Fin m → ℝ) :=
    LinearMap.finrank_le_finrank_of_injective (f := Matrix.mulVecLin (evalMatrix d n X))
      ((mulVec_injective_evalMatrix_iff_ker_eq_bot d n X).mpr hker)
  simpa [Module.finrank_pi, card_basisIdx d n hd] using hfin

/-- If `ker (\Phi_V) = ⊥` and `d > 0`, then `\Phi_V` has full column rank `R_d^n`. -/
theorem rank_evalMatrix_eq_of_ker_eq_bot {m d n : ℕ} (hd : 0 < d)
    {X : Fin m → EuclideanSpace ℝ (Fin d)}
    (hker : LinearMap.ker (Matrix.mulVecLin (evalMatrix d n X)) = ⊥) :
    (evalMatrix d n X).rank = rankBound d n := by
  rw [Matrix.rank, LinearMap.finrank_range_of_inj (f := Matrix.mulVecLin (evalMatrix d n X))
    ((mulVec_injective_evalMatrix_iff_ker_eq_bot d n X).mpr hker),
    Module.finrank_fintype_fun_eq_card, card_basisIdx d n hd]

/-- When `ker (\Phi_V) = ⊥`, `\ker(D^{(n)}) = \ker(\Phi_V^T)`. -/
theorem ker_edmHadamardPow_eq_ker_transpose_evalMatrix {m : ℕ} (d n : ℕ)
    {X : Fin m → EuclideanSpace ℝ (Fin d)}
    (hker : LinearMap.ker (Matrix.mulVecLin (evalMatrix d n X)) = ⊥) :
    LinearMap.ker (Matrix.mulVecLin (edmHadamardPow X n)) =
      LinearMap.ker (Matrix.mulVecLin (evalMatrix d n X)ᵀ) := by
  have hinjΦ : Function.Injective (evalMatrix d n X).mulVec :=
    (mulVec_injective_evalMatrix_iff_ker_eq_bot d n X).mpr hker
  have hinjM : Function.Injective (kernelMatrix d n).mulVec :=
    mulVec_injective_kernelMatrix d n
  ext v
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply,
    edmHadamardPow_eq_evalMatrix_mul_kernelMatrix, ← Matrix.mulVec_mulVec]
  constructor
  · intro hv
    have hv1 : kernelMatrix d n *ᵥ ((evalMatrix d n X)ᵀ *ᵥ v) = 0 :=
      hinjΦ (by rwa [Matrix.mulVec_zero])
    exact hinjM (by rwa [Matrix.mulVec_zero])
  · intro hv
    rw [hv, Matrix.mulVec_zero, Matrix.mulVec_zero]

/-- If `ker (\Phi_V) = ⊥` and `d > 0`, then `\mathrm{rank}\, D^{(n)} = R_d^n`. -/
theorem rank_edmHadamardPow_eq_of_ker_eq_bot {m d n : ℕ} (hd : 0 < d)
    {X : Fin m → EuclideanSpace ℝ (Fin d)}
    (hker : LinearMap.ker (Matrix.mulVecLin (evalMatrix d n X)) = ⊥) :
    (edmHadamardPow X n).rank = rankBound d n := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin (edmHadamardPow X n))
  have h2 := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin (evalMatrix d n X)ᵀ)
  rw [ker_edmHadamardPow_eq_ker_transpose_evalMatrix d n hker] at h1
  have hr : (edmHadamardPow X n).rank = (evalMatrix d n X)ᵀ.rank := by
    rw [Matrix.rank, Matrix.rank]
    omega
  rw [hr, Matrix.rank_transpose, rank_evalMatrix_eq_of_ker_eq_bot hd hker]

/-- If `ker (\Phi_V) ≠ ⊥` and `d > 0`, then `\mathrm{rank}\, D^{(n)} < R_d^n`. -/
theorem rank_edmHadamardPow_lt_of_ker_ne_bot {m d n : ℕ} (hd : 0 < d)
    {X : Fin m → EuclideanSpace ℝ (Fin d)}
    (hker : LinearMap.ker (Matrix.mulVecLin (evalMatrix d n X)) ≠ ⊥) :
    (edmHadamardPow X n).rank < rankBound d n := by
  have hnullity := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin (evalMatrix d n X))
  rw [Module.finrank_fintype_fun_eq_card, card_basisIdx d n hd] at hnullity
  have hpos : 0 < Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin (evalMatrix d n X))) := by
    rw [Module.finrank_pos_iff]
    exact Submodule.nontrivial_iff_ne_bot.mpr hker
  have hΦ : (evalMatrix d n X).rank < rankBound d n := by
    rw [Matrix.rank]
    omega
  exact (rank_edmHadamardPow_le_evalMatrix d n X).trans_lt hΦ

/-- Equality `\mathrm{rank}\, D^{(n)} = R_d^n` holds iff `ker (\Phi_V) = ⊥`. -/
theorem rank_edmHadamardPow_eq_iff {m d n : ℕ} (hd : 0 < d)
    (X : Fin m → EuclideanSpace ℝ (Fin d)) :
    (edmHadamardPow X n).rank = rankBound d n ↔
      LinearMap.ker (Matrix.mulVecLin (evalMatrix d n X)) = ⊥ := by
  constructor
  · intro heq
    by_contra hne
    exact (rank_edmHadamardPow_lt_of_ker_ne_bot hd hne).ne heq
  · exact rank_edmHadamardPow_eq_of_ker_eq_bot hd

/-- Rank identity (`\label{thm:main}`): for `d > 0`, `\mathrm{rank}\, D^{(n)} = R_d^n` iff no
nonzero polynomial in `V` vanishes at all points `X i`. -/
theorem rank_edmHadamardPow_eq_iff_no_annihilating {m d n : ℕ} (hd : 0 < d)
    (X : Fin m → EuclideanSpace ℝ (Fin d)) :
    (edmHadamardPow X n).rank = rankBound d n ↔
      ∀ f ∈ spaceV d n, (∀ i : Fin m, MvPolynomial.eval (WithLp.ofLp (X i)) f = 0) → f = 0 :=
  (rank_edmHadamardPow_eq_iff hd X).trans (ker_evalMatrix_eq_bot_iff hd X)

/-- Strict inequality equivalence (`\label{thm:main}`): for `d > 0`,
`\mathrm{rank}\, D^{(n)} < R_d^n` iff some nonzero polynomial `f ∈ spaceV d n` vanishes at every
point `X i`. -/
theorem rank_edmHadamardPow_lt_iff_exists_annihilating {m d n : ℕ} (hd : 0 < d)
    (X : Fin m → EuclideanSpace ℝ (Fin d)) :
    (edmHadamardPow X n).rank < rankBound d n ↔
      ∃ f ∈ spaceV d n, f ≠ 0 ∧
        ∀ i : Fin m, MvPolynomial.eval (WithLp.ofLp (X i)) f = 0 := by
  have hle : (edmHadamardPow X n).rank ≤ rankBound d n := rank_edmHadamardPow_le d n hd X
  rw [Nat.lt_iff_le_and_ne, and_iff_right hle]
  exact (rank_edmHadamardPow_eq_iff hd X).not.trans
    (exists_annihilating_iff_ker_evalMatrix_ne_bot hd X).symm

/-- Pair formulation of `\label{thm:main}` via the Kelvin polynomial extension: for `d > 0` and
`n > 0`, `\mathrm{rank}\, D^{(n)} < R_d^n` iff there exist `p ∈ \Pk^n_{\R^d}` and
`q ∈ \Pk^{n-1}_{\R^d}`, not both zero, such that `p + kelvinPolyLift d n q` vanishes at every
`X i`. -/
theorem rank_edmHadamardPow_lt_iff_exists_pair_ext {m d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    (X : Fin m → EuclideanSpace ℝ (Fin d)) :
    (edmHadamardPow X n).rank < rankBound d n ↔
      ∃ p ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ n,
      ∃ q ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ (n - 1),
        (p ≠ 0 ∨ q ≠ 0) ∧
          ∀ i : Fin m, MvPolynomial.eval (WithLp.ofLp (X i)) (p + kelvinPolyLift d n q) = 0 := by
  rw [rank_edmHadamardPow_lt_iff_exists_annihilating hd X]
  constructor
  · rintro ⟨f, hf, hne, hvan⟩
    obtain ⟨p, hp, q, hq, rfl⟩ := (mem_spaceV_iff_exists_pair d n f).mp hf
    refine ⟨p, hp, q, hq, ?_, hvan⟩
    by_contra hzero
    push Not at hzero
    apply hne
    rw [hzero.1, hzero.2, map_zero, add_zero]
  · rintro ⟨p, hp, q, hq, hnz, hvan⟩
    refine ⟨p + kelvinPolyLift d n q, (mem_spaceV_iff_exists_pair d n _).mpr ⟨p, hp, q, hq, rfl⟩,
      ?_, hvan⟩
    intro hsum
    rw [pair_add_kelvinPolyLift_eq_zero_iff d n hd hn hp hq] at hsum
    exact hnz.elim (fun hp0 ↦ hp0 hsum.1) (fun hq0 ↦ hq0 hsum.2)

/-- Direct Kelvin-evaluation formulation of `\label{thm:main}`: for `d > 0` and `n > 0`,
`\mathrm{rank}\, D^{(n)} < R_d^n` iff there exist `p ∈ \Pk^n_{\R^d}` and
`q ∈ \Pk^{n-1}_{\R^d}`, not both zero, satisfying
`p(X i) + ‖X i‖ ^ (2 * n) * q(X i / ‖X i‖ ^ 2) = 0` (extended by `0` when `X i = 0`) for every
`i : Fin m`. -/
theorem rank_edmHadamardPow_lt_iff_exists_pair {m d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    (X : Fin m → EuclideanSpace ℝ (Fin d)) :
    (edmHadamardPow X n).rank < rankBound d n ↔
      ∃ p ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ n,
      ∃ q ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ (n - 1),
        (p ≠ 0 ∨ q ≠ 0) ∧ ∀ i : Fin m,
          MvPolynomial.eval (WithLp.ofLp (X i)) p +
            (if X i = 0 then 0 else
              ‖X i‖ ^ (2 * n) *
                MvPolynomial.eval ((‖X i‖ ^ 2)⁻¹ • WithLp.ofLp (X i)) q) = 0 := by
  rw [rank_edmHadamardPow_lt_iff_exists_pair_ext hd hn X]
  refine exists_congr fun p ↦ and_congr_right fun _ ↦
    exists_congr fun q ↦ and_congr_right fun hq ↦ and_congr_right fun _ ↦
    forall_congr' fun i ↦ ?_
  rw [map_add, eval_kelvinPolyLift_eq_ite hn hq (X i)]

end RankIdentity

end Papers.arxiv_2607_09671
