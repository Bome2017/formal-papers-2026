module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Dell'Accio, F. Di Tommaso, R. Lammirato,
   F. Larosa, "Scattered data interpolation on the torus by compactly supported multinode
   Shepard operators", arXiv:2609.02259, https://arxiv.org/abs/2609.02259v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_02259/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2609_02259.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2609_02259.DistanceAndCoverage
import Papers.arxiv_2609_02259.GroebnerBasis

/-!
# Implementation Algorithms: Local Vandermonde Matrices, Stencil Selection, and Stable Evaluation

This module formalizes the three algorithmic components of the compactly supported multinode
Shepard construction on the embedded torus $\mathcal{T}_{R,r} \subset \mathbb{R}^3$ using
standard Lean axioms:

1. **Algorithm 1 (Local centred/scaled Vandermonde matrix)**: centred/scaled coordinates
   $(\mathbf{x} - \mathbf{c})/\delta$, translated/scaled reduced monomials lying in
   $\mathcal{H}_d(\mathcal{T}_{R,r})$, the local Vandermonde matrix
   $\mathcal{V}_d(Y;\mathbf{c},\delta)$, and the theorem that nonsingularity of a square local
   Vandermonde matrix yields a basis of $\mathcal{H}_d(\mathcal{T}_{R,r})$ and unisolvency of
   the node set.
2. **Algorithm 2 (LU-based stencil construction)**: bounding-box volume $|\Omega_X|$, initial box
   length $\ell_d$, $10\%$-increment box candidate enlargement and termination, anchor-first sorting
   by Euclidean distance, partial-row-pivoted elimination on the centred Vandermonde matrix
   $\mathcal{V}_d(Y; \mathbf{c}_Y, 1)$, deterministic stencil selection `alg2SelectStencil`, and
   the full covering family `alg2FullCover` with a joint non-vacuity witness on $\mathcal{T}_{3,1}$.
3. **Algorithm 3 (Logarithmic weights and log-sum-exp evaluation)**: active stencil filter
   `alg3ActiveStencils`, logarithmic unnormalized weights $\log\omega_{\mu,j}(\mathbf{x})$,
   log-sum-exp normalization $\widetilde{\mathcal{M}}_\mu[f](\mathbf{x})$, and exact mathematical
   equivalence with `csmsOperator` under coverage.

## Main declarations

* `Papers.arxiv_2609_02259.centeredScaledCoord`,
  `Papers.arxiv_2609_02259.centeredScaledMonomial`,
  `Papers.arxiv_2609_02259.localTorusVandermonde`,
  `Papers.arxiv_2609_02259.centeredScaledMonomial_mem_torusPolySpace`,
  `Papers.arxiv_2609_02259.localTorusVandermonde_isUnit_implies_basis`,
  `Papers.arxiv_2609_02259.localTorusInterp_eq_sum_centeredScaled`,
  `Papers.arxiv_2609_02259.reducedBasisZeroFirst`: local centred/scaled monomial basis,
  Vandermonde unisolvency, and zero-first reduced exponent ordering.
* `Papers.arxiv_2609_02259.alg2BoundingVolume`,
  `Papers.arxiv_2609_02259.alg2InitBoxLength`,
  `Papers.arxiv_2609_02259.alg2CandidateCentroid`,
  `Papers.arxiv_2609_02259.boxCandidateSet`,
  `Papers.arxiv_2609_02259.exists_boxCandidateSet_card_ge`,
  `Papers.arxiv_2609_02259.alg2InnerStep`,
  `Papers.arxiv_2609_02259.sortByDistToAnchor_head`,
  `Papers.arxiv_2609_02259.firstCol_all_ones_centered`,
  `Papers.arxiv_2609_02259.partialPivotRows`,
  `Papers.arxiv_2609_02259.alg2SelectStencil`,
  `Papers.arxiv_2609_02259.alg2OuterCover`,
  `Papers.arxiv_2609_02259.alg2FullCover`,
  `Papers.arxiv_2609_02259.alg2FullCover_nonvacuity_torus31`: deterministic partial-row-pivoted
  LU stencil construction and covering invariant.
* `Papers.arxiv_2609_02259.alg3ActiveStencils`,
  `Papers.arxiv_2609_02259.logCsmsUnnormWeight`,
  `Papers.arxiv_2609_02259.exp_logCsmsUnnormWeight_eq`,
  `Papers.arxiv_2609_02259.maxLogCsmsWeight`,
  `Papers.arxiv_2609_02259.logSumExpBlend`,
  `Papers.arxiv_2609_02259.alg3Eval`,
  `Papers.arxiv_2609_02259.alg3Eval_eq_csmsOperator`,
  `Papers.arxiv_2609_02259.alg3Eval_eq_csmsOperator_of_coverage`,
  `Papers.arxiv_2609_02259.alg3Eval_alg2FullCover_reproduce_poly`: Algorithm 3 active stencil
  filter, log-sum-exp evaluation, and exact equivalence with `csmsOperator`.

## Source correspondence

* `paper.tex` (`arXiv:2609.02259`):
  `\label{sec:algorithms}`,
  `\label{alg:stable-csms}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_02259

open Set Function Matrix
open scoped BigOperators

/-! ### 1. Algorithm 1: Local Centred/Scaled Vandermonde Matrix -/

/-- The reduced dimension `torusDimFormula d` is strictly positive for every `d : ℕ`. -/
theorem torusDimFormula_pos (d : ℕ) : 0 < torusDimFormula d := by
  by_cases hd : d ≤ 3
  · rw [torusDimFormula_of_le_three hd]; exact Nat.choose_pos (by omega)
  · rw [torusDimFormula_of_four_le (by omega)]; positivity

/-- Step monotonicity $m_d \le m_{d+1}$ of the reduced polynomial dimension `torusDimFormula`. -/
theorem torusDimFormula_mono_succ (d : ℕ) : torusDimFormula d ≤ torusDimFormula (d + 1) := by
  by_cases hd2 : d ≤ 2
  · rw [torusDimFormula_of_le_three (by omega), torusDimFormula_of_le_three (by omega)]
    exact Nat.choose_le_choose 3 (by omega)
  · by_cases hd3 : d = 3
    · subst hd3
      rw [torusDimFormula_of_le_three (by decide : 3 ≤ 3),
        torusDimFormula_of_four_le (by decide : 4 ≤ 4)]
      decide
    · have hd4 : 4 ≤ d := by omega
      rw [torusDimFormula_of_four_le hd4, torusDimFormula_of_four_le (by omega)]
      nlinarith

/-- Monotonicity of `torusDimFormula` with respect to the polynomial degree. -/
theorem torusDimFormula_mono : Monotone torusDimFormula :=
  monotone_nat_of_le_succ torusDimFormula_mono_succ

/-- The zero multi-index belongs to `reducedExponentFinset d` for every `d : ℕ`. -/
theorem zero_mem_reducedExponentFinset (d : ℕ) : (0 : Fin 3 →₀ ℕ) ∈ reducedExponentFinset d := by
  rw [mem_reducedExponentFinset_iff]; simp

/-- Equivalence `Fin (torusDimFormula d) ≃ reducedExponentFinset d` placing the constant
multi-index `0` at index `⟨0, torusDimFormula_pos d⟩`. -/
noncomputable def reducedBasisZeroFirst (d : ℕ) :
    Fin (torusDimFormula d) ≃ reducedExponentFinset d :=
  let e₀ : Fin (torusDimFormula d) ≃ reducedExponentFinset d :=
    (Fintype.equivFinOfCardEq
      (by rw [Fintype.card_coe, card_reducedExponentFinset])).symm
  let i₀ : Fin (torusDimFormula d) := ⟨0, torusDimFormula_pos d⟩
  let z : reducedExponentFinset d := ⟨0, zero_mem_reducedExponentFinset d⟩
  (Equiv.swap i₀ (e₀.symm z)).trans e₀

/-- Index `0` of `reducedBasisZeroFirst d` maps to the constant multi-index `0`. -/
theorem reducedBasisZeroFirst_zero (d : ℕ) :
    (reducedBasisZeroFirst d ⟨0, torusDimFormula_pos d⟩).1 = 0 := by
  simp [reducedBasisZeroFirst]

/-- Centred and isotropically scaled ambient coordinates $(\mathbf{x} - \mathbf{c}) / \delta$
in $\mathbb{R}^3$. -/
noncomputable def centeredScaledCoord (c : EuclideanSpace ℝ (Fin 3)) (δ : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  δ⁻¹ • (x - c)

theorem centeredScaledCoord_def (c : EuclideanSpace ℝ (Fin 3)) (δ : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : centeredScaledCoord c δ x = δ⁻¹ • (x - c) := by rfl

@[simp]
theorem centeredScaledCoord_apply (c : EuclideanSpace ℝ (Fin 3)) (δ : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    centeredScaledCoord c δ x i = δ⁻¹ * (x i - c i) := by
  simp [centeredScaledCoord_def]

/-- Centred and scaled toroidal monomial $\beta_\alpha((\mathbf{x} - \mathbf{c}) / \delta)$ on
`Torus R r`. -/
noncomputable def centeredScaledMonomial {R r : ℝ} (c : EuclideanSpace ℝ (Fin 3)) (δ : ℝ)
    (α : Fin 3 →₀ ℕ) (x : Torus R r) : ℝ :=
  MvPolynomial.eval (WithLp.ofLp (centeredScaledCoord c δ x.1)) (torusMonomial α)

theorem centeredScaledMonomial_def {R r : ℝ} (c : EuclideanSpace ℝ (Fin 3)) (δ : ℝ)
    (α : Fin 3 →₀ ℕ) (x : Torus R r) :
    centeredScaledMonomial c δ α x =
      MvPolynomial.eval (WithLp.ofLp (centeredScaledCoord c δ x.1)) (torusMonomial α) := by rfl

theorem centeredScaledMonomial_apply {R r : ℝ} (c : EuclideanSpace ℝ (Fin 3)) (δ : ℝ)
    (α : Fin 3 →₀ ℕ) (x : Torus R r) :
    centeredScaledMonomial c δ α x =
      (δ⁻¹ * (x.1 0 - c 0)) ^ α 0 * (δ⁻¹ * (x.1 1 - c 1)) ^ α 1 *
        (δ⁻¹ * (x.1 2 - c 2)) ^ α 2 := by
  simp [centeredScaledMonomial_def, eval_torusMonomial, centeredScaledCoord_apply]

@[simp]
theorem centeredScaledMonomial_zero {R r : ℝ} (c : EuclideanSpace ℝ (Fin 3)) (δ : ℝ)
    (x : Torus R r) :
    centeredScaledMonomial c δ 0 x = 1 := by
  simp [centeredScaledMonomial_apply]

/-- Local toroidal Vandermonde matrix $\mathcal{V}_d(Y; \mathbf{c}, \delta)$ with entries
$[\mathcal{V}_d]_{i,k} = \beta_k((\mathbf{y}_i - \mathbf{c}) / \delta)$. -/
noncomputable def localTorusVandermonde {R r : ℝ} {q : ℕ} (d : ℕ) (Y : Fin q → Torus R r)
    (c : EuclideanSpace ℝ (Fin 3)) (δ : ℝ)
    (eB : Fin (torusDimFormula d) ≃ reducedExponentFinset d) :
    Matrix (Fin q) (Fin (torusDimFormula d)) ℝ :=
  torusVandermonde Y (fun k ↦ centeredScaledMonomial c δ (eB k).1)

theorem localTorusVandermonde_def {R r : ℝ} {q : ℕ} (d : ℕ) (Y : Fin q → Torus R r)
    (c : EuclideanSpace ℝ (Fin 3)) (δ : ℝ)
    (eB : Fin (torusDimFormula d) ≃ reducedExponentFinset d) :
    localTorusVandermonde d Y c δ eB =
      torusVandermonde Y (fun k ↦ centeredScaledMonomial c δ (eB k).1) := by rfl

@[simp]
theorem localTorusVandermonde_apply {R r : ℝ} {q : ℕ} (d : ℕ) (Y : Fin q → Torus R r)
    (c : EuclideanSpace ℝ (Fin 3)) (δ : ℝ)
    (eB : Fin (torusDimFormula d) ≃ reducedExponentFinset d)
    (i : Fin q) (k : Fin (torusDimFormula d)) :
    localTorusVandermonde d Y c δ eB i k = centeredScaledMonomial c δ (eB k).1 (Y i) := by
  rw [localTorusVandermonde_def, torusVandermonde_apply]

/-- Every centred and scaled reduced monomial lies in $\mathcal{H}_d(\mathcal{T}_{R,r})$. -/
theorem centeredScaledMonomial_mem_torusPolySpace (R r : ℝ) {d : ℕ} {α : Fin 3 →₀ ℕ}
    (c : EuclideanSpace ℝ (Fin 3)) (δ : ℝ) (hα : α ∈ reducedExponentFinset d) :
    centeredScaledMonomial (R := R) (r := r) c δ α ∈ torusPolySpace R r d := by
  let lin : Fin 3 → MvPolynomial (Fin 3) ℝ := fun i ↦
    MvPolynomial.C δ⁻¹ * (MvPolynomial.X i - MvPolynomial.C (c i))
  let p : MvPolynomial (Fin 3) ℝ := ∏ i : Fin 3, lin i ^ α i
  have hlin_deg (i : Fin 3) : (lin i).totalDegree ≤ 1 := by
    have hsub : (MvPolynomial.X (R := ℝ) i - MvPolynomial.C (c i)).totalDegree ≤ 1 := by
      rw [sub_eq_add_neg, ← map_neg]
      exact (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) (by simp))
    exact (MvPolynomial.totalDegree_mul _ _).trans (by simp [hsub])
  have hpow_deg (i : Fin 3) : (lin i ^ α i).totalDegree ≤ α i :=
    (MvPolynomial.totalDegree_pow (lin i) (α i)).trans
      (by simpa using Nat.mul_le_mul_left (α i) (hlin_deg i))
  have hp_deg : p.totalDegree ≤ d := by
    have hmul : p.totalDegree ≤ α 0 + α 1 + α 2 := by
      rw [show p = (lin 0 ^ α 0 * lin 1 ^ α 1) * lin 2 ^ α 2 by
        dsimp [p]; rw [Fin.prod_univ_three]]
      have h01 : (lin 0 ^ α 0 * lin 1 ^ α 1).totalDegree ≤ α 0 + α 1 :=
        (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hpow_deg 0) (hpow_deg 1))
      exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add h01 (hpow_deg 2))
    have hdeg_sum : α.degree = α 0 + α 1 + α 2 := by
      rw [Finsupp.degree_eq_sum, Fin.sum_univ_three]
    have hα_le := (mem_reducedExponentFinset_iff.mp hα).2
    omega
  refine mem_torusPolySpace_iff.mpr ⟨p, hp_deg, ?_⟩
  ext x
  rw [torusEvalLM_apply, centeredScaledMonomial_def, eval_torusMonomial]
  have heval_lin (i : Fin 3) :
      MvPolynomial.eval (WithLp.ofLp (x : EuclideanSpace ℝ (Fin 3))) (lin i) =
        centeredScaledCoord c δ x.1 i := by simp [lin, centeredScaledCoord_apply]
  dsimp only [p]
  rw [map_prod]
  simp_rw [map_pow, heval_lin]
  rw [Fin.prod_univ_three]

private lemma linearIndependent_centeredScaled_of_isUnit {R r : ℝ} {d : ℕ}
    (Y : Fin (torusDimFormula d) → Torus R r) (c : EuclideanSpace ℝ (Fin 3)) (δ : ℝ)
    (eB : Fin (torusDimFormula d) ≃ reducedExponentFinset d)
    (hunit : IsUnit (localTorusVandermonde d Y c δ eB)) :
    LinearIndependent ℝ (fun k : Fin (torusDimFormula d) ↦
      (⟨centeredScaledMonomial c δ (eB k).1,
        centeredScaledMonomial_mem_torusPolySpace R r c δ (eB k).2⟩ :
        torusPolySpace R r d)) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha
  have hmul : localTorusVandermonde d Y c δ eB *ᵥ a = 0 := by
    ext i
    have hval := congrFun (congrArg Subtype.val ha) (Y i)
    rw [Submodule.coe_sum, Finset.sum_apply, ZeroMemClass.coe_zero, Pi.zero_apply] at hval
    simp only [Matrix.mulVec, dotProduct, localTorusVandermonde_apply, Pi.zero_apply]
    simpa [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, mul_comm] using hval
  have hbij : Function.Bijective (localTorusVandermonde d Y c δ eB).mulVecLin := by
    rw [← Matrix.toLin'_apply', ← Module.End.isUnit_iff, Matrix.isUnit_toLin'_iff]
    exact hunit
  have hzero : (localTorusVandermonde d Y c δ eB).mulVecLin a =
      (localTorusVandermonde d Y c δ eB).mulVecLin 0 := by
    rw [Matrix.mulVecLin_apply, hmul, map_zero]
  exact congrFun (hbij.1 hzero)

/-- The `Module.Basis` of $\mathcal{H}_d(\mathcal{T}_{R,r})$ formed by the centred and scaled
reduced monomials whenever `localTorusVandermonde d Y c δ eB` is a unit. -/
noncomputable def localTorusBasis {R r : ℝ} (hRr : r < R) (hr : 0 < r) {d : ℕ}
    (Y : Fin (torusDimFormula d) → Torus R r) (c : EuclideanSpace ℝ (Fin 3)) (δ : ℝ)
    (eB : Fin (torusDimFormula d) ≃ reducedExponentFinset d)
    (hunit : IsUnit (localTorusVandermonde d Y c δ eB)) :
    Module.Basis (Fin (torusDimFormula d)) ℝ (torusPolySpace R r d) :=
  let v : Fin (torusDimFormula d) → torusPolySpace R r d := fun k ↦
    ⟨centeredScaledMonomial c δ (eB k).1,
      centeredScaledMonomial_mem_torusPolySpace R r c δ (eB k).2⟩
  have hli : LinearIndependent ℝ v :=
    linearIndependent_centeredScaled_of_isUnit Y c δ eB hunit
  have hsp : Submodule.span ℝ (Set.range v) = ⊤ := by
    have : Module.Finite ℝ (torusPolySpace R r d) := moduleFinite_torusPolySpace hRr hr d
    have : Nonempty (Fin (torusDimFormula d)) := ⟨⟨0, torusDimFormula_pos d⟩⟩
    have hcard : Fintype.card (Fin (torusDimFormula d)) =
        Module.finrank ℝ (torusPolySpace R r d) := by
      rw [Fintype.card_fin, finrank_torusPolySpace hRr hr d]
    exact hli.span_eq_top_of_card_eq_finrank hcard
  Module.Basis.mk hli (fun x _ ↦ hsp ▸ Submodule.mem_top)

@[simp]
theorem coe_localTorusBasis_apply {R r : ℝ} (hRr : r < R) (hr : 0 < r) {d : ℕ}
    (Y : Fin (torusDimFormula d) → Torus R r) (c : EuclideanSpace ℝ (Fin 3)) (δ : ℝ)
    (eB : Fin (torusDimFormula d) ≃ reducedExponentFinset d)
    (hunit : IsUnit (localTorusVandermonde d Y c δ eB))
    (k : Fin (torusDimFormula d)) :
    (localTorusBasis hRr hr Y c δ eB hunit k : Torus R r → ℝ) =
      centeredScaledMonomial c δ (eB k).1 := by simp [localTorusBasis]

/-- Whenever the square local Vandermonde matrix $\mathcal{V}_d(Y; \mathbf{c}, \delta)$ is a
unit, the centred and scaled reduced monomials are linearly independent and span
$\mathcal{H}_d(\mathcal{T}_{R,r})$, and the node set $\mathrm{im}(Y)$ is unisolvent for
$\mathcal{H}_d(\mathcal{T}_{R,r})$. -/
theorem localTorusVandermonde_isUnit_implies_basis {R r : ℝ} (hRr : r < R) (hr : 0 < r) {d : ℕ}
    (Y : Fin (torusDimFormula d) → Torus R r) (c : EuclideanSpace ℝ (Fin 3)) (δ : ℝ)
    (eB : Fin (torusDimFormula d) ≃ reducedExponentFinset d)
    (hunit : IsUnit (localTorusVandermonde d Y c δ eB)) :
    LinearIndependent ℝ (fun k : Fin (torusDimFormula d) ↦
        (⟨centeredScaledMonomial c δ (eB k).1,
          centeredScaledMonomial_mem_torusPolySpace R r c δ (eB k).2⟩ :
          torusPolySpace R r d)) ∧
      Submodule.span ℝ (Set.range (fun k : Fin (torusDimFormula d) ↦
        (⟨centeredScaledMonomial c δ (eB k).1,
          centeredScaledMonomial_mem_torusPolySpace R r c δ (eB k).2⟩ :
          torusPolySpace R r d))) = ⊤ ∧
      IsTorusUnisolvent R r d (Finset.univ.image Y) := by
  have hli := linearIndependent_centeredScaled_of_isUnit Y c δ eB hunit
  have hsp : Submodule.span ℝ (Set.range (fun k : Fin (torusDimFormula d) ↦
      (⟨centeredScaledMonomial c δ (eB k).1,
        centeredScaledMonomial_mem_torusPolySpace R r c δ (eB k).2⟩ :
        torusPolySpace R r d))) = ⊤ := by
    have : Module.Finite ℝ (torusPolySpace R r d) := moduleFinite_torusPolySpace hRr hr d
    have : Nonempty (Fin (torusDimFormula d)) := ⟨⟨0, torusDimFormula_pos d⟩⟩
    have hcard : Fintype.card (Fin (torusDimFormula d)) =
        Module.finrank ℝ (torusPolySpace R r d) := by
      rw [Fintype.card_fin, finrank_torusPolySpace hRr hr d]
    exact hli.span_eq_top_of_card_eq_finrank hcard
  have hY_inj : Function.Injective Y := fun i₁ i₂ hY ↦ by
    have hbij : Function.Bijective (localTorusVandermonde d Y c δ eB).mulVecLin := by
      rw [← Matrix.toLin'_apply', ← Module.End.isUnit_iff, Matrix.isUnit_toLin'_iff]
      exact hunit
    obtain ⟨a, ha⟩ := hbij.2 (Pi.single i₁ (1 : ℝ))
    have heq : (localTorusVandermonde d Y c δ eB).mulVecLin a i₁ =
        (localTorusVandermonde d Y c δ eB).mulVecLin a i₂ := by
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, localTorusVandermonde_apply, hY]
    rw [ha, Pi.single_eq_same] at heq
    by_contra hne
    rw [Pi.single_eq_of_ne (Ne.symm hne)] at heq
    exact one_ne_zero heq
  let eΞ : Fin (torusDimFormula d) ≃ (Finset.univ.image Y) :=
    Equiv.ofBijective
      (fun i ↦ ⟨Y i, Finset.mem_image_of_mem Y (Finset.mem_univ i)⟩)
      ⟨fun i j hij ↦ hY_inj (congrArg Subtype.val hij),
        fun ⟨y, hy⟩ ↦
          let ⟨i, _, hi⟩ := Finset.mem_image.mp hy
          ⟨i, Subtype.ext hi⟩⟩
  let B := localTorusBasis hRr hr Y c δ eB hunit
  have hV_eq : torusVandermonde (fun i ↦ (eΞ i).1) (fun k ↦ (B (Equiv.refl _ k)).1) =
      localTorusVandermonde d Y c δ eB := by ext i k; simp [eΞ, B]; rfl
  exact ⟨hli, hsp, (isTorusUnisolvent_iff_isUnit_vandermonde B eΞ (Equiv.refl _)).mpr
    (hV_eq ▸ hunit)⟩

/-- Equation `eq:local-polynomial-evaluation`: when the square centred/scaled Vandermonde matrix
$V = \mathcal{V}_d(Y; \mathbf{c}, \delta)$ is a unit and $V \mathbf{c}_{\mathrm{coeff}} =
f \circ Y$, the local interpolant on $\sigma = \mathrm{im}(Y)$ equals
$\sum_k c_{\mathrm{coeff}, k} \beta_k((\mathbf{x} - \mathbf{c}) / \delta)$. -/
theorem localTorusInterp_eq_sum_centeredScaled {R r : ℝ} (hRr : r < R) (hr : 0 < r) {d : ℕ}
    (Y : Fin (torusDimFormula d) → Torus R r) (c : EuclideanSpace ℝ (Fin 3)) (δ : ℝ)
    (eB : Fin (torusDimFormula d) ≃ reducedExponentFinset d)
    (hunit : IsUnit (localTorusVandermonde d Y c δ eB))
    (f : Torus R r → ℝ) {coeff : Fin (torusDimFormula d) → ℝ}
    (hcoeff : localTorusVandermonde d Y c δ eB *ᵥ coeff = fun i ↦ f (Y i))
    (x : Torus R r) :
    localTorusInterp R r d (Finset.univ.image Y) f x =
      ∑ k : Fin (torusDimFormula d), coeff k * centeredScaledMonomial c δ (eB k).1 x := by
  have huni : IsTorusUnisolvent R r d (Finset.univ.image Y) :=
    (localTorusVandermonde_isUnit_implies_basis hRr hr Y c δ eB hunit).2.2
  let B := localTorusBasis hRr hr Y c δ eB hunit
  let p : torusPolySpace R r d := ∑ k : Fin (torusDimFormula d), coeff k • B k
  have hp_val : ∀ z : Torus R r,
      p.1 z = ∑ k : Fin (torusDimFormula d), coeff k * centeredScaledMonomial c δ (eB k).1 z :=
    fun z ↦ by
      simp [p, B, Finset.sum_apply, SetLike.val_smul, Pi.smul_apply, smul_eq_mul]
  have heq : ∀ y : Finset.univ.image Y,
      torusPointEvalLM y.1 (localTorusInterp R r d (Finset.univ.image Y) f) =
        torusPointEvalLM y.1 p.1 := by
    intro y
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp y.2
    rw [torusPointEvalLM_apply, torusPointEvalLM_apply,
      localTorusInterp_apply_of_mem huni f y.2, ← hi, hp_val (Y i)]
    have hi_eq := congrFun hcoeff i
    simp only [Matrix.mulVec, dotProduct, localTorusVandermonde_apply] at hi_eq
    rw [← hi_eq]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have hfun : localTorusInterp R r d (Finset.univ.image Y) f = p.1 :=
    huni.eq_of_forall_apply_eq (localTorusInterp_mem R r d (Finset.univ.image Y) f) p.2 heq
  rw [hfun, hp_val x]

/-! ### 2. Algorithm 2: Box Expansion, Anchor-First Sorting, and Covering Invariant -/

/-- Axis-aligned bounding-box volume
$|\Omega_X| = (x_{\max} - x_{\min})(y_{\max} - y_{\min})(z_{\max} - z_{\min})$ of a finite node
set `X` in $\mathbb{R}^3$, defaulting to `0` when `X = ∅`. -/
noncomputable def alg2BoundingVolume {R r : ℝ} (X : Finset (Torus R r)) : ℝ :=
  if hX : X.Nonempty then
    ∏ i : Fin 3,
      (X.sup' hX (fun x ↦ (x : EuclideanSpace ℝ (Fin 3)) i) -
       X.inf' hX (fun x ↦ (x : EuclideanSpace ℝ (Fin 3)) i))
  else 0

theorem alg2BoundingVolume_def {R r : ℝ} (X : Finset (Torus R r)) :
    alg2BoundingVolume X = if hX : X.Nonempty then
      ∏ i : Fin 3, (X.sup' hX (fun x ↦ (x : EuclideanSpace ℝ (Fin 3)) i) -
        X.inf' hX (fun x ↦ (x : EuclideanSpace ℝ (Fin 3)) i)) else 0 := by rfl

theorem alg2BoundingVolume_of_nonempty {R r : ℝ} {X : Finset (Torus R r)} (hX : X.Nonempty) :
    alg2BoundingVolume X =
      ∏ i : Fin 3,
        (X.sup' hX (fun x ↦ (x : EuclideanSpace ℝ (Fin 3)) i) -
         X.inf' hX (fun x ↦ (x : EuclideanSpace ℝ (Fin 3)) i)) := by
  simp [alg2BoundingVolume_def, hX]

@[simp]
theorem alg2BoundingVolume_empty {R r : ℝ} : alg2BoundingVolume (∅ : Finset (Torus R r)) = 0 := by
  simp [alg2BoundingVolume_def]

theorem alg2BoundingVolume_nonneg {R r : ℝ} (X : Finset (Torus R r)) :
    0 ≤ alg2BoundingVolume X := by
  by_cases hX : X.Nonempty
  · rw [alg2BoundingVolume_of_nonempty hX]
    refine Finset.prod_nonneg fun i _ ↦ ?_
    obtain ⟨x₀, hx₀⟩ := hX
    have hlo := Finset.inf'_le (fun x : Torus R r ↦ (x : EuclideanSpace ℝ (Fin 3)) i) hx₀
    have hhi := Finset.le_sup' (fun x : Torus R r ↦ (x : EuclideanSpace ℝ (Fin 3)) i) hx₀
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hX, alg2BoundingVolume_empty]

/-- Initial density-dependent box length
$\ell_d = \sqrt{m_{d+1} |\Omega_X| / n}$ from Algorithm 2. -/
noncomputable def alg2InitBoxLength {R r : ℝ} (d : ℕ) (X : Finset (Torus R r)) : ℝ :=
  Real.sqrt ((torusDimFormula (d + 1) : ℝ) * alg2BoundingVolume X / (X.card : ℝ))

theorem alg2InitBoxLength_def {R r : ℝ} (d : ℕ) (X : Finset (Torus R r)) :
    alg2InitBoxLength d X =
      Real.sqrt ((torusDimFormula (d + 1) : ℝ) * alg2BoundingVolume X / (X.card : ℝ)) := by rfl

theorem alg2InitBoxLength_nonneg {R r : ℝ} (d : ℕ) (X : Finset (Torus R r)) :
    0 ≤ alg2InitBoxLength d X :=
  Real.sqrt_nonneg _

theorem alg2InitBoxLength_pos {R r : ℝ} (d : ℕ) {X : Finset (Torus R r)} (hX : X.Nonempty)
    (hvol : 0 < alg2BoundingVolume X) : 0 < alg2InitBoxLength d X := by
  rw [alg2InitBoxLength_def]
  exact Real.sqrt_pos.mpr
    (div_pos (mul_pos (Nat.cast_pos.mpr (torusDimFormula_pos (d + 1))) hvol)
      (Nat.cast_pos.mpr hX.card_pos))

/-- Candidate centroid $\mathbf{c}_Y = (\#Y)^{-1} \sum_{\mathbf{y} \in Y} \mathbf{y}$ in
$\mathbb{R}^3$ used to form the unscaled candidate Vandermonde matrix in Algorithm 2. -/
noncomputable def alg2CandidateCentroid {R r : ℝ} (Y : Finset (Torus R r)) :
    EuclideanSpace ℝ (Fin 3) :=
  (Y.card : ℝ)⁻¹ • ∑ y ∈ Y, (y : EuclideanSpace ℝ (Fin 3))

theorem alg2CandidateCentroid_def {R r : ℝ} (Y : Finset (Torus R r)) :
    alg2CandidateCentroid Y = (Y.card : ℝ)⁻¹ • ∑ y ∈ Y, (y : EuclideanSpace ℝ (Fin 3)) := by rfl

/-- Candidate box subset
$Y_s = \{\mathbf{x}_i \in X : \|\mathbf{x}_i - \mathbf{x}_a\|_\infty \le (1 + 0.1 s)\ell / 2\}$
after `s` $10\%$-increments around anchor `xa`. -/
noncomputable def boxCandidateSet {R r : ℝ} (X : Finset (Torus R r)) (xa : Torus R r) (ℓ : ℝ)
    (s : ℕ) : Finset (Torus R r) := by
  classical
  exact X.filter fun xi ↦
    ∀ k : Fin 3,
      |(xi : EuclideanSpace ℝ (Fin 3)) k - (xa : EuclideanSpace ℝ (Fin 3)) k| ≤
        (1 + (1 / 10 : ℝ) * (s : ℝ)) * ℓ / 2

theorem boxCandidateSet_def {R r : ℝ} (X : Finset (Torus R r)) (xa : Torus R r) (ℓ : ℝ) (s : ℕ) :
    boxCandidateSet X xa ℓ s = (by classical
      exact X.filter fun xi ↦ ∀ k : Fin 3,
        |(xi : EuclideanSpace ℝ (Fin 3)) k - (xa : EuclideanSpace ℝ (Fin 3)) k| ≤
          (1 + (1 / 10 : ℝ) * (s : ℝ)) * ℓ / 2) := by rfl

@[simp, grind =]
theorem mem_boxCandidateSet_iff {R r : ℝ} {X : Finset (Torus R r)} {xa : Torus R r} {ℓ : ℝ}
    {s : ℕ} {xi : Torus R r} :
    xi ∈ boxCandidateSet X xa ℓ s ↔
      xi ∈ X ∧ ∀ k : Fin 3,
        |(xi : EuclideanSpace ℝ (Fin 3)) k - (xa : EuclideanSpace ℝ (Fin 3)) k| ≤
          (1 + (1 / 10 : ℝ) * (s : ℝ)) * ℓ / 2 := by
  classical simp [boxCandidateSet_def]

theorem boxCandidateSet_subset {R r : ℝ} (X : Finset (Torus R r)) (xa : Torus R r) (ℓ : ℝ)
    (s : ℕ) : boxCandidateSet X xa ℓ s ⊆ X := fun _ hxi ↦ (mem_boxCandidateSet_iff.mp hxi).1

theorem mem_boxCandidateSet_self {R r : ℝ} {X : Finset (Torus R r)} {xa : Torus R r}
    (hxa : xa ∈ X) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (s : ℕ) : xa ∈ boxCandidateSet X xa ℓ s :=
  mem_boxCandidateSet_iff.mpr ⟨hxa, fun k ↦ by rw [sub_self, abs_zero]; positivity⟩

/-- Whenever `torusDimFormula (d + 1) ≤ X.card` and `0 < ℓ`, the inner box-enlargement loop
terminates in finitely many steps `s : ℕ` with at least `torusDimFormula (d + 1)` candidates. -/
theorem exists_boxCandidateSet_card_ge {R r : ℝ} (d : ℕ) (X : Finset (Torus R r))
    (xa : Torus R r) (ℓ : ℝ) (hcard : torusDimFormula (d + 1) ≤ X.card) (hℓ : 0 < ℓ) :
    ∃ s : ℕ, torusDimFormula (d + 1) ≤ (boxCandidateSet X xa ℓ s).card := by
  have hX : X.Nonempty :=
    Finset.card_pos.mp ((torusDimFormula_pos (d + 1)).trans_le hcard)
  let coordMax : Torus R r → ℝ := fun xi ↦
    Finset.univ.sup' Finset.univ_nonempty fun k : Fin 3 ↦
      |(xi : EuclideanSpace ℝ (Fin 3)) k - (xa : EuclideanSpace ℝ (Fin 3)) k|
  let M : ℝ := X.sup' hX coordMax
  obtain ⟨s, hs⟩ := exists_nat_gt (20 * M / ℓ)
  refine ⟨s, ?_⟩
  have hfull : boxCandidateSet X xa ℓ s = X := by
    refine Finset.Subset.antisymm (boxCandidateSet_subset X xa ℓ s) fun xi hxi ↦ ?_
    refine mem_boxCandidateSet_iff.mpr ⟨hxi, fun k ↦ ?_⟩
    have hk_le_M :
        |(xi : EuclideanSpace ℝ (Fin 3)) k - (xa : EuclideanSpace ℝ (Fin 3)) k| ≤ M :=
      (Finset.le_sup' (fun j : Fin 3 ↦
        |(xi : EuclideanSpace ℝ (Fin 3)) j - (xa : EuclideanSpace ℝ (Fin 3)) j|)
        (Finset.mem_univ k)).trans (Finset.le_sup' coordMax hxi)
    have hM_lt : 20 * M < (s : ℝ) * ℓ := (div_lt_iff₀ hℓ).mp hs
    have hrad_gt : M < (1 + (1 / 10 : ℝ) * (s : ℝ)) * ℓ / 2 := by linarith
    exact hk_le_M.trans hrad_gt.le
  rw [hfull]
  exact hcard

/-- Candidate set $Y$ returned by the inner box-enlargement loop of Algorithm 2 at anchor `xa`. -/
noncomputable def alg2InnerStep {R r : ℝ} (d : ℕ) (X : Finset (Torus R r)) (xa : Torus R r)
    (ℓ : ℝ) (hcard : torusDimFormula (d + 1) ≤ X.card) (hℓ : 0 < ℓ) : Finset (Torus R r) := by
  classical
  exact boxCandidateSet X xa ℓ (Nat.find (exists_boxCandidateSet_card_ge d X xa ℓ hcard hℓ))

theorem alg2InnerStep_def {R r : ℝ} (d : ℕ) (X : Finset (Torus R r)) (xa : Torus R r)
    (ℓ : ℝ) (hcard : torusDimFormula (d + 1) ≤ X.card) (hℓ : 0 < ℓ) :
    alg2InnerStep d X xa ℓ hcard hℓ = (by classical
      exact boxCandidateSet X xa ℓ (Nat.find (exists_boxCandidateSet_card_ge d X xa ℓ hcard hℓ))) :=
  by rfl

/-- Specification of `alg2InnerStep`: the returned candidate set `Y` is a subset of `X` of
cardinality at least `torusDimFormula (d + 1)`. -/
theorem alg2InnerStep_spec {R r : ℝ} (d : ℕ) (X : Finset (Torus R r)) (xa : Torus R r)
    (ℓ : ℝ) (hcard : torusDimFormula (d + 1) ≤ X.card) (hℓ : 0 < ℓ) :
    torusDimFormula (d + 1) ≤ (alg2InnerStep d X xa ℓ hcard hℓ).card ∧
      alg2InnerStep d X xa ℓ hcard hℓ ⊆ X := by
  classical
  refine ⟨?_, boxCandidateSet_subset _ _ _ _⟩
  rw [alg2InnerStep_def]
  exact Nat.find_spec (exists_boxCandidateSet_card_ge d X xa ℓ hcard hℓ)

/-- Whenever the anchor `xa` lies in `X`, it lies in the candidate set `alg2InnerStep`. -/
theorem mem_alg2InnerStep_self {R r : ℝ} (d : ℕ) {X : Finset (Torus R r)} {xa : Torus R r}
    (hxa : xa ∈ X) (ℓ : ℝ) (hcard : torusDimFormula (d + 1) ≤ X.card) (hℓ : 0 < ℓ) :
    xa ∈ alg2InnerStep d X xa ℓ hcard hℓ := by
  classical
  rw [alg2InnerStep_def]
  exact mem_boxCandidateSet_self hxa hℓ.le _

/-- Ordering of a candidate set `Y` by nondecreasing Euclidean distance `ambientDist · xa` to the
anchor `xa` using `List.mergeSort`. -/
noncomputable def sortByDistToAnchor {R r : ℝ} (Y : Finset (Torus R r)) (xa : Torus R r) :
    List (Torus R r) := by
  classical
  exact Y.toList.mergeSort fun y₁ y₂ ↦ decide (ambientDist y₁ xa ≤ ambientDist y₂ xa)

theorem sortByDistToAnchor_def {R r : ℝ} (Y : Finset (Torus R r)) (xa : Torus R r) :
    sortByDistToAnchor Y xa = (by classical
      exact Y.toList.mergeSort fun y₁ y₂ ↦ decide (ambientDist y₁ xa ≤ ambientDist y₂ xa)) :=
  by rfl

/-- Any enumeration `L₀` of `Y` sorted by `ambientDist · xa` via `List.mergeSort` places `xa` at
its head whenever `xa ∈ Y`. -/
theorem list_mergeSort_dist_head {R r : ℝ} {Y : Finset (Torus R r)} {xa : Torus R r}
    (hxa : xa ∈ Y) {L₀ : List (Torus R r)} (hL₀ : ∀ y, y ∈ L₀ ↔ y ∈ Y) :
    List.head? (by classical
      exact L₀.mergeSort fun y₁ y₂ ↦ decide (ambientDist y₁ xa ≤ ambientDist y₂ xa)) =
        some xa := by
  classical
  let le : Torus R r → Torus R r → Bool := fun y₁ y₂ ↦
    decide (ambientDist y₁ xa ≤ ambientDist y₂ xa)
  have htrans : ∀ a b c, le a b = true → le b c = true → le a c = true := fun a b c hab hbc ↦ by
    simp only [le, decide_eq_true_eq] at hab hbc ⊢; exact hab.trans hbc
  have htotal : ∀ a b, (le a b || le b a) = true := fun a b ↦ by
    simp only [le, Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _
  have hpair := List.pairwise_mergeSort htrans htotal L₀
  have hperm := List.mergeSort_perm L₀ le
  have hmem_xa : xa ∈ L₀.mergeSort le := hperm.mem_iff.mpr ((hL₀ xa).mpr hxa)
  cases hL : L₀.mergeSort le with
  | nil => simp [hL] at hmem_xa
  | cons h t =>
    simp only [List.head?, Option.some.injEq]
    have hmem_cons : xa ∈ h :: t := hL ▸ hmem_xa
    rcases List.mem_cons.mp hmem_cons with rfl | hmem_t
    · rfl
    · rw [hL] at hpair
      have hle_val : ambientDist h xa ≤ ambientDist xa xa := by
        simpa [le, decide_eq_true_eq] using (List.pairwise_cons.mp hpair).1 xa hmem_t
      have hdist0 : ambientDist h xa = 0 := by
        have hself : ambientDist xa xa = 0 := by rw [ambientDist_eq_dist, dist_self]
        have hnn : 0 ≤ ambientDist h xa := by rw [ambientDist_eq_dist]; exact dist_nonneg
        linarith
      rw [ambientDist_eq_dist, dist_eq_zero] at hdist0
      exact hdist0

/-- Anchor-first property: sorting `Y` by `ambientDist · xa` puts `xa` at the head whenever
`xa ∈ Y`. -/
theorem sortByDistToAnchor_head {R r : ℝ} {Y : Finset (Torus R r)} {xa : Torus R r}
    (hxa : xa ∈ Y) : (sortByDistToAnchor Y xa).head? = some xa := by
  classical
  simpa [sortByDistToAnchor_def] using list_mergeSort_dist_head hxa (fun y ↦ Finset.mem_toList)

theorem sortByDistToAnchor_mem_iff {R r : ℝ} (Y : Finset (Torus R r)) (xa y : Torus R r) :
    y ∈ sortByDistToAnchor Y xa ↔ y ∈ Y := by
  classical rw [sortByDistToAnchor_def]
  exact (List.mergeSort_perm _ _).mem_iff.trans Finset.mem_toList

theorem sortByDistToAnchor_nodup {R r : ℝ} (Y : Finset (Torus R r)) (xa : Torus R r) :
    (sortByDistToAnchor Y xa).Nodup := by
  classical rw [sortByDistToAnchor_def]
  exact ((List.mergeSort_perm _ _).nodup_iff).mpr (Finset.nodup_toList Y)

/-- When the constant monomial `0 ∈ reducedExponentFinset d` is placed in column `0`, column `0`
of `localTorusVandermonde d Y c δ eB` is identically `1`; consequently, for `0 < q`, row `0` is
the earliest maximizer of `|A i 0|` for partial row pivoting. -/
theorem firstCol_all_ones_centered {R r : ℝ} {q : ℕ} (d : ℕ) (Y : Fin q → Torus R r)
    (c : EuclideanSpace ℝ (Fin 3)) (δ : ℝ)
    (eB : Fin (torusDimFormula d) ≃ reducedExponentFinset d)
    (h0 : (eB ⟨0, torusDimFormula_pos d⟩).1 = 0) :
    (∀ i : Fin q, localTorusVandermonde d Y c δ eB i ⟨0, torusDimFormula_pos d⟩ = 1) ∧
      ∀ hq : 0 < q,
        (∀ i : Fin q,
          |localTorusVandermonde d Y c δ eB i ⟨0, torusDimFormula_pos d⟩| ≤
            |localTorusVandermonde d Y c δ eB ⟨0, hq⟩ ⟨0, torusDimFormula_pos d⟩|) ∧
        ∀ j : Fin q,
          (∀ i : Fin q,
            |localTorusVandermonde d Y c δ eB i ⟨0, torusDimFormula_pos d⟩| ≤
              |localTorusVandermonde d Y c δ eB j ⟨0, torusDimFormula_pos d⟩|) →
          (⟨0, hq⟩ : Fin q) ≤ j := by
  have hcol : ∀ i : Fin q,
      localTorusVandermonde d Y c δ eB i ⟨0, torusDimFormula_pos d⟩ = 1 := fun i ↦ by
    rw [localTorusVandermonde_apply, h0, centeredScaledMonomial_zero]
  refine ⟨hcol, fun hq ↦ ⟨fun i ↦ ?_, fun j _ ↦ Nat.zero_le j.1⟩⟩
  rw [hcol i, hcol ⟨0, hq⟩]

private noncomputable def partialPivotRowChoice {q m : ℕ} (mat : Matrix (Fin q) (Fin m) ℝ)
    (k : ℕ) (hk : k < m) (avail : Finset (Fin q)) (hav : avail.Nonempty) : Fin q := by
  classical
  let maxVal : ℝ := avail.sup' hav fun i ↦ |mat i ⟨k, hk⟩|
  let cands : Finset (Fin q) := avail.filter fun i ↦ |mat i ⟨k, hk⟩| = maxVal
  have hcands : cands.Nonempty := by
    obtain ⟨i, hi, heq⟩ := avail.exists_mem_eq_sup' hav (fun i ↦ |mat i ⟨k, hk⟩|)
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, heq.symm⟩⟩
  exact cands.min' hcands

private lemma partialPivotRowChoice_mem {q m : ℕ} (mat : Matrix (Fin q) (Fin m) ℝ)
    (k : ℕ) (hk : k < m) (avail : Finset (Fin q)) (hav : avail.Nonempty) :
    partialPivotRowChoice mat k hk avail hav ∈ avail := by
  classical exact (Finset.mem_filter.mp (Finset.min'_mem _ _)).1

private lemma partialPivotRowChoice_zero_of_eq_one {q m : ℕ} (mat : Matrix (Fin q) (Fin m) ℝ)
    (hm : 0 < m) (hq : 0 < q) (avail : Finset (Fin q)) (h0 : (⟨0, hq⟩ : Fin q) ∈ avail)
    (hcol : ∀ i : Fin q, mat i ⟨0, hm⟩ = 1) (hav : avail.Nonempty) :
    partialPivotRowChoice mat 0 hm avail hav = ⟨0, hq⟩ := by
  classical
  dsimp only [partialPivotRowChoice]
  set maxVal : ℝ := avail.sup' hav fun i ↦ |mat i ⟨0, hm⟩|
  set cands : Finset (Fin q) := avail.filter fun i ↦ |mat i ⟨0, hm⟩| = maxVal
  have hmax_le : maxVal ≤ 1 := by
    refine Finset.sup'_le hav _ fun i _ ↦ ?_
    rw [hcol i, abs_one]
  have hmax_ge : 1 ≤ maxVal := by
    have hle := Finset.le_sup' (fun i : Fin q ↦ |mat i ⟨0, hm⟩|) h0
    simpa [hcol ⟨0, hq⟩] using hle
  have hmax_eq : maxVal = 1 := le_antisymm hmax_le hmax_ge
  have h0_cands : (⟨0, hq⟩ : Fin q) ∈ cands := by
    refine Finset.mem_filter.mpr ⟨h0, ?_⟩
    rw [hcol ⟨0, hq⟩, abs_one, hmax_eq]
  have hp_le : cands.min' _ ≤ ⟨0, hq⟩ := Finset.min'_le cands ⟨0, hq⟩ h0_cands
  exact Fin.ext (Nat.eq_zero_of_le_zero hp_le)

/-- Recursive state `(pivs, mat)` after `k` columns of partial-row-pivoted Gaussian
elimination on `A : Matrix (Fin q) (Fin m) ℝ`, selecting at each column the smallest active row
index maximizing `|mat i k|` and updating the remaining rows. -/
noncomputable def partialPivotAux (q m : ℕ) (A : Matrix (Fin q) (Fin m) ℝ) :
    ℕ → List (Fin q) × Matrix (Fin q) (Fin m) ℝ
  | 0 => ([], A)
  | k + 1 =>
    let st := partialPivotAux q m A k
    let pivs := st.1
    let mat := st.2
    if hk : k < m then
      let avail : Finset (Fin q) := Finset.univ.filter fun i ↦ i ∉ pivs
      if hav : avail.Nonempty then
        let p : Fin q := partialPivotRowChoice mat k hk avail hav
        let mat' : Matrix (Fin q) (Fin m) ℝ := by
          classical
          exact Matrix.of fun i j ↦
            if i ∈ pivs ∨ i = p then mat i j
            else if mat p ⟨k, hk⟩ = 0 then mat i j
            else mat i j - (mat i ⟨k, hk⟩ / mat p ⟨k, hk⟩) * mat p j
        (pivs ++ [p], mat')
      else (pivs, mat)
    else (pivs, mat)

private lemma partialPivotAux_succ (q m : ℕ) (A : Matrix (Fin q) (Fin m) ℝ) (k : ℕ) :
    partialPivotAux q m A (k + 1) =
      let st := partialPivotAux q m A k
      let pivs := st.1
      let mat := st.2
      if hk : k < m then
        let avail : Finset (Fin q) := Finset.univ.filter fun i ↦ i ∉ pivs
        if hav : avail.Nonempty then
          let p : Fin q := partialPivotRowChoice mat k hk avail hav
          let mat' : Matrix (Fin q) (Fin m) ℝ := by
            classical
            exact Matrix.of fun i j ↦
              if i ∈ pivs ∨ i = p then mat i j
              else if mat p ⟨k, hk⟩ = 0 then mat i j
              else mat i j - (mat i ⟨k, hk⟩ / mat p ⟨k, hk⟩) * mat p j
          (pivs ++ [p], mat')
        else (pivs, mat)
      else (pivs, mat) := rfl

/-- Ordered list of pivot row indices produced by `m` steps of deterministic partial-row-pivoted
elimination on `A : Matrix (Fin q) (Fin m) ℝ`. -/
noncomputable def partialPivotRows {q m : ℕ} (A : Matrix (Fin q) (Fin m) ℝ) : List (Fin q) :=
  (partialPivotAux q m A m).1

theorem partialPivotRows_def {q m : ℕ} (A : Matrix (Fin q) (Fin m) ℝ) :
    partialPivotRows A = (partialPivotAux q m A m).1 := by rfl

private lemma partialPivotAux_nodup {q m : ℕ} (A : Matrix (Fin q) (Fin m) ℝ) (k : ℕ) :
    (partialPivotAux q m A k).1.Nodup := by
  induction k with
  | zero => simp [partialPivotAux]
  | succ k ih =>
    rw [partialPivotAux_succ]
    by_cases hk : k < m
    · simp only [hk, ↓reduceDIte]
      set pivs := (partialPivotAux q m A k).1
      set mat := (partialPivotAux q m A k).2
      set avail : Finset (Fin q) := Finset.univ.filter fun i ↦ i ∉ pivs
      by_cases hav : avail.Nonempty
      · simp only [hav, ↓reduceDIte]
        have hp_mem : partialPivotRowChoice mat k hk avail hav ∈ avail :=
          partialPivotRowChoice_mem mat k hk avail hav
        have hp_not : partialPivotRowChoice mat k hk avail hav ∉ pivs :=
          (Finset.mem_filter.mp hp_mem).2
        refine List.nodup_append.mpr ⟨ih, List.nodup_singleton _, fun a ha b hb ↦ ?_⟩
        simp only [List.mem_singleton] at hb
        subst hb
        exact ne_of_mem_of_not_mem ha hp_not
      · simp only [hav, ↓reduceDIte]
        exact ih
    · simp only [hk, ↓reduceDIte]
      exact ih

/-- The pivot row list returned by `partialPivotRows` has no duplicate row indices. -/
theorem nodup_partialPivotRows {q m : ℕ} (A : Matrix (Fin q) (Fin m) ℝ) :
    (partialPivotRows A).Nodup := partialPivotAux_nodup A m

private lemma partialPivotAux_length_of_le {q m : ℕ} (A : Matrix (Fin q) (Fin m) ℝ)
    (hm : m ≤ q) : ∀ k ≤ m, (partialPivotAux q m A k).1.length = k := by
  intro k
  induction k with
  | zero => intro _; simp [partialPivotAux]
  | succ k ih =>
    intro hkm
    have ihk : (partialPivotAux q m A k).1.length = k := ih (Nat.le_of_succ_le hkm)
    have hk : k < m := hkm
    rw [partialPivotAux_succ]
    simp only [hk, ↓reduceDIte]
    set pivs := (partialPivotAux q m A k).1
    set avail : Finset (Fin q) := Finset.univ.filter fun i ↦ i ∉ pivs
    by_cases hav : avail.Nonempty
    · simp only [hav, ↓reduceDIte, List.length_append, List.length_singleton, ihk]
    · exfalso
      have hall : ∀ i : Fin q, i ∈ pivs := by
        intro i
        by_contra hni
        exact hav ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hni⟩⟩
      have hsub : (Finset.univ : Finset (Fin q)) ⊆ pivs.toFinset := fun i _ ↦
        List.mem_toFinset.mpr (hall i)
      have hcard_le : q ≤ pivs.toFinset.card := by simpa using Finset.card_le_card hsub
      have hlen_le : pivs.toFinset.card ≤ pivs.length := List.toFinset_card_le _
      omega

/-- When `m ≤ q`, `partialPivotRows A` selects exactly `m` pivot rows. -/
theorem length_partialPivotRows {q m : ℕ} (A : Matrix (Fin q) (Fin m) ℝ) (hm : m ≤ q) :
    (partialPivotRows A).length = m := partialPivotAux_length_of_le A hm m le_rfl

private lemma partialPivotAux_one_of_firstCol_eq_one {q m : ℕ} (A : Matrix (Fin q) (Fin m) ℝ)
    (hm : 0 < m) (hq : 0 < q) (hcol : ∀ i : Fin q, A i ⟨0, hm⟩ = 1) :
    (partialPivotAux q m A 1).1 = [⟨0, hq⟩] := by
  rw [partialPivotAux_succ]
  simp only [hm, ↓reduceDIte]
  set pivs := (partialPivotAux q m A 0).1
  set mat := (partialPivotAux q m A 0).2
  set avail : Finset (Fin q) := Finset.univ.filter fun i ↦ i ∉ pivs
  have hpivs : pivs = [] := rfl
  have hmat : mat = A := rfl
  have h0_avail : (⟨0, hq⟩ : Fin q) ∈ avail :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hpivs]⟩
  have hav : avail.Nonempty := ⟨⟨0, hq⟩, h0_avail⟩
  simp only [hav, ↓reduceDIte]
  change pivs ++ [partialPivotRowChoice mat 0 hm avail hav] = [⟨0, hq⟩]
  rw [hpivs, List.nil_append, hmat]
  congr 1
  exact partialPivotRowChoice_zero_of_eq_one A hm hq avail h0_avail hcol hav

private lemma partialPivotAux_head?_of_one_le {q m : ℕ} (A : Matrix (Fin q) (Fin m) ℝ)
    (hm : 0 < m) (hq : 0 < q) (hcol : ∀ i : Fin q, A i ⟨0, hm⟩ = 1) :
    ∀ k : ℕ, 1 ≤ k → (partialPivotAux q m A k).1.head? = some ⟨0, hq⟩ := by
  intro k
  induction k with
  | zero => intro hk; omega
  | succ k ih =>
    intro hk1
    by_cases hk0 : k = 0
    · subst hk0; rw [partialPivotAux_one_of_firstCol_eq_one A hm hq hcol]; rfl
    · have ihk := ih (by omega)
      dsimp only [partialPivotAux]
      by_cases hk : k < m
      · simp only [hk, ↓reduceDIte]
        by_cases hav : (Finset.univ.filter fun i : Fin q ↦
            i ∉ (partialPivotAux q m A k).1).Nonempty
        · simp only [hav, ↓reduceDIte]
          rw [List.head?_append, ihk, Option.some_or]
        · simp only [hav, ↓reduceDIte]
          exact ihk
      · simp only [hk, ↓reduceDIte]
        exact ihk

/-- Whenever `0 < m`, `0 < q`, and column `0` of `A` is identically `1`, step `0` selects
row `⟨0, hq⟩` as the first pivot, so `(partialPivotRows A).head? = some ⟨0, hq⟩` and
`⟨0, hq⟩ ∈ partialPivotRows A`. -/
theorem head?_partialPivotRows_of_firstCol_eq_one {q m : ℕ} (A : Matrix (Fin q) (Fin m) ℝ)
    (hm : 0 < m) (hq : 0 < q) (hcol : ∀ i : Fin q, A i ⟨0, hm⟩ = 1) :
    (partialPivotRows A).head? = some ⟨0, hq⟩ ∧ ⟨0, hq⟩ ∈ partialPivotRows A :=
  have hhead : (partialPivotRows A).head? = some ⟨0, hq⟩ :=
    partialPivotAux_head?_of_one_le A hm hq hcol m hm
  ⟨hhead, List.mem_of_mem_head? (by simp [hhead])⟩

private lemma alg2OuterCover_sdiff_card_lt {R r : ℝ} (X : Finset (Torus R r))
    (sel : (I : Finset (Torus R r)) → I.Nonempty → Finset (Torus R r))
    (hsel_prog : ∀ I, I ⊆ X → ∀ hI : I.Nonempty, (sel I hI ∩ I).Nonempty)
    {I : Finset (Torus R r)} (hIX : I ⊆ X) (hI : I.Nonempty) :
    (I \ sel I hI).card < I.card := by
  obtain ⟨y, hy⟩ := hsel_prog I hIX hI
  rw [Finset.mem_inter] at hy
  exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.sdiff_subset, fun heq ↦ (Finset.mem_sdiff.mp (heq ▸ hy.2)).2 hy.1⟩)

private noncomputable def alg2OuterCoverAux {R r : ℝ} (X : Finset (Torus R r))
    (sel : (I : Finset (Torus R r)) → I.Nonempty → Finset (Torus R r))
    (hsel_prog : ∀ I, I ⊆ X → ∀ hI : I.Nonempty, (sel I hI ∩ I).Nonempty)
    (I : Finset (Torus R r)) (hIX : I ⊆ X) : Finset (Finset (Torus R r)) := by
  classical
  exact if hI : I.Nonempty then
    insert (sel I hI) (alg2OuterCoverAux X sel hsel_prog (I \ sel I hI)
      (Finset.sdiff_subset.trans hIX))
  else ∅
termination_by I.card
decreasing_by exact alg2OuterCover_sdiff_card_lt X sel hsel_prog hIX hI

private lemma alg2OuterCoverAux_eq {R r : ℝ} (X : Finset (Torus R r))
    (sel : (I : Finset (Torus R r)) → I.Nonempty → Finset (Torus R r))
    (hsel_prog : ∀ I, I ⊆ X → ∀ hI : I.Nonempty, (sel I hI ∩ I).Nonempty)
    (I : Finset (Torus R r)) (hIX : I ⊆ X) :
    alg2OuterCoverAux X sel hsel_prog I hIX =
      (by classical
        exact if hI : I.Nonempty then
          insert (sel I hI) (alg2OuterCoverAux X sel hsel_prog (I \ sel I hI)
            (Finset.sdiff_subset.trans hIX))
        else ∅) := by conv_lhs => rw [alg2OuterCoverAux]

private lemma alg2OuterCoverAux_prop {R r : ℝ} (X : Finset (Torus R r))
    (sel : (I : Finset (Torus R r)) → I.Nonempty → Finset (Torus R r))
    (hsel_prog : ∀ I, I ⊆ X → ∀ hI : I.Nonempty, (sel I hI ∩ I).Nonempty)
    (P : Finset (Torus R r) → Prop)
    (hsel_P : ∀ I, I ⊆ X → ∀ hI : I.Nonempty, P (sel I hI)) (n : ℕ) :
    ∀ (I : Finset (Torus R r)) (hIX : I ⊆ X), I.card ≤ n →
      ∀ σ ∈ alg2OuterCoverAux X sel hsel_prog I hIX, P σ := by
  induction n with
  | zero =>
    intro I hIX hcard σ hσ
    have hnot : ¬ I.Nonempty := Finset.not_nonempty_iff_eq_empty.mpr
      (Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard))
    rw [alg2OuterCoverAux_eq] at hσ; classical simp [hnot] at hσ
  | succ n ih =>
    intro I hIX hcard σ hσ
    rw [alg2OuterCoverAux_eq] at hσ
    by_cases hI : I.Nonempty
    · classical simp only [hI, ↓reduceDIte, Finset.mem_insert] at hσ
      rcases hσ with rfl | hσ_rec
      · exact hsel_P I hIX hI
      · have hlt := alg2OuterCover_sdiff_card_lt X sel hsel_prog hIX hI
        exact ih (I \ sel I hI) (Finset.sdiff_subset.trans hIX) (by omega) σ hσ_rec
    · classical simp [hI] at hσ

private lemma alg2OuterCoverAux_covers {R r : ℝ} (X : Finset (Torus R r))
    (sel : (I : Finset (Torus R r)) → I.Nonempty → Finset (Torus R r))
    (hsel_prog : ∀ I, I ⊆ X → ∀ hI : I.Nonempty, (sel I hI ∩ I).Nonempty)
    (n : ℕ) :
    ∀ (I : Finset (Torus R r)) (hIX : I ⊆ X), I.card ≤ n →
      ∀ x ∈ I, ∃ σ ∈ alg2OuterCoverAux X sel hsel_prog I hIX, x ∈ σ := by
  induction n with
  | zero =>
    intro I _ hcard x hx
    simp [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)] at hx
  | succ n ih =>
    intro I hIX hcard x hx
    have hI : I.Nonempty := ⟨x, hx⟩
    rw [alg2OuterCoverAux_eq]; classical simp only [hI, ↓reduceDIte, Finset.mem_insert]
    by_cases hxs : x ∈ sel I hI
    · exact ⟨sel I hI, Or.inl rfl, hxs⟩
    · have hlt := alg2OuterCover_sdiff_card_lt X sel hsel_prog hIX hI
      obtain ⟨σ, hσ_mem, hxσ⟩ := ih (I \ sel I hI) (Finset.sdiff_subset.trans hIX)
        (by omega) x (Finset.mem_sdiff.mpr ⟨hx, hxs⟩)
      exact ⟨σ, Or.inr hσ_mem, hxσ⟩

/-- Covering family $\Sigma$ produced by the outer loop of Algorithm 2 on `X`, terminating by
well-founded recursion on `I_rem.card` under the progress condition `(sel I hI ∩ I).Nonempty`
on `I ⊆ X`. -/
noncomputable def alg2OuterCover {R r : ℝ} (X : Finset (Torus R r))
    (sel : (I : Finset (Torus R r)) → I.Nonempty → Finset (Torus R r))
    (hsel_prog : ∀ I, I ⊆ X → ∀ hI : I.Nonempty, (sel I hI ∩ I).Nonempty) :
    Finset (Finset (Torus R r)) :=
  alg2OuterCoverAux X sel hsel_prog X Finset.Subset.rfl

/-- Every stencil in `alg2OuterCover` satisfies a property `P` whenever `sel` satisfies `P`
on every nonempty subset `I ⊆ X`. -/
theorem alg2OuterCover_prop {R r : ℝ} (X : Finset (Torus R r))
    (sel : (I : Finset (Torus R r)) → I.Nonempty → Finset (Torus R r))
    (hsel_prog : ∀ I, I ⊆ X → ∀ hI : I.Nonempty, (sel I hI ∩ I).Nonempty)
    (P : Finset (Torus R r) → Prop)
    (hsel_P : ∀ I, I ⊆ X → ∀ hI : I.Nonempty, P (sel I hI)) :
    ∀ σ ∈ alg2OuterCover X sel hsel_prog, P σ :=
  alg2OuterCoverAux_prop X sel hsel_prog P hsel_P X.card X Finset.Subset.rfl le_rfl

/-- Every stencil in `alg2OuterCover` is contained in `X` whenever `sel` selects subsets of `X`
on subsets `I ⊆ X`. -/
theorem alg2OuterCover_subset {R r : ℝ} (X : Finset (Torus R r))
    (sel : (I : Finset (Torus R r)) → I.Nonempty → Finset (Torus R r))
    (hsel_sub : ∀ I, I ⊆ X → ∀ hI : I.Nonempty, sel I hI ⊆ X)
    (hsel_prog : ∀ I, I ⊆ X → ∀ hI : I.Nonempty, (sel I hI ∩ I).Nonempty) :
    ∀ σ ∈ alg2OuterCover X sel hsel_prog, σ ⊆ X :=
  alg2OuterCover_prop X sel hsel_prog (· ⊆ X) hsel_sub

/-- Covering invariant: every node `x ∈ X` belongs to at least one stencil in `alg2OuterCover`. -/
theorem alg2OuterCover_covers {R r : ℝ} (X : Finset (Torus R r))
    (sel : (I : Finset (Torus R r)) → I.Nonempty → Finset (Torus R r))
    (hsel_prog : ∀ I, I ⊆ X → ∀ hI : I.Nonempty, (sel I hI ∩ I).Nonempty) :
    ∀ x ∈ X, ∃ σ ∈ alg2OuterCover X sel hsel_prog, x ∈ σ :=
  alg2OuterCoverAux_covers X sel hsel_prog X.card X Finset.Subset.rfl le_rfl

/-- Deterministic Algorithm 2 stencil selector at remaining set `I`: selects anchor
`xa := hI.choose`, expands the candidate box `Y := alg2InnerStep d X xa ℓ hcard hℓ`, sorts `Y` by
distance to `xa`, forms the unscaled centred matrix `localTorusVandermonde d yVec c_Y 1 eB`, and
extracts the `m_d` pivot rows of `partialPivotRows`. -/
noncomputable def alg2SelectStencil {R r : ℝ} (d : ℕ) (X : Finset (Torus R r)) (ℓ : ℝ)
    (hcard : torusDimFormula (d + 1) ≤ X.card) (hℓ : 0 < ℓ)
    (eB : Fin (torusDimFormula d) ≃ reducedExponentFinset d)
    (I : Finset (Torus R r)) (hI : I.Nonempty) : Finset (Torus R r) := by
  classical
  let xa := hI.choose
  let Y := alg2InnerStep d X xa ℓ hcard hℓ
  let L := sortByDistToAnchor Y xa
  let yVec : Fin L.length → Torus R r := fun i ↦ L.get i
  let A := localTorusVandermonde d yVec (alg2CandidateCentroid Y) 1 eB
  exact ((partialPivotRows A).map yVec).toFinset

theorem alg2SelectStencil_def {R r : ℝ} (d : ℕ) (X : Finset (Torus R r)) (ℓ : ℝ)
    (hcard : torusDimFormula (d + 1) ≤ X.card) (hℓ : 0 < ℓ)
    (eB : Fin (torusDimFormula d) ≃ reducedExponentFinset d)
    (I : Finset (Torus R r)) (hI : I.Nonempty) :
    alg2SelectStencil d X ℓ hcard hℓ eB I hI =
      (by classical
        let xa := hI.choose; let Y := alg2InnerStep d X xa ℓ hcard hℓ
        let L := sortByDistToAnchor Y xa; let yVec : Fin L.length → Torus R r := fun i ↦ L.get i
        let A := localTorusVandermonde d yVec (alg2CandidateCentroid Y) 1 eB
        exact ((partialPivotRows A).map yVec).toFinset) := by rfl

/-- Every stencil returned by `alg2SelectStencil` is a subset of `X`. -/
theorem alg2SelectStencil_subset {R r : ℝ} (d : ℕ) (X : Finset (Torus R r)) (ℓ : ℝ)
    (hcard : torusDimFormula (d + 1) ≤ X.card) (hℓ : 0 < ℓ)
    (eB : Fin (torusDimFormula d) ≃ reducedExponentFinset d)
    (I : Finset (Torus R r)) (hI : I.Nonempty) :
    alg2SelectStencil d X ℓ hcard hℓ eB I hI ⊆ X := by
  classical
  intro y hy
  rw [alg2SelectStencil_def] at hy
  simp only [List.mem_toFinset, List.mem_map] at hy
  obtain ⟨i, -, rfl⟩ := hy
  have hmemL := List.get_mem (sortByDistToAnchor (alg2InnerStep d X hI.choose ℓ hcard hℓ)
    hI.choose) i
  have hmemY := (sortByDistToAnchor_mem_iff _ _ _).mp hmemL
  exact (alg2InnerStep_spec d X hI.choose ℓ hcard hℓ).2 hmemY

private lemma list_get_zero_of_head?_eq_some {α : Type*} {L : List α} {a : α}
    (hhead : L.head? = some a) (hpos : 0 < L.length) : L.get ⟨0, hpos⟩ = a := by
  cases L with
  | nil => simp at hpos
  | cons b t => simpa [List.head?] using hhead

/-- Whenever `I ⊆ X` and the constant monomial `0` sits at column `0` of `eB`, the anchor
`hI.choose` belongs to `alg2SelectStencil d X ℓ hcard hℓ eB I hI`. -/
theorem mem_alg2SelectStencil_anchor {R r : ℝ} (d : ℕ) (X : Finset (Torus R r)) (ℓ : ℝ)
    (hcard : torusDimFormula (d + 1) ≤ X.card) (hℓ : 0 < ℓ)
    (eB : Fin (torusDimFormula d) ≃ reducedExponentFinset d)
    (h0 : (eB ⟨0, torusDimFormula_pos d⟩).1 = 0)
    {I : Finset (Torus R r)} (hIX : I ⊆ X) (hI : I.Nonempty) :
    hI.choose ∈ alg2SelectStencil d X ℓ hcard hℓ eB I hI := by
  classical
  let xa := hI.choose
  let Y := alg2InnerStep d X xa ℓ hcard hℓ
  let L := sortByDistToAnchor Y xa
  let yVec : Fin L.length → Torus R r := fun i ↦ L.get i
  let A := localTorusVandermonde d yVec (alg2CandidateCentroid Y) 1 eB
  have hxaY : xa ∈ Y := mem_alg2InnerStep_self d (hIX hI.choose_spec) ℓ hcard hℓ
  have hhead : L.head? = some xa := sortByDistToAnchor_head hxaY
  have hL_ne : L ≠ [] := by intro h; simp [h] at hhead
  have hL_pos : 0 < L.length := List.length_pos_of_ne_nil hL_ne
  have hy0 : yVec ⟨0, hL_pos⟩ = xa := list_get_zero_of_head?_eq_some hhead hL_pos
  have hcol : ∀ i : Fin L.length, A i ⟨0, torusDimFormula_pos d⟩ = 1 :=
    (firstCol_all_ones_centered d yVec (alg2CandidateCentroid Y) 1 eB h0).1
  have hpiv0 : ⟨0, hL_pos⟩ ∈ partialPivotRows A :=
    (head?_partialPivotRows_of_firstCol_eq_one A (torusDimFormula_pos d) hL_pos hcol).2
  rw [alg2SelectStencil_def]
  change xa ∈ ((partialPivotRows A).map yVec).toFinset
  rw [List.mem_toFinset, List.mem_map]
  exact ⟨⟨0, hL_pos⟩, hpiv0, hy0⟩

/-- Every stencil returned by `alg2SelectStencil` has exact cardinality `torusDimFormula d`. -/
theorem card_alg2SelectStencil {R r : ℝ} (d : ℕ) (X : Finset (Torus R r)) (ℓ : ℝ)
    (hcard : torusDimFormula (d + 1) ≤ X.card) (hℓ : 0 < ℓ)
    (eB : Fin (torusDimFormula d) ≃ reducedExponentFinset d)
    (I : Finset (Torus R r)) (hI : I.Nonempty) :
    (alg2SelectStencil d X ℓ hcard hℓ eB I hI).card = torusDimFormula d := by
  classical
  let xa := hI.choose
  let Y := alg2InnerStep d X xa ℓ hcard hℓ
  let L := sortByDistToAnchor Y xa
  let yVec : Fin L.length → Torus R r := fun i ↦ L.get i
  let A := localTorusVandermonde d yVec (alg2CandidateCentroid Y) 1 eB
  have hL_len : L.length = Y.card :=
    (List.mergeSort_perm _ _).length_eq.trans Y.length_toList
  have hm_le : torusDimFormula d ≤ L.length := by
    calc torusDimFormula d
        ≤ torusDimFormula (d + 1) := torusDimFormula_mono_succ d
      _ ≤ Y.card := (alg2InnerStep_spec d X xa ℓ hcard hℓ).1
      _ = L.length := hL_len.symm
  have hinj : Function.Injective yVec :=
    List.nodup_iff_injective_get.mp (sortByDistToAnchor_nodup Y xa)
  have hnodup_map : ((partialPivotRows A).map yVec).Nodup :=
    (nodup_partialPivotRows A).map hinj
  rw [alg2SelectStencil_def]
  change ((partialPivotRows A).map yVec).toFinset.card = torusDimFormula d
  convert List.toFinset_card_of_nodup hnodup_map
  rw [List.length_map, length_partialPivotRows A hm_le]

/-- Progress condition for `alg2SelectStencil`: on any nonempty `I ⊆ X`, the selected stencil
contains `hI.choose ∈ I`. -/
theorem alg2SelectStencil_progress {R r : ℝ} (d : ℕ) (X : Finset (Torus R r)) (ℓ : ℝ)
    (hcard : torusDimFormula (d + 1) ≤ X.card) (hℓ : 0 < ℓ)
    (eB : Fin (torusDimFormula d) ≃ reducedExponentFinset d)
    (h0 : (eB ⟨0, torusDimFormula_pos d⟩).1 = 0) :
    ∀ I, I ⊆ X → ∀ hI : I.Nonempty, (alg2SelectStencil d X ℓ hcard hℓ eB I hI ∩ I).Nonempty :=
  fun _ hIX hI ↦ ⟨hI.choose, Finset.mem_inter.mpr
    ⟨mem_alg2SelectStencil_anchor d X ℓ hcard hℓ eB h0 hIX hI, hI.choose_spec⟩⟩

/-- Complete covering family $\Sigma$ produced by Algorithm 2 (`alg:lu-stencils`), directly
instantiating `alg2OuterCover` with the deterministic partial-row-pivoted selector
`alg2SelectStencil`. -/
noncomputable def alg2FullCover {R r : ℝ} (d : ℕ) (X : Finset (Torus R r)) (ℓ : ℝ)
    (hcard : torusDimFormula (d + 1) ≤ X.card) (hℓ : 0 < ℓ)
    (eB : Fin (torusDimFormula d) ≃ reducedExponentFinset d)
    (h0 : (eB ⟨0, torusDimFormula_pos d⟩).1 = 0) : Finset (Finset (Torus R r)) :=
  alg2OuterCover X (alg2SelectStencil d X ℓ hcard hℓ eB)
    (alg2SelectStencil_progress d X ℓ hcard hℓ eB h0)

theorem alg2FullCover_def {R r : ℝ} (d : ℕ) (X : Finset (Torus R r)) (ℓ : ℝ)
    (hcard : torusDimFormula (d + 1) ≤ X.card) (hℓ : 0 < ℓ)
    (eB : Fin (torusDimFormula d) ≃ reducedExponentFinset d)
    (h0 : (eB ⟨0, torusDimFormula_pos d⟩).1 = 0) :
    alg2FullCover d X ℓ hcard hℓ eB h0 =
      alg2OuterCover X (alg2SelectStencil d X ℓ hcard hℓ eB)
        (alg2SelectStencil_progress d X ℓ hcard hℓ eB h0) := by rfl

/-- Every stencil in `alg2FullCover` is a subset of `X`. -/
theorem alg2FullCover_subset {R r : ℝ} (d : ℕ) (X : Finset (Torus R r)) (ℓ : ℝ)
    (hcard : torusDimFormula (d + 1) ≤ X.card) (hℓ : 0 < ℓ)
    (eB : Fin (torusDimFormula d) ≃ reducedExponentFinset d)
    (h0 : (eB ⟨0, torusDimFormula_pos d⟩).1 = 0) :
    ∀ σ ∈ alg2FullCover d X ℓ hcard hℓ eB h0, σ ⊆ X :=
  alg2OuterCover_subset X (alg2SelectStencil d X ℓ hcard hℓ eB)
    (fun I _ hI ↦ alg2SelectStencil_subset d X ℓ hcard hℓ eB I hI)
    (alg2SelectStencil_progress d X ℓ hcard hℓ eB h0)

/-- Every stencil in `alg2FullCover` has cardinality `torusDimFormula d`. -/
theorem alg2FullCover_card {R r : ℝ} (d : ℕ) (X : Finset (Torus R r)) (ℓ : ℝ)
    (hcard : torusDimFormula (d + 1) ≤ X.card) (hℓ : 0 < ℓ)
    (eB : Fin (torusDimFormula d) ≃ reducedExponentFinset d)
    (h0 : (eB ⟨0, torusDimFormula_pos d⟩).1 = 0) :
    ∀ σ ∈ alg2FullCover d X ℓ hcard hℓ eB h0, σ.card = torusDimFormula d :=
  alg2OuterCover_prop X (alg2SelectStencil d X ℓ hcard hℓ eB)
    (alg2SelectStencil_progress d X ℓ hcard hℓ eB h0)
    (fun σ ↦ σ.card = torusDimFormula d)
    (fun I _ hI ↦ card_alg2SelectStencil d X ℓ hcard hℓ eB I hI)

/-- Covering invariant for `alg2FullCover`: every node `x ∈ X` belongs to at least one
stencil in `alg2FullCover d X ℓ hcard hℓ eB h0`. -/
theorem alg2FullCover_covers {R r : ℝ} (d : ℕ) (X : Finset (Torus R r)) (ℓ : ℝ)
    (hcard : torusDimFormula (d + 1) ≤ X.card) (hℓ : 0 < ℓ)
    (eB : Fin (torusDimFormula d) ≃ reducedExponentFinset d)
    (h0 : (eB ⟨0, torusDimFormula_pos d⟩).1 = 0) :
    ∀ x ∈ X, ∃ σ ∈ alg2FullCover d X ℓ hcard hℓ eB h0, x ∈ σ :=
  alg2OuterCover_covers X (alg2SelectStencil d X ℓ hcard hℓ eB)
    (alg2SelectStencil_progress d X ℓ hcard hℓ eB h0)

/-- Joint non-vacuity witness for Algorithm 2 on the explicit 4-point node set
`{(4,0,0), (0,4,0), (3,0,1), (2,0,0)} ⊂ Torus 3 1` at degree `d = 0`, establishing strictly
positive bounding volume $|\Omega_X|$, positive initial box length $\ell_0$, and instantiation of
`alg2FullCover` with `ℓ = alg2InitBoxLength 0 X` and `reducedBasisZeroFirst 0`. -/
theorem alg2FullCover_nonvacuity_torus31 :
    let p₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![4, 0, 0]
    let p₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 4, 0]
    let p₂ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![3, 0, 1]
    let p₃ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![2, 0, 0]
    have hp₀ : p₀ ∈ torusSet 3 1 := by
      rw [mem_torusSet_iff]; change (Real.sqrt (4 ^ 2 + 0 ^ 2) - 3) ^ 2 + 0 ^ 2 = 1 ^ 2
      rw [show (4 : ℝ) ^ 2 + 0 ^ 2 = 4 ^ 2 by ring, Real.sqrt_sq (by norm_num)]; ring
    have hp₁ : p₁ ∈ torusSet 3 1 := by
      rw [mem_torusSet_iff]; change (Real.sqrt (0 ^ 2 + 4 ^ 2) - 3) ^ 2 + 0 ^ 2 = 1 ^ 2
      rw [show (0 : ℝ) ^ 2 + 4 ^ 2 = 4 ^ 2 by ring, Real.sqrt_sq (by norm_num)]; ring
    have hp₂ : p₂ ∈ torusSet 3 1 := by
      rw [mem_torusSet_iff]; change (Real.sqrt (3 ^ 2 + 0 ^ 2) - 3) ^ 2 + 1 ^ 2 = 1 ^ 2
      rw [show (3 : ℝ) ^ 2 + 0 ^ 2 = 3 ^ 2 by ring, Real.sqrt_sq (by norm_num)]; ring
    have hp₃ : p₃ ∈ torusSet 3 1 := by
      rw [mem_torusSet_iff]; change (Real.sqrt (2 ^ 2 + 0 ^ 2) - 3) ^ 2 + 0 ^ 2 = 1 ^ 2
      rw [show (2 : ℝ) ^ 2 + 0 ^ 2 = 2 ^ 2 by ring, Real.sqrt_sq (by norm_num)]; ring
    let x₀ : Torus 3 1 := ⟨p₀, hp₀⟩
    let x₁ : Torus 3 1 := ⟨p₁, hp₁⟩
    let x₂ : Torus 3 1 := ⟨p₂, hp₂⟩
    let x₃ : Torus 3 1 := ⟨p₃, hp₃⟩
    let X : Finset (Torus 3 1) := {x₀, x₁, x₂, x₃}
    0 < alg2BoundingVolume X ∧
    0 < alg2InitBoxLength 0 X ∧
    ∃ (hcard : torusDimFormula (0 + 1) ≤ X.card) (hℓ : 0 < alg2InitBoxLength 0 X),
      let cov := alg2FullCover 0 X (alg2InitBoxLength 0 X) hcard hℓ
        (reducedBasisZeroFirst 0) (reducedBasisZeroFirst_zero 0)
      cov.Nonempty ∧
      (∀ σ ∈ cov, σ ⊆ X ∧ σ.card = torusDimFormula 0) ∧
      (∀ x ∈ X, ∃ σ ∈ cov, x ∈ σ) := by
  intro p₀ p₁ p₂ p₃ hp₀ hp₁ hp₂ hp₃ x₀ x₁ x₂ x₃ X
  have hne0 : ∀ {a b : Torus 3 1}, (a : EuclideanSpace ℝ (Fin 3)) 0 ≠
      (b : EuclideanSpace ℝ (Fin 3)) 0 → a ≠ b := fun h hab ↦ h (by rw [hab])
  have h01 : x₀ ≠ x₁ := hne0 (by simp [x₀, x₁, p₀, p₁])
  have h02 : x₀ ≠ x₂ := hne0 (by simp [x₀, x₂, p₀, p₂])
  have h03 : x₀ ≠ x₃ := hne0 (by simp [x₀, x₃, p₀, p₃])
  have h12 : x₁ ≠ x₂ := hne0 (by simp [x₁, x₂, p₁, p₂])
  have h13 : x₁ ≠ x₃ := hne0 (by simp [x₁, x₃, p₁, p₃])
  have h23 : x₂ ≠ x₃ := hne0 (by simp [x₂, x₃, p₂, p₃])
  have hX_ne : X.Nonempty := ⟨x₀, by simp [X]⟩
  have hX_card : X.card = 4 := by
    dsimp only [X]
    rw [Finset.card_insert_of_notMem (by simp [h01, h02, h03]),
      Finset.card_insert_of_notMem (by simp [h12, h13]),
      Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
  have hdim1 : torusDimFormula (0 + 1) = 4 := by
    rw [torusDimFormula_of_le_three (by decide : 0 + 1 ≤ 3)]; decide
  have hcard : torusDimFormula (0 + 1) ≤ X.card := by omega
  have hx₀ : x₀ ∈ X := by simp [X]
  have hx₁ : x₁ ∈ X := by simp [X]
  have hx₂ : x₂ ∈ X := by simp [X]
  have hvol : 0 < alg2BoundingVolume X := by
    rw [alg2BoundingVolume_of_nonempty hX_ne, Fin.prod_univ_three]
    refine mul_pos (mul_pos ?_ ?_) ?_
    · have hlo := Finset.inf'_le (fun x : Torus 3 1 ↦ (x : EuclideanSpace ℝ (Fin 3)) 0) hx₁
      have hhi := Finset.le_sup' (fun x : Torus 3 1 ↦ (x : EuclideanSpace ℝ (Fin 3)) 0) hx₀
      simp only [x₀, x₁, p₀, p₁, Matrix.cons_val_zero] at hlo hhi; linarith
    · have hlo := Finset.inf'_le (fun x : Torus 3 1 ↦ (x : EuclideanSpace ℝ (Fin 3)) 1) hx₀
      have hhi := Finset.le_sup' (fun x : Torus 3 1 ↦ (x : EuclideanSpace ℝ (Fin 3)) 1) hx₁
      simp only [x₀, x₁, p₀, p₁, Matrix.cons_val_one, Matrix.cons_val_zero] at hlo hhi; linarith
    · have hlo := Finset.inf'_le (fun x : Torus 3 1 ↦ (x : EuclideanSpace ℝ (Fin 3)) 2) hx₀
      have hhi := Finset.le_sup' (fun x : Torus 3 1 ↦ (x : EuclideanSpace ℝ (Fin 3)) 2) hx₂
      simp only [x₀, x₂, p₀, p₂, Matrix.cons_val_two] at hlo hhi; norm_num at hlo hhi; linarith
  have hℓ : 0 < alg2InitBoxLength 0 X := alg2InitBoxLength_pos 0 hX_ne hvol
  have hsub := alg2FullCover_subset 0 X (alg2InitBoxLength 0 X) hcard hℓ
    (reducedBasisZeroFirst 0) (reducedBasisZeroFirst_zero 0)
  have hc := alg2FullCover_card 0 X (alg2InitBoxLength 0 X) hcard hℓ
    (reducedBasisZeroFirst 0) (reducedBasisZeroFirst_zero 0)
  have hcov := alg2FullCover_covers 0 X (alg2InitBoxLength 0 X) hcard hℓ
    (reducedBasisZeroFirst 0) (reducedBasisZeroFirst_zero 0)
  obtain ⟨σ₀, hσ₀, -⟩ := hcov x₀ hx₀
  exact ⟨hvol, hℓ, hcard, hℓ, ⟨σ₀, hσ₀⟩, fun σ hσ ↦ ⟨hsub σ hσ, hc σ hσ⟩, hcov⟩

/-! ### 3. Algorithm 3: Active Stencil Filter, Log Weights, and Log-Sum-Exp Equivalence -/

/-- Active stencil index set
$\mathcal{J}(\mathbf{x}) = \{j : \forall \mathbf{y} \in \sigma_j,\;
d_E(\mathbf{x}, \mathbf{y}) < R_j\}$
checked explicitly in Algorithm 3 (`alg:stable-csms`, line 7). -/
noncomputable def alg3ActiveStencils {R r : ℝ} {κ : Type*} [Fintype κ]
    (σ : κ → Finset (Torus R r)) (rad : κ → ℝ) (x : Torus R r) : Finset κ := by
  classical
  exact Finset.univ.filter fun j ↦ ∀ y ∈ σ j, ambientDist x y < rad j

theorem alg3ActiveStencils_def {R r : ℝ} {κ : Type*} [Fintype κ]
    (σ : κ → Finset (Torus R r)) (rad : κ → ℝ) (x : Torus R r) :
    alg3ActiveStencils σ rad x = (by
      classical exact Finset.univ.filter fun j ↦ ∀ y ∈ σ j, ambientDist x y < rad j) := by rfl

@[simp, grind =]
theorem mem_alg3ActiveStencils_iff {R r : ℝ} {κ : Type*} [Fintype κ]
    {σ : κ → Finset (Torus R r)} {rad : κ → ℝ} {x : Torus R r} {j : κ} :
    j ∈ alg3ActiveStencils σ rad x ↔ ∀ y ∈ σ j, ambientDist x y < rad j := by
  classical simp [alg3ActiveStencils_def]

/-- Every stencil satisfying Algorithm 3's strict distance test lies in `torusActiveStencils`. -/
theorem alg3ActiveStencils_subset_torusActiveStencils {R r : ℝ} {κ : Type*} [Fintype κ]
    (σ : κ → Finset (Torus R r)) (rad : κ → ℝ) (x : Torus R r) :
    alg3ActiveStencils σ rad x ⊆ torusActiveStencils σ rad x := fun _ hj ↦
  mem_torusActiveStencils_iff.mpr
    (mem_interior_torusStencilSupport_of_forall_lt (mem_alg3ActiveStencils_iff.mp hj))

/-- Any stencil in `torusActiveStencils \ alg3ActiveStencils` attains `ambientDist x y₀ = rad j`
for some node `y₀ ∈ σ j`, making `csmsUnnormWeight (σ j) (rad j) μ x = 0` whenever
`0 < rad j` and `0 < μ`. -/
theorem csmsUnnormWeight_eq_zero_of_mem_torusActive_not_alg3 {R r : ℝ} {κ : Type*} [Fintype κ]
    {σ : κ → Finset (Torus R r)} {rad : κ → ℝ} {μ : ℝ} {x : Torus R r} {j : κ}
    (hj_tor : j ∈ torusActiveStencils σ rad x) (hj_not : j ∉ alg3ActiveStencils σ rad x)
    (hR : 0 < rad j) (hμ : 0 < μ) :
    csmsUnnormWeight (σ j) (rad j) μ x = 0 := by
  have hsupp : ∀ y ∈ σ j, ambientDist x y ≤ rad j :=
    mem_torusStencilSupport_iff.mp (interior_subset (mem_torusActiveStencils_iff.mp hj_tor))
  have hex : ∃ y₀ ∈ σ j, rad j ≤ ambientDist x y₀ := by
    rw [mem_alg3ActiveStencils_iff] at hj_not; push Not at hj_not; exact hj_not
  obtain ⟨y₀, hy₀, hge⟩ := hex
  have heq : ambientDist x y₀ = rad j := le_antisymm (hsupp y₀ hy₀) hge
  have hfac : (max ((ambientDist x y₀)⁻¹ - (rad j)⁻¹) 0) ^ μ = 0 := by
    have hpos : 0 < ambientDist x y₀ := heq.symm ▸ hR
    have hzero : (ambientDist x y₀)⁻¹ - (rad j)⁻¹ = 0 := by
      field_simp [hpos.ne', hR.ne']; linarith
    rw [hzero, max_self, Real.zero_rpow hμ.ne']
  rw [csmsUnnormWeight_def]; exact Finset.prod_eq_zero hy₀ hfac

/-- Coverage (`lem:coverage`): if `σ` covers `X` (`X.Nonempty`) and `torusFillDist X < H`, then
`alg3ActiveStencils σ (fun j ↦ torusSupportRadius H (σ j)) x` is nonempty at every
`x : Torus R r`. -/
theorem alg3ActiveStencils_nonempty_of_coverage {R r : ℝ} {κ : Type*} [Fintype κ]
    (hRr : r < R) (hr : 0 < r) {X : Finset (Torus R r)} (hX : X.Nonempty)
    {σ : κ → Finset (Torus R r)} (hcov : ∀ y ∈ X, ∃ j : κ, y ∈ σ j)
    {H : ℝ} (hH : torusFillDist X < H) (x : Torus R r) :
    (alg3ActiveStencils σ (fun j ↦ torusSupportRadius H (σ j)) x).Nonempty := by
  have : CompactSpace (Torus R r) := compactSpace_torus hRr hr
  obtain ⟨xi, hxi, hmin⟩ := X.exists_min_image (fun y ↦ ambientDist x y) hX
  have hinf : ambientDist x xi ≤ Metric.infDist x (X : Set (Torus R r)) :=
    (Metric.le_infDist hX).mpr fun y hy ↦ by rw [← ambientDist_eq_dist]; exact hmin y hy
  have hfill : Metric.infDist x (X : Set (Torus R r)) ≤ torusFillDist X := by
    rw [torusFillDist_def]
    exact Metric.le_fillDistance_of_mem isCompact_univ.isBounded (Set.mem_univ x)
  have hx_lt : ambientDist x xi < H := (hinf.trans hfill).trans_lt hH
  obtain ⟨j, hj⟩ := hcov xi hxi
  refine ⟨j, mem_alg3ActiveStencils_iff.mpr fun y hy ↦ ?_⟩
  have htri : ambientDist x y ≤ ambientDist x xi + ambientDist xi y := by
    simpa using dist_triangle x xi y
  have hdiam : ambientDist xi y ≤ torusStencilDiam (σ j) :=
    ambientDist_le_torusStencilDiam hj hy
  rw [torusSupportRadius_def]; linarith

/-- Logarithmic unnormalized compact Shepard weight
$\log \omega_{\mu,j}(\mathbf{x}) =
\mu \sum_{y \in \sigma} [\log(1 - d_E(\mathbf{x},y)/R_j) - \log d_E(\mathbf{x},y)]$
from Algorithm 3. -/
noncomputable def logCsmsUnnormWeight {R r : ℝ} (σ : Finset (Torus R r)) (Rj μ : ℝ)
    (x : Torus R r) : ℝ :=
  μ * ∑ y ∈ σ, (Real.log (1 - ambientDist x y / Rj) - Real.log (ambientDist x y))

theorem logCsmsUnnormWeight_def {R r : ℝ} (σ : Finset (Torus R r)) (Rj μ : ℝ) (x : Torus R r) :
    logCsmsUnnormWeight σ Rj μ x =
      μ * ∑ y ∈ σ, (Real.log (1 - ambientDist x y / Rj) - Real.log (ambientDist x y)) := by rfl

/-- Exponential of `logCsmsUnnormWeight` recovers `csmsUnnormWeight` identically off the stencil
`x ∉ σ` whenever `0 < Rj` and `ambientDist x y < Rj` for all `y ∈ σ`. -/
theorem exp_logCsmsUnnormWeight_eq {R r : ℝ} {σ : Finset (Torus R r)} {Rj : ℝ} (μ : ℝ)
    {x : Torus R r} (hR : 0 < Rj) (hx : x ∉ σ) (hlt : ∀ y ∈ σ, ambientDist x y < Rj) :
    Real.exp (logCsmsUnnormWeight σ Rj μ x) = csmsUnnormWeight σ Rj μ x := by
  have hprep : ∀ y ∈ σ,
      0 < (ambientDist x y)⁻¹ - Rj⁻¹ ∧
      (1 - ambientDist x y / Rj) / ambientDist x y = (ambientDist x y)⁻¹ - Rj⁻¹ ∧
      0 < 1 - ambientDist x y / Rj ∧ 0 < ambientDist x y := by
    intro y hy
    have hd_pos : 0 < ambientDist x y := by
      rw [ambientDist_eq_dist, dist_pos]; exact (ne_of_mem_of_not_mem hy hx).symm
    have h1_pos : 0 < 1 - ambientDist x y / Rj := sub_pos.mpr ((div_lt_one hR).mpr (hlt y hy))
    have hdiv_eq : (1 - ambientDist x y / Rj) / ambientDist x y =
        (ambientDist x y)⁻¹ - Rj⁻¹ := by field_simp
    exact ⟨hdiv_eq ▸ div_pos h1_pos hd_pos, hdiv_eq, h1_pos, hd_pos⟩
  rw [logCsmsUnnormWeight_def, csmsUnnormWeight_def, Finset.mul_sum]
  have hterm : ∀ y ∈ σ,
      μ * (Real.log (1 - ambientDist x y / Rj) - Real.log (ambientDist x y)) =
        Real.log ((ambientDist x y)⁻¹ - Rj⁻¹) * μ := fun y hy ↦ by
    obtain ⟨_, hdiv_eq, h1_pos, hd_pos⟩ := hprep y hy
    rw [← Real.log_div h1_pos.ne' hd_pos.ne', hdiv_eq, mul_comm]
  rw [Finset.sum_congr rfl hterm, Real.exp_sum]
  exact Finset.prod_congr rfl fun y hy ↦ by
    obtain ⟨hdiff_pos, _, _, _⟩ := hprep y hy
    rw [← Real.rpow_def_of_pos hdiff_pos, max_eq_left hdiff_pos.le]

/-- Maximum active logarithmic weight
$a(\mathbf{x}) = \max_{j \in \mathcal{J}(\mathbf{x})} \log \omega_{\mu,j}(\mathbf{x})$
over `alg3ActiveStencils`. -/
noncomputable def maxLogCsmsWeight {R r : ℝ} {κ : Type*} [Fintype κ]
    (σ : κ → Finset (Torus R r)) (rad : κ → ℝ) (μ : ℝ) (x : Torus R r)
    (hact : (alg3ActiveStencils σ rad x).Nonempty) : ℝ :=
  (alg3ActiveStencils σ rad x).sup' hact fun j ↦ logCsmsUnnormWeight (σ j) (rad j) μ x

theorem maxLogCsmsWeight_def {R r : ℝ} {κ : Type*} [Fintype κ]
    (σ : κ → Finset (Torus R r)) (rad : κ → ℝ) (μ : ℝ) (x : Torus R r)
    (hact : (alg3ActiveStencils σ rad x).Nonempty) :
    maxLogCsmsWeight σ rad μ x hact =
      (alg3ActiveStencils σ rad x).sup' hact fun j ↦
        logCsmsUnnormWeight (σ j) (rad j) μ x := by rfl

/-- Log-sum-exp normalized blend $\widetilde{\mathcal{M}}_\mu[f](\mathbf{x})$ from Algorithm 3 at
an off-node point with nonempty `alg3ActiveStencils σ rad x`. -/
noncomputable def logSumExpBlend {R r : ℝ} {κ : Type*} [Fintype κ] (d : ℕ)
    (σ : κ → Finset (Torus R r)) (rad : κ → ℝ) (μ : ℝ) (f : Torus R r → ℝ) (x : Torus R r)
    (hact : (alg3ActiveStencils σ rad x).Nonempty) : ℝ :=
  let a := maxLogCsmsWeight σ rad μ x hact
  (∑ j ∈ alg3ActiveStencils σ rad x,
      Real.exp (logCsmsUnnormWeight (σ j) (rad j) μ x - a) * localTorusInterp R r d (σ j) f x) /
    (∑ j ∈ alg3ActiveStencils σ rad x,
      Real.exp (logCsmsUnnormWeight (σ j) (rad j) μ x - a))

theorem logSumExpBlend_def {R r : ℝ} {κ : Type*} [Fintype κ] (d : ℕ)
    (σ : κ → Finset (Torus R r)) (rad : κ → ℝ) (μ : ℝ) (f : Torus R r → ℝ) (x : Torus R r)
    (hact : (alg3ActiveStencils σ rad x).Nonempty) :
    logSumExpBlend d σ rad μ f x hact =
      (∑ j ∈ alg3ActiveStencils σ rad x,
          Real.exp (logCsmsUnnormWeight (σ j) (rad j) μ x - maxLogCsmsWeight σ rad μ x hact) *
            localTorusInterp R r d (σ j) f x) /
        (∑ j ∈ alg3ActiveStencils σ rad x,
          Real.exp (logCsmsUnnormWeight (σ j) (rad j) μ x - maxLogCsmsWeight σ rad μ x hact)) :=
  by rfl

/-- Complete Algorithm 3 evaluation: returns `f x` at data nodes `x ∈ X`, `logSumExpBlend` off
`X` when `alg3ActiveStencils σ rad x` is nonempty, and `0` otherwise. -/
noncomputable def alg3Eval {R r : ℝ} {κ : Type*} [Fintype κ] (d : ℕ)
    (X : Finset (Torus R r)) (σ : κ → Finset (Torus R r)) (rad : κ → ℝ) (μ : ℝ)
    (f : Torus R r → ℝ) (x : Torus R r) : ℝ := by
  classical
  exact if x ∈ X then f x else
    if hact : (alg3ActiveStencils σ rad x).Nonempty then
      logSumExpBlend d σ rad μ f x hact
    else 0

theorem alg3Eval_def {R r : ℝ} {κ : Type*} [Fintype κ] (d : ℕ)
    (X : Finset (Torus R r)) (σ : κ → Finset (Torus R r)) (rad : κ → ℝ) (μ : ℝ)
    (f : Torus R r → ℝ) (x : Torus R r) :
    alg3Eval d X σ rad μ f x = (by classical
      exact if x ∈ X then f x else
        if hact : (alg3ActiveStencils σ rad x).Nonempty then
          logSumExpBlend d σ rad μ f x hact else 0) := by rfl

@[simp]
theorem alg3Eval_of_mem {R r : ℝ} {κ : Type*} [Fintype κ] (d : ℕ)
    {X : Finset (Torus R r)} (σ : κ → Finset (Torus R r)) (rad : κ → ℝ) (μ : ℝ)
    (f : Torus R r → ℝ) {x : Torus R r} (hx : x ∈ X) :
    alg3Eval d X σ rad μ f x = f x := by classical simp [alg3Eval_def, hx]

theorem alg3Eval_of_not_mem {R r : ℝ} {κ : Type*} [Fintype κ] (d : ℕ)
    {X : Finset (Torus R r)} (σ : κ → Finset (Torus R r)) (rad : κ → ℝ) (μ : ℝ)
    (f : Torus R r → ℝ) {x : Torus R r} (hx : x ∉ X)
    (hact : (alg3ActiveStencils σ rad x).Nonempty) :
    alg3Eval d X σ rad μ f x = logSumExpBlend d σ rad μ f x hact := by
  classical simp [alg3Eval_def, hx, hact]

theorem alg3Eval_of_not_nonempty {R r : ℝ} {κ : Type*} [Fintype κ] (d : ℕ)
    {X : Finset (Torus R r)} (σ : κ → Finset (Torus R r)) (rad : κ → ℝ) (μ : ℝ)
    (f : Torus R r → ℝ) {x : Torus R r} (hx : x ∉ X)
    (hact : ¬ (alg3ActiveStencils σ rad x).Nonempty) :
    alg3Eval d X σ rad μ f x = 0 := by classical simp [alg3Eval_def, hx, hact]

/-- Strict positivity of the compactly supported weight denominator off `X` whenever
`alg3ActiveStencils σ rad x` is nonempty, `0 < rad j`, and `0 < μ`. -/
theorem csmsDenom_pos_of_alg3Active_nonempty {R r : ℝ} {κ : Type*} [Fintype κ]
    {X : Finset (Torus R r)} {σ : κ → Finset (Torus R r)} {rad : κ → ℝ} {μ : ℝ}
    {x : Torus R r} (hact : (alg3ActiveStencils σ rad x).Nonempty)
    (hsub : ∀ j : κ, σ j ⊆ X) (hrad : ∀ j : κ, 0 < rad j) (hμ : 0 < μ) (hx : x ∉ X) :
    0 < ∑ k ∈ torusActiveStencils σ rad x, csmsUnnormWeight (σ k) (rad k) μ x := by
  obtain ⟨j, hj⟩ := hact
  have hj_tor : j ∈ torusActiveStencils σ rad x :=
    alg3ActiveStencils_subset_torusActiveStencils σ rad x hj
  have hw_pos : 0 < csmsUnnormWeight (σ j) (rad j) μ x :=
    (csmsUnnormWeight_pos_iff (fun hmem ↦ hx (hsub j hmem)) (hrad j) hμ).mpr
      (mem_alg3ActiveStencils_iff.mp hj)
  exact hw_pos.trans_le
    (Finset.single_le_sum (fun k _ ↦ csmsUnnormWeight_nonneg (σ k) (rad k) μ x) hj_tor)

/-- Exact mathematical equivalence between the log-sum-exp evaluation `alg3Eval` and `csmsOperator`
for every `x : Torus R r` whenever `σ j ⊆ X`, `0 < rad j`, `0 < μ`, and `alg3ActiveStencils` is
nonempty off `X`. -/
theorem alg3Eval_eq_csmsOperator {R r : ℝ} {κ : Type*} [Fintype κ] (d : ℕ)
    {X : Finset (Torus R r)} {σ : κ → Finset (Torus R r)} {rad : κ → ℝ} (μ : ℝ)
    (f : Torus R r → ℝ) (hsub : ∀ j : κ, σ j ⊆ X) (hrad : ∀ j : κ, 0 < rad j)
    (hμ : 0 < μ) (hact : ∀ x : Torus R r, x ∉ X → (alg3ActiveStencils σ rad x).Nonempty)
    (x : Torus R r) :
    alg3Eval d X σ rad μ f x = csmsOperator d X σ rad μ f x := by
  by_cases hx : x ∈ X
  · rw [alg3Eval_of_mem d σ rad μ f hx, csmsOperator_of_mem d σ rad μ f hx]
  · have hactx := hact x hx
    rw [alg3Eval_of_not_mem d σ rad μ f hx hactx, csmsOperator_of_not_mem d σ rad μ f hx,
      logSumExpBlend_def]
    set a := maxLogCsmsWeight σ rad μ x hactx
    have hexp : ∀ j ∈ alg3ActiveStencils σ rad x,
        Real.exp (logCsmsUnnormWeight (σ j) (rad j) μ x) =
          csmsUnnormWeight (σ j) (rad j) μ x := fun j hj ↦
      exp_logCsmsUnnormWeight_eq μ (hrad j) (fun hmem ↦ hx (hsub j hmem))
        (mem_alg3ActiveStencils_iff.mp hj)
    have hexp_sub : ∀ j ∈ alg3ActiveStencils σ rad x,
        Real.exp (logCsmsUnnormWeight (σ j) (rad j) μ x - a) =
          csmsUnnormWeight (σ j) (rad j) μ x * Real.exp (-a) := fun j hj ↦ by
      rw [sub_eq_add_neg, Real.exp_add, hexp j hj]
    have hnum : (∑ j ∈ alg3ActiveStencils σ rad x,
        Real.exp (logCsmsUnnormWeight (σ j) (rad j) μ x - a) * localTorusInterp R r d (σ j) f x) =
        (∑ j ∈ alg3ActiveStencils σ rad x,
          csmsUnnormWeight (σ j) (rad j) μ x * localTorusInterp R r d (σ j) f x) *
          Real.exp (-a) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j hj ↦ by rw [hexp_sub j hj, mul_right_comm]
    have hden : (∑ j ∈ alg3ActiveStencils σ rad x,
        Real.exp (logCsmsUnnormWeight (σ j) (rad j) μ x - a)) =
        (∑ j ∈ alg3ActiveStencils σ rad x, csmsUnnormWeight (σ j) (rad j) μ x) *
          Real.exp (-a) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl hexp_sub
    have hden_eq : (∑ k ∈ alg3ActiveStencils σ rad x, csmsUnnormWeight (σ k) (rad k) μ x) =
        ∑ k ∈ torusActiveStencils σ rad x, csmsUnnormWeight (σ k) (rad k) μ x :=
      Finset.sum_subset (alg3ActiveStencils_subset_torusActiveStencils σ rad x) fun j hj hj_not ↦
        csmsUnnormWeight_eq_zero_of_mem_torusActive_not_alg3 hj hj_not (hrad j) hμ
    have hnum_eq : (∑ j ∈ alg3ActiveStencils σ rad x,
          csmsUnnormWeight (σ j) (rad j) μ x * localTorusInterp R r d (σ j) f x) =
        ∑ j ∈ torusActiveStencils σ rad x,
          csmsUnnormWeight (σ j) (rad j) μ x * localTorusInterp R r d (σ j) f x :=
      Finset.sum_subset (alg3ActiveStencils_subset_torusActiveStencils σ rad x) fun j hj hj_not ↦ by
        rw [csmsUnnormWeight_eq_zero_of_mem_torusActive_not_alg3 hj hj_not (hrad j) hμ, zero_mul]
    rw [hnum, hden, mul_div_mul_right _ _ (Real.exp_ne_zero (-a)), hnum_eq, hden_eq, Finset.sum_div]
    exact Finset.sum_congr rfl fun j hj ↦ by
      rw [csmsWeight_of_mem_active μ hj, div_mul_eq_mul_div]

/-- Coverage specialization of `alg3Eval_eq_csmsOperator` with practical support radii
`torusSupportRadius H (σ j)` under `torusFillDist X < H` and `0 < μ`. -/
theorem alg3Eval_eq_csmsOperator_of_coverage {R r : ℝ} {κ : Type*} [Fintype κ]
    (hRr : r < R) (hr : 0 < r) (d : ℕ) {X : Finset (Torus R r)} (hX : X.Nonempty)
    {σ : κ → Finset (Torus R r)} (hcov : ∀ y ∈ X, ∃ j : κ, y ∈ σ j)
    (hsub : ∀ j : κ, σ j ⊆ X) {H : ℝ} (hH : torusFillDist X < H)
    {μ : ℝ} (hμ : 0 < μ) (f : Torus R r → ℝ) (x : Torus R r) :
    alg3Eval d X σ (fun j ↦ torusSupportRadius H (σ j)) μ f x =
      csmsOperator d X σ (fun j ↦ torusSupportRadius H (σ j)) μ f x :=
  have hH_pos : 0 < H := (torusFillDist_nonneg X).trans_lt hH
  have hrad : ∀ j : κ, 0 < torusSupportRadius H (σ j) := fun j ↦ by
    rw [torusSupportRadius_def]; linarith [torusStencilDiam_nonneg (σ j)]
  alg3Eval_eq_csmsOperator d μ f hsub hrad hμ
    (fun y _ ↦ alg3ActiveStencils_nonempty_of_coverage hRr hr hX hcov hH y) x

/-- End-to-end polynomial reproduction combining Algorithm 2 (`alg2FullCover`) and Algorithm 3
(`alg3Eval`) under `torusFillDist X < H`, `0 < μ`, and unisolvency of the selected stencils. -/
theorem alg3Eval_alg2FullCover_reproduce_poly {R r : ℝ} (hRr : r < R) (hr : 0 < r)
    (d : ℕ) {X : Finset (Torus R r)} (hX : X.Nonempty)
    (hcard : torusDimFormula (d + 1) ≤ X.card) {ℓ H μ : ℝ} (hℓ : 0 < ℓ)
    (hH : torusFillDist X < H) (hμ : 0 < μ)
    (eB : Fin (torusDimFormula d) ≃ reducedExponentFinset d)
    (h0 : (eB ⟨0, torusDimFormula_pos d⟩).1 = 0)
    (huni : ∀ σ ∈ alg2FullCover d X ℓ hcard hℓ eB h0, IsTorusUnisolvent R r d σ)
    {p : Torus R r → ℝ} (hp : p ∈ torusPolySpace R r d) (x : Torus R r) :
    let cov := alg2FullCover d X ℓ hcard hℓ eB h0
    alg3Eval d X (fun σ : cov ↦ σ.1) (fun σ : cov ↦ torusSupportRadius H σ.1) μ p x = p x := by
  intro cov
  have hcov : ∀ y ∈ X, ∃ σ : cov, y ∈ σ.1 := fun y hy ↦
    let ⟨σ, hσ, hyσ⟩ := alg2FullCover_covers d X ℓ hcard hℓ eB h0 y hy
    ⟨⟨σ, hσ⟩, hyσ⟩
  have hsub : ∀ σ : cov, σ.1 ⊆ X := fun σ ↦ alg2FullCover_subset d X ℓ hcard hℓ eB h0 σ.1 σ.2
  rw [alg3Eval_eq_csmsOperator_of_coverage hRr hr d hX hcov hsub hH hμ p x]
  exact congrFun (csmsOperator_reproduce_poly_of_coverage hRr hr hX hcov hsub
    (fun σ ↦ huni σ.1 σ.2) hH hμ hp) x

end Papers.arxiv_2609_02259

end
