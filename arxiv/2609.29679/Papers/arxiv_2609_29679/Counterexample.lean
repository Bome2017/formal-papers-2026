module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Loris Arnold, "Uniform Kreiss boundedness
   does not imply strong Cesàro boundedness", arXiv:2609.29679v1,
   https://arxiv.org/abs/2609.29679v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_29679.ConditionalBasis
public import Papers.arxiv_2609_29679.DirectSumOperator
public import Papers.arxiv_2609_29679.LacunaryVariation
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2609_29679.WeylEquidistribution

/-!
# Separable Hilbert Counterexample Separating Uniform Kreiss and Strong Cesàro Boundedness

This module assembles the conditional Hilbert-space bases, lacunary trigonometric Cesàro variation
estimates, unimodular phase selection, Riemann-integrable Weyl equidistribution, and `ℓ²`-direct-sum
operator theory from the companion modules to construct a bounded linear operator on a separable
complex Hilbert space that is uniformly Kreiss bounded but not strongly Cesàro bounded, proved in
Lean with standard Lean axioms.

For parameters `0 < α < 1` and `0 < q < 1` and each block index `n : ℕ+`, we define the
finite-dimensional operator `counterexampleBlock α q n` on `EuclideanSpace ℂ (Fin (2 * (n : ℕ)))`
acting diagonally on `conditionalBasis α (n : ℕ)` with unit-circle eigenvalues
`Circle.exp (lacunaryIndepAngles q (2 * (n : ℕ)) j)`. Summation by parts along the conditional
basis yields:
* a block-independent operator-norm bound `1 + (π / 4) * partialSumBoundConst α`, so the orthogonal
  `ℓ²`-direct sum `counterexampleFamilyOperator α q` on `CounterexampleHilbertSpace` is a bounded
  linear operator;
* a block- and order-independent rotated Cesàro mean bound `1 + partialSumBoundConst α * V_q` across
  all `m ≥ 1`, `ζ : Circle`, and `n : ℕ+`, establishing uniform Kreiss boundedness of
  `counterexampleFamilyOperator α q` for all `0 < α < 1` and `0 < q < 1`;
* a unimodular Cesàro mean lower bound `((n : ℝ) ^ (α - 1 / 2)) / 8` on block `n` via Kronecker
  orbit equidistribution and unimodular phase selection, which diverges as `n → ∞` whenever
  `1 / 2 < α < 1` and rules out strong Cesàro boundedness.

Specializing to `α = 3 / 4` and `q = 1 / 4` gives the concrete operator `counterexampleOperator`
witnessing `exists_isUniformlyKreissBounded_not_isStronglyCesaroBounded`.

## Main declarations

* `Papers.«arxiv-2609.29679».counterexampleBlock`: finite-dimensional block operator `T_n` on
  `EuclideanSpace ℂ (Fin (2 * (n : ℕ)))`, with `norm_counterexampleBlock_le`,
  `rotatedCesaroMean_counterexampleBlock_eq`,
  `exists_norm_rotatedCesaroMean_counterexampleBlock_le`, and
  `exists_large_unimodularCesaroMean_counterexampleBlock`.
* `Papers.«arxiv-2609.29679».CounterexampleHilbertSpace`: the separable complex Hilbert space
  `lp (fun n : ℕ+ ↦ EuclideanSpace ℂ (Fin (2 * (n : ℕ)))) 2`.
* `Papers.«arxiv-2609.29679».counterexampleFamilyOperator` and
  `Papers.«arxiv-2609.29679».counterexampleOperator`: parameterized and concrete (`α = 3 / 4`,
  `q = 1 / 4`) direct-sum operators on `CounterexampleHilbertSpace`.
* `Papers.«arxiv-2609.29679».isUniformlyKreissBounded_counterexampleFamilyOperator`,
  `Papers.«arxiv-2609.29679».exists_large_unimodularCesaroMean_counterexampleFamilyOperator`,
  `Papers.«arxiv-2609.29679».not_isStronglyCesaroBounded_counterexampleFamilyOperator`, and
  `Papers.«arxiv-2609.29679».isUniformlyKreissBounded_and_not_isStronglyCesaroBounded_family`.
* `Papers.«arxiv-2609.29679».isUniformlyKreissBounded_counterexampleOperator`,
  `Papers.«arxiv-2609.29679».not_isStronglyCesaroBounded_counterexampleOperator`, and
  `Papers.«arxiv-2609.29679».exists_isUniformlyKreissBounded_not_isStronglyCesaroBounded`:
  concrete separation and existential main theorem on a separable complex Hilbert space.

## Source correspondence

* Main theorem (`\label{thm:main}`):
  `Papers.«arxiv-2609.29679».exists_isUniformlyKreissBounded_not_isStronglyCesaroBounded`,
  `Papers.«arxiv-2609.29679».counterexampleOperator`,
  `Papers.«arxiv-2609.29679».isUniformlyKreissBounded_counterexampleOperator`,
  `Papers.«arxiv-2609.29679».not_isStronglyCesaroBounded_counterexampleOperator`.
* Block operator `T_n`, uniform operator-norm bound, and rotated Cesàro mean bound in the proof of
  `\label{thm:main}`:
  `Papers.«arxiv-2609.29679».counterexampleBlock`,
  `Papers.«arxiv-2609.29679».norm_counterexampleBlock_le`,
  `Papers.«arxiv-2609.29679».rotatedCesaroMean_counterexampleBlock_eq`,
  `Papers.«arxiv-2609.29679».exists_norm_rotatedCesaroMean_counterexampleBlock_le`,
  `Papers.«arxiv-2609.29679».isUniformlyKreissBounded_counterexampleFamilyOperator`.
* Unimodular sign approximation (`\label{eq:sign-approximation}`), block Cesàro growth lower bound
  (`\label{eq:large-Cesaro}`), and failure of strong Cesàro boundedness on the `ℓ²`-direct sum:
  `Papers.«arxiv-2609.29679».exists_large_unimodularCesaroMean_counterexampleBlock`,
  `Papers.«arxiv-2609.29679».exists_large_unimodularCesaroMean_counterexampleFamilyOperator`,
  `Papers.«arxiv-2609.29679».not_isStronglyCesaroBounded_counterexampleFamilyOperator`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2609_29679

/-! ### Private basis, phase, and summation-by-parts helpers -/

private lemma clm_eq_of_basis_eq {N : ℕ}
    (b : Module.Basis (Fin N) ℂ (EuclideanSpace ℂ (Fin N)))
    {T S : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)}
    (h : ∀ j : Fin N, T (b j) = S (b j)) : T = S := by
  ext1 x
  rw [← b.sum_repr x, map_sum, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, map_smul, h j]

private lemma circleExp_arg_coe (ζ : Circle) :
    Circle.exp (Complex.arg (ζ : ℂ)) = ζ := by
  apply Subtype.ext
  rw [Circle.coe_exp]
  have h := Complex.norm_mul_exp_arg_mul_I (ζ : ℂ)
  rwa [Circle.norm_coe, Complex.ofReal_one, one_mul] at h

/-- Summation-by-parts operator-norm bound for a diagonal multiplier in `conditionalBasis α n`
whenever the terminal weight has norm at most `1`. -/
private lemma norm_basisDiagMultiplier_conditionalBasis_le_of_variation {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (n : ℕ+)
    (a : Fin (2 * (n : ℕ)) → ℂ)
    (hlast : ‖a ⟨2 * (n : ℕ) - 1, Nat.sub_lt (by positivity) zero_lt_one⟩‖ ≤ 1) :
    ‖basisDiagMultiplier (conditionalBasis α (n : ℕ)) a‖ ≤
      1 + partialSumBoundConst α *
        ∑ j : Fin (2 * (n : ℕ) - 1),
          ‖a ⟨j.1, lt_of_lt_of_le j.2 (Nat.sub_le (2 * (n : ℕ)) 1)⟩ -
            a ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩‖ := by
  have hN : 1 ≤ 2 * (n : ℕ) := by
    have hn : 1 ≤ (n : ℕ) := n.pos
    omega
  rw [basisDiagMultiplier_eq_summation_by_parts hN (conditionalBasis α (n : ℕ)) a]
  let aLast : ℂ := a ⟨2 * (n : ℕ) - 1, Nat.sub_lt hN zero_lt_one⟩
  have hid_norm :
      ‖ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin (2 * (n : ℕ))))‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp
  have hhead :
      ‖aLast • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin (2 * (n : ℕ))))‖ ≤ 1 := by
    rw [norm_smul]
    have ha : ‖aLast‖ ≤ 1 := hlast
    nlinarith [norm_nonneg
      (ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin (2 * (n : ℕ)))))]
  have hsum :
      ‖∑ j : Fin (2 * (n : ℕ) - 1),
          (a ⟨j.1, lt_of_lt_of_le j.2 (Nat.sub_le (2 * (n : ℕ)) 1)⟩ -
            a ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩) •
            basisPartialSumProj (conditionalBasis α (n : ℕ)) (j.1 + 1)‖ ≤
        partialSumBoundConst α *
          ∑ j : Fin (2 * (n : ℕ) - 1),
            ‖a ⟨j.1, lt_of_lt_of_le j.2 (Nat.sub_le (2 * (n : ℕ)) 1)⟩ -
              a ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩‖ := by
    calc
      ‖∑ j : Fin (2 * (n : ℕ) - 1),
          (a ⟨j.1, lt_of_lt_of_le j.2 (Nat.sub_le (2 * (n : ℕ)) 1)⟩ -
            a ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩) •
            basisPartialSumProj (conditionalBasis α (n : ℕ)) (j.1 + 1)‖
          ≤ ∑ j : Fin (2 * (n : ℕ) - 1),
              ‖(a ⟨j.1, lt_of_lt_of_le j.2 (Nat.sub_le (2 * (n : ℕ)) 1)⟩ -
                a ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩) •
                basisPartialSumProj (conditionalBasis α (n : ℕ)) (j.1 + 1)‖ :=
            norm_sum_le _ _
      _ ≤ ∑ j : Fin (2 * (n : ℕ) - 1),
            ‖a ⟨j.1, lt_of_lt_of_le j.2 (Nat.sub_le (2 * (n : ℕ)) 1)⟩ -
              a ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩‖ * partialSumBoundConst α := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [norm_smul]
          gcongr
          exact norm_basisPartialSumProj_conditionalBasis_le hα0 hα1 n.pos (j.1 + 1)
      _ = partialSumBoundConst α *
            ∑ j : Fin (2 * (n : ℕ) - 1),
              ‖a ⟨j.1, lt_of_lt_of_le j.2 (Nat.sub_le (2 * (n : ℕ)) 1)⟩ -
                a ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩‖ := by
          rw [← Finset.sum_mul, mul_comm]
  exact (norm_add_le _ _).trans (add_le_add hhead hsum)

/-! ### Finite-dimensional block operators `T_n` on `ℂ^{2n}` -/

/-- The finite-dimensional block operator `T_n` on `EuclideanSpace ℂ (Fin (2 * (n : ℕ)))`
(`n : ℕ+`), acting diagonally on `conditionalBasis α (n : ℕ)` with unit-circle eigenvalues
`Circle.exp (lacunaryIndepAngles q (2 * (n : ℕ)) j)`. -/
noncomputable def counterexampleBlock (α q : ℝ) (n : ℕ+) :
    EuclideanSpace ℂ (Fin (2 * (n : ℕ))) →L[ℂ] EuclideanSpace ℂ (Fin (2 * (n : ℕ))) :=
  basisDiagMultiplier (conditionalBasis α (n : ℕ))
    (fun j ↦ (Circle.exp (lacunaryIndepAngles q (2 * (n : ℕ)) j) : ℂ))

/-- Definitional formula for `counterexampleBlock`. -/
theorem counterexampleBlock_def (α q : ℝ) (n : ℕ+) :
    counterexampleBlock α q n =
      basisDiagMultiplier (conditionalBasis α (n : ℕ))
        (fun j ↦ (Circle.exp (lacunaryIndepAngles q (2 * (n : ℕ)) j) : ℂ)) := by
  rfl

/-- Action of `counterexampleBlock α q n` on the `j`-th vector of `conditionalBasis α (n : ℕ)`. -/
@[simp, grind =]
theorem counterexampleBlock_apply_basis (α q : ℝ) (n : ℕ+) (j : Fin (2 * (n : ℕ))) :
    counterexampleBlock α q n (conditionalBasis α (n : ℕ) j) =
      (Circle.exp (lacunaryIndepAngles q (2 * (n : ℕ)) j) : ℂ) •
        conditionalBasis α (n : ℕ) j := by
  rw [counterexampleBlock_def, basisDiagMultiplier_apply_basis]

/-- Uniform operator-norm bound `‖counterexampleBlock α q n‖ ≤ 1 + (π / 4) * K_α` across all
`n : ℕ+` for `0 < α < 1` and `0 < q < 1`. -/
theorem norm_counterexampleBlock_le {α q : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ+) :
    ‖counterexampleBlock α q n‖ ≤ 1 + (Real.pi / 4) * partialSumBoundConst α := by
  rw [counterexampleBlock_def]
  have hK_pos : 0 < partialSumBoundConst α := partialSumBoundConst_pos hα1
  have hvar := norm_basisDiagMultiplier_conditionalBasis_le_of_variation hα0 hα1 n
    (fun j ↦ (Circle.exp (lacunaryIndepAngles q (2 * (n : ℕ)) j) : ℂ))
    (by rw [Circle.norm_coe])
  have hsum := sum_norm_circleExp_lacunaryIndepAngles_sub_le hq0 hq1 (2 * (n : ℕ))
  calc
    ‖basisDiagMultiplier (conditionalBasis α (n : ℕ))
        (fun j ↦ (Circle.exp (lacunaryIndepAngles q (2 * (n : ℕ)) j) : ℂ))‖
        ≤ 1 + partialSumBoundConst α *
            ∑ j : Fin (2 * (n : ℕ) - 1),
              ‖(Circle.exp (lacunaryIndepAngles q (2 * (n : ℕ)) ⟨j.1, _⟩) : ℂ) -
                (Circle.exp (lacunaryIndepAngles q (2 * (n : ℕ)) ⟨j.1 + 1, _⟩) : ℂ)‖ := hvar
    _ ≤ 1 + partialSumBoundConst α * (Real.pi / 4) := by
        gcongr
    _ = 1 + (Real.pi / 4) * partialSumBoundConst α := by ring

/-- Uniform norm boundedness of the block family `n ↦ counterexampleBlock α q n` for `0 < α < 1`
and `0 < q < 1`. -/
theorem exists_norm_counterexampleBlock_le {α q : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ+, ‖counterexampleBlock α q n‖ ≤ C := by
  have hK_pos : 0 < partialSumBoundConst α := partialSumBoundConst_pos hα1
  exact ⟨1 + (Real.pi / 4) * partialSumBoundConst α, by positivity,
    norm_counterexampleBlock_le hα0 hα1 hq0 hq1⟩

/-- Action of `rotatedCesaroMean (counterexampleBlock α q n) m ζ` on each vector of
`conditionalBasis α (n : ℕ)` when `Circle.exp φ = ζ`. -/
theorem rotatedCesaroMean_counterexampleBlock_apply_basis (α q : ℝ) (n : ℕ+) (m : ℕ)
    (ζ : Circle) {φ : ℝ} (hφ : Circle.exp φ = ζ) (j : Fin (2 * (n : ℕ))) :
    rotatedCesaroMean (counterexampleBlock α q n) m ζ (conditionalBasis α (n : ℕ) j) =
      cesaroTrigKernel m (φ + lacunaryIndepAngles q (2 * (n : ℕ)) j) •
        conditionalBasis α (n : ℕ) j := by
  rw [rotatedCesaroMean_apply_eigenvector (counterexampleBlock_apply_basis α q n j) m ζ,
    cesaroTrigKernel_eq_sum_circleExp_pow]
  congr 2
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← hφ, ← Circle.coe_mul, ← Circle.exp_add]

/-- Representation of `rotatedCesaroMean (counterexampleBlock α q n) m ζ` as a diagonal multiplier
in `conditionalBasis α (n : ℕ)` with weights `cesaroTrigKernel m (φ + θ_{n,j})` whenever
`Circle.exp φ = ζ`. -/
theorem rotatedCesaroMean_counterexampleBlock_eq (α q : ℝ) (n : ℕ+) (m : ℕ) (ζ : Circle)
    {φ : ℝ} (hφ : Circle.exp φ = ζ) :
    rotatedCesaroMean (counterexampleBlock α q n) m ζ =
      basisDiagMultiplier (conditionalBasis α (n : ℕ))
        (fun j ↦ cesaroTrigKernel m (φ + lacunaryIndepAngles q (2 * (n : ℕ)) j)) := by
  refine clm_eq_of_basis_eq (conditionalBasis α (n : ℕ)) fun j ↦ ?_
  rw [rotatedCesaroMean_counterexampleBlock_apply_basis α q n m ζ hφ j,
    basisDiagMultiplier_apply_basis]

/-- Canonical-argument specialization of `rotatedCesaroMean_counterexampleBlock_eq` for an
arbitrary rotation `ζ : Circle` using `φ = Complex.arg (ζ : ℂ)`. -/
theorem rotatedCesaroMean_counterexampleBlock_eq_arg (α q : ℝ) (n : ℕ+) (m : ℕ) (ζ : Circle) :
    rotatedCesaroMean (counterexampleBlock α q n) m ζ =
      basisDiagMultiplier (conditionalBasis α (n : ℕ))
        (fun j ↦ cesaroTrigKernel m
          (Complex.arg (ζ : ℂ) + lacunaryIndepAngles q (2 * (n : ℕ)) j)) :=
  rotatedCesaroMean_counterexampleBlock_eq α q n m ζ (circleExp_arg_coe ζ)

/-- Uniform upper bound on the rotated Cesàro means of `counterexampleBlock α q n` over all
`m ≥ 1`, `ζ : Circle`, and `n : ℕ+` when `0 < α < 1` and `0 < q < 1`. -/
theorem exists_norm_rotatedCesaroMean_counterexampleBlock_le {α q : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ m : ℕ, 1 ≤ m → ∀ (ζ : Circle) (n : ℕ+),
      ‖rotatedCesaroMean (counterexampleBlock α q n) m ζ‖ ≤ M := by
  obtain ⟨V, hV_pos, hV⟩ := exists_lacunary_variation_bound_pointwise hq0 hq1
  have hK_pos : 0 < partialSumBoundConst α := partialSumBoundConst_pos hα1
  refine ⟨1 + partialSumBoundConst α * V, by positivity, fun m hm ζ n ↦ ?_⟩
  let φ : ℝ := Complex.arg (ζ : ℂ)
  let N : ℕ := 2 * (n : ℕ)
  have hN : 1 ≤ N := by
    have hn : 1 ≤ (n : ℕ) := n.pos
    dsimp [N]
    omega
  let θ : Fin N → ℝ := lacunaryIndepAngles q N
  rw [rotatedCesaroMean_counterexampleBlock_eq α q n m ζ (circleExp_arg_coe ζ)]
  have hvar := norm_basisDiagMultiplier_conditionalBasis_le_of_variation hα0 hα1 n
    (fun j ↦ cesaroTrigKernel m (φ + θ j))
    (norm_cesaroTrigKernel_le_one hm _)
  have hsum_eq :
      (∑ j : Fin (N - 1),
          ‖cesaroTrigKernel m (φ + θ ⟨j.1, lt_of_lt_of_le j.2 (Nat.sub_le N 1)⟩) -
            cesaroTrigKernel m (φ + θ ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩)‖) =
        ∑ j : Fin (N - 1),
          ‖cesaroTrigKernel m (φ + θ ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩) -
            cesaroTrigKernel m (φ + θ ⟨j.1, lt_of_lt_of_le j.2 (Nat.sub_le N 1)⟩)‖ :=
    Finset.sum_congr rfl fun j _ ↦ norm_sub_rev _ _
  have hsum_le :
      ∑ j : Fin (N - 1),
          ‖cesaroTrigKernel m (φ + θ ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩) -
            cesaroTrigKernel m (φ + θ ⟨j.1, lt_of_lt_of_le j.2 (Nat.sub_le N 1)⟩)‖ ≤ V :=
    hV m N hm hN θ
      (lacunaryIndepAngles_pos hq0 hq1 N)
      (strictAnti_lacunaryIndepAngles hq0 hq1 N)
      (lacunaryIndepAngles_lt_pi_div_four hq0 hq1 N ⟨0, hN⟩).le
      (lacunaryIndepAngles_succ_le hq0 hq1 N)
      φ
  calc
    ‖basisDiagMultiplier (conditionalBasis α (n : ℕ))
        (fun j ↦ cesaroTrigKernel m (φ + θ j))‖
        ≤ 1 + partialSumBoundConst α *
            ∑ j : Fin (N - 1),
              ‖cesaroTrigKernel m (φ + θ ⟨j.1, lt_of_lt_of_le j.2 (Nat.sub_le N 1)⟩) -
                cesaroTrigKernel m (φ + θ ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩)‖ := hvar
    _ = 1 + partialSumBoundConst α *
          ∑ j : Fin (N - 1),
            ‖cesaroTrigKernel m (φ + θ ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩) -
              cesaroTrigKernel m (φ + θ ⟨j.1, lt_of_lt_of_le j.2 (Nat.sub_le N 1)⟩)‖ := by
        rw [hsum_eq]
    _ ≤ 1 + partialSumBoundConst α * V := by
        gcongr

/-- **Block unimodular Cesàro growth lower bound**: for `0 < α < 1`, `0 < q < 1`, and `n : ℕ+`,
there exist an averaging length `M ≥ 1` and unimodular weights `γ : Fin M → Circle` such that
`((n : ℝ) ^ (α - 1 / 2)) / 8 ≤ ‖unimodularCesaroMean (counterexampleBlock α q n) M γ‖`. -/
theorem exists_large_unimodularCesaroMean_counterexampleBlock {α q : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ+) :
    ∃ M : ℕ, 1 ≤ M ∧ ∃ γ : Fin M → Circle,
      ((n : ℝ) ^ (α - 1 / 2)) / 8 ≤
        ‖unimodularCesaroMean (counterexampleBlock α q n) M γ‖ := by
  let d : ℕ := 2 * (n : ℕ)
  have hd : 1 ≤ d := by
    have hn : 1 ≤ (n : ℕ) := n.pos
    dsimp [d]
    omega
  let θ : Fin d → ℝ := lacunaryIndepAngles q d
  have hθ : LinearIndependent ℚ (Fin.cons (1 : ℝ) (fun j : Fin d ↦ θ j / (2 * Real.pi))) :=
    linearIndependent_lacunaryIndepAngles hq0 hq1 d
  let ε : Fin d → ℝ := fun j ↦ (-1 : ℝ) ^ ((j : ℕ) + 1)
  have hε : ∀ j : Fin d, ε j = -1 ∨ ε j = 1 := fun j ↦
    (neg_one_pow_eq_or ℝ ((j : ℕ) + 1)).symm
  obtain ⟨M, hM, happrox⟩ := exists_cesaro_kroneckerOrbit_phase_approx hd hθ hε
  let γ : Fin M → Circle := fun k ↦ phaseSelectionMap ε (kroneckerOrbit θ (k : ℕ))
  refine ⟨M, hM, γ, ?_⟩
  let b := conditionalBasis α (n : ℕ)
  let a : Fin d → ℂ := fun j ↦
    (M : ℂ)⁻¹ * ∑ k ∈ Finset.range M,
      (phaseSelectionMap ε (kroneckerOrbit θ k) : ℂ) * (kroneckerOrbit θ k j : ℂ)
  have hA_eq : unimodularCesaroMean (counterexampleBlock α q n) M γ = basisDiagMultiplier b a := by
    refine clm_eq_of_basis_eq b fun j ↦ ?_
    rw [unimodularCesaroMean_apply_eigenvector (counterexampleBlock_apply_basis α q n j) M γ,
      basisDiagMultiplier_apply_basis]
    congr 2
    rw [← Fin.sum_univ_eq_sum_range
      (fun k ↦ (phaseSelectionMap ε (kroneckerOrbit θ k) : ℂ) * (kroneckerOrbit θ k j : ℂ)) M]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [kroneckerOrbit_eq_pow, Circle.coe_pow]
  let c : ℝ := phaseSelectionConstant d
  have hc_pos : 0 < c := phaseSelectionConstant_pos hd
  let r : Fin d → ℂ := fun j ↦ a j - (c : ℂ) * (-1 : ℂ) ^ ((j : ℕ) + 1)
  have hr_bound : ∀ j : Fin d, ‖r j‖ ≤ c / 16 := by
    intro j
    have hε_coe : (ε j : ℂ) = (-1 : ℂ) ^ ((j : ℕ) + 1) := by
      dsimp [ε]
      push_cast
      rfl
    simpa [r, a, c, hε_coe] using happrox j
  have ha_split : a = ((c : ℂ) • fun j : Fin d ↦ (-1 : ℂ) ^ ((j : ℕ) + 1)) + r := by
    ext j
    simp [r]
  have hdecomp :
      basisDiagMultiplier b a = (c : ℂ) • basisAltMultiplier b + basisDiagMultiplier b r := by
    rw [ha_split, basisDiagMultiplier_add, basisDiagMultiplier_smul, ← basisAltMultiplier_def]
  have hFin_ne : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hsup_r : (⨆ j : Fin d, ‖r j‖) ≤ c / 16 := ciSup_le hr_bound
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n.pos
  have hn_rpow_pos : 0 < (n : ℝ) ^ α := Real.rpow_pos_of_pos hn_pos α
  have hR_norm : ‖basisDiagMultiplier b r‖ ≤ (1 / 4 : ℝ) * c * (n : ℝ) ^ α := by
    calc
      ‖basisDiagMultiplier b r‖
          ≤ 4 * (n : ℝ) ^ α * ⨆ j : Fin d, ‖r j‖ :=
            norm_basisDiagMultiplier_conditionalBasis_le hα0 hα1 n.pos r
      _ ≤ 4 * (n : ℝ) ^ α * (c / 16) := by gcongr
      _ = (1 / 4 : ℝ) * c * (n : ℝ) ^ α := by ring
  have hAlt_norm :
      (1 / 2 : ℝ) * c * (n : ℝ) ^ α ≤ ‖(c : ℂ) • basisAltMultiplier b‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
    have halt := norm_basisAltMultiplier_conditionalBasis_ge hα0 hα1 n.pos
    nlinarith
  have htri :
      ‖(c : ℂ) • basisAltMultiplier b‖ ≤
        ‖basisDiagMultiplier b a‖ + ‖basisDiagMultiplier b r‖ := by
    have hsub : (c : ℂ) • basisAltMultiplier b =
        basisDiagMultiplier b a - basisDiagMultiplier b r := by
      rw [hdecomp, add_sub_cancel_right]
    rw [hsub]
    exact norm_sub_le _ _
  have hA_ge_c : (1 / 4 : ℝ) * c * (n : ℝ) ^ α ≤ ‖basisDiagMultiplier b a‖ := by
    linarith
  have hc_lower : 1 / (2 * (n : ℝ) ^ (1 / 2 : ℝ)) ≤ c := by
    have hcd := one_div_sqrt_two_mul_le_phaseSelectionConstant hd
    have hsqrt : Real.sqrt (2 * (d : ℝ)) = 2 * (n : ℝ) ^ (1 / 2 : ℝ) := by
      have h2d : 2 * (d : ℝ) = (4 : ℝ) * (n : ℝ) := by
        dsimp [d]
        push_cast
        ring
      have hsqrt4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
      rw [h2d, Real.sqrt_mul (by norm_num) (n : ℝ), hsqrt4, Real.sqrt_eq_rpow]
    rwa [hsqrt] at hcd
  rw [hA_eq]
  calc
    ((n : ℝ) ^ (α - 1 / 2)) / 8
        = ((n : ℝ) ^ α / (n : ℝ) ^ (1 / 2 : ℝ)) / 8 := by
          rw [Real.rpow_sub hn_pos]
    _ = (1 / 4 : ℝ) * (1 / (2 * (n : ℝ) ^ (1 / 2 : ℝ))) * (n : ℝ) ^ α := by ring
    _ ≤ (1 / 4 : ℝ) * c * (n : ℝ) ^ α := by gcongr
    _ ≤ ‖basisDiagMultiplier b a‖ := hA_ge_c

/-! ### Separable Hilbert direct sum counterexample and main theorems -/

/-- The separable complex Hilbert space `⨁_{n ≥ 1} ℂ^{2n}` realized as the `ℓ²`-direct sum
`lp (fun n : ℕ+ ↦ EuclideanSpace ℂ (Fin (2 * (n : ℕ)))) 2`. -/
abbrev CounterexampleHilbertSpace : Type :=
  lp (fun n : ℕ+ ↦ EuclideanSpace ℂ (Fin (2 * (n : ℕ)))) 2

/-- Parameterized block-diagonal operator `⨁_{n ≥ 1} T_n` on `CounterexampleHilbertSpace` for
`0 < α < 1` and `0 < q < 1` (and equal to `0` outside that parameter range). -/
noncomputable def counterexampleFamilyOperator (α q : ℝ) :
    CounterexampleHilbertSpace →L[ℂ] CounterexampleHilbertSpace :=
  if h : (0 < α ∧ α < 1) ∧ (0 < q ∧ q < 1) then
    lpDiagCLM (fun n : ℕ+ ↦ counterexampleBlock α q n)
      (exists_norm_counterexampleBlock_le h.1.1 h.1.2 h.2.1 h.2.2)
  else
    0

/-- Definitional formula for `counterexampleFamilyOperator`. -/
theorem counterexampleFamilyOperator_def (α q : ℝ) :
    counterexampleFamilyOperator α q =
      if h : (0 < α ∧ α < 1) ∧ (0 < q ∧ q < 1) then
        lpDiagCLM (fun n : ℕ+ ↦ counterexampleBlock α q n)
          (exists_norm_counterexampleBlock_le h.1.1 h.1.2 h.2.1 h.2.2)
      else
        0 := by
  rfl

/-- Identification of `counterexampleFamilyOperator α q` with the `lpDiagCLM` direct sum of
`counterexampleBlock α q` whenever `0 < α < 1` and `0 < q < 1`. -/
theorem counterexampleFamilyOperator_eq_lpDiagCLM {α q : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hq0 : 0 < q) (hq1 : q < 1) :
    counterexampleFamilyOperator α q =
      lpDiagCLM (fun n : ℕ+ ↦ counterexampleBlock α q n)
        (exists_norm_counterexampleBlock_le hα0 hα1 hq0 hq1) := by
  have h : (0 < α ∧ α < 1) ∧ (0 < q ∧ q < 1) := ⟨⟨hα0, hα1⟩, ⟨hq0, hq1⟩⟩
  rw [counterexampleFamilyOperator_def, dite_eq_left h]

/-- Coordinatewise action of `counterexampleFamilyOperator α q` on `CounterexampleHilbertSpace` for
`0 < α < 1` and `0 < q < 1`. -/
theorem counterexampleFamilyOperator_apply {α q : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hq0 : 0 < q) (hq1 : q < 1)
    (f : CounterexampleHilbertSpace) (n : ℕ+) :
    counterexampleFamilyOperator α q f n = counterexampleBlock α q n (f n) := by
  rw [counterexampleFamilyOperator_eq_lpDiagCLM hα0 hα1 hq0 hq1, lpDiagCLM_apply]

/-- Operator-norm bound `‖counterexampleFamilyOperator α q‖ ≤ 1 + (π / 4) * K_α` for `0 < α < 1`
and `0 < q < 1`. -/
theorem norm_counterexampleFamilyOperator_le {α q : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hq0 : 0 < q) (hq1 : q < 1) :
    ‖counterexampleFamilyOperator α q‖ ≤ 1 + (Real.pi / 4) * partialSumBoundConst α := by
  have hK_pos : 0 < partialSumBoundConst α := partialSumBoundConst_pos hα1
  rw [counterexampleFamilyOperator_eq_lpDiagCLM hα0 hα1 hq0 hq1]
  exact norm_lpDiagCLM_le _ _ (by positivity) (norm_counterexampleBlock_le hα0 hα1 hq0 hq1)

/-- Concrete parameter-free bounded linear operator on `CounterexampleHilbertSpace` separating
uniform Kreiss boundedness from strong Cesàro boundedness (`α = 3 / 4`, `q = 1 / 4`). -/
noncomputable def counterexampleOperator :
    CounterexampleHilbertSpace →L[ℂ] CounterexampleHilbertSpace :=
  counterexampleFamilyOperator (3 / 4) (1 / 4)

/-- Definitional formula for `counterexampleOperator`. -/
theorem counterexampleOperator_def :
    counterexampleOperator = counterexampleFamilyOperator (3 / 4) (1 / 4) := by
  rfl

/-- For every `0 < α < 1` and `0 < q < 1`, `counterexampleFamilyOperator α q` is uniformly Kreiss
bounded on `CounterexampleHilbertSpace`. -/
theorem isUniformlyKreissBounded_counterexampleFamilyOperator {α q : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hq0 : 0 < q) (hq1 : q < 1) :
    IsUniformlyKreissBounded (counterexampleFamilyOperator α q) := by
  rw [counterexampleFamilyOperator_eq_lpDiagCLM hα0 hα1 hq0 hq1]
  exact isUniformlyKreissBounded_lpDiagCLM _ _
    (exists_norm_rotatedCesaroMean_counterexampleBlock_le hα0 hα1 hq0 hq1)

/-- For `1 / 2 < α < 1`, `0 < q < 1`, and every block index `n : ℕ+`, there exist `M ≥ 1` and
`γ : Fin M → Circle` for which `unimodularCesaroMean (counterexampleFamilyOperator α q) M γ` has
operator norm at least `((n : ℝ) ^ (α - 1 / 2)) / 8`. -/
theorem exists_large_unimodularCesaroMean_counterexampleFamilyOperator {α q : ℝ}
    (hα_half : 1 / 2 < α) (hα1 : α < 1) (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ+) :
    ∃ M : ℕ, 1 ≤ M ∧ ∃ γ : Fin M → Circle,
      ((n : ℝ) ^ (α - 1 / 2)) / 8 ≤
        ‖unimodularCesaroMean (counterexampleFamilyOperator α q) M γ‖ := by
  have hα0 : 0 < α := by linarith
  obtain ⟨M, hM, γ, hblock⟩ :=
    exists_large_unimodularCesaroMean_counterexampleBlock hα0 hα1 hq0 hq1 n
  refine ⟨M, hM, γ, ?_⟩
  rw [counterexampleFamilyOperator_eq_lpDiagCLM hα0 hα1 hq0 hq1]
  exact hblock.trans (norm_unimodularCesaroMean_block_le _ _ n M γ)

/-- For every `1 / 2 < α < 1` and `0 < q < 1`, `counterexampleFamilyOperator α q` is not strongly
Cesàro bounded on `CounterexampleHilbertSpace`. -/
theorem not_isStronglyCesaroBounded_counterexampleFamilyOperator {α q : ℝ}
    (hα_half : 1 / 2 < α) (hα1 : α < 1) (hq0 : 0 < q) (hq1 : q < 1) :
    ¬ IsStronglyCesaroBounded (counterexampleFamilyOperator α q) := by
  have hα0 : 0 < α := by linarith
  rw [counterexampleFamilyOperator_eq_lpDiagCLM hα0 hα1 hq0 hq1]
  refine not_isStronglyCesaroBounded_lpDiagCLM _ _ fun B _ ↦ ?_
  have hexp_pos : 0 < α - 1 / 2 := sub_pos.mpr hα_half
  have htend : Filter.Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (α - 1 / 2)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hexp_pos).comp tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ k : ℕ in Filter.atTop, 1 ≤ k ∧ 8 * B + 1 ≤ (k : ℝ) ^ (α - 1 / 2) :=
    (Filter.eventually_ge_atTop 1).and (Filter.tendsto_atTop.mp htend (8 * B + 1))
  obtain ⟨k, hk1, hkB⟩ := hev.exists
  let n : ℕ+ := ⟨k, hk1⟩
  obtain ⟨M, hM, γ, hblock⟩ :=
    exists_large_unimodularCesaroMean_counterexampleBlock hα0 hα1 hq0 hq1 n
  refine ⟨n, M, hM, γ, ?_⟩
  have hn_eq : (n : ℝ) = (k : ℝ) := rfl
  have hlt : B < ((n : ℝ) ^ (α - 1 / 2)) / 8 := by
    rw [hn_eq]
    linarith
  exact hlt.trans_le hblock

/-- Every operator in the family `counterexampleFamilyOperator α q` with `1 / 2 < α < 1` and
`0 < q < 1` is uniformly Kreiss bounded and not strongly Cesàro bounded. -/
theorem isUniformlyKreissBounded_and_not_isStronglyCesaroBounded_family {α q : ℝ}
    (hα_half : 1 / 2 < α) (hα1 : α < 1) (hq0 : 0 < q) (hq1 : q < 1) :
    IsUniformlyKreissBounded (counterexampleFamilyOperator α q) ∧
      ¬ IsStronglyCesaroBounded (counterexampleFamilyOperator α q) :=
  ⟨isUniformlyKreissBounded_counterexampleFamilyOperator (by linarith) hα1 hq0 hq1,
    not_isStronglyCesaroBounded_counterexampleFamilyOperator hα_half hα1 hq0 hq1⟩

/-- The concrete operator `counterexampleOperator` on `CounterexampleHilbertSpace` is uniformly
Kreiss bounded. -/
theorem isUniformlyKreissBounded_counterexampleOperator :
    IsUniformlyKreissBounded counterexampleOperator := by
  rw [counterexampleOperator_def]
  exact isUniformlyKreissBounded_counterexampleFamilyOperator
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The concrete operator `counterexampleOperator` on `CounterexampleHilbertSpace` is not strongly
Cesàro bounded. -/
theorem not_isStronglyCesaroBounded_counterexampleOperator :
    ¬ IsStronglyCesaroBounded counterexampleOperator := by
  rw [counterexampleOperator_def]
  exact not_isStronglyCesaroBounded_counterexampleFamilyOperator
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **Uniform Kreiss boundedness does not imply strong Cesàro boundedness**: there exists a bounded
linear operator on a separable complex Hilbert space that is uniformly Kreiss bounded and not
strongly Cesàro bounded. -/
theorem exists_isUniformlyKreissBounded_not_isStronglyCesaroBounded :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (_ : TopologicalSpace.SeparableSpace H)
      (T : H →L[ℂ] H),
      IsUniformlyKreissBounded T ∧ ¬ IsStronglyCesaroBounded T :=
  ⟨CounterexampleHilbertSpace, inferInstance, inferInstance, inferInstance,
    separableSpace_lp_euclideanEven, counterexampleOperator,
    isUniformlyKreissBounded_counterexampleOperator,
    not_isStronglyCesaroBounded_counterexampleOperator⟩

end Papers.arxiv_2609_29679
