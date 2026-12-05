module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mithat Konuralp Demir, "Foundations and
   Classification of Invariant Subalgebras of Grassmann Algebra", arXiv:2603.09766,
   https://arxiv.org/abs/2603.09766. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_09766.Preliminaries
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.Determinant
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# Wedge Product Basis, Graded Commutativity, and Geometric Expansions

Formalization of the algebraic properties of the wedge product, exterior power bases,
graded commutativity, disjointness nilpotency, and low-dimensional geometric expansions:

* nilpotency of multi-wedge products under linear dependence or proportional factors;
* dimensions `dim(⋀^k V) = (dim V).choose k` and `dim(ExteriorAlgebra K V) = 2 ^ dim V`,
  together with the 4-dimensional example `(4, 6, 4, 1)`;
* permutation sign law `ιMulti R k (v ∘ σ) = sign σ • ιMulti R k v`, transposition sign flip,
  and graded commutativity `x * y = (-1) ^ (k * l) • (y * x)`;
* basis-index overlap nilpotency, vanishing above `dim V`, and degree-overflow nilpotency;
* multivector codimension `n - k` and explicit bivector and trivector determinant expansions
  in `ℝ³`.

## Main declarations

* `Papers.«arxiv-2603.09766».iotaMulti_eq_zero_of_smul_eq`: nilpotency when two factors are
  nonzero scalar multiples.
* `Papers.«arxiv-2603.09766».exteriorGrade_finrank`: dimension `(Module.finrank K V).choose k` of
  the `k`-th exterior grade.
* `Papers.«arxiv-2603.09766».exteriorAlgebra_finrank`: total dimension `2 ^ Module.finrank K V` of
  the exterior algebra.
* `Papers.«arxiv-2603.09766».iotaMulti_comp_perm`: action of `Equiv.Perm (Fin k)` on `ιMulti`.
* `Papers.«arxiv-2603.09766».graded_mul_comm`: graded commutativity
  `x * y = (-1 : R) ^ (k * l) • (y * x)`.
* `Papers.«arxiv-2603.09766».basis_exteriorAlgebra_mul_of_not_disjoint`: basis wedge products
  vanish on overlapping multi-indices.
* `Papers.«arxiv-2603.09766».mul_eq_zero_of_finrank_lt_add`: product of homogeneous elements of
  total grade exceeding `Module.finrank K V` vanishes.
* `Papers.«arxiv-2603.09766».multivectorCodim`: codimension `n - k` of a `k`-vector in dimension
  `n`.
* `Papers.«arxiv-2603.09766».r3_bivector_wedge_expansion`: bivector expansion in `ℝ³` with cross
  product coefficients.
* `Papers.«arxiv-2603.09766».r3_trivector_wedge_det`: trivector expansion in `ℝ³` as a scalar
  determinant multiple of `e 0 ∧ e 1 ∧ e 2`.

## Source correspondence

Formalizes Section 2.2 (`sec2_exteriorAlgebra.tex`, `prop:nil`, `prop:basis`, `prop:parity`,
`prop:multinil`) and Section 2.3 (`sec2_exteriorAlgebra.tex`, `wedgedet`) of `arXiv:2603.09766v1`.
-/

public section

namespace Papers.arxiv_2603_09766

section LinearDependenceNilpotency

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A multi-wedge product of linearly dependent vectors vanishes over a field. -/
theorem iotaMulti_eq_zero_of_not_linearIndependent {k : ℕ} {v : Fin k → V}
    (hv : ¬LinearIndependent K v) :
    ExteriorAlgebra.ιMulti K k v = 0 := by
  by_contra hne
  have hne' : exteriorPower.ιMulti K k v ≠ 0 := by
    intro h0
    apply hne
    have hcoe := congrArg (Subtype.val : ⋀[K]^k V → ExteriorAlgebra K V) h0
    simpa [exteriorPower.ιMulti_apply_coe] using hcoe
  exact hv ((exteriorPower.ιMulti_ne_zero_iff v).mp hne')

/-- If two distinct factors in a multi-wedge product satisfy `a • v i = b • v j` with `a ≠ 0` or
`b ≠ 0`, then `ExteriorAlgebra.ιMulti K k v = 0`. -/
theorem iotaMulti_eq_zero_of_smul_eq {k : ℕ} {v : Fin k → V} {i j : Fin k} (hij : i ≠ j)
    {a b : K} (hab : a ≠ 0 ∨ b ≠ 0) (hrel : a • v i = b • v j) :
    ExteriorAlgebra.ιMulti K k v = 0 := by
  refine iotaMulti_eq_zero_of_not_linearIndependent fun hli ↦ ?_
  rcases hab with ha | hb
  · have hmem : v i ∈ Submodule.span K (v '' ({j} : Set (Fin k))) := by
      rw [Set.image_singleton, Submodule.mem_span_singleton]
      refine ⟨a⁻¹ * b, ?_⟩
      rw [mul_smul, ← hrel, inv_smul_smul₀ ha]
    exact hli.notMem_span_image (by simp [hij]) hmem
  · have hmem : v j ∈ Submodule.span K (v '' ({i} : Set (Fin k))) := by
      rw [Set.image_singleton, Submodule.mem_span_singleton]
      refine ⟨b⁻¹ * a, ?_⟩
      rw [mul_smul, hrel, inv_smul_smul₀ hb]
    exact hli.notMem_span_image (by simp [hij.symm]) hmem

end LinearDependenceNilpotency

section BasisAndDimension

/-- The `k`-multi-index basis `B_k` of `exteriorGrade R M k`. -/
noncomputable def exteriorGradeBasis {ι R M : Type*} [LinearOrder ι] [CommRing R]
    [AddCommGroup M] [Module R M] (b : Module.Basis ι R M) (k : ℕ) :
    Module.Basis (Set.powersetCard ι k) R (exteriorGrade R M k) :=
  b.exteriorPower k

theorem exteriorGradeBasis_coe {ι R M : Type*} [LinearOrder ι] [CommRing R]
    [AddCommGroup M] [Module R M] (b : Module.Basis ι R M) (k : ℕ)
    (I : Set.powersetCard ι k) :
    (exteriorGradeBasis b k I : ExteriorAlgebra R M) = b.ExteriorAlgebra I.1 :=
  (ExteriorAlgebra.basis_eq_coe_basis b I).symm

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The `k`-th exterior grade `exteriorGrade K V k` has dimension
`(Module.finrank K V).choose k`. -/
theorem exteriorGrade_finrank [FiniteDimensional K V] (k : ℕ) :
    Module.finrank K (exteriorGrade K V k) = (Module.finrank K V).choose k :=
  exteriorPower.finrank_eq K V k

/-- The exterior algebra of a finite-dimensional vector space `V` has total dimension
`2 ^ Module.finrank K V`. -/
theorem exteriorAlgebra_finrank [FiniteDimensional K V] :
    Module.finrank K (ExteriorAlgebra K V) = 2 ^ Module.finrank K V := by
  let b := Module.finBasis K V
  rw [Module.finrank_eq_card_basis b.ExteriorAlgebra, Fintype.card_finset, Fintype.card_fin]

/-- For a 4-dimensional vector space `V`, the homogeneous subspaces of grades `1, 2, 3, 4` have
dimensions `4, 6, 4, 1`. -/
theorem exteriorGrade_finrank_four_example [FiniteDimensional K V]
    (hdim : Module.finrank K V = 4) :
    Module.finrank K (exteriorGrade K V 1) = 4 ∧
    Module.finrank K (exteriorGrade K V 2) = 6 ∧
    Module.finrank K (exteriorGrade K V 3) = 4 ∧
    Module.finrank K (exteriorGrade K V 4) = 1 := by
  simp only [exteriorGrade_finrank, hdim]
  decide

end BasisAndDimension

section PermutationAndGradedCommutativity

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Permuting the factors of a multi-wedge product multiplies by the sign of the permutation. -/
theorem iotaMulti_comp_perm {k : ℕ} (σ : Equiv.Perm (Fin k)) (v : Fin k → M) :
    ExteriorAlgebra.ιMulti R k (v ∘ σ) =
      (Equiv.Perm.sign σ : R) • ExteriorAlgebra.ιMulti R k v := by
  rw [Int.cast_smul_eq_zsmul]
  exact (ExteriorAlgebra.ιMulti R k).map_perm v σ

/-- Swapping two distinct factors in a multi-wedge product negates the product. -/
theorem iotaMulti_swap_factors {k : ℕ} {i j : Fin k} (hij : i ≠ j) (v : Fin k → M) :
    ExteriorAlgebra.ιMulti R k (v ∘ Equiv.swap i j) = -ExteriorAlgebra.ιMulti R k v := by
  rw [iotaMulti_comp_perm, Equiv.Perm.sign_swap hij]
  simp

private lemma ι_mul_pow_range_comm {k : ℕ} (m : M) {x : ExteriorAlgebra R M}
    (hx : x ∈ (LinearMap.range (ExteriorAlgebra.ι R : M →ₗ[R] ExteriorAlgebra R M)) ^ k) :
    ExteriorAlgebra.ι R m * x = (-1 : R) ^ k • (x * ExteriorAlgebra.ι R m) := by
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    simp [Algebra.commutes]
  | add u v _ _ _ ihu ihv =>
    rw [mul_add, ihu, ihv, add_mul, smul_add]
  | mem_mul u hu n v _ ihv =>
    obtain ⟨w, rfl⟩ := hu
    have hswap : ExteriorAlgebra.ι R m * ExteriorAlgebra.ι R w =
        -(ExteriorAlgebra.ι R w * ExteriorAlgebra.ι R m) :=
      eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap m w)
    calc
      ExteriorAlgebra.ι R m * (ExteriorAlgebra.ι R w * v)
        = (ExteriorAlgebra.ι R m * ExteriorAlgebra.ι R w) * v := by rw [mul_assoc]
      _ = -(ExteriorAlgebra.ι R w * (ExteriorAlgebra.ι R m * v)) := by
        rw [hswap, neg_mul, mul_assoc]
      _ = -(ExteriorAlgebra.ι R w * ((-1 : R) ^ n • (v * ExteriorAlgebra.ι R m))) := by rw [ihv]
      _ = (-1 : R) ^ (n + 1) • ((ExteriorAlgebra.ι R w * v) * ExteriorAlgebra.ι R m) := by
        rw [mul_smul_comm, pow_succ', neg_one_mul, neg_smul, mul_assoc]

/-- Graded commutativity of the exterior algebra: if `x` has grade `k` and `y` has grade `l`,
then `x * y = (-1 : R) ^ (k * l) • (y * x)`. -/
theorem graded_mul_comm {k l : ℕ} {x y : ExteriorAlgebra R M}
    (hx : x ∈ exteriorGrade R M k) (hy : y ∈ exteriorGrade R M l) :
    x * y = (-1 : R) ^ (k * l) • (y * x) := by
  change x ∈ (LinearMap.range (ExteriorAlgebra.ι R : M →ₗ[R] ExteriorAlgebra R M)) ^ k at hx
  change y ∈ (LinearMap.range (ExteriorAlgebra.ι R : M →ₗ[R] ExteriorAlgebra R M)) ^ l at hy
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    simp [Algebra.commutes]
  | add u v _ _ _ ihu ihv =>
    rw [add_mul, ihu, ihv, mul_add, smul_add]
  | mem_mul u hu n v _ ihv =>
    obtain ⟨m, rfl⟩ := hu
    calc
      (ExteriorAlgebra.ι R m * v) * y
        = ExteriorAlgebra.ι R m * (v * y) := by rw [mul_assoc]
      _ = ExteriorAlgebra.ι R m * ((-1 : R) ^ (n * l) • (y * v)) := by rw [ihv]
      _ = (-1 : R) ^ (n * l) • (ExteriorAlgebra.ι R m * (y * v)) := by rw [mul_smul_comm]
      _ = (-1 : R) ^ (n * l) • ((ExteriorAlgebra.ι R m * y) * v) := by rw [mul_assoc]
      _ = (-1 : R) ^ (n * l) • (((-1 : R) ^ l • (y * ExteriorAlgebra.ι R m)) * v) := by
        rw [ι_mul_pow_range_comm m hy]
      _ = (-1 : R) ^ ((n + 1) * l) • (y * (ExteriorAlgebra.ι R m * v)) := by
        rw [smul_mul_assoc, smul_smul, ← pow_add, mul_assoc, add_mul, one_mul, add_comm]

end PermutationAndGradedCommutativity

section DisjointnessAndDimensionBound

/-- Product of two basis multivectors vanishes whenever their index sets share an element. -/
theorem basis_exteriorAlgebra_mul_of_not_disjoint {ι R M : Type*} [LinearOrder ι] [CommRing R]
    [AddCommGroup M] [Module R M] (b : Module.Basis ι R M) {s t : Finset ι}
    (h : ¬Disjoint s t) :
    b.ExteriorAlgebra s * b.ExteriorAlgebra t = 0 :=
  ExteriorAlgebra.basis_mul_of_not_disjoint (b := b) (s := ⟨s, rfl⟩) (t := ⟨t, rfl⟩) h

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Every exterior power of grade strictly exceeding `Module.finrank K V` is trivial. -/
theorem exteriorGrade_eq_zero_of_finrank_lt [FiniteDimensional K V] {k : ℕ}
    (hk : Module.finrank K V < k) :
    exteriorGrade K V k = ⊥ := by
  ext x
  simp only [Submodule.mem_bot]
  refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ Submodule.zero_mem _⟩
  exact congrArg Subtype.val (exteriorPower.eq_zero_of_finrank_lt (R := K) (M := V) k hk ⟨x, hx⟩)

/-- The product of a `k`-vector and an `l`-vector vanishes whenever `Module.finrank K V < k + l`. -/
theorem mul_eq_zero_of_finrank_lt_add [FiniteDimensional K V] {k l : ℕ}
    {x y : ExteriorAlgebra K V} (hx : x ∈ exteriorGrade K V k) (hy : y ∈ exteriorGrade K V l)
    (hkl : Module.finrank K V < k + l) :
    x * y = 0 := by
  have hmem : x * y ∈ exteriorGrade K V (k + l) := exteriorGrade_mul_mem K V hx hy
  rw [exteriorGrade_eq_zero_of_finrank_lt hkl] at hmem
  simpa using hmem

end DisjointnessAndDimensionBound

section CodimensionAndEuclideanGeometry

/-- Codimension `n - k` of a `k`-vector in an `n`-dimensional vector space. -/
@[expose]
def multivectorCodim (n k : ℕ) : ℕ :=
  n - k

@[simp]
theorem multivectorCodim_def (n k : ℕ) : multivectorCodim n k = n - k :=
  rfl

private lemma fin3_vec_eq_sum_basisFun (x : Fin 3 → ℝ) :
    x = x 0 • Pi.basisFun ℝ (Fin 3) 0 + x 1 • Pi.basisFun ℝ (Fin 3) 1 +
      x 2 • Pi.basisFun ℝ (Fin 3) 2 := by
  ext i
  fin_cases i <;> simp [Pi.basisFun_apply]

private lemma ι_basisFun_mul_self (i : Fin 3) :
    ExteriorAlgebra.ι ℝ (Pi.basisFun ℝ (Fin 3) i) *
      ExteriorAlgebra.ι ℝ (Pi.basisFun ℝ (Fin 3) i) = 0 :=
  ExteriorAlgebra.ι_sq_zero _

private lemma ι_basisFun_mul_swap (i j : Fin 3) :
    ExteriorAlgebra.ι ℝ (Pi.basisFun ℝ (Fin 3) i) *
      ExteriorAlgebra.ι ℝ (Pi.basisFun ℝ (Fin 3) j) =
    -(ExteriorAlgebra.ι ℝ (Pi.basisFun ℝ (Fin 3) j) *
      ExteriorAlgebra.ι ℝ (Pi.basisFun ℝ (Fin 3) i)) :=
  eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)

/-- Explicit bivector expansion in `ℝ³` (`Fin 3 → ℝ`) with respect to the standard basis
`e = Pi.basisFun ℝ (Fin 3)`, recovering the three cross-product components. -/
theorem r3_bivector_wedge_expansion (x y : Fin 3 → ℝ) :
    let e := Pi.basisFun ℝ (Fin 3)
    ExteriorAlgebra.ι ℝ x * ExteriorAlgebra.ι ℝ y =
      (x 0 * y 1 - x 1 * y 0) • (ExteriorAlgebra.ι ℝ (e 0) * ExteriorAlgebra.ι ℝ (e 1)) +
      (x 0 * y 2 - x 2 * y 0) • (ExteriorAlgebra.ι ℝ (e 0) * ExteriorAlgebra.ι ℝ (e 2)) +
      (x 1 * y 2 - x 2 * y 1) • (ExteriorAlgebra.ι ℝ (e 1) * ExteriorAlgebra.ι ℝ (e 2)) := by
  intro e
  have hx := fin3_vec_eq_sum_basisFun x
  have hy := fin3_vec_eq_sum_basisFun y
  conv_lhs => rw [hx, hy]
  simp only [map_add, map_smul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
  rw [ι_basisFun_mul_self 0, ι_basisFun_mul_self 1, ι_basisFun_mul_self 2,
    ι_basisFun_mul_swap 1 0, ι_basisFun_mul_swap 2 0, ι_basisFun_mul_swap 2 1]
  simp only [smul_zero, add_zero, zero_add, smul_neg]
  module

/-- Explicit trivector expansion in `ℝ³` (`Fin 3 → ℝ`): `x ∧ y ∧ z` equals the `3 × 3`
determinant of `(x, y, z)` times the orientation volume element `e 0 ∧ e 1 ∧ e 2`. -/
theorem r3_trivector_wedge_det (x y z : Fin 3 → ℝ) :
    let e := Pi.basisFun ℝ (Fin 3)
    ExteriorAlgebra.ι ℝ x * ExteriorAlgebra.ι ℝ y * ExteriorAlgebra.ι ℝ z =
      (x 0 * y 1 * z 2 - x 0 * y 2 * z 1 - x 1 * y 0 * z 2 +
        x 1 * y 2 * z 0 + x 2 * y 0 * z 1 - x 2 * y 1 * z 0) •
        (ExteriorAlgebra.ι ℝ (e 0) * ExteriorAlgebra.ι ℝ (e 1) * ExteriorAlgebra.ι ℝ (e 2)) := by
  intro e
  have hxy := r3_bivector_wedge_expansion x y
  dsimp only at hxy
  have hz := fin3_vec_eq_sum_basisFun z
  conv_lhs => rw [hxy, hz]
  simp only [map_add, map_smul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
  have h010 : (ExteriorAlgebra.ι ℝ (e 0) * ExteriorAlgebra.ι ℝ (e 1)) *
      ExteriorAlgebra.ι ℝ (e 0) = 0 := by
    rw [mul_assoc, ι_basisFun_mul_swap 1 0, mul_neg, ← mul_assoc, ι_basisFun_mul_self 0,
      zero_mul, neg_zero]
  have h011 : (ExteriorAlgebra.ι ℝ (e 0) * ExteriorAlgebra.ι ℝ (e 1)) *
      ExteriorAlgebra.ι ℝ (e 1) = 0 := by
    rw [mul_assoc, ι_basisFun_mul_self 1, mul_zero]
  have h020 : (ExteriorAlgebra.ι ℝ (e 0) * ExteriorAlgebra.ι ℝ (e 2)) *
      ExteriorAlgebra.ι ℝ (e 0) = 0 := by
    rw [mul_assoc, ι_basisFun_mul_swap 2 0, mul_neg, ← mul_assoc, ι_basisFun_mul_self 0,
      zero_mul, neg_zero]
  have h021 : (ExteriorAlgebra.ι ℝ (e 0) * ExteriorAlgebra.ι ℝ (e 2)) *
      ExteriorAlgebra.ι ℝ (e 1) =
      -(ExteriorAlgebra.ι ℝ (e 0) * ExteriorAlgebra.ι ℝ (e 1) * ExteriorAlgebra.ι ℝ (e 2)) := by
    rw [mul_assoc, ι_basisFun_mul_swap 2 1, mul_neg, mul_assoc]
  have h022 : (ExteriorAlgebra.ι ℝ (e 0) * ExteriorAlgebra.ι ℝ (e 2)) *
      ExteriorAlgebra.ι ℝ (e 2) = 0 := by
    rw [mul_assoc, ι_basisFun_mul_self 2, mul_zero]
  have h120 : (ExteriorAlgebra.ι ℝ (e 1) * ExteriorAlgebra.ι ℝ (e 2)) *
      ExteriorAlgebra.ι ℝ (e 0) =
      ExteriorAlgebra.ι ℝ (e 0) * ExteriorAlgebra.ι ℝ (e 1) * ExteriorAlgebra.ι ℝ (e 2) := by
    calc
      (ExteriorAlgebra.ι ℝ (e 1) * ExteriorAlgebra.ι ℝ (e 2)) * ExteriorAlgebra.ι ℝ (e 0)
        = ExteriorAlgebra.ι ℝ (e 1) * (ExteriorAlgebra.ι ℝ (e 2) * ExteriorAlgebra.ι ℝ (e 0)) := by
          rw [mul_assoc]
      _ = -((ExteriorAlgebra.ι ℝ (e 1) * ExteriorAlgebra.ι ℝ (e 0)) *
            ExteriorAlgebra.ι ℝ (e 2)) := by
          rw [ι_basisFun_mul_swap 2 0, mul_neg, ← mul_assoc]
      _ = ExteriorAlgebra.ι ℝ (e 0) * ExteriorAlgebra.ι ℝ (e 1) * ExteriorAlgebra.ι ℝ (e 2) := by
          rw [ι_basisFun_mul_swap 1 0, neg_mul, neg_neg]
  have h121 : (ExteriorAlgebra.ι ℝ (e 1) * ExteriorAlgebra.ι ℝ (e 2)) *
      ExteriorAlgebra.ι ℝ (e 1) = 0 := by
    rw [mul_assoc, ι_basisFun_mul_swap 2 1, mul_neg, ← mul_assoc, ι_basisFun_mul_self 1,
      zero_mul, neg_zero]
  have h122 : (ExteriorAlgebra.ι ℝ (e 1) * ExteriorAlgebra.ι ℝ (e 2)) *
      ExteriorAlgebra.ι ℝ (e 2) = 0 := by
    rw [mul_assoc, ι_basisFun_mul_self 2, mul_zero]
  rw [h010, h011, h020, h021, h022, h120, h121, h122]
  simp only [smul_zero, add_zero, zero_add, smul_neg, smul_smul]
  module

/-- The scalar coefficient in `r3_trivector_wedge_det` equals `(Matrix.of ![x, y, z]).det`. -/
theorem r3_trivector_wedge_det_eq_matrix_det (x y z : Fin 3 → ℝ) :
    let e := Pi.basisFun ℝ (Fin 3)
    ExteriorAlgebra.ι ℝ x * ExteriorAlgebra.ι ℝ y * ExteriorAlgebra.ι ℝ z =
      (Matrix.of ![x, y, z]).det •
        (ExteriorAlgebra.ι ℝ (e 0) * ExteriorAlgebra.ι ℝ (e 1) * ExteriorAlgebra.ι ℝ (e 2)) := by
  intro e
  rw [r3_trivector_wedge_det, Matrix.det_fin_three]
  refine congrArg₂ (· • ·) ?_ rfl
  simp only [Matrix.of_apply, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
    Fin.succ_zero_eq_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]

end CodimensionAndEuclideanGeometry

end Papers.arxiv_2603_09766
