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

public import Papers.arxiv_2603_09766.WedgeBasis
public import Mathlib.LinearAlgebra.Alternating.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# Universal Property and Uniqueness of the Determinant

Formalization of the universal property of the exterior algebra and the characterization and
uniqueness of the determinant via alternating multilinear forms:

* universal property of `ExteriorAlgebra R M` for alternating linear maps `f : M →ₗ[R] A`
  satisfying `f v * f v = 0`, and for anti-commutative linear maps `f v * f w + f w * f v = 0`
  over a field of characteristic `≠ 2`;
* matrix minors `matrixMinor`, cofactors `matrixCofactor`, row and column Laplace expansions
  `laplaceRowExpansion` and `laplaceColExpansion`, and their equivalence with the Leibniz
  permutation formula;
* alternating multilinearity of the determinant, uniqueness of a normalized alternating multilinear
  form (`det_unique_of_map_basis_eq_one`), and the wedge-determinant identity
  `ExteriorAlgebra.ιMulti R n v = (e.toMatrix v).det • ExteriorAlgebra.ιMulti R n e`;
* identification of any normalized oriented volume form `vol` (`vol e = 1`) with the determinant.

## Main declarations

* `Papers.«arxiv-2603.09766».IsAlternatingLinearMap`: predicate `∀ v, f v * f v = 0` for a linear
  map into a unital algebra.
* `Papers.«arxiv-2603.09766».IsAntiCommLinearMap`: predicate `∀ v w, f v * f w + f w * f v = 0`.
* `Papers.«arxiv-2603.09766».exteriorAlgebra_universal_property`: unique algebra homomorphism
  extension `ExteriorAlgebra R M →ₐ[R] A` of an alternating linear map `f : M →ₗ[R] A`.
* `Papers.«arxiv-2603.09766».exteriorAlgebra_universal_property_antiComm`: unique algebra
  homomorphism extension for anti-commutative linear maps when `NeZero (2 : K)`.
* `Papers.«arxiv-2603.09766».matrixMinor`, `Papers.«arxiv-2603.09766».matrixCofactor`,
  `Papers.«arxiv-2603.09766».laplaceRowExpansion`,
  `Papers.«arxiv-2603.09766».laplaceColExpansion`: minors, cofactors, and Laplace expansions.
* `Papers.«arxiv-2603.09766».det_eq_leibniz`,
  `Papers.«arxiv-2603.09766».det_eq_laplaceRowExpansion`,
  `Papers.«arxiv-2603.09766».leibniz_eq_laplaceRowExpansion`: Leibniz and Laplace formulas.
* `Papers.«arxiv-2603.09766».det_is_alternating_multilinear`: alternating multilinearity and
  unit normalization of `Matrix.detRowAlternating`.
* `Papers.«arxiv-2603.09766».alternatingMap_eq_smul_basis_det`: proportionality of
  top-degree alternating multilinear forms to the basis determinant.
* `Papers.«arxiv-2603.09766».det_unique_of_map_basis_eq_one`: uniqueness of the determinant as the
  unique normalized alternating multilinear form.
* `Papers.«arxiv-2603.09766».iotaMulti_eq_det_smul_basis`: multi-wedge expansion
  `ExteriorAlgebra.ιMulti R n v = (e.toMatrix v).det • ExteriorAlgebra.ιMulti R n e`.
* `Papers.«arxiv-2603.09766».IsNormalizedOrientedVolume`,
  `Papers.«arxiv-2603.09766».normalizedOrientedVolume_eq_det`: identification of normalized
  oriented volume forms with the determinant.

## Source correspondence

Formalizes Section 4 (`sec4_Determinant.tex`: Subsection 4.1 "The Universal Property",
Subsection 4.2 "Uniqueness of the Determinant", `cor:detprop`, `detunique`, and Subsubsection
4.2.1 "Volume") of `arXiv:2603.09766v1`. In the source Leibniz display (`sec4_Determinant.tex:62`,
`67`), the product is written `\prod_{i=0}^n a_{i,\sigma(j)}` with a typographical index `j`;
`det_eq_leibniz` formalizes the standard product `∏ i : Fin n, A i (σ i)`.
-/

public section

namespace Papers.arxiv_2603_09766

section UniversalProperty

variable {R M A : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Ring A] [Algebra R A]

/-- A linear map `f : M →ₗ[R] A` into a unital `R`-algebra is alternating if `f v * f v = 0` for
every `v : M`. -/
@[expose]
def IsAlternatingLinearMap (f : M →ₗ[R] A) : Prop :=
  ∀ v : M, f v * f v = 0

/-- A linear map `f : M →ₗ[R] A` into a unital `R`-algebra is anti-commutative if
`f v * f w + f w * f v = 0` for all `v, w : M`. -/
@[expose]
def IsAntiCommLinearMap (f : M →ₗ[R] A) : Prop :=
  ∀ v w : M, f v * f w + f w * f v = 0

@[simp]
theorem isAlternatingLinearMap_iff (f : M →ₗ[R] A) :
    IsAlternatingLinearMap f ↔ ∀ v : M, f v * f v = 0 :=
  Iff.rfl

@[simp]
theorem isAntiCommLinearMap_iff (f : M →ₗ[R] A) :
    IsAntiCommLinearMap f ↔ ∀ v w : M, f v * f w + f w * f v = 0 :=
  Iff.rfl

/-- Every alternating linear map into a unital `R`-algebra is anti-commutative. -/
theorem isAntiCommLinearMap_of_isAlternatingLinearMap {f : M →ₗ[R] A}
    (hf : IsAlternatingLinearMap f) : IsAntiCommLinearMap f := by
  intro v w
  have h := hf (v + w)
  rw [map_add, add_mul, mul_add, mul_add, hf v, hf w, zero_add, add_zero] at h
  exact h

/-- Universal property of the exterior algebra: every alternating linear map `f : M →ₗ[R] A`
extends uniquely to an `R`-algebra homomorphism `F : ExteriorAlgebra R M →ₐ[R] A` satisfying
`F ∘ ExteriorAlgebra.ι R = f`. -/
theorem exteriorAlgebra_universal_property {f : M →ₗ[R] A}
    (hf : IsAlternatingLinearMap f) :
    ∃! F : ExteriorAlgebra R M →ₐ[R] A,
      F.toLinearMap.comp (ExteriorAlgebra.ι R) = f := by
  refine ⟨ExteriorAlgebra.lift R ⟨f, hf⟩, ExteriorAlgebra.ι_comp_lift (R := R) f hf, ?_⟩
  intro G hG
  exact (ExteriorAlgebra.lift_unique (R := R) f hf G).mp hG

/-- The canonical lift `ExteriorAlgebra.lift R ⟨f, hf⟩` agrees with `f` on `ExteriorAlgebra.ι R`
and is uniquely determined by its restriction to generators. -/
theorem exteriorAlgebra_lift_apply_ι {f : M →ₗ[R] A}
    (hf : IsAlternatingLinearMap f) (v : M) :
    ExteriorAlgebra.lift R ⟨f, hf⟩ (ExteriorAlgebra.ι R v) = f v :=
  ExteriorAlgebra.lift_ι_apply (R := R) f hf v

end UniversalProperty

section UniversalPropertyField

variable {K M A : Type*} [Field K] [AddCommGroup M] [Module K M] [Ring A] [Algebra K A]

/-- Over a field `K` with `NeZero (2 : K)`, every anti-commutative linear map `f : M →ₗ[K] A`
is alternating. -/
theorem isAlternatingLinearMap_of_isAntiCommLinearMap [NeZero (2 : K)]
    {f : M →ₗ[K] A} (hf : IsAntiCommLinearMap f) : IsAlternatingLinearMap f := by
  intro v
  have h : (2 : K) • (f v * f v) = 0 := by
    rw [two_smul]
    exact hf v v
  exact (smul_eq_zero.mp h).resolve_left (NeZero.ne (2 : K))

/-- Universal property of the exterior algebra for anti-commutative linear maps over a field `K`
with `NeZero (2 : K)`: every `f : M →ₗ[K] A` with `f v * f w + f w * f v = 0` extends uniquely
to an algebra homomorphism `ExteriorAlgebra K M →ₐ[K] A`. -/
theorem exteriorAlgebra_universal_property_antiComm [NeZero (2 : K)]
    {f : M →ₗ[K] A} (hf : IsAntiCommLinearMap f) :
    ∃! F : ExteriorAlgebra K M →ₐ[K] A,
      F.toLinearMap.comp (ExteriorAlgebra.ι K) = f :=
  exteriorAlgebra_universal_property (isAlternatingLinearMap_of_isAntiCommLinearMap hf)

end UniversalPropertyField

section MinorsAndLaplace

/-- The `(i, j)`-minor of an `(n + 1) × (n + 1)` matrix `A`, obtained by deleting row `i` and
column `j`. -/
@[expose]
def matrixMinor {n : ℕ} {R : Type*} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (i j : Fin (n + 1)) : Matrix (Fin n) (Fin n) R :=
  A.submatrix i.succAbove j.succAbove

theorem matrixMinor_def {n : ℕ} {R : Type*} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (i j : Fin (n + 1)) :
    matrixMinor A i j = A.submatrix i.succAbove j.succAbove :=
  rfl

@[simp]
theorem matrixMinor_apply {n : ℕ} {R : Type*} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (i j : Fin (n + 1)) (r c : Fin n) :
    matrixMinor A i j r c = A (i.succAbove r) (j.succAbove c) :=
  rfl

/-- The `(i, j)`-cofactor `(-1)^(i + j) * det(M_{ij})` of an `(n + 1) × (n + 1)` matrix `A`. -/
@[expose]
def matrixCofactor {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (i j : Fin (n + 1)) : R :=
  (-1 : R) ^ ((i : ℕ) + (j : ℕ)) * (matrixMinor A i j).det

theorem matrixCofactor_def {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (i j : Fin (n + 1)) :
    matrixCofactor A i j = (-1 : R) ^ ((i : ℕ) + (j : ℕ)) * (matrixMinor A i j).det :=
  rfl

/-- Laplace (cofactor) expansion of `A` along row `i`: `∑ j, A i j * matrixCofactor A i j`. -/
@[expose]
def laplaceRowExpansion {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (i : Fin (n + 1)) : R :=
  ∑ j : Fin (n + 1), A i j * matrixCofactor A i j

theorem laplaceRowExpansion_def {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (i : Fin (n + 1)) :
    laplaceRowExpansion A i = ∑ j : Fin (n + 1), A i j * matrixCofactor A i j :=
  rfl

/-- Laplace (cofactor) expansion of `A` along column `j`: `∑ i, A i j * matrixCofactor A i j`. -/
@[expose]
def laplaceColExpansion {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (j : Fin (n + 1)) : R :=
  ∑ i : Fin (n + 1), A i j * matrixCofactor A i j

theorem laplaceColExpansion_def {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (j : Fin (n + 1)) :
    laplaceColExpansion A j = ∑ i : Fin (n + 1), A i j * matrixCofactor A i j :=
  rfl

/-- Leibniz permutation expansion of the determinant:
`A.det = ∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • ∏ i : Fin n, A i (σ i)`. -/
theorem det_eq_leibniz {n : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R) :
    A.det = ∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • ∏ i : Fin n, A i (σ i) := by
  rw [← Matrix.det_transpose A, Matrix.det_apply]
  rfl

/-- The determinant equals the Laplace cofactor expansion along any row `i`. -/
theorem det_eq_laplaceRowExpansion {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (i : Fin (n + 1)) :
    A.det = laplaceRowExpansion A i := by
  rw [Matrix.det_succ_row A i, laplaceRowExpansion_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [matrixCofactor_def, matrixMinor_def, mul_left_comm, mul_assoc]

/-- The determinant equals the Laplace cofactor expansion along any column `j`. -/
theorem det_eq_laplaceColExpansion {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (j : Fin (n + 1)) :
    A.det = laplaceColExpansion A j := by
  rw [Matrix.det_succ_column A j, laplaceColExpansion_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [matrixCofactor_def, matrixMinor_def, mul_left_comm, mul_assoc]

/-- All row and column Laplace cofactor expansions of `A` have the same value. -/
theorem laplaceRowExpansion_eq_laplaceColExpansion {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (i j : Fin (n + 1)) :
    laplaceRowExpansion A i = laplaceColExpansion A j := by
  rw [← det_eq_laplaceRowExpansion, ← det_eq_laplaceColExpansion]

/-- Direct equivalence between the Leibniz permutation formula and the `i`-th row Laplace
cofactor expansion. -/
theorem leibniz_eq_laplaceRowExpansion {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (i : Fin (n + 1)) :
    (∑ σ : Equiv.Perm (Fin (n + 1)), Equiv.Perm.sign σ • ∏ k : Fin (n + 1), A k (σ k)) =
      laplaceRowExpansion A i := by
  rw [← det_eq_leibniz, det_eq_laplaceRowExpansion]

/-- Direct equivalence between the Leibniz permutation formula and the `j`-th column Laplace
cofactor expansion. -/
theorem leibniz_eq_laplaceColExpansion {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (j : Fin (n + 1)) :
    (∑ σ : Equiv.Perm (Fin (n + 1)), Equiv.Perm.sign σ • ∏ k : Fin (n + 1), A k (σ k)) =
      laplaceColExpansion A j := by
  rw [← det_eq_leibniz, det_eq_laplaceColExpansion]

end MinorsAndLaplace

section DeterminantUniqueness

/-- Defining properties of the determinant (`cor:detprop`): `Matrix.detRowAlternating` is
alternating on repeated rows, additive and homogeneous in each row, and sends the standard
basis `(1 : Matrix (Fin n) (Fin n) R)` to `1`. -/
theorem det_is_alternating_multilinear {n : ℕ} {R : Type*} [CommRing R] :
    (∀ (v : Fin n → Fin n → R) (i j : Fin n),
      i ≠ j → v i = v j → Matrix.detRowAlternating v = 0) ∧
    (∀ (v : Fin n → Fin n → R) (i : Fin n) (x y : Fin n → R),
      Matrix.detRowAlternating (Function.update v i (x + y)) =
        Matrix.detRowAlternating (Function.update v i x) +
          Matrix.detRowAlternating (Function.update v i y)) ∧
    (∀ (v : Fin n → Fin n → R) (i : Fin n) (c : R) (x : Fin n → R),
      Matrix.detRowAlternating (Function.update v i (c • x)) =
        c • Matrix.detRowAlternating (Function.update v i x)) ∧
    Matrix.detRowAlternating (1 : Matrix (Fin n) (Fin n) R) = 1 :=
  ⟨fun v _ _ hij hv ↦ Matrix.detRowAlternating.map_eq_zero_of_eq v hv hij,
    fun v i x y ↦ Matrix.detRowAlternating.map_update_add v i x y,
    fun v i c x ↦ Matrix.detRowAlternating.map_update_smul v i c x,
    Matrix.det_one⟩

/-- Every top-degree alternating multilinear map `D : V [⋀^Fin n]→ₗ[R] R` is a scalar
multiple of the basis determinant: `D v = (e.toMatrix v).det * D e`. -/
theorem alternatingMap_eq_smul_basis_det {n : ℕ} {R V : Type*}
    [CommRing R] [AddCommGroup V] [Module R V]
    (e : Module.Basis (Fin n) R V) (D : V [⋀^Fin n]→ₗ[R] R) (v : Fin n → V) :
    D v = (e.toMatrix v).det * D e := by
  have h := congrArg (fun f : V [⋀^Fin n]→ₗ[R] R ↦ f v) (D.eq_smul_basis_det e)
  simpa [e.det_apply, mul_comm] using h

/-- Uniqueness of the determinant (`detunique`): any alternating multilinear form
`D : V [⋀^Fin n]→ₗ[R] R` satisfying `D e = 1` on a basis `e : Module.Basis (Fin n) R V`
coincides with `v ↦ (e.toMatrix v).det` (`e.det`). -/
theorem det_unique_of_map_basis_eq_one {n : ℕ} {R V : Type*}
    [CommRing R] [AddCommGroup V] [Module R V]
    (e : Module.Basis (Fin n) R V) (D : V [⋀^Fin n]→ₗ[R] R)
    (hD : D e = 1) (v : Fin n → V) :
    D v = (e.toMatrix v).det := by
  rw [alternatingMap_eq_smul_basis_det e D v, hD, mul_one]

/-- Functional form of `det_unique_of_map_basis_eq_one`: `D = e.det` whenever `D e = 1`. -/
theorem det_unique_eq_basis_det {n : ℕ} {R V : Type*}
    [CommRing R] [AddCommGroup V] [Module R V]
    (e : Module.Basis (Fin n) R V) (D : V [⋀^Fin n]→ₗ[R] R)
    (hD : D e = 1) :
    D = e.det := by
  ext v
  rw [det_unique_of_map_basis_eq_one e D hD v, e.det_apply]

/-- Multi-wedge determinant identity: for any basis `e : Module.Basis (Fin n) R V` and any
`n`-tuple `v : Fin n → V`,
`ExteriorAlgebra.ιMulti R n v = (e.toMatrix v).det • ExteriorAlgebra.ιMulti R n e`. -/
theorem iotaMulti_eq_det_smul_basis {n : ℕ} {R V : Type*}
    [CommRing R] [AddCommGroup V] [Module R V]
    (e : Module.Basis (Fin n) R V) (v : Fin n → V) :
    ExteriorAlgebra.ιMulti R n v = (e.toMatrix v).det • ExteriorAlgebra.ιMulti R n e := by
  classical
  have hv : v = fun i : Fin n ↦ ∑ j ∈ Finset.univ, e.toMatrix v j i • e j := by
    ext i
    rw [← e.sum_repr (v i)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [e.toMatrix_apply]
  conv_lhs =>
    rw [hv, ← AlternatingMap.coe_multilinearMap,
      MultilinearMap.map_sum_finset _ (fun i j ↦ e.toMatrix v j i • e j) (fun _ ↦ Finset.univ)]
  simp only [MultilinearMap.map_smul_univ, AlternatingMap.coe_multilinearMap,
    Fintype.piFinset_univ, RingHom.id_apply]
  have hsum :
      (∑ f : Fin n → Fin n,
        (∏ i : Fin n, e.toMatrix v (f i) i) • ExteriorAlgebra.ιMulti R n (fun i ↦ e (f i))) =
      ∑ σ : Equiv.Perm (Fin n),
        (∏ i : Fin n, e.toMatrix v (σ i) i) • ExteriorAlgebra.ιMulti R n (e ∘ σ) := by
    rw [← Finset.sum_subset (Finset.filter_subset Function.Bijective Finset.univ)]
    · symm
      refine Finset.sum_nbij (fun σ : Equiv.Perm (Fin n) ↦ (σ : Fin n → Fin n))
        (fun σ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.bijective⟩)
        (fun σ₁ _ σ₂ _ h ↦ DFunLike.coe_injective h)
        (fun f hf ↦ ?_)
        (fun _ _ ↦ rfl)
      have hbij : Function.Bijective f := (Finset.mem_filter.mp hf).2
      exact ⟨Equiv.ofBijective f hbij, Finset.mem_univ _, rfl⟩
    · intro f _ hf
      have hbij : ¬Function.Bijective f := fun h ↦ hf (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hinj : ¬Function.Injective (fun i : Fin n ↦ e (f i)) := by
        intro hinj'
        apply hbij
        rw [Fintype.bijective_iff_injective_and_card]
        exact ⟨fun i₁ i₂ h ↦ hinj' (congrArg e h), rfl⟩
      rw [ExteriorAlgebra.ιMulti_eq_zero_of_not_inj hinj, smul_zero]
  rw [hsum, Matrix.det_apply, Finset.sum_smul]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [iotaMulti_comp_perm σ e, smul_smul, mul_comm, ← smul_smul, Int.cast_smul_eq_zsmul,
    Units.smul_def, smul_assoc]

/-- Exterior-power version of `iotaMulti_eq_det_smul_basis` inside `⋀[R]^n V`. -/
theorem exteriorPower_iotaMulti_eq_det_smul_basis {n : ℕ} {R V : Type*}
    [CommRing R] [AddCommGroup V] [Module R V]
    (e : Module.Basis (Fin n) R V) (v : Fin n → V) :
    exteriorPower.ιMulti R n v = (e.toMatrix v).det • exteriorPower.ιMulti R n e := by
  ext
  simpa [exteriorPower.ιMulti_apply_coe] using iotaMulti_eq_det_smul_basis e v

end DeterminantUniqueness

section OrientedVolume

/-- An alternating `n`-linear form `vol : V [⋀^Fin n]→ₗ[R] R` is a normalized oriented
volume form relative to a basis `e : Module.Basis (Fin n) R V` when `vol e = 1`. -/
@[expose]
def IsNormalizedOrientedVolume {n : ℕ} {R V : Type*}
    [CommRing R] [AddCommGroup V] [Module R V]
    (e : Module.Basis (Fin n) R V) (vol : V [⋀^Fin n]→ₗ[R] R) : Prop :=
  vol e = 1

@[simp]
theorem isNormalizedOrientedVolume_iff {n : ℕ} {R V : Type*}
    [CommRing R] [AddCommGroup V] [Module R V]
    (e : Module.Basis (Fin n) R V) (vol : V [⋀^Fin n]→ₗ[R] R) :
    IsNormalizedOrientedVolume e vol ↔ vol e = 1 :=
  Iff.rfl

/-- Any normalized oriented volume form relative to a basis `e` coincides with the determinant:
`vol v = (e.toMatrix v).det` for every `n`-tuple `v : Fin n → V`. -/
theorem normalizedOrientedVolume_eq_det {n : ℕ} {R V : Type*}
    [CommRing R] [AddCommGroup V] [Module R V]
    (e : Module.Basis (Fin n) R V) (vol : V [⋀^Fin n]→ₗ[R] R)
    (hvol : IsNormalizedOrientedVolume e vol) (v : Fin n → V) :
    vol v = (e.toMatrix v).det :=
  det_unique_of_map_basis_eq_one e vol hvol v

/-- Functional form of `normalizedOrientedVolume_eq_det`: `vol = e.det`. -/
theorem normalizedOrientedVolume_eq_basis_det {n : ℕ} {R V : Type*}
    [CommRing R] [AddCommGroup V] [Module R V]
    (e : Module.Basis (Fin n) R V) (vol : V [⋀^Fin n]→ₗ[R] R)
    (hvol : IsNormalizedOrientedVolume e vol) :
    vol = e.det :=
  det_unique_eq_basis_det e vol hvol

end OrientedVolume

end Papers.arxiv_2603_09766
