module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ma\l{}gorzata Nowak-K\k{e}pczyk, "Stack
   Constructions and Equality Cases for Laffey's Bound for Maximal Commutative Matrix Algebras",
   arXiv:2605.01387 (v4), https://arxiv.org/abs/2605.01387v4. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4 (licensed
   under Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2605_01387/README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.BlockScalarShift
public import Mathlib.Algebra.Algebra.Subalgebra.Pi

import Mathlib.Algebra.DirectSum.LinearMap
import Mathlib.RingTheory.Spectrum.Prime.Noetherian
import TauCeti.Algebra.Algebra.Subalgebra.Centralizer
import TauCeti.Algebra.Algebra.Subalgebra.MaximalCommutative
import TauCeti.RingTheory.Artinian.Subalgebra

/-!
# Preliminaries on Maximal Commutative, Local, and Block-Diagonal Matrix Algebras

Formalizes the algebraic preliminaries of Ma\l{}gorzata Nowak-K\k{e}pczyk's preprint
*Stack Constructions and Equality Cases for Laffey's Bound for Maximal Commutative Matrix Algebras*
(`arXiv:2605.01387v4`, `Stack_simplified.tex`, lines 137--163 and
271--280):

1. Maximal commutative subalgebras (`Subalgebra.IsMaximalCommutative`), equivalence with
   inclusion-maximality among commutative subalgebras
   (`Subalgebra.isMaximalCommutative_iff_maximal`), and transport under algebra isomorphisms
   (`AlgEquiv.isMaximalCommutative_map_iff`).
2. Courter-like matrix subalgebras (`Subalgebra.IsCourterLike`) and their isomorphism invariance
   (`AlgEquiv.isCourterLike_map_iff`).
3. Conjugation and basis-change algebra equivalences on matrix algebras
   (`Matrix.conjAlgEquiv`, `Matrix.algEquivOfLinearEquiv`).
4. Local finite-dimensional commutative algebras (`IsLocalRing.tfae_of_finite_commAlgebra`,
   `Subalgebra.isUnit_coe_iff_isUnit`, `Subalgebra.isLocalRing_iff_forall_isUnit_or_isNilpotent`,
   `IsLocalRing.maximalIdeal_eq_jacobson`), their residue field identification over algebraically
   closed fields (`IsLocalRing.residueFieldAlgEquivOfIsAlgClosed`), and the scalar-plus-radical
   splitting (`Subalgebra.isCompl_bot_jacobson`,
   `Subalgebra.existsUnique_scalar_add_mem_jacobson`,
   `Subalgebra.finrank_eq_one_add_finrank_jacobson`).
5. Block-diagonal matrix subalgebras (`Matrix.blockDiagAlgHom`, `Matrix.blockDiagSubalgebra`) and
   the Artinian direct-sum decomposition of any commutative matrix subalgebra into local
   block-diagonal summands (`Matrix.exists_blockDiagSubalgebra_of_isMulCommutative`).
6. Concrete benchmark witnesses: the diagonal subalgebra `Matrix.diagonalMatrixSubalgebra` of
   dimension `n` (`Matrix.isMaximalCommutative_diagonalMatrixSubalgebra`) and `⊤` in $1 \times 1$
   matrices (`Matrix.fin_one_top_isLocalRing_isMaximalCommutative`).

## Main declarations

- `Subalgebra.IsMaximalCommutative`, `Subalgebra.isMaximalCommutative_def`,
  `Subalgebra.isMaximalCommutative_iff`, `Subalgebra.isMaximalCommutative_iff_maximal`,
  `AlgEquiv.isMaximalCommutative_map_iff`.
- `Subalgebra.IsCourterLike`, `Subalgebra.isCourterLike_def`, `Subalgebra.isCourterLike_iff`,
  `AlgEquiv.isCourterLike_map_iff`.
- `Matrix.conjAlgEquiv`, `Matrix.conjAlgEquiv_def`, `Matrix.conjAlgEquiv_apply`,
  `Matrix.conjAlgEquiv_symm_apply`, `Matrix.algEquivOfLinearEquiv`,
  `Matrix.algEquivOfLinearEquiv_def`, `Matrix.algEquivOfLinearEquiv_apply`,
  `Matrix.algEquivOfLinearEquiv_symm`, `Matrix.algEquivOfLinearEquiv_mulVec`.
- `Subalgebra.isUnit_coe_iff_isUnit`, `IsLocalRing.tfae_of_finite_commAlgebra`,
  `Subalgebra.isLocalRing_iff_forall_isUnit_or_isNilpotent`,
  `Subalgebra.isLocalRing_iff_forall_isUnit_or_isNilpotent_of_neZero`,
  `Subalgebra.isLocalRing_iff_existsUnique_isMaximal`, `IsLocalRing.maximalIdeal_eq_jacobson`,
  `IsLocalRing.residueFieldAlgEquivOfIsAlgClosed`, `Subalgebra.isCompl_bot_jacobson`,
  `Subalgebra.existsUnique_scalar_add_mem_jacobson`,
  `Subalgebra.finrank_eq_one_add_finrank_jacobson`.
- `Matrix.blockDiagAlgHom`, `Matrix.blockDiagSubalgebra`, `Matrix.mem_blockDiagSubalgebra_iff`,
  `Matrix.finrank_blockDiagSubalgebra`, `Matrix.centralizer_blockDiagSubalgebra`,
  `Matrix.isMaximalCommutative_blockDiagSubalgebra_iff`,
  `Matrix.exists_blockDiagSubalgebra_of_isMulCommutative`,
  `Matrix.exists_blockDiagSubalgebra_of_isMaximalCommutative`.
- `Matrix.diagonalMatrixSubalgebra`, `Matrix.mem_diagonalMatrixSubalgebra_iff`,
  `Matrix.finrank_diagonalMatrixSubalgebra`,
  `Matrix.isMaximalCommutative_diagonalMatrixSubalgebra`,
  `Matrix.not_isCourterLike_diagonalMatrixSubalgebra`,
  `Matrix.fin_one_top_isLocalRing_isMaximalCommutative`.

## Source correspondence

Corresponds to `Stack_simplified.tex` (`arXiv:2605.01387v4`):
- Lines 137--147: `Subalgebra.IsMaximalCommutative`, `Subalgebra.isMaximalCommutative_iff_maximal`,
  `Subalgebra.IsCourterLike`, `Matrix.diagonalMatrixSubalgebra`.
- Lines 271--280: `IsLocalRing.tfae_of_finite_commAlgebra`,
  `Subalgebra.isLocalRing_iff_forall_isUnit_or_isNilpotent`,
  `IsLocalRing.residueFieldAlgEquivOfIsAlgClosed`,
  `Subalgebra.existsUnique_scalar_add_mem_jacobson`,
  `Subalgebra.finrank_eq_one_add_finrank_jacobson`.
- General Artinian decomposition: `Matrix.blockDiagSubalgebra`,
  `Matrix.centralizer_blockDiagSubalgebra`, `Matrix.isMaximalCommutative_blockDiagSubalgebra_iff`,
  `Matrix.finrank_blockDiagSubalgebra`, `Matrix.exists_blockDiagSubalgebra_of_isMulCommutative`.
-/

@[expose] public section

namespace Papers.arxiv_2605_01387

open _root_.Subalgebra _root_.Matrix _root_.IsLocalRing
open scoped Matrix

/-! ### 1. Maximal Commutative Subalgebras and Courter-like Algebras -/

namespace Subalgebra

section MaximalCommutative

variable {R B : Type*} [CommSemiring R] [Semiring B] [Algebra R B]

/-- A subalgebra `A` of `B` is maximal commutative if it is commutative and equals its own
centralizer in `B`. -/
def IsMaximalCommutative (A : Subalgebra R B) : Prop :=
  IsMulCommutative A ∧ centralizer R (A : Set B) = A

/-- Definitional unfolding of `Subalgebra.IsMaximalCommutative`. -/
theorem isMaximalCommutative_def (A : Subalgebra R B) :
    Subalgebra.IsMaximalCommutative A ↔ IsMulCommutative A ∧ centralizer R (A : Set B) = A :=
  Iff.rfl

@[simp, grind =]
theorem isMaximalCommutative_iff (A : Subalgebra R B) :
    Subalgebra.IsMaximalCommutative A ↔ IsMulCommutative A ∧ centralizer R (A : Set B) = A :=
  Iff.rfl

/-- A commutative subalgebra equals its own centralizer if and only if it is not properly
contained in any larger commutative subalgebra. -/
theorem isMaximalCommutative_iff_maximal (A : Subalgebra R B) :
    Subalgebra.IsMaximalCommutative A ↔
      IsMulCommutative A ∧ ∀ C : Subalgebra R B, IsMulCommutative C → A ≤ C → C = A := by
  constructor
  · rintro ⟨hcomm, hcent⟩
    refine ⟨hcomm, fun C hC hAC ↦ le_antisymm ?_ hAC⟩
    intro x hx
    rw [← hcent, mem_centralizer_iff]
    intro y hy
    have hC' : IsMulCommutative C := hC
    exact setLike_mul_comm (hAC hy) hx
  · rintro ⟨hcomm, hmax⟩
    have hcomm' : IsMulCommutative A := hcomm
    refine ⟨hcomm, le_antisymm ?_ fun x hx ↦ (mem_centralizer_iff R).mpr fun y hy ↦
        setLike_mul_comm hy hx⟩
    intro x hx
    have hpair : (insert x (A : Set B)).Pairwise Commute :=
      @pairwise_commute_insert_of_mem_centralizer _ _ _ _ _ A hcomm x hx
    have hCcomm : IsMulCommutative (Algebra.adjoin R (insert x (A : Set B))) :=
      Algebra.isMulCommutative_adjoin R hpair
    have hAC : A ≤ Algebra.adjoin R (insert x (A : Set B)) :=
      fun y hy ↦ Algebra.subset_adjoin (Set.mem_insert_of_mem x hy)
    rw [← hmax _ hCcomm hAC]
    exact Algebra.subset_adjoin (Set.mem_insert x (A : Set B))

end MaximalCommutative

section CourterLike

variable {K : Type*} [Field K] {n : ℕ}

/-- A subalgebra `A` of $M_n(K)$ is Courter-like if it is maximal commutative and satisfies
$\dim_K A < n$. -/
def IsCourterLike (A : Subalgebra K (Matrix (Fin n) (Fin n) K)) : Prop :=
  Subalgebra.IsMaximalCommutative A ∧ Module.finrank K A < n

/-- Definitional unfolding of `Subalgebra.IsCourterLike`. -/
theorem isCourterLike_def (A : Subalgebra K (Matrix (Fin n) (Fin n) K)) :
    Subalgebra.IsCourterLike A ↔ Subalgebra.IsMaximalCommutative A ∧ Module.finrank K A < n :=
  Iff.rfl

@[simp, grind =]
theorem isCourterLike_iff (A : Subalgebra K (Matrix (Fin n) (Fin n) K)) :
    Subalgebra.IsCourterLike A ↔ Subalgebra.IsMaximalCommutative A ∧ Module.finrank K A < n :=
  Iff.rfl

end CourterLike

end Subalgebra

namespace AlgEquiv

/-- An algebra isomorphism preserves maximal commutativity of subalgebras. -/
theorem isMaximalCommutative_map_iff {R B C : Type*} [CommSemiring R] [Semiring B] [Semiring C]
    [Algebra R B] [Algebra R C] (e : B ≃ₐ[R] C) (A : Subalgebra R B) :
    Subalgebra.IsMaximalCommutative (A.map e.toAlgHom) ↔ Subalgebra.IsMaximalCommutative A := by
  simp only [Subalgebra.isMaximalCommutative_iff]
  have hcomm_iff : IsMulCommutative (A.map e.toAlgHom) ↔ IsMulCommutative A := by
    refine ⟨fun h ↦ ⟨⟨fun x y ↦ ?_⟩⟩, fun h ↦ ⟨⟨fun x y ↦ ?_⟩⟩⟩
    · apply Subtype.ext
      apply e.injective
      have hxy := h.is_comm.comm ⟨e x.1, x.1, x.2, rfl⟩ ⟨e y.1, y.1, y.2, rfl⟩
      simpa only [← map_mul, Subalgebra.coe_mul] using congrArg Subtype.val hxy
    · obtain ⟨a, ha, hax⟩ := x.2
      obtain ⟨b, hb, hby⟩ := y.2
      have hab : a * b = b * a := congrArg Subtype.val (h.is_comm.comm ⟨a, ha⟩ ⟨b, hb⟩)
      have heab : e (a * b) = e (b * a) := congrArg e hab
      rw [map_mul, map_mul] at heab
      exact Subtype.ext (by simp only [Subalgebra.coe_mul, ← hax, ← hby]; exact heab)
  have hcent_eq : Subalgebra.centralizer R ((A.map e.toAlgHom : Subalgebra R C) : Set C) =
      (Subalgebra.centralizer R (A : Set B)).map e.toAlgHom := by
    rw [Subalgebra.coe_map, AlgEquiv.coe_toAlgHom, e.map_centralizer]
  rw [hcent_eq, (Subalgebra.map_injective e.injective).eq_iff]
  exact and_congr_left' hcomm_iff

/-- An algebra isomorphism of $M_n(K)$ preserves the Courter-like property of subalgebras. -/
theorem isCourterLike_map_iff {K : Type*} [Field K] {n : ℕ}
    (e : Matrix (Fin n) (Fin n) K ≃ₐ[K] Matrix (Fin n) (Fin n) K)
    (A : Subalgebra K (Matrix (Fin n) (Fin n) K)) :
    Subalgebra.IsCourterLike (A.map e.toAlgHom) ↔ Subalgebra.IsCourterLike A := by
  simp only [Subalgebra.isCourterLike_iff, AlgEquiv.isMaximalCommutative_map_iff e,
    ← (e.subalgebraMap A).symm.toLinearEquiv.finrank_eq]

end AlgEquiv

/-! ### 2. Conjugation and Basis-Change Algebra Equivalences -/

namespace Matrix

section Conj

variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

/-- Conjugation by an invertible matrix `P` as an `R`-algebra automorphism of `Matrix n n R`. -/
def conjAlgEquiv (P : (Matrix n n R)ˣ) : Matrix n n R ≃ₐ[R] Matrix n n R where
  toFun M := (P : Matrix n n R) * M * ((P⁻¹ : (Matrix n n R)ˣ) : Matrix n n R)
  invFun M := ((P⁻¹ : (Matrix n n R)ˣ) : Matrix n n R) * M * (P : Matrix n n R)
  left_inv M := by
    dsimp only
    rw [mul_assoc _ M, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul,
      mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
  right_inv M := by
    dsimp only
    rw [mul_assoc _ M, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul,
      mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
  map_mul' M N := by
    simp only [mul_assoc]
    rw [← mul_assoc ((P⁻¹ : (Matrix n n R)ˣ) : Matrix n n R) (P : Matrix n n R),
      ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  map_add' M N := by simp only [mul_add, add_mul]
  commutes' r := by
    rw [← Algebra.commutes r (P : Matrix n n R), mul_assoc, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, mul_one]

/-- Definitional equation for `Matrix.conjAlgEquiv`. -/
theorem conjAlgEquiv_def (P : (Matrix n n R)ˣ) (M : Matrix n n R) :
    conjAlgEquiv P M = (P : Matrix n n R) * M * ((P⁻¹ : (Matrix n n R)ˣ) : Matrix n n R) :=
  rfl

@[simp, grind =]
theorem conjAlgEquiv_apply (P : (Matrix n n R)ˣ) (M : Matrix n n R) :
    conjAlgEquiv P M = (P : Matrix n n R) * M * ((P⁻¹ : (Matrix n n R)ˣ) : Matrix n n R) :=
  rfl

@[simp, grind =]
theorem conjAlgEquiv_symm_apply (P : (Matrix n n R)ˣ) (M : Matrix n n R) :
    (conjAlgEquiv P).symm M =
      ((P⁻¹ : (Matrix n n R)ˣ) : Matrix n n R) * M * (P : Matrix n n R) :=
  rfl

end Conj

section LinearEquivConj

variable {K : Type*} [CommSemiring K] {n m : ℕ}

/-- A linear equivalence `(Fin n → K) ≃ₗ[K] (Fin m → K)` induces a `K`-algebra isomorphism
between matrix algebras `Matrix (Fin n) (Fin n) K ≃ₐ[K] Matrix (Fin m) (Fin m) K` matching
`Matrix.mulVec`. -/
def algEquivOfLinearEquiv (e : (Fin n → K) ≃ₗ[K] (Fin m → K)) :
    Matrix (Fin n) (Fin n) K ≃ₐ[K] Matrix (Fin m) (Fin m) K :=
  (Matrix.toLinAlgEquiv'.trans (e.conjAlgEquiv K)).trans LinearMap.toMatrixAlgEquiv'

/-- Definitional equation for `Matrix.algEquivOfLinearEquiv`. -/
theorem algEquivOfLinearEquiv_def (e : (Fin n → K) ≃ₗ[K] (Fin m → K)) :
    algEquivOfLinearEquiv e =
      (Matrix.toLinAlgEquiv'.trans (e.conjAlgEquiv K)).trans LinearMap.toMatrixAlgEquiv' :=
  rfl

@[simp, grind =]
theorem algEquivOfLinearEquiv_apply (e : (Fin n → K) ≃ₗ[K] (Fin m → K))
    (M : Matrix (Fin n) (Fin n) K) :
    algEquivOfLinearEquiv e M = LinearMap.toMatrix' (e.conj M.toLin') :=
  rfl

/-- Inverting the linear equivalence inverts `Matrix.algEquivOfLinearEquiv`. -/
@[simp]
theorem algEquivOfLinearEquiv_symm (e : (Fin n → K) ≃ₗ[K] (Fin m → K)) :
    (algEquivOfLinearEquiv e).symm = algEquivOfLinearEquiv e.symm :=
  rfl

@[grind =]
theorem algEquivOfLinearEquiv_mulVec (e : (Fin n → K) ≃ₗ[K] (Fin m → K))
    (M : Matrix (Fin n) (Fin n) K) (v : Fin n → K) :
    (algEquivOfLinearEquiv e M) *ᵥ e v = e (M *ᵥ v) := by
  rw [algEquivOfLinearEquiv_apply, LinearMap.toMatrix'_mulVec, LinearEquiv.conj_apply_apply,
    e.symm_apply_apply, Matrix.toLin'_apply]

end LinearEquivConj

end Matrix

/-! ### 3. Local Matrix Subalgebra Characterizations -/

namespace Subalgebra

private theorem isNilpotent_coe_iff {R B : Type*} [CommSemiring R] [Semiring B] [Algebra R B]
    (A : Subalgebra R B) (a : A) : IsNilpotent (a : B) ↔ IsNilpotent a := by
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨k, Subtype.ext ?_⟩, fun h ↦ h.map A.val⟩
  simpa only [Subalgebra.coe_pow, Subalgebra.coe_zero] using hk

/-- In a subalgebra of a finite-dimensional algebra over a field, an element is a unit in the
subalgebra if and only if it is a unit in the ambient algebra. -/
theorem isUnit_coe_iff_isUnit {K B : Type*} [Field K] [Ring B] [Algebra K B]
    [FiniteDimensional K B] (A : Subalgebra K B) (a : A) :
    IsUnit (a : B) ↔ IsUnit a := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map A.val⟩
  refine IsArtinianRing.isUnit_of_mem_nonZeroDivisors ?_
  rw [mem_nonZeroDivisors_iff]
  refine ⟨fun x hx ↦ Subtype.ext ?_, fun x hx ↦ Subtype.ext ?_⟩
  · have hx' : (a : B) * (x : B) = 0 := by
      simpa only [← Subalgebra.coe_mul, Subalgebra.coe_zero] using congrArg Subtype.val hx
    exact h.mul_right_eq_zero.mp hx'
  · have hx' : (x : B) * (a : B) = 0 := by
      simpa only [← Subalgebra.coe_mul, Subalgebra.coe_zero] using congrArg Subtype.val hx
    exact h.mul_left_eq_zero.mp hx'

end Subalgebra

namespace IsLocalRing

/-- The maximal ideal of a commutative local ring equals its Jacobson radical. -/
theorem maximalIdeal_eq_jacobson {A : Type*} [CommRing A] [IsLocalRing A] :
    IsLocalRing.maximalIdeal A = Ring.jacobson A :=
  (IsLocalRing.ringJacobson_eq_maximalIdeal A).symm

/-- For a finite-dimensional commutative algebra `A` over a field `K`, being local, being
nontrivial with every element either a unit or nilpotent, and possessing a unique maximal ideal
are equivalent. -/
theorem tfae_of_finite_commAlgebra (K A : Type*) [Field K] [CommRing A] [Algebra K A]
    [FiniteDimensional K A] :
    List.TFAE [
      IsLocalRing A,
      Nontrivial A ∧ ∀ a : A, IsUnit a ∨ IsNilpotent a,
      ∃! I : Ideal A, I.IsMaximal] := by
  tfae_have 1 → 3 := fun _ ↦ IsLocalRing.maximal_ideal_unique A
  tfae_have 3 → 1 := fun h ↦ IsLocalRing.of_unique_max_ideal h
  tfae_have 1 → 2 := fun _ ↦ by
    refine ⟨inferInstance, fun a ↦ ?_⟩
    by_cases ha : IsUnit a
    · exact Or.inl ha
    · right
      have hmem : a ∈ Ring.jacobson A := by
        rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
        exact ha
      have hArt : IsArtinianRing A := IsArtinianRing.of_finite K A
      obtain ⟨k, hk⟩ := IsArtinianRing.isNilpotent_jacobson A
      refine ⟨k, ?_⟩
      have hpow : a ^ k ∈ Ring.jacobson A ^ k := Ideal.pow_mem_pow hmem k
      rwa [hk, Ideal.zero_eq_bot, Submodule.mem_bot] at hpow
  tfae_have 2 → 1 := fun ⟨_, h⟩ ↦
    IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a ↦
      (h a).elim Or.inl fun hnil ↦ Or.inr hnil.isUnit_one_sub
  tfae_finish

/-- Over an algebraically closed field `K`, the residue field of any finite-dimensional commutative
local `K`-algebra `A` is canonically `K`-algebra isomorphic to `K`. -/
noncomputable def residueFieldAlgEquivOfIsAlgClosed {K A : Type*} [Field K] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [FiniteDimensional K A] [IsLocalRing A] :
    IsLocalRing.ResidueField A ≃ₐ[K] K :=
  (AlgEquiv.ofBijective (Algebra.ofId K (IsLocalRing.ResidueField A))
    (IsAlgClosed.algebraMap_bijective_of_isIntegral
      (k := K) (K := IsLocalRing.ResidueField A))).symm

/-- `IsLocalRing.residueFieldAlgEquivOfIsAlgClosed` restricts to the identity on `K`. -/
theorem residueFieldAlgEquivOfIsAlgClosed_algebraMap {K A : Type*} [Field K] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [FiniteDimensional K A] [IsLocalRing A] (c : K) :
    residueFieldAlgEquivOfIsAlgClosed (A := A) (algebraMap K (IsLocalRing.ResidueField A) c) =
      c :=
  (AlgEquiv.ofBijective (Algebra.ofId K (IsLocalRing.ResidueField A))
    (IsAlgClosed.algebraMap_bijective_of_isIntegral
      (k := K) (K := IsLocalRing.ResidueField A))).symm_apply_apply c

end IsLocalRing

namespace Subalgebra

/-- A commutative subalgebra `A` of $M_n(K)$ is local if and only if $0 < n$ and every matrix in
`A` is either invertible in $M_n(K)$ or nilpotent. -/
theorem isLocalRing_iff_forall_isUnit_or_isNilpotent {K : Type*} [Field K] {n : ℕ}
    (A : Subalgebra K (Matrix (Fin n) (Fin n) K)) [IsMulCommutative A] :
    IsLocalRing A ↔ 0 < n ∧ ∀ a ∈ A, IsUnit a ∨ IsNilpotent a := by
  classical
  open scoped IsMulCommutative in
  have hnt_iff : Nontrivial A ↔ 0 < n := by
    constructor
    · intro _
      by_contra! hn0
      have hn : n = 0 := Nat.le_zero.mp hn0
      subst hn
      have hsub : Subsingleton A := ⟨fun x y ↦ Subtype.ext (Subsingleton.elim _ _)⟩
      exact false_of_nontrivial_of_subsingleton A
    · intro hn
      refine nontrivial_of_ne (0 : A) 1 fun h01 ↦ ?_
      have hmat := congrArg Subtype.val h01
      have h00 := congrFun (congrFun hmat ⟨0, hn⟩) ⟨0, hn⟩
      simp only [Subalgebra.coe_zero, Subalgebra.coe_one, Matrix.zero_apply,
        Matrix.one_apply_eq] at h00
      exact zero_ne_one h00
  open scoped IsMulCommutative in
  have htfae := (IsLocalRing.tfae_of_finite_commAlgebra K A).out 1 2
  rw [htfae, hnt_iff]
  refine and_congr_right fun _ ↦ ⟨fun h a ha ↦ ?_, fun h a ↦ ?_⟩
  · rcases h ⟨a, ha⟩ with hu | hnil
    · exact Or.inl (hu.map A.val)
    · exact Or.inr (hnil.map A.val)
  · rcases h (a : Matrix (Fin n) (Fin n) K) a.2 with hu | hnil
    · exact Or.inl ((isUnit_coe_iff_isUnit A a).mp hu)
    · exact Or.inr ((isNilpotent_coe_iff A a).mp hnil)

/-- For nonzero matrix size `n`, a commutative subalgebra `A` of $M_n(K)$ is local if and only if
every matrix in `A` is either invertible in $M_n(K)$ or nilpotent. -/
theorem isLocalRing_iff_forall_isUnit_or_isNilpotent_of_neZero {K : Type*} [Field K] {n : ℕ}
    [NeZero n] (A : Subalgebra K (Matrix (Fin n) (Fin n) K)) [IsMulCommutative A] :
    IsLocalRing A ↔ ∀ a ∈ A, IsUnit a ∨ IsNilpotent a := by
  rw [isLocalRing_iff_forall_isUnit_or_isNilpotent, and_iff_right (NeZero.pos n)]

/-- A commutative subalgebra `A` of a finite-dimensional `K`-algebra `B` is local if and only if
`A` has a unique maximal ideal. -/
theorem isLocalRing_iff_existsUnique_isMaximal {K B : Type*} [Field K] [Ring B] [Algebra K B]
    [FiniteDimensional K B] (A : Subalgebra K B) [IsMulCommutative A] :
    IsLocalRing A ↔ ∃! I : Ideal A, I.IsMaximal := by
  open scoped IsMulCommutative in
  exact (IsLocalRing.tfae_of_finite_commAlgebra K A).out 1 3

private noncomputable def residueRetraction {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    [IsLocalRing A] (hbij : Function.Bijective (algebraMap K (IsLocalRing.ResidueField A))) :
    A →ₐ[K] K :=
  (AlgEquiv.ofBijective (Algebra.ofId K (IsLocalRing.ResidueField A))
    (show Function.Bijective (Algebra.ofId K (IsLocalRing.ResidueField A)) from
      hbij)).symm.toAlgHom.comp (IsScalarTower.toAlgHom K A (IsLocalRing.ResidueField A))

private lemma residueRetraction_eq_zero_iff {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    [IsLocalRing A] (hbij : Function.Bijective (algebraMap K (IsLocalRing.ResidueField A)))
    (a : A) : residueRetraction hbij a = 0 ↔ a ∈ Ring.jacobson A := by
  dsimp only [residueRetraction, AlgHom.comp_apply]
  rw [AlgEquiv.coe_toAlgHom, EmbeddingLike.map_eq_zero_iff]
  change IsLocalRing.residue A a = 0 ↔ a ∈ Ring.jacobson A
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.maximalIdeal_eq_jacobson]

/-- When the scalar map into the residue field of a commutative local `K`-algebra `A` is
bijective, the scalar subalgebra `⊥` and the Jacobson radical are complementary `K`-submodules of
`A`. -/
theorem isCompl_bot_jacobson {K A : Type*} [Field K] [CommRing A] [Algebra K A] [IsLocalRing A]
    (hbij : Function.Bijective (algebraMap K (IsLocalRing.ResidueField A))) :
    IsCompl (⊥ : Subalgebra K A).toSubmodule ((Ring.jacobson A).restrictScalars K) := by
  let ψ := residueRetraction hbij
  refine ⟨Submodule.disjoint_def.mpr fun x hxbot hxJ ↦ ?_,
    codisjoint_iff.mpr (eq_top_iff.mpr fun x _ ↦ Submodule.mem_sup.mpr ?_)⟩
  · obtain ⟨c, rfl⟩ := Algebra.mem_bot.mp hxbot
    have hc : c = 0 := by
      have h0 : ψ (algebraMap K A c) = 0 := (residueRetraction_eq_zero_iff hbij _).mpr hxJ
      simpa only [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply] using h0
    rw [hc, map_zero]
  · refine ⟨algebraMap K A (ψ x), (⊥ : Subalgebra K A).algebraMap_mem _,
      x - algebraMap K A (ψ x), ?_, add_sub_cancel _ _⟩
    change x - algebraMap K A (ψ x) ∈ Ring.jacobson A
    rw [← residueRetraction_eq_zero_iff hbij]
    change ψ (x - algebraMap K A (ψ x)) = 0
    simp only [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]

/-- When the scalar map into the residue field of a commutative local `K`-algebra `A` is
bijective, every element of `A` decomposes uniquely as a scalar plus an element in
`Ring.jacobson A`. -/
theorem existsUnique_scalar_add_mem_jacobson {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    [IsLocalRing A] (hbij : Function.Bijective (algebraMap K (IsLocalRing.ResidueField A)))
    (a : A) :
    ∃! p : K × A, p.2 ∈ Ring.jacobson A ∧ a = algebraMap K A p.1 + p.2 := by
  let ψ := residueRetraction hbij
  refine ⟨(ψ a, a - algebraMap K A (ψ a)), ⟨?_, (add_sub_cancel _ _).symm⟩, ?_⟩
  · rw [← residueRetraction_eq_zero_iff hbij]
    change ψ (a - algebraMap K A (ψ a)) = 0
    simp only [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
  · rintro ⟨c, r⟩ ⟨hrJ, ha⟩
    have hr0 : ψ r = 0 := (residueRetraction_eq_zero_iff hbij r).mpr hrJ
    have hc : c = ψ a := by
      have hψ := congrArg ψ ha
      simp only [map_add, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, hr0,
        add_zero] at hψ
      exact hψ.symm
    subst hc
    ext <;> [rfl; exact (eq_sub_of_add_eq' ha.symm)]

/-- When the scalar map into the residue field of a finite-dimensional commutative local
`K`-algebra `A` is bijective, $\dim_K A = 1 + \dim_K \mathrm{rad}(A)$. -/
theorem finrank_eq_one_add_finrank_jacobson {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    [FiniteDimensional K A] [IsLocalRing A]
    (hbij : Function.Bijective (algebraMap K (IsLocalRing.ResidueField A))) :
    Module.finrank K A = 1 + Module.finrank K ((Ring.jacobson A).restrictScalars K) := by
  have hsum := Submodule.finrank_add_eq_of_isCompl (isCompl_bot_jacobson hbij)
  have hbot : Module.finrank K (⊥ : Subalgebra K A).toSubmodule = 1 :=
    (Subalgebra.toSubmoduleEquiv (⊥ : Subalgebra K A)).symm.finrank_eq.trans
      Subalgebra.finrank_bot
  rw [← hsum, hbot]

end Subalgebra

/-! ### 4. Block-Diagonal Matrix Subalgebras and Artinian Decomposition -/

namespace Matrix

section BlockDiagSubalgebra

variable {K : Type*} [CommRing K] {s : ℕ} (m : Fin s → ℕ)

/-- Block-diagonal `K`-algebra homomorphism embedding a product of square matrix algebras into
$M_{\sum_i m_i}(K)$ via `Matrix.BlockScalar.blockIndexEquiv m`. -/
def blockDiagAlgHom :
    (∀ i : Fin s, Matrix (Fin (m i)) (Fin (m i)) K) →ₐ[K]
      Matrix (Fin (∑ i, m i)) (Fin (∑ i, m i)) K where
  toFun M := BlockScalar.blockDiagMatrix (BlockScalar.blockIndexEquiv m) M
  map_one' := BlockScalar.blockDiagMatrix_one _
  map_mul' M N := by rw [← BlockScalar.blockDiagMatrix_mul]; rfl
  map_zero' := by simp [BlockScalar.blockDiagMatrix_def]
  map_add' M N := by
    ext x y
    obtain ⟨⟨i, a⟩, rfl⟩ := (BlockScalar.blockIndexEquiv m).surjective x
    obtain ⟨⟨j, b⟩, rfl⟩ := (BlockScalar.blockIndexEquiv m).surjective y
    by_cases hij : i = j
    · subst hij; simp
    · simp [BlockScalar.blockDiagMatrix_apply_ne _ _ hij]
  commutes' r := by
    simp only [BlockScalar.blockDiagMatrix_def, algebraMap_eq_diagonal,
      Pi.algebraMap_def, Matrix.blockDiagonal'_diagonal, Matrix.reindex_apply]
    ext x y
    by_cases hxy : x = y
    · subst hxy; simp
    · simp [hxy]

/-- Definitional equation for `Matrix.blockDiagAlgHom`. -/
theorem blockDiagAlgHom_def (M : ∀ i : Fin s, Matrix (Fin (m i)) (Fin (m i)) K) :
    blockDiagAlgHom m M = BlockScalar.blockDiagMatrix (BlockScalar.blockIndexEquiv m) M :=
  rfl

@[simp, grind =]
theorem blockDiagAlgHom_apply (M : ∀ i : Fin s, Matrix (Fin (m i)) (Fin (m i)) K) :
    blockDiagAlgHom m M = BlockScalar.blockDiagMatrix (BlockScalar.blockIndexEquiv m) M :=
  rfl

/-- `Matrix.blockDiagAlgHom` is injective. -/
theorem blockDiagAlgHom_injective : Function.Injective (blockDiagAlgHom m (K := K)) :=
  BlockScalar.blockDiagMatrix_injective (BlockScalar.blockIndexEquiv m)

/-- The block-diagonal subalgebra of $M_{\sum_i m_i}(K)$ assembled from subalgebras
`B i ≤ M_{m i}(K)`. -/
def blockDiagSubalgebra
    (B : ∀ i : Fin s, Subalgebra K (Matrix (Fin (m i)) (Fin (m i)) K)) :
    Subalgebra K (Matrix (Fin (∑ i, m i)) (Fin (∑ i, m i)) K) :=
  (Subalgebra.pi Set.univ B).map (blockDiagAlgHom m)

/-- Definitional equation for `Matrix.blockDiagSubalgebra`. -/
theorem blockDiagSubalgebra_def
    (B : ∀ i : Fin s, Subalgebra K (Matrix (Fin (m i)) (Fin (m i)) K)) :
    blockDiagSubalgebra m B = (Subalgebra.pi Set.univ B).map (blockDiagAlgHom m) :=
  rfl

@[simp, grind =]
theorem mem_blockDiagSubalgebra_iff
    {B : ∀ i : Fin s, Subalgebra K (Matrix (Fin (m i)) (Fin (m i)) K)}
    {M : Matrix (Fin (∑ i, m i)) (Fin (∑ i, m i)) K} :
    M ∈ blockDiagSubalgebra m B ↔
      ∃ N : ∀ i : Fin s, Matrix (Fin (m i)) (Fin (m i)) K,
        (∀ i : Fin s, N i ∈ B i) ∧
          BlockScalar.blockDiagMatrix (BlockScalar.blockIndexEquiv m) N = M := by
  simp [blockDiagSubalgebra_def, Subalgebra.mem_pi]

private lemma pi_subalgebra_eq_iff {ι R : Type*} {S : ι → Type*} [CommSemiring R]
    [∀ i, Ring (S i)] [∀ i, Algebra R (S i)]
    (B₁ B₂ : ∀ i, Subalgebra R (S i)) :
    Subalgebra.pi Set.univ B₁ = Subalgebra.pi Set.univ B₂ ↔ ∀ i, B₁ i = B₂ i := by
  classical
  refine ⟨fun h i ↦ le_antisymm ?_ ?_, fun h ↦ congrArg (Subalgebra.pi Set.univ) (funext h)⟩
  · intro x hx
    have hf : Function.update (0 : ∀ j, S j) i x ∈ Subalgebra.pi Set.univ B₁ := by
      intro j _
      by_cases hij : j = i
      · subst hij; simpa using hx
      · simp [hij]
    rw [h] at hf
    simpa using hf i trivial
  · intro x hx
    have hf : Function.update (0 : ∀ j, S j) i x ∈ Subalgebra.pi Set.univ B₂ := by
      intro j _
      by_cases hij : j = i
      · subst hij; simpa using hx
      · simp [hij]
    rw [← h] at hf
    simpa using hf i trivial

/-- The centralizer of a block-diagonal subalgebra is the block-diagonal subalgebra of the
blockwise centralizers. -/
theorem centralizer_blockDiagSubalgebra
    (B : ∀ i : Fin s, Subalgebra K (Matrix (Fin (m i)) (Fin (m i)) K)) :
    Subalgebra.centralizer K
        (blockDiagSubalgebra m B : Set (Matrix (Fin (∑ i, m i)) (Fin (∑ i, m i)) K)) =
      blockDiagSubalgebra m
        (fun i ↦ Subalgebra.centralizer K (B i : Set (Matrix (Fin (m i)) (Fin (m i)) K))) := by
  classical
  let e := BlockScalar.blockIndexEquiv m
  ext X
  rw [Subalgebra.mem_centralizer_iff, mem_blockDiagSubalgebra_iff]
  constructor
  · intro hX
    let Y : ∀ i : Fin s, Matrix (Fin (m i)) (Fin (m i)) K :=
      fun i ↦ Matrix.of fun a b ↦ X (e ⟨i, a⟩) (e ⟨i, b⟩)
    have hdiag : BlockScalar.blockDiagMatrix e Y = X := by
      ext x y
      obtain ⟨⟨i, a⟩, rfl⟩ := e.surjective x
      obtain ⟨⟨j, b⟩, rfl⟩ := e.surjective y
      by_cases hij : i = j
      · subst hij
        simp [Y]
      · rw [BlockScalar.blockDiagMatrix_apply_ne e Y hij]
        let E : ∀ k : Fin s, Matrix (Fin (m k)) (Fin (m k)) K := Pi.single i 1
        have hEmem : BlockScalar.blockDiagMatrix e E ∈ blockDiagSubalgebra m B := by
          rw [mem_blockDiagSubalgebra_iff]
          refine ⟨E, fun k ↦ ?_, rfl⟩
          by_cases hki : k = i
          · subst hki; simp [E]
          · simp [E, hki]
        have hcomm := hX _ hEmem
        have hE_left : (BlockScalar.blockDiagMatrix e E * X) (e ⟨i, a⟩) (e ⟨j, b⟩) =
            X (e ⟨i, a⟩) (e ⟨j, b⟩) := by
          rw [Matrix.mul_apply, Finset.sum_eq_single (e ⟨i, a⟩)]
          · simp [E]
          · intro z _ hz
            obtain ⟨⟨k, c⟩, rfl⟩ := e.surjective z
            by_cases hki : i = k
            · subst hki
              have hac : a ≠ c := fun h ↦ hz (by subst h; rfl)
              simp [E, hac]
            · rw [BlockScalar.blockDiagMatrix_apply_ne e E hki, zero_mul]
          · intro hz; exact (hz (Finset.mem_univ _)).elim
        have hE_right : (X * BlockScalar.blockDiagMatrix e E) (e ⟨i, a⟩) (e ⟨j, b⟩) = 0 := by
          rw [Matrix.mul_apply]
          refine Finset.sum_eq_zero fun z _ ↦ ?_
          obtain ⟨⟨k, c⟩, rfl⟩ := e.surjective z
          by_cases hkj : k = j
          · subst hkj
            simp [E, Ne.symm hij]
          · rw [BlockScalar.blockDiagMatrix_apply_ne e E hkj, mul_zero]
        exact (hE_left.symm.trans (congrFun (congrFun hcomm (e ⟨i, a⟩)) (e ⟨j, b⟩))).trans
          hE_right |>.symm
    refine ⟨Y, fun i ↦ ?_, hdiag⟩
    rw [Subalgebra.mem_centralizer_iff]
    intro M hM
    let N : ∀ k : Fin s, Matrix (Fin (m k)) (Fin (m k)) K := Pi.single i M
    have hNmem : BlockScalar.blockDiagMatrix e N ∈ blockDiagSubalgebra m B := by
      rw [mem_blockDiagSubalgebra_iff]
      refine ⟨N, fun k ↦ ?_, rfl⟩
      by_cases hki : k = i
      · subst hki; simpa [N] using hM
      · simp [N, hki]
    have hcomm := hX _ hNmem
    rw [← hdiag, ← BlockScalar.blockDiagMatrix_mul, ← BlockScalar.blockDiagMatrix_mul] at hcomm
    have hblk := congrFun (BlockScalar.blockDiagMatrix_injective e hcomm) i
    simpa [N] using hblk
  · rintro ⟨Y, hY, rfl⟩ M hM
    rw [SetLike.mem_coe, mem_blockDiagSubalgebra_iff] at hM
    rcases hM with ⟨N, hN, rfl⟩
    rw [← BlockScalar.blockDiagMatrix_mul, ← BlockScalar.blockDiagMatrix_mul]
    congr 1
    funext i
    exact (Subalgebra.mem_centralizer_iff K).mp (hY i) (N i) (hN i)

/-- A block-diagonal subalgebra is maximal commutative if and only if every diagonal block
subalgebra is maximal commutative. -/
theorem isMaximalCommutative_blockDiagSubalgebra_iff
    (B : ∀ i : Fin s, Subalgebra K (Matrix (Fin (m i)) (Fin (m i)) K)) :
    Subalgebra.IsMaximalCommutative (blockDiagSubalgebra m B) ↔
      ∀ i : Fin s, Subalgebra.IsMaximalCommutative (B i) := by
  rw [Subalgebra.isMaximalCommutative_iff, centralizer_blockDiagSubalgebra, blockDiagSubalgebra_def,
    blockDiagSubalgebra_def, (Subalgebra.map_injective (blockDiagAlgHom_injective m)).eq_iff,
    pi_subalgebra_eq_iff]
  have hcomm_iff : IsMulCommutative (blockDiagSubalgebra m B) ↔
      ∀ i : Fin s, IsMulCommutative (B i) := by
    constructor
    · intro h i
      refine ⟨⟨fun a b ↦ ?_⟩⟩
      let fa : ∀ j, Matrix (Fin (m j)) (Fin (m j)) K := Function.update 0 i a.1
      let fb : ∀ j, Matrix (Fin (m j)) (Fin (m j)) K := Function.update 0 i b.1
      have hfa : blockDiagAlgHom m fa ∈ blockDiagSubalgebra m B := by
        rw [mem_blockDiagSubalgebra_iff]
        refine ⟨fa, fun j ↦ ?_, rfl⟩
        by_cases hji : j = i
        · subst hji; simp [fa]
        · simp [fa, hji]
      have hfb : blockDiagAlgHom m fb ∈ blockDiagSubalgebra m B := by
        rw [mem_blockDiagSubalgebra_iff]
        refine ⟨fb, fun j ↦ ?_, rfl⟩
        by_cases hji : j = i
        · subst hji; simp [fb]
        · simp [fb, hji]
      have hmul := congrArg Subtype.val (h.is_comm.comm ⟨_, hfa⟩ ⟨_, hfb⟩)
      simp only [Subalgebra.coe_mul, ← map_mul] at hmul
      have hfi := congrFun (blockDiagAlgHom_injective m hmul) i
      exact Subtype.ext (by simpa [fa, fb] using hfi)
    · intro h
      refine ⟨⟨fun x y ↦ ?_⟩⟩
      obtain ⟨Nx, hNx, hNx_eq⟩ := (mem_blockDiagSubalgebra_iff m).mp x.2
      obtain ⟨Ny, hNy, hNy_eq⟩ := (mem_blockDiagSubalgebra_iff m).mp y.2
      apply Subtype.ext
      simp only [Subalgebra.coe_mul, ← hNx_eq, ← hNy_eq, ← BlockScalar.blockDiagMatrix_mul]
      congr 1
      funext i
      have hi : IsMulCommutative (B i) := h i
      exact setLike_mul_comm (hNx i) (hNy i)
  simp only [Subalgebra.isMaximalCommutative_iff, forall_and]
  exact and_congr hcomm_iff Iff.rfl

end BlockDiagSubalgebra

section BlockDiagFinrank

/-- The dimension of `Matrix.blockDiagSubalgebra m B` over a field `K` is the sum of the
dimensions of its blocks `B i`. -/
theorem finrank_blockDiagSubalgebra {K : Type*} [Field K] {s : ℕ} (m : Fin s → ℕ)
    (B : ∀ i : Fin s, Subalgebra K (Matrix (Fin (m i)) (Fin (m i)) K)) :
    Module.finrank K (blockDiagSubalgebra m B) = ∑ i : Fin s, Module.finrank K (B i) := by
  have heq₁ : (Subalgebra.pi Set.univ B) ≃ₗ[K] (∀ i : Fin s, B i) :=
    { toFun := fun x i ↦ ⟨x.1 i, x.2 i trivial⟩
      invFun := fun x ↦ ⟨fun i ↦ (x i).1, fun i _ ↦ (x i).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hinj : Function.Injective
      ((blockDiagAlgHom m).comp (Subalgebra.pi Set.univ B).val) :=
    (blockDiagAlgHom_injective m).comp Subtype.val_injective
  have heq₂ : (Subalgebra.pi Set.univ B) ≃ₐ[K] blockDiagSubalgebra m B :=
    (AlgEquiv.ofInjective ((blockDiagAlgHom m).comp (Subalgebra.pi Set.univ B).val) hinj).trans
      (Subalgebra.equivOfEq _ _ (by
        rw [blockDiagSubalgebra_def]
        ext M
        simp [Subalgebra.mem_pi]))
  have hfin1 : Module.finrank K (blockDiagSubalgebra m B) =
      Module.finrank K (Subalgebra.pi Set.univ B) :=
    heq₂.symm.toLinearEquiv.finrank_eq
  rw [hfin1, heq₁.finrank_eq, Module.finrank_pi_fintype]

end BlockDiagFinrank

section ArtinianDecomposition

private noncomputable def blockRestrictAlgHom {K : Type*} [Field K] {n d : ℕ}
    (A : Subalgebra K (Matrix (Fin n) (Fin n) K)) (W : Submodule K (Fin n → K))
    (b : Module.Basis (Fin d) K W)
    (hMaps : ∀ a : A, Set.MapsTo (a : Matrix (Fin n) (Fin n) K).mulVecLin W W) :
    A →ₐ[K] Matrix (Fin d) (Fin d) K :=
  (LinearMap.toMatrixAlgEquiv b).toAlgHom.comp
    { toFun := fun a ↦ (a : Matrix (Fin n) (Fin n) K).mulVecLin.restrict (hMaps a)
      map_one' := LinearMap.ext fun ⟨x, hx⟩ ↦ Subtype.ext (by simp)
      map_mul' := fun a₁ a₂ ↦ LinearMap.ext fun ⟨x, _⟩ ↦ Subtype.ext (by
        change ((a₁ : Matrix (Fin n) (Fin n) K) * (a₂ : Matrix (Fin n) (Fin n) K)) *ᵥ x =
          (a₁ : Matrix (Fin n) (Fin n) K) *ᵥ ((a₂ : Matrix (Fin n) (Fin n) K) *ᵥ x)
        exact (Matrix.mulVec_mulVec _ _ _).symm)
      map_zero' := LinearMap.ext fun ⟨x, _⟩ ↦ Subtype.ext (by simp)
      map_add' := fun a₁ a₂ ↦ LinearMap.ext fun ⟨x, _⟩ ↦ Subtype.ext (by
        change ((a₁ : Matrix (Fin n) (Fin n) K) + (a₂ : Matrix (Fin n) (Fin n) K)) *ᵥ x =
          (a₁ : Matrix (Fin n) (Fin n) K) *ᵥ x + (a₂ : Matrix (Fin n) (Fin n) K) *ᵥ x
        exact Matrix.add_mulVec _ _ _)
      commutes' := fun c ↦ LinearMap.ext fun ⟨x, _⟩ ↦ Subtype.ext (by
        simp [Algebra.algebraMap_eq_smul_one]) }

private lemma isInternal_range_idem {K : Type*} [Field K] {n s : ℕ}
    (p : Fin s → Matrix (Fin n) (Fin n) K)
    (hp_idem : ∀ i, p i * p i = p i)
    (hp_ortho : ∀ i j, i ≠ j → p i * p j = 0)
    (hp_sum : ∑ i, p i = 1) :
    DirectSum.IsInternal (fun i ↦ LinearMap.range (p i).mulVecLin) := by
  let W := fun i ↦ LinearMap.range (p i).mulVecLin
  have hproj (i j : Fin s) {v : Fin n → K} (hv : v ∈ W j) :
      p i *ᵥ v = if i = j then v else 0 := by
    rcases hv with ⟨u, rfl⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
    by_cases hij : i = j
    · subst hij; simp [hp_idem]
    · simp [hp_ortho i j hij, hij]
  have hcoe (h : DirectSum (Fin s) fun j ↦ W j) :
      DirectSum.coeAddMonoidHom W h = ∑ j : Fin s, (h j : Fin n → K) := by
    have hdecomp : h = ∑ j : Fin s, DirectSum.of (fun i ↦ W i) j (h j) := by
      ext i x
      rw [DFinsupp.finsetSum_apply, Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        rw [DirectSum.of_eq_of_ne (h := hji.symm)]
      · intro hni; exact (hni (Finset.mem_univ i)).elim
    conv_lhs => rw [hdecomp, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ DirectSum.coeAddMonoidHom_of W j (h j)
  refine ⟨fun f g hfg ↦ ?_, fun v ↦ ?_⟩
  · ext i x
    have hf0 := congrArg (fun u ↦ p i *ᵥ u) hfg
    rw [hcoe f, hcoe g, Matrix.mulVec_sum, Matrix.mulVec_sum] at hf0
    have hsum (h : DirectSum (Fin s) fun j ↦ W j) :
        ∑ j : Fin s, p i *ᵥ (h j : Fin n → K) = (h i : Fin n → K) := by
      rw [Finset.sum_eq_single i]
      · simp [hproj i i (h i).2]
      · intro j _ hji; simp [hproj i j (h j).2, hji.symm]
      · intro hni; exact (hni (Finset.mem_univ i)).elim
    rw [hsum f, hsum g] at hf0
    exact congrFun hf0 x
  · refine ⟨∑ i : Fin s, DirectSum.of (fun i ↦ W i) i ⟨(p i).mulVecLin v, ⟨v, rfl⟩⟩, ?_⟩
    rw [map_sum]
    calc ∑ i : Fin s, (DirectSum.coeAddMonoidHom W)
          (DirectSum.of (fun i ↦ W i) i ⟨(p i).mulVecLin v, ⟨v, rfl⟩⟩)
        = ∑ i : Fin s, p i *ᵥ v :=
          Finset.sum_congr rfl fun i _ ↦ DirectSum.coeAddMonoidHom_of W i _
      _ = v := by rw [← Matrix.sum_mulVec, hp_sum, Matrix.one_mulVec]

private lemma isLocalRing_range_of_idem {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    [IsArtinianRing A] {d : ℕ} (hd : 1 ≤ d) (I : MaximalSpectrum A) (eI : A)
    (heI_ne : ∀ J : MaximalSpectrum A, J ≠ I → algebraMap A (Localization.AtPrime J.1) eI = 0)
    (ρ : A →ₐ[K] Matrix (Fin d) (Fin d) K) (hρ : ρ eI = 1) :
    IsLocalRing ρ.range := by
  let φ := MaximalSpectrum.toPiLocalizationEquiv A
  have hnt : Nontrivial ρ.range := by
    have : NeZero d := ⟨by omega⟩
    refine nontrivial_of_ne 0 1 fun h01 ↦ ?_
    have h00 := congrFun (congrFun (congrArg Subtype.val h01) 0) 0
    simp at h00
  have hcomm : IsMulCommutative ρ.range := ρ.rangeRestrict_surjective.isMulCommutative
  open scoped IsMulCommutative in
  have hunit : ∀ s0 : I.1.primeCompl, IsUnit (ρ.rangeRestrict s0.1) := by
    intro s0
    have hloc_unit : IsUnit (algebraMap A (Localization.AtPrime I.1) s0.1) :=
      IsLocalization.map_units (Localization.AtPrime I.1) s0
    obtain ⟨u_inv, hu_inv⟩ := hloc_unit.exists_right_inv
    obtain ⟨t, ht⟩ := IsArtinianRing.localization_surjective I.1.primeCompl
      (Localization.AtPrime I.1) u_inv
    have hst_idem : s0.1 * t * eI = eI := by
      apply φ.injective
      ext J
      by_cases hJ : J = I
      · subst hJ
        simp only [φ, MaximalSpectrum.toPiLocalizationEquiv_apply_apply, map_mul, ht, hu_inv,
          one_mul]
      · simp only [φ, MaximalSpectrum.toPiLocalizationEquiv_apply_apply, map_mul]
        rw [heI_ne J hJ, mul_zero]
    have hρ1 : ρ.rangeRestrict s0.1 * ρ.rangeRestrict t = 1 := by
      apply Subtype.ext
      change ρ s0.1 * ρ t = 1
      simpa only [map_mul, hρ, mul_one] using congrArg ρ hst_idem
    exact isUnit_iff_exists_inv.mpr ⟨ρ.rangeRestrict t, hρ1⟩
  open scoped IsMulCommutative in
  let g : Localization.AtPrime I.1 →+* ρ.range := IsLocalization.lift hunit
  have hg_surj : Function.Surjective g := fun y ↦ by
    obtain ⟨a, rfl⟩ := ρ.rangeRestrict_surjective y
    exact ⟨algebraMap A _ a, IsLocalization.lift_eq hunit a⟩
  exact IsLocalRing.of_surjective' g hg_surj

private lemma algEquiv_collectedBasis_eq_blockDiag {K : Type*} [Field K] {n s : ℕ}
    {W : Fin s → Submodule K (Fin n → K)} (hW : DirectSum.IsInternal W)
    {m : Fin s → ℕ} (b : ∀ i : Fin s, Module.Basis (Fin (m i)) K (W i))
    (M : Matrix (Fin n) (Fin n) K) (hM : ∀ i : Fin s, Set.MapsTo M.mulVecLin (W i) (W i)) :
    algEquivOfLinearEquiv ((hW.collectedBasis b).reindex (BlockScalar.blockIndexEquiv m)).equivFun
        M =
      blockDiagAlgHom m (fun i ↦
        (LinearMap.toMatrixAlgEquiv (b i)) (M.mulVecLin.restrict (hM i))) := by
  let B₀ := hW.collectedBasis b
  let σ := BlockScalar.blockIndexEquiv m
  let B := B₀.reindex σ
  let e := B.equivFun
  ext x y
  obtain ⟨⟨k, ak⟩, rfl⟩ := σ.surjective x
  obtain ⟨⟨l, bl⟩, rfl⟩ := σ.surjective y
  have he_single : e.symm (Pi.single (σ ⟨l, bl⟩) 1) = B₀ ⟨l, bl⟩ := by
    apply e.injective
    rw [e.apply_symm_apply]
    ext z
    simp [e, B, Module.Basis.equivFun_apply, Module.Basis.repr_self, Finsupp.single_apply,
      Pi.single_apply, eq_comm]
  have hL : algEquivOfLinearEquiv e M (σ ⟨k, ak⟩) (σ ⟨l, bl⟩) =
      LinearMap.toMatrix B₀ B₀ M.mulVecLin ⟨k, ak⟩ ⟨l, bl⟩ := by
    rw [algEquivOfLinearEquiv_apply, LinearMap.toMatrix'_apply, LinearEquiv.conj_apply_apply,
      he_single, Matrix.toLin'_apply', Matrix.mulVecLin_apply]
    change B.repr (M *ᵥ B₀ ⟨l, bl⟩) (σ ⟨k, ak⟩) = _
    simp [B, LinearMap.toMatrix_apply]
  rw [hL, LinearMap.toMatrix_directSum_collectedBasis_eq_blockDiagonal' hW hW b b hM]
  by_cases hkl : k = l
  · subst hkl
    rw [blockDiagAlgHom_apply, BlockScalar.blockDiagMatrix_apply_eq,
      Matrix.blockDiagonal'_apply_eq]
    rfl
  · rw [blockDiagAlgHom_apply, BlockScalar.blockDiagMatrix_apply_ne _ _ hkl,
      Matrix.blockDiagonal'_apply_ne _ _ _ hkl]

private lemma restrict_sum_mul_idem {K : Type*} [Field K] {n s : ℕ}
    (p : Fin s → Matrix (Fin n) (Fin n) K) (W : Fin s → Submodule K (Fin n → K))
    (hW : ∀ i, W i = LinearMap.range (p i).mulVecLin)
    (hp_idem : ∀ i, p i * p i = p i) (hp_ortho : ∀ i j, i ≠ j → p i * p j = 0)
    (a : Fin s → Matrix (Fin n) (Fin n) K) (j : Fin s)
    (hS : Set.MapsTo (∑ i : Fin s, a i * p i).mulVecLin (W j) (W j))
    (hJ : Set.MapsTo (a j).mulVecLin (W j) (W j)) :
    (∑ i : Fin s, a i * p i).mulVecLin.restrict hS = (a j).mulVecLin.restrict hJ := by
  refine LinearMap.ext fun ⟨x, hx⟩ ↦ Subtype.ext ?_
  rw [hW j] at hx
  rcases hx with ⟨u, rfl⟩
  change (∑ i : Fin s, a i * p i) *ᵥ (p j *ᵥ u) = a j *ᵥ (p j *ᵥ u)
  rw [Matrix.sum_mulVec, Finset.sum_eq_single j]
  · rw [Matrix.mulVec_mulVec, mul_assoc, hp_idem j, ← Matrix.mulVec_mulVec]
  · intro i _ hij
    rw [Matrix.mulVec_mulVec, mul_assoc, hp_ortho i j hij, mul_zero, zero_mulVec]
  · intro hnj; exact (hnj (Finset.mem_univ j)).elim

/-- Every commutative subalgebra `A` of $M_n(K)$ over a field `K` is conjugate via a linear
equivalence `e : (Fin n → K) ≃ₗ[K] (Fin (∑ i, m i) → K)` to a block-diagonal subalgebra
`Matrix.blockDiagSubalgebra m B` with `1 ≤ m i`, $\sum_i m_i = n$, and each `B i` a local
commutative subalgebra of $M_{m_i}(K)$. -/
theorem exists_blockDiagSubalgebra_of_isMulCommutative {K : Type*} [Field K] {n : ℕ}
    (A : Subalgebra K (Matrix (Fin n) (Fin n) K)) [IsMulCommutative A] :
    ∃ (s : ℕ) (m : Fin s → ℕ)
      (B : ∀ i : Fin s, Subalgebra K (Matrix (Fin (m i)) (Fin (m i)) K))
      (e : (Fin n → K) ≃ₗ[K] (Fin (∑ i, m i) → K)),
      ∑ i, m i = n ∧ (∀ i, 1 ≤ m i) ∧ (∀ i, IsLocalRing (B i)) ∧
        (∀ i, IsMulCommutative (B i)) ∧
        A.map (algEquivOfLinearEquiv e).toAlgHom = blockDiagSubalgebra m B := by
  classical
  open scoped IsMulCommutative in
  have hArt : IsArtinianRing A := Subalgebra.isArtinianRing A
  have hfin : Fintype (MaximalSpectrum A) := Fintype.ofFinite (MaximalSpectrum A)
  let s := Fintype.card (MaximalSpectrum A)
  let σ : Fin s ≃ MaximalSpectrum A := (Fintype.equivFin (MaximalSpectrum A)).symm
  let φ : A ≃ₐ[A] MaximalSpectrum.PiLocalization A := MaximalSpectrum.toPiLocalizationEquiv A
  let idem : MaximalSpectrum A → A := fun I ↦ φ.symm (Pi.single I 1)
  have hidem_self (I : MaximalSpectrum A) :
      algebraMap A (Localization.AtPrime I.1) (idem I) = 1 := by
    have hφ : φ (idem I) I = (Pi.single I 1 : MaximalSpectrum.PiLocalization A) I := by
      simp only [idem, φ.apply_symm_apply]
    simpa only [φ, MaximalSpectrum.toPiLocalizationEquiv_apply_apply, Pi.single_eq_same] using hφ
  have hidem_ne {I J : MaximalSpectrum A} (hJI : J ≠ I) :
      algebraMap A (Localization.AtPrime J.1) (idem I) = 0 := by
    have hφ : φ (idem I) J = (Pi.single I 1 : MaximalSpectrum.PiLocalization A) J := by
      simp only [idem, φ.apply_symm_apply]
    simpa only [φ, MaximalSpectrum.toPiLocalizationEquiv_apply_apply,
      Pi.single_eq_of_ne hJI] using hφ
  have hidem_idem (I : MaximalSpectrum A) : idem I * idem I = idem I := by
    apply φ.injective
    simp only [map_mul, idem, φ.apply_symm_apply, ← Pi.single_mul, mul_one]
  have hidem_ortho {I J : MaximalSpectrum A} (hIJ : I ≠ J) : idem I * idem J = 0 := by
    apply φ.injective
    simp only [map_mul, map_zero, idem, φ.apply_symm_apply]
    ext K_id
    by_cases hKI : K_id = I
    · subst hKI; simp [hIJ]
    · simp [hKI]
  have hidem_sum : ∑ I : MaximalSpectrum A, idem I = 1 := by
    apply φ.injective
    simp only [map_sum, map_one, idem, φ.apply_symm_apply]
    exact Finset.univ_sum_single 1
  have hidem_ne_zero (I : MaximalSpectrum A) : idem I ≠ 0 := by
    intro h0
    have h1 := hidem_self I
    rw [h0, map_zero] at h1
    have hnt_loc : Nontrivial (Localization.AtPrime I.1) :=
      IsLocalization.AtPrime.nontrivial (Localization.AtPrime I.1) I.1
    exact zero_ne_one h1
  let p : Fin s → Matrix (Fin n) (Fin n) K := fun i ↦ (idem (σ i) : Matrix (Fin n) (Fin n) K)
  let W : Fin s → Submodule K (Fin n → K) := fun i ↦ LinearMap.range (p i).mulVecLin
  have hp_idem (i : Fin s) : p i * p i = p i := by
    simpa only [p, Subalgebra.coe_mul] using congrArg Subtype.val (hidem_idem (σ i))
  have hp_ortho (i j : Fin s) (hij : i ≠ j) : p i * p j = 0 := by
    simpa only [p, Subalgebra.coe_mul, Subalgebra.coe_zero] using
      congrArg Subtype.val (hidem_ortho (σ.injective.ne hij))
  have hp_sum : ∑ i : Fin s, p i = 1 := by
    have hs := congrArg A.val ((Fintype.sum_equiv σ _ idem fun _ ↦ rfl).trans hidem_sum)
    rw [map_sum, map_one] at hs
    exact hs
  have hW_int : DirectSum.IsInternal W := isInternal_range_idem p hp_idem hp_ortho hp_sum
  have hW_ne_bot (i : Fin s) : W i ≠ ⊥ := by
    intro hbot
    have hm0 : p i = 0 := by
      ext a b
      have hv : p i *ᵥ Pi.single b 1 ∈ W i := ⟨Pi.single b 1, rfl⟩
      rw [hbot, Submodule.mem_bot] at hv
      simpa [Matrix.mulVec_single_one] using congrFun hv a
    exact hidem_ne_zero (σ i) (Subtype.ext hm0)
  let m : Fin s → ℕ := fun i ↦ Module.finrank K (W i)
  have hm_pos (i : Fin s) : 1 ≤ m i :=
    Module.finrank_pos_iff.mpr ((Submodule.nontrivial_iff_ne_bot).mpr (hW_ne_bot i))
  let b : ∀ i : Fin s, Module.Basis (Fin (m i)) K (W i) := fun i ↦ Module.finBasis K (W i)
  let e : (Fin n → K) ≃ₗ[K] (Fin (∑ i, m i) → K) :=
    ((hW_int.collectedBasis b).reindex (BlockScalar.blockIndexEquiv m)).equivFun
  have hMaps (a : A) (i : Fin s) :
      Set.MapsTo (a : Matrix (Fin n) (Fin n) K).mulVecLin (W i) (W i) := by
    rintro _ ⟨u, rfl⟩
    refine ⟨(a : Matrix (Fin n) (Fin n) K) *ᵥ u, ?_⟩
    have hcomm_mat := congrArg Subtype.val (mul_comm a (idem (σ i)))
    simp only [Subalgebra.coe_mul] at hcomm_mat
    dsimp only [p]
    simp only [Matrix.mulVecLin_apply]
    rw [Matrix.mulVec_mulVec, ← hcomm_mat, ← Matrix.mulVec_mulVec]
  let ρ : ∀ i : Fin s, A →ₐ[K] Matrix (Fin (m i)) (Fin (m i)) K :=
    fun i ↦ blockRestrictAlgHom A (W i) (b i) (fun a ↦ hMaps a i)
  let B_sub : ∀ i : Fin s, Subalgebra K (Matrix (Fin (m i)) (Fin (m i)) K) :=
    fun i ↦ (ρ i).range
  have hρ_idem (i : Fin s) : ρ i (idem (σ i)) = 1 := by
    have hid : (p i).mulVecLin.restrict (hMaps (idem (σ i)) i) = LinearMap.id := by
      refine LinearMap.ext fun ⟨x, hx⟩ ↦ Subtype.ext ?_
      rcases hx with ⟨u, rfl⟩
      change p i *ᵥ (p i *ᵥ u) = p i *ᵥ u
      rw [Matrix.mulVec_mulVec, hp_idem i]
    change (LinearMap.toMatrixAlgEquiv (b i))
      ((p i).mulVecLin.restrict (hMaps (idem (σ i)) i)) = 1
    rw [hid]
    exact map_one (LinearMap.toMatrixAlgEquiv (b i))
  have hB_local (i : Fin s) : IsLocalRing (B_sub i) :=
    isLocalRing_range_of_idem (hm_pos i) (σ i) (idem (σ i))
      (fun _ hJ ↦ hidem_ne hJ) (ρ i) (hρ_idem i)
  have hB_comm (i : Fin s) : IsMulCommutative (B_sub i) :=
    (ρ i).rangeRestrict_surjective.isMulCommutative
  refine ⟨s, m, B_sub, e, ?_, hm_pos, hB_local, hB_comm, ?_⟩
  · have hdim := e.finrank_eq
    rwa [Module.finrank_fin_fun, Module.finrank_fin_fun, eq_comm] at hdim
  · ext M
    simp only [Subalgebra.mem_map, AlgEquiv.coe_toAlgHom, mem_blockDiagSubalgebra_iff]
    constructor
    · rintro ⟨a, ha, rfl⟩
      refine ⟨fun i ↦ ρ i ⟨a, ha⟩, fun i ↦ ⟨⟨a, ha⟩, rfl⟩, ?_⟩
      exact (algEquiv_collectedBasis_eq_blockDiag hW_int b a (hMaps ⟨a, ha⟩)).symm
    · rintro ⟨N, hN, rfl⟩
      choose a_i ha_i using hN
      let a : A := ∑ i : Fin s, a_i i * idem (σ i)
      refine ⟨a, a.2, ?_⟩
      have ha_coe : (a : Matrix (Fin n) (Fin n) K) =
          ∑ i : Fin s, (a_i i : Matrix (Fin n) (Fin n) K) * p i := by
        change A.val a = _
        dsimp only [a, p]
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ rfl
      have halg := algEquiv_collectedBasis_eq_blockDiag hW_int b (a : Matrix (Fin n) (Fin n) K)
        (hMaps a)
      change algEquivOfLinearEquiv e (a : Matrix (Fin n) (Fin n) K) = _ at halg
      rw [halg, blockDiagAlgHom_apply]
      congr 1
      funext j
      have ha_res : (a : Matrix (Fin n) (Fin n) K).mulVecLin.restrict (hMaps a j) =
          (a_i j : Matrix (Fin n) (Fin n) K).mulVecLin.restrict (hMaps (a_i j) j) := by
        have hS : Set.MapsTo (∑ i : Fin s, (a_i i : Matrix (Fin n) (Fin n) K) * p i).mulVecLin
            (W j) (W j) := ha_coe ▸ hMaps a j
        have h_eq := restrict_sum_mul_idem p W (fun _ ↦ rfl) hp_idem hp_ortho
          (fun i ↦ (a_i i : Matrix (Fin n) (Fin n) K)) j hS (hMaps (a_i j) j)
        refine LinearMap.ext fun ⟨x, hx⟩ ↦ Subtype.ext ?_
        have h_eq' := congrArg (fun f : W j →ₗ[K] W j ↦ (f ⟨x, hx⟩ : Fin n → K)) h_eq
        change (a : Matrix (Fin n) (Fin n) K) *ᵥ x = (a_i j : Matrix (Fin n) (Fin n) K) *ᵥ x
        rw [ha_coe]
        exact h_eq'
      change (LinearMap.toMatrixAlgEquiv (b j)) _ = N j
      rw [ha_res]
      exact ha_i j

/-- Every maximal commutative subalgebra `A` of $M_n(K)$ over a field `K` is conjugate to a
block-diagonal subalgebra `Matrix.blockDiagSubalgebra m B` whose blocks `B i` are local maximal
commutative subalgebras of $M_{m_i}(K)$ with $\sum_i m_i = n$ and
$\dim_K A = \sum_i \dim_K B_i$. -/
theorem exists_blockDiagSubalgebra_of_isMaximalCommutative {K : Type*} [Field K] {n : ℕ}
    {A : Subalgebra K (Matrix (Fin n) (Fin n) K)} (hA : Subalgebra.IsMaximalCommutative A) :
    ∃ (s : ℕ) (m : Fin s → ℕ)
      (B : ∀ i : Fin s, Subalgebra K (Matrix (Fin (m i)) (Fin (m i)) K))
      (e : (Fin n → K) ≃ₗ[K] (Fin (∑ i, m i) → K)),
      ∑ i, m i = n ∧ (∀ i, 1 ≤ m i) ∧ (∀ i, IsLocalRing (B i)) ∧
        (∀ i, Subalgebra.IsMaximalCommutative (B i)) ∧
        A.map (algEquivOfLinearEquiv e).toAlgHom = blockDiagSubalgebra m B ∧
        Module.finrank K A = ∑ i, Module.finrank K (B i) := by
  have hcomm : IsMulCommutative A := hA.1
  obtain ⟨s, m, B, e, hsum, hm, hloc, _, hmap⟩ :=
    exists_blockDiagSubalgebra_of_isMulCommutative A
  have hmaxB : ∀ i, Subalgebra.IsMaximalCommutative (B i) := by
    rw [← isMaximalCommutative_blockDiagSubalgebra_iff m B, ← hmap,
      AlgEquiv.isMaximalCommutative_map_iff]
    exact hA
  have hrank : Module.finrank K A = ∑ i, Module.finrank K (B i) := by
    rw [((algEquivOfLinearEquiv e).subalgebraMap A).toLinearEquiv.finrank_eq, hmap,
      finrank_blockDiagSubalgebra]
  exact ⟨s, m, B, e, hsum, hm, hloc, hmaxB, hmap, hrank⟩

end ArtinianDecomposition

/-! ### 5. Concrete Benchmark Witnesses -/

section Witnesses

variable (K : Type*) [CommSemiring K]

/-- The subalgebra of $n \times n$ diagonal matrices over `K`. -/
def diagonalMatrixSubalgebra (n : ℕ) : Subalgebra K (Matrix (Fin n) (Fin n) K) :=
  (diagonalAlgHom K (n := Fin n) (α := K)).range

@[simp, grind =]
theorem mem_diagonalMatrixSubalgebra_iff {n : ℕ} {M : Matrix (Fin n) (Fin n) K} :
    M ∈ diagonalMatrixSubalgebra K n ↔ ∃ d : Fin n → K, diagonal d = M :=
  Iff.rfl

/-- The diagonal subalgebra of $M_n(K)$ has dimension `n` over a field `K`. -/
theorem finrank_diagonalMatrixSubalgebra {K : Type*} [Field K] (n : ℕ) :
    Module.finrank K (diagonalMatrixSubalgebra K n) = n := by
  have hinj : Function.Injective (diagonalAlgHom K (n := Fin n) (α := K)) := fun d₁ d₂ h ↦ by
    ext i
    simpa using congrFun (congrFun h i) i
  have heq : (Fin n → K) ≃ₐ[K] diagonalMatrixSubalgebra K n :=
    AlgEquiv.ofInjective (diagonalAlgHom K (n := Fin n) (α := K)) hinj
  rw [← heq.toLinearEquiv.finrank_eq, Module.finrank_fin_fun]

/-- The subalgebra of $n \times n$ diagonal matrices is maximal commutative in $M_n(K)$. -/
theorem isMaximalCommutative_diagonalMatrixSubalgebra {K : Type*} [Field K] (n : ℕ) :
    Subalgebra.IsMaximalCommutative (diagonalMatrixSubalgebra K n) := by
  classical
  have hcomm : IsMulCommutative (diagonalMatrixSubalgebra K n) := by
    refine IsMulCommutative.of_comm fun x y ↦ ?_
    obtain ⟨dx, hx⟩ := (mem_diagonalMatrixSubalgebra_iff K).mp x.2
    obtain ⟨dy, hy⟩ := (mem_diagonalMatrixSubalgebra_iff K).mp y.2
    apply Subtype.ext
    simp only [Subalgebra.coe_mul, ← hx, ← hy, diagonal_mul_diagonal]
    congr 1
    funext i
    exact mul_comm (dx i) (dy i)
  refine ⟨hcomm, le_antisymm ?_ ?_⟩
  · intro X hX
    rw [Subalgebra.mem_centralizer_iff] at hX
    rw [mem_diagonalMatrixSubalgebra_iff]
    refine ⟨diag X, ?_⟩
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · suffices h0 : X i j = 0 by simp [diagonal_apply_ne _ hij, h0]
      have hcomm_ij := hX (diagonal (Pi.single i (1 : K))) ⟨Pi.single i 1, rfl⟩
      have hij' : (diagonal (Pi.single i (1 : K)) * X) i j =
          (X * diagonal (Pi.single i (1 : K))) i j :=
        congrFun (congrFun hcomm_ij i) j
      rw [diagonal_mul, mul_diagonal] at hij'
      simpa [hij, Ne.symm hij] using hij'
  · intro x hx
    rw [Subalgebra.mem_centralizer_iff]
    intro y hy
    obtain ⟨dx, rfl⟩ := (mem_diagonalMatrixSubalgebra_iff K).mp hx
    obtain ⟨dy, rfl⟩ := (mem_diagonalMatrixSubalgebra_iff K).mp hy
    simp only [diagonal_mul_diagonal]
    congr 1
    funext i
    exact mul_comm (dy i) (dx i)

/-- The diagonal subalgebra of $M_n(K)$ is never Courter-like. -/
theorem not_isCourterLike_diagonalMatrixSubalgebra {K : Type*} [Field K] (n : ℕ) :
    ¬ Subalgebra.IsCourterLike (diagonalMatrixSubalgebra K n) := by
  rintro ⟨_, hlt⟩
  rw [finrank_diagonalMatrixSubalgebra] at hlt
  exact Nat.lt_irrefl n hlt

/-- The full algebra $M_1(K)$ is local, maximal commutative, and of dimension $1$. -/
theorem fin_one_top_isLocalRing_isMaximalCommutative {K : Type*} [Field K] :
    IsLocalRing (⊤ : Subalgebra K (Matrix (Fin 1) (Fin 1) K)) ∧
      Subalgebra.IsMaximalCommutative (⊤ : Subalgebra K (Matrix (Fin 1) (Fin 1) K)) ∧
      Module.finrank K (⊤ : Subalgebra K (Matrix (Fin 1) (Fin 1) K)) = 1 := by
  have hbij :
      Function.Bijective (Algebra.ofId K (⊤ : Subalgebra K (Matrix (Fin 1) (Fin 1) K))) := by
    refine ⟨RingHom.injective _, fun ⟨M, _⟩ ↦ ⟨M 0 0, Subtype.ext ?_⟩⟩
    ext i j
    rw [Fin.eq_zero i, Fin.eq_zero j]
    simp [algebraMap_eq_diagonal]
  let e : K ≃ₐ[K] (⊤ : Subalgebra K (Matrix (Fin 1) (Fin 1) K)) :=
    AlgEquiv.ofBijective (Algebra.ofId K _) hbij
  have hloc : IsLocalRing (⊤ : Subalgebra K (Matrix (Fin 1) (Fin 1) K)) :=
    IsLocalRing.of_surjective' e.toRingHom e.surjective
  have hcomm : IsMulCommutative (⊤ : Subalgebra K (Matrix (Fin 1) (Fin 1) K)) :=
    e.surjective.isMulCommutative
  have hmax : Subalgebra.IsMaximalCommutative (⊤ : Subalgebra K (Matrix (Fin 1) (Fin 1) K)) := by
    refine ⟨hcomm, le_antisymm le_top fun M _ ↦ ?_⟩
    rw [Subalgebra.mem_centralizer_iff]
    intro N _
    exact congrArg Subtype.val
      (hcomm.is_comm.comm ⟨N, trivial⟩ ⟨M, trivial⟩)
  have hrank : Module.finrank K (⊤ : Subalgebra K (Matrix (Fin 1) (Fin 1) K)) = 1 := by
    rw [← e.toLinearEquiv.finrank_eq, Module.finrank_self]
  exact ⟨hloc, hmax, hrank⟩

end Witnesses

end Matrix

end Papers.arxiv_2605_01387

end
