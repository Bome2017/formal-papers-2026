module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarah Chehade, Andrew Vlasic, Rebekah
   Herrman, Rick Mukherjee, "Pauli Supported Invariants for Periodic Graphs-Derived
   Hamiltonians", arXiv:2609.14209 (v1), https://arxiv.org/abs/2609.14209. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.Unitary
public import PaperLib.Geometry.Lie.SymmetricPair
public import PaperLib.LinearAlgebra.Matrix.Diagonalizable
public import PaperLib.LinearAlgebra.QuantumInformation.PauliBasis
public import Mathlib.Algebra.Lie.CartanSubalgebra
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Papers.arxiv_2609_14209.LocalInvariant
public import PaperLib.LinearAlgebra.QuantumInformation.PauliBellBasis
public import PaperLib.LinearAlgebra.QuantumInformation.CliffordGroup

/-!
# Preservation of Lie-Algebraic Structures under Unitary and Permutation Conjugation

This module formalizes the unitary adjoint action on skew-Hermitian matrices, Cartan subalgebras,
Cartan decompositions, maximal abelian subspaces, KAK decompositions, and their equivariance under
unitary and permutation-matrix conjugation for root-set-generated dynamical Lie algebras under
standard Lean axioms:

- unitary matrix conjugation `unitaryConj`, `unitaryConjSet`, Lie algebra automorphisms
  `unitaryAdMatrix` and `unitaryAd` on `Matrix N N ℂ` and `LieAlgebra.Unitary.u N`, and unitary
  permutation matrices `permMatrixUnitary`,
- equivariance of Lie algebraic closure under unitary conjugation (`lieSpan_unitaryAd` and
  `lieClosure_unitaryConj`), proved via the two-inclusion minimality argument,
- diagonalizable Cartan subalgebras `IsDiagCartanSubalgebra` (bridged to
  `LieSubalgebra.IsCartanSubalgebra`), involutive Cartan decompositions `IsCartanDecomposition`
  (bridged to `LieAlgebra.IsSymmetricDecomposition` and `LieEquiv.IsInvolutive`), maximal abelian
  subspaces `IsMaximalAbelianIn`, matrix exponential images `matExpImage`, and group-level
  factorizations `IsKAKDecomposition`,
- skew-Hermitian Pauli root generators `skewPauliGenerators`, local root-set dynamical Lie algebras
  `rootLieAlgebra`, general unitary equivariance `cartan_and_kak_equivariance_of_unitaryConj`, and
  graph root-set permutation equivariance (`theorem_cartan_equivariance` and
  `theorem_kak_equivariance`).

Concrete non-degenerate intended-domain witnesses (for $K_2$, $\mathfrak{su}(2) \otimes I$ KAK
factorization under qubit SWAP, and $\mathfrak{sl}_2(\mathbb{R})$ diagonal Cartan subalgebra) live
in `Papers.arxiv_2609_14209.LieWitnesses`.
-/

public section

namespace Papers.arxiv_2609_14209

open scoped BigOperators Matrix MatrixGroups Pointwise

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Unitary Adjoint Action and Permutation Matrices -/

section UnitaryAdjoint

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- Unitary matrix conjugation $\mathrm{Ad}_U(X) = U X U^*$ on $N \times N$ complex matrices. -/
def unitaryConj (U : Matrix.unitaryGroup N ℂ) (X : Matrix N N ℂ) : Matrix N N ℂ :=
  (U : Matrix N N ℂ) * X * (U : Matrix N N ℂ)ᴴ

/-- Defining formula for `unitaryConj`. -/
theorem unitaryConj_def (U : Matrix.unitaryGroup N ℂ) (X : Matrix N N ℂ) :
    unitaryConj U X = (U : Matrix N N ℂ) * X * (U : Matrix N N ℂ)ᴴ := by rfl

/-- Elementwise unitary conjugation $U S U^*$ of a subset $S \subseteq M_N(\mathbb{C})$. -/
def unitaryConjSet (U : Matrix.unitaryGroup N ℂ) (S : Set (Matrix N N ℂ)) : Set (Matrix N N ℂ) :=
  unitaryConj U '' S

/-- Defining formula for `unitaryConjSet`. -/
theorem unitaryConjSet_def (U : Matrix.unitaryGroup N ℂ) (S : Set (Matrix N N ℂ)) :
    unitaryConjSet U S = unitaryConj U '' S := by rfl

/-- Membership characterization for `unitaryConjSet`. -/
@[simp]
theorem mem_unitaryConjSet_iff (U : Matrix.unitaryGroup N ℂ) (S : Set (Matrix N N ℂ))
    (Y : Matrix N N ℂ) : Y ∈ unitaryConjSet U S ↔ ∃ X ∈ S, unitaryConj U X = Y := by rfl

private theorem unitary_mul_conjTranspose (U : Matrix.unitaryGroup N ℂ) :
    (U : Matrix N N ℂ) * (U : Matrix N N ℂ)ᴴ = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2

private theorem unitary_conjTranspose_mul (U : Matrix.unitaryGroup N ℂ) :
    (U : Matrix N N ℂ)ᴴ * (U : Matrix N N ℂ) = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2

private theorem coe_inv_unitary (U : Matrix.unitaryGroup N ℂ) :
    ((U⁻¹ : Matrix.unitaryGroup N ℂ) : Matrix N N ℂ) = (U : Matrix N N ℂ)ᴴ := by
  rw [Matrix.UnitaryGroup.inv_apply, Matrix.star_eq_conjTranspose]

/-- Conjugation by the identity unitary matrix fixes every matrix. -/
@[simp]
theorem unitaryConj_one (X : Matrix N N ℂ) :
    unitaryConj (1 : Matrix.unitaryGroup N ℂ) X = X := by simp [unitaryConj_def]

/-- Unitary conjugation composes multiplicatively:
$\mathrm{Ad}_{U V}(X) = \mathrm{Ad}_U(\mathrm{Ad}_V(X))$. -/
theorem unitaryConj_mul (U V : Matrix.unitaryGroup N ℂ) (X : Matrix N N ℂ) :
    unitaryConj (U * V) X = unitaryConj U (unitaryConj V X) := by
  simp [unitaryConj_def, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- Setwise unitary conjugation composes multiplicatively. -/
theorem unitaryConjSet_mul (U V : Matrix.unitaryGroup N ℂ) (S : Set (Matrix N N ℂ)) :
    unitaryConjSet (U * V) S = unitaryConjSet U (unitaryConjSet V S) := by
  ext Y; simp only [unitaryConjSet_def, Set.mem_image]
  exact ⟨by rintro ⟨X, hX, rfl⟩; exact ⟨_, ⟨X, hX, rfl⟩, (unitaryConj_mul U V X).symm⟩,
    by rintro ⟨_, ⟨X, hX, rfl⟩, rfl⟩; exact ⟨X, hX, unitaryConj_mul U V X⟩⟩

/-- Setwise conjugation by $U^{-1}$ undoes conjugation by $U$. -/
@[simp]
theorem unitaryConjSet_inv_unitaryConjSet (U : Matrix.unitaryGroup N ℂ) (S : Set (Matrix N N ℂ)) :
    unitaryConjSet U⁻¹ (unitaryConjSet U S) = S := by
  rw [← unitaryConjSet_mul, inv_mul_cancel]; ext X; simp [unitaryConjSet_def]

/-- Setwise conjugation by $U$ undoes conjugation by $U^{-1}$. -/
@[simp]
theorem unitaryConjSet_unitaryConjSet_inv (U : Matrix.unitaryGroup N ℂ) (S : Set (Matrix N N ℂ)) :
    unitaryConjSet U (unitaryConjSet U⁻¹ S) = S := by
  rw [← unitaryConjSet_mul, mul_inv_cancel]; ext X; simp [unitaryConjSet_def]

/-- Unitary conjugation distributes over matrix multiplication. -/
theorem unitaryConj_matrix_mul (U : Matrix.unitaryGroup N ℂ) (X Y : Matrix N N ℂ) :
    unitaryConj U (X * Y) = unitaryConj U X * unitaryConj U Y := by
  calc unitaryConj U (X * Y)
      = (U : Matrix N N ℂ) * (X * (1 * Y)) * (U : Matrix N N ℂ)ᴴ := by
          simp [unitaryConj_def, Matrix.mul_assoc]
    _ = (U : Matrix N N ℂ) * (X * (((U : Matrix N N ℂ)ᴴ * (U : Matrix N N ℂ)) * Y)) *
          (U : Matrix N N ℂ)ᴴ := by rw [unitary_conjTranspose_mul]
    _ = unitaryConj U X * unitaryConj U Y := by simp [unitaryConj_def, Matrix.mul_assoc]

/-- Setwise unitary conjugation distributes over pointwise set multiplication. -/
theorem unitaryConjSet_pointwise_mul (U : Matrix.unitaryGroup N ℂ) (S T : Set (Matrix N N ℂ)) :
    unitaryConjSet U (S * T) = unitaryConjSet U S * unitaryConjSet U T := by
  ext Z; simp only [unitaryConjSet_def, Set.mem_image, Set.mem_mul]
  exact ⟨by rintro ⟨W, ⟨X, hX, Y, hY, rfl⟩, rfl⟩
            exact ⟨_, ⟨X, hX, rfl⟩, _, ⟨Y, hY, rfl⟩, (unitaryConj_matrix_mul U X Y).symm⟩,
         by rintro ⟨_, ⟨X, hX, rfl⟩, _, ⟨Y, hY, rfl⟩, rfl⟩
            exact ⟨X * Y, ⟨X, hX, Y, hY, rfl⟩, unitaryConj_matrix_mul U X Y⟩⟩

/-- Unitary conjugation commutes with conjugate transpose. -/
theorem conjTranspose_unitaryConj (U : Matrix.unitaryGroup N ℂ) (X : Matrix N N ℂ) :
    (unitaryConj U X)ᴴ = unitaryConj U Xᴴ := by
  simp [unitaryConj_def, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- Unitary conjugation preserves and reflects membership in $\mathfrak{u}(N)$. -/
theorem unitaryConj_mem_u_iff (U : Matrix.unitaryGroup N ℂ) (X : Matrix N N ℂ) :
    unitaryConj U X ∈ LieAlgebra.Unitary.u N ↔ X ∈ LieAlgebra.Unitary.u N := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hinv : unitaryConj U⁻¹ (unitaryConj U X) = X := by
      rw [← unitaryConj_mul, inv_mul_cancel, unitaryConj_one]
    rw [← hinv, LieAlgebra.Unitary.mem_u, conjTranspose_unitaryConj, LieAlgebra.Unitary.mem_u.mp h]
    simp [unitaryConj_def]
  · rw [LieAlgebra.Unitary.mem_u, conjTranspose_unitaryConj, LieAlgebra.Unitary.mem_u.mp h]
    simp [unitaryConj_def]

omit [Fintype N] [DecidableEq N] in
private theorem real_smul_matrix_eq_ofReal (r : ℝ) (X : Matrix N N ℂ) : r • X = (r : ℂ) • X := by
  ext i j; simp [Complex.real_smul]

/-- Unitary conjugation $\mathrm{Ad}_U : M_N(\mathbb{C}) \simeq_{\mathrm{Lie},\mathbb{R}}
M_N(\mathbb{C})$ packaged as an $\mathbb{R}$-Lie algebra automorphism. -/
def unitaryAdMatrix (U : Matrix.unitaryGroup N ℂ) : Matrix N N ℂ ≃ₗ⁅ℝ⁆ Matrix N N ℂ where
  toFun := unitaryConj U
  invFun := unitaryConj U⁻¹
  left_inv X := by rw [← unitaryConj_mul, inv_mul_cancel, unitaryConj_one]
  right_inv X := by rw [← unitaryConj_mul, mul_inv_cancel, unitaryConj_one]
  map_add' X Y := by simp [unitaryConj_def, Matrix.mul_add, Matrix.add_mul]
  map_smul' r X := by
    rw [RingHom.id_apply, real_smul_matrix_eq_ofReal, real_smul_matrix_eq_ofReal]
    simp [unitaryConj_def]
  map_lie' {X Y} := by
    change unitaryConj U (X * Y - Y * X) =
      unitaryConj U X * unitaryConj U Y - unitaryConj U Y * unitaryConj U X
    rw [unitaryConj_def, Matrix.mul_sub, Matrix.sub_mul, ← unitaryConj_def, ← unitaryConj_def,
      unitaryConj_matrix_mul, unitaryConj_matrix_mul]

/-- Evaluation of `unitaryAdMatrix U` on a matrix `X`. -/
@[simp]
theorem unitaryAdMatrix_apply (U : Matrix.unitaryGroup N ℂ) (X : Matrix N N ℂ) :
    unitaryAdMatrix U X = unitaryConj U X := by rfl

/-- Inverse of `unitaryAdMatrix U` is `unitaryAdMatrix U⁻¹`. -/
@[simp]
theorem unitaryAdMatrix_symm (U : Matrix.unitaryGroup N ℂ) :
    (unitaryAdMatrix U).symm = unitaryAdMatrix U⁻¹ := by ext X; rfl

/-- Unitary adjoint action $\mathrm{Ad}_U : \mathfrak{u}(N) \simeq_{\mathrm{Lie},\mathbb{R}}
\mathfrak{u}(N)$ restricted to the skew-Hermitian unitary Lie algebra. -/
def unitaryAd (U : Matrix.unitaryGroup N ℂ) :
    LieAlgebra.Unitary.u N ≃ₗ⁅ℝ⁆ LieAlgebra.Unitary.u N where
  toFun X := ⟨unitaryConj U X.1, (unitaryConj_mem_u_iff U X.1).mpr X.2⟩
  invFun X := ⟨unitaryConj U⁻¹ X.1, (unitaryConj_mem_u_iff U⁻¹ X.1).mpr X.2⟩
  left_inv X := Subtype.ext <| (unitaryAdMatrix U).left_inv X.1
  right_inv X := Subtype.ext <| (unitaryAdMatrix U).right_inv X.1
  map_add' X Y := Subtype.ext <| (unitaryAdMatrix U).map_add X.1 Y.1
  map_smul' r X := Subtype.ext <| (unitaryAdMatrix U).map_smul r X.1
  map_lie' {X Y} := Subtype.ext <| (unitaryAdMatrix U).map_lie (x := X.1) (y := Y.1)

/-- Matrix coercion of `unitaryAd U X` equals `unitaryConj U X`. -/
@[simp]
theorem coe_unitaryAd_apply (U : Matrix.unitaryGroup N ℂ) (X : LieAlgebra.Unitary.u N) :
    (unitaryAd U X : Matrix N N ℂ) = unitaryConj U (X : Matrix N N ℂ) := by rfl

/-- Inverse of `unitaryAd U` is `unitaryAd U⁻¹`. -/
@[simp]
theorem unitaryAd_symm (U : Matrix.unitaryGroup N ℂ) :
    (unitaryAd U).symm = unitaryAd U⁻¹ := by ext X; rfl

/-- Permutation matrix associated with a bijection $\sigma \in \mathrm{Perm}(N)$, packaged as a
unitary matrix in `Matrix.unitaryGroup N ℂ`. -/
def permMatrixUnitary (σ : Equiv.Perm N) : Matrix.unitaryGroup N ℂ :=
  ⟨σ.permMatrix ℂ, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_permMatrix,
      ← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]⟩

/-- Underlying complex matrix of `permMatrixUnitary σ`. -/
@[simp]
theorem coe_permMatrixUnitary (σ : Equiv.Perm N) :
    (permMatrixUnitary σ : Matrix N N ℂ) = σ.permMatrix ℂ := by rfl

/-- Inverse of `permMatrixUnitary σ` is `permMatrixUnitary σ⁻¹`. -/
@[simp]
theorem permMatrixUnitary_inv (σ : Equiv.Perm N) :
    (permMatrixUnitary σ)⁻¹ = permMatrixUnitary σ⁻¹ := by
  ext i j; rw [coe_inv_unitary, coe_permMatrixUnitary, coe_permMatrixUnitary,
    Matrix.conjTranspose_permMatrix]

end UnitaryAdjoint

/-! ### 2. Equivariance of Lie Closures under Unitary Conjugation -/

section LieClosureEquivariance

variable {N : Type*} [Fintype N] [DecidableEq N]

private theorem lieSpan_image_le_map {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (e : L ≃ₗ⁅ℝ⁆ L) (S : Set L) :
    LieSubalgebra.lieSpan ℝ L (e '' S) ≤ (LieSubalgebra.lieSpan ℝ L S).map e.toLieHom := by
  refine LieSubalgebra.lieSpan_le.mpr ?_
  rintro _ ⟨x, hx, rfl⟩; rw [SetLike.mem_coe, LieSubalgebra.mem_map]
  exact ⟨x, LieSubalgebra.subset_lieSpan hx, rfl⟩

/-- Equivariance of Lie algebraic closure in $\mathfrak{u}(N)$ under the unitary adjoint action
$\mathrm{Ad}_U$, proved via the paper's two-inclusion minimality argument on `U` and `U⁻¹`. -/
theorem lieSpan_unitaryAd (U : Matrix.unitaryGroup N ℂ) (S : Set (LieAlgebra.Unitary.u N)) :
    LieSubalgebra.lieSpan ℝ (LieAlgebra.Unitary.u N) ((unitaryAd U) '' S) =
      (LieSubalgebra.lieSpan ℝ (LieAlgebra.Unitary.u N) S).map (unitaryAd U).toLieHom := by
  refine le_antisymm (lieSpan_image_le_map (unitaryAd U) S) fun y hy ↦ ?_
  rw [LieSubalgebra.mem_map] at hy; rcases hy with ⟨x, hx, rfl⟩
  have hinv_img : (unitaryAd U⁻¹) '' ((unitaryAd U) '' S) = S := by
    ext z; simp only [Set.mem_image]
    refine ⟨?_, fun hz ↦ ⟨unitaryAd U z, ⟨z, hz, rfl⟩, ?_⟩⟩
    · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩; rwa [← unitaryAd_symm, (unitaryAd U).symm_apply_apply s]
    · rw [← unitaryAd_symm]; exact (unitaryAd U).symm_apply_apply z
  have hrev := lieSpan_image_le_map (unitaryAd U⁻¹) ((unitaryAd U) '' S)
  rw [hinv_img] at hrev
  have hx' := hrev hx; rw [LieSubalgebra.mem_map] at hx'; rcases hx' with ⟨z, hz, hzx⟩
  have hyz : unitaryAd U x = z := by
    rw [← hzx, LieEquiv.coe_toLieHom]; exact (unitaryAd U).apply_symm_apply z
  rwa [LieEquiv.coe_toLieHom, hyz]

/-- Every subset $S \subseteq \mathfrak{u}(N)$ generates a real Lie subalgebra contained in
$\mathfrak{u}(N)$. -/
theorem lieSpan_le_u {S : Set (Matrix N N ℂ)} (hS : S ⊆ (LieAlgebra.Unitary.u N : Set _)) :
    LieSubalgebra.lieSpan ℝ (Matrix N N ℂ) S ≤ LieAlgebra.Unitary.u N :=
  LieSubalgebra.lieSpan_le.mpr hS

/-- Equivariance of matrix Lie closure under unitary conjugation:
$\mathrm{Lie}(U S U^*) = U \, \mathrm{Lie}(S) \, U^*$ for every subset $S \subseteq
M_N(\mathbb{C})$ (in particular for $S \subseteq \mathfrak{u}(N)$, where `lieSpan_le_u` places
the closure inside $\mathfrak{u}(N)$), proved via the two-inclusion minimality argument on `U` and
`U⁻¹`. -/
theorem lieClosure_unitaryConj (U : Matrix.unitaryGroup N ℂ) {S : Set (Matrix N N ℂ)} :
    (LieSubalgebra.lieSpan ℝ (Matrix N N ℂ) (unitaryConjSet U S) : Set (Matrix N N ℂ)) =
      unitaryConjSet U (LieSubalgebra.lieSpan ℝ (Matrix N N ℂ) S : Set (Matrix N N ℂ)) := by
  have hfwd : LieSubalgebra.lieSpan ℝ (Matrix N N ℂ) (unitaryConjSet U S) ≤
      (LieSubalgebra.lieSpan ℝ (Matrix N N ℂ) S).map (unitaryAdMatrix U).toLieHom := by
    simpa [unitaryConjSet_def] using lieSpan_image_le_map (unitaryAdMatrix U) S
  have hbwd : LieSubalgebra.lieSpan ℝ (Matrix N N ℂ) S ≤
      (LieSubalgebra.lieSpan ℝ (Matrix N N ℂ) (unitaryConjSet U S)).map
        (unitaryAdMatrix U⁻¹).toLieHom := by
    have h1 := lieSpan_image_le_map (unitaryAdMatrix U⁻¹) (unitaryConjSet U S)
    have himg : (unitaryAdMatrix U⁻¹) '' unitaryConjSet U S = S := by
      simpa [unitaryConjSet_def] using unitaryConjSet_inv_unitaryConjSet U S
    rwa [himg] at h1
  ext Y; simp only [SetLike.mem_coe, unitaryConjSet_def, Set.mem_image]
  refine ⟨fun hY ↦ ?_, ?_⟩
  · have hY' := hfwd hY; rw [LieSubalgebra.mem_map] at hY'
    rcases hY' with ⟨X, hX, rfl⟩; exact ⟨X, hX, rfl⟩
  · rintro ⟨X, hX, rfl⟩
    have hX' := hbwd hX; rw [LieSubalgebra.mem_map] at hX'; rcases hX' with ⟨Z, hZ, hZX⟩
    have hYZ : unitaryConj U X = Z := by
      rw [← hZX, LieEquiv.coe_toLieHom]; exact (unitaryAdMatrix U).apply_symm_apply Z
    rwa [hYZ]

/-- Explicit Lie algebra isomorphism $\mathrm{Lie}(S) \simeq_{\mathrm{Lie},\mathbb{R}}
\mathrm{Lie}(\overline{S})$ induced by unitary conjugation when $\overline{S} = U S U^*$. -/
def unitaryLieSpanEquiv (U : Matrix.unitaryGroup N ℂ)
    {S Sbar : Set (Matrix N N ℂ)} (hEq : Sbar = unitaryConjSet U S) :
    LieSubalgebra.lieSpan ℝ (Matrix N N ℂ) S ≃ₗ⁅ℝ⁆
      LieSubalgebra.lieSpan ℝ (Matrix N N ℂ) Sbar where
  toFun X := ⟨unitaryConj U X.1, by
    have hmem : unitaryConj U X.1 ∈
        (LieSubalgebra.lieSpan ℝ (Matrix N N ℂ) S).map (unitaryAdMatrix U).toLieHom := by
      rw [LieSubalgebra.mem_map]; exact ⟨X.1, X.2, rfl⟩
    have hset : (⇑(unitaryAdMatrix U) '' S) = Sbar := by rw [hEq, unitaryConjSet_def]; rfl
    rwa [LieSubalgebra.map_lieSpan, LieEquiv.coe_toLieHom, hset] at hmem⟩
  invFun Y := ⟨unitaryConj U⁻¹ Y.1, by
    have hmem : unitaryConj U⁻¹ Y.1 ∈
        (LieSubalgebra.lieSpan ℝ (Matrix N N ℂ) Sbar).map (unitaryAdMatrix U⁻¹).toLieHom := by
      rw [LieSubalgebra.mem_map]; exact ⟨Y.1, Y.2, rfl⟩
    have hset : (⇑(unitaryAdMatrix U⁻¹) '' Sbar) = S :=
      hEq ▸ unitaryConjSet_inv_unitaryConjSet U S
    rwa [LieSubalgebra.map_lieSpan, LieEquiv.coe_toLieHom, hset] at hmem⟩
  left_inv X := Subtype.ext <| (unitaryAdMatrix U).left_inv X.1
  right_inv Y := Subtype.ext <| (unitaryAdMatrix U).right_inv Y.1
  map_add' X₁ X₂ := Subtype.ext <| (unitaryAdMatrix U).map_add X₁.1 X₂.1
  map_smul' r X := Subtype.ext <| (unitaryAdMatrix U).map_smul r X.1
  map_lie' {X₁ X₂} := Subtype.ext <| (unitaryAdMatrix U).map_lie (x := X₁.1) (y := X₂.1)

/-- Underlying matrix evaluation of `unitaryLieSpanEquiv`: it acts by `unitaryConj U`. -/
@[simp]
theorem coe_unitaryLieSpanEquiv_apply (U : Matrix.unitaryGroup N ℂ)
    {S Sbar : Set (Matrix N N ℂ)} (hEq : Sbar = unitaryConjSet U S)
    (X : LieSubalgebra.lieSpan ℝ (Matrix N N ℂ) S) :
    (unitaryLieSpanEquiv U hEq X : Matrix N N ℂ) = unitaryConj U (X : Matrix N N ℂ) := by rfl

/-- Inverse evaluation of `unitaryLieSpanEquiv`: it acts by `unitaryConj U⁻¹`. -/
@[simp]
theorem coe_unitaryLieSpanEquiv_symm_apply (U : Matrix.unitaryGroup N ℂ)
    {S Sbar : Set (Matrix N N ℂ)} (hEq : Sbar = unitaryConjSet U S)
    (Y : LieSubalgebra.lieSpan ℝ (Matrix N N ℂ) Sbar) :
    ((unitaryLieSpanEquiv U hEq).symm Y : Matrix N N ℂ) = unitaryConj U⁻¹ (Y : Matrix N N ℂ) := by
  rfl

end LieClosureEquivariance

/-! ### 3. Cartan Subalgebras, Cartan Decompositions, and KAK Decompositions -/

section CartanAndKAK

/-- Diagonalizable Cartan subalgebra of a Lie algebra `L` over a field `K`: an abelian,
self-centralizing Lie subalgebra `h` whose adjoint operators `ad_y` are diagonalizable on `L`. -/
structure IsDiagCartanSubalgebra {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    (h : LieSubalgebra K L) : Prop where
  /-- `h` is a commutative Lie subalgebra: `[H₁, H₂] = 0` for all `H₁, H₂ ∈ h`. -/
  abelian : IsLieAbelian h
  /-- `h` is self-centralizing: if `[H, X] = 0` for all `H ∈ h`, then `X ∈ h`. -/
  selfCentralizing : ∀ x : L, (∀ y ∈ h, ⁅y, x⁆ = 0) → x ∈ h
  /-- Every `H ∈ h` acts diagonalizably on `L` via `LieAlgebra.ad K L H`. -/
  ad_diagonalizable : ∀ y ∈ h, (LieAlgebra.ad K L y).IsDiagonalizable

/-- Every element of an `IsDiagCartanSubalgebra` acts semisimply via the adjoint representation. -/
theorem IsDiagCartanSubalgebra.ad_isSemisimple {K L : Type*} [Field K] [LieRing L]
    [LieAlgebra K L] {h : LieSubalgebra K L} (hc : IsDiagCartanSubalgebra h)
    {y : L} (hy : y ∈ h) : (LieAlgebra.ad K L y).IsSemisimple :=
  (hc.ad_diagonalizable y hy).isSemisimple

/-- Bridge from `IsDiagCartanSubalgebra` to `LieSubalgebra.IsCartanSubalgebra`: diagonalizability
of `ad_y` forces `ker(ad_y ^ 2) = ker(ad_y)`, so every normalizing element centralizes `h`. -/
theorem IsDiagCartanSubalgebra.isCartanSubalgebra {K L : Type*} [Field K] [LieRing L]
    [LieAlgebra K L] {h : LieSubalgebra K L} (hc : IsDiagCartanSubalgebra h) :
    h.IsCartanSubalgebra := by
  have hab : IsLieAbelian h := hc.abelian
  refine ⟨inferInstance, le_antisymm (fun x hx ↦ hc.selfCentralizing x fun y hy ↦ ?_)
    h.le_normalizer⟩
  have hxy_mem : ⁅y, x⁆ ∈ h := by
    rw [(lie_skew y x).symm]; exact h.neg_mem ((h.mem_normalizer_iff x).mp hx y hy)
  have hsq_zero : ((LieAlgebra.ad K L y) ^ 2) x = 0 := by
    rw [sq, mul_apply_eq_comp, LieAlgebra.ad_apply, LieAlgebra.ad_apply]
    exact congrArg Subtype.val (hab.trivial (⟨y, hy⟩ : h) (⟨⁅y, x⁆, hxy_mem⟩ : h))
  set φ : Module.End K L := LieAlgebra.ad K L y
  let W : Submodule K L := LinearMap.ker (φ ^ 2)
  have hW_inv : ∀ z ∈ W, φ z ∈ W := fun z hz ↦ by
    have hz' : φ (φ z) = 0 := by simpa [W, sq, mul_apply_eq_comp] using hz
    change (φ ^ 2) (φ z) = 0; rw [sq, mul_apply_eq_comp, hz', map_zero]
  let ψ : Module.End K W := φ.restrict hW_inv
  have hW_zero : (⨆ μ : K, ψ.eigenspace μ) ≤ LinearMap.ker ψ := iSup_le fun μ w hw ↦ by
    have hw_eig : ψ w = μ • w := Module.End.mem_eigenspace_iff.mp hw
    by_cases hμ : μ = 0
    · rw [LinearMap.mem_ker, hw_eig, hμ, zero_smul]
    · have hw2 : (μ * μ) • (w : L) = 0 := by
        have h1 : φ (φ w) = 0 := by simpa [W, sq, mul_apply_eq_comp] using w.2
        have h2 : φ w = μ • (w : L) := congrArg Subtype.val hw_eig
        rwa [h2, map_smul, h2, smul_smul] at h1
      have hw_sub : w = 0 := Subtype.ext ((smul_eq_zero.mp hw2).resolve_left (mul_ne_zero hμ hμ))
      rw [hw_sub]; exact LinearMap.mem_ker.mpr (map_zero ψ)
  have hx_top : (⟨x, LinearMap.mem_ker.mpr hsq_zero⟩ : W) ∈ ⨆ μ : K, ψ.eigenspace μ := by
    rw [Module.End.isDiagonalizable_iff.mp ((hc.ad_diagonalizable y hy).restrict hW_inv)]
    exact Submodule.mem_top
  exact congrArg Subtype.val (LinearMap.mem_ker.mp (hW_zero hx_top))

/-- Diagonalizable Cartan subalgebras transport across Lie algebra isomorphisms. -/
theorem IsDiagCartanSubalgebra.map {K L L' : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [LieRing L'] [LieAlgebra K L'] {h : LieSubalgebra K L} (hc : IsDiagCartanSubalgebra h)
    (e : L ≃ₗ⁅K⁆ L') : IsDiagCartanSubalgebra (h.map e.toLieHom) := by
  have hab : IsLieAbelian h := hc.abelian
  refine ⟨(lie_abelian_iff_equiv_lie_abelian (e.lieSubalgebraMap h)).mp hab, ?_, ?_⟩
  · intro x' hx'
    rw [LieSubalgebra.mem_map]
    refine ⟨e.symm x', hc.selfCentralizing (e.symm x') fun y hy ↦ ?_, e.apply_symm_apply x'⟩
    apply e.injective; change e ⁅y, e.symm x'⁆ = e 0
    rw [map_zero, e.map_lie, e.apply_symm_apply]
    exact hx' (e y) (by rw [LieSubalgebra.mem_map]; exact ⟨y, hy, rfl⟩)
  · rintro _ ⟨y, hy, rfl⟩; change (LieAlgebra.ad K L' (e y)).IsDiagonalizable
    have hconj : LieAlgebra.ad K L' (e y) = e.toLinearEquiv.conj (LieAlgebra.ad K L y) := by
      ext z; simp
    rw [hconj, LinearEquiv.isDiagonalizable_conj_iff]; exact hc.ad_diagonalizable y hy

/-- Cartan decomposition $\mathfrak{g} = \mathfrak{k} \oplus \mathfrak{p}$ induced by an involutive
Lie algebra automorphism $\theta : \mathfrak{g} \simeq_{\mathrm{Lie}} \mathfrak{g}$, reusing
`LieEquiv.IsInvolutive` and `LieAlgebra.IsSymmetricDecomposition`. -/
structure IsCartanDecomposition {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (k : LieSubalgebra R L) (p : Submodule R L) (θ : L ≃ₗ⁅R⁆ L) : Prop where
  /-- `θ` is an involutive Lie algebra automorphism: `θ (θ x) = x`. -/
  isInvolutive : θ.IsInvolutive
  /-- `k` is the `+1`-eigenspace `{X | θ X = X}`. -/
  fixed_eq : θ.toLieHom.fixedSubalgebra = k
  /-- `p` is the `-1`-eigenspace `{X | θ X = -X}`. -/
  antiFixed_eq : θ.antiFixedSubmodule = p
  /-- `(k, p)` forms a symmetric decomposition `L = k ⊕ p` with `[k, p] ⊆ p` and `[p, p] ⊆ k`. -/
  isSymmetric : LieAlgebra.IsSymmetricDecomposition k p

/-- Whenever `2` is a unit in `R`, every involutive Lie algebra automorphism `θ` induces a
canonical Cartan decomposition `(θ.toLieHom.fixedSubalgebra, θ.antiFixedSubmodule, θ)`. -/
theorem isCartanDecomposition_of_isInvolutive {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] {θ : L ≃ₗ⁅R⁆ L} (hθ : θ.IsInvolutive) (h2 : IsUnit (2 : R)) :
    IsCartanDecomposition θ.toLieHom.fixedSubalgebra θ.antiFixedSubmodule θ :=
  ⟨hθ, rfl, rfl, hθ.isSymmetricDecomposition h2⟩

/-- Cartan decompositions transport across Lie algebra isomorphisms. -/
theorem IsCartanDecomposition.map {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [LieRing M] [LieAlgebra R M] {k : LieSubalgebra R L} {p : Submodule R L} {θ : L ≃ₗ⁅R⁆ L}
    (h : IsCartanDecomposition k p θ) (e : L ≃ₗ⁅R⁆ M) :
    IsCartanDecomposition (k.map e.toLieHom) (p.map e.toLinearMap)
      (e.symm.trans (θ.trans e)) := by
  refine ⟨fun y ↦ by simp only [LieEquiv.trans_apply]; rw [e.symm_apply_apply,
    h.isInvolutive (e.symm y), e.apply_symm_apply], ?_, ?_, h.isSymmetric.map e⟩
  · ext y
    rw [LieHom.mem_fixedSubalgebra, LieEquiv.coe_toLieHom, LieEquiv.trans_apply,
      LieEquiv.trans_apply, ← h.fixed_eq, LieSubalgebra.mem_map]
    refine ⟨fun hy ↦ ⟨e.symm y, ?_, e.apply_symm_apply y⟩, ?_⟩
    · rw [LieHom.mem_fixedSubalgebra, LieEquiv.coe_toLieHom]
      exact e.injective (hy.trans (e.apply_symm_apply y).symm)
    · rintro ⟨x, hx, rfl⟩
      have hx' : θ x = x := LieHom.mem_fixedSubalgebra.mp hx
      rw [LieEquiv.coe_toLieHom, e.symm_apply_apply, hx']
  · ext y
    rw [LieEquiv.mem_antiFixedSubmodule_iff, LieEquiv.trans_apply, LieEquiv.trans_apply,
      ← h.antiFixed_eq, Submodule.mem_map]
    refine ⟨fun hy ↦ ⟨e.symm y, ?_, e.apply_symm_apply y⟩, ?_⟩
    · rw [LieEquiv.mem_antiFixedSubmodule_iff]; apply e.injective
      change e (θ (e.symm y)) = e (-e.symm y); rwa [map_neg, e.apply_symm_apply]
    · rintro ⟨x, hx, rfl⟩; change e (θ (e.symm (e x))) = -e x
      rw [e.symm_apply_apply, LieEquiv.mem_antiFixedSubmodule_iff.mp hx, map_neg]

/-- A Lie subalgebra $\mathfrak{a} \subseteq \mathfrak{g}$ is a maximal abelian subspace inside
$\mathfrak{p}$ if $\mathfrak{a}$ is abelian, $\mathfrak{a} \subseteq \mathfrak{p}$, and every
abelian Lie subalgebra $\mathfrak{b} \subseteq \mathfrak{p}$ containing $\mathfrak{a}$ equals
$\mathfrak{a}$. -/
def IsMaximalAbelianIn {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (a : LieSubalgebra R L) (p : Submodule R L) : Prop :=
  IsLieAbelian a ∧ (a : Set L) ⊆ (p : Set L) ∧
    ∀ b : LieSubalgebra R L, IsLieAbelian b → (b : Set L) ⊆ (p : Set L) → a ≤ b → b = a

/-- Defining equivalence for `IsMaximalAbelianIn`. -/
@[simp]
theorem isMaximalAbelianIn_iff {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (a : LieSubalgebra R L) (p : Submodule R L) :
    IsMaximalAbelianIn a p ↔
      IsLieAbelian a ∧ (a : Set L) ⊆ (p : Set L) ∧
        ∀ b : LieSubalgebra R L, IsLieAbelian b → (b : Set L) ⊆ (p : Set L) → a ≤ b → b = a := by
  rfl

/-- Maximal abelian subspaces inside `p` transport across Lie algebra isomorphisms. -/
theorem IsMaximalAbelianIn.map {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [LieRing M] [LieAlgebra R M] {a : LieSubalgebra R L} {p : Submodule R L}
    (ha : IsMaximalAbelianIn a p) (e : L ≃ₗ⁅R⁆ M) :
    IsMaximalAbelianIn (a.map e.toLieHom) (p.map e.toLinearMap) := by
  rcases ha with ⟨hab, hsub, hmax⟩
  refine ⟨(lie_abelian_iff_equiv_lie_abelian (e.lieSubalgebraMap a)).mp hab,
    by rintro _ ⟨x, hx, rfl⟩; exact ⟨x, hsub hx, rfl⟩, fun b hb hbp hab' ↦ ?_⟩
  have hb_symm_sub : ((b.map e.symm.toLieHom) : Set L) ⊆ (p : Set L) := by
    rintro _ ⟨y, hy, rfl⟩; obtain ⟨x, hx, hxy⟩ := hbp hy
    have hxe : e.symm y = x := by rw [← hxy]; exact e.symm_apply_apply x
    change e.symm y ∈ p; rwa [hxe]
  have ha_le : a ≤ b.map e.symm.toLieHom := fun x hx ↦ by
    rw [LieSubalgebra.mem_map]
    exact ⟨e x, hab' (by rw [LieSubalgebra.mem_map]; exact ⟨x, hx, rfl⟩), e.symm_apply_apply x⟩
  have hEq := hmax (b.map e.symm.toLieHom)
    ((lie_abelian_iff_equiv_lie_abelian (e.symm.lieSubalgebraMap b)).mp hb) hb_symm_sub ha_le
  ext y; refine ⟨fun hy ↦ ?_, fun hy ↦ hab' hy⟩
  have hmem : e.symm y ∈ b.map e.symm.toLieHom := by rw [LieSubalgebra.mem_map]; exact ⟨y, hy, rfl⟩
  rw [hEq] at hmem; rw [LieSubalgebra.mem_map]; exact ⟨e.symm y, hmem, e.apply_symm_apply y⟩

/-- Matrix exponential image $\exp(S) = \{\exp(X) \mid X \in S\}$ of a set of $N \times N$ complex
matrices. -/
noncomputable def matExpImage {N : Type*} [Fintype N] [DecidableEq N]
    (S : Set (Matrix N N ℂ)) : Set (Matrix N N ℂ) := NormedSpace.exp '' S

/-- Defining formula for `matExpImage`. -/
theorem matExpImage_def {N : Type*} [Fintype N] [DecidableEq N] (S : Set (Matrix N N ℂ)) :
    matExpImage S = NormedSpace.exp '' S := by rfl

/-- Membership characterization for `matExpImage`. -/
@[simp]
theorem mem_matExpImage_iff {N : Type*} [Fintype N] [DecidableEq N]
    (S : Set (Matrix N N ℂ)) (M : Matrix N N ℂ) :
    M ∈ matExpImage S ↔ ∃ X ∈ S, NormedSpace.exp X = M := by rfl

/-- Unitary conjugation commutes with the matrix exponential. -/
theorem exp_unitaryConj {N : Type*} [Fintype N] [DecidableEq N]
    (U : Matrix.unitaryGroup N ℂ) (X : Matrix N N ℂ) :
    NormedSpace.exp (unitaryConj U X) = unitaryConj U (NormedSpace.exp X) := by
  let u : (Matrix N N ℂ)ˣ :=
    ⟨(U : Matrix N N ℂ), (U : Matrix N N ℂ)ᴴ, unitary_mul_conjTranspose U,
      unitary_conjTranspose_mul U⟩
  simpa [u, unitaryConj_def] using Matrix.exp_units_conj u X

/-- Setwise unitary conjugation commutes with `matExpImage`: $\exp(U S U^*) = U \exp(S) U^*$. -/
theorem matExpImage_unitaryConj {N : Type*} [Fintype N] [DecidableEq N]
    (U : Matrix.unitaryGroup N ℂ) (S : Set (Matrix N N ℂ)) :
    matExpImage (unitaryConjSet U S) = unitaryConjSet U (matExpImage S) := by
  ext M; simp only [matExpImage_def, unitaryConjSet_def, Set.mem_image]
  exact ⟨by rintro ⟨_, ⟨X, hX, rfl⟩, rfl⟩; exact ⟨_, ⟨X, hX, rfl⟩, (exp_unitaryConj U X).symm⟩,
         by rintro ⟨_, ⟨X, hX, rfl⟩, rfl⟩; exact ⟨_, ⟨X, hX, rfl⟩, exp_unitaryConj U X⟩⟩

/-- Matrix-level KAK decomposition $\exp(\mathfrak{g}) = K A K$ for a real matrix Lie subalgebra
$\mathfrak{g} \le \mathfrak{gl}_N(\mathbb{C})$ with Lie subalgebras $\mathfrak{k}, \mathfrak{a}
\le \mathfrak{g}$, where $K = \exp(\mathfrak{k})$ and $A = \exp(\mathfrak{a})$. -/
def IsKAKDecomposition {N : Type*} [Fintype N] [DecidableEq N]
    (g : LieSubalgebra ℝ (Matrix N N ℂ)) (k a : LieSubalgebra ℝ g) : Prop :=
  matExpImage (g : Set (Matrix N N ℂ)) =
    matExpImage (Subtype.val '' (k : Set g)) *
      matExpImage (Subtype.val '' (a : Set g)) *
      matExpImage (Subtype.val '' (k : Set g))

/-- Defining equivalence for `IsKAKDecomposition`. -/
@[simp]
theorem isKAKDecomposition_iff {N : Type*} [Fintype N] [DecidableEq N]
    (g : LieSubalgebra ℝ (Matrix N N ℂ)) (k a : LieSubalgebra ℝ g) :
    IsKAKDecomposition g k a ↔
      matExpImage (g : Set (Matrix N N ℂ)) =
        matExpImage (Subtype.val '' (k : Set g)) *
          matExpImage (Subtype.val '' (a : Set g)) *
          matExpImage (Subtype.val '' (k : Set g)) := by rfl

end CartanAndKAK

/-! ### 4. Skew-Hermitian Pauli Generators and Equivariance of Cartan and KAK Structures -/

section EquivarianceMainResults

/-- Skew-Hermitian $n$-qubit Pauli generator set $\{ i P_{x,z} \mid (x, z) \in R \} \subseteq
\mathfrak{u}(2^n)$ associated with a finite set `R` of Pauli bitstring pairs. -/
noncomputable def skewPauliGenerators {n : ℕ} (R : Finset ((Fin n → Bool) × (Fin n → Bool))) :
    Set (Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :=
  (fun p : (Fin n → Bool) × (Fin n → Bool) ↦
    Complex.I • QuantumInformation.pauliNMat 0 p.1 p.2) '' (R : Set _)

/-- Defining formula for `skewPauliGenerators`. -/
theorem skewPauliGenerators_def {n : ℕ} (R : Finset ((Fin n → Bool) × (Fin n → Bool))) :
    skewPauliGenerators R =
      (fun p : (Fin n → Bool) × (Fin n → Bool) ↦
        Complex.I • QuantumInformation.pauliNMat 0 p.1 p.2) '' (R : Set _) := by rfl

/-- Membership characterization for `skewPauliGenerators`. -/
@[simp]
theorem mem_skewPauliGenerators_iff {n : ℕ} (R : Finset ((Fin n → Bool) × (Fin n → Bool)))
    (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    M ∈ skewPauliGenerators R ↔
      ∃ p ∈ R, Complex.I • QuantumInformation.pauliNMat 0 p.1 p.2 = M := by
  rw [skewPauliGenerators_def, Set.mem_image]; simp only [Finset.mem_coe]

/-- Every element of `skewPauliGenerators R` is skew-Hermitian and belongs to
`LieAlgebra.Unitary.u (Fin n → Bool)`. -/
theorem skewPauliGenerators_subset_u {n : ℕ}
    (R : Finset ((Fin n → Bool) × (Fin n → Bool))) :
    skewPauliGenerators R ⊆ (LieAlgebra.Unitary.u (Fin n → Bool) : Set _) := by
  intro M hM; obtain ⟨p, _, rfl⟩ := (mem_skewPauliGenerators_iff R M).mp hM
  exact QuantumInformation.I_smul_pauliNMat_mem_u p.1 p.2

/-- Dynamical Lie algebra $\mathrm{Lie}(R_h^G(v)) \le \mathfrak{u}(2^n)$ generated by the
skew-Hermitian Pauli operators supporting the local $h$-hop Hamiltonian around `v`. -/
noncomputable def rootLieAlgebra {V : Type*} (G : SimpleGraph V) (h : ℕ) (v : V)
    (hf : (hopBall G h v).Finite) (n : ℕ) :
    LieSubalgebra ℝ (Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :=
  LieSubalgebra.lieSpan ℝ (Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (skewPauliGenerators (localRootSetAt G h v hf n))

/-- Defining formula for `rootLieAlgebra`. -/
theorem rootLieAlgebra_def {V : Type*} (G : SimpleGraph V) (h : ℕ) (v : V)
    (hf : (hopBall G h v).Finite) (n : ℕ) :
    rootLieAlgebra G h v hf n =
      LieSubalgebra.lieSpan ℝ (Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
        (skewPauliGenerators (localRootSetAt G h v hf n)) := by rfl

/-- Every local root-set Lie algebra `rootLieAlgebra G h v hf n` lies in $\mathfrak{u}(2^n)$. -/
theorem rootLieAlgebra_le_u {V : Type*} (G : SimpleGraph V) (h : ℕ) (v : V)
    (hf : (hopBall G h v).Finite) (n : ℕ) :
    rootLieAlgebra G h v hf n ≤ LieAlgebra.Unitary.u (Fin n → Bool) := by
  rw [rootLieAlgebra_def]
  exact lieSpan_le_u (skewPauliGenerators_subset_u (localRootSetAt G h v hf n))

private theorem coe_image_map_unitaryLieSpanEquiv {N : Type*} [Fintype N] [DecidableEq N]
    (U : Matrix.unitaryGroup N ℂ) {S Sbar : Set (Matrix N N ℂ)}
    (hEq : Sbar = unitaryConjSet U S)
    (k : LieSubalgebra ℝ (LieSubalgebra.lieSpan ℝ (Matrix N N ℂ) S)) :
    (Subtype.val '' ((k.map (unitaryLieSpanEquiv U hEq).toLieHom) :
        Set (LieSubalgebra.lieSpan ℝ (Matrix N N ℂ) Sbar))) =
      unitaryConjSet U
        (Subtype.val '' (k : Set (LieSubalgebra.lieSpan ℝ (Matrix N N ℂ) S))) := by
  ext M; simp only [Set.mem_image, SetLike.mem_coe, LieSubalgebra.mem_map, unitaryConjSet_def]
  exact ⟨by rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x.1, ⟨x, hx, rfl⟩, rfl⟩,
    by rintro ⟨A, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨unitaryLieSpanEquiv U hEq x, ⟨x, hx, rfl⟩, rfl⟩⟩

private theorem coe_image_submodule_map_unitaryLieSpanEquiv {N : Type*} [Fintype N]
    [DecidableEq N] (U : Matrix.unitaryGroup N ℂ) {S Sbar : Set (Matrix N N ℂ)}
    (hEq : Sbar = unitaryConjSet U S)
    (p : Submodule ℝ (LieSubalgebra.lieSpan ℝ (Matrix N N ℂ) S)) :
    (Subtype.val '' ((p.map (unitaryLieSpanEquiv U hEq).toLinearMap) :
        Set (LieSubalgebra.lieSpan ℝ (Matrix N N ℂ) Sbar))) =
      unitaryConjSet U
        (Subtype.val '' (p : Set (LieSubalgebra.lieSpan ℝ (Matrix N N ℂ) S))) := by
  ext M; simp only [Set.mem_image, SetLike.mem_coe, Submodule.mem_map, unitaryConjSet_def]
  exact ⟨by rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x.1, ⟨x, hx, rfl⟩, rfl⟩,
    by rintro ⟨A, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨unitaryLieSpanEquiv U hEq x, ⟨x, hx, rfl⟩, rfl⟩⟩

/-- Equivariance of Lie closure, Cartan decompositions, maximal abelian subspaces, and KAK
factorizations under arbitrary unitary conjugation $\overline{S} = U S U^*$ of generator sets
$S \subseteq M_N(\mathbb{C})$. -/
theorem cartan_and_kak_equivariance_of_unitaryConj {N : Type*} [Fintype N] [DecidableEq N]
    (U : Matrix.unitaryGroup N ℂ) {S Sbar : Set (Matrix N N ℂ)}
    (hEq : Sbar = unitaryConjSet U S) :
    let g := LieSubalgebra.lieSpan ℝ (Matrix N N ℂ) S
    let gbar := LieSubalgebra.lieSpan ℝ (Matrix N N ℂ) Sbar
    let e : g ≃ₗ⁅ℝ⁆ gbar := unitaryLieSpanEquiv U hEq
    ((gbar : Set (Matrix N N ℂ)) = unitaryConjSet U (g : Set (Matrix N N ℂ))) ∧
    (∀ (k : LieSubalgebra ℝ g) (p : Submodule ℝ g) (θ : g ≃ₗ⁅ℝ⁆ g),
      IsCartanDecomposition k p θ →
      IsCartanDecomposition (k.map e.toLieHom) (p.map e.toLinearMap)
        (e.symm.trans (θ.trans e)) ∧
      (Subtype.val '' ((k.map e.toLieHom) : Set gbar)) =
        unitaryConjSet U (Subtype.val '' (k : Set g)) ∧
      (Subtype.val '' ((p.map e.toLinearMap) : Set gbar)) =
        unitaryConjSet U (Subtype.val '' (p : Set g))) ∧
    (∀ (k a : LieSubalgebra ℝ g) (p : Submodule ℝ g),
      IsMaximalAbelianIn a p → IsKAKDecomposition g k a →
      IsMaximalAbelianIn (a.map e.toLieHom) (p.map e.toLinearMap) ∧
      matExpImage (Subtype.val '' ((k.map e.toLieHom) : Set gbar)) =
        unitaryConjSet U (matExpImage (Subtype.val '' (k : Set g))) ∧
      matExpImage (Subtype.val '' ((a.map e.toLieHom) : Set gbar)) =
        unitaryConjSet U (matExpImage (Subtype.val '' (a : Set g))) ∧
      IsKAKDecomposition gbar (k.map e.toLieHom) (a.map e.toLieHom) ∧
      matExpImage (gbar : Set (Matrix N N ℂ)) =
        unitaryConjSet U (matExpImage (Subtype.val '' (k : Set g))) *
          unitaryConjSet U (matExpImage (Subtype.val '' (a : Set g))) *
          unitaryConjSet U (matExpImage (Subtype.val '' (k : Set g)))) := by
  dsimp only
  set g := LieSubalgebra.lieSpan ℝ (Matrix N N ℂ) S
  set gbar := LieSubalgebra.lieSpan ℝ (Matrix N N ℂ) Sbar
  set e : g ≃ₗ⁅ℝ⁆ gbar := unitaryLieSpanEquiv U hEq
  have hclosure : (gbar : Set (Matrix N N ℂ)) = unitaryConjSet U (g : Set (Matrix N N ℂ)) := by
    change (LieSubalgebra.lieSpan ℝ (Matrix N N ℂ) Sbar : Set (Matrix N N ℂ)) = _
    rw [hEq]; exact lieClosure_unitaryConj U
  refine ⟨hclosure, fun k p θ hC ↦ ⟨hC.map e, coe_image_map_unitaryLieSpanEquiv U hEq k,
    coe_image_submodule_map_unitaryLieSpanEquiv U hEq p⟩, fun k a p hMax hKAK ↦ ?_⟩
  have hk_exp : matExpImage (Subtype.val '' ((k.map e.toLieHom) : Set gbar)) =
      unitaryConjSet U (matExpImage (Subtype.val '' (k : Set g))) := by
    rw [coe_image_map_unitaryLieSpanEquiv U hEq k, matExpImage_unitaryConj]
  have ha_exp : matExpImage (Subtype.val '' ((a.map e.toLieHom) : Set gbar)) =
      unitaryConjSet U (matExpImage (Subtype.val '' (a : Set g))) := by
    rw [coe_image_map_unitaryLieSpanEquiv U hEq a, matExpImage_unitaryConj]
  have hprod : matExpImage (gbar : Set (Matrix N N ℂ)) =
      unitaryConjSet U (matExpImage (Subtype.val '' (k : Set g))) *
        unitaryConjSet U (matExpImage (Subtype.val '' (a : Set g))) *
        unitaryConjSet U (matExpImage (Subtype.val '' (k : Set g))) := by
    rw [hclosure, matExpImage_unitaryConj, (isKAKDecomposition_iff g k a).mp hKAK,
      unitaryConjSet_pointwise_mul, unitaryConjSet_pointwise_mul]
  exact ⟨hMax.map e, hk_exp, ha_exp, by rw [isKAKDecomposition_iff, hk_exp, ha_exp]; exact hprod,
    hprod⟩

/-- Lie algebra isomorphism $\mathfrak{g} \simeq_{\mathrm{Lie},\mathbb{R}} \overline{\mathfrak{g}}$
between local root-set dynamical Lie algebras induced by a permutation matrix $\overline{P} =
P_{\sigma}$ intertwining their Pauli root generator sets. -/
noncomputable def rootLieAlgebraEquiv {V Vbar : Type*}
    {G : SimpleGraph V} {Gbar : SimpleGraph Vbar} {h : ℕ} {v : V} {vbar : Vbar}
    {hf : (hopBall G h v).Finite} {hfbar : (hopBall Gbar h vbar).Finite} {n : ℕ}
    (σ : Equiv.Perm (Fin n → Bool))
    (hEq : skewPauliGenerators (localRootSetAt Gbar h vbar hfbar n) =
      unitaryConjSet (permMatrixUnitary σ)
        (skewPauliGenerators (localRootSetAt G h v hf n))) :
    rootLieAlgebra G h v hf n ≃ₗ⁅ℝ⁆ rootLieAlgebra Gbar h vbar hfbar n :=
  unitaryLieSpanEquiv (permMatrixUnitary σ) hEq

/-- Matrix action of `rootLieAlgebraEquiv`: conjugation by `permMatrixUnitary σ`. -/
@[simp]
theorem coe_rootLieAlgebraEquiv_apply {V Vbar : Type*}
    {G : SimpleGraph V} {Gbar : SimpleGraph Vbar} {h : ℕ} {v : V} {vbar : Vbar}
    {hf : (hopBall G h v).Finite} {hfbar : (hopBall Gbar h vbar).Finite} {n : ℕ}
    (σ : Equiv.Perm (Fin n → Bool))
    (hEq : skewPauliGenerators (localRootSetAt Gbar h vbar hfbar n) =
      unitaryConjSet (permMatrixUnitary σ)
        (skewPauliGenerators (localRootSetAt G h v hf n)))
    (X : rootLieAlgebra G h v hf n) :
    (rootLieAlgebraEquiv σ hEq X : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
      unitaryConj (permMatrixUnitary σ) (X : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by rfl

/-- Permutation equivariance of Cartan decompositions for local graph root-set Lie algebras. -/
theorem theorem_cartan_equivariance {V Vbar : Type*}
    (G : SimpleGraph V) (Gbar : SimpleGraph Vbar) (h : ℕ) (v : V) (vbar : Vbar)
    (hf : (hopBall G h v).Finite) (hfbar : (hopBall Gbar h vbar).Finite) (n : ℕ)
    (σ : Equiv.Perm (Fin n → Bool))
    (hEq : skewPauliGenerators (localRootSetAt Gbar h vbar hfbar n) =
      unitaryConjSet (permMatrixUnitary σ)
        (skewPauliGenerators (localRootSetAt G h v hf n)))
    (k : LieSubalgebra ℝ (rootLieAlgebra G h v hf n))
    (p : Submodule ℝ (rootLieAlgebra G h v hf n))
    (θ : rootLieAlgebra G h v hf n ≃ₗ⁅ℝ⁆ rootLieAlgebra G h v hf n)
    (hCartan : IsCartanDecomposition k p θ) :
    let e := rootLieAlgebraEquiv σ hEq
    ((rootLieAlgebra Gbar h vbar hfbar n : Set _) =
      unitaryConjSet (permMatrixUnitary σ) (rootLieAlgebra G h v hf n : Set _)) ∧
    IsCartanDecomposition (k.map e.toLieHom) (p.map e.toLinearMap)
      (e.symm.trans (θ.trans e)) ∧
    (Subtype.val '' ((k.map e.toLieHom) : Set (rootLieAlgebra Gbar h vbar hfbar n))) =
      unitaryConjSet (permMatrixUnitary σ)
        (Subtype.val '' (k : Set (rootLieAlgebra G h v hf n))) ∧
    (Subtype.val '' ((p.map e.toLinearMap) : Set (rootLieAlgebra Gbar h vbar hfbar n))) =
      unitaryConjSet (permMatrixUnitary σ)
        (Subtype.val '' (p : Set (rootLieAlgebra G h v hf n))) := by
  have hgen := cartan_and_kak_equivariance_of_unitaryConj (permMatrixUnitary σ) hEq
  exact ⟨hgen.1, hgen.2.1 k p θ hCartan⟩

/-- Permutation equivariance of maximal abelian subspaces and KAK factorizations for local graph
root-set Lie algebras. -/
theorem theorem_kak_equivariance {V Vbar : Type*}
    (G : SimpleGraph V) (Gbar : SimpleGraph Vbar) (h : ℕ) (v : V) (vbar : Vbar)
    (hf : (hopBall G h v).Finite) (hfbar : (hopBall Gbar h vbar).Finite) (n : ℕ)
    (σ : Equiv.Perm (Fin n → Bool))
    (hEq : skewPauliGenerators (localRootSetAt Gbar h vbar hfbar n) =
      unitaryConjSet (permMatrixUnitary σ)
        (skewPauliGenerators (localRootSetAt G h v hf n)))
    (k a : LieSubalgebra ℝ (rootLieAlgebra G h v hf n))
    (p : Submodule ℝ (rootLieAlgebra G h v hf n))
    (hMax : IsMaximalAbelianIn a p)
    (hKAK : IsKAKDecomposition (rootLieAlgebra G h v hf n) k a) :
    let e := rootLieAlgebraEquiv σ hEq
    IsMaximalAbelianIn (a.map e.toLieHom) (p.map e.toLinearMap) ∧
    matExpImage (Subtype.val '' ((k.map e.toLieHom) : Set (rootLieAlgebra Gbar h vbar hfbar n))) =
      unitaryConjSet (permMatrixUnitary σ)
        (matExpImage (Subtype.val '' (k : Set (rootLieAlgebra G h v hf n)))) ∧
    matExpImage (Subtype.val '' ((a.map e.toLieHom) : Set (rootLieAlgebra Gbar h vbar hfbar n))) =
      unitaryConjSet (permMatrixUnitary σ)
        (matExpImage (Subtype.val '' (a : Set (rootLieAlgebra G h v hf n)))) ∧
    IsKAKDecomposition (rootLieAlgebra Gbar h vbar hfbar n)
      (k.map e.toLieHom) (a.map e.toLieHom) ∧
    matExpImage (rootLieAlgebra Gbar h vbar hfbar n : Set _) =
      unitaryConjSet (permMatrixUnitary σ)
          (matExpImage (Subtype.val '' (k : Set (rootLieAlgebra G h v hf n)))) *
        unitaryConjSet (permMatrixUnitary σ)
          (matExpImage (Subtype.val '' (a : Set (rootLieAlgebra G h v hf n)))) *
        unitaryConjSet (permMatrixUnitary σ)
          (matExpImage (Subtype.val '' (k : Set (rootLieAlgebra G h v hf n)))) := by
  have hgen := cartan_and_kak_equivariance_of_unitaryConj (permMatrixUnitary σ) hEq
  exact hgen.2.2 k a p hMax hKAK

end EquivarianceMainResults

end Papers.arxiv_2609_14209
