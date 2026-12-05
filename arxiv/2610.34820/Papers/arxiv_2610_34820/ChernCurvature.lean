module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shanlin Guan, Yuqin Guo, "Constant Chern
   holomorphic sectional curvature on two-step solvmanifolds", arXiv:2610.34820,
   https://arxiv.org/abs/2610.34820. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Lie.ComplexSubalgebra
public import TauCeti.LinearAlgebra.BilinearForm.Complexification

/-!
# Hermitian Lie Algebras, `(1,0)` Complexification, and Intrinsic Chern Curvature

This module formalizes the intrinsic Hermitian Lie-algebraic foundations of Sections 1 and 2 of
`arXiv:2610.34820v1` (*Constant Chern holomorphic sectional curvature on two-step solvmanifolds*,
Shanlin Guan and Yuqin Guo):

1. **Hermitian Lie algebras and `(1,0)` complexification**: integrable complex structures and
   invariant inner products (`IsHermitianLieAlgebra`), complexified `(1,0)` and `(0,1)`
   subalgebras (`oneZeroSpace`, `zeroOneSpace`), real-to-`(1,0)` embeddings (`oneZeroVec`,
   `halfOneZeroVec`), complementary projections (`projOneZero`, `projZeroOne`), the complex-bilinear
   metric extension (`complexBilin`), and the Hermitian metric and squared norm (`hermitianMetric`,
   `normSqOneZero`).
2. **Intrinsic Lie-algebraic Chern connection, curvature, and polarization**: the torsion tensor
   (`lieTorsion`), defining axioms and uniqueness of the Lie-algebraic Chern connection
   (`IsLieChernConnection`, `lieChernConnection`, `existsUnique_isLieChernConnection`), its
   complexification and `(1,0)` restriction (`chernConnComplex`, `chernConnOneZero`), the
   Lie-algebraic and `(1,0)` Chern curvature operators and four-tensor (`lieChernCurvature`,
   `chernCurvComplex`, `chernCurvOp`, `chernCurv4`), the symmetrized curvature four-tensor
   (`symmChernCurv4`), Chern holomorphic sectional curvature (`chernHSC`, `HasConstChernHSC`,
   `HasConstantChernHSC`), and the Eq. (5) polarization equivalence
   (`hasConstChernHSC_iff_symmChernCurv4`).

## Main declarations

- `Papers.arxiv_2610_34820.IsHermitianLieAlgebra`, `oneZeroSpace`, `zeroOneSpace`,
  `oneZeroVec`, `halfOneZeroVec`, `projOneZero`, `projZeroOne`, `complexBilin`,
  `hermitianMetric`, `normSqOneZero`.
- `Papers.arxiv_2610_34820.lieTorsion`, `IsLieChernConnection`, `lieChernConnection`,
  `existsUnique_isLieChernConnection`, `chernConnComplex`, `chernConnOneZero`,
  `lieChernCurvature`, `chernCurvComplex`, `chernCurvOp`, `chernCurv4`, `symmChernCurv4`,
  `chernHSC`, `HasConstChernHSC`, `HasConstantChernHSC`,
  `hasConstChernHSC_iff_symmChernCurv4`.

## Source correspondence

- Sections 1 and 2 of `arXiv:2610.34820`:
  - Hermitian Lie algebra `(L, J, g)` and `(1,0)` complexification `g^{1,0}`:
    `IsHermitianLieAlgebra`, `oneZeroSpace`, `zeroOneSpace`, `oneZeroVec`, `halfOneZeroVec`,
    `projOneZero`, `projZeroOne`, `complexBilin`, `hermitianMetric`, `normSqOneZero`.
  - Intrinsic Chern connection, curvature `R`, and Chern holomorphic sectional curvature `H`:
    `IsLieChernConnection`, `lieChernConnection`, `existsUnique_isLieChernConnection`,
    `chernConnOneZero`, `lieChernCurvature`, `chernCurvOp`, `chernCurv4`, `chernHSC`,
    `HasConstChernHSC`, `HasConstantChernHSC`.
  - Symmetrized curvature `\widehat R` (Eq. (4)) and constant-HSC polarization (Eq. (5)):
    `symmChernCurv4`, `hasConstChernHSC_iff_symmChernCurv4`.

## Formalization Notes

None.
-/

public section

open scoped TensorProduct

namespace Papers.arxiv_2610_34820

/-! ### 1. Hermitian Lie Algebras and `(1,0)` Complexification -/

section HermitianComplexification

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- A Hermitian Lie algebra `(L, J, g)` consists of an integrable complex structure `J` on the real
Lie algebra `L` together with a symmetric, positive definite, `J`-invariant bilinear form `g`. -/
@[expose] def IsHermitianLieAlgebra (J : Module.End ℝ L) (g : LinearMap.BilinForm ℝ L) : Prop :=
  LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J ∧
    g.IsSymm ∧ g.toQuadraticMap.PosDef ∧ ∀ x y : L, g (J x) (J y) = g x y

theorem isHermitianLieAlgebra_def (J : Module.End ℝ L) (g : LinearMap.BilinForm ℝ L) :
    IsHermitianLieAlgebra J g =
      (LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J ∧
        g.IsSymm ∧ g.toQuadraticMap.PosDef ∧ ∀ x y : L, g (J x) (J y) = g x y) := rfl

@[grind =]
theorem isHermitianLieAlgebra_iff {J : Module.End ℝ L} {g : LinearMap.BilinForm ℝ L} :
    IsHermitianLieAlgebra J g ↔
      LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J ∧
        g.IsSymm ∧ g.toQuadraticMap.PosDef ∧ ∀ x y : L, g (J x) (J y) = g x y := Iff.rfl

namespace IsHermitianLieAlgebra

variable {J : Module.End ℝ L} {g : LinearMap.BilinForm ℝ L}

theorem isComplex (h : IsHermitianLieAlgebra J g) :
    LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J := h.1
theorem isSymm (h : IsHermitianLieAlgebra J g) : g.IsSymm := h.2.1
theorem posDef (h : IsHermitianLieAlgebra J g) : g.toQuadraticMap.PosDef := h.2.2.1
theorem apply_J_J (h : IsHermitianLieAlgebra J g) (x y : L) : g (J x) (J y) = g x y := h.2.2.2 x y
theorem J_apply_J (h : IsHermitianLieAlgebra J g) (x : L) : J (J x) = -x := h.1.apply_apply x
theorem symm_eq (h : IsHermitianLieAlgebra J g) (x y : L) : g x y = g y x := h.isSymm.eq x y

theorem apply_J_left (h : IsHermitianLieAlgebra J g) (x y : L) : g (J x) y = -g x (J y) := by
  have h1 := h.apply_J_J x (J y)
  rw [h.J_apply_J y, map_neg] at h1
  exact neg_eq_iff_eq_neg.mp h1

theorem apply_J_right (h : IsHermitianLieAlgebra J g) (x y : L) : g x (J y) = -g (J x) y := by
  rw [h.apply_J_left, neg_neg]

theorem apply_J_self (h : IsHermitianLieAlgebra J g) (x : L) : g (J x) x = 0 := by
  have h1 := h.apply_J_left x x
  rw [h.symm_eq x (J x)] at h1
  linarith

theorem apply_self_pos (h : IsHermitianLieAlgebra J g) {x : L} (hx : x ≠ 0) : 0 < g x x :=
  h.posDef x hx
theorem apply_self_nonneg (h : IsHermitianLieAlgebra J g) (x : L) : 0 ≤ g x x :=
  h.posDef.nonneg x

theorem apply_self_eq_zero_iff (h : IsHermitianLieAlgebra J g) {x : L} : g x x = 0 ↔ x = 0 :=
  ⟨fun hx ↦ by_contra fun hne ↦ (h.apply_self_pos hne).ne' hx, fun hx ↦ by simp [hx]⟩

theorem separatingLeft (h : IsHermitianLieAlgebra J g) : g.SeparatingLeft := fun x hx ↦
  h.apply_self_eq_zero_iff.mp (hx x)

theorem nondegenerate (h : IsHermitianLieAlgebra J g) : g.Nondegenerate :=
  ⟨h.separatingLeft, fun y hy ↦ h.separatingLeft y fun x ↦ by rw [h.symm_eq y x]; exact hy x⟩

end IsHermitianLieAlgebra

section ComplexifiedSpaces

variable {J : Module.End ℝ L} (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)

/-- The complexified `(1,0)` Lie subalgebra `g^{1,0}` of `ℂ ⊗[ℝ] L` attached to `J`. -/
@[expose] noncomputable def oneZeroSpace : LieSubalgebra ℂ (ℂ ⊗[ℝ] L) :=
  LieAlgebra.complexLieSubalgebraOfStructure hJ

/-- The complexified `(0,1)` Lie subalgebra `g^{0,1} = \overline{g^{1,0}}` of `ℂ ⊗[ℝ] L`. -/
@[expose] noncomputable def zeroOneSpace : LieSubalgebra ℂ (ℂ ⊗[ℝ] L) :=
  (oneZeroSpace hJ).conjugate

theorem oneZeroSpace_toSubmodule :
    (oneZeroSpace hJ).toSubmodule = Module.End.eigenspace (J.baseChange ℂ) Complex.I := rfl

theorem zeroOneSpace_toSubmodule :
    (zeroOneSpace hJ).toSubmodule = Module.End.eigenspace (J.baseChange ℂ) (-Complex.I) :=
  LieAlgebra.conjugate_complexLieSubalgebraOfStructure hJ

@[simp, grind =]
theorem mem_oneZeroSpace_iff {u : ℂ ⊗[ℝ] L} :
    u ∈ oneZeroSpace hJ ↔ J.baseChange ℂ u = Complex.I • u :=
  LieAlgebra.mem_complexLieSubalgebraOfStructure_iff hJ

@[simp, grind =]
theorem mem_zeroOneSpace_iff {u : ℂ ⊗[ℝ] L} :
    u ∈ zeroOneSpace hJ ↔ J.baseChange ℂ u = (-Complex.I) • u := by
  rw [← LieSubalgebra.mem_toSubmodule, zeroOneSpace_toSubmodule, Module.End.mem_eigenspace_iff]

theorem tmulConj_mem_zeroOneSpace_iff {u : ℂ ⊗[ℝ] L} :
    TauCeti.tmulConj L u ∈ zeroOneSpace hJ ↔ u ∈ oneZeroSpace hJ := by
  change TauCeti.tmulConj L (TauCeti.tmulConj L u) ∈ oneZeroSpace hJ ↔ u ∈ oneZeroSpace hJ
  rw [TauCeti.tmulConj_tmulConj]

theorem tmulConj_mem_oneZeroSpace_iff {u : ℂ ⊗[ℝ] L} :
    TauCeti.tmulConj L u ∈ oneZeroSpace hJ ↔ u ∈ zeroOneSpace hJ := Iff.rfl

theorem isCompl_oneZeroSpace_zeroOneSpace :
    IsCompl (oneZeroSpace hJ).toSubmodule (zeroOneSpace hJ).toSubmodule :=
  LieSubalgebra.isComplexSplitting_iff.mp
    (LieAlgebra.isComplexSplitting_complexLieSubalgebraOfStructure hJ)

/-- The real-linear isomorphism `L →ₗ[ℝ] oneZeroSpace hJ` sending `x ↦ 1 ⊗ x - i ⊗ J x`. -/
@[expose] noncomputable def oneZeroVec : L →ₗ[ℝ] oneZeroSpace hJ where
  toFun x := ⟨(1 : ℂ) ⊗ₜ[ℝ] x - Complex.I ⊗ₜ[ℝ] J x,
    LieAlgebra.one_tmul_sub_I_tmul_mem_complexLieSubalgebraOfStructure hJ x⟩
  map_add' x y := Subtype.ext <| by
    change (1 : ℂ) ⊗ₜ[ℝ] (x + y) - Complex.I ⊗ₜ[ℝ] J (x + y) =
      ((1 : ℂ) ⊗ₜ[ℝ] x - Complex.I ⊗ₜ[ℝ] J x) + ((1 : ℂ) ⊗ₜ[ℝ] y - Complex.I ⊗ₜ[ℝ] J y)
    simp only [map_add, TensorProduct.tmul_add]; abel
  map_smul' r x := Subtype.ext <| by
    change (1 : ℂ) ⊗ₜ[ℝ] (r • x) - Complex.I ⊗ₜ[ℝ] J (r • x) =
      r • ((1 : ℂ) ⊗ₜ[ℝ] x - Complex.I ⊗ₜ[ℝ] J x)
    simp only [map_smul, TensorProduct.tmul_smul, smul_sub]

@[simp, grind =]
theorem coe_oneZeroVec (x : L) :
    (oneZeroVec hJ x : ℂ ⊗[ℝ] L) = (1 : ℂ) ⊗ₜ[ℝ] x - Complex.I ⊗ₜ[ℝ] J x := rfl

@[simp]
theorem oneZeroVec_apply_J (x : L) :
    oneZeroVec hJ (J x) = Complex.I • oneZeroVec hJ x := Subtype.ext <| by
  change (1 : ℂ) ⊗ₜ[ℝ] J x - Complex.I ⊗ₜ[ℝ] J (J x) =
    Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] x - Complex.I ⊗ₜ[ℝ] J x)
  rw [hJ.apply_apply, smul_sub, TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul,
    smul_eq_mul, mul_one, Complex.I_mul_I, TensorProduct.neg_tmul, TensorProduct.tmul_neg]
  abel

theorem realPart_oneZeroVec (x : L) :
    TauCeti.realPart L (oneZeroVec hJ x : ℂ ⊗[ℝ] L) = x := by
  simp [coe_oneZeroVec]

@[simp]
theorem oneZeroVec_realPart (Z : oneZeroSpace hJ) :
    oneZeroVec hJ (TauCeti.realPart L Z.1) = Z := by
  apply Subtype.ext
  have him : TauCeti.imaginaryPart L Z.1 = -J (TauCeti.realPart L Z.1) := by
    have hs := LieAlgebra.imaginaryPart_eq_neg_complexStructureOfSubalgebra
      (LieAlgebra.isComplexSplitting_complexLieSubalgebraOfStructure hJ) Z.2
    rwa [LieAlgebra.complexStructureOfSubalgebra_complexLieSubalgebraOfStructure] at hs
  apply TauCeti.complexification_ext <;> simp [coe_oneZeroVec, him]

/-- The halved real-to-`(1,0)` map `x ↦ 1/2 (1 ⊗ x - i ⊗ J x)` satisfying
`halfOneZeroVec hJ x + conj (halfOneZeroVec hJ x) = 1 ⊗ x`. -/
@[expose] noncomputable def halfOneZeroVec : L →ₗ[ℝ] oneZeroSpace hJ :=
  (2⁻¹ : ℝ) • oneZeroVec hJ

@[simp, grind =]
theorem coe_halfOneZeroVec (x : L) :
    (halfOneZeroVec hJ x : ℂ ⊗[ℝ] L) =
      (2⁻¹ : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] x - Complex.I ⊗ₜ[ℝ] J x) := by
  change (2⁻¹ : ℝ) • (oneZeroVec hJ x : ℂ ⊗[ℝ] L) = _
  rw [← algebraMap_smul ℂ (2⁻¹ : ℝ), coe_oneZeroVec]
  norm_num

@[simp]
theorem halfOneZeroVec_apply_J (x : L) :
    halfOneZeroVec hJ (J x) = Complex.I • halfOneZeroVec hJ x := by
  change (2⁻¹ : ℝ) • oneZeroVec hJ (J x) = Complex.I • ((2⁻¹ : ℝ) • oneZeroVec hJ x)
  rw [oneZeroVec_apply_J, smul_comm]

theorem halfOneZeroVec_add_conj (x : L) :
    (halfOneZeroVec hJ x : ℂ ⊗[ℝ] L) + TauCeti.tmulConj L (halfOneZeroVec hJ x : ℂ ⊗[ℝ] L) =
      (1 : ℂ) ⊗ₜ[ℝ] x := by
  rw [coe_halfOneZeroVec, map_smulₛₗ, map_inv₀, map_ofNat]
  simp only [map_sub, TauCeti.tmulConj_tmul, map_one, Complex.conj_I, TensorProduct.neg_tmul,
    sub_neg_eq_add]
  module

theorem oneZeroVec_bijective : Function.Bijective (oneZeroVec hJ) :=
  ⟨fun _ _ h ↦ by simpa using congrArg (fun Z : oneZeroSpace hJ ↦ TauCeti.realPart L Z.1) h,
   fun Z ↦ ⟨TauCeti.realPart L Z.1, oneZeroVec_realPart hJ Z⟩⟩

theorem halfOneZeroVec_bijective : Function.Bijective (halfOneZeroVec hJ) := by
  have h1 : (halfOneZeroVec hJ : L → oneZeroSpace hJ) =
      (fun Z : oneZeroSpace hJ ↦ (2⁻¹ : ℝ) • Z) ∘ oneZeroVec hJ := rfl
  rw [h1]
  refine Function.Bijective.comp ⟨fun _ _ h ↦ ?_, fun b ↦ ⟨(2 : ℝ) • b, by simp⟩⟩
    (oneZeroVec_bijective hJ)
  simpa [smul_smul] using congrArg ((2 : ℝ) • ·) h

/-- The `ℂ`-linear projection `ℂ ⊗[ℝ] L →ₗ[ℂ] oneZeroSpace hJ` along `zeroOneSpace hJ`. -/
@[expose] noncomputable def projOneZero : (ℂ ⊗[ℝ] L) →ₗ[ℂ] oneZeroSpace hJ :=
  (oneZeroSpace hJ).toSubmodule.projectionOnto (zeroOneSpace hJ).toSubmodule
    (isCompl_oneZeroSpace_zeroOneSpace hJ)

/-- The `ℂ`-linear projection `ℂ ⊗[ℝ] L →ₗ[ℂ] zeroOneSpace hJ` along `oneZeroSpace hJ`. -/
@[expose] noncomputable def projZeroOne : (ℂ ⊗[ℝ] L) →ₗ[ℂ] zeroOneSpace hJ :=
  (zeroOneSpace hJ).toSubmodule.projectionOnto (oneZeroSpace hJ).toSubmodule
    (isCompl_oneZeroSpace_zeroOneSpace hJ).symm

theorem projOneZero_add_projZeroOne (u : ℂ ⊗[ℝ] L) :
    (projOneZero hJ u : ℂ ⊗[ℝ] L) + (projZeroOne hJ u : ℂ ⊗[ℝ] L) = u :=
  Submodule.projection_add_projection_eq_self (isCompl_oneZeroSpace_zeroOneSpace hJ) u

@[simp, grind =]
theorem projOneZero_of_mem {u : ℂ ⊗[ℝ] L} (hu : u ∈ oneZeroSpace hJ) :
    (projOneZero hJ u : ℂ ⊗[ℝ] L) = u :=
  Submodule.projection_apply_of_mem_left (isCompl_oneZeroSpace_zeroOneSpace hJ) hu

@[simp, grind =]
theorem projOneZero_zeroOne {u : ℂ ⊗[ℝ] L} (hu : u ∈ zeroOneSpace hJ) :
    projOneZero hJ u = 0 :=
  Submodule.projectionOnto_apply_of_mem_right (isCompl_oneZeroSpace_zeroOneSpace hJ) hu

@[simp, grind =]
theorem projZeroOne_oneZero {u : ℂ ⊗[ℝ] L} (hu : u ∈ oneZeroSpace hJ) :
    projZeroOne hJ u = 0 :=
  Submodule.projectionOnto_apply_of_mem_right (isCompl_oneZeroSpace_zeroOneSpace hJ).symm hu

@[simp, grind =]
theorem projZeroOne_of_mem {u : ℂ ⊗[ℝ] L} (hu : u ∈ zeroOneSpace hJ) :
    (projZeroOne hJ u : ℂ ⊗[ℝ] L) = u :=
  Submodule.projection_apply_of_mem_left (isCompl_oneZeroSpace_zeroOneSpace hJ).symm hu

theorem projOneZero_apply_coe (u : ℂ ⊗[ℝ] L) :
    (projOneZero hJ u : ℂ ⊗[ℝ] L) = (2⁻¹ : ℂ) • (u - Complex.I • J.baseChange ℂ u) := by
  have hJ2 : J.baseChange ℂ (J.baseChange ℂ u) = -u := by
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hJ.1, LinearMap.baseChange_neg,
      LinearMap.baseChange_id, LinearMap.neg_apply, LinearMap.id_apply]
  let z1 : ℂ ⊗[ℝ] L := (2⁻¹ : ℂ) • (u - Complex.I • J.baseChange ℂ u)
  let z0 : ℂ ⊗[ℝ] L := (2⁻¹ : ℂ) • (u + Complex.I • J.baseChange ℂ u)
  have hz1 : z1 ∈ oneZeroSpace hJ := by
    rw [mem_oneZeroSpace_iff]
    dsimp only [z1]
    rw [map_smul, map_sub, map_smul, hJ2]
    conv_rhs =>
      rw [smul_comm, smul_sub, ← smul_assoc, smul_eq_mul, Complex.I_mul_I]
    module
  have hz0 : z0 ∈ zeroOneSpace hJ := by
    rw [mem_zeroOneSpace_iff]
    dsimp only [z0]
    rw [map_smul, map_add, map_smul, hJ2]
    conv_rhs =>
      rw [smul_comm, smul_add, ← smul_assoc, smul_eq_mul, neg_mul, Complex.I_mul_I, neg_neg]
    module
  have hsum : z1 + z0 = u := by dsimp only [z1, z0]; module
  have hp := congrArg (fun v ↦ (projOneZero hJ v : ℂ ⊗[ℝ] L)) hsum
  have hadd : (projOneZero hJ (z1 + z0) : ℂ ⊗[ℝ] L) =
      (projOneZero hJ z1 : ℂ ⊗[ℝ] L) + (projOneZero hJ z0 : ℂ ⊗[ℝ] L) := by
    rw [map_add]; rfl
  rw [hadd, projOneZero_of_mem hJ hz1, projOneZero_zeroOne hJ hz0, ZeroMemClass.coe_zero,
    add_zero] at hp
  exact hp.symm

theorem projZeroOne_apply_coe (u : ℂ ⊗[ℝ] L) :
    (projZeroOne hJ u : ℂ ⊗[ℝ] L) = (2⁻¹ : ℂ) • (u + Complex.I • J.baseChange ℂ u) := by
  have h := projOneZero_add_projZeroOne hJ u
  rw [projOneZero_apply_coe] at h
  have hsub := eq_sub_of_add_eq' h
  rw [hsub]; module

theorem projOneZero_conj_coe (u : ℂ ⊗[ℝ] L) :
    (projOneZero hJ (TauCeti.tmulConj L u) : ℂ ⊗[ℝ] L) =
      TauCeti.tmulConj L (projZeroOne hJ u : ℂ ⊗[ℝ] L) := by
  rw [projOneZero_apply_coe, projZeroOne_apply_coe, map_smulₛₗ, map_add, map_smulₛₗ,
    map_inv₀, map_ofNat, Complex.conj_I, TauCeti.tmulConj_baseChange]
  module

@[simp]
theorem projOneZero_one_tmul (x : L) :
    projOneZero hJ ((1 : ℂ) ⊗ₜ[ℝ] x) = halfOneZeroVec hJ x := by
  apply Subtype.ext
  rw [projOneZero_apply_coe, coe_halfOneZeroVec, LinearMap.baseChange_tmul,
    TensorProduct.smul_tmul', smul_eq_mul, mul_one]

theorem projOneZero_oneZeroVec (x : L) :
    projOneZero hJ (oneZeroVec hJ x : ℂ ⊗[ℝ] L) = oneZeroVec hJ x :=
  Subtype.ext (projOneZero_of_mem hJ (oneZeroVec hJ x).2)

/-- Twice the complex dimension of `oneZeroSpace hJ` equals the real dimension of `L`. -/
theorem finrank_oneZeroSpace [FiniteDimensional ℝ L] :
    2 * Module.finrank ℂ (oneZeroSpace hJ) = Module.finrank ℝ L := by
  let e : L ≃ₗ[ℝ] oneZeroSpace hJ :=
    LinearEquiv.ofBijective (oneZeroVec hJ) (oneZeroVec_bijective hJ)
  rw [e.finrank_eq, ← Module.finrank_mul_finrank ℝ ℂ (oneZeroSpace hJ),
    Complex.finrank_real_complex]

end ComplexifiedSpaces

section MetricComplexification

/-- The `ℂ`-bilinear extension `g_ℂ` of a real bilinear form `g` to `ℂ ⊗[ℝ] L`. -/
@[expose] noncomputable def complexBilin (g : LinearMap.BilinForm ℝ L) :
    (ℂ ⊗[ℝ] L) →ₗ[ℂ] (ℂ ⊗[ℝ] L) →ₗ[ℂ] ℂ :=
  g.baseChange ℂ

@[simp, grind =]
theorem complexBilin_tmul (g : LinearMap.BilinForm ℝ L) (a b : ℂ) (x y : L) :
    complexBilin g (a ⊗ₜ[ℝ] x) (b ⊗ₜ[ℝ] y) = (a * b) * (g x y : ℂ) := by
  simp [complexBilin, LinearMap.BilinForm.baseChange_tmul, Complex.real_smul, mul_comm]

theorem complexBilin_symm {g : LinearMap.BilinForm ℝ L} (hg : g.IsSymm) (u v : ℂ ⊗[ℝ] L) :
    complexBilin g u v = complexBilin g v u :=
  (LinearMap.BilinForm.IsSymm.baseChange ℂ (LinearMap.BilinForm.isSymm_iff.mp hg)).eq u v

theorem complexBilin_tmulConj_tmulConj (g : LinearMap.BilinForm ℝ L) (u v : ℂ ⊗[ℝ] L) :
    complexBilin g (TauCeti.tmulConj L u) (TauCeti.tmulConj L v) = star (complexBilin g u v) :=
  LinearMap.BilinForm.baseChange_tmulConj_tmulConj g u v

theorem complexBilin_apply_J_J {J : Module.End ℝ L} {g : LinearMap.BilinForm ℝ L}
    (h : IsHermitianLieAlgebra J g) (u v : ℂ ⊗[ℝ] L) :
    complexBilin g (J.baseChange ℂ u) (J.baseChange ℂ v) = complexBilin g u v := by
  induction u using TensorProduct.inductionOn with
  | tmul a x =>
    induction v using TensorProduct.inductionOn with
    | tmul b y => simp [h.apply_J_J]
    | add v₁ v₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | add u₁ u₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]

theorem complexBilin_eq_zero_of_mem_oneZeroSpace {J : Module.End ℝ L}
    {g : LinearMap.BilinForm ℝ L} (h : IsHermitianLieAlgebra J g)
    {u v : ℂ ⊗[ℝ] L} (hu : u ∈ oneZeroSpace h.isComplex) (hv : v ∈ oneZeroSpace h.isComplex) :
    complexBilin g u v = 0 := by
  have h1 := complexBilin_apply_J_J h u v
  rw [(mem_oneZeroSpace_iff h.isComplex).mp hu, (mem_oneZeroSpace_iff h.isComplex).mp hv] at h1
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h1
  have h2 : -complexBilin g u v = complexBilin g u v := by
    calc -complexBilin g u v = Complex.I * (Complex.I * complexBilin g u v) := by
          rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]
      _ = complexBilin g u v := h1
  have h3 : (2 : ℂ) * complexBilin g u v = 0 := by
    rw [two_mul]; exact add_eq_zero_iff_eq_neg.mpr h2.symm
  exact (mul_eq_zero.mp h3).resolve_left two_ne_zero

theorem complexBilin_eq_zero_of_mem_zeroOneSpace {J : Module.End ℝ L}
    {g : LinearMap.BilinForm ℝ L} (h : IsHermitianLieAlgebra J g)
    {u v : ℂ ⊗[ℝ] L} (hu : u ∈ zeroOneSpace h.isComplex) (hv : v ∈ zeroOneSpace h.isComplex) :
    complexBilin g u v = 0 := by
  have hconj := complexBilin_eq_zero_of_mem_oneZeroSpace h
    ((tmulConj_mem_oneZeroSpace_iff h.isComplex).mpr hu)
    ((tmulConj_mem_oneZeroSpace_iff h.isComplex).mpr hv)
  rw [complexBilin_tmulConj_tmulConj] at hconj
  exact star_eq_zero.mp hconj

/-- The Hermitian metric `h(Z, W) = g_ℂ(Z, \overline{W})` on `oneZeroSpace hJ`, `ℂ`-linear in
`Z` and conjugate-linear (`starRingEnd ℂ`-semilinear) in `W`. -/
@[expose] noncomputable def hermitianMetric {J : Module.End ℝ L}
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    (g : LinearMap.BilinForm ℝ L) (Z W : oneZeroSpace hJ) : ℂ :=
  complexBilin g (Z : ℂ ⊗[ℝ] L) (TauCeti.tmulConj L (W : ℂ ⊗[ℝ] L))

/-- The squared norm `|Z|^2 = Re(h(Z, Z))` of `Z : oneZeroSpace hJ`. -/
@[expose] noncomputable def normSqOneZero {J : Module.End ℝ L}
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    (g : LinearMap.BilinForm ℝ L) (Z : oneZeroSpace hJ) : ℝ :=
  (hermitianMetric hJ g Z Z).re

section HermitianMetricAPI

variable {J : Module.End ℝ L}
  {hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J}
  {g : LinearMap.BilinForm ℝ L}

theorem hermitianMetric_def (Z W : oneZeroSpace hJ) :
    hermitianMetric hJ g Z W =
      complexBilin g (Z : ℂ ⊗[ℝ] L) (TauCeti.tmulConj L (W : ℂ ⊗[ℝ] L)) := rfl

@[simp]
theorem hermitianMetric_add_left (Z₁ Z₂ W : oneZeroSpace hJ) :
    hermitianMetric hJ g (Z₁ + Z₂) W = hermitianMetric hJ g Z₁ W + hermitianMetric hJ g Z₂ W := by
  simp [hermitianMetric]

@[simp]
theorem hermitianMetric_add_right (Z W₁ W₂ : oneZeroSpace hJ) :
    hermitianMetric hJ g Z (W₁ + W₂) = hermitianMetric hJ g Z W₁ + hermitianMetric hJ g Z W₂ := by
  simp [hermitianMetric]

@[simp]
theorem hermitianMetric_smul_left (c : ℂ) (Z W : oneZeroSpace hJ) :
    hermitianMetric hJ g (c • Z) W = c * hermitianMetric hJ g Z W := by
  simp [hermitianMetric]

@[simp]
theorem hermitianMetric_smul_right (c : ℂ) (Z W : oneZeroSpace hJ) :
    hermitianMetric hJ g Z (c • W) = star c * hermitianMetric hJ g Z W := by
  simp only [hermitianMetric, SetLike.val_smul, map_smulₛₗ, smul_eq_mul, starRingEnd_apply,
    RingHom.id_apply]

@[simp]
theorem hermitianMetric_neg_left (Z W : oneZeroSpace hJ) :
    hermitianMetric hJ g (-Z) W = -hermitianMetric hJ g Z W := by simp [hermitianMetric]

@[simp]
theorem hermitianMetric_neg_right (Z W : oneZeroSpace hJ) :
    hermitianMetric hJ g Z (-W) = -hermitianMetric hJ g Z W := by simp [hermitianMetric]

@[simp]
theorem hermitianMetric_sub_left (Z₁ Z₂ W : oneZeroSpace hJ) :
    hermitianMetric hJ g (Z₁ - Z₂) W = hermitianMetric hJ g Z₁ W - hermitianMetric hJ g Z₂ W := by
  simp [hermitianMetric]

@[simp]
theorem hermitianMetric_sub_right (Z W₁ W₂ : oneZeroSpace hJ) :
    hermitianMetric hJ g Z (W₁ - W₂) = hermitianMetric hJ g Z W₁ - hermitianMetric hJ g Z W₂ := by
  simp [hermitianMetric]

@[simp] theorem hermitianMetric_zero_left (W : oneZeroSpace hJ) :
    hermitianMetric hJ g 0 W = 0 := by simp [hermitianMetric]

@[simp] theorem hermitianMetric_zero_right (Z : oneZeroSpace hJ) :
    hermitianMetric hJ g Z 0 = 0 := by simp [hermitianMetric]

theorem hermitianMetric_conj_symm (hg : g.IsSymm) (Z W : oneZeroSpace hJ) :
    hermitianMetric hJ g W Z = star (hermitianMetric hJ g Z W) := by
  rw [hermitianMetric_def, hermitianMetric_def, ← complexBilin_tmulConj_tmulConj,
    TauCeti.tmulConj_tmulConj, complexBilin_symm hg]

theorem hermitianMetric_self_im (hg : g.IsSymm) (Z : oneZeroSpace hJ) :
    (hermitianMetric hJ g Z Z).im = 0 :=
  Complex.conj_eq_iff_im.mp (hermitianMetric_conj_symm hg Z Z).symm

theorem hermitianMetric_oneZeroVec (h : IsHermitianLieAlgebra J g) (x y : L) :
    hermitianMetric h.isComplex g (oneZeroVec h.isComplex x) (oneZeroVec h.isComplex y) =
      2 * (g x y : ℂ) + 2 * Complex.I * (g x (J y) : ℂ) := by
  have hconj : TauCeti.tmulConj L (oneZeroVec h.isComplex y : ℂ ⊗[ℝ] L) =
      (1 : ℂ) ⊗ₜ[ℝ] y + Complex.I ⊗ₜ[ℝ] J y := by
    rw [coe_oneZeroVec, map_sub, TauCeti.tmulConj_tmul, TauCeti.tmulConj_tmul,
      map_one, Complex.conj_I, TensorProduct.neg_tmul, sub_neg_eq_add]
  rw [hermitianMetric_def, hconj, coe_oneZeroVec]
  simp only [map_add, map_sub, LinearMap.sub_apply, complexBilin_tmul, one_mul, mul_one,
    h.apply_J_J, h.apply_J_left, Complex.ofReal_neg, Complex.I_mul_I]
  ring

theorem hermitianMetric_halfOneZeroVec (h : IsHermitianLieAlgebra J g) (x y : L) :
    hermitianMetric h.isComplex g (halfOneZeroVec h.isComplex x) (halfOneZeroVec h.isComplex y) =
      ((g x y / 2 : ℝ) : ℂ) + Complex.I * ((g x (J y) / 2 : ℝ) : ℂ) := by
  have h1 : halfOneZeroVec h.isComplex x = (2⁻¹ : ℂ) • oneZeroVec h.isComplex x := by
    apply Subtype.ext; rw [coe_halfOneZeroVec, SetLike.val_smul, coe_oneZeroVec]
  have h2 : halfOneZeroVec h.isComplex y = (2⁻¹ : ℂ) • oneZeroVec h.isComplex y := by
    apply Subtype.ext; rw [coe_halfOneZeroVec, SetLike.val_smul, coe_oneZeroVec]
  rw [h1, h2, hermitianMetric_smul_left, hermitianMetric_smul_right,
    hermitianMetric_oneZeroVec h]
  simp only [star_inv₀, star_ofNat, Complex.ofReal_div, Complex.ofReal_ofNat]
  ring

theorem hermitianMetric_sesqComplexification (hg : g.IsSymm) (Z W : oneZeroSpace hJ) :
    hermitianMetric hJ g Z W =
      LinearMap.BilinForm.sesqComplexification g (W : ℂ ⊗[ℝ] L) (Z : ℂ ⊗[ℝ] L) := by
  rw [hermitianMetric_def, complexBilin_symm hg, LinearMap.BilinForm.sesqComplexification_apply]
  rfl

theorem normSqOneZero_oneZeroVec (h : IsHermitianLieAlgebra J g) (x : L) :
    normSqOneZero h.isComplex g (oneZeroVec h.isComplex x) = 2 * g x x := by
  rw [normSqOneZero, hermitianMetric_oneZeroVec h, h.symm_eq x (J x), h.apply_J_self]
  simp [Complex.mul_re]

theorem normSqOneZero_halfOneZeroVec (h : IsHermitianLieAlgebra J g) (x : L) :
    normSqOneZero h.isComplex g (halfOneZeroVec h.isComplex x) = g x x / 2 := by
  rw [normSqOneZero, hermitianMetric_halfOneZeroVec h, h.symm_eq x (J x), h.apply_J_self]
  simp

theorem normSqOneZero_nonneg (h : IsHermitianLieAlgebra J g) (Z : oneZeroSpace h.isComplex) :
    0 ≤ normSqOneZero h.isComplex g Z := by
  obtain ⟨x, hx⟩ := (oneZeroVec_bijective h.isComplex).2 Z
  rw [← hx, normSqOneZero_oneZeroVec h]
  exact mul_nonneg (by norm_num) (h.apply_self_nonneg x)

theorem normSqOneZero_pos_of_ne_zero (h : IsHermitianLieAlgebra J g)
    {Z : oneZeroSpace h.isComplex} (hZ : Z ≠ 0) : 0 < normSqOneZero h.isComplex g Z := by
  obtain ⟨x, hx⟩ := (oneZeroVec_bijective h.isComplex).2 Z
  have hx0 : x ≠ 0 := fun h0 ↦ hZ (by rw [← hx, h0, map_zero])
  rw [← hx, normSqOneZero_oneZeroVec h]
  exact mul_pos (by norm_num) (h.apply_self_pos hx0)

@[simp]
theorem normSqOneZero_eq_zero_iff (h : IsHermitianLieAlgebra J g)
    {Z : oneZeroSpace h.isComplex} : normSqOneZero h.isComplex g Z = 0 ↔ Z = 0 :=
  ⟨fun hz ↦ by_contra fun hne ↦ (normSqOneZero_pos_of_ne_zero h hne).ne' hz,
   fun hz ↦ by simp [hz, normSqOneZero]⟩

theorem normSqOneZero_smul (c : ℂ) (Z : oneZeroSpace hJ) :
    normSqOneZero hJ g (c • Z) = Complex.normSq c * normSqOneZero hJ g Z := by
  rw [normSqOneZero, hermitianMetric_smul_left, hermitianMetric_smul_right, ← mul_assoc,
    Complex.star_def, Complex.mul_conj, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, normSqOneZero]

theorem coe_normSqOneZero_eq_hermitianMetric (hg : g.IsSymm) (Z : oneZeroSpace hJ) :
    (normSqOneZero hJ g Z : ℂ) = hermitianMetric hJ g Z Z :=
  Complex.ext rfl (hermitianMetric_self_im hg Z).symm

end HermitianMetricAPI

end MetricComplexification

end HermitianComplexification

/-! ### 2. Intrinsic Lie-Algebraic Chern Connection, Curvature, and Constant Chern HSC -/

section ChernConnection

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- The algebraic torsion tensor `T(x, y) = ∇_x y - ∇_y x - [x, y]`. -/
@[expose] def lieTorsion (conn : L →ₗ[ℝ] Module.End ℝ L) (x y : L) : L :=
  conn x y - conn y x - ⁅x, y⁆

@[simp, grind =]
theorem lieTorsion_apply (conn : L →ₗ[ℝ] Module.End ℝ L) (x y : L) :
    lieTorsion conn x y = conn x y - conn y x - ⁅x, y⁆ := rfl

/-- A real-bilinear product `conn : L →ₗ[ℝ] Module.End ℝ L` is the *Chern connection* of
`(L, J, g)` if it is `g`-metric-compatible, `J`-linear, and has vanishing `(1,1)`-torsion. -/
@[expose] def IsLieChernConnection (J : Module.End ℝ L) (g : LinearMap.BilinForm ℝ L)
    (conn : L →ₗ[ℝ] Module.End ℝ L) : Prop :=
  (∀ x u v : L, g (conn x u) v + g u (conn x v) = 0) ∧
    (∀ x u : L, conn x (J u) = J (conn x u)) ∧
    (∀ x y : L, lieTorsion conn (J x) y = lieTorsion conn x (J y))

theorem isLieChernConnection_def (J : Module.End ℝ L) (g : LinearMap.BilinForm ℝ L)
    (conn : L →ₗ[ℝ] Module.End ℝ L) :
    IsLieChernConnection J g conn =
      ((∀ x u v : L, g (conn x u) v + g u (conn x v) = 0) ∧
        (∀ x u : L, conn x (J u) = J (conn x u)) ∧
        (∀ x y : L, lieTorsion conn (J x) y = lieTorsion conn x (J y))) := rfl

@[simp, grind =]
theorem isLieChernConnection_iff {J : Module.End ℝ L} {g : LinearMap.BilinForm ℝ L}
    {conn : L →ₗ[ℝ] Module.End ℝ L} :
    IsLieChernConnection J g conn ↔
      (∀ x u v : L, g (conn x u) v + g u (conn x v) = 0) ∧
        (∀ x u : L, conn x (J u) = J (conn x u)) ∧
        (∀ x y : L, lieTorsion conn (J x) y = lieTorsion conn x (J y)) := Iff.rfl

/-- The complexification of `conn : L →ₗ[ℝ] Module.End ℝ L` to
`(ℂ ⊗[ℝ] L) →ₗ[ℂ] Module.End ℂ (ℂ ⊗[ℝ] L)`. -/
@[expose] noncomputable def liftConnBaseChange (conn : L →ₗ[ℝ] Module.End ℝ L) :
    (ℂ ⊗[ℝ] L) →ₗ[ℂ] Module.End ℂ (ℂ ⊗[ℝ] L) :=
  LinearMap.liftBaseChange ℂ
    { toFun := fun x ↦ (conn x).baseChange ℂ
      map_add' := fun x₁ x₂ ↦ by ext u; simp
      map_smul' := fun r x ↦ by ext u; simp }

@[simp]
theorem liftConnBaseChange_tmul (conn : L →ₗ[ℝ] Module.End ℝ L) (a b : ℂ) (x u : L) :
    liftConnBaseChange conn (a ⊗ₜ[ℝ] x) (b ⊗ₜ[ℝ] u) = (a * b) ⊗ₜ[ℝ] (conn x u) := by
  simp [liftConnBaseChange, TensorProduct.smul_tmul']

private theorem liftConnBaseChange_tmulConj (conn : L →ₗ[ℝ] Module.End ℝ L) (X U : ℂ ⊗[ℝ] L) :
    liftConnBaseChange conn (TauCeti.tmulConj L X) (TauCeti.tmulConj L U) =
      TauCeti.tmulConj L (liftConnBaseChange conn X U) := by
  induction X using TensorProduct.inductionOn with
  | tmul a x =>
    induction U using TensorProduct.inductionOn with
    | tmul b u => simp [map_mul]
    | add U₁ U₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | add X₁ X₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]

private theorem liftConnBaseChange_J_comm {J : Module.End ℝ L}
    {conn : L →ₗ[ℝ] Module.End ℝ L} (hJconn : ∀ x u : L, conn x (J u) = J (conn x u))
    (X U : ℂ ⊗[ℝ] L) :
    liftConnBaseChange conn X (J.baseChange ℂ U) =
      J.baseChange ℂ (liftConnBaseChange conn X U) := by
  induction X using TensorProduct.inductionOn with
  | tmul a x =>
    induction U using TensorProduct.inductionOn with
    | tmul b u => simp [hJconn]
    | add U₁ U₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | add X₁ X₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]

private theorem liftConnBaseChange_metric {g : LinearMap.BilinForm ℝ L}
    {conn : L →ₗ[ℝ] Module.End ℝ L}
    (hmet : ∀ x u v : L, g (conn x u) v + g u (conn x v) = 0)
    (X U V : ℂ ⊗[ℝ] L) :
    complexBilin g (liftConnBaseChange conn X U) V +
      complexBilin g U (liftConnBaseChange conn X V) = 0 := by
  induction X using TensorProduct.inductionOn with
  | tmul a x =>
    induction U using TensorProduct.inductionOn with
    | tmul b u =>
      induction V using TensorProduct.inductionOn with
      | tmul c v =>
        simp only [liftConnBaseChange_tmul, complexBilin_tmul]
        have h0 : ((g (conn x u) v : ℂ) + (g u (conn x v) : ℂ)) = 0 := by
          exact_mod_cast hmet x u v
        linear_combination (a * b * c) * h0
      | add V₁ V₂ h₁ h₂ => simp only [map_add] at h₁ h₂ ⊢; linear_combination h₁ + h₂
    | add U₁ U₂ h₁ h₂ =>
      simp only [map_add, LinearMap.add_apply] at h₁ h₂ ⊢; linear_combination h₁ + h₂
  | add X₁ X₂ h₁ h₂ =>
    simp only [map_add, LinearMap.add_apply] at h₁ h₂ ⊢; linear_combination h₁ + h₂

private theorem liftConnBaseChange_torsion {J : Module.End ℝ L}
    {conn : L →ₗ[ℝ] Module.End ℝ L}
    (htor : ∀ x y : L, lieTorsion conn (J x) y = lieTorsion conn x (J y))
    (X Y : ℂ ⊗[ℝ] L) :
    liftConnBaseChange conn (J.baseChange ℂ X) Y - liftConnBaseChange conn Y (J.baseChange ℂ X) -
        ⁅J.baseChange ℂ X, Y⁆ =
      liftConnBaseChange conn X (J.baseChange ℂ Y) -
        liftConnBaseChange conn (J.baseChange ℂ Y) X - ⁅X, J.baseChange ℂ Y⁆ := by
  induction X using TensorProduct.inductionOn with
  | tmul a x =>
    induction Y using TensorProduct.inductionOn with
    | tmul b y =>
      have ht := htor x y
      simp only [lieTorsion_apply] at ht
      simp only [LinearMap.baseChange_tmul, liftConnBaseChange_tmul,
        LieAlgebra.ExtendScalars.bracket_tmul]
      rw [mul_comm b a, ← TensorProduct.tmul_sub, ← TensorProduct.tmul_sub,
        ← TensorProduct.tmul_sub, ← TensorProduct.tmul_sub, ht]
    | add Y₁ Y₂ h₁ h₂ =>
      simp only [map_add, LinearMap.add_apply, lie_add] at h₁ h₂ ⊢
      have hsum := congrArg₂ (· + ·) h₁ h₂
      abel_nf at hsum ⊢; exact hsum
  | add X₁ X₂ h₁ h₂ =>
    simp only [map_add, LinearMap.add_apply, add_lie] at h₁ h₂ ⊢
    have hsum := congrArg₂ (· + ·) h₁ h₂
    abel_nf at hsum ⊢; exact hsum

private theorem liftConn_conj_apply_of_isLieChernConnection {J : Module.End ℝ L}
    {g : LinearMap.BilinForm ℝ L} (h : IsHermitianLieAlgebra J g)
    {conn : L →ₗ[ℝ] Module.End ℝ L} (hc : IsLieChernConnection J g conn)
    {W : ℂ ⊗[ℝ] L} (hW : W ∈ zeroOneSpace h.isComplex) (Z : oneZeroSpace h.isComplex) :
    liftConnBaseChange conn W Z.1 = (projOneZero h.isComplex ⁅W, (Z : ℂ ⊗[ℝ] L)⁆ : ℂ ⊗[ℝ] L) := by
  have htor := liftConnBaseChange_torsion hc.2.2 W Z.1
  rw [(mem_zeroOneSpace_iff h.isComplex).mp hW, (mem_oneZeroSpace_iff h.isComplex).mp Z.2] at htor
  have hdiff : liftConnBaseChange conn W Z.1 - liftConnBaseChange conn Z.1 W = ⁅W, Z.1⁆ := by
    simp only [neg_smul, map_neg, map_smul, LinearMap.neg_apply, LinearMap.smul_apply,
      neg_lie, lie_smul, smul_lie] at htor
    have h1 : Complex.I • (liftConnBaseChange conn W Z.1 - liftConnBaseChange conn Z.1 W -
        ⁅W, Z.1⁆) = -(Complex.I • (liftConnBaseChange conn W Z.1 -
          liftConnBaseChange conn Z.1 W - ⁅W, Z.1⁆)) := by
      simp only [smul_sub]
      abel_nf at htor ⊢
      exact htor.symm
    have h2 : ((2 : ℂ) * Complex.I) •
        (liftConnBaseChange conn W Z.1 - liftConnBaseChange conn Z.1 W - ⁅W, Z.1⁆) = 0 := by
      have hsum := eq_neg_iff_add_eq_zero.mp h1
      rwa [← two_smul ℂ, smul_smul] at hsum
    exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_left
      (mul_ne_zero two_ne_zero Complex.I_ne_zero))
  have hmem01 : liftConnBaseChange conn Z.1 W ∈ zeroOneSpace h.isComplex := by
    rw [mem_zeroOneSpace_iff, ← liftConnBaseChange_J_comm hc.2.1,
      (mem_zeroOneSpace_iff h.isComplex).mp hW, map_smul]
  have hmem10 : liftConnBaseChange conn W Z.1 ∈ oneZeroSpace h.isComplex := by
    rw [mem_oneZeroSpace_iff, ← liftConnBaseChange_J_comm hc.2.1,
      (mem_oneZeroSpace_iff h.isComplex).mp Z.2, map_smul]
  have hp := congrArg (fun v ↦ (projOneZero h.isComplex v : ℂ ⊗[ℝ] L)) hdiff
  have hsub : (projOneZero h.isComplex (liftConnBaseChange conn W Z.1 -
      liftConnBaseChange conn Z.1 W) : ℂ ⊗[ℝ] L) =
      (projOneZero h.isComplex (liftConnBaseChange conn W Z.1) : ℂ ⊗[ℝ] L) -
        (projOneZero h.isComplex (liftConnBaseChange conn Z.1 W) : ℂ ⊗[ℝ] L) := by
    rw [map_sub]; rfl
  rw [hsub, projOneZero_of_mem h.isComplex hmem10, projOneZero_zeroOne h.isComplex hmem01,
    ZeroMemClass.coe_zero, sub_zero] at hp
  exact hp

section ExistenceUniqueness

private noncomputable def chernDualFunctional (J : Module.End ℝ L) (g : LinearMap.BilinForm ℝ L) :
    L →ₗ[ℝ] L →ₗ[ℝ] Module.Dual ℝ L where
  toFun x :=
    { toFun := fun y ↦
        { toFun := fun u ↦
            (2⁻¹ : ℝ) * (g (⁅x, y⁆ + J ⁅J x, y⁆) u - g y (⁅x, u⁆ + J ⁅J x, u⁆))
          map_add' := fun u₁ u₂ ↦ by simp only [map_add, lie_add]; ring
          map_smul' := fun r u ↦ by
            simp only [lie_smul, map_smul, map_add, smul_eq_mul, RingHom.id_apply]; ring }
      map_add' := fun y₁ y₂ ↦ LinearMap.ext fun u ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, lie_add, map_add]; ring
      map_smul' := fun r y ↦ LinearMap.ext fun u ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, lie_smul, map_smul,
          map_add, LinearMap.add_apply, smul_eq_mul, RingHom.id_apply]; ring }
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ LinearMap.ext fun u ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add, add_lie]; ring
  map_smul' r x := LinearMap.ext fun y ↦ LinearMap.ext fun u ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul, smul_lie,
      map_add, LinearMap.add_apply, smul_eq_mul, RingHom.id_apply]; ring

variable [FiniteDimensional ℝ L] {J : Module.End ℝ L} {g : LinearMap.BilinForm ℝ L}

/-- The unique Lie-algebraic Chern connection `∇` on a finite-dimensional Hermitian Lie algebra
`(L, J, g)`. -/
noncomputable def lieChernConnection (h : IsHermitianLieAlgebra J g) :
    L →ₗ[ℝ] Module.End ℝ L where
  toFun x :=
    { toFun := fun y ↦ (g.toDual h.nondegenerate).symm (chernDualFunctional J g x y)
      map_add' := fun y₁ y₂ ↦ by rw [map_add, map_add]
      map_smul' := fun r y ↦ by rw [map_smul, map_smul]; rfl }
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add]
  map_smul' r x := LinearMap.ext fun y ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul, RingHom.id_apply]

theorem inner_lieChernConnection (h : IsHermitianLieAlgebra J g) (x y u : L) :
    g (lieChernConnection h x y) u =
      (2⁻¹ : ℝ) * (g (⁅x, y⁆ + J ⁅J x, y⁆) u - g y (⁅x, u⁆ + J ⁅J x, u⁆)) :=
  LinearMap.congr_fun ((g.toDual h.nondegenerate).apply_symm_apply _) u

theorem isLieChernConnection_lieChernConnection (h : IsHermitianLieAlgebra J g) :
    IsLieChernConnection J g (lieChernConnection h) := by
  refine ⟨fun x u v ↦ ?_, fun x u ↦ ?_, fun x y ↦ ?_⟩
  · rw [inner_lieChernConnection, h.symm_eq u (lieChernConnection h x v),
      inner_lieChernConnection, h.symm_eq (⁅x, u⁆ + J ⁅J x, u⁆) v,
      h.symm_eq (⁅x, v⁆ + J ⁅J x, v⁆) u]
    ring
  · refine sub_eq_zero.mp (h.separatingLeft _ fun v ↦ ?_)
    rw [map_sub, LinearMap.sub_apply, inner_lieChernConnection,
      h.apply_J_left (lieChernConnection h x u) v, inner_lieChernConnection]
    have hN : ∀ a b : L, ⁅J a, J b⁆ - J ⁅J a, b⁆ - J ⁅a, J b⁆ - ⁅a, b⁆ = 0 := fun a b ↦ by
      have h1 := LinearMap.congr_fun (LinearMap.congr_fun h.isComplex.2 a) b
      rwa [LinearMap.nijenhuisTorsion_of_comp_self_eq_neg_id _ h.isComplex.1,
        LieAlgebra.lieBracket_apply, LieAlgebra.lieBracket_apply, LieAlgebra.lieBracket_apply,
        LieAlgebra.lieBracket_apply, LinearMap.zero_apply] at h1
    have hJN : ∀ a b : L, ⁅a, J b⁆ + J ⁅J a, J b⁆ = J ⁅a, b⁆ - ⁅J a, b⁆ := fun a b ↦ by
      have h1 := congrArg J (hN a b)
      rw [map_sub, map_sub, map_sub, h.J_apply_J, h.J_apply_J, map_zero] at h1
      exact eq_of_sub_eq_zero (by rw [← h1]; abel)
    have h1 : g (⁅x, J u⁆ + J ⁅J x, J u⁆) v = g (J ⁅x, u⁆ - ⁅J x, u⁆) v := by rw [hJN]
    have h2 : g (J u) (⁅x, v⁆ + J ⁅J x, v⁆) = -g u (⁅x, J v⁆ + J ⁅J x, J v⁆) := by
      rw [h.apply_J_left u, map_add, h.J_apply_J, ← sub_eq_add_neg, ← hJN]
    rw [h1, h2]
    simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply,
      h.apply_J_left ⁅x, u⁆ v, h.apply_J_J]
    ring
  · refine sub_eq_zero.mp (h.separatingLeft _ fun u ↦ ?_)
    simp only [lieTorsion_apply, map_sub, LinearMap.sub_apply]
    rw [inner_lieChernConnection, inner_lieChernConnection, inner_lieChernConnection,
      inner_lieChernConnection, h.apply_J_left x, h.apply_J_left y]
    simp only [h.J_apply_J, neg_lie]
    rw [← lie_skew y (J x), ← lie_skew (J y) x, ← lie_skew (J y) (J x), ← lie_skew y x]
    simp only [map_neg, map_add, LinearMap.add_apply, LinearMap.neg_apply, h.J_apply_J]
    ring

theorem eq_lieChernConnection_of_isLieChernConnection (h : IsHermitianLieAlgebra J g)
    {conn : L →ₗ[ℝ] Module.End ℝ L} (hc : IsLieChernConnection J g conn) :
    conn = lieChernConnection h := by
  have hc0 := isLieChernConnection_lieChernConnection h
  have h01 : ∀ W ∈ zeroOneSpace h.isComplex, ∀ Z : oneZeroSpace h.isComplex,
      liftConnBaseChange conn W Z.1 = liftConnBaseChange (lieChernConnection h) W Z.1 :=
    fun W hW Z ↦ (liftConn_conj_apply_of_isLieChernConnection h hc hW Z).trans
      (liftConn_conj_apply_of_isLieChernConnection h hc0 hW Z).symm
  have h10 : ∀ W Z : oneZeroSpace h.isComplex,
      liftConnBaseChange conn W.1 Z.1 = liftConnBaseChange (lieChernConnection h) W.1 Z.1 := by
    intro W Z
    have hmem : ∀ (c : L →ₗ[ℝ] Module.End ℝ L),
        (∀ x u, c x (J u) = J (c x u)) → liftConnBaseChange c W.1 Z.1 ∈ oneZeroSpace h.isComplex :=
      fun c hJc ↦ by
        rw [mem_oneZeroSpace_iff, ← liftConnBaseChange_J_comm hJc,
          (mem_oneZeroSpace_iff h.isComplex).mp Z.2, map_smul]
    let d : oneZeroSpace h.isComplex :=
      ⟨liftConnBaseChange conn W.1 Z.1 - liftConnBaseChange (lieChernConnection h) W.1 Z.1,
        (oneZeroSpace h.isComplex).sub_mem (hmem conn hc.2.1) (hmem _ hc0.2.1)⟩
    have hnorm : hermitianMetric h.isComplex g d d = 0 := by
      rw [hermitianMetric_def]
      have hm1 := liftConnBaseChange_metric hc.1 W.1 Z.1 (TauCeti.tmulConj L d.1)
      have hm2 := liftConnBaseChange_metric hc0.1 W.1 Z.1 (TauCeti.tmulConj L d.1)
      have heqconj : liftConnBaseChange conn W.1 (TauCeti.tmulConj L d.1) =
          liftConnBaseChange (lieChernConnection h) W.1 (TauCeti.tmulConj L d.1) := by
        have hcW := (tmulConj_mem_zeroOneSpace_iff h.isComplex).mpr W.2
        have h := congrArg (TauCeti.tmulConj L) (h01 _ hcW d)
        rwa [← liftConnBaseChange_tmulConj, ← liftConnBaseChange_tmulConj,
          TauCeti.tmulConj_tmulConj] at h
      have hd_def : d.1 = liftConnBaseChange conn W.1 Z.1 -
          liftConnBaseChange (lieChernConnection h) W.1 Z.1 := rfl
      rw [heqconj] at hm1
      have hd1 : complexBilin g d.1 = complexBilin g (liftConnBaseChange conn W.1 Z.1) -
          complexBilin g (liftConnBaseChange (lieChernConnection h) W.1 Z.1) := by
        rw [hd_def, map_sub]
      rw [hd1, LinearMap.sub_apply]
      linear_combination hm1 - hm2
    have hn0 : normSqOneZero h.isComplex g d = 0 := by simp [normSqOneZero, hnorm]
    exact sub_eq_zero.mp (congrArg Subtype.val ((normSqOneZero_eq_zero_iff h).mp hn0))
  ext x y
  have h1 : liftConnBaseChange conn ((1 : ℂ) ⊗ₜ[ℝ] x) (oneZeroVec h.isComplex y : ℂ ⊗[ℝ] L) =
      liftConnBaseChange (lieChernConnection h) ((1 : ℂ) ⊗ₜ[ℝ] x)
        (oneZeroVec h.isComplex y : ℂ ⊗[ℝ] L) := by
    rw [← projOneZero_add_projZeroOne h.isComplex ((1 : ℂ) ⊗ₜ[ℝ] x), map_add, map_add,
      LinearMap.add_apply, LinearMap.add_apply,
      h10 (projOneZero h.isComplex _) (oneZeroVec h.isComplex y),
      h01 _ (projZeroOne h.isComplex _).2 (oneZeroVec h.isComplex y)]
  rw [coe_oneZeroVec, map_sub, map_sub, liftConnBaseChange_tmul, liftConnBaseChange_tmul,
    liftConnBaseChange_tmul, liftConnBaseChange_tmul, one_mul, one_mul] at h1
  have hre := congrArg (TauCeti.realPart L) h1
  simpa only [map_sub, TauCeti.realPart_tmul, Complex.one_re, Complex.I_re, one_smul, zero_smul,
    sub_zero] using hre

/-- Existence and uniqueness of the Lie-algebraic Chern connection on a finite-dimensional
Hermitian Lie algebra `(L, J, g)`. -/
theorem existsUnique_isLieChernConnection (h : IsHermitianLieAlgebra J g) :
    ∃! conn : L →ₗ[ℝ] Module.End ℝ L, IsLieChernConnection J g conn :=
  ⟨lieChernConnection h, isLieChernConnection_lieChernConnection h,
    fun _ hc ↦ eq_lieChernConnection_of_isLieChernConnection h hc⟩

end ExistenceUniqueness

section ComplexifiedConnectionAndCurvature

variable [FiniteDimensional ℝ L] {J : Module.End ℝ L} {g : LinearMap.BilinForm ℝ L}

/-- The real Lie-algebraic Chern curvature `R(x, y) = [∇_x, ∇_y] - ∇_{[x, y]}`. -/
@[expose] noncomputable def lieChernCurvature (h : IsHermitianLieAlgebra J g) (x y : L) :
    Module.End ℝ L :=
  lieChernConnection h x ∘ₗ lieChernConnection h y -
    lieChernConnection h y ∘ₗ lieChernConnection h x -
    lieChernConnection h ⁅x, y⁆

/-- The complexified Chern connection `∇` on `ℂ ⊗[ℝ] L`. -/
@[expose] noncomputable def chernConnComplex (h : IsHermitianLieAlgebra J g) :
    (ℂ ⊗[ℝ] L) →ₗ[ℂ] Module.End ℂ (ℂ ⊗[ℝ] L) :=
  liftConnBaseChange (lieChernConnection h)

/-- The Chern connection acting on `oneZeroSpace h.isComplex`. -/
@[expose] noncomputable def chernConnOneZero (h : IsHermitianLieAlgebra J g) :
    (ℂ ⊗[ℝ] L) →ₗ[ℂ] Module.End ℂ (oneZeroSpace h.isComplex) where
  toFun X :=
    { toFun := fun Z ↦ ⟨chernConnComplex h X Z.1, by
        rw [mem_oneZeroSpace_iff, chernConnComplex,
          ← liftConnBaseChange_J_comm (isLieChernConnection_lieChernConnection h).2.1,
          (mem_oneZeroSpace_iff h.isComplex).mp Z.2, map_smul]⟩
      map_add' := fun Z₁ Z₂ ↦ Subtype.ext (map_add _ Z₁.1 Z₂.1)
      map_smul' := fun c Z ↦ Subtype.ext (map_smul _ c Z.1) }
  map_add' X₁ X₂ := LinearMap.ext fun Z ↦ Subtype.ext (by
    change chernConnComplex h (X₁ + X₂) Z.1 = chernConnComplex h X₁ Z.1 + chernConnComplex h X₂ Z.1
    simp only [map_add, LinearMap.add_apply])
  map_smul' c X := LinearMap.ext fun Z ↦ Subtype.ext (by
    change chernConnComplex h (c • X) Z.1 = c • chernConnComplex h X Z.1
    simp only [map_smul, LinearMap.smul_apply])

@[simp, grind =]
theorem coe_chernConnOneZero (h : IsHermitianLieAlgebra J g) (X : ℂ ⊗[ℝ] L)
    (Z : oneZeroSpace h.isComplex) :
    (chernConnOneZero h X Z : ℂ ⊗[ℝ] L) = chernConnComplex h X Z.1 := rfl

theorem hermitianMetric_chernConnComplex (h : IsHermitianLieAlgebra J g) (X U V : ℂ ⊗[ℝ] L) :
    complexBilin g (chernConnComplex h X U) V +
      complexBilin g U (chernConnComplex h X V) = 0 :=
  liftConnBaseChange_metric (isLieChernConnection_lieChernConnection h).1 X U V

theorem hermitianMetric_chernConnOneZero (h : IsHermitianLieAlgebra J g) (X : ℂ ⊗[ℝ] L)
    (U V : oneZeroSpace h.isComplex) :
    hermitianMetric h.isComplex g (chernConnOneZero h X U) V +
      hermitianMetric h.isComplex g U (chernConnOneZero h (TauCeti.tmulConj L X) V) = 0 := by
  rw [hermitianMetric_def, hermitianMetric_def, coe_chernConnOneZero, coe_chernConnOneZero]
  change complexBilin g (liftConnBaseChange (lieChernConnection h) X U.1) (TauCeti.tmulConj L V.1) +
    complexBilin g U.1 (TauCeti.tmulConj L (liftConnBaseChange (lieChernConnection h)
      (TauCeti.tmulConj L X) V.1)) = 0
  rw [← liftConnBaseChange_tmulConj, TauCeti.tmulConj_tmulConj]
  exact liftConnBaseChange_metric (isLieChernConnection_lieChernConnection h).1 X U.1
    (TauCeti.tmulConj L V.1)

theorem chernConnOneZero_conj_apply (h : IsHermitianLieAlgebra J g)
    {W : ℂ ⊗[ℝ] L} (hW : W ∈ zeroOneSpace h.isComplex) (Z : oneZeroSpace h.isComplex) :
    chernConnOneZero h W Z = projOneZero h.isComplex ⁅W, (Z : ℂ ⊗[ℝ] L)⁆ :=
  Subtype.ext (liftConn_conj_apply_of_isLieChernConnection h
    (isLieChernConnection_lieChernConnection h) hW Z)

theorem hermitianMetric_chernConnOneZero_left (h : IsHermitianLieAlgebra J g)
    (W Z U : oneZeroSpace h.isComplex) :
    hermitianMetric h.isComplex g (chernConnOneZero h (W : ℂ ⊗[ℝ] L) Z) U =
      -hermitianMetric h.isComplex g Z (projOneZero h.isComplex
        ⁅TauCeti.tmulConj L (W : ℂ ⊗[ℝ] L), (U : ℂ ⊗[ℝ] L)⁆) := by
  have hm := hermitianMetric_chernConnOneZero h (W : ℂ ⊗[ℝ] L) Z U
  rw [chernConnOneZero_conj_apply h ((tmulConj_mem_zeroOneSpace_iff h.isComplex).mpr W.2) U] at hm
  exact eq_neg_of_add_eq_zero_left hm

/-- Complexified Chern curvature operator `R_ℂ(X, Y) = [∇_X, ∇_Y] - ∇_{[X, Y]}` on `ℂ ⊗[ℝ] L`. -/
@[expose] noncomputable def chernCurvComplex (h : IsHermitianLieAlgebra J g) (X Y : ℂ ⊗[ℝ] L) :
    Module.End ℂ (ℂ ⊗[ℝ] L) :=
  chernConnComplex h X ∘ₗ chernConnComplex h Y -
    chernConnComplex h Y ∘ₗ chernConnComplex h X -
    chernConnComplex h ⁅X, Y⁆

/-- The Chern curvature operator `R(Z, \bar W) : End_ℂ(g^{1,0})`. -/
@[expose] noncomputable def chernCurvOp (h : IsHermitianLieAlgebra J g)
    (Z W : oneZeroSpace h.isComplex) : Module.End ℂ (oneZeroSpace h.isComplex) :=
  chernConnOneZero h (Z : ℂ ⊗[ℝ] L) ∘ₗ
      chernConnOneZero h (TauCeti.tmulConj L (W : ℂ ⊗[ℝ] L)) -
    chernConnOneZero h (TauCeti.tmulConj L (W : ℂ ⊗[ℝ] L)) ∘ₗ
      chernConnOneZero h (Z : ℂ ⊗[ℝ] L) -
    chernConnOneZero h ⁅(Z : ℂ ⊗[ℝ] L), TauCeti.tmulConj L (W : ℂ ⊗[ℝ] L)⁆

@[simp, grind =]
theorem coe_chernCurvOp (h : IsHermitianLieAlgebra J g) (Z W U : oneZeroSpace h.isComplex) :
    (chernCurvOp h Z W U : ℂ ⊗[ℝ] L) =
      chernCurvComplex h (Z : ℂ ⊗[ℝ] L) (TauCeti.tmulConj L (W : ℂ ⊗[ℝ] L)) U.1 := rfl

private theorem chernCurvComplex_tmulConj (h : IsHermitianLieAlgebra J g)
    (X Y U : ℂ ⊗[ℝ] L) :
    chernCurvComplex h (TauCeti.tmulConj L X) (TauCeti.tmulConj L Y) (TauCeti.tmulConj L U) =
      TauCeti.tmulConj L (chernCurvComplex h X Y U) := by
  simp only [chernCurvComplex, LinearMap.sub_apply, LinearMap.comp_apply, chernConnComplex,
    ← LieAlgebra.tmulConj_lie, liftConnBaseChange_tmulConj, map_sub]

private theorem chernCurvComplex_skew_metric (h : IsHermitianLieAlgebra J g)
    (X Y U V : ℂ ⊗[ℝ] L) :
    complexBilin g (chernCurvComplex h X Y U) V +
      complexBilin g U (chernCurvComplex h X Y V) = 0 := by
  simp only [chernCurvComplex, LinearMap.sub_apply, LinearMap.comp_apply, map_sub]
  have h1 := hermitianMetric_chernConnComplex h X (chernConnComplex h Y U) V
  have h2 := hermitianMetric_chernConnComplex h Y U (chernConnComplex h X V)
  have h3 := hermitianMetric_chernConnComplex h Y (chernConnComplex h X U) V
  have h4 := hermitianMetric_chernConnComplex h X U (chernConnComplex h Y V)
  have h5 := hermitianMetric_chernConnComplex h ⁅X, Y⁆ U V
  linear_combination h1 - h2 - h3 + h4 - h5

private theorem chernCurvComplex_zeroOne_zeroOne_oneZero (h : IsHermitianLieAlgebra J g)
    {X Y : ℂ ⊗[ℝ] L} (hX : X ∈ zeroOneSpace h.isComplex) (hY : Y ∈ zeroOneSpace h.isComplex)
    (U : oneZeroSpace h.isComplex) :
    chernCurvComplex h X Y U.1 = 0 := by
  have hXY : ⁅X, Y⁆ ∈ zeroOneSpace h.isComplex := (zeroOneSpace h.isComplex).lie_mem hX hY
  have hstep : ∀ A B : ℂ ⊗[ℝ] L, A ∈ zeroOneSpace h.isComplex → B ∈ zeroOneSpace h.isComplex →
      chernConnComplex h A (chernConnComplex h B U.1) =
        (projOneZero h.isComplex ⁅A, ⁅B, U.1⁆⁆ : ℂ ⊗[ℝ] L) := by
    intro A B hA hB
    rw [← coe_chernConnOneZero, ← coe_chernConnOneZero, chernConnOneZero_conj_apply h hA,
      chernConnOneZero_conj_apply h hB U]
    congr 1
    have hsp := projOneZero_add_projZeroOne h.isComplex ⁅B, U.1⁆
    conv_rhs => rw [← hsp]
    rw [lie_add, map_add, projOneZero_zeroOne h.isComplex
      ((zeroOneSpace h.isComplex).lie_mem hA (projZeroOne h.isComplex ⁅B, U.1⁆).2), add_zero]
  rw [chernCurvComplex, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.comp_apply, hstep X Y hX hY, hstep Y X hY hX]
  have hC : chernConnComplex h ⁅X, Y⁆ U.1 =
      (projOneZero h.isComplex ⁅⁅X, Y⁆, U.1⁆ : ℂ ⊗[ℝ] L) := by
    rw [← coe_chernConnOneZero, chernConnOneZero_conj_apply h hXY U]
  rw [hC]
  have hsub : (projOneZero h.isComplex ⁅X, ⁅Y, U.1⁆⁆ : ℂ ⊗[ℝ] L) -
      (projOneZero h.isComplex ⁅Y, ⁅X, U.1⁆⁆ : ℂ ⊗[ℝ] L) -
      (projOneZero h.isComplex ⁅⁅X, Y⁆, U.1⁆ : ℂ ⊗[ℝ] L) =
      (projOneZero h.isComplex (⁅X, ⁅Y, U.1⁆⁆ - ⁅Y, ⁅X, U.1⁆⁆ - ⁅⁅X, Y⁆, U.1⁆) : ℂ ⊗[ℝ] L) := by
    simp only [map_sub]; rfl
  rw [hsub]
  have hjac : ⁅X, ⁅Y, U.1⁆⁆ - ⁅Y, ⁅X, U.1⁆⁆ - ⁅⁅X, Y⁆, U.1⁆ = 0 := by rw [leibniz_lie]; abel
  rw [hjac, map_zero, ZeroMemClass.coe_zero]

private theorem chernCurvComplex_oneZero_oneZero_oneZero (h : IsHermitianLieAlgebra J g)
    {X Y : ℂ ⊗[ℝ] L} (hX : X ∈ oneZeroSpace h.isComplex) (hY : Y ∈ oneZeroSpace h.isComplex)
    (U : oneZeroSpace h.isComplex) :
    chernCurvComplex h X Y U.1 = 0 := by
  have hmem : chernCurvComplex h X Y U.1 ∈ oneZeroSpace h.isComplex := by
    change chernConnComplex h X (chernConnComplex h Y U.1) -
        chernConnComplex h Y (chernConnComplex h X U.1) -
        chernConnComplex h ⁅X, Y⁆ U.1 ∈ oneZeroSpace h.isComplex
    exact (oneZeroSpace h.isComplex).sub_mem ((oneZeroSpace h.isComplex).sub_mem
      (chernConnOneZero h X (chernConnOneZero h Y U)).2
      (chernConnOneZero h Y (chernConnOneZero h X U)).2)
      (chernConnOneZero h ⁅X, Y⁆ U).2
  let A : oneZeroSpace h.isComplex := ⟨chernCurvComplex h X Y U.1, hmem⟩
  have hn : hermitianMetric h.isComplex g A A = 0 := by
    rw [hermitianMetric_def]
    have hskew := chernCurvComplex_skew_metric h X Y U.1 (TauCeti.tmulConj L (A : ℂ ⊗[ℝ] L))
    have hconj0 : chernCurvComplex h X Y (TauCeti.tmulConj L (A : ℂ ⊗[ℝ] L)) = 0 := by
      have hc := congrArg (TauCeti.tmulConj L)
        (chernCurvComplex_zeroOne_zeroOne_oneZero h
          ((tmulConj_mem_zeroOneSpace_iff h.isComplex).mpr hX)
          ((tmulConj_mem_zeroOneSpace_iff h.isComplex).mpr hY) A)
      rwa [← chernCurvComplex_tmulConj, TauCeti.tmulConj_tmulConj, TauCeti.tmulConj_tmulConj,
        map_zero] at hc
    rwa [hconj0, map_zero, add_zero] at hskew
  have hn0 : normSqOneZero h.isComplex g A = 0 := by simp [normSqOneZero, hn]
  exact congrArg Subtype.val ((normSqOneZero_eq_zero_iff h).mp hn0)

private theorem chernCurvComplex_base_apply_eq (h : IsHermitianLieAlgebra J g) (x y u : L) :
    chernCurvComplex h ((1 : ℂ) ⊗ₜ[ℝ] x) ((1 : ℂ) ⊗ₜ[ℝ] y) ((1 : ℂ) ⊗ₜ[ℝ] u) =
      (1 : ℂ) ⊗ₜ[ℝ] (lieChernCurvature h x y u) := by
  simp [chernCurvComplex, chernConnComplex, lieChernCurvature, TensorProduct.tmul_sub]

/-- Vanishing of the real Chern curvature is equivalent to vanishing of the `(1,0)` curvature
operator `chernCurvOp`. -/
theorem lieChernCurvature_eq_zero_iff_chernCurvOp_eq_zero (h : IsHermitianLieAlgebra J g) :
    lieChernCurvature h = 0 ↔ ∀ Z W : oneZeroSpace h.isComplex, chernCurvOp h Z W = 0 := by
  constructor
  · intro hR Z W
    ext U
    rw [coe_chernCurvOp]
    have hR0 : ∀ X Y V : ℂ ⊗[ℝ] L, chernCurvComplex h X Y V = 0 := by
      intro X Y V
      induction X using TensorProduct.inductionOn with
      | tmul a x =>
        induction Y using TensorProduct.inductionOn with
        | tmul b y =>
          induction V using TensorProduct.inductionOn with
          | tmul c v =>
            have h1 : chernCurvComplex h (a ⊗ₜ[ℝ] x) (b ⊗ₜ[ℝ] y) (c ⊗ₜ[ℝ] v) =
                (a * b * c) • chernCurvComplex h ((1 : ℂ) ⊗ₜ[ℝ] x) ((1 : ℂ) ⊗ₜ[ℝ] y)
                  ((1 : ℂ) ⊗ₜ[ℝ] v) := by
              have habc₁ : a * (b * c) = a * b * c := by ring
              have habc₂ : b * (a * c) = a * b * c := by ring
              simp only [chernCurvComplex, LinearMap.sub_apply, LinearMap.comp_apply,
                chernConnComplex, LieAlgebra.ExtendScalars.bracket_tmul,
                liftConnBaseChange_tmul, smul_sub, TensorProduct.smul_tmul',
                smul_eq_mul, mul_one, habc₁, habc₂]
            rw [h1, chernCurvComplex_base_apply_eq, hR]; simp
          | add V₁ V₂ hv₁ hv₂ => simp only [map_add, hv₁, hv₂, add_zero]
        | add Y₁ Y₂ hy₁ hy₂ =>
          simp only [chernCurvComplex, map_add, LinearMap.sub_apply, LinearMap.comp_apply,
            LinearMap.add_apply, lie_add] at hy₁ hy₂ ⊢
          have hsum := congrArg₂ (· + ·) hy₁ hy₂; rw [add_zero] at hsum
          abel_nf at hsum ⊢; exact hsum
      | add X₁ X₂ hx₁ hx₂ =>
        simp only [chernCurvComplex, map_add, LinearMap.sub_apply, LinearMap.comp_apply,
          LinearMap.add_apply, add_lie] at hx₁ hx₂ ⊢
        have hsum := congrArg₂ (· + ·) hx₁ hx₂; rw [add_zero] at hsum
        abel_nf at hsum ⊢; exact hsum
    exact hR0 Z.1 (TauCeti.tmulConj L W.1) U.1
  · intro hOp
    have hR10 : ∀ Z W U : oneZeroSpace h.isComplex,
        chernCurvComplex h (Z : ℂ ⊗[ℝ] L) (TauCeti.tmulConj L (W : ℂ ⊗[ℝ] L)) U.1 = 0 :=
      fun Z W U ↦ by
        simpa [coe_chernCurvOp] using congrArg Subtype.val (LinearMap.congr_fun (hOp Z W) U)
    have hR_all10 : ∀ X Y : ℂ ⊗[ℝ] L, ∀ U : oneZeroSpace h.isComplex,
        chernCurvComplex h X Y U.1 = 0 := by
      have hlinX : ∀ X₁ X₂ Y V : ℂ ⊗[ℝ] L, chernCurvComplex h (X₁ + X₂) Y V =
          chernCurvComplex h X₁ Y V + chernCurvComplex h X₂ Y V := fun X₁ X₂ Y V ↦ by
        simp only [chernCurvComplex, map_add, LinearMap.sub_apply, LinearMap.comp_apply,
          LinearMap.add_apply, add_lie]
        abel
      have hlinY : ∀ X Y₁ Y₂ V : ℂ ⊗[ℝ] L, chernCurvComplex h X (Y₁ + Y₂) V =
          chernCurvComplex h X Y₁ V + chernCurvComplex h X Y₂ V := fun X Y₁ Y₂ V ↦ by
        simp only [chernCurvComplex, map_add, LinearMap.sub_apply, LinearMap.comp_apply,
          LinearMap.add_apply, lie_add]
        abel
      have hantisym : ∀ X Y V : ℂ ⊗[ℝ] L,
          chernCurvComplex h X Y V = -chernCurvComplex h Y X V := fun X Y V ↦ by
        simp only [chernCurvComplex, LinearMap.sub_apply, LinearMap.comp_apply]
        rw [← lie_skew Y X, map_neg, LinearMap.neg_apply]
        abel
      intro X Y U
      rw [← projOneZero_add_projZeroOne h.isComplex X, hlinX,
        ← projOneZero_add_projZeroOne h.isComplex Y, hlinY, hlinY]
      obtain ⟨wX, hwX⟩ : ∃ wX : oneZeroSpace h.isComplex,
          (projZeroOne h.isComplex X : ℂ ⊗[ℝ] L) = TauCeti.tmulConj L wX.1 :=
        ⟨⟨TauCeti.tmulConj L (projZeroOne h.isComplex X : ℂ ⊗[ℝ] L),
          (tmulConj_mem_oneZeroSpace_iff h.isComplex).mpr (projZeroOne h.isComplex X).2⟩,
          (TauCeti.tmulConj_tmulConj L _).symm⟩
      obtain ⟨wY, hwY⟩ : ∃ wY : oneZeroSpace h.isComplex,
          (projZeroOne h.isComplex Y : ℂ ⊗[ℝ] L) = TauCeti.tmulConj L wY.1 :=
        ⟨⟨TauCeti.tmulConj L (projZeroOne h.isComplex Y : ℂ ⊗[ℝ] L),
          (tmulConj_mem_oneZeroSpace_iff h.isComplex).mpr (projZeroOne h.isComplex Y).2⟩,
          (TauCeti.tmulConj_tmulConj L _).symm⟩
      rw [hwX, hwY, chernCurvComplex_oneZero_oneZero_oneZero h (projOneZero h.isComplex X).2
          (projOneZero h.isComplex Y).2 U,
        hR10 (projOneZero h.isComplex X) wY U,
        hantisym (TauCeti.tmulConj L wX.1) (projOneZero h.isComplex Y) U.1,
        hR10 (projOneZero h.isComplex Y) wX U,
        chernCurvComplex_zeroOne_zeroOne_oneZero h
          ((tmulConj_mem_zeroOneSpace_iff h.isComplex).mpr wX.2)
          ((tmulConj_mem_zeroOneSpace_iff h.isComplex).mpr wY.2) U]
      simp
    have hR_all : ∀ X Y V : ℂ ⊗[ℝ] L, chernCurvComplex h X Y V = 0 := fun X Y V ↦ by
      rw [← projOneZero_add_projZeroOne h.isComplex V, map_add,
        hR_all10 X Y (projOneZero h.isComplex V), zero_add,
        ← TauCeti.tmulConj_tmulConj L (projZeroOne h.isComplex V : ℂ ⊗[ℝ] L),
        ← projOneZero_conj_coe]
      have hc := congrArg (TauCeti.tmulConj L) (hR_all10 (TauCeti.tmulConj L X)
        (TauCeti.tmulConj L Y) (projOneZero h.isComplex (TauCeti.tmulConj L V)))
      rwa [← chernCurvComplex_tmulConj, TauCeti.tmulConj_tmulConj, TauCeti.tmulConj_tmulConj,
        map_zero] at hc
    ext x y u
    have h1 := congrArg (TauCeti.realPart L) (hR_all ((1 : ℂ) ⊗ₜ x) ((1 : ℂ) ⊗ₜ y) ((1 : ℂ) ⊗ₜ u))
    rw [chernCurvComplex_base_apply_eq] at h1
    simpa using h1

/-- The four-tensor Chern curvature `R(Z, \bar W, U, \bar V) = h(R(Z, \bar W) U, V)`. -/
@[expose] noncomputable def chernCurv4 (h : IsHermitianLieAlgebra J g)
    (Z W U V : oneZeroSpace h.isComplex) : ℂ :=
  hermitianMetric h.isComplex g (chernCurvOp h Z W U) V

section ChernCurv4API

variable (h : IsHermitianLieAlgebra J g)

theorem chernCurv4_def (Z W U V : oneZeroSpace h.isComplex) :
    chernCurv4 h Z W U V = hermitianMetric h.isComplex g (chernCurvOp h Z W U) V := rfl

theorem chernCurvOp_add_left (Z₁ Z₂ W : oneZeroSpace h.isComplex) :
    chernCurvOp h (Z₁ + Z₂) W = chernCurvOp h Z₁ W + chernCurvOp h Z₂ W := by
  ext U
  have hadd : ∀ A B : oneZeroSpace h.isComplex, (↑(A + B) : ℂ ⊗[ℝ] L) = ↑A + ↑B :=
    fun _ _ ↦ rfl
  simp only [LinearMap.add_apply, hadd, coe_chernCurvOp, chernCurvComplex, map_add, add_lie,
    LinearMap.sub_apply, LinearMap.comp_apply]
  abel

theorem chernCurvOp_smul_left (c : ℂ) (Z W : oneZeroSpace h.isComplex) :
    chernCurvOp h (c • Z) W = c • chernCurvOp h Z W := by
  ext U
  simp only [chernCurvOp, LinearMap.smul_apply, SetLike.val_smul, map_smul, smul_lie,
    LinearMap.sub_apply, LinearMap.comp_apply, smul_sub]

theorem chernCurvOp_add_right (Z W₁ W₂ : oneZeroSpace h.isComplex) :
    chernCurvOp h Z (W₁ + W₂) = chernCurvOp h Z W₁ + chernCurvOp h Z W₂ := by
  ext U
  have hadd : ∀ A B : oneZeroSpace h.isComplex, (↑(A + B) : ℂ ⊗[ℝ] L) = ↑A + ↑B :=
    fun _ _ ↦ rfl
  simp only [LinearMap.add_apply, hadd, coe_chernCurvOp, chernCurvComplex, map_add, lie_add,
    LinearMap.sub_apply, LinearMap.comp_apply]
  abel

theorem chernCurvOp_smul_right (c : ℂ) (Z W : oneZeroSpace h.isComplex) :
    chernCurvOp h Z (c • W) = star c • chernCurvOp h Z W := by
  ext U
  simp only [chernCurvOp, LinearMap.smul_apply, SetLike.val_smul, map_smulₛₗ, lie_smul,
    starRingEnd_apply, RingHom.id_apply, LinearMap.sub_apply, LinearMap.comp_apply, smul_sub]

@[simp] theorem chernCurv4_add_one (Z₁ Z₂ W U V : oneZeroSpace h.isComplex) :
    chernCurv4 h (Z₁ + Z₂) W U V = chernCurv4 h Z₁ W U V + chernCurv4 h Z₂ W U V := by
  simp [chernCurv4, chernCurvOp_add_left]

@[simp] theorem chernCurv4_smul_one (c : ℂ) (Z W U V : oneZeroSpace h.isComplex) :
    chernCurv4 h (c • Z) W U V = c * chernCurv4 h Z W U V := by
  simp [chernCurv4, chernCurvOp_smul_left]

@[simp] theorem chernCurv4_add_two (Z W₁ W₂ U V : oneZeroSpace h.isComplex) :
    chernCurv4 h Z (W₁ + W₂) U V = chernCurv4 h Z W₁ U V + chernCurv4 h Z W₂ U V := by
  simp [chernCurv4, chernCurvOp_add_right]

@[simp] theorem chernCurv4_smul_two (c : ℂ) (Z W U V : oneZeroSpace h.isComplex) :
    chernCurv4 h Z (c • W) U V = star c * chernCurv4 h Z W U V := by
  simp [chernCurv4, chernCurvOp_smul_right]

@[simp] theorem chernCurv4_add_three (Z W U₁ U₂ V : oneZeroSpace h.isComplex) :
    chernCurv4 h Z W (U₁ + U₂) V = chernCurv4 h Z W U₁ V + chernCurv4 h Z W U₂ V := by
  simp [chernCurv4]

@[simp] theorem chernCurv4_smul_three (c : ℂ) (Z W U V : oneZeroSpace h.isComplex) :
    chernCurv4 h Z W (c • U) V = c * chernCurv4 h Z W U V := by
  simp [chernCurv4]

@[simp] theorem chernCurv4_add_four (Z W U V₁ V₂ : oneZeroSpace h.isComplex) :
    chernCurv4 h Z W U (V₁ + V₂) = chernCurv4 h Z W U V₁ + chernCurv4 h Z W U V₂ := by
  simp [chernCurv4]

@[simp] theorem chernCurv4_smul_four (c : ℂ) (Z W U V : oneZeroSpace h.isComplex) :
    chernCurv4 h Z W U (c • V) = star c * chernCurv4 h Z W U V := by
  simp [chernCurv4]

theorem chernCurv4_conj_symm (Z W U V : oneZeroSpace h.isComplex) :
    chernCurv4 h Z W U V = star (chernCurv4 h W Z V U) := by
  rw [chernCurv4_def, chernCurv4_def,
    ← hermitianMetric_conj_symm h.isSymm (chernCurvOp h W Z V) U, hermitianMetric_def,
    hermitianMetric_def, coe_chernCurvOp]
  have hskew := chernCurvComplex_skew_metric h (Z : ℂ ⊗[ℝ] L) (TauCeti.tmulConj L W.1) U.1
    (TauCeti.tmulConj L V.1)
  have hconj := congrArg (TauCeti.tmulConj L) (coe_chernCurvOp h W Z V)
  rw [← chernCurvComplex_tmulConj, TauCeti.tmulConj_tmulConj] at hconj
  have hanti : chernCurvComplex h (TauCeti.tmulConj L W.1) Z.1 (TauCeti.tmulConj L V.1) =
      -chernCurvComplex h Z.1 (TauCeti.tmulConj L W.1) (TauCeti.tmulConj L V.1) := by
    simp only [chernCurvComplex, LinearMap.sub_apply, LinearMap.comp_apply]
    rw [← lie_skew Z.1 (TauCeti.tmulConj L W.1), map_neg, LinearMap.neg_apply]
    abel
  rw [hanti] at hconj
  rw [hconj, map_neg]
  exact eq_neg_of_add_eq_zero_left hskew

theorem chernCurv4_self_im (Z : oneZeroSpace h.isComplex) :
    (chernCurv4 h Z Z Z Z).im = 0 :=
  Complex.conj_eq_iff_im.mp (chernCurv4_conj_symm h Z Z Z Z).symm

/-- Vanishing of the real Chern curvature is equivalent to vanishing of the four-tensor
`chernCurv4`. -/
theorem lieChernCurvature_eq_zero_iff_chernCurv4_eq_zero :
    lieChernCurvature h = 0 ↔
      ∀ Z W U V : oneZeroSpace h.isComplex, chernCurv4 h Z W U V = 0 := by
  rw [lieChernCurvature_eq_zero_iff_chernCurvOp_eq_zero]
  refine ⟨fun hOp Z W U V ↦ by simp [chernCurv4, hOp Z W], fun h4 Z W ↦ ?_⟩
  ext U
  have hn : normSqOneZero h.isComplex g (chernCurvOp h Z W U) = 0 := by
    rw [normSqOneZero, ← chernCurv4_def, h4 Z W U (chernCurvOp h Z W U), Complex.zero_re]
  exact congrArg Subtype.val ((normSqOneZero_eq_zero_iff h).mp hn)

end ChernCurv4API

end ComplexifiedConnectionAndCurvature

/-! #### Symmetrized Curvature Tensor, Chern HSC, and Polarization Eq. (5) -/

private lemma sesq_eq_zero_of_diag_eq_zero {E : Type*} [AddCommGroup E] [Module ℂ E]
    (Q : E → E → ℂ)
    (hadd₁ : ∀ x y z, Q (x + y) z = Q x z + Q y z)
    (hsmul₁ : ∀ c x y, Q (c • x) y = c * Q x y)
    (hadd₂ : ∀ x y z, Q x (y + z) = Q x y + Q x z)
    (hsmul₂ : ∀ c x y, Q x (c • y) = star c * Q x y)
    (hdiag : ∀ x, Q x x = 0) (x y : E) : Q x y = 0 := by
  have h1 := hdiag (x + y)
  have h2 := hdiag (x - y)
  have h3 := hdiag (x + Complex.I • y)
  have h4 := hdiag (x - Complex.I • y)
  have hsub : ∀ a b, Q (a - b) (a - b) = Q a a - Q a b - Q b a + Q b b := fun a b ↦ by
    have hneg : ∀ u v, Q (-u) v = -Q u v := fun u v ↦ by simpa using hsmul₁ (-1) u v
    have hneg₂ : ∀ u v, Q u (-v) = -Q u v := fun u v ↦ by simpa using hsmul₂ (-1) u v
    rw [sub_eq_add_neg, hadd₁, hadd₂, hadd₂, hneg, hneg₂, hneg₂, hneg]; ring
  rw [hadd₁, hadd₂, hadd₂, hdiag x, hdiag y, zero_add, add_zero] at h1
  rw [hsub x y, hdiag x, hdiag y] at h2
  rw [hadd₁, hadd₂, hadd₂, hsmul₁, hsmul₂, hsmul₁, hsmul₂, hdiag x, hdiag y] at h3
  rw [hsub x (Complex.I • y), hsmul₁, hsmul₂, hsmul₁, hsmul₂, hdiag x, hdiag y] at h4
  have hI : star Complex.I = -Complex.I := by simp
  rw [hI] at h3 h4
  have hsum : (4 : ℂ) * Q x y = 0 := by
    linear_combination h1 - h2 + Complex.I * (h3 - h4) + 2 * (Q x y - Q y x) * Complex.I_sq
  exact (mul_eq_zero.mp hsum).resolve_left (by norm_num)

section ConstantChernHSC

variable [FiniteDimensional ℝ L] {J : Module.End ℝ L} {g : LinearMap.BilinForm ℝ L}
variable (h : IsHermitianLieAlgebra J g)

/-- The symmetrized Chern curvature four-tensor. -/
@[expose] noncomputable def symmChernCurv4 (Z W U V : oneZeroSpace h.isComplex) : ℂ :=
  (4 : ℂ)⁻¹ * (chernCurv4 h Z W U V + chernCurv4 h U W Z V +
    chernCurv4 h Z V U W + chernCurv4 h U V Z W)

theorem symmChernCurv4_def (Z W U V : oneZeroSpace h.isComplex) :
    symmChernCurv4 h Z W U V = (4 : ℂ)⁻¹ * (chernCurv4 h Z W U V + chernCurv4 h U W Z V +
      chernCurv4 h Z V U W + chernCurv4 h U V Z W) := rfl

theorem symmChernCurv4_symm_left (Z W U V : oneZeroSpace h.isComplex) :
    symmChernCurv4 h Z W U V = symmChernCurv4 h U W Z V := by
  simp only [symmChernCurv4_def]; ring

theorem symmChernCurv4_symm_right (Z W U V : oneZeroSpace h.isComplex) :
    symmChernCurv4 h Z W U V = symmChernCurv4 h Z V U W := by
  simp only [symmChernCurv4_def]; ring

@[simp] theorem symmChernCurv4_diag (Z : oneZeroSpace h.isComplex) :
    symmChernCurv4 h Z Z Z Z = chernCurv4 h Z Z Z Z := by
  simp only [symmChernCurv4_def]; ring

/-- The Chern holomorphic sectional curvature `H(Z) = Re(R(Z, \bar Z, Z, \bar Z)) / |Z|^4`. -/
@[expose] noncomputable def chernHSC (Z : oneZeroSpace h.isComplex) : ℝ :=
  (chernCurv4 h Z Z Z Z).re / (normSqOneZero h.isComplex g Z) ^ 2

theorem chernHSC_def (Z : oneZeroSpace h.isComplex) :
    chernHSC h Z = (chernCurv4 h Z Z Z Z).re / (normSqOneZero h.isComplex g Z) ^ 2 := rfl

theorem chernHSC_smul {c : ℂ} (hc : c ≠ 0) (Z : oneZeroSpace h.isComplex) :
    chernHSC h (c • Z) = chernHSC h Z := by
  rw [chernHSC_def, chernHSC_def, chernCurv4_smul_one, chernCurv4_smul_two, chernCurv4_smul_three,
    chernCurv4_smul_four, normSqOneZero_smul]
  have hmul : c * (star c * (c * (star c * chernCurv4 h Z Z Z Z))) =
      ((Complex.normSq c ^ 2 : ℝ) : ℂ) * chernCurv4 h Z Z Z Z := by
    have hns : c * star c = (Complex.normSq c : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj]
    rw [Complex.ofReal_pow, ← hns]; ring
  rw [hmul, Complex.re_ofReal_mul, mul_pow]
  have hns0 : Complex.normSq c ≠ 0 := (Complex.normSq_pos.mpr hc).ne'
  field_simp [hns0]

/-- `(L, J, g)` has constant Chern HSC `c : ℝ` if `chernHSC h Z = c` for all `Z ≠ 0`. -/
@[expose] def HasConstChernHSC (c : ℝ) : Prop :=
  ∀ Z : oneZeroSpace h.isComplex, Z ≠ 0 → chernHSC h Z = c

/-- `(L, J, g)` has constant Chern HSC if `∃ c, HasConstChernHSC h c`. -/
@[expose] def HasConstantChernHSC : Prop :=
  ∃ c : ℝ, HasConstChernHSC h c

/-- **Polarization characterization**: `(L, J, g)` has constant Chern HSC `c` if and only if
`symmChernCurv4 h Z W U V = (c / 2) * (h(Z, W) h(U, V) + h(Z, V) h(U, W))`. -/
theorem hasConstChernHSC_iff_symmChernCurv4 (c : ℝ) :
    HasConstChernHSC h c ↔
      ∀ Z W U V : oneZeroSpace h.isComplex,
        symmChernCurv4 h Z W U V =
          ((c / 2 : ℝ) : ℂ) * (hermitianMetric h.isComplex g Z W *
              hermitianMetric h.isComplex g U V +
            hermitianMetric h.isComplex g Z V * hermitianMetric h.isComplex g U W) := by
  let T : oneZeroSpace h.isComplex → oneZeroSpace h.isComplex →
      oneZeroSpace h.isComplex → oneZeroSpace h.isComplex → ℂ :=
    fun Z W U V ↦ symmChernCurv4 h Z W U V -
      ((c / 2 : ℝ) : ℂ) * (hermitianMetric h.isComplex g Z W *
          hermitianMetric h.isComplex g U V +
        hermitianMetric h.isComplex g Z V * hermitianMetric h.isComplex g U W)
  have hT_diag : ∀ Z : oneZeroSpace h.isComplex,
      T Z Z Z Z = chernCurv4 h Z Z Z Z -
        ((c * (normSqOneZero h.isComplex g Z) ^ 2 : ℝ) : ℂ) := fun Z ↦ by
    simp only [T, symmChernCurv4_diag, ← coe_normSqOneZero_eq_hermitianMetric h.isSymm Z]
    push_cast; ring
  have hdiag_iff : HasConstChernHSC h c ↔ ∀ Z : oneZeroSpace h.isComplex, T Z Z Z Z = 0 := by
    refine ⟨fun hconst Z ↦ ?_, fun htz Z hZ ↦ ?_⟩
    · rw [hT_diag]
      by_cases hZ0 : Z = 0
      · subst hZ0; simp [chernCurv4, normSqOneZero]
      · have hhc := hconst Z hZ0
        rw [chernHSC_def] at hhc
        have hns0 : (normSqOneZero h.isComplex g Z) ^ 2 ≠ 0 :=
          pow_ne_zero 2 (normSqOneZero_pos_of_ne_zero h hZ0).ne'
        exact sub_eq_zero.mpr (Complex.ext ((div_eq_iff hns0).mp hhc) (chernCurv4_self_im h Z))
    · have hz := htz Z
      rw [hT_diag, sub_eq_zero] at hz
      have hre := congrArg Complex.re hz
      simp only [Complex.ofReal_re] at hre
      rw [chernHSC_def, hre]
      have hns0 : normSqOneZero h.isComplex g Z ≠ 0 := (normSqOneZero_pos_of_ne_zero h hZ).ne'
      field_simp [hns0]
  rw [hdiag_iff]
  refine ⟨fun hTZ Z W U V ↦ sub_eq_zero.mp ?_, fun hT Z ↦ sub_eq_zero.mpr (hT Z Z Z Z)⟩
  have hT_add₁ : ∀ A B W U V, T (A + B) W U V = T A W U V + T B W U V := fun A B W U V ↦ by
    simp only [T, symmChernCurv4_def, chernCurv4_add_one, chernCurv4_add_three,
      hermitianMetric_add_left]; ring
  have hT_smul₁ : ∀ s A W U V, T (s • A) W U V = s * T A W U V := fun s A W U V ↦ by
    simp only [T, symmChernCurv4_def, chernCurv4_smul_one, chernCurv4_smul_three,
      hermitianMetric_smul_left]; ring
  have hT_add₂ : ∀ Z A B U V, T Z (A + B) U V = T Z A U V + T Z B U V := fun Z A B U V ↦ by
    simp only [T, symmChernCurv4_def, chernCurv4_add_two, chernCurv4_add_four,
      hermitianMetric_add_right]; ring
  have hT_smul₂ : ∀ s Z A U V, T Z (s • A) U V = star s * T Z A U V := fun s Z A U V ↦ by
    simp only [T, symmChernCurv4_def, chernCurv4_smul_two, chernCurv4_smul_four,
      hermitianMetric_smul_right]; ring
  have hT_add₃ : ∀ Z W A B V, T Z W (A + B) V = T Z W A V + T Z W B V := fun Z W A B V ↦ by
    simp only [T, symmChernCurv4_def, chernCurv4_add_one, chernCurv4_add_three,
      hermitianMetric_add_left]; ring
  have hT_smul₃ : ∀ s Z W A V, T Z W (s • A) V = s * T Z W A V := fun s Z W A V ↦ by
    simp only [T, symmChernCurv4_def, chernCurv4_smul_one, chernCurv4_smul_three,
      hermitianMetric_smul_left]; ring
  have hT_add₄ : ∀ Z W U A B, T Z W U (A + B) = T Z W U A + T Z W U B := fun Z W U A B ↦ by
    simp only [T, symmChernCurv4_def, chernCurv4_add_two, chernCurv4_add_four,
      hermitianMetric_add_right]; ring
  have hT_smul₄ : ∀ s Z W U A, T Z W U (s • A) = star s * T Z W U A := fun s Z W U A ↦ by
    simp only [T, symmChernCurv4_def, chernCurv4_smul_two, chernCurv4_smul_four,
      hermitianMetric_smul_right]; ring
  have hT_sym13 : ∀ A B C D, T A B C D = T C B A D := fun A B C D ↦ by
    simp only [T, symmChernCurv4_symm_left h A B C D]; ring
  have hT_sym24 : ∀ A B C D, T A B C D = T A D C B := fun A B C D ↦ by
    simp only [T, symmChernCurv4_symm_right h A B C D]; ring
  have hT_XXYY : ∀ X Y : oneZeroSpace h.isComplex, T X X Y Y = 0 := fun X Y ↦ by
    have hexpand : ∀ z : ℂ, T (X + z • Y) (X + z • Y) (X + z • Y) (X + z • Y) =
        T X X X X + 2 * z * T Y X X X + 2 * star z * T X Y X X +
          z ^ 2 * T Y X Y X + (star z) ^ 2 * T X Y X Y + 4 * z * star z * T X X Y Y +
          2 * z ^ 2 * star z * T Y X Y Y + 2 * z * (star z) ^ 2 * T X Y Y Y +
          z ^ 2 * (star z) ^ 2 * T Y Y Y Y := fun z ↦ by
      simp only [hT_add₁, hT_add₂, hT_add₃, hT_add₄, hT_smul₁, hT_smul₂, hT_smul₃, hT_smul₄,
        hT_sym24 X X X Y, hT_sym13 X X Y X, hT_sym24 X Y Y X, hT_sym13 Y X X Y,
        (hT_sym13 Y Y X X).trans (hT_sym24 X Y Y X), hT_sym13 Y Y X Y, hT_sym24 Y Y Y X]
      ring
    have h1 := hTZ (X + (1 : ℂ) • Y)
    have h2 := hTZ (X + (-1 : ℂ) • Y)
    have h3 := hTZ (X + Complex.I • Y)
    have h4 := hTZ (X + (-Complex.I) • Y)
    have hI : star Complex.I = -Complex.I := by simp
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have hnI2 : (-Complex.I) ^ 2 = -1 := by rw [neg_sq, Complex.I_sq]
    have hIc : Complex.I * (-Complex.I) = 1 := by rw [mul_neg, Complex.I_mul_I, neg_neg]
    rw [hexpand 1, hTZ X, hTZ Y] at h1
    rw [hexpand (-1), hTZ X, hTZ Y] at h2
    rw [hexpand Complex.I, hTZ X, hTZ Y] at h3
    rw [hexpand (-Complex.I), hTZ X, hTZ Y] at h4
    simp only [star_one, star_neg, one_pow, neg_sq] at h1 h2
    rw [hI, hI2, hnI2] at h3
    rw [star_neg, hI, neg_neg, hnI2, hI2] at h4
    have hsum : (16 : ℂ) * T X X Y Y = 0 := by
      linear_combination h1 + h2 + h3 + h4 - 8 * T X X Y Y * hIc
    exact (mul_eq_zero.mp hsum).resolve_left (by norm_num)
  have hT_ZWYY : ∀ Z W Y : oneZeroSpace h.isComplex, T Z W Y Y = 0 := fun Z W Y ↦
    sesq_eq_zero_of_diag_eq_zero (fun A B ↦ T A B Y Y)
      (fun A B C ↦ hT_add₁ A B C Y Y) (fun s A B ↦ hT_smul₁ s A B Y Y)
      (fun A B C ↦ hT_add₂ A B C Y Y) (fun s A B ↦ hT_smul₂ s A B Y Y)
      (fun X ↦ hT_XXYY X Y) Z W
  exact sesq_eq_zero_of_diag_eq_zero (fun A B ↦ T Z W A B)
    (fun A B C ↦ hT_add₃ Z W A B C) (fun s A B ↦ hT_smul₃ s Z W A B)
    (fun A B C ↦ hT_add₄ Z W A B C) (fun s A B ↦ hT_smul₄ s Z W A B)
    (fun Y ↦ hT_ZWYY Z W Y) U V

end ConstantChernHSC

end ChernConnection

end Papers.arxiv_2610_34820
