module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thai Hung Le, "Breaking ACDGV MinRank
   Gabidulin encryption schemes over matrix codes", arXiv:2608.03328 (v2),
   https://arxiv.org/abs/2608.03328v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Finite.MooreMatrix
public import PaperLib.FieldTheory.Finite.SubfieldLattice
public import PaperLib.InformationTheory.Coding.Gabidulin
public import PaperLib.InformationTheory.Coding.RankMetric
public import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Preliminaries for Breaking ACDGV MinRank Gabidulin Encryption Schemes

Formalizes Section 2 (`article_asiacrypt.tex:140-381`) of *Breaking ACDGV MinRank Gabidulin
encryption schemes over matrix codes* (`arXiv:2608.03328v2`):

* Vectorization `vecMat` and reshaping `matVec = vecMat⁻¹` (`article_asiacrypt.tex:153-159`), plus
  entrywise Frobenius `frobPowVec` and `frobPowMat` (`article_asiacrypt.tex:160-161`).
* Matrix code equivalence `IsMatrixCodeEquiv` (`article_asiacrypt.tex:162-165`), basis-change
  left-equivalence of matrix Gabidulin codes (`article_asiacrypt.tex:225-227`), left stabilizer
  algebra `leftStabilizer`, and the `n' ≤ k` combinatorial-distinguisher degeneracy
  (`article_asiacrypt.tex:327-331`).
* General linear group and Grassmannian cardinalities (`article_asiacrypt.tex:166-193`).
* Overbeck's Frobenius sum `frobeniusSum` and exact dimension formula
  `finrank_frobeniusSum_gabidulinCode` (`article_asiacrypt.tex:234-260`).
* Random Rows and Columns (`RRC`) transformation (Definition 1, `article_asiacrypt.tex:279-284`),
  the `EGMC(k, m, n, ℓ₁, ℓ₂)` sample space and `PMF` distribution (`egmcDistribution`, Definition 2,
  `def:egmc_distribution`, `article_asiacrypt.tex:288-296`), and the EGMC-Indistinguishability and
  EGMC-Search problems (Definitions 3 and 4, `article_asiacrypt.tex:298-306`).

## Main declarations

* `vecMat`, `matVec`, `frobPowVec`, `frobPowMat`.
* `compressMap`, `IsMatrixCodeEquiv`, `leftEquiv_matrixGabidulinCode`, `leftStabilizer`,
  `finrank_leftStabilizer_top`, `matrixGabidulinCode_eq_top_of_le`.
* `card_GL_fin`, `card_grassmannian`.
* `frobeniusSum`, `frobeniusSum_gabidulinCode`, `finrank_frobeniusSum_gabidulinCode`.
* `blockEmbed`, `rowTrunc`, `colExtend`, `rrcTransform`, `rrcCode`, `finrank_rrcCode`.
* `EGMCSecret`, `EGMCSample`, `egmcDistribution`, `IsEGMCCode`, `finrank_eq_of_isEGMCCode`,
  `egmcIndistinguishabilityAdv`, `EGMCSearchEquivalentTrapdoor`.
-/

open scoped Matrix Finset

public section

namespace Papers.arxiv_2608_03328

section VectorizationAndFrobenius

/-- Row-major vectorization `vec_{a,b} : Matrix (Fin a) (Fin b) K ≃ₗ[K] (Fin (a * b) → K)`
(`article_asiacrypt.tex:153-158`). -/
noncomputable def vecMat {K : Type*} [Semiring K] (a b : ℕ) :
    Matrix (Fin a) (Fin b) K ≃ₗ[K] (Fin (a * b) → K) where
  toFun M idx := let p := finProdFinEquiv.symm idx; M p.1 p.2
  invFun v := Matrix.of fun i j ↦ v (finProdFinEquiv (i, j))
  left_inv M := by
    ext i j
    simp only [Matrix.of_apply]
    exact congrArg (fun p : Fin a × Fin b ↦ M p.1 p.2) (finProdFinEquiv.symm_apply_apply (i, j))
  right_inv v := by
    ext idx
    simp only [Matrix.of_apply]
    exact congrArg v (finProdFinEquiv.apply_symm_apply idx)
  map_add' M N := by ext idx; simp
  map_smul' c M := by ext idx; simp

/-- Reshaping map `mat_{a,b} = vec_{a,b}⁻¹` (`article_asiacrypt.tex:159`). -/
noncomputable def matVec {K : Type*} [Semiring K] (a b : ℕ) :
    (Fin (a * b) → K) ≃ₗ[K] Matrix (Fin a) (Fin b) K :=
  (vecMat a b).symm

theorem vecMat_def {K : Type*} [Semiring K] (a b : ℕ) (M : Matrix (Fin a) (Fin b) K)
    (idx : Fin (a * b)) :
    vecMat a b M idx = M (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2 := (rfl)

@[simp]
theorem vecMat_apply_prod {K : Type*} [Semiring K] (a b : ℕ) (M : Matrix (Fin a) (Fin b) K)
    (i : Fin a) (j : Fin b) :
    vecMat a b M (finProdFinEquiv (i, j)) = M i j := by
  rw [vecMat_def]
  exact congrArg (fun p : Fin a × Fin b ↦ M p.1 p.2) (finProdFinEquiv.symm_apply_apply (i, j))

@[simp]
theorem matVec_apply {K : Type*} [Semiring K] (a b : ℕ) (v : Fin (a * b) → K)
    (i : Fin a) (j : Fin b) :
    matVec a b v i j = v (finProdFinEquiv (i, j)) := (rfl)

@[simp]
theorem matVec_vecMat {K : Type*} [Semiring K] (a b : ℕ) (M : Matrix (Fin a) (Fin b) K) :
    matVec a b (vecMat a b M) = M :=
  (vecMat a b).left_inv M

@[simp]
theorem vecMat_matVec {K : Type*} [Semiring K] (a b : ℕ) (v : Fin (a * b) → K) :
    vecMat a b (matVec a b v) = v :=
  (vecMat a b).right_inv v

/-- Entrywise Frobenius power `v^{[q^i]}` of a vector `v : ι → E`
(`article_asiacrypt.tex:161`). -/
noncomputable def frobPowVec (F : Type*) {E ι : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] (i : ℕ) (v : ι → E) : ι → E :=
  fun j ↦ (FiniteField.frobeniusAlgHom F E ^ i) (v j)

theorem frobPowVec_def (F : Type*) {E ι : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] (i : ℕ) (v : ι → E) :
    frobPowVec F i v = fun j ↦ (FiniteField.frobeniusAlgHom F E ^ i) (v j) := (rfl)

@[simp]
theorem frobPowVec_apply (F : Type*) {E ι : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] (i : ℕ) (v : ι → E) (j : ι) :
    frobPowVec F i v j = v j ^ (Fintype.card F ^ i) := by
  rw [frobPowVec_def]
  dsimp only
  rw [TauCeti.FiniteField.frobeniusAlgHom_pow_apply, Nat.card_eq_fintype_card]

@[simp]
theorem frobPowVec_zero (F : Type*) {E ι : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] (v : ι → E) :
    frobPowVec F 0 v = v := by
  ext j; simp

@[simp]
theorem frobPowVec_add (F : Type*) {E ι : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] (i₁ i₂ : ℕ) (v : ι → E) :
    frobPowVec F (i₁ + i₂) v = frobPowVec F i₁ (frobPowVec F i₂ v) := by
  ext j
  simp only [frobPowVec_apply, ← pow_mul, ← pow_add, add_comm]

/-- Entrywise Frobenius power `M^{[q^i]}` of a matrix `M : Matrix μ ν E`
(`article_asiacrypt.tex:161`). -/
noncomputable def frobPowMat (F : Type*) {E μ ν : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] (i : ℕ) (M : Matrix μ ν E) : Matrix μ ν E :=
  M.map (FiniteField.frobeniusAlgHom F E ^ i : E →ₐ[F] E)

theorem frobPowMat_def (F : Type*) {E μ ν : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] (i : ℕ) (M : Matrix μ ν E) :
    frobPowMat F i M = M.map (FiniteField.frobeniusAlgHom F E ^ i : E →ₐ[F] E) := by rfl

@[simp]
theorem frobPowMat_apply (F : Type*) {E μ ν : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] (i : ℕ) (M : Matrix μ ν E) (r : μ) (c : ν) :
    frobPowMat F i M r c = M r c ^ (Fintype.card F ^ i) := by
  rw [frobPowMat_def, Matrix.map_apply, TauCeti.FiniteField.frobeniusAlgHom_pow_apply,
    Nat.card_eq_fintype_card]

@[simp]
theorem frobPowMat_mul_map_algebraMap {F E μ ν κ : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] [Fintype ν] (i : ℕ) (M : Matrix μ ν E) (V : Matrix ν κ F) :
    frobPowMat F i (M * V.map (algebraMap F E)) =
      frobPowMat F i M * V.map (algebraMap F E) := by
  ext r c
  simp only [frobPowMat_def, Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul,
    AlgHom.commutes]

end VectorizationAndFrobenius

section MatrixEquivalenceAndStabilizer

variable {F : Type*} [Field F]

/-- General bilinear matrix compression `X ↦ L * X * R` for possibly non-square matrices
(`article_asiacrypt.tex:162-165, 388-392`). -/
noncomputable def compressMap {m₀ m₁ n₀ n₁ : ℕ} (L : Matrix (Fin m₁) (Fin m₀) F)
    (R : Matrix (Fin n₀) (Fin n₁) F) :
    Matrix (Fin m₀) (Fin n₀) F →ₗ[F] Matrix (Fin m₁) (Fin n₁) F where
  toFun X := L * X * R
  map_add' X Y := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by simp [Matrix.mul_smul, Matrix.smul_mul]

@[simp]
theorem compressMap_apply {m₀ m₁ n₀ n₁ : ℕ} (L : Matrix (Fin m₁) (Fin m₀) F)
    (R : Matrix (Fin n₀) (Fin n₁) F) (X : Matrix (Fin m₀) (Fin n₀) F) :
    compressMap L R X = L * X * R := (rfl)

/-- Left-right matrix equivalence linear map `X ↦ L * X * R` (`article_asiacrypt.tex:162-165`). -/
noncomputable def mulLeftRightMap {a b : ℕ} (L : Matrix (Fin a) (Fin a) F)
    (R : Matrix (Fin b) (Fin b) F) :
    Matrix (Fin a) (Fin b) F →ₗ[F] Matrix (Fin a) (Fin b) F :=
  compressMap L R

@[simp]
theorem mulLeftRightMap_apply {a b : ℕ} (L : Matrix (Fin a) (Fin a) F)
    (R : Matrix (Fin b) (Fin b) F) (X : Matrix (Fin a) (Fin b) F) :
    mulLeftRightMap L R X = L * X * R := (rfl)

/-- Two matrix codes `A, B ≤ Matrix (Fin a) (Fin b) F` are **equivalent** iff there exist
`L ∈ GL_a(F)` and `R ∈ GL_b(F)` such that `B = L A R` (`article_asiacrypt.tex:162-165`). -/
def IsMatrixCodeEquiv {a b : ℕ} (A B : Submodule F (Matrix (Fin a) (Fin b) F)) : Prop :=
  ∃ (L : GL (Fin a) F) (R : GL (Fin b) F),
    B = A.map (mulLeftRightMap (L : Matrix (Fin a) (Fin a) F) (R : Matrix (Fin b) (Fin b) F))

theorem isMatrixCodeEquiv_def {a b : ℕ} (A B : Submodule F (Matrix (Fin a) (Fin b) F)) :
    IsMatrixCodeEquiv A B ↔
      ∃ (L : GL (Fin a) F) (R : GL (Fin b) F),
        B = A.map
          (mulLeftRightMap (L : Matrix (Fin a) (Fin a) F) (R : Matrix (Fin b) (Fin b) F)) :=
  Iff.rfl

theorem isMatrixCodeEquiv_refl {a b : ℕ} (A : Submodule F (Matrix (Fin a) (Fin b) F)) :
    IsMatrixCodeEquiv A A :=
  ⟨1, 1, by
    ext X
    simp [Submodule.mem_map]⟩

private lemma gl_mul_cancel {a b : ℕ} (L : GL (Fin a) F) (R : GL (Fin b) F)
    (X : Matrix (Fin a) (Fin b) F) :
    L⁻¹.val * (L.val * X * R.val) * R⁻¹.val = X := by
  rw [Matrix.mul_assoc L⁻¹.val, Matrix.mul_assoc (L.val * X), ← Units.val_mul, mul_inv_cancel,
    Units.val_one, Matrix.mul_one, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel,
    Units.val_one, Matrix.one_mul]

theorem isMatrixCodeEquiv_symm {a b : ℕ} {A B : Submodule F (Matrix (Fin a) (Fin b) F)}
    (h : IsMatrixCodeEquiv A B) : IsMatrixCodeEquiv B A := by
  rcases h with ⟨L, R, rfl⟩
  refine ⟨L⁻¹, R⁻¹, ?_⟩
  ext X
  simp only [Submodule.mem_map, mulLeftRightMap_apply]
  constructor
  · intro hX
    refine ⟨L.val * X * R.val, ⟨X, hX, rfl⟩, gl_mul_cancel L R X⟩
  · rintro ⟨Y, ⟨Z, hZ, rfl⟩, rfl⟩
    rw [gl_mul_cancel L R Z]
    exact hZ

theorem isMatrixCodeEquiv_trans {a b : ℕ} {A B C : Submodule F (Matrix (Fin a) (Fin b) F)}
    (hAB : IsMatrixCodeEquiv A B) (hBC : IsMatrixCodeEquiv B C) :
    IsMatrixCodeEquiv A C := by
  rcases hAB with ⟨L₁, R₁, rfl⟩
  rcases hBC with ⟨L₂, R₂, rfl⟩
  refine ⟨L₂ * L₁, R₁ * R₂, ?_⟩
  ext X
  simp only [Submodule.mem_map, mulLeftRightMap_apply]
  constructor
  · rintro ⟨Y, ⟨Z, hZ, rfl⟩, rfl⟩
    refine ⟨Z, hZ, ?_⟩
    simp only [Units.val_mul, Matrix.mul_assoc]
  · rintro ⟨Z, hZ, rfl⟩
    refine ⟨(L₁ : Matrix _ _ F) * Z * (R₁ : Matrix _ _ F), ⟨Z, hZ, rfl⟩, ?_⟩
    simp only [Units.val_mul, Matrix.mul_assoc]

/-- Left-right equivalence preserves `F`-dimension of matrix codes. -/
theorem finrank_eq_of_isMatrixCodeEquiv {a b : ℕ}
    {A B : Submodule F (Matrix (Fin a) (Fin b) F)} (h : IsMatrixCodeEquiv A B) :
    Module.finrank F B = Module.finrank F A := by
  rcases h with ⟨L, R, rfl⟩
  refine (A.equivMapOfInjective _ ?_).finrank_eq.symm
  intro X Y hXY
  have hXY' : L.val * X * R.val = L.val * Y * R.val := hXY
  have hconj := congrArg (fun Z ↦ L⁻¹.val * Z * R⁻¹.val) hXY'
  rwa [gl_mul_cancel L R X, gl_mul_cancel L R Y] at hconj

/-- Changing the `F`-basis `γ` to `γ'` produces a left-equivalent matrix Gabidulin code
(`article_asiacrypt.tex:225-227`). -/
theorem leftEquiv_matrixGabidulinCode {E : Type*} [Fintype F] [Field E] [Algebra F E]
    {m n : ℕ} (γ γ' : Module.Basis (Fin m) F E) (g : Fin n → E) (κ : ℕ) :
    ∃ L : GL (Fin m) F,
      RankMetric.matrixGabidulinCode γ' g κ =
        (RankMetric.matrixGabidulinCode γ g κ).map
          (mulLeftRightMap (L : Matrix (Fin m) (Fin m) F) 1) := by
  have hL_inv : IsUnit (γ'.toMatrix γ) := by
    have hmul : γ'.toMatrix γ * γ.toMatrix γ' = 1 := γ'.toMatrix_mul_toMatrix_flip γ
    have hmul' : γ.toMatrix γ' * γ'.toMatrix γ = 1 := γ.toMatrix_mul_toMatrix_flip γ'
    exact ⟨⟨γ'.toMatrix γ, γ.toMatrix γ', hmul, hmul'⟩, rfl⟩
  obtain ⟨L, hL⟩ := hL_inv
  refine ⟨L, ?_⟩
  ext X
  simp only [RankMetric.mem_matrixGabidulinCode_iff, Submodule.mem_map, mulLeftRightMap_apply,
    Matrix.mul_one, hL]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨RankMetric.basisCoordMatrix γ x, ⟨x, hx, rfl⟩, ?_⟩
    ext r j
    rw [Matrix.mul_apply]
    simp_rw [RankMetric.basisCoordMatrix_apply]
    rw [← congr_fun (γ.toMatrix_mulVec_repr γ' (x j)) r]
    rfl
  · rintro ⟨Y, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨x, hx, ?_⟩
    ext r j
    rw [Matrix.mul_apply]
    simp_rw [RankMetric.basisCoordMatrix_apply]
    rw [← congr_fun (γ.toMatrix_mulVec_repr γ' (x j)) r]
    rfl

/-- Left stabilizer algebra of a matrix code `C ≤ Matrix (Fin a) (Fin b) F`
(`article_asiacrypt.tex:232, 327-331`). -/
def leftStabilizer {a b : ℕ} (C : Submodule F (Matrix (Fin a) (Fin b) F)) :
    Subalgebra F (Matrix (Fin a) (Fin a) F) where
  carrier := {D | ∀ M ∈ C, D * M ∈ C}
  mul_mem' hD₁ hD₂ M hM := by
    rw [Matrix.mul_assoc]
    exact hD₁ _ (hD₂ M hM)
  one_mem' M hM := by simpa using hM
  add_mem' hD₁ hD₂ M hM := by
    rw [Matrix.add_mul]
    exact C.add_mem (hD₁ M hM) (hD₂ M hM)
  zero_mem' M _ := by
    rw [Matrix.zero_mul]
    exact C.zero_mem
  algebraMap_mem' r M hM := by
    rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul]
    exact C.smul_mem r hM

@[simp]
theorem mem_leftStabilizer_iff {a b : ℕ} (C : Submodule F (Matrix (Fin a) (Fin b) F))
    {D : Matrix (Fin a) (Fin a) F} :
    D ∈ leftStabilizer C ↔ ∀ M ∈ C, D * M ∈ C := Iff.rfl

theorem leftStabilizer_top (a b : ℕ) :
    leftStabilizer (⊤ : Submodule F (Matrix (Fin a) (Fin b) F)) = ⊤ := by
  ext D
  simp

theorem finrank_leftStabilizer_top (a b : ℕ) :
    Module.finrank F (leftStabilizer (⊤ : Submodule F (Matrix (Fin a) (Fin b) F))) = a * a := by
  rw [leftStabilizer_top]
  rw [(Subalgebra.topEquiv (R := F) (A := Matrix (Fin a) (Fin a) F)).toLinearEquiv.finrank_eq,
    Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one]

/-- Combinatorial-distinguisher degeneracy for `n' ≤ k` (`article_asiacrypt.tex:327-331`): any
`[n', k]` Gabidulin matrix code with `n' ≤ k` fills `⊤`, so its left stabilizer is the full matrix
algebra `M_m(F_q)` of dimension `m²`. -/
theorem matrixGabidulinCode_eq_top_of_le {E : Type*} [Fintype F] [Field E] [Algebra F E]
    {m n' k : ℕ} (γ : Module.Basis (Fin m) F E) {g : Fin n' → E} (hg : LinearIndependent F g)
    (hnk : n' ≤ k) :
    RankMetric.matrixGabidulinCode γ g k = ⊤ :=
  top_unique ((RankMetric.matrixGabidulinCode_eq_top γ hg (Fintype.card_fin n').symm).symm.trans_le
    (RankMetric.matrixGabidulinCode_mono γ g hnk))

theorem finrank_leftStabilizer_matrixGabidulinCode_of_le {E : Type*} [Fintype F] [Field E]
    [Algebra F E] {m n' k : ℕ} (γ : Module.Basis (Fin m) F E) {g : Fin n' → E}
    (hg : LinearIndependent F g) (hnk : n' ≤ k) :
    Module.finrank F (leftStabilizer (RankMetric.matrixGabidulinCode γ g k)) = m * m := by
  rw [matrixGabidulinCode_eq_top_of_le γ hg hnk, finrank_leftStabilizer_top]

end MatrixEquivalenceAndStabilizer

section Cardinalities

/-- Size of `GL_n(F_q)`: `∏_{i=0}^{n-1} (q^n - q^i)` (`article_asiacrypt.tex:172-177`). -/
theorem card_GL_fin (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    Nat.card (GL (Fin n) F) = ∏ i : Fin n, (Fintype.card F ^ n - Fintype.card F ^ (i : ℕ)) :=
  Matrix.card_GL_field (𝔽 := F) n

/-- Size of the Grassmannian `Gr(r, n)` over `F_q`: `qBinom (Nat.card F) n r`
(`article_asiacrypt.tex:185-193`). -/
theorem card_grassmannian (F : Type*) [Field F] [Finite F] (n r : ℕ) :
    Nat.card {U : Submodule F (Fin n → F) // Module.finrank F U = r} =
      qBinom (Nat.card F) n r := by
  simpa [Module.finrank_pi, Fintype.card_fin] using
    (Submodule.natCard_finrank_eq (F := F) (V := Fin n → F) r)

end Cardinalities

section OverbeckFrobeniusSum

private lemma frobPow_surjective (F E : Type*) [Field F] [Fintype F] [Field E] [Algebra F E]
    [Finite E] (i : ℕ) : Function.Surjective (FiniteField.frobeniusAlgHom F E ^ i) :=
  (Finite.injective_iff_bijective.mp (FiniteField.frobeniusAlgHom F E ^ i).injective).2

variable {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]

variable (F) in
/-- Frobenius image subspace `C^{[q^i]} ≤ (Fin n → E)` (`article_asiacrypt.tex:237`). -/
noncomputable def frobeniusShift [Finite E] {n : ℕ} (C : Submodule E (Fin n → E))
    (i : ℕ) : Submodule E (Fin n → E) where
  carrier := frobPowVec F i '' (C : Set (Fin n → E))
  zero_mem' := ⟨0, C.zero_mem, by ext j; simp⟩
  add_mem' := by
    rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    refine ⟨u + v, C.add_mem hu hv, ?_⟩
    ext j
    rw [frobPowVec_def, frobPowVec_def, frobPowVec_def]
    exact (FiniteField.frobeniusAlgHom F E ^ i).map_add (u j) (v j)
  smul_mem' := by
    rintro c _ ⟨v, hv, rfl⟩
    obtain ⟨b, hb⟩ := frobPow_surjective F E i c
    refine ⟨b • v, C.smul_mem b hv, ?_⟩
    ext j
    simp only [frobPowVec_apply, Pi.smul_apply, smul_eq_mul, mul_pow]
    rw [← hb, TauCeti.FiniteField.frobeniusAlgHom_pow_apply, Nat.card_eq_fintype_card]

@[simp]
theorem mem_frobeniusShift_iff [Finite E] {n : ℕ} (C : Submodule E (Fin n → E)) (i : ℕ)
    {w : Fin n → E} :
    w ∈ frobeniusShift F C i ↔ ∃ v ∈ C, frobPowVec F i v = w := Iff.rfl

variable (F) in
/-- Overbeck's Frobenius sum `Λ_f(C) = C + C^{[q]} + ⋯ + C^{[q^f]}`
(`article_asiacrypt.tex:234-238`). -/
noncomputable def frobeniusSum [Finite E] {n : ℕ} (C : Submodule E (Fin n → E)) (f : ℕ) :
    Submodule E (Fin n → E) :=
  ⨆ i : Fin (f + 1), frobeniusShift F C i.1

theorem frobeniusSum_def [Finite E] {n : ℕ} (C : Submodule E (Fin n → E)) (f : ℕ) :
    frobeniusSum F C f = ⨆ i : Fin (f + 1), frobeniusShift F C i.1 := by rfl

@[simp]
theorem frobeniusSum_zero [Finite E] {n : ℕ} (C : Submodule E (Fin n → E)) :
    frobeniusSum F C 0 = C := by
  rw [frobeniusSum_def]
  have h0 : frobeniusShift F C 0 = C := by
    ext v
    rw [mem_frobeniusShift_iff]
    constructor
    · rintro ⟨u, hu, rfl⟩; simpa using hu
    · intro hv; exact ⟨v, hv, frobPowVec_zero F v⟩
  apply le_antisymm
  · rw [iSup_le_iff]
    intro i
    have hi : i = 0 := Fin.eq_zero i
    rw [hi, Fin.val_zero, h0]
  · calc C = frobeniusShift F C (0 : Fin 1).1 := h0.symm
      _ ≤ ⨆ i : Fin 1, frobeniusShift F C i.1 :=
        le_iSup (fun i : Fin 1 ↦ frobeniusShift F C i.1) 0

private lemma frobPowVec_gabidulinEvalMap {n k : ℕ} (g : Fin n → E) (i : ℕ) (c : Fin k → E) :
    frobPowVec F i (RankMetric.gabidulinEvalMap F g k c) =
      RankMetric.gabidulinEvalMap F g (k + i)
        (fun t : Fin (k + i) ↦
          if h : (t : ℕ) < i then 0
          else (FiniteField.frobeniusAlgHom F E ^ i) (c ⟨(t : ℕ) - i, by omega⟩)) := by
  ext j
  simp only [frobPowVec_apply, RankMetric.gabidulinEvalMap_apply, RankMetric.qPolyEval_apply]
  have hfrob :
      (∑ l : Fin k, c l * g j ^ (Fintype.card F ^ (l : ℕ))) ^ (Fintype.card F ^ i) =
        ∑ l : Fin k, (FiniteField.frobeniusAlgHom F E ^ i) (c l) *
          g j ^ (Fintype.card F ^ (i + (l : ℕ))) := by
    have hmap := map_sum (FiniteField.frobeniusAlgHom F E ^ i)
      (fun l : Fin k ↦ c l * g j ^ (Fintype.card F ^ (l : ℕ))) Finset.univ
    rw [TauCeti.FiniteField.frobeniusAlgHom_pow_apply, Nat.card_eq_fintype_card] at hmap
    rw [hmap]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_mul, TauCeti.FiniteField.frobeniusAlgHom_pow_apply,
      TauCeti.FiniteField.frobeniusAlgHom_pow_apply, Nat.card_eq_fintype_card,
      ← pow_mul, ← pow_add, add_comm]
  rw [hfrob]
  symm
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun t : Fin (k + i) ↦ (t : ℕ) < i)]
  have hz : ∑ t ∈ Finset.univ.filter (fun t : Fin (k + i) ↦ (t : ℕ) < i),
      (if h : (t : ℕ) < i then (0 : E)
      else (FiniteField.frobeniusAlgHom F E ^ i) (c ⟨(t : ℕ) - i, by omega⟩)) *
        g j ^ (Fintype.card F ^ (t : ℕ)) = 0 := by
    refine Finset.sum_eq_zero fun t ht ↦ ?_
    have hlt := (Finset.mem_filter.mp ht).2
    simp [hlt]
  rw [hz, zero_add]
  refine Finset.sum_bij (fun t ht ↦ ⟨(t : ℕ) - i, by
      have ht_lt := t.isLt
      have hge := (Finset.mem_filter.mp ht).2
      omega⟩) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro a ha b hb hab
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    ext
    simp only [Fin.mk.injEq] at hab
    omega
  · intro l _
    have hl_lt := l.isLt
    refine ⟨⟨i + l.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩
    ext; simp
  · intro t ht
    have ht' : ¬ (t : ℕ) < i := (Finset.mem_filter.mp ht).2
    have heq : i + ((t : ℕ) - i) = (t : ℕ) := by omega
    simp only [ht', dite_false, heq]

/-- Exact Frobenius sum of a `[n, k]` Gabidulin code (`article_asiacrypt.tex:252-255`): when
`1 ≤ k`, `Λ_f(G_g(n, k, m)) = G_g(n, min n (k + f), m)`. -/
theorem frobeniusSum_gabidulinCode [Finite E] {n k : ℕ} {g : Fin n → E}
    (hg : LinearIndependent F g) (hk : 1 ≤ k) (f : ℕ) :
    frobeniusSum F (RankMetric.gabidulinCode F g k) f =
      RankMetric.gabidulinCode F g (min n (k + f)) := by
  classical
  have htop : RankMetric.gabidulinCode F g n = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [RankMetric.finrank_gabidulinCode hg (by simp), Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin]
  have hmono_min : RankMetric.gabidulinCode F g (k + f) =
      RankMetric.gabidulinCode F g (min n (k + f)) := by
    by_cases hle : k + f ≤ n
    · simp [min_eq_right hle]
    · have hge : n ≤ k + f := by omega
      have hsub : ⊤ ≤ RankMetric.gabidulinCode F g (k + f) :=
        htop ▸ RankMetric.gabidulinCode_mono g hge
      rw [min_eq_left hge, eq_top_iff.mpr hsub, htop]
  rw [← hmono_min]
  apply le_antisymm
  · rw [frobeniusSum_def, iSup_le_iff]
    intro i
    rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
    rw [frobPowVec_gabidulinEvalMap]
    have hi_lt : (i : ℕ) ≤ f := by have := i.isLt; omega
    exact RankMetric.gabidulinCode_mono g (by omega) ⟨_, rfl⟩
  · rintro _ ⟨c, rfl⟩
    have hc : c = ∑ d : Fin (k + f), Pi.single d (c d) := by
      ext t; simp [Finset.sum_apply, Pi.single_apply]
    have hsplit : RankMetric.gabidulinEvalMap F g (k + f) c =
        ∑ d : Fin (k + f),
          RankMetric.gabidulinEvalMap F g (k + f) (Pi.single d (c d)) := by
      conv_lhs => rw [hc]
      rw [map_sum]
    rw [hsplit]
    refine Submodule.sum_mem _ fun d _ ↦ ?_
    have hd_lt := d.isLt
    have hex : ∃ (i : Fin (f + 1)) (l : Fin k), (i : ℕ) + (l : ℕ) = d.1 := by
      by_cases hd : (d : ℕ) < f
      · exact ⟨⟨d.1, by omega⟩, ⟨0, hk⟩, by simp⟩
      · exact ⟨⟨f, Nat.lt_succ_self _⟩, ⟨d.1 - f, by omega⟩, by dsimp; omega⟩
    obtain ⟨i, l, hil⟩ := hex
    obtain ⟨b, hb⟩ := frobPow_surjective F E i.1 (c d)
    have hmem : frobPowVec F i.1 (RankMetric.gabidulinEvalMap F g k (Pi.single l b)) ∈
        frobeniusSum F (RankMetric.gabidulinCode F g k) f := by
      rw [frobeniusSum_def]
      exact le_iSup (fun s : Fin (f + 1) ↦
        frobeniusShift F (RankMetric.gabidulinCode F g k) s.1) i
        ⟨RankMetric.gabidulinEvalMap F g k (Pi.single l b), ⟨Pi.single l b, rfl⟩, rfl⟩
    have heq :
        frobPowVec F i.1 (RankMetric.gabidulinEvalMap F g k (Pi.single l b)) =
          RankMetric.gabidulinEvalMap F g (k + f) (Pi.single d (c d)) := by
      ext j
      simp only [frobPowVec_apply, RankMetric.gabidulinEvalMap_apply,
        RankMetric.qPolyEval_apply]
      have hlhs :
          (∑ t : Fin k, (Pi.single l b : Fin k → E) t * g j ^ (Fintype.card F ^ (t : ℕ))) ^
              (Fintype.card F ^ (i : ℕ)) =
            c d * g j ^ (Fintype.card F ^ (d : ℕ)) := by
        rw [Finset.sum_eq_single l (fun t _ htl ↦ by simp [Pi.single_eq_of_ne htl])
          (fun h ↦ (h (Finset.mem_univ l)).elim)]
        rw [Pi.single_eq_same, mul_pow, ← pow_mul, ← pow_add, add_comm (l : ℕ) (i : ℕ), hil]
        have hfrob_b : b ^ (Fintype.card F ^ (i : ℕ)) = c d := by
          rw [← hb, TauCeti.FiniteField.frobeniusAlgHom_pow_apply, Nat.card_eq_fintype_card]
        rw [hfrob_b]
      have hrhs :
          (∑ t : Fin (k + f),
            (Pi.single d (c d) : Fin (k + f) → E) t * g j ^ (Fintype.card F ^ (t : ℕ))) =
              c d * g j ^ (Fintype.card F ^ (d : ℕ)) := by
        rw [Finset.sum_eq_single d (fun t _ htd ↦ by simp [Pi.single_eq_of_ne htd])
          (fun h ↦ (h (Finset.mem_univ d)).elim), Pi.single_eq_same]
      rw [hlhs, hrhs]
    exact heq ▸ hmem

/-- Overbeck's Frobenius sum dimension theorem (`article_asiacrypt.tex:252-255`):
`dim_E Λ_f(G_g(n, k, m)) = min n (k + f)` when `1 ≤ k` and `g` is `F`-linearly independent. -/
theorem finrank_frobeniusSum_gabidulinCode [Finite E] {n k : ℕ} {g : Fin n → E}
    (hg : LinearIndependent F g) (hk : 1 ≤ k) (f : ℕ) :
    Module.finrank E (frobeniusSum F (RankMetric.gabidulinCode F g k) f) =
      min n (k + f) := by
  rw [frobeniusSum_gabidulinCode hg hk f]
  exact RankMetric.finrank_gabidulinCode hg (by simp)

end OverbeckFrobeniusSum

section BlocksAndRRC

/-- Assemble four block matrices `(A, R; R', R'')` into `Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F`
(`article_asiacrypt.tex:282`). -/
def blockEmbed {F : Type*} {m ℓ₁ n ℓ₂ : ℕ} (A : Matrix (Fin m) (Fin n) F)
    (R : Matrix (Fin m) (Fin ℓ₂) F) (R' : Matrix (Fin ℓ₁) (Fin n) F)
    (R'' : Matrix (Fin ℓ₁) (Fin ℓ₂) F) :
    Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F :=
  (Matrix.fromBlocks A R R' R'').reindex finSumFinEquiv finSumFinEquiv

@[simp]
theorem blockEmbed_castAdd_castAdd {F : Type*} {m ℓ₁ n ℓ₂ : ℕ} (A : Matrix (Fin m) (Fin n) F)
    (R : Matrix (Fin m) (Fin ℓ₂) F) (R' : Matrix (Fin ℓ₁) (Fin n) F)
    (R'' : Matrix (Fin ℓ₁) (Fin ℓ₂) F) (i : Fin m) (j : Fin n) :
    blockEmbed A R R' R'' (Fin.castAdd ℓ₁ i) (Fin.castAdd ℓ₂ j) = A i j := by
  simp [blockEmbed]

@[simp]
theorem blockEmbed_castAdd_natAdd {F : Type*} {m ℓ₁ n ℓ₂ : ℕ} (A : Matrix (Fin m) (Fin n) F)
    (R : Matrix (Fin m) (Fin ℓ₂) F) (R' : Matrix (Fin ℓ₁) (Fin n) F)
    (R'' : Matrix (Fin ℓ₁) (Fin ℓ₂) F) (i : Fin m) (j : Fin ℓ₂) :
    blockEmbed A R R' R'' (Fin.castAdd ℓ₁ i) (Fin.natAdd n j) = R i j := by
  simp [blockEmbed]

@[simp]
theorem blockEmbed_natAdd_castAdd {F : Type*} {m ℓ₁ n ℓ₂ : ℕ} (A : Matrix (Fin m) (Fin n) F)
    (R : Matrix (Fin m) (Fin ℓ₂) F) (R' : Matrix (Fin ℓ₁) (Fin n) F)
    (R'' : Matrix (Fin ℓ₁) (Fin ℓ₂) F) (i : Fin ℓ₁) (j : Fin n) :
    blockEmbed A R R' R'' (Fin.natAdd m i) (Fin.castAdd ℓ₂ j) = R' i j := by
  simp [blockEmbed]

@[simp]
theorem blockEmbed_natAdd_natAdd {F : Type*} {m ℓ₁ n ℓ₂ : ℕ} (A : Matrix (Fin m) (Fin n) F)
    (R : Matrix (Fin m) (Fin ℓ₂) F) (R' : Matrix (Fin ℓ₁) (Fin n) F)
    (R'' : Matrix (Fin ℓ₁) (Fin ℓ₂) F) (i : Fin ℓ₁) (j : Fin ℓ₂) :
    blockEmbed A R R' R'' (Fin.natAdd m i) (Fin.natAdd n j) = R'' i j := by
  simp [blockEmbed]

/-- Row truncation matrix `[I_m | 0] : Matrix (Fin m) (Fin (m + ℓ₁)) F`
(`article_asiacrypt.tex:320`). -/
def rowTrunc (m ℓ₁ : ℕ) (F : Type*) [Semiring F] : Matrix (Fin m) (Fin (m + ℓ₁)) F :=
  (Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) F) (0 : Matrix (Fin m) (Fin ℓ₁) F)
    (0 : Matrix (Fin 0) (Fin m) F) (0 : Matrix (Fin 0) (Fin ℓ₁) F)).submatrix
      Sum.inl finSumFinEquiv.symm

@[simp]
theorem rowTrunc_castAdd (m ℓ₁ : ℕ) (F : Type*) [Semiring F] (i j : Fin m) :
    rowTrunc m ℓ₁ F i (Fin.castAdd ℓ₁ j) = (1 : Matrix (Fin m) (Fin m) F) i j := by
  simp [rowTrunc]

@[simp]
theorem rowTrunc_natAdd (m ℓ₁ : ℕ) (F : Type*) [Semiring F] (i : Fin m) (j : Fin ℓ₁) :
    rowTrunc m ℓ₁ F i (Fin.natAdd m j) = 0 := by
  simp [rowTrunc]

/-- Column extension matrix `[V₀; 0] : Matrix (Fin (n + ℓ₂)) (Fin n') F`
(`article_asiacrypt.tex:321-325`). -/
def colExtend (n ℓ₂ : ℕ) {F : Type*} [Zero F] {n' : ℕ} (V₀ : Matrix (Fin n) (Fin n') F) :
    Matrix (Fin (n + ℓ₂)) (Fin n') F :=
  Matrix.of fun i j ↦ Fin.addCases (fun i₀ ↦ V₀ i₀ j) (fun _ ↦ 0) i

@[simp]
theorem colExtend_castAdd {F : Type*} [Zero F] {n ℓ₂ n' : ℕ} (V₀ : Matrix (Fin n) (Fin n') F)
    (i : Fin n) (j : Fin n') :
    colExtend n ℓ₂ V₀ (Fin.castAdd ℓ₂ i) j = V₀ i j := by
  simp [colExtend]

@[simp]
theorem colExtend_natAdd {F : Type*} [Zero F] {n ℓ₂ n' : ℕ} (V₀ : Matrix (Fin n) (Fin n') F)
    (i : Fin ℓ₂) (j : Fin n') :
    colExtend n ℓ₂ V₀ (Fin.natAdd n i) j = 0 := by
  simp [colExtend]

variable {F : Type*} [Field F]

/-- Compressing `blockEmbed A R R' R''` by `[I_m | 0]` on the left and `[V₀; 0]` on the right
recovers `A * V₀` (`article_asiacrypt.tex:320-326, 412-414`). -/
@[simp]
theorem rowTrunc_mul_blockEmbed_mul_colExtend {m ℓ₁ n ℓ₂ n' : ℕ}
    (A : Matrix (Fin m) (Fin n) F) (R : Matrix (Fin m) (Fin ℓ₂) F)
    (R' : Matrix (Fin ℓ₁) (Fin n) F) (R'' : Matrix (Fin ℓ₁) (Fin ℓ₂) F)
    (V₀ : Matrix (Fin n) (Fin n') F) :
    rowTrunc m ℓ₁ F * blockEmbed A R R' R'' * colExtend n ℓ₂ V₀ = A * V₀ := by
  ext i k
  rw [Matrix.mul_apply, Fin.sum_univ_add]
  have hz₁ : ∑ j : Fin ℓ₂, (rowTrunc m ℓ₁ F * blockEmbed A R R' R'') i (Fin.natAdd n j) *
      colExtend n ℓ₂ V₀ (Fin.natAdd n j) k = 0 := by
    simp [colExtend_natAdd]
  rw [hz₁, add_zero, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [colExtend_castAdd]
  congr 1
  rw [Matrix.mul_apply, Fin.sum_univ_add]
  have hz₂ : ∑ r : Fin ℓ₁, rowTrunc m ℓ₁ F i (Fin.natAdd m r) *
      blockEmbed A R R' R'' (Fin.natAdd m r) (Fin.castAdd ℓ₂ j) = 0 := by
    simp [rowTrunc_natAdd]
  rw [hz₂, add_zero]
  simp [Matrix.one_apply]

theorem rank_rowTrunc (m ℓ₁ : ℕ) : (rowTrunc m ℓ₁ F).rank = m := by
  apply le_antisymm
  · exact (Matrix.rank_le_card_height (rowTrunc m ℓ₁ F)).trans (Fintype.card_fin m).le
  · have hmul : rowTrunc m ℓ₁ F * colExtend m ℓ₁ (1 : Matrix (Fin m) (Fin m) F) = 1 := by
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_add]
      simp [Matrix.one_apply, colExtend_castAdd, colExtend_natAdd]
    calc m = (1 : Matrix (Fin m) (Fin m) F).rank := by simp
      _ = (rowTrunc m ℓ₁ F * colExtend m ℓ₁ (1 : Matrix (Fin m) (Fin m) F)).rank := by rw [hmul]
      _ ≤ (rowTrunc m ℓ₁ F).rank := Matrix.rank_mul_le_left _ _

theorem rank_colExtend_eq {n ℓ₂ n' : ℕ} (V₀ : Matrix (Fin n) (Fin n') F) :
    (colExtend n ℓ₂ V₀).rank = V₀.rank := by
  apply le_antisymm
  · have hfac : colExtend n ℓ₂ V₀ = colExtend n ℓ₂ (1 : Matrix (Fin n) (Fin n) F) * V₀ := by
      ext i j
      refine Fin.addCases (fun i₀ ↦ ?_) (fun i₁ ↦ ?_) i
      · rw [colExtend_castAdd, Matrix.mul_apply]
        simp [Matrix.one_apply]
      · rw [colExtend_natAdd, Matrix.mul_apply]
        simp
    rw [hfac]
    exact Matrix.rank_mul_le_right _ _
  · have hmul : rowTrunc n ℓ₂ F * colExtend n ℓ₂ V₀ = V₀ := by
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_add]
      simp [Matrix.one_apply, colExtend_castAdd, colExtend_natAdd]
    calc V₀.rank = (rowTrunc n ℓ₂ F * colExtend n ℓ₂ V₀).rank := by rw [hmul]
      _ ≤ (colExtend n ℓ₂ V₀).rank := Matrix.rank_mul_le_right _ _

/-- **Random Rows and Columns (RRC) transformed basis** (`article_asiacrypt.tex:279-284`, Def. 1):
given scrambling matrices `P ∈ GL_{m+ℓ₁}(F)`, `Q ∈ GL_{n+ℓ₂}(F)`, basis `B : Fin K → M_{m×n}(F)`,
and masking blocks `R, R', R''`, returns the transformed family `P [B_i R_i; R'_i R''_i] Q`. -/
def rrcTransform {m n K ℓ₁ ℓ₂ : ℕ} (P : GL (Fin (m + ℓ₁)) F) (Q : GL (Fin (n + ℓ₂)) F)
    (B : Fin K → Matrix (Fin m) (Fin n) F) (R : Fin K → Matrix (Fin m) (Fin ℓ₂) F)
    (R' : Fin K → Matrix (Fin ℓ₁) (Fin n) F) (R'' : Fin K → Matrix (Fin ℓ₁) (Fin ℓ₂) F) :
    Fin K → Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F :=
  fun i ↦ (P : Matrix _ _ F) * blockEmbed (B i) (R i) (R' i) (R'' i) * (Q : Matrix _ _ F)

theorem rrcTransform_apply {m n K ℓ₁ ℓ₂ : ℕ} (P : GL (Fin (m + ℓ₁)) F) (Q : GL (Fin (n + ℓ₂)) F)
    (B : Fin K → Matrix (Fin m) (Fin n) F) (R : Fin K → Matrix (Fin m) (Fin ℓ₂) F)
    (R' : Fin K → Matrix (Fin ℓ₁) (Fin n) F) (R'' : Fin K → Matrix (Fin ℓ₁) (Fin ℓ₂) F)
    (i : Fin K) :
    rrcTransform P Q B R R' R'' i =
      (P : Matrix _ _ F) * blockEmbed (B i) (R i) (R' i) (R'' i) * (Q : Matrix _ _ F) := by rfl

/-- The matrix code spanned by `rrcTransform P Q B R R' R''` (`article_asiacrypt.tex:282`). -/
noncomputable def rrcCode {m n K ℓ₁ ℓ₂ : ℕ} (P : GL (Fin (m + ℓ₁)) F) (Q : GL (Fin (n + ℓ₂)) F)
    (B : Fin K → Matrix (Fin m) (Fin n) F) (R : Fin K → Matrix (Fin m) (Fin ℓ₂) F)
    (R' : Fin K → Matrix (Fin ℓ₁) (Fin n) F) (R'' : Fin K → Matrix (Fin ℓ₁) (Fin ℓ₂) F) :
    Submodule F (Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F) :=
  Submodule.span F (Set.range (rrcTransform P Q B R R' R''))

theorem rrcCode_def {m n K ℓ₁ ℓ₂ : ℕ} (P : GL (Fin (m + ℓ₁)) F) (Q : GL (Fin (n + ℓ₂)) F)
    (B : Fin K → Matrix (Fin m) (Fin n) F) (R : Fin K → Matrix (Fin m) (Fin ℓ₂) F)
    (R' : Fin K → Matrix (Fin ℓ₁) (Fin n) F) (R'' : Fin K → Matrix (Fin ℓ₁) (Fin ℓ₂) F) :
    rrcCode P Q B R R' R'' = Submodule.span F (Set.range (rrcTransform P Q B R R' R'')) := by
  rfl

/-- If `B` is `F`-linearly independent, then `rrcTransform P Q B R R' R''` is `F`-linearly
independent, so `rrcCode P Q B R R' R''` has exact dimension `K`
(`article_asiacrypt.tex:279-284`). -/
theorem linearIndependent_rrcTransform {m n K ℓ₁ ℓ₂ : ℕ} (P : GL (Fin (m + ℓ₁)) F)
    (Q : GL (Fin (n + ℓ₂)) F) {B : Fin K → Matrix (Fin m) (Fin n) F}
    (hB : LinearIndependent F B) (R : Fin K → Matrix (Fin m) (Fin ℓ₂) F)
    (R' : Fin K → Matrix (Fin ℓ₁) (Fin n) F) (R'' : Fin K → Matrix (Fin ℓ₁) (Fin ℓ₂) F) :
    LinearIndependent F (rrcTransform P Q B R R' R'') := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  let πL : Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F →ₗ[F] Matrix (Fin m) (Fin n) F :=
    { toFun := fun M ↦
        rowTrunc m ℓ₁ F * (P⁻¹.val * M * Q⁻¹.val) *
          colExtend n ℓ₂ (1 : Matrix (Fin n) (Fin n) F)
      map_add' := fun M N ↦ by
        simp only [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun r M ↦ by
        simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] }
  have hπ_apply : ∀ j, πL (rrcTransform P Q B R R' R'' j) = B j := by
    intro j
    dsimp only [πL, LinearMap.coe_mk, AddHom.coe_mk]
    rw [rrcTransform_apply]
    have hconj : P⁻¹.val *
        (P.val * blockEmbed (B j) (R j) (R' j) (R'' j) * Q.val) * Q⁻¹.val =
        blockEmbed (B j) (R j) (R' j) (R'' j) :=
      gl_mul_cancel P Q (blockEmbed (B j) (R j) (R' j) (R'' j))
    rw [hconj, rowTrunc_mul_blockEmbed_mul_colExtend, Matrix.mul_one]
  have h0 := congrArg πL hc
  rw [map_sum, map_zero] at h0
  simp_rw [map_smul, hπ_apply] at h0
  exact Fintype.linearIndependent_iff.mp hB c h0 i

theorem finrank_rrcCode {m n K ℓ₁ ℓ₂ : ℕ} (P : GL (Fin (m + ℓ₁)) F) (Q : GL (Fin (n + ℓ₂)) F)
    {B : Fin K → Matrix (Fin m) (Fin n) F} (hB : LinearIndependent F B)
    (R : Fin K → Matrix (Fin m) (Fin ℓ₂) F) (R' : Fin K → Matrix (Fin ℓ₁) (Fin n) F)
    (R'' : Fin K → Matrix (Fin ℓ₁) (Fin ℓ₂) F) :
    Module.finrank F (rrcCode P Q B R R' R'') = K := by
  rw [rrcCode_def, finrank_span_eq_card (linearIndependent_rrcTransform P Q hB R R' R''),
    Fintype.card_fin]

end BlocksAndRRC

section GabidulinMatrixBasis

variable {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]

/-- Canonical `F`-basis of `RankMetric.matrixGabidulinCode γ g k` indexed by `Fin (k * m)` via
`(finProdFinEquiv : Fin k × Fin m ≃ Fin (k * m))`. -/
noncomputable def gabidulinMatrixBasis {k m n : ℕ} (γ : Module.Basis (Fin m) F E)
    (g : Fin n → E) : Fin (k * m) → Matrix (Fin m) (Fin n) F :=
  fun idx ↦
    let p := finProdFinEquiv.symm idx
    RankMetric.basisCoordMatrix γ
      (RankMetric.gabidulinEvalMap F g k (Pi.single p.1 (γ p.2)))

theorem gabidulinMatrixBasis_def {k m n : ℕ} (γ : Module.Basis (Fin m) F E)
    (g : Fin n → E) (idx : Fin (k * m)) :
    gabidulinMatrixBasis γ g idx =
      RankMetric.basisCoordMatrix γ
        (RankMetric.gabidulinEvalMap F g k
          (Pi.single (finProdFinEquiv.symm idx).1 (γ (finProdFinEquiv.symm idx).2))) := (rfl)

theorem gabidulinMatrixBasis_mem {k m n : ℕ} (γ : Module.Basis (Fin m) F E) (g : Fin n → E)
    (idx : Fin (k * m)) :
    gabidulinMatrixBasis γ g idx ∈ RankMetric.matrixGabidulinCode γ g k := by
  rw [gabidulinMatrixBasis_def]
  exact RankMetric.mem_matrixGabidulinCode_iff.mpr ⟨_, ⟨_, rfl⟩, rfl⟩

theorem linearIndependent_gabidulinMatrixBasis {k m n : ℕ} (γ : Module.Basis (Fin m) F E)
    {g : Fin n → E} (hg : LinearIndependent F g) (hkn : k ≤ n) :
    LinearIndependent F (gabidulinMatrixBasis γ g : Fin (k * m) → Matrix (Fin m) (Fin n) F) := by
  classical
  have : FiniteDimensional F E := Module.Finite.of_basis γ
  rw [Fintype.linearIndependent_iff]
  intro c hc idx
  let p := finProdFinEquiv.symm idx
  have hsum :
      RankMetric.basisCoordMatrix γ
          (RankMetric.gabidulinEvalMap F g k
            (fun j : Fin k ↦ ∑ r : Fin m, c (finProdFinEquiv (j, r)) • γ r)) = 0 := by
    rw [← hc]
    have hcoeff :
        (fun j : Fin k ↦ ∑ r : Fin m, c (finProdFinEquiv (j, r)) • γ r) =
          ∑ s : Fin (k * m),
            c s • Pi.single (M := fun _ ↦ E)
              (finProdFinEquiv.symm s).1 (γ (finProdFinEquiv.symm s).2) := by
      ext j
      rw [Finset.sum_apply]
      simp_rw [Pi.smul_apply]
      have hpart := Equiv.sum_comp finProdFinEquiv
        (fun s : Fin (k * m) ↦
          c s • Pi.single (M := fun _ ↦ E)
            (finProdFinEquiv.symm s).1 (γ (finProdFinEquiv.symm s).2) j)
      have heq :
          ∑ s : Fin (k * m),
              c s • Pi.single (M := fun _ ↦ E)
                (finProdFinEquiv.symm s).1 (γ (finProdFinEquiv.symm s).2) j =
            ∑ q : Fin k × Fin m,
              c (finProdFinEquiv q) •
                Pi.single (M := fun _ ↦ E)
                  (finProdFinEquiv.symm (finProdFinEquiv q)).1
                  (γ (finProdFinEquiv.symm (finProdFinEquiv q)).2) j := hpart.symm
      rw [heq]
      simp_rw [Equiv.symm_apply_apply]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single j]
      · simp
      · intro j' _ hj'
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        simp [Pi.single_eq_of_ne hj'.symm]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    rw [← RankMetric.basisCoordMatrixLinearEquiv_apply γ, hcoeff, map_sum, map_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [LinearMap.map_smul_of_tower, map_smul, RankMetric.basisCoordMatrixLinearEquiv_apply,
      gabidulinMatrixBasis_def]
  have hzero_vec :
      RankMetric.gabidulinEvalMap F g k
        (fun j : Fin k ↦ ∑ r : Fin m, c (finProdFinEquiv (j, r)) • γ r) = 0 :=
    (RankMetric.basisCoordMatrixLinearEquiv γ).injective
      (by simpa [RankMetric.basisCoordMatrixLinearEquiv_apply] using hsum)
  have hzero_coeff :
      (fun j : Fin k ↦ ∑ r : Fin m, c (finProdFinEquiv (j, r)) • γ r) = 0 :=
    RankMetric.gabidulinEvalMap_injective hg (by simpa using hkn)
      (hzero_vec.trans (map_zero _).symm)
  have hj := congrFun hzero_coeff p.1
  have hr := Fintype.linearIndependent_iff.mp γ.linearIndependent _ hj p.2
  have hidx : finProdFinEquiv p = idx := finProdFinEquiv.apply_symm_apply idx
  rw [← hidx]
  exact hr

theorem span_gabidulinMatrixBasis {k m n : ℕ} (γ : Module.Basis (Fin m) F E) {g : Fin n → E}
    (hg : LinearIndependent F g) (hkn : k ≤ n) :
    Submodule.span F
        (Set.range (gabidulinMatrixBasis γ g : Fin (k * m) → Matrix (Fin m) (Fin n) F)) =
      RankMetric.matrixGabidulinCode γ g k := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [Submodule.span_le]
    rintro _ ⟨idx, rfl⟩
    exact gabidulinMatrixBasis_mem γ g idx
  · rw [finrank_span_eq_card (linearIndependent_gabidulinMatrixBasis γ hg hkn),
      RankMetric.finrank_matrixGabidulinCode γ hg (by simpa using hkn),
      Fintype.card_fin, Fintype.card_fin, mul_comm]

end GabidulinMatrixBasis

section EGMCDistributionAndProblems

/-- Secret construction underlying an `EGMC(k, m, n, ℓ₁, ℓ₂)` matrix code
(`article_asiacrypt.tex:286-296`): a basis `γ` of `E / F`, an `F`-linearly independent evaluation
vector `g : Fin n → E`, a basis `B` of `Ψ_γ(G_g(n, k, m))`, invertible scrambling matrices `P, Q`,
and `k * m` triples of random masking blocks `(R, R', R'')`. -/
structure EGMCSecret (F E : Type*) [Field F] [Fintype F] [Field E] [Algebra F E]
    (k m n ℓ₁ ℓ₂ : ℕ) where
  /-- `F`-basis of `E`. -/
  γ : Module.Basis (Fin m) F E
  /-- Evaluation vector in `E^n`. -/
  g : Fin n → E
  hg : LinearIndependent F g
  /-- `F`-basis of the underlying matrix Gabidulin code `Ψ_γ(G_g(n, k, m))`. -/
  B : Fin (k * m) → Matrix (Fin m) (Fin n) F
  hB_li : LinearIndependent F B
  hB_span : Submodule.span F (Set.range B) = RankMetric.matrixGabidulinCode γ g k
  /-- Left scrambling matrix `P ∈ GL_{m + ℓ₁}(F)`. -/
  P : GL (Fin (m + ℓ₁)) F
  /-- Right scrambling matrix `Q ∈ GL_{n + ℓ₂}(F)`. -/
  Q : GL (Fin (n + ℓ₂)) F
  /-- Top-right masking blocks `Rᵢ ∈ M_{m × ℓ₂}(F)`. -/
  R : Fin (k * m) → Matrix (Fin m) (Fin ℓ₂) F
  /-- Bottom-left masking blocks `R'ᵢ ∈ M_{ℓ₁ × n}(F)`. -/
  R' : Fin (k * m) → Matrix (Fin ℓ₁) (Fin n) F
  /-- Bottom-right masking blocks `R''ᵢ ∈ M_{ℓ₁ × ℓ₂}(F)`. -/
  R'' : Fin (k * m) → Matrix (Fin ℓ₁) (Fin ℓ₂) F

/-- The public matrix code `C_mat` produced by an `EGMCSecret`
(`article_asiacrypt.tex:282, 294`). -/
noncomputable def EGMCSecret.code {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    {k m n ℓ₁ ℓ₂ : ℕ} (sk : EGMCSecret F E k m n ℓ₁ ℓ₂) :
    Submodule F (Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F) :=
  rrcCode sk.P sk.Q sk.B sk.R sk.R' sk.R''

theorem EGMCSecret.code_def {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    {k m n ℓ₁ ℓ₂ : ℕ} (sk : EGMCSecret F E k m n ℓ₁ ℓ₂) :
    sk.code = rrcCode sk.P sk.Q sk.B sk.R sk.R' sk.R'' := by rfl

theorem EGMCSecret.finrank_code {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    {k m n ℓ₁ ℓ₂ : ℕ} (sk : EGMCSecret F E k m n ℓ₁ ℓ₂) :
    Module.finrank F sk.code = k * m := by
  rw [EGMCSecret.code_def]
  exact finrank_rrcCode sk.P sk.Q sk.hB_li sk.R sk.R' sk.R''

/-- Every `EGMC` codeword is `P * [M_C R; R' R''] * Q` where `M_C ∈ Ψ_γ(G_g(n, k, m))`. -/
theorem EGMCSecret.mem_code_exists_block {F E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] {k m n ℓ₁ ℓ₂ : ℕ} (sk : EGMCSecret F E k m n ℓ₁ ℓ₂)
    {M : Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F} (hM : M ∈ sk.code) :
    ∃ (A : Matrix (Fin m) (Fin n) F) (R : Matrix (Fin m) (Fin ℓ₂) F)
      (R' : Matrix (Fin ℓ₁) (Fin n) F) (R'' : Matrix (Fin ℓ₁) (Fin ℓ₂) F),
      A ∈ RankMetric.matrixGabidulinCode sk.γ sk.g k ∧
      M = (sk.P : Matrix _ _ F) * blockEmbed A R R' R'' * (sk.Q : Matrix _ _ F) := by
  classical
  rw [EGMCSecret.code_def, rrcCode_def] at hM
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hM
  refine ⟨∑ i, c i • sk.B i, ∑ i, c i • sk.R i, ∑ i, c i • sk.R' i,
    ∑ i, c i • sk.R'' i, ?_, ?_⟩
  · rw [← sk.hB_span]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rw [← hc, Finsupp.sum_fintype c
      (fun i a ↦ a • rrcTransform sk.P sk.Q sk.B sk.R sk.R' sk.R'' i)
      (fun _ ↦ zero_smul _ _)]
    have hblock :
        blockEmbed (∑ i, c i • sk.B i) (∑ i, c i • sk.R i)
            (∑ i, c i • sk.R' i) (∑ i, c i • sk.R'' i) =
          ∑ i, c i • blockEmbed (sk.B i) (sk.R i) (sk.R' i) (sk.R'' i) := by
      ext r s
      rw [Matrix.sum_apply]
      refine Fin.addCases (m := m) (n := ℓ₁) (motive := fun r ↦
          blockEmbed (∑ i, c i • sk.B i) (∑ i, c i • sk.R i)
            (∑ i, c i • sk.R' i) (∑ i, c i • sk.R'' i) r s =
          ∑ i, (c i • blockEmbed (sk.B i) (sk.R i) (sk.R' i) (sk.R'' i)) r s)
        (fun r₀ ↦ ?_) (fun r₁ ↦ ?_) r
      · refine Fin.addCases (m := n) (n := ℓ₂) (motive := fun s ↦
            blockEmbed (∑ i, c i • sk.B i) (∑ i, c i • sk.R i)
              (∑ i, c i • sk.R' i) (∑ i, c i • sk.R'' i) (Fin.castAdd ℓ₁ r₀) s =
            ∑ i, (c i • blockEmbed (sk.B i) (sk.R i) (sk.R' i) (sk.R'' i))
              (Fin.castAdd ℓ₁ r₀) s)
          (fun s₀ ↦ by simp [Matrix.sum_apply, smul_eq_mul])
          (fun s₁ ↦ by simp [Matrix.sum_apply, smul_eq_mul]) s
      · refine Fin.addCases (m := n) (n := ℓ₂) (motive := fun s ↦
            blockEmbed (∑ i, c i • sk.B i) (∑ i, c i • sk.R i)
              (∑ i, c i • sk.R' i) (∑ i, c i • sk.R'' i) (Fin.natAdd m r₁) s =
            ∑ i, (c i • blockEmbed (sk.B i) (sk.R i) (sk.R' i) (sk.R'' i))
              (Fin.natAdd m r₁) s)
          (fun s₀ ↦ by simp [Matrix.sum_apply, smul_eq_mul])
          (fun s₁ ↦ by simp [Matrix.sum_apply, smul_eq_mul]) s
    rw [hblock, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [rrcTransform_apply, Matrix.mul_smul, Matrix.smul_mul]

/-- Predicate asserting that `C` is an `EGMC(k, m, n, ℓ₁, ℓ₂)` matrix code over `F`
(`article_asiacrypt.tex:286-296`). -/
def IsEGMCCode (F E : Type*) [Field F] [Fintype F] [Field E] [Algebra F E]
    (k m n ℓ₁ ℓ₂ : ℕ) (C : Submodule F (Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F)) : Prop :=
  ∃ sk : EGMCSecret F E k m n ℓ₁ ℓ₂, sk.code = C

theorem isEGMCCode_def (F E : Type*) [Field F] [Fintype F] [Field E] [Algebra F E]
    (k m n ℓ₁ ℓ₂ : ℕ) (C : Submodule F (Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F)) :
    IsEGMCCode F E k m n ℓ₁ ℓ₂ C ↔ ∃ sk : EGMCSecret F E k m n ℓ₁ ℓ₂, sk.code = C := Iff.rfl

theorem finrank_eq_of_isEGMCCode {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    {k m n ℓ₁ ℓ₂ : ℕ} {C : Submodule F (Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F)}
    (hC : IsEGMCCode F E k m n ℓ₁ ℓ₂ C) :
    Module.finrank F C = k * m := by
  rcases hC with ⟨sk, rfl⟩
  exact sk.finrank_code

/-- Explicit finite sample space of `EGMC(k, m, n, ℓ₁, ℓ₂)` (Definition 2, `def:egmc_distribution`,
`article_asiacrypt.tex:288-296`), using `Fin m → E` bases, `Fin n → E` evaluation vectors, `GL`
scramblers, and masking blocks. -/
structure EGMCSample (F E : Type*) [Field F] [Fintype F] [Field E] [Algebra F E]
    (k m n ℓ₁ ℓ₂ : ℕ) where
  /-- `F`-linearly independent tuple of `m` elements of `E`. -/
  γTuple : {γ : Fin m → E // LinearIndependent F γ}
  /-- `F`-linearly independent evaluation tuple in `E^n`. -/
  gTuple : {g : Fin n → E // LinearIndependent F g}
  /-- Left scrambling matrix `P ∈ GL_{m + ℓ₁}(F)`. -/
  P : GL (Fin (m + ℓ₁)) F
  /-- Right scrambling matrix `Q ∈ GL_{n + ℓ₂}(F)`. -/
  Q : GL (Fin (n + ℓ₂)) F
  /-- Top-right masking blocks `Rᵢ ∈ M_{m × ℓ₂}(F)`. -/
  R : Fin (k * m) → Matrix (Fin m) (Fin ℓ₂) F
  /-- Bottom-left masking blocks `R'ᵢ ∈ M_{ℓ₁ × n}(F)`. -/
  R' : Fin (k * m) → Matrix (Fin ℓ₁) (Fin n) F
  /-- Bottom-right masking blocks `R''ᵢ ∈ M_{ℓ₁ × ℓ₂}(F)`. -/
  R'' : Fin (k * m) → Matrix (Fin ℓ₁) (Fin ℓ₂) F

private def egmcSampleEquiv (F E : Type*) [Field F] [Fintype F] [Field E] [Algebra F E]
    (k m n ℓ₁ ℓ₂ : ℕ) :
    EGMCSample F E k m n ℓ₁ ℓ₂ ≃
      {γ : Fin m → E // LinearIndependent F γ} ×
      {g : Fin n → E // LinearIndependent F g} ×
      GL (Fin (m + ℓ₁)) F ×
      GL (Fin (n + ℓ₂)) F ×
      (Fin (k * m) → Matrix (Fin m) (Fin ℓ₂) F) ×
      (Fin (k * m) → Matrix (Fin ℓ₁) (Fin n) F) ×
      (Fin (k * m) → Matrix (Fin ℓ₁) (Fin ℓ₂) F) where
  toFun s := ⟨s.γTuple, s.gTuple, s.P, s.Q, s.R, s.R', s.R''⟩
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

scoped instance instFiniteEGMCSample {F E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] {k m n ℓ₁ ℓ₂ : ℕ} [Finite E] :
    Finite (EGMCSample F E k m n ℓ₁ ℓ₂) :=
  Equiv.finite_iff (egmcSampleEquiv F E k m n ℓ₁ ℓ₂) |>.mpr inferInstance

/-- Secret key extracted from an `EGMCSample` when `Module.finrank F E = m` and `k ≤ n`. -/
noncomputable def EGMCSample.toSecret {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    [Finite E] {k m n ℓ₁ ℓ₂ : ℕ} (hm : Module.finrank F E = m) (hkn : k ≤ n)
    (s : EGMCSample F E k m n ℓ₁ ℓ₂) :
    EGMCSecret F E k m n ℓ₁ ℓ₂ :=
  let γ : Module.Basis (Fin m) F E :=
    basisOfLinearIndependentOfCardEqFinrank' s.γTuple.1 s.γTuple.2 (by rw [hm, Fintype.card_fin])
  { γ := γ
    g := s.gTuple.1
    hg := s.gTuple.2
    B := gabidulinMatrixBasis γ s.gTuple.1
    hB_li := linearIndependent_gabidulinMatrixBasis γ s.gTuple.2 hkn
    hB_span := span_gabidulinMatrixBasis γ s.gTuple.2 hkn
    P := s.P
    Q := s.Q
    R := s.R
    R' := s.R'
    R'' := s.R'' }

theorem nonempty_egmcSample {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    [Finite E] {k m n ℓ₁ ℓ₂ : ℕ} (hm : Module.finrank F E = m) (hnm : n ≤ m) :
    Nonempty (EGMCSample F E k m n ℓ₁ ℓ₂) := by
  classical
  let b := Module.finBasisOfFinrankEq F E hm
  refine ⟨⟨⟨b, b.linearIndependent⟩,
    ⟨b ∘ Fin.castLE hnm, b.linearIndependent.comp _ (Fin.castLE_injective hnm)⟩,
    1, 1, 0, 0, 0⟩⟩

/-- **EGMC(`k, m, n, ℓ₁, ℓ₂`) distribution** (Definition 2, `def:egmc_distribution`,
`article_asiacrypt.tex:288-296`): uniform over the valid sample space pushed forward to the
generated matrix code. -/
noncomputable def egmcDistribution (F E : Type*) [Field F] [Fintype F] [Field E] [Algebra F E]
    [Finite E] {k m n ℓ₁ ℓ₂ : ℕ} (hm : Module.finrank F E = m) (hkn : k ≤ n) (hnm : n ≤ m) :
    PMF (Submodule F (Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F)) :=
  let _ : Fintype (EGMCSample F E k m n ℓ₁ ℓ₂) :=
    Fintype.ofFinite (EGMCSample F E k m n ℓ₁ ℓ₂)
  have _ : Nonempty (EGMCSample F E k m n ℓ₁ ℓ₂) := nonempty_egmcSample hm hnm
  (PMF.ofFintype (fun _ : EGMCSample F E k m n ℓ₁ ℓ₂ ↦
      (Fintype.card (EGMCSample F E k m n ℓ₁ ℓ₂) : ENNReal)⁻¹)
    (by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        (ENNReal.natCast_ne_top _))).map
    (fun s ↦ (s.toSecret hm hkn).code)

theorem mem_support_egmcDistribution_isEGMCCode {F E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] [Finite E] {k m n ℓ₁ ℓ₂ : ℕ}
    (hm : Module.finrank F E = m) (hkn : k ≤ n) (hnm : n ≤ m)
    {C : Submodule F (Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F)}
    (hC : C ∈ (egmcDistribution F E hm hkn hnm).support) :
    IsEGMCCode F E k m n ℓ₁ ℓ₂ C := by
  rw [egmcDistribution, PMF.support_map] at hC
  rcases hC with ⟨s, _, rfl⟩
  exact ⟨s.toSecret hm hkn, rfl⟩

/-- Uniform distribution over `(k * m)`-dimensional `F`-subspaces of
`Matrix (Fin (m+ℓ₁)) (Fin (n+ℓ₂)) F` when `k ≤ n` (`article_asiacrypt.tex:298-300`). -/
noncomputable def uniformMatrixCodeDistribution (F : Type*) [Field F] [Fintype F]
    {k m n ℓ₁ ℓ₂ : ℕ} (hkn : k ≤ n) :
    PMF (Submodule F (Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F)) :=
  let _ : Fintype {C : Submodule F (Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F) //
      Module.finrank F C = k * m} := Fintype.ofFinite _
  have hle : k * m ≤ (m + ℓ₁) * (n + ℓ₂) := by
    calc k * m = m * k := mul_comm k m
      _ ≤ (m + ℓ₁) * (n + ℓ₂) := Nat.mul_le_mul (by omega) (by omega)
  have hne : Nonempty {C : Submodule F (Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F) //
      Module.finrank F C = k * m} := by
    obtain ⟨w, hw⟩ := Submodule.exists_le_and_finrank_eq
      (⊤ : Submodule F (Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F))
      (by simpa [finrank_top, Module.finrank_matrix, Fintype.card_fin] using hle)
    exact ⟨⟨w, hw.2⟩⟩
  (PMF.ofFintype (fun _ : {C : Submodule F (Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F) //
      Module.finrank F C = k * m} ↦
      (Fintype.card {C : Submodule F (Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F) //
        Module.finrank F C = k * m} : ENNReal)⁻¹)
    (by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        (ENNReal.natCast_ne_top _))).map Subtype.val

/-- Distinguishing advantage of a Boolean distinguisher `D` on the **EGMC-Indistinguishability**
problem (Definition 3, `article_asiacrypt.tex:298-300`). -/
noncomputable def egmcIndistinguishabilityAdv (F E : Type*) [Field F] [Fintype F] [Field E]
    [Algebra F E] [Finite E] {k m n ℓ₁ ℓ₂ : ℕ} (hm : Module.finrank F E = m) (hkn : k ≤ n)
    (hnm : n ≤ m) (D : Submodule F (Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F) → Bool) : ℝ :=
  |((egmcDistribution F E hm hkn hnm).toOuterMeasure {C | D C = true}).toReal -
    ((uniformMatrixCodeDistribution F hkn).toOuterMeasure {C | D C = true}).toReal|

/-- Target of the **EGMC-Search** problem up to equivalent trapdoor (Definition 4,
`article_asiacrypt.tex:302-306`): retrieving a basis `γ`, an `F`-linearly independent evaluation
vector `g`, and full-rank compressions `U₀ ∈ F_q^{m × (m+ℓ₁)}`, `V₀ ∈ F_q^{(n+ℓ₂) × n}` such that
`U₀ C_mat V₀ = Ψ_γ(G_g(n, k, m))`. -/
structure EGMCSearchEquivalentTrapdoor (F E : Type*) [Field F] [Fintype F] [Field E] [Algebra F E]
    (k m n ℓ₁ ℓ₂ : ℕ) (C : Submodule F (Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F)) where
  /-- Recovered `F`-basis of `E`. -/
  γ : Module.Basis (Fin m) F E
  /-- Recovered `F`-linearly independent evaluation vector in `E^n`. -/
  g : Fin n → E
  hg : LinearIndependent F g
  /-- Full-rank row compression matrix `U₀ ∈ M_{m × (m + ℓ₁)}(F)`. -/
  U₀ : Matrix (Fin m) (Fin (m + ℓ₁)) F
  /-- Full-rank column compression matrix `V₀ ∈ M_{(n + ℓ₂) × n}(F)`. -/
  V₀ : Matrix (Fin (n + ℓ₂)) (Fin n) F
  hU₀_rank : U₀.rank = m
  hV₀_rank : V₀.rank = n
  hcomp : C.map (compressMap U₀ V₀) = RankMetric.matrixGabidulinCode γ g k

/-- Non-vacuity witness: there exists an `EGMCSecret` (hence an `IsEGMCCode`) for `F = ZMod 2`,
`E = GaloisField 2 2`, `k = 1`, `n = m = 2`, `ℓ₁ = ℓ₂ = 1`. -/
theorem exists_isEGMCCode_nondegenerate :
    ∃ C : Submodule (ZMod 2) (Matrix (Fin (2 + 1)) (Fin (2 + 1)) (ZMod 2)),
      IsEGMCCode (ZMod 2) (GaloisField 2 2) 1 2 2 1 1 C ∧
      Module.finrank (ZMod 2) C = 1 * 2 := by
  have hm : Module.finrank (ZMod 2) (GaloisField 2 2) = 2 :=
    GaloisField.finrank (p := 2) (n := 2) (by decide)
  obtain ⟨s⟩ := nonempty_egmcSample (F := ZMod 2) (E := GaloisField 2 2)
    (k := 1) (ℓ₁ := 1) (ℓ₂ := 1) hm le_rfl
  let sk := s.toSecret hm (by omega)
  exact ⟨sk.code, ⟨sk, rfl⟩, sk.finrank_code⟩

end EGMCDistributionAndProblems

end Papers.arxiv_2608_03328
