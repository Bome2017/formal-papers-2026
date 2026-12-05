module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Yesypenko, "Quasi-Optimal Randomized
   Recovery of $\mathcal{H}^2$ Matrices", arXiv:2610.04574, https://arxiv.org/abs/2610.04574.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_04574.OneLevelSplit

import TauCeti.Analysis.Matrix.MeasurableSpace

/-!
# Deterministic One-Level Boxwise Recovery with Sketch Reuse

Formalizes Algorithm 2 (one-level boxwise recovery by parallel block nullification, coordinate
rotation, and Moore–Penrose block extraction), Borel measurability, and the deterministic
row/column error bound in Lean with standard axioms.

## Main declarations
* `Papers.arxiv_2610_04574.pinv_conjTranspose_mul_of_isUnitaryMatrix`
* `Papers.arxiv_2610_04574.BoxPartition.recoveredBases`
* `Papers.arxiv_2610_04574.OneLevelRecoveryOut`,
  `Papers.arxiv_2610_04574.BoxPartition.singleLevelRecovery`,
  `Papers.arxiv_2610_04574.BoxPartition.singleLevelCompletedApprox`
* `Papers.arxiv_2610_04574.BoxPartition.boxRowErrSq`,
  `Papers.arxiv_2610_04574.BoxPartition.frobenius_norm_sq_sub_singleLevelCompletedApprox_le`

## Source correspondence
Corresponds to `main_flat.tex`.

## Formalization Notes
None.
-/
public section
noncomputable section
open MeasureTheory
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace Matrix
  Matrix.Norms.Frobenius
namespace Papers.arxiv_2610_04574
/-- Unitary left-multiplication equivariance `(Wᴴ * G)† = G† * W` of `Matrix.pinv`. -/
theorem pinv_conjTranspose_mul_of_isUnitaryMatrix {m m' n 𝕜 : Type*} [Fintype m] [DecidableEq m]
    [Fintype m'] [DecidableEq m'] [Fintype n] [RCLike 𝕜] {W : Matrix m m' 𝕜}
    (hW : IsUnitaryMatrix W) (G : Matrix m n 𝕜) : (Wᴴ * G).pinv = G.pinv * W := by
  obtain ⟨h1, h2, h3, h4⟩ := Matrix.isMoorePenroseInverse_iff.mp G.isMoorePenroseInverse_pinv
  have hAX : (Wᴴ * G) * (G.pinv * W) = Wᴴ * (G * G.pinv) * W := by simp only [Matrix.mul_assoc]
  have hXA : (G.pinv * W) * (Wᴴ * G) = G.pinv * G := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc W, hW.2, Matrix.one_mul]
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr (Matrix.isMoorePenroseInverse_iff.mpr
    ⟨?_, by rw [hXA, ← Matrix.mul_assoc, h2], ?_, hXA ▸ h4⟩)
  · calc (Wᴴ * G) * (G.pinv * W) * (Wᴴ * G)
        = Wᴴ * (G * G.pinv) * (W * Wᴴ) * G := by rw [hAX]; simp only [Matrix.mul_assoc]
      _ = Wᴴ * G := by rw [hW.2, Matrix.mul_one, Matrix.mul_assoc Wᴴ, h1]
  · rw [hAX, Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, h3.eq, ← Matrix.mul_assoc]
/-- Right-inverse identity `G * G† = 1` when `G * Gᴴ` is positive definite. -/
theorem mul_pinv_eq_one_of_posDef {m n 𝕜 : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [RCLike 𝕜] {G : Matrix m n 𝕜} (hG : (G * Gᴴ).PosDef) : G * G.pinv = 1 := by
  have hv := (Matrix.isUnit_self_mul_conjTranspose_iff_vecMul_injective G).mp hG.isUnit
  rw [Matrix.pinv_eq_of_vecMul_injective hv, ← Matrix.mul_assoc]
  exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hG.isUnit)
private lemma frobenius_norm_mul_unitary_right {m n n' 𝕜 : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] [Fintype n'] [DecidableEq n'] [RCLike 𝕜]
    (M : Matrix m n 𝕜) {W : Matrix n n' 𝕜} (hW : IsUnitaryMatrix W) : ‖M * W‖ = ‖M‖ := by
  simpa using hW.conjTranspose.isOrthonormalCols.frobenius_norm_mul_conjTranspose M
namespace BoxPartition
variable {B : Type*} [Fintype B] [DecidableEq B] {Dom : B → Type*} [∀ τ, Fintype (Dom τ)]
  (P : BoxPartition B Dom)
/-- Rows of a sketch or test matrix restricted to a single box `τ`. -/
def boxTestBlock {κ 𝕜 : Type*} (Ω : Matrix P.TotalIdx κ 𝕜) (τ : B) : Matrix (Dom τ) κ 𝕜 :=
  Ω.submatrix (fun i ↦ ⟨τ, i⟩) id
theorem boxTestBlock_def {κ 𝕜 : Type*} (Ω : Matrix P.TotalIdx κ 𝕜) (τ : B) :
    P.boxTestBlock Ω τ = Ω.submatrix (fun i ↦ ⟨τ, i⟩) id := by rfl
@[simp, grind =] theorem boxTestBlock_apply {κ 𝕜 : Type*} (Ω : Matrix P.TotalIdx κ 𝕜)
    (τ : B) (i : Dom τ) (j : κ) : P.boxTestBlock Ω τ i j = Ω ⟨τ, i⟩ j := by rfl
/-- Near-field stacked test matrix. -/
def nearTestBlock {κ 𝕜 : Type*} (Ω : Matrix P.TotalIdx κ 𝕜) (τ : B) : Matrix (P.NearIdx τ) κ 𝕜 :=
  Ω.submatrix (fun x ↦ ⟨x.1.1, x.2⟩) id
theorem nearTestBlock_def {κ 𝕜 : Type*} (Ω : Matrix P.TotalIdx κ 𝕜) (τ : B) :
    P.nearTestBlock Ω τ = Ω.submatrix (fun x ↦ ⟨x.1.1, x.2⟩) id := by rfl
@[simp, grind =] theorem nearTestBlock_apply {κ 𝕜 : Type*} (Ω : Matrix P.TotalIdx κ 𝕜)
    (τ : B) (x : P.NearIdx τ) (j : κ) : P.nearTestBlock Ω τ x j = Ω ⟨x.1.1, x.2⟩ j := by rfl
/-- Far-field stacked test matrix $\mathbf{\Omega}_{\mathsf{F}}$. -/
def farTestBlock {κ 𝕜 : Type*} (Ω : Matrix P.TotalIdx κ 𝕜) (τ : B) : Matrix (P.FarIdx τ) κ 𝕜 :=
  Ω.submatrix (fun x ↦ ⟨x.1.1, x.2⟩) id
theorem farTestBlock_def {κ 𝕜 : Type*} (Ω : Matrix P.TotalIdx κ 𝕜) (τ : B) :
    P.farTestBlock Ω τ = Ω.submatrix (fun x ↦ ⟨x.1.1, x.2⟩) id := by rfl
@[simp, grind =] theorem farTestBlock_apply {κ 𝕜 : Type*} (Ω : Matrix P.TotalIdx κ 𝕜)
    (τ : B) (x : P.FarIdx τ) (j : κ) : P.farTestBlock Ω τ x j = Ω ⟨x.1.1, x.2⟩ j := by rfl
/-- Near/far row decomposition of `(A * Ω)_τ`. -/
theorem boxTestBlock_mul_eq {κ 𝕜 : Type*} [Semiring 𝕜]
    (A : Matrix P.TotalIdx P.TotalIdx 𝕜) (Ω : Matrix P.TotalIdx κ 𝕜) (τ : B) :
    P.boxTestBlock (A * Ω) τ =
      P.nearRowBlock A τ * P.nearTestBlock Ω τ + P.farRowBlock A τ * P.farTestBlock Ω τ := by
  ext i j; simp only [boxTestBlock_apply, Matrix.mul_apply, Matrix.add_apply, nearRowBlock_apply,
    nearTestBlock_apply, farRowBlock_apply, farTestBlock_apply]
  rw [← (P.nearFarEquiv τ).sum_comp, Fintype.sum_sum_type]
  simp [nearFarEquiv_inl, nearFarEquiv_inr]
/-- Orthonormal nullspace matrix annihilating `nearTestBlock`. -/
def nullCols {κ 𝕜 : Type*} [Fintype κ] [DecidableEq κ] [RCLike 𝕜]
    (Ω : Matrix P.TotalIdx κ 𝕜) (p : ℕ) (τ : B) : Matrix κ (Fin (P.k τ + p)) 𝕜 :=
  orthonormalNullCols (P.nearTestBlock Ω τ) (P.k τ + p)
theorem nullCols_def {κ 𝕜 : Type*} [Fintype κ] [DecidableEq κ] [RCLike 𝕜]
    (Ω : Matrix P.TotalIdx κ 𝕜) (p : ℕ) (τ : B) :
    P.nullCols Ω p τ = orthonormalNullCols (P.nearTestBlock Ω τ) (P.k τ + p) := by rfl
theorem isOrthonormalCols_nullCols {κ 𝕜 : Type*} [Fintype κ] [DecidableEq κ] [RCLike 𝕜]
    (Ω : Matrix P.TotalIdx κ 𝕜) {p : ℕ} {τ : B}
    (hs : P.nearDim τ + (P.k τ + p) ≤ Fintype.card κ) : IsOrthonormalCols (P.nullCols Ω p τ) :=
  isOrthonormalCols_orthonormalNullCols (by rwa [P.card_nearIdx τ])
theorem nearTestBlock_mul_nullCols {κ 𝕜 : Type*} [Fintype κ] [DecidableEq κ] [RCLike 𝕜]
    (Ω : Matrix P.TotalIdx κ 𝕜) {p : ℕ} {τ : B} (hs : P.nearDim τ + (P.k τ + p) ≤ Fintype.card κ) :
    P.nearTestBlock Ω τ * P.nullCols Ω p τ = 0 :=
  mul_orthonormalNullCols_eq_zero (by rwa [P.card_nearIdx τ])
/-- Nullified box sketch $\mathbf{Y}_\tau \mathbf{K}_\Omega$. -/
def nullifyTestBlock {κ 𝕜 : Type*} [Fintype κ] [DecidableEq κ] [RCLike 𝕜]
    (p : ℕ) (Y Ω : Matrix P.TotalIdx κ 𝕜) (τ : B) : Matrix (Dom τ) (Fin (P.k τ + p)) 𝕜 :=
  P.boxTestBlock Y τ * P.nullCols Ω p τ
/-- Exact nullified sketch identity. -/
theorem nullifiedSketch_eq_farRowBlock_mul {κ 𝕜 : Type*} [Fintype κ] [DecidableEq κ] [RCLike 𝕜]
    (A : Matrix P.TotalIdx P.TotalIdx 𝕜) (Ω : Matrix P.TotalIdx κ 𝕜) {p : ℕ} {τ : B}
    (hs : P.nearDim τ + (P.k τ + p) ≤ Fintype.card κ) :
    P.boxTestBlock (A * Ω) τ * P.nullCols Ω p τ =
      P.farRowBlock A τ * (P.farTestBlock Ω τ * P.nullCols Ω p τ) := by
  rw [P.boxTestBlock_mul_eq A Ω τ, Matrix.add_mul, Matrix.mul_assoc,
    P.nearTestBlock_mul_nullCols Ω hs, Matrix.mul_zero, zero_add, Matrix.mul_assoc]
section BasisRecovery
variable [∀ τ, DecidableEq (Dom τ)] {κ 𝕜 : Type*} [Fintype κ] [DecidableEq κ] [RCLike 𝕜]
/-- Surviving left singular basis for box `τ` recovered from the nullified sketch. -/
def recoveredSurvBasis (p : ℕ) (Y Ω : Matrix P.TotalIdx κ 𝕜) (τ : B) :
    Matrix (Dom τ) (Fin (P.k τ)) 𝕜 := if hτ : τ ∈ P.proc then
  topLeftSingularCols (P.boxTestBlock Y τ * P.nullCols Ω p τ) (P.k τ) (P.k_le τ hτ) else 0
theorem recoveredSurvBasis_def (p : ℕ) (Y Ω : Matrix P.TotalIdx κ 𝕜) (τ : B) :
    P.recoveredSurvBasis p Y Ω τ = if hτ : τ ∈ P.proc then
      topLeftSingularCols (P.boxTestBlock Y τ * P.nullCols Ω p τ) (P.k τ) (P.k_le τ hτ)
    else 0 := by rfl
/-- Complementary left singular basis for box `τ` recovered from the nullified sketch. -/
def recoveredResBasis (p : ℕ) (Y Ω : Matrix P.TotalIdx κ 𝕜) (τ : B) :
    Matrix (Dom τ) (P.ResIdx τ) 𝕜 := if hτ : τ ∈ P.proc then
  (complLeftSingularCols (P.boxTestBlock Y τ * P.nullCols Ω p τ) (P.k τ)
    (P.k_le τ hτ)).submatrix id (Fin.cast (P.resDim_apply τ)) else 0
theorem recoveredResBasis_def (p : ℕ) (Y Ω : Matrix P.TotalIdx κ 𝕜) (τ : B) :
    P.recoveredResBasis p Y Ω τ = if hτ : τ ∈ P.proc then
      (complLeftSingularCols (P.boxTestBlock Y τ * P.nullCols Ω p τ) (P.k τ)
        (P.k_le τ hτ)).submatrix id (Fin.cast (P.resDim_apply τ)) else 0 := by rfl
/-- Local target and source bases recovered by parallel block nullification in Algorithm 2. -/
def recoveredBases (p : ℕ) (Y Z Ω Ψ : Matrix P.TotalIdx κ 𝕜) : OneLevelBases P 𝕜 :=
  ⟨P.recoveredSurvBasis p Y Ω, P.recoveredResBasis p Y Ω,
   P.recoveredSurvBasis p Z Ψ, P.recoveredResBasis p Z Ψ⟩
theorem recoveredBases_def (p : ℕ) (Y Z Ω Ψ : Matrix P.TotalIdx κ 𝕜) :
    P.recoveredBases p Y Z Ω Ψ = ⟨P.recoveredSurvBasis p Y Ω, P.recoveredResBasis p Y Ω,
      P.recoveredSurvBasis p Z Ψ, P.recoveredResBasis p Z Ψ⟩ := by rfl
@[simp, grind =] theorem recoveredBases_U_S (p : ℕ) (Y Z Ω Ψ : Matrix P.TotalIdx κ 𝕜) :
    (P.recoveredBases p Y Z Ω Ψ).U_S = P.recoveredSurvBasis p Y Ω := by rfl
@[simp, grind =] theorem recoveredBases_U_R (p : ℕ) (Y Z Ω Ψ : Matrix P.TotalIdx κ 𝕜) :
    (P.recoveredBases p Y Z Ω Ψ).U_R = P.recoveredResBasis p Y Ω := by rfl
@[simp, grind =] theorem recoveredBases_V_S (p : ℕ) (Y Z Ω Ψ : Matrix P.TotalIdx κ 𝕜) :
    (P.recoveredBases p Y Z Ω Ψ).V_S = P.recoveredSurvBasis p Z Ψ := by rfl
@[simp, grind =] theorem recoveredBases_V_R (p : ℕ) (Y Z Ω Ψ : Matrix P.TotalIdx κ 𝕜) :
    (P.recoveredBases p Y Z Ω Ψ).V_R = P.recoveredResBasis p Z Ψ := by rfl
@[simp] theorem swap_recoveredBases (p : ℕ) (Y Z Ω Ψ : Matrix P.TotalIdx κ 𝕜) :
    (P.recoveredBases p Y Z Ω Ψ).swap = P.recoveredBases p Z Y Ψ Ω := by
  rw [OneLevelBases.swap_def, recoveredBases_def, recoveredBases_def]
theorem isUnitary_recoveredBases (p : ℕ) (Y Z Ω Ψ : Matrix P.TotalIdx κ 𝕜) :
    (P.recoveredBases p Y Z Ω Ψ).IsUnitary := by
  rw [OneLevelBases.isUnitary_iff]; intro τ hτ
  have hcast (M : Matrix (Dom τ) (Fin (P.k τ + p)) 𝕜) :
      IsUnitaryMatrix (Matrix.fromCols (topLeftSingularCols M (P.k τ) (P.k_le τ hτ))
        ((complLeftSingularCols M (P.k τ) (P.k_le τ hτ)).submatrix id
          (Fin.cast (P.resDim_apply τ)))) := by
    let e := Equiv.sumCongr (Equiv.refl (Fin (P.k τ)))
      (Fin.castOrderIso (P.resDim_apply τ)).toEquiv
    rw [show Matrix.fromCols (topLeftSingularCols M (P.k τ) (P.k_le τ hτ))
        ((complLeftSingularCols M (P.k τ) (P.k_le τ hτ)).submatrix id
          (Fin.cast (P.resDim_apply τ))) =
        (Matrix.fromCols (topLeftSingularCols M (P.k τ) (P.k_le τ hτ))
        (complLeftSingularCols M (P.k τ) (P.k_le τ hτ))).submatrix (Equiv.refl _) e from by
      ext _ (_ | _) <;> rfl]
    exact (isUnitaryMatrix_fromCols_leftSingularCols M _ _).submatrix_equiv _ _
  simp only [recoveredBases_U_S, recoveredBases_U_R, recoveredBases_V_S, recoveredBases_V_R,
    recoveredSurvBasis, recoveredResBasis, hτ, ↓reduceDIte]; exact ⟨hcast _, hcast _⟩
end BasisRecovery
/-- Near-field surviving coordinates relative to box `τ`. -/
abbrev NearSurvIdx (τ : B) : Type _ := Σ σ : P.near τ, BoxSurvIdx P.proc Dom P.k σ.1
/-- Near-field complementary coordinates relative to box `τ`. -/
abbrev NearResIdx (τ : B) : Type _ := Σ σ : P.near τ, BoxResIdx P.proc P.ResIdx σ.1
/-- Near-field split `(S, R)` coordinates relative to box `τ`. -/
abbrev NearSplitIdx (τ : B) : Type _ := P.NearSurvIdx τ ⊕ P.NearResIdx τ
/-- Far-field surviving coordinates relative to box `τ`. -/
abbrev FarSurvIdx (τ : B) : Type _ := Σ σ : P.farBoxes τ, BoxSurvIdx P.proc Dom P.k σ.1
/-- Far-field complementary coordinates relative to box `τ`. -/
abbrev FarResIdx (τ : B) : Type _ := Σ σ : P.farBoxes τ, BoxResIdx P.proc P.ResIdx σ.1
/-- Far-field split `(S, R)` coordinates relative to box `τ`. -/
abbrev FarSplitIdx (τ : B) : Type _ := P.FarSurvIdx τ ⊕ P.FarResIdx τ
private lemma sum_complIdx (f : P.ComplIdx → ℝ) : ∑ i : P.ComplIdx, f i =
    ∑ τ : P.proc, ∑ r : P.ResIdx τ.1, f ⟨τ.1, .compressed τ.2 r⟩ := by
  rw [← Finset.univ_sigma_univ, Finset.sum_sigma, ← Finset.sum_subset (Finset.subset_univ P.proc)]
  · rw [← Finset.sum_attach P.proc]; exact Finset.sum_congr rfl fun ⟨τ, hτ⟩ _ ↦ by
      rw [← (BoxResIdx.compressedEquiv hτ).symm.sum_comp]; rfl
  · intro τ _ hτ; have := BoxResIdx.isEmpty_of_not_mem (Res := P.ResIdx) hτ; simp
private lemma sum_sigma_near_add_far {Col : B → Type*} [∀ σ, Fintype (Col σ)]
    (τ : B) (f : (Σ σ : B, Col σ) → ℝ) : ∑ j : Σ σ : B, Col σ, f j =
      (∑ x : Σ σ : P.near τ, Col σ.1, f ⟨x.1.1, x.2⟩) +
      (∑ y : Σ σ : P.farBoxes τ, Col σ.1, f ⟨y.1.1, y.2⟩) := by
  let e : (Σ σ : P.near τ, Col σ.1) ⊕ (Σ σ : P.farBoxes τ, Col σ.1) ≃ Σ σ : B, Col σ :=
    { toFun := fun s ↦ s.elim (fun x ↦ ⟨x.1.1, x.2⟩) (fun y ↦ ⟨y.1.1, y.2⟩)
      invFun := fun j ↦ if h : j.1 ∈ P.near τ then .inl ⟨⟨j.1, h⟩, j.2⟩
        else .inr ⟨⟨j.1, P.mem_farBoxes_iff.mpr h⟩, j.2⟩
      left_inv := by rintro (⟨⟨σ, hσ⟩, c⟩ | ⟨⟨σ, hσ⟩, c⟩); · simp [hσ]
                     simp [P.mem_farBoxes_iff.mp hσ]
      right_inv := fun j ↦ by obtain ⟨σ, c⟩ := j; by_cases h : σ ∈ P.near τ <;> simp [h] }
  rw [← e.sum_comp, Fintype.sum_sum_type]; rfl
end BoxPartition

namespace OneLevelBases
section NoDecidableDom
variable {B : Type*} [Fintype B] [DecidableEq B] {Dom : B → Type*} [∀ τ, Fintype (Dom τ)]
  {P : BoxPartition B Dom} {𝕜 : Type*} [RCLike 𝕜] (bases : OneLevelBases P 𝕜)
/-- Rotated complementary left sketch `(U_R)ᴴ * Y`. -/
def rotResLeft (bases : OneLevelBases P 𝕜) {κ : Type*} (Y : Matrix P.TotalIdx κ 𝕜) :
    Matrix P.ComplIdx κ 𝕜 := (bases.U_R_global)ᴴ * Y
/-- Rotated complementary right test matrix `(V_R)ᴴ * Ω`. -/
def rotResRight (bases : OneLevelBases P 𝕜) {κ : Type*} (Ω : Matrix P.TotalIdx κ 𝕜) :
    Matrix P.ComplIdx κ 𝕜 := (bases.V_R_global)ᴴ * Ω
@[simp] theorem swap_rotResLeft {κ : Type*} (M : Matrix P.TotalIdx κ 𝕜) :
    bases.swap.rotResLeft M = bases.rotResRight M := by simp [rotResLeft, rotResRight]
@[simp] theorem swap_rotResRight {κ : Type*} (M : Matrix P.TotalIdx κ 𝕜) :
    bases.swap.rotResRight M = bases.rotResLeft M := by simp [rotResLeft, rotResRight]
theorem rotResLeft_compressed_submatrix {κ : Type*} (Y : Matrix P.TotalIdx κ 𝕜)
    {τ : B} (hτ : τ ∈ P.proc) :
    (bases.rotResLeft Y).submatrix (fun r ↦ ⟨τ, .compressed hτ r⟩) id =
      (bases.U_R τ)ᴴ * P.boxTestBlock Y τ := by
  have h := conjTranspose_blockDiagonal'_mul_submatrix bases.U_R_box Y τ
  ext r j; simpa [rotResLeft, U_R_global_def, BoxPartition.boxTestBlock, Matrix.mul_apply] using
    congrArg (fun M ↦ M (.compressed hτ r) j) h
end NoDecidableDom
section DecidableDom
variable {B : Type*} [Fintype B] [DecidableEq B] {Dom : B → Type*} [∀ τ, Fintype (Dom τ)]
  [∀ τ, DecidableEq (Dom τ)] {P : BoxPartition B Dom} {𝕜 : Type*} [RCLike 𝕜]
  (bases : OneLevelBases P 𝕜)
/-- Block-diagonal target basis on near boxes of `τ`. -/
def U_near (bases : OneLevelBases P 𝕜) (τ : B) : Matrix (P.NearIdx τ) (P.NearSplitIdx τ) 𝕜 :=
  Matrix.fromCols (Matrix.blockDiagonal' fun σ : P.near τ ↦ bases.U_S_box σ.1)
    (Matrix.blockDiagonal' fun σ : P.near τ ↦ bases.U_R_box σ.1)
/-- Block-diagonal source basis on near boxes of `τ`. -/
def V_near (bases : OneLevelBases P 𝕜) (τ : B) : Matrix (P.NearIdx τ) (P.NearSplitIdx τ) 𝕜 :=
  Matrix.fromCols (Matrix.blockDiagonal' fun σ : P.near τ ↦ bases.V_S_box σ.1)
    (Matrix.blockDiagonal' fun σ : P.near τ ↦ bases.V_R_box σ.1)
/-- Block-diagonal source basis on far boxes of `τ`. -/
def V_far (bases : OneLevelBases P 𝕜) (τ : B) : Matrix (P.FarIdx τ) (P.FarSplitIdx τ) 𝕜 :=
  Matrix.fromCols (Matrix.blockDiagonal' fun σ : P.farBoxes τ ↦ bases.V_S_box σ.1)
    (Matrix.blockDiagonal' fun σ : P.farBoxes τ ↦ bases.V_R_box σ.1)
theorem isUnitaryMatrix_U_near (h : bases.IsUnitary) (τ : B) : IsUnitaryMatrix (bases.U_near τ) :=
  isUnitaryMatrix_fromCols_blockDiagonal' fun σ ↦ by
    simpa [bases.U_box_def] using bases.isUnitaryMatrix_U_box h σ.1
theorem isUnitaryMatrix_V_near (h : bases.IsUnitary) (τ : B) : IsUnitaryMatrix (bases.V_near τ) :=
  isUnitaryMatrix_fromCols_blockDiagonal' fun σ ↦ by
    simpa [bases.V_box_def] using bases.isUnitaryMatrix_V_box h σ.1
theorem isUnitaryMatrix_V_far (h : bases.IsUnitary) (τ : B) : IsUnitaryMatrix (bases.V_far τ) :=
  isUnitaryMatrix_fromCols_blockDiagonal' fun σ ↦ by
    simpa [bases.V_box_def] using bases.isUnitaryMatrix_V_box h σ.1
/-- Rotated surviving left sketch `(U_S)ᴴ * Y`. -/
def rotSurvLeft (bases : OneLevelBases P 𝕜) {κ : Type*} (Y : Matrix P.TotalIdx κ 𝕜) :
    Matrix P.SurvIdx κ 𝕜 := (bases.U_S_global)ᴴ * Y
/-- Rotated surviving right test matrix `(V_S)ᴴ * Ω`. -/
def rotSurvRight (bases : OneLevelBases P 𝕜) {κ : Type*} (Ω : Matrix P.TotalIdx κ 𝕜) :
    Matrix P.SurvIdx κ 𝕜 := (bases.V_S_global)ᴴ * Ω
@[simp] theorem swap_rotSurvLeft {κ : Type*} (M : Matrix P.TotalIdx κ 𝕜) :
    bases.swap.rotSurvLeft M = bases.rotSurvRight M := by simp [rotSurvLeft, rotSurvRight]
@[simp] theorem swap_rotSurvRight {κ : Type*} (M : Matrix P.TotalIdx κ 𝕜) :
    bases.swap.rotSurvRight M = bases.rotSurvLeft M := by simp [rotSurvLeft, rotSurvRight]
/-- Rotated near-field right test matrix. -/
def rotNearRight (bases : OneLevelBases P 𝕜) {κ : Type*} (Ω : Matrix P.TotalIdx κ 𝕜) (τ : B) :
    Matrix (P.NearSplitIdx τ) κ 𝕜 :=
  Matrix.fromRows ((bases.rotSurvRight Ω).submatrix (fun a ↦ ⟨a.1.1, a.2⟩) id)
    ((bases.rotResRight Ω).submatrix (fun b ↦ ⟨b.1.1, b.2⟩) id)
/-- Rotated near-field left test matrix $\widehat{\mathbf{G}}_\Psi$. -/
def rotNearLeft (bases : OneLevelBases P 𝕜) {κ : Type*} (Ψ : Matrix P.TotalIdx κ 𝕜) (τ : B) :
    Matrix (P.NearSplitIdx τ) κ 𝕜 :=
  Matrix.fromRows ((bases.rotSurvLeft Ψ).submatrix (fun a ↦ ⟨a.1.1, a.2⟩) id)
    ((bases.rotResLeft Ψ).submatrix (fun b ↦ ⟨b.1.1, b.2⟩) id)
/-- Rotated far-field right test matrix $\widehat{\mathbf{\Omega}}_{\mathsf{F}}$. -/
def rotFarRight (bases : OneLevelBases P 𝕜) {κ : Type*} (Ω : Matrix P.TotalIdx κ 𝕜) (τ : B) :
    Matrix (P.FarSplitIdx τ) κ 𝕜 :=
  Matrix.fromRows ((bases.rotSurvRight Ω).submatrix (fun a ↦ ⟨a.1.1, a.2⟩) id)
    ((bases.rotResRight Ω).submatrix (fun b ↦ ⟨b.1.1, b.2⟩) id)
@[simp] theorem swap_rotNearRight {κ : Type*} (M : Matrix P.TotalIdx κ 𝕜) (τ : B) :
    bases.swap.rotNearRight M τ = bases.rotNearLeft M τ := by simp [rotNearRight, rotNearLeft]
private lemma rotSub_eq (S : Finset B) {κ : Type*} (Ω : Matrix P.TotalIdx κ 𝕜) :
    Matrix.fromRows ((bases.rotSurvRight Ω).submatrix
      (fun a : Σ σ : S, BoxSurvIdx P.proc Dom P.k σ.1 ↦ ⟨a.1.1, a.2⟩) id)
      ((bases.rotResRight Ω).submatrix
      (fun b : Σ σ : S, BoxResIdx P.proc P.ResIdx σ.1 ↦ ⟨b.1.1, b.2⟩) id) =
    (Matrix.fromCols (Matrix.blockDiagonal' fun σ : S ↦ bases.V_S_box σ.1)
      (Matrix.blockDiagonal' fun σ : S ↦ bases.V_R_box σ.1))ᴴ *
      Ω.submatrix (fun x : Σ σ : S, Dom σ.1 ↦ ⟨x.1.1, x.2⟩) id := by
  let ΩS := Ω.submatrix (fun x : Σ σ : S, Dom σ.1 ↦ ⟨x.1.1, x.2⟩) id
  have hS := conjTranspose_blockDiagonal'_mul_submatrix bases.V_S_box Ω
  have hR := conjTranspose_blockDiagonal'_mul_submatrix bases.V_R_box Ω
  have hS' := conjTranspose_blockDiagonal'_mul_submatrix (fun σ : S ↦ bases.V_S_box σ.1) ΩS
  have hR' := conjTranspose_blockDiagonal'_mul_submatrix (fun σ : S ↦ bases.V_R_box σ.1) ΩS
  rw [rotSurvRight, V_S_global_def, rotResRight, V_R_global_def, conjTranspose_fromCols,
    Matrix.fromRows_mul]; ext (⟨σ, s⟩ | ⟨σ, r⟩) j
  · exact (congrArg (fun M ↦ M s j) (hS σ.1)).trans (congrArg (fun M ↦ M s j) (hS' σ)).symm
  · exact (congrArg (fun M ↦ M r j) (hR σ.1)).trans (congrArg (fun M ↦ M r j) (hR' σ)).symm
theorem rotNearRight_eq {κ : Type*} (Ω : Matrix P.TotalIdx κ 𝕜) (τ : B) :
    bases.rotNearRight Ω τ = (bases.V_near τ)ᴴ * P.nearTestBlock Ω τ := bases.rotSub_eq _ Ω
theorem rotFarRight_eq {κ : Type*} (Ω : Matrix P.TotalIdx κ 𝕜) (τ : B) :
    bases.rotFarRight Ω τ = (bases.V_far τ)ᴴ * P.farTestBlock Ω τ := bases.rotSub_eq _ Ω
theorem rotNearLeft_eq {κ : Type*} (Ψ : Matrix P.TotalIdx κ 𝕜) (τ : B) :
    bases.rotNearLeft Ψ τ = (bases.U_near τ)ᴴ * P.nearTestBlock Ψ τ := by
  simpa [U_near, V_near] using bases.swap.rotNearRight_eq Ψ τ
/-- Transformed near-field complementary row block $\mathbf{C}_{\mathsf{R}_\tau, \mathsf{N}}$. -/
def C_R_near (bases : OneLevelBases P 𝕜) (A : Matrix P.TotalIdx P.TotalIdx 𝕜)
    (τ : B) (hτ : τ ∈ P.proc) : Matrix (P.ResIdx τ) (P.NearSplitIdx τ) 𝕜 :=
  Matrix.fromCols ((bases.C_RS A).submatrix (fun r ↦ ⟨τ, .compressed hτ r⟩) (fun a ↦ ⟨a.1.1, a.2⟩))
    ((bases.C_RR A).submatrix (fun r ↦ ⟨τ, .compressed hτ r⟩) (fun b ↦ ⟨b.1.1, b.2⟩))
/-- Transformed far-field complementary row block $\mathbf{C}_{\mathsf{R}_\tau, \mathsf{F}}$. -/
def C_R_far (bases : OneLevelBases P 𝕜) (A : Matrix P.TotalIdx P.TotalIdx 𝕜)
    (τ : B) (hτ : τ ∈ P.proc) : Matrix (P.ResIdx τ) (P.FarSplitIdx τ) 𝕜 :=
  Matrix.fromCols ((bases.C_RS A).submatrix (fun r ↦ ⟨τ, .compressed hτ r⟩) (fun a ↦ ⟨a.1.1, a.2⟩))
    ((bases.C_RR A).submatrix (fun r ↦ ⟨τ, .compressed hτ r⟩) (fun b ↦ ⟨b.1.1, b.2⟩))
private lemma C_R_sub_eq (S : Finset B) (A : Matrix P.TotalIdx P.TotalIdx 𝕜)
    (τ : B) (hτ : τ ∈ P.proc) :
    Matrix.fromCols ((bases.C_RS A).submatrix (fun r ↦ ⟨τ, .compressed hτ r⟩)
        (fun a : Σ σ : S, BoxSurvIdx P.proc Dom P.k σ.1 ↦ ⟨a.1.1, a.2⟩))
      ((bases.C_RR A).submatrix (fun r ↦ ⟨τ, .compressed hτ r⟩)
        (fun b : Σ σ : S, BoxResIdx P.proc P.ResIdx σ.1 ↦ ⟨b.1.1, b.2⟩)) =
    (bases.U_R τ)ᴴ * A.submatrix (fun i ↦ ⟨τ, i⟩) (fun j : Σ σ : S, Dom σ.1 ↦ ⟨j.1.1, j.2⟩) *
      Matrix.fromCols (Matrix.blockDiagonal' fun σ : S ↦ bases.V_S_box σ.1)
        (Matrix.blockDiagonal' fun σ : S ↦ bases.V_R_box σ.1) := by
  let Asub := A.submatrix (fun i ↦ ⟨τ, i⟩) (fun j : Σ σ : S, Dom σ.1 ↦ ⟨j.1.1, j.2⟩)
  have hS := mul_blockDiagonal'_submatrix ((bases.U_R τ)ᴴ * Asub) (fun σ : S ↦ bases.V_S_box σ.1)
  have hR := mul_blockDiagonal'_submatrix ((bases.U_R τ)ᴴ * Asub) (fun σ : S ↦ bases.V_R_box σ.1)
  rw [C_RS_def, C_RR_def, U_R_global_def, V_S_global_def, V_R_global_def, Matrix.mul_fromCols]
  ext r (⟨σ, s⟩ | ⟨σ, r'⟩)
  · exact (conjTranspose_blockDiagonal'_mul_mul_apply bases.U_R_box bases.V_S_box A
      τ σ.1 (.compressed hτ r) s).trans (by
      simpa [Asub, Matrix.mul_assoc, Matrix.mul_apply] using (congrArg (fun M ↦ M r s) (hS σ)).symm)
  · exact (conjTranspose_blockDiagonal'_mul_mul_apply bases.U_R_box bases.V_R_box A
      τ σ.1 (.compressed hτ r) r').trans (by
      simpa [Asub, Matrix.mul_assoc, Matrix.mul_apply] using
        (congrArg (fun M ↦ M r r') (hR σ)).symm)
theorem C_R_near_eq (A : Matrix P.TotalIdx P.TotalIdx 𝕜) (τ : B) (hτ : τ ∈ P.proc) :
    bases.C_R_near A τ hτ = (bases.U_R τ)ᴴ * P.nearRowBlock A τ * bases.V_near τ := by
  rw [P.nearRowBlock_def]; exact bases.C_R_sub_eq (P.near τ) A τ hτ
theorem C_R_far_eq (A : Matrix P.TotalIdx P.TotalIdx 𝕜) (τ : B) (hτ : τ ∈ P.proc) :
    bases.C_R_far A τ hτ = (bases.U_R τ)ᴴ * P.farRowBlock A τ * bases.V_far τ := by
  rw [P.farRowBlock_def]; exact bases.C_R_sub_eq (P.farBoxes τ) A τ hτ
/-- Forward Moore–Penrose block-extracted row. -/
def fwdExtractedRow (bases : OneLevelBases P 𝕜) {κ : Type*} [Fintype κ]
    (Y Ω : Matrix P.TotalIdx κ 𝕜) (τ : P.proc) : Matrix (P.ResIdx τ.1) (P.NearSplitIdx τ.1) 𝕜 :=
  (bases.rotResLeft Y).submatrix (fun r ↦ ⟨τ.1, .compressed τ.2 r⟩) id *
    (bases.rotNearRight Ω τ.1).pinv
/-- Adjoint Moore–Penrose block-extracted column. -/
def adjExtractedCol (bases : OneLevelBases P 𝕜) {κ : Type*} [Fintype κ]
    (Z Ψ : Matrix P.TotalIdx κ 𝕜) (σ : P.proc) : Matrix (P.NearSplitIdx σ.1) (P.ResIdx σ.1) 𝕜 :=
  ((bases.rotResRight Z).submatrix (fun r ↦ ⟨σ.1, .compressed σ.2 r⟩) id *
    (bases.rotNearLeft Ψ σ.1).pinv)ᴴ
theorem adjExtractedCol_eq_conjTranspose {κ : Type*} [Fintype κ]
    (Z Ψ : Matrix P.TotalIdx κ 𝕜) (σ : P.proc) :
    bases.adjExtractedCol Z Ψ σ = (bases.swap.fwdExtractedRow Z Ψ σ)ᴴ := by
  simp [adjExtractedCol, fwdExtractedRow]
/-- Near-supported `RS` block assembled from forward Moore–Penrose extractions. -/
def extractedRS (bases : OneLevelBases P 𝕜) {κ : Type*} [Fintype κ]
    (Y Ω : Matrix P.TotalIdx κ 𝕜) : Matrix P.ComplIdx P.SurvIdx 𝕜 :=
  Matrix.of fun ⟨τ, ⟨hτ, r⟩⟩ j ↦
    if h : j.1 ∈ P.near τ then bases.fwdExtractedRow Y Ω ⟨τ, hτ⟩ r (.inl ⟨⟨j.1, h⟩, j.2⟩) else 0
/-- Near-supported `RR` block assembled from forward Moore–Penrose extractions. -/
def extractedRR (bases : OneLevelBases P 𝕜) {κ : Type*} [Fintype κ]
    (Y Ω : Matrix P.TotalIdx κ 𝕜) : Matrix P.ComplIdx P.ComplIdx 𝕜 :=
  Matrix.of fun ⟨τ, ⟨hτ, r⟩⟩ j ↦
    if h : j.1 ∈ P.near τ then bases.fwdExtractedRow Y Ω ⟨τ, hτ⟩ r (.inr ⟨⟨j.1, h⟩, j.2⟩) else 0
/-- Near-supported `SR` block assembled from adjoint Moore–Penrose extractions. -/
def extractedSR (bases : OneLevelBases P 𝕜) {κ : Type*} [Fintype κ]
    (Z Ψ : Matrix P.TotalIdx κ 𝕜) : Matrix P.SurvIdx P.ComplIdx 𝕜 :=
  Matrix.of fun i ⟨σ, ⟨hσ, r⟩⟩ ↦
    if h : i.1 ∈ P.near σ then bases.adjExtractedCol Z Ψ ⟨σ, hσ⟩ (.inl ⟨⟨i.1, h⟩, i.2⟩) r else 0
theorem extractedSR_eq_conjTranspose {κ : Type*} [Fintype κ] (Z Ψ : Matrix P.TotalIdx κ 𝕜) :
    bases.extractedSR Z Ψ = (bases.swap.extractedRS Z Ψ)ᴴ := by
  ext i ⟨σ, ⟨hσ, r⟩⟩; simp only [extractedSR, extractedRS, adjExtractedCol_eq_conjTranspose,
    Matrix.of_apply, Matrix.conjTranspose_apply]; split_ifs <;> simp
theorem isNearSupportedRS_extractedRS {κ : Type*} [Fintype κ] (Y Ω : Matrix P.TotalIdx κ 𝕜) :
    P.IsNearSupportedRS (bases.extractedRS Y Ω) := by
  rw [P.isNearSupportedRS_iff]; rintro ⟨τ, ⟨hτ, r⟩⟩ j hj; simp [extractedRS, hj]
theorem isNearSupportedRR_extractedRR {κ : Type*} [Fintype κ] (Y Ω : Matrix P.TotalIdx κ 𝕜) :
    P.IsNearSupportedRR (bases.extractedRR Y Ω) := by
  rw [P.isNearSupportedRR_iff]; rintro ⟨τ, ⟨hτ, r⟩⟩ j hj; simp [extractedRR, hj]
theorem isNearSupportedSR_extractedSR {κ : Type*} [Fintype κ] (Z Ψ : Matrix P.TotalIdx κ 𝕜) :
    P.IsNearSupportedSR (bases.extractedSR Z Ψ) := by
  rw [bases.extractedSR_eq_conjTranspose]
  exact (bases.swap.isNearSupportedRS_extractedRS Z Ψ).conjTranspose
/-- Norm of $\mathbf{C}_{\mathsf{R}_\tau, \mathsf{F}}$ is independent of the source basis `V`. -/
theorem frobenius_norm_sq_C_R_far (hb : bases.IsUnitary)
    (A : Matrix P.TotalIdx P.TotalIdx 𝕜) (τ : B) (hτ : τ ∈ P.proc) :
    ‖bases.C_R_far A τ hτ‖ ^ 2 = ‖(bases.U_R τ)ᴴ * P.farRowBlock A τ‖ ^ 2 := by
  rw [bases.C_R_far_eq A τ hτ,
    frobenius_norm_mul_unitary_right _ (bases.isUnitaryMatrix_V_far hb τ)]
/-- Exact forward block-extraction error identity. -/
theorem fwdExtractedRow_sub_C_R_near (hb : bases.IsUnitary) {κ : Type*} [Fintype κ]
    (A : Matrix P.TotalIdx P.TotalIdx 𝕜) (Ω : Matrix P.TotalIdx κ 𝕜) (τ : P.proc)
    (hG : (P.nearTestBlock Ω τ.1 * (P.nearTestBlock Ω τ.1)ᴴ).PosDef) :
    bases.fwdExtractedRow (A * Ω) Ω τ - bases.C_R_near A τ.1 τ.2 =
      bases.C_R_far A τ.1 τ.2 * bases.rotFarRight Ω τ.1 * (bases.rotNearRight Ω τ.1).pinv := by
  have hVn := bases.isUnitaryMatrix_V_near hb τ.1; have hVf := bases.isUnitaryMatrix_V_far hb τ.1
  have hYR : (bases.rotResLeft (A * Ω)).submatrix (fun r ↦ ⟨τ.1, .compressed τ.2 r⟩) id =
      bases.C_R_near A τ.1 τ.2 * bases.rotNearRight Ω τ.1 +
        bases.C_R_far A τ.1 τ.2 * bases.rotFarRight Ω τ.1 := by
    rw [bases.rotResLeft_compressed_submatrix (A * Ω) τ.2, P.boxTestBlock_mul_eq A Ω τ.1,
      Matrix.mul_add, bases.C_R_near_eq, bases.rotNearRight_eq, bases.C_R_far_eq,
      bases.rotFarRight_eq]
    have h1 := congrArg (· * P.nearTestBlock Ω τ.1)
      (congrArg (((bases.U_R τ.1)ᴴ * P.nearRowBlock A τ.1) * ·) hVn.2)
    have h2 := congrArg (· * P.farTestBlock Ω τ.1)
      (congrArg (((bases.U_R τ.1)ᴴ * P.farRowBlock A τ.1) * ·) hVf.2)
    simp only [Matrix.mul_one, Matrix.mul_assoc] at h1 h2 ⊢; rw [← h1, ← h2]
  have hGhat_r : bases.rotNearRight Ω τ.1 * (bases.rotNearRight Ω τ.1).pinv = 1 := by
    rw [bases.rotNearRight_eq, pinv_conjTranspose_mul_of_isUnitaryMatrix hVn]
    have h1 := congrArg ((bases.V_near τ.1)ᴴ * · * bases.V_near τ.1) (mul_pinv_eq_one_of_posDef hG)
    simpa only [Matrix.mul_one, Matrix.mul_assoc, hVn.1] using h1
  rw [fwdExtractedRow, hYR, Matrix.add_mul, Matrix.mul_assoc (bases.C_R_near A τ.1 τ.2),
    hGhat_r, Matrix.mul_one, add_sub_cancel_left]
/-- Squared Frobenius norm of the forward block-extraction error is independent of `V`. -/
theorem frobenius_norm_sq_fwdExtractedRow_sub_C_R_near (hb : bases.IsUnitary)
    {κ : Type*} [Fintype κ] (A : Matrix P.TotalIdx P.TotalIdx 𝕜) (Ω : Matrix P.TotalIdx κ 𝕜)
    (τ : P.proc) (hG : (P.nearTestBlock Ω τ.1 * (P.nearTestBlock Ω τ.1)ᴴ).PosDef) :
    ‖bases.fwdExtractedRow (A * Ω) Ω τ - bases.C_R_near A τ.1 τ.2‖ ^ 2 =
      ‖((bases.U_R τ.1)ᴴ * P.farRowBlock A τ.1) *
        (P.farTestBlock Ω τ.1 * orthonormalRangeCols (P.nearTestBlock Ω τ.1)) *
        ((orthonormalRangeCols (P.nearTestBlock Ω τ.1))ᴴ * (P.nearTestBlock Ω τ.1).pinv)‖ ^ 2 := by
  have hVn := bases.isUnitaryMatrix_V_near hb τ.1; have hVf := bases.isUnitaryMatrix_V_far hb τ.1
  set G := P.nearTestBlock Ω τ.1
  have hfact : bases.C_R_far A τ.1 τ.2 * bases.rotFarRight Ω τ.1 * (bases.rotNearRight Ω τ.1).pinv =
      (((bases.U_R τ.1)ᴴ * P.farRowBlock A τ.1) * (P.farTestBlock Ω τ.1 * orthonormalRangeCols G) *
        ((orthonormalRangeCols G)ᴴ * G.pinv)) * bases.V_near τ.1 := by
    rw [bases.C_R_far_eq, bases.rotFarRight_eq, bases.rotNearRight_eq,
      pinv_conjTranspose_mul_of_isUnitaryMatrix hVn]
    have h1 := congrArg (· * (P.farTestBlock Ω τ.1 * (G.pinv * bases.V_near τ.1)))
      (congrArg (((bases.U_R τ.1)ᴴ * P.farRowBlock A τ.1) * ·) hVf.2)
    have h2 := congrArg (· * bases.V_near τ.1) (orthonormalRangeCols_mul_conjTranspose_mul_pinv hG)
    simp only [Matrix.mul_one, Matrix.mul_assoc] at h1 h2 ⊢; rw [h1, h2]
  rw [bases.fwdExtractedRow_sub_C_R_near hb A Ω τ hG, hfact, frobenius_norm_mul_unitary_right _ hVn]
/-- Boxwise decomposition of the squared Frobenius error on `RS` and `RR` blocks. -/
theorem row_error_decomp {κ : Type*} [Fintype κ]
    (A : Matrix P.TotalIdx P.TotalIdx 𝕜) (Y Ω : Matrix P.TotalIdx κ 𝕜) :
    ‖bases.C_RS A - bases.extractedRS Y Ω‖ ^ 2 + ‖bases.C_RR A - bases.extractedRR Y Ω‖ ^ 2 =
      ∑ τ : P.proc, (‖bases.C_R_far A τ.1 τ.2‖ ^ 2 +
        ‖bases.fwdExtractedRow Y Ω τ - bases.C_R_near A τ.1 τ.2‖ ^ 2) := by
  rw [frobenius_norm_sq_eq_sum, frobenius_norm_sq_eq_sum, P.sum_complIdx, P.sum_complIdx,
    ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [frobenius_norm_sq_eq_sum, frobenius_norm_sq_eq_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [P.sum_sigma_near_add_far τ.1, P.sum_sigma_near_add_far τ.1, Fintype.sum_sum_type,
    Fintype.sum_sum_type]
  rw [Finset.sum_congr rfl fun x : P.NearSurvIdx τ.1 ↦ fun _ ↦ show
        ‖(bases.C_RS A - bases.extractedRS Y Ω) ⟨τ.1, .compressed τ.2 r⟩ ⟨x.1.1, x.2⟩‖ ^ 2 =
        ‖(bases.fwdExtractedRow Y Ω τ - bases.C_R_near A τ.1 τ.2) r (.inl x)‖ ^ 2 by
      simp [extractedRS, C_R_near, x.1.2, norm_sub_rev],
    Finset.sum_congr rfl fun x : P.NearResIdx τ.1 ↦ fun _ ↦ show
        ‖(bases.C_RR A - bases.extractedRR Y Ω) ⟨τ.1, .compressed τ.2 r⟩ ⟨x.1.1, x.2⟩‖ ^ 2 =
        ‖(bases.fwdExtractedRow Y Ω τ - bases.C_R_near A τ.1 τ.2) r (.inr x)‖ ^ 2 by
      simp [extractedRR, C_R_near, x.1.2, norm_sub_rev],
    Finset.sum_congr rfl fun y : P.FarSurvIdx τ.1 ↦ fun _ ↦ show
        ‖(bases.C_RS A - bases.extractedRS Y Ω) ⟨τ.1, .compressed τ.2 r⟩ ⟨y.1.1, y.2⟩‖ ^ 2 =
        ‖bases.C_R_far A τ.1 τ.2 r (.inl y)‖ ^ 2 by
      simp [extractedRS, C_R_far, P.mem_farBoxes_iff.mp y.1.2],
    Finset.sum_congr rfl fun y : P.FarResIdx τ.1 ↦ fun _ ↦ show
        ‖(bases.C_RR A - bases.extractedRR Y Ω) ⟨τ.1, .compressed τ.2 r⟩ ⟨y.1.1, y.2⟩‖ ^ 2 =
        ‖bases.C_R_far A τ.1 τ.2 r (.inr y)‖ ^ 2 by
      simp [extractedRR, C_R_far, P.mem_farBoxes_iff.mp y.1.2]]; ring
end DecidableDom
end OneLevelBases
/-- Output of Algorithm 2. -/
structure OneLevelRecoveryOut {B : Type*} [Fintype B] [DecidableEq B]
    {Dom : B → Type*} [∀ τ, Fintype (Dom τ)]
    (P : BoxPartition B Dom) (𝕜 : Type*) [RCLike 𝕜] where
  /-- Recovered boxwise target and source bases. -/
  bases : OneLevelBases P 𝕜
  /-- Recovered near-supported `SR` coefficient matrix. -/
  M_SR : Matrix P.SurvIdx P.ComplIdx 𝕜
  /-- Recovered near-supported `RS` coefficient matrix. -/
  M_RS : Matrix P.ComplIdx P.SurvIdx 𝕜
  /-- Recovered near-supported `RR` coefficient matrix. -/
  M_RR : Matrix P.ComplIdx P.ComplIdx 𝕜
namespace BoxPartition
section RecoveryAndError
variable {B : Type*} [Fintype B] [DecidableEq B] {Dom : B → Type*} [∀ τ, Fintype (Dom τ)]
  [∀ τ, DecidableEq (Dom τ)] (P : BoxPartition B Dom)
  {κ 𝕜 : Type*} [Fintype κ] [DecidableEq κ] [RCLike 𝕜]
/-- Recovered near-supported `SR` coefficient block from Algorithm 2. -/
def recoveredSR (p : ℕ) (Y Z Ω Ψ : Matrix P.TotalIdx κ 𝕜) : Matrix P.SurvIdx P.ComplIdx 𝕜 :=
  (P.recoveredBases p Y Z Ω Ψ).extractedSR Z Ψ
/-- Recovered near-supported `RS` coefficient block from Algorithm 2. -/
def recoveredRS (p : ℕ) (Y Z Ω Ψ : Matrix P.TotalIdx κ 𝕜) : Matrix P.ComplIdx P.SurvIdx 𝕜 :=
  (P.recoveredBases p Y Z Ω Ψ).extractedRS Y Ω
/-- Recovered near-supported `RR` coefficient block from Algorithm 2. -/
def recoveredRR (p : ℕ) (Y Z Ω Ψ : Matrix P.TotalIdx κ 𝕜) : Matrix P.ComplIdx P.ComplIdx 𝕜 :=
  (P.recoveredBases p Y Z Ω Ψ).extractedRR Y Ω
theorem recoveredSR_def (p : ℕ) (Y Z Ω Ψ : Matrix P.TotalIdx κ 𝕜) :
    P.recoveredSR p Y Z Ω Ψ = (P.recoveredBases p Y Z Ω Ψ).extractedSR Z Ψ := by rfl
theorem recoveredRS_def (p : ℕ) (Y Z Ω Ψ : Matrix P.TotalIdx κ 𝕜) :
    P.recoveredRS p Y Z Ω Ψ = (P.recoveredBases p Y Z Ω Ψ).extractedRS Y Ω := by rfl
theorem recoveredRR_def (p : ℕ) (Y Z Ω Ψ : Matrix P.TotalIdx κ 𝕜) :
    P.recoveredRR p Y Z Ω Ψ = (P.recoveredBases p Y Z Ω Ψ).extractedRR Y Ω := by rfl
/-- Algorithm 2: one-level boxwise recovery from `(Y, Z, Ω, Ψ)`. -/
def singleLevelRecovery (p : ℕ) (Y Z Ω Ψ : Matrix P.TotalIdx κ 𝕜) : OneLevelRecoveryOut P 𝕜 :=
  ⟨P.recoveredBases p Y Z Ω Ψ, P.recoveredSR p Y Z Ω Ψ,
   P.recoveredRS p Y Z Ω Ψ, P.recoveredRR p Y Z Ω Ψ⟩
theorem singleLevelRecovery_def (p : ℕ) (Y Z Ω Ψ : Matrix P.TotalIdx κ 𝕜) :
    P.singleLevelRecovery p Y Z Ω Ψ = ⟨P.recoveredBases p Y Z Ω Ψ, P.recoveredSR p Y Z Ω Ψ,
      P.recoveredRS p Y Z Ω Ψ, P.recoveredRR p Y Z Ω Ψ⟩ := by rfl
@[simp, grind =] theorem singleLevelRecovery_bases (p : ℕ) (Y Z Ω Ψ : Matrix P.TotalIdx κ 𝕜) :
    (P.singleLevelRecovery p Y Z Ω Ψ).bases = P.recoveredBases p Y Z Ω Ψ := by rfl
@[simp, grind =] theorem singleLevelRecovery_M_SR (p : ℕ) (Y Z Ω Ψ : Matrix P.TotalIdx κ 𝕜) :
    (P.singleLevelRecovery p Y Z Ω Ψ).M_SR = P.recoveredSR p Y Z Ω Ψ := by rfl
@[simp, grind =] theorem singleLevelRecovery_M_RS (p : ℕ) (Y Z Ω Ψ : Matrix P.TotalIdx κ 𝕜) :
    (P.singleLevelRecovery p Y Z Ω Ψ).M_RS = P.recoveredRS p Y Z Ω Ψ := by rfl
@[simp, grind =] theorem singleLevelRecovery_M_RR (p : ℕ) (Y Z Ω Ψ : Matrix P.TotalIdx κ 𝕜) :
    (P.singleLevelRecovery p Y Z Ω Ψ).M_RR = P.recoveredRR p Y Z Ω Ψ := by rfl
theorem isNearSupportedSR_recoveredSR (p : ℕ) (Y Z Ω Ψ : Matrix P.TotalIdx κ 𝕜) :
    P.IsNearSupportedSR (P.recoveredSR p Y Z Ω Ψ) :=
  (P.recoveredBases p Y Z Ω Ψ).isNearSupportedSR_extractedSR Z Ψ
theorem isNearSupportedRS_recoveredRS (p : ℕ) (Y Z Ω Ψ : Matrix P.TotalIdx κ 𝕜) :
    P.IsNearSupportedRS (P.recoveredRS p Y Z Ω Ψ) :=
  (P.recoveredBases p Y Z Ω Ψ).isNearSupportedRS_extractedRS Y Ω
theorem isNearSupportedRR_recoveredRR (p : ℕ) (Y Z Ω Ψ : Matrix P.TotalIdx κ 𝕜) :
    P.IsNearSupportedRR (P.recoveredRR p Y Z Ω Ψ) :=
  (P.recoveredBases p Y Z Ω Ψ).isNearSupportedRR_extractedRR Y Ω
theorem recoveredSR_eq_conjTranspose_recoveredRS (p : ℕ) (Y Z Ω Ψ : Matrix P.TotalIdx κ 𝕜) :
    P.recoveredSR p Y Z Ω Ψ = (P.recoveredRS p Z Y Ψ Ω)ᴴ := by
  rw [recoveredSR, recoveredRS, ← P.swap_recoveredBases p Y Z Ω Ψ,
    OneLevelBases.extractedSR_eq_conjTranspose]
/-- Completed one-level approximation. -/
def singleLevelCompletedApprox (p : ℕ) (A : Matrix P.TotalIdx P.TotalIdx 𝕜)
    (Ω Ψ : Matrix P.TotalIdx κ 𝕜) : Matrix P.TotalIdx P.TotalIdx 𝕜 :=
  let out := P.singleLevelRecovery p (A * Ω) (Aᴴ * Ψ) Ω Ψ
  out.bases.assemble (out.bases.C_SS A) out.M_SR out.M_RS out.M_RR
theorem singleLevelCompletedApprox_def (p : ℕ) (A : Matrix P.TotalIdx P.TotalIdx 𝕜)
    (Ω Ψ : Matrix P.TotalIdx κ 𝕜) : P.singleLevelCompletedApprox p A Ω Ψ =
      let out := P.singleLevelRecovery p (A * Ω) (Aᴴ * Ψ) Ω Ψ
      out.bases.assemble (out.bases.C_SS A) out.M_SR out.M_RS out.M_RR := by rfl
theorem singleLevelCompletedApprox_mem_oneLevelClass (p : ℕ)
    (A : Matrix P.TotalIdx P.TotalIdx 𝕜) (Ω Ψ : Matrix P.TotalIdx κ 𝕜) :
    P.singleLevelCompletedApprox p A Ω Ψ ∈ P.OneLevelClass 𝕜 :=
  P.mem_oneLevelClass_iff.mpr ⟨_, _, _, _, _,
    P.isUnitary_recoveredBases p (A * Ω) (Aᴴ * Ψ) Ω Ψ,
    P.isNearSupportedSR_recoveredSR p (A * Ω) (Aᴴ * Ψ) Ω Ψ,
    P.isNearSupportedRS_recoveredRS p (A * Ω) (Aᴴ * Ψ) Ω Ψ,
    P.isNearSupportedRR_recoveredRR p (A * Ω) (Aᴴ * Ψ) Ω Ψ, rfl⟩
/-- Pure-`Ω` squared Frobenius error functional for compressed box `τ ∈ P.proc`. -/
def boxRowErrSq (p : ℕ) (A : Matrix P.TotalIdx P.TotalIdx 𝕜)
    (Ω : Matrix P.TotalIdx κ 𝕜) (τ : P.proc) : ℝ :=
  let U_R := P.recoveredResBasis p (A * Ω) Ω τ.1; let G := P.nearTestBlock Ω τ.1
  let H₂ := orthonormalRangeCols G
  ‖U_Rᴴ * P.farRowBlock A τ.1‖ ^ 2 +
    ‖(U_Rᴴ * P.farRowBlock A τ.1) * (P.farTestBlock Ω τ.1 * H₂) * (H₂ᴴ * G.pinv)‖ ^ 2
theorem boxRowErrSq_def (p : ℕ) (A : Matrix P.TotalIdx P.TotalIdx 𝕜)
    (Ω : Matrix P.TotalIdx κ 𝕜) (τ : P.proc) : P.boxRowErrSq p A Ω τ =
      let U_R := P.recoveredResBasis p (A * Ω) Ω τ.1; let G := P.nearTestBlock Ω τ.1
      let H₂ := orthonormalRangeCols G
      ‖U_Rᴴ * P.farRowBlock A τ.1‖ ^ 2 +
        ‖(U_Rᴴ * P.farRowBlock A τ.1) * (P.farTestBlock Ω τ.1 * H₂) * (H₂ᴴ * G.pinv)‖ ^ 2 := by
  rfl
/-- Pure far-field form of `boxRowErrSq` when `P.nearDim τ.1 + (P.k τ.1 + p) ≤ Fintype.card κ`. -/
theorem boxRowErrSq_eq_of_le (p : ℕ) (A : Matrix P.TotalIdx P.TotalIdx 𝕜)
    (Ω : Matrix P.TotalIdx κ 𝕜) (τ : P.proc)
    (hs : P.nearDim τ.1 + (P.k τ.1 + p) ≤ Fintype.card κ) : P.boxRowErrSq p A Ω τ =
      let U_R := (complLeftSingularCols
        (P.farRowBlock A τ.1 * (P.farTestBlock Ω τ.1 * P.nullCols Ω p τ.1))
        (P.k τ.1) (P.k_le τ.1 τ.2)).submatrix id (Fin.cast (P.resDim_apply τ.1))
      let G := P.nearTestBlock Ω τ.1; let H₂ := orthonormalRangeCols G
      ‖U_Rᴴ * P.farRowBlock A τ.1‖ ^ 2 +
        ‖(U_Rᴴ * P.farRowBlock A τ.1) * (P.farTestBlock Ω τ.1 * H₂) * (H₂ᴴ * G.pinv)‖ ^ 2 := by
  have hU : P.recoveredResBasis p (A * Ω) Ω τ.1 = (complLeftSingularCols
      (P.farRowBlock A τ.1 * (P.farTestBlock Ω τ.1 * P.nullCols Ω p τ.1))
      (P.k τ.1) (P.k_le τ.1 τ.2)).submatrix id (Fin.cast (P.resDim_apply τ.1)) := by
    simp only [recoveredResBasis, τ.2, ↓reduceDIte, P.nullifiedSketch_eq_farRowBlock_mul A Ω hs]
  rw [boxRowErrSq_def, hU]
private lemma row_error_eq_sum_boxRowErrSq (p : ℕ) (A : Matrix P.TotalIdx P.TotalIdx 𝕜)
    (Z Ω Ψ : Matrix P.TotalIdx κ 𝕜)
    (hΩ : ∀ τ ∈ P.proc, (P.nearTestBlock Ω τ * (P.nearTestBlock Ω τ)ᴴ).PosDef) :
    ‖(P.recoveredBases p (A * Ω) Z Ω Ψ).C_RS A - P.recoveredRS p (A * Ω) Z Ω Ψ‖ ^ 2 +
      ‖(P.recoveredBases p (A * Ω) Z Ω Ψ).C_RR A - P.recoveredRR p (A * Ω) Z Ω Ψ‖ ^ 2 =
      ∑ τ : P.proc, P.boxRowErrSq p A Ω τ := by
  let b := P.recoveredBases p (A * Ω) Z Ω Ψ; have hb := P.isUnitary_recoveredBases p (A * Ω) Z Ω Ψ
  change ‖b.C_RS A - b.extractedRS (A * Ω) Ω‖ ^ 2 + ‖b.C_RR A - b.extractedRR (A * Ω) Ω‖ ^ 2 = _
  rw [b.row_error_decomp]; refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [b.frobenius_norm_sq_C_R_far hb A τ.1 τ.2,
    b.frobenius_norm_sq_fwdExtractedRow_sub_C_R_near hb A Ω τ (hΩ τ.1 τ.2)]; rfl
/-- Deterministic one-level error bound (Appendix A.2). -/
theorem frobenius_norm_sq_sub_singleLevelCompletedApprox_le (p : ℕ)
    (A : Matrix P.TotalIdx P.TotalIdx 𝕜) (Ω Ψ : Matrix P.TotalIdx κ 𝕜)
    (hPos : ∀ τ ∈ P.proc, (P.nearTestBlock Ω τ * (P.nearTestBlock Ω τ)ᴴ).PosDef ∧
      (P.nearTestBlock Ψ τ * (P.nearTestBlock Ψ τ)ᴴ).PosDef) :
    ‖A - P.singleLevelCompletedApprox p A Ω Ψ‖ ^ 2 ≤
      (∑ τ : P.proc, P.boxRowErrSq p A Ω τ) + (∑ σ : P.proc, P.boxRowErrSq p Aᴴ Ψ σ) := by
  let b := P.recoveredBases p (A * Ω) (Aᴴ * Ψ) Ω Ψ
  have hb := P.isUnitary_recoveredBases p (A * Ω) (Aᴴ * Ψ) Ω Ψ
  have hnorm : ‖A - P.singleLevelCompletedApprox p A Ω Ψ‖ ^ 2 =
      (‖b.C_RS A - P.recoveredRS p (A * Ω) (Aᴴ * Ψ) Ω Ψ‖ ^ 2 +
        ‖b.C_RR A - P.recoveredRR p (A * Ω) (Aᴴ * Ψ) Ω Ψ‖ ^ 2) +
      ‖b.C_SR A - P.recoveredSR p (A * Ω) (Aᴴ * Ψ) Ω Ψ‖ ^ 2 := by
    change ‖A - b.assemble (b.C_SS A) (P.recoveredSR p (A * Ω) (Aᴴ * Ψ) Ω Ψ)
      (P.recoveredRS p (A * Ω) (Aᴴ * Ψ) Ω Ψ) (P.recoveredRR p (A * Ω) (Aᴴ * Ψ) Ω Ψ)‖ ^ 2 = _
    rw [b.frobenius_norm_sub_assemble hb, b.transformedMatrix_eq_fromBlocks]
    simp only [frobenius_norm_sq_eq_sum, Fintype.sum_sum_type, Matrix.sub_apply,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, sub_self, norm_zero, sq_eq_zero_iff.mpr rfl,
      Finset.sum_const_zero, zero_add, Finset.sum_add_distrib]; ring
  have hrow := P.row_error_eq_sum_boxRowErrSq p A (Aᴴ * Ψ) Ω Ψ fun τ hτ ↦ (hPos τ hτ).1
  let b' := P.recoveredBases p (Aᴴ * Ψ) (A * Ω) Ψ Ω
  have hSR : b.C_SR A - P.recoveredSR p (A * Ω) (Aᴴ * Ψ) Ω Ψ =
      (b'.C_RS Aᴴ - P.recoveredRS p (Aᴴ * Ψ) (A * Ω) Ψ Ω)ᴴ := by
    have hb_eq : b.swap = b' := P.swap_recoveredBases p (A * Ω) (Aᴴ * Ψ) Ω Ψ
    rw [show b.C_SR A = (b'.C_RS Aᴴ)ᴴ from by rw [← hb_eq]; simp,
      P.recoveredSR_eq_conjTranspose_recoveredRS, Matrix.conjTranspose_sub]
  have hadj := P.row_error_eq_sum_boxRowErrSq p Aᴴ (A * Ω) Ψ Ω fun σ hσ ↦ (hPos σ hσ).2
  have hcol : ‖b.C_SR A - P.recoveredSR p (A * Ω) (Aᴴ * Ψ) Ω Ψ‖ ^ 2 ≤
      ∑ σ : P.proc, P.boxRowErrSq p Aᴴ Ψ σ := by
    rw [hSR, Matrix.frobenius_norm_conjTranspose]
    linarith [sq_nonneg ‖b'.C_RR Aᴴ - P.recoveredRR p (Aᴴ * Ψ) (A * Ω) Ψ Ω‖]
  linarith
end RecoveryAndError
section Measurability
variable {B : Type*} [Fintype B] [DecidableEq B] {Dom : B → Type*} [∀ τ, Fintype (Dom τ)]
  [∀ τ, DecidableEq (Dom τ)] (P : BoxPartition B Dom)
  {κ 𝕜 : Type*} [Fintype κ] [DecidableEq κ] [RCLike 𝕜]
private lemma m_mul {X m l n : Type*} [MeasurableSpace X] [Fintype l]
    {f : X → Matrix m l 𝕜} {g : X → Matrix l n 𝕜} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x ↦ f x * g x := TauCeti.measurable_matrix_mul.comp (hf.prodMk hg)
private lemma m_conj {X m n : Type*} [MeasurableSpace X]
    {f : X → Matrix m n 𝕜} (hf : Measurable f) : Measurable fun x ↦ (f x)ᴴ :=
  Measurable.of_eval_matrix _ fun i j ↦
    RCLike.continuous_conj.measurable.comp ((Matrix.measurable_apply (i := j) (j := i)).comp hf)
private lemma m_sub {X m n m' n' : Type*} [MeasurableSpace X] {f : X → Matrix m n 𝕜}
    (hf : Measurable f) (r : m' → m) (c : n' → n) : Measurable fun x ↦ (f x).submatrix r c :=
  Measurable.of_eval_matrix _ fun i j ↦ (Matrix.measurable_apply (i := r i) (j := c j)).comp hf
private lemma m_frob_sq {X m n : Type*} [MeasurableSpace X] [Fintype m] [Fintype n]
    {f : X → Matrix m n 𝕜} (hf : Measurable f) : Measurable fun x ↦ ‖f x‖ ^ 2 := by
  rw [show (fun x ↦ ‖f x‖ ^ 2) = fun x ↦ ∑ i : m, ∑ j : n, ‖f x i j‖ ^ 2 from
    funext fun x ↦ frobenius_norm_sq_eq_sum (f x)]
  exact Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
    ((Matrix.measurable_apply (i := i) (j := j)).comp hf).norm.pow_const 2
private lemma m_U_global {X : Type*} [MeasurableSpace X] {b : X → OneLevelBases P 𝕜}
    (hS : ∀ τ, Measurable fun x ↦ (b x).U_S τ) (hR : ∀ τ, Measurable fun x ↦ (b x).U_R τ) :
    (Measurable fun x ↦ (b x).U_S_global) ∧ Measurable fun x ↦ (b x).U_R_global :=
  ⟨Measurable.of_eval_matrix _ fun ⟨τ, i⟩ ⟨σ, j⟩ ↦ by
    by_cases h : τ = σ
    · subst h; cases j with
      | compressed hτ s =>
        simp only [OneLevelBases.U_S_global_def, Matrix.blockDiagonal'_apply_eq,
          OneLevelBases.U_S_box_compressed_apply]
        exact (Matrix.measurable_apply (i := i) (j := s)).comp (hS τ)
      | uncompressed hτ i' => simp [OneLevelBases.U_S_global_def]
    · simp [OneLevelBases.U_S_global_def, Matrix.blockDiagonal'_apply_ne _ _ _ h],
   Measurable.of_eval_matrix _ fun ⟨τ, i⟩ ⟨σ, j⟩ ↦ by
    by_cases h : τ = σ
    · subst h; cases j with | compressed hτ r =>
        simp only [OneLevelBases.U_R_global_def, Matrix.blockDiagonal'_apply_eq,
          OneLevelBases.U_R_box_compressed_apply]
        exact (Matrix.measurable_apply (i := i) (j := r)).comp (hR τ)
    · simp [OneLevelBases.U_R_global_def, Matrix.blockDiagonal'_apply_ne _ _ _ h]⟩
private lemma m_rec_cols {X : Type*} [MeasurableSpace X] (p : ℕ)
    {f g : X → Matrix P.TotalIdx κ 𝕜} (hf : Measurable f) (hg : Measurable g) (τ : B) :
    (Measurable fun x ↦ P.recoveredSurvBasis p (f x) (g x) τ) ∧
      Measurable fun x ↦ P.recoveredResBasis p (f x) (g x) τ := by
  have hM : Measurable fun x ↦ P.boxTestBlock (f x) τ * P.nullCols (g x) p τ :=
    m_mul (m_sub hf _ _) ((measurable_orthonormalNullCols (P.k τ + p)).comp
      (m_sub hg _ _ : Measurable fun x ↦ P.nearTestBlock (g x) τ))
  by_cases hτ : τ ∈ P.proc
  · exact ⟨by simpa [recoveredSurvBasis, hτ, Function.comp_def] using
        (measurable_topLeftSingularCols (P.k τ) (P.k_le τ hτ)).comp hM,
      by simpa [recoveredResBasis, hτ] using
        m_sub ((measurable_complLeftSingularCols (P.k τ) (P.k_le τ hτ)).comp hM) _ _⟩
  · exact ⟨by simp [recoveredSurvBasis, hτ], by simp [recoveredResBasis, hτ]⟩
omit [DecidableEq κ] in
private lemma m_extracted {X : Type*} [MeasurableSpace X] {b : X → OneLevelBases P 𝕜}
    {f g : X → Matrix P.TotalIdx κ 𝕜} (hUR : Measurable fun x ↦ (b x).U_R_global)
    (hVS : Measurable fun x ↦ (b x).V_S_global) (hVR : Measurable fun x ↦ (b x).V_R_global)
    (hf : Measurable f) (hg : Measurable g) :
    (Measurable fun x ↦ (b x).extractedRS (f x) (g x)) ∧
      Measurable fun x ↦ (b x).extractedRR (f x) (g x) := by
  have hrot (τ : B) : Measurable fun x ↦ (b x).rotNearRight (g x) τ :=
    Measurable.of_eval_matrix _ fun s j ↦ s.casesOn
      (fun a ↦ (Matrix.measurable_apply (i := (⟨a.1.1, a.2⟩ : P.SurvIdx)) (j := j)).comp
        (m_mul (m_conj hVS) hg))
      (fun c ↦ (Matrix.measurable_apply (i := (⟨c.1.1, c.2⟩ : P.ComplIdx)) (j := j)).comp
        (m_mul (m_conj hVR) hg))
  have hfwd (τ : P.proc) : Measurable fun x ↦ (b x).fwdExtractedRow (f x) (g x) τ :=
    m_mul (m_sub (m_mul (m_conj hUR) hf) _ _) (measurable_matrix_pinv.comp (hrot τ.1))
  refine ⟨Measurable.of_eval_matrix _ fun ⟨τ, ⟨hτ, r⟩⟩ j ↦ ?_,
    Measurable.of_eval_matrix _ fun ⟨τ, ⟨hτ, r⟩⟩ j ↦ ?_⟩
  · dsimp only [OneLevelBases.extractedRS, Matrix.of_apply]
    by_cases h : j.1 ∈ P.near τ <;> simp only [h, ↓reduceDIte]
    exacts [(Matrix.measurable_apply (i := r) (j := .inl ⟨⟨j.1, h⟩, j.2⟩)).comp (hfwd ⟨τ, hτ⟩),
      measurable_const]
  · dsimp only [OneLevelBases.extractedRR, Matrix.of_apply]
    by_cases h : j.1 ∈ P.near τ <;> simp only [h, ↓reduceDIte]
    exacts [(Matrix.measurable_apply (i := r) (j := .inr ⟨⟨j.1, h⟩, j.2⟩)).comp (hfwd ⟨τ, hτ⟩),
      measurable_const]
/-- Borel measurability of `P.boxRowErrSq p A · τ` on `Matrix P.TotalIdx κ 𝕜`. -/
theorem measurable_boxRowErrSq (p : ℕ) (A : Matrix P.TotalIdx P.TotalIdx 𝕜) (τ : P.proc) :
    Measurable fun Ω : Matrix P.TotalIdx κ 𝕜 ↦ P.boxRowErrSq p A Ω τ := by
  have hid : Measurable (id : Matrix P.TotalIdx κ 𝕜 → Matrix P.TotalIdx κ 𝕜) := measurable_id
  have hY : Measurable fun Ω : Matrix P.TotalIdx κ 𝕜 ↦ A * Ω := m_mul measurable_const hid
  have hG : Measurable fun Ω : Matrix P.TotalIdx κ 𝕜 ↦ P.nearTestBlock Ω τ.1 := m_sub hid _ _
  have hF : Measurable fun Ω : Matrix P.TotalIdx κ 𝕜 ↦ P.farTestBlock Ω τ.1 := m_sub hid _ _
  have hH₂ := measurable_orthonormalRangeCols.comp hG
  have hCF := m_mul (m_conj (P.m_rec_cols p hY hid τ.1).2)
    (measurable_const : Measurable fun _ : Matrix P.TotalIdx κ 𝕜 ↦ P.farRowBlock A τ.1)
  exact (m_frob_sq hCF).add (m_frob_sq (m_mul (m_mul hCF (m_mul hF hH₂))
    (m_mul (m_conj hH₂) (measurable_matrix_pinv.comp hG))))
/-- Joint Borel measurability of `P.singleLevelRecovery p (f x) (g x) (hΩ x) (hΨ x)`. -/
theorem measurable_singleLevelRecovery {X : Type*} [MeasurableSpace X] (p : ℕ)
    {f g hΩ hΨ : X → Matrix P.TotalIdx κ 𝕜}
    (hf : Measurable f) (hg : Measurable g) (hΩm : Measurable hΩ) (hΨm : Measurable hΨ) :
    (∀ τ, Measurable fun x ↦
        (P.singleLevelRecovery p (f x) (g x) (hΩ x) (hΨ x)).bases.U_S τ) ∧
      (∀ τ, Measurable fun x ↦
        (P.singleLevelRecovery p (f x) (g x) (hΩ x) (hΨ x)).bases.U_R τ) ∧
      (∀ τ, Measurable fun x ↦
        (P.singleLevelRecovery p (f x) (g x) (hΩ x) (hΨ x)).bases.V_S τ) ∧
      (∀ τ, Measurable fun x ↦
        (P.singleLevelRecovery p (f x) (g x) (hΩ x) (hΨ x)).bases.V_R τ) ∧
      (Measurable fun x ↦ (P.singleLevelRecovery p (f x) (g x) (hΩ x) (hΨ x)).M_SR) ∧
      (Measurable fun x ↦ (P.singleLevelRecovery p (f x) (g x) (hΩ x) (hΨ x)).M_RS) ∧
      (Measurable fun x ↦ (P.singleLevelRecovery p (f x) (g x) (hΩ x) (hΨ x)).M_RR) := by
  let b : X → OneLevelBases P 𝕜 := fun x ↦ P.recoveredBases p (f x) (g x) (hΩ x) (hΨ x)
  have hUS_τ : ∀ τ, Measurable fun x ↦ (b x).U_S τ :=
    fun τ ↦ (P.m_rec_cols p hf hΩm τ).1
  have hUR_τ : ∀ τ, Measurable fun x ↦ (b x).U_R τ :=
    fun τ ↦ (P.m_rec_cols p hf hΩm τ).2
  have hVS_τ : ∀ τ, Measurable fun x ↦ (b x).V_S τ :=
    fun τ ↦ (P.m_rec_cols p hg hΨm τ).1
  have hVR_τ : ∀ τ, Measurable fun x ↦ (b x).V_R τ :=
    fun τ ↦ (P.m_rec_cols p hg hΨm τ).2
  obtain ⟨hUS, hUR⟩ := P.m_U_global (b := b) hUS_τ hUR_τ
  obtain ⟨hVS', hVR'⟩ := P.m_U_global (b := fun x ↦ (b x).swap)
    (fun τ ↦ by simpa only [OneLevelBases.swap_U_S] using hVS_τ τ)
    (fun τ ↦ by simpa only [OneLevelBases.swap_U_R] using hVR_τ τ)
  have hVS : Measurable fun x ↦ (b x).V_S_global := by simpa using hVS'
  have hVR : Measurable fun x ↦ (b x).V_R_global := by simpa using hVR'
  obtain ⟨hMRS, hMRR⟩ := P.m_extracted hUR hVS hVR hf hΩm
  have hMSR : Measurable fun x ↦ (b x).extractedSR (g x) (hΨ x) := by
    rw [funext fun x ↦ (b x).extractedSR_eq_conjTranspose (g x) (hΨ x)]
    exact m_conj (P.m_extracted (b := fun x ↦ (b x).swap)
      hVR' (by simpa using hUS) (by simpa using hUR) hg hΨm).1
  exact ⟨hUS_τ, hUR_τ, hVS_τ, hVR_τ, hMSR, hMRS, hMRR⟩
/-- Borel measurability of `(Ω, Ψ) ↦ P.singleLevelCompletedApprox p A Ω Ψ`. -/
theorem measurable_singleLevelCompletedApprox (p : ℕ) (A : Matrix P.TotalIdx P.TotalIdx 𝕜) :
    Measurable fun ω : Matrix P.TotalIdx κ 𝕜 × Matrix P.TotalIdx κ 𝕜 ↦
      P.singleLevelCompletedApprox p A ω.1 ω.2 := by
  let X := Matrix P.TotalIdx κ 𝕜 × Matrix P.TotalIdx κ 𝕜
  let b : X → OneLevelBases P 𝕜 := fun ω ↦ P.recoveredBases p (A * ω.1) (Aᴴ * ω.2) ω.1 ω.2
  have hadd {f g : X → Matrix P.TotalIdx P.TotalIdx 𝕜} (hf : Measurable f) (hg : Measurable g) :
      Measurable fun x ↦ f x + g x := Measurable.of_eval_matrix _ fun i j ↦
    ((Matrix.measurable_apply (i := i) (j := j)).comp hf).add
      ((Matrix.measurable_apply (i := i) (j := j)).comp hg)
  have hY : Measurable fun ω : X ↦ A * ω.1 := m_mul measurable_const measurable_fst
  have hZ : Measurable fun ω : X ↦ Aᴴ * ω.2 := m_mul measurable_const measurable_snd
  obtain ⟨hUS, hUR⟩ := P.m_U_global (b := b) (fun τ ↦ (P.m_rec_cols p hY measurable_fst τ).1)
    (fun τ ↦ (P.m_rec_cols p hY measurable_fst τ).2)
  obtain ⟨hVS', hVR'⟩ := P.m_U_global (b := fun ω : X ↦ (b ω).swap)
    (fun τ ↦ by simpa [b] using (P.m_rec_cols p hZ measurable_snd τ).1)
    (fun τ ↦ by simpa [b] using (P.m_rec_cols p hZ measurable_snd τ).2)
  have hVS : Measurable fun ω : X ↦ (b ω).V_S_global := by simpa using hVS'
  have hVR : Measurable fun ω : X ↦ (b ω).V_R_global := by simpa using hVR'
  have hCSS : Measurable fun ω : X ↦ (b ω).C_SS A := by
    simpa [OneLevelBases.C_SS_def] using m_mul (m_mul (m_conj hUS) measurable_const) hVS
  obtain ⟨hMRS, hMRR⟩ := P.m_extracted hUR hVS hVR hY measurable_fst
  have hMSR : Measurable fun ω : X ↦ (b ω).extractedSR (Aᴴ * ω.2) ω.2 := by
    rw [funext fun ω : X ↦ (b ω).extractedSR_eq_conjTranspose (Aᴴ * ω.2) ω.2]
    exact m_conj (P.m_extracted (b := fun ω : X ↦ (b ω).swap)
      hVR' (by simpa using hUS) (by simpa using hUR) hZ measurable_snd).1
  rw [show (fun ω : X ↦ P.singleLevelCompletedApprox p A ω.1 ω.2) = fun ω : X ↦
      (b ω).U_S_global * (b ω).C_SS A * ((b ω).V_S_global)ᴴ +
      (b ω).U_S_global * (b ω).extractedSR (Aᴴ * ω.2) ω.2 * ((b ω).V_R_global)ᴴ +
      (b ω).U_R_global * (b ω).extractedRS (A * ω.1) ω.1 * ((b ω).V_S_global)ᴴ +
      (b ω).U_R_global * (b ω).extractedRR (A * ω.1) ω.1 * ((b ω).V_R_global)ᴴ from
    funext fun ω ↦ (b ω).assemble_eq_add _ _ _ _]
  exact hadd (hadd (hadd (m_mul (m_mul hUS hCSS) (m_conj hVS)) (m_mul (m_mul hUS hMSR)
    (m_conj hVR))) (m_mul (m_mul hUR hMRS) (m_conj hVS))) (m_mul (m_mul hUR hMRR) (m_conj hVR))
end Measurability
end BoxPartition
end Papers.arxiv_2610_04574
