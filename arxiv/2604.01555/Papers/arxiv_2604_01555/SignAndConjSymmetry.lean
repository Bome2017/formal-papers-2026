module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jie Wang, David Jansen, Irénée Frerot,
   Marc-Olivier Renou, Victor Magron, Antonio Acín, "Scalable Ground-State Certification of
   Quantum Spin Systems via Structured Noncommutative Polynomial Optimization", arXiv:2604.01555
   (v2), https://arxiv.org/abs/2604.01555v2, DOI: https://doi.org/10.21468/SciPostPhys.21.3.074.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_01555.GroundStateSDP
public import Papers.arxiv_2604_01555.HeisenbergModels
public import Papers.arxiv_2604_01555.HeisenbergSymmetries
public import Papers.arxiv_2604_01555.MatrixReductions
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases

/-! # Sign Symmetry and Conjugate Symmetry Reductions for Heisenberg SDPs
Formalizes Propositions 4.1 (`prop1`), 4.5 (`prop2`), and 4.6 (`prop3`) from Sections 4.2.1–4.2.3
of Wang–Jansen–Frerot–Renou–Magron–Acín (`arXiv:2604.01555v2`) under standard Lean axioms. -/

public section
namespace Papers.arxiv_2604_01555
open Complex Matrix
open scoped ComplexOrder MatrixOrder

/-! ### 1. General Basis Moment Matrix and Hermitian Reality -/

/-- Moment matrix `M_B(ℓ)` indexed by a finite monomial basis `B : Finset (PauliString N)`. -/
noncomputable def basisMomentMatrix {N} (B : Finset (PauliString N))
    (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ) : Matrix B B ℂ :=
  Matrix.of fun v w ↦ ℓ (star (pauliMonomial v.1) * pauliMonomial w.1)
theorem basisMomentMatrix_def {N} (B : Finset (PauliString N)) (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ) :
    basisMomentMatrix B ℓ =
      Matrix.of fun v w ↦ ℓ (star (pauliMonomial v.1) * pauliMonomial w.1) := (rfl)
@[simp, grind =] theorem basisMomentMatrix_apply {N} (B : Finset (PauliString N))
    (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ) (v w : B) :
    basisMomentMatrix B ℓ v w = ℓ (star (pauliMonomial v.1) * pauliMonomial w.1) := (rfl)
theorem basisMomentMatrix_apply_eq_stringProd {N} (B : Finset (PauliString N))
    (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ) (v w : B) : basisMomentMatrix B ℓ v w =
      stringProdCoeff v.1 w.1 * ℓ (pauliMonomial (stringProdMonomial v.1 w.1)) := by
  rw [basisMomentMatrix_apply, star_pauliMonomial, pauliMonomial_mul_pauliMonomial, map_smul,
    smul_eq_mul]

/-- The full bounded-degree basis `W̃_d` realized as a `Finset (PauliString N)`. -/
def boundedPauliFinset (N d : ℕ) : Finset (PauliString N) :=
  Finset.univ.filter fun p : PauliString N ↦ pauliStringDeg p ≤ d
theorem boundedPauliFinset_def (N d : ℕ) : boundedPauliFinset N d =
    Finset.univ.filter fun p : PauliString N ↦ pauliStringDeg p ≤ d := (rfl)
@[simp, grind =] theorem mem_boundedPauliFinset {N d : ℕ} {p : PauliString N} :
    p ∈ boundedPauliFinset N d ↔ pauliStringDeg p ≤ d := by simp [boundedPauliFinset_def]

/-- Canonical equivalence between `BoundedPauliString N d` and `boundedPauliFinset N d`. -/
def boundedPauliEquiv (N d : ℕ) : BoundedPauliString N d ≃ ↥(boundedPauliFinset N d) where
  toFun p := ⟨p.1, mem_boundedPauliFinset.mpr p.2⟩
  invFun p := ⟨p.1, mem_boundedPauliFinset.mp p.2⟩
  left_inv _ := rfl; right_inv _ := rfl
theorem pauliMomentMatrix_eq_submatrix (N d : ℕ) (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ) :
    pauliMomentMatrix d ℓ = (basisMomentMatrix (boundedPauliFinset N d) ℓ).submatrix
      (boundedPauliEquiv N d) (boundedPauliEquiv N d) := by
  ext v w; simp [pauliMomentMatrix_apply, basisMomentMatrix_apply, boundedPauliEquiv]
theorem posSemidef_pauliMomentMatrix_iff_basisMomentMatrix (N d : ℕ) (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ) :
    (pauliMomentMatrix d ℓ).PosSemidef ↔
      (basisMomentMatrix (boundedPauliFinset N d) ℓ).PosSemidef := by
  rw [pauliMomentMatrix_eq_submatrix]; exact Matrix.posSemidef_submatrix_equiv _

/-- Feasibility predicate for the moment relaxation on an arbitrary monomial basis `B`. -/
def IsBasisMomentFeasible {N} (B : Finset (PauliString N)) (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ) : Prop :=
  (basisMomentMatrix B ℓ).PosSemidef ∧ ℓ 1 = 1
theorem isBasisMomentFeasible_def {N} (B : Finset (PauliString N)) (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ) :
    IsBasisMomentFeasible B ℓ = ((basisMomentMatrix B ℓ).PosSemidef ∧ ℓ 1 = 1) := (rfl)
@[simp, grind =] theorem isBasisMomentFeasible_iff {N} {B : Finset (PauliString N)}
    {ℓ : PauliAlgebra N →ₗ[ℂ] ℂ} :
    IsBasisMomentFeasible B ℓ ↔ (basisMomentMatrix B ℓ).PosSemidef ∧ ℓ 1 = 1 := Iff.rfl

/-- Basis-restricted moment lower bound `inf { (ℓ H).re | IsBasisMomentFeasible B ℓ }`. -/
noncomputable def basisMomentLowerBound {N} (H : PauliAlgebra N) (B : Finset (PauliString N)) :
    ℝ := sInf { r : ℝ | ∃ ℓ : PauliAlgebra N →ₗ[ℂ] ℂ, IsBasisMomentFeasible B ℓ ∧ (ℓ H).re = r }
theorem basisMomentLowerBound_def {N} (H : PauliAlgebra N) (B : Finset (PauliString N)) :
    basisMomentLowerBound H B = sInf { r : ℝ | ∃ ℓ : PauliAlgebra N →ₗ[ℂ] ℂ,
      IsBasisMomentFeasible B ℓ ∧ (ℓ H).re = r } := (rfl)

private lemma stringProd_swap {N} (v w : PauliString N) :
    stringProdCoeff w v = star (stringProdCoeff v w) ∧
      stringProdMonomial w v = stringProdMonomial v w := by
  have h1 : pauliMonomial w * pauliMonomial v = star (pauliMonomial v * pauliMonomial w) := by
    simp [star_pauliMonomial]
  rw [pauliMonomial_mul_pauliMonomial, pauliMonomial_mul_pauliMonomial, star_smul,
    star_pauliMonomial] at h1
  exact (pauliMonomial_smul_eq_iff
    (by rw [stringProdCoeff_def]; exact PauliPhase.toComplex_ne_zero _)).mp h1
private lemma im_eq_zero_of_isHermitian_basisMomentMatrix {N} {B : Finset (PauliString N)}
    {ℓ : PauliAlgebra N →ₗ[ℂ] ℂ} (hH : (basisMomentMatrix B ℓ).IsHermitian) (v w : B) :
    (ℓ (pauliMonomial (stringProdMonomial v.1 w.1))).im = 0 := by
  have hwv : basisMomentMatrix B ℓ w v = star (basisMomentMatrix B ℓ v w) := (hH.apply w v).symm
  rw [basisMomentMatrix_apply_eq_stringProd, basisMomentMatrix_apply_eq_stringProd,
    (stringProd_swap v.1 w.1).1, (stringProd_swap v.1 w.1).2, star_mul, mul_comm (star (ℓ _))]
    at hwv
  exact Complex.conj_eq_iff_im.mp (mul_left_cancel₀
    (star_ne_zero.mpr (by rw [stringProdCoeff_def]; exact PauliPhase.toComplex_ne_zero _)) hwv).symm
private lemma isSelfAdjoint_pauliCoeff_ofReal {N} {H : PauliAlgebra N} (hH : IsSelfAdjoint H)
    (p : PauliString N) : ((pauliCoeff p H).re : ℂ) = pauliCoeff p H :=
  Complex.ext rfl ((isSelfAdjoint_iff_forall_pauliCoeff_im_zero H).mp hH p).symm

/-! ### 2. Model Sign Symmetry — Proposition 4.1 (`prop1`, §4.2.1) -/

/-- Model sign-flip symmetrization functional
`ℓ̃(u) = (1/4)(ℓ(u) + ℓ(s_{xy}(u)) + ℓ(s_{yz}(u)) + ℓ(s_{zx}(u)))` (Proposition 4.1). -/
noncomputable def modelSignSymmetrize {N} (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ) :
    PauliAlgebra N →ₗ[ℂ] ℂ :=
  (1 / 4 : ℂ) • (ℓ + ℓ.comp (signFlipXY N).toStarAlgHom.toAlgHom.toLinearMap +
    ℓ.comp (signFlipYZ N).toStarAlgHom.toAlgHom.toLinearMap +
    ℓ.comp (signFlipZX N).toStarAlgHom.toAlgHom.toLinearMap)
theorem modelSignSymmetrize_def {N} (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ) : modelSignSymmetrize ℓ =
    (1 / 4 : ℂ) • (ℓ + ℓ.comp (signFlipXY N).toStarAlgHom.toAlgHom.toLinearMap +
      ℓ.comp (signFlipYZ N).toStarAlgHom.toAlgHom.toLinearMap +
      ℓ.comp (signFlipZX N).toStarAlgHom.toAlgHom.toLinearMap) := (rfl)
@[simp, grind =] theorem modelSignSymmetrize_apply {N} (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ)
    (u : PauliAlgebra N) : modelSignSymmetrize ℓ u =
      (1 / 4 : ℂ) * (ℓ u + ℓ (signFlipXY N u) + ℓ (signFlipYZ N u) + ℓ (signFlipZX N u)) := by
  simp [modelSignSymmetrize_def]; ring

theorem modelSignSymmetrize_pauliMonomial {N} (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ) (p : PauliString N) :
    modelSignSymmetrize ℓ (pauliMonomial p) =
      if modelSignClass p = 0 then ℓ (pauliMonomial p) else 0 := by
  rw [modelSignSymmetrize_apply, signFlipXY_pauliMonomial, signFlipYZ_pauliMonomial,
    signFlipZX_pauliMonomial]; simp_rw [map_smul, smul_eq_mul]
  have hs : stringSign sZX p = stringSign sXY p * stringSign sYZ p := by
    rw [stringSign_def, stringSign_def, stringSign_def, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by
      cases p i with | none => simp | some a => cases a <;> simp [sXY_def, sYZ_def, sZX_def]
  simp only [modelSignClass_eq_zero_iff, modelSignSig_def, hs, Prod.mk.injEq]
  rcases Int.units_eq_one_or (stringSign sXY p) with hxy | hxy <;>
    rcases Int.units_eq_one_or (stringSign sYZ p) with hyz | hyz <;> simp [hxy, hyz]; ring
theorem modelSignSymmetrize_pauliMonomial_eq_zero {N} (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ)
    {p : PauliString N} (hp : modelSignClass p ≠ 0) :
    modelSignSymmetrize ℓ (pauliMonomial p) = 0 := by
  rw [modelSignSymmetrize_pauliMonomial, ite_eq_right_iff]; exact fun h ↦ absurd h hp
theorem modelSignSymmetrize_eq_of_fixed {N} (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ) {H : PauliAlgebra N}
    (hxy : signFlipXY N H = H) (hyz : signFlipYZ N H = H) (hzx : signFlipZX N H = H) :
    modelSignSymmetrize ℓ H = ℓ H := by rw [modelSignSymmetrize_apply, hxy, hyz, hzx]; ring
theorem modelSignSymmetrize_heisenberg1D {L : ℕ} [NeZero L] (ℓ : PauliAlgebra L →ₗ[ℂ] ℂ) :
    modelSignSymmetrize ℓ (heisenberg1D L) = ℓ (heisenberg1D L) :=
  modelSignSymmetrize_eq_of_fixed ℓ (signFlipXY_heisenberg1D L)
    (signFlipYZ_heisenberg1D L) (signFlipZX_heisenberg1D L)
theorem modelSignSymmetrize_heisenbergJ1J2_1D {L : ℕ} [NeZero L] (ℓ : PauliAlgebra L →ₗ[ℂ] ℂ)
    (J₂ : ℝ) : modelSignSymmetrize ℓ (heisenbergJ1J2_1D L J₂) = ℓ (heisenbergJ1J2_1D L J₂) :=
  modelSignSymmetrize_eq_of_fixed ℓ (signFlipXY_heisenbergJ1J2_1D L J₂)
    (signFlipYZ_heisenbergJ1J2_1D L J₂) (signFlipZX_heisenbergJ1J2_1D L J₂)
theorem modelSignSymmetrize_heisenberg2D {L : ℕ} [NeZero L] (ℓ : PauliAlgebra (L * L) →ₗ[ℂ] ℂ) :
    modelSignSymmetrize ℓ (heisenberg2D L) = ℓ (heisenberg2D L) :=
  modelSignSymmetrize_eq_of_fixed ℓ (signFlipXY_heisenberg2D L)
    (signFlipYZ_heisenberg2D L) (signFlipZX_heisenberg2D L)
theorem modelSignSymmetrize_heisenbergJ1J2_2D {L : ℕ} [NeZero L]
    (ℓ : PauliAlgebra (L * L) →ₗ[ℂ] ℂ) (J₂ : ℝ) :
    modelSignSymmetrize ℓ (heisenbergJ1J2_2D L J₂) = ℓ (heisenbergJ1J2_2D L J₂) :=
  modelSignSymmetrize_eq_of_fixed ℓ (signFlipXY_heisenbergJ1J2_2D L J₂)
    (signFlipYZ_heisenbergJ1J2_2D L J₂) (signFlipZX_heisenbergJ1J2_2D L J₂)
private lemma basisMomentMatrix_comp_signFlip {N} (B : Finset (PauliString N))
    (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ) (φ : PauliAlgebra N ≃⋆ₐ[ℂ] PauliAlgebra N)
    (χ : PauliString N → ℤˣ)
    (hφ : ∀ p : PauliString N, φ (pauliMonomial p) = ((χ p : ℤ) : ℂ) • pauliMonomial p) :
    basisMomentMatrix B (ℓ.comp φ.toStarAlgHom.toAlgHom.toLinearMap) =
      (Matrix.diagonal fun v : B ↦ ((χ v.1 : ℤ) : ℂ))ᴴ *
        basisMomentMatrix B ℓ * (Matrix.diagonal fun v : B ↦ ((χ v.1 : ℤ) : ℂ)) := by
  ext v w; change ℓ (φ (star (pauliMonomial v.1) * pauliMonomial w.1)) = _
  simp [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul, Matrix.mul_diagonal, map_mul, hφ,
    basisMomentMatrix_apply]; ring

/-- Sparse/general basis PSD preservation under `modelSignSymmetrize` (holds for any basis `B`,
since `s_{xy}, s_{yz}, s_{zx}` scale each Pauli monomial by `±1`). -/
theorem posSemidef_basisMomentMatrix_modelSignSymmetrize {N} (B : Finset (PauliString N))
    {ℓ : PauliAlgebra N →ₗ[ℂ] ℂ} (hM : (basisMomentMatrix B ℓ).PosSemidef) :
    (basisMomentMatrix B (modelSignSymmetrize ℓ)).PosSemidef := by
  let D1 := Matrix.diagonal fun v : B ↦ (((modelSignSig v.1).1 : ℤ) : ℂ)
  let D2 := Matrix.diagonal fun v : B ↦ (((modelSignSig v.1).2.1 : ℤ) : ℂ)
  let D3 := Matrix.diagonal fun v : B ↦ (((modelSignSig v.1).2.2 : ℤ) : ℂ)
  rw [show basisMomentMatrix B (modelSignSymmetrize ℓ) = (1 / 4 : ℝ) • (basisMomentMatrix B ℓ +
      D1ᴴ * basisMomentMatrix B ℓ * D1 + D2ᴴ * basisMomentMatrix B ℓ * D2 +
      D3ᴴ * basisMomentMatrix B ℓ * D3) from by
    rw [← basisMomentMatrix_comp_signFlip B ℓ (signFlipXY N) _ signFlipXY_pauliMonomial,
      ← basisMomentMatrix_comp_signFlip B ℓ (signFlipYZ N) _ signFlipYZ_pauliMonomial,
      ← basisMomentMatrix_comp_signFlip B ℓ (signFlipZX N) _ signFlipZX_pauliMonomial]
    ext v w; simp only [basisMomentMatrix_apply, modelSignSymmetrize_apply, Complex.real_smul,
      Matrix.smul_apply, Matrix.add_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      StarAlgHom.coe_toAlgHom, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
    rfl]
  exact (((hM.add (hM.conjTranspose_mul_mul_same D1)).add
    (hM.conjTranspose_mul_mul_same D2)).add (hM.conjTranspose_mul_mul_same D3)).smul (by norm_num)
theorem isBasisMomentFeasible_modelSignSymmetrize {N} {B : Finset (PauliString N)}
    {ℓ : PauliAlgebra N →ₗ[ℂ] ℂ} (hℓ : IsBasisMomentFeasible B ℓ) :
    IsBasisMomentFeasible B (modelSignSymmetrize ℓ) :=
  ⟨posSemidef_basisMomentMatrix_modelSignSymmetrize B hℓ.1, by
    rw [modelSignSymmetrize_apply, map_one (signFlipXY N), map_one (signFlipYZ N),
      map_one (signFlipZX N), hℓ.2]; ring⟩
theorem isMomentFeasible_modelSignSymmetrize {N d : ℕ} {ℓ : PauliAlgebra N →ₗ[ℂ] ℂ}
    (hℓ : IsMomentFeasible N d ℓ) : IsMomentFeasible N d (modelSignSymmetrize ℓ) := by
  have hℓ' := isMomentFeasible_iff.mp hℓ
  refine isMomentFeasible_iff.mpr ⟨(posSemidef_pauliMomentMatrix_iff_basisMomentMatrix ..).mpr
    (posSemidef_basisMomentMatrix_modelSignSymmetrize _
      ((posSemidef_pauliMomentMatrix_iff_basisMomentMatrix N d ℓ).mp hℓ'.1)), fun u ↦ ?_, by
    rw [modelSignSymmetrize_apply, map_one (signFlipXY N), map_one (signFlipYZ N),
      map_one (signFlipZX N), hℓ'.2.2]; ring⟩
  rw [star_pauliMonomial, modelSignSymmetrize_pauliMonomial]
  split_ifs <;> [simpa [star_pauliMonomial] using hℓ'.2.1 u; simp]
theorem basisMomentMatrix_eq_zero_of_modelSignClass_ne {N} (B : Finset (PauliString N))
    {ℓ : PauliAlgebra N →ₗ[ℂ] ℂ}
    (hzero : ∀ p : PauliString N, modelSignClass p ≠ 0 → ℓ (pauliMonomial p) = 0)
    {v w : B} (hvw : modelSignClass v.1 ≠ modelSignClass w.1) :
    basisMomentMatrix B ℓ v w = 0 := by
  rw [basisMomentMatrix_apply_eq_stringProd,
    hzero _ (mt (modelSignClass_stringProdMonomial_eq_zero_iff v.1 w.1).mp hvw), mul_zero]

/-- Equivalence between `↥(signSubbasis B i)` and `{v : B // modelSignClass v.1 = i}`. -/
def signSubbasisEquiv {N} (B : Finset (PauliString N)) (i : Fin 4) :
    ↥(signSubbasis B i) ≃ { v : B // modelSignClass v.1 = i } where
  toFun v := ⟨⟨v.1, (mem_signSubbasis.mp v.2).1⟩, (mem_signSubbasis.mp v.2).2⟩
  invFun v := ⟨v.1.1, mem_signSubbasis.mpr ⟨v.1.2, v.2⟩⟩
  left_inv _ := rfl; right_inv _ := rfl
private lemma basisMomentMatrix_signSubbasis_eq {N} (B : Finset (PauliString N)) (i : Fin 4)
    (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ) : basisMomentMatrix (signSubbasis B i) ℓ =
      ((basisMomentMatrix B ℓ).submatrix Subtype.val Subtype.val).submatrix
        (signSubbasisEquiv B i) (signSubbasisEquiv B i) := by ext v w; rfl

/-- **Proposition 4.1 (`prop1`):** when `ℓ` vanishes off `modelSignClass p = 0`, `M_B(ℓ)` is PSD
iff all four sub-blocks `M_{B^{(i)}}(ℓ)` (`i : Fin 4`) are PSD. -/
theorem posSemidef_basisMomentMatrix_iff_forall_signSubbasis {N} (B : Finset (PauliString N))
    {ℓ : PauliAlgebra N →ₗ[ℂ] ℂ}
    (hzero : ∀ p : PauliString N, modelSignClass p ≠ 0 → ℓ (pauliMonomial p) = 0) :
    (basisMomentMatrix B ℓ).PosSemidef ↔
      ∀ i : Fin 4, (basisMomentMatrix (signSubbasis B i) ℓ).PosSemidef := by
  rw [posSemidef_iff_forall_submatrix_of_blockDiag (fun v : B ↦ modelSignClass v.1)
    (fun _ _ hvw ↦ basisMomentMatrix_eq_zero_of_modelSignClass_ne B hzero hvw)]
  exact forall_congr' fun i ↦ by
    rw [basisMomentMatrix_signSubbasis_eq B i ℓ, Matrix.posSemidef_submatrix_equiv]
theorem posSemidef_basisMomentMatrix_modelSignSymmetrize_iff {N} (B : Finset (PauliString N))
    (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ) :
    (basisMomentMatrix B (modelSignSymmetrize ℓ)).PosSemidef ↔
      ∀ i : Fin 4, (basisMomentMatrix (signSubbasis B i) (modelSignSymmetrize ℓ)).PosSemidef :=
  posSemidef_basisMomentMatrix_iff_forall_signSubbasis B
    fun _ hp ↦ modelSignSymmetrize_pauliMonomial_eq_zero ℓ hp
theorem posSemidef_pauliMomentMatrix_modelSignSymmetrize_iff {N d : ℕ}
    (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ) : (pauliMomentMatrix d (modelSignSymmetrize ℓ)).PosSemidef ↔
      ∀ i : Fin 4, (basisMomentMatrix (signSubbasis (boundedPauliFinset N d) i)
        (modelSignSymmetrize ℓ)).PosSemidef :=
  (posSemidef_pauliMomentMatrix_iff_basisMomentMatrix ..).trans
    (posSemidef_basisMomentMatrix_modelSignSymmetrize_iff (boundedPauliFinset N d) ℓ)

/-! ### 3. Hamiltonian Sign Symmetry — Proposition 4.5 (`prop2`, §4.2.2) -/

/-- Sub-block `A^{(i)}` of `M_B^{(i)}(ℓ)` on `B^{(i,0)} × B^{(i,0)}` (eq. (4.15a)). -/
noncomputable def signBlockA {N} (B : Finset (PauliString N)) (i : Fin 4)
    (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ) : Matrix (hamParitySubbasis B i 0) (hamParitySubbasis B i 0) ℂ :=
  Matrix.of fun v w ↦ if Even (pauliStringDeg (stringProdMonomial v.1 w.1)) then
    stringProdCoeff v.1 w.1 * ℓ (pauliMonomial (stringProdMonomial v.1 w.1)) else 0
theorem signBlockA_def {N} (B : Finset (PauliString N)) (i : Fin 4) (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ) :
    signBlockA B i ℓ = Matrix.of fun v w ↦
      if Even (pauliStringDeg (stringProdMonomial v.1 w.1)) then
        stringProdCoeff v.1 w.1 * ℓ (pauliMonomial (stringProdMonomial v.1 w.1)) else 0 := (rfl)
@[simp, grind =] theorem signBlockA_apply {N} (B : Finset (PauliString N)) (i : Fin 4)
    (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ) (v w : hamParitySubbasis B i 0) : signBlockA B i ℓ v w =
      if Even (pauliStringDeg (stringProdMonomial v.1 w.1)) then
        stringProdCoeff v.1 w.1 * ℓ (pauliMonomial (stringProdMonomial v.1 w.1)) else 0 := (rfl)
/-- Sub-block `B^{(i)}` of `M_B^{(i)}(ℓ)` on `B^{(i,0)} × B^{(i,0)}` (eq. (4.15b)). -/
noncomputable def signBlockB {N} (B : Finset (PauliString N)) (i : Fin 4)
    (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ) : Matrix (hamParitySubbasis B i 0) (hamParitySubbasis B i 0) ℂ :=
  Matrix.of fun v w ↦ if ¬ Even (pauliStringDeg (stringProdMonomial v.1 w.1)) then
    (-Complex.I) * stringProdCoeff v.1 w.1 * ℓ (pauliMonomial (stringProdMonomial v.1 w.1)) else 0
theorem signBlockB_def {N} (B : Finset (PauliString N)) (i : Fin 4) (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ) :
    signBlockB B i ℓ = Matrix.of fun v w ↦
      if ¬ Even (pauliStringDeg (stringProdMonomial v.1 w.1)) then (-Complex.I) *
        stringProdCoeff v.1 w.1 * ℓ (pauliMonomial (stringProdMonomial v.1 w.1)) else 0 := (rfl)
@[simp, grind =] theorem signBlockB_apply {N} (B : Finset (PauliString N)) (i : Fin 4)
    (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ) (v w : hamParitySubbasis B i 0) : signBlockB B i ℓ v w =
      if ¬ Even (pauliStringDeg (stringProdMonomial v.1 w.1)) then (-Complex.I) *
        stringProdCoeff v.1 w.1 * ℓ (pauliMonomial (stringProdMonomial v.1 w.1)) else 0 := (rfl)
/-- Sub-block `C^{(i)}` of `M_B^{(i)}(ℓ)` on `B^{(i,0)} × B^{(i,1)}` (eq. (4.15c)). -/
noncomputable def signBlockC {N} (B : Finset (PauliString N)) (i : Fin 4)
    (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ) : Matrix (hamParitySubbasis B i 0) (hamParitySubbasis B i 1) ℂ :=
  Matrix.of fun v w ↦ if ¬ Even (pauliStringDeg (stringProdMonomial v.1 w.1)) then
    stringProdCoeff v.1 w.1 * ℓ (pauliMonomial (stringProdMonomial v.1 w.1)) else 0
theorem signBlockC_def {N} (B : Finset (PauliString N)) (i : Fin 4) (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ) :
    signBlockC B i ℓ = Matrix.of fun v w ↦
      if ¬ Even (pauliStringDeg (stringProdMonomial v.1 w.1)) then
        stringProdCoeff v.1 w.1 * ℓ (pauliMonomial (stringProdMonomial v.1 w.1)) else 0 := (rfl)
@[simp, grind =] theorem signBlockC_apply {N} (B : Finset (PauliString N)) (i : Fin 4)
    (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ) (v : hamParitySubbasis B i 0) (w : hamParitySubbasis B i 1) :
    signBlockC B i ℓ v w = if ¬ Even (pauliStringDeg (stringProdMonomial v.1 w.1)) then
      stringProdCoeff v.1 w.1 * ℓ (pauliMonomial (stringProdMonomial v.1 w.1)) else 0 := (rfl)
/-- Sub-block `D^{(i)}` of `M_B^{(i)}(ℓ)` on `B^{(i,0)} × B^{(i,1)}` (eq. (4.15d)). -/
noncomputable def signBlockD {N} (B : Finset (PauliString N)) (i : Fin 4)
    (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ) : Matrix (hamParitySubbasis B i 0) (hamParitySubbasis B i 1) ℂ :=
  Matrix.of fun v w ↦ if Even (pauliStringDeg (stringProdMonomial v.1 w.1)) then
    (-Complex.I) * stringProdCoeff v.1 w.1 * ℓ (pauliMonomial (stringProdMonomial v.1 w.1)) else 0
theorem signBlockD_def {N} (B : Finset (PauliString N)) (i : Fin 4) (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ) :
    signBlockD B i ℓ = Matrix.of fun v w ↦
      if Even (pauliStringDeg (stringProdMonomial v.1 w.1)) then (-Complex.I) *
        stringProdCoeff v.1 w.1 * ℓ (pauliMonomial (stringProdMonomial v.1 w.1)) else 0 := (rfl)
@[simp, grind =] theorem signBlockD_apply {N} (B : Finset (PauliString N)) (i : Fin 4)
    (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ) (v : hamParitySubbasis B i 0) (w : hamParitySubbasis B i 1) :
    signBlockD B i ℓ v w = if Even (pauliStringDeg (stringProdMonomial v.1 w.1)) then (-Complex.I) *
      stringProdCoeff v.1 w.1 * ℓ (pauliMonomial (stringProdMonomial v.1 w.1)) else 0 := (rfl)
/-- Sub-block `E^{(i)}` of `M_B^{(i)}(ℓ)` on `B^{(i,1)} × B^{(i,1)}` (eq. (4.15e)). -/
noncomputable def signBlockE {N} (B : Finset (PauliString N)) (i : Fin 4)
    (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ) : Matrix (hamParitySubbasis B i 1) (hamParitySubbasis B i 1) ℂ :=
  Matrix.of fun v w ↦ if Even (pauliStringDeg (stringProdMonomial v.1 w.1)) then
    stringProdCoeff v.1 w.1 * ℓ (pauliMonomial (stringProdMonomial v.1 w.1)) else 0
theorem signBlockE_def {N} (B : Finset (PauliString N)) (i : Fin 4) (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ) :
    signBlockE B i ℓ = Matrix.of fun v w ↦
      if Even (pauliStringDeg (stringProdMonomial v.1 w.1)) then
        stringProdCoeff v.1 w.1 * ℓ (pauliMonomial (stringProdMonomial v.1 w.1)) else 0 := (rfl)
@[simp, grind =] theorem signBlockE_apply {N} (B : Finset (PauliString N)) (i : Fin 4)
    (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ) (v w : hamParitySubbasis B i 1) : signBlockE B i ℓ v w =
      if Even (pauliStringDeg (stringProdMonomial v.1 w.1)) then
        stringProdCoeff v.1 w.1 * ℓ (pauliMonomial (stringProdMonomial v.1 w.1)) else 0 := (rfl)
/-- Sub-block `F^{(i)}` of `M_B^{(i)}(ℓ)` on `B^{(i,1)} × B^{(i,1)}` (eq. (4.15f)). -/
noncomputable def signBlockF {N} (B : Finset (PauliString N)) (i : Fin 4)
    (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ) : Matrix (hamParitySubbasis B i 1) (hamParitySubbasis B i 1) ℂ :=
  Matrix.of fun v w ↦ if ¬ Even (pauliStringDeg (stringProdMonomial v.1 w.1)) then
    (-Complex.I) * stringProdCoeff v.1 w.1 * ℓ (pauliMonomial (stringProdMonomial v.1 w.1)) else 0
theorem signBlockF_def {N} (B : Finset (PauliString N)) (i : Fin 4) (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ) :
    signBlockF B i ℓ = Matrix.of fun v w ↦
      if ¬ Even (pauliStringDeg (stringProdMonomial v.1 w.1)) then (-Complex.I) *
        stringProdCoeff v.1 w.1 * ℓ (pauliMonomial (stringProdMonomial v.1 w.1)) else 0 := (rfl)
@[simp, grind =] theorem signBlockF_apply {N} (B : Finset (PauliString N)) (i : Fin 4)
    (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ) (v w : hamParitySubbasis B i 1) : signBlockF B i ℓ v w =
      if ¬ Even (pauliStringDeg (stringProdMonomial v.1 w.1)) then (-Complex.I) *
        stringProdCoeff v.1 w.1 * ℓ (pauliMonomial (stringProdMonomial v.1 w.1)) else 0 := (rfl)

/-- Equivalence splitting `signSubbasis B i` into even (`j = 0`) and odd (`j = 1`) degree
subbases `B^{(i,0)} ⊕ B^{(i,1)}`. -/
def hamParitySubbasisEquiv {N} (B : Finset (PauliString N)) (i : Fin 4) :
    ↥(hamParitySubbasis B i 0) ⊕ ↥(hamParitySubbasis B i 1) ≃ ↥(signSubbasis B i) where
  toFun := Sum.elim (fun v ↦ ⟨v.1, (mem_hamParitySubbasis.mp v.2).1⟩)
    (fun v ↦ ⟨v.1, (mem_hamParitySubbasis.mp v.2).1⟩)
  invFun v := if h : pauliStringDeg v.1 % 2 = 0 then
      Sum.inl ⟨v.1, mem_hamParitySubbasis.mpr ⟨v.2, h⟩⟩
    else Sum.inr ⟨v.1, mem_hamParitySubbasis.mpr ⟨v.2, by omega⟩⟩
  left_inv := by
    rintro (v | v) <;> [have hv := (mem_hamParitySubbasis.mp v.2).2;
      have hv := (mem_hamParitySubbasis.mp v.2).2] <;> [change _ = 0 at hv; change _ = 1 at hv] <;>
      simp [hv]
  right_inv v := by by_cases h : pauliStringDeg v.1 % 2 = 0 <;> simp [h]
@[simp] private lemma hamParitySubbasisEquiv_inl_val {N} (B : Finset (PauliString N)) (i : Fin 4)
    (v : hamParitySubbasis B i 0) :
    (hamParitySubbasisEquiv B i (Sum.inl v) : PauliString N) = v.1 := rfl
@[simp] private lemma hamParitySubbasisEquiv_inr_val {N} (B : Finset (PauliString N)) (i : Fin 4)
    (v : hamParitySubbasis B i 1) :
    (hamParitySubbasisEquiv B i (Sum.inr v) : PauliString N) = v.1 := rfl

/-- Exact block identity (4.16) for `M_B^{(i)}(ℓ)` when `M_B^{(i)}(ℓ)` is Hermitian. -/
theorem submatrix_basisMomentMatrix_signSubbasis_eq_fromBlocks {N} (B : Finset (PauliString N))
    (i : Fin 4) {ℓ : PauliAlgebra N →ₗ[ℂ] ℂ}
    (hH : (basisMomentMatrix (signSubbasis B i) ℓ).IsHermitian) :
    (basisMomentMatrix (signSubbasis B i) ℓ).submatrix
        (hamParitySubbasisEquiv B i) (hamParitySubbasisEquiv B i) =
      Matrix.fromBlocks (signBlockA B i ℓ + Complex.I • signBlockB B i ℓ)
        (signBlockC B i ℓ + Complex.I • signBlockD B i ℓ)
        ((signBlockC B i ℓ)ᴴ - Complex.I • (signBlockD B i ℓ)ᴴ)
        (signBlockE B i ℓ + Complex.I • signBlockF B i ℓ) := by
  ext x y; rcases x with v | v <;> rcases y with w | w <;>
    simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.conjTranspose_apply, smul_eq_mul, signBlockA_apply,
      signBlockB_apply, signBlockC_apply, signBlockD_apply, signBlockE_apply, signBlockF_apply]
  on_goal 3 =>
    rw [← hH.apply _ _, basisMomentMatrix_apply_eq_stringProd, hamParitySubbasisEquiv_inl_val,
      hamParitySubbasisEquiv_inr_val]
    by_cases he : Even (pauliStringDeg (stringProdMonomial w.1 v.1)) <;> simp [he]
    ring_nf; simp [Complex.I_sq]
  all_goals
    simp only [hamParitySubbasisEquiv_inl_val, hamParitySubbasisEquiv_inr_val,
      basisMomentMatrix_apply_eq_stringProd]
    by_cases he : Even (pauliStringDeg (stringProdMonomial v.1 w.1)) <;> simp [he]
    ring_nf; simp [Complex.I_sq]

private lemma isSymm_evenSubblock {N} {B : Finset (PauliString N)} {i : Fin 4} {j : Fin 2}
    (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ) : (Matrix.of fun v w : hamParitySubbasis B i j ↦
      if Even (pauliStringDeg (stringProdMonomial v.1 w.1)) then stringProdCoeff v.1 w.1 *
        ℓ (pauliMonomial (stringProdMonomial v.1 w.1)) else 0).IsSymm := by
  ext v w; simp only [Matrix.transpose_apply, Matrix.of_apply, (stringProd_swap v.1 w.1).2]
  split_ifs with he <;> [rcases (by simpa using (lm0_same_parity v.2 w.2).1 he) with h | h <;>
    simp [h, (stringProd_swap v.1 w.1).1]; rfl]
private lemma transpose_oddSubblock {N} {B : Finset (PauliString N)} {i : Fin 4} {j : Fin 2}
    (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ) : (Matrix.of fun v w : hamParitySubbasis B i j ↦
      if ¬ Even (pauliStringDeg (stringProdMonomial v.1 w.1)) then (-Complex.I) *
        stringProdCoeff v.1 w.1 * ℓ (pauliMonomial (stringProdMonomial v.1 w.1)) else 0)ᵀ =
      -(Matrix.of fun v w : hamParitySubbasis B i j ↦
        if ¬ Even (pauliStringDeg (stringProdMonomial v.1 w.1)) then (-Complex.I) *
          stringProdCoeff v.1 w.1 * ℓ (pauliMonomial (stringProdMonomial v.1 w.1)) else 0) := by
  ext v w; simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply,
    (stringProd_swap v.1 w.1).2]
  split_ifs with he <;> [simp; rcases (by simpa using (lm0_same_parity v.2 w.2).2 he) with
    h | h <;> simp [h, (stringProd_swap v.1 w.1).1]]
private lemma isSymm_map_re {α : Type*} {M : Matrix α α ℂ} (h : M.IsSymm) :
    (M.map Complex.re).IsSymm := by ext v w; simpa using congrArg Complex.re (h.apply v w)
private lemma transpose_map_re_neg {α : Type*} {M : Matrix α α ℂ} (h : Mᵀ = -M) :
    (M.map Complex.re)ᵀ = -(M.map Complex.re) := by
  ext v w; simpa using congrArg (fun X : Matrix α α ℂ ↦ (X v w).re) h
theorem isSymm_signBlockA {N} (B : Finset (PauliString N)) (i : Fin 4)
    (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ) : (signBlockA B i ℓ).IsSymm := isSymm_evenSubblock ℓ
theorem isSymm_signBlockE {N} (B : Finset (PauliString N)) (i : Fin 4)
    (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ) : (signBlockE B i ℓ).IsSymm := isSymm_evenSubblock ℓ
theorem transpose_signBlockB {N} (B : Finset (PauliString N)) (i : Fin 4)
    (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ) : (signBlockB B i ℓ)ᵀ = -signBlockB B i ℓ :=
  transpose_oddSubblock ℓ
theorem transpose_signBlockF {N} (B : Finset (PauliString N)) (i : Fin 4)
    (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ) : (signBlockF B i ℓ)ᵀ = -signBlockF B i ℓ :=
  transpose_oddSubblock ℓ

/-- Hamiltonian sign-flip symmetrization functional (eq. (4.17)):
`ℓ̃(M_p) = ℓ(M_p)` if `η(p) = (1, 1, 1)` and `0` otherwise. -/
noncomputable def hamSignSymmetrize {N} (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ) :
    PauliAlgebra N →ₗ[ℂ] ℂ :=
  (pauliBasis N).constr ℂ fun p : PauliString N ↦
    if hamSignSig p = (1, 1, 1) then ℓ (pauliMonomial p) else 0
theorem hamSignSymmetrize_def {N} (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ) :
    hamSignSymmetrize ℓ = (pauliBasis N).constr ℂ fun p : PauliString N ↦
      if hamSignSig p = (1, 1, 1) then ℓ (pauliMonomial p) else 0 := (rfl)
@[simp, grind =] theorem hamSignSymmetrize_pauliMonomial {N} (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ)
    (p : PauliString N) : hamSignSymmetrize ℓ (pauliMonomial p) =
      if hamSignSig p = (1, 1, 1) then ℓ (pauliMonomial p) else 0 := by
  conv_lhs => rw [hamSignSymmetrize_def, ← pauliBasis_apply N p, Module.Basis.constr_basis]
@[simp] theorem hamSignSymmetrize_one {N} (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ) :
    hamSignSymmetrize ℓ 1 = ℓ 1 := by
  rw [← pauliMonomial_none, hamSignSymmetrize_pauliMonomial]; simp [hamSignSig_def, axisCount_def]
theorem modelSignClass_eq_zero_of_hamSignSig {N} {p : PauliString N}
    (hp : hamSignSig p = (1, 1, 1)) : modelSignClass p = 0 := by
  simp only [hamSignSig_def, Prod.mk.injEq] at hp
  have h1 : ∀ a, (-1 : ℤˣ) ^ axisCount a p = 1 := fun a ↦ by cases a <;> simp [hp]
  have hs (s : PauliAxis → ℤˣ) : stringSign s p = 1 := by
    have hpt (i : Fin N) : Option.elim (p i) (1 : ℤˣ) s = (if p i = some .x then s .x else 1) *
        (if p i = some .y then s .y else 1) * (if p i = some .z then s .z else 1) := by
      cases p i with | none => simp | some a => cases a <;> simp
    rw [stringSign_def]; simp_rw [hpt, Finset.prod_mul_distrib, ← Finset.prod_filter,
      Finset.prod_const]
    have hax (a : PauliAxis) : s a ^ (Finset.univ.filter fun i ↦ p i = some a).card = 1 := by
      rw [← axisCount_def]; rcases Int.units_eq_one_or (s a) with ha | ha <;> simp [ha, h1 a]
    simp [hax]
  rw [modelSignClass_eq_zero_iff, modelSignSig_def]; simp [hs sXY, hs sYZ, hs sZX]
theorem hamSignSymmetrize_pauliMonomial_eq_zero_of_modelSignClass_ne {N}
    (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ) {p : PauliString N} (hp : modelSignClass p ≠ 0) :
    hamSignSymmetrize ℓ (pauliMonomial p) = 0 := by
  rw [hamSignSymmetrize_pauliMonomial, ite_eq_right_iff]
  exact fun h ↦ absurd (modelSignClass_eq_zero_of_hamSignSig h) hp
theorem hamSignSymmetrize_eq_of_fixed {N} (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ) {H : PauliAlgebra N}
    (hH : ∀ a : PauliAxis, hamSignFlip a H = H) : hamSignSymmetrize ℓ H = ℓ H := by
  nth_rw 1 [eq_sum_pauliCoeff H]; nth_rw 2 [eq_sum_pauliCoeff H]; simp only [map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_; by_cases hc : pauliCoeff p H = 0; · simp [hc]
  have ha (a : PauliAxis) : (-1 : ℤˣ) ^ axisCount a p = 1 := by
    have h1 := congrArg (pauliCoeff p) (hH a)
    conv_lhs at h1 => rw [eq_sum_pauliCoeff H, map_sum, map_sum]
    rw [Finset.sum_eq_single p (fun q _ hqp ↦ by
        simp [map_smul, hamSignFlip_pauliMonomial, pauliCoeff_pauliMonomial, hqp])
      (fun h ↦ absurd (Finset.mem_univ p) h)] at h1
    have hp1 : (-1 : ℂ) ^ axisCount a p = 1 := mul_left_cancel₀ hc (by
      simpa [map_smul, hamSignFlip_pauliMonomial, pauliCoeff_pauliMonomial, mul_comm] using h1)
    exact Even.neg_one_pow (Classical.byContradiction fun hne ↦ by
      rw [(Nat.not_even_iff_odd.mp hne).neg_one_pow] at hp1; norm_num at hp1)
  simp [map_smul, hamSignSymmetrize_pauliMonomial, show hamSignSig p = (1, 1, 1) from by
    rw [hamSignSig_def]; exact Prod.ext (ha .x) (Prod.ext (ha .y) (ha .z))]
theorem hamSignSymmetrize_heisenberg1D {L : ℕ} [NeZero L] (ℓ : PauliAlgebra L →ₗ[ℂ] ℂ) :
    hamSignSymmetrize ℓ (heisenberg1D L) = ℓ (heisenberg1D L) :=
  hamSignSymmetrize_eq_of_fixed ℓ fun a ↦ hamSignFlip_heisenberg1D a L
theorem hamSignSymmetrize_heisenbergJ1J2_1D {L : ℕ} [NeZero L] (ℓ : PauliAlgebra L →ₗ[ℂ] ℂ)
    (J₂ : ℝ) : hamSignSymmetrize ℓ (heisenbergJ1J2_1D L J₂) = ℓ (heisenbergJ1J2_1D L J₂) :=
  hamSignSymmetrize_eq_of_fixed ℓ fun a ↦ hamSignFlip_heisenbergJ1J2_1D a L J₂
theorem hamSignSymmetrize_heisenberg2D {L : ℕ} [NeZero L] (ℓ : PauliAlgebra (L * L) →ₗ[ℂ] ℂ) :
    hamSignSymmetrize ℓ (heisenberg2D L) = ℓ (heisenberg2D L) :=
  hamSignSymmetrize_eq_of_fixed ℓ fun a ↦ hamSignFlip_heisenberg2D a L
theorem hamSignSymmetrize_heisenbergJ1J2_2D {L : ℕ} [NeZero L]
    (ℓ : PauliAlgebra (L * L) →ₗ[ℂ] ℂ) (J₂ : ℝ) :
    hamSignSymmetrize ℓ (heisenbergJ1J2_2D L J₂) = ℓ (heisenbergJ1J2_2D L J₂) :=
  hamSignSymmetrize_eq_of_fixed ℓ fun a ↦ hamSignFlip_heisenbergJ1J2_2D a L J₂
private lemma modelSignClass_eq_of_hamParity {N} {B : Finset (PauliString N)} {i : Fin 4}
    {j₁ j₂ : Fin 2} (v : hamParitySubbasis B i j₁) (w : hamParitySubbasis B i j₂) :
    modelSignClass v.1 = modelSignClass w.1 :=
  ((mem_signSubbasis.mp (mem_hamParitySubbasis.mp v.2).1).2).trans
    ((mem_signSubbasis.mp (mem_hamParitySubbasis.mp w.2).1).2).symm
private lemma submatrix_basisMomentMatrix_of_eta_zero {N} (B : Finset (PauliString N))
    (i : Fin 4) (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ)
    (h0 : ∀ {j₁ j₂ : Fin 2} (v : hamParitySubbasis B i j₁) (w : hamParitySubbasis B i j₂),
      ¬ Even (pauliStringDeg (stringProdMonomial v.1 w.1)) →
      ℓ (pauliMonomial (stringProdMonomial v.1 w.1)) = 0)
    (him : ∀ (v : hamParitySubbasis B i 0) (w : hamParitySubbasis B i 1),
      (ℓ (pauliMonomial (stringProdMonomial v.1 w.1))).im = 0) :
    (basisMomentMatrix (signSubbasis B i) ℓ).submatrix
        (hamParitySubbasisEquiv B i) (hamParitySubbasisEquiv B i) =
      Matrix.fromBlocks (signBlockA B i ℓ) (Complex.I • signBlockD B i ℓ)
        ((-Complex.I) • (signBlockD B i ℓ)ᴴ) (signBlockE B i ℓ) := by
  ext x y; rcases x with v | v <;> rcases y with w | w <;> simp only [Matrix.submatrix_apply,
    hamParitySubbasisEquiv_inl_val, hamParitySubbasisEquiv_inr_val,
    basisMomentMatrix_apply_eq_stringProd, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.smul_apply,
    Matrix.conjTranspose_apply, smul_eq_mul, signBlockA_apply, signBlockD_apply, signBlockE_apply]
  · by_cases he : Even (pauliStringDeg (stringProdMonomial v.1 w.1)) <;> simp [he, h0 v w]
  · by_cases he : Even (pauliStringDeg (stringProdMonomial v.1 w.1))
    · simp only [he, ↓reduceIte]; ring_nf; simp [Complex.I_sq]
    · simp [he, h0 v w he]
  · rw [(stringProd_swap v.1 w.1).2]
    by_cases he : Even (pauliStringDeg (stringProdMonomial v.1 w.1))
    · have him' : (ℓ (pauliMonomial (stringProdMonomial v.1 w.1))).im = 0 := by
        rw [← (stringProd_swap v.1 w.1).2]; exact him w v
      simp only [he, ↓reduceIte]
      rw [star_mul, star_mul, star_neg, Complex.star_def, Complex.conj_I, neg_neg,
        Complex.conj_eq_iff_im.mpr him', ← Complex.star_def, ← (stringProd_swap w.1 v.1).1]
      ring_nf; simp [Complex.I_sq]
    · simp [he, h0 v w he]
  · by_cases he : Even (pauliStringDeg (stringProdMonomial v.1 w.1)) <;> simp [he, h0 v w]

/-- Exact block identity (4.18), (4.21) for `M_B^{(i)}(hamSignSymmetrize ℓ)`. -/
theorem submatrix_basisMomentMatrix_hamSignSymmetrize_eq_fromBlocks {N}
    (B : Finset (PauliString N)) (i : Fin 4) {ℓ : PauliAlgebra N →ₗ[ℂ] ℂ}
    (him : ∀ v : hamParitySubbasis B i 0, ∀ w : hamParitySubbasis B i 1,
      (ℓ (pauliMonomial (stringProdMonomial v.1 w.1))).im = 0) :
    (basisMomentMatrix (signSubbasis B i) (hamSignSymmetrize ℓ)).submatrix
        (hamParitySubbasisEquiv B i) (hamParitySubbasisEquiv B i) =
      Matrix.fromBlocks (signBlockA B i ℓ) (Complex.I • signBlockD B i ℓ)
        ((-Complex.I) • (signBlockD B i ℓ)ᴴ) (signBlockE B i ℓ) := by
  have hev {j₁ j₂ : Fin 2} (v : hamParitySubbasis B i j₁) (w : hamParitySubbasis B i j₂)
      (he : Even (pauliStringDeg (stringProdMonomial v.1 w.1))) :
      hamSignSymmetrize ℓ (pauliMonomial (stringProdMonomial v.1 w.1)) =
        ℓ (pauliMonomial (stringProdMonomial v.1 w.1)) := by
    simp [hamSignSymmetrize_pauliMonomial,
      (hamSignSig_stringProdMonomial_of_same_class (modelSignClass_eq_of_hamParity v w)).1, he]
  rw [submatrix_basisMomentMatrix_of_eta_zero B i (hamSignSymmetrize ℓ)
    (fun v w he ↦ by simp [hamSignSymmetrize_pauliMonomial,
      (hamSignSig_stringProdMonomial_of_same_class (modelSignClass_eq_of_hamParity v w)).1, he])
    (fun v w ↦ by rw [hamSignSymmetrize_pauliMonomial]; split_ifs <;> simp [him v w])]
  ext x y; rcases x with v | v <;> rcases y with w | w <;>
    (simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.conjTranspose_apply, smul_eq_mul,
      signBlockA_apply, signBlockD_apply, signBlockE_apply];
      split_ifs with he <;> [simp [hev _ _ he]; rfl])
private lemma im_zero_of_psd {N} {B : Finset (PauliString N)} {i : Fin 4}
    {ℓ : PauliAlgebra N →ₗ[ℂ] ℂ} (hM : (basisMomentMatrix (signSubbasis B i) ℓ).PosSemidef)
    {j₁ j₂ : Fin 2} (v : hamParitySubbasis B i j₁) (w : hamParitySubbasis B i j₂) :
    (ℓ (pauliMonomial (stringProdMonomial v.1 w.1))).im = 0 :=
  im_eq_zero_of_isHermitian_basisMomentMatrix hM.isHermitian
    ⟨v.1, (mem_hamParitySubbasis.mp v.2).1⟩ ⟨w.1, (mem_hamParitySubbasis.mp w.2).1⟩
private lemma map_ofReal_re_eq {α β : Type*} {M : Matrix α β ℂ} (h : ∀ v w, (M v w).im = 0) :
    (M.map Complex.re).map ((↑) : ℝ → ℂ) = M := by ext v w; exact Complex.ext rfl (h v w).symm
private lemma im_ite_pmOne {P : Prop} [Decidable P] {c z : ℂ}
    (hc : P → c ∈ ({1, -1} : Set ℂ)) (hz : z.im = 0) : (if P then c * z else 0).im = 0 := by
  split_ifs with h <;> [rcases (by simpa using hc h) with rfl | rfl <;> simp [hz]; simp]
private lemma im_ite_pmI {P : Prop} [Decidable P] {c z : ℂ}
    (hc : P → c ∈ ({Complex.I, -Complex.I} : Set ℂ)) (hz : z.im = 0) :
    (if P then (-Complex.I) * c * z else 0).im = 0 := by
  split_ifs with h <;> [rcases (by simpa using hc h) with rfl | rfl <;> simp [hz]; simp]
private lemma signBlocks_ofReal_re {N} (B : Finset (PauliString N)) (i : Fin 4)
    (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ)
    (him : ∀ {j₁ j₂ : Fin 2} (v : hamParitySubbasis B i j₁) (w : hamParitySubbasis B i j₂),
      (ℓ (pauliMonomial (stringProdMonomial v.1 w.1))).im = 0) :
    ((signBlockA B i ℓ).map Complex.re).map ((↑) : ℝ → ℂ) = signBlockA B i ℓ ∧
    ((signBlockB B i ℓ).map Complex.re).map ((↑) : ℝ → ℂ) = signBlockB B i ℓ ∧
    ((signBlockC B i ℓ).map Complex.re).map ((↑) : ℝ → ℂ) = signBlockC B i ℓ ∧
    ((signBlockD B i ℓ).map Complex.re).map ((↑) : ℝ → ℂ) = signBlockD B i ℓ ∧
    ((signBlockE B i ℓ).map Complex.re).map ((↑) : ℝ → ℂ) = signBlockE B i ℓ ∧
    ((signBlockF B i ℓ).map Complex.re).map ((↑) : ℝ → ℂ) = signBlockF B i ℓ :=
  ⟨map_ofReal_re_eq fun v w ↦ im_ite_pmOne (lm0_same_parity v.2 w.2).1 (him v w),
   map_ofReal_re_eq fun v w ↦ im_ite_pmI (lm0_same_parity v.2 w.2).2 (him v w),
   map_ofReal_re_eq fun v w ↦ im_ite_pmOne (lm0_diff_parity v.2 w.2).1 (him v w),
   map_ofReal_re_eq fun v w ↦ im_ite_pmI (lm0_diff_parity v.2 w.2).2 (him v w),
   map_ofReal_re_eq fun v w ↦ im_ite_pmOne (lm0_same_parity v.2 w.2).1 (him v w),
   map_ofReal_re_eq fun v w ↦ im_ite_pmI (lm0_same_parity v.2 w.2).2 (him v w)⟩
private lemma map_ofReal_fromBlocks_ADE {N} (B : Finset (PauliString N)) (i : Fin 4)
    (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ)
    (him : ∀ {j₁ j₂ : Fin 2} (v : hamParitySubbasis B i j₁) (w : hamParitySubbasis B i j₂),
      (ℓ (pauliMonomial (stringProdMonomial v.1 w.1))).im = 0) :
    (Matrix.fromBlocks ((signBlockA B i ℓ).map Complex.re) ((signBlockD B i ℓ).map Complex.re)
      ((signBlockD B i ℓ).map Complex.re)ᴴ ((signBlockE B i ℓ).map Complex.re)).map
      ((↑) : ℝ → ℂ) = Matrix.fromBlocks (signBlockA B i ℓ) (signBlockD B i ℓ)
        (signBlockD B i ℓ)ᴴ (signBlockE B i ℓ) := by
  obtain ⟨hA, _, _, hD, hE, _⟩ := signBlocks_ofReal_re B i ℓ him
  conv_rhs => rw [← hA, ← hD, ← hE]
  ext x y; rcases x with v | v <;> rcases y with w | w <;> simp [Matrix.conjTranspose_apply]
private lemma posSemidef_extract_ADE {α β : Type*} {A1 : Matrix α α ℝ} {D2 : Matrix α β ℝ}
    {E1 : Matrix β β ℝ} {C1 : Matrix α β ℝ} {B2 : Matrix α α ℝ} {F2 : Matrix β β ℝ}
    (h : (Matrix.fromBlocks (Matrix.fromBlocks A1 C1 C1ᵀ E1) (Matrix.fromBlocks B2 D2 (-D2ᵀ) F2)
      (-(Matrix.fromBlocks B2 D2 (-D2ᵀ) F2)) (Matrix.fromBlocks A1 C1 C1ᵀ E1)).PosSemidef) :
    (Matrix.fromBlocks A1 D2 D2ᴴ E1).PosSemidef := by
  let idx : α ⊕ β → (α ⊕ β) ⊕ (α ⊕ β) := Sum.elim (Sum.inl ∘ Sum.inl) (Sum.inr ∘ Sum.inr)
  convert h.submatrix idx; ext x y; rcases x with x | x <;> rcases y with y | y <;>
    simp [idx, Matrix.conjTranspose_eq_transpose_of_trivial]

/-- Lemma 4.3 (`lm1`) extraction of the real `(A, D; Dᴴ, E)` block PSD constraint from
`M_B^{(i)}(ℓ) ⪰ 0`. -/
theorem posSemidef_realBlock_of_signSubbasis {N} (B : Finset (PauliString N)) (i : Fin 4)
    {ℓ : PauliAlgebra N →ₗ[ℂ] ℂ} (hM : (basisMomentMatrix (signSubbasis B i) ℓ).PosSemidef) :
    (Matrix.fromBlocks ((signBlockA B i ℓ).map Complex.re) ((signBlockD B i ℓ).map Complex.re)
      ((signBlockD B i ℓ).map Complex.re)ᴴ ((signBlockE B i ℓ).map Complex.re)).PosSemidef := by
  have hsub := hM.submatrix (hamParitySubbasisEquiv B i)
  rw [submatrix_basisMomentMatrix_signSubbasis_eq_fromBlocks B i hM.isHermitian] at hsub
  let M1 := Matrix.fromBlocks ((signBlockA B i ℓ).map Complex.re)
    ((signBlockC B i ℓ).map Complex.re) ((signBlockC B i ℓ).map Complex.re)ᵀ
    ((signBlockE B i ℓ).map Complex.re)
  let M2 := Matrix.fromBlocks ((signBlockB B i ℓ).map Complex.re)
    ((signBlockD B i ℓ).map Complex.re) (-((signBlockD B i ℓ).map Complex.re)ᵀ)
    ((signBlockF B i ℓ).map Complex.re)
  have hM1 : M1.IsSymm := by rw [Matrix.IsSymm, Matrix.fromBlocks_transpose,
    Matrix.transpose_transpose, (isSymm_map_re (isSymm_signBlockA B i ℓ)).eq,
    (isSymm_map_re (isSymm_signBlockE B i ℓ)).eq]
  have hM2 : M2ᵀ = -M2 := by rw [Matrix.fromBlocks_transpose, Matrix.transpose_neg,
    Matrix.transpose_transpose, transpose_map_re_neg (transpose_signBlockB B i ℓ),
    transpose_map_re_neg (transpose_signBlockF B i ℓ), Matrix.fromBlocks_neg, neg_neg]
  obtain ⟨hA, hB, hC, hD, hE, hF⟩ := signBlocks_ofReal_re B i ℓ (im_zero_of_psd hM)
  rw [show Matrix.fromBlocks (signBlockA B i ℓ + Complex.I • signBlockB B i ℓ)
        (signBlockC B i ℓ + Complex.I • signBlockD B i ℓ)
        ((signBlockC B i ℓ)ᴴ - Complex.I • (signBlockD B i ℓ)ᴴ)
        (signBlockE B i ℓ + Complex.I • signBlockF B i ℓ) =
        M1.map ((↑) : ℝ → ℂ) + Complex.I • M2.map ((↑) : ℝ → ℂ) from by
      conv_lhs => rw [← hA, ← hB, ← hC, ← hD, ← hE, ← hF]
      ext x y; rcases x with x | x <;> rcases y with y | y <;>
        simp [M1, M2, Matrix.conjTranspose_apply, sub_eq_add_neg],
    posSemidef_add_I_smul_iff_fromBlocks_real hM1 hM2] at hsub
  exact posSemidef_extract_ADE hsub
theorem posSemidef_basisMomentMatrix_signSubbasis_hamSignSymmetrize {N}
    (B : Finset (PauliString N)) (i : Fin 4) {ℓ : PauliAlgebra N →ₗ[ℂ] ℂ}
    (hM : (basisMomentMatrix (signSubbasis B i) ℓ).PosSemidef) :
    (basisMomentMatrix (signSubbasis B i) (hamSignSymmetrize ℓ)).PosSemidef := by
  have hreal := posSemidef_realBlock_of_signSubbasis B i hM
  rw [← posSemidef_map_ofReal_iff, map_ofReal_fromBlocks_ADE B i ℓ (im_zero_of_psd hM),
    ← posSemidef_fromBlocks_I_smul_iff,
    ← submatrix_basisMomentMatrix_hamSignSymmetrize_eq_fromBlocks B i (im_zero_of_psd hM)] at hreal
  exact (Matrix.posSemidef_submatrix_equiv (hamParitySubbasisEquiv B i)).mp hreal
theorem posSemidef_basisMomentMatrix_hamSignSymmetrize {N} (B : Finset (PauliString N))
    {ℓ : PauliAlgebra N →ₗ[ℂ] ℂ} (hM : (basisMomentMatrix B ℓ).PosSemidef) :
    (basisMomentMatrix B (hamSignSymmetrize ℓ)).PosSemidef := by
  rw [posSemidef_basisMomentMatrix_iff_forall_signSubbasis B
    fun p hp ↦ hamSignSymmetrize_pauliMonomial_eq_zero_of_modelSignClass_ne ℓ hp]
  exact fun i ↦ posSemidef_basisMomentMatrix_signSubbasis_hamSignSymmetrize B i
    (basisMomentMatrix_signSubbasis_eq B i ℓ ▸
      (hM.submatrix Subtype.val).submatrix (signSubbasisEquiv B i))
theorem isBasisMomentFeasible_hamSignSymmetrize {N} {B : Finset (PauliString N)}
    {ℓ : PauliAlgebra N →ₗ[ℂ] ℂ} (hℓ : IsBasisMomentFeasible B ℓ) :
    IsBasisMomentFeasible B (hamSignSymmetrize ℓ) :=
  ⟨posSemidef_basisMomentMatrix_hamSignSymmetrize B hℓ.1, by rw [hamSignSymmetrize_one, hℓ.2]⟩

/-- **Proposition 4.5 (`prop2`):** `hamSignSymmetrize ℓ` preserves moment feasibility at every
order `d`. -/
theorem isMomentFeasible_hamSignSymmetrize {N d : ℕ} {ℓ : PauliAlgebra N →ₗ[ℂ] ℂ}
    (hℓ : IsMomentFeasible N d ℓ) : IsMomentFeasible N d (hamSignSymmetrize ℓ) := by
  have hℓ' := isMomentFeasible_iff.mp hℓ
  exact isMomentFeasible_iff.mpr ⟨(posSemidef_pauliMomentMatrix_iff_basisMomentMatrix ..).mpr
    (posSemidef_basisMomentMatrix_hamSignSymmetrize _
      ((posSemidef_pauliMomentMatrix_iff_basisMomentMatrix N d ℓ).mp hℓ'.1)), fun u ↦ by
    rw [star_pauliMonomial, hamSignSymmetrize_pauliMonomial]
    split_ifs <;> [simpa [star_pauliMonomial] using hℓ'.2.1 u; simp],
    by rw [hamSignSymmetrize_one, hℓ'.2.2]⟩

/-! ### 4. Conjugate Symmetry — Proposition 4.6 (`prop3`, §4.2.3) -/

/-- Conjugate symmetrization functional
`ℓ̃(M_p) = (1/2)(ℓ(M_p) + star (ℓ(M_p))) = ((ℓ(M_p)).re : ℂ)` (Proposition 4.6). -/
noncomputable def conjSymmetrize {N} (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ) : PauliAlgebra N →ₗ[ℂ] ℂ :=
  (pauliBasis N).constr ℂ fun p : PauliString N ↦
    (1 / 2 : ℂ) * (ℓ (pauliMonomial p) + star (ℓ (pauliMonomial p)))
theorem conjSymmetrize_def {N} (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ) : conjSymmetrize ℓ =
    (pauliBasis N).constr ℂ fun p : PauliString N ↦
      (1 / 2 : ℂ) * (ℓ (pauliMonomial p) + star (ℓ (pauliMonomial p))) := (rfl)
@[simp, grind =] theorem conjSymmetrize_pauliMonomial {N} (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ)
    (p : PauliString N) : conjSymmetrize ℓ (pauliMonomial p) = ((ℓ (pauliMonomial p)).re : ℂ) := by
  conv_lhs => rw [conjSymmetrize_def, ← pauliBasis_apply N p, Module.Basis.constr_basis]
  rw [Complex.star_def]; exact Complex.ext (by simp; ring) (by simp)
theorem conjSymmetrize_pauliMonomial_im {N} (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ)
    (p : PauliString N) : (conjSymmetrize ℓ (pauliMonomial p)).im = 0 := by simp
theorem basisMomentMatrix_conjSymmetrize {N} (B : Finset (PauliString N))
    (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ) : basisMomentMatrix B (conjSymmetrize ℓ) =
      (1 / 2 : ℂ) • (basisMomentMatrix B ℓ + (basisMomentMatrix B ℓ)ᴴ) := by
  ext v w; simp only [basisMomentMatrix_apply_eq_stringProd, conjSymmetrize_pauliMonomial,
    Matrix.smul_apply, Matrix.add_apply, Matrix.conjTranspose_apply, smul_eq_mul,
    (stringProd_swap v.1 w.1).1, (stringProd_swap v.1 w.1).2, star_mul, star_star]
  rw [show ((ℓ (pauliMonomial (stringProdMonomial v.1 w.1))).re : ℂ) = (1 / 2 : ℂ) *
    (ℓ (pauliMonomial (stringProdMonomial v.1 w.1)) + star (ℓ _)) from
    Complex.ext (by simp; ring) (by simp)]; ring
theorem posSemidef_basisMomentMatrix_conjSymmetrize {N} (B : Finset (PauliString N))
    {ℓ : PauliAlgebra N →ₗ[ℂ] ℂ} (hM : (basisMomentMatrix B ℓ).PosSemidef) :
    (basisMomentMatrix B (conjSymmetrize ℓ)).PosSemidef := by
  rw [basisMomentMatrix_conjSymmetrize, hM.isHermitian.eq, ← two_smul ℂ (basisMomentMatrix B ℓ),
    smul_smul, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul]; exact hM
theorem isBasisMomentFeasible_conjSymmetrize {N} {B : Finset (PauliString N)}
    {ℓ : PauliAlgebra N →ₗ[ℂ] ℂ} (hℓ : IsBasisMomentFeasible B ℓ) :
    IsBasisMomentFeasible B (conjSymmetrize ℓ) :=
  ⟨posSemidef_basisMomentMatrix_conjSymmetrize B hℓ.1, by
    rw [← pauliMonomial_none, conjSymmetrize_pauliMonomial, pauliMonomial_none, hℓ.2]; simp⟩

/-- **Proposition 4.6 (`prop3`):** `conjSymmetrize ℓ` preserves `IsMomentFeasible N d` assuming
only `(pauliMomentMatrix d ℓ).PosSemidef` and `ℓ 1 = 1`. -/
theorem isMomentFeasible_conjSymmetrize_of_posSemidef {N d : ℕ} {ℓ : PauliAlgebra N →ₗ[ℂ] ℂ}
    (hM : (pauliMomentMatrix d ℓ).PosSemidef) (h1 : ℓ 1 = 1) :
    IsMomentFeasible N d (conjSymmetrize ℓ) :=
  isMomentFeasible_iff.mpr ⟨(posSemidef_pauliMomentMatrix_iff_basisMomentMatrix ..).mpr
    (posSemidef_basisMomentMatrix_conjSymmetrize _
      ((posSemidef_pauliMomentMatrix_iff_basisMomentMatrix N d ℓ).mp hM)), fun u ↦ by
    rw [star_pauliMonomial, conjSymmetrize_pauliMonomial, Complex.star_def, Complex.conj_ofReal],
    by rw [← pauliMonomial_none, conjSymmetrize_pauliMonomial, pauliMonomial_none, h1]; simp⟩
theorem isMomentFeasible_conjSymmetrize {N d : ℕ} {ℓ : PauliAlgebra N →ₗ[ℂ] ℂ}
    (hℓ : IsMomentFeasible N d ℓ) : IsMomentFeasible N d (conjSymmetrize ℓ) :=
  let h := isMomentFeasible_iff.mp hℓ; isMomentFeasible_conjSymmetrize_of_posSemidef h.1 h.2.2
theorem conjSymmetrize_re_eq_of_isSelfAdjoint {N} (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ) {H : PauliAlgebra N}
    (hH : IsSelfAdjoint H) : (conjSymmetrize ℓ H).re = (ℓ H).re := by
  nth_rw 1 [eq_sum_pauliCoeff H]; nth_rw 2 [eq_sum_pauliCoeff H]
  simp only [map_sum, Complex.re_sum, map_smul, smul_eq_mul, conjSymmetrize_pauliMonomial]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [← isSelfAdjoint_pauliCoeff_ofReal hH p]; simp
theorem conjSymmetrize_eq_of_im_zero {N} {ℓ : PauliAlgebra N →ₗ[ℂ] ℂ} {H : PauliAlgebra N}
    (him : ∀ p : PauliString N, pauliCoeff p H ≠ 0 → (ℓ (pauliMonomial p)).im = 0) :
    conjSymmetrize ℓ H = ℓ H := by
  nth_rw 1 [eq_sum_pauliCoeff H]; nth_rw 2 [eq_sum_pauliCoeff H]; simp only [map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_; by_cases hc : pauliCoeff p H = 0; · simp [hc]
  have hre : ((ℓ (pauliMonomial p)).re : ℂ) = ℓ (pauliMonomial p) :=
    Complex.ext rfl (him p hc).symm
  simp [hre]
theorem conjSymmetrize_eq_of_isMomentFeasible {N d : ℕ} {ℓ : PauliAlgebra N →ₗ[ℂ] ℂ}
    (hℓ : IsMomentFeasible N d ℓ) {H : PauliAlgebra N} (hdeg : pauliDeg H ≤ 2 * d) :
    conjSymmetrize ℓ H = ℓ H :=
  conjSymmetrize_eq_of_im_zero fun p hp ↦ by
    have hs := (isMomentFeasible_iff.mp hℓ).2.1 ⟨p, pauliDeg_le_iff.mp hdeg p hp⟩
    rw [star_pauliMonomial, Complex.star_def] at hs; exact Complex.conj_eq_iff_im.mp hs.symm
theorem conjSymmetrize_heisenberg1D {L d : ℕ} [NeZero L] (hd : 1 ≤ d)
    {ℓ : PauliAlgebra L →ₗ[ℂ] ℂ} (hℓ : IsMomentFeasible L d ℓ) :
    conjSymmetrize ℓ (heisenberg1D L) = ℓ (heisenberg1D L) :=
  conjSymmetrize_eq_of_isMomentFeasible hℓ ((pauliDeg_heisenberg1D_le L).trans (by omega))
theorem conjSymmetrize_heisenbergJ1J2_1D {L d : ℕ} [NeZero L] (hd : 1 ≤ d) (J₂ : ℝ)
    {ℓ : PauliAlgebra L →ₗ[ℂ] ℂ} (hℓ : IsMomentFeasible L d ℓ) :
    conjSymmetrize ℓ (heisenbergJ1J2_1D L J₂) = ℓ (heisenbergJ1J2_1D L J₂) :=
  conjSymmetrize_eq_of_isMomentFeasible hℓ ((pauliDeg_heisenbergJ1J2_1D_le L J₂).trans (by omega))
theorem conjSymmetrize_heisenberg2D {L d : ℕ} [NeZero L] (hd : 1 ≤ d)
    {ℓ : PauliAlgebra (L * L) →ₗ[ℂ] ℂ} (hℓ : IsMomentFeasible (L * L) d ℓ) :
    conjSymmetrize ℓ (heisenberg2D L) = ℓ (heisenberg2D L) :=
  conjSymmetrize_eq_of_isMomentFeasible hℓ ((pauliDeg_heisenberg2D_le L).trans (by omega))
theorem conjSymmetrize_heisenbergJ1J2_2D {L d : ℕ} [NeZero L] (hd : 1 ≤ d) (J₂ : ℝ)
    {ℓ : PauliAlgebra (L * L) →ₗ[ℂ] ℂ} (hℓ : IsMomentFeasible (L * L) d ℓ) :
    conjSymmetrize ℓ (heisenbergJ1J2_2D L J₂) = ℓ (heisenbergJ1J2_2D L J₂) :=
  conjSymmetrize_eq_of_isMomentFeasible hℓ ((pauliDeg_heisenbergJ1J2_2D_le L J₂).trans (by omega))

/-- Real symmetric PSD constraint (4.25) on `B^{(i,0)} ⊕ B^{(i,1)}` for `conjSymmetrize ℓ`. -/
theorem posSemidef_realBlock_conjSymmetrize {N} (B : Finset (PauliString N)) (i : Fin 4)
    {ℓ : PauliAlgebra N →ₗ[ℂ] ℂ} (hM : (basisMomentMatrix (signSubbasis B i) ℓ).PosSemidef) :
    (Matrix.fromBlocks ((signBlockA B i (conjSymmetrize ℓ)).map Complex.re)
      ((signBlockD B i (conjSymmetrize ℓ)).map Complex.re)
      ((signBlockD B i (conjSymmetrize ℓ)).map Complex.re)ᴴ
      ((signBlockE B i (conjSymmetrize ℓ)).map Complex.re)).PosSemidef :=
  posSemidef_realBlock_of_signSubbasis B i (posSemidef_basisMomentMatrix_conjSymmetrize _ hM)

/-! ### 5. Combined Sign + Conjugate Reduction Theorem -/

/-- Combined sign- and conjugate-symmetry reduced feasibility predicate on a basis `B`
(Propositions 4.1, 4.5, and 4.6, eq. (4.25)). -/
def IsSignConjReduced {N} (B : Finset (PauliString N)) (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ) : Prop :=
  (∀ p, modelSignClass p ≠ 0 → ℓ (pauliMonomial p) = 0) ∧
    (∀ p, hamSignSig p ≠ (1, 1, 1) → ℓ (pauliMonomial p) = 0) ∧
    (∀ p, (ℓ (pauliMonomial p)).im = 0) ∧
    (∀ i : Fin 4, (Matrix.fromBlocks ((signBlockA B i ℓ).map Complex.re)
      ((signBlockD B i ℓ).map Complex.re) ((signBlockD B i ℓ).map Complex.re)ᴴ
      ((signBlockE B i ℓ).map Complex.re)).PosSemidef) ∧ ℓ 1 = 1
theorem isSignConjReduced_def {N} (B : Finset (PauliString N)) (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ) :
    IsSignConjReduced B ℓ = ((∀ p, modelSignClass p ≠ 0 → ℓ (pauliMonomial p) = 0) ∧
      (∀ p, hamSignSig p ≠ (1, 1, 1) → ℓ (pauliMonomial p) = 0) ∧
      (∀ p, (ℓ (pauliMonomial p)).im = 0) ∧
      (∀ i : Fin 4, (Matrix.fromBlocks ((signBlockA B i ℓ).map Complex.re)
        ((signBlockD B i ℓ).map Complex.re) ((signBlockD B i ℓ).map Complex.re)ᴴ
        ((signBlockE B i ℓ).map Complex.re)).PosSemidef) ∧ ℓ 1 = 1) := (rfl)
@[simp, grind =] theorem isSignConjReduced_iff {N} {B : Finset (PauliString N)}
    {ℓ : PauliAlgebra N →ₗ[ℂ] ℂ} : IsSignConjReduced B ℓ ↔
      (∀ p, modelSignClass p ≠ 0 → ℓ (pauliMonomial p) = 0) ∧
      (∀ p, hamSignSig p ≠ (1, 1, 1) → ℓ (pauliMonomial p) = 0) ∧
      (∀ p, (ℓ (pauliMonomial p)).im = 0) ∧
      (∀ i : Fin 4, (Matrix.fromBlocks ((signBlockA B i ℓ).map Complex.re)
        ((signBlockD B i ℓ).map Complex.re) ((signBlockD B i ℓ).map Complex.re)ᴴ
        ((signBlockE B i ℓ).map Complex.re)).PosSemidef) ∧ ℓ 1 = 1 := Iff.rfl
private lemma isBasisMomentFeasible_of_isSignConjReduced {N} {B : Finset (PauliString N)}
    {ℓ : PauliAlgebra N →ₗ[ℂ] ℂ} (hred : IsSignConjReduced B ℓ) : IsBasisMomentFeasible B ℓ := by
  rcases hred with ⟨hxi, heta, him, hblk, h1⟩; refine ⟨?_, h1⟩
  rw [posSemidef_basisMomentMatrix_iff_forall_signSubbasis B hxi]; intro i
  have hreal := (posSemidef_map_ofReal_iff _).mpr (hblk i)
  rw [map_ofReal_fromBlocks_ADE B i ℓ (fun _ _ ↦ him _), ← posSemidef_fromBlocks_I_smul_iff,
    ← submatrix_basisMomentMatrix_of_eta_zero B i ℓ (fun v w he ↦ heta _ (by
      rw [ne_eq, (hamSignSig_stringProdMonomial_of_same_class
        (modelSignClass_eq_of_hamParity v w)).1]; exact he)) (fun _ _ ↦ him _)] at hreal
  exact (Matrix.posSemidef_submatrix_equiv (hamParitySubbasisEquiv B i)).mp hreal
private lemma isMomentFeasible_of_isSignConjReduced {N d : ℕ} {ℓ : PauliAlgebra N →ₗ[ℂ] ℂ}
    (hred : IsSignConjReduced (boundedPauliFinset N d) ℓ) : IsMomentFeasible N d ℓ :=
  isMomentFeasible_iff.mpr ⟨(posSemidef_pauliMomentMatrix_iff_basisMomentMatrix N d ℓ).mpr
    (isBasisMomentFeasible_of_isSignConjReduced hred).1, fun u ↦ by
      rw [star_pauliMonomial, Complex.star_def, Complex.conj_eq_iff_im.mpr (hred.2.2.1 u.1)],
    hred.2.2.2.2⟩
private lemma signConjSymmetrize_reduced {N} (B : Finset (PauliString N))
    {ℓ : PauliAlgebra N →ₗ[ℂ] ℂ} (hℓ : IsBasisMomentFeasible B ℓ) :
    IsSignConjReduced B (conjSymmetrize (hamSignSymmetrize (modelSignSymmetrize ℓ))) := by
  let ℓ₁ := modelSignSymmetrize ℓ; let ℓ₂ := hamSignSymmetrize ℓ₁
  have hℓ₂ := isBasisMomentFeasible_hamSignSymmetrize (isBasisMomentFeasible_modelSignSymmetrize hℓ)
  refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_, fun p ↦ conjSymmetrize_pauliMonomial_im ℓ₂ p,
    fun i ↦ posSemidef_realBlock_conjSymmetrize B i (basisMomentMatrix_signSubbasis_eq B i ℓ₂ ▸
      (hℓ₂.1.submatrix Subtype.val).submatrix (signSubbasisEquiv B i)),
    (isBasisMomentFeasible_conjSymmetrize hℓ₂).2⟩
  · rw [conjSymmetrize_pauliMonomial,
      hamSignSymmetrize_pauliMonomial_eq_zero_of_modelSignClass_ne ℓ₁ hp]; simp
  · rw [conjSymmetrize_pauliMonomial, hamSignSymmetrize_pauliMonomial,
      ite_eq_right_iff.mpr fun h ↦ absurd h hp]; simp

/-- **Combined Sign + Conjugate Reduction (general basis):** for any self-adjoint `H` invariant
under model and Hamiltonian sign flips, `basisMomentLowerBound H B` equals the infimum over
sign- and conjugate-reduced functionals `IsSignConjReduced B ℓ`. -/
theorem basisMomentLowerBound_eq_signConjReduced {N} (B : Finset (PauliString N))
    {H : PauliAlgebra N} (hH_sa : IsSelfAdjoint H) (hxy : signFlipXY N H = H)
    (hyz : signFlipYZ N H = H) (hzx : signFlipZX N H = H)
    (ht : ∀ a : PauliAxis, hamSignFlip a H = H) :
    basisMomentLowerBound H B = sInf { r : ℝ | ∃ ℓ : PauliAlgebra N →ₗ[ℂ] ℂ,
      IsSignConjReduced B ℓ ∧ (ℓ H).re = r } := by
  rw [basisMomentLowerBound_def]; congr 1; ext r; constructor
  · rintro ⟨ℓ, hℓ, rfl⟩; exact ⟨_, signConjSymmetrize_reduced B hℓ, by
      rw [conjSymmetrize_re_eq_of_isSelfAdjoint _ hH_sa, hamSignSymmetrize_eq_of_fixed _ ht,
        modelSignSymmetrize_eq_of_fixed _ hxy hyz hzx]⟩
  · rintro ⟨ℓ, hred, rfl⟩; exact ⟨ℓ, isBasisMomentFeasible_of_isSignConjReduced hred, rfl⟩

/-- **Combined Sign + Conjugate Reduction (`momentLowerBound`):** for any self-adjoint `H`
invariant under model and Hamiltonian sign flips, `momentLowerBound H d` equals the infimum
over `IsSignConjReduced (boundedPauliFinset N d) ℓ`. -/
theorem momentLowerBound_eq_signConjReduced {N} (d : ℕ) {H : PauliAlgebra N}
    (hH_sa : IsSelfAdjoint H) (hxy : signFlipXY N H = H) (hyz : signFlipYZ N H = H)
    (hzx : signFlipZX N H = H) (ht : ∀ a : PauliAxis, hamSignFlip a H = H) :
    momentLowerBound H d = sInf { r : ℝ | ∃ ℓ : PauliAlgebra N →ₗ[ℂ] ℂ,
      IsSignConjReduced (boundedPauliFinset N d) ℓ ∧ (ℓ H).re = r } := by
  rw [momentLowerBound_def]; congr 1; ext r; constructor
  · rintro ⟨ℓ, hℓ, rfl⟩; have hℓ' := isMomentFeasible_iff.mp hℓ
    exact ⟨_, signConjSymmetrize_reduced (boundedPauliFinset N d)
      ⟨(posSemidef_pauliMomentMatrix_iff_basisMomentMatrix N d ℓ).mp hℓ'.1, hℓ'.2.2⟩, by
      rw [conjSymmetrize_re_eq_of_isSelfAdjoint _ hH_sa, hamSignSymmetrize_eq_of_fixed _ ht,
        modelSignSymmetrize_eq_of_fixed _ hxy hyz hzx]⟩
  · rintro ⟨ℓ, hred, rfl⟩; exact ⟨ℓ, isMomentFeasible_of_isSignConjReduced hred, rfl⟩

theorem momentLowerBound_heisenberg1D_eq_signConjReduced (L d : ℕ) [NeZero L] :
    momentLowerBound (heisenberg1D L) d = sInf { r : ℝ | ∃ ℓ : PauliAlgebra L →ₗ[ℂ] ℂ,
      IsSignConjReduced (boundedPauliFinset L d) ℓ ∧ (ℓ (heisenberg1D L)).re = r } :=
  momentLowerBound_eq_signConjReduced d (isSelfAdjoint_heisenberg1D L) (signFlipXY_heisenberg1D L)
    (signFlipYZ_heisenberg1D L) (signFlipZX_heisenberg1D L) (fun a ↦ hamSignFlip_heisenberg1D a L)
theorem momentLowerBound_heisenbergJ1J2_1D_eq_signConjReduced (L d : ℕ) [NeZero L] (J₂ : ℝ) :
    momentLowerBound (heisenbergJ1J2_1D L J₂) d = sInf { r : ℝ | ∃ ℓ : PauliAlgebra L →ₗ[ℂ] ℂ,
      IsSignConjReduced (boundedPauliFinset L d) ℓ ∧ (ℓ (heisenbergJ1J2_1D L J₂)).re = r } :=
  momentLowerBound_eq_signConjReduced d (isSelfAdjoint_heisenbergJ1J2_1D L J₂)
    (signFlipXY_heisenbergJ1J2_1D L J₂) (signFlipYZ_heisenbergJ1J2_1D L J₂)
    (signFlipZX_heisenbergJ1J2_1D L J₂) (fun a ↦ hamSignFlip_heisenbergJ1J2_1D a L J₂)
theorem momentLowerBound_heisenberg2D_eq_signConjReduced (L d : ℕ) [NeZero L] :
    momentLowerBound (heisenberg2D L) d = sInf { r : ℝ | ∃ ℓ : PauliAlgebra (L * L) →ₗ[ℂ] ℂ,
      IsSignConjReduced (boundedPauliFinset (L * L) d) ℓ ∧ (ℓ (heisenberg2D L)).re = r } :=
  momentLowerBound_eq_signConjReduced d (isSelfAdjoint_heisenberg2D L) (signFlipXY_heisenberg2D L)
    (signFlipYZ_heisenberg2D L) (signFlipZX_heisenberg2D L) (fun a ↦ hamSignFlip_heisenberg2D a L)
theorem momentLowerBound_heisenbergJ1J2_2D_eq_signConjReduced (L d : ℕ) [NeZero L] (J₂ : ℝ) :
    momentLowerBound (heisenbergJ1J2_2D L J₂) d = sInf { r : ℝ |
      ∃ ℓ : PauliAlgebra (L * L) →ₗ[ℂ] ℂ, IsSignConjReduced (boundedPauliFinset (L * L) d) ℓ ∧
        (ℓ (heisenbergJ1J2_2D L J₂)).re = r } :=
  momentLowerBound_eq_signConjReduced d (isSelfAdjoint_heisenbergJ1J2_2D L J₂)
    (signFlipXY_heisenbergJ1J2_2D L J₂) (signFlipYZ_heisenbergJ1J2_2D L J₂)
    (signFlipZX_heisenbergJ1J2_2D L J₂) (fun a ↦ hamSignFlip_heisenbergJ1J2_2D a L J₂)
theorem sparseMomentLowerBound_1D_eq_signConjReduced (L d r : ℕ) [NeZero L] :
    basisMomentLowerBound (heisenberg1D L) (sparseBasis1D L d r) = sInf { v : ℝ |
      ∃ ℓ : PauliAlgebra L →ₗ[ℂ] ℂ, IsSignConjReduced (sparseBasis1D L d r) ℓ ∧
        (ℓ (heisenberg1D L)).re = v } :=
  basisMomentLowerBound_eq_signConjReduced (sparseBasis1D L d r) (isSelfAdjoint_heisenberg1D L)
    (signFlipXY_heisenberg1D L) (signFlipYZ_heisenberg1D L) (signFlipZX_heisenberg1D L)
    (fun a ↦ hamSignFlip_heisenberg1D a L)
theorem sparseMomentLowerBound_2D_eq_signConjReduced (L d : ℕ) [NeZero L] :
    basisMomentLowerBound (heisenberg2D L) (sparseBasis2D L d) = sInf { v : ℝ |
      ∃ ℓ : PauliAlgebra (L * L) →ₗ[ℂ] ℂ, IsSignConjReduced (sparseBasis2D L d) ℓ ∧
        (ℓ (heisenberg2D L)).re = v } :=
  basisMomentLowerBound_eq_signConjReduced (sparseBasis2D L d) (isSelfAdjoint_heisenberg2D L)
    (signFlipXY_heisenberg2D L) (signFlipYZ_heisenberg2D L) (signFlipZX_heisenberg2D L)
    (fun a ↦ hamSignFlip_heisenberg2D a L)

/-- Non-vacuity witness: the maximally mixed tracial state `pauliTraceState N` satisfies
`IsSignConjReduced B` for any finite basis `B`. -/
theorem isSignConjReduced_pauliTraceState {N} (B : Finset (PauliString N)) :
    IsSignConjReduced B (pauliTraceState N) := by
  have hM : (basisMomentMatrix B (pauliTraceState N)).PosSemidef := by
    convert (isMomentFeasible_iff.mp
      (isMomentFeasible_of_isState (d := N) (isState_pauliTraceState N))).1.submatrix
      (fun v : B ↦ ⟨v.1, pauliStringDeg_le v.1⟩)
    ext v w; simp [basisMomentMatrix_apply, pauliMomentMatrix_apply]
  refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_, fun p ↦ ?_, fun i ↦
      posSemidef_realBlock_of_signSubbasis B i (basisMomentMatrix_signSubbasis_eq B i _ ▸
        (hM.submatrix Subtype.val).submatrix (signSubbasisEquiv B i)),
    (isState_pauliTraceState N).map_one⟩ <;>
    rw [pauliTraceState_eq_pauliCoeff_none, pauliCoeff_pauliMonomial]
  · rw [ite_eq_right_iff]; rintro rfl; simp [modelSignClass_def, stringSign_def] at hp
  · rw [ite_eq_right_iff]; rintro rfl; simp [hamSignSig_def, axisCount_def] at hp
  · split_ifs <;> simp

end Papers.arxiv_2604_01555
