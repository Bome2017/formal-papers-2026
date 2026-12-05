module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong Jiao, Sijie Luo, and Lian Wu,
   "The Sharp Scale Inequality for the Schatten Trace Class", arXiv:2610.21445,
   https://arxiv.org/abs/2610.21445. Original paper copyright (c) 2026 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SchattenDuhamel
public import PaperLib.Analysis.Matrix.SpectralPseudoinverse
public import Mathlib.Basic.Real.Sign

/-!
# Matrix Analysis Preliminaries and Hermitian Dilation

Matrix analysis preliminaries for the sharp scale inequality in the Schatten trace class `S₁`:
the Hermitian matrix sign (`Matrix.matSign`), the Hermitian part (`Matrix.hermitianPart`) and its
`S₁` bound, positive-semidefinite pseudoinverse and range-projector identities, the Loewner-order
support implication, Schatten `1`- and `2`-norm Hölder bridge lemmas, the Hermitian dilation
`Matrix.matHermitianDilation` with its `S₁`-isometry, and `Fin 2` non-vacuity witnesses.

## Main declarations

- **Matrix sign and polar decomposition**: `Matrix.matSign`, `Matrix.matSign_def`,
  `Matrix.isHermitian_matSign`, `Matrix.matSign_neg`, `Matrix.commute_matSign_abs`,
  `Matrix.matSign_mul_abs`, `Matrix.abs_mul_matSign`,
  `Matrix.cfc_sqrt_abs_mul_matSign_mul_cfc_sqrt_abs`, `Matrix.l2_opNorm_matSign_le_one`.
- **Hermitian part**: `Matrix.hermitianPart`, `Matrix.hermitianPart_def`,
  `Matrix.isHermitian_hermitianPart`, `Matrix.hermitianPart_add`, `Matrix.hermitianPart_sub`,
  `Matrix.hermitianPart_neg`, `Matrix.hermitianPart_smul`, `Matrix.hermitianPart_conjTranspose`,
  `Matrix.hermitianPart_eq_of_isHermitian`, `Matrix.schattenNorm_one_hermitianPart_le`.
- **Pseudoinverse and range projector identities**:
  `Matrix.PosSemidef.hermitianPseudoInverse_mul_self`,
  `Matrix.PosSemidef.self_mul_hermitianPseudoInverse`,
  `Matrix.PosSemidef.cfc_sqrt_hermitianPseudoInverse_sq`,
  `Matrix.PosSemidef.cfc_sqrt_hermitianPseudoInverse_mul_self_mul`,
  `Matrix.PosSemidef.hermitianRangeProj_le_one`,
  `Matrix.PosSemidef.one_sub_hermitianRangeProj_posSemidef`,
  `Matrix.PosSemidef.mul_one_sub_hermitianRangeProj`.
- **Support implication**: `Matrix.PosSemidef.mulVec_eq_zero_of_le`,
  `Matrix.eq_mul_hermitianRangeProj_of_abs_le`, `Matrix.hermitianRangeProj_mul_eq_of_abs_le`.
- **Schatten norm bridges**: `Matrix.schattenNorm_one_mul_le_two`,
  `Matrix.schattenNorm_two_cfc_sqrt_abs_sq`, `Matrix.schattenNorm_two_cfc_sqrt_abs`,
  `Matrix.schattenNorm_one_neg`, `Matrix.schattenNorm_one_sub_comm`.
- **Hermitian dilation**: `Matrix.matHermitianDilation`, `Matrix.matHermitianDilation_def`,
  `Matrix.isHermitian_matHermitianDilation`, `Matrix.matHermitianDilation_zero`,
  `Matrix.matHermitianDilation_neg`, `Matrix.matHermitianDilation_add`,
  `Matrix.matHermitianDilation_sub`, `Matrix.matHermitianDilation_smul`,
  `Matrix.schattenNorm_one_matHermitianDilation`.
- **`Fin 2` non-vacuity witnesses**: `Matrix.exists_noncommuting_support_fin_two`,
  `Matrix.exists_singular_support_fin_two`,
  `Matrix.exists_noncommuting_matHermitianDilation_fin_two`.

## Source correspondence

Corresponds to `Schatten-class-geometry-JLW.tex`, Section 2 and Step II of Section 6 (Hermitian
dilation `\widetilde{A}`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2610_21445

open Matrix
open scoped ComplexOrder MatrixOrder

/-! ### Private Functional-Calculus Helpers -/

section Helpers

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma cfc_abs_eq_cfc_of_isHermitian {S : Matrix n n ℂ} (hS : S.IsHermitian) :
    CFC.abs S = cfc (abs : ℝ → ℝ) S := by
  have hsq : (Sᴴ * S).PosSemidef := posSemidef_conjTranspose_mul_self S
  have hSS : Sᴴ * S = cfc (fun t : ℝ ↦ t ^ 2) S := by
    rw [hS.eq, ← sq, cfc_pow_id S 2 hS.isSelfAdjoint]
  rw [CFC.abs, star_eq_conjTranspose, CFC.sqrt_eq_real_sqrt _ hsq.nonneg, cfcₙ_eq_cfc, hSS,
    ← cfc_comp Real.sqrt (fun t : ℝ ↦ t ^ 2) S]
  exact cfc_congr fun t _ ↦ Real.sqrt_sq_eq_abs t

private lemma schattenNorm_one_eq_re_trace_abs (A : Matrix n n ℂ) :
    schattenNorm 1 A = RCLike.re (CFC.abs A).trace := by
  rw [schattenNorm_eq_re_trace_rpow 1 A, CFC.rpow_one (CFC.abs A) (CFC.abs_nonneg A),
    div_one, Real.rpow_one]

end Helpers

/-! ### Matrix Sign and Polar Decomposition -/

section MatSign

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The Hermitian matrix sign `sgn(S) = cfc Real.sign S`. For non-Hermitian `S`, the continuous
functional calculus returns `0`. -/
def matSign (S : Matrix n n ℂ) : Matrix n n ℂ := cfc Real.sign S

/-- Definitional expansion of `matSign`. -/
theorem matSign_def (S : Matrix n n ℂ) : matSign S = cfc Real.sign S := rfl

/-- `matSign S` is always Hermitian. -/
theorem isHermitian_matSign (S : Matrix n n ℂ) : (matSign S).IsHermitian := by
  rw [matSign_def]
  exact IsSelfAdjoint.isHermitian IsSelfAdjoint.cfc

/-- Negation equivariance of `matSign` on Hermitian matrices:
`matSign (-S) = -matSign S`. -/
theorem matSign_neg {S : Matrix n n ℂ} (hS : S.IsHermitian) : matSign (-S) = -matSign S := by
  rw [matSign_def, matSign_def, ← cfc_comp_neg (f := Real.sign) (a := S)
    ((S.finite_real_spectrum.image _).continuousOn _) hS.isSelfAdjoint, ← cfc_neg Real.sign S]
  exact cfc_congr fun x _ ↦ Real.sign_neg

/-- Every matrix commutes with its `matSign` and `CFC.abs` pair:
`Commute (matSign S) (CFC.abs S)`. -/
theorem commute_matSign_abs (S : Matrix n n ℂ) : Commute (matSign S) (CFC.abs S) := by
  by_cases hS : S.IsHermitian
  · rw [matSign_def, cfc_abs_eq_cfc_of_isHermitian hS]
    exact cfc_commute_cfc Real.sign abs S
  · have hS' : ¬ IsSelfAdjoint S := by rwa [← isHermitian_iff_isSelfAdjoint]
    rw [matSign_def, cfc_apply_of_not_predicate S hS']
    exact Commute.zero_left _

/-- Left polar factorization for Hermitian matrices: `matSign S * CFC.abs S = S`. -/
theorem matSign_mul_abs {S : Matrix n n ℂ} (hS : S.IsHermitian) : matSign S * CFC.abs S = S := by
  rw [matSign_def, cfc_abs_eq_cfc_of_isHermitian hS,
    ← cfc_mul Real.sign abs S (S.finite_real_spectrum.continuousOn _)
      (S.finite_real_spectrum.continuousOn _)]
  calc cfc (fun t : ℝ ↦ Real.sign t * |t|) S
      = cfc (fun t : ℝ ↦ t) S := cfc_congr fun t _ ↦ by
        rcases lt_trichotomy t 0 with ht | rfl | ht
        · rw [Real.sign_of_neg ht, abs_of_neg ht]; ring
        · simp
        · rw [Real.sign_of_pos ht, abs_of_pos ht, one_mul]
    _ = S := cfc_id' ℝ S hS.isSelfAdjoint

/-- Right polar factorization for Hermitian matrices: `CFC.abs S * matSign S = S`. -/
theorem abs_mul_matSign {S : Matrix n n ℂ} (hS : S.IsHermitian) : CFC.abs S * matSign S = S := by
  rw [← (commute_matSign_abs S).eq, matSign_mul_abs hS]

/-- Symmetric square-root polar factorization for Hermitian matrices:
`CFC.sqrt (CFC.abs S) * matSign S * CFC.sqrt (CFC.abs S) = S`. -/
theorem cfc_sqrt_abs_mul_matSign_mul_cfc_sqrt_abs {S : Matrix n n ℂ} (hS : S.IsHermitian) :
    CFC.sqrt (CFC.abs S) * matSign S * CFC.sqrt (CFC.abs S) = S := by
  have hsqrt : CFC.sqrt (CFC.abs S) = cfc (fun t : ℝ ↦ Real.sqrt |t|) S := by
    rw [cfc_sqrt_eq_cfc_real_sqrt (posSemidef_abs S), cfc_abs_eq_cfc_of_isHermitian hS,
      ← cfc_comp' Real.sqrt abs S]
  have hcomm : Commute (CFC.sqrt (CFC.abs S)) (matSign S) := by
    rw [hsqrt, matSign_def]
    exact cfc_commute_cfc (fun t : ℝ ↦ Real.sqrt |t|) Real.sign S
  rw [hcomm.eq, Matrix.mul_assoc, CFC.sqrt_mul_sqrt_self (CFC.abs S) (CFC.abs_nonneg S),
    matSign_mul_abs hS]

section L2OpNorm

open scoped Matrix.Norms.L2Operator

/-- The Euclidean operator norm of `matSign S` is at most `1`. -/
theorem l2_opNorm_matSign_le_one (S : Matrix n n ℂ) : ‖matSign S‖ ≤ 1 := by
  by_cases hS : S.IsHermitian
  · let := Matrix.l2OpNormedAlgebraReal (n := n) (𝕜 := ℂ)
    rw [matSign_def]
    refine norm_cfc_le zero_le_one fun t _ ↦ ?_
    rw [Real.norm_eq_abs]
    rcases Real.sign_apply_eq t with h | h | h <;> simp [h]
  · have hS' : ¬ IsSelfAdjoint S := by rwa [← isHermitian_iff_isSelfAdjoint]
    rw [matSign_def, cfc_apply_of_not_predicate S hS', norm_zero]
    exact zero_le_one

end L2OpNorm

end MatSign

/-! ### Hermitian Part -/

section HermitianPart

variable {n : Type*}

/-- The Hermitian part `(1 / 2 : ℂ) • (T + Tᴴ)` of a complex square matrix `T`. -/
def hermitianPart (T : Matrix n n ℂ) : Matrix n n ℂ := (1 / 2 : ℂ) • (T + Tᴴ)

/-- Definitional expansion of `hermitianPart`. -/
theorem hermitianPart_def (T : Matrix n n ℂ) :
    hermitianPart T = (1 / 2 : ℂ) • (T + Tᴴ) := rfl

/-- `hermitianPart T` is always Hermitian. -/
theorem isHermitian_hermitianPart (T : Matrix n n ℂ) : (hermitianPart T).IsHermitian := by
  ext i j
  apply Complex.ext <;> simp [hermitianPart_def] <;> ring

/-- Additivity of `hermitianPart`. -/
@[simp]
theorem hermitianPart_add (T₁ T₂ : Matrix n n ℂ) :
    hermitianPart (T₁ + T₂) = hermitianPart T₁ + hermitianPart T₂ := by
  ext i j
  simp [hermitianPart_def]
  ring

/-- Subtractivity of `hermitianPart`. -/
@[simp]
theorem hermitianPart_sub (T₁ T₂ : Matrix n n ℂ) :
    hermitianPart (T₁ - T₂) = hermitianPart T₁ - hermitianPart T₂ := by
  ext i j
  simp [hermitianPart_def]
  ring

/-- Negation equivariance of `hermitianPart`. -/
@[simp]
theorem hermitianPart_neg (T : Matrix n n ℂ) :
    hermitianPart (-T) = -hermitianPart T := by
  ext i j
  simp [hermitianPart_def]
  ring

/-- Real scalar homogeneity of `hermitianPart`. -/
@[simp]
theorem hermitianPart_smul (r : ℝ) (T : Matrix n n ℂ) :
    hermitianPart (r • T) = r • hermitianPart T := by
  ext i j
  simp [hermitianPart_def, Complex.real_smul]
  ring

/-- Conjugate-transpose invariance of `hermitianPart`. -/
@[simp]
theorem hermitianPart_conjTranspose (T : Matrix n n ℂ) :
    hermitianPart Tᴴ = hermitianPart T := by
  ext i j
  simp [hermitianPart_def, add_comm]

/-- A Hermitian matrix equals its own `hermitianPart`. -/
@[simp]
theorem hermitianPart_eq_of_isHermitian {T : Matrix n n ℂ} (hT : T.IsHermitian) :
    hermitianPart T = T := by
  ext i j
  simp [hermitianPart_def, hT.apply i j]
  ring

/-- Trace-norm bound for the Hermitian part: `‖hermitianPart T‖₁ ≤ ‖T‖₁`. -/
theorem schattenNorm_one_hermitianPart_le [Fintype n] [DecidableEq n] (T : Matrix n n ℂ) :
    schattenNorm 1 (hermitianPart T) ≤ schattenNorm 1 T := by
  rw [hermitianPart_def, schattenNorm_smul zero_lt_one]
  have h12 : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
  rw [h12]
  have hadd := schattenNorm_add_le (le_refl (1 : ℝ)) T Tᴴ
  rw [schattenNorm_conjTranspose zero_lt_one] at hadd
  linarith

end HermitianPart

/-! ### Positive-Semidefinite Pseudoinverse and Range Projector Identities -/

section PseudoInversePosSemidef

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Left pseudoinverse identity for positive-semidefinite matrices:
`D.hermitianPseudoInverse * D = D.hermitianRangeProj`. -/
theorem PosSemidef.hermitianPseudoInverse_mul_self {D : Matrix n n ℂ} (hD : D.PosSemidef) :
    D.hermitianPseudoInverse * D = D.hermitianRangeProj := by
  rw [hermitianPseudoInverse_def, hD.isHermitian.cfc_mul,
    hermitianRangeProj_eq_cfc_indicator hD.isHermitian]
  refine cfc_congr fun x _ ↦ ?_
  by_cases hx : x = 0 <;> simp [hx]

/-- Right pseudoinverse identity for positive-semidefinite matrices:
`D * D.hermitianPseudoInverse = D.hermitianRangeProj`. -/
theorem PosSemidef.self_mul_hermitianPseudoInverse {D : Matrix n n ℂ} (hD : D.PosSemidef) :
    D * D.hermitianPseudoInverse = D.hermitianRangeProj := by
  rw [hermitianPseudoInverse_def, hD.isHermitian.mul_cfc,
    hermitianRangeProj_eq_cfc_indicator hD.isHermitian]
  refine cfc_congr fun x _ ↦ ?_
  by_cases hx : x = 0 <;> simp [hx]

/-- Square-root factorization of the pseudoinverse:
`CFC.sqrt D⁺ * CFC.sqrt D⁺ = D⁺`. -/
theorem PosSemidef.cfc_sqrt_hermitianPseudoInverse_sq {D : Matrix n n ℂ} (hD : D.PosSemidef) :
    CFC.sqrt D.hermitianPseudoInverse * CFC.sqrt D.hermitianPseudoInverse =
      D.hermitianPseudoInverse :=
  CFC.sqrt_mul_sqrt_self D.hermitianPseudoInverse (posSemidef_hermitianPseudoInverse hD).nonneg

/-- Congruence of a positive-semidefinite matrix by `CFC.sqrt D⁺` yields `D.hermitianRangeProj`:
`CFC.sqrt D⁺ * D * CFC.sqrt D⁺ = D.hermitianRangeProj`. -/
theorem PosSemidef.cfc_sqrt_hermitianPseudoInverse_mul_self_mul {D : Matrix n n ℂ}
    (hD : D.PosSemidef) :
    CFC.sqrt D.hermitianPseudoInverse * D * CFC.sqrt D.hermitianPseudoInverse =
      D.hermitianRangeProj := by
  have hsqrt : CFC.sqrt D.hermitianPseudoInverse = cfc (fun x : ℝ ↦ Real.sqrt x⁻¹) D := by
    rw [cfc_sqrt_eq_cfc_real_sqrt (posSemidef_hermitianPseudoInverse hD),
      hermitianPseudoInverse_def,
      ← cfc_comp' Real.sqrt (·⁻¹) D ((D.finite_real_spectrum.image _).continuousOn _)
        (D.finite_real_spectrum.continuousOn _) hD.isHermitian.isSelfAdjoint]
  have hcomm : Commute (CFC.sqrt D.hermitianPseudoInverse) D := by
    rw [hsqrt]
    simpa only [cfc_id' ℝ D hD.isHermitian.isSelfAdjoint] using
      cfc_commute_cfc (fun x : ℝ ↦ Real.sqrt x⁻¹) (fun x : ℝ ↦ x) D
  rw [hcomm.eq, Matrix.mul_assoc, PosSemidef.cfc_sqrt_hermitianPseudoInverse_sq hD,
    PosSemidef.self_mul_hermitianPseudoInverse hD]

/-- The orthogonal range projector of a positive-semidefinite matrix satisfies `P_D ≤ 1`. -/
theorem PosSemidef.hermitianRangeProj_le_one {D : Matrix n n ℂ} (hD : D.PosSemidef) :
    D.hermitianRangeProj ≤ 1 := by
  rw [Matrix.le_iff, ← nonneg_iff_posSemidef, hermitianRangeProj_eq_cfc_indicator hD.isHermitian]
  have h1 : (1 : Matrix n n ℂ) = cfc (fun _ : ℝ ↦ (1 : ℝ)) D := by
    simpa using (cfc_const (1 : ℝ) D hD.isHermitian.isSelfAdjoint).symm
  rw [h1, ← cfc_sub _ _ D (D.finite_real_spectrum.continuousOn _)
    (D.finite_real_spectrum.continuousOn _)]
  refine cfc_nonneg fun x _ ↦ ?_
  by_cases hx : x = 0 <;> simp [hx]

/-- The orthogonal kernel projector `1 - D.hermitianRangeProj` is positive semidefinite. -/
theorem PosSemidef.one_sub_hermitianRangeProj_posSemidef {D : Matrix n n ℂ} (hD : D.PosSemidef) :
    (1 - D.hermitianRangeProj).PosSemidef :=
  le_iff.mp (PosSemidef.hermitianRangeProj_le_one hD)

/-- Kernel-projector annihilation on the right: `D * (1 - D.hermitianRangeProj) = 0`. -/
theorem PosSemidef.mul_one_sub_hermitianRangeProj {D : Matrix n n ℂ} (hD : D.PosSemidef) :
    D * (1 - D.hermitianRangeProj) = 0 := by
  rw [Matrix.mul_sub, Matrix.mul_one, mul_hermitianRangeProj_eq hD.isHermitian, sub_self]

end PseudoInversePosSemidef

/-! ### Support Implication -/

section SupportImplication

variable {n : Type*} [Fintype n]

/-- **Loewner-order kernel inclusion**: if `0 ≤ S ≤ D` and `D *ᵥ v = 0`, then `S *ᵥ v = 0`. -/
theorem PosSemidef.mulVec_eq_zero_of_le {S D : Matrix n n ℂ}
    (hS : S.PosSemidef) (hSD : S ≤ D) {v : n → ℂ} (hv : D *ᵥ v = 0) :
    S *ᵥ v = 0 := by
  have hnonneg : 0 ≤ star v ⬝ᵥ S *ᵥ v := hS.dotProduct_mulVec_nonneg v
  have hdiff : 0 ≤ star v ⬝ᵥ (D - S) *ᵥ v := (le_iff.mp hSD).dotProduct_mulVec_nonneg v
  rw [sub_mulVec, hv, zero_sub, dotProduct_neg] at hdiff
  have hzero : star v ⬝ᵥ S *ᵥ v = 0 := le_antisymm (neg_nonneg.mp hdiff) hnonneg
  exact hS.dotProduct_mulVec_zero_iff.mp hzero

variable [DecidableEq n]

/-- **Right support absorption**: if `S.IsHermitian`, `D.PosSemidef`, and `CFC.abs S ≤ D`, then
`S * D.hermitianRangeProj = S`. -/
theorem eq_mul_hermitianRangeProj_of_abs_le {S D : Matrix n n ℂ}
    (hS : S.IsHermitian) (hD : D.PosSemidef) (hle : CFC.abs S ≤ D) :
    S * D.hermitianRangeProj = S := by
  rw [mul_hermitianRangeProj_eq_self_iff, ← hermitianRangeProj_def]
  ext i j
  let u : n → ℂ := Pi.single j 1
  have hv : D *ᵥ ((1 - D.hermitianRangeProj) *ᵥ u) = 0 := by
    rw [mulVec_mulVec, PosSemidef.mul_one_sub_hermitianRangeProj hD, zero_mulVec]
  have habs_v : CFC.abs S *ᵥ ((1 - D.hermitianRangeProj) *ᵥ u) = 0 :=
    PosSemidef.mulVec_eq_zero_of_le (posSemidef_abs S) hle hv
  have hSv : (S * (1 - D.hermitianRangeProj)) *ᵥ u = 0 := by
    rw [← mulVec_mulVec, ← matSign_mul_abs hS, ← mulVec_mulVec, habs_v, mulVec_zero]
  have hcol := congrFun hSv i
  simpa [u, mulVec_single] using hcol

/-- **Left support absorption**: if `S.IsHermitian`, `D.PosSemidef`, and `CFC.abs S ≤ D`, then
`D.hermitianRangeProj * S = S`. -/
theorem hermitianRangeProj_mul_eq_of_abs_le {S D : Matrix n n ℂ}
    (hS : S.IsHermitian) (hD : D.PosSemidef) (hle : CFC.abs S ≤ D) :
    D.hermitianRangeProj * S = S := by
  have h := congrArg conjTranspose (eq_mul_hermitianRangeProj_of_abs_le hS hD hle)
  rwa [conjTranspose_mul, (isHermitian_hermitianRangeProj D).eq, hS.eq] at h

end SupportImplication

/-! ### Schatten Norm Bridge Lemmas -/

section SchattenBridges

/-- Cauchy–Schwarz Schatten–Hölder inequality: `‖A * B‖₁ ≤ ‖A‖₂ * ‖B‖₂`. -/
theorem schattenNorm_one_mul_le_two {m l n : Type*} [Fintype m] [Fintype l] [DecidableEq l]
    [Fintype n] [DecidableEq n] (A : Matrix m l ℂ) (B : Matrix l n ℂ) :
    schattenNorm 1 (A * B) ≤ schattenNorm 2 A * schattenNorm 2 B :=
  schattenNorm_mul_le zero_lt_two zero_lt_two zero_lt_one (by norm_num) A B

/-- Squared Hilbert–Schmidt norm of `|A|^{1/2}` equals trace norm:
`‖CFC.sqrt (CFC.abs A)‖₂ ^ 2 = ‖A‖₁`. -/
theorem schattenNorm_two_cfc_sqrt_abs_sq {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) :
    schattenNorm 2 (CFC.sqrt (CFC.abs A)) ^ 2 = schattenNorm 1 A := by
  have hsqrt_herm : (CFC.sqrt (CFC.abs A)).IsHermitian :=
    (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (CFC.abs A))).isHermitian
  rw [schattenNorm_two_sq_eq_re_trace_conjTranspose_mul, hsqrt_herm.eq,
    CFC.sqrt_mul_sqrt_self (CFC.abs A) (CFC.abs_nonneg A), ← schattenNorm_one_eq_re_trace_abs]

/-- Hilbert–Schmidt norm of `|A|^{1/2}` equals square root of trace norm:
`‖CFC.sqrt (CFC.abs A)‖₂ = √(‖A‖₁)`. -/
theorem schattenNorm_two_cfc_sqrt_abs {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) :
    schattenNorm 2 (CFC.sqrt (CFC.abs A)) = √(schattenNorm 1 A) := by
  rw [← schattenNorm_two_cfc_sqrt_abs_sq A, Real.sqrt_sq (schattenNorm_nonneg 2 _)]

/-- Trace-norm invariance under negation: `‖-A‖₁ = ‖A‖₁`. -/
@[simp]
theorem schattenNorm_one_neg {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) :
    schattenNorm 1 (-A) = schattenNorm 1 A := by
  simpa [neg_one_smul] using schattenNorm_smul (p := 1) zero_lt_one (-1 : ℂ) A

/-- Trace-norm symmetry of differences: `‖A - B‖₁ = ‖B - A‖₁`. -/
theorem schattenNorm_one_sub_comm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A B : Matrix m n ℂ) :
    schattenNorm 1 (A - B) = schattenNorm 1 (B - A) := by
  rw [← neg_sub B A, schattenNorm_one_neg]

end SchattenBridges

/-! ### Hermitian Dilation -/

section HermitianDilation

/-- The Hermitian dilation `\widetilde{A} = \frac{1}{2} \begin{pmatrix} 0 & A \\ A^* & 0
\end{pmatrix}` of a square complex matrix `A`. -/
def matHermitianDilation {d : Type*} (A : Matrix d d ℂ) : Matrix (d ⊕ d) (d ⊕ d) ℂ :=
  (1 / 2 : ℂ) • Matrix.fromBlocks 0 A Aᴴ 0

/-- Definitional expansion of `Matrix.matHermitianDilation`. -/
theorem matHermitianDilation_def {d : Type*} (A : Matrix d d ℂ) :
    matHermitianDilation A = (1 / 2 : ℂ) • Matrix.fromBlocks 0 A Aᴴ 0 := rfl

/-- `Matrix.matHermitianDilation A` is always Hermitian. -/
theorem isHermitian_matHermitianDilation {d : Type*} (A : Matrix d d ℂ) :
    (matHermitianDilation A).IsHermitian := by
  ext (i | i) (j | j) <;> simp [matHermitianDilation_def]

/-- The Hermitian dilation of `0` is `0`. -/
@[simp]
theorem matHermitianDilation_zero {d : Type*} :
    matHermitianDilation (0 : Matrix d d ℂ) = 0 := by
  ext (i | i) (j | j) <;> simp [matHermitianDilation_def]

/-- Negation equivariance of `Matrix.matHermitianDilation`. -/
@[simp]
theorem matHermitianDilation_neg {d : Type*} (A : Matrix d d ℂ) :
    matHermitianDilation (-A) = -matHermitianDilation A := by
  ext (i | i) (j | j) <;> simp [matHermitianDilation_def]

/-- Additivity of `Matrix.matHermitianDilation`. -/
@[simp]
theorem matHermitianDilation_add {d : Type*} (A B : Matrix d d ℂ) :
    matHermitianDilation (A + B) = matHermitianDilation A + matHermitianDilation B := by
  ext (i | i) (j | j) <;> simp [matHermitianDilation_def] <;> ring

/-- Subtractivity of `Matrix.matHermitianDilation`. -/
@[simp]
theorem matHermitianDilation_sub {d : Type*} (A B : Matrix d d ℂ) :
    matHermitianDilation (A - B) = matHermitianDilation A - matHermitianDilation B := by
  ext (i | i) (j | j) <;> simp [matHermitianDilation_def, sub_eq_add_neg] <;> ring

/-- Real scalar homogeneity of `Matrix.matHermitianDilation`. -/
@[simp]
theorem matHermitianDilation_smul {d : Type*} (r : ℝ) (A : Matrix d d ℂ) :
    matHermitianDilation (r • A) = r • matHermitianDilation A := by
  ext (i | i) (j | j) <;> simp [matHermitianDilation_def, Complex.real_smul] <;> ring

/-- **Trace-norm isometry of the Hermitian dilation**:
`‖matHermitianDilation A‖₁ = ‖A‖₁`. -/
theorem schattenNorm_one_matHermitianDilation {d : Type*} [Fintype d] [DecidableEq d]
    (A : Matrix d d ℂ) :
    schattenNorm 1 (matHermitianDilation A) = schattenNorm 1 A := by
  let B : Matrix (d ⊕ d) (d ⊕ d) ℂ := Matrix.fromBlocks 0 A Aᴴ 0
  have hBB : Bᴴ * B = Matrix.fromBlocks (A * Aᴴ) 0 0 (Aᴴ * A) := by
    simp only [B, fromBlocks_conjTranspose, conjTranspose_zero, conjTranspose_conjTranspose,
      fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero]
  let R : Matrix (d ⊕ d) (d ⊕ d) ℂ := Matrix.fromBlocks (CFC.abs Aᴴ) 0 0 (CFC.abs A)
  have hR_psd : R.PosSemidef :=
    posSemidef_fromBlocks_zero_iff.mpr ⟨posSemidef_abs Aᴴ, posSemidef_abs A⟩
  have hRR : R * R = Bᴴ * B := by
    rw [hBB]
    simp only [R, fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero,
      abs_mul_self Aᴴ, abs_mul_self A, conjTranspose_conjTranspose]
  have habsB : CFC.abs B = R := by
    rw [CFC.abs, star_eq_conjTranspose, ← hRR, CFC.sqrt_mul_self R hR_psd.nonneg]
  have htrR : R.trace = (CFC.abs Aᴴ).trace + (CFC.abs A).trace := by
    simp [R, Matrix.trace, Fintype.sum_sum_type]
  have hB1 : schattenNorm 1 B = 2 * schattenNorm 1 A := by
    rw [schattenNorm_one_eq_re_trace_abs, habsB, htrR, map_add,
      ← schattenNorm_one_eq_re_trace_abs Aᴴ, ← schattenNorm_one_eq_re_trace_abs A,
      schattenNorm_conjTranspose zero_lt_one, two_mul]
  rw [matHermitianDilation_def, schattenNorm_smul zero_lt_one]
  have h12 : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
  rw [h12, hB1]
  ring

end HermitianDilation

/-! ### Non-Vacuity Sanity Checks on `Fin 2` -/

section Witnesses

/-- Non-vacuity witness on `Fin 2` for the support implication (`eq:support`) with non-commuting,
non-diagonal, and indefinite matrices: `S` is indefinite Hermitian (`S * D ≠ D * S`), `D` is
positive semidefinite, `CFC.abs S ≤ D`, and `S * D.hermitianRangeProj = S` and
`D.hermitianRangeProj * S = S`. -/
theorem exists_noncommuting_support_fin_two :
    ∃ S D : Matrix (Fin 2) (Fin 2) ℂ,
      S.IsHermitian ∧ ¬ S.PosSemidef ∧ D.PosSemidef ∧
        S * D ≠ D * S ∧ CFC.abs S ≤ D ∧
        S * D.hermitianRangeProj = S ∧ D.hermitianRangeProj * S = S := by
  let S : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![1, -1]
  let B₁ : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 1 else Complex.I) else 0
  let P : Matrix (Fin 2) (Fin 2) ℂ := B₁ᴴ * B₁
  let D : Matrix (Fin 2) (Fin 2) ℂ := 1 + P
  have hS : S.IsHermitian := by
    rw [isHermitian_diagonal_iff]
    intro i; fin_cases i <;> simp [isSelfAdjoint_iff]
  have hS_not_psd : ¬ S.PosSemidef := fun h ↦ by
    have h1 := h.diag_nonneg (i := 1)
    simp [S] at h1
    norm_num at h1
  have hP_psd : P.PosSemidef := posSemidef_conjTranspose_mul_self B₁
  have hD_psd : D.PosSemidef := PosSemidef.one.add hP_psd
  have hS_sq : Sᴴ * S = 1 * 1 := by
    rw [hS.eq]
    ext i j; fin_cases i <;> fin_cases j <;> simp [S, Matrix.mul_apply]
  have habs_S : CFC.abs S = 1 := by
    rw [CFC.abs, star_eq_conjTranspose, hS_sq]
    exact CFC.sqrt_mul_self 1 PosSemidef.one.nonneg
  have hle : CFC.abs S ≤ D := by
    rw [habs_S, Matrix.le_iff, add_sub_cancel_left]
    exact hP_psd
  have hnc : S * D ≠ D * S := fun h ↦ by
    have h1 : ((S * D) 0 1).im = 1 := by
      simp [S, D, P, B₁, Matrix.mul_apply, Fin.sum_univ_two]
    have h2 : ((D * S) 0 1).im = -1 := by
      simp [S, D, P, B₁, Matrix.mul_apply, Fin.sum_univ_two]
    linarith [congrArg Complex.im (congrFun (congrFun h 0) 1)]
  exact ⟨S, D, hS, hS_not_psd, hD_psd, hnc, hle,
    eq_mul_hermitianRangeProj_of_abs_le hS hD_psd hle,
    hermitianRangeProj_mul_eq_of_abs_le hS hD_psd hle⟩

/-- Singular rank-1 non-vacuity witness on `Fin 2` for `PosSemidef.mulVec_eq_zero_of_le` and
`eq:support`: `D = B₁ᴴ * B₁` has `D.det = 0`, `D.hermitianRangeProj ≠ 1`, nonzero `v` with
`D *ᵥ v = 0`, and `S = (1 / 2) • D` satisfies `0 ≤ S ≤ D` and `S *ᵥ v = 0`. -/
theorem exists_singular_support_fin_two :
    ∃ (S D : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 2 → ℂ),
      S.PosSemidef ∧ D.PosSemidef ∧ D.det = 0 ∧ D.hermitianRangeProj ≠ 1 ∧
        S ≤ D ∧ v ≠ 0 ∧ D *ᵥ v = 0 ∧ S *ᵥ v = 0 ∧
        S * D.hermitianRangeProj = S ∧ D.hermitianRangeProj * S = S := by
  let B₁ : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 1 else Complex.I) else 0
  let D : Matrix (Fin 2) (Fin 2) ℂ := B₁ᴴ * B₁
  let S : Matrix (Fin 2) (Fin 2) ℂ := ((2 : ℝ)⁻¹ : ℂ) • D
  let v : Fin 2 → ℂ := fun i ↦ if i = 0 then -Complex.I else 1
  have hD_psd : D.PosSemidef := posSemidef_conjTranspose_mul_self B₁
  have hS_eq : S = (1 / 2 : ℝ) • D := by
    ext i j; simp [S, Complex.real_smul]
  have hS_psd : S.PosSemidef := by
    rw [hS_eq]
    exact hD_psd.smul (by norm_num)
  have hSD : S ≤ D := by
    rw [Matrix.le_iff]
    have hsub : D - S = (1 / 2 : ℝ) • D := by
      ext i j; simp [S, Complex.real_smul]; ring
    rw [hsub]
    exact hD_psd.smul (by norm_num)
  have hv_ne : v ≠ 0 := fun h ↦ by
    have h1 := congrFun h 1
    simp [v] at h1
  have hDv : D *ᵥ v = 0 := by
    ext i
    fin_cases i <;>
      simp [D, B₁, v, mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two]
  have hD_det : D.det = 0 := by
    simp [Matrix.det_fin_two, D, B₁]
  have hP_ne : D.hermitianRangeProj ≠ 1 := fun h ↦ by
    have h1 := congrArg (· *ᵥ v) h
    simp only [one_mulVec] at h1
    have h2 : D.hermitianRangeProj *ᵥ v = 0 := by
      rw [← PosSemidef.hermitianPseudoInverse_mul_self hD_psd, ← mulVec_mulVec, hDv, mulVec_zero]
    exact hv_ne (h1.symm.trans h2)
  have hle_abs : CFC.abs S ≤ D := by rwa [abs_of_posSemidef hS_psd]
  exact ⟨S, D, v, hS_psd, hD_psd, hD_det, hP_ne, hSD, hv_ne, hDv,
    PosSemidef.mulVec_eq_zero_of_le hS_psd hSD hDv,
    eq_mul_hermitianRangeProj_of_abs_le hS_psd.isHermitian hD_psd hle_abs,
    hermitianRangeProj_mul_eq_of_abs_le hS_psd.isHermitian hD_psd hle_abs⟩

/-- Non-vacuity witness on `Fin 2` for `Matrix.matHermitianDilation`: for the non-Hermitian
shift `A = Matrix.single 0 1 1` and `B = diagonal ![1, -1]` (`A * B ≠ B * A`),
`matHermitianDilation A` is Hermitian and preserves the Schatten `1`-norm
(`‖matHermitianDilation A‖₁ = ‖A‖₁ = 1`). -/
theorem exists_noncommuting_matHermitianDilation_fin_two :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ,
      ¬ A.IsHermitian ∧ A * B ≠ B * A ∧
        (matHermitianDilation A).IsHermitian ∧
        schattenNorm 1 (matHermitianDilation A) = schattenNorm 1 A ∧
        schattenNorm 1 A = 1 := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 1 1
  let B : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![1, -1]
  have hA_nh : ¬ A.IsHermitian := fun h ↦ by
    have h01 := h.apply 0 1
    simp [A] at h01
  have hnc : A * B ≠ B * A := fun h ↦ by
    have h01 := congrFun (congrFun h 0) 1
    simp [A, B, Matrix.mul_apply, Fin.sum_univ_two] at h01
    norm_num at h01
  exact ⟨A, B, hA_nh, hnc, isHermitian_matHermitianDilation A,
    schattenNorm_one_matHermitianDilation A, schattenNorm_single_zero_one_fin_two zero_lt_one⟩

end Witnesses

end Papers.arxiv_2610_21445
