module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Weinberg, Narayanan Rengaswamy,
   "Stabilizers for Compiling Logical Circuits under Hardware Constraints", arXiv:2604.25042
   (v1), https://arxiv.org/abs/2604.25042. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2604_25042.CodeBasis
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Geometry.Lie.Exponential.Matrix.SpecialUnitary

/-!
# Stabilizer and Logical Subalgebras, Equivalence, and Maximality

Formalization under standard Lean axioms of Section 3.1 (Definitions 3.6 and 3.8, Lemmas 3.11,
3.12, and 3.15, and repaired Theorem 3.13) of Jack Weinberg and Narayanan Rengaswamy,
*Stabilizers for Compiling Logical Circuits under Hardware Constraints* (`arXiv:2604.25042v1`).

## Main declarations

* `Papers.arxiv_2604_25042.codeSubspace`,
  `Papers.arxiv_2604_25042.preserves_codeSubspace_and_orthogonal_iff_exists_directSumMatrix`,
  `Papers.arxiv_2604_25042.naivePhysicalHamiltonian`,
  `Papers.arxiv_2604_25042.stabilizerEmbed`,
  `Papers.arxiv_2604_25042.stabilizerSubalgebra`,
  `Papers.arxiv_2604_25042.logicalSubalgebra`: codespace, characterization of block-diagonal
  operators preserving `C` and `C⊥`, naive logical embedding, stabilizer embedding, and isomorphic
  real Lie subalgebras of `su(2^n)`.
* `Papers.arxiv_2604_25042.naive_implementation_correct`,
  `Papers.arxiv_2604_25042.logical_commutes_with_stabilizer`,
  `Papers.arxiv_2604_25042.stabilizer_equivalence_sufficient`,
  `Papers.arxiv_2604_25042.stabilizer_equivalence_of_same_logical_block`,
  `Papers.arxiv_2604_25042.stabilizer_equivalence_of_norm_lt_pi`,
  `Papers.arxiv_2604_25042.stabilizerSubalgebra_is_maximal_subspace`,
  `Papers.arxiv_2604_25042.stabilizerSubalgebra_is_maximal_codespace_fixing_subspace`,
  `Papers.arxiv_2604_25042.stabilizerSubalgebra_is_maximal_su_subspace`: logical action
  correctness, commutativity, repaired stabilizer equivalence, and maximality of the stabilizer
  subalgebra among real subspaces exponentiating to codespace-trivial special unitaries.

## Source correspondence

`main.tex` (`arXiv:2604.25042v1`), Section 3.1:
* Definition `\label{def:stabilizer-subalgebra}`: `stabilizerEmbed`, `stabilizerSubalgebra`,
  `stabilizerLieEquiv`.
* Definition `\label{def:logical-subalgebra}`: `naivePhysicalHamiltonian`, `logicalSubalgebra`,
  `logicalLieEquiv`.
* Lemma `\label{lemma:k-correct}`: `naive_implementation_correct`.
* Lemma `\label{commutation}`: `logical_commutes_with_stabilizer`.
* Theorem `\label{thm:stabilizer-equivalence}` (repaired):
  `preserves_codeSubspace_and_orthogonal_iff_exists_directSumMatrix`,
  `stabilizer_equivalence_sufficient`, `stabilizer_equivalence_of_same_logical_block`,
  `stabilizer_equivalence_of_norm_lt_pi`.
* Lemma `\label{maximal-subspace}`: `stabilizerSubalgebra_is_maximal_subspace`,
  `stabilizerSubalgebra_is_maximal_codespace_fixing_subspace`,
  `stabilizerSubalgebra_is_maximal_su_subspace`.

## Formalization Notes

In `arXiv:2604.25042v1`, Theorem `\label{thm:stabilizer-equivalence}` states an unconditional
equivalence between `exp(H)` having the same codespace action as `exp(H_naive)` and `H`
decomposing as `H_naive + H_stab` with `H_stab ∈ su(2^n - 2^k)`. Because the matrix exponential
is `2πi`-periodic on skew-Hermitian generators (for example `diag(2πi, -2πi, 0, 0) ∈ su(4)`
exponentiates to `I_4` without vanishing on the logical block), necessity requires either
identifying the logical diagonal block (`stabilizer_equivalence_of_same_logical_block`) or
restricting the logical generator operator norms to `< π` (`stabilizer_equivalence_of_norm_lt_pi`).
-/

public section

namespace Papers.arxiv_2604_25042

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Private unitary conjugation and spectral helpers -/

section UnitaryHelpers

variable {m : Type*} [Fintype m] [DecidableEq m]

private lemma unitary_mul_conjTranspose {U : Matrix m m ℂ} (hU : U ∈ Matrix.unitaryGroup m ℂ) :
    U * Uᴴ = 1 := by
  simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU

private lemma unitary_conjTranspose_mul {U : Matrix m m ℂ} (hU : U ∈ Matrix.unitaryGroup m ℂ) :
    Uᴴ * U = 1 := by
  simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU

private lemma unitary_conjTranspose_mem {U : Matrix m m ℂ} (hU : U ∈ Matrix.unitaryGroup m ℂ) :
    Uᴴ ∈ Matrix.unitaryGroup m ℂ := by
  rw [← Matrix.star_eq_conjTranspose]; exact Unitary.star_mem hU

private lemma unitary_conjTranspose_mulVec_cancel {U : Matrix m m ℂ}
    (hU : U ∈ Matrix.unitaryGroup m ℂ) (v : m → ℂ) : Uᴴ *ᵥ (U *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, unitary_conjTranspose_mul hU, Matrix.one_mulVec]

private lemma unitary_mul_conjTranspose_mulVec_cancel {U : Matrix m m ℂ}
    (hU : U ∈ Matrix.unitaryGroup m ℂ) (v : m → ℂ) : U *ᵥ (Uᴴ *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, unitary_mul_conjTranspose hU, Matrix.one_mulVec]

private lemma unitary_conj_cancel_left {U : Matrix m m ℂ} (hU : U ∈ Matrix.unitaryGroup m ℂ)
    (X : Matrix m m ℂ) : Uᴴ * (U * X * Uᴴ) * U = X := by
  calc Uᴴ * (U * X * Uᴴ) * U = (Uᴴ * U) * X * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
    _ = X := by rw [unitary_conjTranspose_mul hU, Matrix.one_mul, Matrix.mul_one]

private lemma unitary_conj_cancel_right {U : Matrix m m ℂ} (hU : U ∈ Matrix.unitaryGroup m ℂ)
    (X : Matrix m m ℂ) : U * (Uᴴ * X * U) * Uᴴ = X := by
  calc U * (Uᴴ * X * U) * Uᴴ = (U * Uᴴ) * X * (U * Uᴴ) := by simp only [Matrix.mul_assoc]
    _ = X := by rw [unitary_mul_conjTranspose hU, Matrix.one_mul, Matrix.mul_one]

private lemma unitary_conj_mul {U : Matrix m m ℂ} (hU : U ∈ Matrix.unitaryGroup m ℂ)
    (X Y : Matrix m m ℂ) : (U * X * Uᴴ) * (U * Y * Uᴴ) = U * (X * Y) * Uᴴ := by
  calc (U * X * Uᴴ) * (U * Y * Uᴴ) = U * X * (Uᴴ * U) * Y * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = U * (X * Y) * Uᴴ := by
        rw [unitary_conjTranspose_mul hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]

private lemma unitary_conj_bracket {U : Matrix m m ℂ} (hU : U ∈ Matrix.unitaryGroup m ℂ)
    (X Y : Matrix m m ℂ) : ⁅U * X * Uᴴ, U * Y * Uᴴ⁆ = U * ⁅X, Y⁆ * Uᴴ := by
  change (U * X * Uᴴ) * (U * Y * Uᴴ) - (U * Y * Uᴴ) * (U * X * Uᴴ) = U * (X * Y - Y * X) * Uᴴ
  rw [unitary_conj_mul hU, unitary_conj_mul hU, Matrix.mul_sub, Matrix.sub_mul]

private lemma unitary_conj_trace {U : Matrix m m ℂ} (hU : U ∈ Matrix.unitaryGroup m ℂ)
    (X : Matrix m m ℂ) : Matrix.trace (U * X * Uᴴ) = Matrix.trace X := by
  rw [Matrix.trace_mul_comm (U * X) Uᴴ, ← Matrix.mul_assoc,
    unitary_conjTranspose_mul hU, Matrix.one_mul]

private lemma unitary_conj_mem_su_iff {U : Matrix m m ℂ} (hU : U ∈ Matrix.unitaryGroup m ℂ)
    (X : Matrix m m ℂ) : U * X * Uᴴ ∈ LieAlgebra.Unitary.su m ↔ X ∈ LieAlgebra.Unitary.su m := by
  rw [LieAlgebra.Unitary.mem_su, LieAlgebra.Unitary.mem_su, unitary_conj_trace hU,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    ← Matrix.mul_assoc]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨?_, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨?_, h2⟩⟩
  · have h := congrArg (fun M ↦ Uᴴ * M * U) h1
    simpa only [Matrix.mul_neg, Matrix.neg_mul, unitary_conj_cancel_left hU] using h
  · rw [h1, Matrix.mul_neg, Matrix.neg_mul]

private lemma unitary_conj_exp {U : Matrix m m ℂ} (hU : U ∈ Matrix.unitaryGroup m ℂ)
    (X : Matrix m m ℂ) : NormedSpace.exp (U * X * Uᴴ) = U * NormedSpace.exp X * Uᴴ :=
  Matrix.exp_units_conj ⟨U, Uᴴ, unitary_mul_conjTranspose hU, unitary_conjTranspose_mul hU⟩ X

private lemma unitary_conj_injective {U : Matrix m m ℂ} (hU : U ∈ Matrix.unitaryGroup m ℂ) :
    Function.Injective (fun X : Matrix m m ℂ ↦ U * X * Uᴴ) := fun X Y hXY ↦ by
  simpa only [unitary_conj_cancel_left hU] using congrArg (fun M ↦ Uᴴ * M * U) hXY

private lemma abs_eigenvalue_le_l2_opNorm {H : Matrix m m ℂ} (hH : H.IsHermitian) (j : m) :
    |hH.eigenvalues j| ≤ ‖H‖ := by
  have h1 := (Matrix.toEuclideanLin H).toContinuousLinearMap.le_opNorm (hH.eigenvectorBasis j)
  change ‖Matrix.toEuclideanLin H (hH.eigenvectorBasis j)‖ ≤ ‖H‖ * ‖hH.eigenvectorBasis j‖ at h1
  rw [hH.toEuclideanLin_eigenvectorBasis j, norm_smul, RCLike.norm_ofReal,
    hH.eigenvectorBasis.orthonormal.1 j, mul_one, mul_one] at h1
  exact h1

private lemma exp_mulVec_of_mulVec_eq_smul (B : Matrix m m ℂ) (w : m → ℂ) (μ : ℂ)
    (h : B *ᵥ w = μ • w) : NormedSpace.exp B *ᵥ w = Complex.exp μ • w := by
  let : NormedAlgebra ℝ (Matrix m m ℂ) := Matrix.l2OpNormedAlgebraReal
  have hpow : ∀ k : ℕ, (B ^ k) *ᵥ w = (μ ^ k) • w := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, ih,
        smul_smul, mul_comm μ, ← pow_succ]
  ext i
  have heval : Continuous (fun M : Matrix m m ℂ ↦ (M *ᵥ w) i) := by
    simp only [Matrix.mulVec, dotProduct]; fun_prop
  let ev : Matrix m m ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun M ↦ (M *ᵥ w) i, map_add' := fun M N ↦ by simp [Matrix.add_mulVec],
      map_smul' := fun r M ↦ by simp [Matrix.smul_mulVec] }
  have hsB := ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) B).map
    ev.toAddMonoidHom heval).tsum_eq.symm
  have hsμ := ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) μ).mul_right (w i)).tsum_eq.symm
  rw [Pi.smul_apply, smul_eq_mul, Complex.exp_eq_exp_ℂ]
  change ev.toAddMonoidHom (NormedSpace.exp B) = NormedSpace.exp μ * w i
  rw [hsB, hsμ]; refine tsum_congr fun k ↦ ?_
  simp only [Function.comp_apply, LinearMap.toAddMonoidHom_coe, LinearMap.coe_mk, AddHom.coe_mk,
    ev, Matrix.smul_mulVec, hpow k, Pi.smul_apply, smul_eq_mul, Complex.real_smul, mul_assoc]

end UnitaryHelpers

private lemma isHermitian_I_smul_of_conjTranspose_eq_neg {m : Type*}
    {A : Matrix m m ℂ} (hA : Aᴴ = -A) : (Complex.I • A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hA, Complex.star_def, Complex.conj_I,
    neg_smul, smul_neg, neg_neg]

private lemma exp_neg_I_mul_eq_iff {a b : ℝ} (ha : |a| < Real.pi) (hb : |b| < Real.pi)
    (hexp : Complex.exp (-Complex.I * (a : ℂ)) = Complex.exp (-Complex.I * (b : ℂ))) :
    a = b := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have hI2 : Complex.I * (-Complex.I) = 1 := by rw [mul_neg, Complex.I_mul_I, neg_neg]
  have hre : a = b - 2 * Real.pi * (k : ℝ) := by
    have h1 : (a : ℂ) = (b : ℂ) - 2 * (Real.pi : ℂ) * (k : ℂ) := by
      calc (a : ℂ) = Complex.I * (-Complex.I * (a : ℂ)) := by rw [← mul_assoc, hI2, one_mul]
        _ = Complex.I * (-Complex.I * (b : ℂ) + (k : ℂ) * (2 * Real.pi * Complex.I)) :=
              congrArg (Complex.I * ·) hk
        _ = (Complex.I * (-Complex.I)) * (b : ℂ) +
              2 * (Real.pi : ℂ) * (Complex.I * Complex.I) * (k : ℂ) := by ring
        _ = (b : ℂ) - 2 * (Real.pi : ℂ) * (k : ℂ) := by rw [hI2, Complex.I_mul_I]; ring
    simpa using congrArg Complex.re h1
  have ha' := abs_lt.mp ha; have hb' := abs_lt.mp hb
  have hk0 : k = 0 := by
    by_contra hk_ne
    have hpi : 2 * Real.pi ≤ 2 * Real.pi * |(k : ℝ)| :=
      le_mul_of_one_le_right (by positivity) (by exact_mod_cast Int.one_le_abs hk_ne)
    have hdiff : |2 * Real.pi * (k : ℝ)| < 2 * Real.pi := by
      rw [show 2 * Real.pi * (k : ℝ) = b - a by linarith, abs_lt]; constructor <;> linarith
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at hdiff; linarith
  subst hk0; simpa using hre

private lemma exp_inj_on_skewHermitian_ball_pi {m : Type*} [Fintype m] [DecidableEq m]
    {A B : Matrix m m ℂ} (hA : Aᴴ = -A) (hB : Bᴴ = -B)
    (hAnorm : ‖A‖ < Real.pi) (hBnorm : ‖B‖ < Real.pi)
    (hexp : NormedSpace.exp A = NormedSpace.exp B) : A = B := by
  let HA := Complex.I • A; let HB := Complex.I • B
  have hHA := isHermitian_I_smul_of_conjTranspose_eq_neg hA
  have hHB := isHermitian_I_smul_of_conjTranspose_eq_neg hB
  let U : Matrix m m ℂ := hHA.eigenvectorUnitary; let V : Matrix m m ℂ := hHB.eigenvectorUnitary
  have hU : U ∈ Matrix.unitaryGroup m ℂ := hHA.eigenvectorUnitary.2
  have hV : V ∈ Matrix.unitaryGroup m ℂ := hHB.eigenvectorUnitary.2
  have hd_lt : ∀ j : m, |hHA.eigenvalues j| < Real.pi := fun j ↦
    (abs_eigenvalue_le_l2_opNorm hHA j).trans_lt (by simpa [HA, norm_smul] using hAnorm)
  have he_lt : ∀ l : m, |hHB.eigenvalues l| < Real.pi := fun l ↦
    (abs_eigenvalue_le_l2_opNorm hHB l).trans_lt (by simpa [HB, norm_smul] using hBnorm)
  have hA_diag : A = U * Matrix.diagonal (fun j ↦ -Complex.I * (hHA.eigenvalues j : ℂ)) * Uᴴ := by
    have hspec : HA = U * Matrix.diagonal (RCLike.ofReal ∘ hHA.eigenvalues) * Uᴴ := by
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
        hHA.spectral_theorem
    calc A = (-Complex.I) • HA := by simp [HA, smul_smul]
      _ = ((-Complex.I) • (U * Matrix.diagonal (RCLike.ofReal ∘ hHA.eigenvalues))) * Uᴴ := by
          rw [congrArg ((-Complex.I) • ·) hspec, Matrix.smul_mul]
      _ = U * ((-Complex.I) • Matrix.diagonal (RCLike.ofReal ∘ hHA.eigenvalues)) * Uᴴ := by
          rw [← Matrix.mul_smul]
      _ = U * Matrix.diagonal (fun j ↦ -Complex.I * (hHA.eigenvalues j : ℂ)) * Uᴴ := by
          congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
  have hexpA : NormedSpace.exp A =
      U * Matrix.diagonal (fun j ↦ Complex.exp (-Complex.I * (hHA.eigenvalues j : ℂ))) * Uᴴ := by
    conv_lhs => rw [hA_diag]
    rw [unitary_conj_exp hU, Matrix.exp_diagonal]
    congr 2; ext i j; by_cases hij : i = j <;> simp [hij, Complex.exp_eq_exp_ℂ]
  have hAV : A * V = B * V := by
    ext r l; set w : m → ℂ := ⇑(hHB.eigenvectorBasis l); set c : m → ℂ := Uᴴ *ᵥ w
    have hBw : B *ᵥ w = (-Complex.I * (hHB.eigenvalues l : ℂ)) • w := by
      calc B *ᵥ w = ((-Complex.I) • HB) *ᵥ w := by simp [HB, smul_smul]
        _ = (-Complex.I) • ((hHB.eigenvalues l : ℝ) • w) := by
            rw [Matrix.smul_mulVec, hHB.mulVec_eigenvectorBasis l]
        _ = (-Complex.I * (hHB.eigenvalues l : ℂ)) • w := by rw [← smul_smul]; rfl
    have hw_eq : w = U *ᵥ c := (unitary_mul_conjTranspose_mulVec_cancel hU w).symm
    have hdiag_exp :
        Matrix.diagonal (fun j ↦ Complex.exp (-Complex.I * (hHA.eigenvalues j : ℂ))) *ᵥ c =
          Complex.exp (-Complex.I * (hHB.eigenvalues l : ℂ)) • c := by
      have h1 : U *ᵥ (Matrix.diagonal
          (fun j ↦ Complex.exp (-Complex.I * (hHA.eigenvalues j : ℂ))) *ᵥ c) =
          U *ᵥ (Complex.exp (-Complex.I * (hHB.eigenvalues l : ℂ)) • c) := by
        calc U *ᵥ (Matrix.diagonal
              (fun j ↦ Complex.exp (-Complex.I * (hHA.eigenvalues j : ℂ))) *ᵥ c)
            = NormedSpace.exp A *ᵥ w := by
              rw [hexpA, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
          _ = U *ᵥ (Complex.exp (-Complex.I * (hHB.eigenvalues l : ℂ)) • c) := by
              rw [hexp, exp_mulVec_of_mulVec_eq_smul B w _ hBw, hw_eq, Matrix.mulVec_smul]
      exact (unitary_conjTranspose_mulVec_cancel hU _).symm.trans
        ((congrArg (Uᴴ *ᵥ ·) h1).trans (unitary_conjTranspose_mulVec_cancel hU _))
    have hdiag_lin :
        Matrix.diagonal (fun j ↦ -Complex.I * (hHA.eigenvalues j : ℂ)) *ᵥ c =
          (-Complex.I * (hHB.eigenvalues l : ℂ)) • c := by
      ext j; simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
      by_cases hcj : c j = 0
      · simp [hcj]
      · have hj := congrFun hdiag_exp j
        simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hj
        rw [exp_neg_I_mul_eq_iff (hd_lt j) (he_lt l) (mul_right_cancel₀ hcj hj)]
    have hAw : A *ᵥ w = B *ᵥ w := by
      rw [hA_diag, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hdiag_lin,
        Matrix.mulVec_smul, ← hw_eq, ← hBw]
    have hcol : ∀ M : Matrix m m ℂ, (M * V) r l = (M *ᵥ Matrix.col V l) r := fun M ↦ by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [hcol A, hcol B, hHB.eigenvectorUnitary_col_eq l]; exact congrFun hAw r
  calc A = A * (V * Vᴴ) := by rw [unitary_mul_conjTranspose hV, Matrix.mul_one]
    _ = (B * V) * Vᴴ := by rw [← Matrix.mul_assoc, hAV]
    _ = B := by rw [Matrix.mul_assoc, unitary_mul_conjTranspose hV, Matrix.mul_one]

/-! ### Section 1: Codespace, Block-Diagonal Characterization, and Subalgebras -/

/-- `ℂ`-linear encoding map `ψ ↦ WithLp.toLp 2 (C *ᵥ ketAncillaZero hk ψ)`. -/
def codeEncodeLinearMap {n k : ℕ} (hk : k ≤ n) (C : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    (Fin (2 ^ k) → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (Fin (2 ^ n)) where
  toFun ψ := WithLp.toLp 2 (C *ᵥ ketAncillaZero hk ψ)
  map_add' ψ φ := by ext r; simp [ketAncillaZero_add, Matrix.mulVec_add]
  map_smul' c ψ := by ext r; simp [ketAncillaZero_smul, Matrix.mulVec_smul]

/-- The encoded `2 ^ k`-dimensional codespace `C (|ψ⟩ ⊗ |0⟩)` inside
`EuclideanSpace ℂ (Fin (2 ^ n))`. -/
def codeSubspace {n k : ℕ} (hk : k ≤ n) (C : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    Submodule ℂ (EuclideanSpace ℂ (Fin (2 ^ n))) := LinearMap.range (codeEncodeLinearMap hk C)

section CodespaceProps

variable {n k : ℕ} (hk : k ≤ n) (C : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)

/-- Definitional formula for `codeSubspace`. -/
theorem codeSubspace_def : codeSubspace hk C = LinearMap.range (codeEncodeLinearMap hk C) := by rfl

/-- Membership in `codeSubspace hk C` characterizes encoded states `C *ᵥ ketAncillaZero hk ψ`. -/
theorem mem_codeSubspace_iff (v : EuclideanSpace ℂ (Fin (2 ^ n))) :
    v ∈ codeSubspace hk C ↔
      ∃ ψ : Fin (2 ^ k) → ℂ, WithLp.toLp 2 (C *ᵥ ketAncillaZero hk ψ) = v := Iff.rfl

/-- Every encoded state `C *ᵥ ketAncillaZero hk ψ` lies in `codeSubspace hk C`. -/
theorem codeEncode_mem_codeSubspace (ψ : Fin (2 ^ k) → ℂ) :
    WithLp.toLp 2 (C *ᵥ ketAncillaZero hk ψ) ∈ codeSubspace hk C := ⟨ψ, rfl⟩

/-- `codeSubspace hk C` equals the linear span of the encoded states `C *ᵥ ketAncillaZero hk ψ`. -/
theorem codeSubspace_eq_span :
    codeSubspace hk C =
      Submodule.span ℂ (Set.range fun ψ : Fin (2 ^ k) → ℂ ↦
        WithLp.toLp 2 (C *ᵥ ketAncillaZero hk ψ)) := by
  ext v; simp only [mem_codeSubspace_iff]
  refine ⟨fun ⟨ψ, hψ⟩ ↦ hψ ▸ Submodule.subset_span ⟨ψ, rfl⟩, fun hv ↦ ?_⟩
  induction hv using Submodule.span_induction with
  | mem x hx => rcases hx with ⟨ψ, rfl⟩; exact ⟨ψ, rfl⟩
  | zero => exact ⟨0, by ext r; simp⟩
  | add x y _ _ hx hy =>
      rcases hx with ⟨ψ, rfl⟩; rcases hy with ⟨φ, rfl⟩
      exact ⟨ψ + φ, by ext r; simp [ketAncillaZero_add, Matrix.mulVec_add]⟩
  | smul c x _ hx =>
      rcases hx with ⟨ψ, rfl⟩
      exact ⟨c • ψ, by ext r; simp [ketAncillaZero_smul, Matrix.mulVec_smul]⟩

end CodespaceProps

section BlockDiagonalCharacterization

variable {n k : ℕ} {hk : k ≤ n} {C K : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}

private lemma mem_directSumCodeSubspace_orthogonal_iff (v : EuclideanSpace ℂ (Fin (2 ^ n))) :
    v ∈ (directSumCodeSubspace hk)ᗮ ↔
      ∀ i : Fin (2 ^ k), v.ofLp (directSumEquiv n k hk (Sum.inl i)) = 0 := by
  simp only [Submodule.mem_orthogonal, mem_directSumCodeSubspace_iff]
  constructor
  · intro hv i
    have h0 := hv (WithLp.toLp 2 (ketDirectSumZero hk (Pi.single i 1))) ⟨Pi.single i 1, rfl⟩
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      ← Equiv.sum_comp (directSumEquiv n k hk), Fintype.sum_sum_type] at h0
    simpa [ketDirectSumZero_inl, ketDirectSumZero_inr, Pi.single_apply] using h0
  · rintro hv _ ⟨ψ, rfl⟩
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      ← Equiv.sum_comp (directSumEquiv n k hk), Fintype.sum_sum_type]
    simp [hv]

private lemma unitary_inner_mulVec' {m : Type*} [Fintype m] [DecidableEq m]
    {U : Matrix m m ℂ} (hU : U ∈ Matrix.unitaryGroup m ℂ) (x y : m → ℂ) :
    ⟪WithLp.toLp 2 (U *ᵥ x), WithLp.toLp 2 (U *ᵥ y)⟫_ℂ =
      ⟪WithLp.toLp 2 x, WithLp.toLp 2 y⟫_ℂ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct]
  have hstar : star (U *ᵥ x) = star x ᵥ* Uᴴ := by
    ext i; simp [Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.conjTranspose_apply, mul_comm]
  rw [hstar, dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    unitary_conjTranspose_mul hU, Matrix.vecMul_one, dotProduct_comm]

private lemma mem_codeSubspace_iff_mulVec_ck
    (hC : C ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) (hK : IsCodeBasisIsometry hk K)
    (w : EuclideanSpace ℂ (Fin (2 ^ n))) :
    w ∈ codeSubspace hk C ↔
      WithLp.toLp 2 ((C * K)ᴴ *ᵥ w.ofLp) ∈ directSumCodeSubspace hk := by
  have hCK : C * K ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ :=
    Submonoid.mul_mem _ hC hK.mem_unitaryGroup
  rw [mem_codeSubspace_iff, mem_directSumCodeSubspace_iff]
  constructor
  · rintro ⟨ψ, rfl⟩
    refine ⟨ψ, ?_⟩
    ext r
    simp only [Matrix.conjTranspose_mul, ← Matrix.mulVec_mulVec,
      unitary_conjTranspose_mulVec_cancel hC, ← hK.mulVec_ketDirectSumZero ψ,
      unitary_conjTranspose_mulVec_cancel hK.mem_unitaryGroup]
  · rintro ⟨ψ, hψ⟩
    refine ⟨ψ, ?_⟩
    have h1 := congrArg (fun u : EuclideanSpace ℂ (Fin (2 ^ n)) ↦ (C * K) *ᵥ u.ofLp) hψ
    dsimp only [WithLp.ofLp_toLp] at h1
    rw [← Matrix.mulVec_mulVec, hK.mulVec_ketDirectSumZero ψ,
      unitary_mul_conjTranspose_mulVec_cancel hCK] at h1
    ext r; exact congrFun h1 r

private lemma mem_codeSubspace_orthogonal_iff_mulVec_ck
    (hC : C ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) (hK : IsCodeBasisIsometry hk K)
    (w : EuclideanSpace ℂ (Fin (2 ^ n))) :
    w ∈ (codeSubspace hk C)ᗮ ↔
      WithLp.toLp 2 ((C * K)ᴴ *ᵥ w.ofLp) ∈ (directSumCodeSubspace hk)ᗮ := by
  have hCK : C * K ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ :=
    Submonoid.mul_mem _ hC hK.mem_unitaryGroup
  simp only [Submodule.mem_orthogonal]
  constructor
  · intro hw u hu
    have hu' : WithLp.toLp 2 ((C * K) *ᵥ u.ofLp) ∈ codeSubspace hk C := by
      rw [mem_codeSubspace_iff_mulVec_ck hC hK]
      simpa only [WithLp.ofLp_toLp, unitary_conjTranspose_mulVec_cancel hCK, WithLp.toLp_ofLp]
        using hu
    have h0 := hw _ hu'
    rw [← WithLp.toLp_ofLp 2 w, ← unitary_mul_conjTranspose_mulVec_cancel hCK w.ofLp,
      unitary_inner_mulVec' hCK] at h0
    exact h0
  · intro hw u hu
    have hu' := (mem_codeSubspace_iff_mulVec_ck hC hK u).mp hu
    have h0 := hw _ hu'
    rw [unitary_inner_mulVec' (unitary_conjTranspose_mem hCK), WithLp.toLp_ofLp,
      WithLp.toLp_ofLp] at h0
    exact h0

/-- A complex `2 ^ n × 2 ^ n` matrix `H` is block diagonal with respect to the orthogonal
decomposition `ℂ^{2^n} = C ⊕ C⊥` (preserving both `codeSubspace hk C` and `(codeSubspace hk C)ᗮ`)
if and only if `H = C * K * directSumMatrix hk A D * Kᴴ * Cᴴ` for some blocks `A` and `D`. -/
theorem preserves_codeSubspace_and_orthogonal_iff_exists_directSumMatrix
    (hC : C ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) (hK : IsCodeBasisIsometry hk K)
    (H : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    ((∀ v ∈ codeSubspace hk C, H.toEuclideanLin v ∈ codeSubspace hk C) ∧
      (∀ v ∈ (codeSubspace hk C)ᗮ, H.toEuclideanLin v ∈ (codeSubspace hk C)ᗮ)) ↔
      ∃ (A : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ)
        (D : Matrix (Fin (2 ^ n - 2 ^ k)) (Fin (2 ^ n - 2 ^ k)) ℂ),
        H = C * K * directSumMatrix hk A D * Kᴴ * Cᴴ := by
  have hCK : C * K ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ :=
    Submonoid.mul_mem _ hC hK.mem_unitaryGroup
  let Y : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ := (C * K)ᴴ * H * (C * K)
  constructor
  · rintro ⟨hinv1, hinv2⟩
    have hY21 : ∀ (l : Fin (2 ^ n - 2 ^ k)) (j : Fin (2 ^ k)),
        Y (directSumEquiv n k hk (Sum.inr l)) (directSumEquiv n k hk (Sum.inl j)) = 0 := by
      intro l j
      let e_j : EuclideanSpace ℂ (Fin (2 ^ n)) :=
        WithLp.toLp 2 ((C * K) *ᵥ ketDirectSumZero hk (Pi.single j 1))
      have he_j : e_j ∈ codeSubspace hk C := by
        rw [mem_codeSubspace_iff_mulVec_ck hC hK, mem_directSumCodeSubspace_iff]
        refine ⟨Pi.single j 1, ?_⟩
        ext r
        dsimp only [e_j, WithLp.ofLp_toLp]
        rw [unitary_conjTranspose_mulVec_cancel hCK]
      obtain ⟨φ, hφ⟩ := (mem_directSumCodeSubspace_iff hk _).mp
        ((mem_codeSubspace_iff_mulVec_ck hC hK _).mp (hinv1 e_j he_j))
      have hcol : Y *ᵥ ketDirectSumZero hk (Pi.single j 1) = ketDirectSumZero hk φ := by
        have h1 := congrArg WithLp.ofLp hφ.symm
        simp only [e_j, Matrix.ofLp_toLpLin, Matrix.toLin'_apply] at h1
        simpa only [Y, Matrix.mulVec_mulVec, ← Matrix.mul_assoc] using h1
      have hsingle : ketDirectSumZero hk (Pi.single j 1) =
          Pi.single (directSumEquiv n k hk (Sum.inl j)) 1 := by
        ext r; obtain ⟨s | s, rfl⟩ := (directSumEquiv n k hk).surjective r
        · simp [Pi.single_apply]
        · simp [(directSumEquiv n k hk).injective.ne Sum.inr_ne_inl]
      rw [hsingle, Matrix.mulVec_single_one] at hcol
      simpa using congrFun hcol (directSumEquiv n k hk (Sum.inr l))
    have hY12 : ∀ (i : Fin (2 ^ k)) (l : Fin (2 ^ n - 2 ^ k)),
        Y (directSumEquiv n k hk (Sum.inl i)) (directSumEquiv n k hk (Sum.inr l)) = 0 := by
      intro i l
      let f_l : EuclideanSpace ℂ (Fin (2 ^ n)) :=
        WithLp.toLp 2 ((C * K) *ᵥ Pi.single (directSumEquiv n k hk (Sum.inr l)) 1)
      have hf_l : f_l ∈ (codeSubspace hk C)ᗮ := by
        rw [mem_codeSubspace_orthogonal_iff_mulVec_ck hC hK,
          mem_directSumCodeSubspace_orthogonal_iff]
        intro i'
        dsimp only [f_l, WithLp.ofLp_toLp]
        rw [unitary_conjTranspose_mulVec_cancel hCK]
        simp [(directSumEquiv n k hk).injective.ne Sum.inl_ne_inr]
      have himg := (mem_directSumCodeSubspace_orthogonal_iff _).mp
        ((mem_codeSubspace_orthogonal_iff_mulVec_ck hC hK _).mp (hinv2 f_l hf_l)) i
      simp only [f_l, Matrix.ofLp_toLpLin, Matrix.toLin'_apply] at himg
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at himg
      change (Y *ᵥ Pi.single (directSumEquiv n k hk (Sum.inr l)) 1)
        (directSumEquiv n k hk (Sum.inl i)) = 0 at himg
      rwa [Matrix.mulVec_single_one, Matrix.col_apply] at himg
    let A : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ :=
      Matrix.of fun i j ↦
        Y (directSumEquiv n k hk (Sum.inl i)) (directSumEquiv n k hk (Sum.inl j))
    let D : Matrix (Fin (2 ^ n - 2 ^ k)) (Fin (2 ^ n - 2 ^ k)) ℂ :=
      Matrix.of fun l₁ l₂ ↦
        Y (directSumEquiv n k hk (Sum.inr l₁)) (directSumEquiv n k hk (Sum.inr l₂))
    have hY_eq : Y = directSumMatrix hk A D := by
      apply directSumMatrix_ext n k hk
      · intro i j; simp [A]
      · intro i l; simp [hY12 i l]
      · intro l j; simp [hY21 l j]
      · intro l₁ l₂; simp [D]
    refine ⟨A, D, ?_⟩
    calc H = (C * K) * Y * (C * K)ᴴ := (unitary_conj_cancel_right hCK H).symm
      _ = C * K * directSumMatrix hk A D * Kᴴ * Cᴴ := by
          rw [hY_eq]; simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  · rintro ⟨A, D, rfl⟩
    have hH_eq : C * K * directSumMatrix hk A D * Kᴴ * Cᴴ =
        (C * K) * (directSumMatrix hk A D * (C * K)ᴴ) := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    constructor
    · intro v hv
      obtain ⟨ψ, hψ⟩ := (mem_directSumCodeSubspace_iff hk _).mp
        ((mem_codeSubspace_iff_mulVec_ck hC hK v).mp hv)
      rw [mem_codeSubspace_iff_mulVec_ck hC hK, mem_directSumCodeSubspace_iff]
      refine ⟨A *ᵥ ψ, ?_⟩
      ext r
      have hv_eq : (C * K)ᴴ *ᵥ v.ofLp = ketDirectSumZero hk ψ :=
        (congrArg WithLp.ofLp hψ).symm
      simp only [hH_eq, Matrix.ofLp_toLpLin, Matrix.toLin'_apply]
      rw [← Matrix.mulVec_mulVec, unitary_conjTranspose_mulVec_cancel hCK,
        ← Matrix.mulVec_mulVec, hv_eq, directSumMatrix_mulVec_ketDirectSumZero]
    · intro v hv
      have hv' := (mem_directSumCodeSubspace_orthogonal_iff _).mp
        ((mem_codeSubspace_orthogonal_iff_mulVec_ck hC hK v).mp hv)
      rw [mem_codeSubspace_orthogonal_iff_mulVec_ck hC hK,
        mem_directSumCodeSubspace_orthogonal_iff]
      intro i
      simp only [hH_eq, Matrix.ofLp_toLpLin, Matrix.toLin'_apply]
      rw [← Matrix.mulVec_mulVec, unitary_conjTranspose_mulVec_cancel hCK,
        ← Matrix.mulVec_mulVec]
      set u : Fin (2 ^ n) → ℂ := (C * K)ᴴ *ᵥ v.ofLp
      have hu : ∀ j : Fin (2 ^ k), u (directSumEquiv n k hk (Sum.inl j)) = 0 := hv'
      rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp (directSumEquiv n k hk),
        Fintype.sum_sum_type]
      simp [hu]

end BlockDiagonalCharacterization

/-- Naive physical encoding `C K (H_logical ⊕ 0) Kᴴ Cᴴ` of a `k`-qubit logical Hamiltonian. -/
def naivePhysicalHamiltonian {n k : ℕ} (hk : k ≤ n)
    (C K : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (H_logical : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  C * K * directSumMatrix hk H_logical 0 * Kᴴ * Cᴴ

/-- Stabilizer physical embedding `C K (0 ⊕ H_stab) Kᴴ Cᴴ`. -/
def stabilizerEmbed {n k : ℕ} (hk : k ≤ n)
    (C K : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (H_stab : Matrix (Fin (2 ^ n - 2 ^ k)) (Fin (2 ^ n - 2 ^ k)) ℂ) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  C * K * directSumMatrix hk 0 H_stab * Kᴴ * Cᴴ

section Subalgebras

variable {n k : ℕ} (hk : k ≤ n)
local notation "MatK" => Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ
local notation "MatC" => Matrix (Fin (2 ^ n - 2 ^ k)) (Fin (2 ^ n - 2 ^ k)) ℂ
local notation "MatN" => Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ

section EmbedAlgebra

variable (C K : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)

/-- Definitional formula for `naivePhysicalHamiltonian`. -/
theorem naivePhysicalHamiltonian_def (H_logical : MatK) :
    naivePhysicalHamiltonian hk C K H_logical =
      C * K * directSumMatrix hk H_logical 0 * Kᴴ * Cᴴ := by rfl

private lemma naivePhysicalHamiltonian_eq_conj (H_logical : MatK) :
    naivePhysicalHamiltonian hk C K H_logical =
      (C * K) * directSumMatrix hk H_logical 0 * (C * K)ᴴ := by
  simp only [naivePhysicalHamiltonian_def, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- Definitional formula for `stabilizerEmbed`. -/
theorem stabilizerEmbed_def (H_stab : MatC) :
    stabilizerEmbed hk C K H_stab = C * K * directSumMatrix hk 0 H_stab * Kᴴ * Cᴴ := by rfl

private lemma stabilizerEmbed_eq_conj (H_stab : MatC) :
    stabilizerEmbed hk C K H_stab = (C * K) * directSumMatrix hk 0 H_stab * (C * K)ᴴ := by
  simp only [stabilizerEmbed_def, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- `naivePhysicalHamiltonian` maps `0` to `0`. -/
@[simp] theorem naivePhysicalHamiltonian_zero : naivePhysicalHamiltonian hk C K 0 = 0 := by
  simp [naivePhysicalHamiltonian_def]

/-- `naivePhysicalHamiltonian` preserves addition. -/
@[simp] theorem naivePhysicalHamiltonian_add (A B : MatK) :
    naivePhysicalHamiltonian hk C K (A + B) =
      naivePhysicalHamiltonian hk C K A + naivePhysicalHamiltonian hk C K B := by
  rw [naivePhysicalHamiltonian_def, naivePhysicalHamiltonian_def, naivePhysicalHamiltonian_def]
  conv_lhs => rw [← zero_add (0 : MatC), ← directSumMatrix_add]
  simp only [Matrix.mul_add, Matrix.add_mul]

/-- `naivePhysicalHamiltonian` preserves real scalar multiplication. -/
@[simp] theorem naivePhysicalHamiltonian_real_smul (r : ℝ) (A : MatK) :
    naivePhysicalHamiltonian hk C K (r • A) = r • naivePhysicalHamiltonian hk C K A := by
  rw [naivePhysicalHamiltonian_def, naivePhysicalHamiltonian_def]
  conv_lhs => rw [show (0 : MatC) = r • 0 by simp, ← directSumMatrix_real_smul]
  simp only [Matrix.mul_smul, Matrix.smul_mul]

/-- `stabilizerEmbed` maps `0` to `0`. -/
@[simp] theorem stabilizerEmbed_zero : stabilizerEmbed hk C K 0 = 0 := by simp [stabilizerEmbed_def]

/-- `stabilizerEmbed` preserves addition. -/
@[simp] theorem stabilizerEmbed_add (A B : MatC) :
    stabilizerEmbed hk C K (A + B) = stabilizerEmbed hk C K A + stabilizerEmbed hk C K B := by
  rw [stabilizerEmbed_def, stabilizerEmbed_def, stabilizerEmbed_def]
  conv_lhs => rw [← zero_add (0 : MatK), ← directSumMatrix_add]
  simp only [Matrix.mul_add, Matrix.add_mul]

/-- `stabilizerEmbed` preserves real scalar multiplication. -/
@[simp] theorem stabilizerEmbed_real_smul (r : ℝ) (D : MatC) :
    stabilizerEmbed hk C K (r • D) = r • stabilizerEmbed hk C K D := by
  rw [stabilizerEmbed_def, stabilizerEmbed_def]
  conv_lhs => rw [show (0 : MatK) = r • 0 by simp, ← directSumMatrix_real_smul]
  simp only [Matrix.mul_smul, Matrix.smul_mul]

end EmbedAlgebra

section UnitaryEmbed

variable {C K : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
  (hC : C ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
  (hK : K ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
include hC hK

/-- `naivePhysicalHamiltonian` preserves the commutator bracket when `C` and `K` are unitary. -/
theorem naivePhysicalHamiltonian_bracket (A B : MatK) :
    ⁅naivePhysicalHamiltonian hk C K A, naivePhysicalHamiltonian hk C K B⁆ =
      naivePhysicalHamiltonian hk C K ⁅A, B⁆ := by
  rw [naivePhysicalHamiltonian_eq_conj, naivePhysicalHamiltonian_eq_conj,
    naivePhysicalHamiltonian_eq_conj, unitary_conj_bracket (Submonoid.mul_mem _ hC hK)]
  congr 2; change directSumMatrix hk A 0 * directSumMatrix hk B 0 -
    directSumMatrix hk B 0 * directSumMatrix hk A 0 = directSumMatrix hk (A * B - B * A) 0; simp

/-- `naivePhysicalHamiltonian` is injective when `C` and `K` are unitary. -/
theorem naivePhysicalHamiltonian_injective :
    Function.Injective (naivePhysicalHamiltonian hk C K) := fun A B hAB ↦ by
  rw [naivePhysicalHamiltonian_eq_conj, naivePhysicalHamiltonian_eq_conj] at hAB
  exact ((directSumMatrix_eq_iff hk _ _ _ _).mp
    (unitary_conj_injective (Submonoid.mul_mem _ hC hK) hAB)).1

/-- `naivePhysicalHamiltonian` maps `su(2 ^ k)` into `su(2 ^ n)` when `C` and `K` are unitary. -/
theorem naivePhysicalHamiltonian_mem_su
    {H_logical : MatK} (hL : H_logical ∈ LieAlgebra.Unitary.su (Fin (2 ^ k))) :
    naivePhysicalHamiltonian hk C K H_logical ∈ LieAlgebra.Unitary.su (Fin (2 ^ n)) := by
  rw [naivePhysicalHamiltonian_eq_conj, unitary_conj_mem_su_iff (Submonoid.mul_mem _ hC hK)]
  exact directSumMatrix_left_mem_su hk hL

/-- `stabilizerEmbed` preserves the commutator bracket when `C` and `K` are unitary. -/
theorem stabilizerEmbed_bracket (A B : MatC) :
    ⁅stabilizerEmbed hk C K A, stabilizerEmbed hk C K B⁆ = stabilizerEmbed hk C K ⁅A, B⁆ := by
  rw [stabilizerEmbed_eq_conj, stabilizerEmbed_eq_conj,
    stabilizerEmbed_eq_conj, unitary_conj_bracket (Submonoid.mul_mem _ hC hK)]
  congr 2; change directSumMatrix hk 0 A * directSumMatrix hk 0 B -
    directSumMatrix hk 0 B * directSumMatrix hk 0 A = directSumMatrix hk 0 (A * B - B * A); simp

/-- `stabilizerEmbed` is injective when `C` and `K` are unitary. -/
theorem stabilizerEmbed_injective :
    Function.Injective (stabilizerEmbed hk C K) := fun A B hAB ↦ by
  rw [stabilizerEmbed_eq_conj, stabilizerEmbed_eq_conj] at hAB
  exact ((directSumMatrix_eq_iff hk _ _ _ _).mp
    (unitary_conj_injective (Submonoid.mul_mem _ hC hK) hAB)).2

/-- `stabilizerEmbed` maps `su(2 ^ n - 2 ^ k)` into `su(2 ^ n)` when `C` and `K` are unitary. -/
theorem stabilizerEmbed_mem_su
    {H_stab : MatC} (hS : H_stab ∈ LieAlgebra.Unitary.su (Fin (2 ^ n - 2 ^ k))) :
    stabilizerEmbed hk C K H_stab ∈ LieAlgebra.Unitary.su (Fin (2 ^ n)) := by
  rw [stabilizerEmbed_eq_conj, unitary_conj_mem_su_iff (Submonoid.mul_mem _ hC hK)]
  exact directSumMatrix_right_mem_su hk hS

end UnitaryEmbed

section SubalgebraDefs

variable (C K : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
  (hC : C ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
  (hK : K ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
include hC hK

/-- Real Lie algebra homomorphism embedding `su(2 ^ n - 2 ^ k)` into `Matrix (Fin (2 ^ n))
(Fin (2 ^ n)) ℂ` via `stabilizerEmbed`. -/
def stabilizerLieHom : LieAlgebra.Unitary.su (Fin (2 ^ n - 2 ^ k)) →ₗ⁅ℝ⁆ MatN where
  toFun H_stab := stabilizerEmbed hk C K H_stab.1
  map_add' A B := stabilizerEmbed_add hk C K A.1 B.1
  map_smul' r A := stabilizerEmbed_real_smul hk C K r A.1
  map_lie' {A B} := (stabilizerEmbed_bracket hk hC hK A.1 B.1).symm

/-- The stabilizer Lie subalgebra `su(C^⊥) = C K (0_{2^k} ⊕ su(2^n - 2^k)) Kᴴ Cᴴ` of `su(2 ^ n)`. -/
noncomputable def stabilizerSubalgebra : LieSubalgebra ℝ MatN :=
  (stabilizerLieHom hk C K hC hK).range

/-- Definitional formula for `stabilizerSubalgebra`. -/
theorem stabilizerSubalgebra_def :
    stabilizerSubalgebra hk C K hC hK = (stabilizerLieHom hk C K hC hK).range := by rfl

/-- Membership characterization for `stabilizerSubalgebra`. -/
theorem mem_stabilizerSubalgebra_iff (X : MatN) :
    X ∈ stabilizerSubalgebra hk C K hC hK ↔
      ∃ H_stab ∈ LieAlgebra.Unitary.su (Fin (2 ^ n - 2 ^ k)),
        stabilizerEmbed hk C K H_stab = X := by
  rw [stabilizerSubalgebra_def, LieHom.mem_range]
  exact ⟨fun ⟨⟨H_stab, hS⟩, hEq⟩ ↦ ⟨H_stab, hS, hEq⟩,
    fun ⟨H_stab, hS, hEq⟩ ↦ ⟨⟨H_stab, hS⟩, hEq⟩⟩

/-- Every element of `stabilizerSubalgebra` lies in `su(2 ^ n)`. -/
theorem stabilizerSubalgebra_le_su :
    stabilizerSubalgebra hk C K hC hK ≤ LieAlgebra.Unitary.su (Fin (2 ^ n)) := by
  intro X hX; obtain ⟨H_stab, hS, rfl⟩ := (mem_stabilizerSubalgebra_iff hk C K hC hK X).mp hX
  exact stabilizerEmbed_mem_su hk hC hK hS

/-- Real Lie algebra isomorphism `su(2 ^ n - 2 ^ k) ≃ₗ⁅ℝ⁆ stabilizerSubalgebra hk C K hC hK`. -/
noncomputable def stabilizerLieEquiv :
    LieAlgebra.Unitary.su (Fin (2 ^ n - 2 ^ k)) ≃ₗ⁅ℝ⁆ stabilizerSubalgebra hk C K hC hK :=
  LieEquiv.ofInjective (stabilizerLieHom hk C K hC hK) fun _ _ hAB ↦
    Subtype.ext (stabilizerEmbed_injective hk hC hK hAB)

/-- Underlying matrix of `stabilizerLieEquiv`. -/
@[simp] theorem coe_stabilizerLieEquiv_apply (x : LieAlgebra.Unitary.su (Fin (2 ^ n - 2 ^ k))) :
    (stabilizerLieEquiv hk C K hC hK x : MatN) = stabilizerEmbed hk C K x.1 :=
  LieEquiv.ofInjective_apply _ _ x

/-- Real Lie algebra homomorphism embedding `su(2 ^ k)` into `Matrix (Fin (2 ^ n))
(Fin (2 ^ n)) ℂ` via `naivePhysicalHamiltonian`. -/
def logicalLieHom : LieAlgebra.Unitary.su (Fin (2 ^ k)) →ₗ⁅ℝ⁆ MatN where
  toFun H_logical := naivePhysicalHamiltonian hk C K H_logical.1
  map_add' A B := naivePhysicalHamiltonian_add hk C K A.1 B.1
  map_smul' r A := naivePhysicalHamiltonian_real_smul hk C K r A.1
  map_lie' {A B} := (naivePhysicalHamiltonian_bracket hk hC hK A.1 B.1).symm

/-- The logical Lie subalgebra `su(C) = C K (su(2^k) ⊕ 0_{2^n - 2^k}) Kᴴ Cᴴ` of `su(2 ^ n)`. -/
noncomputable def logicalSubalgebra : LieSubalgebra ℝ MatN :=
  (logicalLieHom hk C K hC hK).range

/-- Definitional formula for `logicalSubalgebra`. -/
theorem logicalSubalgebra_def :
    logicalSubalgebra hk C K hC hK = (logicalLieHom hk C K hC hK).range := by rfl

/-- Membership characterization for `logicalSubalgebra`. -/
theorem mem_logicalSubalgebra_iff (X : MatN) :
    X ∈ logicalSubalgebra hk C K hC hK ↔
      ∃ H_logical ∈ LieAlgebra.Unitary.su (Fin (2 ^ k)),
        naivePhysicalHamiltonian hk C K H_logical = X := by
  rw [logicalSubalgebra_def, LieHom.mem_range]
  exact ⟨fun ⟨⟨H_logical, hL⟩, hEq⟩ ↦ ⟨H_logical, hL, hEq⟩,
    fun ⟨H_logical, hL, hEq⟩ ↦ ⟨⟨H_logical, hL⟩, hEq⟩⟩

/-- Every element of `logicalSubalgebra` lies in `su(2 ^ n)`. -/
theorem logicalSubalgebra_le_su :
    logicalSubalgebra hk C K hC hK ≤ LieAlgebra.Unitary.su (Fin (2 ^ n)) := by
  intro X hX; obtain ⟨H_logical, hL, rfl⟩ := (mem_logicalSubalgebra_iff hk C K hC hK X).mp hX
  exact naivePhysicalHamiltonian_mem_su hk hC hK hL

/-- Real Lie algebra isomorphism `su(2 ^ k) ≃ₗ⁅ℝ⁆ logicalSubalgebra hk C K hC hK`. -/
noncomputable def logicalLieEquiv :
    LieAlgebra.Unitary.su (Fin (2 ^ k)) ≃ₗ⁅ℝ⁆ logicalSubalgebra hk C K hC hK :=
  LieEquiv.ofInjective (logicalLieHom hk C K hC hK) fun _ _ hAB ↦
    Subtype.ext (naivePhysicalHamiltonian_injective hk hC hK hAB)

/-- Underlying matrix of `logicalLieEquiv`. -/
@[simp] theorem coe_logicalLieEquiv_apply (x : LieAlgebra.Unitary.su (Fin (2 ^ k))) :
    (logicalLieEquiv hk C K hC hK x : MatN) = naivePhysicalHamiltonian hk C K x.1 :=
  LieEquiv.ofInjective_apply _ _ x

end SubalgebraDefs

end Subalgebras

/-! ### Section 2: Logical Action, Commutation, Equivalence, and Maximality -/

section MainTheorems

variable {n k : ℕ} {hk : k ≤ n} {C K : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
local notation "MatK" => Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ
local notation "MatC" => Matrix (Fin (2 ^ n - 2 ^ k)) (Fin (2 ^ n - 2 ^ k)) ℂ
local notation "MatN" => Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ

private lemma conj_directSum_exp_mulVec_code
    (hC : C ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) (hK : IsCodeBasisIsometry hk K)
    (A : MatK) (D : MatC) (ψ : Fin (2 ^ k) → ℂ) :
    NormedSpace.exp (C * K * directSumMatrix hk A D * Kᴴ * Cᴴ) *ᵥ
        (C *ᵥ ketAncillaZero hk ψ) =
      C *ᵥ ketAncillaZero hk (NormedSpace.exp A *ᵥ ψ) := by
  have hCK : C * K ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ :=
    Submonoid.mul_mem _ hC hK.mem_unitaryGroup
  have hconj : C * K * directSumMatrix hk A D * Kᴴ * Cᴴ =
      (C * K) * directSumMatrix hk A D * (C * K)ᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hK_inv : Kᴴ *ᵥ ketAncillaZero hk ψ = ketDirectSumZero hk ψ := by
    rw [← hK.mulVec_ketDirectSumZero ψ]
    exact unitary_conjTranspose_mulVec_cancel hK.mem_unitaryGroup _
  rw [hconj, unitary_conj_exp hCK, directSumMatrix_exp]
  calc ((C * K) * directSumMatrix hk (NormedSpace.exp A) (NormedSpace.exp D) * (C * K)ᴴ) *ᵥ
        (C *ᵥ ketAncillaZero hk ψ)
      = (C * K) *ᵥ (directSumMatrix hk (NormedSpace.exp A) (NormedSpace.exp D) *ᵥ
          (Kᴴ *ᵥ (Cᴴ *ᵥ (C *ᵥ ketAncillaZero hk ψ)))) := by
        simp only [Matrix.conjTranspose_mul, ← Matrix.mulVec_mulVec]
    _ = C *ᵥ (K *ᵥ ketDirectSumZero hk (NormedSpace.exp A *ᵥ ψ)) := by
        rw [unitary_conjTranspose_mulVec_cancel hC, hK_inv,
          directSumMatrix_mulVec_ketDirectSumZero, Matrix.mulVec_mulVec]
    _ = C *ᵥ ketAncillaZero hk (NormedSpace.exp A *ᵥ ψ) := by rw [hK.mulVec_ketDirectSumZero]

/-- Correctness of the naive implementation: exponentiating `naivePhysicalHamiltonian hk C K
H_logical` acts on any encoded state `C *ᵥ ketAncillaZero hk ψ` as `NormedSpace.exp H_logical`
on the logical register. -/
theorem naive_implementation_correct
    (hC : C ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) (hK : IsCodeBasisIsometry hk K)
    (H_logical : MatK) (ψ : Fin (2 ^ k) → ℂ) :
    NormedSpace.exp (naivePhysicalHamiltonian hk C K H_logical) *ᵥ
        (C *ᵥ ketAncillaZero hk ψ) =
      C *ᵥ ketAncillaZero hk (NormedSpace.exp H_logical *ᵥ ψ) :=
  conj_directSum_exp_mulVec_code hC hK H_logical 0 ψ

/-- Exponentiating `stabilizerEmbed hk C K D` acts trivially on every encoded state. -/
theorem exp_stabilizerEmbed_mulVec_code
    (hC : C ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) (hK : IsCodeBasisIsometry hk K)
    (D : MatC) (ψ : Fin (2 ^ k) → ℂ) :
    NormedSpace.exp (stabilizerEmbed hk C K D) *ᵥ (C *ᵥ ketAncillaZero hk ψ) =
      C *ᵥ ketAncillaZero hk ψ := by
  rw [stabilizerEmbed_def]; simpa using conj_directSum_exp_mulVec_code hC hK 0 D ψ

/-- Any element of `logicalSubalgebra` and any element of `stabilizerSubalgebra` multiply to
zero. -/
theorem logical_mul_stabilizer_eq_zero
    {hC : C ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ}
    {hK : K ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ} {X Y : MatN}
    (hX : X ∈ logicalSubalgebra hk C K hC hK)
    (hY : Y ∈ stabilizerSubalgebra hk C K hC hK) : X * Y = 0 := by
  obtain ⟨H_logical, -, rfl⟩ := (mem_logicalSubalgebra_iff hk C K hC hK X).mp hX
  obtain ⟨H_stab, -, rfl⟩ := (mem_stabilizerSubalgebra_iff hk C K hC hK Y).mp hY
  rw [naivePhysicalHamiltonian_eq_conj, stabilizerEmbed_eq_conj,
    unitary_conj_mul (Submonoid.mul_mem _ hC hK),
    (directSumMatrix_mul_comm_zero hk H_logical H_stab).1, Matrix.mul_zero, Matrix.zero_mul]

/-- Any element of `stabilizerSubalgebra` and any element of `logicalSubalgebra` multiply to
zero. -/
theorem stabilizer_mul_logical_eq_zero
    {hC : C ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ}
    {hK : K ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ} {X Y : MatN}
    (hX : X ∈ logicalSubalgebra hk C K hC hK)
    (hY : Y ∈ stabilizerSubalgebra hk C K hC hK) : Y * X = 0 := by
  obtain ⟨H_logical, -, rfl⟩ := (mem_logicalSubalgebra_iff hk C K hC hK X).mp hX
  obtain ⟨H_stab, -, rfl⟩ := (mem_stabilizerSubalgebra_iff hk C K hC hK Y).mp hY
  rw [naivePhysicalHamiltonian_eq_conj, stabilizerEmbed_eq_conj,
    unitary_conj_mul (Submonoid.mul_mem _ hC hK),
    show directSumMatrix hk 0 H_stab * directSumMatrix hk H_logical 0 = 0 by
      rw [directSumMatrix_mul, Matrix.zero_mul, Matrix.mul_zero, directSumMatrix_zero],
    Matrix.mul_zero, Matrix.zero_mul]

/-- Elements of the logical and stabilizer subalgebras commute, have vanishing Lie bracket, and
satisfy `exp (X + Y) = exp X * exp Y`. -/
theorem logical_commutes_with_stabilizer
    {hC : C ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ}
    {hK : K ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ} {X Y : MatN}
    (hX : X ∈ logicalSubalgebra hk C K hC hK)
    (hY : Y ∈ stabilizerSubalgebra hk C K hC hK) :
    X * Y = Y * X ∧ ⁅X, Y⁆ = 0 ∧
      NormedSpace.exp (X + Y) = NormedSpace.exp X * NormedSpace.exp Y := by
  have hXY := logical_mul_stabilizer_eq_zero hX hY
  have hYX := stabilizer_mul_logical_eq_zero hX hY
  have hcomm : Commute X Y := hXY.trans hYX.symm
  refine ⟨hcomm, ?_, Matrix.exp_add_of_commute X Y hcomm⟩
  change X * Y - Y * X = 0; rw [hXY, hYX, sub_self]

/-- Unconditional sufficiency direction of stabilizer equivalence: adding any element of the
stabilizer subalgebra preserves membership in `su(2 ^ n)` and preserves the codespace action of
`NormedSpace.exp`. -/
theorem stabilizer_equivalence_sufficient
    (hC : C ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) (hK : IsCodeBasisIsometry hk K)
    {H_logical : MatK} (hL : H_logical ∈ LieAlgebra.Unitary.su (Fin (2 ^ k)))
    {H_stab : MatC} (hS : H_stab ∈ LieAlgebra.Unitary.su (Fin (2 ^ n - 2 ^ k)))
    {H : MatN}
    (hH : H = naivePhysicalHamiltonian hk C K H_logical + stabilizerEmbed hk C K H_stab) :
    H ∈ LieAlgebra.Unitary.su (Fin (2 ^ n)) ∧
      ∀ ψ : Fin (2 ^ k) → ℂ,
        NormedSpace.exp H *ᵥ (C *ᵥ ketAncillaZero hk ψ) =
          NormedSpace.exp (naivePhysicalHamiltonian hk C K H_logical) *ᵥ
            (C *ᵥ ketAncillaZero hk ψ) := by
  have hKu := hK.mem_unitaryGroup
  have hX : naivePhysicalHamiltonian hk C K H_logical ∈ logicalSubalgebra hk C K hC hKu :=
    (mem_logicalSubalgebra_iff hk C K hC hKu _).mpr ⟨H_logical, hL, rfl⟩
  have hY : stabilizerEmbed hk C K H_stab ∈ stabilizerSubalgebra hk C K hC hKu :=
    (mem_stabilizerSubalgebra_iff hk C K hC hKu _).mpr ⟨H_stab, hS, rfl⟩
  refine ⟨?_, fun ψ ↦ ?_⟩
  · rw [hH]; exact (LieAlgebra.Unitary.su _).add_mem
      (logicalSubalgebra_le_su hk C K hC hKu hX) (stabilizerSubalgebra_le_su hk C K hC hKu hY)
  · rw [hH, (logical_commutes_with_stabilizer hX hY).2.2, ← Matrix.mulVec_mulVec,
      exp_stabilizerEmbed_mulVec_code hC hK H_stab ψ]

/-- Block-sum characterization when `H ∈ su(2 ^ n)` has the same logical diagonal block
`H_logical ∈ su(2 ^ k)`: the complement block `D` lies in `su(2 ^ n - 2 ^ k)` and `H` is the sum
of the naive logical Hamiltonian and the stabilizer embedding of `D`. -/
theorem stabilizer_equivalence_of_same_logical_block
    (hC : C ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (hK : K ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    {H_logical : MatK} (hL : H_logical ∈ LieAlgebra.Unitary.su (Fin (2 ^ k)))
    {D : MatC} {H : MatN} (hH : H ∈ LieAlgebra.Unitary.su (Fin (2 ^ n)))
    (hblock : H = C * K * directSumMatrix hk H_logical D * Kᴴ * Cᴴ) :
    D ∈ LieAlgebra.Unitary.su (Fin (2 ^ n - 2 ^ k)) ∧
      H = naivePhysicalHamiltonian hk C K H_logical + stabilizerEmbed hk C K D := by
  have hCK : C * K ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ := Submonoid.mul_mem _ hC hK
  have hblock' : H = (C * K) * directSumMatrix hk H_logical D * (C * K)ᴴ := by
    simpa only [Matrix.conjTranspose_mul, Matrix.mul_assoc] using hblock
  have hsu : directSumMatrix hk H_logical D ∈ LieAlgebra.Unitary.su (Fin (2 ^ n)) :=
    (unitary_conj_mem_su_iff hCK _).mp (hblock' ▸ hH)
  obtain ⟨-, hDskew, htr⟩ := (directSumMatrix_mem_su_iff hk H_logical D).mp hsu
  have hD : D ∈ LieAlgebra.Unitary.su (Fin (2 ^ n - 2 ^ k)) := by
    rw [LieAlgebra.Unitary.mem_su]; refine ⟨hDskew, ?_⟩
    rw [LieAlgebra.Unitary.trace_eq_zero_of_mem_su hL, zero_add] at htr; exact htr
  refine ⟨hD, ?_⟩
  rw [hblock', naivePhysicalHamiltonian_eq_conj, stabilizerEmbed_eq_conj]
  calc (C * K) * directSumMatrix hk H_logical D * (C * K)ᴴ
      = (C * K) * (directSumMatrix hk H_logical 0 + directSumMatrix hk 0 D) * (C * K)ᴴ := by
        rw [directSumMatrix_add, add_zero, zero_add]
    _ = (C * K) * directSumMatrix hk H_logical 0 * (C * K)ᴴ +
          (C * K) * directSumMatrix hk 0 D * (C * K)ᴴ := by rw [Matrix.mul_add, Matrix.add_mul]

/-- Repaired stabilizer equivalence under the principal-branch spectral bound `‖A‖ < π` and
`‖H_logical‖ < π` in the `ℓ²` operator norm: a block-diagonal `H ∈ su(2 ^ n)` has the same
codespace exponential action as `H_logical ∈ su(2 ^ k)` if and only if `H = H_naive + H_stab` for
some `H_stab ∈ su(2 ^ n - 2 ^ k)`. -/
theorem stabilizer_equivalence_of_norm_lt_pi
    (hC : C ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) (hK : IsCodeBasisIsometry hk K)
    {H_logical : MatK} (hL : H_logical ∈ LieAlgebra.Unitary.su (Fin (2 ^ k)))
    {A : MatK} {D : MatC} {H : MatN}
    (hH : H ∈ LieAlgebra.Unitary.su (Fin (2 ^ n)))
    (hblock : H = C * K * directSumMatrix hk A D * Kᴴ * Cᴴ)
    (hAnorm : ‖A‖ < Real.pi) (hLnorm : ‖H_logical‖ < Real.pi) :
    (∀ ψ : Fin (2 ^ k) → ℂ,
      NormedSpace.exp H *ᵥ (C *ᵥ ketAncillaZero hk ψ) =
        NormedSpace.exp (naivePhysicalHamiltonian hk C K H_logical) *ᵥ
          (C *ᵥ ketAncillaZero hk ψ)) ↔
      ∃ H_stab ∈ LieAlgebra.Unitary.su (Fin (2 ^ n - 2 ^ k)),
        H = naivePhysicalHamiltonian hk C K H_logical + stabilizerEmbed hk C K H_stab := by
  constructor
  · intro heq
    have hKu := hK.mem_unitaryGroup
    have hCK : C * K ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ := Submonoid.mul_mem _ hC hKu
    have hblock' : H = (C * K) * directSumMatrix hk A D * (C * K)ᴴ := by
      simpa only [Matrix.conjTranspose_mul, Matrix.mul_assoc] using hblock
    obtain ⟨hAskew, -, -⟩ := (directSumMatrix_mem_su_iff hk A D).mp
      ((unitary_conj_mem_su_iff hCK _).mp (hblock' ▸ hH))
    have hexp_eq : NormedSpace.exp A = NormedSpace.exp H_logical := by
      ext i j; have hψ := heq (Pi.single j 1)
      rw [hblock, conj_directSum_exp_mulVec_code hC hK A D (Pi.single j 1),
        naive_implementation_correct hC hK H_logical (Pi.single j 1)] at hψ
      have hC_inj : Function.Injective (fun v : Fin (2 ^ n) → ℂ ↦ C *ᵥ v) := fun v w hvw ↦
        (unitary_conjTranspose_mulVec_cancel hC v).symm.trans
          ((congrArg (Cᴴ *ᵥ ·) hvw).trans (unitary_conjTranspose_mulVec_cancel hC w))
      simpa [Matrix.mulVec_single_one] using congrFun (ketAncillaZero_injective hk (hC_inj hψ)) i
    have hA_eq : A = H_logical := exp_inj_on_skewHermitian_ball_pi
      hAskew (LieAlgebra.Unitary.conjTranspose_eq_neg_of_mem_su hL) hAnorm hLnorm hexp_eq
    subst hA_eq
    obtain ⟨hD, hsum⟩ := stabilizer_equivalence_of_same_logical_block hC hKu hL hH hblock
    exact ⟨D, hD, hsum⟩
  · rintro ⟨H_stab, hS, hsum⟩; exact (stabilizer_equivalence_sufficient hC hK hL hS hsum).2

private lemma unitary_block_one_of_fixes_inl {V : MatN}
    (hV_unit : V ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (hV_fix : ∀ ψ : Fin (2 ^ k) → ℂ, V *ᵥ ketDirectSumZero hk ψ = ketDirectSumZero hk ψ) :
    ∃ D : MatC, V = directSumMatrix hk 1 D := by
  have hcol : ∀ j : Fin (2 ^ k),
      V *ᵥ Pi.single (directSumEquiv n k hk (Sum.inl j)) 1 =
        Pi.single (directSumEquiv n k hk (Sum.inl j)) 1 := fun j ↦ by
    have hsingle : ketDirectSumZero hk (Pi.single j 1) =
        Pi.single (directSumEquiv n k hk (Sum.inl j)) 1 := by
      ext r; obtain ⟨s | l, rfl⟩ := (directSumEquiv n k hk).surjective r
      · simp [Pi.single_apply]
      · have hne : directSumEquiv n k hk (Sum.inr l) ≠ directSumEquiv n k hk (Sum.inl j) :=
          fun h ↦ Sum.inr_ne_inl ((directSumEquiv n k hk).injective h)
        simp [hne]
    rw [← hsingle, hV_fix]
  have hV11 : ∀ i j : Fin (2 ^ k),
      V (directSumEquiv n k hk (Sum.inl i)) (directSumEquiv n k hk (Sum.inl j)) =
        (1 : MatK) i j := fun i j ↦ by
    simpa [Matrix.mulVec_single_one, Pi.single_apply, Matrix.one_apply] using
      congrFun (hcol j) (directSumEquiv n k hk (Sum.inl i))
  have hV21 : ∀ (l : Fin (2 ^ n - 2 ^ k)) (j : Fin (2 ^ k)),
      V (directSumEquiv n k hk (Sum.inr l)) (directSumEquiv n k hk (Sum.inl j)) = 0 := fun l j ↦ by
    have hne : directSumEquiv n k hk (Sum.inr l) ≠ directSumEquiv n k hk (Sum.inl j) :=
      fun h ↦ Sum.inr_ne_inl ((directSumEquiv n k hk).injective h)
    simpa [Matrix.mulVec_single_one, Pi.single_apply, hne] using
      congrFun (hcol j) (directSumEquiv n k hk (Sum.inr l))
  have hV12 : ∀ (j : Fin (2 ^ k)) (l : Fin (2 ^ n - 2 ^ k)),
      V (directSumEquiv n k hk (Sum.inl j)) (directSumEquiv n k hk (Sum.inr l)) = 0 := by
    intro j l
    have horth : (Vᴴ * V) (directSumEquiv n k hk (Sum.inl j))
        (directSumEquiv n k hk (Sum.inr l)) = 0 := by
      rw [unitary_conjTranspose_mul hV_unit, Matrix.one_apply_ne]
      exact fun h ↦ Sum.inl_ne_inr ((directSumEquiv n k hk).injective h)
    rw [Matrix.mul_apply, ← Equiv.sum_comp (directSumEquiv n k hk), Fintype.sum_sum_type] at horth
    have hsum1 : ∑ i : Fin (2 ^ k),
        Vᴴ (directSumEquiv n k hk (Sum.inl j)) (directSumEquiv n k hk (Sum.inl i)) *
          V (directSumEquiv n k hk (Sum.inl i)) (directSumEquiv n k hk (Sum.inr l)) =
        V (directSumEquiv n k hk (Sum.inl j)) (directSumEquiv n k hk (Sum.inr l)) := by
      rw [Finset.sum_eq_single j]
      · simp [Matrix.conjTranspose_apply, hV11 j j]
      · intro i _ hij; simp [Matrix.conjTranspose_apply, hV11 i j, Matrix.one_apply_ne hij]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    have hsum2 : ∑ l' : Fin (2 ^ n - 2 ^ k),
        Vᴴ (directSumEquiv n k hk (Sum.inl j)) (directSumEquiv n k hk (Sum.inr l')) *
          V (directSumEquiv n k hk (Sum.inr l')) (directSumEquiv n k hk (Sum.inr l)) = 0 :=
      Finset.sum_eq_zero fun l' _ ↦ by simp [Matrix.conjTranspose_apply, hV21 l' j]
    rw [hsum1, hsum2, add_zero] at horth; exact horth
  let D : MatC :=
    fun l₁ l₂ ↦ V (directSumEquiv n k hk (Sum.inr l₁)) (directSumEquiv n k hk (Sum.inr l₂))
  refine ⟨D, directSumMatrix_ext n k hk
    (fun i j ↦ ?_) (fun i l ↦ ?_) (fun l j ↦ ?_) (fun l₁ l₂ ↦ ?_)⟩
  · exact (hV11 i j).trans (directSumMatrix_apply_inl_inl hk 1 D i j).symm
  · exact (hV12 i l).trans (directSumMatrix_apply_inl_inr hk 1 D i l).symm
  · exact (hV21 l j).trans (directSumMatrix_apply_inr_inl hk 1 D l j).symm
  · exact (directSumMatrix_apply_inr_inr hk 1 D l₁ l₂).symm

/-- A unitary matrix `U ∈ U(2 ^ n)` acts trivially on `codeSubspace hk C` if and only if
`Kᴴ * Cᴴ * U * C * K` has block form `1 ⊕ D`. -/
theorem mem_unitaryGroup_acts_trivially_iff_block {U : MatN}
    (hC : C ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) (hK : IsCodeBasisIsometry hk K)
    (hU : U ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) :
    (∀ ψ : Fin (2 ^ k) → ℂ, U *ᵥ (C *ᵥ ketAncillaZero hk ψ) = C *ᵥ ketAncillaZero hk ψ) ↔
      ∃ D : MatC, Kᴴ * Cᴴ * U * C * K = directSumMatrix hk 1 D := by
  have hKu := hK.mem_unitaryGroup
  have hCK : C * K ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ := Submonoid.mul_mem _ hC hKu
  have hV_eq : Kᴴ * Cᴴ * U * C * K = (C * K)ᴴ * U * (C * K) := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  constructor
  · intro hact
    have hV_unit : Kᴴ * Cᴴ * U * C * K ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ := by
      rw [hV_eq]
      exact Submonoid.mul_mem _ (Submonoid.mul_mem _ (unitary_conjTranspose_mem hCK) hU) hCK
    refine unitary_block_one_of_fixes_inl hV_unit fun ψ ↦ ?_
    calc (Kᴴ * Cᴴ * U * C * K) *ᵥ ketDirectSumZero hk ψ
        = Kᴴ *ᵥ (Cᴴ *ᵥ (U *ᵥ (C *ᵥ (K *ᵥ ketDirectSumZero hk ψ)))) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = ketDirectSumZero hk ψ := by
          rw [hK.mulVec_ketDirectSumZero ψ, hact ψ, unitary_conjTranspose_mulVec_cancel hC,
            ← hK.mulVec_ketDirectSumZero ψ, unitary_conjTranspose_mulVec_cancel hKu]
  · rintro ⟨D, hD⟩ ψ
    have hU_eq : U = (C * K) * directSumMatrix hk 1 D * (C * K)ᴴ := by
      calc U = (C * K) * ((C * K)ᴴ * U * (C * K)) * (C * K)ᴴ :=
            (unitary_conj_cancel_right hCK U).symm
        _ = (C * K) * directSumMatrix hk 1 D * (C * K)ᴴ := by rw [← hV_eq, hD]
    rw [hU_eq]
    calc ((C * K) * directSumMatrix hk 1 D * (C * K)ᴴ) *ᵥ (C *ᵥ ketAncillaZero hk ψ)
        = (C * K) *ᵥ (directSumMatrix hk 1 D *ᵥ
            (Kᴴ *ᵥ (Cᴴ *ᵥ (C *ᵥ ketAncillaZero hk ψ)))) := by
          simp only [Matrix.conjTranspose_mul, ← Matrix.mulVec_mulVec]
      _ = C *ᵥ ketAncillaZero hk ψ := by
          rw [unitary_conjTranspose_mulVec_cancel hC, ← hK.mulVec_ketDirectSumZero ψ,
            unitary_conjTranspose_mulVec_cancel hKu, directSumMatrix_mulVec_ketDirectSumZero,
            Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hK.mulVec_ketDirectSumZero ψ]

/-- Every element `X ∈ stabilizerSubalgebra` exponentiates into `SU(2 ^ n)` with block form
`Kᴴ * Cᴴ * exp X * C * K = 1 ⊕ D`. -/
theorem stabilizerSubalgebra_exp_mem_su_and_block
    (hC : C ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (hK : K ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) {X : MatN}
    (hX : X ∈ (stabilizerSubalgebra hk C K hC hK).toSubmodule) :
    NormedSpace.exp X ∈ Matrix.specialUnitaryGroup (Fin (2 ^ n)) ℂ ∧
      ∃ D : MatC, Kᴴ * Cᴴ * NormedSpace.exp X * C * K = directSumMatrix hk 1 D := by
  have hsu : X ∈ LieAlgebra.Unitary.su (Fin (2 ^ n)) := stabilizerSubalgebra_le_su hk C K hC hK hX
  refine ⟨Matrix.exp_mem_specialUnitaryGroup_of_conjTranspose_eq_neg_of_trace_eq_zero
    (LieAlgebra.Unitary.conjTranspose_eq_neg_of_mem_su hsu)
    (LieAlgebra.Unitary.trace_eq_zero_of_mem_su hsu), ?_⟩
  obtain ⟨H_stab, -, rfl⟩ := (mem_stabilizerSubalgebra_iff hk C K hC hK X).mp hX
  have hCK : C * K ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ := Submonoid.mul_mem _ hC hK
  refine ⟨NormedSpace.exp H_stab, ?_⟩
  rw [stabilizerEmbed_eq_conj, unitary_conj_exp hCK, directSumMatrix_exp, NormedSpace.exp_zero]
  have hconj : Kᴴ * Cᴴ * ((C * K) * directSumMatrix hk 1 (NormedSpace.exp H_stab) * (C * K)ᴴ) *
      C * K = (C * K)ᴴ * ((C * K) * directSumMatrix hk 1 (NormedSpace.exp H_stab) * (C * K)ᴴ) *
      (C * K) := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [hconj, unitary_conj_cancel_left hCK]

/-- Maximality of the stabilizer subalgebra: any real vector subspace `W` of `Matrix (Fin (2 ^ n))
(Fin (2 ^ n)) ℂ` whose elements exponentiate into `SU(2 ^ n)` with block form
`Kᴴ * Cᴴ * exp X * C * K = 1 ⊕ D` is contained in
`(stabilizerSubalgebra hk C K hC hK).toSubmodule`. -/
theorem stabilizerSubalgebra_is_maximal_subspace
    (hC : C ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (hK : K ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) (W : Submodule ℝ MatN)
    (hSU : ∀ X ∈ W, NormedSpace.exp X ∈ Matrix.specialUnitaryGroup (Fin (2 ^ n)) ℂ)
    (hBlock : ∀ X ∈ W, ∃ D : MatC,
      Kᴴ * Cᴴ * NormedSpace.exp X * C * K = directSumMatrix hk 1 D) :
    W ≤ (stabilizerSubalgebra hk C K hC hK).toSubmodule := by
  let : NormedAlgebra ℝ MatN := Matrix.l2OpNormedAlgebraReal
  have hCK : C * K ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ := Submonoid.mul_mem _ hC hK
  intro X hX
  have hX_su : X ∈ LieAlgebra.Unitary.su (Fin (2 ^ n)) := by
    rw [LieAlgebra.Unitary.mem_su,
      ← Matrix.forall_exp_smul_mem_specialUnitaryGroup_iff_conjTranspose_eq_neg_and_trace_eq_zero]
    exact fun t ↦ hSU (t • X) (W.smul_mem t hX)
  set Y : MatN := Kᴴ * Cᴴ * X * C * K
  have hY_eq : Y = (C * K)ᴴ * X * (C * K) := by
    simp only [Y, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hX_from_Y : X = (C * K) * Y * (C * K)ᴴ := by rw [hY_eq, unitary_conj_cancel_right hCK]
  have hY_su : Y ∈ LieAlgebra.Unitary.su (Fin (2 ^ n)) :=
    (unitary_conj_mem_su_iff hCK Y).mp (hX_from_Y ▸ hX_su)
  have hexp_tY : ∀ t : ℝ, ∃ D : MatC, NormedSpace.exp (t • Y) = directSumMatrix hk 1 D := fun t ↦ by
    obtain ⟨D, hD⟩ := hBlock (t • X) (W.smul_mem t hX)
    refine ⟨D, ?_⟩
    have hconj : t • Y = (C * K)ᴴ * (t • X) * (C * K)ᴴᴴ := by
      rw [Matrix.conjTranspose_conjTranspose, hY_eq, Matrix.mul_smul, Matrix.smul_mul]
    rw [hconj, unitary_conj_exp (unitary_conjTranspose_mem hCK),
      Matrix.conjTranspose_conjTranspose]
    simpa only [Matrix.conjTranspose_mul, Matrix.mul_assoc] using hD
  have hderiv_zero : ∀ p q : Fin (2 ^ n),
      (∀ t : ℝ, NormedSpace.exp (t • Y) p q = NormedSpace.exp ((0 : ℝ) • Y) p q) → Y p q = 0 := by
    intro p q hconst
    let ev : MatN →L[ℝ] ℂ := LinearMap.mkContinuous
      (LinearMap.restrictScalars ℝ (Matrix.entryLinearMap ℂ ℂ p q)) 1
      fun M ↦ by simpa using Matrix.norm_apply_le_l2_opNorm M p q
    have h1 : HasDerivAt (fun t : ℝ ↦ ev (NormedSpace.exp (t • Y))) (ev Y) 0 := by
      change HasDerivAt (⇑ev ∘ fun t : ℝ ↦ NormedSpace.exp (t • Y)) (ev Y) 0
      simpa using ev.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_exp_smul_const Y (0 : ℝ))
    have h2 : HasDerivAt (fun t : ℝ ↦ ev (NormedSpace.exp (t • Y))) 0 0 := by
      simpa [ev, hconst] using hasDerivAt_const (0 : ℝ) (NormedSpace.exp ((0 : ℝ) • Y) p q)
    exact h1.unique h2
  have hY_off : ∀ p q : Fin (2 ^ n),
      (∀ D : MatC, directSumMatrix hk 1 D p q = if p = q then 1 else 0) → Y p q = 0 :=
    fun p q hD ↦ hderiv_zero p q fun t ↦ by
      obtain ⟨Dt, hDt⟩ := hexp_tY t; obtain ⟨D0, hD0⟩ := hexp_tY 0; rw [hDt, hD0, hD Dt, hD D0]
  set H_stab : MatC :=
    fun l₁ l₂ ↦ Y (directSumEquiv n k hk (Sum.inr l₁)) (directSumEquiv n k hk (Sum.inr l₂))
  have hY_block : Y = directSumMatrix hk 0 H_stab := by
    apply directSumMatrix_ext n k hk
    · intro i j; exact (hY_off _ _ fun D ↦ by simp [Matrix.one_apply]).trans
        (directSumMatrix_apply_inl_inl hk 0 H_stab i j).symm
    · intro i l; exact (hY_off _ _ fun D ↦ by
        simp [(directSumEquiv n k hk).injective.ne Sum.inl_ne_inr]).trans
        (directSumMatrix_apply_inl_inr hk 0 H_stab i l).symm
    · intro l j; exact (hY_off _ _ fun D ↦ by
        simp [(directSumEquiv n k hk).injective.ne Sum.inr_ne_inl]).trans
        (directSumMatrix_apply_inr_inl hk 0 H_stab l j).symm
    · intro l₁ l₂; exact (directSumMatrix_apply_inr_inr hk 0 H_stab l₁ l₂).symm
  have hS : H_stab ∈ LieAlgebra.Unitary.su (Fin (2 ^ n - 2 ^ k)) := by
    obtain ⟨-, hDskew, htr⟩ := (directSumMatrix_mem_su_iff hk 0 H_stab).mp (hY_block ▸ hY_su)
    rw [LieAlgebra.Unitary.mem_su]; exact ⟨hDskew, by simpa using htr⟩
  rw [LieSubalgebra.mem_toSubmodule, mem_stabilizerSubalgebra_iff]
  exact ⟨H_stab, hS, by rw [stabilizerEmbed_eq_conj, ← hY_block, ← hX_from_Y]⟩

/-- Maximality of the stabilizer subalgebra formulated directly via trivial codespace action:
any real vector subspace `W` of `Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ` whose elements exponentiate
into `SU(2 ^ n)` and act as the identity on `codeSubspace hk C` is contained in
`(stabilizerSubalgebra hk C K hC hK.mem_unitaryGroup).toSubmodule`. -/
theorem stabilizerSubalgebra_is_maximal_codespace_fixing_subspace
    (hC : C ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) (hK : IsCodeBasisIsometry hk K)
    (W : Submodule ℝ MatN)
    (hSU : ∀ X ∈ W, NormedSpace.exp X ∈ Matrix.specialUnitaryGroup (Fin (2 ^ n)) ℂ)
    (hFix : ∀ X ∈ W, ∀ ψ : Fin (2 ^ k) → ℂ,
      NormedSpace.exp X *ᵥ (C *ᵥ ketAncillaZero hk ψ) = C *ᵥ ketAncillaZero hk ψ) :
    W ≤ (stabilizerSubalgebra hk C K hC hK.mem_unitaryGroup).toSubmodule :=
  stabilizerSubalgebra_is_maximal_subspace hC hK.mem_unitaryGroup W hSU fun X hX ↦
    (mem_unitaryGroup_acts_trivially_iff_block hC hK (hSU X hX).1).mp (hFix X hX)

/-- Maximality of the stabilizer subalgebra among subspaces `W ≤ su(2 ^ n)` whose exponentials act
trivially on `codeSubspace hk C`. -/
theorem stabilizerSubalgebra_is_maximal_su_subspace
    (hC : C ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) (hK : IsCodeBasisIsometry hk K)
    (W : Submodule ℝ MatN)
    (hW_su : W ≤ (LieAlgebra.Unitary.su (Fin (2 ^ n))).toSubmodule)
    (hFix : ∀ X ∈ W, ∀ ψ : Fin (2 ^ k) → ℂ,
      NormedSpace.exp X *ᵥ (C *ᵥ ketAncillaZero hk ψ) = C *ᵥ ketAncillaZero hk ψ) :
    W ≤ (stabilizerSubalgebra hk C K hC hK.mem_unitaryGroup).toSubmodule :=
  stabilizerSubalgebra_is_maximal_codespace_fixing_subspace hC hK W
    (fun _ hX ↦
      let hsu := hW_su hX
      Matrix.exp_mem_specialUnitaryGroup_of_conjTranspose_eq_neg_of_trace_eq_zero
        (LieAlgebra.Unitary.conjTranspose_eq_neg_of_mem_su hsu)
        (LieAlgebra.Unitary.trace_eq_zero_of_mem_su hsu))
    hFix

end MainTheorems

end Papers.arxiv_2604_25042
