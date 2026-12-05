module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simran Sain, Siddharth Dwivedi,
   "Large-party limit of topological entanglement entropy in Chern-Simons theory",
   arXiv:2601.00406 (v1), https://arxiv.org/abs/2601.00406, DOI:
   https://doi.org/10.1007/JHEP05(2026)295. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.ModularTensorExtension.ModularCategory
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.InformationTheory.QuantumEntropy.Multipartite
public import PaperLib.InformationTheory.Entropy.Tsallis
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import TauCeti.Analysis.CStarAlgebra.QuantumSpin.LocalAlgebra

import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Torus Link States, Basis Change, and Reduced Density Matrices

Formalization under standard Lean axioms of the generic $d$-party torus link state
$\ket{T_{dm, dn}}$ from Section 2 and Section 2.1 (Eqs. (2.3)–(2.12)) of Sain and Dwivedi
(`arXiv:2601.00406v1`), together with a counterexample showing that $\rho_{\mathrm{total}}$
claimed diagonal in line 161 is not diagonal whenever at least two sectors are nonzero.
-/

public section

noncomputable section

namespace Papers.arxiv_2601_00406

open CategoryTheory Matrix
open scoped BigOperators ComplexOrder Kronecker

/-! ### 1. Unitary Modular S-Matrix -/

section UnitarySMatrix

variable {I : Type*} [Fintype I] [DecidableEq I] (M : ModularFusionRing I)

/-- The unitary modular $S$-matrix $\mathcal{S} = D^{-1/2} S$. -/
def unitarySMatrix : Matrix I I ℂ := ((Real.sqrt M.globalDim : ℂ)⁻¹) • M.sMatrix

/-- Definitional unfolding of `unitarySMatrix`. -/
theorem unitarySMatrix_def :
    unitarySMatrix M = ((Real.sqrt M.globalDim : ℂ)⁻¹) • M.sMatrix := by rfl

/-- Entrywise evaluation of `unitarySMatrix`. -/
@[simp] theorem unitarySMatrix_apply (i j : I) :
    unitarySMatrix M i j = (Real.sqrt M.globalDim : ℂ)⁻¹ * M.sMatrix i j := by rfl

/-- Symmetry of the unitary modular $S$-matrix: $\mathcal{S}_{ij} = \mathcal{S}_{ji}$. -/
theorem unitarySMatrix_symm (i j : I) : unitarySMatrix M i j = unitarySMatrix M j i := by
  simp [M.sMatrix_symm i j]

/-- Transpose symmetry `(unitarySMatrix M)ᵀ = unitarySMatrix M`. -/
theorem unitarySMatrix_transpose : (unitarySMatrix M)ᵀ = unitarySMatrix M := by
  ext i j; exact unitarySMatrix_symm M j i

/-- Right unitarity of the unitary modular $S$-matrix: $\mathcal{S} \mathcal{S}^\dagger = I$. -/
theorem unitarySMatrix_mul_conjTranspose : unitarySMatrix M * (unitarySMatrix M)ᴴ = 1 := by
  have hsq : (Real.sqrt M.globalDim : ℂ) * (Real.sqrt M.globalDim : ℂ) = (M.globalDim : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt M.globalDim_pos.le
  have hD0 : (M.globalDim : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr M.globalDim_ne_zero
  have hstar : star (Real.sqrt M.globalDim : ℂ)⁻¹ = (Real.sqrt M.globalDim : ℂ)⁻¹ := by simp
  rw [unitarySMatrix_def, Matrix.conjTranspose_smul, hstar, Matrix.smul_mul, Matrix.mul_smul,
    M.sMatrix_mul_conjTranspose, smul_smul, smul_smul, ← mul_inv, hsq, inv_mul_cancel₀ hD0,
    one_smul]

/-- Left unitarity of the unitary modular $S$-matrix: $\mathcal{S}^\dagger \mathcal{S} = I$. -/
theorem unitarySMatrix_conjTranspose_mul_self : (unitarySMatrix M)ᴴ * unitarySMatrix M = 1 := by
  have hHT : (unitarySMatrix M)ᴴᵀ = (unitarySMatrix M)ᴴ := by
    ext i j; simp only [Matrix.transpose_apply, Matrix.conjTranspose_apply]
    rw [unitarySMatrix_symm M j i]
  have hT : (unitarySMatrix M * (unitarySMatrix M)ᴴ)ᵀ =
      (unitarySMatrix M)ᴴ * unitarySMatrix M := by
    rw [Matrix.transpose_mul, hHT, unitarySMatrix_transpose]
  rw [← hT, unitarySMatrix_mul_conjTranspose, Matrix.transpose_one]

/-- Exact formula $\mathcal{S}_{00} = (\sqrt{\dim(M)})^{-1}$. -/
theorem unitarySMatrix_unit_unit :
    unitarySMatrix M M.unit M.unit = ((Real.sqrt M.globalDim)⁻¹ : ℂ) := by
  simp [unitarySMatrix_apply, M.sMatrix_unit_left, M.qdim_unit]

/-- Positivity of $\mathcal{S}_{00}$. -/
theorem unitarySMatrix_unit_unit_pos : 0 < (unitarySMatrix M M.unit M.unit).re := by
  rw [unitarySMatrix_unit_unit, ← Complex.ofReal_inv, Complex.ofReal_re]
  exact inv_pos.mpr (Real.sqrt_pos.mpr M.globalDim_pos)

/-- Nonvanishing of $\mathcal{S}_{00}$. -/
theorem unitarySMatrix_unit_unit_ne_zero : unitarySMatrix M M.unit M.unit ≠ 0 := by
  intro h; have hpos := unitarySMatrix_unit_unit_pos M
  rw [h, Complex.zero_re] at hpos; exact lt_irrefl 0 hpos

/-- Scaling relation $\mathcal{S}_{0P} = \mathcal{S}_{00} \cdot \dim_q P$. -/
theorem unitarySMatrix_unit_left (P : I) :
    unitarySMatrix M M.unit P = unitarySMatrix M M.unit M.unit * (M.qdim P : ℂ) := by
  rw [unitarySMatrix_apply, M.sMatrix_unit_left P, unitarySMatrix_unit_unit]

/-- Column scaling relation $\mathcal{S}_{P0} = \mathcal{S}_{00} \cdot \dim_q P$. -/
theorem unitarySMatrix_unit_right (P : I) :
    unitarySMatrix M P M.unit = unitarySMatrix M M.unit M.unit * (M.qdim P : ℂ) := by
  rw [unitarySMatrix_symm, unitarySMatrix_unit_left]

/-- Every entry $\mathcal{S}_{0P}$ in the vacuum row is nonzero. -/
theorem unitarySMatrix_unit_ne_zero (P : I) : unitarySMatrix M M.unit P ≠ 0 := by
  rw [unitarySMatrix_unit_left]
  exact mul_ne_zero (unitarySMatrix_unit_unit_ne_zero M)
    (Complex.ofReal_ne_zero.mpr (M.qdim_ne_zero P))

/-- Quantum dimension identity $\mathcal{S}_{0P} / \mathcal{S}_{00} = \dim_q P$. -/
theorem unitarySMatrix_unit_div (P : I) :
    unitarySMatrix M M.unit P / unitarySMatrix M M.unit M.unit = (M.qdim P : ℂ) := by
  rw [unitarySMatrix_unit_left, mul_div_cancel_left₀ _ (unitarySMatrix_unit_unit_ne_zero M)]

end UnitarySMatrix

/-! ### 2. $d$-Party Torus Link State in $\ket{e}$- and $\ket{f}$-Bases -/

section TorusLinkState

variable {I : Type*} [Fintype I] [DecidableEq I]
variable (M : ModularFusionRing I) (X : Matrix I I ℂ) (Tpow : I → ℂ)

/-- Sector entry amplitude $(\mathcal{S}^\dagger \mathcal{X}(m) \mathcal{T}^{n/m}
\mathcal{S})_{P0}$. -/
def torusLinkEntryAmplitude (P : I) : ℂ :=
  ((unitarySMatrix M)ᴴ * X * Matrix.diagonal Tpow * unitarySMatrix M) P M.unit

/-- Definitional unfolding of `torusLinkEntryAmplitude`. -/
theorem torusLinkEntryAmplitude_def : torusLinkEntryAmplitude M X Tpow = fun P ↦
    ((unitarySMatrix M)ᴴ * X * Matrix.diagonal Tpow * unitarySMatrix M) P M.unit := by rfl

/-- Evaluation of `torusLinkEntryAmplitude`. -/
@[simp] theorem torusLinkEntryAmplitude_apply (P : I) : torusLinkEntryAmplitude M X Tpow P =
    ((unitarySMatrix M)ᴴ * X * Matrix.diagonal Tpow * unitarySMatrix M) P M.unit := by rfl

/-- Double-sum expansion of `torusLinkEntryAmplitude` matching the numerator of Eq. (2.3). -/
theorem torusLinkEntryAmplitude_eq_sum (P : I) : torusLinkEntryAmplitude M X Tpow P =
    ∑ Q : I, ∑ R₀ : I,
      star (unitarySMatrix M P Q) * unitarySMatrix M M.unit R₀ * Tpow R₀ * X Q R₀ := by
  rw [torusLinkEntryAmplitude_apply]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply, mul_ite,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun Q _ ↦ Finset.sum_congr rfl fun R₀ _ ↦ ?_
  rw [unitarySMatrix_symm M Q P, unitarySMatrix_symm M R₀ M.unit]; ring

/-- Sector weight $M_P = |(\mathcal{S}^\dagger \mathcal{X}(m) \mathcal{T}^{n/m}
\mathcal{S})_{P0}|^2$ from Eq. (2.12). -/
def sectorWeight (P : I) : ℝ := ‖torusLinkEntryAmplitude M X Tpow P‖ ^ 2

/-- Definitional unfolding of `sectorWeight`. -/
theorem sectorWeight_def :
    sectorWeight M X Tpow = fun P ↦ ‖torusLinkEntryAmplitude M X Tpow P‖ ^ 2 := by rfl

/-- Evaluation of `sectorWeight`. -/
@[simp] theorem sectorWeight_apply (P : I) :
    sectorWeight M X Tpow P = ‖torusLinkEntryAmplitude M X Tpow P‖ ^ 2 := by rfl

/-- Every sector weight $M_P$ is nonnegative. -/
theorem sectorWeight_nonneg (P : I) : 0 ≤ sectorWeight M X Tpow P := sq_nonneg _

/-- Unnormalized $d$-party torus link state in the $\ket{e}$-basis (Eqs. (2.1), (2.3)). -/
def torusLinkStateE (d : ℕ) (_hd : 1 ≤ d) (R : Fin d → I) : ℂ :=
  ∑ P : I, (torusLinkEntryAmplitude M X Tpow P / (unitarySMatrix M M.unit P) ^ (d - 1)) *
    ∏ i : Fin d, unitarySMatrix M (R i) P

/-- Definitional unfolding of `torusLinkStateE`. -/
theorem torusLinkStateE_def (d : ℕ) (hd : 1 ≤ d) : torusLinkStateE M X Tpow d hd = fun R ↦
    ∑ P : I, (torusLinkEntryAmplitude M X Tpow P / (unitarySMatrix M M.unit P) ^ (d - 1)) *
      ∏ i : Fin d, unitarySMatrix M (R i) P := by rfl

/-- Evaluation of `torusLinkStateE`. -/
@[simp] theorem torusLinkStateE_apply (d : ℕ) (hd : 1 ≤ d) (R : Fin d → I) :
    torusLinkStateE M X Tpow d hd R = ∑ P : I,
      (torusLinkEntryAmplitude M X Tpow P / (unitarySMatrix M M.unit P) ^ (d - 1)) *
        ∏ i : Fin d, unitarySMatrix M (R i) P := by rfl

/-- Triple-sum form of `torusLinkStateE` matching Eq. (2.3) literally. -/
theorem torusLinkStateE_eq_triple_sum (d : ℕ) (hd : 1 ≤ d) (R : Fin d → I) :
    torusLinkStateE M X Tpow d hd R = ∑ P : I, ∑ Q : I, ∑ R₀ : I,
      (star (unitarySMatrix M P Q) * unitarySMatrix M M.unit R₀ * Tpow R₀ * X Q R₀ /
        (unitarySMatrix M M.unit P) ^ (d - 1)) *
          ∏ i : Fin d, unitarySMatrix M (R i) P := by
  rw [torusLinkStateE_apply]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  rw [torusLinkEntryAmplitude_eq_sum, Finset.sum_div, Finset.sum_mul]
  exact Finset.sum_congr rfl fun Q _ ↦ by rw [Finset.sum_div, Finset.sum_mul]

/-- The $d$-fold local unitary basis change $\mathcal{S}^{\otimes d}$. -/
def tensorBasisChange (d : ℕ) : Matrix (Fin d → I) (Fin d → I) ℂ :=
  Matrix.piIsometry (fun _ : Fin d ↦ unitarySMatrix M)

/-- Definitional unfolding of `tensorBasisChange`. -/
theorem tensorBasisChange_def (d : ℕ) :
    tensorBasisChange M d = Matrix.piIsometry (fun _ : Fin d ↦ unitarySMatrix M) := by rfl

/-- Entrywise evaluation of `tensorBasisChange`. -/
@[simp] theorem tensorBasisChange_apply (d : ℕ) (R P : Fin d → I) :
    tensorBasisChange M d R P = ∏ i : Fin d, unitarySMatrix M (R i) (P i) := by
  rw [tensorBasisChange_def, Matrix.piIsometry_apply]

/-- Left unitarity: $(\mathcal{S}^{\otimes d})^\dagger \mathcal{S}^{\otimes d} = I$. -/
theorem tensorBasisChange_conjTranspose_mul_self (d : ℕ) :
    (tensorBasisChange M d)ᴴ * tensorBasisChange M d = 1 := by
  rw [tensorBasisChange_def]
  exact Matrix.conjTranspose_mul_piIsometry_of_isometry _
    (fun _ ↦ unitarySMatrix_conjTranspose_mul_self M)

/-- Right unitarity: $\mathcal{S}^{\otimes d} (\mathcal{S}^{\otimes d})^\dagger = I$. -/
theorem tensorBasisChange_mul_conjTranspose (d : ℕ) :
    tensorBasisChange M d * (tensorBasisChange M d)ᴴ = 1 := by
  rw [tensorBasisChange_def, Matrix.piIsometry_mul_conjTranspose_eq_piKronecker]
  simp only [unitarySMatrix_mul_conjTranspose, Matrix.piKronecker_one]

/-- Unnormalized $d$-party torus link state in the $\ket{f}$-basis (Eqs. (2.6)–(2.7)). -/
def torusLinkStateF (d : ℕ) (hd : 1 ≤ d) (P : Fin d → I) : ℂ :=
  if ∀ i : Fin d, P i = P ⟨0, hd⟩ then
    torusLinkEntryAmplitude M X Tpow (P ⟨0, hd⟩) /
      (unitarySMatrix M M.unit (P ⟨0, hd⟩)) ^ (d - 1)
  else 0

/-- Definitional unfolding of `torusLinkStateF`. -/
theorem torusLinkStateF_def (d : ℕ) (hd : 1 ≤ d) : torusLinkStateF M X Tpow d hd = fun P ↦
    if ∀ i : Fin d, P i = P ⟨0, hd⟩ then
      torusLinkEntryAmplitude M X Tpow (P ⟨0, hd⟩) /
        (unitarySMatrix M M.unit (P ⟨0, hd⟩)) ^ (d - 1)
    else 0 := by rfl

/-- Evaluation of `torusLinkStateF`. -/
@[simp] theorem torusLinkStateF_apply (d : ℕ) (hd : 1 ≤ d) (P : Fin d → I) :
    torusLinkStateF M X Tpow d hd P = if ∀ i : Fin d, P i = P ⟨0, hd⟩ then
      torusLinkEntryAmplitude M X Tpow (P ⟨0, hd⟩) /
        (unitarySMatrix M M.unit (P ⟨0, hd⟩)) ^ (d - 1)
    else 0 := by rfl

/-- Value of `torusLinkStateF` on a constant tuple $(P, \dots, P)$. -/
theorem torusLinkStateF_const (d : ℕ) (hd : 1 ≤ d) (P : I) :
    torusLinkStateF M X Tpow d hd (fun _ ↦ P) =
      torusLinkEntryAmplitude M X Tpow P / (unitarySMatrix M M.unit P) ^ (d - 1) := by simp

/-- Vanishing of `torusLinkStateF` off the diagonal locus. -/
theorem torusLinkStateF_eq_zero_of_ne (d : ℕ) (hd : 1 ≤ d) {P : Fin d → I} {i j : Fin d}
    (hij : P i ≠ P j) : torusLinkStateF M X Tpow d hd P = 0 := by
  rw [torusLinkStateF_apply, ite_eq_right_iff]
  intro h; exact (hij ((h i).trans (h j).symm)).elim

/-- Basis-change identity (Eqs. (2.5)–(2.6)):
$(\mathcal{S}^{\otimes d})^\dagger \ket{T_{dm,dn}}_e = \ket{T_{dm,dn}}_f$. -/
theorem mulVec_conjTranspose_tensorBasisChange_torusLinkStateE (d : ℕ) (hd : 1 ≤ d) :
    (tensorBasisChange M d)ᴴ.mulVec (torusLinkStateE M X Tpow d hd) =
      torusLinkStateF M X Tpow d hd := by
  ext P
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, tensorBasisChange_apply,
    torusLinkStateE_apply, star_prod, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm (Q : I) :
      (∑ R : Fin d → I, (∏ i : Fin d, star (unitarySMatrix M (R i) (P i))) *
        ((torusLinkEntryAmplitude M X Tpow Q / (unitarySMatrix M M.unit Q) ^ (d - 1)) *
          ∏ i : Fin d, unitarySMatrix M (R i) Q)) =
        (torusLinkEntryAmplitude M X Tpow Q / (unitarySMatrix M M.unit Q) ^ (d - 1)) *
          ∑ R : Fin d → I, ∏ i : Fin d,
            star (unitarySMatrix M (R i) (P i)) * unitarySMatrix M (R i) Q := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun R _ ↦ ?_
    rw [mul_left_comm (∏ i : Fin d, star (unitarySMatrix M (R i) (P i))),
      ← Finset.prod_mul_distrib]
  simp_rw [hterm]
  have hprod (Q : I) :
      (∑ R : Fin d → I, ∏ i : Fin d,
          star (unitarySMatrix M (R i) (P i)) * unitarySMatrix M (R i) Q) =
        if ∀ i : Fin d, P i = Q then (1 : ℂ) else 0 := by
    rw [← Fintype.prod_sum fun (i : Fin d) (r : I) ↦
      star (unitarySMatrix M r (P i)) * unitarySMatrix M r Q]
    have hsite (i : Fin d) :
        (∑ r : I, star (unitarySMatrix M r (P i)) * unitarySMatrix M r Q) =
          if P i = Q then (1 : ℂ) else 0 := by
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
        congrArg (fun A : Matrix I I ℂ ↦ A (P i) Q) (unitarySMatrix_conjTranspose_mul_self M)
    simp_rw [hsite]
    split_ifs with hPQ
    · exact Finset.prod_eq_one fun i _ ↦ by simp [hPQ i]
    · push Not at hPQ; obtain ⟨i₀, hi₀⟩ := hPQ
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
  simp_rw [hprod, torusLinkStateF_apply]
  split_ifs with hP
  · rw [Finset.sum_eq_single (P ⟨0, hd⟩)]
    · simp [hP]
    · intro Q _ hQ
      have hnot : ¬ ∀ i : Fin d, P i = Q := fun h ↦ hQ (h ⟨0, hd⟩).symm
      simp [hnot]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · refine Finset.sum_eq_zero fun Q _ ↦ ?_
    have hnot : ¬ ∀ i : Fin d, P i = Q := fun h ↦ hP fun i ↦ (h i).trans (h ⟨0, hd⟩).symm
    simp [hnot]

/-- Inverse basis-change identity:
$\mathcal{S}^{\otimes d} \ket{T_{dm,dn}}_f = \ket{T_{dm,dn}}_e$. -/
theorem mulVec_tensorBasisChange_torusLinkStateF (d : ℕ) (hd : 1 ≤ d) :
    (tensorBasisChange M d).mulVec (torusLinkStateF M X Tpow d hd) =
      torusLinkStateE M X Tpow d hd := by
  rw [← mulVec_conjTranspose_tensorBasisChange_torusLinkStateE M X Tpow d hd,
    Matrix.mulVec_mulVec, tensorBasisChange_mul_conjTranspose, Matrix.one_mulVec]

/-- Normalization factor $\mathrm{NF} = \sum_R M_R / (\dim_q R)^{2(d-1)}$ from Eq. (2.9). -/
def normFactor (d : ℕ) : ℝ := ∑ P : I, sectorWeight M X Tpow P / (M.qdim P) ^ (2 * (d - 1))

/-- Definitional unfolding of `normFactor`. -/
theorem normFactor_def (d : ℕ) :
    normFactor M X Tpow d = ∑ P : I, sectorWeight M X Tpow P / (M.qdim P) ^ (2 * (d - 1)) := by
  rfl

/-- Nonnegativity of `normFactor`. -/
theorem normFactor_nonneg (d : ℕ) : 0 ≤ normFactor M X Tpow d :=
  Finset.sum_nonneg fun P _ ↦
    div_nonneg (sectorWeight_nonneg M X Tpow P) (pow_nonneg (M.qdim_pos P).le _)

/-- Eigenvalue distribution $\lambda_P = (M_P / (\dim_q P)^{2(d-1)}) / \mathrm{NF}$. -/
def eigenvalueDist (d : ℕ) (P : I) : ℝ :=
  (sectorWeight M X Tpow P / (M.qdim P) ^ (2 * (d - 1))) / normFactor M X Tpow d

/-- Definitional unfolding of `eigenvalueDist`. -/
theorem eigenvalueDist_def (d : ℕ) : eigenvalueDist M X Tpow d = fun P ↦
    (sectorWeight M X Tpow P / (M.qdim P) ^ (2 * (d - 1))) / normFactor M X Tpow d := by rfl

/-- Evaluation of `eigenvalueDist`. -/
@[simp] theorem eigenvalueDist_apply (d : ℕ) (P : I) : eigenvalueDist M X Tpow d P =
    (sectorWeight M X Tpow P / (M.qdim P) ^ (2 * (d - 1))) / normFactor M X Tpow d := by rfl

/-- Nonnegativity of `eigenvalueDist`. -/
theorem eigenvalueDist_nonneg (d : ℕ) (P : I) : 0 ≤ eigenvalueDist M X Tpow d P :=
  div_nonneg (div_nonneg (sectorWeight_nonneg M X Tpow P) (pow_nonneg (M.qdim_pos P).le _))
    (normFactor_nonneg M X Tpow d)

/-- Normalization of `eigenvalueDist` when $0 < \mathrm{NF}$. -/
theorem sum_eigenvalueDist (d : ℕ) (hnf : 0 < normFactor M X Tpow d) :
    ∑ P : I, eigenvalueDist M X Tpow d P = 1 := by
  simp only [eigenvalueDist_apply, ← Finset.sum_div, ← normFactor_def]; exact div_self hnf.ne'

/-- When $0 < \mathrm{NF}$, `eigenvalueDist` is a finite probability distribution. -/
theorem isProbDist_eigenvalueDist (d : ℕ) (hnf : 0 < normFactor M X Tpow d) :
    ProbabilityTheory.IsProbDist (eigenvalueDist M X Tpow d) :=
  ProbabilityTheory.isProbDist_iff.mpr
    ⟨eigenvalueDist_nonneg M X Tpow d, sum_eigenvalueDist M X Tpow d hnf⟩

/-- Normalized $d$-party torus link state in the $\ket{f}$-basis (Eq. (2.8)). -/
def normTorusLinkStateF (d : ℕ) (hd : 1 ≤ d) (P : Fin d → I) : ℂ :=
  if ∀ i : Fin d, P i = P ⟨0, hd⟩ then
    (Real.sqrt (normFactor M X Tpow d) : ℂ)⁻¹ *
      (torusLinkEntryAmplitude M X Tpow (P ⟨0, hd⟩) / (M.qdim (P ⟨0, hd⟩) : ℂ) ^ (d - 1))
  else 0

/-- Definitional unfolding of `normTorusLinkStateF`. -/
theorem normTorusLinkStateF_def (d : ℕ) (hd : 1 ≤ d) :
    normTorusLinkStateF M X Tpow d hd = fun P ↦
      if ∀ i : Fin d, P i = P ⟨0, hd⟩ then
        (Real.sqrt (normFactor M X Tpow d) : ℂ)⁻¹ *
          (torusLinkEntryAmplitude M X Tpow (P ⟨0, hd⟩) / (M.qdim (P ⟨0, hd⟩) : ℂ) ^ (d - 1))
      else 0 := by rfl

/-- Evaluation of `normTorusLinkStateF`. -/
@[simp] theorem normTorusLinkStateF_apply (d : ℕ) (hd : 1 ≤ d) (P : Fin d → I) :
    normTorusLinkStateF M X Tpow d hd P = if ∀ i : Fin d, P i = P ⟨0, hd⟩ then
      (Real.sqrt (normFactor M X Tpow d) : ℂ)⁻¹ *
        (torusLinkEntryAmplitude M X Tpow (P ⟨0, hd⟩) / (M.qdim (P ⟨0, hd⟩) : ℂ) ^ (d - 1))
    else 0 := by rfl

/-- Value of `normTorusLinkStateF` on a constant tuple $(P, \dots, P)$. -/
theorem normTorusLinkStateF_const (d : ℕ) (hd : 1 ≤ d) (P : I) :
    normTorusLinkStateF M X Tpow d hd (fun _ ↦ P) =
      (Real.sqrt (normFactor M X Tpow d) : ℂ)⁻¹ *
        (torusLinkEntryAmplitude M X Tpow P / (M.qdim P : ℂ) ^ (d - 1)) := by simp

/-- Scalar relation between `normTorusLinkStateF` and `torusLinkStateF`. -/
theorem normTorusLinkStateF_eq_smul_torusLinkStateF (d : ℕ) (hd : 1 ≤ d) :
    normTorusLinkStateF M X Tpow d hd = ((Real.sqrt (normFactor M X Tpow d) : ℂ)⁻¹ *
      (unitarySMatrix M M.unit M.unit) ^ (d - 1)) • torusLinkStateF M X Tpow d hd := by
  ext P; simp only [Pi.smul_apply, smul_eq_mul, normTorusLinkStateF_apply, torusLinkStateF_apply]
  split_ifs with hP
  · rw [unitarySMatrix_unit_left M (P ⟨0, hd⟩), mul_pow]
    have h0 := pow_ne_zero (d - 1) (unitarySMatrix_unit_unit_ne_zero M)
    have hq := pow_ne_zero (d - 1) (Complex.ofReal_ne_zero.mpr (M.qdim_ne_zero (P ⟨0, hd⟩)))
    field_simp [h0, hq]
  · simp

/-- Squared amplitude of `normTorusLinkStateF` at $(P,\dots,P)$ equals `eigenvalueDist`. -/
theorem norm_sq_normTorusLinkStateF_const (d : ℕ) (hd : 1 ≤ d) (P : I) :
    ‖normTorusLinkStateF M X Tpow d hd (fun _ ↦ P)‖ ^ 2 = eigenvalueDist M X Tpow d P := by
  rw [normTorusLinkStateF_const, norm_mul, mul_pow, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
    Real.sq_sqrt (normFactor_nonneg M X Tpow d), norm_div, div_pow, norm_pow,
    Complex.norm_real, Real.norm_of_nonneg (M.qdim_pos P).le, ← pow_mul, mul_comm (d - 1) 2,
    ← sectorWeight_apply, eigenvalueDist_apply, inv_mul_eq_div]

/-- Unit normalization of `normTorusLinkStateF` when $0 < \mathrm{NF}$. -/
theorem sum_norm_sq_normTorusLinkStateF (d : ℕ) (hd : 1 ≤ d)
    (hnf : 0 < normFactor M X Tpow d) :
    ∑ P : Fin d → I, ‖normTorusLinkStateF M X Tpow d hd P‖ ^ 2 = 1 := by
  have hconst_inj : Function.Injective (fun P : I ↦ (fun _ : Fin d ↦ P)) := fun P Q h ↦
    congrFun h ⟨0, hd⟩
  rw [← Finset.sum_subset
    (Finset.subset_univ (Finset.univ.image fun P : I ↦ (fun _ : Fin d ↦ P)))]
  · rw [Finset.sum_image (fun P _ Q _ h ↦ hconst_inj h)]
    simp_rw [norm_sq_normTorusLinkStateF_const]; exact sum_eigenvalueDist M X Tpow d hnf
  · intro P _ hP
    have hnot : ¬ ∀ i : Fin d, P i = P ⟨0, hd⟩ := fun h ↦
      hP (Finset.mem_image.mpr ⟨P ⟨0, hd⟩, Finset.mem_univ _, funext fun i ↦ (h i).symm⟩)
    rw [normTorusLinkStateF_apply, ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim), norm_zero, sq,
      mul_zero]

/-- Normalized $d$-party torus link state in the $\ket{e}$-basis. -/
def normTorusLinkStateE (d : ℕ) (_hd : 1 ≤ d) (R : Fin d → I) : ℂ :=
  ∑ P : I, ((Real.sqrt (normFactor M X Tpow d) : ℂ)⁻¹ *
      (torusLinkEntryAmplitude M X Tpow P / (M.qdim P : ℂ) ^ (d - 1))) *
    ∏ i : Fin d, unitarySMatrix M (R i) P

/-- Definitional unfolding of `normTorusLinkStateE`. -/
theorem normTorusLinkStateE_def (d : ℕ) (hd : 1 ≤ d) : normTorusLinkStateE M X Tpow d hd = fun R ↦
    ∑ P : I, ((Real.sqrt (normFactor M X Tpow d) : ℂ)⁻¹ *
        (torusLinkEntryAmplitude M X Tpow P / (M.qdim P : ℂ) ^ (d - 1))) *
      ∏ i : Fin d, unitarySMatrix M (R i) P := by rfl

/-- Evaluation of `normTorusLinkStateE`. -/
@[simp] theorem normTorusLinkStateE_apply (d : ℕ) (hd : 1 ≤ d) (R : Fin d → I) :
    normTorusLinkStateE M X Tpow d hd R = ∑ P : I,
      ((Real.sqrt (normFactor M X Tpow d) : ℂ)⁻¹ *
        (torusLinkEntryAmplitude M X Tpow P / (M.qdim P : ℂ) ^ (d - 1))) *
      ∏ i : Fin d, unitarySMatrix M (R i) P := by rfl

/-- Scalar relation between `normTorusLinkStateE` and `torusLinkStateE`. -/
theorem normTorusLinkStateE_eq_smul_torusLinkStateE (d : ℕ) (hd : 1 ≤ d) :
    normTorusLinkStateE M X Tpow d hd = ((Real.sqrt (normFactor M X Tpow d) : ℂ)⁻¹ *
      (unitarySMatrix M M.unit M.unit) ^ (d - 1)) • torusLinkStateE M X Tpow d hd := by
  ext R; simp only [Pi.smul_apply, smul_eq_mul, normTorusLinkStateE_apply, torusLinkStateE_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  rw [unitarySMatrix_unit_left M P, mul_pow]
  have h0 := pow_ne_zero (d - 1) (unitarySMatrix_unit_unit_ne_zero M)
  have hq := pow_ne_zero (d - 1) (Complex.ofReal_ne_zero.mpr (M.qdim_ne_zero P))
  field_simp [h0, hq]

/-- Unitary basis change: $(\mathcal{S}^{\otimes d})^\dagger \ket{\Psi}_e = \ket{\Psi}_f$. -/
theorem mulVec_conjTranspose_tensorBasisChange_normTorusLinkStateE (d : ℕ) (hd : 1 ≤ d) :
    (tensorBasisChange M d)ᴴ.mulVec (normTorusLinkStateE M X Tpow d hd) =
      normTorusLinkStateF M X Tpow d hd := by
  rw [normTorusLinkStateE_eq_smul_torusLinkStateE, Matrix.mulVec_smul,
    mulVec_conjTranspose_tensorBasisChange_torusLinkStateE,
    normTorusLinkStateF_eq_smul_torusLinkStateF]

/-- Unitary basis change: $\mathcal{S}^{\otimes d} \ket{\Psi}_f = \ket{\Psi}_e$. -/
theorem mulVec_tensorBasisChange_normTorusLinkStateF (d : ℕ) (hd : 1 ≤ d) :
    (tensorBasisChange M d).mulVec (normTorusLinkStateF M X Tpow d hd) =
      normTorusLinkStateE M X Tpow d hd := by
  rw [← mulVec_conjTranspose_tensorBasisChange_normTorusLinkStateE M X Tpow d hd,
    Matrix.mulVec_mulVec, tensorBasisChange_mul_conjTranspose, Matrix.one_mulVec]

end TorusLinkState

/-! ### 3. Density Matrices, Partial Trace, and Entropy -/

section DensityAndEntropy

/-- Rank-1 pure-state density matrix $\ket{\psi}\bra{\psi}$. -/
def pureStateDensityMatrix {α : Type*} (ψ : α → ℂ) : Matrix α α ℂ := Matrix.vecMulVec ψ (star ψ)

/-- Definitional unfolding of `pureStateDensityMatrix`. -/
theorem pureStateDensityMatrix_def {α : Type*} (ψ : α → ℂ) :
    pureStateDensityMatrix ψ = Matrix.vecMulVec ψ (star ψ) := by rfl

/-- Entrywise evaluation of `pureStateDensityMatrix`. -/
@[simp] theorem pureStateDensityMatrix_apply {α : Type*} (ψ : α → ℂ) (x y : α) :
    pureStateDensityMatrix ψ x y = ψ x * star (ψ y) := by rfl

/-- Every pure-state matrix $\ket{\psi}\bra{\psi}$ is positive semidefinite. -/
theorem posSemidef_pureStateDensityMatrix {α : Type*} [Finite α] (ψ : α → ℂ) :
    (pureStateDensityMatrix ψ).PosSemidef := Matrix.posSemidef_vecMulVec_self_star ψ

/-- Trace of a pure-state density matrix equals $\sum_x \|\psi(x)\|^2$. -/
theorem trace_pureStateDensityMatrix {α : Type*} [Fintype α] (ψ : α → ℂ) :
    (pureStateDensityMatrix ψ).trace = ∑ x : α, ((‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
  simp [Matrix.trace, Complex.mul_conj']

/-- A pure-state matrix with unit $\ell^2$-norm is a density matrix. -/
theorem isDensityMatrix_pureState {α : Type*} [Fintype α] {ψ : α → ℂ}
    (hψ : ∑ x : α, ‖ψ x‖ ^ 2 = 1) : (pureStateDensityMatrix ψ).IsDensityMatrix := by
  rw [Matrix.isDensityMatrix_iff]
  refine ⟨posSemidef_pureStateDensityMatrix ψ, ?_⟩
  rw [trace_pureStateDensityMatrix, ← Complex.ofReal_sum, hψ, Complex.ofReal_one]

/-- Conjugating a pure-state density matrix:
$W (\ket{\psi}\bra{\psi}) W^\dagger = \ket{W\psi}\bra{W\psi}$. -/
theorem pureStateDensityMatrix_mulVec {α β : Type*} [Fintype β]
    (W : Matrix α β ℂ) (ψ : β → ℂ) :
    pureStateDensityMatrix (W.mulVec ψ) = W * pureStateDensityMatrix ψ * Wᴴ := by
  ext x y
  simp only [pureStateDensityMatrix_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
    Matrix.conjTranspose_apply, star_sum, star_mul']
  rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Unit normalization of `normTorusLinkStateE` when $0 < \mathrm{NF}$. -/
theorem sum_norm_sq_normTorusLinkStateE {I : Type*} [Fintype I] [DecidableEq I]
    (M : ModularFusionRing I) (X : Matrix I I ℂ) (Tpow : I → ℂ) (d : ℕ) (hd : 1 ≤ d)
    (hnf : 0 < normFactor M X Tpow d) :
    ∑ R : Fin d → I, ‖normTorusLinkStateE M X Tpow d hd R‖ ^ 2 = 1 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_one, ← trace_pureStateDensityMatrix,
    ← mulVec_tensorBasisChange_normTorusLinkStateF M X Tpow d hd, pureStateDensityMatrix_mulVec,
    Matrix.trace_conj_of_conjTranspose_mul_self (tensorBasisChange_conjTranspose_mul_self M d),
    trace_pureStateDensityMatrix, ← Complex.ofReal_sum,
    sum_norm_sq_normTorusLinkStateF M X Tpow d hd hnf, Complex.ofReal_one]

private lemma cfc_diagonal_ofReal {α : Type*} [Fintype α] [DecidableEq α]
    (g : ℝ → ℝ) (f : α → ℝ) (hD : (Matrix.diagonal (fun a ↦ (f a : ℂ))).IsHermitian) :
    cfc g (Matrix.diagonal (fun a ↦ (f a : ℂ))) = Matrix.diagonal (fun a ↦ (g (f a) : ℂ)) := by
  ext a b
  let eb : EuclideanSpace ℂ α := EuclideanSpace.single b (1 : ℂ)
  have heig :
      Matrix.toEuclideanLin (Matrix.diagonal (fun a ↦ (f a : ℂ))) eb = (f b : ℂ) • eb := by
    ext x; change ((Matrix.diagonal (fun a ↦ (f a : ℂ))).mulVec (Pi.single b (1 : ℂ))) x = _
    rw [Matrix.mulVec_single_one]; by_cases hxb : x = b <;> simp [eb, hxb]
  have hcol := congrArg (fun v : EuclideanSpace ℂ α ↦ v a)
    (hD.toEuclideanLin_cfc_apply_of_apply_eq_smul g heig)
  have hlhs : (Matrix.toEuclideanLin (cfc g (Matrix.diagonal (fun a ↦ (f a : ℂ)))) eb) a =
      (cfc g (Matrix.diagonal (fun a ↦ (f a : ℂ)))) a b := by
    change ((cfc g (Matrix.diagonal (fun a ↦ (f a : ℂ)))).mulVec (Pi.single b (1 : ℂ))) a = _
    rw [Matrix.mulVec_single_one]; rfl
  rw [hlhs] at hcol; rw [hcol]; by_cases hab : a = b <;> simp [eb, hab]

/-- The von Neumann entropy of a nonnegative real diagonal matrix equals
`InformationTheory.finiteShannonEntropy` of its diagonal entries. -/
theorem vonNeumannEntropy_diagonal {α : Type*} [Fintype α] [DecidableEq α] {f : α → ℝ}
    (hf : ∀ a, 0 ≤ f a) : (Matrix.diagonal (fun a ↦ (f a : ℂ))).vonNeumannEntropy =
      InformationTheory.finiteShannonEntropy f := by
  have hpos : (Matrix.diagonal (fun a ↦ (f a : ℂ))).PosSemidef :=
    Matrix.PosSemidef.diagonal (fun a ↦ by simpa using hf a)
  rw [Matrix.vonNeumannEntropy_def, cfc_diagonal_ofReal Real.negMulLog f hpos.1,
    Matrix.trace_diagonal]
  simp [InformationTheory.finiteShannonEntropy_eq_sum_negMulLog]

/-- Identification between configurations on `Finset.univ : Finset (Fin d)` and `Fin d → I`. -/
def univConfigEquiv (I : Type*) (d : ℕ) :
    (↥(Finset.univ : Finset (Fin d)) → I) ≃ (Fin d → I) where
  toFun σ i := σ ⟨i, Finset.mem_univ i⟩
  invFun σ i := σ i.1
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional unfolding of `univConfigEquiv`. -/
theorem univConfigEquiv_def (I : Type*) (d : ℕ) : univConfigEquiv I d =
    { toFun := fun σ i ↦ σ ⟨i, Finset.mem_univ i⟩, invFun := fun σ i ↦ σ i.1,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl } := by rfl

/-- Forward application of `univConfigEquiv`. -/
@[simp] theorem univConfigEquiv_apply {I : Type*} {d : ℕ}
    (σ : ↥(Finset.univ : Finset (Fin d)) → I) (i : Fin d) :
    univConfigEquiv I d σ i = σ ⟨i, Finset.mem_univ i⟩ := by rfl

/-- Inverse application of `univConfigEquiv`. -/
@[simp] theorem univConfigEquiv_symm_apply {I : Type*} {d : ℕ} (σ : Fin d → I)
    (i : ↥(Finset.univ : Finset (Fin d))) : (univConfigEquiv I d).symm σ i = σ i.1 := by rfl

private lemma piIsometry_apply_configurationEquiv {L S R : Type*} [DecidableEq L] [CommMonoid R]
    {Λ Λ' : Finset L} (h : Λ ⊆ Λ') (W : L → Matrix S S R)
    (σ₀ τ₀ : Λ → S) (ζ η : {i : Λ' // (i : L) ∉ Λ} → S) :
    Matrix.piIsometry (fun i : Λ' ↦ W i.1)
        ((TauCeti.QuantumSpin.configurationEquiv h).symm (σ₀, ζ))
        ((TauCeti.QuantumSpin.configurationEquiv h).symm (τ₀, η)) =
      Matrix.piIsometry (fun i : Λ ↦ W i.1) σ₀ τ₀ *
        Matrix.piIsometry (fun i : {i : Λ' // (i : L) ∉ Λ} ↦ W i.1.1) ζ η := by
  simp only [Matrix.piIsometry_apply]
  let eSum : {i : Λ' // (i : L) ∈ Λ} ⊕ {i : Λ' // (i : L) ∉ Λ} ≃ Λ' :=
    Equiv.sumCompl (fun i : Λ' ↦ (i : L) ∈ Λ)
  let eSub : {i : Λ' // (i : L) ∈ Λ} ≃ Λ := Equiv.subtypeSubtypeEquivSubtype (fun hi ↦ h hi)
  rw [← Fintype.prod_equiv eSum _ (fun x ↦ W x.1 ((TauCeti.QuantumSpin.configurationEquiv h).symm
      (σ₀, ζ) x) ((TauCeti.QuantumSpin.configurationEquiv h).symm (τ₀, η) x)) (fun _ ↦ rfl),
    Fintype.prod_sum_type]
  have hinl (i : {i : Λ' // (i : L) ∈ Λ}) : eSum (Sum.inl i) = i.1 := rfl
  have hinr (i : {i : Λ' // (i : L) ∉ Λ}) : eSum (Sum.inr i) = i.1 := rfl
  congr 1
  · refine Fintype.prod_equiv eSub _ _ fun i ↦ ?_
    rw [hinl, TauCeti.QuantumSpin.configurationEquiv_symm_apply_of_mem h _ i.2,
      TauCeti.QuantumSpin.configurationEquiv_symm_apply_of_mem h _ i.2]; rfl
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [hinr, TauCeti.QuantumSpin.configurationEquiv_symm_apply_of_notMem h _ i.2,
      TauCeti.QuantumSpin.configurationEquiv_symm_apply_of_notMem h _ i.2]

/-- Local unitary/isometric conjugation commutes with `TauCeti.QuantumSpin.partialTrace`. -/
theorem partialTrace_piIsometry_conj {L S R : Type*} [DecidableEq L] [Fintype S] [DecidableEq S]
    [CommSemiring R] [StarRing R] {Λ Λ' : Finset L} (h : Λ ⊆ Λ') (W : L → Matrix S S R)
    (hW : ∀ i, (W i)ᴴ * W i = 1) (G : Matrix (Λ' → S) (Λ' → S) R) :
    TauCeti.QuantumSpin.partialTrace h (Matrix.piIsometry (fun i : Λ' ↦ W i.1) * G *
        (Matrix.piIsometry (fun i : Λ' ↦ W i.1))ᴴ) =
      Matrix.piIsometry (fun i : Λ ↦ W i.1) * TauCeti.QuantumSpin.partialTrace h G *
        (Matrix.piIsometry (fun i : Λ ↦ W i.1))ᴴ := by
  classical
  let e := TauCeti.QuantumSpin.configurationEquiv (S := S) h
  let W_Λ : Matrix (Λ → S) (Λ → S) R := Matrix.piIsometry (fun i : Λ ↦ W i.1)
  let W_c : Matrix ({i : Λ' // (i : L) ∉ Λ} → S) ({i : Λ' // (i : L) ∉ Λ} → S) R :=
    Matrix.piIsometry (fun i ↦ W i.1.1)
  have hWc : W_cᴴ * W_c = 1 :=
    Matrix.conjTranspose_mul_piIsometry_of_isometry _ (fun i ↦ hW i.1.1)
  ext σ₀ τ₀
  simp only [TauCeti.QuantumSpin.partialTrace_apply, Matrix.mul_apply, Finset.sum_mul,
    Finset.mul_sum]
  have hreidx (ζ) :
      (∑ μ₂, ∑ μ₁, (Matrix.piIsometry (fun i : Λ' ↦ W i.1) (e.symm (σ₀, ζ)) μ₁ * G μ₁ μ₂) *
          (Matrix.piIsometry (fun i : Λ' ↦ W i.1))ᴴ μ₂ (e.symm (τ₀, ζ))) =
        ∑ τ₁ : Λ → S, ∑ σ₁ : Λ → S, ∑ η₁, ∑ η₂,
          (W_Λ σ₀ σ₁ * G (e.symm (σ₁, η₁)) (e.symm (τ₁, η₂)) * W_Λᴴ τ₁ τ₀) *
            (W_cᴴ η₂ ζ * W_c ζ η₁) := by
    calc (∑ μ₂, ∑ μ₁, (Matrix.piIsometry (fun i : Λ' ↦ W i.1) (e.symm (σ₀, ζ)) μ₁ * G μ₁ μ₂) *
            (Matrix.piIsometry (fun i : Λ' ↦ W i.1))ᴴ μ₂ (e.symm (τ₀, ζ)))
        = ∑ τ₁ : Λ → S, ∑ η₂, ∑ σ₁ : Λ → S, ∑ η₁,
            (W_Λ σ₀ σ₁ * G (e.symm (σ₁, η₁)) (e.symm (τ₁, η₂)) * W_Λᴴ τ₁ τ₀) *
              (W_cᴴ η₂ ζ * W_c ζ η₁) := by
          rw [← Equiv.sum_comp e.symm]; simp_rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun τ₁ _ ↦ Finset.sum_congr rfl fun η₂ _ ↦ ?_
          rw [← Equiv.sum_comp e.symm]; simp_rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun σ₁ _ ↦ Finset.sum_congr rfl fun η₁ _ ↦ ?_
          rw [Matrix.conjTranspose_apply, Matrix.conjTranspose_apply, Matrix.conjTranspose_apply,
            piIsometry_apply_configurationEquiv h W σ₀ σ₁ ζ η₁,
            piIsometry_apply_configurationEquiv h W τ₀ τ₁ ζ η₂, star_mul]; ring
      _ = ∑ τ₁ : Λ → S, ∑ σ₁ : Λ → S, ∑ η₁, ∑ η₂,
            (W_Λ σ₀ σ₁ * G (e.symm (σ₁, η₁)) (e.symm (τ₁, η₂)) * W_Λᴴ τ₁ τ₀) *
              (W_cᴴ η₂ ζ * W_c ζ η₁) := by
          refine Finset.sum_congr rfl fun τ₁ _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun σ₁ _ ↦ Finset.sum_comm
  rw [Finset.sum_congr rfl fun ζ _ ↦ hreidx ζ]
  calc ∑ ζ, ∑ τ₁ : Λ → S, ∑ σ₁ : Λ → S, ∑ η₁, ∑ η₂,
        (W_Λ σ₀ σ₁ * G (e.symm (σ₁, η₁)) (e.symm (τ₁, η₂)) * W_Λᴴ τ₁ τ₀) *
          (W_cᴴ η₂ ζ * W_c ζ η₁)
      = ∑ τ₁ : Λ → S, ∑ σ₁ : Λ → S, ∑ η₁, ∑ η₂,
          (W_Λ σ₀ σ₁ * G (e.symm (σ₁, η₁)) (e.symm (τ₁, η₂)) * W_Λᴴ τ₁ τ₀) *
            ∑ ζ, W_cᴴ η₂ ζ * W_c ζ η₁ := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun τ₁ _ ↦ ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun σ₁ _ ↦ ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun η₁ _ ↦ ?_
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun η₂ _ ↦ (Finset.mul_sum ..).symm
    _ = ∑ τ₁ : Λ → S, ∑ σ₁ : Λ → S, ∑ η₁,
          W_Λ σ₀ σ₁ * G (e.symm (σ₁, η₁)) (e.symm (τ₁, η₁)) * W_Λᴴ τ₁ τ₀ := by
        refine Finset.sum_congr rfl fun τ₁ _ ↦ Finset.sum_congr rfl fun σ₁ _ ↦
          Finset.sum_congr rfl fun η₁ _ ↦ ?_
        rw [Finset.sum_eq_single η₁]
        · have h1 : (∑ ζ, W_cᴴ η₁ ζ * W_c ζ η₁) = 1 := by
            simpa [Matrix.mul_apply, Matrix.one_apply] using congrArg (fun A ↦ A η₁ η₁) hWc
          rw [h1, mul_one]
        · intro η₂ _ hη
          have h0 : (∑ ζ, W_cᴴ η₂ ζ * W_c ζ η₁) = 0 := by
            simpa [Matrix.mul_apply, Matrix.one_apply, hη] using congrArg (fun A ↦ A η₂ η₁) hWc
          rw [h0, mul_zero]
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim

/-- Diagonal eigenvalues of the reduced density matrix on $\Lambda \subseteq \mathrm{Fin}\,d$
in the $\ket{f}$-basis: `eigenvalueDist P` on constant tuples and `0` elsewhere. -/
def reducedEigenvalues {I : Type*} [Fintype I] [DecidableEq I]
    (M : ModularFusionRing I) (X : Matrix I I ℂ) (Tpow : I → ℂ) (d : ℕ)
    (Λ : Finset (Fin d)) (σ₀ : Λ → I) : ℝ :=
  ∑ P : I, if σ₀ = (fun _ ↦ P) then eigenvalueDist M X Tpow d P else 0

/-- Definitional unfolding of `reducedEigenvalues`. -/
theorem reducedEigenvalues_def {I : Type*} [Fintype I] [DecidableEq I]
    (M : ModularFusionRing I) (X : Matrix I I ℂ) (Tpow : I → ℂ) (d : ℕ)
    (Λ : Finset (Fin d)) : reducedEigenvalues M X Tpow d Λ = fun σ₀ ↦
      ∑ P : I, if σ₀ = (fun _ ↦ P) then eigenvalueDist M X Tpow d P else 0 := by rfl

/-- Evaluation of `reducedEigenvalues`. -/
@[simp] theorem reducedEigenvalues_apply {I : Type*} [Fintype I] [DecidableEq I]
    (M : ModularFusionRing I) (X : Matrix I I ℂ) (Tpow : I → ℂ) (d : ℕ)
    (Λ : Finset (Fin d)) (σ₀ : Λ → I) : reducedEigenvalues M X Tpow d Λ σ₀ =
      ∑ P : I, if σ₀ = (fun _ ↦ P) then eigenvalueDist M X Tpow d P else 0 := by rfl

/-- Evaluation of `reducedEigenvalues` on a constant subsystem tuple `fun _ ↦ P`. -/
theorem reducedEigenvalues_const {I : Type*} [Fintype I] [DecidableEq I]
    (M : ModularFusionRing I) (X : Matrix I I ℂ) (Tpow : I → ℂ) (d : ℕ)
    {Λ : Finset (Fin d)} (hΛ : Λ.Nonempty) (P : I) :
    reducedEigenvalues M X Tpow d Λ (fun _ ↦ P) = eigenvalueDist M X Tpow d P := by
  obtain ⟨i₀, hi₀⟩ := hΛ; rw [reducedEigenvalues_apply]
  rw [Finset.sum_eq_single P]
  · simp
  · intro Q _ hQP
    have hne : (fun _ : Λ ↦ P) ≠ (fun _ : Λ ↦ Q) := fun h ↦ hQP (congrFun h ⟨i₀, hi₀⟩).symm
    simp [hne]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

/-- Vanishing of `reducedEigenvalues` outside constant tuples. -/
theorem reducedEigenvalues_of_not_const {I : Type*} [Fintype I] [DecidableEq I]
    (M : ModularFusionRing I) (X : Matrix I I ℂ) (Tpow : I → ℂ) (d : ℕ)
    {Λ : Finset (Fin d)} {σ₀ : Λ → I} (h : ¬ ∃ P : I, σ₀ = fun _ ↦ P) :
    reducedEigenvalues M X Tpow d Λ σ₀ = 0 := by
  rw [reducedEigenvalues_apply]
  exact Finset.sum_eq_zero fun P _ ↦ ite_eq_right_iff.mpr fun hP ↦ (h ⟨P, hP⟩).elim

/-- Nonnegativity of `reducedEigenvalues`. -/
theorem reducedEigenvalues_nonneg {I : Type*} [Fintype I] [DecidableEq I]
    (M : ModularFusionRing I) (X : Matrix I I ℂ) (Tpow : I → ℂ) (d : ℕ)
    (Λ : Finset (Fin d)) (σ₀ : Λ → I) : 0 ≤ reducedEigenvalues M X Tpow d Λ σ₀ := by
  rw [reducedEigenvalues_apply]
  exact Finset.sum_nonneg fun P _ ↦ by
    split_ifs
    · exact eigenvalueDist_nonneg M X Tpow d P
    · exact le_rfl

/-- Reduced density matrix $\rho_A$ in the $\ket{f}$-basis via
`TauCeti.QuantumSpin.partialTrace`. -/
def reducedDensityMatrixF {I : Type*} [Fintype I] [DecidableEq I]
    (M : ModularFusionRing I) (X : Matrix I I ℂ) (Tpow : I → ℂ) (d : ℕ) (hd : 1 ≤ d)
    (Λ : Finset (Fin d)) : Matrix (Λ → I) (Λ → I) ℂ :=
  TauCeti.QuantumSpin.partialTrace (Finset.subset_univ Λ)
    ((pureStateDensityMatrix (normTorusLinkStateF M X Tpow d hd)).submatrix
      (univConfigEquiv I d) (univConfigEquiv I d))

/-- Definitional unfolding of `reducedDensityMatrixF`. -/
theorem reducedDensityMatrixF_def {I : Type*} [Fintype I] [DecidableEq I]
    (M : ModularFusionRing I) (X : Matrix I I ℂ) (Tpow : I → ℂ) (d : ℕ) (hd : 1 ≤ d)
    (Λ : Finset (Fin d)) : reducedDensityMatrixF M X Tpow d hd Λ =
      TauCeti.QuantumSpin.partialTrace (Finset.subset_univ Λ)
        ((pureStateDensityMatrix (normTorusLinkStateF M X Tpow d hd)).submatrix
          (univConfigEquiv I d) (univConfigEquiv I d)) := by rfl

/-- Entrywise evaluation of `reducedDensityMatrixF`. -/
@[simp] theorem reducedDensityMatrixF_apply {I : Type*} [Fintype I] [DecidableEq I]
    (M : ModularFusionRing I) (X : Matrix I I ℂ) (Tpow : I → ℂ) (d : ℕ) (hd : 1 ≤ d)
    (Λ : Finset (Fin d)) (σ₀ τ₀ : Λ → I) : reducedDensityMatrixF M X Tpow d hd Λ σ₀ τ₀ =
      TauCeti.QuantumSpin.partialTrace (Finset.subset_univ Λ)
        ((pureStateDensityMatrix (normTorusLinkStateF M X Tpow d hd)).submatrix
          (univConfigEquiv I d) (univConfigEquiv I d)) σ₀ τ₀ := by rfl

/-- Reduced density matrix $\rho_A$ in the $\ket{e}$-basis via
`TauCeti.QuantumSpin.partialTrace`. -/
def reducedDensityMatrixE {I : Type*} [Fintype I] [DecidableEq I]
    (M : ModularFusionRing I) (X : Matrix I I ℂ) (Tpow : I → ℂ) (d : ℕ) (hd : 1 ≤ d)
    (Λ : Finset (Fin d)) : Matrix (Λ → I) (Λ → I) ℂ :=
  TauCeti.QuantumSpin.partialTrace (Finset.subset_univ Λ)
    ((pureStateDensityMatrix (normTorusLinkStateE M X Tpow d hd)).submatrix
      (univConfigEquiv I d) (univConfigEquiv I d))

/-- Definitional unfolding of `reducedDensityMatrixE`. -/
theorem reducedDensityMatrixE_def {I : Type*} [Fintype I] [DecidableEq I]
    (M : ModularFusionRing I) (X : Matrix I I ℂ) (Tpow : I → ℂ) (d : ℕ) (hd : 1 ≤ d)
    (Λ : Finset (Fin d)) : reducedDensityMatrixE M X Tpow d hd Λ =
      TauCeti.QuantumSpin.partialTrace (Finset.subset_univ Λ)
        ((pureStateDensityMatrix (normTorusLinkStateE M X Tpow d hd)).submatrix
          (univConfigEquiv I d) (univConfigEquiv I d)) := by rfl

/-- Entrywise evaluation of `reducedDensityMatrixE`. -/
@[simp] theorem reducedDensityMatrixE_apply {I : Type*} [Fintype I] [DecidableEq I]
    (M : ModularFusionRing I) (X : Matrix I I ℂ) (Tpow : I → ℂ) (d : ℕ) (hd : 1 ≤ d)
    (Λ : Finset (Fin d)) (σ₀ τ₀ : Λ → I) : reducedDensityMatrixE M X Tpow d hd Λ σ₀ τ₀ =
      TauCeti.QuantumSpin.partialTrace (Finset.subset_univ Λ)
        ((pureStateDensityMatrix (normTorusLinkStateE M X Tpow d hd)).submatrix
          (univConfigEquiv I d) (univConfigEquiv I d)) σ₀ τ₀ := by rfl

private lemma fullConfig_const_iff {I : Type*} {d : ℕ} (hd : 1 ≤ d) {Λ : Finset (Fin d)}
    (σ₀ : Λ → I) (ζ : {i : ↥(Finset.univ : Finset (Fin d)) // (i : Fin d) ∉ Λ} → I) :
    let full := univConfigEquiv I d
      ((TauCeti.QuantumSpin.configurationEquiv (Finset.subset_univ Λ)).symm (σ₀, ζ))
    (∀ i : Fin d, full i = full ⟨0, hd⟩) ↔ ∃ P : I, σ₀ = (fun _ ↦ P) ∧ ζ = (fun _ ↦ P) := by
  intro full
  have hmem (a : Λ) : full a.1 = σ₀ a := by
    simpa [full] using TauCeti.QuantumSpin.configurationEquiv_symm_apply_of_mem
      (Finset.subset_univ Λ) (σ₀, ζ) (i := ⟨a.1, Finset.mem_univ _⟩) a.2
  have hnot (b : {i : ↥(Finset.univ : Finset (Fin d)) // (i : Fin d) ∉ Λ}) :
      full b.1.1 = ζ b := by
    simpa [full] using TauCeti.QuantumSpin.configurationEquiv_symm_apply_of_notMem
      (Finset.subset_univ Λ) (σ₀, ζ) (i := b.1) b.2
  constructor
  · intro hall
    exact ⟨full ⟨0, hd⟩, funext fun a ↦ (hmem a).symm.trans (hall a.1),
      funext fun b ↦ (hnot b).symm.trans (hall b.1.1)⟩
  · rintro ⟨P, rfl, rfl⟩ i
    have hval (k : Fin d) : full k = P := by
      by_cases hk : k ∈ Λ
      · exact hmem ⟨k, hk⟩
      · exact hnot ⟨⟨k, Finset.mem_univ k⟩, hk⟩
    exact (hval i).trans (hval ⟨0, hd⟩).symm

private lemma normTorusLinkStateF_config_eq_zero {I : Type*} [Fintype I] [DecidableEq I]
    (M : ModularFusionRing I) (X : Matrix I I ℂ) (Tpow : I → ℂ) (d : ℕ) (hd : 1 ≤ d)
    {Λ : Finset (Fin d)} (σ₀ : Λ → I)
    (ζ : {i : ↥(Finset.univ : Finset (Fin d)) // (i : Fin d) ∉ Λ} → I)
    (hnot : ¬ ∃ P : I, σ₀ = (fun _ ↦ P) ∧ ζ = (fun _ ↦ P)) :
    normTorusLinkStateF M X Tpow d hd (univConfigEquiv I d
      ((TauCeti.QuantumSpin.configurationEquiv (Finset.subset_univ Λ)).symm (σ₀, ζ))) = 0 := by
  rw [normTorusLinkStateF_apply, ite_eq_right_iff]
  intro h; exact (hnot ((fullConfig_const_iff hd σ₀ ζ).mp h)).elim

/-- For any nontrivial bipartition ($\Lambda \neq \emptyset$ and $\Lambda^c \neq \emptyset$),
tracing out $\Lambda^c$ from $\ket{\Psi}_f\bra{\Psi}_f$ yields the exact diagonal matrix with
entries `eigenvalueDist M X Tpow d P` on constant tuples $(P,\dots,P)$ and $0$ elsewhere. -/
theorem partialTrace_normTorusLinkStateF_eq_diagonal {I : Type*} [Fintype I] [DecidableEq I]
    (M : ModularFusionRing I) (X : Matrix I I ℂ) (Tpow : I → ℂ) (d : ℕ) (hd : 1 ≤ d)
    {Λ : Finset (Fin d)} (hΛ : Λ.Nonempty) (hΛc : (Finset.univ \ Λ).Nonempty) :
    reducedDensityMatrixF M X Tpow d hd Λ =
      Matrix.diagonal (fun σ₀ : Λ → I ↦ (reducedEigenvalues M X Tpow d Λ σ₀ : ℂ)) := by
  obtain ⟨i₀, hi₀⟩ := hΛ
  obtain ⟨j₀, hj₀⟩ := hΛc
  let j₀_sub : {i : ↥(Finset.univ : Finset (Fin d)) // (i : Fin d) ∉ Λ} :=
    ⟨⟨j₀, Finset.mem_univ j₀⟩, (Finset.mem_sdiff.mp hj₀).2⟩
  ext σ₀ τ₀
  rw [reducedDensityMatrixF_def, TauCeti.QuantumSpin.partialTrace_apply, Matrix.diagonal_apply]
  simp only [Matrix.submatrix_apply, pureStateDensityMatrix_apply]
  by_cases hσ_const : ∃ P : I, σ₀ = fun _ ↦ P
  · obtain ⟨P, rfl⟩ := hσ_const
    by_cases hτ : (fun _ : Λ ↦ P) = τ₀
    · subst hτ
      rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
        reducedEigenvalues_const M X Tpow d ⟨i₀, hi₀⟩ P, Finset.sum_eq_single (fun _ ↦ P)]
      · have hfun : univConfigEquiv I d ((TauCeti.QuantumSpin.configurationEquiv
            (Finset.subset_univ Λ)).symm (fun _ : Λ ↦ P, fun _ ↦ P)) = fun _ ↦ P := by
          ext i; by_cases hi : i ∈ Λ
          · simpa using TauCeti.QuantumSpin.configurationEquiv_symm_apply_of_mem
              (Finset.subset_univ Λ) (fun _ : Λ ↦ P, fun _ ↦ P)
              (i := ⟨i, Finset.mem_univ _⟩) hi
          · simpa using TauCeti.QuantumSpin.configurationEquiv_symm_apply_of_notMem
              (Finset.subset_univ Λ) (fun _ : Λ ↦ P, fun _ ↦ P)
              (i := ⟨i, Finset.mem_univ _⟩) hi
        rw [hfun, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow,
          norm_sq_normTorusLinkStateF_const]
      · intro ζ _ hζ
        rw [normTorusLinkStateF_config_eq_zero M X Tpow d hd _ ζ ?_, zero_mul]
        rintro ⟨Q, hQ1, hQ2⟩
        have hPQ : P = Q := congrFun hQ1 ⟨i₀, hi₀⟩
        exact hζ (by subst hPQ; exact hQ2)
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hτ h).elim)]
      refine Finset.sum_eq_zero fun ζ _ ↦ ?_
      by_cases h1 : ∃ Q : I, (fun _ : Λ ↦ P) = (fun _ ↦ Q) ∧ ζ = fun _ ↦ Q
      · obtain ⟨Q, hQ1, hQ2⟩ := h1
        have hPQ : P = Q := congrFun hQ1 ⟨i₀, hi₀⟩
        subst hPQ; subst hQ2
        rw [normTorusLinkStateF_config_eq_zero M X Tpow d hd τ₀ (fun _ ↦ P) ?_, star_zero,
          mul_zero]
        rintro ⟨R, hR1, hR2⟩
        have hPR : P = R := congrFun hR2 j₀_sub
        exact hτ (by subst hPR; exact hR1.symm)
      · rw [normTorusLinkStateF_config_eq_zero M X Tpow d hd (fun _ : Λ ↦ P) ζ h1, zero_mul]
  · rw [Finset.sum_eq_zero]
    · split_ifs with heq
      · subst heq; rw [reducedEigenvalues_of_not_const M X Tpow d hσ_const, Complex.ofReal_zero]
      · rfl
    · intro ζ _
      rw [normTorusLinkStateF_config_eq_zero M X Tpow d hd σ₀ ζ (fun ⟨P, hP, _⟩ ↦
        hσ_const ⟨P, hP⟩), zero_mul]

/-- The reduced density matrix $\rho_A$ in the $\ket{e}$-basis is unitarily conjugate to that
in the $\ket{f}$-basis via $\mathcal{S}^{\otimes \Lambda}$. -/
theorem reducedDensityMatrixE_eq_conj {I : Type*} [Fintype I] [DecidableEq I]
    (M : ModularFusionRing I) (X : Matrix I I ℂ) (Tpow : I → ℂ) (d : ℕ) (hd : 1 ≤ d)
    (Λ : Finset (Fin d)) :
    let W_Λ : Matrix (Λ → I) (Λ → I) ℂ := Matrix.piIsometry (fun _ : Λ ↦ unitarySMatrix M)
    reducedDensityMatrixE M X Tpow d hd Λ =
      W_Λ * reducedDensityMatrixF M X Tpow d hd Λ * W_Λᴴ := by
  intro W_Λ; let e := univConfigEquiv I d
  let eIdx : ↥(Finset.univ : Finset (Fin d)) ≃ Fin d :=
    ⟨Subtype.val, fun i ↦ ⟨i, Finset.mem_univ i⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hW_sub : (tensorBasisChange M d).submatrix e e =
      Matrix.piIsometry (fun _ : ↥(Finset.univ : Finset (Fin d)) ↦ unitarySMatrix M) := by
    ext σ τ; simp only [Matrix.submatrix_apply, tensorBasisChange_apply,
      Matrix.piIsometry_apply, e, univConfigEquiv_apply]
    exact (Fintype.prod_equiv eIdx _ _ fun _ ↦ rfl).symm
  have hWh_sub : ((tensorBasisChange M d)ᴴ).submatrix e e =
      (Matrix.piIsometry (fun _ : ↥(Finset.univ : Finset (Fin d)) ↦ unitarySMatrix M))ᴴ := by
    rw [← Matrix.conjTranspose_submatrix, hW_sub]
  have hsubE : (pureStateDensityMatrix (normTorusLinkStateE M X Tpow d hd)).submatrix e e =
      Matrix.piIsometry (fun _ : ↥(Finset.univ : Finset (Fin d)) ↦ unitarySMatrix M) *
        ((pureStateDensityMatrix (normTorusLinkStateF M X Tpow d hd)).submatrix e e) *
          (Matrix.piIsometry
            (fun _ : ↥(Finset.univ : Finset (Fin d)) ↦ unitarySMatrix M))ᴴ := by
    rw [← mulVec_tensorBasisChange_normTorusLinkStateF M X Tpow d hd,
      pureStateDensityMatrix_mulVec, ← Matrix.submatrix_mul_equiv _ _ e e e,
      ← Matrix.submatrix_mul_equiv _ _ e e e, hW_sub, hWh_sub]
  rw [reducedDensityMatrixE_def, reducedDensityMatrixF_def, hsubE]
  exact partialTrace_piIsometry_conj (Finset.subset_univ Λ) (fun _ ↦ unitarySMatrix M)
    (fun _ ↦ unitarySMatrix_conjTranspose_mul_self M) _

/-- `reducedDensityMatrixF` is a density matrix whenever $0 < \mathrm{NF}$. -/
theorem isDensityMatrix_reducedDensityMatrixF {I : Type*} [Fintype I] [DecidableEq I]
    (M : ModularFusionRing I) (X : Matrix I I ℂ) (Tpow : I → ℂ) (d : ℕ) (hd : 1 ≤ d)
    (hnf : 0 < normFactor M X Tpow d) (Λ : Finset (Fin d)) :
    (reducedDensityMatrixF M X Tpow d hd Λ).IsDensityMatrix := by
  rw [Matrix.isDensityMatrix_iff]
  have hdm := isDensityMatrix_pureState (sum_norm_sq_normTorusLinkStateF M X Tpow d hd hnf)
  have hsub := (Matrix.isDensityMatrix_submatrix_equiv (univConfigEquiv I d)).mpr hdm
  refine ⟨?_, ?_⟩
  · rw [reducedDensityMatrixF_def]; exact hsub.posSemidef.quantumSpinPartialTrace _
  · rw [reducedDensityMatrixF_def, TauCeti.QuantumSpin.trace_partialTrace, hsub.trace]

/-- `reducedDensityMatrixE` is a density matrix whenever $0 < \mathrm{NF}$. -/
theorem isDensityMatrix_reducedDensityMatrixE {I : Type*} [Fintype I] [DecidableEq I]
    (M : ModularFusionRing I) (X : Matrix I I ℂ) (Tpow : I → ℂ) (d : ℕ) (hd : 1 ≤ d)
    (hnf : 0 < normFactor M X Tpow d) (Λ : Finset (Fin d)) :
    (reducedDensityMatrixE M X Tpow d hd Λ).IsDensityMatrix := by
  rw [reducedDensityMatrixE_eq_conj]
  exact (isDensityMatrix_reducedDensityMatrixF M X Tpow d hd hnf Λ).conj_of_conjTranspose_mul_self
    (Matrix.conjTranspose_mul_piIsometry_of_isometry _
      (fun _ ↦ unitarySMatrix_conjTranspose_mul_self M))

/-- Von Neumann entropy of `reducedDensityMatrixF` equals `finiteShannonEntropy` of
`eigenvalueDist` for every nontrivial bipartition ($\Lambda \neq \emptyset$,
$\Lambda^c \neq \emptyset$). -/
theorem vonNeumannEntropy_reducedDensityMatrixF {I : Type*} [Fintype I] [DecidableEq I]
    (M : ModularFusionRing I) (X : Matrix I I ℂ) (Tpow : I → ℂ) (d : ℕ) (hd : 1 ≤ d)
    {Λ : Finset (Fin d)} (hΛ : Λ.Nonempty) (hΛc : (Finset.univ \ Λ).Nonempty) :
    (reducedDensityMatrixF M X Tpow d hd Λ).vonNeumannEntropy =
      InformationTheory.finiteShannonEntropy (eigenvalueDist M X Tpow d) := by
  rw [partialTrace_normTorusLinkStateF_eq_diagonal M X Tpow d hd hΛ hΛc,
    vonNeumannEntropy_diagonal (reducedEigenvalues_nonneg M X Tpow d Λ),
    InformationTheory.finiteShannonEntropy_eq_sum_negMulLog,
    InformationTheory.finiteShannonEntropy_eq_sum_negMulLog]
  obtain ⟨i₀, hi₀⟩ := hΛ
  let f : I → (Λ → I) := fun P _ ↦ P
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))]
  · rw [Finset.sum_image (fun P _ Q _ h ↦ congrFun h ⟨i₀, hi₀⟩)]
    exact Finset.sum_congr rfl fun P _ ↦ by rw [reducedEigenvalues_const M X Tpow d ⟨i₀, hi₀⟩ P]
  · intro σ₀ _ hσ₀
    have hnot : ¬ ∃ P : I, σ₀ = fun _ ↦ P := fun ⟨P, hP⟩ ↦
      hσ₀ (Finset.mem_image.mpr ⟨P, Finset.mem_univ _, hP.symm⟩)
    rw [reducedEigenvalues_of_not_const M X Tpow d hnot, Real.negMulLog_zero]

/-- Von Neumann entropy of `reducedDensityMatrixE` equals `finiteShannonEntropy` of
`eigenvalueDist`, independently of the nontrivial bipartition $\Lambda$. -/
theorem vonNeumannEntropy_reducedDensityMatrixE {I : Type*} [Fintype I] [DecidableEq I]
    (M : ModularFusionRing I) (X : Matrix I I ℂ) (Tpow : I → ℂ) (d : ℕ) (hd : 1 ≤ d)
    {Λ : Finset (Fin d)} (hΛ : Λ.Nonempty) (hΛc : (Finset.univ \ Λ).Nonempty) :
    (reducedDensityMatrixE M X Tpow d hd Λ).vonNeumannEntropy =
      InformationTheory.finiteShannonEntropy (eigenvalueDist M X Tpow d) := by
  rw [reducedDensityMatrixE_eq_conj,
    Matrix.vonNeumannEntropy_conj_of_conjTranspose_mul_self
      (Matrix.conjTranspose_mul_piIsometry_of_isometry _
        (fun _ ↦ unitarySMatrix_conjTranspose_mul_self M)),
    vonNeumannEntropy_reducedDensityMatrixF M X Tpow d hd hΛ hΛc]

end DensityAndEntropy

/-! ### 4. Counterexample for Line 161 ($\rho_{\mathrm{total}}$ Is Not Diagonal) -/

section TotalDensityCounterexample

/-- Whenever $\psi$ has two nonzero entries $x \neq y$, $\ket{\psi}\bra{\psi}$ has a nonzero
$(x, y)$-entry and is not diagonal. -/
theorem not_isDiag_pureStateDensityMatrix_of_two_nonzero {α : Type*} {ψ : α → ℂ} {x y : α}
    (hxy : x ≠ y) (hx : ψ x ≠ 0) (hy : ψ y ≠ 0) :
    pureStateDensityMatrix ψ x y ≠ 0 ∧ ¬ (pureStateDensityMatrix ψ).IsDiag := by
  have hne : pureStateDensityMatrix ψ x y ≠ 0 := by
    rw [pureStateDensityMatrix_apply]; exact mul_ne_zero hx (star_ne_zero.mpr hy)
  refine ⟨hne, fun hdiag ↦ hne (hdiag hxy)⟩

private lemma semion_hopf_entry (P : ZMod 2) :
    torusLinkEntryAmplitude ModularFusionRing.semion 1 ModularFusionRing.semion.twist P =
      if P = 0 then (1 + Complex.I) / 2 else (1 - Complex.I) / 2 := by
  rw [torusLinkEntryAmplitude_eq_sum]
  have hsum : ∀ f : ZMod 2 → ℂ, ∑ x : ZMod 2, f x = f 0 + f 1 := Fin.sum_univ_two
  have hunit : ModularFusionRing.semion.unit = 0 := rfl
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have hsqrt : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num)
  have hs00 : ModularFusionRing.semion.sMatrix 0 0 = 1 :=
    show (if (0 : ZMod 2) = 0 ∨ (0 : ZMod 2) = 0 then (1 : ℂ) else -1) = 1 from
      ite_eq_left_iff.mpr fun h ↦ (h (Or.inl rfl)).elim
  have hs01 : ModularFusionRing.semion.sMatrix 0 1 = 1 :=
    show (if (0 : ZMod 2) = 0 ∨ (1 : ZMod 2) = 0 then (1 : ℂ) else -1) = 1 from
      ite_eq_left_iff.mpr fun h ↦ (h (Or.inl rfl)).elim
  have hs10 : ModularFusionRing.semion.sMatrix 1 0 = 1 :=
    show (if (1 : ZMod 2) = 0 ∨ (0 : ZMod 2) = 0 then (1 : ℂ) else -1) = 1 from
      ite_eq_left_iff.mpr fun h ↦ (h (Or.inr rfl)).elim
  have hs11 : ModularFusionRing.semion.sMatrix 1 1 = -1 :=
    show (if (1 : ZMod 2) = 0 ∨ (1 : ZMod 2) = 0 then (1 : ℂ) else -1) = -1 from
      ite_eq_right_iff.mpr fun h ↦ (not_or.mpr ⟨h10, h10⟩ h).elim
  have ht0 : ModularFusionRing.semion.twist 0 = 1 := ModularFusionRing.semion.twist_unit
  have ht1 : ModularFusionRing.semion.twist 1 = Complex.I :=
    show (if (1 : ZMod 2) = 0 then (1 : ℂ) else Complex.I) = Complex.I from
      ite_eq_right_iff.mpr fun h ↦ (h10 h).elim
  simp only [hsum, Matrix.one_apply, h10, h01, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add,
    unitarySMatrix_apply, ModularFusionRing.semion_globalDim, hunit, hs00, hs01, ht0, ht1]
  by_cases hP : P = 0
  · subst hP; simp only [↓reduceIte, hs00, hs01, Complex.star_def, map_inv₀,
      Complex.conj_ofReal, mul_one]
    calc (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ +
          (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ * Complex.I
        = ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ))⁻¹ * (1 + Complex.I) := by ring
      _ = (1 + Complex.I) / 2 := by rw [hsqrt]; ring
  · have hP1 : P = 1 := by revert P hP; decide
    subst hP1; simp only [h10, ↓reduceIte, hs10, hs11, Complex.star_def, map_mul, map_inv₀,
      Complex.conj_ofReal, map_one, map_neg, mul_one]
    calc (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ +
          (Real.sqrt 2 : ℂ)⁻¹ * -1 * (Real.sqrt 2 : ℂ)⁻¹ * Complex.I
        = ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ))⁻¹ * (1 - Complex.I) := by ring
      _ = (1 - Complex.I) / 2 := by rw [hsqrt]; ring

private lemma semion_hopf_norm_sq (s : ℂ)
    (hs : s = (1 + Complex.I) / 2 ∨ s = (1 - Complex.I) / 2) :
    ‖s‖ ^ 2 = 1 / 2 := by
  rcases hs with rfl | rfl <;>
    (rw [norm_div, Complex.norm_ofNat, div_pow, Complex.sq_norm]; norm_num [Complex.normSq_apply])

/-- Normalization factor $\mathrm{NF} = 1$ for the 2-party semion Hopf link ($d = 2$). -/
theorem semion_hopf_normFactor :
    normFactor ModularFusionRing.semion 1 ModularFusionRing.semion.twist 2 = 1 := by
  rw [normFactor_def]
  have hsum : ∀ f : ZMod 2 → ℝ, ∑ x : ZMod 2, f x = f 0 + f 1 := Fin.sum_univ_two
  have hq : ∀ P : ZMod 2, ModularFusionRing.semion.qdim P = 1 := fun _ ↦ rfl
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  simp only [hsum, sectorWeight_apply, hq, one_pow, div_one, semion_hopf_entry, ↓reduceIte, h10]
  rw [semion_hopf_norm_sq _ (Or.inl rfl), semion_hopf_norm_sq _ (Or.inr rfl)]; norm_num

/-- Concrete counterexample to line 161 of `arXiv:2601.00406v1`: for the 2-party
semion Hopf link ($d = 2, X = I, \mathcal{T}$), $\rho_{\mathrm{total}}$ in the $\ket{f}$-basis
is NOT diagonal, whereas $\rho_A$ IS diagonal with von Neumann entropy $\ln 2$. -/
theorem semion_hopf_total_not_isDiag_and_reduced_isDiag :
    let ψF := normTorusLinkStateF ModularFusionRing.semion 1 ModularFusionRing.semion.twist 2
      (by omega)
    let Λ : Finset (Fin 2) := {0}
    let ρA := reducedDensityMatrixF ModularFusionRing.semion 1 ModularFusionRing.semion.twist 2
      (by omega) Λ
    let ρAE := reducedDensityMatrixE ModularFusionRing.semion 1 ModularFusionRing.semion.twist 2
      (by omega) Λ
    (pureStateDensityMatrix ψF).IsDensityMatrix ∧
      ¬ (pureStateDensityMatrix ψF).IsDiag ∧
      ρA.IsDiag ∧
      ρAE.vonNeumannEntropy = Real.log 2 := by
  intro ψF Λ ρA ρAE
  have hnf : 0 < normFactor ModularFusionRing.semion 1 ModularFusionRing.semion.twist 2 := by
    rw [semion_hopf_normFactor]; exact zero_lt_one
  have hdm : (pureStateDensityMatrix ψF).IsDensityMatrix :=
    isDensityMatrix_pureState
      (sum_norm_sq_normTorusLinkStateF ModularFusionRing.semion 1 _ 2 (by omega) hnf)
  have hxy : (fun _ : Fin 2 ↦ (0 : ZMod 2)) ≠ (fun _ : Fin 2 ↦ (1 : ZMod 2)) := fun h ↦
    (by decide : (0 : ZMod 2) ≠ 1) (congrFun h 0)
  have hq : ∀ P : ZMod 2, ModularFusionRing.semion.qdim P = 1 := fun _ ↦ rfl
  have hx : ψF (fun _ ↦ 0) ≠ 0 := by
    have hval : ψF (fun _ ↦ 0) = (1 + Complex.I) / 2 := by
      dsimp only [ψF]
      rw [normTorusLinkStateF_const, semion_hopf_normFactor, Real.sqrt_one, Complex.ofReal_one,
        inv_one, one_mul, hq, Complex.ofReal_one, one_pow, div_one, semion_hopf_entry]
      simp
    rw [hval]; intro h; have := congrArg Complex.re h; norm_num at this
  have hy : ψF (fun _ ↦ 1) ≠ 0 := by
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    have hval : ψF (fun _ ↦ 1) = (1 - Complex.I) / 2 := by
      dsimp only [ψF]
      rw [normTorusLinkStateF_const, semion_hopf_normFactor, Real.sqrt_one, Complex.ofReal_one,
        inv_one, one_mul, hq, Complex.ofReal_one, one_pow, div_one, semion_hopf_entry]
      simp [h10]
    rw [hval]; intro h; have := congrArg Complex.re h; norm_num at this
  have hnotdiag := (not_isDiag_pureStateDensityMatrix_of_two_nonzero hxy hx hy).2
  have hΛ : Λ.Nonempty := ⟨0, Finset.mem_singleton_self 0⟩
  have hΛc : (Finset.univ \ Λ).Nonempty := ⟨1, by decide⟩
  have hrdiag : ρA.IsDiag := by
    rw [show ρA = Matrix.diagonal (fun σ₀ : Λ → ZMod 2 ↦
        (reducedEigenvalues ModularFusionRing.semion 1 ModularFusionRing.semion.twist 2 Λ σ₀ :
          ℂ)) from
      partialTrace_normTorusLinkStateF_eq_diagonal ModularFusionRing.semion 1 _ 2 (by omega)
        hΛ hΛc]
    exact Matrix.isDiag_diagonal _
  have hent : ρAE.vonNeumannEntropy = Real.log 2 := by
    rw [show ρAE = reducedDensityMatrixE ModularFusionRing.semion 1
        ModularFusionRing.semion.twist 2 (by omega) Λ from rfl,
      vonNeumannEntropy_reducedDensityMatrixE ModularFusionRing.semion 1 _ 2 (by omega) hΛ hΛc,
      InformationTheory.finiteShannonEntropy_def]
    have hsum : ∀ f : ZMod 2 → ℝ, ∑ x : ZMod 2, f x = f 0 + f 1 := Fin.sum_univ_two
    have heig (P : ZMod 2) :
        eigenvalueDist ModularFusionRing.semion 1 ModularFusionRing.semion.twist 2 P = 1 / 2 := by
      rw [eigenvalueDist_apply, hq, one_pow, div_one, semion_hopf_normFactor, div_one,
        sectorWeight_apply, semion_hopf_entry]
      by_cases hP : P = 0
      · subst hP; simp only [↓reduceIte]; exact semion_hopf_norm_sq _ (Or.inl rfl)
      · simp only [hP, ↓reduceIte]; exact semion_hopf_norm_sq _ (Or.inr rfl)
    simp only [hsum, heig]
    rw [Real.log_div one_ne_zero two_ne_zero, Real.log_one, zero_sub]; ring
  exact ⟨hdm, hnotdiag, hrdiag, hent⟩

end TotalDensityCounterexample

end Papers.arxiv_2601_00406
