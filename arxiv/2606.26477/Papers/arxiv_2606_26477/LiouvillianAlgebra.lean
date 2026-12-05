module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonel Bixano, Guillermo López-Alvarez,
   Victor Alberto Cruz-Barriguete, V. G. Ibarra-Sierra, José Luis Cardoso, Juan Carlos
   Sandoval-Santana, Alejandro Kunold, "Algebraic structures of the Lindblad equation",
   arXiv:2606.26477 (v1), https://arxiv.org/abs/2606.26477v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_26477.StructureConstants
import TauCeti.LinearAlgebra.Matrix.Pauli

/-!
# Liouvillian Algebra and Basis Projections

This module formalizes Section 4 (`sec:vectorization`, lines 482--826) of `arXiv:2606.26477v1`,
projecting `liouvilleH`, `liouvilleL`, and `liouvillian` onto an orthonormal Hermitian matrix
basis `b : HermitianBasis κ ι`. It proves the repaired superoperator expansions in terms of
`CMat`, `BMat`, `ZMat`, and `XMat`, the identity-element reduction, the Hermitian coefficient
matrix `lambdaMatrix`, and concrete `2 × 2` counterexamples to four Section 4 errata.

## Main declarations

* `Papers.arxiv_2606_26477.hamiltonianRealCoeff`,
  `Papers.arxiv_2606_26477.liouvilleH_eq_sum`,
  `Papers.arxiv_2606_26477.superopMatrix_liouvilleH`: real Hamiltonian coordinates and repaired
  Lie structure-constant matrix representation of `liouvilleH`.
* `Papers.arxiv_2606_26477.gammaBasis`, `Papers.arxiv_2606_26477.liouvilleL_eq_sum_basis`,
  `Papers.arxiv_2606_26477.trace_basis_anticomm_mul`,
  `Papers.arxiv_2606_26477.superopMatrix_liouvilleL`,
  `Papers.arxiv_2606_26477.superopMatrix_liouvillian_eq_CMat_BMat_ZMat`: transformed rate matrix
  `Γ` and the repaired projection of `liouvilleL` and `liouvillian`.
* `Papers.arxiv_2606_26477.ZMat_eq_smul_XMat`, `Papers.arxiv_2606_26477.CMat_eq_smul_XMat_sub`,
  `Papers.arxiv_2606_26477.BMat_eq_smul_XMat_add`, `Papers.arxiv_2606_26477.gammaZTrace`,
  `Papers.arxiv_2606_26477.lambdaMatrix`,
  `Papers.arxiv_2606_26477.superopMatrix_liouvillian_eq_lambdaMatrix`: identity-element reduction
  and the unified contraction `L = ∑ k l, Λ_{k,l} X_{k,l}`.
* `Papers.arxiv_2606_26477.erratum_superopMatrix_liouvilleH_paper_counterexample`,
  `Papers.arxiv_2606_26477.erratum_liouvilleL_dummy_index_paper_counterexample`,
  `Papers.arxiv_2606_26477.erratum_ZMat_eq_XMat_coeff_paper_counterexample`,
  `Papers.arxiv_2606_26477.erratum_lambdaMatrix_paper_counterexample`: counterexamples to four
  discrepancies in Section 4 of the source preprint.

## Source correspondence

* Section 4 (`sec:vectorization`, lines 482--826): `eq:hamiltonianexpansion00`,
  L539, repaired L547/558, repaired `eq:liouvilleLpart01`, `eq:Gammafromgamma`,
  `eq:liouvilleLpart03`, `eq:trfourh03`, L722, repaired `eq:liouvillefull00`, repaired L752--762,
  repaired `eq:liouville02`, `eq:liouvillefull01`, and repaired `eq:Lambdadef00`.
-/

public section
noncomputable section

namespace Papers.arxiv_2606_26477

open Complex Matrix

section ConcreteQubitBasis

private lemma inv_sqrt_two_sq :
    ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) = (1 / 2 : ℂ) := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

private noncomputable def qubitBasis : HermitianBasis (Fin 2) (Fin 4) where
  op
    | 0 => ((Real.sqrt 2)⁻¹ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
    | 1 => ((Real.sqrt 2)⁻¹ : ℂ) • TauCeti.pauli ![1, 0, 0]
    | 2 => ((Real.sqrt 2)⁻¹ : ℂ) • TauCeti.pauli ![0, 1, 0]
    | 3 => ((Real.sqrt 2)⁻¹ : ℂ) • TauCeti.pauli ![0, 0, 1]
  isHermitian i := by
    have hsmul : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, M.IsHermitian →
        (((Real.sqrt 2)⁻¹ : ℂ) • M).IsHermitian := by
      intro M hM
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hM.eq]
      congr 1
      simp
    fin_cases i
    · exact hsmul _ isHermitian_one
    · exact hsmul _ (TauCeti.isHermitian_pauli _)
    · exact hsmul _ (TauCeti.isHermitian_pauli _)
    · exact hsmul _ (TauCeti.isHermitian_pauli _)
  trace_mul_self i := by
    fin_cases i <;>
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
        ← mul_assoc, inv_sqrt_two_sq]
    · norm_num [Matrix.trace_one]
    all_goals
      rw [TauCeti.trace_pauli_mul_pauli]
      norm_num [dotProduct, Fin.sum_univ_three]
  trace_mul_ne {i j} hij := by
    fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
    all_goals
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
        ← mul_assoc, inv_sqrt_two_sq, Matrix.one_mul, Matrix.mul_one]
    any_goals rw [TauCeti.trace_pauli]; simp
    all_goals
      rw [TauCeti.trace_pauli_mul_pauli]
      norm_num [dotProduct, Fin.sum_univ_three]
  card_eq := rfl

end ConcreteQubitBasis

section HamiltonianProjection

variable {κ ι : Type*} [Fintype κ] [Fintype ι] (b : HermitianBasis κ ι)

/-- Real Hamiltonian expansion coefficient `H_j = Re tr(H * b j)` in an orthonormal Hermitian
basis `b`. -/
def hamiltonianRealCoeff (H : Matrix κ κ ℂ) (j : ι) : ℝ :=
  (b.coord H j).re

/-- Definitional formula for `hamiltonianRealCoeff`. -/
theorem hamiltonianRealCoeff_def (H : Matrix κ κ ℂ) :
    hamiltonianRealCoeff b H = fun j ↦ (b.coord H j).re := by
  rfl

/-- Componentwise formula for `hamiltonianRealCoeff`. -/
@[simp]
theorem hamiltonianRealCoeff_apply (H : Matrix κ κ ℂ) (j : ι) :
    hamiltonianRealCoeff b H j = (b.coord H j).re := by
  rfl

/-- For a Hermitian matrix `H`, `hamiltonianRealCoeff b H j` casts to `b.coord H j`. -/
theorem ofReal_hamiltonianRealCoeff {H : Matrix κ κ ℂ} (hH : H.IsHermitian) (j : ι) :
    (hamiltonianRealCoeff b H j : ℂ) = b.coord H j := by
  apply Complex.ext
  · rfl
  · rw [Complex.ofReal_im, b.coord_im_eq_zero_of_isHermitian hH j]

/-- Expansion of a Hermitian matrix `H` in its real basis coordinates (Paper Eq.
`eq:hamiltonianexpansion00`). -/
theorem hamiltonian_eq_sum_realCoeff {H : Matrix κ κ ℂ} (hH : H.IsHermitian) :
    H = ∑ j, (hamiltonianRealCoeff b H j : ℂ) • b j := by
  conv_lhs => rw [← b.expansion H]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ofReal_hamiltonianRealCoeff b hH j, b.coord_apply]

/-- Expansion of `liouvilleH ℏ H ρ` in the structure constants `cConst` (Paper L539). -/
theorem liouvilleH_eq_sum [DecidableEq κ] (ℏ : ℝ) (H ρ : Matrix κ κ ℂ) :
    liouvilleH ℏ H ρ =
      (1 / (ℏ : ℂ)) • ∑ i, ∑ j, ∑ k,
        (b.coord H j * (cConst b i j k : ℂ) * b.coord ρ k) • b i := by
  rw [liouvilleH_apply]
  have hH : H = ∑ j, b.coord H j • b j := by simpa [b.coord_apply] using (b.expansion H).symm
  have hρ : ρ = ∑ k, b.coord ρ k • b k := by simpa [b.coord_apply] using (b.expansion ρ).symm
  have h1 : H * ρ = ∑ j, ∑ k, (b.coord H j * b.coord ρ k) • (b j * b k) := by
    conv_lhs => rw [hH, hρ]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have h2 : ρ * H = ∑ j, ∑ k, (b.coord H j * b.coord ρ k) • (b k * b j) := by
    conv_lhs => rw [hρ, hH]
    rw [Finset.sum_mul]
    have hswap : ∀ k, (b.coord ρ k • b k) * ∑ j, b.coord H j • b j =
        ∑ j, (b.coord H j * b.coord ρ k) • (b k * b j) := fun k ↦ by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm]
    simp_rw [hswap]
    exact Finset.sum_comm
  rw [h1, h2, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib, ← smul_sub, commutator_basis_eq_sum b, smul_smul,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ ?_
  rw [cConst_cycle2 b i j k]
  congr 1
  have hI : -(Complex.I / (ℏ : ℂ)) * Complex.I = (1 / (ℏ : ℂ)) := by
    rw [neg_mul, div_mul_eq_mul_div, Complex.I_mul_I]
    ring
  calc
    -(Complex.I / (ℏ : ℂ)) * (b.coord H j * b.coord ρ k * Complex.I * (cConst b i j k : ℂ))
      = (-(Complex.I / (ℏ : ℂ)) * Complex.I) *
          (b.coord H j * (cConst b i j k : ℂ) * b.coord ρ k) := by ring
    _ = 1 / (ℏ : ℂ) * (b.coord H j * (cConst b i j k : ℂ) * b.coord ρ k) := by rw [hI]

/-- Entrywise superoperator matrix of `liouvilleH` (repaired Paper L547). -/
theorem superopMatrix_liouvilleH_apply [DecidableEq κ] (ℏ : ℝ) (H : Matrix κ κ ℂ) (i j : ι) :
    b.superopMatrix (liouvilleH ℏ H) i j =
      -(1 / (ℏ : ℂ)) * ∑ k, b.coord H k * (cConst b k i j : ℂ) := by
  classical
  rw [b.superopMatrix_apply, liouvilleH_eq_sum b ℏ H (b j), Matrix.mul_smul, Matrix.trace_smul,
    smul_eq_mul]
  have hbj : ∀ j', b.coord (b j) j' = if j = j' then 1 else 0 := fun j' ↦ by
    rw [b.coord_apply, b.trace_mul]
  have htr : (b i * ∑ i', ∑ k, ∑ j',
      (b.coord H k * (cConst b i' k j' : ℂ) * b.coord (b j) j') • b i').trace =
      -∑ k, b.coord H k * (cConst b k i j : ℂ) := by
    simp only [hbj, Finset.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul,
      smul_eq_mul, b.trace_mul]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hi' : ∀ i' : ι, (∑ j', (b.coord H k * (cConst b i' k j' : ℂ) *
        if j = j' then 1 else 0) * if i = i' then 1 else 0) =
        if i = i' then b.coord H k * (cConst b i' k j : ℂ) else 0 := fun i' ↦ by
      rw [← Finset.sum_mul]
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    simp only [hi', Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [cConst_swap12 b i k j, Complex.ofReal_neg, mul_neg, neg_neg]
  rw [htr]
  ring

/-- Matrix identity for `liouvilleH` in terms of `CMat` (repaired Paper L558). -/
theorem superopMatrix_liouvilleH [DecidableEq κ] (ℏ : ℝ) (H : Matrix κ κ ℂ) :
    b.superopMatrix (liouvilleH ℏ H) =
      (-(1 / (ℏ : ℂ))) • ∑ k, b.coord H k • CMat b k := by
  ext i j
  rw [superopMatrix_liouvilleH_apply]
  simp only [Matrix.smul_apply, Matrix.sum_apply, CMat_apply, smul_eq_mul, Finset.mul_sum]

/-- Real-coefficient matrix identity for `liouvilleH` when `H` is Hermitian. -/
theorem superopMatrix_liouvilleH_of_isHermitian [DecidableEq κ] (ℏ : ℝ) {H : Matrix κ κ ℂ}
    (hH : H.IsHermitian) :
    b.superopMatrix (liouvilleH ℏ H) =
      (-(1 / (ℏ : ℂ))) • ∑ k, (hamiltonianRealCoeff b H k : ℂ) • CMat b k := by
  rw [superopMatrix_liouvilleH]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [ofReal_hamiltonianRealCoeff b hH k]

/-- Counterexample to the positive-sign Hamiltonian superoperator formula printed in Paper L547
and L558 (`b.superopMatrix (liouvilleH 1 H) = ∑ k, b.coord H k • CMat b k`). -/
theorem erratum_superopMatrix_liouvilleH_paper_counterexample :
    ∃ (b : HermitianBasis (Fin 2) (Fin 4)) (H : Matrix (Fin 2) (Fin 2) ℂ),
      H.IsHermitian ∧
      b.superopMatrix (liouvilleH (1 : ℝ) H) ≠ ∑ k, b.coord H k • CMat b k := by
  refine ⟨qubitBasis, TauCeti.pauli ![1, 0, 0], TauCeti.isHermitian_pauli _, ?_⟩
  intro hprint
  have hrep := superopMatrix_liouvilleH qubitBasis (1 : ℝ) (TauCeti.pauli ![1, 0, 0])
  have hneg : qubitBasis.superopMatrix (liouvilleH (1 : ℝ) (TauCeti.pauli ![1, 0, 0])) =
      -qubitBasis.superopMatrix (liouvilleH (1 : ℝ) (TauCeti.pauli ![1, 0, 0])) := by
    conv_lhs => rw [hrep]
    rw [hprint]
    norm_num
  have h32z : qubitBasis.superopMatrix (liouvilleH (1 : ℝ) (TauCeti.pauli ![1, 0, 0])) 3 2 = 0 := by
    have hpt := congrFun₂ hneg 3 2
    simp only [Matrix.neg_apply] at hpt
    linear_combination hpt / 2
  have hcomm : TauCeti.pauli ![1, 0, 0] * TauCeti.pauli ![0, 1, 0] -
      TauCeti.pauli ![0, 1, 0] * TauCeti.pauli ![1, 0, 0] =
      (2 * Complex.I) • TauCeti.pauli ![0, 0, 1] := by
    rw [TauCeti.pauli_mul_sub_mul_pauli]
    congr 1
    ext i
    fin_cases i <;> simp [cross_apply]
  have h2 : qubitBasis 2 = ((Real.sqrt 2)⁻¹ : ℂ) • TauCeti.pauli ![0, 1, 0] := rfl
  have h3 : qubitBasis 3 = ((Real.sqrt 2)⁻¹ : ℂ) • TauCeti.pauli ![0, 0, 1] := rfl
  have hcomm2 : TauCeti.pauli ![1, 0, 0] * qubitBasis 2 -
      qubitBasis 2 * TauCeti.pauli ![1, 0, 0] = (2 * Complex.I) • qubitBasis 3 := by
    rw [h2, h3, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, hcomm, smul_comm]
  have h32 : qubitBasis.superopMatrix (liouvilleH (1 : ℝ) (TauCeti.pauli ![1, 0, 0])) 3 2 = 2 := by
    rw [qubitBasis.superopMatrix_apply, liouvilleH_apply, hcomm2, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
      qubitBasis.trace_mul_self 3]
    simp only [Complex.ofReal_one, div_one, mul_one]
    calc
      -Complex.I * (2 * Complex.I) = -(Complex.I * Complex.I) * 2 := by ring
      _ = 2 := by simp
  rw [h32] at h32z
  norm_num at h32z

end HamiltonianProjection

section LindbladianProjection

variable {κ ι μ : Type*} [Fintype κ] [Fintype ι] [Fintype μ] (b : HermitianBasis κ ι)

/-- Transformed dissipative rate matrix `Γ_{k,l} = ∑ i j, w_{i,k}^* w_{j,l} γ_{i,j}` in the
orthonormal Hermitian basis `b` (Paper Eq. `eq:Gammafromgamma`). -/
def gammaBasis (γ : Matrix μ μ ℂ) (A : μ → Matrix κ κ ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun k l ↦ ∑ i, ∑ j, star (b.coord (A i) k) * b.coord (A j) l * γ i j

/-- Definitional formula for `gammaBasis`. -/
theorem gammaBasis_def (γ : Matrix μ μ ℂ) (A : μ → Matrix κ κ ℂ) :
    gammaBasis b γ A =
      Matrix.of fun k l ↦ ∑ i, ∑ j, star (b.coord (A i) k) * b.coord (A j) l * γ i j := by
  rfl

/-- Entrywise formula for `gammaBasis`. -/
@[simp]
theorem gammaBasis_apply (γ : Matrix μ μ ℂ) (A : μ → Matrix κ κ ℂ) (k l : ι) :
    gammaBasis b γ A k l = ∑ i, ∑ j, star (b.coord (A i) k) * b.coord (A j) l * γ i j := by
  rfl

/-- If the transition-rate matrix `γ` is Hermitian, then so is `gammaBasis b γ A`. -/
theorem gammaBasis_isHermitian {γ : Matrix μ μ ℂ} (hγ : γ.IsHermitian)
    (A : μ → Matrix κ κ ℂ) : (gammaBasis b γ A).IsHermitian := by
  ext k l
  simp only [Matrix.conjTranspose_apply, gammaBasis_apply, star_sum, star_mul, star_star]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hγ.apply i j]
  ring

private lemma sum_smul_mul {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (x : ι₁ → ℂ) (y : ι₂ → ℂ) (f : ι₁ → Matrix κ κ ℂ) (g : ι₂ → Matrix κ κ ℂ) :
    (∑ i, x i • f i) * (∑ j, y j • g j) = ∑ i, ∑ j, (x i * y j) • (f i * g j) := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]

omit [Fintype μ] in
private lemma liouvilleL_summand_eq_basis (γ : Matrix μ μ ℂ)
    (A : μ → Matrix κ κ ℂ) (ρ : Matrix κ κ ℂ) (i j : μ) :
    γ i j • ((2 : ℂ) • (A j * ρ * (A i)ᴴ) - ((A i)ᴴ * A j * ρ + ρ * ((A i)ᴴ * A j))) =
      ∑ m, ∑ k, ∑ l, (star (b.coord (A i) k) * b.coord (A j) l * γ i j) • b.coord ρ m •
        ((2 : ℂ) • (b l * b m * b k) - (b k * b l * b m + b m * (b k * b l))) := by
  have hAi : (A i)ᴴ = ∑ k, star (b.coord (A i) k) • b k := by
    conv_lhs => rw [← b.expansion (A i)]
    simp [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, b.conjTranspose_eq]
  have hAj : A j = ∑ l, b.coord (A j) l • b l := by
    simpa [b.coord_apply] using (b.expansion (A j)).symm
  have hρ : ρ = ∑ m, b.coord ρ m • b m := by
    simpa [b.coord_apply] using (b.expansion ρ).symm
  have h1 : A j * ρ * (A i)ᴴ =
      ∑ m, ∑ k, ∑ l, (star (b.coord (A i) k) * b.coord (A j) l * b.coord ρ m) •
        (b l * b m * b k) := by
    conv_lhs => rw [hAj, hρ, hAi, sum_smul_mul]
    rw [Finset.sum_mul]
    have hmul : ∀ l, (∑ m, (b.coord (A j) l * b.coord ρ m) • (b l * b m)) *
        (∑ k, star (b.coord (A i) k) • b k) =
        ∑ m, ∑ k, (star (b.coord (A i) k) * b.coord (A j) l * b.coord ρ m) •
          (b l * b m * b k) := fun l ↦ by
      rw [sum_smul_mul]
      refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      congr 1; ring
    simp_rw [hmul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_comm
  have h2 : (A i)ᴴ * A j * ρ =
      ∑ m, ∑ k, ∑ l, (star (b.coord (A i) k) * b.coord (A j) l * b.coord ρ m) •
        (b k * b l * b m) := by
    conv_lhs => rw [hAi, hAj, hρ, sum_smul_mul]
    rw [Finset.sum_mul]
    have hmul : ∀ k, (∑ l, (star (b.coord (A i) k) * b.coord (A j) l) • (b k * b l)) *
        (∑ m, b.coord ρ m • b m) =
        ∑ m, ∑ l, (star (b.coord (A i) k) * b.coord (A j) l * b.coord ρ m) •
          (b k * b l * b m) := fun k ↦ by
      rw [sum_smul_mul, Finset.sum_comm]
    simp_rw [hmul]
    exact Finset.sum_comm
  have h3 : ρ * ((A i)ᴴ * A j) =
      ∑ m, ∑ k, ∑ l, (star (b.coord (A i) k) * b.coord (A j) l * b.coord ρ m) •
        (b m * (b k * b l)) := by
    conv_lhs => rw [hρ, hAi, hAj, sum_smul_mul]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1; ring
  have ht1 : γ i j • (2 : ℂ) • (A j * ρ * (A i)ᴴ) =
      ∑ m, ∑ k, ∑ l,
        (star (b.coord (A i) k) * b.coord (A j) l * γ i j) • b.coord ρ m •
          ((2 : ℂ) • (b l * b m * b k)) := by
    rw [h1]
    simp_rw [Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦
      Finset.sum_congr rfl fun l _ ↦ ?_
    congr 1; ring
  have ht2 : γ i j • ((A i)ᴴ * A j * ρ) =
      ∑ m, ∑ k, ∑ l,
        (star (b.coord (A i) k) * b.coord (A j) l * γ i j) • b.coord ρ m •
          (b k * b l * b m) := by
    rw [h2]
    simp_rw [Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦
      Finset.sum_congr rfl fun l _ ↦ ?_
    congr 1; ring
  have ht3 : γ i j • (ρ * ((A i)ᴴ * A j)) =
      ∑ m, ∑ k, ∑ l,
        (star (b.coord (A i) k) * b.coord (A j) l * γ i j) • b.coord ρ m •
          (b m * (b k * b l)) := by
    rw [h3]
    simp_rw [Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦
      Finset.sum_congr rfl fun l _ ↦ ?_
    congr 1; ring
  rw [smul_sub, smul_add, ht1, ht2, ht3]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, smul_sub, smul_add]

/-- Expansion of `liouvilleL γ A ρ` in the orthonormal Hermitian basis `b` (repaired Paper Eq.
`eq:liouvilleLpart01`, correcting dummy index `ρ_k` to `ρ_j`). -/
theorem liouvilleL_eq_sum_basis [DecidableEq κ] (γ : Matrix μ μ ℂ) (A : μ → Matrix κ κ ℂ)
    (ρ : Matrix κ κ ℂ) :
    liouvilleL γ A ρ =
      (1 / 2 : ℂ) • ∑ j, ∑ k, ∑ l,
        gammaBasis b γ A k l • b.coord ρ j •
          ((2 : ℂ) • (b l * b j * b k) - (b k * b l * b j + b j * (b k * b l))) := by
  rw [liouvilleL_apply]
  congr 1
  simp_rw [liouvilleL_summand_eq_basis b γ A ρ]
  conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  symm
  rw [gammaBasis_apply, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_smul]

section DummyIndexErratum

open scoped ComplexOrder

/-- Counterexample to the dummy-index typo `ρ_k(t)` printed in Paper Eq. `eq:liouvilleLpart01`
(line 604) instead of `ρ_j(t)`, witnessed on an actual `2 × 2` density matrix
`ρ = (1/2) (1 + σ_y)` (`IsHermitian`, `PosSemidef`, `trace = 1`). -/
theorem erratum_liouvilleL_dummy_index_paper_counterexample :
    ∃ (b : HermitianBasis (Fin 2) (Fin 4)) (γ : Matrix (Fin 1) (Fin 1) ℂ)
      (A : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ) (ρ : Matrix (Fin 2) (Fin 2) ℂ),
      γ.IsHermitian ∧ γ.PosSemidef ∧
      (∀ i j, ((A i)ᴴ * A j).trace = if i = j then 1 else 0) ∧
      ρ.IsHermitian ∧ ρ.PosSemidef ∧ ρ.trace = 1 ∧
      liouvilleL γ A ρ ≠
        (1 / 2 : ℂ) • ∑ j, ∑ k, ∑ l,
          gammaBasis b γ A k l • b.coord ρ k •
            ((2 : ℂ) • (b l * b j * b k) - (b k * b l * b j + b j * (b k * b l))) := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; Complex.I, 0]
  let ρ : Matrix (Fin 2) (Fin 2) ℂ := (1 / 2 : ℝ) • (1 + TauCeti.pauli ![0, 1, 0])
  have hfac : (1 : Matrix (Fin 2) (Fin 2) ℂ) + TauCeti.pauli ![0, 1, 0] = M * Mᴴ := by
    ext r s
    fin_cases r <;> fin_cases s <;>
      simp [M, TauCeti.pauli_apply, Matrix.mul_apply, Fin.sum_univ_two]
  have hpsd : ρ.PosSemidef := by
    have hmm : (M * Mᴴ).PosSemidef := by
      simpa [Matrix.mul_one] using Matrix.PosSemidef.one.mul_mul_conjTranspose_same M
    have hρM : ρ = (1 / 2 : ℝ) • (M * Mᴴ) := by
      dsimp only [ρ]
      rw [hfac]
    rw [hρM]
    exact hmm.smul (by norm_num)
  have htr_rho : ρ.trace = 1 := by
    simp only [ρ, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
      Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one, TauCeti.trace_pauli]
    norm_num
  refine ⟨qubitBasis, 1, fun _ ↦ qubitBasis 1, ρ, isHermitian_one, Matrix.PosSemidef.one, ?_,
    hpsd.isHermitian, hpsd, htr_rho, ?_⟩
  · intro i j
    fin_cases i; fin_cases j
    simp [qubitBasis.conjTranspose_eq, qubitBasis.trace_mul_self]
  · intro hprint
    have hΓ : ∀ k l : Fin 4, gammaBasis qubitBasis (1 : Matrix (Fin 1) (Fin 1) ℂ)
        (fun _ ↦ qubitBasis 1) k l = if k = 1 ∧ l = 1 then 1 else 0 := by
      intro k l
      simp only [gammaBasis_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        Matrix.one_apply, ↓reduceIte, mul_one, qubitBasis.coord_apply, qubitBasis.trace_mul]
      by_cases hk : k = 1 <;> by_cases hl : l = 1 <;> simp [hk, hl, eq_comm]
    have hcoord1 : (ρ * qubitBasis 1).trace = 0 := by
      have hb1 : qubitBasis 1 = ((Real.sqrt 2)⁻¹ : ℂ) • TauCeti.pauli ![1, 0, 0] := rfl
      simp only [ρ, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
        hb1, Matrix.smul_mul, Matrix.mul_smul, add_mul, Matrix.one_mul, Matrix.trace_smul,
        Matrix.trace_add, TauCeti.trace_pauli, TauCeti.trace_pauli_mul_pauli, smul_eq_mul]
      norm_num [dotProduct, Fin.sum_univ_three]
    have hrhs0 : ((1 / 2 : ℂ) • ∑ j, ∑ k, ∑ l,
        gammaBasis qubitBasis (1 : Matrix (Fin 1) (Fin 1) ℂ) (fun _ ↦ qubitBasis 1) k l •
          qubitBasis.coord ρ k •
          ((2 : ℂ) • (qubitBasis l * qubitBasis j * qubitBasis k) -
            (qubitBasis k * qubitBasis l * qubitBasis j +
              qubitBasis j * (qubitBasis k * qubitBasis l)))) = 0 := by
      simp_rw [hΓ, qubitBasis.coord_apply]
      refine smul_eq_zero_of_right _
        (Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_)
      by_cases hk : k = 1
      · subst hk; simp [hcoord1]
      · simp [hk]
    rw [hrhs0] at hprint
    have htr0 : (qubitBasis 2 *
        liouvilleL (1 : Matrix (Fin 1) (Fin 1) ℂ) (fun _ ↦ qubitBasis 1) ρ).trace = 0 := by
      rw [hprint, Matrix.mul_zero, Matrix.trace_zero]
    have hb1 : qubitBasis 1 = ((Real.sqrt 2)⁻¹ : ℂ) • TauCeti.pauli ![1, 0, 0] := rfl
    have hb2 : qubitBasis 2 = ((Real.sqrt 2)⁻¹ : ℂ) • TauCeti.pauli ![0, 1, 0] := rfl
    have hb11 : qubitBasis 1 * qubitBasis 1 = (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [hb1, Matrix.smul_mul, Matrix.mul_smul, TauCeti.pauli_mul_self, smul_smul, smul_smul]
      have hdot : (![1, 0, 0] : Fin 3 → ℝ) ⬝ᵥ ![1, 0, 0] = 1 := by
        norm_num [dotProduct, Fin.sum_univ_three]
      rw [hdot, Complex.ofReal_one, mul_one, inv_sqrt_two_sq]
    have hb12 : qubitBasis 1 * qubitBasis 2 = -(qubitBasis 2 * qubitBasis 1) := by
      rw [hb1, hb2]
      simp only [Matrix.smul_mul, Matrix.mul_smul, TauCeti.pauli_mul_pauli]
      have hdot1 : (![1, 0, 0] : Fin 3 → ℝ) ⬝ᵥ ![0, 1, 0] = 0 := by
        norm_num [dotProduct, Fin.sum_univ_three]
      have hdot2 : (![0, 1, 0] : Fin 3 → ℝ) ⬝ᵥ ![1, 0, 0] = 0 := by
        norm_num [dotProduct, Fin.sum_univ_three]
      have hcross : (![0, 1, 0] : Fin 3 → ℝ) ⨯₃ ![1, 0, 0] =
          -((![1, 0, 0] : Fin 3 → ℝ) ⨯₃ ![0, 1, 0]) := (cross_anticomm _ _).symm
      rw [hdot1, hdot2, Complex.ofReal_zero, zero_smul, zero_add, zero_add, hcross, map_neg,
        smul_neg, smul_neg, smul_neg, neg_neg]
    have hL1 : liouvilleL (1 : Matrix (Fin 1) (Fin 1) ℂ) (fun _ ↦ qubitBasis 1) 1 = 0 := by
      rw [liouvilleL_apply]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.one_apply,
        qubitBasis.conjTranspose_eq, Matrix.mul_one, Matrix.one_mul, two_smul, sub_self, smul_zero]
    have hσy : TauCeti.pauli ![0, 1, 0] = (Real.sqrt 2 : ℂ) • qubitBasis 2 := by
      rw [hb2, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (by positivity)), one_smul]
    have hL2 : liouvilleL (1 : Matrix (Fin 1) (Fin 1) ℂ) (fun _ ↦ qubitBasis 1) (qubitBasis 2) =
        -(qubitBasis 2) := by
      rw [liouvilleL_apply]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.one_apply,
        ↓reduceIte, one_smul, qubitBasis.conjTranspose_eq]
      have hb121 : qubitBasis 1 * qubitBasis 2 * qubitBasis 1 = -(1 / 2 : ℂ) • qubitBasis 2 := by
        rw [hb12, neg_mul, Matrix.mul_assoc, hb11, Matrix.mul_smul, Matrix.mul_one, ← neg_smul]
      rw [hb121, hb11]
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
      rw [← two_smul ℂ ((1 / 2 : ℂ) • qubitBasis 2), smul_smul, smul_smul]
      module
    have hρ_dec : ρ = (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        ((1 / 2 : ℂ) * (Real.sqrt 2 : ℂ)) • qubitBasis 2 := by
      dsimp only [ρ]
      rw [hσy]
      ext a b
      simp [Complex.real_smul]
      ring
    have hLρ : liouvilleL (1 : Matrix (Fin 1) (Fin 1) ℂ) (fun _ ↦ qubitBasis 1) ρ =
        -((1 / 2 : ℂ) * (Real.sqrt 2 : ℂ)) • qubitBasis 2 := by
      rw [hρ_dec, map_add, map_smul, map_smul, hL1, hL2, smul_zero, zero_add, smul_neg, ← neg_smul]
    rw [hLρ, Matrix.mul_smul, Matrix.trace_smul, qubitBasis.trace_mul_self 2, smul_eq_mul,
      mul_one, neg_eq_zero, mul_eq_zero] at htr0
    rcases htr0 with hhalf | hsqrt
    · norm_num at hhalf
    · exact Complex.ofReal_ne_zero.mpr (by positivity) hsqrt

end DummyIndexErratum

/-- Entrywise superoperator matrix of `liouvilleL` (Paper Eq. `eq:liouvilleLpart03`). -/
theorem superopMatrix_liouvilleL_apply [DecidableEq κ] (γ : Matrix μ μ ℂ)
    (A : μ → Matrix κ κ ℂ) (i j : ι) :
    b.superopMatrix (liouvilleL γ A) i j =
      (1 / 2 : ℂ) * ∑ k, ∑ l, gammaBasis b γ A k l *
        ((2 : ℂ) * (b i * b l * b j * b k).trace -
          (b i * (b k * b l * b j + b j * (b k * b l))).trace) := by
  classical
  rw [b.superopMatrix_apply, liouvilleL_eq_sum_basis b γ A (b j), Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul]
  congr 1
  have hbj : ∀ j', b.coord (b j) j' = if j = j' then 1 else 0 := fun j' ↦ by
    rw [b.coord_apply, b.trace_mul]
  simp only [hbj, Finset.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul,
    smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
    Matrix.mul_assoc]

/-- Trace identity for the nested product anticommutator `tr(b i * {b k * b l, b j})` in terms
of `zConst` and `BMat` (Paper Eq. `eq:trfourh03`). -/
theorem trace_basis_anticomm_mul (i k l j : ι) :
    (b i * (b k * b l * b j + b j * (b k * b l))).trace =
      (1 / 2 : ℂ) * ∑ p, zConst b k l p * BMat b p i j := by
  rw [basis_mul_eq_half_sum_zConst b k l, Matrix.smul_mul, Matrix.mul_smul, ← smul_add,
    Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  congr 1
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_add, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    BMat_apply, bConst_swap12 b i p j, ofReal_bConst]

/-- Matrix representation of the dissipative Lindbladian `liouvilleL` in terms of `ZMat` and
`BMat` (Paper L722). -/
theorem superopMatrix_liouvilleL [DecidableEq κ] (γ : Matrix μ μ ℂ) (A : μ → Matrix κ κ ℂ) :
    b.superopMatrix (liouvilleL γ A) =
      (1 / 4 : ℂ) • ∑ k, ∑ l, gammaBasis b γ A k l •
        (ZMat b k * (ZMat b l).map star - ∑ p, zConst b k l p • BMat b p) := by
  ext i j
  rw [superopMatrix_liouvilleL_apply]
  simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.sub_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [trace_four_basis_eq_ZMat_mul, trace_basis_anticomm_mul]
  ring

/-- Matrix representation of `liouvilleL` in terms of `XMat` and `BMat`. -/
theorem superopMatrix_liouvilleL_eq_XMat [DecidableEq κ] (γ : Matrix μ μ ℂ)
    (A : μ → Matrix κ κ ℂ) :
    b.superopMatrix (liouvilleL γ A) =
      ∑ k, ∑ l, gammaBasis b γ A k l • XMat b k l -
        (1 / 4 : ℂ) • ∑ k, ∑ l, gammaBasis b γ A k l • ∑ p, zConst b k l p • BMat b p := by
  rw [superopMatrix_liouvilleL]
  simp only [smul_sub, Finset.sum_sub_distrib, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [smul_comm (1 / 4 : ℂ) (gammaBasis b γ A k l), ← XMat_def]

/-- Matrix representation of the full Liouvillian `liouvillian` in terms of `CMat`, `BMat`, and
`ZMat` (repaired Paper Eq. `eq:liouvillefull00`). -/
theorem superopMatrix_liouvillian_eq_CMat_BMat_ZMat [DecidableEq κ] (ℏ : ℝ)
    (H : Matrix κ κ ℂ) (γ : Matrix μ μ ℂ) (A : μ → Matrix κ κ ℂ) :
    b.superopMatrix (liouvillian ℏ H γ A) =
      ∑ p, ((-(b.coord H p / (ℏ : ℂ))) • CMat b p -
        (1 / 4 : ℂ) • ∑ k, ∑ l, (gammaBasis b γ A k l * zConst b k l p) • BMat b p) +
        (1 / 4 : ℂ) • ∑ k, ∑ l, gammaBasis b γ A k l • (ZMat b k * (ZMat b l).map star) := by
  have hH : b.superopMatrix (liouvilleH ℏ H) = ∑ p, (-(b.coord H p / (ℏ : ℂ))) • CMat b p := by
    rw [superopMatrix_liouvilleH, Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [smul_smul]
    congr 1
    ring
  have hBsum : (1 / 4 : ℂ) • ∑ k, ∑ l, gammaBasis b γ A k l • ∑ p, zConst b k l p • BMat b p =
      ∑ p, (1 / 4 : ℂ) • ∑ k, ∑ l, (gammaBasis b γ A k l * zConst b k l p) • BMat b p := by
    simp only [Finset.smul_sum, smul_smul]
    conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  have hL : b.superopMatrix (liouvilleL γ A) =
      (1 / 4 : ℂ) • ∑ k, ∑ l, gammaBasis b γ A k l • (ZMat b k * (ZMat b l).map star) -
        ∑ p, (1 / 4 : ℂ) • ∑ k, ∑ l, (gammaBasis b γ A k l * zConst b k l p) • BMat b p := by
    rw [superopMatrix_liouvilleL]
    simp only [smul_sub, Finset.sum_sub_distrib]
    rw [hBsum]
  rw [liouvillian_def, b.superopMatrix_add, hH, hL, Finset.sum_sub_distrib]
  abel

end LindbladianProjection

section IdentityReduction

private lemma sqrt_card_ne_zero {κ ι : Type*} [Fintype κ] [Fintype ι]
    (b : HermitianBasis κ ι) (i0 : ι) : (Real.sqrt (Fintype.card κ) : ℂ) ≠ 0 := by
  have hι : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i0⟩
  have hκsq : 0 < Fintype.card κ ^ 2 := by simpa [b.card_eq] using hι
  have hκ : 0 < Fintype.card κ := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hκsq
  have hreal : 0 < Real.sqrt (Fintype.card κ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hκ)
  exact Complex.ofReal_ne_zero.mpr hreal.ne'

variable {κ ι μ : Type*} [Fintype κ] [Fintype ι] [Fintype μ] (b : HermitianBasis κ ι)

/-- When `b i0 = (√m)⁻¹ • 1`, the Lie matrix `CMat b i0` vanishes identically (Paper L753). -/
theorem CMat_eq_zero_of_eq_inv_sqrt_one [DecidableEq κ] {i0 : ι}
    (hi0 : b i0 = ((Real.sqrt (Fintype.card κ))⁻¹ : ℂ) • (1 : Matrix κ κ ℂ)) :
    CMat b i0 = 0 := by
  ext i j
  simp only [CMat_apply, Matrix.zero_apply, ← Complex.ofReal_zero]
  congr 1
  apply Complex.ofReal_injective
  rw [ofReal_cConst, hi0, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, Matrix.trace_sub,
    Matrix.trace_mul_comm (b i) (b j), sub_self, smul_zero, mul_zero, Complex.ofReal_zero]

/-- When `b i0 = (√m)⁻¹ • 1`, `BMat b i0 = (2 / √m) • 1` (Paper L753). -/
theorem BMat_eq_smul_one_of_eq_inv_sqrt_one [DecidableEq κ] [DecidableEq ι] {i0 : ι}
    (hi0 : b i0 = ((Real.sqrt (Fintype.card κ))⁻¹ : ℂ) • (1 : Matrix κ κ ℂ)) :
    BMat b i0 = (2 / (Real.sqrt (Fintype.card κ) : ℂ)) • (1 : Matrix ι ι ℂ) := by
  ext i j
  rw [BMat_apply, ofReal_bConst, hi0, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul,
    Matrix.trace_add, Matrix.trace_mul_comm (b j) (b i), b.trace_mul, smul_eq_mul]
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> ring

/-- When `b i0 = (√m)⁻¹ • 1`, `ZMat b i0 = (2 / √m) • 1` (Paper L754). -/
theorem ZMat_eq_smul_one_of_eq_inv_sqrt_one [DecidableEq κ] [DecidableEq ι] {i0 : ι}
    (hi0 : b i0 = ((Real.sqrt (Fintype.card κ))⁻¹ : ℂ) • (1 : Matrix κ κ ℂ)) :
    ZMat b i0 = (2 / (Real.sqrt (Fintype.card κ) : ℂ)) • (1 : Matrix ι ι ℂ) := by
  rw [ZMat_def, CMat_eq_zero_of_eq_inv_sqrt_one b hi0, smul_zero, add_zero,
    BMat_eq_smul_one_of_eq_inv_sqrt_one b hi0]

/-- First identity in Paper L757: `Z_k = (√m / 2) (Z_k * Z_{i0}^*)` when `b i0 = (√m)⁻¹ • 1`. -/
theorem ZMat_eq_mul_ZMat_star_one [DecidableEq κ] {i0 : ι}
    (hi0 : b i0 = ((Real.sqrt (Fintype.card κ))⁻¹ : ℂ) • (1 : Matrix κ κ ℂ)) (k : ι) :
    ZMat b k = ((Real.sqrt (Fintype.card κ) : ℂ) / 2) • (ZMat b k * (ZMat b i0).map star) := by
  classical
  have hstar : (ZMat b i0).map star =
      (2 / (Real.sqrt (Fintype.card κ) : ℂ)) • (1 : Matrix ι ι ℂ) := by
    rw [ZMat_map_star, CMat_eq_zero_of_eq_inv_sqrt_one b hi0, smul_zero, sub_zero,
      BMat_eq_smul_one_of_eq_inv_sqrt_one b hi0]
  rw [hstar, Matrix.mul_smul, Matrix.mul_one, smul_smul]
  have hne : (Real.sqrt (Fintype.card κ) : ℂ) ≠ 0 := sqrt_card_ne_zero b i0
  have h1 :
      ((Real.sqrt (Fintype.card κ) : ℂ) / 2) * (2 / (Real.sqrt (Fintype.card κ) : ℂ)) = 1 := by
    field_simp [hne]
  rw [h1, one_smul]

/-- Repaired Paper L757: `Z_k = 2 √m X_{k, i0}` (correcting the factor `√m / 2`). -/
theorem ZMat_eq_smul_XMat [DecidableEq κ] {i0 : ι}
    (hi0 : b i0 = ((Real.sqrt (Fintype.card κ))⁻¹ : ℂ) • (1 : Matrix κ κ ℂ)) (k : ι) :
    ZMat b k = (2 * (Real.sqrt (Fintype.card κ) : ℂ)) • XMat b k i0 := by
  rw [XMat_def, smul_smul]
  have hmul : (2 * (Real.sqrt (Fintype.card κ) : ℂ)) * (1 / 4 : ℂ) =
      (Real.sqrt (Fintype.card κ) : ℂ) / 2 := by ring
  rw [hmul, ← ZMat_eq_mul_ZMat_star_one b hi0 k]

/-- Repaired Paper L761: `Z_l^* = 2 √m X_{i0, l}` (correcting the factor `√m / 2`). -/
theorem ZMat_map_star_eq_smul_XMat [DecidableEq κ] {i0 : ι}
    (hi0 : b i0 = ((Real.sqrt (Fintype.card κ))⁻¹ : ℂ) • (1 : Matrix κ κ ℂ)) (l : ι) :
    (ZMat b l).map star = (2 * (Real.sqrt (Fintype.card κ) : ℂ)) • XMat b i0 l := by
  classical
  rw [XMat_def, ZMat_eq_smul_one_of_eq_inv_sqrt_one b hi0, Matrix.smul_mul, Matrix.one_mul,
    smul_smul, smul_smul]
  have hne : (Real.sqrt (Fintype.card κ) : ℂ) ≠ 0 := sqrt_card_ne_zero b i0
  have h1 : (2 * (Real.sqrt (Fintype.card κ) : ℂ)) * (1 / 4 : ℂ) *
      (2 / (Real.sqrt (Fintype.card κ) : ℂ)) = 1 := by
    field_simp [hne]
    norm_num
  rw [h1, one_smul]

/-- Counterexample to the `√m / 2` coefficient in `Z_k = (√m / 2) X_{k,1}` printed in Paper
L757. -/
theorem erratum_ZMat_eq_XMat_coeff_paper_counterexample :
    ∃ (b : HermitianBasis (Fin 2) (Fin 4)) (i0 k : Fin 4),
      b i0 = ((Real.sqrt (Fintype.card (Fin 2)))⁻¹ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      ZMat b k ≠ ((Real.sqrt (Fintype.card (Fin 2)) : ℂ) / 2) • XMat b k i0 := by
  refine ⟨qubitBasis, 0, 0, rfl, ?_⟩
  intro hprint
  have hrep := ZMat_eq_smul_XMat qubitBasis (i0 := 0) rfl 0
  have h4 : (4 : ℂ) • ZMat qubitBasis 0 = ZMat qubitBasis 0 := by
    conv_lhs => rw [hprint]
    rw [smul_smul]
    have hcoeff : (4 : ℂ) * ((Real.sqrt (Fintype.card (Fin 2)) : ℂ) / 2) =
        2 * (Real.sqrt (Fintype.card (Fin 2)) : ℂ) := by ring
    rw [hcoeff, ← hrep]
  have hz00 : ZMat qubitBasis 0 0 0 = 2 / (Real.sqrt (Fintype.card (Fin 2)) : ℂ) := by
    rw [ZMat_eq_smul_one_of_eq_inv_sqrt_one qubitBasis rfl]
    simp
  have h00 := congrFun₂ h4 0 0
  simp only [Matrix.smul_apply, smul_eq_mul, hz00] at h00
  have h0 : 3 * (2 / (Real.sqrt (Fintype.card (Fin 2)) : ℂ)) = 0 := by linear_combination h00
  simp at h0

/-- Lie matrix `C_k` in terms of `XMat` when `b i0 = (√m)⁻¹ • 1`. -/
theorem CMat_eq_smul_XMat_sub [DecidableEq κ] {i0 : ι}
    (hi0 : b i0 = ((Real.sqrt (Fintype.card κ))⁻¹ : ℂ) • (1 : Matrix κ κ ℂ)) (k : ι) :
    CMat b k = (Complex.I * (Real.sqrt (Fintype.card κ) : ℂ)) • (XMat b i0 k - XMat b k i0) := by
  have hdiff : ZMat b k - (ZMat b k).map star = (2 * Complex.I) • CMat b k := by
    rw [ZMat_map_star b k, ZMat_def b k]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hC : CMat b k = (-(Complex.I / 2)) • (ZMat b k - (ZMat b k).map star) := by
    rw [hdiff, smul_smul]
    have hI : -(Complex.I / 2) * (2 * Complex.I) = 1 := by
      calc -(Complex.I / 2) * (2 * Complex.I) = -(Complex.I * Complex.I) := by ring
        _ = 1 := by simp
    rw [hI, one_smul]
  rw [hC, ZMat_map_star_eq_smul_XMat b hi0 k, ZMat_eq_smul_XMat b hi0 k, ← smul_sub, smul_smul]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Jordan matrix `B_k` in terms of `XMat` when `b i0 = (√m)⁻¹ • 1`. -/
theorem BMat_eq_smul_XMat_add [DecidableEq κ] {i0 : ι}
    (hi0 : b i0 = ((Real.sqrt (Fintype.card κ))⁻¹ : ℂ) • (1 : Matrix κ κ ℂ)) (k : ι) :
    BMat b k = (Real.sqrt (Fintype.card κ) : ℂ) • (XMat b i0 k + XMat b k i0) := by
  have hsum : ZMat b k + (ZMat b k).map star = (2 : ℂ) • BMat b k := by
    rw [ZMat_map_star b k, ZMat_def b k]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hB : BMat b k = (1 / 2 : ℂ) • (ZMat b k + (ZMat b k).map star) := by
    rw [hsum, smul_smul]
    norm_num
  rw [hB, ZMat_map_star_eq_smul_XMat b hi0 k, ZMat_eq_smul_XMat b hi0 k, ← smul_add, smul_smul]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Entrywise complex conjugation swaps the two indices of `XMat`: `(X_{k,l})^* = X_{l,k}`. -/
theorem XMat_map_star (k l : ι) : (XMat b k l).map star = XMat b l k := by
  ext i j
  simp only [Matrix.map_apply, XMat_apply]
  rw [← Matrix.trace_conjTranspose]
  simp only [Matrix.conjTranspose_mul, b.conjTranspose_eq]
  calc
    (b k * (b j * (b l * b i))).trace = ((b k * b j * b l) * b i).trace := by
      simp only [Matrix.mul_assoc]
    _ = (b i * (b k * b j * b l)).trace := Matrix.trace_mul_comm _ _
    _ = (b i * b k * b j * b l).trace := by simp only [Matrix.mul_assoc]

/-- The contracted dissipative vector `tr[Γ Z]_p = ∑ k l, Γ_{k,l} z_{k,l,p}` (Paper L805). -/
def gammaZTrace (γ : Matrix μ μ ℂ) (A : μ → Matrix κ κ ℂ) (p : ι) : ℂ :=
  ∑ k, ∑ l, gammaBasis b γ A k l * zConst b k l p

/-- Definitional formula for `gammaZTrace`. -/
theorem gammaZTrace_def (γ : Matrix μ μ ℂ) (A : μ → Matrix κ κ ℂ) :
    gammaZTrace b γ A = fun p ↦ ∑ k, ∑ l, gammaBasis b γ A k l * zConst b k l p := by
  rfl

/-- Componentwise formula for `gammaZTrace`. -/
@[simp]
theorem gammaZTrace_apply (γ : Matrix μ μ ℂ) (A : μ → Matrix κ κ ℂ) (p : ι) :
    gammaZTrace b γ A p = ∑ k, ∑ l, gammaBasis b γ A k l * zConst b k l p := by
  rfl

/-- When `γ` is Hermitian, the contracted dissipative vector `gammaZTrace b γ A` is purely real. -/
theorem gammaZTrace_im_eq_zero {γ : Matrix μ μ ℂ} (hγ : γ.IsHermitian)
    (A : μ → Matrix κ κ ℂ) (p : ι) :
    (gammaZTrace b γ A p).im = 0 := by
  have hstar : star (gammaZTrace b γ A p) = gammaZTrace b γ A p := by
    simp only [gammaZTrace_apply, star_sum, star_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    have hΓ : star (gammaBasis b γ A l k) = gammaBasis b γ A k l :=
      (gammaBasis_isHermitian b hγ A).apply k l
    rw [hΓ, star_zConst_eq_swap12, mul_comm]
  have him := congrArg Complex.im hstar
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

/-- The Hermitian coefficient matrix `Λ` of the Liouvillian in the `XMat` basis (repaired Paper
Eq. `eq:Lambdadef00`). -/
def lambdaMatrix [DecidableEq ι] (i0 : ι) (ℏ : ℝ) (H : Matrix κ κ ℂ) (γ : Matrix μ μ ℂ)
    (A : μ → Matrix κ κ ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun k l ↦
    gammaBasis b γ A k l +
      (Real.sqrt (Fintype.card κ) : ℂ) *
        ((if k = i0 then -(Complex.I / (ℏ : ℂ)) * b.coord H l -
            (1 / 4 : ℂ) * gammaZTrace b γ A l else 0) +
         (if l = i0 then (Complex.I / (ℏ : ℂ)) * b.coord H k -
            (1 / 4 : ℂ) * gammaZTrace b γ A k else 0))

/-- Definitional formula for `lambdaMatrix`. -/
theorem lambdaMatrix_def [DecidableEq ι] (i0 : ι) (ℏ : ℝ) (H : Matrix κ κ ℂ) (γ : Matrix μ μ ℂ)
    (A : μ → Matrix κ κ ℂ) :
    lambdaMatrix b i0 ℏ H γ A =
      Matrix.of fun k l ↦
        gammaBasis b γ A k l +
          (Real.sqrt (Fintype.card κ) : ℂ) *
            ((if k = i0 then -(Complex.I / (ℏ : ℂ)) * b.coord H l -
                (1 / 4 : ℂ) * gammaZTrace b γ A l else 0) +
             (if l = i0 then (Complex.I / (ℏ : ℂ)) * b.coord H k -
                (1 / 4 : ℂ) * gammaZTrace b γ A k else 0)) := by
  rfl

/-- Entrywise formula for `lambdaMatrix`. -/
@[simp]
theorem lambdaMatrix_apply [DecidableEq ι] (i0 : ι) (ℏ : ℝ) (H : Matrix κ κ ℂ)
    (γ : Matrix μ μ ℂ) (A : μ → Matrix κ κ ℂ) (k l : ι) :
    lambdaMatrix b i0 ℏ H γ A k l =
      gammaBasis b γ A k l +
        (Real.sqrt (Fintype.card κ) : ℂ) *
          ((if k = i0 then -(Complex.I / (ℏ : ℂ)) * b.coord H l -
              (1 / 4 : ℂ) * gammaZTrace b γ A l else 0) +
           (if l = i0 then (Complex.I / (ℏ : ℂ)) * b.coord H k -
              (1 / 4 : ℂ) * gammaZTrace b γ A k else 0)) := by
  rfl

/-- When `H` and `γ` are Hermitian, `lambdaMatrix b i0 ℏ H γ A` is Hermitian. -/
theorem lambdaMatrix_isHermitian [DecidableEq ι] (i0 : ι) (ℏ : ℝ) {H : Matrix κ κ ℂ}
    (hH : H.IsHermitian) {γ : Matrix μ μ ℂ} (hγ : γ.IsHermitian) (A : μ → Matrix κ κ ℂ) :
    (lambdaMatrix b i0 ℏ H γ A).IsHermitian := by
  have hrealH : ∀ p : ι, star (b.coord H p) = b.coord H p := fun p ↦ by
    rw [Complex.star_def, Complex.conj_eq_iff_im]
    exact b.coord_im_eq_zero_of_isHermitian hH p
  have hrealZ : ∀ p : ι, star (gammaZTrace b γ A p) = gammaZTrace b γ A p := fun p ↦ by
    rw [Complex.star_def, Complex.conj_eq_iff_im]
    exact gammaZTrace_im_eq_zero b hγ A p
  have hΓ : ∀ k l : ι, star (gammaBasis b γ A l k) = gammaBasis b γ A k l :=
    fun k l ↦ (gammaBasis_isHermitian b hγ A).apply k l
  have h14 : star (1 / 4 : ℂ) = (1 / 4 : ℂ) := by norm_num
  have hsqrt : star (Real.sqrt (Fintype.card κ) : ℂ) = (Real.sqrt (Fintype.card κ) : ℂ) := by simp
  have hdiv : star (-(Complex.I / (ℏ : ℂ))) = Complex.I / (ℏ : ℂ) := by simp; ring
  have hdiv' : star (Complex.I / (ℏ : ℂ)) = -(Complex.I / (ℏ : ℂ)) := by simp; ring
  ext k l
  simp only [Matrix.conjTranspose_apply, lambdaMatrix_apply, star_add, star_mul,
    apply_ite star, star_zero, star_sub, hrealH, hrealZ, hΓ, h14, hsqrt, hdiv, hdiv']
  ring_nf

/-- Expansion of the full Liouvillian in the `XMat` basis (repaired Paper Eq. `eq:liouville02`). -/
theorem superopMatrix_liouvillian_eq_XMat_sum [DecidableEq κ] {i0 : ι}
    (hi0 : b i0 = ((Real.sqrt (Fintype.card κ))⁻¹ : ℂ) • (1 : Matrix κ κ ℂ))
    (ℏ : ℝ) (H : Matrix κ κ ℂ) (γ : Matrix μ μ ℂ) (A : μ → Matrix κ κ ℂ) :
    b.superopMatrix (liouvillian ℏ H γ A) =
      (-(Complex.I * (Real.sqrt (Fintype.card κ) : ℂ) / (ℏ : ℂ))) •
          ∑ p, b.coord H p • (XMat b i0 p - XMat b p i0) -
        ((Real.sqrt (Fintype.card κ) : ℂ) / 4) •
          ∑ p, gammaZTrace b γ A p • (XMat b i0 p + XMat b p i0) +
        ∑ k, ∑ l, gammaBasis b γ A k l • XMat b k l := by
  have hCsum : ∑ p, (-(b.coord H p / (ℏ : ℂ))) • CMat b p =
      (-(Complex.I * (Real.sqrt (Fintype.card κ) : ℂ) / (ℏ : ℂ))) •
        ∑ p, b.coord H p • (XMat b i0 p - XMat b p i0) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [CMat_eq_smul_XMat_sub b hi0 p, smul_smul, smul_smul]
    congr 1
    ring
  have hBsum : ∑ p, (1 / 4 : ℂ) • ∑ k, ∑ l, (gammaBasis b γ A k l * zConst b k l p) • BMat b p =
      ((Real.sqrt (Fintype.card κ) : ℂ) / 4) •
        ∑ p, gammaZTrace b γ A p • (XMat b i0 p + XMat b p i0) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hcoeff : ∑ k, ∑ l, (gammaBasis b γ A k l * zConst b k l p) • BMat b p =
        gammaZTrace b γ A p • BMat b p := by
      simp only [← Finset.sum_smul, ← gammaZTrace_apply]
    rw [hcoeff, BMat_eq_smul_XMat_add b hi0 p, smul_smul, smul_smul, smul_smul]
    congr 1
    ring
  have hX : (1 / 4 : ℂ) • ∑ k, ∑ l, gammaBasis b γ A k l • (ZMat b k * (ZMat b l).map star) =
      ∑ k, ∑ l, gammaBasis b γ A k l • XMat b k l := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [smul_comm (1 / 4 : ℂ), ← XMat_def]
  rw [superopMatrix_liouvillian_eq_CMat_BMat_ZMat, Finset.sum_sub_distrib, hCsum, hBsum, hX]

/-- Unified contraction `L = ∑ k l, Λ_{k,l} X_{k,l}` of the Liouvillian in the `XMat` basis
(Paper Eq. `eq:liouvillefull01`). -/
theorem superopMatrix_liouvillian_eq_lambdaMatrix [DecidableEq κ] [DecidableEq ι] {i0 : ι}
    (hi0 : b i0 = ((Real.sqrt (Fintype.card κ))⁻¹ : ℂ) • (1 : Matrix κ κ ℂ))
    (ℏ : ℝ) (H : Matrix κ κ ℂ) (γ : Matrix μ μ ℂ) (A : μ → Matrix κ κ ℂ) :
    b.superopMatrix (liouvillian ℏ H γ A) =
      ∑ k, ∑ l, lambdaMatrix b i0 ℏ H γ A k l • XMat b k l := by
  rw [superopMatrix_liouvillian_eq_XMat_sum b hi0]
  have hrhs : ∑ k, ∑ l, lambdaMatrix b i0 ℏ H γ A k l • XMat b k l =
      ∑ k, ∑ l, gammaBasis b γ A k l • XMat b k l +
        (∑ l, ((Real.sqrt (Fintype.card κ) : ℂ) *
            (-(Complex.I / (ℏ : ℂ)) * b.coord H l - (1 / 4 : ℂ) * gammaZTrace b γ A l)) •
            XMat b i0 l +
         ∑ k, ((Real.sqrt (Fintype.card κ) : ℂ) *
            ((Complex.I / (ℏ : ℂ)) * b.coord H k - (1 / 4 : ℂ) * gammaZTrace b γ A k)) •
            XMat b k i0) := by
    simp only [lambdaMatrix_apply, add_smul, Finset.sum_add_distrib, mul_add]
    congr 1
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp [mul_ite, ite_smul]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [mul_ite, ite_smul]
  rw [hrhs]
  have hlin : ∑ p, ((Real.sqrt (Fintype.card κ) : ℂ) *
        (-(Complex.I / (ℏ : ℂ)) * b.coord H p - (1 / 4 : ℂ) * gammaZTrace b γ A p)) •
        XMat b i0 p +
      ∑ p, ((Real.sqrt (Fintype.card κ) : ℂ) *
        ((Complex.I / (ℏ : ℂ)) * b.coord H p - (1 / 4 : ℂ) * gammaZTrace b γ A p)) •
        XMat b p i0 =
      (-(Complex.I * (Real.sqrt (Fintype.card κ) : ℂ) / (ℏ : ℂ))) •
          ∑ p, b.coord H p • (XMat b i0 p - XMat b p i0) -
        ((Real.sqrt (Fintype.card κ) : ℂ) / 4) •
          ∑ p, gammaZTrace b γ A p • (XMat b i0 p + XMat b p i0) := by
    simp only [Finset.smul_sum, smul_sub, smul_add, smul_smul, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hlin]
  abel

section LambdaErratum

open scoped ComplexOrder

/-- Counterexample to the literal `Λ` formula printed in Paper Eq. `eq:Lambdadef00` (which omits
`1 / ℏ` and inverts the signs of the `i H` terms). -/
theorem erratum_lambdaMatrix_paper_counterexample :
    ∃ (b : HermitianBasis (Fin 2) (Fin 4)) (i0 : Fin 4) (ℏ : ℝ)
      (H : Matrix (Fin 2) (Fin 2) ℂ) (γ : Matrix (Fin 1) (Fin 1) ℂ)
      (A : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ),
      0 < ℏ ∧
      b i0 = ((Real.sqrt (Fintype.card (Fin 2)))⁻¹ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      H.IsHermitian ∧ γ.IsHermitian ∧ γ.PosSemidef ∧
      (∀ i j, ((A i)ᴴ * A j).trace = if i = j then 1 else 0) ∧
      b.superopMatrix (liouvillian ℏ H γ A) ≠
        ∑ k, ∑ l,
          (gammaBasis b γ A k l +
            (Real.sqrt (Fintype.card (Fin 2)) : ℂ) *
              ((if k = i0 then Complex.I * b.coord H l - (1 / 4 : ℂ) * gammaZTrace b γ A l
                  else 0) -
               (if l = i0 then Complex.I * b.coord H k + (1 / 4 : ℂ) * gammaZTrace b γ A k
                  else 0))) • XMat b k l := by
  refine ⟨qubitBasis, 0, 2, TauCeti.pauli ![1, 0, 0], 1, fun _ ↦ qubitBasis 1, by norm_num, rfl,
    TauCeti.isHermitian_pauli _, isHermitian_one, Matrix.PosSemidef.one, ?_, ?_⟩
  · intro i j
    fin_cases i; fin_cases j
    simp [qubitBasis.conjTranspose_eq, qubitBasis.trace_mul_self]
  · intro hprint
    rw [superopMatrix_liouvillian_eq_lambdaMatrix qubitBasis (i0 := 0) rfl] at hprint
    have hdiff : ∑ p : Fin 4 × Fin 4,
        (lambdaMatrix qubitBasis 0 2 (TauCeti.pauli ![1, 0, 0]) (1 : Matrix (Fin 1) (Fin 1) ℂ)
            (fun _ ↦ qubitBasis 1) p.1 p.2 -
          (gammaBasis qubitBasis (1 : Matrix (Fin 1) (Fin 1) ℂ) (fun _ ↦ qubitBasis 1) p.1 p.2 +
            (Real.sqrt (Fintype.card (Fin 2)) : ℂ) *
              ((if p.1 = 0 then Complex.I * qubitBasis.coord (TauCeti.pauli ![1, 0, 0]) p.2 -
                  (1 / 4 : ℂ) * gammaZTrace qubitBasis (1 : Matrix (Fin 1) (Fin 1) ℂ)
                    (fun _ ↦ qubitBasis 1) p.2 else 0) -
               (if p.2 = 0 then Complex.I * qubitBasis.coord (TauCeti.pauli ![1, 0, 0]) p.1 +
                  (1 / 4 : ℂ) * gammaZTrace qubitBasis (1 : Matrix (Fin 1) (Fin 1) ℂ)
                    (fun _ ↦ qubitBasis 1) p.1 else 0)))) •
          (XMatBasis qubitBasis) p = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, Fintype.sum_prod_type, XMatBasis_apply, hprint,
        sub_self]
    have hcoeff := Fintype.linearIndependent_iff.mp (XMatBasis qubitBasis).linearIndependent _ hdiff
      (0, 1)
    have hb1 : qubitBasis 1 = ((Real.sqrt 2)⁻¹ : ℂ) • TauCeti.pauli ![1, 0, 0] := rfl
    have hH1 : qubitBasis.coord (TauCeti.pauli ![1, 0, 0]) 1 = (Real.sqrt 2 : ℂ) := by
      rw [qubitBasis.coord_apply, hb1, Matrix.mul_smul, Matrix.trace_smul,
        TauCeti.trace_pauli_mul_pauli, smul_eq_mul]
      have hdot : (![1, 0, 0] : Fin 3 → ℝ) ⬝ᵥ ![1, 0, 0] = 1 := by
        norm_num [dotProduct, Fin.sum_univ_three]
      rw [hdot, Complex.ofReal_one, mul_one]
      have hne : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
      field_simp [hne]
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have hne10 : (1 : Fin 4) ≠ 0 := by decide
    simp only [lambdaMatrix_apply, ↓reduceIte, hne10, Fin.isValue, hH1, Fintype.card_fin] at hcoeff
    have hsq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
      norm_num
    have hI : (-3 : ℂ) * Complex.I = 0 := by
      calc
        (-3 : ℂ) * Complex.I
          = (-(Complex.I / ((2 : ℝ) : ℂ)) - Complex.I) *
              ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) := by
              rw [hsq]
              norm_num
              ring
        _ = (Real.sqrt 2 : ℂ) * (-(Complex.I / ((2 : ℝ) : ℂ)) * (Real.sqrt 2 : ℂ)) -
              (Real.sqrt 2 : ℂ) * (Complex.I * (Real.sqrt 2 : ℂ)) := by ring
        _ = 0 := by linear_combination hcoeff
    have hIm := congrArg Complex.im hI
    norm_num at hIm

end LambdaErratum

end IdentityReduction

end Papers.arxiv_2606_26477
