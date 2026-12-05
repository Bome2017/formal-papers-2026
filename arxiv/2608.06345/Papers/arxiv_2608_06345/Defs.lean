module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando Granha Jeronimo, Qizhao Huang,
   Lenny Liu, "Dimension-Free Polylogarithmic Quantum Shadow Tomography", arXiv:2608.06345,
   https://arxiv.org/abs/2608.06345. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.DensityMatrix.RelativeEntropy
public import CslibFrontier.Foundations.Quantum.POVM
public import CslibFrontier.Foundations.Quantum.POVM.Density
public import CslibFrontier.Probability.PMF.Coin
public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.Order
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Quantum Definitions, Tensor Powers, and Completed Pretty-Good Measurements

This module defines the foundational objects for the formalization of
*Dimension-Free Polylogarithmic Quantum Shadow Tomography* (`arXiv:2608.06345`):

## Main definitions

* `Papers.arxiv_2608_06345.tensorProd`, `Papers.arxiv_2608_06345.tensorPow`: finite
  tensor products and `T`-copy tensor powers `ρ^{⊗ T}` on `Fin T → ι`.
* `Papers.arxiv_2608_06345.IsObservable`, `Papers.arxiv_2608_06345.expectVal`,
  `Papers.arxiv_2608_06345.expectVec`: quantum effects `0 ≼ E ≼ I` and expectation values.
* `Papers.arxiv_2608_06345.ShadowStrategy`: `T`-copy shadow-tomography strategies
  (Definition 1.1, `def:shadow-tomography`).
* `Papers.arxiv_2608_06345.FiniteEnsemble`: finite quantum state ensembles with weights.
* `Papers.arxiv_2608_06345.supportProj`, `Papers.arxiv_2608_06345.invSqrt`: spectral
  support projector `Π_{supp A}` and pseudoinverse square root `A^{-1/2}` via `cfc`.
* `Papers.arxiv_2608_06345.completedPGM`: the support-completed pretty-good measurement over
  `T` copies (Definition 2.1, `lem:completed-pgm`).
* `Papers.arxiv_2608_06345.productObservablePOVM`: the independent measurement
  `{E, I - E}^{⊗ n}` used as a comparison experiment.

## Main results

* `Papers.arxiv_2608_06345.isDensityMatrix_tensorPow`: tensor powers of density matrices are
  density matrices.
* `Papers.arxiv_2608_06345.completedPGM_symm` and
  `Papers.arxiv_2608_06345.completedPGM_marginal`: symmetry and marginal identities of the
  completed PGM joint distribution.
* `Papers.arxiv_2608_06345.productObservablePOVM_densityProb_eq_pi_coin`: measuring
  `{E, I - E}^{⊗ n}` on `ρ^{⊗ n}` reproduces the product Bernoulli distribution.
-/

public section

namespace Papers.arxiv_2608_06345

open Matrix Finset Cslib.Quantum
open scoped MatrixOrder ComplexOrder unitInterval

/-! ### Finite Tensor Products and `T`-Copy Tensor Powers -/

section TensorPower

variable {ι : Type*}

/-- The finite tensor product `⨂ i : Fin r, A i` on the product basis `Fin r → ι`. -/
def tensorProd {r : ℕ} (A : Fin r → Matrix ι ι ℂ) :
    Matrix (Fin r → ι) (Fin r → ι) ℂ :=
  fun u v ↦ ∏ i : Fin r, A i (u i) (v i)

/-- The `T`-copy tensor power `ρ^{⊗ T}` on the product basis `Fin T → ι`. -/
def tensorPow (T : ℕ) (ρ : Matrix ι ι ℂ) : Matrix (Fin T → ι) (Fin T → ι) ℂ :=
  tensorProd (fun _ : Fin T ↦ ρ)

/-- Entrywise evaluation of `tensorProd`. -/
theorem tensorProd_apply {r : ℕ} (A : Fin r → Matrix ι ι ℂ) (u v : Fin r → ι) :
    tensorProd A u v = ∏ i : Fin r, A i (u i) (v i) := by
  rfl

/-- Entrywise evaluation of `tensorPow`. -/
theorem tensorPow_apply (T : ℕ) (ρ : Matrix ι ι ℂ) (u v : Fin T → ι) :
    tensorPow T ρ u v = ∏ i : Fin T, ρ (u i) (v i) := by
  rfl

/-- `tensorPow T ρ` equals `tensorProd` of the constant family `fun _ ↦ ρ`. -/
theorem tensorPow_eq_tensorProd (T : ℕ) (ρ : Matrix ι ι ℂ) :
    tensorPow T ρ = tensorProd (fun _ : Fin T ↦ ρ) := by
  rfl

/-- Tensor product of identity matrices is the identity matrix. -/
theorem tensorProd_one [DecidableEq ι] {r : ℕ} :
    tensorProd (fun _ : Fin r ↦ (1 : Matrix ι ι ℂ)) = 1 := by
  ext u v
  simp only [tensorProd_apply, Matrix.one_apply]
  by_cases h : u = v
  · subst h
    simp
  · rw [ite_eq_right h]
    have hex : ∃ i : Fin r, u i ≠ v i := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- Conjugate transpose distributes across `tensorProd`. -/
theorem tensorProd_conjTranspose {r : ℕ} (A : Fin r → Matrix ι ι ℂ) :
    (tensorProd A)ᴴ = tensorProd (fun i ↦ (A i)ᴴ) := by
  ext u v
  simp only [conjTranspose_apply, tensorProd_apply, star_prod]

/-- Multiplication distributes across `tensorProd`. -/
theorem tensorProd_mul [Fintype ι] {r : ℕ} (A B : Fin r → Matrix ι ι ℂ) :
    tensorProd A * tensorProd B = tensorProd (fun i ↦ A i * B i) := by
  ext u v
  simp only [Matrix.mul_apply, tensorProd_apply]
  have hprod :
      ∑ x : Fin r → ι, (∏ i : Fin r, A i (u i) (x i)) * ∏ i : Fin r, B i (x i) (v i) =
      ∑ x : Fin r → ι, ∏ i : Fin r, A i (u i) (x i) * B i (x i) (v i) :=
    Finset.sum_congr rfl fun x _ ↦ (Finset.prod_mul_distrib).symm
  rw [hprod]
  symm
  exact Fintype.prod_sum (fun i w ↦ A i (u i) w * B i w (v i))

/-- Trace is multiplicative over `tensorProd`. -/
theorem trace_tensorProd [Fintype ι] {r : ℕ} (A : Fin r → Matrix ι ι ℂ) :
    (tensorProd A).trace = ∏ i : Fin r, (A i).trace := by
  simp only [Matrix.trace, diag_apply, tensorProd_apply]
  symm
  exact Fintype.prod_sum (fun i w ↦ A i w w)

/-- Trace of a `T`-copy tensor power is the `T`-th power of the trace. -/
theorem trace_tensorPow [Fintype ι] (T : ℕ) (ρ : Matrix ι ι ℂ) :
    (tensorPow T ρ).trace = ρ.trace ^ T := by
  rw [tensorPow, trace_tensorProd, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Tensor product of positive semidefinite matrices is positive semidefinite. -/
theorem posSemidef_tensorProd [Finite ι] {r : ℕ} {A : Fin r → Matrix ι ι ℂ}
    (hA : ∀ i, (A i).PosSemidef) : (tensorProd A).PosSemidef := by
  classical
  let _ := Fintype.ofFinite ι
  have hfac : ∀ i, ∃ C : Matrix ι ι ℂ, A i = Cᴴ * C := fun i ↦ by
    obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hA i).nonneg
    exact ⟨C, hC⟩
  choose C hC using hfac
  have heq : tensorProd A = (tensorProd C)ᴴ * tensorProd C := by
    rw [tensorProd_conjTranspose, tensorProd_mul]
    congr 1
    funext i
    exact hC i
  rw [heq]
  exact posSemidef_conjTranspose_mul_self _

/-- Tensor power of a positive semidefinite matrix is positive semidefinite. -/
theorem posSemidef_tensorPow [Finite ι] (T : ℕ) {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) :
    (tensorPow T ρ).PosSemidef :=
  posSemidef_tensorProd (fun _ ↦ hρ)

/-- Tensor power of a density matrix is a density matrix. -/
theorem isDensityMatrix_tensorPow [Fintype ι] (T : ℕ) {ρ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) : IsDensityMatrix (tensorPow T ρ) :=
  ⟨posSemidef_tensorPow T hρ.posSemidef, by rw [trace_tensorPow, hρ.trace_eq_one, one_pow]⟩

/-- Equivalence splitting `Fin (r * n) → ι` into `r` blocks of `n` registers. -/
def blockSplitEquiv (r n : ℕ) (ι : Type*) : (Fin (r * n) → ι) ≃ (Fin r → Fin n → ι) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl ι)).trans (Equiv.curry (Fin r) (Fin n) ι)

/-- Under `blockSplitEquiv`, `ρ^{⊗ (r * n)}` corresponds to `(ρ^{⊗ n})^{⊗ r}`. -/
theorem tensorPow_mul_reindex (r n : ℕ) (ρ : Matrix ι ι ℂ) :
    (tensorPow r (tensorPow n ρ)).submatrix (blockSplitEquiv r n ι) (blockSplitEquiv r n ι) =
      tensorPow (r * n) ρ := by
  ext u v
  simp only [submatrix_apply, tensorPow_apply, blockSplitEquiv, Equiv.trans_apply,
    Equiv.curry_apply]
  rw [← Fintype.prod_prod_type']
  exact Equiv.prod_comp finProdFinEquiv (fun k : Fin (r * n) ↦ ρ (u k) (v k))

end TensorPower

/-! ### Observables, Expectation Values, and Shadow-Tomography Strategies -/

section Observables

variable {ι : Type*} [Fintype ι]

/-- A quantum observable (effect) satisfying `0 ≼ E ≼ I` in Loewner order. -/
@[expose] def IsObservable [DecidableEq ι] (E : Matrix ι ι ℂ) : Prop :=
  E.PosSemidef ∧ (1 - E).PosSemidef

/-- The real expectation value `Re Tr(E ρ)` of an observable `E` on a state `ρ`. -/
@[expose] noncomputable def expectVal (E ρ : Matrix ι ι ℂ) : ℝ :=
  (E * ρ).trace.re

/-- The vector of expectation values `ϑ(ρ) = (Tr(E₁ ρ), …, Tr(E_M ρ))`. -/
@[expose] noncomputable def expectVec {M : ℕ} (E : Fin M → Matrix ι ι ℂ)
    (ρ : Matrix ι ι ℂ) : Fin M → ℝ :=
  fun j ↦ expectVal (E j) ρ

/-- For an observable `E` and density matrix `ρ`, `Tr(E ρ)` is real and lies in `[0, 1]`. -/
theorem expectVal_mem_Icc [DecidableEq ι] {E ρ : Matrix ι ι ℂ} (hE : IsObservable E)
    (hρ : IsDensityMatrix ρ) : expectVal E ρ ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · exact (Complex.nonneg_iff.mp (hE.1.trace_mul_nonneg hρ.posSemidef)).1
  · have hsub : 0 ≤ ((1 - E) * ρ).trace := hE.2.trace_mul_nonneg hρ.posSemidef
    have hre : 0 ≤ ((1 - E) * ρ).trace.re := (Complex.nonneg_iff.mp hsub).1
    rw [sub_mul, one_mul, trace_sub, hρ.trace_eq_one, Complex.sub_re, Complex.one_re] at hre
    linarith [show expectVal E ρ = (E * ρ).trace.re from rfl]

/-- For an observable `E` and density matrix `ρ`, `Tr(E ρ)` has zero imaginary part. -/
theorem trace_mul_eq_ofReal_expectVal [DecidableEq ι] {E ρ : Matrix ι ι ℂ}
    (hE : IsObservable E) (hρ : IsDensityMatrix ρ) :
    (E * ρ).trace = (expectVal E ρ : ℂ) := by
  have h := Complex.nonneg_iff.mp (hE.1.trace_mul_nonneg hρ.posSemidef)
  exact Complex.ext rfl h.2.symm

end Observables

/-- A `T`-copy shadow-tomography strategy for `M` observables on `ℂ^ι`
(Definition 1.1, `def:shadow-tomography`). -/
@[ext] structure ShadowStrategy (ι : Type*) [Fintype ι] [DecidableEq ι]
    (M T : ℕ) (Z : Type*) [Fintype Z] where
  /-- The collective `T`-copy POVM `{N_z}_{z ∈ Z}` on `ℋ^{⊗ T}`. -/
  measurement : POVM Z (Fin T → ι)
  /-- The classical decoder `g : Z → [0, 1]^M`. -/
  decoder : Z → Fin M → ℝ
  /-- Every decoded coordinate lies in `[0, 1]`. -/
  decoder_mem_Icc : ∀ z j, decoder z j ∈ Set.Icc (0 : ℝ) 1

section ShadowStrategies

variable {ι : Type*} [Fintype ι]

/-- The failure probability `ℙ_ρ[max_j |g_j(Z) - Tr(E_j ρ)| > ε]` of a shadow-tomography
strategy on input state `ρ`. -/
noncomputable def ShadowStrategy.failureProb [DecidableEq ι] {M T : ℕ} {Z : Type*} [Fintype Z]
    (S : ShadowStrategy ι M T Z) (E : Fin M → Matrix ι ι ℂ) (ε : ℝ)
    (ρ : Matrix ι ι ℂ) : ℝ :=
  have := Classical.decPred (fun z : Z ↦ ∃ j : Fin M, ε < |S.decoder z j - expectVal (E j) ρ|)
  ∑ z with (∃ j : Fin M, ε < |S.decoder z j - expectVal (E j) ρ|),
    S.measurement.densityProb (tensorPow T ρ) z

/-- A shadow-tomography strategy achieves accuracy `ε` and failure probability `δ` across
all density matrices on `ℂ^ι` (Definition 1.1, `def:shadow-tomography`). -/
def ShadowStrategy.HasGuarantee [DecidableEq ι] {M T : ℕ} {Z : Type*} [Fintype Z]
    (S : ShadowStrategy ι M T Z) (E : Fin M → Matrix ι ι ℂ) (ε δ : ℝ) : Prop :=
  ∀ ρ : Matrix ι ι ℂ, IsDensityMatrix ρ → S.failureProb E ε ρ ≤ δ

/-- Unfolding formula for `ShadowStrategy.failureProb`. -/
theorem ShadowStrategy.failureProb_eq [DecidableEq ι] {M T : ℕ} {Z : Type*} [Fintype Z]
    (S : ShadowStrategy ι M T Z) (E : Fin M → Matrix ι ι ℂ) (ε : ℝ) (ρ : Matrix ι ι ℂ) :
    S.failureProb E ε ρ =
      (have := Classical.decPred (fun z : Z ↦
          ∃ j : Fin M, ε < |S.decoder z j - expectVal (E j) ρ|)
        ∑ z with (∃ j : Fin M, ε < |S.decoder z j - expectVal (E j) ρ|),
          S.measurement.densityProb (tensorPow T ρ) z) := by
  rfl

/-- Characterization of `ShadowStrategy.HasGuarantee`. -/
theorem ShadowStrategy.hasGuarantee_iff [DecidableEq ι] {M T : ℕ} {Z : Type*} [Fintype Z]
    (S : ShadowStrategy ι M T Z) (E : Fin M → Matrix ι ι ℂ) (ε δ : ℝ) :
    S.HasGuarantee E ε δ ↔ ∀ ρ : Matrix ι ι ℂ, IsDensityMatrix ρ → S.failureProb E ε ρ ≤ δ := by
  rfl

end ShadowStrategies

/-! ### Spectral Support Projector and Pseudoinverse Square Root -/

section SpectralOps

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The orthogonal projector onto `supp(A)` for a Hermitian matrix `A`, defined via `cfc`. -/
noncomputable def supportProj (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  cfc (fun t : ℝ ↦ if 0 < t then (1 : ℝ) else 0) A

/-- The Moore–Penrose pseudoinverse square root `A^{-1/2}` supported on `supp(A)`. -/
noncomputable def invSqrt (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  cfc (fun t : ℝ ↦ if 0 < t then (Real.sqrt t)⁻¹ else 0) A

/-- Eigenbasis diagonalization of `supportProj A` for Hermitian `A`. -/
theorem supportProj_spectral {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    supportProj A = (hA.eigenvectorUnitary : Matrix ι ι ℂ) *
      diagonal (fun i ↦ ((if 0 < hA.eigenvalues i then (1 : ℝ) else 0 : ℝ) : ℂ)) *
      (hA.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
  rw [supportProj, hA.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    star_eq_conjTranspose]
  rfl

/-- Eigenbasis diagonalization of `invSqrt A` for Hermitian `A`. -/
theorem invSqrt_spectral {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    invSqrt A = (hA.eigenvectorUnitary : Matrix ι ι ℂ) *
      diagonal (fun i ↦
        ((if 0 < hA.eigenvalues i then (Real.sqrt (hA.eigenvalues i))⁻¹ else 0 : ℝ) : ℂ)) *
      (hA.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
  rw [invSqrt, hA.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    star_eq_conjTranspose]
  rfl

/-- `supportProj A` is Hermitian. -/
theorem isHermitian_supportProj (A : Matrix ι ι ℂ) :
    (supportProj A).IsHermitian := by
  rw [supportProj]
  exact cfc_predicate (fun t : ℝ ↦ if 0 < t then (1 : ℝ) else 0) A

/-- `invSqrt A` is Hermitian. -/
theorem isHermitian_invSqrt (A : Matrix ι ι ℂ) :
    (invSqrt A).IsHermitian := by
  rw [invSqrt]
  exact cfc_predicate (fun t : ℝ ↦ if 0 < t then (Real.sqrt t)⁻¹ else 0) A

/-- `1 - supportProj A` is positive semidefinite for Hermitian `A`. -/
theorem posSemidef_one_sub_supportProj {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    (1 - supportProj A).PosSemidef := by
  let U := hA.eigenvectorUnitary
  let D : Matrix ι ι ℂ :=
    diagonal (fun i ↦ ((if 0 < hA.eigenvalues i then (0 : ℝ) else 1 : ℝ) : ℂ))
  have hD : D.PosSemidef := by
    rw [posSemidef_diagonal_iff]
    intro i
    split_ifs <;> simp
  have heq : 1 - supportProj A = (U : Matrix ι ι ℂ) * D * (U : Matrix ι ι ℂ)ᴴ := by
    rw [supportProj, hA.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
      star_eq_conjTranspose]
    have h1 : (1 : Matrix ι ι ℂ) = (U : Matrix ι ι ℂ) * 1 * (U : Matrix ι ι ℂ)ᴴ := by
      rw [Matrix.mul_one]
      exact (Unitary.coe_mul_star_self U).symm
    change (1 : Matrix ι ι ℂ) - (U : Matrix ι ι ℂ) * _ * (U : Matrix ι ι ℂ)ᴴ = _
    rw [h1, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2
    rw [← diagonal_one, diagonal_sub]
    congr 1
    funext i
    simp only [Function.comp_apply]
    split_ifs <;> simp
  rw [heq]
  exact hD.mul_mul_conjTranspose_same _

/-- `invSqrt A * A * invSqrt A = supportProj A` for positive semidefinite `A`. -/
theorem invSqrt_mul_self_mul_invSqrt {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    invSqrt A * A * invSqrt A = supportProj A := by
  have hH := hA.isHermitian
  rw [invSqrt, supportProj, hH.cfc_eq, hH.cfc_eq, Matrix.IsHermitian.cfc, Matrix.IsHermitian.cfc]
  conv_lhs =>
    arg 1
    arg 2
    rw [hH.spectral_theorem]
  change Unitary.conjStarAlgAut ℂ _ hH.eigenvectorUnitary _ *
      Unitary.conjStarAlgAut ℂ _ hH.eigenvectorUnitary _ *
      Unitary.conjStarAlgAut ℂ _ hH.eigenvectorUnitary _ = _
  rw [← map_mul, ← map_mul]
  congr 1
  rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1
  funext i
  simp only [Function.comp_apply]
  by_cases hi : 0 < hH.eigenvalues i
  · simp only [hi, ↓reduceIte]
    rw [← map_mul, ← map_mul]
    congr 1
    have hsq : Real.sqrt (hH.eigenvalues i) ≠ 0 := (Real.sqrt_pos.mpr hi).ne'
    have hmul : Real.sqrt (hH.eigenvalues i) * Real.sqrt (hH.eigenvalues i) =
        hH.eigenvalues i := Real.mul_self_sqrt hi.le
    calc (Real.sqrt (hH.eigenvalues i))⁻¹ * hH.eigenvalues i * (Real.sqrt (hH.eigenvalues i))⁻¹
        = (Real.sqrt (hH.eigenvalues i))⁻¹ *
            (Real.sqrt (hH.eigenvalues i) * Real.sqrt (hH.eigenvalues i)) *
            (Real.sqrt (hH.eigenvalues i))⁻¹ := by rw [hmul]
      _ = 1 := by field_simp [hsq]
  · simp [hi]

/-- If `SupportLE B A` with `A` positive semidefinite and `B` Hermitian, then
`(1 - supportProj A) * B = 0`. -/
theorem one_sub_supportProj_mul_eq_zero {A B : Matrix ι ι ℂ} (hA : A.PosSemidef)
    (hB : B.IsHermitian) (hsupp : SupportLE B A) :
    (1 - supportProj A) * B = 0 := by
  have hH := hA.isHermitian
  let U := hH.eigenvectorUnitary
  have hcol : ∀ j : ι, (B * (U : Matrix ι ι ℂ)) *ᵥ Pi.single j 1 =
      if 0 < hH.eigenvalues j then (B * (U : Matrix ι ι ℂ)) *ᵥ Pi.single j 1 else 0 := by
    intro j
    split_ifs with hj
    · rfl
    · have heig0 : hH.eigenvalues j = 0 := le_antisymm (not_lt.mp hj) (hA.eigenvalues_nonneg j)
      have hAv : A *ᵥ (fun k ↦ (U : Matrix ι ι ℂ) k j) = 0 := by
        have hv := hH.mulVec_eigenvectorBasis j
        rw [heig0] at hv
        simpa only [U, IsHermitian.eigenvectorUnitary_apply, RCLike.ofReal_zero, zero_smul]
          using hv
      have hBv : B *ᵥ (fun k ↦ (U : Matrix ι ι ℂ) k j) = 0 := hsupp _ hAv
      rw [← mulVec_mulVec]
      have hUcol : (U : Matrix ι ι ℂ) *ᵥ Pi.single j 1 = fun k ↦ (U : Matrix ι ι ℂ) k j := by
        ext k
        rw [mulVec, dotProduct_single, mul_one]
      rw [hUcol, hBv]
  have hBU : B * (1 - supportProj A) = 0 := by
    rw [supportProj, hH.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
      star_eq_conjTranspose]
    have h1 : (1 : Matrix ι ι ℂ) = (U : Matrix ι ι ℂ) * 1 * (U : Matrix ι ι ℂ)ᴴ := by
      rw [Matrix.mul_one]
      exact (Unitary.coe_mul_star_self U).symm
    change B * ((1 : Matrix ι ι ℂ) - (U : Matrix ι ι ℂ) * _ * (U : Matrix ι ι ℂ)ᴴ) = 0
    rw [h1, ← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    have hzero : B * (U : Matrix ι ι ℂ) *
        (1 - diagonal (RCLike.ofReal ∘ (fun t : ℝ ↦ if 0 < t then (1 : ℝ) else 0) ∘
          hH.eigenvalues)) = 0 := by
      ext r c
      rw [← diagonal_one, diagonal_sub, mul_diagonal, Matrix.zero_apply]
      simp only [Function.comp_apply]
      by_cases hc : 0 < hH.eigenvalues c
      · simp [hc]
      · simp only [hc, ↓reduceIte, map_zero, sub_zero, mul_one]
        have hcolc := congrFun (hcol c) r
        simp only [hc, ↓reduceIte, Pi.zero_apply] at hcolc
        rw [mulVec, dotProduct_single, mul_one] at hcolc
        exact hcolc
    rw [hzero, Matrix.zero_mul]
  have hconj := congrArg Matrix.conjTranspose hBU
  rw [conjTranspose_mul, hB.eq, conjTranspose_sub, conjTranspose_one,
    (isHermitian_supportProj A).eq, conjTranspose_zero] at hconj
  exact hconj

/-- If `SupportLE B A` with `A` positive semidefinite and `B` Hermitian, then
`supportProj A * B = B`. -/
theorem supportProj_mul_eq_self {A B : Matrix ι ι ℂ} (hA : A.PosSemidef)
    (hB : B.IsHermitian) (hsupp : SupportLE B A) :
    supportProj A * B = B := by
  have h := one_sub_supportProj_mul_eq_zero hA hB hsupp
  rw [sub_mul, one_mul, sub_eq_zero] at h
  exact h.symm

/-- `supportProj A * A = A` for positive semidefinite `A`. -/
theorem supportProj_mul_self {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    supportProj A * A = A :=
  supportProj_mul_eq_self hA hA.isHermitian (SupportLE.refl A)

/-- `(1 - supportProj A) * A = 0` for positive semidefinite `A`. -/
theorem one_sub_supportProj_mul_self {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    (1 - supportProj A) * A = 0 :=
  one_sub_supportProj_mul_eq_zero hA hA.isHermitian (SupportLE.refl A)

end SpectralOps

/-! ### Finite Quantum Ensembles and the Completed Pretty-Good Measurement -/

/-- A finite ensemble `{(q_x, ρ_x) : x ∈ X}` of quantum states with nonnegative weights
summing to one. Zero-weight indices are permitted and yield zero PGM effects. -/
@[ext] structure FiniteEnsemble (X ι : Type*) [Fintype X] [Fintype ι] where
  /-- Prior weight `q_x` assigned to label `x`. -/
  weight : X → ℝ
  /-- Quantum state `ρ_x` associated with label `x`. -/
  state : X → Matrix ι ι ℂ
  /-- Weights are nonnegative. -/
  weight_nonneg : ∀ x, 0 ≤ weight x
  /-- Weights sum to `1`. -/
  sum_weight : ∑ x, weight x = 1
  /-- Each state is a density matrix. -/
  isDensityMatrix : ∀ x, IsDensityMatrix (state x)

section EnsembleAndPGM

variable {X ι : Type*} [Fintype X] [Fintype ι]

/-- The `T`-copy average state `ρ̄ = ∑_x q_x ρ_x^{⊗ T}` of an ensemble. -/
noncomputable def FiniteEnsemble.avgState (E : FiniteEnsemble X ι) (T : ℕ) :
    Matrix (Fin T → ι) (Fin T → ι) ℂ :=
  ∑ x : X, E.weight x • tensorPow T (E.state x)

/-- The `T`-copy average state is a density matrix. -/
theorem FiniteEnsemble.isDensityMatrix_avgState (E : FiniteEnsemble X ι) (T : ℕ) :
    IsDensityMatrix (E.avgState T) := by
  refine ⟨posSemidef_sum _ fun x _ ↦
    (posSemidef_tensorPow T (E.isDensityMatrix x).posSemidef).smul (E.weight_nonneg x), ?_⟩
  simp only [avgState, trace_sum, trace_smul,
    fun x ↦ (isDensityMatrix_tensorPow T (E.isDensityMatrix x)).trace_eq_one,
    Complex.real_smul, mul_one, ← Complex.ofReal_sum, E.sum_weight, Complex.ofReal_one]

/-- The `T`-copy ensemble `{(q_x, ρ_x^{⊗ T}) : x ∈ X}` on `Fin T → ι`. -/
def FiniteEnsemble.tensorPowEnsemble (E : FiniteEnsemble X ι) (T : ℕ) :
    FiniteEnsemble X (Fin T → ι) where
  weight := E.weight
  state x := tensorPow T (E.state x)
  weight_nonneg := E.weight_nonneg
  sum_weight := E.sum_weight
  isDensityMatrix x := isDensityMatrix_tensorPow T (E.isDensityMatrix x)

/-- Weights of `E.tensorPowEnsemble T` match `E.weight`. -/
theorem FiniteEnsemble.tensorPowEnsemble_weight (E : FiniteEnsemble X ι) (T : ℕ) (x : X) :
    (E.tensorPowEnsemble T).weight x = E.weight x := by
  rfl

/-- States of `E.tensorPowEnsemble T` are `tensorPow T (E.state x)`. -/
theorem FiniteEnsemble.tensorPowEnsemble_state (E : FiniteEnsemble X ι) (T : ℕ) (x : X) :
    (E.tensorPowEnsemble T).state x = tensorPow T (E.state x) := by
  rfl

/-- The single-copy average state `ρ̄ = ∑_x q_x ρ_x` of an ensemble. -/
noncomputable def FiniteEnsemble.avgStateOne (E : FiniteEnsemble X ι) : Matrix ι ι ℂ :=
  ∑ x : X, E.weight x • E.state x

/-- Explicit sum formula for `E.avgStateOne`. -/
theorem FiniteEnsemble.avgStateOne_eq (E : FiniteEnsemble X ι) :
    E.avgStateOne = ∑ x : X, E.weight x • E.state x := by
  rfl

/-- The single-copy average state is a density matrix. -/
theorem FiniteEnsemble.isDensityMatrix_avgStateOne (E : FiniteEnsemble X ι) :
    IsDensityMatrix E.avgStateOne := by
  refine ⟨posSemidef_sum _ fun x _ ↦
    (E.isDensityMatrix x).posSemidef.smul (E.weight_nonneg x), ?_⟩
  simp only [avgStateOne, trace_sum, trace_smul,
    fun x ↦ (E.isDensityMatrix x).trace_eq_one,
    Complex.real_smul, mul_one, ← Complex.ofReal_sum, E.sum_weight, Complex.ofReal_one]

/-- Every positive-weight state `ρ_x` has support contained in `supp(∑_y q_y ρ_y)`. -/
theorem FiniteEnsemble.supportLE_avgStateOne (E : FiniteEnsemble X ι) {x : X}
    (hx : 0 < E.weight x) : SupportLE (E.state x) E.avgStateOne := by
  have hle : E.weight x • E.state x ≤ E.avgStateOne := by
    rw [FiniteEnsemble.avgStateOne]
    exact Finset.single_le_sum (f := fun y ↦ E.weight y • E.state y)
      (fun y _ ↦ ((E.isDensityMatrix y).posSemidef.smul (E.weight_nonneg y)).nonneg)
      (Finset.mem_univ x)
  have hpsd_w : (E.weight x • E.state x).PosSemidef :=
    (E.isDensityMatrix x).posSemidef.smul hx.le
  have hsupp := SupportLE.of_le hpsd_w hle
  intro v hv
  have h0 := hsupp v hv
  rw [smul_mulVec] at h0
  exact (smul_eq_zero.mp h0).resolve_left hx.ne'

/-- Every positive-weight state `ρ_x^{⊗ T}` has support contained in `supp(ρ̄)`. -/
theorem FiniteEnsemble.supportLE_avgState (E : FiniteEnsemble X ι) (T : ℕ) {x : X}
    (hx : 0 < E.weight x) :
    SupportLE (tensorPow T (E.state x)) (E.avgState T) :=
  (E.tensorPowEnsemble T).supportLE_avgStateOne hx

variable [DecidableEq ι]

/-- Single-copy completed pretty-good measurement for ensemble `E` on `ℂ^ι`:
`G_x = ρ̄^{-1/2} (q_x ρ_x) ρ̄^{-1/2} + q_x (I - P)`. -/
noncomputable def completedPGMOne (E : FiniteEnsemble X ι) : POVM X ι where
  effect x :=
    invSqrt E.avgStateOne * (E.weight x • E.state x) * invSqrt E.avgStateOne +
    E.weight x • (1 - supportProj E.avgStateOne)
  posSemidef x := by
    have hρbar := E.isDensityMatrix_avgStateOne.posSemidef
    have h1 : (invSqrt E.avgStateOne * (E.weight x • E.state x) *
        invSqrt E.avgStateOne).PosSemidef := by
      have hmid : (E.weight x • E.state x).PosSemidef :=
        (E.isDensityMatrix x).posSemidef.smul (E.weight_nonneg x)
      simpa only [(isHermitian_invSqrt E.avgStateOne).eq] using
        hmid.mul_mul_conjTranspose_same (invSqrt E.avgStateOne)
    have h2 : (E.weight x • (1 - supportProj E.avgStateOne)).PosSemidef :=
      (posSemidef_one_sub_supportProj hρbar.isHermitian).smul (E.weight_nonneg x)
    exact h1.add h2
  sum_effect := by
    have hρbar := E.isDensityMatrix_avgStateOne.posSemidef
    rw [Finset.sum_add_distrib]
    have h1 : ∑ x : X, invSqrt E.avgStateOne * (E.weight x • E.state x) *
        invSqrt E.avgStateOne = supportProj E.avgStateOne := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      exact invSqrt_mul_self_mul_invSqrt hρbar
    have h2 : ∑ x : X, E.weight x • (1 - supportProj E.avgStateOne) =
        1 - supportProj E.avgStateOne := by
      rw [← Finset.sum_smul, E.sum_weight, one_smul]
    rw [h1, h2, add_sub_cancel]

/-- Effect formula for `completedPGMOne`. -/
theorem completedPGMOne_effect (E : FiniteEnsemble X ι) (x : X) :
    (completedPGMOne E).effect x =
      invSqrt E.avgStateOne * (E.weight x • E.state x) * invSqrt E.avgStateOne +
      E.weight x • (1 - supportProj E.avgStateOne) := by
  rfl

/-- Weighted single-copy PGM joint probability formula valid for all `x, y : X`. -/
theorem completedPGMOne_joint_eq (E : FiniteEnsemble X ι) (x y : X) :
    E.weight x * (completedPGMOne E).densityProb (E.state x) y =
      (E.weight x * E.weight y) *
        (invSqrt E.avgStateOne * E.state y * invSqrt E.avgStateOne * E.state x).trace.re := by
  rcases eq_or_lt_of_le (E.weight_nonneg x) with hx0 | hxpos
  · simp [← hx0]
  · have hρbar := E.isDensityMatrix_avgStateOne.posSemidef
    have hzero : (1 - supportProj E.avgStateOne) * E.state x = 0 :=
      one_sub_supportProj_mul_eq_zero hρbar (E.isDensityMatrix x).posSemidef.isHermitian
        (E.supportLE_avgStateOne hxpos)
    simp only [POVM.densityProb, completedPGMOne_effect, add_mul, Matrix.smul_mul, hzero,
      smul_zero, add_zero, Matrix.mul_smul, trace_smul, Complex.smul_re, smul_eq_mul]
    ring

/-- Symmetry of the single-copy PGM joint distribution. -/
theorem completedPGMOne_symm (E : FiniteEnsemble X ι) (x y : X) :
    E.weight x * (completedPGMOne E).densityProb (E.state x) y =
      E.weight y * (completedPGMOne E).densityProb (E.state y) x := by
  rw [completedPGMOne_joint_eq, completedPGMOne_joint_eq, mul_comm (E.weight x) (E.weight y)]
  congr 2
  have hcyc :
      (invSqrt E.avgStateOne * E.state y * invSqrt E.avgStateOne * E.state x).trace =
      (invSqrt E.avgStateOne * E.state x * invSqrt E.avgStateOne * E.state y).trace := by
    calc (invSqrt E.avgStateOne * E.state y * invSqrt E.avgStateOne * E.state x).trace
        = ((invSqrt E.avgStateOne * E.state y) *
            (invSqrt E.avgStateOne * E.state x)).trace := by simp only [Matrix.mul_assoc]
      _ = ((invSqrt E.avgStateOne * E.state x) *
            (invSqrt E.avgStateOne * E.state y)).trace := trace_mul_comm _ _
      _ = (invSqrt E.avgStateOne * E.state x * invSqrt E.avgStateOne * E.state y).trace := by
          simp only [Matrix.mul_assoc]
  rw [hcyc]

/-- Marginal identity of the single-copy PGM: `∑_x q_x Tr(G_y ρ_x) = q_y`. -/
theorem completedPGMOne_marginal (E : FiniteEnsemble X ι) (y : X) :
    ∑ x : X, E.weight x * (completedPGMOne E).densityProb (E.state x) y = E.weight y := by
  have hsum :
      ∑ x : X, E.weight x * (completedPGMOne E).densityProb (E.state x) y =
      ∑ x : X, E.weight y * (completedPGMOne E).densityProb (E.state y) x :=
    Finset.sum_congr rfl fun x _ ↦ completedPGMOne_symm E x y
  rw [hsum, ← Finset.mul_sum, (completedPGMOne E).sum_densityProb,
    (E.isDensityMatrix y).trace_eq_one, Complex.one_re, mul_one]

/-- The support-completed pretty-good measurement (PGM) over `T` copies for ensemble `E`
(Definition 2.1, `lem:completed-pgm`):
`G_x = ρ̄^{-1/2} (q_x ρ_x^{⊗ T}) ρ̄^{-1/2} + q_x (I - P)`. -/
noncomputable def completedPGM (E : FiniteEnsemble X ι) (T : ℕ) : POVM X (Fin T → ι) :=
  completedPGMOne (E.tensorPowEnsemble T)

/-- `completedPGM E T` equals `completedPGMOne (E.tensorPowEnsemble T)`. -/
theorem completedPGM_eq_one (E : FiniteEnsemble X ι) (T : ℕ) :
    completedPGM E T = completedPGMOne (E.tensorPowEnsemble T) := by
  rfl

/-- Effect formula for `completedPGM`. -/
theorem completedPGM_effect (E : FiniteEnsemble X ι) (T : ℕ) (x : X) :
    (completedPGM E T).effect x =
      invSqrt (E.avgState T) * (E.weight x • tensorPow T (E.state x)) *
        invSqrt (E.avgState T) +
      E.weight x • (1 - supportProj (E.avgState T)) := by
  rfl

/-- The completion term `q_y (I - P)` has zero contribution on every positive-weight state
`ρ_x^{⊗ T}` in the ensemble (Definition 2.1). -/
theorem completedPGM_densityProb_of_pos (E : FiniteEnsemble X ι) (T : ℕ) {x : X}
    (hx : 0 < E.weight x) (y : X) :
    (completedPGM E T).densityProb (tensorPow T (E.state x)) y =
      (invSqrt (E.avgState T) * (E.weight y • tensorPow T (E.state y)) *
        invSqrt (E.avgState T) * tensorPow T (E.state x)).trace.re := by
  have hρbar := (E.isDensityMatrix_avgState T).posSemidef
  have hzero : (1 - supportProj (E.avgState T)) * tensorPow T (E.state x) = 0 :=
    one_sub_supportProj_mul_eq_zero hρbar
      (posSemidef_tensorPow T (E.isDensityMatrix x).posSemidef).isHermitian
      (E.supportLE_avgState T hx)
  simp only [POVM.densityProb, completedPGM_effect, add_mul, Matrix.smul_mul, hzero, smul_zero,
    add_zero]

/-- Weighted PGM joint probability formula valid for all `x, y : X` (including zero weights). -/
theorem completedPGM_joint_eq (E : FiniteEnsemble X ι) (T : ℕ) (x y : X) :
    E.weight x * (completedPGM E T).densityProb (tensorPow T (E.state x)) y =
      (E.weight x * E.weight y) *
        (invSqrt (E.avgState T) * tensorPow T (E.state y) * invSqrt (E.avgState T) *
          tensorPow T (E.state x)).trace.re := by
  rcases eq_or_lt_of_le (E.weight_nonneg x) with hx0 | hxpos
  · simp [← hx0]
  · rw [completedPGM_densityProb_of_pos E T hxpos y]
    simp only [Matrix.mul_smul, Matrix.smul_mul, trace_smul, Complex.smul_re, smul_eq_mul]
    ring

/-- Symmetry of the PGM-induced joint distribution:
`q_x Tr(G_y ρ_x^{⊗ T}) = q_y Tr(G_x ρ_y^{⊗ T})`. -/
theorem completedPGM_symm (E : FiniteEnsemble X ι) (T : ℕ) (x y : X) :
    E.weight x * (completedPGM E T).densityProb (tensorPow T (E.state x)) y =
      E.weight y * (completedPGM E T).densityProb (tensorPow T (E.state y)) x := by
  rw [completedPGM_joint_eq, completedPGM_joint_eq, mul_comm (E.weight x) (E.weight y)]
  congr 2
  have hcyc :
      (invSqrt (E.avgState T) * tensorPow T (E.state y) * invSqrt (E.avgState T) *
        tensorPow T (E.state x)).trace =
      (invSqrt (E.avgState T) * tensorPow T (E.state x) * invSqrt (E.avgState T) *
        tensorPow T (E.state y)).trace := by
    calc (invSqrt (E.avgState T) * tensorPow T (E.state y) * invSqrt (E.avgState T) *
            tensorPow T (E.state x)).trace
        = ((invSqrt (E.avgState T) * tensorPow T (E.state y)) *
            (invSqrt (E.avgState T) * tensorPow T (E.state x))).trace := by
          simp only [Matrix.mul_assoc]
      _ = ((invSqrt (E.avgState T) * tensorPow T (E.state x)) *
            (invSqrt (E.avgState T) * tensorPow T (E.state y))).trace :=
          trace_mul_comm _ _
      _ = (invSqrt (E.avgState T) * tensorPow T (E.state x) * invSqrt (E.avgState T) *
            tensorPow T (E.state y)).trace := by
          simp only [Matrix.mul_assoc]
  rw [hcyc]

/-- Marginal identity of the PGM: `∑_x q_x Tr(G_y ρ_x^{⊗ T}) = q_y`. -/
theorem completedPGM_marginal (E : FiniteEnsemble X ι) (T : ℕ) (y : X) :
    ∑ x : X, E.weight x * (completedPGM E T).densityProb (tensorPow T (E.state x)) y =
      E.weight y := by
  have hsum :
      ∑ x : X, E.weight x * (completedPGM E T).densityProb (tensorPow T (E.state x)) y =
      ∑ x : X, E.weight y * (completedPGM E T).densityProb (tensorPow T (E.state y)) x :=
    Finset.sum_congr rfl fun x _ ↦ completedPGM_symm E T x y
  rw [hsum, ← Finset.mul_sum, (completedPGM E T).sum_densityProb,
    (isDensityMatrix_tensorPow T (E.isDensityMatrix y)).trace_eq_one, Complex.one_re, mul_one]

/-- When `q_y = 0`, the completed PGM effect `G_y` is zero. -/
theorem completedPGM_effect_eq_zero (E : FiniteEnsemble X ι) (T : ℕ) {y : X}
    (hy : E.weight y = 0) : (completedPGM E T).effect y = 0 := by
  simp [completedPGM_effect, hy]

end EnsembleAndPGM

/-! ### Product Binary Observable Measurement `{E, I - E}^{⊗ n}` -/

section ProductObservable

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Two-outcome POVM `{E, I - E}` associated with an observable `0 ≼ E ≼ I`. -/
noncomputable def observablePOVM {E : Matrix ι ι ℂ} (hE : IsObservable E) : POVM Bool ι where
  effect b := if b then E else 1 - E
  posSemidef b := by
    cases b
    · simpa using hE.2
    · simpa using hE.1
  sum_effect := by
    rw [Fintype.sum_bool]
    simp

/-- Effect evaluation for `observablePOVM`. -/
theorem observablePOVM_effect {E : Matrix ι ι ℂ} (hE : IsObservable E) (b : Bool) :
    (observablePOVM hE).effect b = if b then E else 1 - E := by
  rfl

/-- The `n`-copy product measurement `{E, I - E}^{⊗ n}` on `Fin n → ι` with outcomes
`Fin n → Bool`. -/
noncomputable def productObservablePOVM (n : ℕ) {E : Matrix ι ι ℂ} (hE : IsObservable E) :
    POVM (Fin n → Bool) (Fin n → ι) where
  effect ω := tensorProd (fun i : Fin n ↦ (observablePOVM hE).effect (ω i))
  posSemidef ω := posSemidef_tensorProd (fun i ↦ (observablePOVM hE).posSemidef (ω i))
  sum_effect := by
    have hsum :
        ∑ ω : Fin n → Bool, tensorProd (fun i : Fin n ↦ (observablePOVM hE).effect (ω i)) =
        tensorProd (fun _ : Fin n ↦ ∑ b : Bool, (observablePOVM hE).effect b) := by
      ext u v
      simp only [Matrix.sum_apply, tensorProd_apply]
      symm
      exact Fintype.prod_sum (fun i b ↦ (observablePOVM hE).effect b (u i) (v i))
    rw [hsum]
    simp only [(observablePOVM hE).sum_effect, tensorProd_one]

/-- Measuring `{E, I - E}^{⊗ n}` on `ρ^{⊗ n}` induces the product Bernoulli distribution
`PMF.pi (fun _ : Fin n ↦ coin ⟨Tr(E ρ), ...⟩)`. -/
theorem productObservablePOVM_densityProb_eq_pi_coin (n : ℕ) {E ρ : Matrix ι ι ℂ}
    (hE : IsObservable E) (hρ : IsDensityMatrix ρ) (ω : Fin n → Bool) :
    (productObservablePOVM n hE).densityProb (tensorPow n ρ) ω =
      (Cslib.Probability.PMF.pi (fun _ : Fin n ↦
        Cslib.Probability.PMF.coin ⟨expectVal E ρ, expectVal_mem_Icc hE hρ⟩) ω).toReal := by
  rw [POVM.densityProb, productObservablePOVM, tensorPow, tensorProd_mul, trace_tensorProd]
  have hfactor : ∀ i : Fin n,
      ((observablePOVM hE).effect (ω i) * ρ).trace =
        ((Cslib.Probability.PMF.coin
          ⟨expectVal E ρ, expectVal_mem_Icc hE hρ⟩ (ω i)).toReal : ℂ) := by
    intro i
    cases hω : ω i
    · simp only [observablePOVM, Bool.false_eq_true, ↓reduceIte, sub_mul, one_mul, trace_sub,
        hρ.trace_eq_one, trace_mul_eq_ofReal_expectVal hE hρ,
        Cslib.Probability.PMF.coin_apply_toReal, Complex.ofReal_sub, Complex.ofReal_one]
    · simp only [observablePOVM, ↓reduceIte, trace_mul_eq_ofReal_expectVal hE hρ,
        Cslib.Probability.PMF.coin_apply_toReal]
  simp_rw [hfactor]
  rw [← Complex.ofReal_prod, Complex.ofReal_re, Cslib.Probability.PMF.pi_apply,
    ENNReal.toReal_prod]

end ProductObservable

end Papers.arxiv_2608_06345
