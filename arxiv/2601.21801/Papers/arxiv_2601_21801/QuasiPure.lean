module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jing Yang, Satoya Imai, Luca Pezzè, "A
   geometric criterion for optimal measurements in multiparameter quantum metrology",
   arXiv:2601.21801, https://arxiv.org/abs/2601.21801. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_21801.Hollowization
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Quasi-Pure States and Unconditional Pure-State WCC Saturation

Formalization of the main-text section "Example: Quasi-pure States" (`main.tex:413-431`) and the
End Matter "Proof of the results on quasi-pure states" (`main.tex:563-611`) of *A geometric
criterion for optimal measurements in multiparameter quantum metrology* (`arXiv:2601.21801`):

* **Pure-state saturation under WCC** (`pureStateModel_projectivelySaturable_of_wcc`): direct,
  unconditional proof under standard Lean axioms that any pure state satisfying the weak
  commutativity condition `Im ⟨D_i φ | D_j φ⟩ = 0` admits an optimal rank-one projective
  measurement saturating the QCRB.
* **Quasi-pure bipartite states** (`QuasiPureModel`, `eq:QP-bipartite`): verification of the SLD
  formula `L_i = ∑ a, L_{i,a} ⊗ |a⟩⟨a|`, QFIM additivity (`qfim_eq_sum_branches`), PCC reduction
  (`pcc_iff`, `eq:QP-PCC`), Kronecker factorization of `W_{ij,ab}` (noting the exact factor `4`
  vs. the typographical `2` in `main.tex:583`) and `M_{i,ab}`, LMCC optimality equivalence
  (`lmcc_isOutcomeOptimal_iff`, `eq:Hollowization-phi`), main LMCC saturation theorem
  (`saturable_of_pcc`), and the commuting-Hamiltonians corollary
  (`saturable_of_commuting_hamiltonians`).
-/

public section

noncomputable section

namespace Papers.arxiv_2601_21801

open Matrix Finset Complex
open scoped ComplexOrder ComplexConjugate InnerProductSpace

/-! ### Kronecker products on `EuclideanSpace ℂ (Fin (dA * dB))` -/

/-- Kronecker tensor product `|u⟩ ⊗ |v⟩` in `ℂ^{dA * dB}` via `finProdFinEquiv`. -/
def kronVec {dA dB : ℕ} (u : EuclideanSpace ℂ (Fin dA)) (v : EuclideanSpace ℂ (Fin dB)) :
    EuclideanSpace ℂ (Fin (dA * dB)) :=
  WithLp.toLp 2 fun idx : Fin (dA * dB) ↦
    u.ofLp (finProdFinEquiv.symm idx).1 * v.ofLp (finProdFinEquiv.symm idx).2

/-- Kronecker tensor product `A ⊗ B` of complex matrices via `finProdFinEquiv`. -/
def kronMat {dA dB : ℕ} (A : Matrix (Fin dA) (Fin dA) ℂ) (B : Matrix (Fin dB) (Fin dB) ℂ) :
    Matrix (Fin (dA * dB)) (Fin (dA * dB)) ℂ :=
  Matrix.of fun p q ↦
    A (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm q).1 *
      B (finProdFinEquiv.symm p).2 (finProdFinEquiv.symm q).2

/-- Inner product of Kronecker vectors: `⟨u₁ ⊗ v₁ | u₂ ⊗ v₂⟩ = ⟨u₁ | u₂⟩ ⟨v₁ | v₂⟩`. -/
theorem inner_kronVec {dA dB : ℕ} (u₁ u₂ : EuclideanSpace ℂ (Fin dA))
    (v₁ v₂ : EuclideanSpace ℂ (Fin dB)) :
    ⟪kronVec u₁ v₁, kronVec u₂ v₂⟫_ℂ = ⟪u₁, u₂⟫_ℂ * ⟪v₁, v₂⟫_ℂ := by
  rw [inner_eq_star_dotProduct, inner_eq_star_dotProduct, inner_eq_star_dotProduct,
    dotProduct, dotProduct, dotProduct, ← Equiv.sum_comp finProdFinEquiv]
  simp only [kronVec, Pi.star_apply, Equiv.symm_apply_apply, star_mul']
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  ring

/-- Norm of a Kronecker vector: `‖u ⊗ v‖ = ‖u‖ * ‖v‖`. -/
theorem norm_kronVec {dA dB : ℕ} (u : EuclideanSpace ℂ (Fin dA)) (v : EuclideanSpace ℂ (Fin dB)) :
    ‖kronVec u v‖ = ‖u‖ * ‖v‖ := by
  have hsq : ‖kronVec u v‖ ^ 2 = (‖u‖ * ‖v‖) ^ 2 := by
    have h1 := inner_kronVec u u v v
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
    have hR : ‖kronVec u v‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by exact_mod_cast h1
    rw [hR]; ring
  nlinarith [norm_nonneg (kronVec u v), mul_nonneg (norm_nonneg u) (norm_nonneg v)]

/-- Outer product of Kronecker vectors: `|u₁ ⊗ v₁⟩⟨u₂ ⊗ v₂| = |u₁⟩⟨u₂| ⊗ |v₁⟩⟨v₂|`. -/
theorem ketBra_kronVec {dA dB : ℕ} (u₁ u₂ : EuclideanSpace ℂ (Fin dA))
    (v₁ v₂ : EuclideanSpace ℂ (Fin dB)) :
    ketBra (kronVec u₁ v₁) (kronVec u₂ v₂) = kronMat (ketBra u₁ u₂) (ketBra v₁ v₂) := by
  ext p q
  simp only [ketBra_apply, kronVec, kronMat, Matrix.of_apply, star_mul']
  ring

/-- Pure state of a Kronecker vector: `pureState (u ⊗ v) = pureState u ⊗ pureState v`. -/
theorem pureState_kronVec {dA dB : ℕ} (u : EuclideanSpace ℂ (Fin dA))
    (v : EuclideanSpace ℂ (Fin dB)) :
    Cslib.Quantum.pureState (kronVec u v) =
      kronMat (Cslib.Quantum.pureState u) (Cslib.Quantum.pureState v) := by
  rw [← ketBra_self, ← ketBra_self, ← ketBra_self, ketBra_kronVec]

/-- Multiplication of Kronecker matrices: `(A₁ ⊗ B₁)(A₂ ⊗ B₂) = (A₁ A₂) ⊗ (B₁ B₂)`. -/
theorem kronMat_mul {dA dB : ℕ} (A₁ A₂ : Matrix (Fin dA) (Fin dA) ℂ)
    (B₁ B₂ : Matrix (Fin dB) (Fin dB) ℂ) :
    kronMat A₁ B₁ * kronMat A₂ B₂ = kronMat (A₁ * A₂) (B₁ * B₂) := by
  ext p q
  simp only [Matrix.mul_apply, kronMat, Matrix.of_apply]
  rw [← Equiv.sum_comp finProdFinEquiv]
  simp only [Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  ring

/-- Adjoint of a Kronecker matrix: `(A ⊗ B)ᴴ = Aᴴ ⊗ Bᴴ`. -/
theorem conjTranspose_kronMat {dA dB : ℕ} (A : Matrix (Fin dA) (Fin dA) ℂ)
    (B : Matrix (Fin dB) (Fin dB) ℂ) :
    (kronMat A B)ᴴ = kronMat Aᴴ Bᴴ := by
  ext p q
  simp only [conjTranspose_apply, kronMat, Matrix.of_apply, star_mul']

/-- Kronecker product of Hermitian matrices is Hermitian. -/
theorem kronMat_isHermitian {dA dB : ℕ} {A : Matrix (Fin dA) (Fin dA) ℂ}
    {B : Matrix (Fin dB) (Fin dB) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (kronMat A B).IsHermitian := by
  change (kronMat A B)ᴴ = kronMat A B
  rw [conjTranspose_kronMat, hA.eq, hB.eq]

/-- Matrix element `⟨u₁ ⊗ v₁ | A ⊗ B | u₂ ⊗ v₂⟩ = ⟨u₁ | A | u₂⟩ ⟨v₁ | B | v₂⟩`. -/
theorem braKet_kronMat {dA dB : ℕ} (u₁ u₂ : EuclideanSpace ℂ (Fin dA))
    (v₁ v₂ : EuclideanSpace ℂ (Fin dB))
    (A : Matrix (Fin dA) (Fin dA) ℂ) (B : Matrix (Fin dB) (Fin dB) ℂ) :
    braKet (kronVec u₁ v₁) (kronMat A B) (kronVec u₂ v₂) = braKet u₁ A u₂ * braKet v₁ B v₂ := by
  have h : (kronMat A B * ketBra (kronVec u₂ v₂) (kronVec u₁ v₁)).trace =
      braKet (kronVec u₁ v₁) (kronMat A B) (kronVec u₂ v₂) := trace_mul_ketBra _ _ _
  rw [← h, ketBra_kronVec, kronMat_mul]
  simp only [Matrix.trace, Matrix.diag_apply, kronMat, Matrix.of_apply]
  rw [← Equiv.sum_comp finProdFinEquiv]
  simp only [Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type]
  have hfac : ∑ a : Fin dA, ∑ b : Fin dB,
      (A * ketBra u₂ u₁) a a * (B * ketBra v₂ v₁) b b =
      (∑ a : Fin dA, (A * ketBra u₂ u₁) a a) * (∑ b : Fin dB, (B * ketBra v₂ v₁) b b) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
  rw [hfac]
  exact congrArg₂ (· * ·) (trace_mul_ketBra A u₂ u₁) (trace_mul_ketBra B v₂ v₁)

/-- `kronMat` linearity on left/right arguments and identity. -/
theorem kronMat_one {dA dB : ℕ} :
    kronMat (1 : Matrix (Fin dA) (Fin dA) ℂ) (1 : Matrix (Fin dB) (Fin dB) ℂ) = 1 := by
  ext p q
  simp only [kronMat, Matrix.of_apply, Matrix.one_apply]
  by_cases hpq : p = q
  · subst hpq; simp
  · rw [ite_eq_right hpq]
    by_cases h1 : (finProdFinEquiv.symm p).1 = (finProdFinEquiv.symm q).1
    · have h2 : (finProdFinEquiv.symm p).2 ≠ (finProdFinEquiv.symm q).2 := fun h2 ↦
        hpq (finProdFinEquiv.symm.injective (Prod.ext h1 h2))
      rw [ite_eq_right h2, mul_zero]
    · rw [ite_eq_right h1, zero_mul]

/-- `kronMat` distributes over left subtraction. -/
theorem kronMat_sub_left {dA dB : ℕ} (A₁ A₂ : Matrix (Fin dA) (Fin dA) ℂ)
    (B : Matrix (Fin dB) (Fin dB) ℂ) :
    kronMat (A₁ - A₂) B = kronMat A₁ B - kronMat A₂ B := by
  ext p q; simp only [kronMat, Matrix.of_apply, Matrix.sub_apply]; ring

/-- `kronMat` distributes over left addition. -/
theorem kronMat_add_left {dA dB : ℕ} (A₁ A₂ : Matrix (Fin dA) (Fin dA) ℂ)
    (B : Matrix (Fin dB) (Fin dB) ℂ) :
    kronMat (A₁ + A₂) B = kronMat A₁ B + kronMat A₂ B := by
  ext p q; simp only [kronMat, Matrix.of_apply, Matrix.add_apply]; ring

/-- `kronMat` distributes over left scalar multiplication. -/
theorem kronMat_smul_left {dA dB : ℕ} (c : ℂ) (A : Matrix (Fin dA) (Fin dA) ℂ)
    (B : Matrix (Fin dB) (Fin dB) ℂ) :
    kronMat (c • A) B = c • kronMat A B := by
  ext p q; simp only [kronMat, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]; ring

/-- `kronMat 0 B = 0`. -/
@[simp] theorem kronMat_zero_left {dA dB : ℕ} (B : Matrix (Fin dB) (Fin dB) ℂ) :
    kronMat (0 : Matrix (Fin dA) (Fin dA) ℂ) B = 0 := by
  ext p q; simp [kronMat]

/-- `kronMat A 0 = 0`. -/
@[simp] theorem kronMat_zero_right {dA dB : ℕ} (A : Matrix (Fin dA) (Fin dA) ℂ) :
    kronMat A (0 : Matrix (Fin dB) (Fin dB) ℂ) = 0 := by
  ext p q; simp [kronMat]

/-- `kronMat` distributes over finite sums on the right. -/
theorem kronMat_sum_right {dA dB : ℕ} {ι : Type*} (s : Finset ι)
    (A : Matrix (Fin dA) (Fin dA) ℂ) (f : ι → Matrix (Fin dB) (Fin dB) ℂ) :
    kronMat A (∑ k ∈ s, f k) = ∑ k ∈ s, kronMat A (f k) := by
  ext p q
  simp only [kronMat, Matrix.of_apply, Matrix.sum_apply, Finset.mul_sum]

/-- `kronMat` distributes over finite sums on the left. -/
theorem kronMat_sum_left {dA dB : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Fin dA) (Fin dA) ℂ) (B : Matrix (Fin dB) (Fin dB) ℂ) :
    kronMat (∑ k ∈ s, f k) B = ∑ k ∈ s, kronMat (f k) B := by
  ext p q
  simp only [kronMat, Matrix.of_apply, Matrix.sum_apply, Finset.sum_mul]

/-- Trace of a Kronecker product: `Tr(A ⊗ B) = Tr(A) Tr(B)`. -/
theorem trace_kronMat {dA dB : ℕ} (A : Matrix (Fin dA) (Fin dA) ℂ)
    (B : Matrix (Fin dB) (Fin dB) ℂ) :
    (kronMat A B).trace = A.trace * B.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, kronMat, Matrix.of_apply]
  rw [← Equiv.sum_comp finProdFinEquiv]
  simp only [Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]

/-! ### Pure-state metrology model and unconditional WCC saturation -/

/-- Covariant derivative `|D_i φ⟩ = (1 - |φ⟩⟨φ|) |∂_i φ⟩ = |∂_i φ⟩ - ⟨φ | ∂_i φ⟩ |φ⟩`
(`arXiv:2601.21801`, p. 4). -/
def covDeriv {d : ℕ} (φ dφ : EuclideanSpace ℂ (Fin d)) : EuclideanSpace ℂ (Fin d) :=
  dφ - ⟪φ, dφ⟫_ℂ • φ

/-- Covariant derivative expressed explicitly as a subtraction. -/
theorem covDeriv_eq_sub {d : ℕ} (φ dφ : EuclideanSpace ℂ (Fin d)) :
    covDeriv φ dφ = dφ - ⟪φ, dφ⟫_ℂ • φ := by rfl

/-- The covariant derivative `covDeriv φ dφ` is orthogonal to `φ` whenever `‖φ‖ = 1`. -/
theorem inner_covDeriv_eq_zero {d : ℕ} {φ : EuclideanSpace ℂ (Fin d)} (hφ : ‖φ‖ = 1)
    (dφ : EuclideanSpace ℂ (Fin d)) :
    ⟪φ, covDeriv φ dφ⟫_ℂ = 0 := by
  rw [covDeriv, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hφ]
  simp

/-- Pure-state SLD `L = 2(|D φ⟩⟨φ| + |φ⟩⟨D φ|)` (`arXiv:2601.21801`, End Matter Eq. (17)). -/
def pureSLD {d : ℕ} (φ D : EuclideanSpace ℂ (Fin d)) : Matrix (Fin d) (Fin d) ℂ :=
  (2 : ℂ) • (ketBra D φ + ketBra φ D)

/-- `pureSLD φ D` is Hermitian. -/
theorem pureSLD_isHermitian {d : ℕ} (φ D : EuclideanSpace ℂ (Fin d)) :
    (pureSLD φ D).IsHermitian := by
  change ((2 : ℂ) • (ketBra D φ + ketBra φ D))ᴴ = (2 : ℂ) • (ketBra D φ + ketBra φ D)
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, conjTranspose_ketBra,
    conjTranspose_ketBra, add_comm]
  simp

/-- Action of `pureSLD φ D` on `|φ⟩` when `‖φ‖ = 1` and `⟨φ | D⟩ = 0`:
`L |φ⟩ = 2 |D⟩`. -/
theorem pureSLD_mul_ketBra {d : ℕ} {φ D : EuclideanSpace ℂ (Fin d)} (hφ : ‖φ‖ = 1)
    (hD : ⟪φ, D⟫_ℂ = 0) (v : EuclideanSpace ℂ (Fin d)) :
    pureSLD φ D * ketBra φ v = (2 : ℂ) • ketBra D v := by
  have hD' : ⟪D, φ⟫_ℂ = 0 := by rw [← inner_conj_symm (𝕜 := ℂ), hD, map_zero]
  rw [pureSLD, Matrix.smul_mul, add_mul, ketBra_mul_ketBra, ketBra_mul_ketBra,
    inner_self_eq_norm_sq_to_K, hφ, hD', zero_smul, add_zero]
  simp

/-- Right action of `pureSLD φ D` on `⟨φ|`: `|u⟩⟨φ| L = 2 |u⟩⟨D|`. -/
theorem ketBra_mul_pureSLD {d : ℕ} {φ D : EuclideanSpace ℂ (Fin d)} (hφ : ‖φ‖ = 1)
    (hD : ⟪φ, D⟫_ℂ = 0) (u : EuclideanSpace ℂ (Fin d)) :
    ketBra u φ * pureSLD φ D = (2 : ℂ) • ketBra u D := by
  rw [pureSLD, Matrix.mul_smul, mul_add, ketBra_mul_ketBra, ketBra_mul_ketBra,
    inner_self_eq_norm_sq_to_K, hφ, hD, zero_smul, zero_add]
  simp

/-- Pure-state `MetrologyModel d 1 s` for a normalized state `|φ⟩` and parameter derivatives
`dφ`. -/
def pureStateModel {d s : ℕ} (φ : EuclideanSpace ℂ (Fin d)) (hφ : ‖φ‖ = 1)
    (dφ : Fin s → EuclideanSpace ℂ (Fin d)) : MetrologyModel d 1 s where
  prob _ := 1
  prob_pos _ := by norm_num
  sum_prob := by simp
  eigvec _ := φ
  orthonormal_eigvec := ⟨fun _ ↦ hφ, fun a b hab ↦ absurd (Subsingleton.elim a b) hab⟩
  sld i := pureSLD φ (covDeriv φ (dφ i))
  sld_isHermitian i := pureSLD_isHermitian _ _

/-- Pure-state QFIM formula: `[F^Q]_{ij} = 4 Re ⟨D_i φ | D_j φ⟩`. -/
theorem pureStateModel_qfim_apply {d s : ℕ} (φ : EuclideanSpace ℂ (Fin d)) (hφ : ‖φ‖ = 1)
    (dφ : Fin s → EuclideanSpace ℂ (Fin d)) (i j : Fin s) :
    (pureStateModel φ hφ dφ).qfim i j =
      4 * (⟪covDeriv φ (dφ i), covDeriv φ (dφ j)⟫_ℂ).re := by
  rw [MetrologyModel.qfim_apply_eq_sum]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, pureStateModel, one_mul]
  have hDi : ⟪φ, covDeriv φ (dφ i)⟫_ℂ = 0 := inner_covDeriv_eq_zero hφ (dφ i)
  have hDj : ⟪φ, covDeriv φ (dφ j)⟫_ℂ = 0 := inner_covDeriv_eq_zero hφ (dφ j)
  have hbra : braKet φ (pureSLD φ (covDeriv φ (dφ i)) * pureSLD φ (covDeriv φ (dφ j))) φ =
      (4 : ℂ) * ⟪covDeriv φ (dφ i), covDeriv φ (dφ j)⟫_ℂ := by
    rw [← trace_ketBra_mul, ← Matrix.mul_assoc, ketBra_mul_pureSLD hφ hDi, Matrix.smul_mul,
      Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm, pureSLD_mul_ketBra hφ hDj,
      Matrix.trace_smul, smul_eq_mul, trace_ketBra]
    ring
  rw [hbra]
  change ((4 : ℝ) * ⟪covDeriv φ (dφ i), covDeriv φ (dφ j)⟫_ℂ).re = _
  rw [Complex.re_ofReal_mul]

/-- Pure-state PCC is equivalent to the Weak Commutativity Condition (WCC):
`Im ⟨D_i φ | D_j φ⟩ = 0` for all `i, j`. -/
theorem pureStateModel_pcc_iff_wcc {d s : ℕ} (φ : EuclideanSpace ℂ (Fin d)) (hφ : ‖φ‖ = 1)
    (dφ : Fin s → EuclideanSpace ℂ (Fin d)) :
    (pureStateModel φ hφ dφ).SatisfiesPCC ↔
      ∀ i j : Fin s, (⟪covDeriv φ (dφ i), covDeriv φ (dφ j)⟫_ℂ).im = 0 := by
  rw [MetrologyModel.satisfiesPCC_iff]
  have hcomm : ∀ i j : Fin s,
      braKet φ (matComm (pureSLD φ (covDeriv φ (dφ i))) (pureSLD φ (covDeriv φ (dφ j)))) φ =
        (8 : ℂ) * Complex.I * ((⟪covDeriv φ (dφ i), covDeriv φ (dφ j)⟫_ℂ).im : ℂ) := by
    intro i j
    have hDi : ⟪φ, covDeriv φ (dφ i)⟫_ℂ = 0 := inner_covDeriv_eq_zero hφ (dφ i)
    have hDj : ⟪φ, covDeriv φ (dφ j)⟫_ℂ = 0 := inner_covDeriv_eq_zero hφ (dφ j)
    have hprod : ∀ a b : Fin s,
        braKet φ (pureSLD φ (covDeriv φ (dφ a)) * pureSLD φ (covDeriv φ (dφ b))) φ =
          (4 : ℂ) * ⟪covDeriv φ (dφ a), covDeriv φ (dφ b)⟫_ℂ := fun a b ↦ by
      rw [← trace_ketBra_mul, ← Matrix.mul_assoc,
        ketBra_mul_pureSLD hφ (inner_covDeriv_eq_zero hφ _), Matrix.smul_mul, Matrix.trace_smul,
        smul_eq_mul, Matrix.trace_mul_comm, pureSLD_mul_ketBra hφ (inner_covDeriv_eq_zero hφ _),
        Matrix.trace_smul, smul_eq_mul, trace_ketBra]
      ring
    rw [matComm_eq_sub, braKet_sub, hprod i j, hprod j i]
    have hconj : ⟪covDeriv φ (dφ j), covDeriv φ (dφ i)⟫_ℂ =
        star ⟪covDeriv φ (dφ i), covDeriv φ (dφ j)⟫_ℂ :=
      (inner_conj_symm (𝕜 := ℂ) _ _).symm
    have hre : (⟪covDeriv φ (dφ j), covDeriv φ (dφ i)⟫_ℂ).re =
        (⟪covDeriv φ (dφ i), covDeriv φ (dφ j)⟫_ℂ).re := by
      rw [hconj, Complex.star_def, Complex.conj_re]
    have him : (⟪covDeriv φ (dφ j), covDeriv φ (dφ i)⟫_ℂ).im =
        -(⟪covDeriv φ (dφ i), covDeriv φ (dφ j)⟫_ℂ).im := by
      rw [hconj, Complex.star_def, Complex.conj_im]
    apply Complex.ext
    · simp [hre]
    · simp [him]; ring
  constructor
  · intro h i j
    have h0 := h i j 0 0
    change braKet φ (matComm (pureSLD φ (covDeriv φ (dφ i)))
        (pureSLD φ (covDeriv φ (dφ j)))) φ = 0 at h0
    rw [hcomm i j] at h0
    have hne : (8 : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
    exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hne)
  · intro hwcc i j a b
    fin_cases a; fin_cases b
    change braKet φ (matComm (pureSLD φ (covDeriv φ (dφ i)))
        (pureSLD φ (covDeriv φ (dφ j)))) φ = 0
    rw [hcomm i j, hwcc i j, Complex.ofReal_zero, mul_zero]

/-- Explicit `ℝ`-linear equivalence `ℂ^d ≃ₗ[ℝ] ℝ^{d × 2}` preserving the real part of the complex
inner product. -/
private def complexToRealEuc (d : ℕ) :
    EuclideanSpace ℂ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d × Fin 2) where
  toFun u := WithLp.toLp 2 fun p ↦ if p.2 = 0 then (u.ofLp p.1).re else (u.ofLp p.1).im
  map_add' u v := by ext ⟨k, b⟩; fin_cases b <;> simp
  map_smul' c u := by ext ⟨k, b⟩; fin_cases b <;> simp [Complex.real_smul]
  invFun w := WithLp.toLp 2 fun k ↦ ⟨w.ofLp (k, 0), w.ofLp (k, 1)⟩
  left_inv u := by ext k; apply Complex.ext <;> simp
  right_inv w := by
    ext ⟨k, b⟩
    fin_cases b <;> simp

private theorem inner_complexToRealEuc {d : ℕ} (u v : EuclideanSpace ℂ (Fin d)) :
    ⟪complexToRealEuc d u, complexToRealEuc d v⟫_ℝ = (⟪u, v⟫_ℂ).re := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, inner_eq_star_dotProduct, dotProduct, dotProduct,
    Complex.re_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Fin.sum_univ_two]
  simp only [complexToRealEuc, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    star_trivial, Pi.star_apply, Complex.star_def, Complex.mul_re, Complex.conj_re,
    Complex.conj_im, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff]
  ring

/-- **Unconditional Pure-State QCRB Saturation Theorem** (Matsumoto 2002; Pezzè et al. 2017;
`arXiv:2601.21801`, End Matter p. 6):
For any pure state `|φ⟩` (`‖φ‖ = 1`) and parameter derivatives `dφ` satisfying the Weak
Commutativity Condition `Im ⟨D_i φ | D_j φ⟩ = 0`, there exists a rank-one projective measurement
(orthonormal basis of `ℂ^d`) that saturates the QCRB. Proved directly under standard Lean axioms. -/
theorem pureStateModel_projectivelySaturable_of_wcc {d s : ℕ}
    (φ : EuclideanSpace ℂ (Fin d)) (hφ : ‖φ‖ = 1)
    (dφ : Fin s → EuclideanSpace ℂ (Fin d))
    (hwcc : ∀ i j : Fin s, (⟪covDeriv φ (dφ i), covDeriv φ (dφ j)⟫_ℂ).im = 0) :
    (pureStateModel φ hφ dφ).IsProjectivelySaturable := by
  let D : Fin s → EuclideanSpace ℂ (Fin d) := fun i ↦ covDeriv φ (dφ i)
  have hD_perp : ∀ i : Fin s, ⟪φ, D i⟫_ℂ = 0 := fun i ↦ inner_covDeriv_eq_zero hφ (dφ i)
  -- Real span of {D i} inside ℂ^d
  let V_R : Submodule ℝ (EuclideanSpace ℂ (Fin d)) := Submodule.span ℝ (Set.range D)
  have hVR_im : ∀ u ∈ V_R, ∀ v ∈ V_R, (⟪u, v⟫_ℂ).im = 0 := by
    intro u hu
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨i, rfl⟩ v hv
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨j, rfl⟩; exact hwcc i j
      · simp
      · intro x y _ _ hx hy; rw [inner_add_right, Complex.add_im, hx, hy, add_zero]
      · intro c x _ hx
        rw [show c • x = (c : ℂ) • x by rfl, inner_smul_right, Complex.im_ofReal_mul, hx, mul_zero]
    · intro _ _; simp
    · intro a b _ _ ha hb v hv; rw [inner_add_left, Complex.add_im, ha v hv, hb v hv, add_zero]
    · intro c a _ ha v hv
      rw [show c • a = (c : ℂ) • a by rfl, inner_smul_left, Complex.conj_ofReal,
        Complex.im_ofReal_mul, ha v hv, mul_zero]
  have hVR_perp : ∀ u ∈ V_R, ⟪φ, u⟫_ℂ = 0 := by
    intro u hu
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨i, rfl⟩; exact hD_perp i
    · simp
    · intro a b _ _ ha hb; rw [inner_add_right, ha, hb, add_zero]
    · intro c a _ ha; rw [show c • a = (c : ℂ) • a by rfl, inner_smul_right, ha, mul_zero]
  -- Pull back an ℝ-orthonormal basis of complexToRealEuc '' V_R
  let W_R : Submodule ℝ (EuclideanSpace ℝ (Fin d × Fin 2)) :=
    Submodule.map (complexToRealEuc d).toLinearMap V_R
  let m := Module.finrank ℝ W_R
  let bW : OrthonormalBasis (Fin m) ℝ W_R := stdOrthonormalBasis ℝ W_R
  let w : Fin m → EuclideanSpace ℂ (Fin d) := fun p ↦ (complexToRealEuc d).symm (bW p).1
  have hw_mem : ∀ p : Fin m, w p ∈ V_R := fun p ↦ by
    rcases (bW p).2 with ⟨u, hu, hEq⟩
    have : w p = u := by
      dsimp only [w]
      rw [← hEq]; exact (complexToRealEuc d).symm_apply_apply u
    rwa [this]
  have hw_orth : Orthonormal ℂ w := by
    refine ⟨fun p ↦ ?_, fun p q hpq ↦ ?_⟩
    · have h1 : (⟪w p, w p⟫_ℂ).re = 1 := by
        rw [← inner_complexToRealEuc]
        have hEq : complexToRealEuc d (w p) = (bW p).1 := (complexToRealEuc d).apply_symm_apply _
        rw [hEq]
        change ⟪bW p, bW p⟫_ℝ = 1
        rw [real_inner_self_eq_norm_sq, bW.orthonormal.1 p, one_pow]
      have hsq : ‖w p‖ ^ 2 = 1 := by
        have h := congrArg RCLike.re (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (w p))
        rw [← map_pow, RCLike.ofReal_re] at h
        exact h.symm.trans h1
      nlinarith [norm_nonneg (w p)]
    · apply Complex.ext
      · rw [Complex.zero_re, ← inner_complexToRealEuc]
        have hp : complexToRealEuc d (w p) = (bW p).1 := (complexToRealEuc d).apply_symm_apply _
        have hq : complexToRealEuc d (w q) = (bW q).1 := (complexToRealEuc d).apply_symm_apply _
        rw [hp, hq]
        exact bW.orthonormal.2 hpq
      · rw [Complex.zero_im]
        exact hVR_im (w p) (hw_mem p) (w q) (hw_mem q)
  have hw_perp : ∀ p : Fin m, ⟪φ, w p⟫_ℂ = 0 := fun p ↦ hVR_perp (w p) (hw_mem p)
  -- Each D i has real inner products with w p, and lies in span_ℂ (range w)
  have hD_repr : ∀ i : Fin s, D i ∈ Submodule.span ℂ (Set.range w) := by
    intro i
    have hDi_W : complexToRealEuc d (D i) ∈ W_R := ⟨D i, Submodule.subset_span ⟨i, rfl⟩, rfl⟩
    have hsum := bW.sum_repr ⟨complexToRealEuc d (D i), hDi_W⟩
    have hEq : D i = ∑ p : Fin m, (bW.repr ⟨complexToRealEuc d (D i), hDi_W⟩ p : ℂ) • w p := by
      apply (complexToRealEuc d).injective
      rw [map_sum]
      have h1 : complexToRealEuc d (D i) =
          ∑ p : Fin m, (bW.repr ⟨complexToRealEuc d (D i), hDi_W⟩ p) • (bW p).1 := by
        simpa using congrArg Subtype.val hsum.symm
      conv_lhs => rw [h1]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Complex.coe_smul, map_smul]
      simp [w]
    rw [hEq]
    exact Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)
  -- Extend {φ} ∪ {w p} to a ℂ-orthonormal basis of ℂ^d
  let S_C : Submodule ℂ (EuclideanSpace ℂ (Fin d)) := Submodule.span ℂ ({φ} ∪ Set.range w)
  let k := Module.finrank ℂ S_Cᗮ
  let bP : OrthonormalBasis (Fin k) ℂ S_Cᗮ := stdOrthonormalBasis ℂ S_Cᗮ
  let I := Unit ⊕ Fin m ⊕ Fin k
  let e : I → EuclideanSpace ℂ (Fin d) := fun x ↦ match x with
    | Sum.inl () => φ
    | Sum.inr (Sum.inl p) => w p
    | Sum.inr (Sum.inr q) => (bP q).1
  have hbP_perp_φ : ∀ q : Fin k, ⟪φ, (bP q).1⟫_ℂ = 0 := fun q ↦
    (Submodule.mem_orthogonal S_C (bP q).1).mp (bP q).2 φ (Submodule.subset_span (Or.inl rfl))
  have hbP_perp_w : ∀ (p : Fin m) (q : Fin k), ⟪w p, (bP q).1⟫_ℂ = 0 := fun p q ↦
    (Submodule.mem_orthogonal S_C (bP q).1).mp (bP q).2 (w p)
      (Submodule.subset_span (Or.inr ⟨p, rfl⟩))
  have he_orth : Orthonormal ℂ e := by
    refine ⟨fun x ↦ ?_, fun x y hxy ↦ ?_⟩
    · cases x with
      | inl u => cases u; exact hφ
      | inr x =>
        cases x with
        | inl p => exact hw_orth.1 p
        | inr q => exact bP.orthonormal.1 q
    · cases x with
      | inl u =>
        cases u
        cases y with
        | inl u' => cases u'; exact absurd rfl hxy
        | inr y =>
          cases y with
          | inl p => exact hw_perp p
          | inr q => exact hbP_perp_φ q
      | inr x =>
        cases x with
        | inl p =>
          cases y with
          | inl u => cases u; rw [← inner_conj_symm (𝕜 := ℂ), hw_perp p, map_zero]
          | inr y =>
            cases y with
            | inl p' => exact hw_orth.2 (fun h ↦ hxy (by rw [h]))
            | inr q => exact hbP_perp_w p q
        | inr q =>
          cases y with
          | inl u => cases u; rw [← inner_conj_symm (𝕜 := ℂ), hbP_perp_φ q, map_zero]
          | inr y =>
            cases y with
            | inl p => rw [← inner_conj_symm (𝕜 := ℂ), hbP_perp_w p q, map_zero]
            | inr q' => exact bP.orthonormal.2 (fun h ↦ hxy (by rw [h]))
  have hS_dim : Module.finrank ℂ S_C = 1 + m := by
    let g : Unit ⊕ Fin m → EuclideanSpace ℂ (Fin d) := fun x ↦ match x with
      | Sum.inl () => φ
      | Sum.inr p => w p
    have hS_eq : S_C = Submodule.span ℂ (Set.range g) := by
      dsimp only [S_C]; congr 1; ext y
      simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_range]
      constructor
      · rintro (rfl | ⟨p, rfl⟩)
        · exact ⟨Sum.inl (), rfl⟩
        · exact ⟨Sum.inr p, rfl⟩
      · rintro ⟨x, rfl⟩
        cases x with
        | inl u => cases u; exact Or.inl rfl
        | inr p => exact Or.inr ⟨p, rfl⟩
    have hg_orth : Orthonormal ℂ g := by
      refine ⟨fun x ↦ ?_, fun x y hxy ↦ ?_⟩
      · cases x with
        | inl u => cases u; exact hφ
        | inr p => exact hw_orth.1 p
      · cases x with
        | inl u =>
          cases u
          cases y with
          | inl u' => cases u'; exact absurd rfl hxy
          | inr p => exact hw_perp p
        | inr p =>
          cases y with
          | inl u => cases u; rw [← inner_conj_symm (𝕜 := ℂ), hw_perp p, map_zero]
          | inr p' => exact hw_orth.2 (fun h ↦ hxy (by rw [h]))
    rw [hS_eq, finrank_span_eq_card hg_orth.linearIndependent, Fintype.card_sum, Fintype.card_unit,
      Fintype.card_fin]
  have hcardI : Fintype.card I = d := by
    have hadd := Submodule.finrank_add_finrank_orthogonal S_C
    rw [hS_dim, finrank_euclideanSpace_fin] at hadd
    simp only [I, Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
    dsimp only [k]
    omega
  let eqv : Fin d ≃ I := (Fintype.equivFinOfCardEq hcardI).symm
  let bvec : Fin d → EuclideanSpace ℂ (Fin d) := fun ω ↦ e (eqv ω)
  have hbvec_orth : Orthonormal ℂ bvec :=
    ⟨fun ω ↦ he_orth.1 (eqv ω), fun ω₁ ω₂ hne ↦ he_orth.2 (fun h ↦ hne (eqv.injective h))⟩
  let b : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d)) :=
    OrthonormalBasis.mkOfOrthogonalEqBot hbvec_orth (by
      apply Submodule.finrank_eq_zero.mp
      have hadd := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℂ (Set.range bvec))
      rw [finrank_span_eq_card hbvec_orth.linearIndependent, Fintype.card_fin,
        finrank_euclideanSpace_fin] at hadd
      omega)
  rw [MetrologyModel.isProjectivelySaturable_iff]
  refine ⟨b, ((pureStateModel φ hφ dφ).isOptimalRankOnePOVM_iff _).mpr fun ω ↦ ?_⟩
  rw [MetrologyModel.RankOnePOVM.ofOrthonormalBasis_vec,
    (pureStateModel φ hφ dφ).simultaneous_hollowization_theorem]
  have hbω : b ω = e (eqv ω) := by simp [b, bvec]
  rw [hbω]
  -- Simplify W and M for pureStateModel
  have hW_eq : ∀ i j : Fin s,
      (pureStateModel φ hφ dφ).wOp i j 0 0 =
        (4 : ℂ) • (ketBra (D i) (D j) - ketBra (D j) (D i)) := fun i j ↦ by
    rw [MetrologyModel.wOp_eq_sub, MetrologyModel.outerProd_eq_ketBra]
    change pureSLD φ (D i) * ketBra φ φ * pureSLD φ (D j) -
        pureSLD φ (D j) * ketBra φ φ * pureSLD φ (D i) = _
    rw [pureSLD_mul_ketBra hφ (hD_perp i), pureSLD_mul_ketBra hφ (hD_perp j),
      Matrix.smul_mul, Matrix.smul_mul, ketBra_mul_pureSLD hφ (hD_perp j),
      ketBra_mul_pureSLD hφ (hD_perp i), smul_smul, smul_smul, ← smul_sub]
    norm_num
  have hM_eq : ∀ i : Fin s,
      (pureStateModel φ hφ dφ).mOp i 0 0 =
        (2 : ℂ) • (ketBra (D i) φ - ketBra φ (D i)) := fun i ↦ by
    rw [MetrologyModel.mOp_eq_matComm, matComm_eq_sub, MetrologyModel.outerProd_eq_ketBra]
    change pureSLD φ (D i) * ketBra φ φ - ketBra φ φ * pureSLD φ (D i) = _
    rw [pureSLD_mul_ketBra hφ (hD_perp i), ketBra_mul_pureSLD hφ (hD_perp i), ← smul_sub]
  -- Verify hollowization on each branch of e (eqv ω)
  have hopt_e : ∀ x : I,
      (∀ i j : Fin s, i ≠ j → ∀ a b : Fin 1,
        braKet (e x) ((pureStateModel φ hφ dφ).wOp i j a b) (e x) = 0) ∧
      (∀ i : Fin s, ∀ a b : Fin 1,
        braKet (e x) ((pureStateModel φ hφ dφ).mOp i a b) (e x) = 0) := by
    intro x
    cases x with
    | inl u =>
      cases u
      refine ⟨fun i j _ a b ↦ ?_, fun i a b ↦ ?_⟩
      · obtain rfl : a = 0 := Subsingleton.elim a 0
        obtain rfl : b = 0 := Subsingleton.elim b 0
        rw [hW_eq i j, braKet_smul, braKet_sub, braKet_ketBra, braKet_ketBra, hD_perp i, hD_perp j]
        simp
      · obtain rfl : a = 0 := Subsingleton.elim a 0
        obtain rfl : b = 0 := Subsingleton.elim b 0
        rw [hM_eq i, braKet_smul, braKet_sub, braKet_ketBra, braKet_ketBra, hD_perp i]
        have hD' : ⟪D i, φ⟫_ℂ = 0 := by rw [← inner_conj_symm (𝕜 := ℂ), hD_perp i, map_zero]
        rw [hD']; simp
    | inr x =>
      cases x with
      | inl p =>
        refine ⟨fun i j _ a b ↦ ?_, fun i a b ↦ ?_⟩
        · obtain rfl : a = 0 := Subsingleton.elim a 0
          obtain rfl : b = 0 := Subsingleton.elim b 0
          rw [hW_eq i j, braKet_smul, braKet_sub, braKet_ketBra, braKet_ketBra]
          have him_i : (⟪w p, D i⟫_ℂ).im = 0 :=
            hVR_im (w p) (hw_mem p) (D i) (Submodule.subset_span ⟨i, rfl⟩)
          have him_j : (⟪w p, D j⟫_ℂ).im = 0 :=
            hVR_im (w p) (hw_mem p) (D j) (Submodule.subset_span ⟨j, rfl⟩)
          have hri : ⟪D i, w p⟫_ℂ = ⟪w p, D i⟫_ℂ := by
            rw [← inner_conj_symm (𝕜 := ℂ)]; exact Complex.conj_eq_iff_im.mpr him_i
          have hrj : ⟪D j, w p⟫_ℂ = ⟪w p, D j⟫_ℂ := by
            rw [← inner_conj_symm (𝕜 := ℂ)]; exact Complex.conj_eq_iff_im.mpr him_j
          rw [hri, hrj]; ring
        · obtain rfl : a = 0 := Subsingleton.elim a 0
          obtain rfl : b = 0 := Subsingleton.elim b 0
          rw [hM_eq i, braKet_smul, braKet_sub, braKet_ketBra, braKet_ketBra, hw_perp p]
          have hwp : ⟪w p, φ⟫_ℂ = 0 := by rw [← inner_conj_symm (𝕜 := ℂ), hw_perp p, map_zero]
          rw [hwp]; simp
      | inr q =>
        have hq_D : ∀ i : Fin s, ⟪(bP q).1, D i⟫_ℂ = 0 := fun i ↦ by
          rw [← inner_conj_symm (𝕜 := ℂ)]
          have h0 : ⟪D i, (bP q).1⟫_ℂ = 0 := by
            refine Submodule.span_induction ?_ (by simp)
              (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
              (fun c a _ ha ↦ by rw [inner_smul_left, ha, mul_zero]) (hD_repr i)
            rintro _ ⟨p, rfl⟩; exact hbP_perp_w p q
          rw [h0, map_zero]
        have hq_φ : ⟪(bP q).1, φ⟫_ℂ = 0 := by
          rw [← inner_conj_symm (𝕜 := ℂ), hbP_perp_φ q, map_zero]
        refine ⟨fun i j _ a b ↦ ?_, fun i a b ↦ ?_⟩
        · obtain rfl : a = 0 := Subsingleton.elim a 0
          obtain rfl : b = 0 := Subsingleton.elim b 0
          rw [hW_eq i j, braKet_smul, braKet_sub, braKet_ketBra, braKet_ketBra, hq_D i, hq_D j]
          simp
        · obtain rfl : a = 0 := Subsingleton.elim a 0
          obtain rfl : b = 0 := Subsingleton.elim b 0
          rw [hM_eq i, braKet_smul, braKet_sub, braKet_ketBra, braKet_ketBra, hq_D i, hq_φ]
          simp
  exact hopt_e (eqv ω)

/-! ### Quasi-Pure Bipartite States (`arXiv:2601.21801`, Eq. (14)-(15) and End Matter) -/

/-- Classically correlated bipartite quasi-pure state model
`ρ = ∑ a, q_a |φ_a⟩⟨φ_a| ⊗ |a⟩⟨a|` on `ℂ^{dA} ⊗ ℂ^{dB}` (`arXiv:2601.21801`, Eq. (14),
`eq:QP-bipartite`), where `{|a⟩}` are orthonormal in the ancilla `ℂ^{dB}` and each `|φ_a⟩` is a
unit vector in the primary system `ℂ^{dA}` with parameter derivatives `|∂_i φ_a⟩`. -/
@[ext]
structure QuasiPureModel (dA dB r s : ℕ) where
  /-- Classical mixing weights `q_a > 0`. -/
  prob : Fin r → ℝ
  /-- Strict positivity of weights. -/
  prob_pos : ∀ a, 0 < prob a
  /-- Weights sum to `1`. -/
  sum_prob : ∑ a, prob a = 1
  /-- Normalized primary-system states `|φ_a⟩` (not required to be mutually orthogonal). -/
  phi : Fin r → EuclideanSpace ℂ (Fin dA)
  /-- Each `|φ_a⟩` has unit norm. -/
  phi_norm : ∀ a, ‖phi a‖ = 1
  /-- Parameter derivatives `|∂_i φ_a⟩` of the primary-system pure states. -/
  phiDeriv : Fin s → Fin r → EuclideanSpace ℂ (Fin dA)
  /-- Norm-preservation condition `Re ⟨φ_a | ∂_i φ_a⟩ = 0` from differentiating `‖φ_a‖² = 1`. -/
  phiDeriv_re_orth : ∀ i a, (⟪phi a, phiDeriv i a⟫_ℂ).re = 0
  /-- Orthonormal ancilla basis states `|a⟩` in `ℂ^{dB}`. -/
  anc : Fin r → EuclideanSpace ℂ (Fin dB)
  /-- Orthonormality `⟨a | b⟩ = δ_{ab}` of the ancilla states. -/
  orthonormal_anc : Orthonormal ℂ anc

namespace QuasiPureModel

variable {dA dB r s : ℕ}

/-- Covariant derivative `|D_i φ_a⟩ = (1 - |φ_a⟩⟨φ_a|) |∂_i φ_a⟩` for branch `a`. -/
def branchCovDeriv (Q : QuasiPureModel dA dB r s) (i : Fin s) (a : Fin r) :
    EuclideanSpace ℂ (Fin dA) :=
  covDeriv (Q.phi a) (Q.phiDeriv i a)

/-- Branch covariant derivative in terms of `covDeriv`. -/
theorem branchCovDeriv_eq_covDeriv (Q : QuasiPureModel dA dB r s) (i : Fin s) (a : Fin r) :
    Q.branchCovDeriv i a = covDeriv (Q.phi a) (Q.phiDeriv i a) := by rfl

/-- `branchCovDeriv` is orthogonal to `Q.phi a`. -/
theorem inner_branchCovDeriv_eq_zero (Q : QuasiPureModel dA dB r s) (i : Fin s) (a : Fin r) :
    ⟪Q.phi a, Q.branchCovDeriv i a⟫_ℂ = 0 :=
  inner_covDeriv_eq_zero (Q.phi_norm a) (Q.phiDeriv i a)

/-- Pure-state metrology model for the `a`-th primary-system branch `|φ_a⟩`. -/
def pureBranch (Q : QuasiPureModel dA dB r s) (a : Fin r) : MetrologyModel dA 1 s :=
  pureStateModel (Q.phi a) (Q.phi_norm a) (fun i ↦ Q.phiDeriv i a)

/-- Branch eigenvector of `Q.pureBranch a`. -/
theorem pureBranch_eigvec (Q : QuasiPureModel dA dB r s) (a : Fin r) (x : Fin 1) :
    (Q.pureBranch a).eigvec x = Q.phi a := by rfl

/-- Branch SLD operator of `Q.pureBranch a`. -/
theorem pureBranch_sld (Q : QuasiPureModel dA dB r s) (a : Fin r) (i : Fin s) :
    (Q.pureBranch a).sld i = pureSLD (Q.phi a) (Q.branchCovDeriv i a) := by rfl

/-- Branch QFIM entry `(Q.pureBranch a).qfim i j = 4 Re ⟨D_i φ_a | D_j φ_a⟩`. -/
theorem pureBranch_qfim_apply (Q : QuasiPureModel dA dB r s) (a : Fin r) (i j : Fin s) :
    (Q.pureBranch a).qfim i j = 4 * (⟪Q.branchCovDeriv i a, Q.branchCovDeriv j a⟫_ℂ).re :=
  pureStateModel_qfim_apply (Q.phi a) (Q.phi_norm a) (fun k ↦ Q.phiDeriv k a) i j

/-- Convert a `QuasiPureModel` into a `MetrologyModel (dA * dB) r s` on `ℂ^{dA} ⊗ ℂ^{dB}` with
SLD `L_i = ∑ a, L_{i,a} ⊗ |a⟩⟨a|` (`arXiv:2601.21801`, End Matter Eq. (16)-(17)). -/
def toMetrologyModel (Q : QuasiPureModel dA dB r s) : MetrologyModel (dA * dB) r s where
  prob := Q.prob
  prob_pos := Q.prob_pos
  sum_prob := Q.sum_prob
  eigvec a := kronVec (Q.phi a) (Q.anc a)
  orthonormal_eigvec :=
    ⟨fun a ↦ by rw [norm_kronVec, Q.phi_norm a, Q.orthonormal_anc.1 a, mul_one],
     fun a b hab ↦ by dsimp only; rw [inner_kronVec, Q.orthonormal_anc.2 hab, mul_zero]⟩
  sld i := ∑ a : Fin r, kronMat (pureSLD (Q.phi a) (Q.branchCovDeriv i a))
      (Cslib.Quantum.pureState (Q.anc a))
  sld_isHermitian i := by
    change (∑ a : Fin r, kronMat (pureSLD (Q.phi a) (Q.branchCovDeriv i a))
      (Cslib.Quantum.pureState (Q.anc a)))ᴴ = _
    rw [Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun a _ ↦
      (kronMat_isHermitian (pureSLD_isHermitian _ _)
        (Cslib.Quantum.posSemidef_pureState _).isHermitian).eq

/-- Helper: `(L_i) * (|u⟩⟨v| ⊗ |a⟩⟨b|) = (L_{i,a} |u⟩⟨v|) ⊗ |a⟩⟨b|`. -/
private theorem sld_mul_kron_anc (Q : QuasiPureModel dA dB r s) (i : Fin s) (a b : Fin r)
    (X : Matrix (Fin dA) (Fin dA) ℂ) :
    Q.toMetrologyModel.sld i * kronMat X (ketBra (Q.anc a) (Q.anc b)) =
      kronMat (pureSLD (Q.phi a) (Q.branchCovDeriv i a) * X) (ketBra (Q.anc a) (Q.anc b)) := by
  change (∑ c : Fin r, kronMat (pureSLD (Q.phi c) (Q.branchCovDeriv i c))
      (Cslib.Quantum.pureState (Q.anc c))) * kronMat X (ketBra (Q.anc a) (Q.anc b)) = _
  rw [Matrix.sum_mul]
  rw [Finset.sum_eq_single a]
  · rw [kronMat_mul, ← ketBra_self, ketBra_mul_ketBra, inner_self_eq_norm_sq_to_K,
      Q.orthonormal_anc.1 a]
    simp
  · intro c _ hca
    rw [kronMat_mul, ← ketBra_self, ketBra_mul_ketBra, Q.orthonormal_anc.2 hca, zero_smul,
      kronMat_zero_right]
  · intro ha; exact absurd (Finset.mem_univ a) ha

/-- Helper: `(|u⟩⟨v| ⊗ |a⟩⟨b|) * L_i = (|u⟩⟨v| L_{i,b}) ⊗ |a⟩⟨b|`. -/
private theorem kron_anc_mul_sld (Q : QuasiPureModel dA dB r s) (i : Fin s) (a b : Fin r)
    (X : Matrix (Fin dA) (Fin dA) ℂ) :
    kronMat X (ketBra (Q.anc a) (Q.anc b)) * Q.toMetrologyModel.sld i =
      kronMat (X * pureSLD (Q.phi b) (Q.branchCovDeriv i b)) (ketBra (Q.anc a) (Q.anc b)) := by
  change kronMat X (ketBra (Q.anc a) (Q.anc b)) *
      (∑ c : Fin r, kronMat (pureSLD (Q.phi c) (Q.branchCovDeriv i c))
        (Cslib.Quantum.pureState (Q.anc c))) = _
  rw [Matrix.mul_sum]
  rw [Finset.sum_eq_single b]
  · rw [kronMat_mul, ← ketBra_self, ketBra_mul_ketBra, inner_self_eq_norm_sq_to_K,
      Q.orthonormal_anc.1 b]
    simp
  · intro c _ hcb
    rw [kronMat_mul, ← ketBra_self, ketBra_mul_ketBra, Q.orthonormal_anc.2 (Ne.symm hcb),
      zero_smul, kronMat_zero_right]
  · intro hb; exact absurd (Finset.mem_univ b) hb

/-- Verification that `L_i = ∑ a, L_{i,a} ⊗ |a⟩⟨a|` satisfies the SLD equation
`(L_i ρ + ρ L_i) / 2 = ∂_i ρ` (`arXiv:2601.21801`, End Matter Eq. (16)-(17)). -/
def hasSpectralDerivatives (Q : QuasiPureModel dA dB r s) :
    MetrologyModel.HasSpectralDerivatives Q.toMetrologyModel where
  probDeriv _ _ := 0
  eigvecDeriv i a := kronVec (Q.phiDeriv i a) (Q.anc a)
  sum_probDeriv _ := by simp
  orth_deriv i a b := by
    change ⟪kronVec (Q.phiDeriv i a) (Q.anc a), kronVec (Q.phi b) (Q.anc b)⟫_ℂ +
      ⟪kronVec (Q.phi a) (Q.anc a), kronVec (Q.phiDeriv i b) (Q.anc b)⟫_ℂ = 0
    rw [inner_kronVec, inner_kronVec]
    by_cases hab : a = b
    · subst hab
      rw [inner_self_eq_norm_sq_to_K, Q.orthonormal_anc.1 a]
      have hconj : ⟪Q.phiDeriv i a, Q.phi a⟫_ℂ = star ⟪Q.phi a, Q.phiDeriv i a⟫_ℂ :=
        (inner_conj_symm (𝕜 := ℂ) _ _).symm
      have hre1 : (⟪Q.phiDeriv i a, Q.phi a⟫_ℂ).re = 0 := by
        rw [hconj, Complex.star_def, Complex.conj_re]; exact Q.phiDeriv_re_orth i a
      have him1 : (⟪Q.phiDeriv i a, Q.phi a⟫_ℂ).im = -(⟪Q.phi a, Q.phiDeriv i a⟫_ℂ).im := by
        rw [hconj, Complex.star_def, Complex.conj_im]
      apply Complex.ext
      · simp [hre1, Q.phiDeriv_re_orth i a]
      · simp [him1]
    · rw [Q.orthonormal_anc.2 hab, mul_zero, mul_zero, add_zero]
  sld_eq i := by
    rw [MetrologyModel.densityMatrix_eq_sum]
    have hLρ : Q.toMetrologyModel.sld i * Q.toMetrologyModel.densityMatrix =
        ∑ a : Fin r, (Q.prob a : ℂ) • kronMat ((2 : ℂ) • ketBra (Q.branchCovDeriv i a) (Q.phi a))
          (Cslib.Quantum.pureState (Q.anc a)) := by
      rw [MetrologyModel.densityMatrix_eq_sum, Matrix.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      change Q.toMetrologyModel.sld i * ((Q.prob a : ℂ) •
          Cslib.Quantum.pureState (kronVec (Q.phi a) (Q.anc a))) = _
      rw [Matrix.mul_smul, pureState_kronVec, ← ketBra_self (Q.phi a), ← ketBra_self (Q.anc a),
        Q.sld_mul_kron_anc i a a, pureSLD_mul_ketBra (Q.phi_norm a)
          (Q.inner_branchCovDeriv_eq_zero i a), ketBra_self]
    have hρL : Q.toMetrologyModel.densityMatrix * Q.toMetrologyModel.sld i =
        ∑ a : Fin r, (Q.prob a : ℂ) • kronMat ((2 : ℂ) • ketBra (Q.phi a) (Q.branchCovDeriv i a))
          (Cslib.Quantum.pureState (Q.anc a)) := by
      rw [MetrologyModel.densityMatrix_eq_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      change ((Q.prob a : ℂ) • Cslib.Quantum.pureState (kronVec (Q.phi a) (Q.anc a))) *
          Q.toMetrologyModel.sld i = _
      rw [Matrix.smul_mul, pureState_kronVec, ← ketBra_self (Q.phi a), ← ketBra_self (Q.anc a),
        Q.kron_anc_mul_sld i a a, ketBra_mul_pureSLD (Q.phi_norm a)
          (Q.inner_branchCovDeriv_eq_zero i a), ketBra_self]
    rw [← MetrologyModel.densityMatrix_eq_sum, hLρ, hρL, ← Finset.sum_add_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [Complex.ofReal_zero, zero_smul, zero_add]
    change (2 : ℂ)⁻¹ • ((Q.prob a : ℂ) • kronMat ((2 : ℂ) • ketBra (Q.branchCovDeriv i a) (Q.phi a))
          (Cslib.Quantum.pureState (Q.anc a)) +
        (Q.prob a : ℂ) • kronMat ((2 : ℂ) • ketBra (Q.phi a) (Q.branchCovDeriv i a))
          (Cslib.Quantum.pureState (Q.anc a))) =
      (Q.prob a : ℂ) • (ketBra (kronVec (Q.phiDeriv i a) (Q.anc a)) (kronVec (Q.phi a) (Q.anc a)) +
        ketBra (kronVec (Q.phi a) (Q.anc a)) (kronVec (Q.phiDeriv i a) (Q.anc a)))
    rw [← smul_add, ← kronMat_add_left, ← smul_add, kronMat_smul_left, smul_smul, smul_smul,
      mul_comm ((2 : ℂ)⁻¹), mul_assoc, inv_mul_cancel₀ (by norm_num), mul_one,
      ketBra_kronVec, ketBra_kronVec, ← kronMat_add_left, ketBra_self]
    congr 2
    -- Show |D_i φ⟩⟨φ| + |φ⟩⟨D_i φ| = |∂_i φ⟩⟨φ| + |φ⟩⟨∂_i φ| using Re ⟨φ | ∂_i φ⟩ = 0
    ext p q
    simp only [Matrix.add_apply, ketBra_apply, branchCovDeriv, covDeriv, WithLp.ofLp_sub,
      WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, star_sub, star_mul']
    have hre : ⟪Q.phi a, Q.phiDeriv i a⟫_ℂ + star ⟪Q.phi a, Q.phiDeriv i a⟫_ℂ = 0 := by
      apply Complex.ext
      · rw [Complex.add_re, Complex.star_def, Complex.conj_re, Q.phiDeriv_re_orth i a,
          Complex.zero_re]
        ring
      · rw [Complex.add_im, Complex.star_def, Complex.conj_im, Complex.zero_im]
        ring
    linear_combination -((Q.phi a).ofLp p * star ((Q.phi a).ofLp q)) * hre

/-- **Quasi-pure QFIM decomposition** (`arXiv:2601.21801`, End Matter Eq. (28)):
`F^Q = ∑ a, q_a F^Q[|φ_a⟩]`. -/
theorem qfim_eq_sum_branches (Q : QuasiPureModel dA dB r s) :
    Q.toMetrologyModel.qfim = ∑ a : Fin r, Q.prob a • (Q.pureBranch a).qfim := by
  ext i j
  rw [MetrologyModel.qfim_apply_eq_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Matrix.smul_apply, smul_eq_mul, pureBranch, pureStateModel_qfim_apply]
  have hbra : braKet (Q.toMetrologyModel.eigvec a)
      (Q.toMetrologyModel.sld i * Q.toMetrologyModel.sld j) (Q.toMetrologyModel.eigvec a) =
      (4 : ℂ) * ⟪Q.branchCovDeriv i a, Q.branchCovDeriv j a⟫_ℂ := by
    rw [← trace_ketBra_mul, ← Matrix.mul_assoc]
    change (ketBra (kronVec (Q.phi a) (Q.anc a)) (kronVec (Q.phi a) (Q.anc a)) *
        Q.toMetrologyModel.sld i * Q.toMetrologyModel.sld j).trace = _
    rw [ketBra_kronVec, Q.kron_anc_mul_sld i a a, Q.kron_anc_mul_sld j a a,
      ketBra_mul_pureSLD (Q.phi_norm a) (Q.inner_branchCovDeriv_eq_zero i a),
      Matrix.smul_mul, trace_kronMat, trace_ketBra, inner_self_eq_norm_sq_to_K,
      Q.orthonormal_anc.1 a, RCLike.ofReal_one, one_pow, mul_one,
      Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm,
      pureSLD_mul_ketBra (Q.phi_norm a) (Q.inner_branchCovDeriv_eq_zero j a),
      Matrix.trace_smul, smul_eq_mul, trace_ketBra]
    ring
  rw [hbra]
  change Q.prob a * ((4 : ℝ) * ⟪Q.branchCovDeriv i a, Q.branchCovDeriv j a⟫_ℂ).re = _
  rw [Complex.re_ofReal_mul]
  rfl

/-- **Quasi-pure PCC reduction** (`arXiv:2601.21801`, Eq. (15), `eq:QP-PCC`):
The Partial Commutativity Condition for a bipartite quasi-pure state reduces to the branch-wise
Weak Commutativity Condition `Im ⟨D_i φ_a | D_j φ_a⟩ = 0` for all `i, j, a`. -/
theorem pcc_iff (Q : QuasiPureModel dA dB r s) :
    Q.toMetrologyModel.SatisfiesPCC ↔
      ∀ (i j : Fin s) (a : Fin r), (⟪Q.branchCovDeriv i a, Q.branchCovDeriv j a⟫_ℂ).im = 0 := by
  have hbra_comm : ∀ (i j : Fin s) (a b : Fin r),
      braKet (Q.toMetrologyModel.eigvec a)
          (matComm (Q.toMetrologyModel.sld i) (Q.toMetrologyModel.sld j))
          (Q.toMetrologyModel.eigvec b) =
        if a = b then
          (8 : ℂ) * Complex.I * ((⟪Q.branchCovDeriv i a, Q.branchCovDeriv j a⟫_ℂ).im : ℂ)
        else 0 := by
    intro i j a b
    rw [← trace_ketBra_mul, matComm_eq_sub, mul_sub]
    change (ketBra (kronVec (Q.phi b) (Q.anc b)) (kronVec (Q.phi a) (Q.anc a)) *
          (Q.toMetrologyModel.sld i * Q.toMetrologyModel.sld j) -
        ketBra (kronVec (Q.phi b) (Q.anc b)) (kronVec (Q.phi a) (Q.anc a)) *
          (Q.toMetrologyModel.sld j * Q.toMetrologyModel.sld i)).trace = _
    rw [Matrix.trace_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ketBra_kronVec,
      Q.kron_anc_mul_sld i b a, Q.kron_anc_mul_sld j b a,
      Q.kron_anc_mul_sld j b a, Q.kron_anc_mul_sld i b a,
      trace_kronMat, trace_kronMat, trace_ketBra]
    by_cases hab : a = b
    · subst hab
      rw [ite_eq_left rfl, inner_self_eq_norm_sq_to_K, Q.orthonormal_anc.1 a, RCLike.ofReal_one,
        one_pow, mul_one, mul_one]
      have hprod : ∀ x y : Fin s,
          (ketBra (Q.phi a) (Q.phi a) * pureSLD (Q.phi a) (Q.branchCovDeriv x a) *
              pureSLD (Q.phi a) (Q.branchCovDeriv y a)).trace =
            (4 : ℂ) * ⟪Q.branchCovDeriv x a, Q.branchCovDeriv y a⟫_ℂ := fun x y ↦ by
        rw [ketBra_mul_pureSLD (Q.phi_norm a) (Q.inner_branchCovDeriv_eq_zero x a),
          Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm,
          pureSLD_mul_ketBra (Q.phi_norm a) (Q.inner_branchCovDeriv_eq_zero y a),
          Matrix.trace_smul, smul_eq_mul, trace_ketBra]
        ring
      rw [hprod i j, hprod j i]
      have hconj : ⟪Q.branchCovDeriv j a, Q.branchCovDeriv i a⟫_ℂ =
          star ⟪Q.branchCovDeriv i a, Q.branchCovDeriv j a⟫_ℂ :=
        (inner_conj_symm (𝕜 := ℂ) _ _).symm
      have hre : (⟪Q.branchCovDeriv j a, Q.branchCovDeriv i a⟫_ℂ).re =
          (⟪Q.branchCovDeriv i a, Q.branchCovDeriv j a⟫_ℂ).re := by
        rw [hconj, Complex.star_def, Complex.conj_re]
      have him : (⟪Q.branchCovDeriv j a, Q.branchCovDeriv i a⟫_ℂ).im =
          -(⟪Q.branchCovDeriv i a, Q.branchCovDeriv j a⟫_ℂ).im := by
        rw [hconj, Complex.star_def, Complex.conj_im]
      apply Complex.ext
      · simp [hre]
      · simp [him]; ring
    · rw [ite_eq_right hab, Q.orthonormal_anc.2 hab, mul_zero, mul_zero, sub_self]
  rw [MetrologyModel.satisfiesPCC_iff]
  simp_rw [hbra_comm]
  constructor
  · intro h i j a
    have h0 := h i j a a
    rw [ite_eq_left rfl] at h0
    have hne : (8 : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
    exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hne)
  · intro hwcc i j a b
    by_cases hab : a = b
    · subst hab; rw [ite_eq_left rfl, hwcc i j a, Complex.ofReal_zero, mul_zero]
    · rw [ite_eq_right hab]

/-- **Kronecker factorization of `W_{ij,ab}`** (`arXiv:2601.21801`, End Matter Eqs. (18) & (20)):
`W_{ij,ab} = 4 (|D_i φ_a⟩⟨D_j φ_b| - |D_j φ_a⟩⟨D_i φ_b|) ⊗ |a⟩⟨b|`
(note the exact prefactor `4`, whereas `main.tex:583` prints `2`). -/
theorem wOp_eq_kron (Q : QuasiPureModel dA dB r s) (i j : Fin s) (a b : Fin r) :
    Q.toMetrologyModel.wOp i j a b =
      kronMat ((4 : ℂ) • (ketBra (Q.branchCovDeriv i a) (Q.branchCovDeriv j b) -
          ketBra (Q.branchCovDeriv j a) (Q.branchCovDeriv i b)))
        (ketBra (Q.anc a) (Q.anc b)) := by
  rw [MetrologyModel.wOp_eq_sub, MetrologyModel.outerProd_eq_ketBra]
  change Q.toMetrologyModel.sld i *
        ketBra (kronVec (Q.phi a) (Q.anc a)) (kronVec (Q.phi b) (Q.anc b)) *
        Q.toMetrologyModel.sld j -
      Q.toMetrologyModel.sld j *
        ketBra (kronVec (Q.phi a) (Q.anc a)) (kronVec (Q.phi b) (Q.anc b)) *
        Q.toMetrologyModel.sld i = _
  rw [ketBra_kronVec, Q.sld_mul_kron_anc i a b, Q.kron_anc_mul_sld j a b,
    Q.sld_mul_kron_anc j a b, Q.kron_anc_mul_sld i a b, ← kronMat_sub_left,
    pureSLD_mul_ketBra (Q.phi_norm a) (Q.inner_branchCovDeriv_eq_zero i a),
    pureSLD_mul_ketBra (Q.phi_norm a) (Q.inner_branchCovDeriv_eq_zero j a),
    Matrix.smul_mul, Matrix.smul_mul,
    ketBra_mul_pureSLD (Q.phi_norm b) (Q.inner_branchCovDeriv_eq_zero j b),
    ketBra_mul_pureSLD (Q.phi_norm b) (Q.inner_branchCovDeriv_eq_zero i b),
    smul_smul, smul_smul, ← smul_sub]
  norm_num

/-- **Kronecker factorization of `M_{i,ab}`** (`arXiv:2601.21801`, End Matter Eqs. (19) & (21)):
`M_{i,ab} = 2 (|D_i φ_a⟩⟨φ_b| - |φ_a⟩⟨D_i φ_b|) ⊗ |a⟩⟨b|`. -/
theorem mOp_eq_kron (Q : QuasiPureModel dA dB r s) (i : Fin s) (a b : Fin r) :
    Q.toMetrologyModel.mOp i a b =
      kronMat ((2 : ℂ) • (ketBra (Q.branchCovDeriv i a) (Q.phi b) -
          ketBra (Q.phi a) (Q.branchCovDeriv i b)))
        (ketBra (Q.anc a) (Q.anc b)) := by
  rw [MetrologyModel.mOp_eq_matComm, matComm_eq_sub, MetrologyModel.outerProd_eq_ketBra]
  change Q.toMetrologyModel.sld i *
        ketBra (kronVec (Q.phi a) (Q.anc a)) (kronVec (Q.phi b) (Q.anc b)) -
      ketBra (kronVec (Q.phi a) (Q.anc a)) (kronVec (Q.phi b) (Q.anc b)) *
        Q.toMetrologyModel.sld i = _
  rw [ketBra_kronVec, Q.sld_mul_kron_anc i a b, Q.kron_anc_mul_sld i a b, ← kronMat_sub_left,
    pureSLD_mul_ketBra (Q.phi_norm a) (Q.inner_branchCovDeriv_eq_zero i a),
    ketBra_mul_pureSLD (Q.phi_norm b) (Q.inner_branchCovDeriv_eq_zero i b), ← smul_sub]

/-- **LMCC optimality equivalence** (`arXiv:2601.21801`, End Matter Eq. (24),
`eq:Hollowization-phi`):
A product LMCC vector `|e⟩ ⊗ |a⟩` saturates the outcome-wise QCRB of the quasi-pure state iff
`|e⟩` saturates the outcome-wise QCRB of the pure branch `|φ_a⟩`. -/
theorem lmcc_isOutcomeOptimal_iff (Q : QuasiPureModel dA dB r s) (a : Fin r)
    (e : EuclideanSpace ℂ (Fin dA)) :
    Q.toMetrologyModel.IsOutcomeOptimal (kronVec e (Q.anc a)) ↔
      (Q.pureBranch a).IsOutcomeOptimal e := by
  rw [MetrologyModel.simultaneous_hollowization_theorem,
    MetrologyModel.simultaneous_hollowization_theorem]
  have hW_branch : ∀ i j : Fin s,
      (Q.pureBranch a).wOp i j 0 0 =
        (4 : ℂ) • (ketBra (Q.branchCovDeriv i a) (Q.branchCovDeriv j a) -
          ketBra (Q.branchCovDeriv j a) (Q.branchCovDeriv i a)) := fun i j ↦ by
    rw [MetrologyModel.wOp_eq_sub, MetrologyModel.outerProd_eq_ketBra]
    change pureSLD (Q.phi a) (Q.branchCovDeriv i a) * ketBra (Q.phi a) (Q.phi a) *
          pureSLD (Q.phi a) (Q.branchCovDeriv j a) -
        pureSLD (Q.phi a) (Q.branchCovDeriv j a) * ketBra (Q.phi a) (Q.phi a) *
          pureSLD (Q.phi a) (Q.branchCovDeriv i a) = _
    rw [pureSLD_mul_ketBra (Q.phi_norm a) (Q.inner_branchCovDeriv_eq_zero i a),
      pureSLD_mul_ketBra (Q.phi_norm a) (Q.inner_branchCovDeriv_eq_zero j a),
      Matrix.smul_mul, Matrix.smul_mul,
      ketBra_mul_pureSLD (Q.phi_norm a) (Q.inner_branchCovDeriv_eq_zero j a),
      ketBra_mul_pureSLD (Q.phi_norm a) (Q.inner_branchCovDeriv_eq_zero i a),
      smul_smul, smul_smul, ← smul_sub]
    norm_num
  have hM_branch : ∀ i : Fin s,
      (Q.pureBranch a).mOp i 0 0 =
        (2 : ℂ) • (ketBra (Q.branchCovDeriv i a) (Q.phi a) -
          ketBra (Q.phi a) (Q.branchCovDeriv i a)) := fun i ↦ by
    rw [MetrologyModel.mOp_eq_matComm, matComm_eq_sub, MetrologyModel.outerProd_eq_ketBra]
    change pureSLD (Q.phi a) (Q.branchCovDeriv i a) * ketBra (Q.phi a) (Q.phi a) -
        ketBra (Q.phi a) (Q.phi a) * pureSLD (Q.phi a) (Q.branchCovDeriv i a) = _
    rw [pureSLD_mul_ketBra (Q.phi_norm a) (Q.inner_branchCovDeriv_eq_zero i a),
      ketBra_mul_pureSLD (Q.phi_norm a) (Q.inner_branchCovDeriv_eq_zero i a), ← smul_sub]
  have hW_eval : ∀ (i j : Fin s) (c d : Fin r),
      braKet (kronVec e (Q.anc a)) (Q.toMetrologyModel.wOp i j c d) (kronVec e (Q.anc a)) =
        if c = a ∧ d = a then braKet e ((Q.pureBranch a).wOp i j 0 0) e else 0 := by
    intro i j c d
    rw [Q.wOp_eq_kron i j c d, braKet_kronMat, braKet_ketBra]
    by_cases hca : c = a
    · subst hca
      by_cases hda : d = c
      · subst hda
        rw [ite_eq_left ⟨rfl, rfl⟩, inner_self_eq_norm_sq_to_K, Q.orthonormal_anc.1 d, hW_branch]
        simp
      · rw [ite_eq_right (fun h ↦ hda h.2), Q.orthonormal_anc.2 hda, mul_zero, mul_zero]
    · rw [ite_eq_right (fun h ↦ hca h.1), Q.orthonormal_anc.2 (Ne.symm hca), zero_mul, mul_zero]
  have hM_eval : ∀ (i : Fin s) (c d : Fin r),
      braKet (kronVec e (Q.anc a)) (Q.toMetrologyModel.mOp i c d) (kronVec e (Q.anc a)) =
        if c = a ∧ d = a then braKet e ((Q.pureBranch a).mOp i 0 0) e else 0 := by
    intro i c d
    rw [Q.mOp_eq_kron i c d, braKet_kronMat, braKet_ketBra]
    by_cases hca : c = a
    · subst hca
      by_cases hda : d = c
      · subst hda
        rw [ite_eq_left ⟨rfl, rfl⟩, inner_self_eq_norm_sq_to_K, Q.orthonormal_anc.1 d, hM_branch]
        simp
      · rw [ite_eq_right (fun h ↦ hda h.2), Q.orthonormal_anc.2 hda, mul_zero, mul_zero]
    · rw [ite_eq_right (fun h ↦ hca h.1), Q.orthonormal_anc.2 (Ne.symm hca), zero_mul, mul_zero]
  simp_rw [hW_eval, hM_eval]
  constructor
  · rintro ⟨hW, hM⟩
    refine ⟨fun i j hij x y ↦ ?_, fun i x y ↦ ?_⟩
    · fin_cases x; fin_cases y; simpa using hW i j hij a a
    · fin_cases x; fin_cases y; simpa using hM i a a
  · rintro ⟨hW, hM⟩
    refine ⟨fun i j hij c d ↦ ?_, fun i c d ↦ ?_⟩
    · split_ifs
      · exact hW i j hij 0 0
      · rfl
    · split_ifs
      · exact hM i 0 0
      · rfl

/-- Any vector `|e⟩ ⊗ |v⟩` with `|v⟩ ⊥ span {|a⟩}` is trivially outcome-optimal. -/
theorem lmcc_perp_isOutcomeOptimal (Q : QuasiPureModel dA dB r s)
    (e : EuclideanSpace ℂ (Fin dA)) (v : EuclideanSpace ℂ (Fin dB))
    (hv : ∀ a : Fin r, ⟪Q.anc a, v⟫_ℂ = 0) :
    Q.toMetrologyModel.IsOutcomeOptimal (kronVec e v) := by
  rw [MetrologyModel.simultaneous_hollowization_theorem]
  refine ⟨fun i j _ c d ↦ ?_, fun i c d ↦ ?_⟩
  · rw [Q.wOp_eq_kron i j c d, braKet_kronMat, braKet_ketBra, hv d, mul_zero, mul_zero]
  · rw [Q.mOp_eq_kron i c d, braKet_kronMat, braKet_ketBra, hv d, mul_zero, mul_zero]

/-- **Quasi-Pure States Saturation Theorem** (`arXiv:2601.21801`, main text p. 4 and End Matter
"Proof of the results on quasi-pure states"):
If a bipartite quasi-pure state `ρ = ∑ a, q_a |φ_a⟩⟨φ_a| ⊗ |a⟩⟨a|` satisfies PCC (equivalently
`Im ⟨D_i φ_a | D_j φ_a⟩ = 0` for all `i, j, a`), then its QCRB is saturable by a projective LMCC
measurement (`IsProjectivelySaturable`, hence `IsQCRBSaturable`) whose primary-system bases
`{|e^{(a)}_ν⟩}` saturate each pure branch `|φ_a⟩`. -/
theorem saturable_of_pcc (Q : QuasiPureModel dA dB r s)
    (hpcc : Q.toMetrologyModel.SatisfiesPCC) :
    Q.toMetrologyModel.IsProjectivelySaturable := by
  have hwcc := Q.pcc_iff.mp hpcc
  have hbranch : ∀ a : Fin r,
      ∃ bA : OrthonormalBasis (Fin dA) ℂ (EuclideanSpace ℂ (Fin dA)),
        (Q.pureBranch a).IsOptimalRankOnePOVM (MetrologyModel.RankOnePOVM.ofOrthonormalBasis bA) :=
    fun a ↦ (MetrologyModel.isProjectivelySaturable_iff _).mp
      (pureStateModel_projectivelySaturable_of_wcc (Q.phi a) (Q.phi_norm a) (fun i ↦ Q.phiDeriv i a)
        (fun i j ↦ hwcc i j a))
  choose bA hbA using hbranch
  -- Complete the ancilla basis {Q.anc a} to an orthonormal basis of ℂ^{dB}
  let SAnc : Submodule ℂ (EuclideanSpace ℂ (Fin dB)) := Submodule.span ℂ (Set.range Q.anc)
  let mPerp := Module.finrank ℂ SAncᗮ
  let bPerp : OrthonormalBasis (Fin mPerp) ℂ SAncᗮ := stdOrthonormalBasis ℂ SAncᗮ
  have hbPerp_orth : ∀ (a : Fin r) (q : Fin mPerp), ⟪Q.anc a, (bPerp q).1⟫_ℂ = 0 := fun a q ↦
    (Submodule.mem_orthogonal SAnc (bPerp q).1).mp (bPerp q).2 (Q.anc a)
      (Submodule.subset_span ⟨a, rfl⟩)
  let bStdA : OrthonormalBasis (Fin dA) ℂ (EuclideanSpace ℂ (Fin dA)) :=
    EuclideanSpace.basisFun (Fin dA) ℂ
  let I := (Fin dA × Fin r) ⊕ (Fin dA × Fin mPerp)
  let e : I → EuclideanSpace ℂ (Fin (dA * dB)) := fun x ↦ match x with
    | Sum.inl (ν, a) => kronVec (bA a ν) (Q.anc a)
    | Sum.inr (ν, q) => kronVec (bStdA ν) (bPerp q).1
  have he_orth : Orthonormal ℂ e := by
    refine ⟨fun x ↦ ?_, fun x y hxy ↦ ?_⟩
    · cases x with
      | inl p =>
        rw [norm_kronVec, (bA p.2).orthonormal.1 p.1, Q.orthonormal_anc.1 p.2, mul_one]
      | inr p =>
        rw [norm_kronVec, bStdA.orthonormal.1 p.1]
        have hbp : ‖(bPerp p.2).1‖ = 1 := bPerp.orthonormal.1 p.2
        rw [hbp, mul_one]
    · cases x with
      | inl p₁ =>
        rcases p₁ with ⟨ν₁, a₁⟩
        cases y with
        | inl p₂ =>
          rcases p₂ with ⟨ν₂, a₂⟩
          dsimp only [e]; rw [inner_kronVec]
          by_cases ha : a₁ = a₂
          · subst ha
            have hν : ν₁ ≠ ν₂ := fun hν ↦ hxy (by rw [hν])
            rw [(bA a₁).orthonormal.2 hν, zero_mul]
          · rw [Q.orthonormal_anc.2 ha, mul_zero]
        | inr p₂ =>
          dsimp only [e]; rw [inner_kronVec, hbPerp_orth a₁ p₂.2, mul_zero]
      | inr p₁ =>
        rcases p₁ with ⟨ν₁, q₁⟩
        cases y with
        | inl p₂ =>
          dsimp only [e]
          rw [inner_kronVec, ← inner_conj_symm (𝕜 := ℂ) (bPerp q₁).1 (Q.anc p₂.2),
            hbPerp_orth p₂.2 q₁, map_zero, mul_zero]
        | inr p₂ =>
          rcases p₂ with ⟨ν₂, q₂⟩
          dsimp only [e]; rw [inner_kronVec]
          by_cases hq : q₁ = q₂
          · subst hq
            have hν : ν₁ ≠ ν₂ := fun hν ↦ hxy (by rw [hν])
            rw [bStdA.orthonormal.2 hν, zero_mul]
          · have hbp : ⟪(bPerp q₁).1, (bPerp q₂).1⟫_ℂ = 0 := bPerp.orthonormal.2 hq
            rw [hbp, mul_zero]
  have hcardI : Fintype.card I = dA * dB := by
    have hSAnc : Module.finrank ℂ SAnc = r := by
      rw [finrank_span_eq_card Q.orthonormal_anc.linearIndependent, Fintype.card_fin]
    have hadd := Submodule.finrank_add_finrank_orthogonal SAnc
    rw [hSAnc, finrank_euclideanSpace_fin] at hadd
    simp only [I, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    dsimp only [mPerp]
    rw [← mul_add, hadd]
  let eqv : Fin (dA * dB) ≃ I := (Fintype.equivFinOfCardEq hcardI).symm
  let bvec : Fin (dA * dB) → EuclideanSpace ℂ (Fin (dA * dB)) := fun ω ↦ e (eqv ω)
  have hbvec_orth : Orthonormal ℂ bvec :=
    ⟨fun ω ↦ he_orth.1 (eqv ω), fun ω₁ ω₂ hne ↦ he_orth.2 (fun h ↦ hne (eqv.injective h))⟩
  let b : OrthonormalBasis (Fin (dA * dB)) ℂ (EuclideanSpace ℂ (Fin (dA * dB))) :=
    OrthonormalBasis.mkOfOrthogonalEqBot hbvec_orth (by
      apply Submodule.finrank_eq_zero.mp
      have hadd := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℂ (Set.range bvec))
      rw [finrank_span_eq_card hbvec_orth.linearIndependent, Fintype.card_fin,
        finrank_euclideanSpace_fin] at hadd
      omega)
  rw [MetrologyModel.isProjectivelySaturable_iff]
  refine ⟨b, (Q.toMetrologyModel.isOptimalRankOnePOVM_iff _).mpr fun ω ↦ ?_⟩
  rw [MetrologyModel.RankOnePOVM.ofOrthonormalBasis_vec]
  have hbω : b ω = e (eqv ω) := by simp [b, bvec]
  rw [hbω]
  cases hx : eqv ω with
  | inl p =>
    dsimp only [e]
    rw [Q.lmcc_isOutcomeOptimal_iff p.2 (bA p.2 p.1)]
    simpa using ((Q.pureBranch p.2).isOptimalRankOnePOVM_iff _).mp (hbA p.2) p.1
  | inr p =>
    dsimp only [e]
    exact Q.lmcc_perp_isOutcomeOptimal (bStdA p.1) (bPerp p.2).1 (fun a ↦ hbPerp_orth a p.2)

/-- **Commuting Hamiltonians Corollary** (`arXiv:2601.21801`, main text p. 4):
When the primary-system parameter encoding is generated by pairwise commuting Hermitian
Hamiltonians `H_1, ..., H_s` (so `|∂_i φ_a⟩ = -i H_i |φ_a⟩` and `[H_i, H_j] = 0`), PCC holds
automatically for every initial state, and hence the QCRB is always projectively saturable. -/
theorem saturable_of_commuting_hamiltonians (Q : QuasiPureModel dA dB r s)
    (H : Fin s → Matrix (Fin dA) (Fin dA) ℂ)
    (hHerm : ∀ i, (H i).IsHermitian)
    (hComm : ∀ i j, H i * H j = H j * H i)
    (hDeriv : ∀ i a, Q.phiDeriv i a = (-Complex.I) • WithLp.toLp 2 (H i *ᵥ (Q.phi a).ofLp)) :
    Q.toMetrologyModel.SatisfiesPCC ∧ Q.toMetrologyModel.IsProjectivelySaturable := by
  have hpcc : Q.toMetrologyModel.SatisfiesPCC := by
    rw [Q.pcc_iff]
    intro i j a
    have hinner : ⟪Q.branchCovDeriv i a, Q.branchCovDeriv j a⟫_ℂ =
        braKet (Q.phi a) (H i * H j) (Q.phi a) -
          braKet (Q.phi a) (H i) (Q.phi a) * braKet (Q.phi a) (H j) (Q.phi a) := by
      have h1 : ⟪Q.phiDeriv i a, Q.phiDeriv j a⟫_ℂ = braKet (Q.phi a) (H i * H j) (Q.phi a) := by
        rw [hDeriv i a, hDeriv j a, inner_smul_left, inner_smul_right, map_neg,
          Complex.conj_I, neg_neg, ← mul_assoc]
        have hI : Complex.I * (-Complex.I) = 1 := by simp [Complex.I_mul_I]
        rw [hI, one_mul, inner_eq_star_dotProduct, WithLp.ofLp_toLp, WithLp.ofLp_toLp,
          star_mulVec, dotProduct_mulVec, Matrix.vecMul_vecMul, (hHerm i).eq, ← dotProduct_mulVec,
          braKet_eq_inner_mulVec, inner_eq_star_dotProduct, WithLp.ofLp_toLp]
      have h2 : ⟪Q.phi a, Q.phiDeriv i a⟫_ℂ = (-Complex.I) * braKet (Q.phi a) (H i) (Q.phi a) := by
        rw [hDeriv i a, inner_smul_right, ← braKet_eq_inner_mulVec]
      have h3 : ⟪Q.phi a, Q.phiDeriv j a⟫_ℂ = (-Complex.I) * braKet (Q.phi a) (H j) (Q.phi a) := by
        rw [hDeriv j a, inner_smul_right, ← braKet_eq_inner_mulVec]
      have h4 : ⟪Q.phiDeriv i a, Q.phi a⟫_ℂ = Complex.I * braKet (Q.phi a) (H i) (Q.phi a) := by
        rw [← inner_conj_symm (𝕜 := ℂ), h2, map_mul, map_neg, Complex.conj_I, neg_neg,
          ← Complex.star_def, star_braKet_of_isHermitian (hHerm i)]
      rw [branchCovDeriv, branchCovDeriv, covDeriv, covDeriv, inner_sub_left, inner_sub_right,
        inner_sub_right, inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        inner_self_eq_norm_sq_to_K, Q.phi_norm a, RCLike.ofReal_one, one_pow, mul_one,
        h1, h2, h3, h4]
      have hci : star ((-Complex.I) * braKet (Q.phi a) (H i) (Q.phi a)) =
          Complex.I * braKet (Q.phi a) (H i) (Q.phi a) := by
        rw [star_mul', Complex.star_def, map_neg, Complex.conj_I, neg_neg,
          ← Complex.star_def, star_braKet_of_isHermitian (hHerm i), mul_comm]
      rw [← Complex.star_def, hci]
      ring_nf
      simp [Complex.I_sq]
      ring
    rw [hinner, Complex.sub_im]
    have hHermProd : (H i * H j).IsHermitian := by
      change (H i * H j)ᴴ = H i * H j
      rw [Matrix.conjTranspose_mul, (hHerm j).eq, (hHerm i).eq, hComm j i]
    have him1 : (braKet (Q.phi a) (H i * H j) (Q.phi a)).im = 0 :=
      im_braKet_self_of_isHermitian hHermProd (Q.phi a)
    have himi : (braKet (Q.phi a) (H i) (Q.phi a)).im = 0 :=
      im_braKet_self_of_isHermitian (hHerm i) (Q.phi a)
    have himj : (braKet (Q.phi a) (H j) (Q.phi a)).im = 0 :=
      im_braKet_self_of_isHermitian (hHerm j) (Q.phi a)
    simp [him1, Complex.mul_im, himi, himj]
  exact ⟨hpcc, Q.saturable_of_pcc hpcc⟩

end QuasiPureModel

end Papers.arxiv_2601_21801
