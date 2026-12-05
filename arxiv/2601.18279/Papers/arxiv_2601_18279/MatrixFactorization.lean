module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jiale Tang and Bin Zhu,
"Line Spectral Estimation Using a G-Filter: Atomic Norm Minimization with Multiple Output Vectors",
arXiv:2601.18279 (v1), https://arxiv.org/abs/2601.18279.
Original paper copyright (c) 2026 Jiale Tang and Bin Zhu, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors or copyright holders is implied.
See Papers/arxiv_2601_18279/README.md.
-/

public import PaperLib.LinearAlgebra.KalmanObservability.Decomposition
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.Instances.Matrix

import PaperLib.Analysis.Matrix.SchurTriangular
import PaperLib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.GramFactorization.Uniqueness
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Complex Stein Normalization, Rank-One Projections, and Matrix Factorizations for G-Filter MANM

This module develops the complex matrix-analytic infrastructure underlying G-filter line spectral
estimation via atomic norm minimization with multiple output vectors (`arXiv:2601.18279v1`):

1. **Complex discrete-time Stein / Lyapunov equation and similarity normalization**:
   unconditional convergence, existence, uniqueness, Hermitian and positive-semidefinite
   preservation, positive-definite reachability Gramians, and similarity-transform normalization
   $A' (A')^* + \mathbf{b}' (\mathbf{b}')^* = I$ preserving the spectrum, Kalman controllability
   rank, and transfer-function covariance.
2. **Rank-one orthogonal projection $\Pi_{\mathbf{b}}$**:
   the orthogonal projection $(\mathbf{b}^* \mathbf{b})^{-1} \mathbf{b} \mathbf{b}^*$ onto
   $\mathbb{C}\mathbf{b}$ and its complementary annihilator $I - \Pi_{\mathbf{b}}$ governing the
   G-filter covariance subspace constraint.
3. **Unitary Gram rigidity, unitary spectral diagonalization on $[0, 2\pi)$, and Pisarenko rank
   drop**:
   right-unitary equivalence of equal row-Gram factors $X X^* = Y Y^*$, spectral diagonalization of
   unitary matrices with angular frequencies in $[0, 2\pi)$, and strict rank reduction of positive
   definite matrices by rank-one outer-product subtraction.
4. **Complex block positive-semidefinite generalized Schur factorization**:
   block Gram positivity and Moore–Penrose factor recovery with trace domination for partitioned
   Hermitian semidefinite matrices.

## Main declarations

- `complexSteinSeries`, `complexSteinSeries_def`, `complexSteinSeries_zero_right`,
  `summable_complexSteinSeries`, `hasSum_complexSteinSeries`, `complexSteinSeries_sub_conj`,
  `eq_complexSteinSeries_of_sub_conj_eq`, `existsUnique_sub_mul_conjTranspose_eq`,
  `isHermitian_complexSteinSeries`, `posSemidef_complexSteinSeries_sub_sum_range`,
  `posSemidef_complexSteinSeries`, `posDef_complexSteinSeries_vecMulVec`,
  `mul_conjTranspose_add_vecMulVec_eq_one_of_stein`, `exists_hermitian_sqrt_normalization`.
- `rankOneProj`, `rankOneProj_def`, `rankOneProj_apply`, `rankOneProj_zero`,
  `star_dotProduct_self_ne_zero`, `isHermitian_rankOneProj`, `rankOneProj_mul_self`,
  `rankOneProj_mulVec_self`, `one_sub_rankOneProj_mulVec_self`,
  `isHermitian_one_sub_rankOneProj`, `one_sub_rankOneProj_mul_self`,
  `one_sub_rankOneProj_mulVec_eq_zero_iff`.
- `mul_conjTranspose_eq_iff_exists_unitary`,
  `exists_unitary_mul_diagonal_exp_of_mem_unitaryGroup`,
  `pos_and_posSemidef_and_rank_lt_of_posDef`, `exists_pos_posSemidef_rank_lt_of_posDef`.
- `posSemidef_fromBlocks_mul_conjTranspose`,
  `exists_factor_and_posSemidef_sub_of_posSemidef_fromBlocks`,
  `exists_mul_conjTranspose_eq_and_posSemidef_sub_of_posSemidef_fromBlocks`.

## Source correspondence

Corresponds to `arXiv:2601.18279v1` (`G-filter-MOV-v1.tex`):
- Section `\label{sec_Signal_model}`, equations `\label{filter_bank_rewrite}` and
  `\label{trans_func_filter_bank_rewrite}`, and the normalization remark (lines 323–326):
  `complexSteinSeries`, `summable_complexSteinSeries`, `hasSum_complexSteinSeries`,
  `complexSteinSeries_sub_conj`, `eq_complexSteinSeries_of_sub_conj_eq`,
  `existsUnique_sub_mul_conjTranspose_eq`, `isHermitian_complexSteinSeries`,
  `posSemidef_complexSteinSeries_sub_sum_range`, `posSemidef_complexSteinSeries`,
  `posDef_complexSteinSeries_vecMulVec`, `mul_conjTranspose_add_vecMulVec_eq_one_of_stein`,
  `exists_hermitian_sqrt_normalization`.
- Subsection `\label{subsec_C-F dep}`, equation `\label{equal_constraint}` and Theorem
  `\label{thm:C-F_type_decomp}` (lines 415–432):
  `rankOneProj`, `star_dotProduct_self_ne_zero`, `isHermitian_rankOneProj`,
  `rankOneProj_mul_self`, `rankOneProj_mulVec_self`, `one_sub_rankOneProj_mulVec_self`,
  `isHermitian_one_sub_rankOneProj`, `one_sub_rankOneProj_mul_self`,
  `one_sub_rankOneProj_mulVec_eq_zero_iff`, `mul_conjTranspose_eq_iff_exists_unitary`,
  `exists_unitary_mul_diagonal_exp_of_mem_unitaryGroup`,
  `pos_and_posSemidef_and_rank_lt_of_posDef`, `exists_pos_posSemidef_rank_lt_of_posDef`.
- Subsection 3.3, Theorem `\label{thm_AN_noiseless}` and `\label{LMI_constraint}` (lines 446–460):
  `posSemidef_fromBlocks_mul_conjTranspose`,
  `exists_factor_and_posSemidef_sub_of_posSemidef_fromBlocks`,
  `exists_mul_conjTranspose_eq_and_posSemidef_sub_of_posSemidef_fromBlocks`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix
open scoped Topology ComplexOrder

namespace Papers.arxiv_2601_18279

/-! ### 1. Complex Discrete-Time Stein / Lyapunov Equation and Similarity Normalization -/

section ComplexSteinHelpers

open scoped Matrix.Norms.Frobenius

private lemma exists_frobenius_pow_bound_of_spectrum_lt_one {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : ∀ μ ∈ spectrum ℂ A, ‖μ‖ < 1) :
    ∃ C > 0, ∃ γ ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℕ, ‖A ^ k‖ ≤ C * γ ^ k := by
  by_cases hne : Nonempty n
  · have : Nonempty n := hne
    have hlt : spectralRadius ℂ A < (1 : NNReal) :=
      spectrum.spectralRadius_lt_of_forall_lt A (r := 1) fun μ hμ ↦ mod_cast hA μ hμ
    rw [spectrum.spectralRadius_eq_gelfandRadius] at hlt
    have hgr : gelfandRadius A < 1 := ENNReal.ofReal_lt_one.mp (by simpa using hlt)
    have hgr0 : 0 ≤ gelfandRadius A := gelfandRadius_nonneg A
    let γ : ℝ := (gelfandRadius A + 1) / 2
    have hγ_mem : γ ∈ Set.Ioo (0 : ℝ) 1 := by
      refine ⟨?_, ?_⟩ <;> (dsimp [γ]; linarith)
    have hγ_gt : gelfandRadius A < γ := by dsimp [γ]; linarith
    obtain ⟨C, hC, hpow⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt A hγ_gt
    exact ⟨C, hC, γ, hγ_mem, hpow⟩
  · have : IsEmpty n := not_nonempty_iff.mp hne
    refine ⟨1, zero_lt_one, 1 / 2, ⟨by norm_num, by norm_num⟩, fun k ↦ ?_⟩
    have hzero : A ^ k = 0 := Subsingleton.elim _ _
    rw [hzero, norm_zero]
    positivity

private lemma summable_pow_mul_conjTranspose_pow {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : ∀ μ ∈ spectrum ℂ A, ‖μ‖ < 1) (Q : Matrix n n ℂ) :
    Summable (fun k : ℕ ↦ A ^ k * Q * (Aᴴ) ^ k) := by
  obtain ⟨C, hC, γ, hγ, hpow⟩ := exists_frobenius_pow_bound_of_spectrum_lt_one hA
  have hg : Summable (fun k : ℕ ↦ (C ^ 2 * ‖Q‖) * (γ ^ 2) ^ k) :=
    (summable_geometric_of_lt_one (sq_nonneg γ) (by nlinarith [hγ.1, hγ.2])).mul_left _
  refine Summable.of_norm_bounded hg fun k ↦ ?_
  have hAh : (Aᴴ) ^ k = (A ^ k)ᴴ := (conjTranspose_pow A k).symm
  calc ‖A ^ k * Q * (Aᴴ) ^ k‖
      ≤ ‖A ^ k * Q‖ * ‖(Aᴴ) ^ k‖ := frobenius_norm_mul _ _
    _ ≤ ‖A ^ k‖ * ‖Q‖ * ‖(Aᴴ) ^ k‖ := by gcongr; exact frobenius_norm_mul _ _
    _ = ‖A ^ k‖ * ‖Q‖ * ‖A ^ k‖ := by rw [hAh, frobenius_norm_conjTranspose]
    _ ≤ (C * γ ^ k) * ‖Q‖ * (C * γ ^ k) := by
        have hCk : 0 ≤ C * γ ^ k := by have := hγ.1; positivity
        gcongr <;> exact hpow k
    _ = (C ^ 2 * ‖Q‖) * (γ ^ 2) ^ k := by ring

private lemma tendsto_pow_mul_conjTranspose_pow_zero {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : ∀ μ ∈ spectrum ℂ A, ‖μ‖ < 1) (E : Matrix n n ℂ) :
    Tendsto (fun N : ℕ ↦ A ^ N * E * (Aᴴ) ^ N) atTop (𝓝 0) := by
  exact (summable_pow_mul_conjTranspose_pow hA E).tendsto_atTop_zero

end ComplexSteinHelpers

section ComplexStein

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The infinite discrete-time complex Stein / reachability Gramian series
$\sum_{k=0}^\infty A^k Q (A^{\mathrm{H}})^k$. -/
noncomputable def complexSteinSeries (A Q : Matrix n n ℂ) : Matrix n n ℂ :=
  ∑' k : ℕ, A ^ k * Q * (Aᴴ) ^ k

/-- Definitional unfolding of `Matrix.complexSteinSeries`. -/
theorem complexSteinSeries_def (A Q : Matrix n n ℂ) :
    complexSteinSeries A Q = ∑' k : ℕ, A ^ k * Q * (Aᴴ) ^ k :=
  rfl

@[simp, grind =]
theorem complexSteinSeries_zero_right (A : Matrix n n ℂ) :
    complexSteinSeries A 0 = 0 := by
  simp [complexSteinSeries]

private lemma sum_range_pow_mul_sub_conj (A E : Matrix n n ℂ) (N : ℕ) :
    (∑ k ∈ Finset.range N, A ^ k * (E - A * E * Aᴴ) * (Aᴴ) ^ k) =
      E - A ^ N * E * (Aᴴ) ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have hstep :
        A ^ N * (E - A * E * Aᴴ) * (Aᴴ) ^ N =
          A ^ N * E * (Aᴴ) ^ N - A ^ (N + 1) * E * (Aᴴ) ^ (N + 1) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, pow_succ A N, pow_succ' (Aᴴ) N]
      simp only [Matrix.mul_assoc]
    rw [hstep]
    abel

/-- When every eigenvalue of $A$ lies strictly inside the open unit disk, the Stein series summands
$A^k Q (A^{\mathrm{H}})^k$ are unconditionally summable. -/
theorem summable_complexSteinSeries {A : Matrix n n ℂ}
    (hA : ∀ μ ∈ spectrum ℂ A, ‖μ‖ < 1) (Q : Matrix n n ℂ) :
    Summable (fun k : ℕ ↦ A ^ k * Q * (Aᴴ) ^ k) :=
  summable_pow_mul_conjTranspose_pow hA Q

/-- Unconditional `HasSum` convergence of $A^k Q (A^{\mathrm{H}})^k$ to `complexSteinSeries A Q`
when every eigenvalue of $A$ has modulus strictly less than $1$. -/
theorem hasSum_complexSteinSeries {A : Matrix n n ℂ}
    (hA : ∀ μ ∈ spectrum ℂ A, ‖μ‖ < 1) (Q : Matrix n n ℂ) :
    HasSum (fun k : ℕ ↦ A ^ k * Q * (Aᴴ) ^ k) (complexSteinSeries A Q) :=
  (summable_complexSteinSeries hA Q).hasSum

/-- When every eigenvalue of $A$ has modulus strictly less than $1$, `complexSteinSeries A Q` solves
the discrete-time Stein equation $E - A E A^{\mathrm{H}} = Q$. -/
theorem complexSteinSeries_sub_conj {A : Matrix n n ℂ}
    (hA : ∀ μ ∈ spectrum ℂ A, ‖μ‖ < 1) (Q : Matrix n n ℂ) :
    complexSteinSeries A Q - A * complexSteinSeries A Q * Aᴴ = Q := by
  let L : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
    { toFun := fun E ↦ E - A * E * Aᴴ
      map_add' := fun E F ↦ by
        simp only [Matrix.mul_add, Matrix.add_mul]
        abel
      map_smul' := fun c E ↦ by
        simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply, smul_sub] }
  have hcont : Continuous L := LinearMap.continuous_of_finiteDimensional L
  have hpartial := (hasSum_complexSteinSeries hA Q).tendsto_sum_nat
  have hL :
      Tendsto (fun N : ℕ ↦ L (∑ k ∈ Finset.range N, A ^ k * Q * (Aᴴ) ^ k))
        atTop (𝓝 (L (complexSteinSeries A Q))) :=
    (hcont.tendsto _).comp hpartial
  have htele : ∀ N : ℕ,
      L (∑ k ∈ Finset.range N, A ^ k * Q * (Aᴴ) ^ k) = Q - A ^ N * Q * (Aᴴ) ^ N := by
    intro N
    rw [map_sum]
    have hcongr :
        (∑ k ∈ Finset.range N, L (A ^ k * Q * (Aᴴ) ^ k)) =
          ∑ k ∈ Finset.range N, (A ^ k * Q * (Aᴴ) ^ k - A ^ (k + 1) * Q * (Aᴴ) ^ (k + 1)) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp [L]
      rw [pow_succ' A k, pow_succ (Aᴴ) k]
      simp only [Matrix.mul_assoc]
    rw [hcongr]
    clear hcongr
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      abel
  have hrhs : Tendsto (fun N : ℕ ↦ Q - A ^ N * Q * (Aᴴ) ^ N) atTop (𝓝 Q) := by
    simpa using tendsto_const_nhds.sub (tendsto_pow_mul_conjTranspose_pow_zero hA Q)
  exact tendsto_nhds_unique (hL.congr htele) hrhs

/-- Uniqueness for the discrete-time Stein equation: when every eigenvalue of $A$ has modulus
strictly less than $1$, any matrix $E$ satisfying $E - A E A^{\mathrm{H}} = Q$ equals
`complexSteinSeries A Q`. -/
theorem eq_complexSteinSeries_of_sub_conj_eq {A E Q : Matrix n n ℂ}
    (hA : ∀ μ ∈ spectrum ℂ A, ‖μ‖ < 1) (hE : E - A * E * Aᴴ = Q) :
    E = complexSteinSeries A Q := by
  have hpartial := (hasSum_complexSteinSeries hA Q).tendsto_sum_nat
  have htele : ∀ N : ℕ,
      (∑ k ∈ Finset.range N, A ^ k * Q * (Aᴴ) ^ k) = E - A ^ N * E * (Aᴴ) ^ N := fun N ↦ by
    simpa only [hE] using sum_range_pow_mul_sub_conj A E N
  have hrhs : Tendsto (fun N : ℕ ↦ E - A ^ N * E * (Aᴴ) ^ N) atTop (𝓝 E) := by
    simpa using tendsto_const_nhds.sub (tendsto_pow_mul_conjTranspose_pow_zero hA E)
  exact tendsto_nhds_unique hrhs (hpartial.congr htele)

/-- When every eigenvalue of $A$ has modulus strictly less than $1$, the discrete-time Stein
equation $E - A E A^{\mathrm{H}} = Q$ admits a unique solution $E$. -/
theorem existsUnique_sub_mul_conjTranspose_eq {A : Matrix n n ℂ}
    (hA : ∀ μ ∈ spectrum ℂ A, ‖μ‖ < 1) (Q : Matrix n n ℂ) :
    ∃! E : Matrix n n ℂ, E - A * E * Aᴴ = Q :=
  ⟨complexSteinSeries A Q, complexSteinSeries_sub_conj hA Q,
    fun _ hE ↦ eq_complexSteinSeries_of_sub_conj_eq hA hE⟩

/-- `complexSteinSeries A Q` preserves Hermitianness when $A$ is Schur stable. -/
theorem isHermitian_complexSteinSeries {A Q : Matrix n n ℂ}
    (hA : ∀ μ ∈ spectrum ℂ A, ‖μ‖ < 1) (hQ : Q.IsHermitian) :
    (complexSteinSeries A Q).IsHermitian := by
  refine (hasSum_complexSteinSeries hA Q).isSelfAdjoint fun k ↦ ?_
  rw [IsSelfAdjoint, star_eq_conjTranspose, ← conjTranspose_pow]
  exact isHermitian_mul_mul_conjTranspose (A ^ k) hQ

/-- When $A$ is Schur stable and $Q$ is positive semidefinite, every tail
`complexSteinSeries A Q - ∑ k ∈ Finset.range N, A ^ k * Q * (Aᴴ) ^ k` is positive semidefinite. -/
theorem posSemidef_complexSteinSeries_sub_sum_range {A Q : Matrix n n ℂ}
    (hA : ∀ μ ∈ spectrum ℂ A, ‖μ‖ < 1) (hQ : Q.PosSemidef) (N : ℕ) :
    (complexSteinSeries A Q - ∑ k ∈ Finset.range N, A ^ k * Q * (Aᴴ) ^ k).PosSemidef := by
  have hpartial := (hasSum_complexSteinSeries hA Q).tendsto_sum_nat
  have hlim :
      Tendsto
        (fun M : ℕ ↦
          (∑ k ∈ Finset.range (M + N), A ^ k * Q * (Aᴴ) ^ k) -
            ∑ k ∈ Finset.range N, A ^ k * Q * (Aᴴ) ^ k)
        atTop
        (𝓝 (complexSteinSeries A Q - ∑ k ∈ Finset.range N, A ^ k * Q * (Aᴴ) ^ k)) :=
    (hpartial.comp (tendsto_add_atTop_nat N)).sub tendsto_const_nhds
  refine isClosed_setOfPred_posSemidef.mem_of_tendsto hlim (Eventually.of_forall fun M ↦ ?_)
  rw [add_comm M N, Finset.sum_range_add, add_sub_cancel_left]
  refine posSemidef_sum (Finset.range M) fun j _ ↦ ?_
  rw [← conjTranspose_pow]
  exact hQ.mul_mul_conjTranspose_same (A ^ (N + j))

/-- When $A$ is Schur stable and $Q$ is positive semidefinite, `complexSteinSeries A Q` is positive
semidefinite. -/
theorem posSemidef_complexSteinSeries {A Q : Matrix n n ℂ}
    (hA : ∀ μ ∈ spectrum ℂ A, ‖μ‖ < 1) (hQ : Q.PosSemidef) :
    (complexSteinSeries A Q).PosSemidef := by
  simpa using posSemidef_complexSteinSeries_sub_sum_range hA hQ 0

end ComplexStein

section SteinNormalization

private lemma mul_vecMulVec_star_mul_conjTranspose {m p : Type*} [Fintype m]
    (M : Matrix p m ℂ) (b : m → ℂ) :
    M * Matrix.vecMulVec b (star b) * Mᴴ = Matrix.vecMulVec (M *ᵥ b) (star (M *ᵥ b)) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.conjTranspose_apply, Matrix.mulVec,
    dotProduct, Pi.star_apply, star_sum, star_mul', Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  ring

private lemma sum_range_pow_vecMulVec_eq_controllability_gram {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (b : Fin n → ℂ) :
    (∑ k ∈ Finset.range n, A ^ k * Matrix.vecMulVec b (star b) * (Aᴴ) ^ k) =
      Matrix.controllabilityVectorMatrix A b * (Matrix.controllabilityVectorMatrix A b)ᴴ := by
  ext i j
  rw [Matrix.sum_apply, Matrix.mul_apply]
  let e : Fin (Fintype.card (Fin n)) ≃ Fin n := finCongr (Fintype.card_fin n)
  rw [← e.symm.sum_comp, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hterm :
      (A ^ (t : ℕ) * Matrix.vecMulVec b (star b) * (Aᴴ) ^ (t : ℕ)) i j =
        (A ^ (t : ℕ) *ᵥ b) i * star ((A ^ (t : ℕ) *ᵥ b) j) := by
    rw [← conjTranspose_pow, mul_vecMulVec_star_mul_conjTranspose, Matrix.vecMulVec_apply,
      Pi.star_apply]
  rw [hterm]
  simp [e, Matrix.controllabilityVectorMatrix_apply]

/-- For a Schur-stable state matrix $A \in \mathbb{C}^{n \times n}$ and reachable input vector
$\mathbf{b} \in \mathbb{C}^n$, the reachability Gramian
`complexSteinSeries A (Matrix.vecMulVec b (star b))` is strictly positive definite. -/
theorem posDef_complexSteinSeries_vecMulVec {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    {b : Fin n → ℂ} (hA : ∀ μ ∈ spectrum ℂ A, ‖μ‖ < 1)
    (hb : (Matrix.controllabilityVectorMatrix A b).rank = n) :
    (complexSteinSeries A (Matrix.vecMulVec b (star b))).PosDef := by
  let Q := Matrix.vecMulVec b (star b)
  let K := Matrix.controllabilityVectorMatrix A b
  have hK_rank : K.rank = Fintype.card (Fin n) := hb.trans (Fintype.card_fin n).symm
  have hK_inj : Function.Injective K.vecMul :=
    (Matrix.rank_eq_card_iff_vecMul_injective K).mp hK_rank
  have hKK_pos : (K * Kᴴ).PosDef := PosDef.mul_conjTranspose_self K hK_inj
  have hsum_pos : (∑ k ∈ Finset.range n, A ^ k * Q * (Aᴴ) ^ k).PosDef := by
    rwa [sum_range_pow_vecMulVec_eq_controllability_gram A b]
  have htail_psd :
      (complexSteinSeries A Q - ∑ k ∈ Finset.range n, A ^ k * Q * (Aᴴ) ^ k).PosSemidef :=
    posSemidef_complexSteinSeries_sub_sum_range hA (posSemidef_vecMulVec_self_star b) n
  have hsplit :
      (∑ k ∈ Finset.range n, A ^ k * Q * (Aᴴ) ^ k) +
        (complexSteinSeries A Q - ∑ k ∈ Finset.range n, A ^ k * Q * (Aᴴ) ^ k) =
        complexSteinSeries A Q :=
    add_sub_cancel _ _
  exact hsplit ▸ hsum_pos.add_posSemidef htail_psd

private lemma inv_mul_mul_pow {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m ℂ} (hM : IsUnit M) (A : Matrix m m ℂ) (k : ℕ) :
    (M⁻¹ * A * M) ^ k = M⁻¹ * A ^ k * M := by
  have hdet : IsUnit M.det := (isUnit_iff_isUnit_det M).mp hM
  induction k with
  | zero => simp [nonsing_inv_mul M hdet]
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    calc (M⁻¹ * A ^ k * M) * (M⁻¹ * A * M)
        = M⁻¹ * (A ^ k * (M * M⁻¹) * A) * M := by simp only [Matrix.mul_assoc]
      _ = M⁻¹ * (A ^ k * A) * M := by rw [mul_nonsing_inv M hdet, Matrix.mul_one]

private lemma smul_one_sub_inv_mul_mul {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m ℂ} (hM : IsUnit M) (A : Matrix m m ℂ) (z : ℂ) :
    z • (1 : Matrix m m ℂ) - M⁻¹ * A * M = M⁻¹ * (z • (1 : Matrix m m ℂ) - A) * M := by
  have hdet : IsUnit M.det := (isUnit_iff_isUnit_det M).mp hM
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    nonsing_inv_mul M hdet]

/-- Similarity-transform normalization of a G-filter pair $(A, \mathbf{b})$ via any invertible
square-root factor $M M^{\mathrm{H}} = E$ of a Stein solution
$E - A E A^{\mathrm{H}} = \mathbf{b}\mathbf{b}^{\mathrm{H}}$: setting
$(A', \mathbf{b}') = (M^{-1} A M, M^{-1} \mathbf{b})$ enforces
$A' (A')^{\mathrm{H}} + \mathbf{b}' (\mathbf{b}')^{\mathrm{H}} = I$ while preserving the spectrum,
Schur stability, Kalman controllability rank, and transfer-function covariance. -/
theorem mul_conjTranspose_add_vecMulVec_eq_one_of_stein {n : ℕ}
    {A E M : Matrix (Fin n) (Fin n) ℂ} {b : Fin n → ℂ}
    (hE : E - A * E * Aᴴ = Matrix.vecMulVec b (star b)) (hM : IsUnit M) (hMM : M * Mᴴ = E) :
    let A' := M⁻¹ * A * M
    let b' := M⁻¹ *ᵥ b
    A' * A'ᴴ + Matrix.vecMulVec b' (star b') = 1 ∧
      spectrum ℂ A' = spectrum ℂ A ∧
      ((∀ μ ∈ spectrum ℂ A', ‖μ‖ < 1) ↔ ∀ μ ∈ spectrum ℂ A, ‖μ‖ < 1) ∧
      (Matrix.controllabilityVectorMatrix A' b').rank =
        (Matrix.controllabilityVectorMatrix A b).rank ∧
      ∀ z : ℂ, IsUnit (z • (1 : Matrix (Fin n) (Fin n) ℂ) - A) →
        IsUnit (z • (1 : Matrix (Fin n) (Fin n) ℂ) - A') ∧
          z • ((z • (1 : Matrix (Fin n) (Fin n) ℂ) - A')⁻¹ *ᵥ b') =
            M⁻¹ *ᵥ (z • ((z • (1 : Matrix (Fin n) (Fin n) ℂ) - A)⁻¹ *ᵥ b)) := by
  dsimp only
  have hdet : IsUnit M.det := (isUnit_iff_isUnit_det M).mp hM
  have hMinv : IsUnit M⁻¹ := isUnit_nonsing_inv_iff.mpr hM
  have hM_mul : M * M⁻¹ = 1 := mul_nonsing_inv M hdet
  have hMinv_mul : M⁻¹ * M = 1 := nonsing_inv_mul M hdet
  have hSpec : spectrum ℂ (M⁻¹ * A * M) = spectrum ℂ A := by
    ext μ
    simp only [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
    rw [smul_one_sub_inv_mul_mul hM A μ, IsUnit.mul_iff, IsUnit.mul_iff]
    simp [hMinv, hM]
  refine ⟨?_, hSpec, by rw [hSpec], ?_, ?_⟩
  · have hAE : A * E * Aᴴ + Matrix.vecMulVec b (star b) = E := by
      rw [← hE]
      abel
    have hAA :
        (M⁻¹ * A * M) * (M⁻¹ * A * M)ᴴ = M⁻¹ * (A * E * Aᴴ) * (M⁻¹)ᴴ := by
      simp only [conjTranspose_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc M Mᴴ, hMM]
    rw [hAA, ← mul_vecMulVec_star_mul_conjTranspose M⁻¹ b, ← Matrix.add_mul, ← Matrix.mul_add,
      hAE, ← hMM]
    have hstar : Mᴴ * (M⁻¹)ᴴ = 1 := by
      rw [← conjTranspose_mul, hMinv_mul, conjTranspose_one]
    calc M⁻¹ * (M * Mᴴ) * (M⁻¹)ᴴ
        = (M⁻¹ * M) * (Mᴴ * (M⁻¹)ᴴ) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hMinv_mul, hstar, Matrix.mul_one]
  · have hK :
        Matrix.controllabilityVectorMatrix (M⁻¹ * A * M) (M⁻¹ *ᵥ b) =
          M⁻¹ * Matrix.controllabilityVectorMatrix A b := by
      ext i t
      rw [Matrix.controllabilityVectorMatrix_apply, inv_mul_mul_pow hM A t]
      have hvec :
          (M⁻¹ * A ^ (t : ℕ) * M) *ᵥ (M⁻¹ *ᵥ b) = M⁻¹ *ᵥ (A ^ (t : ℕ) *ᵥ b) := by
        rw [mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hM_mul, Matrix.mul_one,
          ← mulVec_mulVec]
      rw [hvec]
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [hK]
    refine le_antisymm (rank_mul_le_right M⁻¹ _) ?_
    calc (Matrix.controllabilityVectorMatrix A b).rank
        = (M * (M⁻¹ * Matrix.controllabilityVectorMatrix A b)).rank := by
            rw [← Matrix.mul_assoc, hM_mul, Matrix.one_mul]
      _ ≤ (M⁻¹ * Matrix.controllabilityVectorMatrix A b).rank := rank_mul_le_right M _
  · intro z hz
    have hsub := smul_one_sub_inv_mul_mul hM A z
    have hz' : IsUnit (z • (1 : Matrix (Fin n) (Fin n) ℂ) - M⁻¹ * A * M) := by
      rw [hsub]
      exact (hMinv.mul hz).mul hM
    refine ⟨hz', ?_⟩
    let R := z • (1 : Matrix (Fin n) (Fin n) ℂ) - A
    have hRdet : IsUnit R.det := (isUnit_iff_isUnit_det R).mp hz
    have hR'_det : IsUnit (M⁻¹ * R * M).det := (isUnit_iff_isUnit_det _).mp (hsub ▸ hz')
    have hinv_eq : (M⁻¹ * R * M)⁻¹ = M⁻¹ * R⁻¹ * M := by
      have hprod : (M⁻¹ * R⁻¹ * M) * (M⁻¹ * R * M) = 1 := by
        calc (M⁻¹ * R⁻¹ * M) * (M⁻¹ * R * M)
            = M⁻¹ * (R⁻¹ * (M * M⁻¹) * R) * M := by simp only [Matrix.mul_assoc]
          _ = M⁻¹ * (R⁻¹ * R) * M := by rw [hM_mul, Matrix.mul_one]
          _ = M⁻¹ * M := by rw [nonsing_inv_mul R hRdet, Matrix.mul_one]
          _ = 1 := hMinv_mul
      calc (M⁻¹ * R * M)⁻¹
          = ((M⁻¹ * R⁻¹ * M) * (M⁻¹ * R * M)) * (M⁻¹ * R * M)⁻¹ := by rw [hprod, Matrix.one_mul]
        _ = (M⁻¹ * R⁻¹ * M) * ((M⁻¹ * R * M) * (M⁻¹ * R * M)⁻¹) := by simp only [Matrix.mul_assoc]
        _ = M⁻¹ * R⁻¹ * M := by rw [mul_nonsing_inv _ hR'_det, Matrix.mul_one]
    change z • ((z • (1 : Matrix (Fin n) (Fin n) ℂ) - M⁻¹ * A * M)⁻¹ *ᵥ (M⁻¹ *ᵥ b)) =
      M⁻¹ *ᵥ (z • (R⁻¹ *ᵥ b))
    rw [hsub, hinv_eq, mulVec_smul]
    congr 1
    rw [mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hM_mul, Matrix.mul_one,
      ← mulVec_mulVec]

open scoped MatrixOrder in
/-- For Schur-stable $A \in \mathbb{C}^{n \times n}$ and reachable $\mathbf{b} \in \mathbb{C}^n$,
the positive-definite Hermitian square root of `complexSteinSeries A (Matrix.vecMulVec b (star b))`
provides a canonical invertible Hermitian factor $M$ normalizing $(A, \mathbf{b})$ to
$A' (A')^{\mathrm{H}} + \mathbf{b}' (\mathbf{b}')^{\mathrm{H}} = I$ while preserving the spectrum,
full controllability rank $n$, and transfer-function covariance. -/
theorem exists_hermitian_sqrt_normalization {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    {b : Fin n → ℂ} (hA : ∀ μ ∈ spectrum ℂ A, ‖μ‖ < 1)
    (hb : (Matrix.controllabilityVectorMatrix A b).rank = n) :
    ∃ M : Matrix (Fin n) (Fin n) ℂ,
      M.PosDef ∧ IsUnit M ∧ M.IsHermitian ∧
        M * Mᴴ = complexSteinSeries A (Matrix.vecMulVec b (star b)) ∧
        (M⁻¹ * A * M) * (M⁻¹ * A * M)ᴴ + Matrix.vecMulVec (M⁻¹ *ᵥ b) (star (M⁻¹ *ᵥ b)) = 1 ∧
        spectrum ℂ (M⁻¹ * A * M) = spectrum ℂ A ∧
        (Matrix.controllabilityVectorMatrix (M⁻¹ * A * M) (M⁻¹ *ᵥ b)).rank = n ∧
        ∀ z : ℂ, IsUnit (z • (1 : Matrix (Fin n) (Fin n) ℂ) - A) →
          IsUnit (z • (1 : Matrix (Fin n) (Fin n) ℂ) - M⁻¹ * A * M) ∧
            z • ((z • (1 : Matrix (Fin n) (Fin n) ℂ) - M⁻¹ * A * M)⁻¹ *ᵥ (M⁻¹ *ᵥ b)) =
              M⁻¹ *ᵥ (z • ((z • (1 : Matrix (Fin n) (Fin n) ℂ) - A)⁻¹ *ᵥ b)) := by
  let E := complexSteinSeries A (Matrix.vecMulVec b (star b))
  have hE_pos : E.PosDef := posDef_complexSteinSeries_vecMulVec hA hb
  let M := CFC.sqrt E
  have hM_psd : M.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg E)
  have hM_herm : M.IsHermitian := hM_psd.isHermitian
  have hsq : M * M = E := CFC.sqrt_mul_sqrt_self E hE_pos.posSemidef.nonneg
  have hM_unit : IsUnit M := isUnit_of_mul_isUnit_left (hsq.symm ▸ hE_pos.isUnit)
  have hM_pos : M.PosDef := hM_psd.posDef_iff_isUnit.mpr hM_unit
  have hMM : M * Mᴴ = E := by rwa [hM_herm.eq]
  have hStein : E - A * E * Aᴴ = Matrix.vecMulVec b (star b) :=
    complexSteinSeries_sub_conj hA (Matrix.vecMulVec b (star b))
  obtain ⟨hnorm, hspec, -, hrank, htf⟩ :=
    mul_conjTranspose_add_vecMulVec_eq_one_of_stein hStein hM_unit hMM
  exact ⟨M, hM_pos, hM_unit, hM_herm, hMM, hnorm, hspec, hrank.trans hb, htf⟩

end SteinNormalization

/-! ### 2. Rank-One Orthogonal Projection $\Pi_{\mathbf{b}}$ -/

section RankOneProj

variable {n : Type*} [Fintype n]

/-- The orthogonal projection matrix $\Pi_{\mathbf{b}} = (\mathbf{b}^* \mathbf{b})^{-1} \mathbf{b}
\mathbf{b}^*$ onto the subspace $\mathbb{C}\mathbf{b} \subseteq \mathbb{C}^n$. -/
noncomputable def rankOneProj (b : n → ℂ) : Matrix n n ℂ :=
  (star b ⬝ᵥ b)⁻¹ • Matrix.vecMulVec b (star b)

/-- Definitional unfolding of `Matrix.rankOneProj`. -/
theorem rankOneProj_def (b : n → ℂ) :
    rankOneProj b = (star b ⬝ᵥ b)⁻¹ • Matrix.vecMulVec b (star b) :=
  rfl

@[simp, grind =]
theorem rankOneProj_apply (b : n → ℂ) (i j : n) :
    rankOneProj b i j = (star b ⬝ᵥ b)⁻¹ * (b i * star (b j)) :=
  rfl

@[simp, grind =]
theorem rankOneProj_zero : rankOneProj (0 : n → ℂ) = 0 := by
  ext i j
  simp [rankOneProj]

private lemma star_dotProduct_self_eq_ofReal_sum_normSq (b : n → ℂ) :
    star b ⬝ᵥ b = ((∑ i : n, Complex.normSq (b i) : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_comm, Complex.mul_conj]

/-- For any nonzero vector $\mathbf{b} \in \mathbb{C}^n$, the Hermitian inner product
$\mathbf{b}^* \mathbf{b}$ is nonzero. -/
theorem star_dotProduct_self_ne_zero {b : n → ℂ} (hb : b ≠ 0) :
    star b ⬝ᵥ b ≠ 0 :=
  mt dotProduct_star_self_eq_zero.mp hb

/-- The projection matrix `rankOneProj b` is Hermitian. -/
theorem isHermitian_rankOneProj (b : n → ℂ) : (rankOneProj b).IsHermitian := by
  have hself : star ((star b ⬝ᵥ b)⁻¹) = (star b ⬝ᵥ b)⁻¹ := by
    rw [star_inv₀, star_dotProduct_self_eq_ofReal_sum_normSq, Complex.star_def,
      Complex.conj_ofReal]
  ext i j
  simp [rankOneProj_apply, hself, mul_comm (b j)]

/-- `rankOneProj b` is idempotent: $\Pi_{\mathbf{b}}^2 = \Pi_{\mathbf{b}}$. -/
@[simp, grind =]
theorem rankOneProj_mul_self (b : n → ℂ) :
    rankOneProj b * rankOneProj b = rankOneProj b := by
  by_cases hb : b = 0
  · subst hb; simp
  · have hne : star b ⬝ᵥ b ≠ 0 := star_dotProduct_self_ne_zero hb
    have hvv : Matrix.vecMulVec b (star b) * Matrix.vecMulVec b (star b) =
        (star b ⬝ᵥ b) • Matrix.vecMulVec b (star b) := by
      ext i j
      change ∑ k : n, (b i * star (b k)) * (b k * star (b j)) =
        (∑ k : n, star (b k) * b k) * (b i * star (b j))
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [rankOneProj_def, smul_mul_smul_comm, hvv, smul_smul, mul_assoc, inv_mul_cancel₀ hne,
      mul_one]

/-- `rankOneProj b` fixes the generating vector $\mathbf{b}$:
$\Pi_{\mathbf{b}} \mathbf{b} = \mathbf{b}$. -/
@[simp, grind =]
theorem rankOneProj_mulVec_self (b : n → ℂ) :
    rankOneProj b *ᵥ b = b := by
  by_cases hb : b = 0
  · subst hb; simp
  · have hne : star b ⬝ᵥ b ≠ 0 := star_dotProduct_self_ne_zero hb
    have hvb : Matrix.vecMulVec b (star b) *ᵥ b = (star b ⬝ᵥ b) • b := by
      ext i
      change ∑ j : n, (b i * star (b j)) * b j = (∑ j : n, star (b j) * b j) * b i
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [rankOneProj_def, smul_mulVec, hvb, smul_smul, inv_mul_cancel₀ hne, one_smul]

private lemma rankOneProj_mulVec_eq (b v : n → ℂ) :
    rankOneProj b *ᵥ v = ((star b ⬝ᵥ b)⁻¹ * (star b ⬝ᵥ v)) • b := by
  ext i
  change ∑ j : n, ((star b ⬝ᵥ b)⁻¹ * (b i * star (b j))) * v j =
    ((star b ⬝ᵥ b)⁻¹ * ∑ j : n, star (b j) * v j) * b i
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

section Decidable

variable [DecidableEq n]

/-- The complementary projection $I - \Pi_{\mathbf{b}}$ annihilates $\mathbf{b}$. -/
@[simp, grind =]
theorem one_sub_rankOneProj_mulVec_self (b : n → ℂ) :
    (1 - rankOneProj b) *ᵥ b = 0 := by
  rw [sub_mulVec, one_mulVec, rankOneProj_mulVec_self, sub_self]

/-- The complementary projection $I - \Pi_{\mathbf{b}}$ is Hermitian. -/
theorem isHermitian_one_sub_rankOneProj (b : n → ℂ) :
    (1 - rankOneProj b).IsHermitian :=
  isHermitian_one.sub (isHermitian_rankOneProj b)

/-- The complementary projection $I - \Pi_{\mathbf{b}}$ is idempotent. -/
@[simp, grind =]
theorem one_sub_rankOneProj_mul_self (b : n → ℂ) :
    (1 - rankOneProj b) * (1 - rankOneProj b) = 1 - rankOneProj b := by
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_one, rankOneProj_mul_self, sub_self, sub_zero]

/-- A vector $\mathbf{v} \in \mathbb{C}^n$ lies in the kernel of $I - \Pi_{\mathbf{b}}$ if and only
if $\mathbf{v}$ is a complex scalar multiple of $\mathbf{b}$. -/
theorem one_sub_rankOneProj_mulVec_eq_zero_iff {b v : n → ℂ} :
    (1 - rankOneProj b) *ᵥ v = 0 ↔ ∃ c : ℂ, v = c • b := by
  constructor
  · intro hv
    have hv_eq : v = rankOneProj b *ᵥ v :=
      sub_eq_zero.mp (by simpa only [sub_mulVec, one_mulVec] using hv)
    exact ⟨(star b ⬝ᵥ b)⁻¹ * (star b ⬝ᵥ v), hv_eq.trans (rankOneProj_mulVec_eq b v)⟩
  · rintro ⟨c, rfl⟩
    rw [mulVec_smul, one_sub_rankOneProj_mulVec_self, smul_zero]

end Decidable

end RankOneProj

/-! ### 3. Unitary Gram Factorization, Unitary Spectral Diagonalization, and Pisarenko Rank Drop -/

section UnitaryAndPisarenko

/-- Two complex matrices $X, Y \in \mathbb{C}^{n \times r}$ have equal row Gram matrices
$X X^{\mathrm{H}} = Y Y^{\mathrm{H}}$ if and only if $Y = X U$ for some unitary matrix
$U \in U(r)$. -/
theorem mul_conjTranspose_eq_iff_exists_unitary {n r : Type*} [Fintype r] [DecidableEq r]
    {X Y : Matrix n r ℂ} :
    X * Xᴴ = Y * Yᴴ ↔ ∃ U : unitaryGroup r ℂ, Y = X * (U : Matrix r r ℂ) := by
  have hgram : X * Xᴴ = Y * Yᴴ ↔ (Xᴴ)ᴴ * Xᴴ = (Yᴴ)ᴴ * Yᴴ := by
    simp only [conjTranspose_conjTranspose]
  rw [hgram, TauCeti.conjTranspose_mul_self_eq_iff_exists_unitary_mul]
  constructor
  · rintro ⟨V, hV⟩
    refine ⟨V⁻¹, ?_⟩
    have hconj := congrArg Matrix.conjTranspose hV
    rw [conjTranspose_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose] at hconj
    exact hconj
  · rintro ⟨U, rfl⟩
    refine ⟨U⁻¹, ?_⟩
    rw [conjTranspose_mul]
    rfl

private lemma exists_mem_Ico_two_pi_exp_eq_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi), Complex.exp (Complex.I * (θ : ℂ)) = z := by
  have harg := Complex.arg_mem_Ioc z
  have hexp : Complex.exp ((z.arg : ℂ) * Complex.I) = z := by
    simpa [hz] using Complex.norm_mul_exp_arg_mul_I z
  by_cases hnonneg : 0 ≤ z.arg
  · refine ⟨z.arg, ⟨hnonneg, by linarith [harg.2, Real.pi_pos]⟩, ?_⟩
    rwa [mul_comm]
  · push Not at hnonneg
    refine ⟨z.arg + 2 * Real.pi, ⟨by linarith [harg.1, Real.pi_pos], by linarith⟩, ?_⟩
    have hsplit :
        Complex.I * ((z.arg + 2 * Real.pi : ℝ) : ℂ) =
          (z.arg : ℂ) * Complex.I + 2 * (Real.pi : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hsplit, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, hexp]

/-- Every unitary matrix $U \in U(r)$ admits a unitary diagonalization
$U = Q \,\mathrm{diag}(e^{i\theta_1}, \dots, e^{i\theta_r})\, Q^{\mathrm{H}}$ with angular
frequencies $\theta_k \in [0, 2\pi)$. -/
theorem exists_unitary_mul_diagonal_exp_of_mem_unitaryGroup {r : Type*} [Fintype r] [DecidableEq r]
    (U : unitaryGroup r ℂ) :
    ∃ (Q : unitaryGroup r ℂ) (θ : r → ℝ),
      (∀ k, θ k ∈ Set.Ico (0 : ℝ) (2 * Real.pi)) ∧
        (U : Matrix r r ℂ) =
          (Q : Matrix r r ℂ) *
            Matrix.diagonal (fun k ↦ Complex.exp (Complex.I * (θ k : ℂ))) *
            (Q : Matrix r r ℂ)ᴴ := by
  have hnorm : IsStarNormal (U : Matrix r r ℂ) := by
    rw [isStarNormal_iff, commute_iff_eq, mem_unitaryGroup_iff'.mp U.2,
      mem_unitaryGroup_iff.mp U.2]
  obtain ⟨Q_mat, hQ_mem, d, hd_eq⟩ :=
    (isStarNormal_iff_exists_mem_unitaryGroup_eq_mul_diagonal_mul_star (U : Matrix r r ℂ)).mp hnorm
  have hdiag_mem : Matrix.diagonal d ∈ unitaryGroup r ℂ := by
    have hconj : Matrix.diagonal d = star Q_mat * (U : Matrix r r ℂ) * Q_mat := by
      calc Matrix.diagonal d
          = (star Q_mat * Q_mat) * Matrix.diagonal d * (star Q_mat * Q_mat) := by
              rw [mem_unitaryGroup_iff'.mp hQ_mem, Matrix.one_mul, Matrix.mul_one]
        _ = star Q_mat * (Q_mat * Matrix.diagonal d * star Q_mat) * Q_mat := by
              simp only [Matrix.mul_assoc]
        _ = star Q_mat * (U : Matrix r r ℂ) * Q_mat := by rw [← hd_eq]
    rw [hconj]
    exact Submonoid.mul_mem _ (Submonoid.mul_mem _ (Unitary.star_mem hQ_mem) U.2) hQ_mem
  have hd_unit : ∀ k : r, ‖d k‖ = 1 := by
    have hdd : star (Matrix.diagonal d) * Matrix.diagonal d = 1 :=
      mem_unitaryGroup_iff'.mp hdiag_mem
    rw [star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal] at hdd
    intro k
    have hkk := congrArg (fun M : Matrix r r ℂ ↦ M k k) hdd
    simp only [diagonal_apply_eq, Pi.star_apply, one_apply_eq] at hkk
    have hnorm_sq : ‖d k‖ * ‖d k‖ = 1 := by
      simpa only [norm_mul, norm_star, norm_one] using congrArg norm hkk
    nlinarith [norm_nonneg (d k)]
  choose θ hθ_mem hθ_exp using fun k ↦ exists_mem_Ico_two_pi_exp_eq_of_norm_eq_one (hd_unit k)
  refine ⟨⟨Q_mat, hQ_mem⟩, θ, hθ_mem, ?_⟩
  have hd_fun : d = fun k ↦ Complex.exp (Complex.I * (θ k : ℂ)) := funext fun k ↦ (hθ_exp k).symm
  simpa only [star_eq_conjTranspose, ← hd_fun] using hd_eq

open scoped MatrixOrder in
/-- Explicit Pisarenko rank-one reduction step: for a positive definite matrix
$S \in \mathbb{C}^{n \times n}$ and nonzero vector $\mathbf{g} \in \mathbb{C}^n$, setting
$\rho_0 = (\mathrm{Re}(\mathbf{g}^* S^{-1} \mathbf{g}))^{-1}$ yields $\rho_0 > 0$,
$S - \rho_0 \mathbf{g} \mathbf{g}^* \ge 0$, and
$\mathrm{rank}(S - \rho_0 \mathbf{g} \mathbf{g}^*) < n$. -/
theorem pos_and_posSemidef_and_rank_lt_of_posDef {n : ℕ} {S : Matrix (Fin n) (Fin n) ℂ}
    (hS : S.PosDef) {g : Fin n → ℂ} (hg : g ≠ 0) :
    let ρ₀ : ℝ := ((star g ⬝ᵥ (S⁻¹ *ᵥ g)).re)⁻¹
    0 < ρ₀ ∧
      (S - (ρ₀ : ℂ) • Matrix.vecMulVec g (star g)).PosSemidef ∧
      (S - (ρ₀ : ℂ) • Matrix.vecMulVec g (star g)).rank < n := by
  dsimp only
  let L := CFC.sqrt S
  have hL_psd : L.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)
  have hL_herm : L.IsHermitian := hL_psd.isHermitian
  have hLL : L * L = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  have hL_unit : IsUnit L := isUnit_of_mul_isUnit_left (hLL.symm ▸ hS.isUnit)
  have hL_det : IsUnit L.det := (isUnit_iff_isUnit_det L).mp hL_unit
  have hS_det : IsUnit S.det := (isUnit_iff_isUnit_det S).mp hS.isUnit
  have hLinv_herm : L⁻¹.IsHermitian := hL_herm.inv
  have hS_inv : S⁻¹ = L⁻¹ * L⁻¹ := by
    have hLinvL : L⁻¹ * L = 1 := nonsing_inv_mul L hL_det
    have hmul : (L⁻¹ * L⁻¹) * S = 1 := by
      rw [← hLL, Matrix.mul_assoc, ← Matrix.mul_assoc L⁻¹ L L, hLinvL, Matrix.one_mul, hLinvL]
    calc S⁻¹ = ((L⁻¹ * L⁻¹) * S) * S⁻¹ := by rw [hmul, Matrix.one_mul]
      _ = (L⁻¹ * L⁻¹) * (S * S⁻¹) := by simp only [Matrix.mul_assoc]
      _ = L⁻¹ * L⁻¹ := by rw [mul_nonsing_inv S hS_det, Matrix.mul_one]
  let u : Fin n → ℂ := L⁻¹ *ᵥ g
  have hLu : L *ᵥ u = g := by
    dsimp [u]
    rw [mulVec_mulVec, mul_nonsing_inv L hL_det, one_mulVec]
  have hu_ne : u ≠ 0 := fun hu0 ↦ hg (by rw [← hLu, hu0, mulVec_zero])
  have hquad_eq : star g ⬝ᵥ (S⁻¹ *ᵥ g) = star u ⬝ᵥ u := by
    rw [hS_inv, ← mulVec_mulVec]
    change star g ⬝ᵥ (L⁻¹ *ᵥ u) = star (L⁻¹ *ᵥ g) ⬝ᵥ u
    rw [star_mulVec, dotProduct_mulVec, hLinv_herm.eq]
  have huu_real : star u ⬝ᵥ u = ((∑ i : Fin n, Complex.normSq (u i) : ℝ) : ℂ) :=
    star_dotProduct_self_eq_ofReal_sum_normSq u
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hu_ne
  have hsum_pos : 0 < ∑ i : Fin n, Complex.normSq (u i) :=
    Finset.sum_pos' (fun i _ ↦ Complex.normSq_nonneg (u i))
      ⟨i₀, Finset.mem_univ i₀, Complex.normSq_pos.mpr hi₀⟩
  have hre_eq : (star g ⬝ᵥ (S⁻¹ *ᵥ g)).re = ∑ i : Fin n, Complex.normSq (u i) := by
    rw [hquad_eq, huu_real, Complex.ofReal_re]
  have hρ_pos : 0 < ((star g ⬝ᵥ (S⁻¹ *ᵥ g)).re)⁻¹ := inv_pos.mpr (hre_eq ▸ hsum_pos)
  have hρ_cast :
      ((((star g ⬝ᵥ (S⁻¹ *ᵥ g)).re)⁻¹ : ℝ) : ℂ) = (star u ⬝ᵥ u)⁻¹ := by
    rw [hre_eq, huu_real, Complex.ofReal_inv]
  set M := S - ((((star g ⬝ᵥ (S⁻¹ *ᵥ g)).re)⁻¹ : ℝ) : ℂ) • Matrix.vecMulVec g (star g)
  have hfac : M = L * (1 - rankOneProj u) * Lᴴ := by
    change S - ((((star g ⬝ᵥ (S⁻¹ *ᵥ g)).re)⁻¹ : ℝ) : ℂ) • Matrix.vecMulVec g (star g) =
      L * (1 - rankOneProj u) * Lᴴ
    rw [hρ_cast, ← hLu, ← mul_vecMulVec_star_mul_conjTranspose L u]
    calc S - (star u ⬝ᵥ u)⁻¹ • (L * Matrix.vecMulVec u (star u) * Lᴴ)
        = L * 1 * Lᴴ - L * ((star u ⬝ᵥ u)⁻¹ • Matrix.vecMulVec u (star u)) * Lᴴ := by
            rw [Matrix.mul_one, hL_herm.eq, hLL, Matrix.mul_smul, Matrix.smul_mul]
      _ = L * (1 - rankOneProj u) * Lᴴ := by
            rw [rankOneProj_def, Matrix.mul_sub, Matrix.sub_mul]
  have hP_psd : (1 - rankOneProj u).PosSemidef := by
    have hsq : (1 - rankOneProj u)ᴴ * (1 - rankOneProj u) = 1 - rankOneProj u := by
      rw [(isHermitian_one_sub_rankOneProj u).eq, one_sub_rankOneProj_mul_self]
    exact hsq ▸ posSemidef_conjTranspose_mul_self (1 - rankOneProj u)
  have hM_psd : M.PosSemidef := by
    rw [hfac]
    exact hP_psd.mul_mul_conjTranspose_same L
  refine ⟨hρ_pos, hM_psd, ?_⟩
  have hw_ne : L⁻¹ *ᵥ u ≠ 0 := fun hw0 ↦ hu_ne <| by
    have hLu' : L *ᵥ (L⁻¹ *ᵥ u) = u := by
      rw [mulVec_mulVec, mul_nonsing_inv L hL_det, one_mulVec]
    rw [← hLu', hw0, mulVec_zero]
  have hw_ker : M *ᵥ (L⁻¹ *ᵥ u) = 0 := by
    rw [hfac, hL_herm.eq, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_mulVec u L L⁻¹,
      mul_nonsing_inv L hL_det, one_mulVec, one_sub_rankOneProj_mulVec_self, mulVec_zero]
  have hnot_inj : ¬ Function.Injective M.mulVec := fun hinj ↦
    hw_ne (hinj (hw_ker.trans (mulVec_zero M).symm))
  have hne_card : M.rank ≠ Fintype.card (Fin n) :=
    mt (Matrix.rank_eq_card_iff_mulVec_injective M).mp hnot_inj
  have hle_card : M.rank ≤ Fintype.card (Fin n) := M.rank_le_card_width
  rw [Fintype.card_fin] at hne_card hle_card
  omega

/-- Pisarenko rank-one drop existence: for any positive definite matrix
$S \in \mathbb{C}^{n \times n}$ and nonzero vector $\mathbf{g} \in \mathbb{C}^n$, there exists
$\rho_0 > 0$ such that $S - \rho_0 \mathbf{g} \mathbf{g}^*$ is positive semidefinite of rank
strictly less than $n$. -/
theorem exists_pos_posSemidef_rank_lt_of_posDef {n : ℕ} {S : Matrix (Fin n) (Fin n) ℂ}
    (hS : S.PosDef) {g : Fin n → ℂ} (hg : g ≠ 0) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧
      (S - (ρ₀ : ℂ) • Matrix.vecMulVec g (star g)).PosSemidef ∧
      (S - (ρ₀ : ℂ) • Matrix.vecMulVec g (star g)).rank < n :=
  ⟨((star g ⬝ᵥ (S⁻¹ *ᵥ g)).re)⁻¹, pos_and_posSemidef_and_rank_lt_of_posDef hS hg⟩

end UnitaryAndPisarenko

/-! ### 4. Complex Block-PSD Generalized Schur Factorization -/

section BlockPSDSchur

/-- For any rectangular complex matrices $W \in \mathbb{C}^{m \times q}$ and
$\Psi \in \mathbb{C}^{n \times q}$, the $2 \times 2$ partitioned Gram matrix
$\begin{bmatrix} W W^{\mathrm{H}} & (\Psi W^{\mathrm{H}})^{\mathrm{H}} \\
\Psi W^{\mathrm{H}} & \Psi \Psi^{\mathrm{H}} \end{bmatrix}$ is positive semidefinite. -/
theorem posSemidef_fromBlocks_mul_conjTranspose {m n q : Type*} [Finite m] [Finite n] [Fintype q]
    (W : Matrix m q ℂ) (Ψ : Matrix n q ℂ) :
    (Matrix.fromBlocks (W * Wᴴ) (Ψ * Wᴴ)ᴴ (Ψ * Wᴴ) (Ψ * Ψᴴ)).PosSemidef := by
  have hgram :
      Matrix.fromRows W Ψ * (Matrix.fromRows W Ψ)ᴴ =
        Matrix.fromBlocks (W * Wᴴ) (Ψ * Wᴴ)ᴴ (Ψ * Wᴴ) (Ψ * Ψᴴ) := by
    rw [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromRows_mul_fromCols,
      conjTranspose_mul, conjTranspose_conjTranspose]
  rw [← hgram]
  exact posSemidef_self_mul_conjTranspose (Matrix.fromRows W Ψ)

/-- Generalized Schur factorization for a block positive-semidefinite matrix with lower-right Gram
block $\Psi \Psi^{\mathrm{H}}$: if
$\begin{bmatrix} Z & S^{\mathrm{H}} \\ S & \Psi \Psi^{\mathrm{H}} \end{bmatrix} \ge 0$, then
$W := S^{\mathrm{H}} (\Psi^+)^{\mathrm{H}}$ satisfies $\Psi W^{\mathrm{H}} = S$,
$Z - W W^{\mathrm{H}} \ge 0$, and $\mathrm{Re}(\mathrm{tr}(W W^{\mathrm{H}})) \le
\mathrm{Re}(\mathrm{tr}(Z))$. -/
theorem exists_factor_and_posSemidef_sub_of_posSemidef_fromBlocks {m n q : Type*}
    [Fintype m] [Fintype n] [Fintype q] {Z : Matrix m m ℂ} {S : Matrix n m ℂ}
    (Ψ : Matrix n q ℂ) (hM : (Matrix.fromBlocks Z Sᴴ S (Ψ * Ψᴴ)).PosSemidef) :
    let W : Matrix m q ℂ := Sᴴ * (Ψ.pinv)ᴴ
    Ψ * Wᴴ = S ∧ (Z - W * Wᴴ).PosSemidef ∧ (W * Wᴴ).trace.re ≤ Z.trace.re := by
  classical
  dsimp only
  let W : Matrix m q ℂ := Sᴴ * (Ψ.pinv)ᴴ
  let P : Matrix n n ℂ := (Ψ.pinv)ᴴ * Ψ.pinv
  have hP_herm : P.IsHermitian := isHermitian_conjTranspose_mul_self Ψ.pinv
  have hΨP : (Ψ * Ψᴴ) * P = Ψ * Ψ.pinv := by
    have h4 : Ψᴴ * (Ψ.pinv)ᴴ = Ψ.pinv * Ψ := by
      simpa only [conjTranspose_mul] using (isHermitian_pinv_mul Ψ).eq
    calc (Ψ * Ψᴴ) * ((Ψ.pinv)ᴴ * Ψ.pinv)
        = Ψ * (Ψᴴ * (Ψ.pinv)ᴴ) * Ψ.pinv := by simp only [Matrix.mul_assoc]
      _ = (Ψ * Ψ.pinv * Ψ) * Ψ.pinv := by rw [h4]; simp only [Matrix.mul_assoc]
      _ = Ψ * Ψ.pinv := by rw [mul_pinv_mul_self Ψ]
  have hAPA : (Ψ * Ψᴴ) * P * (Ψ * Ψᴴ) = Ψ * Ψᴴ := by
    rw [hΨP, ← Matrix.mul_assoc, mul_pinv_mul_self Ψ]
  have hswap : (Matrix.fromBlocks (Ψ * Ψᴴ) S Sᴴ Z).PosSemidef := by
    have hs := hM.submatrix (Equiv.sumComm n m)
    rwa [Equiv.sumComm_apply, fromBlocks_submatrix_sum_swap_sum_swap] at hs
  have hAPS : (Ψ * Ψᴴ) * P * S = S :=
    hswap.mul_eq_of_mul_eq hP_herm hAPA
  have hWh : Wᴴ = Ψ.pinv * S := by
    simp [W, conjTranspose_mul]
  have hfac : Ψ * Wᴴ = S := by
    rw [hWh, ← Matrix.mul_assoc, ← hΨP]
    exact hAPS
  have hWW : W * Wᴴ = Sᴴ * P * S := by
    dsimp [W, P]
    rw [hWh]
    simp only [Matrix.mul_assoc]
  let K : Matrix (m ⊕ n) m ℂ := Matrix.fromRows (1 : Matrix m m ℂ) (-(P * S))
  have hK_psd : (Kᴴ * Matrix.fromBlocks Z Sᴴ S (Ψ * Ψᴴ) * K).PosSemidef :=
    hM.conjTranspose_mul_mul_same K
  have hK_eq : Kᴴ * Matrix.fromBlocks Z Sᴴ S (Ψ * Ψᴴ) * K = Z - W * Wᴴ := by
    have hKh : Kᴴ = Matrix.fromCols (1 : Matrix m m ℂ) (-(Sᴴ * P)) := by
      dsimp [K]
      rw [conjTranspose_fromRows_eq_fromCols_conjTranspose, conjTranspose_one, conjTranspose_neg,
        conjTranspose_mul, hP_herm.eq]
    rw [hKh]
    dsimp [K]
    rw [fromCols_mul_fromBlocks, fromCols_mul_fromRows]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_neg, Matrix.add_mul, Matrix.neg_mul]
    have h1 : Sᴴ * (P * S) = Sᴴ * P * S := (Matrix.mul_assoc _ _ _).symm
    have hcancel : Sᴴ * P * (Ψ * Ψᴴ) * (P * S) = Sᴴ * P * S := by
      calc Sᴴ * P * (Ψ * Ψᴴ) * (P * S)
          = Sᴴ * P * ((Ψ * Ψᴴ) * P * S) := by simp only [Matrix.mul_assoc]
        _ = Sᴴ * P * S := by rw [hAPS]
    rw [h1, hcancel, hWW]
    abel
  have hdiff_psd : (Z - W * Wᴴ).PosSemidef := hK_eq ▸ hK_psd
  have htr_nonneg : 0 ≤ (Z - W * Wᴴ).trace.re :=
    (Complex.nonneg_iff.mp hdiff_psd.trace_nonneg).1
  rw [trace_sub, Complex.sub_re, sub_nonneg] at htr_nonneg
  exact ⟨hfac, hdiff_psd, htr_nonneg⟩

/-- Existential form of the generalized Schur factorization for a block positive-semidefinite
matrix $\begin{bmatrix} Z & S^{\mathrm{H}} \\ S & \Psi \Psi^{\mathrm{H}} \end{bmatrix} \ge 0$. -/
theorem exists_mul_conjTranspose_eq_and_posSemidef_sub_of_posSemidef_fromBlocks {m n q : Type*}
    [Fintype m] [Finite n] [Fintype q] {Z : Matrix m m ℂ} {S : Matrix n m ℂ}
    (Ψ : Matrix n q ℂ) (hM : (Matrix.fromBlocks Z Sᴴ S (Ψ * Ψᴴ)).PosSemidef) :
    ∃ W : Matrix m q ℂ,
      Ψ * Wᴴ = S ∧ (Z - W * Wᴴ).PosSemidef ∧ (W * Wᴴ).trace.re ≤ Z.trace.re := by
  have : Fintype n := Fintype.ofFinite n
  exact ⟨Sᴴ * (Ψ.pinv)ᴴ, exists_factor_and_posSemidef_sub_of_posSemidef_fromBlocks Ψ hM⟩

end BlockPSDSchur

end Papers.arxiv_2601_18279
