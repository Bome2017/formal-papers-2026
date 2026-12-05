module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kiran Adhikari, "Certified Fidelity
   Susceptibility from Classical Shadows", arXiv:2608.24732, https://arxiv.org/abs/2608.24732.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2608_24732.Defs
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Krylov Subspace Reconstruction of Fidelity Susceptibility

This module formalizes Section 3 (Theorems 1 and 2, explicit low-order formulas, and finite
termination) of Kiran Adhikari, *Certified Fidelity Susceptibility from Classical Shadows*
(`arXiv:2608.24732`).

## Main definitions

* `krylovVec`: the Krylov generator `|vᵢ⟩ = K^{i+1} |φ⟩`.
* `krylovSubspace`: the order-`n` Krylov subspace `V_n = span {K|φ⟩, ..., K^n|φ⟩}` (Eq. (10)).
* `krylovProj`: the orthogonal projector `P_n` onto `V_n`.
* `chiFApprox`: the order-`n` variational approximation `χ_F^{(n)} = ‖P_n |y⟩‖²` (Eq. (14)).
* `hankelMatrix`, `momentVec`: the shifted Hankel Gram matrix `(Γ_n)_{ij} = M_{i+j+2}` and
  moment vector `(m_n)_i = M_i` (Eq. (19)).

## Main results

* `isLeast_norm_sub_sq_krylovSubspace`: best-approximation characterization of `P_n |y⟩` (Eq. (13)).
* `chiF_sub_chiFApprox_eq_norm_sq`, `chiFApprox_succ_sub_eq_norm_sq`,
  `chiFApprox_monotone_hierarchy`: Theorem 1 (`thm:krylov-lower-bound`, Eqs. (15)–(16)), proving
  `χ_F - χ_F^{(n)} = ‖(I - P_n)|y⟩‖² ≥ 0` and `0 ≤ χ_F^{(1)} ≤ χ_F^{(2)} ≤ ⋯ ≤ χ_F`.
* `chiFApprox_eq_moment_quadForm`: Theorem 2 (`thm:moment-krylov`, Eq. (20)), proving
  `χ_F^{(n)} = m_nᵀ Γ_n⁻¹ m_n` whenever `Γ_n` is nonsingular.
* `chiFApprox_one_eq`, `chiFApprox_two_eq`: explicit order-1 and order-2 moment formulas.
* `chiFApprox_eq_chiF_of_card_activeEnergies`, `chiFApprox_one_eq_chiF_of_condNum_eq_one`:
  exact termination at the number of distinct active excitation energies (and `χ_F^{(1)} = χ_F`
  when `κ_φ = 1`).
-/

public section

namespace Papers.arxiv_2608_24732

open Matrix
open scoped InnerProductSpace BigOperators

section Hankel

/-- The `n × n` shifted Hankel Gram matrix `(Γ_n)_{ij} = M_{i + j + 2}` (Eq. (19)). -/
def hankelMatrix (M : ℕ → ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => M (i.val + j.val + 2)

/-- The length-`n` response moment vector `(m_n)_i = M_i` (Eq. (19)). -/
def momentVec (M : ℕ → ℝ) (n : ℕ) : Fin n → ℝ :=
  fun i => M i.val

/-- Entry formula for `hankelMatrix`. -/
@[simp] theorem hankelMatrix_apply (M : ℕ → ℝ) (n : ℕ) (i j : Fin n) :
    hankelMatrix M n i j = M (i.val + j.val + 2) := by rfl

/-- Entry formula for `momentVec`. -/
@[simp] theorem momentVec_apply (M : ℕ → ℝ) (n : ℕ) (i : Fin n) :
    momentVec M n i = M i.val := by rfl

/-- Any Hankel matrix `hankelMatrix M n` is real symmetric (Hermitian). -/
theorem isHermitian_hankelMatrix (M : ℕ → ℝ) (n : ℕ) : (hankelMatrix M n).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, star_trivial, hankelMatrix_apply, add_comm i.val j.val]

end Hankel

section Krylov

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The `i`-th Krylov vector `|vᵢ⟩ = K^{i+1} |φ⟩`. -/
noncomputable def krylovVec {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (j₀ : ι)
    (H_I : Matrix ι ι ℂ) (i : ℕ) : EuclideanSpace ℂ ι :=
  toEuclideanCLM (𝕜 := ℂ) ((shiftedHamiltonian H (groundEnergy hH j₀)) ^ (i + 1))
    (responseVec H_I (groundState hH j₀))

/-- The order-`n` Krylov subspace `V_n = span {K|φ⟩, K²|φ⟩, ..., K^n|φ⟩}` (Eq. (10)). -/
noncomputable def krylovSubspace {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (j₀ : ι)
    (H_I : Matrix ι ι ℂ) (n : ℕ) : Submodule ℂ (EuclideanSpace ℂ ι) :=
  Submodule.span ℂ (Set.range fun i : Fin n => krylovVec hH j₀ H_I i.val)

/-- The orthogonal projector `P_n` onto the order-`n` Krylov subspace `V_n`. -/
noncomputable def krylovProj {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (j₀ : ι)
    (H_I : Matrix ι ι ℂ) (n : ℕ) : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
  (krylovSubspace hH j₀ H_I n).starProjection

/-- The order-`n` variational Krylov approximation `χ_F^{(n)} = ‖P_n |y⟩‖²` (Eq. (14)). -/
noncomputable def chiFApprox {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (j₀ : ι)
    (H_I : Matrix ι ι ℂ) (n : ℕ) : ℝ :=
  ‖krylovProj hH j₀ H_I n (invResponseVec hH j₀ H_I)‖ ^ 2

/-- Every Krylov generator `|vᵢ⟩` for `i < n` belongs to `V_n`. -/
theorem krylovVec_mem_krylovSubspace {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (j₀ : ι)
    (H_I : Matrix ι ι ℂ) {i n : ℕ} (hi : i < n) :
    krylovVec hH j₀ H_I i ∈ krylovSubspace hH j₀ H_I n :=
  Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩

/-- Every element of `V_n` is a linear combination of the `n` Krylov generators
`|v_0⟩, ..., |v_{n-1}⟩`. -/
theorem mem_krylovSubspace_iff_exists_fun {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (j₀ : ι)
    (H_I : Matrix ι ι ℂ) {n : ℕ} {v : EuclideanSpace ℂ ι} :
    v ∈ krylovSubspace hH j₀ H_I n ↔
      ∃ c : Fin n → ℂ, ∑ k : Fin n, c k • krylovVec hH j₀ H_I k.val = v := by
  unfold krylovSubspace
  exact Submodule.mem_span_range_iff_exists_fun ℂ

/-- Every Krylov generator `|vᵢ⟩ = K^{i+1}|φ⟩` is orthogonal to the ground state `|Ψ₀⟩`. -/
@[simp] theorem inner_groundState_krylovVec {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (j₀ : ι)
    (H_I : Matrix ι ι ℂ) (i : ℕ) :
    ⟪groundState hH j₀, krylovVec hH j₀ H_I i⟫_ℂ = 0 := by
  unfold krylovVec
  have hK := inner_toEuclideanCLM_hermitian (isHermitian_shiftedHamiltonian hH (groundEnergy hH j₀))
  rw [pow_succ', toEuclideanCLM_mul, ← hK, groundState_eq_eigenvectorBasis,
    toEuclideanCLM_shiftedHamiltonian_eigenvectorBasis, groundEnergy_eq_eigenvalues,
    sub_self, Complex.ofReal_zero, zero_smul, inner_zero_left]

/-- Eigenbasis inner product of a Krylov generator:
`⟨Ψⱼ|vᵢ⟩ = (Eⱼ - E₀)^{i+1} ⟨Ψⱼ|H_I|Ψ₀⟩` for `j ≠ j₀`. -/
theorem inner_eigenvectorBasis_krylovVec {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (j₀ : ι)
    (H_I : Matrix ι ι ℂ) {j : ι} (hj : j ≠ j₀) (i : ℕ) :
    ⟪hH.eigenvectorBasis j, krylovVec hH j₀ H_I i⟫_ℂ =
      (((hH.eigenvalues j - groundEnergy hH j₀) ^ (i + 1) : ℝ) : ℂ) *
        ⟪hH.eigenvectorBasis j, toEuclideanCLM (𝕜 := ℂ) H_I (groundState hH j₀)⟫_ℂ := by
  unfold krylovVec
  have hpowH : ((shiftedHamiltonian H (groundEnergy hH j₀)) ^ (i + 1)).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_pow, (isHermitian_shiftedHamiltonian hH _).eq]
  rw [← inner_toEuclideanCLM_hermitian hpowH,
    toEuclideanCLM_shiftedHamiltonian_pow_eigenvectorBasis, inner_smul_left,
    Complex.conj_ofReal, inner_eigenvectorBasis_responseVec hH j₀ H_I hj]

/-- `V_m ⊆ V_n` whenever `m ≤ n`. -/
theorem krylovSubspace_mono {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (j₀ : ι)
    (H_I : Matrix ι ι ℂ) : Monotone (krylovSubspace hH j₀ H_I) := by
  intro m n hmn
  unfold krylovSubspace
  refine Submodule.span_mono ?_
  rintro v ⟨⟨i, hi⟩, rfl⟩
  exact ⟨⟨i, lt_of_lt_of_le hi hmn⟩, rfl⟩

/-- `P_n |y⟩` belongs to `V_n`. -/
theorem krylovProj_mem {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (j₀ : ι)
    (H_I : Matrix ι ι ℂ) (n : ℕ) (v : EuclideanSpace ℂ ι) :
    krylovProj hH j₀ H_I n v ∈ krylovSubspace hH j₀ H_I n :=
  Submodule.starProjection_apply_mem _ v

/-- `v - P_n v` is orthogonal to `V_n`. -/
theorem sub_krylovProj_mem_orthogonal {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (j₀ : ι)
    (H_I : Matrix ι ι ℂ) (n : ℕ) (v : EuclideanSpace ℂ ι) :
    v - krylovProj hH j₀ H_I n v ∈ (krylovSubspace hH j₀ H_I n)ᗮ :=
  Submodule.sub_starProjection_mem_orthogonal v

/-- Best-approximation characterization of `P_n |y⟩` (Eq. (13)):
`‖|y⟩ - P_n |y⟩‖² = min_{x ∈ V_n} ‖|y⟩ - x‖²`. -/
theorem isLeast_norm_sub_sq_krylovSubspace {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (j₀ : ι)
    (H_I : Matrix ι ι ℂ) (n : ℕ) :
    IsLeast ((fun x => ‖invResponseVec hH j₀ H_I - x‖ ^ 2) ''
        (krylovSubspace hH j₀ H_I n : Set (EuclideanSpace ℂ ι)))
      (‖invResponseVec hH j₀ H_I - krylovProj hH j₀ H_I n (invResponseVec hH j₀ H_I)‖ ^ 2) := by
  refine ⟨⟨krylovProj hH j₀ H_I n (invResponseVec hH j₀ H_I),
      krylovProj_mem hH j₀ H_I n _, rfl⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  let y := invResponseVec hH j₀ H_I
  let p := krylovProj hH j₀ H_I n y
  have hmem : p - x ∈ krylovSubspace hH j₀ H_I n :=
    Submodule.sub_mem _ (krylovProj_mem hH j₀ H_I n y) hx
  have horth : ⟪y - p, p - x⟫_ℂ = 0 := by
    rw [← inner_conj_symm]
    have h := (Submodule.mem_orthogonal (krylovSubspace hH j₀ H_I n) (y - p)).mp
      (sub_krylovProj_mem_orthogonal hH j₀ H_I n y) (p - x) hmem
    simp only [h, map_zero]
  have hsplit : y - x = (y - p) + (p - x) := by abel
  have hpyth : ‖y - x‖ ^ 2 = ‖y - p‖ ^ 2 + ‖p - x‖ ^ 2 := by
    rw [hsplit, norm_add_sq (𝕜 := ℂ), horth, map_zero]
    ring
  linarith [sq_nonneg ‖p - x‖]

/-- **Theorem 1 (Part 1, `thm:krylov-lower-bound`, Eq. (15))**:
the truncation error satisfies `χ_F - χ_F^{(n)} = ‖(I - P_n)|y⟩‖² ≥ 0`. -/
theorem chiF_sub_chiFApprox_eq_norm_sq {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (j₀ : ι)
    (H_I : Matrix ι ι ℂ) (n : ℕ) :
    fidelitySusceptibility hH j₀ H_I - chiFApprox hH j₀ H_I n =
      ‖invResponseVec hH j₀ H_I - krylovProj hH j₀ H_I n (invResponseVec hH j₀ H_I)‖ ^ 2 := by
  rw [fidelitySusceptibility_eq_norm_sq_invResponseVec]
  unfold chiFApprox
  let y := invResponseVec hH j₀ H_I
  let p := krylovProj hH j₀ H_I n y
  have horth : ⟪p, y - p⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal _ (y - p)).mp (sub_krylovProj_mem_orthogonal hH j₀ H_I n y)
      p (krylovProj_mem hH j₀ H_I n y)
  have hsplit : y = p + (y - p) := by abel
  have hpyth : ‖y‖ ^ 2 = ‖p‖ ^ 2 + ‖y - p‖ ^ 2 := by
    conv_lhs => rw [hsplit]
    rw [norm_add_sq (𝕜 := ℂ), horth, map_zero]
    ring
  linarith

/-- Every Krylov approximation is a lower bound: `χ_F^{(n)} ≤ χ_F`. -/
theorem chiFApprox_le_chiF {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (j₀ : ι)
    (H_I : Matrix ι ι ℂ) (n : ℕ) :
    chiFApprox hH j₀ H_I n ≤ fidelitySusceptibility hH j₀ H_I := by
  have h := chiF_sub_chiFApprox_eq_norm_sq hH j₀ H_I n
  linarith [sq_nonneg ‖invResponseVec hH j₀ H_I -
    krylovProj hH j₀ H_I n (invResponseVec hH j₀ H_I)‖]

/-- Step increment identity (Eq. (17)):
`χ_F^{(n+1)} - χ_F^{(n)} = ‖(P_{n+1} - P_n)|y⟩‖²`. -/
theorem chiFApprox_succ_sub_eq_norm_sq {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (j₀ : ι)
    (H_I : Matrix ι ι ℂ) (n : ℕ) :
    chiFApprox hH j₀ H_I (n + 1) - chiFApprox hH j₀ H_I n =
      ‖krylovProj hH j₀ H_I (n + 1) (invResponseVec hH j₀ H_I) -
        krylovProj hH j₀ H_I n (invResponseVec hH j₀ H_I)‖ ^ 2 := by
  unfold chiFApprox
  let y := invResponseVec hH j₀ H_I
  let p₁ := krylovProj hH j₀ H_I (n + 1) y
  let p₀ := krylovProj hH j₀ H_I n y
  have hsub : krylovSubspace hH j₀ H_I n ≤ krylovSubspace hH j₀ H_I (n + 1) :=
    krylovSubspace_mono hH j₀ H_I (Nat.le_succ n)
  have horth_y : ⟪p₀, y - p₀⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal _ (y - p₀)).mp (sub_krylovProj_mem_orthogonal hH j₀ H_I n y)
      p₀ (krylovProj_mem hH j₀ H_I n y)
  have horth_p1 : ⟪p₀, y - p₁⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal _ (y - p₁)).mp (sub_krylovProj_mem_orthogonal hH j₀ H_I (n + 1) y)
      p₀ (hsub (krylovProj_mem hH j₀ H_I n y))
  have horth : ⟪p₀, p₁ - p₀⟫_ℂ = 0 := by
    have hdiff : p₁ - p₀ = (y - p₀) - (y - p₁) := by abel
    rw [hdiff, inner_sub_right, horth_y, horth_p1, sub_self]
  have hsplit : p₁ = p₀ + (p₁ - p₀) := by abel
  have hpyth : ‖p₁‖ ^ 2 = ‖p₀‖ ^ 2 + ‖p₁ - p₀‖ ^ 2 := by
    conv_lhs => rw [hsplit]
    rw [norm_add_sq (𝕜 := ℂ), horth, map_zero]
    ring
  linarith

/-- Monotonicity of the Krylov approximations `n ↦ χ_F^{(n)}`. -/
theorem chiFApprox_mono {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (j₀ : ι)
    (H_I : Matrix ι ι ℂ) : Monotone (chiFApprox hH j₀ H_I) := by
  refine monotone_nat_of_le_succ fun n => ?_
  have h := chiFApprox_succ_sub_eq_norm_sq hH j₀ H_I n
  linarith [sq_nonneg ‖krylovProj hH j₀ H_I (n + 1) (invResponseVec hH j₀ H_I) -
    krylovProj hH j₀ H_I n (invResponseVec hH j₀ H_I)‖]

/-- **Theorem 1 (Part 2, `thm:krylov-lower-bound`, Eq. (16))**:
the Krylov approximations form a monotone lower-bound hierarchy
`0 ≤ χ_F^{(m)} ≤ χ_F^{(n)} ≤ χ_F` for all `m ≤ n`. -/
theorem chiFApprox_monotone_hierarchy {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (j₀ : ι)
    (H_I : Matrix ι ι ℂ) {m n : ℕ} (hmn : m ≤ n) :
    0 ≤ chiFApprox hH j₀ H_I m ∧
      chiFApprox hH j₀ H_I m ≤ chiFApprox hH j₀ H_I n ∧
      chiFApprox hH j₀ H_I n ≤ fidelitySusceptibility hH j₀ H_I :=
  ⟨sq_nonneg _, chiFApprox_mono hH j₀ H_I hmn, chiFApprox_le_chiF hH j₀ H_I n⟩

/-! ### Gram matrix, moment vector, and Theorem 2 -/

/-- Gram matrix identity: `⟨vᵢ | vⱼ⟩ = M_{i + j + 2}` (Eq. (19)). -/
theorem inner_krylovVec_krylovVec {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (j₀ : ι)
    (H_I : Matrix ι ι ℂ) (i j : ℕ) :
    ⟪krylovVec hH j₀ H_I i, krylovVec hH j₀ H_I j⟫_ℂ =
      (responseMoment hH j₀ H_I (i + j + 2) : ℂ) := by
  unfold krylovVec
  have hpowH : ((shiftedHamiltonian H (groundEnergy hH j₀)) ^ (i + 1)).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_pow, (isHermitian_shiftedHamiltonian hH _).eq]
  rw [inner_toEuclideanCLM_hermitian hpowH, ← toEuclideanCLM_mul, ← pow_add,
    show i + 1 + (j + 1) = i + j + 2 by omega,
    inner_responseVec_shiftedHamiltonian_pow, responseMoment_eq_spectral_sum]

/-- Moment projection identity: `⟨vᵢ | y⟩ = M_i` (Eq. (22)). -/
theorem inner_krylovVec_invResponseVec {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (j₀ : ι)
    (H_I : Matrix ι ι ℂ) (hgap : ∀ j ≠ j₀, groundEnergy hH j₀ < hH.eigenvalues j) (i : ℕ) :
    ⟪krylovVec hH j₀ H_I i, invResponseVec hH j₀ H_I⟫_ℂ =
      (responseMoment hH j₀ H_I i : ℂ) := by
  unfold krylovVec
  have hpowH : ((shiftedHamiltonian H (groundEnergy hH j₀)) ^ (i + 1)).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_pow, (isHermitian_shiftedHamiltonian hH _).eq]
  rw [inner_toEuclideanCLM_hermitian hpowH, pow_succ, toEuclideanCLM_mul,
    toEuclideanCLM_shiftedHamiltonian_invResponseVec hH j₀ H_I hgap,
    inner_responseVec_shiftedHamiltonian_pow, responseMoment_eq_spectral_sum]

/-- The shifted Hankel Gram matrix `Γ_n` of response moments is positive semidefinite. -/
theorem posSemidef_hankelMatrix {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (j₀ : ι)
    (H_I : Matrix ι ι ℂ) (n : ℕ) :
    (hankelMatrix (responseMoment hH j₀ H_I) n).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_hankelMatrix _ n, fun x => ?_⟩
  let u : EuclideanSpace ℂ ι :=
    ∑ i : Fin n, (x i : ℂ) • krylovVec hH j₀ H_I i.val
  have hnorm : (‖u‖ ^ 2 : ℝ) = star x ⬝ᵥ hankelMatrix (responseMoment hH j₀ H_I) n *ᵥ x := by
    have hinner : ((‖u‖ ^ 2 : ℝ) : ℂ) = ⟪u, u⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow]
    have hexp : ⟪u, u⟫_ℂ =
        ((star x ⬝ᵥ hankelMatrix (responseMoment hH j₀ H_I) n *ᵥ x : ℝ) : ℂ) := by
      simp only [u, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
        inner_krylovVec_krylovVec, Complex.conj_ofReal,
        dotProduct, Matrix.mulVec, star_trivial, hankelMatrix_apply]
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [add_comm j.val i.val]
      ring
    have hre := congrArg Complex.re (hinner.trans hexp)
    simpa only [Complex.ofReal_re] using hre
  rw [← hnorm]
  exact sq_nonneg _

/-- **Theorem 2 (`thm:moment-krylov`, Eq. (20))**:
if the Hankel Gram matrix `Γ_n` is nonsingular, then
`χ_F^{(n)} = m_nᵀ Γ_n⁻¹ m_n`, so `χ_F^{(n)}` is completely determined by `M_0, ..., M_{2n}`. -/
theorem chiFApprox_eq_moment_quadForm {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (j₀ : ι)
    (H_I : Matrix ι ι ℂ) (hgap : ∀ j ≠ j₀, groundEnergy hH j₀ < hH.eigenvalues j) {n : ℕ}
    (hdet : IsUnit (hankelMatrix (responseMoment hH j₀ H_I) n).det) :
    chiFApprox hH j₀ H_I n =
      momentVec (responseMoment hH j₀ H_I) n ⬝ᵥ
        (hankelMatrix (responseMoment hH j₀ H_I) n)⁻¹ *ᵥ
          momentVec (responseMoment hH j₀ H_I) n := by
  let M := responseMoment hH j₀ H_I
  let Γ := hankelMatrix M n
  let m := momentVec M n
  let c : Fin n → ℝ := Γ⁻¹ *ᵥ m
  have hΓc : Γ *ᵥ c = m := by
    simp only [c, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Γ hdet, Matrix.one_mulVec]
  let u : EuclideanSpace ℂ ι := ∑ j : Fin n, (c j : ℂ) • krylovVec hH j₀ H_I j.val
  have hu_mem : u ∈ krylovSubspace hH j₀ H_I n :=
    Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (krylovVec_mem_krylovSubspace hH j₀ H_I j.isLt)
  have horth : invResponseVec hH j₀ H_I - u ∈ (krylovSubspace hH j₀ H_I n)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    change w ∈ Submodule.span ℂ (Set.range fun i : Fin n => krylovVec hH j₀ H_I i.val) at hw
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨i, rfl⟩
      rw [inner_sub_right, inner_krylovVec_invResponseVec hH j₀ H_I hgap i.val]
      have hinner_u : ⟪krylovVec hH j₀ H_I i.val, u⟫_ℂ = (m i : ℂ) := by
        simp only [u, inner_sum, inner_smul_right, inner_krylovVec_krylovVec]
        have hci : (Γ *ᵥ c) i = m i := congrFun hΓc i
        rw [← hci]
        simp only [Matrix.mulVec, dotProduct, Γ, hankelMatrix_apply]
        push_cast
        refine Finset.sum_congr rfl fun j _ => mul_comm _ _
      rw [hinner_u]
      exact sub_self _
    · exact inner_zero_left _
    · intro x y _ _ hx hy
      rw [inner_add_left, hx, hy, add_zero]
    · intro a x _ hx
      rw [inner_smul_left, hx, mul_zero]
  have hproj : krylovProj hH j₀ H_I n (invResponseVec hH j₀ H_I) = u := by
    let p := krylovProj hH j₀ H_I n (invResponseVec hH j₀ H_I)
    have hmem_diff : p - u ∈ krylovSubspace hH j₀ H_I n :=
      Submodule.sub_mem _ (krylovProj_mem hH j₀ H_I n _) hu_mem
    have horth_diff : p - u ∈ (krylovSubspace hH j₀ H_I n)ᗮ := by
      have heq : p - u = (invResponseVec hH j₀ H_I - u) - (invResponseVec hH j₀ H_I - p) := by
        abel
      rw [heq]
      exact Submodule.sub_mem _ horth (sub_krylovProj_mem_orthogonal hH j₀ H_I n _)
    have h0 : ⟪p - u, p - u⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal _ _).mp horth_diff (p - u) hmem_diff
    exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)
  unfold chiFApprox
  rw [hproj]
  have hnorm : (‖u‖ ^ 2 : ℝ) = m ⬝ᵥ c := by
    have hinner : ((‖u‖ ^ 2 : ℝ) : ℂ) = ⟪u, u⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow]
    have hexp : ⟪u, u⟫_ℂ = ((c ⬝ᵥ (Γ *ᵥ c) : ℝ) : ℂ) := by
      simp only [u, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
        inner_krylovVec_krylovVec, Complex.conj_ofReal,
        dotProduct, Matrix.mulVec, Γ, hankelMatrix_apply]
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [add_comm j.val i.val]
      change (c i : ℂ) * ((c j : ℂ) * (M (i.val + j.val + 2) : ℂ)) =
        (c i : ℂ) * ((M (i.val + j.val + 2) : ℂ) * (c j : ℂ))
      ring
    have hre := congrArg Complex.re (hinner.trans hexp)
    rw [hΓc, dotProduct_comm] at hre
    simpa only [Complex.ofReal_re] using hre
  exact hnorm

/-! ### Explicit order-1 and order-2 moment formulas (Eq. (25)) -/

/-- Explicit order-1 Krylov formula: `χ_F^{(1)} = M_0² / M_2` whenever `M_2 ≠ 0`. -/
theorem chiFApprox_one_eq {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (j₀ : ι)
    (H_I : Matrix ι ι ℂ) (hgap : ∀ j ≠ j₀, groundEnergy hH j₀ < hH.eigenvalues j)
    (hM2 : responseMoment hH j₀ H_I 2 ≠ 0) :
    chiFApprox hH j₀ H_I 1 =
      (responseMoment hH j₀ H_I 0) ^ 2 / responseMoment hH j₀ H_I 2 := by
  let M := responseMoment hH j₀ H_I
  have hdet_eq : (hankelMatrix M 1).det = M 2 := by
    simp only [Matrix.det_fin_one, hankelMatrix_apply, Fin.val_zero, zero_add]
  have hdet : IsUnit (hankelMatrix M 1).det := by
    rw [hdet_eq]
    exact isUnit_iff_ne_zero.mpr hM2
  rw [chiFApprox_eq_moment_quadForm hH j₀ H_I hgap hdet]
  have hinv : (hankelMatrix M 1)⁻¹ 0 0 = (M 2)⁻¹ := by
    have h1 := congrFun (congrFun (Matrix.mul_nonsing_inv (hankelMatrix M 1) hdet) 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_one, hankelMatrix_apply, Fin.val_zero, zero_add,
      Matrix.one_apply_eq] at h1
    exact eq_inv_of_mul_eq_one_right h1
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, momentVec_apply, Fin.val_zero]
  change M 0 * ((hankelMatrix M 1)⁻¹ 0 0 * M 0) = M 0 ^ 2 / M 2
  rw [hinv]
  field_simp

/-- Explicit order-2 Krylov formula:
`χ_F^{(2)} = (M_0² M_4 - 2 M_0 M_1 M_3 + M_1² M_2) / (M_2 M_4 - M_3²)`
whenever `M_2 M_4 - M_3² ≠ 0`. -/
theorem chiFApprox_two_eq {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (j₀ : ι)
    (H_I : Matrix ι ι ℂ) (hgap : ∀ j ≠ j₀, groundEnergy hH j₀ < hH.eigenvalues j)
    (hdet2 : responseMoment hH j₀ H_I 2 * responseMoment hH j₀ H_I 4 -
      (responseMoment hH j₀ H_I 3) ^ 2 ≠ 0) :
    chiFApprox hH j₀ H_I 2 =
      ((responseMoment hH j₀ H_I 0) ^ 2 * responseMoment hH j₀ H_I 4 -
        2 * responseMoment hH j₀ H_I 0 * responseMoment hH j₀ H_I 1 *
          responseMoment hH j₀ H_I 3 +
        (responseMoment hH j₀ H_I 1) ^ 2 * responseMoment hH j₀ H_I 2) /
      (responseMoment hH j₀ H_I 2 * responseMoment hH j₀ H_I 4 -
        (responseMoment hH j₀ H_I 3) ^ 2) := by
  let M := responseMoment hH j₀ H_I
  have hdet_eq : (hankelMatrix M 2).det = M 2 * M 4 - M 3 ^ 2 := by
    rw [Matrix.det_fin_two]
    simp only [hankelMatrix_apply, Fin.val_zero, Fin.val_one]
    ring
  have hdet : IsUnit (hankelMatrix M 2).det := by
    rw [hdet_eq]
    exact isUnit_iff_ne_zero.mpr hdet2
  rw [chiFApprox_eq_moment_quadForm hH j₀ H_I hgap hdet]
  let d := M 2 * M 4 - M 3 ^ 2
  have hd : d ≠ 0 := hdet2
  let B : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j =>
      if i = 0 ∧ j = 0 then M 4 / d
      else if i = 1 ∧ j = 1 then M 2 / d
      else -(M 3) / d
  have hinv : (hankelMatrix M 2)⁻¹ = B := by
    have hmul : hankelMatrix M 2 * B = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [Matrix.mul_apply, Fin.sum_univ_two, hankelMatrix_apply, B, Matrix.of_apply,
          Fin.val_zero, Fin.val_one, Matrix.one_apply, Fin.isValue, and_true,
          ↓reduceIte, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero, and_false] <;>
        field_simp [hd] <;>
        dsimp only [d] <;>
        ring
    exact Matrix.inv_eq_right_inv hmul
  rw [hinv]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, momentVec_apply, B, Matrix.of_apply,
    Fin.val_zero, Fin.val_one, Fin.isValue, and_true, ↓reduceIte,
    zero_ne_one, one_ne_zero, and_false]
  change M 0 * (M 4 / d * M 0 + -M 3 / d * M 1) + M 1 * (-M 3 / d * M 0 + M 2 / d * M 1) =
    (M 0 ^ 2 * M 4 - 2 * M 0 * M 1 * M 3 + M 1 ^ 2 * M 2) / d
  field_simp [hd]
  ring

/-! ### Finite termination and single-energy degeneracy (`κ_φ = 1`) -/

/-- Exact finite termination: if the active response probes at most `r` distinct excitation
energies, then `χ_F^{(r)} = χ_F`. -/
theorem chiFApprox_eq_chiF_of_card_activeEnergies {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (j₀ : ι) (H_I : Matrix ι ι ℂ)
    (hgap : ∀ j ≠ j₀, groundEnergy hH j₀ < hH.eigenvalues j) {r : ℕ}
    (hcard : ((activeExcited hH j₀ H_I).image
      (fun j => hH.eigenvalues j - groundEnergy hH j₀)).card ≤ r) :
    chiFApprox hH j₀ H_I r = fidelitySusceptibility hH j₀ H_I := by
  classical
  let S : Finset ℝ :=
    (activeExcited hH j₀ H_I).image (fun j => hH.eigenvalues j - groundEnergy hH j₀)
  let p : Polynomial ℝ := Lagrange.interpolate S id (fun e => e⁻¹ ^ 2)
  have hdeg : p.natDegree < r ∨ S = ∅ := by
    by_cases hS : S = ∅
    · exact Or.inr hS
    · left
      have hpos : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
      have hlt : p.natDegree < S.card := by
        have hle := Lagrange.degree_interpolate_lt (r := fun e => e⁻¹ ^ 2)
          (s := S) (v := id) (Set.injOn_id _)
        by_cases hp0 : p = 0
        · simp only [hp0, Polynomial.natDegree_zero]
          exact hpos
        · exact (Polynomial.natDegree_lt_iff_degree_lt hp0).mpr hle
      exact lt_of_lt_of_le hlt hcard
  have hy_mem : invResponseVec hH j₀ H_I ∈ krylovSubspace hH j₀ H_I r := by
    rcases hdeg with hdeg_lt | hSempty
    · let v : EuclideanSpace ℂ ι :=
        ∑ k : Fin r, (p.coeff k.val : ℂ) • krylovVec hH j₀ H_I k.val
      have hv_mem : v ∈ krylovSubspace hH j₀ H_I r :=
        Submodule.sum_mem _ fun k _ =>
          Submodule.smul_mem _ _ (krylovVec_mem_krylovSubspace hH j₀ H_I k.isLt)
      have hv_eq : v = invResponseVec hH j₀ H_I := by
        apply hH.eigenvectorBasis.repr.injective
        ext j
        rw [hH.eigenvectorBasis.repr_apply_apply, hH.eigenvectorBasis.repr_apply_apply]
        by_cases hj0 : j = j₀
        · subst hj0
          rw [← groundState_eq_eigenvectorBasis, inner_groundState_invResponseVec]
          simp only [v, inner_sum, inner_smul_right]
          refine Finset.sum_eq_zero fun k _ => ?_
          unfold krylovVec
          rw [responseVec_eq_sum hH j H_I, map_sum, inner_sum]
          have hz : ∑ i ∈ Finset.univ.erase j,
              ⟪groundState hH j,
                (toEuclideanCLM (𝕜 := ℂ) ((shiftedHamiltonian H (groundEnergy hH j)) ^ (k.val + 1)))
                  (⟪hH.eigenvectorBasis i,
                    toEuclideanCLM (𝕜 := ℂ) H_I (groundState hH j)⟫_ℂ •
                    hH.eigenvectorBasis i)⟫_ℂ = 0 := by
            refine Finset.sum_eq_zero fun i hi => ?_
            rw [map_smul, toEuclideanCLM_shiftedHamiltonian_pow_eigenvectorBasis, smul_smul,
              inner_smul_right, groundState_eq_eigenvectorBasis,
              hH.eigenvectorBasis.orthonormal.2 (Finset.mem_erase.mp hi).1.symm, mul_zero]
          rw [hz, mul_zero]
        · rw [inner_eigenvectorBasis_invResponseVec hH j₀ H_I hj0]
          by_cases hcoeff :
              ⟪hH.eigenvectorBasis j, toEuclideanCLM (𝕜 := ℂ) H_I (groundState hH j₀)⟫_ℂ = 0
          · rw [hcoeff, mul_zero]
            simp only [v, inner_sum, inner_smul_right]
            refine Finset.sum_eq_zero fun k _ => ?_
            unfold krylovVec
            rw [responseVec_eq_sum hH j₀ H_I, map_sum, inner_sum, Finset.sum_eq_single j]
            · rw [hcoeff, zero_smul, map_zero, inner_zero_right, mul_zero]
            · intro i _ hij
              rw [map_smul, toEuclideanCLM_shiftedHamiltonian_pow_eigenvectorBasis, smul_smul,
                inner_smul_right, hH.eigenvectorBasis.orthonormal.2 hij.symm, mul_zero]
            · intro hnot
              exact absurd (Finset.mem_erase.mpr ⟨hj0, Finset.mem_univ j⟩) hnot
          · have hjact : j ∈ activeExcited hH j₀ H_I :=
              (mem_activeExcited_iff hH j₀ H_I).mpr ⟨hj0, hcoeff⟩
            let e : ℝ := hH.eigenvalues j - groundEnergy hH j₀
            have he_mem : e ∈ S := Finset.mem_image.mpr ⟨j, hjact, rfl⟩
            have he_ne : e ≠ 0 := sub_ne_zero.mpr (hgap j hj0).ne'
            have hp_eval : p.eval e = e⁻¹ ^ 2 :=
              Lagrange.eval_interpolate_at_node (r := fun x => x⁻¹ ^ 2)
                (s := S) (v := id) (Set.injOn_id _) he_mem
            have hvj : ⟪hH.eigenvectorBasis j, v⟫_ℂ =
                ((p.eval e * e : ℝ) : ℂ) *
                  ⟪hH.eigenvectorBasis j, toEuclideanCLM (𝕜 := ℂ) H_I (groundState hH j₀)⟫_ℂ := by
              simp only [v, inner_sum, inner_smul_right]
              have hterm : ∀ k : Fin r,
                  ⟪hH.eigenvectorBasis j, krylovVec hH j₀ H_I k.val⟫_ℂ =
                    ((e ^ (k.val + 1) : ℝ) : ℂ) *
                      ⟪hH.eigenvectorBasis j,
                        toEuclideanCLM (𝕜 := ℂ) H_I (groundState hH j₀)⟫_ℂ := by
                intro k
                unfold krylovVec
                rw [responseVec_eq_sum hH j₀ H_I, map_sum, inner_sum, Finset.sum_eq_single j]
                · rw [map_smul, toEuclideanCLM_shiftedHamiltonian_pow_eigenvectorBasis, smul_smul,
                    inner_smul_right,
                    orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal j j]
                  simp only [↓reduceIte, mul_one, e]
                  ring
                · intro i _ hij
                  rw [map_smul, toEuclideanCLM_shiftedHamiltonian_pow_eigenvectorBasis, smul_smul,
                    inner_smul_right, hH.eigenvectorBasis.orthonormal.2 hij.symm, mul_zero]
                · intro hnot
                  exact absurd (Finset.mem_erase.mpr ⟨hj0, Finset.mem_univ j⟩) hnot
              simp_rw [hterm]
              have hpe : p.eval e = ∑ k : Fin r, p.coeff k.val * e ^ k.val := by
                rw [Polynomial.eval_eq_sum_range' hdeg_lt,
                  ← Fin.sum_univ_eq_sum_range (fun k => p.coeff k * e ^ k)]
              rw [hpe, Finset.sum_mul, Complex.ofReal_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [pow_succ, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul]
              ring
            rw [hvj, hp_eval]
            congr 1
            have hsimp : e⁻¹ ^ 2 * e = e⁻¹ := by field_simp [he_ne]
            rw [hsimp]
      exact hv_eq ▸ hv_mem
    · have hy0 : invResponseVec hH j₀ H_I = 0 := by
        rw [invResponseVec_eq_sum]
        refine Finset.sum_eq_zero fun j hj => ?_
        have hcoeff : ⟪hH.eigenvectorBasis j,
            toEuclideanCLM (𝕜 := ℂ) H_I (groundState hH j₀)⟫_ℂ = 0 := by
          by_contra hne
          have hjact : j ∈ activeExcited hH j₀ H_I :=
            (mem_activeExcited_iff hH j₀ H_I).mpr ⟨(Finset.mem_erase.mp hj).1, hne⟩
          have hmem : hH.eigenvalues j - groundEnergy hH j₀ ∈ S :=
            Finset.mem_image.mpr ⟨j, hjact, rfl⟩
          rw [hSempty] at hmem
          exact Finset.notMem_empty _ hmem
        rw [hcoeff, mul_zero, zero_smul]
      rw [hy0]
      exact Submodule.zero_mem _
  have hfix : krylovProj hH j₀ H_I r (invResponseVec hH j₀ H_I) = invResponseVec hH j₀ H_I :=
    Submodule.starProjection_eq_self_iff.mpr hy_mem
  have herr := chiF_sub_chiFApprox_eq_norm_sq hH j₀ H_I r
  rw [hfix, sub_self, norm_zero, sq, mul_zero] at herr
  linarith

/-- Single-energy degenerate case (Section 3.1 / Appendix B):
when `κ_φ = 1`, the order-1 Krylov approximation is already exact (`χ_F^{(1)} = χ_F`). -/
theorem chiFApprox_one_eq_chiF_of_condNum_eq_one {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (j₀ : ι) (H_I : Matrix ι ι ℂ)
    (hgap : ∀ j ≠ j₀, groundEnergy hH j₀ < hH.eigenvalues j)
    (hact : (activeExcited hH j₀ H_I).Nonempty)
    (hκ : responseCondNum hH j₀ H_I hact = 1) :
    chiFApprox hH j₀ H_I 1 = fidelitySusceptibility hH j₀ H_I := by
  classical
  have hmin_pos : 0 < responseMinGap hH j₀ H_I hact := responseMinGap_pos hH j₀ H_I hgap hact
  have hminmax : responseMaxGap hH j₀ H_I hact = responseMinGap hH j₀ H_I hact := by
    rw [responseCondNum_eq_div, div_eq_one_iff_eq hmin_pos.ne'] at hκ
    exact hκ
  have hsub : (activeExcited hH j₀ H_I).image
      (fun j => hH.eigenvalues j - groundEnergy hH j₀) ⊆ {responseMinGap hH j₀ H_I hact} := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨j, hj, rfl⟩
    have hmem := excitation_mem_Icc_responseGap hH j₀ H_I hact hj
    rw [Finset.mem_singleton]
    linarith [hmem.1, hmem.2]
  have hcard : ((activeExcited hH j₀ H_I).image
      (fun j => hH.eigenvalues j - groundEnergy hH j₀)).card ≤ 1 :=
    (Finset.card_le_card hsub).trans (by simp only [Finset.card_singleton, le_refl])
  exact chiFApprox_eq_chiF_of_card_activeEnergies hH j₀ H_I hgap hcard

end Krylov

end Papers.arxiv_2608_24732
