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

public import CslibFrontier.Foundations.Quantum.DensityMatrix.FidelityTraceDistance
public import Papers.arxiv_2608_24732.Krylov
import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import TauCeti.Analysis.Matrix.EntrywiseOpNorm

/-!
# Certified Fidelity-Susceptibility Lower Bound and Imperfect State Preparation

This module formalizes the moment normalization, Theorem 5 (`thm:certified-shadow-bound`,
deterministic perturbation proof in Appendix C), Algorithm 1 (`alg:shadow-fidelity`), and
imperfect ground-state preparation (Section 4.3) of Kiran Adhikari, *Certified Fidelity
Susceptibility from Classical Shadows* (`arXiv:2608.24732`).

## Main definitions

* `normalizedK`, `normalizedObservable`, `normalizedMoment`: the scale-normalized operator
  `K̃ = K / Ω`, observables `Õ_k = B K̃^k B`, and moments `M̃_k = Tr(ρ₀ Õ_k) = Ω⁻ᵏ M_k`.
* `minEigenvalue`: the smallest eigenvalue `λ_min(A)` of a nonempty real symmetric matrix `A`.
* `estMinEigenvalue`, `estCoeffVec`, `estChiF`, `coeffNormUpper`, `linearPenalty`,
  `quadraticPenalty`, `certifiedBound`: the shadow-data-dependent quantities
  `γ̂_n, ĉ_n, χ̂̃_F^{(n)}, c̄_n, L_n, R_n, B(n)` of Theorem 5 (Eqs. (25)–(31)).
* `admissibleOrders`, `bestCertifiedBound`: the admissible order set `A = {n | γ̂_n > n η}`
  and optimal certified lower bound `B★ = max_{n ∈ A} B(n)` (Eq. (32), Algorithm 1).

## Main results

* `normalizedMoment_eq_trace`, `norm_normalizedObservable_le`:
  `M̃_k = Re Tr(ρ₀ Õ_k)` and `‖Õ_k‖_∞ ≤ ‖B‖_∞²` for `Ω ≥ ‖K‖_∞`.
* `weyl_minEigenvalue_pos`: Weyl perturbation admissibility `λ_min(Γ̃_n) ≥ γ̂_n - n η > 0`.
* `certified_shadow_bound_deterministic`: Theorem 5 (`thm:certified-shadow-bound`, Eq. (27))
  under uniform additive moment accuracy `|M̂̃_k - M̃_k| ≤ η` (`0 ≤ k ≤ 2n`) and `γ̂_n > n η`.
* `bestCertifiedBound_le_chiF`: Algorithm 1 soundness `χ_F ≥ B★`.
* `abs_trace_sub_mul_le_traceDistance`, `imperfect_groundState_moment_bias`,
  `certified_shadow_bound_imperfect_state`: Section 4.3 trace-distance perturbation bound
  `|Tr((ρ_p - ρ₀) Õ_k)| ≤ 2 ε_p ‖B‖_∞²` and certified bound with `η_tot = η + 2 ε_p ‖B‖_∞²`.
-/

public section

namespace Papers.arxiv_2608_24732

open Matrix
open scoped InnerProductSpace BigOperators Matrix.Norms.L2Operator ComplexOrder

section Normalized

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The scale-normalized shifted Hamiltonian `K̃ = Ω⁻¹ K` (Eq. (21)). -/
noncomputable def normalizedK (H : Matrix ι ι ℂ) (E₀ Ω : ℝ) : Matrix ι ι ℂ :=
  ((Ω⁻¹ : ℝ) : ℂ) • shiftedHamiltonian H E₀

/-- The `k`-th scale-normalized response observable `Õ_k = B K̃^k B` (Eq. (21)). -/
noncomputable def normalizedObservable (H : Matrix ι ι ℂ) (E₀ Ω : ℝ) (H_I : Matrix ι ι ℂ)
    (ψ₀ : EuclideanSpace ℂ ι) (k : ℕ) : Matrix ι ι ℂ :=
  connectedPerturbation H_I ψ₀ * (normalizedK H E₀ Ω) ^ k * connectedPerturbation H_I ψ₀

/-- The `k`-th scale-normalized response moment `M̃_k = Ω⁻ᵏ M_k` (Eq. (21)). -/
noncomputable def normalizedMoment {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (j₀ : ι)
    (H_I : Matrix ι ι ℂ) (Ω : ℝ) (k : ℕ) : ℝ :=
  Ω⁻¹ ^ k * responseMoment hH j₀ H_I k

/-- `M̃_k = Ω⁻ᵏ M_k`. -/
theorem normalizedMoment_eq_mul {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (j₀ : ι)
    (H_I : Matrix ι ι ℂ) (Ω : ℝ) (k : ℕ) :
    normalizedMoment hH j₀ H_I Ω k = Ω⁻¹ ^ k * responseMoment hH j₀ H_I k := by rfl

/-- `Õ_k = Ω⁻ᵏ O_k`. -/
theorem normalizedObservable_eq_smul (H : Matrix ι ι ℂ) (E₀ Ω : ℝ) (H_I : Matrix ι ι ℂ)
    (ψ₀ : EuclideanSpace ℂ ι) (k : ℕ) :
    normalizedObservable H E₀ Ω H_I ψ₀ k =
      ((Ω⁻¹ ^ k : ℝ) : ℂ) • responseObservable H E₀ H_I ψ₀ k := by
  unfold normalizedObservable normalizedK
  rw [responseObservable_smul_shifted, Complex.ofReal_pow]

/-- `M̃_k = Re Tr(ρ₀ Õ_k)` (Eq. (21)). -/
theorem normalizedMoment_eq_trace {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (j₀ : ι)
    {H_I : Matrix ι ι ℂ} (hHI : H_I.IsHermitian) (Ω : ℝ) (k : ℕ) :
    normalizedMoment hH j₀ H_I Ω k =
      (groundDensity hH j₀ *
        normalizedObservable H (groundEnergy hH j₀) Ω H_I (groundState hH j₀) k).trace.re := by
  rw [normalizedObservable_eq_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    Complex.re_ofReal_mul, ← responseMoment_eq_trace hH j₀ hHI k]
  rfl

/-- Uniform operator-norm bound `‖Õ_k‖_∞ ≤ ‖B‖_∞²` independently of `k` whenever
`0 < Ω` and `‖K‖_∞ ≤ Ω` (Section 4). -/
theorem norm_normalizedObservable_le (H : Matrix ι ι ℂ) (E₀ Ω : ℝ) (H_I : Matrix ι ι ℂ)
    (ψ₀ : EuclideanSpace ℂ ι) (hΩ : 0 < Ω)
    (hK : ‖shiftedHamiltonian H E₀‖ ≤ Ω) (k : ℕ) :
    ‖normalizedObservable H E₀ Ω H_I ψ₀ k‖ ≤ ‖connectedPerturbation H_I ψ₀‖ ^ 2 := by
  unfold normalizedObservable normalizedK
  have hKnorm : ‖((Ω⁻¹ : ℝ) : ℂ) • shiftedHamiltonian H E₀‖ ≤ 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hΩ.le)]
    calc Ω⁻¹ * ‖shiftedHamiltonian H E₀‖ ≤ Ω⁻¹ * Ω :=
          mul_le_mul_of_nonneg_left hK (inv_nonneg.mpr hΩ.le)
      _ = 1 := inv_mul_cancel₀ hΩ.ne'
  have hpow : ‖(((Ω⁻¹ : ℝ) : ℂ) • shiftedHamiltonian H E₀) ^ k‖ ≤ 1 := by
    cases k with
    | zero =>
      rw [pow_zero, ← Matrix.l2_opNorm_toEuclideanCLM (𝕜 := ℂ), map_one]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
        simp only [one_apply_eq_self, one_mul, le_refl]
    | succ k =>
      calc ‖(((Ω⁻¹ : ℝ) : ℂ) • shiftedHamiltonian H E₀) ^ (k + 1)‖
          ≤ ‖((Ω⁻¹ : ℝ) : ℂ) • shiftedHamiltonian H E₀‖ ^ (k + 1) := norm_pow_le' _ (by omega)
        _ ≤ 1 ^ (k + 1) := pow_le_pow_left₀ (norm_nonneg _) hKnorm (k + 1)
        _ = 1 := one_pow _
  calc ‖connectedPerturbation H_I ψ₀ *
          (((Ω⁻¹ : ℝ) : ℂ) • shiftedHamiltonian H E₀) ^ k *
          connectedPerturbation H_I ψ₀‖
      ≤ ‖connectedPerturbation H_I ψ₀ *
          (((Ω⁻¹ : ℝ) : ℂ) • shiftedHamiltonian H E₀) ^ k‖ *
          ‖connectedPerturbation H_I ψ₀‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖connectedPerturbation H_I ψ₀‖ *
          ‖(((Ω⁻¹ : ℝ) : ℂ) • shiftedHamiltonian H E₀) ^ k‖) *
          ‖connectedPerturbation H_I ψ₀‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ (‖connectedPerturbation H_I ψ₀‖ * 1) * ‖connectedPerturbation H_I ψ₀‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpow (norm_nonneg _)) (norm_nonneg _)
    _ = ‖connectedPerturbation H_I ψ₀‖ ^ 2 := by ring

/-- Scaling identity between normalized and unnormalized Krylov moment quadratic forms:
`m̃_nᵀ Γ̃_n⁻¹ m̃_n = Ω² χ_F^{(n)}`, hence `Ω⁻² (m̃_nᵀ Γ̃_n⁻¹ m̃_n) = χ_F^{(n)} ≤ χ_F` (Eq. (22)). -/
theorem normalized_moment_quadForm_eq {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (j₀ : ι)
    (H_I : Matrix ι ι ℂ) (hgap : ∀ j ≠ j₀, groundEnergy hH j₀ < hH.eigenvalues j)
    {Ω : ℝ} (hΩ : 0 < Ω) {n : ℕ}
    (hdet : IsUnit (hankelMatrix (normalizedMoment hH j₀ H_I Ω) n).det) :
    Ω⁻¹ ^ 2 *
        (momentVec (normalizedMoment hH j₀ H_I Ω) n ⬝ᵥ
          (hankelMatrix (normalizedMoment hH j₀ H_I Ω) n)⁻¹ *ᵥ
            momentVec (normalizedMoment hH j₀ H_I Ω) n) =
      chiFApprox hH j₀ H_I n := by
  let M := responseMoment hH j₀ H_I
  let Mtilde := normalizedMoment hH j₀ H_I Ω
  let Γ := hankelMatrix M n
  let Γtilde := hankelMatrix Mtilde n
  let m := momentVec M n
  let mtilde := momentVec Mtilde n
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun i => Ω⁻¹ ^ i.val
  let Dinv : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun i => Ω ^ i.val
  have hDDinv : D * Dinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one with i
    rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero i.val hΩ.ne')]
  have hDinvD : Dinv * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one with i
    rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero i.val hΩ.ne')]
  have hΓtilde_eq : Γtilde = (Ω⁻¹ ^ 2) • (D * Γ * D) := by
    ext i j
    simp only [Γtilde, Γ, D, Mtilde, M, hankelMatrix_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_diagonal, Matrix.diagonal_mul, normalizedMoment_eq_mul]
    rw [pow_add, pow_add]
    ring
  have hmtilde_eq : mtilde = D *ᵥ m := by
    ext i
    simp only [mtilde, m, D, Mtilde, M, momentVec_apply, Matrix.mulVec_diagonal,
      normalizedMoment_eq_mul]
  have hdet_D : IsUnit D.det := by
    rw [Matrix.det_diagonal]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ =>
      pow_ne_zero i.val (inv_ne_zero hΩ.ne'))
  have hdet_Γ : IsUnit Γ.det := by
    have hmul := hdet
    change IsUnit Γtilde.det at hmul
    rw [hΓtilde_eq, Matrix.det_smul, Matrix.det_mul, Matrix.det_mul, isUnit_iff_ne_zero] at hmul
    rw [isUnit_iff_ne_zero]
    intro h0
    apply hmul
    simp only [h0, mul_zero, zero_mul]
  have hΓtilde_inv : Γtilde⁻¹ = (Ω ^ 2) • (Dinv * Γ⁻¹ * Dinv) := by
    apply Matrix.inv_eq_right_inv
    rw [hΓtilde_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      show Ω⁻¹ ^ 2 * Ω ^ 2 = 1 by rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hΩ.ne')],
      one_smul]
    calc D * Γ * D * (Dinv * Γ⁻¹ * Dinv)
        = D * Γ * (D * Dinv) * Γ⁻¹ * Dinv := by simp only [Matrix.mul_assoc]
      _ = D * (Γ * Γ⁻¹) * Dinv := by rw [hDDinv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = D * Dinv := by rw [Matrix.mul_nonsing_inv Γ hdet_Γ, Matrix.mul_one]
      _ = 1 := hDDinv
  rw [chiFApprox_eq_moment_quadForm hH j₀ H_I hgap hdet_Γ]
  change Ω⁻¹ ^ 2 * (mtilde ⬝ᵥ Γtilde⁻¹ *ᵥ mtilde) = m ⬝ᵥ Γ⁻¹ *ᵥ m
  rw [hmtilde_eq, hΓtilde_inv, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    ← mul_assoc, show Ω⁻¹ ^ 2 * Ω ^ 2 = 1 by rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hΩ.ne')],
    one_mul]
  have hDinvDm : (Dinv * Γ⁻¹ * Dinv) *ᵥ (D *ᵥ m) = Dinv *ᵥ (Γ⁻¹ *ᵥ m) := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hDinvD, Matrix.mul_one,
      ← Matrix.mulVec_mulVec]
  rw [hDinvDm]
  simp only [Matrix.mulVec_diagonal, dotProduct, D, Dinv]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hcancel : Ω⁻¹ ^ i.val * Ω ^ i.val = 1 := by
    rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero i.val hΩ.ne')]
  calc Ω⁻¹ ^ i.val * m i * (Ω ^ i.val * (Γ⁻¹ *ᵥ m) i)
      = m i * (Ω⁻¹ ^ i.val * Ω ^ i.val) * (Γ⁻¹ *ᵥ m) i := by ring
    _ = m i * (Γ⁻¹ *ᵥ m) i := by rw [hcancel, mul_one]

end Normalized

section CertifiedShadowBound

/-- Minimum eigenvalue `λ_min(A)` of a nonempty `n × n` real symmetric matrix `A`. -/
noncomputable def minEigenvalue {n : ℕ} (hn : 1 ≤ n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) : ℝ :=
  Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ hA.eigenvalues

/-- Every eigenvalue of `A` is at least `minEigenvalue hn hA`. -/
theorem minEigenvalue_le_eigenvalues {n : ℕ} (hn : 1 ≤ n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (i : Fin n) :
    minEigenvalue hn hA ≤ hA.eigenvalues i :=
  Finset.inf'_le hA.eigenvalues (Finset.mem_univ i)

/-- Rayleigh-quotient lower bound: `λ_min(A) ‖x‖² ≤ xᵀ A x`. -/
theorem minEigenvalue_mul_norm_sq_le_quadForm {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (x : EuclideanSpace ℝ (Fin n)) :
    minEigenvalue hn hA * ‖x‖ ^ 2 ≤ x.ofLp ⬝ᵥ A *ᵥ x.ofLp := by
  have hinner : x.ofLp ⬝ᵥ A *ᵥ x.ofLp = ⟪x, toEuclideanCLM (𝕜 := ℝ) A x⟫_ℝ :=
    (Matrix.inner_toEuclideanCLM A x x).symm
  rw [hinner]
  have hexp : ⟪x, toEuclideanCLM (𝕜 := ℝ) A x⟫_ℝ =
      ∑ i : Fin n, hA.eigenvalues i * ⟪hA.eigenvectorBasis i, x⟫_ℝ ^ 2 := by
    have hx := (hA.eigenvectorBasis.sum_repr' x).symm
    conv_lhs => rw [hx]
    rw [map_sum, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum, Finset.sum_eq_single i]
    · have hAe : toEuclideanCLM (𝕜 := ℝ) A (hA.eigenvectorBasis i) =
          hA.eigenvalues i • hA.eigenvectorBasis i := by
        ext k
        rw [Matrix.ofLp_toEuclideanCLM, PiLp.smul_apply, smul_eq_mul]
        exact congrFun (hA.mulVec_eigenvectorBasis i) k
      rw [map_smul, hAe, smul_smul, inner_smul_left, inner_smul_right,
        orthonormal_iff_ite.mp hA.eigenvectorBasis.orthonormal i i]
      simp only [↓reduceIte, mul_one, starRingEnd_apply, star_trivial]
      ring
    · intro j _ hji
      have hAe : toEuclideanCLM (𝕜 := ℝ) A (hA.eigenvectorBasis j) =
          hA.eigenvalues j • hA.eigenvectorBasis j := by
        ext k
        rw [Matrix.ofLp_toEuclideanCLM, PiLp.smul_apply, smul_eq_mul]
        exact congrFun (hA.mulVec_eigenvectorBasis j) k
      rw [map_smul, hAe, smul_smul, inner_smul_left, inner_smul_right,
        hA.eigenvectorBasis.orthonormal.2 hji.symm, mul_zero, mul_zero]
    · intro hnot
      exact absurd (Finset.mem_univ i) hnot
  have hnorm : ‖x‖ ^ 2 = ∑ i : Fin n, ⟪hA.eigenvectorBasis i, x⟫_ℝ ^ 2 := by
    have h := hA.eigenvectorBasis.sum_sq_norm_inner_right x
    simpa only [Real.norm_eq_abs, sq_abs] using h.symm
  rw [hexp, hnorm, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  exact mul_le_mul_of_nonneg_right (minEigenvalue_le_eigenvalues hn hA i) (sq_nonneg _)

/-- A symmetric matrix with `λ_min(A) > 0` is positive definite. -/
theorem posDef_of_minEigenvalue_pos {n : ℕ} (hn : 1 ≤ n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hpos : 0 < minEigenvalue hn hA) : A.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hA, fun v hv => ?_⟩
  let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
  have hxne : x ≠ 0 := by
    intro h0
    apply hv
    ext i
    have := congrArg (fun u : EuclideanSpace ℝ (Fin n) => u.ofLp i) h0
    exact this
  have hnpos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hxne)
  have hray := minEigenvalue_mul_norm_sq_le_quadForm hn hA x
  simpa only [star_trivial] using lt_of_lt_of_le (mul_pos hpos hnpos) hray

/-- A symmetric matrix with `λ_min(A) > 0` has unit determinant (is invertible). -/
theorem isUnit_det_of_minEigenvalue_pos {n : ℕ} (hn : 1 ≤ n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hpos : 0 < minEigenvalue hn hA) : IsUnit A.det := by
  rw [hA.det_eq_prod_eigenvalues, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using
      (lt_of_lt_of_le hpos (minEigenvalue_le_eigenvalues hn hA i)).ne'

/-- Inverse norm and quadratic-form bounds from `λ_min(A) > 0`:
`‖A⁻¹ r‖₂ ≤ ‖r‖₂ / λ_min(A)` and `rᵀ A⁻¹ r ≤ ‖r‖₂² / λ_min(A)`. -/
theorem inv_norm_and_quadForm_le {n : ℕ} (hn : 1 ≤ n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hpos : 0 < minEigenvalue hn hA) (r : EuclideanSpace ℝ (Fin n)) :
    ‖WithLp.toLp 2 (A⁻¹ *ᵥ r.ofLp)‖ ≤ ‖r‖ / minEigenvalue hn hA ∧
      r.ofLp ⬝ᵥ A⁻¹ *ᵥ r.ofLp ≤ ‖r‖ ^ 2 / minEigenvalue hn hA := by
  have hdet : IsUnit A.det := isUnit_det_of_minEigenvalue_pos hn hA hpos
  let y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (A⁻¹ *ᵥ r.ofLp)
  have hAy : A *ᵥ y.ofLp = r.ofLp := by
    change A *ᵥ (A⁻¹ *ᵥ r.ofLp) = r.ofLp
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdet, Matrix.one_mulVec]
  have hray := minEigenvalue_mul_norm_sq_le_quadForm hn hA y
  rw [hAy] at hray
  have hcs : y.ofLp ⬝ᵥ r.ofLp ≤ ‖y‖ * ‖r‖ := by
    have hinner : y.ofLp ⬝ᵥ r.ofLp = ⟪y, r⟫_ℝ := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, dotProduct, conj_trivial]
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hinner]
    exact real_inner_le_norm y r
  have hynorm : ‖y‖ ≤ ‖r‖ / minEigenvalue hn hA := by
    by_cases hy0 : ‖y‖ = 0
    · rw [hy0]
      exact div_nonneg (norm_nonneg r) hpos.le
    · have hypos : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg y) (Ne.symm hy0)
      rw [le_div_iff₀ hpos]
      have h1 : ‖y‖ * minEigenvalue hn hA * ‖y‖ ≤ ‖r‖ * ‖y‖ := by
        nlinarith [hray, hcs]
      exact le_of_mul_le_mul_right h1 hypos
  have hquad : r.ofLp ⬝ᵥ A⁻¹ *ᵥ r.ofLp ≤ ‖r‖ ^ 2 / minEigenvalue hn hA := by
    have hcomm : r.ofLp ⬝ᵥ A⁻¹ *ᵥ r.ofLp = y.ofLp ⬝ᵥ r.ofLp := dotProduct_comm _ _
    rw [hcomm]
    calc y.ofLp ⬝ᵥ r.ofLp ≤ ‖y‖ * ‖r‖ := hcs
      _ ≤ (‖r‖ / minEigenvalue hn hA) * ‖r‖ := mul_le_mul_of_nonneg_right hynorm (norm_nonneg r)
      _ = ‖r‖ ^ 2 / minEigenvalue hn hA := by ring
  exact ⟨hynorm, hquad⟩

/-- Minimum eigenvalue `γ̂_n = λ_min(Γ̂̃_n)` of the estimated Hankel matrix (Theorem 5). -/
noncomputable def estMinEigenvalue (Mhat : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) : ℝ :=
  minEigenvalue hn (isHermitian_hankelMatrix Mhat n)

/-- Estimated Krylov coefficient vector `ĉ_n = Γ̂̃_n⁻¹ m̂̃_n` (Eq. (28)). -/
noncomputable def estCoeffVec (Mhat : ℕ → ℝ) (n : ℕ) : Fin n → ℝ :=
  (hankelMatrix Mhat n)⁻¹ *ᵥ momentVec Mhat n

/-- Plug-in normalized fidelity susceptibility estimate
`χ̂̃_F^{(n)} = m̂̃_nᵀ Γ̂̃_n⁻¹ m̂̃_n` (Eq. (26)). -/
noncomputable def estChiF (Mhat : ℕ → ℝ) (n : ℕ) : ℝ :=
  momentVec Mhat n ⬝ᵥ estCoeffVec Mhat n

/-- Data-dependent upper bound `c̄_n = (‖ĉ_n‖₂ + √n η / γ̂_n) / (1 - n η / γ̂_n)` (Eq. (29)). -/
noncomputable def coeffNormUpper (Mhat : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) (η : ℝ) : ℝ :=
  (‖WithLp.toLp 2 (estCoeffVec Mhat n)‖ + Real.sqrt n * η / estMinEigenvalue Mhat hn) /
    (1 - (n : ℝ) * η / estMinEigenvalue Mhat hn)

/-- Linear finite-sample penalty `L_n = 2 √n c̄_n + n c̄_n²` (Eq. (30)). -/
noncomputable def linearPenalty (Mhat : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) (η : ℝ) : ℝ :=
  2 * Real.sqrt n * coeffNormUpper Mhat hn η + (n : ℝ) * coeffNormUpper Mhat hn η ^ 2

/-- Quadratic finite-sample penalty `R_n = (√n + n c̄_n)² / γ̂_n` (Eq. (31)). -/
noncomputable def quadraticPenalty (Mhat : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) (η : ℝ) : ℝ :=
  (Real.sqrt n + (n : ℝ) * coeffNormUpper Mhat hn η) ^ 2 / estMinEigenvalue Mhat hn

/-- Certified lower bound `B(n) = Ω⁻² [χ̂̃_F^{(n)} - L_n η - R_n η²]` (Eq. (27)). -/
noncomputable def certifiedBound (Mhat : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) (Ω η : ℝ) : ℝ :=
  Ω⁻¹ ^ 2 * (estChiF Mhat n - linearPenalty Mhat hn η * η - quadraticPenalty Mhat hn η * η ^ 2)

/-- The set of admissible Krylov orders `A = {n ∈ {1, ..., n_max} | γ̂_n > n η}`
(Eq. (32) and Algorithm 1). -/
noncomputable def admissibleOrders (Mhat : ℕ → ℝ) (n_max : ℕ) (η : ℝ) : Finset ℕ :=
  by
    classical
    exact (Finset.Icc 1 n_max).filter fun n =>
      if h : 1 ≤ n then (n : ℝ) * η < estMinEigenvalue Mhat h else False

/-- Membership characterization of `admissibleOrders`. -/
theorem mem_admissibleOrders_iff {Mhat : ℕ → ℝ} {n_max : ℕ} {η : ℝ} {n : ℕ} :
    n ∈ admissibleOrders Mhat n_max η ↔
      ∃ hn : 1 ≤ n, n ≤ n_max ∧ (n : ℝ) * η < estMinEigenvalue Mhat hn := by
  classical
  simp only [admissibleOrders, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, hcond⟩
    simp only [h1, ↓reduceDIte] at hcond
    exact ⟨h1, h2, hcond⟩
  · rintro ⟨h1, h2, hcond⟩
    exact ⟨⟨h1, h2⟩, by simp only [h1, ↓reduceDIte]; exact hcond⟩

/-- The tightest certified lower bound `B★ = max_{n ∈ A} B(n)` over admissible orders
(Eq. (32) and Algorithm 1). -/
noncomputable def bestCertifiedBound (Mhat : ℕ → ℝ) (n_max : ℕ) (Ω η : ℝ)
    (hA : (admissibleOrders Mhat n_max η).Nonempty) : ℝ :=
  (admissibleOrders Mhat n_max η).sup' hA fun n =>
    if h : 1 ≤ n then certifiedBound Mhat h Ω η else 0

/-- For every admissible order `n ∈ A`, `B(n) ≤ B★`. -/
theorem certifiedBound_le_bestCertifiedBound {Mhat : ℕ → ℝ} {n_max : ℕ} {Ω η : ℝ}
    (hA : (admissibleOrders Mhat n_max η).Nonempty) {n : ℕ} (hn : 1 ≤ n)
    (hmem : n ∈ admissibleOrders Mhat n_max η) :
    certifiedBound Mhat hn Ω η ≤ bestCertifiedBound Mhat n_max Ω η hA := by
  unfold bestCertifiedBound
  have hle := Finset.le_sup' (f := fun k => if h : 1 ≤ k then certifiedBound Mhat h Ω η else 0) hmem
  simpa only [hn, ↓reduceDIte] using hle

/-- At Krylov order `n = 1`, the `1 × 1` Hankel matrix `Γ̂̃_1 = (M̂̃_2)` has minimum eigenvalue
`γ̂_1 = M̂̃_2`. -/
theorem estMinEigenvalue_one (Mhat : ℕ → ℝ) :
    estMinEigenvalue Mhat (le_refl 1) = Mhat 2 := by
  have hsym := isHermitian_hankelMatrix Mhat 1
  have htr : (hankelMatrix Mhat 1).trace = ∑ i : Fin 1, hsym.eigenvalues i :=
    hsym.trace_eq_sum_eigenvalues
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_one, hankelMatrix_apply,
    Fin.val_zero, zero_add] at htr
  have hle : estMinEigenvalue Mhat (le_refl 1) = hsym.eigenvalues 0 := by
    apply le_antisymm
    · exact minEigenvalue_le_eigenvalues (le_refl 1) hsym 0
    · unfold estMinEigenvalue minEigenvalue
      exact Finset.le_inf' _ _ fun i _ => by rw [Subsingleton.elim i 0]
  linarith

/-- Explicit closed-form formula for the order-`1` certified lower bound `B(1)` whenever
`M̂̃_2 ≠ 0`. -/
theorem certifiedBound_one {Mhat : ℕ → ℝ} (hM2 : Mhat 2 ≠ 0) (Ω η : ℝ) :
    let cBar := (|Mhat 0 / Mhat 2| + η / Mhat 2) / (1 - η / Mhat 2)
    certifiedBound Mhat (le_refl 1) Ω η =
      Ω⁻¹ ^ 2 * (Mhat 0 ^ 2 / Mhat 2 - (2 * cBar + cBar ^ 2) * η -
        (1 + cBar) ^ 2 / Mhat 2 * η ^ 2) := by
  intro cBar
  have hΓinv : (hankelMatrix Mhat 1)⁻¹ = Matrix.of fun _ _ => (Mhat 2)⁻¹ := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i; fin_cases j
    simp only [Matrix.mul_apply, Fin.sum_univ_one, hankelMatrix_apply, Matrix.of_apply,
      Matrix.one_apply, ↓reduceIte, Fin.val_zero, zero_add, mul_inv_cancel₀ hM2]
  have hchat : estCoeffVec Mhat 1 = fun _ => Mhat 0 / Mhat 2 := by
    ext i; fin_cases i
    unfold estCoeffVec
    rw [hΓinv]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply, momentVec_apply,
      Fin.val_zero, div_eq_inv_mul]
  have hchihat : estChiF Mhat 1 = Mhat 0 ^ 2 / Mhat 2 := by
    unfold estChiF
    rw [hchat]
    simp only [dotProduct, Fin.sum_univ_one, momentVec_apply, Fin.val_zero]
    ring
  have hnorm_c : ‖WithLp.toLp 2 (estCoeffVec Mhat 1)‖ = |Mhat 0 / Mhat 2| := by
    rw [hchat, EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq (abs_nonneg _)]
  have hcBar_eq : coeffNormUpper Mhat (le_refl 1) η = cBar := by
    unfold coeffNormUpper
    rw [hnorm_c, estMinEigenvalue_one]
    simp only [Nat.cast_one, Real.sqrt_one, one_mul, cBar]
  unfold certifiedBound linearPenalty quadraticPenalty
  rw [hchihat, hcBar_eq, estMinEigenvalue_one]
  simp only [Nat.cast_one, Real.sqrt_one, one_mul, mul_one]

/-- Weyl admissibility lemma (Appendix C, Eq. (C6)):
if `|M̂̃_k - M̃_k| ≤ η` for `0 ≤ k ≤ 2n` and `γ̂_n > n η`, then
`λ_min(Γ̃_n) ≥ γ̂_n - n η > 0`, so both `Γ̂̃_n` and `Γ̃_n` are positive definite. -/
theorem weyl_minEigenvalue_pos {M Mhat : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n) {η : ℝ}
    (herr : ∀ k ≤ 2 * n, |Mhat k - M k| ≤ η)
    (hadm : (n : ℝ) * η < estMinEigenvalue Mhat hn) :
    estMinEigenvalue Mhat hn - (n : ℝ) * η ≤
        minEigenvalue hn (isHermitian_hankelMatrix M n) ∧
      0 < minEigenvalue hn (isHermitian_hankelMatrix M n) := by
  let Γhat := hankelMatrix Mhat n
  let Γ := hankelMatrix M n
  let hΓhat := isHermitian_hankelMatrix Mhat n
  let hΓ := isHermitian_hankelMatrix M n
  have hentry : ∀ i j : Fin n, ‖(Γhat - Γ) i j‖ ≤ η := by
    intro i j
    simp only [Γhat, Γ, Matrix.sub_apply, Real.norm_eq_abs, hankelMatrix_apply]
    exact herr (i.val + j.val + 2) (by omega)
  obtain ⟨i, _, hi⟩ :=
    Finset.exists_mem_eq_inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ hΓ.eigenvalues
  let v : EuclideanSpace ℝ (Fin n) := hΓ.eigenvectorBasis i
  have hv_norm : ‖v‖ = 1 := hΓ.eigenvectorBasis.orthonormal.1 i
  have hray := minEigenvalue_mul_norm_sq_le_quadForm hn hΓhat v
  rw [hv_norm, one_pow, mul_one] at hray
  have hΓv : v.ofLp ⬝ᵥ Γ *ᵥ v.ofLp = hΓ.eigenvalues i := by
    have hmul : Γ *ᵥ v.ofLp = hΓ.eigenvalues i • v.ofLp := hΓ.mulVec_eigenvectorBasis i
    rw [hmul, dotProduct_smul, smul_eq_mul]
    have hvv : v.ofLp ⬝ᵥ v.ofLp = 1 := by
      have hi1 : ⟪v, v⟫_ℝ = 1 := by
        rw [real_inner_self_eq_norm_sq, hv_norm, one_pow]
      simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct] using hi1
    rw [hvv, mul_one]
  have hdiff : v.ofLp ⬝ᵥ (Γhat - Γ) *ᵥ v.ofLp ≤ (n : ℝ) * η := by
    have hi_eq : v.ofLp ⬝ᵥ (Γhat - Γ) *ᵥ v.ofLp =
        ⟪v, WithLp.toLp 2 ((Γhat - Γ) *ᵥ v.ofLp)⟫_ℝ := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, dotProduct, conj_trivial]
      refine Finset.sum_congr rfl fun k _ => mul_comm _ _
    have hnorm_diff : ‖WithLp.toLp 2 ((Γhat - Γ) *ᵥ v.ofLp)‖ ≤ (n : ℝ) * η := by
      have h := Matrix.norm_toEuclideanLin_le_of_entry_le_square (A := Γhat - Γ) hentry v
      have heq : Matrix.toEuclideanLin (Γhat - Γ) v = WithLp.toLp 2 ((Γhat - Γ) *ᵥ v.ofLp) := rfl
      rw [heq, Fintype.card_fin, hv_norm, mul_one] at h
      exact h
    rw [hi_eq]
    calc ⟪v, WithLp.toLp 2 ((Γhat - Γ) *ᵥ v.ofLp)⟫_ℝ
        ≤ ‖v‖ * ‖WithLp.toLp 2 ((Γhat - Γ) *ᵥ v.ofLp)‖ := real_inner_le_norm _ _
      _ ≤ 1 * ((n : ℝ) * η) := by
          rw [hv_norm]; exact mul_le_mul_of_nonneg_left hnorm_diff zero_le_one
      _ = (n : ℝ) * η := one_mul _
  have hsplit : v.ofLp ⬝ᵥ Γhat *ᵥ v.ofLp =
      v.ofLp ⬝ᵥ Γ *ᵥ v.ofLp + v.ofLp ⬝ᵥ (Γhat - Γ) *ᵥ v.ofLp := by
    simp only [Matrix.sub_mulVec, dotProduct_sub]
    ring
  have hle : estMinEigenvalue Mhat hn - (n : ℝ) * η ≤ minEigenvalue hn hΓ := by
    have hmin_eq : minEigenvalue hn hΓ = hΓ.eigenvalues i := hi
    change minEigenvalue hn hΓhat - (n : ℝ) * η ≤ minEigenvalue hn hΓ
    linarith [hray, hsplit, hΓv, hdiff, hmin_eq]
  exact ⟨hle, lt_of_lt_of_le (sub_pos.mpr hadm) hle⟩

/-- **Theorem 5 (Deterministic form, `thm:certified-shadow-bound`, Eq. (27), Appendix C)**:
assuming uniform additive normalized-moment error `|M̂̃_k - M̃_k| ≤ η` for `0 ≤ k ≤ 2n`
and admissibility `γ̂_n > n η` (`n ≥ 1`), the exact fidelity susceptibility satisfies
`χ_F ≥ B(n) = Ω⁻² [χ̂̃_F^{(n)} - L_n η - R_n η²]`. -/
theorem certified_shadow_bound_deterministic {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (j₀ : ι) (H_I : Matrix ι ι ℂ)
    (hgap : ∀ j ≠ j₀, groundEnergy hH j₀ < hH.eigenvalues j)
    {Ω η : ℝ} (hΩ : 0 < Ω) {n : ℕ} (hn : 1 ≤ n) {Mhat : ℕ → ℝ}
    (herr : ∀ k ≤ 2 * n, |Mhat k - normalizedMoment hH j₀ H_I Ω k| ≤ η)
    (hadm : (n : ℝ) * η < estMinEigenvalue Mhat hn) :
    certifiedBound Mhat hn Ω η ≤ fidelitySusceptibility hH j₀ H_I := by
  have hη : 0 ≤ η := le_trans (abs_nonneg _) (herr 0 (Nat.zero_le _))
  have hγpos : 0 < estMinEigenvalue Mhat hn := lt_of_le_of_lt (by positivity) hadm
  let Mtilde := normalizedMoment hH j₀ H_I Ω
  let Γ := hankelMatrix Mtilde n
  let Γhat := hankelMatrix Mhat n
  let m := momentVec Mtilde n
  let mhat := momentVec Mhat n
  have hΓ_sym : Γ.IsHermitian := isHermitian_hankelMatrix Mtilde n
  have hΓhat_sym : Γhat.IsHermitian := isHermitian_hankelMatrix Mhat n
  -- Step 1: Positivity and invertibility of both Γhat and Γ (via Weyl's inequality)
  have hweyl := weyl_minEigenvalue_pos hn herr hadm
  have hdet_Γ : IsUnit Γ.det := isUnit_det_of_minEigenvalue_pos hn hΓ_sym hweyl.2
  have hdet_Γhat : IsUnit Γhat.det := isUnit_det_of_minEigenvalue_pos hn hΓhat_sym hγpos
  let c : Fin n → ℝ := Γ⁻¹ *ᵥ m
  let chat : Fin n → ℝ := estCoeffVec Mhat n
  have hΓc : Γ *ᵥ c = m := by
    simp only [c, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Γ hdet_Γ, Matrix.one_mulVec]
  have hΓhat_chat : Γhat *ᵥ chat = mhat := by
    change Γhat *ᵥ (Γhat⁻¹ *ᵥ mhat) = mhat
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Γhat hdet_Γhat, Matrix.one_mulVec]
  -- Step 2: Error norms ‖δm‖₂ ≤ √n η and ‖δΓ v‖₂ ≤ n η ‖v‖₂
  let δm : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (mhat - m)
  let δΓ : Matrix (Fin n) (Fin n) ℝ := Γhat - Γ
  have hδm_norm : ‖δm‖ ≤ Real.sqrt n * η := by
    have hsq : ‖δm‖ ^ 2 ≤ (n : ℝ) * η ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ i : Fin n, ‖δm i‖ ^ 2
          ≤ ∑ _i : Fin n, η ^ 2 := Finset.sum_le_sum fun i _ => by
            rw [Real.norm_eq_abs]
            have hi : |Mhat i.val - Mtilde i.val| ≤ η := herr i.val (by omega)
            have hval : δm.ofLp i = Mhat i.val - Mtilde i.val := by
              simp only [δm, mhat, m, Pi.sub_apply, momentVec_apply]
            rw [hval]
            exact pow_le_pow_left₀ (abs_nonneg _) hi 2
        _ = (n : ℝ) * η ^ 2 := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
    have hsqrt := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq hη] at hsqrt
    exact hsqrt
  have hδΓ_entry : ∀ i j : Fin n, ‖δΓ i j‖ ≤ η := by
    intro i j
    rw [Real.norm_eq_abs]
    have hval : δΓ i j = Mhat (i.val + j.val + 2) - Mtilde (i.val + j.val + 2) := by
      simp only [δΓ, Γhat, Γ, Matrix.sub_apply, hankelMatrix_apply]
    rw [hval]
    exact herr (i.val + j.val + 2) (by omega)
  have hδΓ_mul : ∀ x : EuclideanSpace ℝ (Fin n),
      ‖WithLp.toLp 2 (δΓ *ᵥ x.ofLp)‖ ≤ (n : ℝ) * η * ‖x‖ := by
    intro x
    have h := Matrix.norm_toEuclideanLin_le_of_entry_le_square (A := δΓ) hδΓ_entry x
    have heq : Matrix.toEuclideanLin δΓ x = WithLp.toLp 2 (δΓ *ᵥ x.ofLp) := rfl
    rw [heq, Fintype.card_fin] at h
    exact h
  -- Step 3: Exact quadratic error decomposition (Eq. (C11))
  let r : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 ((mhat - m) - δΓ *ᵥ c)
  have hmhat_eq : mhat = Γhat *ᵥ c + r.ofLp := by
    ext i
    have h1 : (Γ *ᵥ c) i = m i := congrFun hΓc i
    simp only [r, δΓ, Matrix.sub_mulVec, Pi.sub_apply, Pi.add_apply]
    linarith
  have hchi_hat_eq : estChiF Mhat n =
      c ⬝ᵥ Γhat *ᵥ c + 2 * (c ⬝ᵥ r.ofLp) + r.ofLp ⬝ᵥ Γhat⁻¹ *ᵥ r.ofLp := by
    unfold estChiF estCoeffVec
    change mhat ⬝ᵥ Γhat⁻¹ *ᵥ mhat = _
    have hinv_sym : (Γhat⁻¹)ᵀ = Γhat⁻¹ := by
      have hT : Γhatᵀ = Γhat := by
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hΓhat_sym.eq
      rw [Matrix.transpose_nonsing_inv, hT]
    have hΓinvΓ : Γhat⁻¹ *ᵥ (Γhat *ᵥ c) = c := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Γhat hdet_Γhat, Matrix.one_mulVec]
    rw [hmhat_eq, Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, hΓinvΓ]
    have hcr2 : r.ofLp ⬝ᵥ c = c ⬝ᵥ r.ofLp := dotProduct_comm _ _
    have hcr3 : (Γhat *ᵥ c) ⬝ᵥ c = c ⬝ᵥ Γhat *ᵥ c := dotProduct_comm _ _
    have hcr1 : (Γhat *ᵥ c) ⬝ᵥ (Γhat⁻¹ *ᵥ r.ofLp) = c ⬝ᵥ r.ofLp := by
      calc (Γhat *ᵥ c) ⬝ᵥ (Γhat⁻¹ *ᵥ r.ofLp)
          = ((Γhat *ᵥ c) ᵥ* Γhat⁻¹) ⬝ᵥ r.ofLp := Matrix.dotProduct_mulVec _ _ _
        _ = (Γhat⁻¹ *ᵥ (Γhat *ᵥ c)) ⬝ᵥ r.ofLp := by
            rw [← Matrix.mulVec_transpose, hinv_sym]
        _ = c ⬝ᵥ r.ofLp := by rw [hΓinvΓ]
    linarith
  have hchi_exact : m ⬝ᵥ Γ⁻¹ *ᵥ m = c ⬝ᵥ Γ *ᵥ c := by
    change m ⬝ᵥ c = c ⬝ᵥ Γ *ᵥ c
    rw [hΓc, dotProduct_comm]
  have herr_decomp : estChiF Mhat n - m ⬝ᵥ Γ⁻¹ *ᵥ m =
      2 * (c ⬝ᵥ δm.ofLp) - c ⬝ᵥ δΓ *ᵥ c + r.ofLp ⬝ᵥ Γhat⁻¹ *ᵥ r.ofLp := by
    rw [hchi_hat_eq, hchi_exact]
    have hΓhat_split : c ⬝ᵥ Γhat *ᵥ c - c ⬝ᵥ Γ *ᵥ c = c ⬝ᵥ δΓ *ᵥ c := by
      simp only [δΓ, Matrix.sub_mulVec, dotProduct_sub]
    have hcr_split : c ⬝ᵥ r.ofLp = c ⬝ᵥ δm.ofLp - c ⬝ᵥ δΓ *ᵥ c := by
      simp only [r, δm, dotProduct_sub]
    linarith
  -- Step 4: Bound each term in terms of ‖c‖₂
  let cvec : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 c
  let chatvec : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 chat
  have hlin_bound : 2 * (c ⬝ᵥ δm.ofLp) - c ⬝ᵥ δΓ *ᵥ c ≤
      (2 * Real.sqrt n * ‖cvec‖ + (n : ℝ) * ‖cvec‖ ^ 2) * η := by
    have h1 : c ⬝ᵥ δm.ofLp ≤ ‖cvec‖ * ‖δm‖ := by
      have hi : c ⬝ᵥ δm.ofLp = ⟪cvec, δm⟫_ℝ := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, dotProduct, conj_trivial, cvec]
        refine Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [hi]
      exact real_inner_le_norm cvec δm
    have h2 : -(c ⬝ᵥ δΓ *ᵥ c) ≤ ‖cvec‖ * ‖WithLp.toLp 2 (δΓ *ᵥ cvec.ofLp)‖ := by
      have hi : -(c ⬝ᵥ δΓ *ᵥ c) = ⟪-cvec, WithLp.toLp 2 (δΓ *ᵥ cvec.ofLp)⟫_ℝ := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, dotProduct, conj_trivial, cvec,
          PiLp.neg_apply, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hi]
      simpa only [norm_neg] using real_inner_le_norm (-cvec) (WithLp.toLp 2 (δΓ *ᵥ cvec.ofLp))
    have h2' : -(c ⬝ᵥ δΓ *ᵥ c) ≤ (n : ℝ) * η * ‖cvec‖ ^ 2 := by
      calc -(c ⬝ᵥ δΓ *ᵥ c) ≤ ‖cvec‖ * ‖WithLp.toLp 2 (δΓ *ᵥ cvec.ofLp)‖ := h2
        _ ≤ ‖cvec‖ * ((n : ℝ) * η * ‖cvec‖) :=
            mul_le_mul_of_nonneg_left (hδΓ_mul cvec) (norm_nonneg _)
        _ = (n : ℝ) * η * ‖cvec‖ ^ 2 := by ring
    have h1' : c ⬝ᵥ δm.ofLp ≤ ‖cvec‖ * (Real.sqrt n * η) :=
      h1.trans (mul_le_mul_of_nonneg_left hδm_norm (norm_nonneg _))
    linarith
  have hr_norm : ‖r‖ ≤ (Real.sqrt n + (n : ℝ) * ‖cvec‖) * η := by
    have hr_split : r = δm - WithLp.toLp 2 (δΓ *ᵥ cvec.ofLp) := rfl
    calc ‖r‖ ≤ ‖δm‖ + ‖WithLp.toLp 2 (δΓ *ᵥ cvec.ofLp)‖ := by
          rw [hr_split]; exact norm_sub_le _ _
      _ ≤ Real.sqrt n * η + (n : ℝ) * η * ‖cvec‖ := add_le_add hδm_norm (hδΓ_mul cvec)
      _ = (Real.sqrt n + (n : ℝ) * ‖cvec‖) * η := by ring
  have hquad_bound : r.ofLp ⬝ᵥ Γhat⁻¹ *ᵥ r.ofLp ≤
      (Real.sqrt n + (n : ℝ) * ‖cvec‖) ^ 2 * η ^ 2 / estMinEigenvalue Mhat hn := by
    have hinv := (inv_norm_and_quadForm_le hn hΓhat_sym hγpos r).2
    refine hinv.trans ?_
    refine div_le_div_of_nonneg_right ?_ hγpos.le
    have hsq := pow_le_pow_left₀ (norm_nonneg r) hr_norm 2
    linarith [show ((Real.sqrt n + (n : ℝ) * ‖cvec‖) * η) ^ 2 =
      (Real.sqrt n + (n : ℝ) * ‖cvec‖) ^ 2 * η ^ 2 by ring]
  -- Step 5: Data-dependent bound ‖c‖₂ ≤ c̄_n (Eq. (C15))
  have hc_le : ‖cvec‖ ≤ coeffNormUpper Mhat hn η := by
    have hdiff_eq : chat - c = Γhat⁻¹ *ᵥ r.ofLp := by
      have h1 : Γhat *ᵥ (chat - c) = r.ofLp := by
        rw [Matrix.mulVec_sub, hΓhat_chat, hmhat_eq]
        abel
      rw [← h1, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Γhat hdet_Γhat, Matrix.one_mulVec]
    have hdiff_norm : ‖chatvec - cvec‖ ≤ ‖r‖ / estMinEigenvalue Mhat hn := by
      have heq : chatvec - cvec = WithLp.toLp 2 (Γhat⁻¹ *ᵥ r.ofLp) := by
        ext i; exact congrFun hdiff_eq i
      rw [heq]
      exact (inv_norm_and_quadForm_le hn hΓhat_sym hγpos r).1
    have htri : ‖cvec‖ ≤ ‖chatvec‖ + ‖chatvec - cvec‖ := by
      have h := norm_sub_le chatvec (chatvec - cvec)
      simpa only [sub_sub_cancel] using h
    have hlin_c : ‖cvec‖ ≤ ‖chatvec‖ + Real.sqrt n * η / estMinEigenvalue Mhat hn +
        ((n : ℝ) * η / estMinEigenvalue Mhat hn) * ‖cvec‖ := by
      calc ‖cvec‖ ≤ ‖chatvec‖ + ‖chatvec - cvec‖ := htri
        _ ≤ ‖chatvec‖ + ‖r‖ / estMinEigenvalue Mhat hn := add_le_add le_rfl hdiff_norm
        _ ≤ ‖chatvec‖ + (Real.sqrt n + (n : ℝ) * ‖cvec‖) * η / estMinEigenvalue Mhat hn :=
            add_le_add le_rfl (div_le_div_of_nonneg_right hr_norm hγpos.le)
        _ = ‖chatvec‖ + Real.sqrt n * η / estMinEigenvalue Mhat hn +
              ((n : ℝ) * η / estMinEigenvalue Mhat hn) * ‖cvec‖ := by ring
    have hden_pos : 0 < 1 - (n : ℝ) * η / estMinEigenvalue Mhat hn := by
      rw [sub_pos, div_lt_one hγpos]
      exact hadm
    unfold coeffNormUpper
    rw [le_div_iff₀ hden_pos]
    change ‖cvec‖ * (1 - (n : ℝ) * η / estMinEigenvalue Mhat hn) ≤
      ‖chatvec‖ + Real.sqrt n * η / estMinEigenvalue Mhat hn
    linarith
  -- Step 6: Substitute ‖c‖₂ ≤ c̄_n and combine with χ_F ≥ χ_F^{(n)} = Ω⁻² (m̃ᵀ Γ̃⁻¹ m̃)
  have hcn_nonneg : 0 ≤ ‖cvec‖ := norm_nonneg _
  have hlin_pen : (2 * Real.sqrt n * ‖cvec‖ + (n : ℝ) * ‖cvec‖ ^ 2) * η ≤
      linearPenalty Mhat hn η * η := by
    unfold linearPenalty
    refine mul_le_mul_of_nonneg_right ?_ hη
    have hsq : ‖cvec‖ ^ 2 ≤ coeffNormUpper Mhat hn η ^ 2 := pow_le_pow_left₀ hcn_nonneg hc_le 2
    have h1 : 2 * Real.sqrt n * ‖cvec‖ ≤ 2 * Real.sqrt n * coeffNormUpper Mhat hn η :=
      mul_le_mul_of_nonneg_left hc_le (by positivity)
    have h2 : (n : ℝ) * ‖cvec‖ ^ 2 ≤ (n : ℝ) * coeffNormUpper Mhat hn η ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg n)
    linarith
  have hquad_pen : (Real.sqrt n + (n : ℝ) * ‖cvec‖) ^ 2 * η ^ 2 / estMinEigenvalue Mhat hn ≤
      quadraticPenalty Mhat hn η * η ^ 2 := by
    unfold quadraticPenalty
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hγpos.le
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg η)
    have h1 : Real.sqrt n + (n : ℝ) * ‖cvec‖ ≤
        Real.sqrt n + (n : ℝ) * coeffNormUpper Mhat hn η := by
      have := mul_le_mul_of_nonneg_left hc_le (Nat.cast_nonneg n)
      linarith
    exact pow_le_pow_left₀ (by positivity) h1 2
  have htilde_ge : estChiF Mhat n - linearPenalty Mhat hn η * η -
      quadraticPenalty Mhat hn η * η ^ 2 ≤ m ⬝ᵥ Γ⁻¹ *ᵥ m := by
    linarith [herr_decomp, hlin_bound, hquad_bound, hlin_pen, hquad_pen]
  have hscaled := normalized_moment_quadForm_eq hH j₀ H_I hgap hΩ hdet_Γ
  have hchi_le : chiFApprox hH j₀ H_I n ≤ fidelitySusceptibility hH j₀ H_I :=
    chiFApprox_le_chiF hH j₀ H_I n
  unfold certifiedBound
  calc Ω⁻¹ ^ 2 * (estChiF Mhat n - linearPenalty Mhat hn η * η -
          quadraticPenalty Mhat hn η * η ^ 2)
      ≤ Ω⁻¹ ^ 2 * (m ⬝ᵥ Γ⁻¹ *ᵥ m) := mul_le_mul_of_nonneg_left htilde_ge (sq_nonneg _)
    _ = chiFApprox hH j₀ H_I n := hscaled
    _ ≤ fidelitySusceptibility hH j₀ H_I := hchi_le

/-- **Algorithm 1 soundness (Eq. (32))**:
the best certified lower bound `B★ = max_{n ∈ A} B(n)` over all admissible orders up to `n_max`
satisfies `B★ ≤ χ_F`. -/
theorem bestCertifiedBound_le_chiF {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (j₀ : ι) (H_I : Matrix ι ι ℂ)
    (hgap : ∀ j ≠ j₀, groundEnergy hH j₀ < hH.eigenvalues j)
    {Ω η : ℝ} (hΩ : 0 < Ω) {n_max : ℕ} {Mhat : ℕ → ℝ}
    (herr : ∀ k ≤ 2 * n_max, |Mhat k - normalizedMoment hH j₀ H_I Ω k| ≤ η)
    (hA : (admissibleOrders Mhat n_max η).Nonempty) :
    bestCertifiedBound Mhat n_max Ω η hA ≤ fidelitySusceptibility hH j₀ H_I := by
  unfold bestCertifiedBound
  rw [Finset.sup'_le_iff]
  intro n hnA
  obtain ⟨hn1, hnle, hadm⟩ := mem_admissibleOrders_iff.mp hnA
  simp only [hn1, ↓reduceDIte]
  exact certified_shadow_bound_deterministic hH j₀ H_I hgap hΩ hn1
    (fun k hk => herr k (le_trans hk (by omega))) hadm

end CertifiedShadowBound

section ImperfectState

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Spectral decomposition of a Hermitian matrix as a sum of rank-one pure states. -/
theorem isHermitian_eq_sum_pureState {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    A = ∑ i : ι, (hA.eigenvalues i : ℂ) • Cslib.Quantum.pureState (hA.eigenvectorBasis i) := by
  have heq : (toEuclideanCLM (n := ι) (𝕜 := ℂ) A).toLinearMap =
      (toEuclideanCLM (n := ι) (𝕜 := ℂ)
        (∑ i : ι, (hA.eigenvalues i : ℂ) •
          Cslib.Quantum.pureState (hA.eigenvectorBasis i))).toLinearMap := by
    refine hA.eigenvectorBasis.toBasis.ext fun k => ?_
    simp only [ContinuousLinearMap.coe_coe, OrthonormalBasis.coe_toBasis,
      toEuclideanCLM_eigenvectorBasis, map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
      smul_apply, toEuclideanCLM_pureState]
    symm
    rw [Finset.sum_eq_single k]
    · rw [orthonormal_iff_ite.mp hA.eigenvectorBasis.orthonormal k k]
      simp only [↓reduceIte, one_smul]
    · intro i _ hik
      rw [hA.eigenvectorBasis.orthonormal.2 hik, zero_smul, smul_zero]
    · intro hnot
      exact absurd (Finset.mem_univ k) hnot
  exact (toEuclideanCLM (n := ι) (𝕜 := ℂ)).injective (ContinuousLinearMap.coe_injective heq)

/-- Schatten `1`-`∞` Hölder bound for Hermitian differences:
`‖Tr((ρ_p - ρ₀) A)‖ ≤ 2 D_tr(ρ_p, ρ₀) ‖A‖_∞`. -/
theorem norm_trace_sub_mul_le_traceDistance {ρ_p ρ₀ : Matrix ι ι ℂ}
    (hρp : ρ_p.IsHermitian) (hρ0 : ρ₀.IsHermitian) (A : Matrix ι ι ℂ) :
    ‖((ρ_p - ρ₀) * A).trace‖ ≤ 2 * Cslib.Quantum.traceDistance ρ_p ρ₀ * ‖A‖ := by
  let Δ := ρ_p - ρ₀
  have hΔ : Δ.IsHermitian := hρp.sub hρ0
  have hdecomp : Δ = ∑ i : ι, (hΔ.eigenvalues i : ℂ) •
      Cslib.Quantum.pureState (hΔ.eigenvectorBasis i) := isHermitian_eq_sum_pureState hΔ
  have htr : (Δ * A).trace =
      ∑ i : ι, (hΔ.eigenvalues i : ℂ) *
        ⟪hΔ.eigenvectorBasis i, toEuclideanCLM (𝕜 := ℂ) A (hΔ.eigenvectorBasis i)⟫_ℂ := by
    conv_lhs => rw [hdecomp]
    rw [Finset.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, trace_pureState_mul]
  have hnorm : ‖(Δ * A).trace‖ ≤ (∑ i : ι, |hΔ.eigenvalues i|) * ‖A‖ := by
    rw [htr, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hcs := norm_inner_le_norm (𝕜 := ℂ) (hΔ.eigenvectorBasis i)
      (toEuclideanCLM (𝕜 := ℂ) A (hΔ.eigenvectorBasis i))
    have hunit : ‖hΔ.eigenvectorBasis i‖ = 1 := hΔ.eigenvectorBasis.orthonormal.1 i
    have hop : ‖toEuclideanCLM (𝕜 := ℂ) A (hΔ.eigenvectorBasis i)‖ ≤ ‖A‖ * 1 := by
      rw [← hunit, ← Matrix.l2_opNorm_toEuclideanCLM (𝕜 := ℂ) A]
      exact ContinuousLinearMap.le_opNorm _ _
    rw [hunit, one_mul] at hcs
    linarith
  have htn : Δ.traceNorm = ∑ i : ι, |hΔ.eigenvalues i| := hΔ.traceNorm_eq_sum_abs_eigenvalues
  have htd : 2 * Cslib.Quantum.traceDistance ρ_p ρ₀ = Δ.traceNorm := by
    unfold Cslib.Quantum.traceDistance
    ring
  rw [htd, htn]
  exact hnorm

/-- Imperfect ground-state moment bias (Section 4.3, Eq. (34)):
if `D_tr(ρ_p, ρ₀) = (1/2) ‖ρ_p - ρ₀‖₁ ≤ ε_p` and `Ω ≥ ‖K‖_∞ > 0`, then
`|Re Tr((ρ_p - ρ₀) Õ_k)| ≤ 2 ε_p ‖B‖_∞²`. -/
theorem imperfect_groundState_moment_bias {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (j₀ : ι)
    (H_I : Matrix ι ι ℂ) {ρ_p : Matrix ι ι ℂ} (hρp : Cslib.Quantum.IsDensityMatrix ρ_p)
    {Ω ε_p : ℝ} (hΩ : 0 < Ω) (hK : ‖shiftedHamiltonian H (groundEnergy hH j₀)‖ ≤ Ω)
    (hdist : Cslib.Quantum.traceDistance ρ_p (groundDensity hH j₀) ≤ ε_p) (k : ℕ) :
    |((ρ_p - groundDensity hH j₀) *
        normalizedObservable H (groundEnergy hH j₀) Ω H_I (groundState hH j₀) k).trace.re| ≤
      2 * ε_p * ‖connectedPerturbation H_I (groundState hH j₀)‖ ^ 2 := by
  have hρ0 : (groundDensity hH j₀).IsHermitian :=
    (isDensityMatrix_groundDensity hH j₀).posSemidef.isHermitian
  have hre : |((ρ_p - groundDensity hH j₀) *
        normalizedObservable H (groundEnergy hH j₀) Ω H_I (groundState hH j₀) k).trace.re| ≤
      ‖((ρ_p - groundDensity hH j₀) *
        normalizedObservable H (groundEnergy hH j₀) Ω H_I (groundState hH j₀) k).trace‖ :=
    Complex.abs_re_le_norm _
  have hholder := norm_trace_sub_mul_le_traceDistance hρp.posSemidef.isHermitian hρ0
    (normalizedObservable H (groundEnergy hH j₀) Ω H_I (groundState hH j₀) k)
  have hO := norm_normalizedObservable_le H (groundEnergy hH j₀) Ω H_I (groundState hH j₀) hΩ hK k
  have htd_nn : 0 ≤ Cslib.Quantum.traceDistance ρ_p (groundDensity hH j₀) :=
    Cslib.Quantum.traceDistance_nonneg _ _
  calc |((ρ_p - groundDensity hH j₀) *
          normalizedObservable H (groundEnergy hH j₀) Ω H_I (groundState hH j₀) k).trace.re|
      ≤ 2 * Cslib.Quantum.traceDistance ρ_p (groundDensity hH j₀) *
          ‖normalizedObservable H (groundEnergy hH j₀) Ω H_I (groundState hH j₀) k‖ :=
        hre.trans hholder
    _ ≤ 2 * ε_p * ‖connectedPerturbation H_I (groundState hH j₀)‖ ^ 2 := by
        have h1 : 2 * Cslib.Quantum.traceDistance ρ_p (groundDensity hH j₀) ≤ 2 * ε_p := by
          linarith
        exact mul_le_mul h1 hO (norm_nonneg _) (by linarith)

/-- **Certified lower bound under imperfect ground-state preparation (Section 4.3, Eq. (35))**:
replacing `η` by `η_tot = η + 2 ε_p ‖B‖_∞²` preserves the certified lower bound on `χ_F`. -/
theorem certified_shadow_bound_imperfect_state {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (j₀ : ι)
    {H_I : Matrix ι ι ℂ} (hHI : H_I.IsHermitian)
    (hgap : ∀ j ≠ j₀, groundEnergy hH j₀ < hH.eigenvalues j)
    {ρ_p : Matrix ι ι ℂ} (hρp : Cslib.Quantum.IsDensityMatrix ρ_p)
    {Ω η ε_p : ℝ} (hΩ : 0 < Ω) (hK : ‖shiftedHamiltonian H (groundEnergy hH j₀)‖ ≤ Ω)
    (hdist : Cslib.Quantum.traceDistance ρ_p (groundDensity hH j₀) ≤ ε_p)
    {n : ℕ} (hn : 1 ≤ n) {Mhat : ℕ → ℝ}
    (herr_p : ∀ k ≤ 2 * n,
      |Mhat k - (ρ_p * normalizedObservable H (groundEnergy hH j₀) Ω H_I
        (groundState hH j₀) k).trace.re| ≤ η)
    (hadm : (n : ℝ) * (η + 2 * ε_p * ‖connectedPerturbation H_I (groundState hH j₀)‖ ^ 2) <
      estMinEigenvalue Mhat hn) :
    certifiedBound Mhat hn Ω (η + 2 * ε_p * ‖connectedPerturbation H_I (groundState hH j₀)‖ ^ 2) ≤
      fidelitySusceptibility hH j₀ H_I := by
  refine certified_shadow_bound_deterministic hH j₀ H_I hgap hΩ hn ?_ hadm
  intro k hk
  have hbias := imperfect_groundState_moment_bias hH j₀ H_I hρp hΩ hK hdist k
  rw [normalizedMoment_eq_trace hH j₀ hHI Ω k]
  let O := normalizedObservable H (groundEnergy hH j₀) Ω H_I (groundState hH j₀) k
  have hsplit : Mhat k - (groundDensity hH j₀ * O).trace.re =
      (Mhat k - (ρ_p * O).trace.re) + ((ρ_p - groundDensity hH j₀) * O).trace.re := by
    rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
    ring
  rw [hsplit]
  exact (abs_add_le _ _).trans (add_le_add (herr_p k hk) hbias)

end ImperfectState

end Papers.arxiv_2608_24732
