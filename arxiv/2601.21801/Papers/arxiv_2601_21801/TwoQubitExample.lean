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

public import Papers.arxiv_2601_21801.QuasiPure
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Qubit Primary System + Qubit Ancilla Example

Formalization of the End Matter section "Application to systems consisting of a two-qubit primary
system and qubit ancilla" (`main.tex:614-665`) of *A geometric criterion for optimal measurements
in multiparameter quantum metrology* (`arXiv:2601.21801`):

* Commuting Hamiltonians `H₁ = σ_z^{(1)} ⊗ σ_z^{(2)}` and `H₂ = σ_x^{(1)} ⊗ σ_x^{(2)}`
  (`twoQubitExample_hamiltonians_commute`) and unitary encoding `twoQubitUnitary`.
* Exact QFIM `diag(4q + 4(1 - q) sin² θ, 4)` (`twoQubitExample_qfim`) valid for all `λ`, together
  with the Case-1 diagonal-swap discrepancy witness (`twoQubitExample_qfim_swap_counterexample`)
  for `main.tex:633-635`.
* Orthonormality (`twoQubitLMCCVec_orthonormal`) and `λ = (0, 0)` optimality
  (`twoQubitExample_lmcc_optimal_at_zero`) of the explicit LMCC projective basis
  `{|e_ν^{(a)}⟩ ⊗ |a⟩}` (`main.tex:642-654`).
* Case-1 global-optimality counterexample (`twoQubitExample_not_globally_optimal`) showing that
  this `λ = 0` basis fails simultaneous hollowization at `q = 1/2, θ = π/3, λ = (π/4, 0)`
  (`⟨e_1^{(1)} | M_{1,11} | e_1^{(1)}⟩ = i / 4 ≠ 0`), refuting the prose claim at
  `main.tex:663-665`.
-/

public section

noncomputable section

namespace Papers.arxiv_2601_21801

open Matrix Finset Complex
open scoped ComplexOrder ComplexConjugate InnerProductSpace

/-! ### Two-Qubit Primary System + Qubit Ancilla Example (`main.tex:614-665`) -/

/-- First two-qubit Hamiltonian `H₁ = σ_z^{(1)} ⊗ σ_z^{(2)} = diag(1, -1, -1, 1)`. -/
def twoQubitH1 : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.diagonal ![1, -1, -1, 1]

/-- Second two-qubit Hamiltonian `H₂ = σ_x^{(1)} ⊗ σ_x^{(2)}` (anti-diagonal ones). -/
def twoQubitH2 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, 0, 1;
     0, 0, 1, 0;
     0, 1, 0, 0;
     1, 0, 0, 0]

/-- `twoQubitH1` is Hermitian. -/
theorem twoQubitH1_isHermitian : twoQubitH1.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [twoQubitH1, Matrix.diagonal]

/-- `twoQubitH2` is Hermitian. -/
theorem twoQubitH2_isHermitian : twoQubitH2.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [twoQubitH2]

/-- `twoQubitH1` and `twoQubitH2` commute (`[H₁, H₂] = 0`, `main.tex:618`). -/
theorem twoQubitExample_hamiltonians_commute :
    twoQubitH1 * twoQubitH2 = twoQubitH2 * twoQubitH1 := by
  ext i j
  simp only [Matrix.mul_apply, twoQubitH1, twoQubitH2, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]

/-- Unitary encoding operator `U(λ_1, λ_2) = exp(-i λ_1 H₁ - i λ_2 H₂)`
`= (cos λ_1 • 1 - i sin λ_1 • H₁)(cos λ_2 • 1 - i sin λ_2 • H₂)`. -/
def twoQubitUnitary (lam : Fin 2 → ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  ((Real.cos (lam 0) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
      (Complex.I * (Real.sin (lam 0) : ℂ)) • twoQubitH1) *
    ((Real.cos (lam 1) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
      (Complex.I * (Real.sin (lam 1) : ℂ)) • twoQubitH2)

private theorem twoQubitH1_sq : twoQubitH1 * twoQubitH1 = 1 := by
  ext i j
  simp only [Matrix.mul_apply, twoQubitH1, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]

private theorem twoQubitH2_sq : twoQubitH2 * twoQubitH2 = 1 := by
  ext i j
  simp only [Matrix.mul_apply, twoQubitH2, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp

private theorem twoQubitUnitary_unitary (lam : Fin 2 → ℝ) :
    (twoQubitUnitary lam)ᴴ * twoQubitUnitary lam = 1 := by
  have hfac : ∀ (H : Matrix (Fin 4) (Fin 4) ℂ) (x : ℝ), H.IsHermitian → H * H = 1 →
      ((Real.cos x : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
          (Complex.I * (Real.sin x : ℂ)) • H)ᴴ *
        ((Real.cos x : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
          (Complex.I * (Real.sin x : ℂ)) • H) = 1 := by
    intro H x hH hsq
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, hH.eq]
    have hc : star (Real.cos x : ℂ) = (Real.cos x : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal]
    have hs : star (Complex.I * (Real.sin x : ℂ)) = -(Complex.I * (Real.sin x : ℂ)) := by
      rw [star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal]; ring
    rw [hc, hs, neg_smul, sub_neg_eq_add, add_mul, mul_sub, mul_sub]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul, hsq]
    have hI2 : Complex.I * (Real.sin x : ℂ) * (Complex.I * (Real.sin x : ℂ)) =
        -((Real.sin x : ℂ) ^ 2) := by
      calc Complex.I * (Real.sin x : ℂ) * (Complex.I * (Real.sin x : ℂ))
          = (Complex.I * Complex.I) * (Real.sin x : ℂ) ^ 2 := by ring
        _ = -((Real.sin x : ℂ) ^ 2) := by rw [Complex.I_mul_I]; ring
    rw [hI2, neg_smul, sub_neg_eq_add]
    have hsum : (Real.cos x : ℂ) * (Real.cos x : ℂ) + (Real.sin x : ℂ) ^ 2 = 1 := by
      have h := Real.cos_sq_add_sin_sq x
      have hC : ((Real.cos x ^ 2 + Real.sin x ^ 2 : ℝ) : ℂ) = 1 := by exact_mod_cast h
      simpa [sq] using hC
    calc ((Real.cos x : ℂ) * (Real.cos x : ℂ)) • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
          ((Complex.I * (Real.sin x : ℂ)) * (Real.cos x : ℂ)) • H +
          (((Real.cos x : ℂ) * (Complex.I * (Real.sin x : ℂ))) • H +
            ((Real.sin x : ℂ) ^ 2) • 1)
        = ((Real.cos x : ℂ) * (Real.cos x : ℂ) + (Real.sin x : ℂ) ^ 2) •
            (1 : Matrix (Fin 4) (Fin 4) ℂ) +
          ((Real.cos x : ℂ) * (Complex.I * (Real.sin x : ℂ)) -
            (Complex.I * (Real.sin x : ℂ)) * (Real.cos x : ℂ)) • H := by
              rw [add_smul, sub_smul]; abel
      _ = 1 := by rw [hsum, one_smul]; simp [mul_comm]
  let A := (Real.cos (lam 0) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
      (Complex.I * (Real.sin (lam 0) : ℂ)) • twoQubitH1
  let B := (Real.cos (lam 1) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
      (Complex.I * (Real.sin (lam 1) : ℂ)) • twoQubitH2
  change (A * B)ᴴ * (A * B) = 1
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ A B,
    hfac twoQubitH1 (lam 0) twoQubitH1_isHermitian twoQubitH1_sq, Matrix.one_mul,
    hfac twoQubitH2 (lam 1) twoQubitH2_isHermitian twoQubitH2_sq]

private theorem twoQubitUnitary_comm_H1 (lam : Fin 2 → ℝ) :
    twoQubitH1 * twoQubitUnitary lam = twoQubitUnitary lam * twoQubitH1 := by
  ext i j
  simp only [twoQubitUnitary, Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    twoQubitH1, twoQubitH2, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal, Matrix.one_apply]

private theorem twoQubitUnitary_comm_H2 (lam : Fin 2 → ℝ) :
    twoQubitH2 * twoQubitUnitary lam = twoQubitUnitary lam * twoQubitH2 := by
  ext i j
  simp only [twoQubitUnitary, Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    twoQubitH1, twoQubitH2, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal, Matrix.one_apply]

/-- Initial two-qubit state `|0, +⟩ = (|00⟩ + |01⟩) / √2`. -/
def state0Plus : EuclideanSpace ℂ (Fin 4) :=
  WithLp.toLp 2 ![(Real.sqrt 2 : ℂ)⁻¹, (Real.sqrt 2 : ℂ)⁻¹, 0, 0]

/-- Initial two-qubit state `|1, φ⟩ = cos(θ/2) |10⟩ + sin(θ/2) |11⟩`. -/
def state1Phi (θ : ℝ) : EuclideanSpace ℂ (Fin 4) :=
  WithLp.toLp 2 ![0, 0, (Real.cos (θ / 2) : ℂ), (Real.sin (θ / 2) : ℂ)]

private theorem norm_state0Plus : ‖state0Plus‖ = 1 := by
  have hsq : ‖state0Plus‖ ^ 2 = 1 := by
    have h2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hne : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    have hval : star ((Real.sqrt 2 : ℂ)⁻¹) * (Real.sqrt 2 : ℂ)⁻¹ +
        star ((Real.sqrt 2 : ℂ)⁻¹) * (Real.sqrt 2 : ℂ)⁻¹ = 1 := by
      have hs : star ((Real.sqrt 2 : ℂ)⁻¹) = (Real.sqrt 2 : ℂ)⁻¹ := by simp
      rw [hs]; field_simp [hne]; rw [h2]; norm_num
    have hsum : ⟪state0Plus, state0Plus⟫_ℂ = 1 := by
      rw [inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four]
      change star ((Real.sqrt 2 : ℂ)⁻¹) * (Real.sqrt 2 : ℂ)⁻¹ +
          star ((Real.sqrt 2 : ℂ)⁻¹) * (Real.sqrt 2 : ℂ)⁻¹ +
          star (0 : ℂ) * 0 + star (0 : ℂ) * 0 = 1
      rw [star_zero, mul_zero, add_zero, add_zero, hval]
    have hre := congrArg RCLike.re
      ((inner_self_eq_norm_sq_to_K (𝕜 := ℂ) state0Plus).symm.trans hsum)
    rw [← map_pow, RCLike.ofReal_re, RCLike.one_re] at hre
    exact hre
  nlinarith [norm_nonneg state0Plus]

private theorem norm_state1Phi (θ : ℝ) : ‖state1Phi θ‖ = 1 := by
  have hsq : ‖state1Phi θ‖ ^ 2 = 1 := by
    have hcs : ((Real.cos (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ) +
        (Real.sin (θ / 2) : ℂ) * (Real.sin (θ / 2) : ℂ)) = 1 := by
      have h1 := Real.cos_sq_add_sin_sq (θ / 2)
      have h2 : ((Real.cos (θ / 2) ^ 2 + Real.sin (θ / 2) ^ 2 : ℝ) : ℂ) = 1 := by exact_mod_cast h1
      simpa [sq] using h2
    have hsum : ⟪state1Phi θ, state1Phi θ⟫_ℂ = 1 := by
      rw [inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four]
      change star (0 : ℂ) * 0 + star (0 : ℂ) * 0 +
          star (Real.cos (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ) +
          star (Real.sin (θ / 2) : ℂ) * (Real.sin (θ / 2) : ℂ) = 1
      rw [star_zero, mul_zero, add_zero, zero_add, Complex.star_def, Complex.conj_ofReal,
        Complex.conj_ofReal, hcs]
    have hre := congrArg RCLike.re
      ((inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (state1Phi θ)).symm.trans hsum)
    rw [← map_pow, RCLike.ofReal_re, RCLike.one_re] at hre
    exact hre
  nlinarith [norm_nonneg (state1Phi θ)]

private theorem norm_mulVec_unitary (U : Matrix (Fin 4) (Fin 4) ℂ) (hU : Uᴴ * U = 1)
    (v : EuclideanSpace ℂ (Fin 4)) :
    ‖WithLp.toLp 2 (U *ᵥ v.ofLp)‖ = ‖v‖ := by
  have hsq : ‖WithLp.toLp 2 (U *ᵥ v.ofLp)‖ ^ 2 = ‖v‖ ^ 2 := by
    have h1 : ⟪WithLp.toLp 2 (U *ᵥ v.ofLp), WithLp.toLp 2 (U *ᵥ v.ofLp)⟫_ℂ = ⟪v, v⟫_ℂ := by
      rw [inner_eq_star_dotProduct, inner_eq_star_dotProduct, WithLp.ofLp_toLp,
        star_mulVec, dotProduct_mulVec, Matrix.vecMul_vecMul, hU, Matrix.vecMul_one]
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
    exact_mod_cast h1
  nlinarith [norm_nonneg (WithLp.toLp 2 (U *ᵥ v.ofLp)), norm_nonneg v]

/-- The two-qubit primary + qubit ancilla `QuasiPureModel 4 2 2 2` at parameter `lam`
(`arXiv:2601.21801`, End Matter Eqs. (26)-(27)). -/
def twoQubitModel (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (θ : ℝ) (lam : Fin 2 → ℝ) :
    QuasiPureModel 4 2 2 2 where
  prob := ![q, 1 - q]
  prob_pos a := by fin_cases a <;> simp <;> linarith
  sum_prob := by rw [Fin.sum_univ_two]; simp
  phi a := match a with
    | ⟨0, _⟩ => WithLp.toLp 2 (twoQubitUnitary lam *ᵥ state0Plus.ofLp)
    | ⟨1, _⟩ => WithLp.toLp 2 (twoQubitUnitary lam *ᵥ (state1Phi θ).ofLp)
  phi_norm a := by
    fin_cases a
    · rw [norm_mulVec_unitary _ (twoQubitUnitary_unitary lam), norm_state0Plus]
    · rw [norm_mulVec_unitary _ (twoQubitUnitary_unitary lam), norm_state1Phi θ]
  phiDeriv i a :=
    let H : Matrix (Fin 4) (Fin 4) ℂ := ![twoQubitH1, twoQubitH2] i
    let φ : EuclideanSpace ℂ (Fin 4) := match a with
      | ⟨0, _⟩ => WithLp.toLp 2 (twoQubitUnitary lam *ᵥ state0Plus.ofLp)
      | ⟨1, _⟩ => WithLp.toLp 2 (twoQubitUnitary lam *ᵥ (state1Phi θ).ofLp)
    (-Complex.I) • WithLp.toLp 2 (H *ᵥ φ.ofLp)
  phiDeriv_re_orth i a := by
    have hHerm : (![twoQubitH1, twoQubitH2] i).IsHermitian := by
      fin_cases i
      · exact twoQubitH1_isHermitian
      · exact twoQubitH2_isHermitian
    let φ : EuclideanSpace ℂ (Fin 4) := match a with
      | ⟨0, _⟩ => WithLp.toLp 2 (twoQubitUnitary lam *ᵥ state0Plus.ofLp)
      | ⟨1, _⟩ => WithLp.toLp 2 (twoQubitUnitary lam *ᵥ (state1Phi θ).ofLp)
    change (⟪φ, (-Complex.I) • WithLp.toLp 2 ((![twoQubitH1, twoQubitH2] i) *ᵥ φ.ofLp)⟫_ℂ).re = 0
    rw [inner_smul_right, ← braKet_eq_inner_mulVec]
    have him := im_braKet_self_of_isHermitian hHerm φ
    simp [Complex.mul_re, him]
  anc a := EuclideanSpace.single a (1 : ℂ)
  orthonormal_anc :=
    ⟨fun a ↦ by simp, fun a b hab ↦ by simp [EuclideanSpace.inner_single_left, hab]⟩

/-- **Exact QFIM of the two-qubit + qubit ancilla example** (valid for ALL `λ`, correcting the
diagonal entry swap printed in `main.tex:633-635`):
`F^Q = diag(4q + 4(1 - q) sin² θ, 4)`. -/
theorem twoQubitExample_qfim (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (θ : ℝ) (lam : Fin 2 → ℝ) :
    (twoQubitModel q hq0 hq1 θ lam).toMetrologyModel.qfim =
      !![4 * q + 4 * (1 - q) * Real.sin θ ^ 2, 0; 0, 4] := by
  let Q := twoQubitModel q hq0 hq1 θ lam
  let H : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ := ![twoQubitH1, twoQubitH2]
  have hHerm : ∀ i, (H i).IsHermitian := fun i ↦ by
    fin_cases i
    · exact twoQubitH1_isHermitian
    · exact twoQubitH2_isHermitian
  have hUcomm : ∀ i, H i * twoQubitUnitary lam = twoQubitUnitary lam * H i := fun i ↦ by
    fin_cases i
    · exact twoQubitUnitary_comm_H1 lam
    · exact twoQubitUnitary_comm_H2 lam
  have hU := twoQubitUnitary_unitary lam
  have hbra_inv : ∀ (A : Matrix (Fin 4) (Fin 4) ℂ) (v : EuclideanSpace ℂ (Fin 4)),
      A * twoQubitUnitary lam = twoQubitUnitary lam * A →
      braKet (WithLp.toLp 2 (twoQubitUnitary lam *ᵥ v.ofLp)) A
        (WithLp.toLp 2 (twoQubitUnitary lam *ᵥ v.ofLp)) = braKet v A v := by
    intro A v hcomm
    rw [braKet_eq_inner_mulVec, braKet_eq_inner_mulVec, inner_eq_star_dotProduct,
      inner_eq_star_dotProduct, WithLp.ofLp_toLp, WithLp.ofLp_toLp, Matrix.mulVec_mulVec, hcomm,
      ← Matrix.mulVec_mulVec, star_mulVec, dotProduct_mulVec, Matrix.vecMul_vecMul, hU,
      Matrix.vecMul_one]
  have hcov : ∀ (a : Fin 2) (i j : Fin 2),
      ⟪Q.branchCovDeriv i a, Q.branchCovDeriv j a⟫_ℂ =
        braKet (Q.phi a) (H i * H j) (Q.phi a) -
          braKet (Q.phi a) (H i) (Q.phi a) * braKet (Q.phi a) (H j) (Q.phi a) := by
    intro a i j
    have h1 : ⟪Q.phiDeriv i a, Q.phiDeriv j a⟫_ℂ = braKet (Q.phi a) (H i * H j) (Q.phi a) := by
      change ⟪(-Complex.I) • WithLp.toLp 2 (H i *ᵥ (Q.phi a).ofLp),
          (-Complex.I) • WithLp.toLp 2 (H j *ᵥ (Q.phi a).ofLp)⟫_ℂ = _
      rw [inner_smul_left, inner_smul_right, map_neg, Complex.conj_I, neg_neg,
        ← mul_assoc]
      have hI : Complex.I * (-Complex.I) = 1 := by simp [Complex.I_mul_I]
      rw [hI, one_mul, inner_eq_star_dotProduct, WithLp.ofLp_toLp, WithLp.ofLp_toLp,
        star_mulVec, dotProduct_mulVec, Matrix.vecMul_vecMul, (hHerm i).eq, ← dotProduct_mulVec,
        braKet_eq_inner_mulVec, inner_eq_star_dotProduct, WithLp.ofLp_toLp]
    have h2 : ⟪Q.phi a, Q.phiDeriv i a⟫_ℂ = (-Complex.I) * braKet (Q.phi a) (H i) (Q.phi a) := by
      change ⟪Q.phi a, (-Complex.I) • WithLp.toLp 2 (H i *ᵥ (Q.phi a).ofLp)⟫_ℂ = _
      rw [inner_smul_right, ← braKet_eq_inner_mulVec]
    have h3 : ⟪Q.phi a, Q.phiDeriv j a⟫_ℂ = (-Complex.I) * braKet (Q.phi a) (H j) (Q.phi a) := by
      change ⟪Q.phi a, (-Complex.I) • WithLp.toLp 2 (H j *ᵥ (Q.phi a).ofLp)⟫_ℂ = _
      rw [inner_smul_right, ← braKet_eq_inner_mulVec]
    have h4 : ⟪Q.phiDeriv i a, Q.phi a⟫_ℂ = Complex.I * braKet (Q.phi a) (H i) (Q.phi a) := by
      rw [← inner_conj_symm (𝕜 := ℂ), h2, map_mul, map_neg, Complex.conj_I, neg_neg,
        ← Complex.star_def, star_braKet_of_isHermitian (hHerm i)]
    rw [QuasiPureModel.branchCovDeriv_eq_covDeriv, QuasiPureModel.branchCovDeriv_eq_covDeriv,
      covDeriv_eq_sub, covDeriv_eq_sub,
      inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, Q.phi_norm a,
      RCLike.ofReal_one, one_pow, mul_one, h1, h2, h3, h4]
    have hci : star ((-Complex.I) * braKet (Q.phi a) (H i) (Q.phi a)) =
        Complex.I * braKet (Q.phi a) (H i) (Q.phi a) := by
      rw [star_mul', Complex.star_def, map_neg, Complex.conj_I, neg_neg,
        ← Complex.star_def, star_braKet_of_isHermitian (hHerm i), mul_comm]
    rw [← Complex.star_def, hci]
    ring_nf
    simp [Complex.I_sq]
    ring
  have hinv_prod : ∀ i j, (H i * H j) * twoQubitUnitary lam =
    twoQubitUnitary lam * (H i * H j) := by
    intro i j
    rw [Matrix.mul_assoc, hUcomm j, ← Matrix.mul_assoc, hUcomm i, Matrix.mul_assoc]
  have h0_H1 : braKet state0Plus twoQubitH1 state0Plus = 0 := by
    rw [braKet_eq_inner_mulVec, inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four]
    simp [state0Plus, twoQubitH1, Matrix.diagonal, mulVec, dotProduct]
  have h0_H2 : braKet state0Plus twoQubitH2 state0Plus = 0 := by
    rw [braKet_eq_inner_mulVec, inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four]
    simp [state0Plus, twoQubitH2, mulVec, dotProduct, Fin.sum_univ_four]
  have h0_H12 : braKet state0Plus (twoQubitH1 * twoQubitH2) state0Plus = 0 := by
    rw [braKet_eq_inner_mulVec, inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four]
    simp [state0Plus, twoQubitH1, twoQubitH2, Matrix.diagonal, Matrix.mul_apply, mulVec,
      dotProduct, Fin.sum_univ_four]
  have h1_H1 : braKet (state1Phi θ) twoQubitH1 (state1Phi θ) = -(Real.cos θ : ℂ) := by
    rw [braKet_eq_inner_mulVec, inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four]
    have hmul : twoQubitH1 *ᵥ (state1Phi θ).ofLp =
        ![0, 0, -(Real.cos (θ / 2) : ℂ), (Real.sin (θ / 2) : ℂ)] := by
      ext k; fin_cases k <;>
        simp [twoQubitH1, state1Phi, Matrix.diagonal, mulVec, dotProduct]
    rw [WithLp.ofLp_toLp, hmul]
    change star (0 : ℂ) * 0 + star (0 : ℂ) * 0 +
        star (Real.cos (θ / 2) : ℂ) * (-(Real.cos (θ / 2) : ℂ)) +
        star (Real.sin (θ / 2) : ℂ) * (Real.sin (θ / 2) : ℂ) = -(Real.cos θ : ℂ)
    rw [star_zero, mul_zero, add_zero, zero_add, Complex.star_def, Complex.conj_ofReal,
      Complex.conj_ofReal]
    have hcos : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
      have h := Real.cos_two_mul' (θ / 2)
      rwa [show 2 * (θ / 2) = θ by ring] at h
    rw [hcos]; push_cast; ring
  have h1_H2 : braKet (state1Phi θ) twoQubitH2 (state1Phi θ) = 0 := by
    rw [braKet_eq_inner_mulVec, inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four]
    simp [state1Phi, twoQubitH2, mulVec, dotProduct, Fin.sum_univ_four]
  have h1_H12 : braKet (state1Phi θ) (twoQubitH1 * twoQubitH2) (state1Phi θ) = 0 := by
    rw [braKet_eq_inner_mulVec, inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four]
    simp [state1Phi, twoQubitH1, twoQubitH2, Matrix.diagonal, Matrix.mul_apply, mulVec,
      dotProduct, Fin.sum_univ_four]
  have hsin_sq : (1 : ℝ) - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq θ]
  rw [Q.qfim_eq_sum_branches]
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two,
    QuasiPureModel.pureBranch_qfim_apply]
  rw [hcov 0 i j, hcov 1 i j]
  change q * (4 * (braKet (WithLp.toLp 2 (twoQubitUnitary lam *ᵥ state0Plus.ofLp)) (H i * H j)
          (WithLp.toLp 2 (twoQubitUnitary lam *ᵥ state0Plus.ofLp)) -
        braKet (WithLp.toLp 2 (twoQubitUnitary lam *ᵥ state0Plus.ofLp)) (H i)
          (WithLp.toLp 2 (twoQubitUnitary lam *ᵥ state0Plus.ofLp)) *
        braKet (WithLp.toLp 2 (twoQubitUnitary lam *ᵥ state0Plus.ofLp)) (H j)
          (WithLp.toLp 2 (twoQubitUnitary lam *ᵥ state0Plus.ofLp))).re) +
      (1 - q) * (4 * (braKet (WithLp.toLp 2 (twoQubitUnitary lam *ᵥ (state1Phi θ).ofLp)) (H i * H j)
          (WithLp.toLp 2 (twoQubitUnitary lam *ᵥ (state1Phi θ).ofLp)) -
        braKet (WithLp.toLp 2 (twoQubitUnitary lam *ᵥ (state1Phi θ).ofLp)) (H i)
          (WithLp.toLp 2 (twoQubitUnitary lam *ᵥ (state1Phi θ).ofLp)) *
        braKet (WithLp.toLp 2 (twoQubitUnitary lam *ᵥ (state1Phi θ).ofLp)) (H j)
          (WithLp.toLp 2 (twoQubitUnitary lam *ᵥ (state1Phi θ).ofLp))).re) = _
  rw [hbra_inv _ _ (hinv_prod i j), hbra_inv _ _ (hUcomm i), hbra_inv _ _ (hUcomm j),
    hbra_inv _ _ (hinv_prod i j), hbra_inv _ _ (hUcomm i), hbra_inv _ _ (hUcomm j)]
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
  · change q * (4 * (braKet state0Plus (twoQubitH1 * twoQubitH1) state0Plus -
          braKet state0Plus twoQubitH1 state0Plus * braKet state0Plus twoQubitH1 state0Plus).re) +
        (1 - q) * (4 * (braKet (state1Phi θ) (twoQubitH1 * twoQubitH1) (state1Phi θ) -
          braKet (state1Phi θ) twoQubitH1 (state1Phi θ) *
            braKet (state1Phi θ) twoQubitH1 (state1Phi θ)).re) =
        4 * q + 4 * (1 - q) * Real.sin θ ^ 2
    rw [twoQubitH1_sq, braKet_one, braKet_one, inner_self_eq_norm_sq_to_K,
      inner_self_eq_norm_sq_to_K, norm_state0Plus, norm_state1Phi, h0_H1, h1_H1,
      RCLike.ofReal_one, one_pow]
    simp only [mul_zero, sub_zero, Complex.one_re, neg_mul, mul_neg, neg_neg, Complex.sub_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    nlinarith [hsin_sq]
  · change q * (4 * (braKet state0Plus (twoQubitH1 * twoQubitH2) state0Plus -
          braKet state0Plus twoQubitH1 state0Plus * braKet state0Plus twoQubitH2 state0Plus).re) +
        (1 - q) * (4 * (braKet (state1Phi θ) (twoQubitH1 * twoQubitH2) (state1Phi θ) -
          braKet (state1Phi θ) twoQubitH1 (state1Phi θ) *
            braKet (state1Phi θ) twoQubitH2 (state1Phi θ)).re) = 0
    rw [h0_H12, h0_H1, h0_H2, h1_H12, h1_H1, h1_H2]
    simp
  · change q * (4 * (braKet state0Plus (twoQubitH2 * twoQubitH1) state0Plus -
          braKet state0Plus twoQubitH2 state0Plus * braKet state0Plus twoQubitH1 state0Plus).re) +
        (1 - q) * (4 * (braKet (state1Phi θ) (twoQubitH2 * twoQubitH1) (state1Phi θ) -
          braKet (state1Phi θ) twoQubitH2 (state1Phi θ) *
            braKet (state1Phi θ) twoQubitH1 (state1Phi θ)).re) = 0
    rw [← twoQubitExample_hamiltonians_commute, h0_H12, h0_H1, h0_H2, h1_H12, h1_H1, h1_H2]
    simp
  · change q * (4 * (braKet state0Plus (twoQubitH2 * twoQubitH2) state0Plus -
          braKet state0Plus twoQubitH2 state0Plus * braKet state0Plus twoQubitH2 state0Plus).re) +
        (1 - q) * (4 * (braKet (state1Phi θ) (twoQubitH2 * twoQubitH2) (state1Phi θ) -
          braKet (state1Phi θ) twoQubitH2 (state1Phi θ) *
            braKet (state1Phi θ) twoQubitH2 (state1Phi θ)).re) = 4
    rw [twoQubitH2_sq, braKet_one, braKet_one, inner_self_eq_norm_sq_to_K,
      inner_self_eq_norm_sq_to_K, norm_state0Plus, norm_state1Phi, h0_H2, h1_H2,
      RCLike.ofReal_one, one_pow]
    simp only [mul_zero, sub_zero, Complex.one_re]
    ring

/-- **Case-1 discrepancy witness for the two-qubit QFIM** (`main.tex:633-635`):
At `q = 1/2, θ = 0, λ = 0`, the true QFIM is `diag(2, 4)`, whereas `main.tex:633-635` prints
the swapped diagonal matrix `diag(4, 4q + 4(1 - q) sin² θ) = diag(4, 2)`. -/
theorem twoQubitExample_qfim_swap_counterexample :
    (twoQubitModel (1 / 2) (by norm_num) (by norm_num) 0 0).toMetrologyModel.qfim 0 0 = 2 ∧
    (twoQubitModel (1 / 2) (by norm_num) (by norm_num) 0 0).toMetrologyModel.qfim 1 1 = 4 := by
  rw [twoQubitExample_qfim]
  simp [Real.sin_zero]
  norm_num

/-! ### Explicit LMCC basis (`main.tex:642-654`), `λ = 0` optimality, and global counterexample -/

/-- Auxiliary orthonormal basis `{|0+⟩, |1+⟩, |0-⟩, |1-⟩}` of the two-qubit primary system. -/
private def basis0Block : Fin 4 → EuclideanSpace ℂ (Fin 4)
  | ⟨0, _⟩ => state0Plus
  | ⟨1, _⟩ => WithLp.toLp 2 ![0, 0, (Real.sqrt 2 : ℂ)⁻¹, (Real.sqrt 2 : ℂ)⁻¹]
  | ⟨2, _⟩ => WithLp.toLp 2 ![(Real.sqrt 2 : ℂ)⁻¹, -((Real.sqrt 2 : ℂ)⁻¹), 0, 0]
  | ⟨3, _⟩ => WithLp.toLp 2 ![0, 0, (Real.sqrt 2 : ℂ)⁻¹, -((Real.sqrt 2 : ℂ)⁻¹)]

/-- Auxiliary orthonormal basis `{|1,φ⟩, |0,φ_X⟩, |1,φ^⊥⟩, |0,φ_X^⊥⟩}` (`main.tex:656-659`). -/
private def basis1Block (θ : ℝ) : Fin 4 → EuclideanSpace ℂ (Fin 4)
  | ⟨0, _⟩ => state1Phi θ
  | ⟨1, _⟩ => WithLp.toLp 2 ![(Real.sin (θ / 2) : ℂ), (Real.cos (θ / 2) : ℂ), 0, 0]
  | ⟨2, _⟩ => WithLp.toLp 2 ![0, 0, (Real.sin (θ / 2) : ℂ), -((Real.cos (θ / 2) : ℂ))]
  | ⟨3, _⟩ => WithLp.toLp 2 ![-((Real.cos (θ / 2) : ℂ)), (Real.sin (θ / 2) : ℂ), 0, 0]

/-- Unitary mixing of a 4-vector orthonormal block into the explicit primary basis vectors. -/
private def primaryOfBlock (b : Fin 4 → EuclideanSpace ℂ (Fin 4)) :
    Fin 4 → EuclideanSpace ℂ (Fin 4)
  | ⟨0, _⟩ => ((Real.sqrt 3 : ℂ)⁻¹) • (b 0 + (Complex.I * (Real.sqrt 2 : ℂ)) • b 1)
  | ⟨1, _⟩ =>
      ((Real.sqrt 3 : ℂ)⁻¹) •
        (b 0 - (Complex.I * (Real.sqrt 2 : ℂ)⁻¹) • b 1 +
          (Complex.I * Real.sqrt (3 / 2 : ℝ)) • b 2)
  | ⟨2, _⟩ =>
      ((Real.sqrt 3 : ℂ)⁻¹) •
        (b 0 - (Complex.I * (Real.sqrt 2 : ℂ)⁻¹) • b 1 -
          (Complex.I * Real.sqrt (3 / 2 : ℝ)) • b 2)
  | ⟨3, _⟩ => b 3

/-- Explicit 4-vector primary measurement basis `{|e_1^{(a)}⟩, ..., |e_4^{(a)}⟩}` for branch `a`
(`arXiv:2601.21801`, End Matter Eqs. (29)-(36)). -/
def twoQubitPrimaryVec (θ : ℝ) (a : Fin 2) (ν : Fin 4) : EuclideanSpace ℂ (Fin 4) :=
  primaryOfBlock (match a with | ⟨0, _⟩ => basis0Block | ⟨1, _⟩ => basis1Block θ) ν

private theorem basis0Block_orthonormal : Orthonormal ℂ basis0Block := by
  have h2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hne : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hinv : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = 1 / 2 := by
    field_simp [hne]; rw [h2]
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · have hsq : ‖basis0Block i‖ ^ 2 = 1 := by
      have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (basis0Block i)
      rw [inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four] at h
      have h1 : (⟪basis0Block i, basis0Block i⟫_ℂ) = 1 := by
        rw [inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four]
        fin_cases i <;>
          · simp [basis0Block, state0Plus]
            linear_combination 2 * hinv
      have hre := congrArg RCLike.re ((inner_self_eq_norm_sq_to_K (𝕜 :=
        ℂ) (basis0Block i)).symm.trans h1)
      rw [← map_pow, RCLike.ofReal_re, RCLike.one_re] at hre
      exact hre
    nlinarith [norm_nonneg (basis0Block i)]
  · dsimp only
    rw [inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> simp_all [basis0Block, state0Plus]

private theorem basis1Block_orthonormal (θ : ℝ) : Orthonormal ℂ (basis1Block θ) := by
  have hcs : (Real.cos (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ) +
      (Real.sin (θ / 2) : ℂ) * (Real.sin (θ / 2) : ℂ) = 1 := by
    have h1 := Real.cos_sq_add_sin_sq (θ / 2)
    have h2 : ((Real.cos (θ / 2) ^ 2 + Real.sin (θ / 2) ^ 2 : ℝ) : ℂ) = 1 := by exact_mod_cast h1
    simpa [sq] using h2
  have hc_star : star (Real.cos (θ / 2) : ℂ) = (Real.cos (θ / 2) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
  have hs_star : star (Real.sin (θ / 2) : ℂ) = (Real.sin (θ / 2) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · have hsq : ‖basis1Block θ i‖ ^ 2 = 1 := by
      have h1 : ⟪basis1Block θ i, basis1Block θ i⟫_ℂ = 1 := by
        rw [inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four]
        fin_cases i
        · change star (0 : ℂ) * 0 + star (0 : ℂ) * 0 +
              star (Real.cos (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ) +
              star (Real.sin (θ / 2) : ℂ) * (Real.sin (θ / 2) : ℂ) = 1
          rw [star_zero, mul_zero, add_zero, zero_add, hc_star, hs_star, hcs]
        · change star (Real.sin (θ / 2) : ℂ) * (Real.sin (θ / 2) : ℂ) +
              star (Real.cos (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ) +
              star (0 : ℂ) * 0 + star (0 : ℂ) * 0 = 1
          rw [star_zero, mul_zero, add_zero, add_zero, hc_star, hs_star]; linear_combination hcs
        · change star (0 : ℂ) * 0 + star (0 : ℂ) * 0 +
              star (Real.sin (θ / 2) : ℂ) * (Real.sin (θ / 2) : ℂ) +
              star (-(Real.cos (θ / 2) : ℂ)) * (-(Real.cos (θ / 2) : ℂ)) = 1
          rw [star_zero, mul_zero, add_zero, zero_add, star_neg, neg_mul_neg, hc_star, hs_star]
          linear_combination hcs
        · change star (-(Real.cos (θ / 2) : ℂ)) * (-(Real.cos (θ / 2) : ℂ)) +
              star (Real.sin (θ / 2) : ℂ) * (Real.sin (θ / 2) : ℂ) +
              star (0 : ℂ) * 0 + star (0 : ℂ) * 0 = 1
          rw [star_zero, mul_zero, add_zero, add_zero, star_neg, neg_mul_neg, hc_star, hs_star, hcs]
      have hre := congrArg RCLike.re
        ((inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (basis1Block θ i)).symm.trans h1)
      rw [← map_pow, RCLike.ofReal_re, RCLike.one_re] at hre
      exact hre
    nlinarith [norm_nonneg (basis1Block θ i)]
  · dsimp only
    rw [inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> simp_all [basis1Block, state1Phi] <;> ring

/-- For each branch `a ∈ {0, 1}`, the explicit primary vectors `{|e_1^{(a)}⟩, ..., |e_4^{(a)}⟩}`
form an orthonormal family in `ℂ^4`. -/
theorem twoQubitPrimaryVec_orthonormal (θ : ℝ) (a : Fin 2) :
    Orthonormal ℂ (twoQubitPrimaryVec θ a) := by
  have hbase : ∀ (b : Fin 4 → EuclideanSpace ℂ (Fin 4)), Orthonormal ℂ b →
      Orthonormal ℂ (primaryOfBlock b) := by
    intro b hb
    have h2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have h3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    have h2ne : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    have h3ne : (Real.sqrt 3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    have hb_self : ∀ k : Fin 4, ⟪b k, b k⟫_ℂ = 1 := fun k ↦ by
      rw [inner_self_eq_norm_sq_to_K, hb.1 k]; simp
    have hb_orth : ∀ k l : Fin 4, k ≠ l → ⟪b k, b l⟫_ℂ = 0 := fun k l h ↦ hb.2 h
    have hinner : ∀ μ ν : Fin 4, ⟪primaryOfBlock b μ, primaryOfBlock b ν⟫_ℂ =
        if μ = ν then 1 else 0 := by
      intro μ ν
      fin_cases μ <;> fin_cases ν <;>
        simp only [primaryOfBlock, inner_smul_left, inner_smul_right, inner_add_left,
          inner_add_right, inner_sub_left, inner_sub_right, hb_self, hb_orth, ne_eq,
          Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
          not_false_eq_true, map_mul, map_inv₀, Complex.conj_I, Complex.conj_ofReal,
          ↓reduceIte, mul_zero, add_zero, zero_add, sub_zero, zero_sub, mul_one] <;>
        (try simp only [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3), Complex.ofReal_div]
         field_simp [h2ne, h3ne]
         simp only [Complex.I_sq, h2, h3]
         norm_num)
    refine ⟨fun μ ↦ ?_, fun μ ν hne ↦ by dsimp only; rw [hinner μ ν, ite_eq_right hne]⟩
    have h1 := hinner μ μ
    rw [ite_eq_left rfl, inner_self_eq_norm_sq_to_K] at h1
    have hR := congrArg RCLike.re h1
    rw [← map_pow, RCLike.ofReal_re, RCLike.one_re] at hR
    nlinarith [norm_nonneg (primaryOfBlock b μ)]
  fin_cases a
  · exact hbase basis0Block basis0Block_orthonormal
  · exact hbase (basis1Block θ) (basis1Block_orthonormal θ)

/-- Explicit 8-element LMCC orthonormal basis `{|e_ν^{(a)}⟩ ⊗ |a⟩}` of `ℂ^4 ⊗ ℂ^2`
(`arXiv:2601.21801`, End Matter Eqs. (29)-(36)). -/
def twoQubitLMCCVec (θ : ℝ) (idx : Fin (4 * 2)) : EuclideanSpace ℂ (Fin (4 * 2)) :=
  let p := finProdFinEquiv.symm idx
  kronVec (twoQubitPrimaryVec θ p.2 p.1) (EuclideanSpace.single p.2 (1 : ℂ))

/-- The explicit LMCC measurement `{|e_ν^{(a)}⟩ ⊗ |a⟩}` forms an orthonormal basis of `ℂ^8`. -/
theorem twoQubitLMCCVec_orthonormal (θ : ℝ) : Orthonormal ℂ (twoQubitLMCCVec θ) := by
  refine ⟨fun idx ↦ ?_, fun i j hij ↦ ?_⟩
  · dsimp only [twoQubitLMCCVec]
    rw [norm_kronVec, (twoQubitPrimaryVec_orthonormal θ _).1 _]
    simp
  · dsimp only [twoQubitLMCCVec]
    rw [inner_kronVec]
    by_cases ha : (finProdFinEquiv.symm i).2 = (finProdFinEquiv.symm j).2
    · have hν : (finProdFinEquiv.symm i).1 ≠ (finProdFinEquiv.symm j).1 := fun hν ↦
        hij (finProdFinEquiv.symm.injective (Prod.ext hν ha))
      rw [ha, (twoQubitPrimaryVec_orthonormal θ _).2 hν, zero_mul]
    · simp [EuclideanSpace.inner_single_left, ha]

/-- The explicit LMCC measurement packaged as a `RankOnePOVM (Fin (4 * 2)) (4 * 2)`. -/
def twoQubitLMCCPOVM (θ : ℝ) : MetrologyModel.RankOnePOVM (Fin (4 * 2)) (4 * 2) :=
  MetrologyModel.RankOnePOVM.ofOrthonormalBasis
    (OrthonormalBasis.mkOfOrthogonalEqBot (twoQubitLMCCVec_orthonormal θ) (by
      apply Submodule.finrank_eq_zero.mp
      have hadd := Submodule.finrank_add_finrank_orthogonal
        (Submodule.span ℂ (Set.range (twoQubitLMCCVec θ)))
      rw [finrank_span_eq_card (twoQubitLMCCVec_orthonormal θ).linearIndependent,
        Fintype.card_fin, finrank_euclideanSpace_fin] at hadd
      omega))

/-- **Local optimality of the explicit LMCC basis at `λ = (0, 0)`** (`main.tex:637-662`):
For all `q ∈ (0, 1)` and all `θ : ℝ`, the explicit LMCC projective measurement
`{|e_ν^{(a)}⟩ ⊗ |a⟩}` saturates the QCRB of the two-qubit + ancilla state at `λ = (0, 0)`. -/
theorem twoQubitExample_lmcc_optimal_at_zero (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (θ : ℝ) :
    (twoQubitModel q hq0 hq1 θ 0).toMetrologyModel.IsOptimalRankOnePOVM (twoQubitLMCCPOVM θ) := by
  let Q := twoQubitModel q hq0 hq1 θ 0
  have hU0 : twoQubitUnitary 0 = 1 := by
    simp [twoQubitUnitary, Real.cos_zero, Real.sin_zero]
  have hphi0 : Q.phi 0 = basis0Block 0 := by
    change WithLp.toLp 2 (twoQubitUnitary 0 *ᵥ state0Plus.ofLp) = state0Plus
    rw [hU0, Matrix.one_mulVec]
  have hphi1 : Q.phi 1 = basis1Block θ 0 := by
    change WithLp.toLp 2 (twoQubitUnitary 0 *ᵥ (state1Phi θ).ofLp) = state1Phi θ
    rw [hU0, Matrix.one_mulVec]
  have hD0_0 : Q.branchCovDeriv 0 0 = (-Complex.I) • basis0Block 2 := by
    rw [QuasiPureModel.branchCovDeriv_eq_covDeriv, covDeriv_eq_sub]
    change (-Complex.I) • WithLp.toLp 2 (twoQubitH1 *ᵥ (Q.phi 0).ofLp) -
        ⟪Q.phi 0, (-Complex.I) • WithLp.toLp 2 (twoQubitH1 *ᵥ (Q.phi 0).ofLp)⟫_ℂ • Q.phi 0 = _
    rw [hphi0]
    have hmul : WithLp.toLp 2 (twoQubitH1 *ᵥ (basis0Block 0).ofLp) = basis0Block 2 := by
      ext k; fin_cases k <;>
        simp [twoQubitH1, basis0Block, state0Plus, mulVec, dotProduct, Matrix.diagonal]
    rw [hmul, inner_smul_right, basis0Block_orthonormal.2 (by decide), mul_zero, zero_smul,
      sub_zero]
  have hD1_0 : Q.branchCovDeriv 1 0 = (-Complex.I) • basis0Block 1 := by
    rw [QuasiPureModel.branchCovDeriv_eq_covDeriv, covDeriv_eq_sub]
    change (-Complex.I) • WithLp.toLp 2 (twoQubitH2 *ᵥ (Q.phi 0).ofLp) -
        ⟪Q.phi 0, (-Complex.I) • WithLp.toLp 2 (twoQubitH2 *ᵥ (Q.phi 0).ofLp)⟫_ℂ • Q.phi 0 = _
    rw [hphi0]
    have hmul : WithLp.toLp 2 (twoQubitH2 *ᵥ (basis0Block 0).ofLp) = basis0Block 1 := by
      ext k; fin_cases k <;>
        simp [twoQubitH2, basis0Block, state0Plus, mulVec, dotProduct, Fin.sum_univ_four]
    rw [hmul, inner_smul_right, basis0Block_orthonormal.2 (by decide), mul_zero, zero_smul,
      sub_zero]
  have hD0_1 : Q.branchCovDeriv 0 1 = (Complex.I * (Real.sin θ : ℂ)) • basis1Block θ 2 := by
    rw [QuasiPureModel.branchCovDeriv_eq_covDeriv, covDeriv_eq_sub]
    change (-Complex.I) • WithLp.toLp 2 (twoQubitH1 *ᵥ (Q.phi 1).ofLp) -
        ⟪Q.phi 1, (-Complex.I) • WithLp.toLp 2 (twoQubitH1 *ᵥ (Q.phi 1).ofLp)⟫_ℂ • Q.phi 1 = _
    rw [hphi1]
    have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
      have h := Real.sin_two_mul (θ / 2); rwa [show 2 * (θ / 2) = θ by ring] at h
    have hcos : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
      have h := Real.cos_two_mul' (θ / 2); rwa [show 2 * (θ / 2) = θ by ring] at h
    have hinner : ⟪basis1Block θ 0,
        (-Complex.I) • WithLp.toLp 2 (twoQubitH1 *ᵥ (basis1Block θ 0).ofLp)⟫_ℂ =
        Complex.I * (Real.cos θ : ℂ) := by
      rw [inner_smul_right, inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four]
      have hmul : twoQubitH1 *ᵥ (basis1Block θ 0).ofLp =
          ![0, 0, -(Real.cos (θ / 2) : ℂ), (Real.sin (θ / 2) : ℂ)] := by
        ext k; fin_cases k <;>
          simp [twoQubitH1, basis1Block, state1Phi, Matrix.diagonal, mulVec, dotProduct]
      rw [WithLp.ofLp_toLp, hmul]
      change (-Complex.I) * (star (0 : ℂ) * 0 + star (0 : ℂ) * 0 +
          star (Real.cos (θ / 2) : ℂ) * (-(Real.cos (θ / 2) : ℂ)) +
          star (Real.sin (θ / 2) : ℂ) * (Real.sin (θ / 2) : ℂ)) = Complex.I * (Real.cos θ : ℂ)
      rw [star_zero, mul_zero, add_zero, zero_add, Complex.star_def, Complex.conj_ofReal,
        Complex.conj_ofReal, hcos]
      push_cast; ring
    rw [hinner, hsin, hcos]
    ext k
    simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      basis1Block, state1Phi, twoQubitH1, Matrix.diagonal, mulVec, dotProduct, Fin.sum_univ_four]
    have hcs' : Complex.cos ((θ : ℂ) / 2) ^ 2 + Complex.sin ((θ : ℂ) / 2) ^ 2 = 1 :=
      Complex.cos_sq_add_sin_sq _
    fin_cases k
    · simp
    · simp
    · simp
      linear_combination -(Complex.I * Complex.cos ((θ : ℂ) / 2)) * hcs'
    · simp
      linear_combination Complex.I * Complex.sin ((θ : ℂ) / 2) * hcs'
  have hD1_1 : Q.branchCovDeriv 1 1 = (-Complex.I) • basis1Block θ 1 := by
    rw [QuasiPureModel.branchCovDeriv_eq_covDeriv, covDeriv_eq_sub]
    change (-Complex.I) • WithLp.toLp 2 (twoQubitH2 *ᵥ (Q.phi 1).ofLp) -
        ⟪Q.phi 1, (-Complex.I) • WithLp.toLp 2 (twoQubitH2 *ᵥ (Q.phi 1).ofLp)⟫_ℂ • Q.phi 1 = _
    rw [hphi1]
    have hmul : WithLp.toLp 2 (twoQubitH2 *ᵥ (basis1Block θ 0).ofLp) = basis1Block θ 1 := by
      ext k; fin_cases k <;>
        simp [twoQubitH2, basis1Block, state1Phi, mulVec, dotProduct, Fin.sum_univ_four]
    rw [hmul, inner_smul_right, (basis1Block_orthonormal θ).2 (by decide), mul_zero, zero_smul,
      sub_zero]
  have hreal_opt : ∀ (a : Fin 2) (e : EuclideanSpace ℂ (Fin 4)),
      (⟪e, Q.phi a⟫_ℂ).im = 0 →
      (⟪e, Q.branchCovDeriv 0 a⟫_ℂ).im = 0 →
      (⟪e, Q.branchCovDeriv 1 a⟫_ℂ).im = 0 →
      (Q.pureBranch a).IsOutcomeOptimal e := by
    intro a e h0 h1 h2
    rw [MetrologyModel.simultaneous_hollowization_theorem]
    have hconj : ∀ v : EuclideanSpace ℂ (Fin 4), (⟪e, v⟫_ℂ).im = 0 → ⟪v, e⟫_ℂ = ⟪e, v⟫_ℂ := by
      intro v hv; rw [← inner_conj_symm (𝕜 := ℂ)]; exact Complex.conj_eq_iff_im.mpr hv
    have hDi_real : ∀ i : Fin 2, ⟪Q.branchCovDeriv i a, e⟫_ℂ = ⟪e, Q.branchCovDeriv i a⟫_ℂ := by
      intro i
      fin_cases i
      · exact hconj _ h1
      · exact hconj _ h2
    have hphi_real : ⟪Q.phi a, e⟫_ℂ = ⟪e, Q.phi a⟫_ℂ := hconj _ h0
    refine ⟨fun i j _ x y ↦ ?_, fun i x y ↦ ?_⟩
    · fin_cases x; fin_cases y
      rw [MetrologyModel.wOp_eq_sub, MetrologyModel.outerProd_eq_ketBra,
        QuasiPureModel.pureBranch_sld, QuasiPureModel.pureBranch_sld,
        QuasiPureModel.pureBranch_eigvec]
      rw [pureSLD_mul_ketBra (Q.phi_norm a) (Q.inner_branchCovDeriv_eq_zero i a),
        pureSLD_mul_ketBra (Q.phi_norm a) (Q.inner_branchCovDeriv_eq_zero j a),
        Matrix.smul_mul, Matrix.smul_mul,
        ketBra_mul_pureSLD (Q.phi_norm a) (Q.inner_branchCovDeriv_eq_zero j a),
        ketBra_mul_pureSLD (Q.phi_norm a) (Q.inner_branchCovDeriv_eq_zero i a),
        braKet_sub, braKet_smul, braKet_smul, braKet_smul, braKet_smul, braKet_ketBra,
        braKet_ketBra, hDi_real i, hDi_real j]
      ring
    · fin_cases x; fin_cases y
      rw [MetrologyModel.mOp_eq_matComm, matComm_eq_sub, MetrologyModel.outerProd_eq_ketBra,
        QuasiPureModel.pureBranch_sld, QuasiPureModel.pureBranch_eigvec]
      rw [pureSLD_mul_ketBra (Q.phi_norm a) (Q.inner_branchCovDeriv_eq_zero i a),
        ketBra_mul_pureSLD (Q.phi_norm a) (Q.inner_branchCovDeriv_eq_zero i a),
        braKet_sub, braKet_smul, braKet_smul, braKet_ketBra, braKet_ketBra,
        hDi_real i, hphi_real]
      ring
  rw [Q.toMetrologyModel.isOptimalRankOnePOVM_iff]
  intro idx
  have hvec : (twoQubitLMCCPOVM θ).vec idx = twoQubitLMCCVec θ idx := by
    simp [twoQubitLMCCPOVM]
  rw [hvec, twoQubitLMCCVec]
  let p := finProdFinEquiv.symm idx
  change Q.toMetrologyModel.IsOutcomeOptimal (kronVec (twoQubitPrimaryVec θ p.2 p.1) (Q.anc p.2))
  rw [Q.lmcc_isOutcomeOptimal_iff p.2 (twoQubitPrimaryVec θ p.2 p.1)]
  have hbranch_im : ∀ (b : Fin 4 → EuclideanSpace ℂ (Fin 4)) (hb : Orthonormal ℂ b) (ν : Fin 4)
      (c₁ c₂ : ℝ),
      (⟪primaryOfBlock b ν, b 0⟫_ℂ).im = 0 ∧
      (⟪primaryOfBlock b ν, (Complex.I * (c₁ : ℂ)) • b 2⟫_ℂ).im = 0 ∧
      (⟪primaryOfBlock b ν, (Complex.I * (c₂ : ℂ)) • b 1⟫_ℂ).im = 0 := by
    intro b hb ν c₁ c₂
    have hb_self : ∀ k : Fin 4, ⟪b k, b k⟫_ℂ = 1 := fun k ↦ by
      rw [inner_self_eq_norm_sq_to_K, hb.1 k]; simp
    have hb_orth : ∀ k l : Fin 4, k ≠ l → ⟪b k, b l⟫_ℂ = 0 := fun k l h ↦ hb.2 h
    fin_cases ν <;>
      · refine ⟨?_, ?_, ?_⟩ <;>
          simp only [primaryOfBlock, inner_smul_left, inner_smul_right, inner_add_left,
            inner_sub_left, hb_self, hb_orth, ne_eq, Fin.reduceEq, not_false_eq_true, map_mul,
            map_inv₀, Complex.conj_I, Complex.conj_ofReal, mul_zero, zero_mul, add_zero,
            zero_add, sub_zero, zero_sub, mul_one, one_mul, Complex.mul_im, Complex.mul_re,
            Complex.neg_im, Complex.neg_re, Complex.I_im, Complex.I_re, Complex.ofReal_im,
            Complex.ofReal_re, Complex.inv_im, Complex.inv_re, Complex.zero_im] <;>
          ring
  have hnegI : (-Complex.I) = Complex.I * ((-1 : ℝ) : ℂ) := by push_cast; ring
  rcases p with ⟨ν, a⟩
  fin_cases a
  · apply hreal_opt 0 _
    · rw [hphi0]; exact (hbranch_im basis0Block basis0Block_orthonormal ν (-1) (-1)).1
    · rw [hD0_0, hnegI]; exact (hbranch_im basis0Block basis0Block_orthonormal ν (-1) (-1)).2.1
    · rw [hD1_0, hnegI]; exact (hbranch_im basis0Block basis0Block_orthonormal ν (-1) (-1)).2.2
  · apply hreal_opt 1 _
    · rw [hphi1]
      exact (hbranch_im (basis1Block θ) (basis1Block_orthonormal θ) ν (Real.sin θ) (-1)).1
    · rw [hD0_1]
      exact (hbranch_im (basis1Block θ) (basis1Block_orthonormal θ) ν (Real.sin θ) (-1)).2.1
    · rw [hD1_1, hnegI]
      exact (hbranch_im (basis1Block θ) (basis1Block_orthonormal θ) ν (Real.sin θ) (-1)).2.2

/-- **Case-1 discrepancy witness for global optimality of the explicit LMCC basis**
(`main.tex:663-665`):
Although `twoQubitLMCCPOVM θ` is optimal at `λ = (0, 0)`, it does NOT saturate the QCRB globally
for all `λ`: at `q = 1/2, θ = π / 3, λ = (π / 4, 0)`, the outcome `|e_1^{(1)}⟩ ⊗ |1⟩` violates
simultaneous hollowization (`⟨e_1^{(1)} | M_{1,11} | e_1^{(1)}⟩ = i / 4 ≠ 0`), so
`¬ IsOptimalRankOnePOVM`. -/
theorem twoQubitExample_not_globally_optimal :
    let lam : Fin 2 → ℝ := ![Real.pi / 4, 0]
    ¬ ((twoQubitModel (1 / 2) (by norm_num) (by norm_num) (Real.pi / 3) lam).toMetrologyModel
        |>.IsOptimalRankOnePOVM (twoQubitLMCCPOVM (Real.pi / 3))) := by
  intro lam hopt
  let Q := twoQubitModel (1 / 2) (by norm_num) (by norm_num) (Real.pi / 3) lam
  let idx : Fin (4 * 2) := finProdFinEquiv (0, 1)
  have h0 := (Q.toMetrologyModel.isOptimalRankOnePOVM_iff _).mp hopt idx
  have hvec : (twoQubitLMCCPOVM (Real.pi / 3)).vec idx =
      kronVec (twoQubitPrimaryVec (Real.pi / 3) 1 0) (Q.anc 1) := by
    simp [twoQubitLMCCPOVM, twoQubitLMCCVec, idx, Q, twoQubitModel]
  rw [hvec, Q.lmcc_isOutcomeOptimal_iff 1 _,
    MetrologyModel.simultaneous_hollowization_theorem] at h0
  have hM0 := h0.2 0 0 0
  rw [MetrologyModel.mOp_eq_matComm, matComm_eq_sub, MetrologyModel.outerProd_eq_ketBra,
    QuasiPureModel.pureBranch_sld, QuasiPureModel.pureBranch_eigvec] at hM0
  rw [pureSLD_mul_ketBra (Q.phi_norm 1) (Q.inner_branchCovDeriv_eq_zero 0 1),
    ketBra_mul_pureSLD (Q.phi_norm 1) (Q.inner_branchCovDeriv_eq_zero 0 1),
    braKet_sub, braKet_smul, braKet_smul, braKet_ketBra, braKet_ketBra] at hM0
  have hcos_pi6 : Real.cos (Real.pi / 3 / 2) = Real.sqrt 3 / 2 := by
    rw [show Real.pi / 3 / 2 = Real.pi / 6 by ring, Real.cos_pi_div_six]
  have hsin_pi6 : Real.sin (Real.pi / 3 / 2) = 1 / 2 := by
    rw [show Real.pi / 3 / 2 = Real.pi / 6 by ring, Real.sin_pi_div_six]
  have hcos_pi4 : Real.cos (Real.pi / 4) = Real.sqrt 2 / 2 := Real.cos_pi_div_four
  have hsin_pi4 : Real.sin (Real.pi / 4) = Real.sqrt 2 / 2 := Real.sin_pi_div_four
  have h2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have h3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have h3ne : (Real.sqrt 3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  let e1 := twoQubitPrimaryVec (Real.pi / 3) 1 0
  let w : ℂ := ((Real.sqrt 2 : ℂ) / 2) * (1 + Complex.I)
  let wb : ℂ := ((Real.sqrt 2 : ℂ) / 2) * (1 - Complex.I)
  have hphi_eq : Q.phi 1 = WithLp.toLp 2 ![0, 0, w * ((Real.sqrt 3 : ℂ) / 2), wb * (1 / 2)] := by
    ext k
    simp only [Q, twoQubitModel, twoQubitUnitary, state1Phi, lam, Matrix.cons_val_zero,
      Matrix.cons_val_one, Real.cos_zero, Real.sin_zero, hcos_pi4, hsin_pi4,
      hcos_pi6, hsin_pi6, twoQubitH1, twoQubitH2, Matrix.diagonal, Matrix.mul_apply,
      Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, mulVec, dotProduct, Fin.sum_univ_four,
      w, wb]
    fin_cases k <;> simp [Matrix.one_apply] <;> ring
  have hH1_exp : braKet (Q.phi 1) twoQubitH1 (Q.phi 1) = (-1 / 2 : ℂ) := by
    rw [hphi_eq, braKet_eq_inner_mulVec, inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four]
    simp [twoQubitH1, Matrix.diagonal, mulVec, dotProduct, w, wb]
    ring_nf
    simp [Complex.I_sq, h2, h3]
    norm_num
  have hD_eq : Q.branchCovDeriv 0 1 =
      WithLp.toLp 2 ![0, 0, Complex.I * (1 / 2) * w * ((Real.sqrt 3 : ℂ) / 2),
        (-Complex.I) * (3 / 2) * wb * (1 / 2)] := by
    rw [QuasiPureModel.branchCovDeriv_eq_covDeriv, covDeriv_eq_sub]
    change (-Complex.I) • WithLp.toLp 2 (twoQubitH1 *ᵥ (Q.phi 1).ofLp) -
        ⟪Q.phi 1, (-Complex.I) • WithLp.toLp 2 (twoQubitH1 *ᵥ (Q.phi 1).ofLp)⟫_ℂ • Q.phi 1 = _
    rw [inner_smul_right, ← braKet_eq_inner_mulVec, hH1_exp, hphi_eq]
    ext k
    simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      twoQubitH1, Matrix.diagonal, mulVec, dotProduct, Fin.sum_univ_four]
    fin_cases k <;> simp <;> ring
  have hip_phi : ⟪e1, Q.phi 1⟫_ℂ = ((Real.sqrt 2 : ℂ) / (4 * (Real.sqrt 3 : ℂ))) *
      (2 + Complex.I) := by
    rw [hphi_eq, inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four]
    simp [e1, twoQubitPrimaryVec, primaryOfBlock, basis1Block, state1Phi, hcos_pi6, hsin_pi6,
      w, wb]
    field_simp [h3ne]
    ring_nf
    simp [h3]
    ring
  have hip_D : ⟪e1, Q.branchCovDeriv 0 1⟫_ℂ =
      -((3 : ℂ) * (Real.sqrt 2 : ℂ) / (8 * (Real.sqrt 3 : ℂ))) := by
    rw [hD_eq, inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four]
    simp [e1, twoQubitPrimaryVec, primaryOfBlock, basis1Block, state1Phi, hcos_pi6, hsin_pi6,
      w, wb]
    field_simp [h3ne]
    ring_nf
    simp [Complex.I_sq, h3]
    ring
  have hconj_phi : ⟪Q.phi 1, e1⟫_ℂ = star ⟪e1, Q.phi 1⟫_ℂ := (inner_conj_symm (𝕜 := ℂ) _ _).symm
  have hconj_D : ⟪Q.branchCovDeriv 0 1, e1⟫_ℂ = star ⟪e1, Q.branchCovDeriv 0 1⟫_ℂ :=
    (inner_conj_symm (𝕜 := ℂ) _ _).symm
  have hval : (2 : ℂ) * (⟪e1, Q.branchCovDeriv 0 1⟫_ℂ * ⟪Q.phi 1, e1⟫_ℂ) -
      (2 : ℂ) * (⟪e1, Q.phi 1⟫_ℂ * ⟪Q.branchCovDeriv 0 1, e1⟫_ℂ) = Complex.I / 4 := by
    rw [hconj_phi, hconj_D, hip_phi, hip_D]
    simp only [star_neg, star_div₀, star_mul', star_add, Complex.star_def, Complex.conj_I,
      Complex.conj_ofReal, map_ofNat]
    field_simp [h3ne]
    ring_nf
    simp [h2, h3]
    ring
  have hcontra : Complex.I / 4 = 0 := hval.symm.trans hM0
  have him := congrArg Complex.im hcontra
  norm_num at him

end Papers.arxiv_2601_21801
