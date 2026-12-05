module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Klaus Regenauer-Lieb, Francois Nicot, Amir
   Saker, "Topological Foundations of Multi-Field Instabilities in Continua: Part 1: Foundations
   Part 2:Analytical Formulation for 1-D Spin Chains Part 3: Numerical Upscaling",
   arXiv:2607.18995 (v1), https://arxiv.org/abs/2607.18995. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2607_18995.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Null-Space Activation and the Basis-Invariant Gateway Number

Linear null-mode routing, basis-invariant spectral criteria, two-plane Galerkin reduction, and
sharp $N$-channel eigenvalue bounds for the augmented Onsager-Casimir $\mathsf{D} + \mathsf{L}$
system in Part 1 of `arXiv:2607.18995v1`, proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2607.18995».dotProduct_nullVec_skew_mulVec_eq_zero`,
  `Papers.«arxiv-2607.18995».stateSpace_null_orth_decomp`,
  `Papers.«arxiv-2607.18995».hasDerivAt_nullMode_along_augmentedFlow`,
  `Papers.«arxiv-2607.18995».nullMode_const_of_skew_flow`
* `Papers.«arxiv-2607.18995».isGreatest_spectrum_gatewayNumberInv`,
  `Papers.«arxiv-2607.18995».gatewayNumberInv_congruence`,
  `Papers.«arxiv-2607.18995».gatewayNumberInv_smul_one`,
  `Papers.«arxiv-2607.18995».gatewayNumberInv_diagonal_fin_two`
* `Papers.«arxiv-2607.18995».galerkin2D_nullVec_eq_diagonal`,
  `Papers.«arxiv-2607.18995».vmc_galerkin2D_nullVec_counterexample`,
  `Papers.«arxiv-2607.18995».galerkin2D_eq_effOp2D`,
  `Papers.«arxiv-2607.18995».vmc_gatewayNumberBound_lt_one_lt_gatewayNumberInv`,
  `Papers.«arxiv-2607.18995».gatewayNumberInv_eq_gatewayNumberBound_fin_two`,
  `Papers.«arxiv-2607.18995».gatewayNumberInv_bounds`

## Source correspondence

* `Paper1_Foundations.tex` (`arXiv:2607.18995v1`, §5): `\label{sec:activation}`,
  `\label{sec:indirect}`, `\label{sec:gateway_criterion}`, `\label{def:Ginv}`,
  `\label{eq:G_inv_def}`, `\label{eq:gateway_yield}`, `\label{eq:2D_reduced}`,
  `\label{prop:activation}`.
* `Paper1_Foundations_Supplement.tex` (`arXiv:2607.18995v1`, §S6): `\label{app:activation}`,
  `\label{eq:2D_reduced_supp}`, `\label{eq:gateway_number}`.

## Formalization notes

Two localized statement discrepancies in `arXiv:2607.18995v1` are documented with concrete VMC
counterexamples and sharp repairs (see `README.md#formalization-notes`):
1. **Two-plane Galerkin projection (`Paper1_Foundations.tex` lines 691--701;
   `Paper1_Foundations_Supplement.tex` lines 274--287)**: for $\mathbf{v}_0 \in \ker \mathsf{L}$
   ($\mathsf{L}^T = -\mathsf{L}$), $|\mathbf{v}_0^T \mathsf{L} \mathbf{v}_1| = 0$ identically and
   any $\mathsf{D}$-orthogonal $(\mathbf{v}_0, \mathbf{v}_1)$ plane decouples diagonally
   (`galerkin2D_nullVec_eq_diagonal`, `vmc_galerkin2D_nullVec_counterexample`), whereas
   $\mathsf{A}_{\mathrm{eff}}$ arises from any $\mathsf{D}$-conjugate pair $(\mathbf{u}_1,
   \mathbf{u}_2)$ with $\omega = \mathbf{u}_1^T \mathsf{L} \mathbf{u}_2$ (`galerkin2D_eq_effOp2D`).
2. **Comparison between $\mathcal{G}_{\mathrm{inv}}$ and $\mathcal{G}$
   (`Paper1_Foundations_Supplement.tex` lines 290--297)**: $\mathcal{G}_{\mathrm{inv}} =
   \mathcal{G}$ holds for all $2 \times 2$ pairs (`gatewayNumberInv_eq_gatewayNumberBound_fin_two`),
   whereas for $N = 3$ with $\mathsf{D} = \mathrm{diag}(1, 1, 100)$ and $\mathsf{L}_{VMC}(1, 1)$
   one has $\mathcal{G} = 1/50 < 1 < 101/100 = \mathcal{G}_{\mathrm{inv}}$
   (`vmc_gatewayNumberBound_lt_one_lt_gatewayNumberInv`); the sharp general bounds are proved in
   `gatewayNumberInv_bounds`.
-/

public section

namespace Papers.arxiv_2607_18995
open Matrix
open scoped MatrixOrder

/-! ### 1. Indirect Two-Step Activation Mechanism -/

/-- Direct skew-symmetric projection onto $\mathbf{v}_0 \in \ker \mathsf{L}$ vanishes identically:
$\mathbf{v}_0^T \mathsf{L} \mathbf{x} = 0$ for every $\mathbf{x}$. -/
theorem dotProduct_nullVec_skew_mulVec_eq_zero {N : ℕ} {L : Matrix (Fin N) (Fin N) ℝ}
    {v₀ : Fin N → ℝ} (hL : Lᵀ = -L) (hv₀ : L *ᵥ v₀ = 0) (x : Fin N → ℝ) :
    dotProduct v₀ (L *ᵥ x) = 0 := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hL, neg_mulVec, hv₀, neg_zero, zero_dotProduct]

/-- Orthogonal decomposition $\mathbf{X} = x_0 \hat{\mathbf{v}}_0 + \mathbf{X}_\perp$ along a unit
null vector $\hat{\mathbf{v}}_0 \in \ker \mathsf{L}$, reducing $\hat{\mathbf{v}}_0^T (\mathsf{D} +
\mathsf{L}) \mathbf{X}$ to self-damping plus $\hat{\mathbf{v}}_0^T \mathsf{D}\mathbf{X}_\perp$. -/
theorem stateSpace_null_orth_decomp {N : ℕ} (D : Matrix (Fin N) (Fin N) ℝ)
    {L : Matrix (Fin N) (Fin N) ℝ} {v₀ : Fin N → ℝ} (hL : Lᵀ = -L) (hv₀ : L *ᵥ v₀ = 0)
    (hunit : dotProduct v₀ v₀ = 1) (X : Fin N → ℝ) :
    let x₀ := dotProduct v₀ X
    let Xperp := X - x₀ • v₀
    X = x₀ • v₀ + Xperp ∧ dotProduct v₀ Xperp = 0 ∧
      dotProduct v₀ ((D + L) *ᵥ X) = x₀ * dotProduct v₀ (D *ᵥ v₀) + dotProduct v₀ (D *ᵥ Xperp) := by
  intro x₀ Xperp
  have hsplit : X = x₀ • v₀ + Xperp := by simp [Xperp]
  refine ⟨hsplit, ?_, ?_⟩
  · simp only [Xperp, dotProduct_sub, dotProduct_smul, smul_eq_mul, hunit, mul_one]; ring
  · rw [add_mulVec, dotProduct_add, dotProduct_nullVec_skew_mulVec_eq_zero hL hv₀ X, add_zero]
    conv_lhs => rw [hsplit]
    rw [mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul]

/-- Along any differentiable trajectory of $\dot{\mathbf{x}} = -(\mathsf{D} + \mathsf{L})
\mathbf{x}$, the null-mode amplitude $x_0(t) = \mathbf{v}_0^T \mathbf{x}(t)$ evolves at rate
$-\mathbf{v}_0^T \mathsf{D} \mathbf{x}(t)$, depending exclusively on $\mathsf{D}$. -/
theorem hasDerivAt_nullMode_along_augmentedFlow {N : ℕ} {D L : Matrix (Fin N) (Fin N) ℝ}
    {v₀ : Fin N → ℝ} {x : ℝ → Fin N → ℝ} {t : ℝ} (hL : Lᵀ = -L) (hv₀ : L *ᵥ v₀ = 0)
    (hx : HasDerivAt x (-((D + L) *ᵥ x t)) t) :
    HasDerivAt (fun s ↦ dotProduct v₀ (x s)) (-dotProduct v₀ (D *ᵥ x t)) t := by
  have hsum : HasDerivAt (fun s ↦ ∑ i : Fin N, v₀ i * x s i)
      (∑ i : Fin N, v₀ i * (-((D + L) *ᵥ x t)) i) t :=
    HasDerivAt.fun_sum fun i _ ↦ (hasDerivAt_pi.mp hx i).const_mul (v₀ i)
  have hval : (∑ i : Fin N, v₀ i * (-((D + L) *ᵥ x t)) i) = -dotProduct v₀ (D *ᵥ x t) := by
    change dotProduct v₀ (-((D + L) *ᵥ x t)) = -dotProduct v₀ (D *ᵥ x t)
    rw [dotProduct_neg, add_mulVec, dotProduct_add,
      dotProduct_nullVec_skew_mulVec_eq_zero hL hv₀ (x t), add_zero]
  exact hval ▸ hsum

/-- When $\mathsf{D} = \mathbf{0}$, the null-mode amplitude $\mathbf{v}_0^T \mathbf{x}(t)$ is
constant along $\dot{\mathbf{x}} = -\mathsf{L}\mathbf{x}$. -/
theorem nullMode_const_of_skew_flow {N : ℕ} {L : Matrix (Fin N) (Fin N) ℝ} {v₀ : Fin N → ℝ}
    {x : ℝ → Fin N → ℝ} (hL : Lᵀ = -L) (hv₀ : L *ᵥ v₀ = 0)
    (hx : ∀ t, HasDerivAt x (-(L *ᵥ x t)) t) (t : ℝ) :
    dotProduct v₀ (x t) = dotProduct v₀ (x 0) := by
  have hd : ∀ s, HasDerivAt (fun u ↦ dotProduct v₀ (x u)) 0 s := fun s ↦ by
    have h0 : HasDerivAt x (-(((0 : Matrix (Fin N) (Fin N) ℝ) + L) *ᵥ x s)) s := by simpa using hx s
    simpa using hasDerivAt_nullMode_along_augmentedFlow hL hv₀ h0
  exact is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t 0

/-! ### 2. Basis-Invariant Gateway Number -/

section GatewayNumber
open scoped Matrix.Norms.L2Operator

/-- Spectral characterization of $\mathcal{G}_{\mathrm{inv}}$ as the greatest point of the real
spectrum of $\mathsf{D}^{-1/2} \mathsf{L} \mathsf{D}^{-1} \mathsf{L}^T \mathsf{D}^{-1/2}$. -/
theorem isGreatest_spectrum_gatewayNumberInv {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {D : Matrix n n ℝ} (hD : D.PosDef) (L : Matrix n n ℝ) :
    IsGreatest (spectrum ℝ (hD.invSqrt * L * D⁻¹ * Lᵀ * hD.invSqrt)) (gatewayNumberInv hD L) := by
  let B : Matrix n n ℝ := hD.invSqrt * L * hD.invSqrt
  have hspec := Matrix.isGreatest_spectrum_conjTranspose_mul_self Bᴴ
  have hnorm : ‖Bᴴ‖ ^ 2 = gatewayNumberInv hD L := by
    rw [l2_opNorm_conjTranspose, gatewayNumberInv_def]
  have hBH : Bᴴ = hD.invSqrt * Lᵀ * hD.invSqrt := by
    rw [conjTranspose_eq_transpose_of_trivial]
    simp only [B, transpose_mul, hD.isSymm_invSqrt.eq, Matrix.mul_assoc]
  have hmat : (Bᴴ)ᴴ * Bᴴ = hD.invSqrt * L * D⁻¹ * Lᵀ * hD.invSqrt := by
    rw [conjTranspose_conjTranspose, hBH]
    calc (hD.invSqrt * L * hD.invSqrt) * (hD.invSqrt * Lᵀ * hD.invSqrt)
        = hD.invSqrt * L * (hD.invSqrt * hD.invSqrt) * Lᵀ * hD.invSqrt := by
          simp only [Matrix.mul_assoc]
      _ = hD.invSqrt * L * D⁻¹ * Lᵀ * hD.invSqrt := by rw [hD.invSqrt_mul_invSqrt]
  rwa [hmat, hnorm] at hspec

/-- Invertible congruence $\mathsf{P}^T \mathsf{D} \mathsf{P}$ preserves positive definiteness. -/
theorem posDef_transpose_mul_mul {n : Type*} [Fintype n] [DecidableEq n] {D P : Matrix n n ℝ}
    (hD : D.PosDef) (hP : IsUnit P.det) : (Pᵀ * D * P).PosDef := by
  have hinj : Function.Injective P.mulVec := fun x y hxy ↦ by
    calc x = P⁻¹ *ᵥ (P *ᵥ x) := by rw [mulVec_mulVec, nonsing_inv_mul P hP, one_mulVec]
      _ = y := by rw [hxy, mulVec_mulVec, nonsing_inv_mul P hP, one_mulVec]
  simpa only [conjTranspose_eq_transpose_of_trivial] using hD.conjTranspose_mul_mul_same hinj

private theorem l2_opNorm_orthogonal_conj {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℝ} (hU₁ : Uᵀ * U = 1) (hU₂ : U * Uᵀ = 1) (M : Matrix n n ℝ) :
    ‖Uᵀ * M * U‖ = ‖M‖ := by
  let u : unitary (Matrix n n ℝ) := ⟨U, by
    rw [Unitary.mem_iff, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
    exact ⟨hU₁, hU₂⟩⟩
  change ‖((star u : unitary (Matrix n n ℝ)) : Matrix n n ℝ) * M * (u : Matrix n n ℝ)‖ = ‖M‖
  rw [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]

/-- Basis invariance of $\mathcal{G}_{\mathrm{inv}}$ under invertible congruence
$(\mathsf{D}, \mathsf{L}) \mapsto (\mathsf{P}^T \mathsf{D} \mathsf{P},
\mathsf{P}^T \mathsf{L} \mathsf{P})$. -/
theorem gatewayNumberInv_congruence {n : Type*} [Fintype n] [DecidableEq n] {D : Matrix n n ℝ}
    (hD : D.PosDef) (L P : Matrix n n ℝ) (hP : IsUnit P.det)
    (hD' : (Pᵀ * D * P).PosDef := posDef_transpose_mul_mul hD hP) :
    gatewayNumberInv hD' (Pᵀ * L * P) = gatewayNumberInv hD L := by
  let S : Matrix n n ℝ := CFC.sqrt D
  have hSS : S * S = D := CFC.sqrt_mul_sqrt_self D hD.posSemidef.nonneg
  have hST : Sᵀ = S := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg D)).isHermitian.eq
  let U : Matrix n n ℝ := S * P * hD'.invSqrt
  have hUT : Uᵀ = hD'.invSqrt * Pᵀ * S := by
    simp only [U, transpose_mul, hD'.isSymm_invSqrt.eq, hST, Matrix.mul_assoc]
  have hU₁ : Uᵀ * U = 1 := by
    calc Uᵀ * U = hD'.invSqrt * (Pᵀ * (S * S) * P) * hD'.invSqrt := by
          rw [hUT]; simp only [U, Matrix.mul_assoc]
      _ = 1 := by rw [hSS]; exact hD'.invSqrt_mul_self_mul_invSqrt
  have hconj : hD'.invSqrt * (Pᵀ * L * P) * hD'.invSqrt =
      Uᵀ * (hD.invSqrt * L * hD.invSqrt) * U := by
    rw [hUT]
    calc hD'.invSqrt * (Pᵀ * L * P) * hD'.invSqrt
        = hD'.invSqrt * Pᵀ * (S * hD.invSqrt) * L * ((hD.invSqrt * S) * P * hD'.invSqrt) := by
          rw [hD.sqrt_mul_invSqrt, hD.invSqrt_mul_sqrt]
          simp only [Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
      _ = (hD'.invSqrt * Pᵀ * S) * (hD.invSqrt * L * hD.invSqrt) * (S * P * hD'.invSqrt) := by
          simp only [Matrix.mul_assoc]
  rw [gatewayNumberInv_def, gatewayNumberInv_def, hconj,
    l2_opNorm_orthogonal_conj hU₁ (mul_eq_one_comm.mp hU₁)]

/-- Scalar multiple $d \mathbf{I}$ of the identity matrix is positive definite for $d > 0$. -/
theorem posDef_smul_one {n : Type*} [DecidableEq n] {d : ℝ} (hd : 0 < d) :
    (d • (1 : Matrix n n ℝ)).PosDef := by
  have hdiag : d • (1 : Matrix n n ℝ) = diagonal (fun _ ↦ d) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  exact hdiag ▸ PosDef.diagonal fun _ ↦ hd

/-- Isotropic evaluation: when $\mathsf{D} = d \mathbf{I}$ ($d > 0$), $\mathcal{G}_{\mathrm{inv}}
= \|\mathsf{L}\|_2^2 / d^2$. -/
theorem gatewayNumberInv_smul_one {n : Type*} [Fintype n] [DecidableEq n] {d : ℝ} (hd : 0 < d)
    (L : Matrix n n ℝ) (hD : (d • (1 : Matrix n n ℝ)).PosDef := posDef_smul_one hd) :
    gatewayNumberInv hD L = ‖L‖ ^ 2 / d ^ 2 := by
  have hd0 : d ≠ 0 := hd.ne'
  have hd_inv : (d • (1 : Matrix n n ℝ))⁻¹ = d⁻¹ • (1 : Matrix n n ℝ) :=
    inv_eq_left_inv (by rw [smul_mul_smul_comm, inv_mul_cancel₀ hd0, one_smul, Matrix.mul_one])
  let U : Matrix n n ℝ := Real.sqrt d • hD.invSqrt
  have hUT : Uᵀ = U := by simp [U, hD.isSymm_invSqrt.eq]
  have hUU : U * U = 1 := by
    rw [smul_mul_smul_comm, Real.mul_self_sqrt hd.le, hD.invSqrt_mul_invSqrt, hd_inv, smul_smul,
      mul_inv_cancel₀ hd0, one_smul]
  have hrel : Uᵀ * L * U = d • (hD.invSqrt * L * hD.invSqrt) := by
    simp only [hUT, U, smul_mul_assoc, mul_smul_comm, smul_smul, Real.mul_self_sqrt hd.le]
  have hU₁ : Uᵀ * U = 1 := by rw [hUT, hUU]
  have hU₂ : U * Uᵀ = 1 := by rw [hUT, hUU]
  have hnorm : ‖L‖ = d * ‖hD.invSqrt * L * hD.invSqrt‖ := by
    rw [← l2_opNorm_orthogonal_conj hU₁ hU₂ L, hrel, norm_smul, Real.norm_of_nonneg hd.le]
  rw [gatewayNumberInv_def, hnorm, mul_pow, mul_div_cancel_left₀ _ (pow_ne_zero 2 hd0)]

private theorem l2_opNorm_sq_eq_det_of_skew_fin_two {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : Mᵀ = -M) : ‖M‖ ^ 2 = M.det := by
  have h00 : M 0 0 = 0 := by have h : M 0 0 = -M 0 0 := congr_fun (congr_fun hM 0) 0; linarith
  have h11 : M 1 1 = 0 := by have h : M 1 1 = -M 1 1 := congr_fun (congr_fun hM 1) 1; linarith
  have h10 : M 1 0 = -M 0 1 := congr_fun (congr_fun hM 0) 1
  have hgram : Mᴴ * M = diagonal (fun _ : Fin 2 ↦ M 0 1 ^ 2) := by
    rw [conjTranspose_eq_transpose_of_trivial, hM]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, h00, h11, h10] <;> ring
  have hnorm : ‖M‖ ^ 2 = M 0 1 ^ 2 := by
    rw [sq, ← l2_opNorm_conjTranspose_mul_self, hgram, l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (sq_nonneg _)).mpr fun _ ↦
      by rw [Real.norm_of_nonneg (sq_nonneg _)]) ?_
    have hle := norm_le_pi_norm (fun _ : Fin 2 ↦ M 0 1 ^ 2) 0
    rwa [Real.norm_of_nonneg (sq_nonneg _)] at hle
  rw [hnorm, det_fin_two, h00, h11, h10]; ring

private theorem gatewayNumberInv_eq_det_div_det_fin_two {D L : Matrix (Fin 2) (Fin 2) ℝ}
    (hD : D.PosDef) (hL : Lᵀ = -L) : gatewayNumberInv hD L = L.det / D.det := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := hD.invSqrt * L * hD.invSqrt
  have hM : Mᵀ = -M := by
    simp only [M, transpose_mul, hD.isSymm_invSqrt.eq, hL, mul_neg, neg_mul, Matrix.mul_assoc]
  rw [gatewayNumberInv_def, l2_opNorm_sq_eq_det_of_skew_fin_two hM]
  calc M.det = (hD.invSqrt * hD.invSqrt).det * L.det := by simp [M, det_mul]; ring
    _ = L.det / D.det := by
      rw [hD.invSqrt_mul_invSqrt, det_nonsing_inv, Ring.inverse_eq_inv', div_eq_inv_mul]

/-- Anisotropic $2 \times 2$ evaluation: for $\mathsf{D} = \mathrm{diag}(d_{\min}, d_{\max})$
($d_{\min}, d_{\max} > 0$) and $\mathsf{L} = \begin{pmatrix} 0 & \omega \\ -\omega & 0
\end{pmatrix}$, $\mathcal{G}_{\mathrm{inv}} = \omega^2 / (d_{\min} d_{\max})$. -/
theorem gatewayNumberInv_diagonal_fin_two {dMin dMax : ℝ} (hdMin : 0 < dMin) (hdMax : 0 < dMax)
    (ω : ℝ) (hD : (diagonal ![dMin, dMax]).PosDef :=
      PosDef.diagonal fun i ↦ by fin_cases i <;> assumption) :
    gatewayNumberInv hD (Matrix.of ![![0, ω], ![-ω, 0]]) = ω ^ 2 / (dMin * dMax) := by
  have hL : (Matrix.of ![![0, ω], ![-ω, 0]])ᵀ = -Matrix.of ![![0, ω], ![-ω, 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [gatewayNumberInv_eq_det_div_det_fin_two hD hL, det_fin_two, det_diagonal, Fin.prod_univ_two]
  simp; ring
end GatewayNumber

/-! ### 3. Two-Plane Galerkin Reduction and $N$-Channel Spectral Bounds -/

private theorem galerkin2D_apply {N : ℕ} (u₀ u₁ : Fin N → ℝ) (A : Matrix (Fin N) (Fin N) ℝ)
    (i j : Fin 2) :
    (Matrix.of ![u₀, u₁] * A * (Matrix.of ![u₀, u₁])ᵀ) i j =
      dotProduct (![u₀, u₁] i) (A *ᵥ (![u₀, u₁] j)) := by
  change ∑ k, (∑ l, ![u₀, u₁] i l * A l k) * ![u₀, u₁] j k =
    ∑ l, ![u₀, u₁] i l * ∑ k, A l k * ![u₀, u₁] j k
  simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]; exact Finset.sum_comm

/-- Statement Discrepancy 1 (general null-plane decoupling): for $\mathbf{v}_0 \in \ker \mathsf{L}$
($\mathsf{L}^T = -\mathsf{L}$), symmetric $\mathsf{D}$, and $\mathbf{v}_1^T \mathsf{D}
\mathbf{v}_0 = 0$, $|\mathbf{v}_0^T \mathsf{L} \mathbf{v}_1| = 0$ and the $2 \times 2$ Galerkin
restriction on $(\mathbf{v}_0, \mathbf{v}_1)$ is diagonal. -/
theorem galerkin2D_nullVec_eq_diagonal {N : ℕ} {D L : Matrix (Fin N) (Fin N) ℝ}
    {v₀ v₁ : Fin N → ℝ} (hD : D.IsSymm) (hL : Lᵀ = -L) (hv₀ : L *ᵥ v₀ = 0)
    (horth : dotProduct v₁ (D *ᵥ v₀) = 0) :
    |dotProduct v₀ (L *ᵥ v₁)| = 0 ∧
      Matrix.of ![v₀, v₁] * (D + L) * (Matrix.of ![v₀, v₁])ᵀ =
        diagonal ![dotProduct v₀ (D *ᵥ v₀), dotProduct v₁ (D *ᵥ v₁)] := by
  have hL01 : dotProduct v₀ (L *ᵥ v₁) = 0 := dotProduct_nullVec_skew_mulVec_eq_zero hL hv₀ v₁
  have hL10 : dotProduct v₁ (L *ᵥ v₀) = 0 := by rw [hv₀, dotProduct_zero]
  have hD01 : dotProduct v₀ (D *ᵥ v₁) = 0 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hD.eq, dotProduct_comm, horth]
  refine ⟨by rw [hL01, abs_zero], ?_⟩
  ext i j; rw [galerkin2D_apply]; fin_cases i <;> fin_cases j <;>
    simp [add_mulVec, dotProduct_add, dotProduct_mulVec_self_eq_zero_of_skew hL, hD01, hL01, horth,
      hL10]

/-- Concrete $N = 3$ VMC instantiation of Statement Discrepancy 1 on `vmcContactMatrix 1 1` and
`vmcNullVec 1 1`. -/
theorem vmc_galerkin2D_nullVec_counterexample {D : Matrix (Fin 3) (Fin 3) ℝ} (hD : D.IsSymm)
    {v₁ : Fin 3 → ℝ} (horth : dotProduct v₁ (D *ᵥ vmcNullVec 1 1) = 0) :
    vmcContactMatrix 1 1 ≠ 0 ∧ vmcContactMatrix 1 1 *ᵥ vmcNullVec 1 1 = 0 ∧
      dotProduct (vmcNullVec 1 1) (vmcNullVec 1 1) = 1 ∧
      |dotProduct (vmcNullVec 1 1) (vmcContactMatrix 1 1 *ᵥ v₁)| = 0 ∧
      Matrix.of ![vmcNullVec 1 1, v₁] * (D + vmcContactMatrix 1 1) *
          (Matrix.of ![vmcNullVec 1 1, v₁])ᵀ =
        diagonal ![dotProduct (vmcNullVec 1 1) (D *ᵥ vmcNullVec 1 1), dotProduct v₁ (D *ᵥ v₁)] := by
  have hne : vmcContactMatrix 1 1 ≠ 0 := fun h0 ↦ by
    have h01 := congr_fun (congr_fun h0 0) 1
    rw [vmcContactMatrix_def, vmcSkewFull_def] at h01; simp at h01
  have hv0 : vmcContactMatrix 1 1 *ᵥ vmcNullVec 1 1 = 0 := by
    ext i; rw [vmcContactMatrix_def, vmcSkewFull_def]
    fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_three]
  have hunit : dotProduct (vmcNullVec 1 1) (vmcNullVec 1 1) = 1 := by
    simp only [dotProduct, Fin.sum_univ_three, vmcNullVec_zero, vmcNullVec_one, vmcNullVec_two]
    rw [show (1 : ℝ) ^ 2 + 1 ^ 2 = 2 by norm_num]
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have : Real.sqrt 2 ≠ 0 := by positivity
    field_simp; linarith
  have hgal := galerkin2D_nullVec_eq_diagonal hD (transpose_vmcContactMatrix 1 1) hv0 horth
  exact ⟨hne, hv0, hunit, hgal.1, hgal.2⟩

/-- Sharp repair for the $2 \times 2$ Galerkin reduction: for any $\mathsf{D}$-conjugate pair
$(\mathbf{u}_1, \mathbf{u}_2)$, the Galerkin restriction of $\mathsf{D} + \mathsf{L}$ equals
`effOp2D` with $\omega = \mathbf{u}_1^T \mathsf{L} \mathbf{u}_2$. -/
theorem galerkin2D_eq_effOp2D {N : ℕ} {D L : Matrix (Fin N) (Fin N) ℝ} {u₁ u₂ : Fin N → ℝ}
    (hD : D.IsSymm) (hL : Lᵀ = -L) (horth : dotProduct u₁ (D *ᵥ u₂) = 0) :
    Matrix.of ![u₁, u₂] * (D + L) * (Matrix.of ![u₁, u₂])ᵀ =
      effOp2D (dotProduct u₁ (D *ᵥ u₁)) (dotProduct u₂ (D *ᵥ u₂)) (dotProduct u₁ (L *ᵥ u₂)) := by
  have hD21 : dotProduct u₂ (D *ᵥ u₁) = 0 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hD.eq, dotProduct_comm, horth]
  have hL21 : dotProduct u₂ (L *ᵥ u₁) = -dotProduct u₁ (L *ᵥ u₂) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hL, neg_mulVec, neg_dotProduct, dotProduct_comm]
  rw [effOp2D_def]; ext i j; rw [galerkin2D_apply]; fin_cases i <;> fin_cases j <;>
    simp [add_mulVec, dotProduct_add, dotProduct_mulVec_self_eq_zero_of_skew hL, horth, hD21, hL21]

section GatewayBounds
open scoped Matrix.Norms.L2Operator

private theorem mem_spectrum_real_iff_det_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (μ : ℝ) :
    μ ∈ spectrum ℝ M ↔ (algebraMap ℝ (Matrix n n ℝ) μ - M).det = 0 := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Classical.not_not]

private theorem minEig_and_maxEig_diagonal {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (d : n → ℝ) (hD : (diagonal d).IsHermitian) :
    minEig hD = Finset.univ.inf' Finset.univ_nonempty d ∧
      maxEig hD = Finset.univ.sup' Finset.univ_nonempty d := by
  have hrange : Set.range hD.eigenvalues = Set.range d := by
    rw [← hD.spectrum_real_eq_range_eigenvalues]; ext μ; rw [mem_spectrum_real_iff_det_eq_zero]
    have hdiag : algebraMap ℝ (Matrix n n ℝ) μ - diagonal d = diagonal (fun i ↦ μ - d i) := by
      ext i j; by_cases hij : i = j <;> simp [Algebra.algebraMap_eq_smul_one, hij]
    rw [hdiag, det_diagonal, Finset.prod_eq_zero_iff]; simp [sub_eq_zero, eq_comm]
  rw [minEig_def, maxEig_def]
  refine ⟨le_antisymm (Finset.le_inf' _ _ fun i _ ↦ ?_) (Finset.le_inf' _ _ fun i _ ↦ ?_),
    le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) (Finset.sup'_le _ _ fun i _ ↦ ?_)⟩
  · obtain ⟨j, hj⟩ : d i ∈ Set.range hD.eigenvalues := hrange ▸ ⟨i, rfl⟩
    exact hj ▸ Finset.inf'_le _ (Finset.mem_univ j)
  · obtain ⟨j, hj⟩ : hD.eigenvalues i ∈ Set.range d := hrange ▸ ⟨i, rfl⟩
    exact hj ▸ Finset.inf'_le _ (Finset.mem_univ j)
  · obtain ⟨j, hj⟩ : hD.eigenvalues i ∈ Set.range d := hrange ▸ ⟨i, rfl⟩
    exact hj ▸ Finset.le_sup' _ (Finset.mem_univ j)
  · obtain ⟨j, hj⟩ : d i ∈ Set.range hD.eigenvalues := hrange ▸ ⟨i, rfl⟩
    exact hj ▸ Finset.le_sup' _ (Finset.mem_univ j)

/-- Statement Discrepancy 2 ($N = 3$ VMC counterexample): for $\mathsf{D} = \mathrm{diag}(1, 1,
100)$ and $\mathsf{L} = \mathsf{L}_{VMC}(1, 1)$, $\mathcal{G} = 1/50 < 1 < 101/100 =
\mathcal{G}_{\mathrm{inv}}$, refuting $\mathcal{G}_{\mathrm{inv}} \le \mathcal{G}$. -/
theorem vmc_gatewayNumberBound_lt_one_lt_gatewayNumberInv :
    let D : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![1, 1, 100]
    let hD : D.PosDef := PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
    gatewayNumberBound hD.isHermitian (vmcContactMatrix 1 1) = 1 / 50 ∧
      gatewayNumberInv hD (vmcContactMatrix 1 1) = 101 / 100 ∧
      gatewayNumberBound hD.isHermitian (vmcContactMatrix 1 1) < 1 ∧
      1 < gatewayNumberInv hD (vmcContactMatrix 1 1) := by
  intro D hD; let L := vmcContactMatrix 1 1
  have hminmax := minEig_and_maxEig_diagonal ![1, 1, 100] hD.isHermitian
  have hmin : minEig hD.isHermitian = 1 := hminmax.1.trans (le_antisymm
    (Finset.inf'_le ![1, 1, 100] (Finset.mem_univ (0 : Fin 3)))
    (Finset.le_inf' _ _ fun i _ ↦ by fin_cases i <;> norm_num))
  have hmax : maxEig hD.isHermitian = 100 := hminmax.2.trans (le_antisymm
    (Finset.sup'_le _ _ fun i _ ↦ by fin_cases i <;> norm_num)
    (Finset.le_sup' ![1, 1, 100] (Finset.mem_univ (2 : Fin 3))))
  have hnormL : ‖L‖ ^ 2 = 2 := by
    have hgr := Matrix.isGreatest_spectrum_conjTranspose_mul_self L
    have hLL : Lᴴ * L = Matrix.of ![![1, 0, -1], ![0, 2, 0], ![-1, 0, 1]] := by
      rw [conjTranspose_eq_transpose_of_trivial]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [L, vmcContactMatrix_def, vmcSkewFull_def, Matrix.mul_apply,
          Fin.sum_univ_three]; norm_num
    have hdetL (μ : ℝ) :
        (algebraMap ℝ (Matrix (Fin 3) (Fin 3) ℝ) μ - Lᴴ * L).det = μ * (μ - 2) ^ 2 := by
      rw [hLL, det_fin_three]; simp [Algebra.algebraMap_eq_smul_one]; ring
    have hle : 2 ≤ ‖L‖ ^ 2 := hgr.2 (by rw [mem_spectrum_real_iff_det_eq_zero, hdetL]; ring)
    have hmemN := (mem_spectrum_real_iff_det_eq_zero (Lᴴ * L) (‖L‖ ^ 2)).mp hgr.1
    rw [hdetL] at hmemN
    rcases mul_eq_zero.mp hmemN with h0 | h2; · linarith
    · linarith [sq_eq_zero_iff.mp h2]
  have hG : gatewayNumberBound hD.isHermitian L = 1 / 50 := by
    rw [gatewayNumberBound_def, hnormL, hmin, hmax]; norm_num
  have hGinv : gatewayNumberInv hD L = 101 / 100 := by
    have hgr := isGreatest_spectrum_gatewayNumberInv hD L
    let K := hD.invSqrt * L * D⁻¹ * Lᵀ * hD.invSqrt
    have hDinv : D⁻¹ = diagonal ![1, 1, 1 / 100] :=
      inv_eq_left_inv (by ext i j; fin_cases i <;> fin_cases j <;> simp [D])
    have hLDL : L * D⁻¹ * Lᵀ = Matrix.of ![![1, 0, -1], ![0, 101 / 100, 0], ![-1, 0, 1]] := by
      rw [hDinv]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [L, vmcContactMatrix_def, vmcSkewFull_def, Matrix.mul_apply, vecMul, dotProduct,
          Fin.sum_univ_three]; norm_num
    have hdetK (μ : ℝ) : μ ∈ spectrum ℝ K ↔ 100 * μ * (μ - 101 / 100) ^ 2 = 0 := by
      rw [mem_spectrum_real_iff_det_eq_zero]
      have hfac : algebraMap ℝ (Matrix (Fin 3) (Fin 3) ℝ) μ - K =
          hD.invSqrt * (μ • D - L * D⁻¹ * Lᵀ) * hD.invSqrt := by
        calc algebraMap ℝ (Matrix (Fin 3) (Fin 3) ℝ) μ - K
            = μ • (hD.invSqrt * D * hD.invSqrt) - K := by
              rw [hD.invSqrt_mul_self_mul_invSqrt, Algebra.algebraMap_eq_smul_one]
          _ = hD.invSqrt * (μ • D - L * D⁻¹ * Lᵀ) * hD.invSqrt := by
              simp only [K, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
                Matrix.mul_assoc]
      have hunitS : hD.invSqrt.det ≠ 0 :=
        isUnit_iff_ne_zero.mp (hD.invSqrt.isUnit_iff_isUnit_det.mp hD.isUnit_invSqrt)
      rw [hfac, det_mul, det_mul, mul_eq_zero, mul_eq_zero]
      simp only [hunitS, or_false, false_or]
      rw [show (μ • D - L * D⁻¹ * Lᵀ).det = 100 * μ * (μ - 101 / 100) ^ 2 by
        rw [hLDL, det_fin_three]; simp [D]; ring]
    have hle : 101 / 100 ≤ gatewayNumberInv hD L := hgr.2 (by rw [hdetK]; ring)
    rcases mul_eq_zero.mp ((hdetK (gatewayNumberInv hD L)).mp hgr.1) with h0 | h101
    · rcases mul_eq_zero.mp h0 with hc | hm; · norm_num at hc
      · linarith
    · linarith [sq_eq_zero_iff.mp h101]
  exact ⟨hG, hGinv, by linarith, by linarith⟩

/-- Exact $N = 2$ equality: for every $2 \times 2$ positive definite $\mathsf{D}$ and
skew-symmetric $\mathsf{L}$, $\mathcal{G}_{\mathrm{inv}}(\mathsf{D}, \mathsf{L}) =
\mathcal{G}(\mathsf{D}, \mathsf{L})$. -/
theorem gatewayNumberInv_eq_gatewayNumberBound_fin_two {D L : Matrix (Fin 2) (Fin 2) ℝ}
    (hD : D.PosDef) (hL : Lᵀ = -L) :
    gatewayNumberInv hD L = gatewayNumberBound hD.isHermitian L := by
  rw [gatewayNumberInv_eq_det_div_det_fin_two hD hL, gatewayNumberBound_def,
    l2_opNorm_sq_eq_det_of_skew_fin_two hL]; congr 1
  let e := hD.isHermitian.eigenvalues
  have hdet : D.det = e 0 * e 1 := by
    rw [hD.isHermitian.det_eq_prod_eigenvalues, Fin.prod_univ_two]; rfl
  have hmin : minEig hD.isHermitian = min (e 0) (e 1) := by
    rw [minEig_def]; exact le_antisymm
      (le_min (Finset.inf'_le e (Finset.mem_univ 0)) (Finset.inf'_le e (Finset.mem_univ 1)))
      (Finset.le_inf' _ _ fun i _ ↦ by
        fin_cases i <;> [exact min_le_left _ _; exact min_le_right _ _])
  have hmax : maxEig hD.isHermitian = max (e 0) (e 1) := by
    rw [maxEig_def]; exact le_antisymm
      (Finset.sup'_le _ _ fun i _ ↦ by
        fin_cases i <;> [exact le_max_left _ _; exact le_max_right _ _])
      (max_le (Finset.le_sup' e (Finset.mem_univ 0)) (Finset.le_sup' e (Finset.mem_univ 1)))
  rw [hdet, hmin, hmax]
  rcases le_total (e 0) (e 1) with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h, mul_comm]

/-- Sharp universal $N$-channel eigenvalue bounds on $\mathcal{G}_{\mathrm{inv}}(\mathsf{D},
\mathsf{L})$. -/
theorem gatewayNumberInv_bounds {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {D : Matrix n n ℝ} (hD : D.PosDef) (L : Matrix n n ℝ) :
    0 < minEig hD.isHermitian ∧ minEig hD.isHermitian ≤ maxEig hD.isHermitian ∧
      ‖L‖ ^ 2 / maxEig hD.isHermitian ^ 2 ≤ gatewayNumberInv hD L ∧
      gatewayNumberInv hD L ≤ ‖L‖ ^ 2 / minEig hD.isHermitian ^ 2 ∧
      ‖L‖ ^ 2 / minEig hD.isHermitian ^ 2 =
        (maxEig hD.isHermitian / minEig hD.isHermitian) * gatewayNumberBound hD.isHermitian L := by
  have hmin_pos : 0 < minEig hD.isHermitian := by
    rw [minEig_def, Finset.lt_inf'_iff]; exact fun i _ ↦ hD.eigenvalues_pos i
  have hmin_le_max : minEig hD.isHermitian ≤ maxEig hD.isHermitian := by
    let i₀ : n := Classical.arbitrary n; rw [minEig_def, maxEig_def]
    exact (Finset.inf'_le _ (Finset.mem_univ i₀)).trans (Finset.le_sup' _ (Finset.mem_univ i₀))
  have hmax_pos : 0 < maxEig hD.isHermitian := hmin_pos.trans_le hmin_le_max
  let S : Matrix n n ℝ := CFC.sqrt D
  have hSH : Sᴴ = S := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg D)).isHermitian.eq
  have hSS : S * S = D := CFC.sqrt_mul_sqrt_self D hD.posSemidef.nonneg
  have hnormD : ‖D‖ = maxEig hD.isHermitian := by
    rw [hD.isHermitian.l2_opNorm_eq_norm_eigenvalues]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg hmax_pos.le).mpr fun i ↦ ?_) ?_
    · rw [Real.norm_of_nonneg (hD.eigenvalues_pos i).le, maxEig_def]
      exact Finset.le_sup' _ (Finset.mem_univ i)
    · rw [maxEig_def]; refine Finset.sup'_le _ _ fun i _ ↦ ?_
      have hle := norm_le_pi_norm hD.isHermitian.eigenvalues i
      rwa [Real.norm_of_nonneg (hD.eigenvalues_pos i).le] at hle
  have hnormS : ‖S‖ ^ 2 = maxEig hD.isHermitian := by
    rw [sq, ← l2_opNorm_conjTranspose_mul_self, hSH, hSS, hnormD]
  have hnormR : ‖hD.invSqrt‖ ^ 2 = (minEig hD.isHermitian)⁻¹ := by
    have hgr := Matrix.isGreatest_spectrum_conjTranspose_mul_self hD.invSqrt
    rw [conjTranspose_eq_transpose_of_trivial, hD.isSymm_invSqrt.eq, hD.invSqrt_mul_invSqrt] at hgr
    have hspec_inv (μ : ℝ) (hμ : μ ≠ 0) : μ ∈ spectrum ℝ D⁻¹ ↔ μ⁻¹ ∈ spectrum ℝ D := by
      rw [mem_spectrum_real_iff_det_eq_zero, mem_spectrum_real_iff_det_eq_zero]
      have hfac : -(μ⁻¹ • D) * (algebraMap ℝ (Matrix n n ℝ) μ - D⁻¹) =
          algebraMap ℝ (Matrix n n ℝ) μ⁻¹ - D := by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, Matrix.mul_sub,
          neg_mul, neg_mul, sub_neg_eq_add, smul_mul_smul_comm, Matrix.mul_one, inv_mul_cancel₀ hμ,
          one_smul, smul_mul_assoc, mul_nonsing_inv _ (D.isUnit_iff_isUnit_det.mp hD.isUnit)]
        abel
      have hdet0 : (-(μ⁻¹ • D)).det ≠ 0 := by
        rw [det_neg, det_smul]
        exact mul_ne_zero (pow_ne_zero _ (by norm_num))
          (mul_ne_zero (pow_ne_zero _ (inv_ne_zero hμ)) hD.det_pos.ne')
      rw [← hfac, det_mul, mul_eq_zero, or_iff_right hdet0]
    obtain ⟨i_min, _, hi_min⟩ :=
      Finset.exists_mem_eq_inf' Finset.univ_nonempty hD.isHermitian.eigenvalues
    have hmem_min : (minEig hD.isHermitian)⁻¹ ∈ spectrum ℝ D⁻¹ := by
      rw [hspec_inv _ (inv_ne_zero hmin_pos.ne'), inv_inv,
        hD.isHermitian.spectrum_real_eq_range_eigenvalues]
      exact ⟨i_min, hi_min.symm.trans (minEig_def hD.isHermitian).symm⟩
    have hle1 : (minEig hD.isHermitian)⁻¹ ≤ ‖hD.invSqrt‖ ^ 2 := hgr.2 hmem_min
    have hposR : 0 < ‖hD.invSqrt‖ ^ 2 := (inv_pos.mpr hmin_pos).trans_le hle1
    obtain ⟨j, hj⟩ := hD.isHermitian.spectrum_real_eq_range_eigenvalues ▸
      (hspec_inv _ hposR.ne').mp hgr.1
    have hj_ge : minEig hD.isHermitian ≤ (‖hD.invSqrt‖ ^ 2)⁻¹ :=
      hj ▸ minEig_def hD.isHermitian ▸ Finset.inf'_le _ (Finset.mem_univ j)
    exact le_antisymm ((le_inv_comm₀ hposR hmin_pos).mpr hj_ge) hle1
  let M : Matrix n n ℝ := hD.invSqrt * L * hD.invSqrt
  have hsubmul (A B : Matrix n n ℝ) : ‖A * B * A‖ ≤ ‖A‖ ^ 2 * ‖B‖ := by
    calc ‖A * B * A‖ ≤ (‖A‖ * ‖B‖) * ‖A‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ = ‖A‖ ^ 2 * ‖B‖ := by ring
  have hupper : gatewayNumberInv hD L ≤ ‖L‖ ^ 2 / minEig hD.isHermitian ^ 2 := by
    rw [gatewayNumberInv_def]
    calc ‖M‖ ^ 2 ≤ (‖hD.invSqrt‖ ^ 2 * ‖L‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg M) (hsubmul hD.invSqrt L) 2
      _ = ‖L‖ ^ 2 / minEig hD.isHermitian ^ 2 := by rw [hnormR]; ring
  have hlower : ‖L‖ ^ 2 / maxEig hD.isHermitian ^ 2 ≤ gatewayNumberInv hD L := by
    have hL_eq : L = S * M * S := by
      calc L = (S * hD.invSqrt) * L * (hD.invSqrt * S) := by
            rw [hD.sqrt_mul_invSqrt, hD.invSqrt_mul_sqrt, Matrix.one_mul, Matrix.mul_one]
        _ = S * M * S := by simp only [M, Matrix.mul_assoc]
    rw [gatewayNumberInv_def, div_le_iff₀ (pow_pos hmax_pos 2)]
    calc ‖L‖ ^ 2 ≤ (‖S‖ ^ 2 * ‖M‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg L) (hL_eq ▸ hsubmul S M) 2
      _ = ‖M‖ ^ 2 * maxEig hD.isHermitian ^ 2 := by rw [hnormS]; ring
  refine ⟨hmin_pos, hmin_le_max, hlower, hupper, ?_⟩
  rw [gatewayNumberBound_def]; have := hmin_pos.ne'; have := hmax_pos.ne'; field_simp
end GatewayBounds

end Papers.arxiv_2607_18995
