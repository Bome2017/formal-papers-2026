module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Vo Phi Son, Van-Dinh Nguyen,
Nhan Thanh Nguyen, Tuan-Vu Truong, and Symeon Shatzinotas (S. Chatzinotas),
"Performance Analysis and Sensing-Aware Resource Allocation for Full-Duplex
Massive MIMO ISCC Networks", arXiv:2610.10598 (v1),
https://arxiv.org/abs/2610.10598. Original paper copyright (c) 2026 the
author(s), licensed under Creative Commons Attribution 4.0 International
(CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2610_10598/README.md.
-/

public import Papers.arxiv_2610_10598.SystemModel
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Exact Fisher Information Matrix and Schur-Complement CRLB Analysis

Formalizes Section III-B.2 (Eqs. (19)–(32), Theorem 2) of Vo Phi Son et al.,
*Performance Analysis and Sensing-Aware Resource Allocation for Full-Duplex Massive MIMO ISCC
Networks* (`main_1stSubmission.tex`, `arXiv:2610.10598v1`):
1. Exact angular derivatives (`HasDerivAt`) of centered UPA steering vectors and $\boldsymbol{G}$.
2. Exact 4x4 real Fisher information matrix $\boldsymbol{J}_{\boldsymbol{\omega}}$ from
   Slepian–Bangs Eq. (19) (`\label{eq:fisher_information_matrix}`, line 194) and its
   factorization $\Psi\rho\tilde{\boldsymbol{C}}$.
3. Exact 2x2 Schur complement and 4x4 block inverse $\boldsymbol{J}_{\boldsymbol{\omega}}^{-1}$
   (sharp repair of Eq. (28) `\label{eq:equip_FIM}` and Theorem 2).
4. Paper Eq. (28) and Theorem 2 formulas (Eqs. (29)–(32)), $2 \times 2$ counterexample
   showing Theorem 2 strictly underestimates both true CRLBs, and alignment coincidence under
   zero cross FIM terms.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2610_10598

open scoped BigOperators Matrix ComplexConjugate

/-! ### Part 1: Exact Angular Derivatives of UPA Steering Vectors and Target Response Matrix -/

section AngularDerivs

variable (N_h N_v N_rh N_rv N_th N_tv : ℕ) (θ φ : ℝ)

/-- Azimuth partial derivative of the horizontal UPA steering vector. -/
noncomputable def upaSteeringHorizDerivTheta (n : Fin N_h) : ℂ :=
  Complex.I * Real.pi * centeredArrayOffset N_h n * (Real.cos θ * Real.sin φ) *
    upaSteeringHoriz N_h θ φ n
theorem upaSteeringHorizDerivTheta_def (n : Fin N_h) : upaSteeringHorizDerivTheta N_h θ φ n =
    Complex.I * Real.pi * centeredArrayOffset N_h n * (Real.cos θ * Real.sin φ) *
      upaSteeringHoriz N_h θ φ n := by rfl
/-- Elevation partial derivative of the horizontal UPA steering vector. -/
noncomputable def upaSteeringHorizDerivPhi (n : Fin N_h) : ℂ :=
  Complex.I * Real.pi * centeredArrayOffset N_h n * (Real.sin θ * Real.cos φ) *
    upaSteeringHoriz N_h θ φ n
theorem upaSteeringHorizDerivPhi_def (n : Fin N_h) : upaSteeringHorizDerivPhi N_h θ φ n =
    Complex.I * Real.pi * centeredArrayOffset N_h n * (Real.sin θ * Real.cos φ) *
      upaSteeringHoriz N_h θ φ n := by rfl
/-- Elevation partial derivative of the vertical UPA steering vector. -/
noncomputable def upaSteeringVertDerivPhi (q : Fin N_v) : ℂ :=
  -(Complex.I * Real.pi * centeredArrayOffset N_v q * Real.sin φ) * upaSteeringVert N_v φ q
theorem upaSteeringVertDerivPhi_def (q : Fin N_v) : upaSteeringVertDerivPhi N_v φ q =
    -(Complex.I * Real.pi * centeredArrayOffset N_v q * Real.sin φ) *
      upaSteeringVert N_v φ q := by rfl
/-- Azimuth partial derivative $\dot{\boldsymbol{a}}_{\mathtt{b},\theta}(\theta,\phi)$. -/
noncomputable def upaSteeringVecDerivTheta (p : Fin N_h × Fin N_v) : ℂ :=
  Complex.I * Real.pi * centeredArrayOffset N_h p.1 * (Real.cos θ * Real.sin φ) *
    upaSteeringVec N_h N_v θ φ p
theorem upaSteeringVecDerivTheta_def (p : Fin N_h × Fin N_v) :
    upaSteeringVecDerivTheta N_h N_v θ φ p = Complex.I * Real.pi * centeredArrayOffset N_h p.1 *
      (Real.cos θ * Real.sin φ) * upaSteeringVec N_h N_v θ φ p := by rfl
/-- Elevation partial derivative $\dot{\boldsymbol{a}}_{\mathtt{b},\phi}(\theta,\phi)$. -/
noncomputable def upaSteeringVecDerivPhi (p : Fin N_h × Fin N_v) : ℂ :=
  Complex.I * Real.pi * (centeredArrayOffset N_h p.1 * (Real.sin θ * Real.cos φ) -
      centeredArrayOffset N_v p.2 * Real.sin φ) * upaSteeringVec N_h N_v θ φ p
theorem upaSteeringVecDerivPhi_def (p : Fin N_h × Fin N_v) :
    upaSteeringVecDerivPhi N_h N_v θ φ p = Complex.I * Real.pi *
      (centeredArrayOffset N_h p.1 * (Real.sin θ * Real.cos φ) -
        centeredArrayOffset N_v p.2 * Real.sin φ) * upaSteeringVec N_h N_v θ φ p := by rfl

private theorem hasDerivAt_exp_I_ofReal {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * (f t : ℂ)))
      (Complex.I * (f' : ℂ) * Complex.exp (Complex.I * (f x : ℂ))) x := by
  convert (hf.ofReal_comp.const_mul Complex.I).cexp using 1; ring
private theorem hasDerivAt_star {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t : ℝ ↦ star (f t)) (star f') x := by
  simpa [Complex.star_def, Function.comp_def] using
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x hf
/-- Exact $\theta$-derivative of `upaSteeringHoriz`. -/
theorem hasDerivAt_upaSteeringHoriz_theta (n : Fin N_h) :
    HasDerivAt (fun θ' : ℝ ↦ upaSteeringHoriz N_h θ' φ n)
      (upaSteeringHorizDerivTheta N_h θ φ n) θ := by
  convert hasDerivAt_exp_I_ofReal (((Real.hasDerivAt_sin θ).mul_const (Real.sin φ)).const_mul
    (Real.pi * centeredArrayOffset N_h n)) using 1
  · ext θ'; rw [upaSteeringHoriz_def]; congr 1; push_cast; ring
  · rw [upaSteeringHorizDerivTheta_def, upaSteeringHoriz_def]; simp only [Complex.ofReal_mul]
    exact congrArg₂ (· * ·) (by ring) (congrArg Complex.exp (by ring))
/-- Exact $\phi$-derivative of `upaSteeringHoriz`. -/
theorem hasDerivAt_upaSteeringHoriz_phi (n : Fin N_h) :
    HasDerivAt (fun φ' : ℝ ↦ upaSteeringHoriz N_h θ φ' n)
      (upaSteeringHorizDerivPhi N_h θ φ n) φ := by
  convert hasDerivAt_exp_I_ofReal (((Real.hasDerivAt_sin φ).const_mul (Real.sin θ)).const_mul
    (Real.pi * centeredArrayOffset N_h n)) using 1
  · ext φ'; rw [upaSteeringHoriz_def]; congr 1; push_cast; ring
  · rw [upaSteeringHorizDerivPhi_def, upaSteeringHoriz_def]; simp only [Complex.ofReal_mul]
    exact congrArg₂ (· * ·) (by ring) (congrArg Complex.exp (by ring))
/-- Exact $\phi$-derivative of `upaSteeringVert`. -/
theorem hasDerivAt_upaSteeringVert_phi (q : Fin N_v) :
    HasDerivAt (fun φ' : ℝ ↦ upaSteeringVert N_v φ' q)
      (upaSteeringVertDerivPhi N_v φ q) φ := by
  convert hasDerivAt_exp_I_ofReal
    ((Real.hasDerivAt_cos φ).const_mul (Real.pi * centeredArrayOffset N_v q)) using 1
  · ext φ'; rw [upaSteeringVert_def]; congr 1; push_cast; ring
  · rw [upaSteeringVertDerivPhi_def, upaSteeringVert_def]
    simp only [Complex.ofReal_mul, Complex.ofReal_neg]
    exact congrArg₂ (· * ·) (by ring) (congrArg Complex.exp (by ring))
/-- Exact $\theta$-derivative of `upaSteeringVec`. -/
theorem hasDerivAt_upaSteeringVec_theta (p : Fin N_h × Fin N_v) :
    HasDerivAt (fun θ' : ℝ ↦ upaSteeringVec N_h N_v θ' φ p)
      (upaSteeringVecDerivTheta N_h N_v θ φ p) θ := by
  convert (hasDerivAt_upaSteeringHoriz_theta N_h θ φ p.1).mul_const
    (upaSteeringVert N_v φ p.2) using 1
  · ext θ'; rw [upaSteeringVec_def]
  · rw [upaSteeringHorizDerivTheta_def, upaSteeringVecDerivTheta_def, upaSteeringVec_def]; ring
/-- Exact $\phi$-derivative of `upaSteeringVec`. -/
theorem hasDerivAt_upaSteeringVec_phi (p : Fin N_h × Fin N_v) :
    HasDerivAt (fun φ' : ℝ ↦ upaSteeringVec N_h N_v θ φ' p)
      (upaSteeringVecDerivPhi N_h N_v θ φ p) φ := by
  convert (hasDerivAt_upaSteeringHoriz_phi N_h θ φ p.1).fun_mul
    (hasDerivAt_upaSteeringVert_phi N_v φ p.2) using 1
  · ext φ'; rw [upaSteeringVec_def]
  · rw [upaSteeringHorizDerivPhi_def, upaSteeringVertDerivPhi_def,
      upaSteeringVecDerivPhi_def, upaSteeringVec_def]; ring

local notation "ar_" => upaSteeringVec N_rh N_rv θ φ
local notation "at_" => upaSteeringVec N_th N_tv θ φ
local notation "arθ" => upaSteeringVecDerivTheta N_rh N_rv θ φ
local notation "atθ" => upaSteeringVecDerivTheta N_th N_tv θ φ
local notation "arφ" => upaSteeringVecDerivPhi N_rh N_rv θ φ
local notation "atφ" => upaSteeringVecDerivPhi N_th N_tv θ φ

/-- Azimuth partial derivative $\dot{\boldsymbol{G}}_\theta$ (Sec. III-B.2, line 213). -/
noncomputable def targetResponseDerivTheta : Matrix (Fin N_rh × Fin N_rv) (Fin N_th × Fin N_tv) ℂ :=
  fun r t ↦ arθ r * star (at_ t) + ar_ r * star (atθ t)
theorem targetResponseDerivTheta_def : targetResponseDerivTheta N_rh N_rv N_th N_tv θ φ =
    fun r t ↦ arθ r * star (at_ t) + ar_ r * star (atθ t) := by rfl
@[simp] theorem targetResponseDerivTheta_apply (r : Fin N_rh × Fin N_rv) (t : Fin N_th × Fin N_tv) :
    targetResponseDerivTheta N_rh N_rv N_th N_tv θ φ r t =
      arθ r * star (at_ t) + ar_ r * star (atθ t) := by rfl
/-- Elevation partial derivative $\dot{\boldsymbol{G}}_\phi$ (Sec. III-B.2, line 213). -/
noncomputable def targetResponseDerivPhi : Matrix (Fin N_rh × Fin N_rv) (Fin N_th × Fin N_tv) ℂ :=
  fun r t ↦ arφ r * star (at_ t) + ar_ r * star (atφ t)
theorem targetResponseDerivPhi_def : targetResponseDerivPhi N_rh N_rv N_th N_tv θ φ =
    fun r t ↦ arφ r * star (at_ t) + ar_ r * star (atφ t) := by rfl
@[simp] theorem targetResponseDerivPhi_apply (r : Fin N_rh × Fin N_rv) (t : Fin N_th × Fin N_tv) :
    targetResponseDerivPhi N_rh N_rv N_th N_tv θ φ r t =
      arφ r * star (at_ t) + ar_ r * star (atφ t) := by rfl
/-- Entrywise azimuth derivative of `targetResponseMatrix` equals `targetResponseDerivTheta`. -/
theorem hasDerivAt_targetResponseMatrix_theta (r : Fin N_rh × Fin N_rv) (t : Fin N_th × Fin N_tv) :
    HasDerivAt (fun θ' : ℝ ↦ targetResponseMatrix N_rh N_rv N_th N_tv θ' φ r t)
      (targetResponseDerivTheta N_rh N_rv N_th N_tv θ φ r t) θ := by
  convert (hasDerivAt_upaSteeringVec_theta N_rh N_rv θ φ r).fun_mul
    (hasDerivAt_star (hasDerivAt_upaSteeringVec_theta N_th N_tv θ φ t)) using 1
  · ext θ'; rw [targetResponseMatrix_apply]
  · rw [targetResponseDerivTheta_apply]
/-- Entrywise elevation derivative of `targetResponseMatrix` equals `targetResponseDerivPhi`. -/
theorem hasDerivAt_targetResponseMatrix_phi (r : Fin N_rh × Fin N_rv) (t : Fin N_th × Fin N_tv) :
    HasDerivAt (fun φ' : ℝ ↦ targetResponseMatrix N_rh N_rv N_th N_tv θ φ' r t)
      (targetResponseDerivPhi N_rh N_rv N_th N_tv θ φ r t) φ := by
  convert (hasDerivAt_upaSteeringVec_phi N_rh N_rv θ φ r).fun_mul
    (hasDerivAt_star (hasDerivAt_upaSteeringVec_phi N_th N_tv θ φ t)) using 1
  · ext φ'; rw [targetResponseMatrix_apply]
  · rw [targetResponseDerivPhi_apply]

end AngularDerivs

/-! ### Part 2: Exact 4x4 Fisher Information Matrix (Slepian–Bangs) -/

/-- Power-dependent radar FIM factor $\Psi = 2L / (I^{\mathtt{up}} + \sigma_{\mathtt{rad}}^2)$. -/
noncomputable def radarSnrScale (L : ℕ) (I_up σ_rad_sq : ℝ) : ℝ := 2 * (L : ℝ) / (I_up + σ_rad_sq)
theorem radarSnrScale_def (L : ℕ) (I_up σ_rad_sq : ℝ) :
    radarSnrScale L I_up σ_rad_sq = 2 * (L : ℝ) / (I_up + σ_rad_sq) := by rfl
theorem radarSnrScale_pos {L : ℕ} {I_up σ_rad_sq : ℝ}
    (hL : 0 < L) (hden : 0 < I_up + σ_rad_sq) : 0 < radarSnrScale L I_up σ_rad_sq :=
  div_pos (mul_pos two_pos (Nat.cast_pos.mpr hL)) hden

/-- Rank-one trace identity $\mathrm{Tr}(\boldsymbol{A}\boldsymbol{w}\boldsymbol{w}^{\mathtt{H}}
\boldsymbol{B}^{\mathtt{H}}) = (\boldsymbol{B}\boldsymbol{w})^{\mathtt{H}}
(\boldsymbol{A}\boldsymbol{w})$. -/
theorem trace_mul_vecMulVec_conjTranspose_eq_dotProduct
    {Idx_r Idx_t : Type*} [Fintype Idx_r] [Fintype Idx_t]
    (A B : Matrix Idx_r Idx_t ℂ) (w : Idx_t → ℂ) :
    (A * Matrix.vecMulVec w (star w) * B.conjTranspose).trace =
      star (B.mulVec w) ⬝ᵥ A.mulVec w := by
  unfold Matrix.trace Matrix.diag dotProduct
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.conjTranspose_apply,
    Matrix.mulVec, dotProduct, Pi.star_apply, star_sum, star_mul']
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun t₂ _ ↦ ?_
  rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun t₁ _ ↦ by ring

/-- Real part of $\mathrm{Tr}(\boldsymbol{A}\boldsymbol{w}\boldsymbol{w}^{\mathtt{H}}
\boldsymbol{A}^{\mathtt{H}})$ equals $\|\boldsymbol{A}\boldsymbol{w}\|^2$. -/
theorem re_trace_mul_vecMulVec_self_conjTranspose_eq_sum_norm_sq
    {Idx_r Idx_t : Type*} [Fintype Idx_r] [Fintype Idx_t]
    (A : Matrix Idx_r Idx_t ℂ) (w : Idx_t → ℂ) :
    ((A * Matrix.vecMulVec w (star w) * A.conjTranspose).trace).re =
      ∑ r : Idx_r, ‖A.mulVec w r‖ ^ 2 := by
  rw [trace_mul_vecMulVec_conjTranspose_eq_dotProduct]; unfold dotProduct; rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.ofReal_re]

private theorem im_trace_mul_vecMulVec_self_conjTranspose_eq_zero
    {Idx_r Idx_t : Type*} [Fintype Idx_r] [Fintype Idx_t]
    (A : Matrix Idx_r Idx_t ℂ) (w : Idx_t → ℂ) :
    ((A * Matrix.vecMulVec w (star w) * A.conjTranspose).trace).im = 0 := by
  rw [trace_mul_vecMulVec_conjTranspose_eq_dotProduct]; unfold dotProduct; rw [Complex.im_sum]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.ofReal_im]

section FimEntries

variable (N_rh N_rv N_th N_tv : ℕ) (α : ℂ) (θ φ : ℝ) (w_tilde : Fin N_th × Fin N_tv → ℂ)

local notation "G₀" => targetResponseMatrix N_rh N_rv N_th N_tv θ φ
local notation "G_θ" => targetResponseDerivTheta N_rh N_rv N_th N_tv θ φ
local notation "G_φ" => targetResponseDerivPhi N_rh N_rv N_th N_tv θ φ
local notation "R_w" => Matrix.vecMulVec w_tilde (star w_tilde)

/-- Dimensionless azimuth FIM entry $\tilde{c}_{\theta\theta}(\tilde{\boldsymbol{w}})$. -/
noncomputable def fimCThetaTheta : ℝ := ‖α‖ ^ 2 * ((G_θ * R_w * G_θᴴ).trace).re
theorem fimCThetaTheta_def :
    fimCThetaTheta N_rh N_rv N_th N_tv α θ φ w_tilde = ‖α‖ ^ 2 * ((G_θ * R_w * G_θᴴ).trace).re :=
  by rfl
theorem fimCThetaTheta_eq_sum_norm_sq : fimCThetaTheta N_rh N_rv N_th N_tv α θ φ w_tilde =
    ‖α‖ ^ 2 * ∑ r : Fin N_rh × Fin N_rv, ‖Matrix.mulVec G_θ w_tilde r‖ ^ 2 := by
  rw [fimCThetaTheta_def, re_trace_mul_vecMulVec_self_conjTranspose_eq_sum_norm_sq]
/-- Dimensionless elevation FIM entry $\tilde{c}_{\phi\phi}(\tilde{\boldsymbol{w}})$. -/
noncomputable def fimCPhiPhi : ℝ := ‖α‖ ^ 2 * ((G_φ * R_w * G_φᴴ).trace).re
theorem fimCPhiPhi_def :
    fimCPhiPhi N_rh N_rv N_th N_tv α θ φ w_tilde = ‖α‖ ^ 2 * ((G_φ * R_w * G_φᴴ).trace).re :=
  by rfl
theorem fimCPhiPhi_eq_sum_norm_sq : fimCPhiPhi N_rh N_rv N_th N_tv α θ φ w_tilde =
    ‖α‖ ^ 2 * ∑ r : Fin N_rh × Fin N_rv, ‖Matrix.mulVec G_φ w_tilde r‖ ^ 2 := by
  rw [fimCPhiPhi_def, re_trace_mul_vecMulVec_self_conjTranspose_eq_sum_norm_sq]
/-- Dimensionless azimuth-elevation cross FIM entry $\tilde{c}_{\theta\phi}$. -/
noncomputable def fimCThetaPhi : ℝ := ‖α‖ ^ 2 * ((G_θ * R_w * G_φᴴ).trace).re
theorem fimCThetaPhi_def :
    fimCThetaPhi N_rh N_rv N_th N_tv α θ φ w_tilde = ‖α‖ ^ 2 * ((G_θ * R_w * G_φᴴ).trace).re :=
  by rfl
theorem fimCThetaPhi_eq_re_dotProduct : fimCThetaPhi N_rh N_rv N_th N_tv α θ φ w_tilde =
    ‖α‖ ^ 2 * (star (Matrix.mulVec G_φ w_tilde) ⬝ᵥ Matrix.mulVec G_θ w_tilde).re := by
  rw [fimCThetaPhi_def, trace_mul_vecMulVec_conjTranspose_eq_dotProduct]
/-- Dimensionless reflection-coefficient FIM scalar $\tilde{c}_{\alpha\alpha}$. -/
noncomputable def fimCAlphaAlpha : ℝ := ((G₀ * R_w * G₀ᴴ).trace).re
theorem fimCAlphaAlpha_def :
    fimCAlphaAlpha N_rh N_rv N_th N_tv θ φ w_tilde = ((G₀ * R_w * G₀ᴴ).trace).re := by rfl
theorem fimCAlphaAlpha_eq_sum_norm_sq : fimCAlphaAlpha N_rh N_rv N_th N_tv θ φ w_tilde =
    ∑ r : Fin N_rh × Fin N_rv, ‖Matrix.mulVec G₀ w_tilde r‖ ^ 2 := by
  rw [fimCAlphaAlpha_def, re_trace_mul_vecMulVec_self_conjTranspose_eq_sum_norm_sq]
/-- Dimensionless $(\theta, \Re\alpha)$ cross FIM entry. -/
noncomputable def fimCThetaAlphaRe : ℝ := (star α * (G₀ * R_w * G_θᴴ).trace).re
theorem fimCThetaAlphaRe_def : fimCThetaAlphaRe N_rh N_rv N_th N_tv α θ φ w_tilde =
    (star α * (G₀ * R_w * G_θᴴ).trace).re := by rfl
/-- Dimensionless $(\theta, \Im\alpha)$ cross FIM entry. -/
noncomputable def fimCThetaAlphaIm : ℝ := (star α * (G₀ * R_w * G_θᴴ).trace * Complex.I).re
theorem fimCThetaAlphaIm_def : fimCThetaAlphaIm N_rh N_rv N_th N_tv α θ φ w_tilde =
    (star α * (G₀ * R_w * G_θᴴ).trace * Complex.I).re := by rfl
/-- Dimensionless $(\phi, \Re\alpha)$ cross FIM entry. -/
noncomputable def fimCPhiAlphaRe : ℝ := (star α * (G₀ * R_w * G_φᴴ).trace).re
theorem fimCPhiAlphaRe_def : fimCPhiAlphaRe N_rh N_rv N_th N_tv α θ φ w_tilde =
    (star α * (G₀ * R_w * G_φᴴ).trace).re := by rfl
/-- Dimensionless $(\phi, \Im\alpha)$ cross FIM entry. -/
noncomputable def fimCPhiAlphaIm : ℝ := (star α * (G₀ * R_w * G_φᴴ).trace * Complex.I).re
theorem fimCPhiAlphaIm_def : fimCPhiAlphaIm N_rh N_rv N_th N_tv α θ φ w_tilde =
    (star α * (G₀ * R_w * G_φᴴ).trace * Complex.I).re := by rfl

local notation "c_θθ" => fimCThetaTheta N_rh N_rv N_th N_tv α θ φ w_tilde
local notation "c_φφ" => fimCPhiPhi N_rh N_rv N_th N_tv α θ φ w_tilde
local notation "c_θφ" => fimCThetaPhi N_rh N_rv N_th N_tv α θ φ w_tilde
local notation "c_αα" => fimCAlphaAlpha N_rh N_rv N_th N_tv θ φ w_tilde
local notation "c_θr" => fimCThetaAlphaRe N_rh N_rv N_th N_tv α θ φ w_tilde
local notation "c_θi" => fimCThetaAlphaIm N_rh N_rv N_th N_tv α θ φ w_tilde
local notation "c_φr" => fimCPhiAlphaRe N_rh N_rv N_th N_tv α θ φ w_tilde
local notation "c_φi" => fimCPhiAlphaIm N_rh N_rv N_th N_tv α θ φ w_tilde

/-- 4x4 dimensionless FIM $\tilde{\boldsymbol{C}}(\tilde{\boldsymbol{w}})$ on `Fin 2 ⊕ Fin 2`. -/
noncomputable def fimCBlockMatrix : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  Matrix.fromBlocks !![c_θθ, c_θφ; c_θφ, c_φφ] !![c_θr, c_θi; c_φr, c_φi]
    !![c_θr, c_θi; c_φr, c_φi]ᵀ (c_αα • (1 : Matrix (Fin 2) (Fin 2) ℝ))
theorem fimCBlockMatrix_def : fimCBlockMatrix N_rh N_rv N_th N_tv α θ φ w_tilde =
    Matrix.fromBlocks !![c_θθ, c_θφ; c_θφ, c_φφ] !![c_θr, c_θi; c_φr, c_φi]
      !![c_θr, c_θi; c_φr, c_φi]ᵀ (c_αα • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by rfl

end FimEntries

section FimDef

variable (L N_rh N_rv N_th N_tv : ℕ) (I_up σ_rad_sq : ℝ) (α : ℂ) (θ φ : ℝ)
  (w : Fin N_th × Fin N_tv → ℂ) (s_rad : Fin L → ℂ)

/-- Partial derivative vectors $\partial(\alpha\boldsymbol{v})/\partial\omega_m$ for
$\boldsymbol{\omega} = [\theta, \phi, \Re\alpha, \Im\alpha]^T$. -/
noncomputable def radarMeanDerivVec : Fin 2 ⊕ Fin 2 → Fin L × (Fin N_rh × Fin N_rv) → ℂ
  | Sum.inl 0 => α • radarSignalVec (targetResponseDerivTheta N_rh N_rv N_th N_tv θ φ) w s_rad
  | Sum.inl 1 => α • radarSignalVec (targetResponseDerivPhi N_rh N_rv N_th N_tv θ φ) w s_rad
  | Sum.inr 0 => radarSignalVec (targetResponseMatrix N_rh N_rv N_th N_tv θ φ) w s_rad
  | Sum.inr 1 => Complex.I • radarSignalVec (targetResponseMatrix N_rh N_rv N_th N_tv θ φ) w s_rad

local notation "dμ" => radarMeanDerivVec L N_rh N_rv N_th N_tv α θ φ w s_rad

/-- Actual 4x4 real Fisher information matrix $\boldsymbol{J}_{\boldsymbol{\omega}}$
(Eq. (19), line 194). -/
noncomputable def fim4x4 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  fun m n ↦ (2 / (I_up + σ_rad_sq)) * (star (dμ m) ⬝ᵥ dμ n).re
theorem fim4x4_def : fim4x4 L N_rh N_rv N_th N_tv I_up σ_rad_sq α θ φ w s_rad =
    fun m n ↦ (2 / (I_up + σ_rad_sq)) * (star (dμ m) ⬝ᵥ dμ n).re := by rfl
@[simp] theorem fim4x4_apply (m n : Fin 2 ⊕ Fin 2) :
    fim4x4 L N_rh N_rv N_th N_tv I_up σ_rad_sq α θ φ w s_rad m n =
      (2 / (I_up + σ_rad_sq)) * (star (dμ m) ⬝ᵥ dμ n).re := by rfl

end FimDef

private def radarDerivCoeff (α : ℂ) : Fin 2 ⊕ Fin 2 → ℂ
  | Sum.inl 0 => α | Sum.inl 1 => α | Sum.inr 0 => 1 | Sum.inr 1 => Complex.I
private noncomputable def radarDerivMat (N_rh N_rv N_th N_tv : ℕ) (θ φ : ℝ) :
    Fin 2 ⊕ Fin 2 → Matrix (Fin N_rh × Fin N_rv) (Fin N_th × Fin N_tv) ℂ
  | Sum.inl 0 => targetResponseDerivTheta N_rh N_rv N_th N_tv θ φ
  | Sum.inl 1 => targetResponseDerivPhi N_rh N_rv N_th N_tv θ φ
  | Sum.inr 0 => targetResponseMatrix N_rh N_rv N_th N_tv θ φ
  | Sum.inr 1 => targetResponseMatrix N_rh N_rv N_th N_tv θ φ
private theorem radarMeanDerivVec_eq (L N_rh N_rv N_th N_tv : ℕ) (α : ℂ) (θ φ : ℝ)
    (w : Fin N_th × Fin N_tv → ℂ) (s_rad : Fin L → ℂ) (m : Fin 2 ⊕ Fin 2) :
    radarMeanDerivVec L N_rh N_rv N_th N_tv α θ φ w s_rad m =
      radarDerivCoeff α m • radarSignalVec (radarDerivMat N_rh N_rv N_th N_tv θ φ m) w s_rad := by
  rcases m with m | m <;> fin_cases m <;> simp [radarMeanDerivVec, radarDerivCoeff, radarDerivMat]

private theorem dotProduct_radarSignalVec_eq
    {Idx_r Idx_t Idx_L : Type*} [Fintype Idx_r] [Fintype Idx_t] [Fintype Idx_L]
    (A B : Matrix Idx_r Idx_t ℂ) (w_tilde : Idx_t → ℂ) (s_rad : Idx_L → ℂ)
    {ρ L_val : ℝ} (hρ : 0 ≤ ρ) (hs : ∑ l : Idx_L, ‖s_rad l‖ ^ 2 = L_val) :
    star (radarSignalVec A ((Real.sqrt ρ : ℂ) • w_tilde) s_rad) ⬝ᵥ
        radarSignalVec B ((Real.sqrt ρ : ℂ) • w_tilde) s_rad =
      (L_val : ℂ) * (ρ : ℂ) *
        (B * Matrix.vecMulVec w_tilde (star w_tilde) * A.conjTranspose).trace := by
  rw [trace_mul_vecMulVec_conjTranspose_eq_dotProduct]; unfold dotProduct
  rw [Fintype.sum_prod_type]
  have hterm : ∀ (l : Idx_L) (r : Idx_r),
      star (radarSignalVec A ((Real.sqrt ρ : ℂ) • w_tilde) s_rad (l, r)) *
        radarSignalVec B ((Real.sqrt ρ : ℂ) • w_tilde) s_rad (l, r) =
      (((‖s_rad l‖ ^ 2 : ℝ) : ℂ) * (ρ : ℂ)) *
        (star (A.mulVec w_tilde r) * B.mulVec w_tilde r) := fun l r ↦ by
    rw [radarSignalVec_apply, radarSignalVec_apply, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    have hsqrt : star (Real.sqrt ρ : ℂ) * (Real.sqrt ρ : ℂ) = (ρ : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hρ]
    have hsl : star (s_rad l) * s_rad l = ((‖s_rad l‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_pow]
    simp only [star_mul]; rw [← hsl, ← hsqrt]; ring
  simp_rw [Pi.star_apply, hterm, ← Finset.mul_sum, ← Finset.sum_mul]
  congr 1; rw [← Complex.ofReal_sum, hs]

private theorem fim4x4_entry_eq_trace
    {Idx_r Idx_t Idx_L : Type*} [Fintype Idx_r] [Fintype Idx_t] [Fintype Idx_L]
    (I_up σ_rad_sq ρ L_val : ℝ) (c₁ c₂ : ℂ) (A B : Matrix Idx_r Idx_t ℂ)
    (w_tilde : Idx_t → ℂ) (s_rad : Idx_L → ℂ)
    (hρ : 0 ≤ ρ) (hs : ∑ l : Idx_L, ‖s_rad l‖ ^ 2 = L_val) :
    (2 / (I_up + σ_rad_sq)) *
      (star (c₁ • radarSignalVec A ((Real.sqrt ρ : ℂ) • w_tilde) s_rad) ⬝ᵥ
        (c₂ • radarSignalVec B ((Real.sqrt ρ : ℂ) • w_tilde) s_rad)).re =
    (2 * L_val / (I_up + σ_rad_sq) * ρ) *
      (star c₁ * c₂ *
        (B * Matrix.vecMulVec w_tilde (star w_tilde) * A.conjTranspose).trace).re := by
  rw [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    dotProduct_radarSignalVec_eq A B w_tilde s_rad hρ hs]
  have hmul : star c₁ * (c₂ * ((L_val : ℂ) * (ρ : ℂ) *
      (B * Matrix.vecMulVec w_tilde (star w_tilde) * A.conjTranspose).trace)) =
      (((L_val * ρ : ℝ) : ℂ)) * (star c₁ * c₂ *
        (B * Matrix.vecMulVec w_tilde (star w_tilde) * A.conjTranspose).trace) := by
    push_cast; ring
  rw [hmul, Complex.re_ofReal_mul]; ring

private theorem re_star_mul_trace_symm {Idx_r Idx_t : Type*} [Fintype Idx_r] [Fintype Idx_t]
    (A B : Matrix Idx_r Idx_t ℂ) (w : Idx_t → ℂ) (z : ℂ) :
    (z * (A * Matrix.vecMulVec w (star w) * B.conjTranspose).trace).re =
      (star z * (B * Matrix.vecMulVec w (star w) * A.conjTranspose).trace).re := by
  rw [trace_mul_vecMulVec_conjTranspose_eq_dotProduct,
    trace_mul_vecMulVec_conjTranspose_eq_dotProduct]
  have hd : star (star (B.mulVec w) ⬝ᵥ A.mulVec w) = star (A.mulVec w) ⬝ᵥ B.mulVec w := by
    unfold dotProduct; rw [star_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [Pi.star_apply, star_mul, star_star, mul_comm]
  rw [← Complex.conj_re, ← Complex.star_def, star_mul, hd, mul_comm]

/-- Exact factorization $\boldsymbol{J}_{\boldsymbol{\omega}} = \Psi(\boldsymbol{p},\rho)\rho
\tilde{\boldsymbol{C}}(\tilde{\boldsymbol{w}})$ for $\boldsymbol{w} = \sqrt{\rho}
\tilde{\boldsymbol{w}}$, $\rho \ge 0$, and $\sum_l |s_{\mathtt{rad}}(l)|^2 = L$. -/
theorem fim4x4_eq_psi_mul_cBlockMatrix (L N_rh N_rv N_th N_tv : ℕ) (I_up σ_rad_sq : ℝ)
    (α : ℂ) (θ φ ρ : ℝ) (w_tilde : Fin N_th × Fin N_tv → ℂ) (s_rad : Fin L → ℂ)
    (hρ : 0 ≤ ρ) (hs : ∑ l : Fin L, ‖s_rad l‖ ^ 2 = (L : ℝ)) :
    fim4x4 L N_rh N_rv N_th N_tv I_up σ_rad_sq α θ φ ((Real.sqrt ρ : ℂ) • w_tilde) s_rad =
      (radarSnrScale L I_up σ_rad_sq * ρ) •
        fimCBlockMatrix N_rh N_rv N_th N_tv α θ φ w_tilde := by
  have hα : star α * α = ((‖α‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hI : star Complex.I * Complex.I = 1 := by
    rw [Complex.star_def, Complex.conj_I, neg_mul, Complex.I_mul_I, neg_neg]
  have him := im_trace_mul_vecMulVec_self_conjTranspose_eq_zero
    (targetResponseMatrix N_rh N_rv N_th N_tv θ φ) w_tilde
  ext m n
  rw [fim4x4_apply, radarMeanDerivVec_eq, radarMeanDerivVec_eq,
    fim4x4_entry_eq_trace _ _ _ _ _ _ _ _ _ _ hρ hs, Matrix.smul_apply, smul_eq_mul,
    radarSnrScale_def, fimCBlockMatrix_def]
  congr 1
  rcases m with m | m <;> rcases n with n | n <;> fin_cases m <;> fin_cases n <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, radarDerivCoeff, radarDerivMat,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, zero_ne_one, one_ne_zero,
      not_false_eq_true, mul_one, one_mul, star_one, mul_zero, fimCThetaTheta_def, fimCPhiPhi_def,
      fimCThetaPhi_def, fimCAlphaAlpha_def, fimCThetaAlphaRe_def, fimCThetaAlphaIm_def,
      fimCPhiAlphaRe_def, fimCPhiAlphaIm_def]
  · rw [hα, Complex.re_ofReal_mul]
  · rw [re_star_mul_trace_symm, star_mul, star_star, hα, Complex.re_ofReal_mul]
  · rw [hα, Complex.re_ofReal_mul]
  · rw [hα, Complex.re_ofReal_mul]
  · congr 1; ring
  · congr 1; ring
  · rw [re_star_mul_trace_symm]
  · rw [re_star_mul_trace_symm]
  · rw [re_star_mul_trace_symm, star_mul, star_star]; congr 1; ring
  · rw [re_star_mul_trace_symm, star_mul, star_star]; congr 1; ring
  · rw [Complex.I_mul_re, him, neg_zero]
  · rw [Complex.star_def, Complex.conj_I, neg_mul, Complex.neg_re, Complex.I_mul_re, him, neg_zero,
      neg_zero]
  · rw [hI, one_mul]

/-! ### Part 3: True 2x2 Schur Complement and Exact 4x4 Block Matrix Inversion -/

section SchurDefs

variable (L N_rh N_rv N_th N_tv : ℕ) (I_up σ_rad_sq : ℝ) (α : ℂ) (θ φ ρ : ℝ)
  (w_tilde : Fin N_th × Fin N_tv → ℂ)

local notation "c_θθ" => fimCThetaTheta N_rh N_rv N_th N_tv α θ φ w_tilde
local notation "c_φφ" => fimCPhiPhi N_rh N_rv N_th N_tv α θ φ w_tilde
local notation "c_θφ" => fimCThetaPhi N_rh N_rv N_th N_tv α θ φ w_tilde
local notation "c_αα" => fimCAlphaAlpha N_rh N_rv N_th N_tv θ φ w_tilde
local notation "c_θr" => fimCThetaAlphaRe N_rh N_rv N_th N_tv α θ φ w_tilde
local notation "c_θi" => fimCThetaAlphaIm N_rh N_rv N_th N_tv α θ φ w_tilde
local notation "c_φr" => fimCPhiAlphaRe N_rh N_rv N_th N_tv α θ φ w_tilde
local notation "c_φi" => fimCPhiAlphaIm N_rh N_rv N_th N_tv α θ φ w_tilde

/-- True normalized $(0,0)$ Schur complement entry $d_{\theta\theta}$. -/
noncomputable def trueSchurDThetaTheta : ℝ := c_θθ - (c_θr ^ 2 + c_θi ^ 2) / c_αα
theorem trueSchurDThetaTheta_def : trueSchurDThetaTheta N_rh N_rv N_th N_tv α θ φ w_tilde =
    c_θθ - (c_θr ^ 2 + c_θi ^ 2) / c_αα := by rfl
/-- True normalized $(1,1)$ Schur complement entry $d_{\phi\phi}$. -/
noncomputable def trueSchurDPhiPhi : ℝ := c_φφ - (c_φr ^ 2 + c_φi ^ 2) / c_αα
theorem trueSchurDPhiPhi_def : trueSchurDPhiPhi N_rh N_rv N_th N_tv α θ φ w_tilde =
    c_φφ - (c_φr ^ 2 + c_φi ^ 2) / c_αα := by rfl
/-- True normalized $(0,1)$ Schur complement entry $d_{\theta\phi}$. -/
noncomputable def trueSchurDThetaPhi : ℝ := c_θφ - (c_θr * c_φr + c_θi * c_φi) / c_αα
theorem trueSchurDThetaPhi_def : trueSchurDThetaPhi N_rh N_rv N_th N_tv α θ φ w_tilde =
    c_θφ - (c_θr * c_φr + c_θi * c_φi) / c_αα := by rfl

local notation "d_θθ" => trueSchurDThetaTheta N_rh N_rv N_th N_tv α θ φ w_tilde
local notation "d_φφ" => trueSchurDPhiPhi N_rh N_rv N_th N_tv α θ φ w_tilde
local notation "d_θφ" => trueSchurDThetaPhi N_rh N_rv N_th N_tv α θ φ w_tilde
local notation "Ψρ" => radarSnrScale L I_up σ_rad_sq * ρ

/-- Determinant $d_{\theta\theta} d_{\phi\phi} - d_{\theta\phi}^2$ of the true Schur complement. -/
noncomputable def trueSchurDet : ℝ := d_θθ * d_φφ - d_θφ ^ 2
theorem trueSchurDet_def :
    trueSchurDet N_rh N_rv N_th N_tv α θ φ w_tilde = d_θθ * d_φφ - d_θφ ^ 2 := by rfl

local notation "detD" => trueSchurDet N_rh N_rv N_th N_tv α θ φ w_tilde

/-- True equivalent 2x2 angular FIM $\Psi\rho\tilde{\boldsymbol{D}}$
(sharp repair of Eq. (28), line 217). -/
noncomputable def trueEquivFim2x2 : Matrix (Fin 2) (Fin 2) ℝ := Ψρ • !![d_θθ, d_θφ; d_θφ, d_φφ]
theorem trueEquivFim2x2_def :
    trueEquivFim2x2 L N_rh N_rv N_th N_tv I_up σ_rad_sq α θ φ ρ w_tilde =
      Ψρ • !![d_θθ, d_θφ; d_θφ, d_φφ] := by rfl
/-- Explicit inverse of `trueEquivFim2x2`. -/
noncomputable def trueEquivFim2x2Inv : Matrix (Fin 2) (Fin 2) ℝ :=
  Ψρ⁻¹ • (detD⁻¹ • !![d_φφ, -d_θφ; -d_θφ, d_θθ])
theorem trueEquivFim2x2Inv_def :
    trueEquivFim2x2Inv L N_rh N_rv N_th N_tv I_up σ_rad_sq α θ φ ρ w_tilde =
      Ψρ⁻¹ • (detD⁻¹ • !![d_φφ, -d_θφ; -d_θφ, d_θθ]) := by rfl
/-- True azimuth geometric multiplier $d_{\phi\phi}/\det(\tilde{\boldsymbol{D}})$. -/
noncomputable def trueGeomMultiplierTheta : ℝ := d_φφ / detD
theorem trueGeomMultiplierTheta_def :
    trueGeomMultiplierTheta N_rh N_rv N_th N_tv α θ φ w_tilde = d_φφ / detD := by rfl
/-- True elevation geometric multiplier $d_{\theta\theta}/\det(\tilde{\boldsymbol{D}})$. -/
noncomputable def trueGeomMultiplierPhi : ℝ := d_θθ / detD
theorem trueGeomMultiplierPhi_def :
    trueGeomMultiplierPhi N_rh N_rv N_th N_tv α θ φ w_tilde = d_θθ / detD := by rfl
/-- True general azimuth CRLB $(\boldsymbol{J}_{\boldsymbol{\omega}}^{-1})_{0,0}$. -/
noncomputable def trueGeneralCrlbTheta : ℝ :=
  trueGeomMultiplierTheta N_rh N_rv N_th N_tv α θ φ w_tilde / Ψρ
theorem trueGeneralCrlbTheta_def :
    trueGeneralCrlbTheta L N_rh N_rv N_th N_tv I_up σ_rad_sq α θ φ ρ w_tilde =
      trueGeomMultiplierTheta N_rh N_rv N_th N_tv α θ φ w_tilde / Ψρ := by rfl
/-- True general elevation CRLB $(\boldsymbol{J}_{\boldsymbol{\omega}}^{-1})_{1,1}$. -/
noncomputable def trueGeneralCrlbPhi : ℝ :=
  trueGeomMultiplierPhi N_rh N_rv N_th N_tv α θ φ w_tilde / Ψρ
theorem trueGeneralCrlbPhi_def :
    trueGeneralCrlbPhi L N_rh N_rv N_th N_tv I_up σ_rad_sq α θ φ ρ w_tilde =
      trueGeomMultiplierPhi N_rh N_rv N_th N_tv α θ φ w_tilde / Ψρ := by rfl
private noncomputable def blockSchurInv (s c : ℝ) (B Dinv : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  s⁻¹ • Matrix.fromBlocks Dinv (-(c⁻¹ • (Dinv * B))) (-(c⁻¹ • (Bᵀ * Dinv)))
    (c⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (c⁻¹ * c⁻¹) • (Bᵀ * Dinv * B))
/-- Explicit 4x4 block inverse of $\boldsymbol{J}_{\boldsymbol{\omega}}$ via Schur complement. -/
noncomputable def fim4x4Inv : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  blockSchurInv Ψρ c_αα !![c_θr, c_θi; c_φr, c_φi] (detD⁻¹ • !![d_φφ, -d_θφ; -d_θφ, d_θθ])

end SchurDefs

private theorem schur2x2_mul_inv (a b d : ℝ) (hdet : a * d - b ^ 2 ≠ 0) :
    !![a, b; b, d] * ((a * d - b ^ 2)⁻¹ • !![d, -b; -b, a]) = 1 := by
  ext i j
  rw [Matrix.mul_smul, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, Matrix.one_apply_eq,
      Matrix.one_apply_ne, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true] <;>
    field_simp [hdet] <;> ring

private theorem fromBlocks_schur_mul_inv {s c : ℝ} {A B Dinv : Matrix (Fin 2) (Fin 2) ℝ}
    (hs : s ≠ 0) (hc : c ≠ 0) (hDDinv : (A - c⁻¹ • (B * Bᵀ)) * Dinv = 1) :
    (s • Matrix.fromBlocks A B Bᵀ (c • (1 : Matrix (Fin 2) (Fin 2) ℝ))) *
      blockSchurInv s c B Dinv = 1 := by
  unfold blockSchurInv
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hs, one_smul,
    Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
  congr 1
  · rw [Matrix.mul_neg, Matrix.mul_smul, ← Matrix.mul_assoc, ← sub_eq_add_neg,
      ← Matrix.smul_mul, ← Matrix.sub_mul, hDDinv]
  · calc
      A * -(c⁻¹ • (Dinv * B)) + B * (c⁻¹ • 1 + (c⁻¹ * c⁻¹) • (Bᵀ * Dinv * B))
          = -(c⁻¹ • (A * Dinv * B)) + (c⁻¹ • B + c⁻¹ • (c⁻¹ • (B * Bᵀ * Dinv * B))) := by
              simp only [Matrix.mul_neg, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one,
                Matrix.mul_assoc, smul_smul]
      _ = c⁻¹ • (B - (A - c⁻¹ • (B * Bᵀ)) * Dinv * B) := by
              rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul,
                smul_sub, smul_sub]; abel
      _ = 0 := by rw [hDDinv, Matrix.one_mul, sub_self, smul_zero]
  · rw [Matrix.smul_mul, Matrix.one_mul, smul_neg, smul_smul, mul_inv_cancel₀ hc,
      one_smul, add_neg_cancel]
  · have hcc : c * (c⁻¹ * c⁻¹) = c⁻¹ := by rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]
    rw [Matrix.mul_neg, Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul, smul_add,
      smul_smul, mul_inv_cancel₀ hc, one_smul, smul_smul, hcc, Matrix.mul_assoc]; abel

section FimInversion

variable {L N_rh N_rv N_th N_tv : ℕ} {I_up σ_rad_sq : ℝ} {α : ℂ} {θ φ ρ : ℝ}
  {w_tilde : Fin N_th × Fin N_tv → ℂ} {s_rad : Fin L → ℂ}

/-- Exact 2x2 matrix inversion identity for `trueEquivFim2x2`. -/
theorem trueEquivFim2x2_mul_inv (hs : radarSnrScale L I_up σ_rad_sq * ρ ≠ 0)
    (hdet : trueSchurDet N_rh N_rv N_th N_tv α θ φ w_tilde ≠ 0) :
    trueEquivFim2x2 L N_rh N_rv N_th N_tv I_up σ_rad_sq α θ φ ρ w_tilde *
        trueEquivFim2x2Inv L N_rh N_rv N_th N_tv I_up σ_rad_sq α θ φ ρ w_tilde = 1 := by
  rw [trueEquivFim2x2_def, trueEquivFim2x2Inv_def, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, mul_inv_cancel₀ hs, one_smul]
  rw [trueSchurDet_def] at hdet ⊢; exact schur2x2_mul_inv _ _ _ hdet

section BlockInvHyps

variable (hρ : 0 ≤ ρ) (hs_rad : ∑ l : Fin L, ‖s_rad l‖ ^ 2 = (L : ℝ))
  (hs : radarSnrScale L I_up σ_rad_sq * ρ ≠ 0)
  (hcα : fimCAlphaAlpha N_rh N_rv N_th N_tv θ φ w_tilde ≠ 0)
  (hdet : trueSchurDet N_rh N_rv N_th N_tv α θ φ w_tilde ≠ 0)
include hρ hs_rad hs hcα hdet

local notation "c_θθ" => fimCThetaTheta N_rh N_rv N_th N_tv α θ φ w_tilde
local notation "c_φφ" => fimCPhiPhi N_rh N_rv N_th N_tv α θ φ w_tilde
local notation "c_θφ" => fimCThetaPhi N_rh N_rv N_th N_tv α θ φ w_tilde
local notation "c_αα" => fimCAlphaAlpha N_rh N_rv N_th N_tv θ φ w_tilde
local notation "c_θr" => fimCThetaAlphaRe N_rh N_rv N_th N_tv α θ φ w_tilde
local notation "c_θi" => fimCThetaAlphaIm N_rh N_rv N_th N_tv α θ φ w_tilde
local notation "c_φr" => fimCPhiAlphaRe N_rh N_rv N_th N_tv α θ φ w_tilde
local notation "c_φi" => fimCPhiAlphaIm N_rh N_rv N_th N_tv α θ φ w_tilde
local notation "d_θθ" => trueSchurDThetaTheta N_rh N_rv N_th N_tv α θ φ w_tilde
local notation "d_φφ" => trueSchurDPhiPhi N_rh N_rv N_th N_tv α θ φ w_tilde
local notation "d_θφ" => trueSchurDThetaPhi N_rh N_rv N_th N_tv α θ φ w_tilde
local notation "J₄" =>
  fim4x4 L N_rh N_rv N_th N_tv I_up σ_rad_sq α θ φ ((Real.sqrt ρ : ℂ) • w_tilde) s_rad
local notation "J₄Inv" => fim4x4Inv L N_rh N_rv N_th N_tv I_up σ_rad_sq α θ φ ρ w_tilde

/-- Exact 4x4 block matrix inversion identity $\boldsymbol{J}_{\boldsymbol{\omega}}
\boldsymbol{J}_{\boldsymbol{\omega}}^{-1} = \boldsymbol{I}_4$. -/
theorem fim4x4_mul_fim4x4Inv : J₄ * J₄Inv = 1 := by
  rw [fim4x4_eq_psi_mul_cBlockMatrix L N_rh N_rv N_th N_tv I_up σ_rad_sq α θ φ ρ w_tilde
    s_rad hρ hs_rad, fimCBlockMatrix_def, fim4x4Inv]
  refine fromBlocks_schur_mul_inv hs hcα ?_
  have hD : !![c_θθ, c_θφ; c_θφ, c_φφ] -
      c_αα⁻¹ • (!![c_θr, c_θi; c_φr, c_φi] * !![c_θr, c_θi; c_φr, c_φi]ᵀ) =
      !![d_θθ, d_θφ; d_θφ, d_φφ] := by
    ext i j
    rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      simp [trueSchurDThetaTheta_def, trueSchurDPhiPhi_def, trueSchurDThetaPhi_def] <;> ring
  rw [hD]; rw [trueSchurDet_def] at hdet ⊢; exact schur2x2_mul_inv _ _ _ hdet
/-- The matrix inverse `(fim4x4 ...)⁻¹` equals `fim4x4Inv`. -/
theorem fim4x4_inv_eq_fim4x4Inv :
    (fim4x4 L N_rh N_rv N_th N_tv I_up σ_rad_sq α θ φ
        ((Real.sqrt ρ : ℂ) • w_tilde) s_rad)⁻¹ =
      fim4x4Inv L N_rh N_rv N_th N_tv I_up σ_rad_sq α θ φ ρ w_tilde :=
  Matrix.inv_eq_right_inv (fim4x4_mul_fim4x4Inv hρ hs_rad hs hcα hdet)
/-- Nonsingularity of the 4x4 FIM under non-vanishing scale, reflection energy, and Schur det. -/
theorem isUnit_det_fim4x4 : IsUnit (Matrix.det J₄) := by
  refine isUnit_iff_exists_inv.mpr ⟨Matrix.det J₄Inv, ?_⟩
  rw [← Matrix.det_mul, fim4x4_mul_fim4x4Inv hρ hs_rad hs hcα hdet, Matrix.det_one]
/-- Top-left 2x2 block of $\boldsymbol{J}_{\boldsymbol{\omega}}^{-1}$ equals the inverse of
`trueEquivFim2x2`. -/
theorem fim4x4_inv_topLeft_eq_trueEquivFim2x2_inv (i j : Fin 2) :
    J₄⁻¹ (Sum.inl i) (Sum.inl j) =
      (trueEquivFim2x2 L N_rh N_rv N_th N_tv I_up σ_rad_sq α θ φ ρ w_tilde)⁻¹ i j := by
  rw [fim4x4_inv_eq_fim4x4Inv hρ hs_rad hs hcα hdet,
    Matrix.inv_eq_right_inv (trueEquivFim2x2_mul_inv hs hdet),
    fim4x4Inv, blockSchurInv, trueEquivFim2x2Inv_def]
  simp only [Matrix.smul_apply, Matrix.fromBlocks_apply₁₁]
/-- Exact azimuth CRLB identity $(\boldsymbol{J}_{\boldsymbol{\omega}}^{-1})_{0,0} =
\mathrm{CRLB}_\theta^{\mathrm{true}}$ (sharp repair of Theorem 2). -/
theorem fim4x4_inv_theta_eq_trueGeneralCrlbTheta :
    J₄⁻¹ (Sum.inl 0) (Sum.inl 0) =
      trueGeneralCrlbTheta L N_rh N_rv N_th N_tv I_up σ_rad_sq α θ φ ρ w_tilde := by
  rw [fim4x4_inv_topLeft_eq_trueEquivFim2x2_inv hρ hs_rad hs hcα hdet,
    Matrix.inv_eq_right_inv (trueEquivFim2x2_mul_inv hs hdet), trueEquivFim2x2Inv_def,
    trueGeneralCrlbTheta_def, trueGeomMultiplierTheta_def]
  simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, smul_eq_mul]; ring
/-- Exact elevation CRLB identity $(\boldsymbol{J}_{\boldsymbol{\omega}}^{-1})_{1,1} =
\mathrm{CRLB}_\phi^{\mathrm{true}}$ (sharp repair of Theorem 2). -/
theorem fim4x4_inv_phi_eq_trueGeneralCrlbPhi :
    J₄⁻¹ (Sum.inl 1) (Sum.inl 1) =
      trueGeneralCrlbPhi L N_rh N_rv N_th N_tv I_up σ_rad_sq α θ φ ρ w_tilde := by
  rw [fim4x4_inv_topLeft_eq_trueEquivFim2x2_inv hρ hs_rad hs hcα hdet,
    Matrix.inv_eq_right_inv (trueEquivFim2x2_mul_inv hs hdet), trueEquivFim2x2Inv_def,
    trueGeneralCrlbPhi_def, trueGeomMultiplierPhi_def]
  simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    smul_eq_mul]; ring

end BlockInvHyps

end FimInversion

/-! ### Part 4: Paper Eq. (28) & Theorem 2 Formulas, Counterexample, and Alignment Coincidence -/

section PaperFormulas

variable (L N_rh N_rv N_th N_tv : ℕ) (I_up σ_rad_sq : ℝ) (α : ℂ) (θ φ ρ : ℝ)
  (w_tilde : Fin N_th × Fin N_tv → ℂ)

local notation "c_θθ" => fimCThetaTheta N_rh N_rv N_th N_tv α θ φ w_tilde
local notation "c_φφ" => fimCPhiPhi N_rh N_rv N_th N_tv α θ φ w_tilde
local notation "c_θφ" => fimCThetaPhi N_rh N_rv N_th N_tv α θ φ w_tilde
local notation "d_θθ" => trueSchurDThetaTheta N_rh N_rv N_th N_tv α θ φ w_tilde
local notation "d_φφ" => trueSchurDPhiPhi N_rh N_rv N_th N_tv α θ φ w_tilde
local notation "Ψρ" => radarSnrScale L I_up σ_rad_sq * ρ

/-- Paper's Eq. (28) (`\label{eq:equip_FIM}`, line 217) equivalent angular FIM matrix. -/
noncomputable def paperEquivFim2x2 : Matrix (Fin 2) (Fin 2) ℝ := Ψρ • !![c_θθ, c_θφ; c_θφ, d_φφ]
theorem paperEquivFim2x2_def :
    paperEquivFim2x2 L N_rh N_rv N_th N_tv I_up σ_rad_sq α θ φ ρ w_tilde =
      Ψρ • !![c_θθ, c_θφ; c_θφ, d_φφ] := by rfl
/-- Paper's Theorem 2 azimuth multiplier $\mathcal{G}_\theta$
(Eq. (31), line 228). -/
noncomputable def paperGeomMultiplierTheta : ℝ := (c_θθ - c_θφ ^ 2 / d_φφ)⁻¹
theorem paperGeomMultiplierTheta_def :
    paperGeomMultiplierTheta N_rh N_rv N_th N_tv α θ φ w_tilde = (c_θθ - c_θφ ^ 2 / d_φφ)⁻¹ := by
  rfl
/-- Paper's Theorem 2 elevation multiplier $\mathcal{G}_\phi$
(Eq. (32), line 229). -/
noncomputable def paperGeomMultiplierPhi : ℝ := (c_φφ - c_θφ ^ 2 / d_θθ)⁻¹
theorem paperGeomMultiplierPhi_def :
    paperGeomMultiplierPhi N_rh N_rv N_th N_tv α θ φ w_tilde = (c_φφ - c_θφ ^ 2 / d_θθ)⁻¹ := by rfl
/-- Paper's Theorem 2 azimuth CRLB formula (Eq. (29), line 223). -/
noncomputable def paperGeneralCrlbTheta : ℝ :=
  (I_up + σ_rad_sq) / (2 * (L : ℝ) * ρ) * paperGeomMultiplierTheta N_rh N_rv N_th N_tv α θ φ w_tilde
theorem paperGeneralCrlbTheta_def :
    paperGeneralCrlbTheta L N_rh N_rv N_th N_tv I_up σ_rad_sq α θ φ ρ w_tilde =
      (I_up + σ_rad_sq) / (2 * (L : ℝ) * ρ) *
        paperGeomMultiplierTheta N_rh N_rv N_th N_tv α θ φ w_tilde := by rfl
theorem paperGeneralCrlbTheta_eq_div_scale :
    paperGeneralCrlbTheta L N_rh N_rv N_th N_tv I_up σ_rad_sq α θ φ ρ w_tilde =
      paperGeomMultiplierTheta N_rh N_rv N_th N_tv α θ φ w_tilde / Ψρ := by
  rw [paperGeneralCrlbTheta_def, radarSnrScale_def]; simp only [div_eq_mul_inv, mul_inv, inv_inv]
  ring
/-- Paper's Theorem 2 elevation CRLB formula (Eq. (30), line 224). -/
noncomputable def paperGeneralCrlbPhi : ℝ :=
  (I_up + σ_rad_sq) / (2 * (L : ℝ) * ρ) * paperGeomMultiplierPhi N_rh N_rv N_th N_tv α θ φ w_tilde
theorem paperGeneralCrlbPhi_def :
    paperGeneralCrlbPhi L N_rh N_rv N_th N_tv I_up σ_rad_sq α θ φ ρ w_tilde =
      (I_up + σ_rad_sq) / (2 * (L : ℝ) * ρ) *
        paperGeomMultiplierPhi N_rh N_rv N_th N_tv α θ φ w_tilde := by rfl
theorem paperGeneralCrlbPhi_eq_div_scale :
    paperGeneralCrlbPhi L N_rh N_rv N_th N_tv I_up σ_rad_sq α θ φ ρ w_tilde =
      paperGeomMultiplierPhi N_rh N_rv N_th N_tv α θ φ w_tilde / Ψρ := by
  rw [paperGeneralCrlbPhi_def, radarSnrScale_def]; simp only [div_eq_mul_inv, mul_inv, inv_inv]
  ring

end PaperFormulas

/-- Explicit unit-norm $2 \times 2$ transmit beamformer witnessing the Schur-complement discrepancy.
-/
noncomputable def counterexampleBeamformer : Fin 2 × Fin 2 → ℂ
  | (0, 0) => (1 / 2 : ℂ) | (0, 1) => Complex.I / 2
  | (1, 0) => (1 / 2 : ℂ) | (1, 1) => (1 / 2 : ℂ)

/-- The counterexample transmit beamformer has unit Euclidean norm. -/
theorem sum_norm_sq_counterexampleBeamformer :
    ∑ t : Fin 2 × Fin 2, ‖counterexampleBeamformer t‖ ^ 2 = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, Fin.isValue, counterexampleBeamformer, norm_div, Complex.norm_I,
    norm_one, Complex.norm_ofNat]; norm_num

section Counterexample

local notation "wCE" => counterexampleBeamformer

private theorem cOff20 : centeredArrayOffset 2 0 = -(1 / 2 : ℝ) := by
  rw [centeredArrayOffset_def]; norm_num
private theorem cOff21 : centeredArrayOffset 2 1 = (1 / 2 : ℝ) := by
  rw [centeredArrayOffset_def]; norm_num
private theorem a_ce (p : Fin 2 × Fin 2) : upaSteeringVec 2 2 0 (Real.pi / 2) p = 1 := by
  rw [upaSteeringVec_eq_exp, Real.sin_zero, Real.cos_pi_div_two]; simp
private theorem aθ_ce (p : Fin 2 × Fin 2) :
    upaSteeringVecDerivTheta 2 2 0 (Real.pi / 2) p =
      Complex.I * Real.pi * centeredArrayOffset 2 p.1 := by
  rw [upaSteeringVecDerivTheta_def, a_ce, Real.cos_zero, Real.sin_pi_div_two]; simp
private theorem aφ_ce (p : Fin 2 × Fin 2) :
    upaSteeringVecDerivPhi 2 2 0 (Real.pi / 2) p =
      -(Complex.I * Real.pi * centeredArrayOffset 2 p.2) := by
  rw [upaSteeringVecDerivPhi_def, a_ce, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp
private theorem G_mulVec_ce (r : Fin 2 × Fin 2) :
    (targetResponseMatrix 2 2 2 2 0 (Real.pi / 2)).mulVec wCE r =
      ((3 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I := by
  simp only [Matrix.mulVec, dotProduct, targetResponseMatrix_apply, a_ce, star_one, one_mul,
    Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue, counterexampleBeamformer]; push_cast; ring
private theorem Gθ_mulVec_ce (r : Fin 2 × Fin 2) :
    (targetResponseDerivTheta 2 2 2 2 0 (Real.pi / 2)).mulVec wCE r =
      ((-(Real.pi / 4) - Real.pi * centeredArrayOffset 2 r.1 / 2 : ℝ) : ℂ) +
        ((-(Real.pi / 4) + 3 * Real.pi * centeredArrayOffset 2 r.1 / 2 : ℝ) : ℂ) * Complex.I := by
  simp only [Matrix.mulVec, dotProduct, targetResponseDerivTheta_apply, a_ce, aθ_ce, star_one,
    one_mul, mul_one, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue,
    counterexampleBeamformer, cOff20, cOff21]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring
private theorem Gφ_mulVec_ce (r : Fin 2 × Fin 2) :
    (targetResponseDerivPhi 2 2 2 2 0 (Real.pi / 2)).mulVec wCE r =
      ((-(Real.pi / 4) + Real.pi * centeredArrayOffset 2 r.2 / 2 : ℝ) : ℂ) +
        ((-(Real.pi / 4) - 3 * Real.pi * centeredArrayOffset 2 r.2 / 2 : ℝ) : ℂ) * Complex.I := by
  simp only [Matrix.mulVec, dotProduct, targetResponseDerivPhi_apply, a_ce, aφ_ce, star_one,
    one_mul, mul_one, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue,
    counterexampleBeamformer, cOff20, cOff21]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring
private theorem norm_sq_re_im (a b : ℝ) :
    ‖(a : ℂ) + (b : ℂ) * Complex.I‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [Complex.mul_re, Complex.mul_im]
  ring
private theorem re_star_re_im (a b c d : ℝ) :
    (star ((a : ℂ) + (b : ℂ) * Complex.I) * ((c : ℂ) + (d : ℂ) * Complex.I)).re =
      a * c + b * d := by simp [Complex.mul_re]
private theorem re_star_I_re_im (a b c d : ℝ) :
    (star ((a : ℂ) + (b : ℂ) * Complex.I) * ((c : ℂ) + (d : ℂ) * Complex.I) * Complex.I).re =
      b * c - a * d := by simp [Complex.mul_re, Complex.mul_im]; ring

/-- Exact FIM entry evaluations at the $2 \times 2$ counterexample configuration. -/
theorem fimCThetaTheta_counterexample :
    fimCThetaTheta 2 2 2 2 1 0 (Real.pi / 2) wCE = 3 * Real.pi ^ 2 := by
  rw [fimCThetaTheta_eq_sum_norm_sq, norm_one, one_pow, one_mul, Fintype.sum_prod_type]
  simp only [Gθ_mulVec_ce, norm_sq_re_im, Fin.sum_univ_two, cOff20, cOff21]; ring
theorem fimCPhiPhi_counterexample :
    fimCPhiPhi 2 2 2 2 1 0 (Real.pi / 2) wCE = 3 * Real.pi ^ 2 := by
  rw [fimCPhiPhi_eq_sum_norm_sq, norm_one, one_pow, one_mul, Fintype.sum_prod_type]
  simp only [Gφ_mulVec_ce, norm_sq_re_im, Fin.sum_univ_two, cOff20, cOff21]; ring
theorem fimCThetaPhi_counterexample :
    fimCThetaPhi 2 2 2 2 1 0 (Real.pi / 2) wCE = Real.pi ^ 2 / 2 := by
  rw [fimCThetaPhi_eq_re_dotProduct, norm_one, one_pow, one_mul]
  unfold dotProduct; rw [Complex.re_sum, Fintype.sum_prod_type]
  simp only [Pi.star_apply, Gθ_mulVec_ce, Gφ_mulVec_ce, re_star_re_im, Fin.sum_univ_two,
    cOff20, cOff21]; ring
theorem fimCAlphaAlpha_counterexample : fimCAlphaAlpha 2 2 2 2 0 (Real.pi / 2) wCE = 10 := by
  rw [fimCAlphaAlpha_eq_sum_norm_sq, Fintype.sum_prod_type]
  simp only [G_mulVec_ce, norm_sq_re_im, Fin.sum_univ_two]; norm_num
theorem fimCThetaAlphaRe_counterexample :
    fimCThetaAlphaRe 2 2 2 2 1 0 (Real.pi / 2) wCE = -2 * Real.pi := by
  rw [fimCThetaAlphaRe_def, trace_mul_vecMulVec_conjTranspose_eq_dotProduct, star_one, one_mul]
  unfold dotProduct; rw [Complex.re_sum, Fintype.sum_prod_type]
  simp only [Pi.star_apply, Gθ_mulVec_ce, G_mulVec_ce, re_star_re_im, Fin.sum_univ_two,
    cOff20, cOff21]; ring
theorem fimCThetaAlphaIm_counterexample :
    fimCThetaAlphaIm 2 2 2 2 1 0 (Real.pi / 2) wCE = -Real.pi := by
  rw [fimCThetaAlphaIm_def, trace_mul_vecMulVec_conjTranspose_eq_dotProduct, star_one, one_mul]
  unfold dotProduct; rw [Finset.sum_mul, Complex.re_sum, Fintype.sum_prod_type]
  simp only [Pi.star_apply, Gθ_mulVec_ce, G_mulVec_ce, re_star_I_re_im, Fin.sum_univ_two,
    cOff20, cOff21]; ring
theorem fimCPhiAlphaRe_counterexample :
    fimCPhiAlphaRe 2 2 2 2 1 0 (Real.pi / 2) wCE = -2 * Real.pi := by
  rw [fimCPhiAlphaRe_def, trace_mul_vecMulVec_conjTranspose_eq_dotProduct, star_one, one_mul]
  unfold dotProduct; rw [Complex.re_sum, Fintype.sum_prod_type]
  simp only [Pi.star_apply, Gφ_mulVec_ce, G_mulVec_ce, re_star_re_im, Fin.sum_univ_two,
    cOff20, cOff21]; ring
theorem fimCPhiAlphaIm_counterexample :
    fimCPhiAlphaIm 2 2 2 2 1 0 (Real.pi / 2) wCE = -Real.pi := by
  rw [fimCPhiAlphaIm_def, trace_mul_vecMulVec_conjTranspose_eq_dotProduct, star_one, one_mul]
  unfold dotProduct; rw [Finset.sum_mul, Complex.re_sum, Fintype.sum_prod_type]
  simp only [Pi.star_apply, Gφ_mulVec_ce, G_mulVec_ce, re_star_I_re_im, Fin.sum_univ_two,
    cOff20, cOff21]; ring
theorem trueSchurDThetaTheta_counterexample :
    trueSchurDThetaTheta 2 2 2 2 1 0 (Real.pi / 2) wCE = 5 / 2 * Real.pi ^ 2 := by
  rw [trueSchurDThetaTheta_def, fimCThetaTheta_counterexample, fimCThetaAlphaRe_counterexample,
    fimCThetaAlphaIm_counterexample, fimCAlphaAlpha_counterexample]; ring
theorem trueSchurDPhiPhi_counterexample :
    trueSchurDPhiPhi 2 2 2 2 1 0 (Real.pi / 2) wCE = 5 / 2 * Real.pi ^ 2 := by
  rw [trueSchurDPhiPhi_def, fimCPhiPhi_counterexample, fimCPhiAlphaRe_counterexample,
    fimCPhiAlphaIm_counterexample, fimCAlphaAlpha_counterexample]; ring
theorem trueSchurDThetaPhi_counterexample :
    trueSchurDThetaPhi 2 2 2 2 1 0 (Real.pi / 2) wCE = 0 := by
  rw [trueSchurDThetaPhi_def, fimCThetaPhi_counterexample, fimCThetaAlphaRe_counterexample,
    fimCPhiAlphaRe_counterexample, fimCThetaAlphaIm_counterexample,
    fimCPhiAlphaIm_counterexample, fimCAlphaAlpha_counterexample]; ring
theorem trueSchurDet_counterexample :
    trueSchurDet 2 2 2 2 1 0 (Real.pi / 2) wCE = 25 / 4 * Real.pi ^ 4 := by
  rw [trueSchurDet_def, trueSchurDThetaTheta_counterexample, trueSchurDPhiPhi_counterexample,
    trueSchurDThetaPhi_counterexample]; ring
theorem trueGeomMultiplierTheta_counterexample :
    trueGeomMultiplierTheta 2 2 2 2 1 0 (Real.pi / 2) wCE = 2 / (5 * Real.pi ^ 2) := by
  rw [trueGeomMultiplierTheta_def, trueSchurDPhiPhi_counterexample, trueSchurDet_counterexample]
  have hpi := Real.pi_ne_zero; field_simp [hpi]; ring
theorem trueGeomMultiplierPhi_counterexample :
    trueGeomMultiplierPhi 2 2 2 2 1 0 (Real.pi / 2) wCE = 2 / (5 * Real.pi ^ 2) := by
  rw [trueGeomMultiplierPhi_def, trueSchurDThetaTheta_counterexample, trueSchurDet_counterexample]
  have hpi := Real.pi_ne_zero; field_simp [hpi]; ring
theorem paperGeomMultiplierTheta_counterexample :
    paperGeomMultiplierTheta 2 2 2 2 1 0 (Real.pi / 2) wCE = 10 / (29 * Real.pi ^ 2) := by
  rw [paperGeomMultiplierTheta_def, fimCThetaTheta_counterexample, fimCThetaPhi_counterexample,
    trueSchurDPhiPhi_counterexample]
  have hpi := Real.pi_ne_zero; field_simp [hpi]; ring
theorem paperGeomMultiplierPhi_counterexample :
    paperGeomMultiplierPhi 2 2 2 2 1 0 (Real.pi / 2) wCE = 10 / (29 * Real.pi ^ 2) := by
  rw [paperGeomMultiplierPhi_def, fimCPhiPhi_counterexample, fimCThetaPhi_counterexample,
    trueSchurDThetaTheta_counterexample]
  have hpi := Real.pi_ne_zero; field_simp [hpi]; ring

/-- Counterexample to Eq. (28) (`\label{eq:equip_FIM}`, line 217): for all $L > 0$,
$\rho > 0$, and $I^{\mathtt{up}} + \sigma_{\mathtt{rad}}^2 > 0$, Eq. (28) differs strictly from
the true 2x2 Schur complement of the 4x4 FIM. -/
theorem paperEquivFim2x2_ne_trueEquivFim2x2_counterexample {L : ℕ} {I_up σ_rad_sq ρ : ℝ}
    (hL : 0 < L) (hρ : 0 < ρ) (hden : 0 < I_up + σ_rad_sq) :
    paperEquivFim2x2 L 2 2 2 2 I_up σ_rad_sq 1 0 (Real.pi / 2) ρ wCE ≠
      trueEquivFim2x2 L 2 2 2 2 I_up σ_rad_sq 1 0 (Real.pi / 2) ρ wCE := by
  intro heq; have h00 := congr_fun (congr_fun heq 0) 0
  rw [paperEquivFim2x2_def, trueEquivFim2x2_def] at h00
  simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, smul_eq_mul,
    fimCThetaTheta_counterexample, trueSchurDThetaTheta_counterexample] at h00
  have hs_pos := mul_pos (radarSnrScale_pos hL hden) hρ
  have hpi2 : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos; nlinarith

/-- Counterexample to Theorem 2: at the $2 \times 2$ counterexample configuration,
the 4x4 FIM is nonsingular, its $(0,0)$ and $(1,1)$ inverse entries equal `trueGeneralCrlbTheta`
and `trueGeneralCrlbPhi`, and Theorem 2 strictly underestimates both true CRLBs. -/
theorem paperGeneralCrlb_ne_trueGeneralCrlb_counterexample {L : ℕ} {I_up σ_rad_sq ρ : ℝ}
    {s_rad : Fin L → ℂ} (hL : 0 < L) (hρ : 0 < ρ) (hden : 0 < I_up + σ_rad_sq)
    (hs_rad : ∑ l : Fin L, ‖s_rad l‖ ^ 2 = (L : ℝ)) :
    let J := fim4x4 L 2 2 2 2 I_up σ_rad_sq 1 0 (Real.pi / 2) ((Real.sqrt ρ : ℂ) • wCE) s_rad
    IsUnit J.det ∧
    J⁻¹ (Sum.inl 0) (Sum.inl 0) =
      trueGeneralCrlbTheta L 2 2 2 2 I_up σ_rad_sq 1 0 (Real.pi / 2) ρ wCE ∧
    J⁻¹ (Sum.inl 1) (Sum.inl 1) =
      trueGeneralCrlbPhi L 2 2 2 2 I_up σ_rad_sq 1 0 (Real.pi / 2) ρ wCE ∧
    paperGeneralCrlbTheta L 2 2 2 2 I_up σ_rad_sq 1 0 (Real.pi / 2) ρ wCE <
      trueGeneralCrlbTheta L 2 2 2 2 I_up σ_rad_sq 1 0 (Real.pi / 2) ρ wCE ∧
    paperGeneralCrlbPhi L 2 2 2 2 I_up σ_rad_sq 1 0 (Real.pi / 2) ρ wCE <
      trueGeneralCrlbPhi L 2 2 2 2 I_up σ_rad_sq 1 0 (Real.pi / 2) ρ wCE := by
  have hs_pos := mul_pos (radarSnrScale_pos hL hden) hρ
  have hcα : fimCAlphaAlpha 2 2 2 2 0 (Real.pi / 2) wCE ≠ 0 := by
    rw [fimCAlphaAlpha_counterexample]; norm_num
  have hdet : trueSchurDet 2 2 2 2 1 0 (Real.pi / 2) wCE ≠ 0 := by
    rw [trueSchurDet_counterexample]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 4 Real.pi_ne_zero)
  have hpi2 : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  have hmult : 10 / (29 * Real.pi ^ 2) < 2 / (5 * Real.pi ^ 2) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
  refine ⟨isUnit_det_fim4x4 hρ.le hs_rad hs_pos.ne' hcα hdet,
    fim4x4_inv_theta_eq_trueGeneralCrlbTheta hρ.le hs_rad hs_pos.ne' hcα hdet,
    fim4x4_inv_phi_eq_trueGeneralCrlbPhi hρ.le hs_rad hs_pos.ne' hcα hdet, ?_, ?_⟩
  · rw [paperGeneralCrlbTheta_eq_div_scale, trueGeneralCrlbTheta_def,
      paperGeomMultiplierTheta_counterexample, trueGeomMultiplierTheta_counterexample]
    exact div_lt_div_of_pos_right hmult hs_pos
  · rw [paperGeneralCrlbPhi_eq_div_scale, trueGeneralCrlbPhi_def,
      paperGeomMultiplierPhi_counterexample, trueGeomMultiplierPhi_counterexample]
    exact div_lt_div_of_pos_right hmult hs_pos

end Counterexample

/-- Alignment coincidence theorem: when all angle-reflection cross FIM terms vanish, Eq. (28)
and Theorem 2 coincide identically with the true Schur complement and
true CRLBs. -/
theorem trueEquivFim2x2_eq_paperEquivFim2x2_of_zero_cross
    {L N_rh N_rv N_th N_tv : ℕ} {I_up σ_rad_sq : ℝ}
    {α : ℂ} {θ φ ρ : ℝ} {w_tilde : Fin N_th × Fin N_tv → ℂ}
    (hθre : fimCThetaAlphaRe N_rh N_rv N_th N_tv α θ φ w_tilde = 0)
    (hθim : fimCThetaAlphaIm N_rh N_rv N_th N_tv α θ φ w_tilde = 0)
    (hφre : fimCPhiAlphaRe N_rh N_rv N_th N_tv α θ φ w_tilde = 0)
    (hφim : fimCPhiAlphaIm N_rh N_rv N_th N_tv α θ φ w_tilde = 0)
    (hcθθ : fimCThetaTheta N_rh N_rv N_th N_tv α θ φ w_tilde ≠ 0)
    (hcφφ : fimCPhiPhi N_rh N_rv N_th N_tv α θ φ w_tilde ≠ 0) :
    paperEquivFim2x2 L N_rh N_rv N_th N_tv I_up σ_rad_sq α θ φ ρ w_tilde =
      trueEquivFim2x2 L N_rh N_rv N_th N_tv I_up σ_rad_sq α θ φ ρ w_tilde ∧
    paperGeomMultiplierTheta N_rh N_rv N_th N_tv α θ φ w_tilde =
      trueGeomMultiplierTheta N_rh N_rv N_th N_tv α θ φ w_tilde ∧
    paperGeomMultiplierPhi N_rh N_rv N_th N_tv α θ φ w_tilde =
      trueGeomMultiplierPhi N_rh N_rv N_th N_tv α θ φ w_tilde ∧
    paperGeneralCrlbTheta L N_rh N_rv N_th N_tv I_up σ_rad_sq α θ φ ρ w_tilde =
      trueGeneralCrlbTheta L N_rh N_rv N_th N_tv I_up σ_rad_sq α θ φ ρ w_tilde ∧
    paperGeneralCrlbPhi L N_rh N_rv N_th N_tv I_up σ_rad_sq α θ φ ρ w_tilde =
      trueGeneralCrlbPhi L N_rh N_rv N_th N_tv I_up σ_rad_sq α θ φ ρ w_tilde := by
  have hdθθ : trueSchurDThetaTheta N_rh N_rv N_th N_tv α θ φ w_tilde =
      fimCThetaTheta N_rh N_rv N_th N_tv α θ φ w_tilde := by
    rw [trueSchurDThetaTheta_def, hθre, hθim]; simp
  have hdφφ : trueSchurDPhiPhi N_rh N_rv N_th N_tv α θ φ w_tilde =
      fimCPhiPhi N_rh N_rv N_th N_tv α θ φ w_tilde := by
    rw [trueSchurDPhiPhi_def, hφre, hφim]; simp
  have hdθφ : trueSchurDThetaPhi N_rh N_rv N_th N_tv α θ φ w_tilde =
      fimCThetaPhi N_rh N_rv N_th N_tv α θ φ w_tilde := by
    rw [trueSchurDThetaPhi_def, hθre, hθim, hφre, hφim]; simp
  have hGθ : paperGeomMultiplierTheta N_rh N_rv N_th N_tv α θ φ w_tilde =
      trueGeomMultiplierTheta N_rh N_rv N_th N_tv α θ φ w_tilde := by
    rw [paperGeomMultiplierTheta_def, trueGeomMultiplierTheta_def, trueSchurDet_def,
      hdθθ, hdφφ, hdθφ, ← inv_div]; field_simp [hcφφ]
  have hGφ : paperGeomMultiplierPhi N_rh N_rv N_th N_tv α θ φ w_tilde =
      trueGeomMultiplierPhi N_rh N_rv N_th N_tv α θ φ w_tilde := by
    rw [paperGeomMultiplierPhi_def, trueGeomMultiplierPhi_def, trueSchurDet_def,
      hdθθ, hdφφ, hdθφ, ← inv_div]; field_simp [hcθθ]
  refine ⟨by rw [paperEquivFim2x2_def, trueEquivFim2x2_def, hdθθ, hdφφ, hdθφ], hGθ, hGφ,
    by rw [paperGeneralCrlbTheta_eq_div_scale, trueGeneralCrlbTheta_def, hGθ],
    by rw [paperGeneralCrlbPhi_eq_div_scale, trueGeneralCrlbPhi_def, hGφ]⟩

end Papers.arxiv_2610_10598
