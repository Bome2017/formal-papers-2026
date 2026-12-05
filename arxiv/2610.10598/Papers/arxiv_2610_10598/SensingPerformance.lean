module
/- Source paper attribution (adapted work):
   Adapted from Vo Phi Son et al. (https://arxiv.org/abs/2610.10598); copyright (c) 2026 the
   author(s), CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement implied. See
   Papers/arxiv_2610_10598/README.md. -/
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
See README.md.
-/

public import Papers.arxiv_2610_10598.SystemModel
public import Papers.arxiv_2610_10598.SensingCovariance
public import Papers.arxiv_2610_10598.SensingFim
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Beam-Aligned Sensing CRLBs and Asymptotic Array Scaling

Formalizes Remarks 3–4 and Appendices D–E of Vo Phi Son, Van-Dinh Nguyen, Nhan Thanh Nguyen,
Tuan-Vu Truong, and Symeon Shatzinotas (S. Chatzinotas), *Performance Analysis and Sensing-Aware
Resource Allocation for Full-Duplex Massive MIMO ISCC Networks*
(`main_1stSubmission.tex`, `arXiv:2610.10598v1`):

1. **Remark 3 & Appendix D** (`\label{remark_tractability_CRLB}`,
   Eqs. (33)–(40), lines 247–270): centered UPA spatial orthogonality, closed-form receive
   spatial energies $U_{\mathtt{r},\theta}$, $U_{\mathtt{r},\phi}$, $U_{\mathtt{r},\theta\phi}$
   and determinant cancellation, aligned FIM constants, coincidence of both `trueGeneralCrlb*`
   and `paperGeneralCrlb*` with `alignedCrlb*`, and end-to-end $4 \times 4$ FIM inversion
   `fim4x4_inv_aligned_eq_alignedCrlb`.
2. **Remark 4 & Appendix E**: exact
   $\mathcal{O}(1/N_{\mathtt{t}})$ scaling in transmit antennas and exact
   $\mathcal{O}(1/N_{\mathtt{r}}^2)$ quadratic scaling for square receive UPAs.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2610_10598

open scoped BigOperators Matrix ComplexConjugate

/-! ### Part 1: Centered UPA Orthogonality and Receive Spatial Energies -/

private theorem star_ofReal_complex (x : ℝ) : star (x : ℂ) = (x : ℂ) :=
  Complex.conj_ofReal x

private theorem sum_centeredArrayOffset_complex (N : ℕ) :
    (∑ x : Fin N, (centeredArrayOffset N x : ℂ)) = 0 := by
  rw [← Complex.ofReal_sum, sum_centeredArrayOffset, Complex.ofReal_zero]

private theorem norm_sq_I_mul_ofReal_mul_steering (N_h N_v : ℕ) (θ φ c : ℝ)
    (p : Fin N_h × Fin N_v) :
    ‖Complex.I * (c : ℂ) * upaSteeringVec N_h N_v θ φ p‖ ^ 2 = c ^ 2 := by
  rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, norm_upaSteeringVec_apply,
    one_mul, mul_one, Real.norm_eq_abs, sq_abs]

private theorem sum_prod_centeredOffset_sq_fst (N_h N_v : ℕ) (c : ℝ) :
    ∑ p : Fin N_h × Fin N_v, c * (centeredArrayOffset N_h p.1) ^ 2 =
      c * ((N_h * N_v : ℕ) : ℝ) * ((N_h : ℝ) ^ 2 - 1) / 12 := by
  simp_rw [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum, sum_sq_centeredArrayOffset]
  push_cast; ring

private theorem sum_prod_centeredOffset_sq_snd (N_h N_v : ℕ) (c : ℝ) :
    ∑ p : Fin N_h × Fin N_v, c * (centeredArrayOffset N_v p.2) ^ 2 =
      c * ((N_h * N_v : ℕ) : ℝ) * ((N_v : ℝ) ^ 2 - 1) / 12 := by
  simp_rw [Fintype.sum_prod_type, ← Finset.mul_sum, sum_sq_centeredArrayOffset,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

private theorem sum_prod_centeredOffset_cross_zero (N_h N_v : ℕ) (c : ℝ) :
    ∑ p : Fin N_h × Fin N_v,
      c * centeredArrayOffset N_h p.1 * centeredArrayOffset N_v p.2 = 0 := by
  simp_rw [Fintype.sum_prod_type, ← Finset.mul_sum, sum_centeredArrayOffset, mul_zero,
    Finset.sum_const_zero]

/-- Spatial orthogonality $\boldsymbol{a}_{\mathtt{b}}^{\mathtt{H}}(\theta,\phi)
\dot{\boldsymbol{a}}_{\mathtt{b},\theta}(\theta,\phi) = 0$ of a centered planar array. -/
theorem inner_upaSteeringVec_derivTheta_eq_zero (N_h N_v : ℕ) (θ φ : ℝ) :
    ∑ p : Fin N_h × Fin N_v,
      star (upaSteeringVec N_h N_v θ φ p) * upaSteeringVecDerivTheta N_h N_v θ φ p = 0 := by
  have hterm : ∀ p : Fin N_h × Fin N_v,
      star (upaSteeringVec N_h N_v θ φ p) * upaSteeringVecDerivTheta N_h N_v θ φ p =
        (Complex.I * Real.pi * (Real.cos θ * Real.sin φ)) *
          (centeredArrayOffset N_h p.1 : ℂ) := fun p ↦ by
    rw [upaSteeringVecDerivTheta_def]
    calc _ = (Complex.I * Real.pi * (Real.cos θ * Real.sin φ)) * (centeredArrayOffset N_h p.1 : ℂ) *
            (star (upaSteeringVec N_h N_v θ φ p) * upaSteeringVec N_h N_v θ φ p) := by ring
      _ = _ := by rw [star_mul_self_upaSteeringVec_apply, mul_one]
  simp_rw [hterm, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum, sum_centeredArrayOffset_complex, mul_zero]

/-- Spatial orthogonality $\boldsymbol{a}_{\mathtt{b}}^{\mathtt{H}}(\theta,\phi)
\dot{\boldsymbol{a}}_{\mathtt{b},\phi}(\theta,\phi) = 0$ of a centered planar array. -/
theorem inner_upaSteeringVec_derivPhi_eq_zero (N_h N_v : ℕ) (θ φ : ℝ) :
    ∑ p : Fin N_h × Fin N_v,
      star (upaSteeringVec N_h N_v θ φ p) * upaSteeringVecDerivPhi N_h N_v θ φ p = 0 := by
  have hterm : ∀ p : Fin N_h × Fin N_v,
      star (upaSteeringVec N_h N_v θ φ p) * upaSteeringVecDerivPhi N_h N_v θ φ p =
        (Complex.I * Real.pi * (Real.sin θ * Real.cos φ)) * (centeredArrayOffset N_h p.1 : ℂ) -
          (Complex.I * Real.pi * Real.sin φ) * (centeredArrayOffset N_v p.2 : ℂ) := fun p ↦ by
    rw [upaSteeringVecDerivPhi_def]
    calc _ = ((Complex.I * Real.pi * (Real.sin θ * Real.cos φ)) *
              (centeredArrayOffset N_h p.1 : ℂ) -
            (Complex.I * Real.pi * Real.sin φ) * (centeredArrayOffset N_v p.2 : ℂ)) *
            (star (upaSteeringVec N_h N_v θ φ p) * upaSteeringVec N_h N_v θ φ p) := by ring
      _ = _ := by rw [star_mul_self_upaSteeringVec_apply, mul_one]
  simp_rw [hterm, Finset.sum_sub_distrib, Fintype.sum_prod_type]
  simp [← Finset.mul_sum, sum_centeredArrayOffset_complex]

/-- Receive UPA azimuth spatial energy $U_{\mathtt{r},\theta}$. -/
noncomputable def rxSpatialEnergyTheta (N_rh N_rv : ℕ) (θ φ : ℝ) : ℝ :=
  ((N_rh * N_rv : ℕ) : ℝ) / 12 * Real.pi ^ 2 * Real.cos θ ^ 2 * Real.sin φ ^ 2 *
    ((N_rh : ℝ) ^ 2 - 1)
theorem rxSpatialEnergyTheta_def (N_rh N_rv : ℕ) (θ φ : ℝ) :
    rxSpatialEnergyTheta N_rh N_rv θ φ =
      ((N_rh * N_rv : ℕ) : ℝ) / 12 * Real.pi ^ 2 * Real.cos θ ^ 2 * Real.sin φ ^ 2 *
        ((N_rh : ℝ) ^ 2 - 1) := by rfl

/-- Receive UPA elevation spatial energy $U_{\mathtt{r},\phi}$. -/
noncomputable def rxSpatialEnergyPhi (N_rh N_rv : ℕ) (θ φ : ℝ) : ℝ :=
  ((N_rh * N_rv : ℕ) : ℝ) / 12 * Real.pi ^ 2 *
    (((N_rh : ℝ) ^ 2 - 1) * Real.sin θ ^ 2 * Real.cos φ ^ 2 +
      ((N_rv : ℝ) ^ 2 - 1) * Real.sin φ ^ 2)
theorem rxSpatialEnergyPhi_def (N_rh N_rv : ℕ) (θ φ : ℝ) :
    rxSpatialEnergyPhi N_rh N_rv θ φ =
      ((N_rh * N_rv : ℕ) : ℝ) / 12 * Real.pi ^ 2 *
        (((N_rh : ℝ) ^ 2 - 1) * Real.sin θ ^ 2 * Real.cos φ ^ 2 +
          ((N_rv : ℝ) ^ 2 - 1) * Real.sin φ ^ 2) := by rfl

/-- Receive UPA azimuth-elevation cross spatial energy $U_{\mathtt{r},\theta\phi}$. -/
noncomputable def rxSpatialEnergyThetaPhi (N_rh N_rv : ℕ) (θ φ : ℝ) : ℝ :=
  ((N_rh * N_rv : ℕ) : ℝ) / 12 * Real.pi ^ 2 *
    Real.sin φ * Real.cos φ * Real.sin θ * Real.cos θ * ((N_rh : ℝ) ^ 2 - 1)
theorem rxSpatialEnergyThetaPhi_def (N_rh N_rv : ℕ) (θ φ : ℝ) :
    rxSpatialEnergyThetaPhi N_rh N_rv θ φ =
      ((N_rh * N_rv : ℕ) : ℝ) / 12 * Real.pi ^ 2 *
        Real.sin φ * Real.cos φ * Real.sin θ * Real.cos θ * ((N_rh : ℝ) ^ 2 - 1) := by rfl

/-- Closed-form squared norm $\|\dot{\boldsymbol{a}}_{\mathtt{r},\theta}\|^2 =
U_{\mathtt{r},\theta}$. -/
theorem sum_norm_sq_upaSteeringVecDerivTheta_eq (N_rh N_rv : ℕ) (θ φ : ℝ) :
    ∑ r : Fin N_rh × Fin N_rv, ‖upaSteeringVecDerivTheta N_rh N_rv θ φ r‖ ^ 2 =
      rxSpatialEnergyTheta N_rh N_rv θ φ := by
  have hterm : ∀ r : Fin N_rh × Fin N_rv,
      ‖upaSteeringVecDerivTheta N_rh N_rv θ φ r‖ ^ 2 =
        (Real.pi ^ 2 * Real.cos θ ^ 2 * Real.sin φ ^ 2) * (centeredArrayOffset N_rh r.1) ^ 2 := by
    intro r; rw [upaSteeringVecDerivTheta_def]
    have hEq : Complex.I * Real.pi * centeredArrayOffset N_rh r.1 * (Real.cos θ * Real.sin φ) *
        upaSteeringVec N_rh N_rv θ φ r =
        Complex.I * ((Real.pi * centeredArrayOffset N_rh r.1 * (Real.cos θ * Real.sin φ) : ℝ) : ℂ) *
          upaSteeringVec N_rh N_rv θ φ r := by push_cast; ring
    rw [hEq, norm_sq_I_mul_ofReal_mul_steering]; ring
  simp_rw [hterm]
  rw [sum_prod_centeredOffset_sq_fst, rxSpatialEnergyTheta_def]; ring

/-- Closed-form squared norm $\|\dot{\boldsymbol{a}}_{\mathtt{r},\phi}\|^2 =
U_{\mathtt{r},\phi}$. -/
theorem sum_norm_sq_upaSteeringVecDerivPhi_eq (N_rh N_rv : ℕ) (θ φ : ℝ) :
    ∑ r : Fin N_rh × Fin N_rv, ‖upaSteeringVecDerivPhi N_rh N_rv θ φ r‖ ^ 2 =
      rxSpatialEnergyPhi N_rh N_rv θ φ := by
  have hterm : ∀ r : Fin N_rh × Fin N_rv,
      ‖upaSteeringVecDerivPhi N_rh N_rv θ φ r‖ ^ 2 =
        (Real.pi ^ 2 * Real.sin θ ^ 2 * Real.cos φ ^ 2) * (centeredArrayOffset N_rh r.1) ^ 2 -
        (2 * Real.pi ^ 2 * Real.sin θ * Real.cos φ * Real.sin φ) *
          centeredArrayOffset N_rh r.1 * centeredArrayOffset N_rv r.2 +
        (Real.pi ^ 2 * Real.sin φ ^ 2) * (centeredArrayOffset N_rv r.2) ^ 2 := by
    intro r; rw [upaSteeringVecDerivPhi_def]
    have hEq : Complex.I * Real.pi * (centeredArrayOffset N_rh r.1 * (Real.sin θ * Real.cos φ) -
        centeredArrayOffset N_rv r.2 * Real.sin φ) * upaSteeringVec N_rh N_rv θ φ r =
        Complex.I * ((Real.pi * (centeredArrayOffset N_rh r.1 * (Real.sin θ * Real.cos φ) -
          centeredArrayOffset N_rv r.2 * Real.sin φ) : ℝ) : ℂ) *
          upaSteeringVec N_rh N_rv θ φ r := by push_cast; ring
    rw [hEq, norm_sq_I_mul_ofReal_mul_steering]; ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [sum_prod_centeredOffset_sq_fst, sum_prod_centeredOffset_cross_zero,
    sum_prod_centeredOffset_sq_snd, rxSpatialEnergyPhi_def]; ring

/-- Closed-form inner product $\dot{\boldsymbol{a}}_{\mathtt{r},\theta}^{\mathtt{H}}
\dot{\boldsymbol{a}}_{\mathtt{r},\phi} = U_{\mathtt{r},\theta\phi}$. -/
theorem sum_inner_upaSteeringVecDerivTheta_derivPhi_eq (N_rh N_rv : ℕ) (θ φ : ℝ) :
    ∑ r : Fin N_rh × Fin N_rv,
      star (upaSteeringVecDerivTheta N_rh N_rv θ φ r) *
        upaSteeringVecDerivPhi N_rh N_rv θ φ r =
      (rxSpatialEnergyThetaPhi N_rh N_rv θ φ : ℂ) := by
  have hterm : ∀ r : Fin N_rh × Fin N_rv,
      star (upaSteeringVecDerivTheta N_rh N_rv θ φ r) * upaSteeringVecDerivPhi N_rh N_rv θ φ r =
      (((Real.pi ^ 2 * Real.sin φ * Real.cos φ * Real.sin θ * Real.cos θ) *
          (centeredArrayOffset N_rh r.1) ^ 2 -
        (Real.pi ^ 2 * Real.cos θ * Real.sin φ ^ 2) *
          centeredArrayOffset N_rh r.1 * centeredArrayOffset N_rv r.2 : ℝ) : ℂ) := by
    intro r
    rw [upaSteeringVecDerivTheta_def, upaSteeringVecDerivPhi_def]
    have hstar : star (Complex.I * ↑Real.pi * ↑(centeredArrayOffset N_rh r.1) *
        (↑(Real.cos θ) * ↑(Real.sin φ)) * upaSteeringVec N_rh N_rv θ φ r) =
      -Complex.I * ↑Real.pi * ↑(centeredArrayOffset N_rh r.1) *
        (↑(Real.cos θ) * ↑(Real.sin φ)) * star (upaSteeringVec N_rh N_rv θ φ r) := by
      simp only [star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
    rw [hstar]
    calc _ = (-Complex.I * Complex.I) *
          (↑Real.pi ^ 2 * ↑(Real.sin φ) * ↑(Real.cos φ) * ↑(Real.sin θ) * ↑(Real.cos θ) *
            ↑(centeredArrayOffset N_rh r.1) ^ 2 -
          ↑Real.pi ^ 2 * ↑(Real.cos θ) * ↑(Real.sin φ) ^ 2 *
            ↑(centeredArrayOffset N_rh r.1) * ↑(centeredArrayOffset N_rv r.2)) *
          (star (upaSteeringVec N_rh N_rv θ φ r) * upaSteeringVec N_rh N_rv θ φ r) := by ring
      _ = _ := by
        rw [star_mul_self_upaSteeringVec_apply, mul_one, neg_mul, Complex.I_mul_I,
          neg_neg, one_mul]; push_cast; ring
  simp_rw [hterm, ← Complex.ofReal_sum]
  congr 1; rw [Finset.sum_sub_distrib, sum_prod_centeredOffset_sq_fst,
    sum_prod_centeredOffset_cross_zero, rxSpatialEnergyThetaPhi_def]; ring

/-- Receive spatial energy determinant cancellation identity
$U_{\mathtt{r},\theta} U_{\mathtt{r},\phi} - U_{\mathtt{r},\theta\phi}^2 =
\left(\frac{N_{\mathtt{r}}\pi^2}{12}\right)^2 \cos^2\theta \sin^4\phi
(N_{\mathtt{rh}}^2 - 1)(N_{\mathtt{rv}}^2 - 1)$. -/
theorem rxSpatialEnergy_det_eq (N_rh N_rv : ℕ) (θ φ : ℝ) :
    rxSpatialEnergyTheta N_rh N_rv θ φ * rxSpatialEnergyPhi N_rh N_rv θ φ -
      rxSpatialEnergyThetaPhi N_rh N_rv θ φ ^ 2 =
    (((N_rh * N_rv : ℕ) : ℝ) * Real.pi ^ 2 / 12) ^ 2 *
      Real.cos θ ^ 2 * Real.sin φ ^ 4 * ((N_rh : ℝ) ^ 2 - 1) * ((N_rv : ℝ) ^ 2 - 1) := by
  rw [rxSpatialEnergyTheta_def, rxSpatialEnergyPhi_def, rxSpatialEnergyThetaPhi_def]; ring

/-! ### Part 2: Aligned Beamformer Projections and FIM Constant Simplifications -/

private theorem one_div_sqrt_mul_cast_eq_sqrt (N_th N_tv : ℕ) :
    ((1 / Real.sqrt (N_th * N_tv : ℝ) : ℂ) * ((N_th : ℂ) * (N_tv : ℂ))) =
      (Real.sqrt (N_th * N_tv : ℝ) : ℂ) := by
  exact_mod_cast show (1 / Real.sqrt (N_th * N_tv : ℝ)) * ((N_th : ℝ) * (N_tv : ℝ)) =
      Real.sqrt (N_th * N_tv : ℝ) by rw [one_div, inv_mul_eq_div, Real.div_sqrt]
private theorem norm_sq_sqrt_nat_mul (N_th N_tv : ℕ) (z : ℂ) :
    ‖(Real.sqrt (N_th * N_tv : ℝ) : ℂ) * z‖ ^ 2 = (N_th * N_tv : ℝ) * ‖z‖ ^ 2 := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
    Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg N_th) (Nat.cast_nonneg N_tv))]
private theorem aligned_rank2_mulVec {N_rh N_rv N_th N_tv : ℕ} {θ φ : ℝ}
    (A : Matrix (Fin N_rh × Fin N_rv) (Fin N_th × Fin N_tv) ℂ)
    (f : Fin N_rh × Fin N_rv → ℂ) (g : Fin N_th × Fin N_tv → ℂ)
    (hA : ∀ r t, A r t =
      f r * star (upaSteeringVec N_th N_tv θ φ t) + upaSteeringVec N_rh N_rv θ φ r * star (g t))
    (horth : ∑ t : Fin N_th × Fin N_tv, star (upaSteeringVec N_th N_tv θ φ t) * g t = 0) :
    A.mulVec (alignedUnitBeamformer N_th N_tv θ φ) =
      fun r ↦ (Real.sqrt (N_th * N_tv : ℝ) : ℂ) * f r := by
  ext r; simp only [Matrix.mulVec, dotProduct, hA, alignedUnitBeamformer_apply]
  have hrew : ∀ t : Fin N_th × Fin N_tv,
      (f r * star (upaSteeringVec N_th N_tv θ φ t) +
        upaSteeringVec N_rh N_rv θ φ r * star (g t)) *
        ((1 / Real.sqrt (N_th * N_tv : ℝ) : ℂ) * upaSteeringVec N_th N_tv θ φ t) =
      (f r * (1 / Real.sqrt (N_th * N_tv : ℝ) : ℂ)) *
        (star (upaSteeringVec N_th N_tv θ φ t) * upaSteeringVec N_th N_tv θ φ t) +
      (upaSteeringVec N_rh N_rv θ φ r * (1 / Real.sqrt (N_th * N_tv : ℝ) : ℂ)) *
        star (star (upaSteeringVec N_th N_tv θ φ t) * g t) := fun t ↦ by
    simp only [star_mul', star_star]; ring
  simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum, ← star_sum,
    sum_star_mul_self_upaSteeringVec, horth, star_zero, mul_zero, add_zero]
  rw [mul_assoc, one_div_sqrt_mul_cast_eq_sqrt, mul_comm]

/-- Beam-aligned target response projection $\boldsymbol{G}\tilde{\boldsymbol{w}}$. -/
theorem targetResponseMatrix_mulVec_aligned (N_rh N_rv N_th N_tv : ℕ) (θ φ : ℝ) :
    (targetResponseMatrix N_rh N_rv N_th N_tv θ φ).mulVec
      (alignedUnitBeamformer N_th N_tv θ φ) =
    fun r ↦ (Real.sqrt (N_th * N_tv : ℝ) : ℂ) * upaSteeringVec N_rh N_rv θ φ r :=
  aligned_rank2_mulVec (targetResponseMatrix N_rh N_rv N_th N_tv θ φ)
    (upaSteeringVec N_rh N_rv θ φ) (fun _ ↦ 0)
    (fun r t ↦ by simp [targetResponseMatrix_apply]) (by simp)
/-- Aligned azimuth derivative projection $\dot{\boldsymbol{G}}_\theta\tilde{\boldsymbol{w}}$. -/
theorem targetResponseDerivTheta_mulVec_aligned (N_rh N_rv N_th N_tv : ℕ) (θ φ : ℝ) :
    (targetResponseDerivTheta N_rh N_rv N_th N_tv θ φ).mulVec
      (alignedUnitBeamformer N_th N_tv θ φ) =
    fun r ↦ (Real.sqrt (N_th * N_tv : ℝ) : ℂ) * upaSteeringVecDerivTheta N_rh N_rv θ φ r :=
  aligned_rank2_mulVec (targetResponseDerivTheta N_rh N_rv N_th N_tv θ φ)
    (upaSteeringVecDerivTheta N_rh N_rv θ φ) (upaSteeringVecDerivTheta N_th N_tv θ φ)
    (targetResponseDerivTheta_apply N_rh N_rv N_th N_tv θ φ)
    (inner_upaSteeringVec_derivTheta_eq_zero N_th N_tv θ φ)
/-- Aligned elevation derivative projection $\dot{\boldsymbol{G}}_\phi\tilde{\boldsymbol{w}}$. -/
theorem targetResponseDerivPhi_mulVec_aligned (N_rh N_rv N_th N_tv : ℕ) (θ φ : ℝ) :
    (targetResponseDerivPhi N_rh N_rv N_th N_tv θ φ).mulVec
      (alignedUnitBeamformer N_th N_tv θ φ) =
    fun r ↦ (Real.sqrt (N_th * N_tv : ℝ) : ℂ) * upaSteeringVecDerivPhi N_rh N_rv θ φ r :=
  aligned_rank2_mulVec (targetResponseDerivPhi N_rh N_rv N_th N_tv θ φ)
    (upaSteeringVecDerivPhi N_rh N_rv θ φ) (upaSteeringVecDerivPhi N_th N_tv θ φ)
    (targetResponseDerivPhi_apply N_rh N_rv N_th N_tv θ φ)
    (inner_upaSteeringVec_derivPhi_eq_zero N_th N_tv θ φ)

/-- Beam-aligned azimuth FIM constant $\tilde{c}_{\theta\theta}$. -/
theorem fimCThetaTheta_aligned (N_rh N_rv N_th N_tv : ℕ) (α : ℂ) (θ φ : ℝ) :
    fimCThetaTheta N_rh N_rv N_th N_tv α θ φ (alignedUnitBeamformer N_th N_tv θ φ) =
      ‖α‖ ^ 2 * (N_th * N_tv : ℝ) * rxSpatialEnergyTheta N_rh N_rv θ φ := by
  rw [fimCThetaTheta_eq_sum_norm_sq, targetResponseDerivTheta_mulVec_aligned]
  simp_rw [norm_sq_sqrt_nat_mul, ← Finset.mul_sum, sum_norm_sq_upaSteeringVecDerivTheta_eq]; ring
/-- Beam-aligned elevation FIM constant $\tilde{c}_{\phi\phi}$. -/
theorem fimCPhiPhi_aligned (N_rh N_rv N_th N_tv : ℕ) (α : ℂ) (θ φ : ℝ) :
    fimCPhiPhi N_rh N_rv N_th N_tv α θ φ (alignedUnitBeamformer N_th N_tv θ φ) =
      ‖α‖ ^ 2 * (N_th * N_tv : ℝ) * rxSpatialEnergyPhi N_rh N_rv θ φ := by
  rw [fimCPhiPhi_eq_sum_norm_sq, targetResponseDerivPhi_mulVec_aligned]
  simp_rw [norm_sq_sqrt_nat_mul, ← Finset.mul_sum, sum_norm_sq_upaSteeringVecDerivPhi_eq]; ring
/-- Beam-aligned cross angular FIM constant $\tilde{c}_{\theta\phi}$. -/
theorem fimCThetaPhi_aligned (N_rh N_rv N_th N_tv : ℕ) (α : ℂ) (θ φ : ℝ) :
    fimCThetaPhi N_rh N_rv N_th N_tv α θ φ (alignedUnitBeamformer N_th N_tv θ φ) =
      ‖α‖ ^ 2 * (N_th * N_tv : ℝ) * rxSpatialEnergyThetaPhi N_rh N_rv θ φ := by
  rw [fimCThetaPhi_eq_re_dotProduct, targetResponseDerivTheta_mulVec_aligned,
    targetResponseDerivPhi_mulVec_aligned]; unfold dotProduct
  have hsq : ((Real.sqrt (N_th * N_tv : ℝ) : ℂ) * (Real.sqrt (N_th * N_tv : ℝ) : ℂ)) =
      ((N_th * N_tv : ℝ) : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (mul_nonneg (Nat.cast_nonneg N_th) (Nat.cast_nonneg N_tv))
  have hterm : ∀ r : Fin N_rh × Fin N_rv,
      star ((Real.sqrt (N_th * N_tv : ℝ) : ℂ) * upaSteeringVecDerivPhi N_rh N_rv θ φ r) *
        ((Real.sqrt (N_th * N_tv : ℝ) : ℂ) * upaSteeringVecDerivTheta N_rh N_rv θ φ r) =
      ((N_th * N_tv : ℝ) : ℂ) *
        star (star (upaSteeringVecDerivTheta N_rh N_rv θ φ r) *
          upaSteeringVecDerivPhi N_rh N_rv θ φ r) := fun r ↦ by
    simp only [star_mul', star_star, star_ofReal_complex]
    calc _ = (↑(Real.sqrt (↑N_th * ↑N_tv)) * ↑(Real.sqrt (↑N_th * ↑N_tv))) *
          (upaSteeringVecDerivTheta N_rh N_rv θ φ r *
            star (upaSteeringVecDerivPhi N_rh N_rv θ φ r)) := by ring
      _ = _ := by rw [hsq]
  simp_rw [Pi.star_apply, hterm, ← Finset.mul_sum, ← star_sum,
    sum_inner_upaSteeringVecDerivTheta_derivPhi_eq, star_ofReal_complex,
    ← Complex.ofReal_mul, Complex.ofReal_re]; ring
/-- Beam-aligned reflection-coefficient FIM scalar $\tilde{c}_{\alpha\alpha}$. -/
theorem fimCAlphaAlpha_aligned (N_rh N_rv N_th N_tv : ℕ) (θ φ : ℝ) :
    fimCAlphaAlpha N_rh N_rv N_th N_tv θ φ (alignedUnitBeamformer N_th N_tv θ φ) =
      (N_th * N_tv : ℝ) * (N_rh * N_rv : ℝ) := by
  rw [fimCAlphaAlpha_eq_sum_norm_sq, targetResponseMatrix_mulVec_aligned]
  simp_rw [norm_sq_sqrt_nat_mul, ← Finset.mul_sum, sum_norm_sq_upaSteeringVec]

private theorem trace_targetResponse_orthog_aligned_eq_zero {N_rh N_rv N_th N_tv : ℕ} {θ φ : ℝ}
    (B : Matrix (Fin N_rh × Fin N_rv) (Fin N_th × Fin N_tv) ℂ) (f : Fin N_rh × Fin N_rv → ℂ)
    (hB : B.mulVec (alignedUnitBeamformer N_th N_tv θ φ) =
      fun r ↦ (Real.sqrt (N_th * N_tv : ℝ) : ℂ) * f r)
    (horth : ∑ r : Fin N_rh × Fin N_rv, star (upaSteeringVec N_rh N_rv θ φ r) * f r = 0) :
    (targetResponseMatrix N_rh N_rv N_th N_tv θ φ *
      Matrix.vecMulVec (alignedUnitBeamformer N_th N_tv θ φ)
        (star (alignedUnitBeamformer N_th N_tv θ φ)) * B.conjTranspose).trace = 0 := by
  rw [trace_mul_vecMulVec_conjTranspose_eq_dotProduct, targetResponseMatrix_mulVec_aligned, hB]
  unfold dotProduct
  have hterm : ∀ r : Fin N_rh × Fin N_rv,
      star ((Real.sqrt (N_th * N_tv : ℝ) : ℂ) * f r) *
        ((Real.sqrt (N_th * N_tv : ℝ) : ℂ) * upaSteeringVec N_rh N_rv θ φ r) =
      ((Real.sqrt (N_th * N_tv : ℝ) : ℂ) * (Real.sqrt (N_th * N_tv : ℝ) : ℂ)) *
        star (star (upaSteeringVec N_rh N_rv θ φ r) * f r) := fun r ↦ by
    simp only [star_mul', star_star, star_ofReal_complex]; ring
  simp_rw [Pi.star_apply, hterm, ← Finset.mul_sum, ← star_sum, horth, star_zero, mul_zero]

/-- Vanishing of the beam-aligned $(\theta, \Re\alpha)$ cross FIM entry. -/
theorem fimCThetaAlphaRe_aligned (N_rh N_rv N_th N_tv : ℕ) (α : ℂ) (θ φ : ℝ) :
    fimCThetaAlphaRe N_rh N_rv N_th N_tv α θ φ (alignedUnitBeamformer N_th N_tv θ φ) = 0 := by
  rw [fimCThetaAlphaRe_def, trace_targetResponse_orthog_aligned_eq_zero _ _
    (targetResponseDerivTheta_mulVec_aligned N_rh N_rv N_th N_tv θ φ)
    (inner_upaSteeringVec_derivTheta_eq_zero N_rh N_rv θ φ)]; simp
/-- Vanishing of the beam-aligned $(\theta, \Im\alpha)$ cross FIM entry. -/
theorem fimCThetaAlphaIm_aligned (N_rh N_rv N_th N_tv : ℕ) (α : ℂ) (θ φ : ℝ) :
    fimCThetaAlphaIm N_rh N_rv N_th N_tv α θ φ (alignedUnitBeamformer N_th N_tv θ φ) = 0 := by
  rw [fimCThetaAlphaIm_def, trace_targetResponse_orthog_aligned_eq_zero _ _
    (targetResponseDerivTheta_mulVec_aligned N_rh N_rv N_th N_tv θ φ)
    (inner_upaSteeringVec_derivTheta_eq_zero N_rh N_rv θ φ)]; simp
/-- Vanishing of the beam-aligned $(\phi, \Re\alpha)$ cross FIM entry. -/
theorem fimCPhiAlphaRe_aligned (N_rh N_rv N_th N_tv : ℕ) (α : ℂ) (θ φ : ℝ) :
    fimCPhiAlphaRe N_rh N_rv N_th N_tv α θ φ (alignedUnitBeamformer N_th N_tv θ φ) = 0 := by
  rw [fimCPhiAlphaRe_def, trace_targetResponse_orthog_aligned_eq_zero _ _
    (targetResponseDerivPhi_mulVec_aligned N_rh N_rv N_th N_tv θ φ)
    (inner_upaSteeringVec_derivPhi_eq_zero N_rh N_rv θ φ)]; simp
/-- Vanishing of the beam-aligned $(\phi, \Im\alpha)$ cross FIM entry. -/
theorem fimCPhiAlphaIm_aligned (N_rh N_rv N_th N_tv : ℕ) (α : ℂ) (θ φ : ℝ) :
    fimCPhiAlphaIm N_rh N_rv N_th N_tv α θ φ (alignedUnitBeamformer N_th N_tv θ φ) = 0 := by
  rw [fimCPhiAlphaIm_def, trace_targetResponse_orthog_aligned_eq_zero _ _
    (targetResponseDerivPhi_mulVec_aligned N_rh N_rv N_th N_tv θ φ)
    (inner_upaSteeringVec_derivPhi_eq_zero N_rh N_rv θ φ)]; simp

/-! ### Part 3: End-to-End Beam-Aligned CRLB Identities -/

section AlignedCrlb

variable {K_MEC K_com : Type*} [Fintype K_MEC] [Fintype K_com]

private theorem sq_sub_one_pos {N : ℕ} (hN : 1 < N) : 0 < (N : ℝ) ^ 2 - 1 := by
  have h : (1 : ℝ) < (N : ℝ) := Nat.one_lt_cast.mpr hN; nlinarith
private theorem nat_mul_cast_pos {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : 0 < ((a * b : ℕ) : ℝ) :=
  Nat.cast_pos.mpr (Nat.mul_pos ha hb)
private theorem trueSchurDThetaTheta_aligned (N_rh N_rv N_th N_tv : ℕ) (α : ℂ) (θ φ : ℝ) :
    trueSchurDThetaTheta N_rh N_rv N_th N_tv α θ φ (alignedUnitBeamformer N_th N_tv θ φ) =
      ‖α‖ ^ 2 * (N_th * N_tv : ℝ) * rxSpatialEnergyTheta N_rh N_rv θ φ := by
  rw [trueSchurDThetaTheta_def, fimCThetaTheta_aligned, fimCThetaAlphaRe_aligned,
    fimCThetaAlphaIm_aligned]; simp
private theorem trueSchurDPhiPhi_aligned (N_rh N_rv N_th N_tv : ℕ) (α : ℂ) (θ φ : ℝ) :
    trueSchurDPhiPhi N_rh N_rv N_th N_tv α θ φ (alignedUnitBeamformer N_th N_tv θ φ) =
      ‖α‖ ^ 2 * (N_th * N_tv : ℝ) * rxSpatialEnergyPhi N_rh N_rv θ φ := by
  rw [trueSchurDPhiPhi_def, fimCPhiPhi_aligned, fimCPhiAlphaRe_aligned,
    fimCPhiAlphaIm_aligned]; simp
private theorem trueSchurDThetaPhi_aligned (N_rh N_rv N_th N_tv : ℕ) (α : ℂ) (θ φ : ℝ) :
    trueSchurDThetaPhi N_rh N_rv N_th N_tv α θ φ (alignedUnitBeamformer N_th N_tv θ φ) =
      ‖α‖ ^ 2 * (N_th * N_tv : ℝ) * rxSpatialEnergyThetaPhi N_rh N_rv θ φ := by
  rw [trueSchurDThetaPhi_def, fimCThetaPhi_aligned, fimCThetaAlphaRe_aligned,
    fimCThetaAlphaIm_aligned, fimCPhiAlphaRe_aligned, fimCPhiAlphaIm_aligned]; simp
private theorem trueSchurDet_aligned (N_rh N_rv N_th N_tv : ℕ) (α : ℂ) (θ φ : ℝ) :
    trueSchurDet N_rh N_rv N_th N_tv α θ φ (alignedUnitBeamformer N_th N_tv θ φ) =
      (‖α‖ ^ 2 * (N_th * N_tv : ℝ)) ^ 2 *
        ((((N_rh * N_rv : ℕ) : ℝ) * Real.pi ^ 2 / 12) ^ 2 *
          Real.cos θ ^ 2 * Real.sin φ ^ 4 * ((N_rh : ℝ) ^ 2 - 1) * ((N_rv : ℝ) ^ 2 - 1)) := by
  rw [trueSchurDet_def, trueSchurDThetaTheta_aligned, trueSchurDPhiPhi_aligned,
    trueSchurDThetaPhi_aligned, ← rxSpatialEnergy_det_eq]; ring

private theorem trueGeomMultiplierTheta_aligned {N_rh N_rv N_th N_tv : ℕ}
    (hNth : 0 < N_th) (hNtv : 0 < N_tv) (hNrh : 1 < N_rh) (hNrv : 1 < N_rv)
    {α : ℂ} (hα : α ≠ 0) {θ φ : ℝ} (hcosθ : Real.cos θ ≠ 0) (hsinφ : Real.sin φ ≠ 0) :
    trueGeomMultiplierTheta N_rh N_rv N_th N_tv α θ φ (alignedUnitBeamformer N_th N_tv θ φ) =
      12 / (‖α‖ ^ 2 * ((N_th * N_tv : ℕ) : ℝ) * ((N_rh * N_rv : ℕ) : ℝ) * Real.pi ^ 2) *
        ((((N_rh : ℝ) ^ 2 - 1) * Real.sin θ ^ 2 * Real.cos φ ^ 2 +
            ((N_rv : ℝ) ^ 2 - 1) * Real.sin φ ^ 2) /
          (Real.cos θ ^ 2 * Real.sin φ ^ 4 * ((N_rh : ℝ) ^ 2 - 1) * ((N_rv : ℝ) ^ 2 - 1))) := by
  rw [trueGeomMultiplierTheta_def, trueSchurDPhiPhi_aligned, trueSchurDet_aligned,
    rxSpatialEnergyPhi_def]
  have hNr := ne_of_gt (nat_mul_cast_pos (Nat.zero_lt_of_lt hNrh) (Nat.zero_lt_of_lt hNrv))
  have hNt := ne_of_gt (nat_mul_cast_pos hNth hNtv)
  have hα2 : ‖α‖ ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos (norm_pos_iff.mpr hα))
  push_cast at hNr hNt ⊢
  field_simp [hα2, hNt, Real.pi_ne_zero, hNr, ne_of_gt (sq_sub_one_pos hNrh),
    ne_of_gt (sq_sub_one_pos hNrv), hcosθ, hsinφ]

private theorem trueGeomMultiplierPhi_aligned {N_rh N_rv N_th N_tv : ℕ}
    (hNth : 0 < N_th) (hNtv : 0 < N_tv) (hNrh : 1 < N_rh) (hNrv : 1 < N_rv)
    {α : ℂ} (hα : α ≠ 0) {θ φ : ℝ} (hcosθ : Real.cos θ ≠ 0) (hsinφ : Real.sin φ ≠ 0) :
    trueGeomMultiplierPhi N_rh N_rv N_th N_tv α θ φ (alignedUnitBeamformer N_th N_tv θ φ) =
      12 / (‖α‖ ^ 2 * ((N_th * N_tv : ℕ) : ℝ) * ((N_rh * N_rv : ℕ) : ℝ) * Real.pi ^ 2 *
        Real.sin φ ^ 2 * ((N_rv : ℝ) ^ 2 - 1)) := by
  rw [trueGeomMultiplierPhi_def, trueSchurDThetaTheta_aligned, trueSchurDet_aligned,
    rxSpatialEnergyTheta_def]
  have hNr := ne_of_gt (nat_mul_cast_pos (Nat.zero_lt_of_lt hNrh) (Nat.zero_lt_of_lt hNrv))
  have hNt := ne_of_gt (nat_mul_cast_pos hNth hNtv)
  have hα2 : ‖α‖ ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos (norm_pos_iff.mpr hα))
  push_cast at hNr hNt ⊢
  field_simp [hα2, hNt, Real.pi_ne_zero, hNr, ne_of_gt (sq_sub_one_pos hNrh),
    ne_of_gt (sq_sub_one_pos hNrv), hcosθ, hsinφ]

private theorem paper_coinc_aligned {L N_rh N_rv N_th N_tv : ℕ} {I_up σ_rad_sq : ℝ}
    (hNth : 0 < N_th) (hNtv : 0 < N_tv) (hNrh : 1 < N_rh) (hNrv : 1 < N_rv)
    {α : ℂ} (hα : α ≠ 0) {θ φ ρ : ℝ} (hcosθ : Real.cos θ ≠ 0) (hsinφ : Real.sin φ ≠ 0) :
    paperGeneralCrlbTheta L N_rh N_rv N_th N_tv I_up σ_rad_sq α θ φ ρ
      (alignedUnitBeamformer N_th N_tv θ φ) =
    trueGeneralCrlbTheta L N_rh N_rv N_th N_tv I_up σ_rad_sq α θ φ ρ
      (alignedUnitBeamformer N_th N_tv θ φ) ∧
    paperGeneralCrlbPhi L N_rh N_rv N_th N_tv I_up σ_rad_sq α θ φ ρ
      (alignedUnitBeamformer N_th N_tv θ φ) =
    trueGeneralCrlbPhi L N_rh N_rv N_th N_tv I_up σ_rad_sq α θ φ ρ
      (alignedUnitBeamformer N_th N_tv θ φ) := by
  have hNt : 0 < (N_th : ℝ) * (N_tv : ℝ) := by exact_mod_cast nat_mul_cast_pos hNth hNtv
  have hNr := nat_mul_cast_pos (Nat.zero_lt_of_lt hNrh) (Nat.zero_lt_of_lt hNrv)
  have hα2 : 0 < ‖α‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hα)
  have hcθθ :
      fimCThetaTheta N_rh N_rv N_th N_tv α θ φ (alignedUnitBeamformer N_th N_tv θ φ) ≠ 0 := by
    rw [fimCThetaTheta_aligned, rxSpatialEnergyTheta_def]
    exact ne_of_gt (mul_pos (mul_pos hα2 hNt) (mul_pos (mul_pos (mul_pos (mul_pos
      (div_pos hNr (by norm_num)) (sq_pos_of_pos Real.pi_pos)) (sq_pos_of_ne_zero hcosθ))
      (sq_pos_of_ne_zero hsinφ)) (sq_sub_one_pos hNrh)))
  have hcφφ : fimCPhiPhi N_rh N_rv N_th N_tv α θ φ (alignedUnitBeamformer N_th N_tv θ φ) ≠ 0 := by
    rw [fimCPhiPhi_aligned, rxSpatialEnergyPhi_def]
    exact ne_of_gt (mul_pos (mul_pos hα2 hNt) (mul_pos (mul_pos (div_pos hNr (by norm_num))
      (sq_pos_of_pos Real.pi_pos)) (add_pos_of_nonneg_of_pos
        (mul_nonneg (mul_nonneg (sq_sub_one_pos hNrh).le (sq_nonneg _)) (sq_nonneg _))
        (mul_pos (sq_sub_one_pos hNrv) (sq_pos_of_ne_zero hsinφ)))))
  have h := trueEquivFim2x2_eq_paperEquivFim2x2_of_zero_cross (L := L) (I_up := I_up)
    (σ_rad_sq := σ_rad_sq) (ρ := ρ) (fimCThetaAlphaRe_aligned N_rh N_rv N_th N_tv α θ φ)
    (fimCThetaAlphaIm_aligned N_rh N_rv N_th N_tv α θ φ)
    (fimCPhiAlphaRe_aligned N_rh N_rv N_th N_tv α θ φ)
    (fimCPhiAlphaIm_aligned N_rh N_rv N_th N_tv α θ φ) hcθθ hcφφ
  exact ⟨h.2.2.2.1, h.2.2.2.2⟩

/-- Under perfect beam alignment, `trueGeneralCrlbTheta` equals `alignedCrlbTheta`. -/
theorem trueGeneralCrlbTheta_aligned_eq_alignedCrlbTheta
    {L N_rh N_rv N_th N_tv : ℕ} (hNth : 0 < N_th) (hNtv : 0 < N_tv)
    (hNrh : 1 < N_rh) (hNrv : 1 < N_rv)
    (p_MEC β_MEC : K_MEC → ℝ) (p_com β_com : K_com → ℝ)
    (χ_SI σ_c_sq : ℝ) {α : ℂ} (hα : α ≠ 0) {θ φ : ℝ}
    (hcosθ : Real.cos θ ≠ 0) (hsinφ : Real.sin φ ≠ 0) (ρ : ℝ) :
    trueGeneralCrlbTheta L N_rh N_rv N_th N_tv
      (uplinkSensingInterf p_MEC β_MEC p_com β_com) (radarEffNoiseVar χ_SI σ_c_sq ρ)
      α θ φ ρ (alignedUnitBeamformer N_th N_tv θ φ) =
    alignedCrlbTheta L (N_th * N_tv) N_rh N_rv p_MEC β_MEC p_com β_com
      χ_SI σ_c_sq (‖α‖ ^ 2) θ φ ρ := by
  rw [trueGeneralCrlbTheta_def, trueGeomMultiplierTheta_aligned hNth hNtv hNrh hNrv hα hcosθ hsinφ,
    radarSnrScale_def, alignedCrlbTheta_def, crlbDeltaTheta_def]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]; ring

/-- Under perfect beam alignment, `trueGeneralCrlbPhi` equals `alignedCrlbPhi`. -/
theorem trueGeneralCrlbPhi_aligned_eq_alignedCrlbPhi
    {L N_rh N_rv N_th N_tv : ℕ} (hNth : 0 < N_th) (hNtv : 0 < N_tv)
    (hNrh : 1 < N_rh) (hNrv : 1 < N_rv)
    (p_MEC β_MEC : K_MEC → ℝ) (p_com β_com : K_com → ℝ)
    (χ_SI σ_c_sq : ℝ) {α : ℂ} (hα : α ≠ 0) {θ φ : ℝ}
    (hcosθ : Real.cos θ ≠ 0) (hsinφ : Real.sin φ ≠ 0) (ρ : ℝ) :
    trueGeneralCrlbPhi L N_rh N_rv N_th N_tv
      (uplinkSensingInterf p_MEC β_MEC p_com β_com) (radarEffNoiseVar χ_SI σ_c_sq ρ)
      α θ φ ρ (alignedUnitBeamformer N_th N_tv θ φ) =
    alignedCrlbPhi L (N_th * N_tv) N_rh N_rv p_MEC β_MEC p_com β_com
      χ_SI σ_c_sq (‖α‖ ^ 2) φ ρ := by
  rw [trueGeneralCrlbPhi_def, trueGeomMultiplierPhi_aligned hNth hNtv hNrh hNrv hα hcosθ hsinφ,
    radarSnrScale_def, alignedCrlbPhi_def, crlbDeltaPhi_def]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]; ring

/-- Under perfect beam alignment, `paperGeneralCrlbTheta` coincides with `alignedCrlbTheta`. -/
theorem paperGeneralCrlbTheta_aligned_eq_alignedCrlbTheta
    {L N_rh N_rv N_th N_tv : ℕ} (hNth : 0 < N_th) (hNtv : 0 < N_tv)
    (hNrh : 1 < N_rh) (hNrv : 1 < N_rv)
    (p_MEC β_MEC : K_MEC → ℝ) (p_com β_com : K_com → ℝ)
    (χ_SI σ_c_sq : ℝ) {α : ℂ} (hα : α ≠ 0) {θ φ : ℝ}
    (hcosθ : Real.cos θ ≠ 0) (hsinφ : Real.sin φ ≠ 0) (ρ : ℝ) :
    paperGeneralCrlbTheta L N_rh N_rv N_th N_tv
      (uplinkSensingInterf p_MEC β_MEC p_com β_com) (radarEffNoiseVar χ_SI σ_c_sq ρ)
      α θ φ ρ (alignedUnitBeamformer N_th N_tv θ φ) =
    alignedCrlbTheta L (N_th * N_tv) N_rh N_rv p_MEC β_MEC p_com β_com
      χ_SI σ_c_sq (‖α‖ ^ 2) θ φ ρ := by
  rw [(paper_coinc_aligned hNth hNtv hNrh hNrv hα hcosθ hsinφ).1]
  exact trueGeneralCrlbTheta_aligned_eq_alignedCrlbTheta hNth hNtv hNrh hNrv
    p_MEC β_MEC p_com β_com χ_SI σ_c_sq hα hcosθ hsinφ ρ

/-- Under perfect beam alignment, `paperGeneralCrlbPhi` coincides with `alignedCrlbPhi`. -/
theorem paperGeneralCrlbPhi_aligned_eq_alignedCrlbPhi
    {L N_rh N_rv N_th N_tv : ℕ} (hNth : 0 < N_th) (hNtv : 0 < N_tv)
    (hNrh : 1 < N_rh) (hNrv : 1 < N_rv)
    (p_MEC β_MEC : K_MEC → ℝ) (p_com β_com : K_com → ℝ)
    (χ_SI σ_c_sq : ℝ) {α : ℂ} (hα : α ≠ 0) {θ φ : ℝ}
    (hcosθ : Real.cos θ ≠ 0) (hsinφ : Real.sin φ ≠ 0) (ρ : ℝ) :
    paperGeneralCrlbPhi L N_rh N_rv N_th N_tv
      (uplinkSensingInterf p_MEC β_MEC p_com β_com) (radarEffNoiseVar χ_SI σ_c_sq ρ)
      α θ φ ρ (alignedUnitBeamformer N_th N_tv θ φ) =
    alignedCrlbPhi L (N_th * N_tv) N_rh N_rv p_MEC β_MEC p_com β_com
      χ_SI σ_c_sq (‖α‖ ^ 2) φ ρ := by
  rw [(paper_coinc_aligned hNth hNtv hNrh hNrv hα hcosθ hsinφ).2]
  exact trueGeneralCrlbPhi_aligned_eq_alignedCrlbPhi hNth hNtv hNrh hNrv
    p_MEC β_MEC p_com β_com χ_SI σ_c_sq hα hcosθ hsinφ ρ

/-- End-to-end beam-aligned CRLB identity from the $4 \times 4$ Slepian–Bangs FIM
$\boldsymbol{J}_{\boldsymbol{\omega}}$ at
$\boldsymbol{w} = \sqrt{\rho}\tilde{\boldsymbol{w}}_{\mathrm{aligned}}$: $\boldsymbol{J}$ is
nonsingular and its angular inverse diagonal entries equal `alignedCrlbTheta` and
`alignedCrlbPhi`. -/
theorem fim4x4_inv_aligned_eq_alignedCrlb
    {L N_rh N_rv N_th N_tv : ℕ} (hL : 0 < L) (hNth : 0 < N_th) (hNtv : 0 < N_tv)
    (hNrh : 1 < N_rh) (hNrv : 1 < N_rv)
    (p_MEC β_MEC : K_MEC → ℝ) (p_com β_com : K_com → ℝ)
    (χ_SI σ_c_sq : ℝ) {α : ℂ} (hα : α ≠ 0) {θ φ ρ : ℝ}
    (hcosθ : Real.cos θ ≠ 0) (hsinφ : Real.sin φ ≠ 0) (hρ : 0 < ρ)
    (hden : 0 < uplinkSensingInterf p_MEC β_MEC p_com β_com + radarEffNoiseVar χ_SI σ_c_sq ρ)
    {s_rad : Fin L → ℂ} (hs_rad : ∑ l : Fin L, ‖s_rad l‖ ^ 2 = (L : ℝ)) :
    let J := fim4x4 L N_rh N_rv N_th N_tv
      (uplinkSensingInterf p_MEC β_MEC p_com β_com) (radarEffNoiseVar χ_SI σ_c_sq ρ)
      α θ φ ((Real.sqrt ρ : ℂ) • alignedUnitBeamformer N_th N_tv θ φ) s_rad
    IsUnit (Matrix.det J) ∧
    J⁻¹ (Sum.inl 0) (Sum.inl 0) =
      alignedCrlbTheta L (N_th * N_tv) N_rh N_rv p_MEC β_MEC p_com β_com
        χ_SI σ_c_sq (‖α‖ ^ 2) θ φ ρ ∧
    J⁻¹ (Sum.inl 1) (Sum.inl 1) =
      alignedCrlbPhi L (N_th * N_tv) N_rh N_rv p_MEC β_MEC p_com β_com
        χ_SI σ_c_sq (‖α‖ ^ 2) φ ρ := by
  have hs := ne_of_gt (mul_pos (radarSnrScale_pos hL hden) hρ)
  have hNt : 0 < (N_th : ℝ) * (N_tv : ℝ) := by exact_mod_cast nat_mul_cast_pos hNth hNtv
  have hNr := nat_mul_cast_pos (Nat.zero_lt_of_lt hNrh) (Nat.zero_lt_of_lt hNrv)
  have hcα : fimCAlphaAlpha N_rh N_rv N_th N_tv θ φ (alignedUnitBeamformer N_th N_tv θ φ) ≠ 0 := by
    rw [fimCAlphaAlpha_aligned]; exact ne_of_gt (mul_pos hNt (by exact_mod_cast hNr))
  have hdet : trueSchurDet N_rh N_rv N_th N_tv α θ φ (alignedUnitBeamformer N_th N_tv θ φ) ≠ 0 := by
    rw [trueSchurDet_aligned]
    have hA : 0 < ((N_rh * N_rv : ℕ) : ℝ) * Real.pi ^ 2 / 12 :=
      div_pos (mul_pos hNr (sq_pos_of_pos Real.pi_pos)) (by norm_num)
    have hsin4 : 0 < Real.sin φ ^ 4 := by
      have : Real.sin φ ^ 4 = (Real.sin φ ^ 2) ^ 2 := by ring
      rw [this]; exact sq_pos_of_pos (sq_pos_of_ne_zero hsinφ)
    exact ne_of_gt (mul_pos (sq_pos_of_pos (mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hα)) hNt))
      (mul_pos (mul_pos (mul_pos (mul_pos (sq_pos_of_pos hA) (sq_pos_of_ne_zero hcosθ)) hsin4)
        (sq_sub_one_pos hNrh)) (sq_sub_one_pos hNrv)))
  refine ⟨isUnit_det_fim4x4 hρ.le hs_rad hs hcα hdet, ?_, ?_⟩
  · rw [fim4x4_inv_theta_eq_trueGeneralCrlbTheta hρ.le hs_rad hs hcα hdet]
    exact trueGeneralCrlbTheta_aligned_eq_alignedCrlbTheta hNth hNtv hNrh hNrv
      p_MEC β_MEC p_com β_com χ_SI σ_c_sq hα hcosθ hsinφ ρ
  · rw [fim4x4_inv_phi_eq_trueGeneralCrlbPhi hρ.le hs_rad hs hcα hdet]
    exact trueGeneralCrlbPhi_aligned_eq_alignedCrlbPhi hNth hNtv hNrh hNrv
      p_MEC β_MEC p_com β_com χ_SI σ_c_sq hα hcosθ hsinφ ρ

end AlignedCrlb

/-! ### Part 4: Asymptotic Antenna Scaling Laws -/

section AsymptoticScaling

variable {K_MEC K_com : Type*} [Fintype K_MEC] [Fintype K_com]

private theorem tendsto_inv_nat_of_mul_eq {f : ℕ → ℝ} (h0 : f 0 = 0)
    (hmul : ∀ N_t : ℕ, N_t ≠ 0 → (N_t : ℝ) * f N_t = f 1) :
    Filter.Tendsto f Filter.atTop (nhds 0) := by
  have hfun : f = fun N_t : ℕ ↦ f 1 * (1 / (N_t : ℝ)) := by
    ext N_t; by_cases hNt : N_t = 0
    · subst hNt; simp [h0]
    · have hNt_cast : (N_t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNt
      rw [← hmul N_t hNt]; field_simp [hNt_cast]
  rw [hfun, ← mul_zero (f 1)]
  exact tendsto_const_nhds.mul tendsto_one_div_atTop_nhds_zero_nat

/-- Exact $\mathcal{O}(1/N_{\mathtt{t}})$ scaling identity for `alignedCrlbTheta`. -/
theorem mul_alignedCrlbTheta_eq_one (L : ℕ) {N_t : ℕ} (hNt : N_t ≠ 0) (N_rh N_rv : ℕ)
    (p_MEC β_MEC : K_MEC → ℝ) (p_com β_com : K_com → ℝ) (χ_SI σ_c_sq α_sq θ φ ρ : ℝ) :
    (N_t : ℝ) * alignedCrlbTheta L N_t N_rh N_rv p_MEC β_MEC p_com β_com χ_SI σ_c_sq α_sq θ φ ρ =
    alignedCrlbTheta L 1 N_rh N_rv p_MEC β_MEC p_com β_com χ_SI σ_c_sq α_sq θ φ ρ := by
  simp_rw [alignedCrlbTheta_def, crlbDeltaTheta_def]
  have hcancel : (N_t : ℝ) * (N_t : ℝ)⁻¹ = 1 := mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hNt)
  simp only [Nat.cast_one, mul_one, div_eq_mul_inv, mul_inv]
  linear_combination
    (uplinkSensingInterf p_MEC β_MEC p_com β_com + radarEffNoiseVar χ_SI σ_c_sq ρ) * ρ⁻¹ *
      (6 * (L : ℝ)⁻¹ * α_sq⁻¹ * ((N_rh * N_rv : ℕ) : ℝ)⁻¹ * (Real.pi ^ 2)⁻¹ *
        ((((N_rh : ℝ) ^ 2 - 1) * Real.sin θ ^ 2 * Real.cos φ ^ 2 +
          ((N_rv : ℝ) ^ 2 - 1) * Real.sin φ ^ 2) *
        (Real.cos θ ^ 2)⁻¹ * (Real.sin φ ^ 4)⁻¹ * ((N_rh : ℝ) ^ 2 - 1)⁻¹ *
          ((N_rv : ℝ) ^ 2 - 1)⁻¹)) * hcancel

/-- Exact $\mathcal{O}(1/N_{\mathtt{t}})$ scaling identity for `alignedCrlbPhi`. -/
theorem mul_alignedCrlbPhi_eq_one (L : ℕ) {N_t : ℕ} (hNt : N_t ≠ 0) (N_rh N_rv : ℕ)
    (p_MEC β_MEC : K_MEC → ℝ) (p_com β_com : K_com → ℝ) (χ_SI σ_c_sq α_sq φ ρ : ℝ) :
    (N_t : ℝ) * alignedCrlbPhi L N_t N_rh N_rv p_MEC β_MEC p_com β_com χ_SI σ_c_sq α_sq φ ρ =
    alignedCrlbPhi L 1 N_rh N_rv p_MEC β_MEC p_com β_com χ_SI σ_c_sq α_sq φ ρ := by
  simp_rw [alignedCrlbPhi_def, crlbDeltaPhi_def]
  have hcancel : (N_t : ℝ) * (N_t : ℝ)⁻¹ = 1 := mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hNt)
  simp only [Nat.cast_one, mul_one, div_eq_mul_inv, mul_inv]
  linear_combination
    (uplinkSensingInterf p_MEC β_MEC p_com β_com + radarEffNoiseVar χ_SI σ_c_sq ρ) * ρ⁻¹ *
      (6 * (L : ℝ)⁻¹ * α_sq⁻¹ * ((N_rh * N_rv : ℕ) : ℝ)⁻¹ * (Real.pi ^ 2)⁻¹ *
        (Real.sin φ ^ 2)⁻¹ * ((N_rv : ℝ) ^ 2 - 1)⁻¹) * hcancel

/-- As $N_{\mathtt{t}} \to \infty$, `alignedCrlbTheta` converges to $0$. -/
theorem tendsto_alignedCrlbTheta_atTop_Nt (L N_rh N_rv : ℕ)
    (p_MEC β_MEC : K_MEC → ℝ) (p_com β_com : K_com → ℝ) (χ_SI σ_c_sq α_sq θ φ ρ : ℝ) :
    Filter.Tendsto (fun N_t : ℕ ↦
      alignedCrlbTheta L N_t N_rh N_rv p_MEC β_MEC p_com β_com χ_SI σ_c_sq α_sq θ φ ρ)
      Filter.atTop (nhds 0) :=
  tendsto_inv_nat_of_mul_eq (by simp [alignedCrlbTheta_def, crlbDeltaTheta_def])
    fun _ hNt ↦ mul_alignedCrlbTheta_eq_one L hNt N_rh N_rv p_MEC β_MEC p_com β_com
      χ_SI σ_c_sq α_sq θ φ ρ

/-- As $N_{\mathtt{t}} \to \infty$, `alignedCrlbPhi` converges to $0$. -/
theorem tendsto_alignedCrlbPhi_atTop_Nt (L N_rh N_rv : ℕ)
    (p_MEC β_MEC : K_MEC → ℝ) (p_com β_com : K_com → ℝ) (χ_SI σ_c_sq α_sq φ ρ : ℝ) :
    Filter.Tendsto (fun N_t : ℕ ↦
      alignedCrlbPhi L N_t N_rh N_rv p_MEC β_MEC p_com β_com χ_SI σ_c_sq α_sq φ ρ)
      Filter.atTop (nhds 0) :=
  tendsto_inv_nat_of_mul_eq (by simp [alignedCrlbPhi_def, crlbDeltaPhi_def])
    fun _ hNt ↦ mul_alignedCrlbPhi_eq_one L hNt N_rh N_rv p_MEC β_MEC p_com β_com
      χ_SI σ_c_sq α_sq φ ρ

/-- Proportionality constant for $\mathrm{CRLB}_\theta$ under a square receive UPA. -/
noncomputable def squareRxCrlbCoeffTheta (L N_t : ℕ)
    (p_MEC β_MEC : K_MEC → ℝ) (p_com β_com : K_com → ℝ) (χ_SI σ_c_sq α_sq θ φ ρ : ℝ) : ℝ :=
  (uplinkSensingInterf p_MEC β_MEC p_com β_com + radarEffNoiseVar χ_SI σ_c_sq ρ) / ρ *
    (6 / ((L : ℝ) * α_sq * (N_t : ℝ) * Real.pi ^ 2)) *
    ((Real.sin θ ^ 2 * Real.cos φ ^ 2 + Real.sin φ ^ 2) / (Real.cos θ ^ 2 * Real.sin φ ^ 4))
theorem squareRxCrlbCoeffTheta_def (L N_t : ℕ)
    (p_MEC β_MEC : K_MEC → ℝ) (p_com β_com : K_com → ℝ) (χ_SI σ_c_sq α_sq θ φ ρ : ℝ) :
    squareRxCrlbCoeffTheta L N_t p_MEC β_MEC p_com β_com χ_SI σ_c_sq α_sq θ φ ρ =
      (uplinkSensingInterf p_MEC β_MEC p_com β_com + radarEffNoiseVar χ_SI σ_c_sq ρ) / ρ *
        (6 / ((L : ℝ) * α_sq * (N_t : ℝ) * Real.pi ^ 2)) *
        ((Real.sin θ ^ 2 * Real.cos φ ^ 2 + Real.sin φ ^ 2) /
          (Real.cos θ ^ 2 * Real.sin φ ^ 4)) := by rfl

/-- Proportionality constant for $\mathrm{CRLB}_\phi$ under a square receive UPA. -/
noncomputable def squareRxCrlbCoeffPhi (L N_t : ℕ)
    (p_MEC β_MEC : K_MEC → ℝ) (p_com β_com : K_com → ℝ) (χ_SI σ_c_sq α_sq φ ρ : ℝ) : ℝ :=
  (uplinkSensingInterf p_MEC β_MEC p_com β_com + radarEffNoiseVar χ_SI σ_c_sq ρ) / ρ *
    (6 / ((L : ℝ) * α_sq * (N_t : ℝ) * Real.pi ^ 2 * Real.sin φ ^ 2))
theorem squareRxCrlbCoeffPhi_def (L N_t : ℕ)
    (p_MEC β_MEC : K_MEC → ℝ) (p_com β_com : K_com → ℝ) (χ_SI σ_c_sq α_sq φ ρ : ℝ) :
    squareRxCrlbCoeffPhi L N_t p_MEC β_MEC p_com β_com χ_SI σ_c_sq α_sq φ ρ =
      (uplinkSensingInterf p_MEC β_MEC p_com β_com + radarEffNoiseVar χ_SI σ_c_sq ρ) / ρ *
        (6 / ((L : ℝ) * α_sq * (N_t : ℝ) * Real.pi ^ 2 * Real.sin φ ^ 2)) := by rfl

/-- Exact $\frac{1}{M^2(M^2 - 1)}$ factorization of `alignedCrlbTheta` for a square receive UPA. -/
theorem alignedCrlbTheta_square_rx_eq (L N_t : ℕ) {M : ℕ} (hM : 1 < M)
    (p_MEC β_MEC : K_MEC → ℝ) (p_com β_com : K_com → ℝ) (χ_SI σ_c_sq α_sq θ φ ρ : ℝ) :
    alignedCrlbTheta L N_t M M p_MEC β_MEC p_com β_com χ_SI σ_c_sq α_sq θ φ ρ =
      squareRxCrlbCoeffTheta L N_t p_MEC β_MEC p_com β_com χ_SI σ_c_sq α_sq θ φ ρ *
        (1 / ((M : ℝ) ^ 2 * ((M : ℝ) ^ 2 - 1))) := by
  rw [alignedCrlbTheta_def, crlbDeltaTheta_def, squareRxCrlbCoeffTheta_def]
  have hM_sq : (M : ℝ) ^ 2 - 1 ≠ 0 := ne_of_gt (sq_sub_one_pos hM)
  push_cast
  have hnum : ((M : ℝ) ^ 2 - 1) * Real.sin θ ^ 2 * Real.cos φ ^ 2 +
      ((M : ℝ) ^ 2 - 1) * Real.sin φ ^ 2 =
      ((M : ℝ) ^ 2 - 1) * (Real.sin θ ^ 2 * Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
  have hden : Real.cos θ ^ 2 * Real.sin φ ^ 4 * ((M : ℝ) ^ 2 - 1) * ((M : ℝ) ^ 2 - 1) =
      ((M : ℝ) ^ 2 - 1) * (Real.cos θ ^ 2 * Real.sin φ ^ 4 * ((M : ℝ) ^ 2 - 1)) := by ring
  rw [hnum, hden, mul_div_mul_left _ _ hM_sq]; simp only [div_eq_mul_inv, mul_inv]; ring

/-- Exact $\frac{1}{M^2(M^2 - 1)}$ factorization of `alignedCrlbPhi` for a square receive UPA. -/
theorem alignedCrlbPhi_square_rx_eq (L N_t M : ℕ)
    (p_MEC β_MEC : K_MEC → ℝ) (p_com β_com : K_com → ℝ) (χ_SI σ_c_sq α_sq φ ρ : ℝ) :
    alignedCrlbPhi L N_t M M p_MEC β_MEC p_com β_com χ_SI σ_c_sq α_sq φ ρ =
      squareRxCrlbCoeffPhi L N_t p_MEC β_MEC p_com β_com χ_SI σ_c_sq α_sq φ ρ *
        (1 / ((M : ℝ) ^ 2 * ((M : ℝ) ^ 2 - 1))) := by
  rw [alignedCrlbPhi_def, crlbDeltaPhi_def, squareRxCrlbCoeffPhi_def]
  push_cast; simp only [div_eq_mul_inv, mul_inv]; ring

private theorem tendsto_sq_div_sq_sub_one_atTop :
    Filter.Tendsto (fun M : ℕ ↦ ((M : ℝ) ^ 2) ^ 2 * (1 / ((M : ℝ) ^ 2 * ((M : ℝ) ^ 2 - 1))))
      Filter.atTop (nhds 1) := by
  have hsq0 : Filter.Tendsto (fun M : ℕ ↦ (1 / (M : ℝ)) ^ 2) Filter.atTop (nhds 0) := by
    simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2
  have hsub : Filter.Tendsto (fun M : ℕ ↦ 1 - (1 / (M : ℝ)) ^ 2) Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hsq0
  have h1 : Filter.Tendsto (fun M : ℕ ↦ (1 - (1 / (M : ℝ)) ^ 2)⁻¹) Filter.atTop (nhds 1) := by
    simpa using hsub.inv₀ one_ne_zero
  refine h1.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 1] with M hM
  field_simp [Nat.cast_ne_zero.mpr (by omega : M ≠ 0), ne_of_gt (sq_sub_one_pos hM)]

private theorem tendsto_sq_mul_square_rx_aux {f : ℕ → ℝ} {c : ℝ}
    (hf : ∀ M : ℕ, 1 < M → f M = c * (1 / ((M : ℝ) ^ 2 * ((M : ℝ) ^ 2 - 1)))) :
    Filter.Tendsto (fun M : ℕ ↦ ((M : ℝ) ^ 2) ^ 2 * f M) Filter.atTop (nhds c) := by
  have hlim : Filter.Tendsto
      (fun M : ℕ ↦ c * (((M : ℝ) ^ 2) ^ 2 * (1 / ((M : ℝ) ^ 2 * ((M : ℝ) ^ 2 - 1)))))
      Filter.atTop (nhds c) := by
    simpa using (tendsto_const_nhds (x := c)).mul tendsto_sq_div_sq_sub_one_atTop
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 1] with M hM
  rw [hf M hM]; ring

/-- Quadratic $\mathcal{O}(1/N_{\mathtt{r}}^2)$ asymptotic scaling of `alignedCrlbTheta` for a
square receive UPA ($N_{\mathtt{r}} = M^2$). -/
theorem tendsto_sq_mul_alignedCrlbTheta_square_rx_atTop (L N_t : ℕ)
    (p_MEC β_MEC : K_MEC → ℝ) (p_com β_com : K_com → ℝ) (χ_SI σ_c_sq α_sq θ φ ρ : ℝ) :
    Filter.Tendsto (fun M : ℕ ↦ ((M : ℝ) ^ 2) ^ 2 *
      alignedCrlbTheta L N_t M M p_MEC β_MEC p_com β_com χ_SI σ_c_sq α_sq θ φ ρ) Filter.atTop
      (nhds (squareRxCrlbCoeffTheta L N_t p_MEC β_MEC p_com β_com χ_SI σ_c_sq α_sq θ φ ρ)) :=
  tendsto_sq_mul_square_rx_aux fun _ hM ↦ alignedCrlbTheta_square_rx_eq L N_t hM
    p_MEC β_MEC p_com β_com χ_SI σ_c_sq α_sq θ φ ρ

/-- Quadratic $\mathcal{O}(1/N_{\mathtt{r}}^2)$ asymptotic scaling of `alignedCrlbPhi` for a
square receive UPA ($N_{\mathtt{r}} = M^2$). -/
theorem tendsto_sq_mul_alignedCrlbPhi_square_rx_atTop (L N_t : ℕ)
    (p_MEC β_MEC : K_MEC → ℝ) (p_com β_com : K_com → ℝ) (χ_SI σ_c_sq α_sq φ ρ : ℝ) :
    Filter.Tendsto (fun M : ℕ ↦ ((M : ℝ) ^ 2) ^ 2 *
      alignedCrlbPhi L N_t M M p_MEC β_MEC p_com β_com χ_SI σ_c_sq α_sq φ ρ) Filter.atTop
      (nhds (squareRxCrlbCoeffPhi L N_t p_MEC β_MEC p_com β_com χ_SI σ_c_sq α_sq φ ρ)) :=
  tendsto_sq_mul_square_rx_aux fun M _ ↦ alignedCrlbPhi_square_rx_eq L N_t M
    p_MEC β_MEC p_com β_com χ_SI σ_c_sq α_sq φ ρ

end AsymptoticScaling

end Papers.arxiv_2610_10598
