module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vo Phi Son, Van-Dinh Nguyen, Nhan Thanh
   Nguyen, Tuan-Vu Truong, Symeon Shatzinotas, "Performance Analysis and Sensing-Aware Resource
   Allocation for Full-Duplex Massive MIMO ISCC Networks", arXiv:2610.10598,
   https://arxiv.org/abs/2610.10598. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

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

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# System Model for Full-Duplex Massive MIMO ISCC Networks

This module formalizes Section II (System Model) and the core closed-form communication and radar
sensing performance quantities from Sections III and IV of Vo Phi Son, Van-Dinh Nguyen,
Nhan Thanh Nguyen, Tuan-Vu Truong, and Symeon Shatzinotas (S. Chatzinotas), *Performance Analysis
and Sensing-Aware Resource Allocation for Full-Duplex Massive MIMO ISCC Networks*
(`main_1stSubmission.tex`, `arXiv:2610.10598v1`).

## Main declarations

- **Uplink pilot training and MMSE CSI estimation** (Section II-A.1, Eq. (1)):
  `pilotDuration`, `mmseEstVar`, `mmseErrVar`, `mmseEstVar_add_mmseErrVar`, `mmseEstVar_lt_fading`.
- **Centered UPA steering vectors, target response matrix, Rician RSI, and ZF signal model**
  (Section II-A.2, Eqs. (2)–(7)):
  `centeredArrayOffset`, `sum_centeredArrayOffset`, `sum_sq_centeredArrayOffset`,
  `upaSteeringHoriz`, `upaSteeringVert`, `upaSteeringVec`, `targetResponseMatrix`,
  `alignedUnitBeamformer`, `ricianSIFadingMatrix`, `rsiChannelMatrix`, `apReceivedSignal`,
  `zfCombinerMatrix`, `zfCombinerMatrix_conjTranspose_mul`, `zfPostProcessedSignal`,
  `zfPostProcessedSignal_eq_decomp`, `zfPostProcessedSignal_zfCombinerMatrix_eq_decomp`.
- **Radar sensing signal model** (Section II-B, Eqs. (8)–(9)):
  `radarTransmitMatrix`, `radarSignalVec`, `radarSnapshotInterfNoise`, `radarEquivSignal`,
  `apReceivedSignal_eq_echo_add_radarSnapshotInterfNoise`.
- **Shared closed-form communication and sensing quantities** (Sections III & IV):
  `upaDirichletKernel`, `horizDirichletKernel`, `vertDirichletKernel`, `interUserErrorInterf`,
  `radarCrossInterf`, `uplinkRateFormula`, `mecUplinkRate`, `commUplinkRate`,
  `uplinkSensingInterf`, `radarEffNoiseVar`, `crlbDeltaTheta`, `crlbDeltaPhi`,
  `alignedCrlbTheta`, `alignedCrlbPhi`.

## Source correspondence

All declarations live in `namespace Papers.arxiv_2610_10598` and correspond 1-to-1 to
`main_1stSubmission.tex`:
- Section II-A.1 (`\label{sec_Communications_model}`, lines 72–75, Eq. (1)):
  `pilotDuration`, `mmseEstVar`, `mmseErrVar`, `mmseEstVar_add_mmseErrVar`.
- Section II-A.2 (lines 78–107, Eqs. (2)–(7)):
  `apReceivedSignal`, `upaSteeringVec`, `upaSteeringHoriz`,
  `upaSteeringVert`, `targetResponseMatrix`,
  `ricianSIFadingMatrix`, `rsiChannelMatrix`, `zfCombinerMatrix`,
  `zfPostProcessedSignal`.
- Section II-B (lines 108–123, Eqs. (8)–(9)):
  `radarTransmitMatrix`, `radarSignalVec`, `radarEquivSignal`,
  `radarSnapshotInterfNoise`.
- Shared closed-form performance metrics from Theorems 1–2, Lemma 1, Remark 3, and Section IV:
  `horizDirichletKernel`, `vertDirichletKernel`, `interUserErrorInterf`, `radarCrossInterf`,
  `mecUplinkRate`, `commUplinkRate`, `uplinkSensingInterf`, `radarEffNoiseVar`,
  `crlbDeltaTheta`, `crlbDeltaPhi`, `alignedCrlbTheta`, `alignedCrlbPhi`.
-/

public section

namespace Papers.arxiv_2610_10598

open scoped BigOperators Matrix ComplexConjugate

/-! ### Section II-A.1: Uplink Pilot Training and MMSE CSI Estimation -/

/-- The pilot training phase duration $t_p = \tau_p T_s$, where $\tau_p$ is the pilot sequence
length and $T_s$ is the symbol period. -/
def pilotDuration (τ_p T_s : ℝ) : ℝ := τ_p * T_s

theorem pilotDuration_def (τ_p T_s : ℝ) : pilotDuration τ_p T_s = τ_p * T_s := by rfl

theorem pilotDuration_pos {τ_p T_s : ℝ} (hτ : 0 < τ_p) (hT : 0 < T_s) :
    0 < pilotDuration τ_p T_s :=
  mul_pos hτ hT

/-- The MMSE channel-estimate variance
$\xi_u = \frac{\tau_p \vartheta_u \beta_u^2}{\tau_p \vartheta_u \beta_u + \sigma_c^2}$. -/
noncomputable def mmseEstVar (τ_p ϑ_u β_u σ_c_sq : ℝ) : ℝ :=
  (τ_p * ϑ_u * β_u ^ 2) / (τ_p * ϑ_u * β_u + σ_c_sq)

theorem mmseEstVar_def (τ_p ϑ_u β_u σ_c_sq : ℝ) :
    mmseEstVar τ_p ϑ_u β_u σ_c_sq = (τ_p * ϑ_u * β_u ^ 2) / (τ_p * ϑ_u * β_u + σ_c_sq) := by rfl

/-- The MMSE channel-estimation error variance
$\epsilon_u = \frac{\beta_u \sigma_c^2}{\tau_p \vartheta_u \beta_u + \sigma_c^2}$. -/
noncomputable def mmseErrVar (τ_p ϑ_u β_u σ_c_sq : ℝ) : ℝ :=
  (β_u * σ_c_sq) / (τ_p * ϑ_u * β_u + σ_c_sq)

theorem mmseErrVar_def (τ_p ϑ_u β_u σ_c_sq : ℝ) :
    mmseErrVar τ_p ϑ_u β_u σ_c_sq = (β_u * σ_c_sq) / (τ_p * ϑ_u * β_u + σ_c_sq) := by rfl

/-- Orthogonal variance decomposition $\xi_u + \epsilon_u = \beta_u$ of the MMSE channel estimate
and estimation error. -/
theorem mmseEstVar_add_mmseErrVar {τ_p ϑ_u β_u σ_c_sq : ℝ}
    (h : τ_p * ϑ_u * β_u + σ_c_sq ≠ 0) :
    mmseEstVar τ_p ϑ_u β_u σ_c_sq + mmseErrVar τ_p ϑ_u β_u σ_c_sq = β_u := by
  unfold mmseEstVar mmseErrVar
  rw [← add_div]
  have hnum : τ_p * ϑ_u * β_u ^ 2 + β_u * σ_c_sq = β_u * (τ_p * ϑ_u * β_u + σ_c_sq) := by ring
  rw [hnum, mul_div_cancel_right₀ β_u h]

theorem mmseEstVar_pos {τ_p ϑ_u β_u σ_c_sq : ℝ}
    (hτ : 0 < τ_p) (hϑ : 0 < ϑ_u) (hβ : 0 < β_u) (hσ : 0 ≤ σ_c_sq) :
    0 < mmseEstVar τ_p ϑ_u β_u σ_c_sq := by
  unfold mmseEstVar
  exact div_pos (mul_pos (mul_pos hτ hϑ) (sq_pos_of_pos hβ))
    (add_pos_of_pos_of_nonneg (mul_pos (mul_pos hτ hϑ) hβ) hσ)

theorem mmseErrVar_pos {τ_p ϑ_u β_u σ_c_sq : ℝ}
    (hτ : 0 ≤ τ_p) (hϑ : 0 ≤ ϑ_u) (hβ : 0 < β_u) (hσ : 0 < σ_c_sq) :
    0 < mmseErrVar τ_p ϑ_u β_u σ_c_sq := by
  unfold mmseErrVar
  exact div_pos (mul_pos hβ hσ)
    (add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg hτ hϑ) hβ.le) hσ)

theorem mmseEstVar_nonneg {τ_p ϑ_u β_u σ_c_sq : ℝ}
    (hτ : 0 ≤ τ_p) (hϑ : 0 ≤ ϑ_u) (hβ : 0 ≤ β_u) (hσ : 0 ≤ σ_c_sq) :
    0 ≤ mmseEstVar τ_p ϑ_u β_u σ_c_sq := by
  unfold mmseEstVar
  exact div_nonneg (mul_nonneg (mul_nonneg hτ hϑ) (sq_nonneg β_u))
    (add_nonneg (mul_nonneg (mul_nonneg hτ hϑ) hβ) hσ)

theorem mmseErrVar_nonneg {τ_p ϑ_u β_u σ_c_sq : ℝ}
    (hτ : 0 ≤ τ_p) (hϑ : 0 ≤ ϑ_u) (hβ : 0 ≤ β_u) (hσ : 0 ≤ σ_c_sq) :
    0 ≤ mmseErrVar τ_p ϑ_u β_u σ_c_sq := by
  unfold mmseErrVar
  exact div_nonneg (mul_nonneg hβ hσ)
    (add_nonneg (mul_nonneg (mul_nonneg hτ hϑ) hβ) hσ)

/-- Under positive noise variance $\sigma_c^2 > 0$, the MMSE channel-estimate variance is strictly
smaller than the large-scale fading coefficient $\beta_u$. -/
theorem mmseEstVar_lt_fading {τ_p ϑ_u β_u σ_c_sq : ℝ}
    (hτ : 0 ≤ τ_p) (hϑ : 0 ≤ ϑ_u) (hβ : 0 < β_u) (hσ : 0 < σ_c_sq) :
    mmseEstVar τ_p ϑ_u β_u σ_c_sq < β_u := by
  have hden : 0 < τ_p * ϑ_u * β_u + σ_c_sq :=
    add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg hτ hϑ) hβ.le) hσ
  have hsum := mmseEstVar_add_mmseErrVar (ne_of_gt hden)
  have herr := mmseErrVar_pos hτ hϑ hβ hσ
  linarith

/-! ### Section II-A.2: Centered UPA Steering Vectors and Array Geometry -/

/-- Centered array element offset $(n + 1) - \frac{N + 1}{2}$ for an $N$-element uniform linear
sub-array indexed by $0$-based `n : Fin N`. -/
noncomputable def centeredArrayOffset (N : ℕ) (n : Fin N) : ℝ :=
  ((n : ℕ) : ℝ) + 1 - ((N : ℝ) + 1) / 2

theorem centeredArrayOffset_def (N : ℕ) (n : Fin N) :
    centeredArrayOffset N n = ((n : ℕ) : ℝ) + 1 - ((N : ℝ) + 1) / 2 := by rfl

/-- Reversing the element index negates the centered array offset. -/
theorem centeredArrayOffset_rev (N : ℕ) (n : Fin N) :
    centeredArrayOffset N (Fin.rev n) = -centeredArrayOffset N n := by
  unfold centeredArrayOffset
  rw [Fin.val_rev]
  have hn : (n : ℕ) + 1 ≤ N := n.isLt
  have hcast : ((N - ((n : ℕ) + 1) : ℕ) : ℝ) = (N : ℝ) - (((n : ℕ) : ℝ) + 1) := by
    rw [Nat.cast_sub hn, Nat.cast_add, Nat.cast_one]
  rw [hcast]
  ring

private theorem sum_range_cast (N : ℕ) :
    ∑ k ∈ Finset.range N, (k : ℝ) = (N : ℝ) * ((N : ℝ) - 1) / 2 := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private theorem sum_range_cast_sq (N : ℕ) :
    ∑ k ∈ Finset.range N, (k : ℝ) ^ 2 =
      (N : ℝ) * ((N : ℝ) - 1) * (2 * (N : ℝ) - 1) / 6 := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- The centered array element offsets sum to zero:
$\sum_{n=1}^{N} \left(n - \frac{N+1}{2}\right) = 0$. -/
theorem sum_centeredArrayOffset (N : ℕ) :
    ∑ n : Fin N, centeredArrayOffset N n = 0 := by
  unfold centeredArrayOffset
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (k : ℝ) + 1 - ((N : ℝ) + 1) / 2)]
  have hrew : ∀ k ∈ Finset.range N,
      (k : ℝ) + 1 - ((N : ℝ) + 1) / 2 = (k : ℝ) + (1 - ((N : ℝ) + 1) / 2) := fun _ _ ↦ by ring
  rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, sum_range_cast,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

/-- Closed-form sum of squared centered array element offsets:
$\sum_{n=1}^{N} \left(n - \frac{N+1}{2}\right)^2 = \frac{N(N^2 - 1)}{12}$. -/
theorem sum_sq_centeredArrayOffset (N : ℕ) :
    ∑ n : Fin N, (centeredArrayOffset N n) ^ 2 = (N : ℝ) * ((N : ℝ) ^ 2 - 1) / 12 := by
  unfold centeredArrayOffset
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ ((k : ℝ) + 1 - ((N : ℝ) + 1) / 2) ^ 2)]
  set c : ℝ := 1 - ((N : ℝ) + 1) / 2
  have hrew : ∀ k ∈ Finset.range N,
      ((k : ℝ) + 1 - ((N : ℝ) + 1) / 2) ^ 2 = (k : ℝ) ^ 2 + 2 * c * (k : ℝ) + c ^ 2 := by
    intro k _; dsimp [c]; ring
  rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, sum_range_cast_sq, sum_range_cast,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  dsimp [c]; ring

/-- Horizontal steering vector component
$[\boldsymbol{a}_{\mathtt{b},\mathtt{h}}(\theta,\phi)]_n =
\exp\left(j\pi\left(n - \frac{N_{\mathtt{h}}+1}{2}\right)\sin\theta\sin\phi\right)$
of a centered uniform planar array on the Y-Z plane with half-wavelength spacing. -/
noncomputable def upaSteeringHoriz (N_h : ℕ) (θ φ : ℝ) (n : Fin N_h) : ℂ :=
  Complex.exp (Complex.I * Real.pi * centeredArrayOffset N_h n * (Real.sin θ * Real.sin φ))

theorem upaSteeringHoriz_def (N_h : ℕ) (θ φ : ℝ) (n : Fin N_h) :
    upaSteeringHoriz N_h θ φ n =
      Complex.exp
        (Complex.I * Real.pi * centeredArrayOffset N_h n * (Real.sin θ * Real.sin φ)) := by
  rfl

/-- Vertical steering vector component
$[\boldsymbol{a}_{\mathtt{b},\mathtt{v}}(\phi)]_q =
\exp\left(j\pi\left(q - \frac{N_{\mathtt{v}}+1}{2}\right)\cos\phi\right)$
of a centered uniform planar array on the Y-Z plane with half-wavelength spacing. -/
noncomputable def upaSteeringVert (N_v : ℕ) (φ : ℝ) (q : Fin N_v) : ℂ :=
  Complex.exp (Complex.I * Real.pi * centeredArrayOffset N_v q * Real.cos φ)

theorem upaSteeringVert_def (N_v : ℕ) (φ : ℝ) (q : Fin N_v) :
    upaSteeringVert N_v φ q =
      Complex.exp (Complex.I * Real.pi * centeredArrayOffset N_v q * Real.cos φ) := by rfl

/-- Full UPA Kronecker steering vector
$\boldsymbol{a}_{\mathtt{b}}(\theta,\phi) =
\boldsymbol{a}_{\mathtt{b},\mathtt{h}}(\theta,\phi) \otimes
\boldsymbol{a}_{\mathtt{b},\mathtt{v}}(\phi)$
indexed by the horizontal-vertical antenna pair `p : Fin N_h × Fin N_v`. -/
noncomputable def upaSteeringVec (N_h N_v : ℕ) (θ φ : ℝ) (p : Fin N_h × Fin N_v) : ℂ :=
  upaSteeringHoriz N_h θ φ p.1 * upaSteeringVert N_v φ p.2

theorem upaSteeringVec_def (N_h N_v : ℕ) (θ φ : ℝ) (p : Fin N_h × Fin N_v) :
    upaSteeringVec N_h N_v θ φ p =
      upaSteeringHoriz N_h θ φ p.1 * upaSteeringVert N_v φ p.2 := by rfl

/-- Combined single-exponential representation of the UPA steering vector entry at `(n, q)`. -/
theorem upaSteeringVec_eq_exp (N_h N_v : ℕ) (θ φ : ℝ) (p : Fin N_h × Fin N_v) :
    upaSteeringVec N_h N_v θ φ p =
      Complex.exp (Complex.I * Real.pi *
        (centeredArrayOffset N_h p.1 * (Real.sin θ * Real.sin φ) +
          centeredArrayOffset N_v p.2 * Real.cos φ)) := by
  unfold upaSteeringVec upaSteeringHoriz upaSteeringVert
  rw [← Complex.exp_add]; congr 1; ring

private theorem norm_exp_I_mul_ofReal (x : ℝ) :
    ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

@[simp]
theorem norm_upaSteeringHoriz_apply (N_h : ℕ) (θ φ : ℝ) (n : Fin N_h) :
    ‖upaSteeringHoriz N_h θ φ n‖ = 1 := by
  unfold upaSteeringHoriz
  have h : Complex.I * Real.pi * centeredArrayOffset N_h n * (Real.sin θ * Real.sin φ) =
      Complex.I * ↑(Real.pi * centeredArrayOffset N_h n * (Real.sin θ * Real.sin φ)) := by
    push_cast; ring
  rw [h, norm_exp_I_mul_ofReal]

@[simp]
theorem norm_upaSteeringVert_apply (N_v : ℕ) (φ : ℝ) (q : Fin N_v) :
    ‖upaSteeringVert N_v φ q‖ = 1 := by
  unfold upaSteeringVert
  have h : Complex.I * Real.pi * centeredArrayOffset N_v q * Real.cos φ =
      Complex.I * ↑(Real.pi * centeredArrayOffset N_v q * Real.cos φ) := by
    push_cast; ring
  rw [h, norm_exp_I_mul_ofReal]

@[simp]
theorem norm_upaSteeringVec_apply (N_h N_v : ℕ) (θ φ : ℝ) (p : Fin N_h × Fin N_v) :
    ‖upaSteeringVec N_h N_v θ φ p‖ = 1 := by
  unfold upaSteeringVec
  rw [norm_mul, norm_upaSteeringHoriz_apply, norm_upaSteeringVert_apply, mul_one]

theorem star_mul_self_upaSteeringHoriz_apply (N_h : ℕ) (θ φ : ℝ) (n : Fin N_h) :
    star (upaSteeringHoriz N_h θ φ n) * upaSteeringHoriz N_h θ φ n = 1 := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    norm_upaSteeringHoriz_apply, one_pow, Complex.ofReal_one]

theorem star_mul_self_upaSteeringVert_apply (N_v : ℕ) (φ : ℝ) (q : Fin N_v) :
    star (upaSteeringVert N_v φ q) * upaSteeringVert N_v φ q = 1 := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    norm_upaSteeringVert_apply, one_pow, Complex.ofReal_one]

theorem star_mul_self_upaSteeringVec_apply (N_h N_v : ℕ) (θ φ : ℝ) (p : Fin N_h × Fin N_v) :
    star (upaSteeringVec N_h N_v θ φ p) * upaSteeringVec N_h N_v θ φ p = 1 := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    norm_upaSteeringVec_apply, one_pow, Complex.ofReal_one]

/-- The squared Euclidean norm of the $N_{\mathtt{h}} \times N_{\mathtt{v}}$ UPA steering vector
equals the total number of antennas $N_{\mathtt{h}} N_{\mathtt{v}}$. -/
theorem sum_norm_sq_upaSteeringVec (N_h N_v : ℕ) (θ φ : ℝ) :
    ∑ p : Fin N_h × Fin N_v, ‖upaSteeringVec N_h N_v θ φ p‖ ^ 2 = (N_h * N_v : ℝ) := by
  simp only [norm_upaSteeringVec_apply, one_pow, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, mul_one]

/-- The inner product $\boldsymbol{a}_{\mathtt{b}}^{\mathtt{H}}(\theta,\phi)
\boldsymbol{a}_{\mathtt{b}}(\theta,\phi)$ equals $N_{\mathtt{h}} N_{\mathtt{v}}$. -/
theorem sum_star_mul_self_upaSteeringVec (N_h N_v : ℕ) (θ φ : ℝ) :
    ∑ p : Fin N_h × Fin N_v,
      star (upaSteeringVec N_h N_v θ φ p) * upaSteeringVec N_h N_v θ φ p = (N_h * N_v : ℂ) := by
  simp only [star_mul_self_upaSteeringVec_apply, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, mul_one]

/-- Two-way monostatic radar target response matrix
$\boldsymbol{G}(\theta,\phi) = \boldsymbol{a}_{\mathtt{r}}(\theta,\phi)
\boldsymbol{a}_{\mathtt{t}}^{\mathtt{H}}(\theta,\phi)$. -/
noncomputable def targetResponseMatrix (N_rh N_rv N_th N_tv : ℕ) (θ φ : ℝ) :
    Matrix (Fin N_rh × Fin N_rv) (Fin N_th × Fin N_tv) ℂ :=
  fun r t ↦ upaSteeringVec N_rh N_rv θ φ r * star (upaSteeringVec N_th N_tv θ φ t)

theorem targetResponseMatrix_def (N_rh N_rv N_th N_tv : ℕ) (θ φ : ℝ) :
    targetResponseMatrix N_rh N_rv N_th N_tv θ φ =
      fun r t ↦ upaSteeringVec N_rh N_rv θ φ r * star (upaSteeringVec N_th N_tv θ φ t) := by rfl

@[simp]
theorem targetResponseMatrix_apply (N_rh N_rv N_th N_tv : ℕ) (θ φ : ℝ)
    (r : Fin N_rh × Fin N_rv) (t : Fin N_th × Fin N_tv) :
    targetResponseMatrix N_rh N_rv N_th N_tv θ φ r t =
      upaSteeringVec N_rh N_rv θ φ r * star (upaSteeringVec N_th N_tv θ φ t) := by rfl

/-- Aligned unit-norm transmit sensing beamformer
$\tilde{\boldsymbol{w}} = \frac{1}{\sqrt{N_{\mathtt{t}}}}
\boldsymbol{a}_{\mathtt{t}}(\theta,\phi)$. -/
noncomputable def alignedUnitBeamformer (N_th N_tv : ℕ) (θ φ : ℝ) : Fin N_th × Fin N_tv → ℂ :=
  fun t ↦ (1 / Real.sqrt (N_th * N_tv : ℝ) : ℂ) * upaSteeringVec N_th N_tv θ φ t

theorem alignedUnitBeamformer_def (N_th N_tv : ℕ) (θ φ : ℝ) :
    alignedUnitBeamformer N_th N_tv θ φ =
      fun t ↦ (1 / Real.sqrt (N_th * N_tv : ℝ) : ℂ) * upaSteeringVec N_th N_tv θ φ t := by rfl

@[simp]
theorem alignedUnitBeamformer_apply (N_th N_tv : ℕ) (θ φ : ℝ) (t : Fin N_th × Fin N_tv) :
    alignedUnitBeamformer N_th N_tv θ φ t =
      (1 / Real.sqrt (N_th * N_tv : ℝ) : ℂ) * upaSteeringVec N_th N_tv θ φ t := by rfl

/-! ### Section II-A.2: Rician Self-Interference and ZF Communication Signal Model -/

/-- Rician self-interference fading matrix
$\boldsymbol{G}_{\mathtt{SI}} = \sqrt{\frac{\kappa_{\mathtt{SI}}}{\kappa_{\mathtt{SI}}+1}}
\boldsymbol{G}_{\mathtt{SI}}^{\mathtt{LoS}} + \sqrt{\frac{1}{\kappa_{\mathtt{SI}}+1}}
\boldsymbol{G}_{\mathtt{SI}}^{\mathtt{NLoS}}$. -/
noncomputable def ricianSIFadingMatrix {Idx_t Idx_r : Type*}
    (κ_SI : ℝ) (G_LoS G_NLoS : Matrix Idx_t Idx_r ℂ) : Matrix Idx_t Idx_r ℂ :=
  (Real.sqrt (κ_SI / (κ_SI + 1)) : ℂ) • G_LoS +
    (Real.sqrt (1 / (κ_SI + 1)) : ℂ) • G_NLoS

theorem ricianSIFadingMatrix_def {Idx_t Idx_r : Type*}
    (κ_SI : ℝ) (G_LoS G_NLoS : Matrix Idx_t Idx_r ℂ) :
    ricianSIFadingMatrix κ_SI G_LoS G_NLoS =
      (Real.sqrt (κ_SI / (κ_SI + 1)) : ℂ) • G_LoS +
        (Real.sqrt (1 / (κ_SI + 1)) : ℂ) • G_NLoS := by rfl

/-- The squared Rician LoS and NLoS power weights sum to unity when $\kappa_{\mathtt{SI}} \ge 0$. -/
theorem ricianWeight_sq_add {κ_SI : ℝ} (hκ : 0 ≤ κ_SI) :
    Real.sqrt (κ_SI / (κ_SI + 1)) ^ 2 + Real.sqrt (1 / (κ_SI + 1)) ^ 2 = 1 := by
  have hden : 0 < κ_SI + 1 := by linarith
  rw [Real.sq_sqrt (div_nonneg hκ hden.le), Real.sq_sqrt (div_nonneg zero_le_one hden.le),
    ← add_div, div_self (ne_of_gt hden)]

/-- Residual self-interference (RSI) channel matrix after active cancellation,
$\boldsymbol{H}_{\mathtt{SI}} = \sqrt{\chi_{\mathtt{SI}}}
\boldsymbol{G}_{\mathtt{SI}}^{\mathtt{H}}$. -/
noncomputable def rsiChannelMatrix {Idx_t Idx_r : Type*}
    (χ_SI : ℝ) (G_SI : Matrix Idx_t Idx_r ℂ) : Matrix Idx_r Idx_t ℂ :=
  (Real.sqrt χ_SI : ℂ) • G_SI.conjTranspose

theorem rsiChannelMatrix_def {Idx_t Idx_r : Type*}
    (χ_SI : ℝ) (G_SI : Matrix Idx_t Idx_r ℂ) :
    rsiChannelMatrix χ_SI G_SI = (Real.sqrt χ_SI : ℂ) • G_SI.conjTranspose := by rfl

/-- Composite signal received at the full-duplex access point during Phase 2 (Eq. (2)). -/
noncomputable def apReceivedSignal {Idx_r Idx_t K_MEC K_com : Type*} [Fintype Idx_t]
    [Fintype K_MEC] [Fintype K_com]
    (h_MEC : K_MEC → Idx_r → ℂ) (p_MEC : K_MEC → ℝ) (s_MEC : K_MEC → ℂ)
    (h_com : K_com → Idx_r → ℂ) (p_com : K_com → ℝ) (s_com : K_com → ℂ)
    (α : ℂ) (G H_SI : Matrix Idx_r Idx_t ℂ) (w : Idx_t → ℂ) (s_rad : ℂ)
    (n_c : Idx_r → ℂ) : Idx_r → ℂ :=
  (∑ k : K_MEC, ((Real.sqrt (p_MEC k) : ℂ) * s_MEC k) • h_MEC k) +
  (∑ k' : K_com, ((Real.sqrt (p_com k') : ℂ) * s_com k') • h_com k') +
  (α * s_rad) • G.mulVec w +
  s_rad • H_SI.mulVec w +
  n_c

theorem apReceivedSignal_def {Idx_r Idx_t K_MEC K_com : Type*} [Fintype Idx_t]
    [Fintype K_MEC] [Fintype K_com]
    (h_MEC : K_MEC → Idx_r → ℂ) (p_MEC : K_MEC → ℝ) (s_MEC : K_MEC → ℂ)
    (h_com : K_com → Idx_r → ℂ) (p_com : K_com → ℝ) (s_com : K_com → ℂ)
    (α : ℂ) (G H_SI : Matrix Idx_r Idx_t ℂ) (w : Idx_t → ℂ) (s_rad : ℂ)
    (n_c : Idx_r → ℂ) :
    apReceivedSignal h_MEC p_MEC s_MEC h_com p_com s_com α G H_SI w s_rad n_c =
      (∑ k : K_MEC, ((Real.sqrt (p_MEC k) : ℂ) * s_MEC k) • h_MEC k) +
      (∑ k' : K_com, ((Real.sqrt (p_com k') : ℂ) * s_com k') • h_com k') +
      (α * s_rad) • G.mulVec w +
      s_rad • H_SI.mulVec w +
      n_c := by rfl

/-- Linear zero-forcing (ZF) receiver matrix
$\boldsymbol{U}_{\mathtt{ZF}} = \hat{\boldsymbol{H}}
(\hat{\boldsymbol{H}}^{\mathtt{H}} \hat{\boldsymbol{H}})^{-1}$
for estimated channel matrix $\hat{\boldsymbol{H}} \in \mathbb{C}^{N_{\mathtt{r}} \times K}$. -/
noncomputable def zfCombinerMatrix {Idx_r K : Type*} [Fintype Idx_r] [Fintype K] [DecidableEq K]
    (H_hat : Matrix Idx_r K ℂ) : Matrix Idx_r K ℂ :=
  H_hat * (H_hatᴴ * H_hat)⁻¹

theorem zfCombinerMatrix_def {Idx_r K : Type*} [Fintype Idx_r] [Fintype K] [DecidableEq K]
    (H_hat : Matrix Idx_r K ℂ) :
    zfCombinerMatrix H_hat = H_hat * (H_hatᴴ * H_hat)⁻¹ := by rfl

/-- Biorthogonality of the zero-forcing combiner:
$\boldsymbol{U}_{\mathtt{ZF}}^{\mathtt{H}} \hat{\boldsymbol{H}} = \boldsymbol{I}_K$
whenever the Gram matrix $\hat{\boldsymbol{H}}^{\mathtt{H}} \hat{\boldsymbol{H}}$ is
nonsingular. -/
theorem zfCombinerMatrix_conjTranspose_mul {Idx_r K : Type*} [Fintype Idx_r] [Fintype K]
    [DecidableEq K] (H_hat : Matrix Idx_r K ℂ) (hdet : IsUnit (H_hatᴴ * H_hat).det) :
    (zfCombinerMatrix H_hat)ᴴ * H_hat = 1 := by
  unfold zfCombinerMatrix
  have hG_herm : (H_hatᴴ * H_hat)ᴴ = H_hatᴴ * H_hat := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hinv_herm : ((H_hatᴴ * H_hat)⁻¹)ᴴ = (H_hatᴴ * H_hat)⁻¹ := by
    rw [Matrix.conjTranspose_nonsing_inv, hG_herm]
  rw [Matrix.conjTranspose_mul, hinv_herm, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet]

/-- Column-wise zero-forcing biorthogonality
$\boldsymbol{u}_k^{\mathtt{H}} \hat{\boldsymbol{h}}_j = \delta_{kj}$ for columns of
$\boldsymbol{U}_{\mathtt{ZF}} = \hat{\boldsymbol{H}}
(\hat{\boldsymbol{H}}^{\mathtt{H}} \hat{\boldsymbol{H}})^{-1}$. -/
theorem zfCombinerMatrix_col_dotProduct {Idx_r K : Type*} [Fintype Idx_r] [Fintype K]
    [DecidableEq K] (H_hat : Matrix Idx_r K ℂ) (hdet : IsUnit (H_hatᴴ * H_hat).det) (k j : K) :
    star (fun r ↦ zfCombinerMatrix H_hat r k) ⬝ᵥ (fun r ↦ H_hat r j) =
      if j = k then 1 else 0 := by
  have h := congr_fun (congr_fun (zfCombinerMatrix_conjTranspose_mul H_hat hdet) k) j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h
  have hdot : star (fun r ↦ zfCombinerMatrix H_hat r k) ⬝ᵥ (fun r ↦ H_hat r j) =
      ∑ r : Idx_r, star (zfCombinerMatrix H_hat r k) * H_hat r j := by rfl
  rw [hdot, h]
  by_cases hjk : j = k
  · subst hjk; simp
  · simp [hjk, Ne.symm hjk]

/-- Linear zero-forcing (ZF) post-processed scalar signal $\hat{y}_k = \boldsymbol{u}_k^{\mathtt{H}}
\boldsymbol{y}_{\mathtt{AP}}$. -/
def zfPostProcessedSignal {Idx_r : Type*} [Fintype Idx_r] (u_k y_AP : Idx_r → ℂ) : ℂ :=
  star u_k ⬝ᵥ y_AP

theorem zfPostProcessedSignal_def {Idx_r : Type*} [Fintype Idx_r] (u_k y_AP : Idx_r → ℂ) :
    zfPostProcessedSignal u_k y_AP = star u_k ⬝ᵥ y_AP := by rfl

/-- Decomposition of the zero-forcing post-processed signal $\hat{y}_k =
\boldsymbol{u}_k^{\mathtt{H}} \boldsymbol{y}_{\mathtt{AP}}$ (Eq. (7)) under
$\boldsymbol{h}_u = \hat{\boldsymbol{h}}_u + \boldsymbol{e}_u$ and ZF biorthogonality. -/
theorem zfPostProcessedSignal_eq_decomp
    {Idx_r Idx_t K_MEC K_com : Type*} [Fintype Idx_r] [Fintype Idx_t]
    [Fintype K_MEC] [Fintype K_com] [DecidableEq K_MEC]
    (h_MEC hHat_MEC e_MEC : K_MEC → Idx_r → ℂ) (p_MEC : K_MEC → ℝ) (s_MEC : K_MEC → ℂ)
    (h_com hHat_com e_com : K_com → Idx_r → ℂ) (p_com : K_com → ℝ) (s_com : K_com → ℂ)
    (α : ℂ) (G H_SI : Matrix Idx_r Idx_t ℂ) (w : Idx_t → ℂ) (s_rad : ℂ)
    (n_c u_k : Idx_r → ℂ) (k : K_MEC)
    (h_decomp_MEC : ∀ j : K_MEC, h_MEC j = hHat_MEC j + e_MEC j)
    (h_decomp_com : ∀ k' : K_com, h_com k' = hHat_com k' + e_com k')
    (h_zf_MEC : ∀ j : K_MEC, star u_k ⬝ᵥ hHat_MEC j = if j = k then 1 else 0)
    (h_zf_com : ∀ k' : K_com, star u_k ⬝ᵥ hHat_com k' = 0) :
    zfPostProcessedSignal u_k
        (apReceivedSignal h_MEC p_MEC s_MEC h_com p_com s_com α G H_SI w s_rad n_c) =
      (Real.sqrt (p_MEC k) : ℂ) * s_MEC k +
      (∑ j : K_MEC, (star u_k ⬝ᵥ e_MEC j) * (Real.sqrt (p_MEC j) : ℂ) * s_MEC j) +
      (∑ k' : K_com, (star u_k ⬝ᵥ e_com k') * (Real.sqrt (p_com k') : ℂ) * s_com k') +
      (star u_k ⬝ᵥ ((α • G + H_SI).mulVec w)) * s_rad +
      (star u_k ⬝ᵥ n_c) := by
  unfold zfPostProcessedSignal apReceivedSignal
  simp only [dotProduct_add, dotProduct_sum, dotProduct_smul, smul_eq_mul]
  have hMEC :
      (∑ j : K_MEC, (Real.sqrt (p_MEC j) : ℂ) * s_MEC j * (star u_k ⬝ᵥ h_MEC j)) =
        (Real.sqrt (p_MEC k) : ℂ) * s_MEC k +
          ∑ j : K_MEC, (star u_k ⬝ᵥ e_MEC j) * (Real.sqrt (p_MEC j) : ℂ) * s_MEC j := by
    have hterm : ∀ j : K_MEC,
        (Real.sqrt (p_MEC j) : ℂ) * s_MEC j * (star u_k ⬝ᵥ h_MEC j) =
          (if j = k then (Real.sqrt (p_MEC j) : ℂ) * s_MEC j else 0) +
            (star u_k ⬝ᵥ e_MEC j) * (Real.sqrt (p_MEC j) : ℂ) * s_MEC j := by
      intro j; rw [h_decomp_MEC j, dotProduct_add, h_zf_MEC j]; split_ifs <;> ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hcom :
      (∑ k' : K_com, (Real.sqrt (p_com k') : ℂ) * s_com k' * (star u_k ⬝ᵥ h_com k')) =
        ∑ k' : K_com, (star u_k ⬝ᵥ e_com k') * (Real.sqrt (p_com k') : ℂ) * s_com k' := by
    refine Finset.sum_congr rfl fun k' _ ↦ ?_
    rw [h_decomp_com k', dotProduct_add, h_zf_com k', zero_add]; ring
  have hrad :
      α * s_rad * (star u_k ⬝ᵥ G.mulVec w) + s_rad * (star u_k ⬝ᵥ H_SI.mulVec w) =
        (star u_k ⬝ᵥ ((α • G + H_SI).mulVec w)) * s_rad := by
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]; ring
  rw [hMEC, hcom]
  calc
    (Real.sqrt (p_MEC k) : ℂ) * s_MEC k +
        (∑ j : K_MEC, (star u_k ⬝ᵥ e_MEC j) * (Real.sqrt (p_MEC j) : ℂ) * s_MEC j) +
        (∑ k' : K_com, (star u_k ⬝ᵥ e_com k') * (Real.sqrt (p_com k') : ℂ) * s_com k') +
        α * s_rad * (star u_k ⬝ᵥ G.mulVec w) +
        s_rad * (star u_k ⬝ᵥ H_SI.mulVec w) +
        (star u_k ⬝ᵥ n_c) =
      (Real.sqrt (p_MEC k) : ℂ) * s_MEC k +
        (∑ j : K_MEC, (star u_k ⬝ᵥ e_MEC j) * (Real.sqrt (p_MEC j) : ℂ) * s_MEC j) +
        (∑ k' : K_com, (star u_k ⬝ᵥ e_com k') * (Real.sqrt (p_com k') : ℂ) * s_com k') +
        (α * s_rad * (star u_k ⬝ᵥ G.mulVec w) + s_rad * (star u_k ⬝ᵥ H_SI.mulVec w)) +
        (star u_k ⬝ᵥ n_c) := by ring
    _ = _ := by rw [hrad]

/-- Direct Eq. (7) decomposition using the explicit zero-forcing combiner column
$\boldsymbol{u}_k$ of $\boldsymbol{U}_{\mathtt{ZF}} =
\hat{\boldsymbol{H}}(\hat{\boldsymbol{H}}^{\mathtt{H}} \hat{\boldsymbol{H}})^{-1}$
constructed from the combined estimated channel matrix
$\hat{\boldsymbol{H}} = [\hat{\boldsymbol{H}}_{\mathtt{MEC}},
\hat{\boldsymbol{H}}_{\mathtt{com}}]$. -/
theorem zfPostProcessedSignal_zfCombinerMatrix_eq_decomp
    {Idx_r Idx_t K_MEC K_com : Type*} [Fintype Idx_r] [Fintype Idx_t]
    [Fintype K_MEC] [Fintype K_com] [DecidableEq K_MEC] [DecidableEq K_com]
    (h_MEC hHat_MEC e_MEC : K_MEC → Idx_r → ℂ) (p_MEC : K_MEC → ℝ) (s_MEC : K_MEC → ℂ)
    (h_com hHat_com e_com : K_com → Idx_r → ℂ) (p_com : K_com → ℝ) (s_com : K_com → ℂ)
    (α : ℂ) (G H_SI : Matrix Idx_r Idx_t ℂ) (w : Idx_t → ℂ) (s_rad : ℂ)
    (n_c : Idx_r → ℂ) (k : K_MEC)
    (h_decomp_MEC : ∀ j : K_MEC, h_MEC j = hHat_MEC j + e_MEC j)
    (h_decomp_com : ∀ k' : K_com, h_com k' = hHat_com k' + e_com k')
    (hdet : IsUnit
      ((Matrix.of fun r u ↦ Sum.elim hHat_MEC hHat_com u r)ᴴ *
        Matrix.of fun r u ↦ Sum.elim hHat_MEC hHat_com u r).det) :
    let H_hat : Matrix Idx_r (K_MEC ⊕ K_com) ℂ :=
      Matrix.of fun r u ↦ Sum.elim hHat_MEC hHat_com u r
    let u_k : Idx_r → ℂ := fun r ↦ zfCombinerMatrix H_hat r (Sum.inl k)
    zfPostProcessedSignal u_k
        (apReceivedSignal h_MEC p_MEC s_MEC h_com p_com s_com α G H_SI w s_rad n_c) =
      (Real.sqrt (p_MEC k) : ℂ) * s_MEC k +
      (∑ j : K_MEC, (star u_k ⬝ᵥ e_MEC j) * (Real.sqrt (p_MEC j) : ℂ) * s_MEC j) +
      (∑ k' : K_com, (star u_k ⬝ᵥ e_com k') * (Real.sqrt (p_com k') : ℂ) * s_com k') +
      (star u_k ⬝ᵥ ((α • G + H_SI).mulVec w)) * s_rad +
      (star u_k ⬝ᵥ n_c) := by
  intro H_hat u_k
  apply zfPostProcessedSignal_eq_decomp h_MEC hHat_MEC e_MEC p_MEC s_MEC h_com hHat_com e_com
    p_com s_com α G H_SI w s_rad n_c u_k k h_decomp_MEC h_decomp_com
  · intro j
    have h := zfCombinerMatrix_col_dotProduct H_hat hdet (Sum.inl k) (Sum.inl j)
    simpa [H_hat, u_k] using h
  · intro k'
    have h := zfCombinerMatrix_col_dotProduct H_hat hdet (Sum.inl k) (Sum.inr k')
    simpa [H_hat, u_k] using h

/-! ### Section II-B: Radar Sensing Model -/

/-- Overall radar transmit signal matrix
$\boldsymbol{X} = \boldsymbol{w}\boldsymbol{s}_{\mathtt{rad}}^{\mathtt{T}}
\in \mathbb{C}^{N_{\mathtt{t}} \times L}$ over $L$ snapshots. -/
def radarTransmitMatrix {Idx_t Idx_L : Type*} (w : Idx_t → ℂ) (s_rad : Idx_L → ℂ) :
    Matrix Idx_t Idx_L ℂ :=
  fun t l ↦ w t * s_rad l

theorem radarTransmitMatrix_def {Idx_t Idx_L : Type*} (w : Idx_t → ℂ) (s_rad : Idx_L → ℂ) :
    radarTransmitMatrix w s_rad = fun t l ↦ w t * s_rad l := by rfl

@[simp]
theorem radarTransmitMatrix_apply {Idx_t Idx_L : Type*} (w : Idx_t → ℂ) (s_rad : Idx_L → ℂ)
    (t : Idx_t) (l : Idx_L) :
    radarTransmitMatrix w s_rad t l = w t * s_rad l := by rfl

/-- Vectorized radar sensing signal $\boldsymbol{v} = \mathrm{vec}(\boldsymbol{G}\boldsymbol{X})
\in \mathbb{C}^{L \times N_{\mathtt{r}}}$ indexed by `(l, r) : Idx_L × Idx_r`. -/
def radarSignalVec {Idx_r Idx_t Idx_L : Type*} [Fintype Idx_t]
    (G : Matrix Idx_r Idx_t ℂ) (w : Idx_t → ℂ) (s_rad : Idx_L → ℂ) : Idx_L × Idx_r → ℂ :=
  fun p ↦ (G * radarTransmitMatrix w s_rad) p.2 p.1

theorem radarSignalVec_def {Idx_r Idx_t Idx_L : Type*} [Fintype Idx_t]
    (G : Matrix Idx_r Idx_t ℂ) (w : Idx_t → ℂ) (s_rad : Idx_L → ℂ) :
    radarSignalVec G w s_rad = fun p ↦ (G * radarTransmitMatrix w s_rad) p.2 p.1 := by rfl

theorem radarSignalVec_apply {Idx_r Idx_t Idx_L : Type*} [Fintype Idx_t]
    (G : Matrix Idx_r Idx_t ℂ) (w : Idx_t → ℂ) (s_rad : Idx_L → ℂ) (l : Idx_L) (r : Idx_r) :
    radarSignalVec G w s_rad (l, r) = G.mulVec w r * s_rad l := by
  simp only [radarSignalVec, Matrix.mul_apply, radarTransmitMatrix_apply, Matrix.mulVec,
    dotProduct, Finset.sum_mul, mul_assoc]

/-- Instantaneous radar interference-plus-noise vector at a single snapshot (Eq. (9)). -/
noncomputable def radarSnapshotInterfNoise {Idx_r Idx_t K_MEC K_com : Type*} [Fintype Idx_t]
    [Fintype K_MEC] [Fintype K_com]
    (h_MEC : K_MEC → Idx_r → ℂ) (p_MEC : K_MEC → ℝ) (s_MEC : K_MEC → ℂ)
    (h_com : K_com → Idx_r → ℂ) (p_com : K_com → ℝ) (s_com : K_com → ℂ)
    (H_SI : Matrix Idx_r Idx_t ℂ) (w : Idx_t → ℂ) (s_rad : ℂ)
    (n_c : Idx_r → ℂ) : Idx_r → ℂ :=
  (∑ k : K_MEC, ((Real.sqrt (p_MEC k) : ℂ) * s_MEC k) • h_MEC k) +
  (∑ k' : K_com, ((Real.sqrt (p_com k') : ℂ) * s_com k') • h_com k') +
  s_rad • H_SI.mulVec w +
  n_c

theorem radarSnapshotInterfNoise_def {Idx_r Idx_t K_MEC K_com : Type*} [Fintype Idx_t]
    [Fintype K_MEC] [Fintype K_com]
    (h_MEC : K_MEC → Idx_r → ℂ) (p_MEC : K_MEC → ℝ) (s_MEC : K_MEC → ℂ)
    (h_com : K_com → Idx_r → ℂ) (p_com : K_com → ℝ) (s_com : K_com → ℂ)
    (H_SI : Matrix Idx_r Idx_t ℂ) (w : Idx_t → ℂ) (s_rad : ℂ)
    (n_c : Idx_r → ℂ) :
    radarSnapshotInterfNoise h_MEC p_MEC s_MEC h_com p_com s_com H_SI w s_rad n_c =
      (∑ k : K_MEC, ((Real.sqrt (p_MEC k) : ℂ) * s_MEC k) • h_MEC k) +
      (∑ k' : K_com, ((Real.sqrt (p_com k') : ℂ) * s_com k') • h_com k') +
      s_rad • H_SI.mulVec w +
      n_c := by rfl

/-- Equivalent vectorized radar sensing observation $\boldsymbol{y}_s = \alpha\boldsymbol{v} +
\boldsymbol{n}_{\mathtt{eq}}$ (Eq. (8)). -/
def radarEquivSignal {Idx : Type*} (α : ℂ) (v n_eq : Idx → ℂ) : Idx → ℂ := α • v + n_eq

theorem radarEquivSignal_def {Idx : Type*} (α : ℂ) (v n_eq : Idx → ℂ) :
    radarEquivSignal α v n_eq = α • v + n_eq := by rfl

/-- Snapshot decomposition $\boldsymbol{y}_{\mathtt{AP}} =
\alpha s_{\mathtt{rad}}\boldsymbol{G}\boldsymbol{w} + \boldsymbol{n}_{\mathtt{eq}}(l)$. -/
theorem apReceivedSignal_eq_echo_add_radarSnapshotInterfNoise
    {Idx_r Idx_t K_MEC K_com : Type*} [Fintype Idx_t] [Fintype K_MEC] [Fintype K_com]
    (h_MEC : K_MEC → Idx_r → ℂ) (p_MEC : K_MEC → ℝ) (s_MEC : K_MEC → ℂ)
    (h_com : K_com → Idx_r → ℂ) (p_com : K_com → ℝ) (s_com : K_com → ℂ)
    (α : ℂ) (G H_SI : Matrix Idx_r Idx_t ℂ) (w : Idx_t → ℂ) (s_rad : ℂ)
    (n_c : Idx_r → ℂ) :
    apReceivedSignal h_MEC p_MEC s_MEC h_com p_com s_com α G H_SI w s_rad n_c =
      (α * s_rad) • G.mulVec w +
      radarSnapshotInterfNoise h_MEC p_MEC s_MEC h_com p_com s_com H_SI w s_rad n_c := by
  unfold apReceivedSignal radarSnapshotInterfNoise
  abel

/-! ### Sections III & IV: Shared Closed-Form Communication and Sensing Quantities -/

/-- Squared spatial Dirichlet beamforming kernel
$\left[\frac{\sin(N\pi\Delta/2)}{\sin(\pi\Delta/2)}\right]^2$. -/
noncomputable def upaDirichletKernel (N : ℕ) (Δ : ℝ) : ℝ :=
  (Real.sin ((N : ℝ) * Real.pi * Δ / 2) / Real.sin (Real.pi * Δ / 2)) ^ 2

theorem upaDirichletKernel_def (N : ℕ) (Δ : ℝ) :
    upaDirichletKernel N Δ =
      (Real.sin ((N : ℝ) * Real.pi * Δ / 2) / Real.sin (Real.pi * Δ / 2)) ^ 2 := by rfl

theorem upaDirichletKernel_nonneg (N : ℕ) (Δ : ℝ) : 0 ≤ upaDirichletKernel N Δ := sq_nonneg _

/-- Horizontal spatial Dirichlet beamforming kernel $\mathcal{D}_{\mathtt{H}}(\theta,\phi)$. -/
noncomputable def horizDirichletKernel (N_th : ℕ) (θ φ θ_SI φ_SI : ℝ) : ℝ :=
  upaDirichletKernel N_th (Real.sin θ * Real.sin φ - Real.sin θ_SI * Real.sin φ_SI)

theorem horizDirichletKernel_def (N_th : ℕ) (θ φ θ_SI φ_SI : ℝ) :
    horizDirichletKernel N_th θ φ θ_SI φ_SI =
      upaDirichletKernel N_th (Real.sin θ * Real.sin φ - Real.sin θ_SI * Real.sin φ_SI) := by rfl

theorem horizDirichletKernel_nonneg (N_th : ℕ) (θ φ θ_SI φ_SI : ℝ) :
    0 ≤ horizDirichletKernel N_th θ φ θ_SI φ_SI :=
  upaDirichletKernel_nonneg _ _

/-- Vertical spatial Dirichlet beamforming kernel $\mathcal{D}_{\mathtt{V}}(\phi)$. -/
noncomputable def vertDirichletKernel (N_tv : ℕ) (φ φ_SI : ℝ) : ℝ :=
  upaDirichletKernel N_tv (Real.cos φ - Real.cos φ_SI)

theorem vertDirichletKernel_def (N_tv : ℕ) (φ φ_SI : ℝ) :
    vertDirichletKernel N_tv φ φ_SI =
      upaDirichletKernel N_tv (Real.cos φ - Real.cos φ_SI) := by rfl

theorem vertDirichletKernel_nonneg (N_tv : ℕ) (φ φ_SI : ℝ) :
    0 ≤ vertDirichletKernel N_tv φ φ_SI :=
  upaDirichletKernel_nonneg _ _

/-- Aggregate inter-user CSI estimation-error interference
$I^{\mathtt{er}}(\boldsymbol{p}) = \sum_{j \in \mathcal{K}_{\mathtt{MEC}}} p_j \epsilon_j +
\sum_{k' \in \mathcal{K}_{\mathtt{com}}} p_{k'} \epsilon_{k'}$. -/
def interUserErrorInterf {K_MEC K_com : Type*} [Fintype K_MEC] [Fintype K_com]
    (p_MEC ε_MEC : K_MEC → ℝ) (p_com ε_com : K_com → ℝ) : ℝ :=
  (∑ j : K_MEC, p_MEC j * ε_MEC j) + ∑ k' : K_com, p_com k' * ε_com k'

theorem interUserErrorInterf_def {K_MEC K_com : Type*} [Fintype K_MEC] [Fintype K_com]
    (p_MEC ε_MEC : K_MEC → ℝ) (p_com ε_com : K_com → ℝ) :
    interUserErrorInterf p_MEC ε_MEC p_com ε_com =
      (∑ j : K_MEC, p_MEC j * ε_MEC j) + ∑ k' : K_com, p_com k' * ε_com k' := by rfl

theorem interUserErrorInterf_nonneg {K_MEC K_com : Type*} [Fintype K_MEC] [Fintype K_com]
    {p_MEC ε_MEC : K_MEC → ℝ} {p_com ε_com : K_com → ℝ}
    (hp_MEC : ∀ j, 0 ≤ p_MEC j) (hε_MEC : ∀ j, 0 ≤ ε_MEC j)
    (hp_com : ∀ k', 0 ≤ p_com k') (hε_com : ∀ k', 0 ≤ ε_com k') :
    0 ≤ interUserErrorInterf p_MEC ε_MEC p_com ε_com := by
  unfold interUserErrorInterf
  exact add_nonneg
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hp_MEC j) (hε_MEC j))
    (Finset.sum_nonneg fun k' _ ↦ mul_nonneg (hp_com k') (hε_com k'))

/-- Co-site radar cross-interference power $I^{\mathtt{se}}(\rho)$ (Eq. (12)). -/
noncomputable def radarCrossInterf (N_t : ℕ) (α_sq χ_SI κ_SI D_H D_V ρ : ℝ) : ℝ :=
  ρ * (α_sq * (N_t : ℝ) +
    χ_SI * κ_SI * D_H * D_V / ((N_t : ℝ) * (κ_SI + 1)) +
    χ_SI / (κ_SI + 1))

theorem radarCrossInterf_def (N_t : ℕ) (α_sq χ_SI κ_SI D_H D_V ρ : ℝ) :
    radarCrossInterf N_t α_sq χ_SI κ_SI D_H D_V ρ =
      ρ * (α_sq * (N_t : ℝ) +
        χ_SI * κ_SI * D_H * D_V / ((N_t : ℝ) * (κ_SI + 1)) +
        χ_SI / (κ_SI + 1)) := by rfl

theorem radarCrossInterf_nonneg {N_t : ℕ} {α_sq χ_SI κ_SI D_H D_V ρ : ℝ}
    (hα : 0 ≤ α_sq) (hχ : 0 ≤ χ_SI) (hκ : 0 ≤ κ_SI)
    (hDH : 0 ≤ D_H) (hDV : 0 ≤ D_V) (hρ : 0 ≤ ρ) :
    0 ≤ radarCrossInterf N_t α_sq χ_SI κ_SI D_H D_V ρ := by
  unfold radarCrossInterf
  apply mul_nonneg hρ
  have hκ1 : 0 ≤ κ_SI + 1 := by linarith
  refine add_nonneg (add_nonneg (mul_nonneg hα (Nat.cast_nonneg N_t)) ?_) (div_nonneg hχ hκ1)
  exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hχ hκ) hDH) hDV)
    (mul_nonneg (Nat.cast_nonneg N_t) hκ1)

/-- Closed-form achievable uplink rate formula
$B \log_2\left(1 + \frac{p_u (N_{\mathtt{r}} - K)\xi_u}{I^{\mathtt{er}} + I^{\mathtt{se}} +
\sigma_c^2}\right)$. -/
noncomputable def uplinkRateFormula (B p_u dof ξ_u I_er I_se σ_c_sq : ℝ) : ℝ :=
  B * Real.logb 2 (1 + p_u * dof * ξ_u / (I_er + I_se + σ_c_sq))

theorem uplinkRateFormula_def (B p_u dof ξ_u I_er I_se σ_c_sq : ℝ) :
    uplinkRateFormula B p_u dof ξ_u I_er I_se σ_c_sq =
      B * Real.logb 2 (1 + p_u * dof * ξ_u / (I_er + I_se + σ_c_sq)) := by rfl

theorem uplinkRateFormula_pos {B p_u dof ξ_u I_er I_se σ_c_sq : ℝ}
    (hB : 0 < B) (hp : 0 < p_u) (hdof : 0 < dof) (hξ : 0 < ξ_u)
    (hIer : 0 ≤ I_er) (hIse : 0 ≤ I_se) (hσ : 0 < σ_c_sq) :
    0 < uplinkRateFormula B p_u dof ξ_u I_er I_se σ_c_sq := by
  unfold uplinkRateFormula
  apply mul_pos hB
  apply Real.logb_pos (by norm_num)
  have hsinr : 0 < p_u * dof * ξ_u / (I_er + I_se + σ_c_sq) :=
    div_pos (mul_pos (mul_pos hp hdof) hξ) (by linarith)
  linarith

/-- Closed-form achievable uplink offloading rate $R_k^{\mathtt{cp}}(\boldsymbol{p},\rho)$ for
priority MEC user $k \in \mathcal{K}_{\mathtt{MEC}}$ (Eq. (11)). -/
noncomputable def mecUplinkRate {K_MEC K_com : Type*} [Fintype K_MEC] [Fintype K_com]
    (B : ℝ) (N_r N_t : ℕ) (p_MEC ξ_MEC ε_MEC : K_MEC → ℝ) (p_com ε_com : K_com → ℝ)
    (α_sq χ_SI κ_SI D_H D_V ρ σ_c_sq : ℝ) (k : K_MEC) : ℝ :=
  uplinkRateFormula B (p_MEC k)
    ((N_r : ℝ) - ((Fintype.card K_MEC + Fintype.card K_com : ℕ) : ℝ))
    (ξ_MEC k) (interUserErrorInterf p_MEC ε_MEC p_com ε_com)
    (radarCrossInterf N_t α_sq χ_SI κ_SI D_H D_V ρ) σ_c_sq

theorem mecUplinkRate_def {K_MEC K_com : Type*} [Fintype K_MEC] [Fintype K_com]
    (B : ℝ) (N_r N_t : ℕ) (p_MEC ξ_MEC ε_MEC : K_MEC → ℝ) (p_com ε_com : K_com → ℝ)
    (α_sq χ_SI κ_SI D_H D_V ρ σ_c_sq : ℝ) (k : K_MEC) :
    mecUplinkRate B N_r N_t p_MEC ξ_MEC ε_MEC p_com ε_com α_sq χ_SI κ_SI D_H D_V ρ σ_c_sq k =
      uplinkRateFormula B (p_MEC k)
        ((N_r : ℝ) - ((Fintype.card K_MEC + Fintype.card K_com : ℕ) : ℝ))
        (ξ_MEC k) (interUserErrorInterf p_MEC ε_MEC p_com ε_com)
        (radarCrossInterf N_t α_sq χ_SI κ_SI D_H D_V ρ) σ_c_sq := by rfl

theorem mecUplinkRate_pos {K_MEC K_com : Type*} [Fintype K_MEC] [Fintype K_com]
    {B : ℝ} {N_r N_t : ℕ} {p_MEC ξ_MEC ε_MEC : K_MEC → ℝ} {p_com ε_com : K_com → ℝ}
    {α_sq χ_SI κ_SI D_H D_V ρ σ_c_sq : ℝ} {k : K_MEC}
    (hB : 0 < B) (hNr : Fintype.card K_MEC + Fintype.card K_com < N_r)
    (hpk : 0 < p_MEC k) (hξk : 0 < ξ_MEC k)
    (hp_MEC : ∀ j, 0 ≤ p_MEC j) (hε_MEC : ∀ j, 0 ≤ ε_MEC j)
    (hp_com : ∀ k', 0 ≤ p_com k') (hε_com : ∀ k', 0 ≤ ε_com k')
    (hα : 0 ≤ α_sq) (hχ : 0 ≤ χ_SI) (hκ : 0 ≤ κ_SI)
    (hDH : 0 ≤ D_H) (hDV : 0 ≤ D_V) (hρ : 0 ≤ ρ) (hσ : 0 < σ_c_sq) :
    0 < mecUplinkRate B N_r N_t p_MEC ξ_MEC ε_MEC p_com ε_com
      α_sq χ_SI κ_SI D_H D_V ρ σ_c_sq k := by
  unfold mecUplinkRate
  exact uplinkRateFormula_pos hB hpk (sub_pos.mpr (Nat.cast_lt.mpr hNr)) hξk
    (interUserErrorInterf_nonneg hp_MEC hε_MEC hp_com hε_com)
    (radarCrossInterf_nonneg hα hχ hκ hDH hDV hρ) hσ

/-- Closed-form achievable uplink communication rate $R_{k'}^{\mathtt{cm}}(\boldsymbol{p},\rho)$
for conventional communication user $k' \in \mathcal{K}_{\mathtt{com}}$ (Eq. (15)). -/
noncomputable def commUplinkRate {K_MEC K_com : Type*} [Fintype K_MEC] [Fintype K_com]
    (B : ℝ) (N_r N_t : ℕ) (p_MEC ε_MEC : K_MEC → ℝ) (p_com ξ_com ε_com : K_com → ℝ)
    (α_sq χ_SI κ_SI D_H D_V ρ σ_c_sq : ℝ) (k' : K_com) : ℝ :=
  uplinkRateFormula B (p_com k')
    ((N_r : ℝ) - ((Fintype.card K_MEC + Fintype.card K_com : ℕ) : ℝ))
    (ξ_com k') (interUserErrorInterf p_MEC ε_MEC p_com ε_com)
    (radarCrossInterf N_t α_sq χ_SI κ_SI D_H D_V ρ) σ_c_sq

theorem commUplinkRate_def {K_MEC K_com : Type*} [Fintype K_MEC] [Fintype K_com]
    (B : ℝ) (N_r N_t : ℕ) (p_MEC ε_MEC : K_MEC → ℝ) (p_com ξ_com ε_com : K_com → ℝ)
    (α_sq χ_SI κ_SI D_H D_V ρ σ_c_sq : ℝ) (k' : K_com) :
    commUplinkRate B N_r N_t p_MEC ε_MEC p_com ξ_com ε_com α_sq χ_SI κ_SI D_H D_V ρ σ_c_sq k' =
      uplinkRateFormula B (p_com k')
        ((N_r : ℝ) - ((Fintype.card K_MEC + Fintype.card K_com : ℕ) : ℝ))
        (ξ_com k') (interUserErrorInterf p_MEC ε_MEC p_com ε_com)
        (radarCrossInterf N_t α_sq χ_SI κ_SI D_H D_V ρ) σ_c_sq := by rfl

theorem commUplinkRate_pos {K_MEC K_com : Type*} [Fintype K_MEC] [Fintype K_com]
    {B : ℝ} {N_r N_t : ℕ} {p_MEC ε_MEC : K_MEC → ℝ} {p_com ξ_com ε_com : K_com → ℝ}
    {α_sq χ_SI κ_SI D_H D_V ρ σ_c_sq : ℝ} {k' : K_com}
    (hB : 0 < B) (hNr : Fintype.card K_MEC + Fintype.card K_com < N_r)
    (hpk' : 0 < p_com k') (hξk' : 0 < ξ_com k')
    (hp_MEC : ∀ j, 0 ≤ p_MEC j) (hε_MEC : ∀ j, 0 ≤ ε_MEC j)
    (hp_com : ∀ j', 0 ≤ p_com j') (hε_com : ∀ j', 0 ≤ ε_com j')
    (hα : 0 ≤ α_sq) (hχ : 0 ≤ χ_SI) (hκ : 0 ≤ κ_SI)
    (hDH : 0 ≤ D_H) (hDV : 0 ≤ D_V) (hρ : 0 ≤ ρ) (hσ : 0 < σ_c_sq) :
    0 < commUplinkRate B N_r N_t p_MEC ε_MEC p_com ξ_com ε_com
      α_sq χ_SI κ_SI D_H D_V ρ σ_c_sq k' := by
  unfold commUplinkRate
  exact uplinkRateFormula_pos hB hpk' (sub_pos.mpr (Nat.cast_lt.mpr hNr)) hξk'
    (interUserErrorInterf_nonneg hp_MEC hε_MEC hp_com hε_com)
    (radarCrossInterf_nonneg hα hχ hκ hDH hDV hρ) hσ

/-- Aggregate uplink communication-to-sensing interference power
$I^{\mathtt{up}}(\boldsymbol{p}) = \sum_{k \in \mathcal{K}_{\mathtt{MEC}}} p_k \beta_k +
\sum_{k' \in \mathcal{K}_{\mathtt{com}}} p_{k'} \beta_{k'}$. -/
def uplinkSensingInterf {K_MEC K_com : Type*} [Fintype K_MEC] [Fintype K_com]
    (p_MEC β_MEC : K_MEC → ℝ) (p_com β_com : K_com → ℝ) : ℝ :=
  (∑ k : K_MEC, p_MEC k * β_MEC k) + ∑ k' : K_com, p_com k' * β_com k'

theorem uplinkSensingInterf_def {K_MEC K_com : Type*} [Fintype K_MEC] [Fintype K_com]
    (p_MEC β_MEC : K_MEC → ℝ) (p_com β_com : K_com → ℝ) :
    uplinkSensingInterf p_MEC β_MEC p_com β_com =
      (∑ k : K_MEC, p_MEC k * β_MEC k) + ∑ k' : K_com, p_com k' * β_com k' := by rfl

theorem uplinkSensingInterf_nonneg {K_MEC K_com : Type*} [Fintype K_MEC] [Fintype K_com]
    {p_MEC β_MEC : K_MEC → ℝ} {p_com β_com : K_com → ℝ}
    (hp_MEC : ∀ k, 0 ≤ p_MEC k) (hβ_MEC : ∀ k, 0 ≤ β_MEC k)
    (hp_com : ∀ k', 0 ≤ p_com k') (hβ_com : ∀ k', 0 ≤ β_com k') :
    0 ≤ uplinkSensingInterf p_MEC β_MEC p_com β_com := by
  unfold uplinkSensingInterf
  exact add_nonneg
    (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hp_MEC k) (hβ_MEC k))
    (Finset.sum_nonneg fun k' _ ↦ mul_nonneg (hp_com k') (hβ_com k'))

/-- Effective radar noise variance $\sigma_{\mathtt{rad}}^2(\rho) = \chi_{\mathtt{SI}}\rho +
\sigma_c^2$. -/
def radarEffNoiseVar (χ_SI σ_c_sq ρ : ℝ) : ℝ := χ_SI * ρ + σ_c_sq

theorem radarEffNoiseVar_def (χ_SI σ_c_sq ρ : ℝ) :
    radarEffNoiseVar χ_SI σ_c_sq ρ = χ_SI * ρ + σ_c_sq := by rfl

theorem radarEffNoiseVar_pos {χ_SI σ_c_sq ρ : ℝ}
    (hχ : 0 ≤ χ_SI) (hσ : 0 < σ_c_sq) (hρ : 0 ≤ ρ) :
    0 < radarEffNoiseVar χ_SI σ_c_sq ρ :=
  add_pos_of_nonneg_of_pos (mul_nonneg hχ hρ) hσ

theorem radarEffNoiseVar_nonneg {χ_SI σ_c_sq ρ : ℝ}
    (hχ : 0 ≤ χ_SI) (hσ : 0 ≤ σ_c_sq) (hρ : 0 ≤ ρ) :
    0 ≤ radarEffNoiseVar χ_SI σ_c_sq ρ :=
  add_nonneg (mul_nonneg hχ hρ) hσ

/-- Geometric CRLB factor $\Delta_\theta$ under perfect beam alignment. -/
noncomputable def crlbDeltaTheta (L N_t N_rh N_rv : ℕ) (α_sq θ φ : ℝ) : ℝ :=
  (6 / ((L : ℝ) * α_sq * (N_t : ℝ) * ((N_rh * N_rv : ℕ) : ℝ) * Real.pi ^ 2)) *
    ((((N_rh : ℝ) ^ 2 - 1) * Real.sin θ ^ 2 * Real.cos φ ^ 2 +
      ((N_rv : ℝ) ^ 2 - 1) * Real.sin φ ^ 2) /
    (Real.cos θ ^ 2 * Real.sin φ ^ 4 * ((N_rh : ℝ) ^ 2 - 1) * ((N_rv : ℝ) ^ 2 - 1)))

theorem crlbDeltaTheta_def (L N_t N_rh N_rv : ℕ) (α_sq θ φ : ℝ) :
    crlbDeltaTheta L N_t N_rh N_rv α_sq θ φ =
      (6 / ((L : ℝ) * α_sq * (N_t : ℝ) * ((N_rh * N_rv : ℕ) : ℝ) * Real.pi ^ 2)) *
        ((((N_rh : ℝ) ^ 2 - 1) * Real.sin θ ^ 2 * Real.cos φ ^ 2 +
          ((N_rv : ℝ) ^ 2 - 1) * Real.sin φ ^ 2) /
        (Real.cos θ ^ 2 * Real.sin φ ^ 4 * ((N_rh : ℝ) ^ 2 - 1) * ((N_rv : ℝ) ^ 2 - 1))) := by rfl

theorem crlbDeltaTheta_pos {L N_t N_rh N_rv : ℕ} {α_sq θ φ : ℝ}
    (hL : 0 < L) (hNt : 0 < N_t) (hNrh : 1 < N_rh) (hNrv : 1 < N_rv)
    (hα : 0 < α_sq) (hcosθ : Real.cos θ ≠ 0) (hsinφ : Real.sin φ ≠ 0) :
    0 < crlbDeltaTheta L N_t N_rh N_rv α_sq θ φ := by
  unfold crlbDeltaTheta
  have hNrh_gt : (1 : ℝ) < (N_rh : ℝ) := Nat.one_lt_cast.mpr hNrh
  have hNrv_gt : (1 : ℝ) < (N_rv : ℝ) := Nat.one_lt_cast.mpr hNrv
  have hNrh_sq : 0 < (N_rh : ℝ) ^ 2 - 1 := by nlinarith
  have hNrv_sq : 0 < (N_rv : ℝ) ^ 2 - 1 := by nlinarith
  have hNr_pos : 0 < ((N_rh * N_rv : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (Nat.zero_lt_of_lt hNrh) (Nat.zero_lt_of_lt hNrv))
  have hsinφ_sq : 0 < Real.sin φ ^ 2 := sq_pos_of_ne_zero hsinφ
  have hcosθ_sq : 0 < Real.cos θ ^ 2 := sq_pos_of_ne_zero hcosθ
  have hsinφ_pow4 : 0 < Real.sin φ ^ 4 := by
    have : Real.sin φ ^ 4 = (Real.sin φ ^ 2) ^ 2 := by ring
    rw [this]; exact sq_pos_of_pos hsinφ_sq
  apply mul_pos
  · exact div_pos (by norm_num) (mul_pos (mul_pos (mul_pos (mul_pos (Nat.cast_pos.mpr hL) hα)
      (Nat.cast_pos.mpr hNt)) hNr_pos) (sq_pos_of_pos Real.pi_pos))
  · exact div_pos (add_pos_of_nonneg_of_pos
        (mul_nonneg (mul_nonneg hNrh_sq.le (sq_nonneg _)) (sq_nonneg _))
        (mul_pos hNrv_sq hsinφ_sq))
      (mul_pos (mul_pos (mul_pos hcosθ_sq hsinφ_pow4) hNrh_sq) hNrv_sq)

/-- Geometric CRLB factor $\Delta_\phi$ under perfect beam alignment. -/
noncomputable def crlbDeltaPhi (L N_t N_rh N_rv : ℕ) (α_sq φ : ℝ) : ℝ :=
  6 / ((L : ℝ) * α_sq * (N_t : ℝ) * ((N_rh * N_rv : ℕ) : ℝ) *
    Real.pi ^ 2 * Real.sin φ ^ 2 * ((N_rv : ℝ) ^ 2 - 1))

theorem crlbDeltaPhi_def (L N_t N_rh N_rv : ℕ) (α_sq φ : ℝ) :
    crlbDeltaPhi L N_t N_rh N_rv α_sq φ =
      6 / ((L : ℝ) * α_sq * (N_t : ℝ) * ((N_rh * N_rv : ℕ) : ℝ) *
        Real.pi ^ 2 * Real.sin φ ^ 2 * ((N_rv : ℝ) ^ 2 - 1)) := by rfl

theorem crlbDeltaPhi_pos {L N_t N_rh N_rv : ℕ} {α_sq φ : ℝ}
    (hL : 0 < L) (hNt : 0 < N_t) (hNrh : 0 < N_rh) (hNrv : 1 < N_rv)
    (hα : 0 < α_sq) (hsinφ : Real.sin φ ≠ 0) :
    0 < crlbDeltaPhi L N_t N_rh N_rv α_sq φ := by
  unfold crlbDeltaPhi
  have hNrv_gt : (1 : ℝ) < (N_rv : ℝ) := Nat.one_lt_cast.mpr hNrv
  have hNrv_sq : 0 < (N_rv : ℝ) ^ 2 - 1 := by nlinarith
  have hNr_pos : 0 < ((N_rh * N_rv : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos hNrh (Nat.zero_lt_of_lt hNrv))
  exact div_pos (by norm_num) (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos
    (Nat.cast_pos.mpr hL) hα) (Nat.cast_pos.mpr hNt)) hNr_pos)
    (sq_pos_of_pos Real.pi_pos)) (sq_pos_of_ne_zero hsinφ)) hNrv_sq)

/-- Closed-form azimuth Cramér–Rao lower bound $\mathrm{CRLB}_\theta(\boldsymbol{p},\rho)$ under
perfect transmit beam alignment (`\label{eq:CRLB_final_theta}`, line 268). -/
noncomputable def alignedCrlbTheta {K_MEC K_com : Type*} [Fintype K_MEC] [Fintype K_com]
    (L N_t N_rh N_rv : ℕ) (p_MEC β_MEC : K_MEC → ℝ) (p_com β_com : K_com → ℝ)
    (χ_SI σ_c_sq α_sq θ φ ρ : ℝ) : ℝ :=
  (uplinkSensingInterf p_MEC β_MEC p_com β_com + radarEffNoiseVar χ_SI σ_c_sq ρ) / ρ *
    crlbDeltaTheta L N_t N_rh N_rv α_sq θ φ

theorem alignedCrlbTheta_def {K_MEC K_com : Type*} [Fintype K_MEC] [Fintype K_com]
    (L N_t N_rh N_rv : ℕ) (p_MEC β_MEC : K_MEC → ℝ) (p_com β_com : K_com → ℝ)
    (χ_SI σ_c_sq α_sq θ φ ρ : ℝ) :
    alignedCrlbTheta L N_t N_rh N_rv p_MEC β_MEC p_com β_com χ_SI σ_c_sq α_sq θ φ ρ =
      (uplinkSensingInterf p_MEC β_MEC p_com β_com + radarEffNoiseVar χ_SI σ_c_sq ρ) / ρ *
        crlbDeltaTheta L N_t N_rh N_rv α_sq θ φ := by rfl

theorem alignedCrlbTheta_pos {K_MEC K_com : Type*} [Fintype K_MEC] [Fintype K_com]
    {L N_t N_rh N_rv : ℕ} {p_MEC β_MEC : K_MEC → ℝ} {p_com β_com : K_com → ℝ}
    {χ_SI σ_c_sq α_sq θ φ ρ : ℝ}
    (hL : 0 < L) (hNt : 0 < N_t) (hNrh : 1 < N_rh) (hNrv : 1 < N_rv)
    (hp_MEC : ∀ k, 0 ≤ p_MEC k) (hβ_MEC : ∀ k, 0 ≤ β_MEC k)
    (hp_com : ∀ k', 0 ≤ p_com k') (hβ_com : ∀ k', 0 ≤ β_com k')
    (hχ : 0 ≤ χ_SI) (hσ : 0 < σ_c_sq) (hα : 0 < α_sq)
    (hcosθ : Real.cos θ ≠ 0) (hsinφ : Real.sin φ ≠ 0) (hρ : 0 < ρ) :
    0 < alignedCrlbTheta L N_t N_rh N_rv p_MEC β_MEC p_com β_com χ_SI σ_c_sq α_sq θ φ ρ :=
  mul_pos
    (div_pos (add_pos_of_nonneg_of_pos
      (uplinkSensingInterf_nonneg hp_MEC hβ_MEC hp_com hβ_com)
      (radarEffNoiseVar_pos hχ hσ hρ.le)) hρ)
    (crlbDeltaTheta_pos hL hNt hNrh hNrv hα hcosθ hsinφ)

/-- Closed-form elevation Cramér–Rao lower bound $\mathrm{CRLB}_\phi(\boldsymbol{p},\rho)$ under
perfect transmit beam alignment (`\label{eq:CRLB_final_phi}`, line 269). -/
noncomputable def alignedCrlbPhi {K_MEC K_com : Type*} [Fintype K_MEC] [Fintype K_com]
    (L N_t N_rh N_rv : ℕ) (p_MEC β_MEC : K_MEC → ℝ) (p_com β_com : K_com → ℝ)
    (χ_SI σ_c_sq α_sq φ ρ : ℝ) : ℝ :=
  (uplinkSensingInterf p_MEC β_MEC p_com β_com + radarEffNoiseVar χ_SI σ_c_sq ρ) / ρ *
    crlbDeltaPhi L N_t N_rh N_rv α_sq φ

theorem alignedCrlbPhi_def {K_MEC K_com : Type*} [Fintype K_MEC] [Fintype K_com]
    (L N_t N_rh N_rv : ℕ) (p_MEC β_MEC : K_MEC → ℝ) (p_com β_com : K_com → ℝ)
    (χ_SI σ_c_sq α_sq φ ρ : ℝ) :
    alignedCrlbPhi L N_t N_rh N_rv p_MEC β_MEC p_com β_com χ_SI σ_c_sq α_sq φ ρ =
      (uplinkSensingInterf p_MEC β_MEC p_com β_com + radarEffNoiseVar χ_SI σ_c_sq ρ) / ρ *
        crlbDeltaPhi L N_t N_rh N_rv α_sq φ := by rfl

theorem alignedCrlbPhi_pos {K_MEC K_com : Type*} [Fintype K_MEC] [Fintype K_com]
    {L N_t N_rh N_rv : ℕ} {p_MEC β_MEC : K_MEC → ℝ} {p_com β_com : K_com → ℝ}
    {χ_SI σ_c_sq α_sq φ ρ : ℝ}
    (hL : 0 < L) (hNt : 0 < N_t) (hNrh : 0 < N_rh) (hNrv : 1 < N_rv)
    (hp_MEC : ∀ k, 0 ≤ p_MEC k) (hβ_MEC : ∀ k, 0 ≤ β_MEC k)
    (hp_com : ∀ k', 0 ≤ p_com k') (hβ_com : ∀ k', 0 ≤ β_com k')
    (hχ : 0 ≤ χ_SI) (hσ : 0 < σ_c_sq) (hα : 0 < α_sq)
    (hsinφ : Real.sin φ ≠ 0) (hρ : 0 < ρ) :
    0 < alignedCrlbPhi L N_t N_rh N_rv p_MEC β_MEC p_com β_com χ_SI σ_c_sq α_sq φ ρ :=
  mul_pos
    (div_pos (add_pos_of_nonneg_of_pos
      (uplinkSensingInterf_nonneg hp_MEC hβ_MEC hp_com hβ_com)
      (radarEffNoiseVar_pos hχ hσ hρ.le)) hρ)
    (crlbDeltaPhi_pos hL hNt hNrh hNrv hα hsinφ)

end Papers.arxiv_2610_10598
