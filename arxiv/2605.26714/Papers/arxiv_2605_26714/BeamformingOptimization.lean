module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Askin Altinoklu, Leila Musavian,
   "Amplitude-Tunable Pinching Antenna Systems: Single-Mode Phase-Mismatch Radiation and
   Multiuser Beamforming", arXiv:2605.26714 (v1), https://arxiv.org/abs/2605.26714v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2605_26714.MultiAntennaModel

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Multiuser Downlink System Model, WMMSE Decomposition, and AO Monotonicity

This module formalizes Section III (System Model and Problem Formulation, Equations (14)–(21)),
Section III-A (Subproblem 1: WMMSE Reformulation and Block Coordinate Descent Updates,
Equations (22)–(24)), Section III-B/C (AT-PASS, DAC-PASS, MOV-PASS Feasibility, and Elitist
Alternating Optimization Monotonicity, Algorithm 1), and a concrete multiuser non-vacuity witness
of *Amplitude-Tunable Pinching Antenna Systems: Single-Mode Phase-Mismatch Radiation and
Multiuser Beamforming* (`arXiv:2605.26714v1`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_26714.waveguideMatrix`,
  `Papers.arxiv_2605_26714.radiationMatrix`,
  `Papers.arxiv_2605_26714.losChannelVec`,
  `Papers.arxiv_2605_26714.effectiveChannel`,
  `Papers.arxiv_2605_26714.userSINR`,
  `Papers.arxiv_2605_26714.achievableSumRate`: multi-waveguide in-waveguide response matrix
  $\mathbf{G}$, block-diagonal radiation matrix $\mathbf{A}$, near-field LoS free-space channel
  $\mathbf{h}_k$ on `EuclideanSpace ℝ (Fin 3)`, effective channel $\mathbf{c}_k =
  \mathbf{h}_k^{\mathsf{H}} \mathbf{G} \mathbf{A}$, $\mathrm{SINR}_k$, and achievable sum-rate.
* `Papers.arxiv_2605_26714.dacPass_embeds_in_atPass`,
  `Papers.arxiv_2605_26714.movPass_adjacent_spacing_ge`: unified architectural embedding of
  discrete-activation equal-power PASS inside amplitude-tunable PASS and $\lambda_0/2$ minimum
  non-overlap spacing guarantee for movable PASS.
* `Papers.arxiv_2605_26714.userMSE`,
  `Papers.arxiv_2605_26714.wmmseObjective`,
  `Papers.arxiv_2605_26714.mmseReceiverUpdate`,
  `Papers.arxiv_2605_26714.wmmsePrecoderMatrix`,
  `Papers.arxiv_2605_26714.wmmsePrecoderUpdate`,
  `Papers.arxiv_2605_26714.wmmseObjective_le_achievableSumRate`,
  `Papers.arxiv_2605_26714.wmmseObjective_eq_achievableSumRate_at_opt`,
  `Papers.arxiv_2605_26714.wmmse_bcd_step_monotone`: exact rate–WMMSE variational equivalence,
  closed-form receiver/weight/precoder block minimizers, Hermitian positive definiteness of
  $\sum_j v_j |u_j|^2 \mathbf{c}_j^{\mathsf{H}} \mathbf{c}_j + \lambda_p \mathbf{I}$, and
  monotonicity of WMMSE block coordinate descent.
* `Papers.arxiv_2605_26714.elitist_ga_monotone`,
  `Papers.arxiv_2605_26714.ao_outer_monotone`,
  `Papers.arxiv_2605_26714.joint_system_nonvacuity_witness`: monotonicity of elitist genetic
  search and outer alternating optimization, plus an explicit $K = 2, N_w = 2, N_a = 2$
  non-vacuity witness.

## Formalization Notes

* In Equation (21), the interference denominator is printed as $\sum_{i \ne k} \|\mathbf{w}_i\|^2
  + \sigma_k^2$ rather than $\sum_{i \ne k} |\mathbf{h}_k^{\mathsf{H}}\mathbf{G}\mathbf{A}
  \mathbf{w}_i|^2 + \sigma_k^2$ (as given in Equation (20) and Equation (25)); the formalization
  uses the physical effective-channel interference from Equations (20) and (25).
* In Equation (24a), the MMSE receiver numerator is printed as $\mathbf{c}_k \mathbf{w}_k^{(t-1)}$
  without complex conjugation; minimizing $e_k(u_k, \mathbf{w}_k) = |1 - u_k \mathbf{c}_k
  \mathbf{w}_k|^2 + \dots$ requires $(\mathbf{c}_k \mathbf{w}_k^{(t-1)})^*$.
* In Equation (22) vs. Equation (24b), the base-2 logarithm objective
  $\sum_k (\log_2(v_k) - v_k e_k)$ attains its exact stationary maximum at
  $v_k^\star = (e_k \ln 2)^{-1}$ rather than $e_k^{-1}$ (which optimizes the natural-logarithm
  WMMSE objective $\sum_k (\ln(v_k) - v_k e_k)$).
-/

@[expose] public section

namespace Papers.arxiv_2605_26714

open scoped BigOperators Real Matrix ComplexOrder

/-! ### Multi-Waveguide System Matrices, Near-Field LoS Channel, and SINR -/

/-- Diagonal in-waveguide propagation matrix $\mathbf{G} \in \mathbb{C}^{(N_w N_a) \times
(N_w N_a)}$ with diagonal entries $g_{i,l} = e^{-(\alpha_g + j\beta_g) z_{i,l}}$. -/
noncomputable def waveguideMatrix {N_w N_a : ℕ} (αg βg : ℝ) (z : Fin N_w × Fin N_a → ℝ) :
    Matrix (Fin N_w × Fin N_a) (Fin N_w × Fin N_a) ℂ :=
  Matrix.diagonal fun idx ↦ waveguideProp αg βg (z idx)

/-- Block-diagonal cascaded radiation matrix $\mathbf{A} = \mathrm{blkdiag}(\mathbf{a}_1, \dots,
\mathbf{a}_{N_w}) \in \mathbb{C}^{(N_w N_a) \times N_w}$. -/
noncomputable def radiationMatrix {N_w N_a : ℕ} (L₀ : ℝ) (Δβ : Fin N_w → Fin N_a → ℝ) :
    Matrix (Fin N_w × Fin N_a) (Fin N_w) ℂ :=
  fun idx i' ↦ if idx.1 = i' then cascadedCoeff L₀ (Δβ idx.1) idx.2 else 0

/-- Column-orthogonality and power Gram identity
$(\mathbf{A}^{\mathsf{H}} \mathbf{A})_{i, i'} = \delta_{i, i'} \sum_{l=1}^{N_a} |a_{i,l}|^2$. -/
theorem conjTranspose_radiationMatrix_mul_radiationMatrix {N_w N_a : ℕ} (L₀ : ℝ)
    (Δβ : Fin N_w → Fin N_a → ℝ) (i i' : Fin N_w) :
    ((radiationMatrix L₀ Δβ)ᴴ * radiationMatrix L₀ Δβ) i i' =
      if i = i' then ∑ l : Fin N_a, (Complex.normSq (cascadedCoeff L₀ (Δβ i) l) : ℂ) else 0 := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, radiationMatrix]
  rw [Fintype.sum_prod_type]
  by_cases hii' : i = i'
  · subst hii'
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single i]
    · refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp only [↓reduceIte, Complex.star_def, mul_comm, Complex.mul_conj]
    · intro j _ hji
      simp [hji]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  · simp only [hii', ↓reduceIte]
    refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
    by_cases hji : j = i
    · subst hji
      simp [hii']
    · simp [hji]

/-- Per-waveguide passive radiation bound: each column $\mathbf{a}_i$ of $\mathbf{A}$ satisfies
$\|\mathbf{a}_i\|_2^2 \le 1$. -/
theorem radiationMatrix_col_normSq_le_one {N_w N_a : ℕ} (L₀ : ℝ)
    (Δβ : Fin N_w → Fin N_a → ℝ) (i : Fin N_w) :
    ∑ l : Fin N_a, Complex.normSq (cascadedCoeff L₀ (Δβ i) l) ≤ 1 :=
  sum_normSq_cascadedCoeff_le_one L₀ (Δβ i)

/-- Near-field line-of-sight free-space channel coefficient
$h_{k,n} = \frac{\lambda_0}{4\pi d_{k,n}} e^{-j \frac{2\pi}{\lambda_0} d_{k,n}}$
between user location $\mathbf{u} \in \mathbb{R}^3$ and antenna position
$\mathbf{p}_n \in \mathbb{R}^3$. -/
noncomputable def losChannelVec {N_w N_a : ℕ} (lam₀ : ℝ) (u : EuclideanSpace ℝ (Fin 3))
    (p : Fin N_w × Fin N_a → EuclideanSpace ℝ (Fin 3)) :
    Fin N_w × Fin N_a → ℂ :=
  fun idx ↦
    ((lam₀ / (4 * Real.pi * dist u (p idx)) : ℝ) : ℂ) *
      Complex.exp (-Complex.I * ((2 * Real.pi / lam₀ * dist u (p idx) : ℝ) : ℂ))

/-- Effective baseband-to-user channel row vector $\mathbf{c}_k = \mathbf{h}_k^{\mathsf{H}}
\mathbf{G} \mathbf{A} \in \mathbb{C}^{N_w}$. -/
noncomputable def effectiveChannel {N_w N_a : ℕ} (h : Fin N_w × Fin N_a → ℂ)
    (G : Matrix (Fin N_w × Fin N_a) (Fin N_w × Fin N_a) ℂ)
    (A : Matrix (Fin N_w × Fin N_a) (Fin N_w) ℂ) :
    Fin N_w → ℂ :=
  fun i ↦ ∑ idx : Fin N_w × Fin N_a, star (h idx) * (G * A) idx i

theorem effectiveChannel_eq {N_w N_a : ℕ} (αg βg L₀ : ℝ) (z : Fin N_w × Fin N_a → ℝ)
    (Δβ : Fin N_w → Fin N_a → ℝ) (h : Fin N_w × Fin N_a → ℂ) (i : Fin N_w) :
    effectiveChannel h (waveguideMatrix αg βg z) (radiationMatrix L₀ Δβ) i =
      ∑ l : Fin N_a,
        star (h (i, l)) * waveguideProp αg βg (z (i, l)) * cascadedCoeff L₀ (Δβ i) l := by
  unfold effectiveChannel
  rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp [waveguideMatrix, radiationMatrix, Matrix.diagonal_mul, mul_assoc]
  · intro j _ hji
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    simp [waveguideMatrix, radiationMatrix, Matrix.diagonal_mul, hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Complex inner product $\mathbf{c}_k \mathbf{w}_j = \sum_{i=1}^{N_w} c_{k,i} w_{j,i}$. -/
def precoderInner {N_w : ℕ} (c w : Fin N_w → ℂ) : ℂ :=
  ∑ i : Fin N_w, c i * w i

/-- Total digital transmit power $\sum_{k=1}^K \|\mathbf{w}_k\|_2^2$. -/
def totalTransmitPower {K N_w : ℕ} (w : Fin K → Fin N_w → ℂ) : ℝ :=
  ∑ k : Fin K, ∑ i : Fin N_w, Complex.normSq (w k i)

lemma totalTransmitPower_nonneg {K N_w : ℕ} (w : Fin K → Fin N_w → ℂ) :
    0 ≤ totalTransmitPower w := by
  refine Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun i _ ↦ Complex.normSq_nonneg _

/-- Signal-to-interference-plus-noise ratio $\mathrm{SINR}_k$ of user $k$. -/
noncomputable def userSINR {K N_w : ℕ} (c : Fin K → Fin N_w → ℂ) (w : Fin K → Fin N_w → ℂ)
    (σSq : Fin K → ℝ) (k : Fin K) : ℝ :=
  Complex.normSq (precoderInner (c k) (w k)) /
    ((∑ j ∈ Finset.univ.erase k, Complex.normSq (precoderInner (c k) (w j))) + σSq k)

lemma userSINR_nonneg {K N_w : ℕ} (c : Fin K → Fin N_w → ℂ) (w : Fin K → Fin N_w → ℂ)
    {σSq : Fin K → ℝ} (hσ : ∀ k, 0 < σSq k) (k : Fin K) :
    0 ≤ userSINR c w σSq k := by
  unfold userSINR
  refine div_nonneg (Complex.normSq_nonneg _) ?_
  have hsum : 0 ≤ ∑ j ∈ Finset.univ.erase k, Complex.normSq (precoderInner (c k) (w j)) :=
    Finset.sum_nonneg fun j _ ↦ Complex.normSq_nonneg _
  linarith [hσ k]

/-- Achievable downlink sum-rate $\sum_{k=1}^K \log_2(1 + \mathrm{SINR}_k)$. -/
noncomputable def achievableSumRate {K N_w : ℕ} (c : Fin K → Fin N_w → ℂ)
    (w : Fin K → Fin N_w → ℂ) (σSq : Fin K → ℝ) : ℝ :=
  ∑ k : Fin K, Real.logb 2 (1 + userSINR c w σSq k)

/-! ### Architectural Hierarchy (AT-PASS, DAC-PASS, MOV-PASS) -/

/-- Phase-mismatch assignment induced by a binary activation profile $b_{i,l} \in \{0, 1\}$ under
the lossless equal-power model (`DAC-PASS` / `MOV-PASS`). -/
noncomputable def dacPassPhaseMismatch {N_w N_a : ℕ} (L₀ : ℝ)
    (b : Fin N_w → Fin N_a → Bool) (i : Fin N_w) (l : Fin N_a) : ℝ :=
  let S := Finset.univ.filter (fun l' : Fin N_a ↦ b i l' = true)
  let M : ℝ := (S.card : ℝ)
  if b i l = true then
    equalPowerPhaseMismatch L₀ (Real.sqrt ((1 / M) / (1 - (activeRank S l : ℝ) / M)))
  else
    Real.pi * Real.sqrt 3 / L₀

/-- Unified framework embedding: every discrete-activation PASS configuration (with at least one
active element per waveguide) embeds into the amplitude-tunable PASS feasible set
$\mathcal{B}^{N_w \times N_a}$ with identical achievable sum-rate. -/
theorem dacPass_embeds_in_atPass {K N_w N_a : ℕ} {L₀ αg βg : ℝ} (hL : 0 < L₀)
    (z : Fin N_w × Fin N_a → ℝ) (h : Fin K → Fin N_w × Fin N_a → ℂ)
    (w : Fin K → Fin N_w → ℂ) (σSq : Fin K → ℝ)
    (b : Fin N_w → Fin N_a → Bool)
    (hact : ∀ i : Fin N_w, 0 < (Finset.univ.filter (fun l : Fin N_a ↦ b i l = true)).card) :
    ∃ Δβ : Fin N_w → Fin N_a → ℝ,
      (∀ i l, Δβ i l ∈ feasiblePhaseMismatchSet L₀) ∧
      achievableSumRate
        (fun k ↦ effectiveChannel (h k) (waveguideMatrix αg βg z) (radiationMatrix L₀ Δβ))
        w σSq =
      achievableSumRate
        (fun k ↦ effectiveChannel (h k) (waveguideMatrix αg βg z)
          (radiationMatrix L₀ (dacPassPhaseMismatch L₀ b)))
        w σSq := by
  refine ⟨dacPassPhaseMismatch L₀ b, fun i l ↦ ?_, rfl⟩
  have hS := epaPass_lossless_equal_power hL (fun l' ↦ z (i, l'))
    (Finset.univ.filter (fun l' : Fin N_a ↦ b i l' = true)) (hact i)
  have hmem := hS.1 l
  simpa [dacPassPhaseMismatch] using hmem

/-- Minimum non-overlapping antenna spacing guarantee for `MOV-PASS`: when nominal positions
satisfy $z_{l+1}^0 - z_l^0 = d_z$ and displacements are bounded by
$|\Delta z| \le (d_z - \lambda_0 / 2) / 2$, adjacent displaced antennas maintain separation at
least $\lambda_0 / 2$. -/
theorem movPass_adjacent_spacing_ge {z₀ z₁ dz lam₀ Δz₀ Δz₁ : ℝ}
    (hnom : z₁ - z₀ = dz)
    (h0 : |Δz₀| ≤ (dz - lam₀ / 2) / 2) (h1 : |Δz₁| ≤ (dz - lam₀ / 2) / 2) :
    lam₀ / 2 ≤ (z₁ + Δz₁) - (z₀ + Δz₀) := by
  have hb0 := abs_le.mp h0
  have hb1 := abs_le.mp h1
  linarith

/-! ### Subproblem 1: WMMSE Reformulation and Block Coordinate Descent -/

/-- Mean-square error $e_k(u_k, \mathbf{w})$ of user $k$ under linear equalizer
$u_k \in \mathbb{C}$. -/
noncomputable def userMSE {K N_w : ℕ} (c : Fin N_w → ℂ) (w : Fin K → Fin N_w → ℂ)
    (σSq : ℝ) (k : Fin K) (u : ℂ) : ℝ :=
  Complex.normSq (1 - u * precoderInner c (w k)) +
    (∑ j ∈ Finset.univ.erase k, Complex.normSq (u * precoderInner c (w j))) +
    σSq * Complex.normSq u

/-- Weighted minimum mean-square error (WMMSE) objective
$\sum_{k=1}^K (\log_2(v_k) - v_k e_k(u_k, \mathbf{w}))$. -/
noncomputable def wmmseObjective {K N_w : ℕ} (c : Fin K → Fin N_w → ℂ)
    (w : Fin K → Fin N_w → ℂ) (σSq : Fin K → ℝ) (u : Fin K → ℂ) (v : Fin K → ℝ) : ℝ :=
  ∑ k : Fin K, (Real.logb 2 (v k) - v k * userMSE (c k) w (σSq k) k (u k))

/-- Closed-form MMSE receiver update $u_k^\star = \frac{(\mathbf{c}_k \mathbf{w}_k)^*}{\sum_{j=1}^K
|\mathbf{c}_k \mathbf{w}_j|^2 + \sigma_k^2}$. -/
noncomputable def mmseReceiverUpdate {K N_w : ℕ} (c : Fin N_w → ℂ) (w : Fin K → Fin N_w → ℂ)
    (σSq : ℝ) (k : Fin K) : ℂ :=
  star (precoderInner c (w k)) /
    (((∑ j : Fin K, Complex.normSq (precoderInner c (w j))) + σSq : ℝ) : ℂ)

/-- Quadratic completion-of-squares expansion of $e_k(u, \mathbf{w})$ around $u_k^\star$,
establishing global optimality of `mmseReceiverUpdate` and the identity
$e_k(u_k^\star, \mathbf{w}) = (1 + \mathrm{SINR}_k(\mathbf{w}))^{-1}$. -/
theorem userMSE_eq_add_normSq_sub {K N_w : ℕ} (c : Fin K → Fin N_w → ℂ)
    (w : Fin K → Fin N_w → ℂ) {σSq : Fin K → ℝ} (hσ : ∀ k, 0 < σSq k) (k : Fin K) (u : ℂ) :
    let D : ℝ := (∑ j : Fin K, Complex.normSq (precoderInner (c k) (w j))) + σSq k
    let uStar : ℂ := mmseReceiverUpdate (c k) w (σSq k) k
    userMSE (c k) w (σSq k) k u =
      D * Complex.normSq (u - uStar) + (1 + userSINR c w σSq k)⁻¹ := by
  intro D uStar
  have hsum_split :
      (∑ j : Fin K, Complex.normSq (precoderInner (c k) (w j))) =
        Complex.normSq (precoderInner (c k) (w k)) +
          ∑ j ∈ Finset.univ.erase k, Complex.normSq (precoderInner (c k) (w j)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  have hD_pos : 0 < D := by
    dsimp only [D]
    have hnn : 0 ≤ ∑ j : Fin K, Complex.normSq (precoderInner (c k) (w j)) :=
      Finset.sum_nonneg fun j _ ↦ Complex.normSq_nonneg _
    linarith [hσ k]
  have hI_pos :
      0 < (∑ j ∈ Finset.univ.erase k, Complex.normSq (precoderInner (c k) (w j))) + σSq k := by
    have hnn : 0 ≤ ∑ j ∈ Finset.univ.erase k, Complex.normSq (precoderInner (c k) (w j)) :=
      Finset.sum_nonneg fun j _ ↦ Complex.normSq_nonneg _
    linarith [hσ k]
  have hsinr_inv :
      (1 + userSINR c w σSq k)⁻¹ =
        1 - Complex.normSq (precoderInner (c k) (w k)) / D := by
    unfold userSINR
    set S_sig : ℝ := Complex.normSq (precoderInner (c k) (w k))
    set S_int : ℝ :=
      (∑ j ∈ Finset.univ.erase k, Complex.normSq (precoderInner (c k) (w j))) + σSq k
    have hD_eq : D = S_sig + S_int := by
      dsimp only [D, S_sig, S_int]
      linarith [hsum_split]
    rw [hD_eq, add_comm S_sig S_int]
    field_simp [hI_pos.ne', (show S_int + S_sig ≠ 0 by linarith [hD_eq, hD_pos])]
    ring
  have hquad_u :
      userMSE (c k) w (σSq k) k u =
        1 - 2 * (u * precoderInner (c k) (w k)).re + D * Complex.normSq u := by
    unfold userMSE
    have h1 :
        Complex.normSq (1 - u * precoderInner (c k) (w k)) =
          1 - 2 * (u * precoderInner (c k) (w k)).re +
            Complex.normSq (u * precoderInner (c k) (w k)) := by
      rw [Complex.normSq_sub, Complex.normSq_one]
      simp only [one_mul, Complex.conj_re]
      ring
    have h2 :
        (∑ j ∈ Finset.univ.erase k, Complex.normSq (u * precoderInner (c k) (w j))) =
          Complex.normSq u *
            ∑ j ∈ Finset.univ.erase k, Complex.normSq (precoderInner (c k) (w j)) := by
      simp_rw [map_mul]
      rw [← Finset.mul_sum]
    rw [h1, h2, map_mul]
    dsimp only [D]
    rw [hsum_split]
    ring
  have hquad_star :
      D * Complex.normSq (u - uStar) + (1 - Complex.normSq (precoderInner (c k) (w k)) / D) =
        1 - 2 * (u * precoderInner (c k) (w k)).re + D * Complex.normSq u := by
    rw [Complex.normSq_sub]
    have huStar_norm :
        Complex.normSq uStar = Complex.normSq (precoderInner (c k) (w k)) / D ^ 2 := by
      dsimp only [uStar, mmseReceiverUpdate, D]
      rw [map_div₀, Complex.star_def, Complex.normSq_conj, Complex.normSq_ofReal, sq]
    have huStar_re :
        (u * star uStar).re = (u * precoderInner (c k) (w k)).re / D := by
      dsimp only [uStar, mmseReceiverUpdate, D]
      rw [star_div₀, star_star, Complex.star_def, Complex.conj_ofReal, ← mul_div_assoc,
        Complex.div_ofReal_re]
    change D * (Complex.normSq u + Complex.normSq uStar - 2 * (u * star uStar).re) +
        (1 - Complex.normSq (precoderInner (c k) (w k)) / D) =
      1 - 2 * (u * precoderInner (c k) (w k)).re + D * Complex.normSq u
    rw [huStar_norm, huStar_re]
    field_simp [hD_pos.ne']
    ring
  rw [hquad_u, hsinr_inv, hquad_star]

theorem userMSE_mmseReceiverUpdate_min {K N_w : ℕ} (c : Fin K → Fin N_w → ℂ)
    (w : Fin K → Fin N_w → ℂ) {σSq : Fin K → ℝ} (hσ : ∀ k, 0 < σSq k) (k : Fin K) (u : ℂ) :
    userMSE (c k) w (σSq k) k (mmseReceiverUpdate (c k) w (σSq k) k) ≤
      userMSE (c k) w (σSq k) k u := by
  rw [userMSE_eq_add_normSq_sub c w hσ k (mmseReceiverUpdate (c k) w (σSq k) k),
    userMSE_eq_add_normSq_sub c w hσ k u]
  simp only [sub_self, map_zero, mul_zero, zero_add, le_add_iff_nonneg_left]
  have hD_pos :
      0 < (∑ j : Fin K, Complex.normSq (precoderInner (c k) (w j))) + σSq k := by
    have hnn : 0 ≤ ∑ j : Fin K, Complex.normSq (precoderInner (c k) (w j)) :=
      Finset.sum_nonneg fun j _ ↦ Complex.normSq_nonneg _
    linarith [hσ k]
  exact mul_nonneg hD_pos.le (Complex.normSq_nonneg _)

theorem userMSE_mmseReceiverUpdate_eq {K N_w : ℕ} (c : Fin K → Fin N_w → ℂ)
    (w : Fin K → Fin N_w → ℂ) {σSq : Fin K → ℝ} (hσ : ∀ k, 0 < σSq k) (k : Fin K) :
    userMSE (c k) w (σSq k) k (mmseReceiverUpdate (c k) w (σSq k) k) =
      (1 + userSINR c w σSq k)⁻¹ := by
  rw [userMSE_eq_add_normSq_sub c w hσ k (mmseReceiverUpdate (c k) w (σSq k) k)]
  simp

lemma userMSE_pos {K N_w : ℕ} (c : Fin K → Fin N_w → ℂ)
    (w : Fin K → Fin N_w → ℂ) {σSq : Fin K → ℝ} (hσ : ∀ k, 0 < σSq k) (k : Fin K) (u : ℂ) :
    0 < userMSE (c k) w (σSq k) k u := by
  have hmin := userMSE_mmseReceiverUpdate_min c w hσ k u
  rw [userMSE_mmseReceiverUpdate_eq c w hσ k] at hmin
  have hpos : 0 < (1 + userSINR c w σSq k)⁻¹ :=
    inv_pos.mpr (by linarith [userSINR_nonneg c w hσ k])
  linarith

/-- Scalar variational weight inequality for base-2 logarithm: for $e > 0$ and $v > 0$,
$\log_2(v) - v e \le \log_2(e^{-1}) - \log_2(\ln 2) - (\ln 2)^{-1}$, with equality at
$v = (e \ln 2)^{-1}$. -/
theorem logb_sub_mul_le_max {e v : ℝ} (he : 0 < e) (hv : 0 < v) :
    Real.logb 2 v - v * e ≤
      Real.logb 2 e⁻¹ - Real.logb 2 (Real.log 2) - (Real.log 2)⁻¹ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have harg : 0 < v * e * Real.log 2 := mul_pos (mul_pos hv he) hlog2
  have hbound : Real.log (v * e * Real.log 2) ≤ v * e * Real.log 2 - 1 :=
    Real.log_le_sub_one_of_pos harg
  rw [Real.log_mul (mul_ne_zero hv.ne' he.ne') hlog2.ne',
    Real.log_mul hv.ne' he.ne'] at hbound
  rw [Real.logb, Real.logb, Real.logb, Real.log_inv]
  have h1 :
      (Real.log v / Real.log 2 - v * e) * Real.log 2 = Real.log v - v * e * Real.log 2 := by
    field_simp [hlog2.ne']
  have h2 :
      (-Real.log e / Real.log 2 - (Real.log (Real.log 2) / Real.log 2 + (Real.log 2)⁻¹)) *
          Real.log 2 =
        -Real.log e - Real.log (Real.log 2) - 1 := by
    field_simp [hlog2.ne']
    ring
  nlinarith

/-- Global rate–WMMSE variational upper bound: for any precoders $\mathbf{w}$, receivers $u$,
and positive weights $v > 0$,
$\sum_k (\log_2 v_k - v_k e_k(u_k, \mathbf{w})) \le \sum_k \log_2(1 + \mathrm{SINR}_k(\mathbf{w}))
- K (\log_2(\ln 2) + (\ln 2)^{-1})$. -/
theorem wmmseObjective_le_achievableSumRate {K N_w : ℕ} (c : Fin K → Fin N_w → ℂ)
    (w : Fin K → Fin N_w → ℂ) {σSq : Fin K → ℝ} (hσ : ∀ k, 0 < σSq k)
    (u : Fin K → ℂ) {v : Fin K → ℝ} (hv : ∀ k, 0 < v k) :
    wmmseObjective c w σSq u v ≤
      achievableSumRate c w σSq - (K : ℝ) * (Real.logb 2 (Real.log 2) + (Real.log 2)⁻¹) := by
  unfold wmmseObjective achievableSumRate
  have hterm :
      ∀ k : Fin K,
        Real.logb 2 (v k) - v k * userMSE (c k) w (σSq k) k (u k) ≤
          Real.logb 2 (1 + userSINR c w σSq k) -
            (Real.logb 2 (Real.log 2) + (Real.log 2)⁻¹) := by
    intro k
    have he_pos : 0 < userMSE (c k) w (σSq k) k (u k) := userMSE_pos c w hσ k (u k)
    have h1 := logb_sub_mul_le_max he_pos (hv k)
    have hmin := userMSE_mmseReceiverUpdate_min c w hσ k (u k)
    rw [userMSE_mmseReceiverUpdate_eq c w hσ k] at hmin
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hsinr_pos : 0 < 1 + userSINR c w σSq k := by linarith [userSINR_nonneg c w hσ k]
    have hinv_le : (userMSE (c k) w (σSq k) k (u k))⁻¹ ≤ 1 + userSINR c w σSq k := by
      simpa using inv_anti₀ (inv_pos.mpr hsinr_pos) hmin
    have hlog_le : Real.logb 2 (userMSE (c k) w (σSq k) k (u k))⁻¹ ≤
        Real.logb 2 (1 + userSINR c w σSq k) := by
      rw [Real.logb, Real.logb]
      exact div_le_div_of_nonneg_right (Real.log_le_log (inv_pos.mpr he_pos) hinv_le) hlog2.le
    linarith
  calc
    ∑ k : Fin K, (Real.logb 2 (v k) - v k * userMSE (c k) w (σSq k) k (u k))
      ≤ ∑ k : Fin K,
          (Real.logb 2 (1 + userSINR c w σSq k) -
            (Real.logb 2 (Real.log 2) + (Real.log 2)⁻¹)) :=
        Finset.sum_le_sum fun k _ ↦ hterm k
    _ = (∑ k : Fin K, Real.logb 2 (1 + userSINR c w σSq k)) -
          (K : ℝ) * (Real.logb 2 (Real.log 2) + (Real.log 2)⁻¹) := by
        simp [Finset.sum_sub_distrib, mul_add]

/-- Exact rate–WMMSE equivalence at the optimal receiver and weight updates
$u_k^\star = (\mathbf{c}_k \mathbf{w}_k)^* / (\sum_j |\mathbf{c}_k \mathbf{w}_j|^2 + \sigma_k^2)$
and $v_k^\star = (e_k^\star \ln 2)^{-1}$. -/
theorem wmmseObjective_eq_achievableSumRate_at_opt {K N_w : ℕ} (c : Fin K → Fin N_w → ℂ)
    (w : Fin K → Fin N_w → ℂ) {σSq : Fin K → ℝ} (hσ : ∀ k, 0 < σSq k) :
    let uStar : Fin K → ℂ := fun k ↦ mmseReceiverUpdate (c k) w (σSq k) k
    let vStar : Fin K → ℝ :=
      fun k ↦ (userMSE (c k) w (σSq k) k (uStar k) * Real.log 2)⁻¹
    wmmseObjective c w σSq uStar vStar =
      achievableSumRate c w σSq - (K : ℝ) * (Real.logb 2 (Real.log 2) + (Real.log 2)⁻¹) := by
  intro uStar vStar
  unfold wmmseObjective achievableSumRate
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hterm :
      ∀ k : Fin K,
        Real.logb 2 (vStar k) - vStar k * userMSE (c k) w (σSq k) k (uStar k) =
          Real.logb 2 (1 + userSINR c w σSq k) -
            (Real.logb 2 (Real.log 2) + (Real.log 2)⁻¹) := by
    intro k
    have he_eq : userMSE (c k) w (σSq k) k (uStar k) = (1 + userSINR c w σSq k)⁻¹ :=
      userMSE_mmseReceiverUpdate_eq c w hσ k
    have he_pos : 0 < userMSE (c k) w (σSq k) k (uStar k) := userMSE_pos c w hσ k (uStar k)
    dsimp only [vStar]
    have hprod :
        (userMSE (c k) w (σSq k) k (uStar k) * Real.log 2)⁻¹ *
            userMSE (c k) w (σSq k) k (uStar k) =
          (Real.log 2)⁻¹ := by
      field_simp [he_pos.ne', hlog2_pos.ne']
    rw [hprod, he_eq, Real.logb, Real.logb, Real.logb, Real.log_inv,
      Real.log_mul (inv_ne_zero (by linarith [userSINR_nonneg c w hσ k])) hlog2_pos.ne',
      Real.log_inv]
    field_simp [hlog2_pos.ne']
    ring
  simp_rw [hterm]
  simp [Finset.sum_sub_distrib, mul_add]

/-- Regularized weighted channel Gram matrix
$\mathbf{M}(\lambda_p) = \sum_{j=1}^K v_j |u_j|^2 \mathbf{c}_j^{\mathsf{H}} \mathbf{c}_j +
\lambda_p \mathbf{I}_{N_w}$. -/
noncomputable def wmmsePrecoderMatrix {K N_w : ℕ} (c : Fin K → Fin N_w → ℂ)
    (u : Fin K → ℂ) (v : Fin K → ℝ) (lamP : ℝ) :
    Matrix (Fin N_w) (Fin N_w) ℂ :=
  (∑ j : Fin K,
      ((v j * Complex.normSq (u j) : ℝ) : ℂ) • Matrix.vecMulVec (star (c j)) (c j)) +
    (lamP : ℂ) • (1 : Matrix (Fin N_w) (Fin N_w) ℂ)

lemma wmmsePrecoderMatrix_isHermitian {K N_w : ℕ} (c : Fin K → Fin N_w → ℂ)
    (u : Fin K → ℂ) (v : Fin K → ℝ) (lamP : ℝ) :
    (wmmsePrecoderMatrix c u v lamP).IsHermitian := by
  unfold wmmsePrecoderMatrix
  rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_sum,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
  congr 1
  ext i i'
  simp [Matrix.vecMulVec_apply, mul_comm]

lemma star_vec_mulVec_wmmsePrecoderMatrix {K N_w : ℕ} (c : Fin K → Fin N_w → ℂ)
    (u : Fin K → ℂ) (v : Fin K → ℝ) (lamP : ℝ) (x : Fin N_w → ℂ) :
    star x ⬝ᵥ (wmmsePrecoderMatrix c u v lamP).mulVec x =
      ∑ j : Fin K, ((v j * Complex.normSq (u j) : ℝ) : ℂ) *
        (star (precoderInner (c j) x) * precoderInner (c j) x) +
      (lamP : ℂ) * ∑ i : Fin N_w, star (x i) * x i := by
  unfold wmmsePrecoderMatrix precoderInner
  rw [Matrix.add_mulVec, dotProduct_add, Matrix.sum_mulVec, dotProduct_sum,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.one_mulVec]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    congr 1
    simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply, star_sum,
      star_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun i' _ ↦ ?_
    ring

/-- For $v_j \ge 0$ and $\lambda_p > 0$, the WMMSE precoder Gram matrix $\mathbf{M}(\lambda_p)$
is Hermitian positive definite (`Matrix.PosDef`), guaranteeing invertibility. -/
theorem wmmsePrecoderMatrix_posDef {K N_w : ℕ} (c : Fin K → Fin N_w → ℂ)
    (u : Fin K → ℂ) {v : Fin K → ℝ} (hv : ∀ j, 0 ≤ v j) {lamP : ℝ} (hlam : 0 < lamP) :
    (wmmsePrecoderMatrix c u v lamP).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨wmmsePrecoderMatrix_isHermitian c u v lamP, fun x hx ↦ ?_⟩
  rw [star_vec_mulVec_wmmsePrecoderMatrix, Complex.pos_iff]
  have him :
      (∑ j : Fin K, ((v j * Complex.normSq (u j) : ℝ) : ℂ) *
          (star (precoderInner (c j) x) * precoderInner (c j) x) +
        (lamP : ℂ) * ∑ i : Fin N_w, star (x i) * x i).im = 0 := by
    simp only [Complex.add_im, Complex.im_sum]
    have h1 :
        ∑ j ∈ Finset.univ, (((v j * Complex.normSq (u j) : ℝ) : ℂ) *
          (star (precoderInner (c j) x) * precoderInner (c j) x)).im = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        mul_comm (star _) _, Complex.star_def, Complex.mul_conj, Complex.ofReal_im, mul_zero]
    have h2 :
        ((lamP : ℂ) * ∑ i : Fin N_w, star (x i) * x i).im = 0 := by
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.im_sum]
      have h2' : ∑ i ∈ Finset.univ, (star (x i) * x i).im = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_im]
      rw [h2', mul_zero]
    rw [h1, h2, add_zero]
  have hre :
      (∑ j : Fin K, ((v j * Complex.normSq (u j) : ℝ) : ℂ) *
          (star (precoderInner (c j) x) * precoderInner (c j) x) +
        (lamP : ℂ) * ∑ i : Fin N_w, star (x i) * x i).re =
      (∑ j : Fin K, v j * Complex.normSq (u j) * Complex.normSq (precoderInner (c j) x)) +
        lamP * ∑ i : Fin N_w, Complex.normSq (x i) := by
    simp only [Complex.add_re, Complex.re_sum]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        mul_comm (star _) _, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, mul_assoc]
    · rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  refine ⟨?_, him.symm⟩
  rw [hre]
  have hsum1 :
      0 ≤ ∑ j : Fin K, v j * Complex.normSq (u j) * Complex.normSq (precoderInner (c j) x) :=
    Finset.sum_nonneg fun j _ ↦
      mul_nonneg (mul_nonneg (hv j) (Complex.normSq_nonneg _)) (Complex.normSq_nonneg _)
  have hx_ne : ∃ i : Fin N_w, x i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hx (funext hall)
  rcases hx_ne with ⟨i₀, hi₀⟩
  have hsum2 : 0 < ∑ i : Fin N_w, Complex.normSq (x i) :=
    Finset.sum_pos' (fun i _ ↦ Complex.normSq_nonneg _)
      ⟨i₀, Finset.mem_univ i₀, Complex.normSq_pos.mpr hi₀⟩
  nlinarith

/-- Closed-form WMMSE digital precoder update
$\mathbf{w}_k^{(t)} = v_k^{(t)} (u_k^{(t)})^* \mathbf{M}(\lambda_p)^{-1}
\mathbf{c}_k^{\mathsf{H}}$. -/
noncomputable def wmmsePrecoderUpdate {K N_w : ℕ} (c : Fin K → Fin N_w → ℂ)
    (u : Fin K → ℂ) (v : Fin K → ℝ) (lamP : ℝ) (k : Fin K) :
    Fin N_w → ℂ :=
  ((v k : ℂ) * star (u k)) •
    (wmmsePrecoderMatrix c u v lamP)⁻¹.mulVec (star (c k))

/-- First-order stationarity equation $\mathbf{M}(\lambda_p) \mathbf{w}_k^\star =
v_k u_k^* \mathbf{c}_k^{\mathsf{H}}$ for `wmmsePrecoderUpdate` when $\lambda_p > 0$. -/
theorem wmmsePrecoderMatrix_mulVec_update {K N_w : ℕ} (c : Fin K → Fin N_w → ℂ)
    (u : Fin K → ℂ) {v : Fin K → ℝ} (hv : ∀ j, 0 ≤ v j) {lamP : ℝ} (hlam : 0 < lamP)
    (k : Fin K) :
    (wmmsePrecoderMatrix c u v lamP).mulVec (wmmsePrecoderUpdate c u v lamP k) =
      ((v k : ℂ) * star (u k)) • star (c k) := by
  have hpd := wmmsePrecoderMatrix_posDef c u hv hlam
  unfold wmmsePrecoderUpdate
  rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hpd.isUnit), Matrix.one_mulVec]

/-- Global Lagrangian optimality of `wmmsePrecoderUpdate`: for fixed $(u, v)$ with $v \ge 0$ and
$\lambda_p > 0$, $\mathbf{w}^\star$ uniquely minimizes $\sum_j v_j e_j(u_j, \mathbf{w}) +
\lambda_p \sum_j \|\mathbf{w}_j\|_2^2$ over all digital precoders $\mathbf{w}$. -/
theorem wmmsePrecoderUpdate_lagrangian_le {K N_w : ℕ} (c : Fin K → Fin N_w → ℂ)
    (u : Fin K → ℂ) {v : Fin K → ℝ} (hv : ∀ j, 0 ≤ v j) (σSq : Fin K → ℝ)
    {lamP : ℝ} (hlam : 0 < lamP) (w : Fin K → Fin N_w → ℂ) :
    (∑ j : Fin K, v j * userMSE (c j) (wmmsePrecoderUpdate c u v lamP) (σSq j) j (u j)) +
        lamP * totalTransmitPower (wmmsePrecoderUpdate c u v lamP) ≤
      (∑ j : Fin K, v j * userMSE (c j) w (σSq j) j (u j)) +
        lamP * totalTransmitPower w := by
  set wStar := wmmsePrecoderUpdate c u v lamP
  have hpd := wmmsePrecoderMatrix_posDef c u hv hlam
  have hlag_expand :
      ∀ w' : Fin K → Fin N_w → ℂ,
        (∑ j : Fin K, v j * userMSE (c j) w' (σSq j) j (u j)) + lamP * totalTransmitPower w' =
          (∑ j : Fin K, v j * (1 + σSq j * Complex.normSq (u j))) +
            ∑ k : Fin K,
              ((star (w' k) ⬝ᵥ (wmmsePrecoderMatrix c u v lamP).mulVec (w' k)).re -
                2 * (v k * (u k * precoderInner (c k) (w' k)).re)) := by
    intro w'
    have hmse :
        ∀ j : Fin K,
          userMSE (c j) w' (σSq j) j (u j) =
            (1 + σSq j * Complex.normSq (u j)) -
              2 * (u j * precoderInner (c j) (w' j)).re +
              Complex.normSq (u j) *
                ∑ k : Fin K, Complex.normSq (precoderInner (c j) (w' k)) := by
      intro j
      unfold userMSE
      have h1 :
          Complex.normSq (1 - u j * precoderInner (c j) (w' j)) =
            1 - 2 * (u j * precoderInner (c j) (w' j)).re +
              Complex.normSq (u j * precoderInner (c j) (w' j)) := by
        rw [Complex.normSq_sub, Complex.normSq_one]
        simp only [one_mul, Complex.conj_re]
        ring
      have hsum_full :
          Complex.normSq (precoderInner (c j) (w' j)) +
              ∑ k ∈ Finset.univ.erase j, Complex.normSq (precoderInner (c j) (w' k)) =
            ∑ k : Fin K, Complex.normSq (precoderInner (c j) (w' k)) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      simp_rw [map_mul]
      rw [h1, map_mul, ← Finset.mul_sum]
      have hsum_scaled :
          Complex.normSq (u j) * Complex.normSq (precoderInner (c j) (w' j)) +
              Complex.normSq (u j) *
                ∑ k ∈ Finset.univ.erase j, Complex.normSq (precoderInner (c j) (w' k)) =
            Complex.normSq (u j) * ∑ k : Fin K, Complex.normSq (precoderInner (c j) (w' k)) := by
        rw [← mul_add, hsum_full]
      linarith
    simp_rw [hmse]
    unfold totalTransmitPower
    have hswap :
        ∑ j : Fin K, v j * (Complex.normSq (u j) *
            ∑ k : Fin K, Complex.normSq (precoderInner (c j) (w' k))) =
          ∑ k : Fin K, ∑ j : Fin K,
            v j * Complex.normSq (u j) * Complex.normSq (precoderInner (c j) (w' k)) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hgram_re :
        ∀ k : Fin K,
          (star (w' k) ⬝ᵥ (wmmsePrecoderMatrix c u v lamP).mulVec (w' k)).re =
            (∑ j : Fin K, v j * Complex.normSq (u j) *
                Complex.normSq (precoderInner (c j) (w' k))) +
              lamP * ∑ i : Fin N_w, Complex.normSq (w' k i) := by
      intro k
      rw [star_vec_mulVec_wmmsePrecoderMatrix, Complex.add_re, Complex.re_sum]
      congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          mul_comm (star _) _, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, mul_assoc]
      · rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          Complex.re_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hswap]
    simp_rw [hgram_re]
    simp only [Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm, mul_comm]
    ring
  rw [hlag_expand wStar, hlag_expand w, add_le_add_iff_left]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  set M := wmmsePrecoderMatrix c u v lamP
  set b : Fin N_w → ℂ := ((v k : ℂ) * star (u k)) • star (c k)
  have hMb : M.mulVec (wStar k) = b := wmmsePrecoderMatrix_mulVec_update c u hv hlam k
  have hinner_b :
      ∀ x : Fin N_w → ℂ, (star x ⬝ᵥ b).re = v k * (u k * precoderInner (c k) x).re := by
    intro x
    dsimp only [b, precoderInner]
    simp only [dotProduct, Pi.smul_apply, Pi.star_apply, smul_eq_mul, Finset.mul_sum,
      Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hterm_eq :
        star (x i) * ((v k : ℂ) * star (u k) * star (c k i)) =
          (v k : ℂ) * star (u k * (c k i * x i)) := by
      simp only [star_mul]
      ring
    rw [hterm_eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.star_def, Complex.conj_re]
  have hquad_id :
      (star (w k - wStar k) ⬝ᵥ M.mulVec (w k - wStar k)).re =
        ((star (w k) ⬝ᵥ M.mulVec (w k)).re - 2 * (star (w k) ⬝ᵥ b).re) -
          ((star (wStar k) ⬝ᵥ M.mulVec (wStar k)).re - 2 * (star (wStar k) ⬝ᵥ b).re) := by
    have hsym :
        (star (wStar k) ⬝ᵥ M.mulVec (w k)).re = (star (w k) ⬝ᵥ M.mulVec (wStar k)).re := by
      have h1 :
          star (star (wStar k) ⬝ᵥ M.mulVec (w k)) = star (w k) ⬝ᵥ M.mulVec (wStar k) := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul, star_star,
          Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        have hH : star (M j i) = M i j := congrFun (congrFun hpd.isHermitian i) j
        rw [hH]
        ring
      have hconj := congrArg Complex.re h1
      simpa only [Complex.star_def, Complex.conj_re] using hconj
    have hexp :
        star (w k - wStar k) ⬝ᵥ M.mulVec (w k - wStar k) =
          (star (w k) ⬝ᵥ M.mulVec (w k) - star (wStar k) ⬝ᵥ M.mulVec (w k)) -
            (star (w k) ⬝ᵥ M.mulVec (wStar k) - star (wStar k) ⬝ᵥ M.mulVec (wStar k)) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Pi.sub_apply, star_sub,
        sub_mul, mul_sub, Finset.sum_sub_distrib]
    rw [hexp, Complex.sub_re, Complex.sub_re, Complex.sub_re, hsym, hMb]
    ring
  have hnonneg : 0 ≤ (star (w k - wStar k) ⬝ᵥ M.mulVec (w k - wStar k)).re := by
    by_cases hdiff : w k - wStar k = 0
    · simp [hdiff]
    · exact (Complex.pos_iff.mp ((Matrix.posDef_iff_dotProduct_mulVec.mp hpd).2 hdiff)).1.le
  rw [← hinner_b (wStar k), ← hinner_b (w k)]
  linarith

/-- Full WMMSE block coordinate descent sweep $(u^{(t-1)}, v^{(t-1)}, \mathbf{w}^{(t-1)})
\mapsto (u^{(t)}, v^{(t)}, \mathbf{w}^{(t)})$ with complementary slackness
$\lambda_p (\sum_k \|\mathbf{w}_k^{(t)}\|_2^2 - P_{\max}) = 0$ is monotonically non-decreasing
in the WMMSE objective. -/
theorem wmmse_bcd_step_monotone {K N_w : ℕ} (c : Fin K → Fin N_w → ℂ)
    {σSq : Fin K → ℝ} (hσ : ∀ k, 0 < σSq k)
    (wPrev : Fin K → Fin N_w → ℂ) (uPrev : Fin K → ℂ) {vPrev : Fin K → ℝ}
    (hvPrev : ∀ k, 0 < vPrev k)
    {lamP Pmax : ℝ} (hlam : 0 < lamP)
    (hpowPrev : totalTransmitPower wPrev ≤ Pmax)
    (hcs : lamP * (totalTransmitPower
      (wmmsePrecoderUpdate c
        (fun k ↦ mmseReceiverUpdate (c k) wPrev (σSq k) k)
        (fun k ↦ (userMSE (c k) wPrev (σSq k) k
          (mmseReceiverUpdate (c k) wPrev (σSq k) k) * Real.log 2)⁻¹)
        lamP) - Pmax) = 0) :
    let uNew : Fin K → ℂ := fun k ↦ mmseReceiverUpdate (c k) wPrev (σSq k) k
    let vNew : Fin K → ℝ :=
      fun k ↦ (userMSE (c k) wPrev (σSq k) k (uNew k) * Real.log 2)⁻¹
    let wNew : Fin K → Fin N_w → ℂ := wmmsePrecoderUpdate c uNew vNew lamP
    wmmseObjective c wPrev σSq uPrev vPrev ≤ wmmseObjective c wNew σSq uNew vNew := by
  intro uNew vNew wNew
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hvNew : ∀ k, 0 < vNew k :=
    fun k ↦ inv_pos.mpr (mul_pos (userMSE_pos c wPrev hσ k (uNew k)) hlog2)
  have hstep1 :
      wmmseObjective c wPrev σSq uPrev vPrev ≤
        achievableSumRate c wPrev σSq - (K : ℝ) * (Real.logb 2 (Real.log 2) + (Real.log 2)⁻¹) :=
    wmmseObjective_le_achievableSumRate c wPrev hσ uPrev hvPrev
  have hstep2 :
      achievableSumRate c wPrev σSq - (K : ℝ) * (Real.logb 2 (Real.log 2) + (Real.log 2)⁻¹) =
        wmmseObjective c wPrev σSq uNew vNew :=
    (wmmseObjective_eq_achievableSumRate_at_opt c wPrev hσ).symm
  have hlag := wmmsePrecoderUpdate_lagrangian_le c uNew (fun k ↦ (hvNew k).le) σSq hlam wPrev
  have hpowNew : totalTransmitPower wNew = Pmax := by
    have h0 : totalTransmitPower wNew - Pmax = 0 :=
      (mul_eq_zero.mp hcs).resolve_left hlam.ne'
    linarith
  have hmse_le :
      (∑ j : Fin K, vNew j * userMSE (c j) wNew (σSq j) j (uNew j)) ≤
        ∑ j : Fin K, vNew j * userMSE (c j) wPrev (σSq j) j (uNew j) := by
    have hlam_pow : lamP * totalTransmitPower wPrev ≤ lamP * totalTransmitPower wNew := by
      rw [hpowNew]
      exact mul_le_mul_of_nonneg_left hpowPrev hlam.le
    linarith
  have hstep3 :
      wmmseObjective c wPrev σSq uNew vNew ≤ wmmseObjective c wNew σSq uNew vNew := by
    unfold wmmseObjective
    simp only [Finset.sum_sub_distrib]
    linarith
  linarith

/-! ### Elitism Monotonicity of GA / Alternating Optimization and Joint Witness -/

/-- Elitism in the genetic algorithm stage: if generation $g + 1$ retains the best individual of
generation $g$, the maximum population fitness is non-decreasing. -/
theorem elitist_ga_monotone {α : Type*} (F : α → ℝ) (pop : ℕ → Finset α)
    (hne : ∀ g, (pop g).Nonempty)
    (helit : ∀ g, ∃ x ∈ pop (g + 1), ∀ y ∈ pop g, F y ≤ F x) :
    Monotone (fun g ↦ (pop g).sup' (hne g) F) := by
  refine monotone_nat_of_le_succ fun g ↦ ?_
  rcases helit g with ⟨x, hx, hbest⟩
  rw [Finset.sup'_le_iff]
  intro y hy
  exact le_trans (hbest y hy) (Finset.le_sup' F hx)

/-- Outer alternating optimization monotonicity: if each outer iteration updates the digital
precoders without decreasing the sum-rate and selects a PASS configuration at least as good as the
current configuration, the achieved sum-rate sequence is non-decreasing. -/
theorem ao_outer_monotone {Cfg Prec : Type*} (R : Cfg → Prec → ℝ)
    (cfg : ℕ → Cfg) (prec : ℕ → Prec)
    (hwmmse : ∀ t, R (cfg t) (prec t) ≤ R (cfg t) (prec (t + 1)))
    (hga : ∀ t, R (cfg t) (prec (t + 1)) ≤ R (cfg (t + 1)) (prec (t + 1))) :
    Monotone (fun t ↦ R (cfg t) (prec t)) := by
  refine monotone_nat_of_le_succ fun t ↦ ?_
  exact le_trans (hwmmse t) (hga t)

/-- Intended-domain joint non-vacuity witness: a concrete $K = 2$ user, $N_w = 2$ waveguide,
$N_a = 2$ antenna-per-waveguide amplitude-tunable PASS deployment with positive wavelength,
transfer length, noise variance, power budget, and strictly positive achievable downlink
sum-rate. -/
theorem joint_system_nonvacuity_witness :
    ∃ (lam₀ L₀ αg βg Pmax : ℝ) (σSq : Fin 2 → ℝ)
      (z : Fin 2 × Fin 2 → ℝ) (Δβ : Fin 2 → Fin 2 → ℝ)
      (w : Fin 2 → Fin 2 → ℂ),
      0 < lam₀ ∧ 0 < L₀ ∧ 0 ≤ αg ∧ 0 < βg ∧ 0 < Pmax ∧
      (∀ k, 0 < σSq k) ∧
      (∀ i l, Δβ i l ∈ feasiblePhaseMismatchSet L₀) ∧
      totalTransmitPower w ≤ Pmax ∧
      0 < achievableSumRate
        (fun k ↦ effectiveChannel
          (losChannelVec lam₀
            (if k = 0 then !₂[0, 0, 1] else !₂[2, 0, 1])
            (fun idx ↦ !₂[(idx.1 : ℝ), 10, (idx.2 : ℝ) + 1]))
          (waveguideMatrix αg βg z)
          (radiationMatrix L₀ Δβ))
        w σSq := by
  refine ⟨1, 1, 0, 1, 1, fun _ ↦ 1, fun idx ↦ (idx.2 : ℝ) + 1,
    fun _ l ↦ if l = 0 then 0 else Real.pi * Real.sqrt 3,
    fun k i ↦ if k = i then 1 / 2 else 0,
    zero_lt_one, zero_lt_one, le_rfl, zero_lt_one, zero_lt_one,
    fun _ ↦ zero_lt_one, ?_, ?_, ?_⟩
  · intro _ l
    rw [mem_feasiblePhaseMismatchSet_iff zero_lt_one]
    fin_cases l
    · simp [Real.pi_pos.le]
    · simp [Real.pi_pos.le]
  · simp [totalTransmitPower, Fin.sum_univ_two]
    norm_num
  · set uPos : Fin 2 → EuclideanSpace ℝ (Fin 3) :=
      fun k ↦ if k = (0 : Fin 2) then !₂[0, 0, 1] else !₂[2, 0, 1]
    set pPos : Fin 2 × Fin 2 → EuclideanSpace ℝ (Fin 3) :=
      fun idx ↦ !₂[(idx.1 : ℝ), 10, (idx.2 : ℝ) + 1]
    set G := waveguideMatrix (N_w := 2) (N_a := 2) 0 1 (fun idx ↦ (idx.2 : ℝ) + 1)
    set A := radiationMatrix (N_w := 2) (N_a := 2) 1
      (fun _ (l : Fin 2) ↦ if l = 0 then 0 else Real.pi * Real.sqrt 3)
    set c : Fin 2 → Fin 2 → ℂ := fun k ↦ effectiveChannel (losChannelVec 1 (uPos k) pPos) G A
    set w : Fin 2 → Fin 2 → ℂ := fun k i ↦ if k = i then (1 / 2 : ℂ) else 0
    have hc1 :
        cascadedCoeff 1
          (fun l : Fin 2 ↦ if l = 0 then 0 else Real.pi * Real.sqrt 3) 1 = 0 := by
      rw [← Complex.normSq_eq_zero, normSq_cascadedCoeff]
      have harg1 : (if (1 : Fin 2) = 0 then 0 else Real.pi * Real.sqrt 3) =
          Real.pi * Real.sqrt 3 / 1 := by
        simp
      rw [harg1, powerTransfer_deactivated (one_ne_zero : (1 : ℝ) ≠ 0), zero_mul]
    have hc0 :
        cascadedCoeff 1
          (fun l : Fin 2 ↦ if l = 0 then 0 else Real.pi * Real.sqrt 3) 0 ≠ 0 := by
      intro h0
      have hsq :
          Complex.normSq (cascadedCoeff 1
            (fun l : Fin 2 ↦ if l = 0 then 0 else Real.pi * Real.sqrt 3) 0) = 0 := by
        simp [h0]
      rw [normSq_cascadedCoeff] at hsq
      have harg0 : (if (0 : Fin 2) = 0 then 0 else Real.pi * Real.sqrt 3) = 0 := rfl
      have hfilt : (Finset.univ.filter fun i : Fin 2 ↦ i < 0) = ∅ := by
        ext i
        simp
      rw [harg0, powerTransfer_zero 1, hfilt, Finset.prod_empty, mul_one] at hsq
      exact one_ne_zero hsq
    have hg0 : waveguideProp 0 1 ((0 : Fin 2).val + 1 : ℝ) ≠ 0 := by
      intro h0
      have hsq : Complex.normSq (waveguideProp 0 1 ((0 : Fin 2).val + 1 : ℝ)) = 0 := by
        rw [h0, map_zero]
      rw [normSq_waveguideProp] at hsq
      exact Real.exp_ne_zero _ hsq
    have hckk : ∀ k : Fin 2, c k k ≠ 0 := by
      intro k
      dsimp only [c, G, A]
      rw [effectiveChannel_eq]
      simp only [Fin.sum_univ_two, hc1, mul_zero, add_zero]
      fin_cases k
      · have hh0 : losChannelVec 1 (uPos 0) pPos (0, 0) ≠ 0 := by
          unfold losChannelVec
          refine mul_ne_zero ?_ (Complex.exp_ne_zero _)
          rw [Complex.ofReal_ne_zero]
          have hd : 0 < dist (uPos 0) (pPos (0, 0)) := by
            rw [dist_pos]
            intro h
            have h1 : uPos 0 1 = pPos (0, 0) 1 := congrFun (congrArg WithLp.ofLp h) 1
            dsimp only [uPos, pPos] at h1
            norm_num at h1
          have hden : 0 < 4 * Real.pi * dist (uPos 0) (pPos (0, 0)) :=
            mul_pos (mul_pos (by norm_num) Real.pi_pos) hd
          exact ne_of_gt (one_div_pos.mpr hden)
        exact mul_ne_zero (mul_ne_zero (star_ne_zero.mpr hh0) hg0) hc0
      · have hh1 : losChannelVec 1 (uPos 1) pPos (1, 0) ≠ 0 := by
          unfold losChannelVec
          refine mul_ne_zero ?_ (Complex.exp_ne_zero _)
          rw [Complex.ofReal_ne_zero]
          have hd : 0 < dist (uPos 1) (pPos (1, 0)) := by
            rw [dist_pos]
            intro h
            have h1 : uPos 1 1 = pPos (1, 0) 1 := congrFun (congrArg WithLp.ofLp h) 1
            dsimp only [uPos, pPos] at h1
            norm_num at h1
          have hden : 0 < 4 * Real.pi * dist (uPos 1) (pPos (1, 0)) :=
            mul_pos (mul_pos (by norm_num) Real.pi_pos) hd
          exact ne_of_gt (one_div_pos.mpr hden)
        exact mul_ne_zero (mul_ne_zero (star_ne_zero.mpr hh1) hg0) hc0
    unfold achievableSumRate userSINR
    rw [Fin.sum_univ_two]
    have hterm_pos :
        ∀ k : Fin 2,
          0 < Real.logb 2 (1 +
            Complex.normSq (precoderInner (c k) (w k)) /
              ((∑ j ∈ Finset.univ.erase k, Complex.normSq (precoderInner (c k) (w j))) + 1)) := by
      intro k
      refine Real.logb_pos (by norm_num) ?_
      rw [lt_add_iff_pos_right]
      refine div_pos (Complex.normSq_pos.mpr ?_) ?_
      · unfold precoderInner
        rw [Fin.sum_univ_two]
        fin_cases k
        · simp only [w, Fin.zero_eta, Fin.isValue, ↓reduceIte, zero_ne_one, mul_zero, add_zero]
          exact mul_ne_zero (hckk 0) (by norm_num)
        · simp only [w, Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte, mul_zero, zero_add]
          exact mul_ne_zero (hckk 1) (by norm_num)
      · have hnn : 0 ≤ ∑ j ∈ Finset.univ.erase k, Complex.normSq (precoderInner (c k) (w j)) :=
          Finset.sum_nonneg fun j _ ↦ Complex.normSq_nonneg _
        linarith
    exact add_pos (hterm_pos 0) (hterm_pos 1)

/-! ### Source Discrepancy Counterexamples (Equations (21), (22), (24a), and (24b)) -/

/-- Counterexample to omitting the effective channel $\mathbf{h}_k^{\mathsf{H}} \mathbf{G}
\mathbf{A}$ in the SINR interference denominator: it gives $4/5$ instead of the true SINR $4/17$
when $c_0 = (2)$, $w_0 = (1)$, $w_1 = (2)$, and $\sigma_0^2 = 1$. -/
theorem erratum_sinr_missing_channel_factor :
    let c : Fin 2 → Fin 1 → ℂ := fun _ _ ↦ 2
    let w : Fin 2 → Fin 1 → ℂ := fun k _ ↦ if k = 0 then 1 else 2
    let σSq : Fin 2 → ℝ := fun _ ↦ 1
    userSINR c w σSq 0 = 4 / 17 ∧
      Complex.normSq (precoderInner (c 0) (w 0)) /
        ((∑ j ∈ Finset.univ.erase (0 : Fin 2), ∑ i : Fin 1, Complex.normSq (w j i)) + σSq 0) =
      4 / 5 := by
  intro c w σSq
  have herase : (Finset.univ.erase (0 : Fin 2)) = {1} := by
    ext j
    fin_cases j <;> simp
  constructor
  · unfold userSINR precoderInner
    rw [herase]
    simp [c, w, σSq]
    norm_num
  · unfold precoderInner
    rw [herase]
    simp [c, w, σSq]
    norm_num

/-- Counterexample to the unconjugated MMSE receiver update: when $c_0 = (i)$, $w_0 = (1)$, and
$\sigma_0^2 = 1$, the unconjugated formula $u = i/2$ yields MSE $5/2$, strictly worse than the
conjugated MMSE receiver $u^\star = -i/2$ which achieves MSE $1/2$. -/
theorem erratum_mmse_receiver_unconjugated :
    let c : Fin 1 → Fin 1 → ℂ := fun _ _ ↦ Complex.I
    let w : Fin 1 → Fin 1 → ℂ := fun _ _ ↦ 1
    let σSq : Fin 1 → ℝ := fun _ ↦ 1
    let uPaper : ℂ :=
      precoderInner (c 0) (w 0) /
        (((∑ j : Fin 1, Complex.normSq (precoderInner (c 0) (w j))) + σSq 0 : ℝ) : ℂ)
    userMSE (c 0) w (σSq 0) 0 (mmseReceiverUpdate (c 0) w (σSq 0) 0) = 1 / 2 ∧
      userMSE (c 0) w (σSq 0) 0 uPaper = 5 / 2 := by
  intro c w σSq uPaper
  constructor
  · rw [userMSE_mmseReceiverUpdate_eq c w (fun _ ↦ zero_lt_one) 0]
    unfold userSINR precoderInner
    simp [c, w]
    norm_num
  · unfold userMSE uPaper precoderInner
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      Finset.erase_singleton, Finset.sum_empty, add_zero, c, w, σSq, mul_one,
      Complex.normSq_I, one_add_one_eq_two, Complex.ofReal_ofNat]
    have h1 : (1 : ℂ) - Complex.I / 2 * Complex.I = (3 / 2 : ℂ) := by
      calc
        (1 : ℂ) - Complex.I / 2 * Complex.I = 1 - (Complex.I * Complex.I) / 2 := by ring
        _ = 1 - (-1) / 2 := by rw [Complex.I_mul_I]
        _ = (3 / 2 : ℂ) := by norm_num
    rw [h1]
    norm_num [Complex.normSq_apply]

/-- Counterexample to the unscaled base-2 WMMSE weight update: for $e = 1$, the weight
$v_{\text{paper}} = e^{-1} = 1$ yields $\log_2(1) - 1 = -1$, which is strictly suboptimal compared
to $v^\star = (e \ln 2)^{-1} = (\ln 2)^{-1}$. -/
theorem erratum_wmmse_weight_missing_log2 :
    Real.logb 2 1 - 1 * (1 : ℝ) <
      Real.logb 2 (Real.log 2)⁻¹ - (Real.log 2)⁻¹ * (1 : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt1 : Real.log 2 < 1 := by
    linarith [Real.log_lt_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num) (by norm_num)]
  have hstrict : Real.log (Real.log 2) < Real.log 2 - 1 :=
    Real.log_lt_sub_one_of_pos hlog2_pos hlog2_lt1.ne
  have hmul : ((Real.log 2)⁻¹ - 1) * Real.log 2 = 1 - Real.log 2 := by
    field_simp [hlog2_pos.ne']
  rw [Real.logb_one, zero_sub, Real.logb, Real.log_inv, mul_one, mul_one,
    lt_sub_iff_add_lt, neg_add_eq_sub, lt_div_iff₀ hlog2_pos]
  linarith

end Papers.arxiv_2605_26714
