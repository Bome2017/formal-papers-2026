module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingze Ding, Zijian Zhou, Bingli Jiao, Rui
   Zhang, "Two-Timescale Antenna Positioning for Pinching-Antenna System Based on Statistical
   Channel Information", arXiv:2610.30670 (v1), https://arxiv.org/abs/2610.30670, DOI:
   https://doi.org/10.1109/TCOMM.2026.3745140. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_30670.MultiUserGradient
public import Papers.arxiv_2610_30670.MultiUserPGA

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Genuine PASS `Robj` Boundary Armijo Counterexample to Eq. (54)

Constructs a non-degenerate `2 × 2` LoS-consistent PASS configuration (`2 ≤ L_{k,n}`, valid
geometry and channel parameters, positive-definite Gram matrix `Z(x)`) at a non-stationary
boundary point of `smallFeasibleBox g x₀` where the original Eq. (54) Armijo condition
`armijoAscentCond` fails for every step size `ϖ > 0`, while the repaired boundary condition
`repairedArmijoAscentCond` terminates and achieves strict ascent on `Robj` under standard Lean
axioms.

## Source correspondence

Corresponds to `PASS_two_timescale.tex` (`arXiv:2610.30670v1`),
Section IV-B-2, Eq. (54) (`\label{condition}`), and Algorithm 2 (`\label{alg2}`), lines 13--16.

## Formalization notes

Documents and proves `exists_Robj_boundary_armijo_counterexample`, showing that Eq. (54)'s
unconstrained `ξ ϖ ‖∇_x R(x)‖₂²` lower bound cannot hold at non-stationary box boundary points
where an outward gradient component is clamped by projection `P`.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_30670

open Real Complex Matrix
open scoped ComplexOrder InnerProductSpace

private def ceGeom : PassGeometry 2 2 :=
  ⟨100, 100, 12, ![0, 9], ![1, 1], ![WithLp.toLp 2 ![20, 0, 0], WithLp.toLp 2 ![20, 9, 0]]⟩

private theorem ceGeom_isValid : ceGeom.IsValid := by
  rw [PassGeometry.isValid_def, ceGeom]
  exact ⟨by norm_num, by norm_num, fun n ↦ by fin_cases n <;> norm_num,
    fun n ↦ by fin_cases n <;> norm_num, fun k ↦ by fin_cases k <;> simp <;> norm_num⟩

private def ceParams : ChannelParams 2 2 :=
  ⟨1, 2, 1, 2, ![1, 1], fun _ _ ↦ 1 / 3, fun _ _ ↦ 2⟩

private theorem ceParams_isValid : ceParams.IsValid := by
  rw [ChannelParams.isValid_def, ceParams]
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    fun n ↦ by fin_cases n <;> norm_num, fun _ _ ↦ by norm_num, fun _ _ ↦ by norm_num⟩

private lemma ceParams_numPaths (k n : Fin 2) : ceParams.numPaths k n = 2 := rfl

private def ceI0 (k n : Fin 2) : Fin (ceParams.numPaths k n) :=
  ⟨0, by rw [ceParams_numPaths]; decide⟩

private def ceI1 (k n : Fin 2) : Fin (ceParams.numPaths k n) :=
  ⟨1, by rw [ceParams_numPaths]; decide⟩

private lemma ce_sum_paths {α : Type*} [AddCommMonoid α] (k n : Fin 2)
    (f : Fin (ceParams.numPaths k n) → α) :
    ∑ l : Fin (ceParams.numPaths k n), f l = f (ceI0 k n) + f (ceI1 k n) := by
  let e : Fin 2 ≃ Fin (ceParams.numPaths k n) :=
    { toFun := Fin.cast (ceParams_numPaths k n).symm
      invFun := Fin.cast (ceParams_numPaths k n)
      left_inv := fun _ ↦ Fin.ext rfl
      right_inv := fun _ ↦ Fin.ext rfl }
  rw [← Equiv.sum_comp e f, Fin.sum_univ_two]; rfl

private def ceX₀ : Fin 2 → ℝ := ![20, 20]

private lemma ce_distToUser (k n : Fin 2) :
    distToUser ceGeom ceX₀ k n = if k = n then 12 else 15 :=
  (sq_eq_sq₀ (distToUser_nonneg _ _ _ _) (by split_ifs <;> norm_num)).mp (by
    rw [distToUser_sq]; fin_cases k <;> fin_cases n <;> simp [ceGeom, ceX₀] <;> norm_num)

private lemma ce_losAoD (k n : Fin 2) : losAoD ceGeom ceX₀ k n = Real.pi / 2 := by
  rw [losAoD_def, show ceGeom.userPos k 0 - ceX₀ n = 0 from by
    fin_cases k <;> fin_cases n <;> simp [ceGeom, ceX₀], zero_div, Real.arccos_zero]

private lemma ce_losPathResp (k n : Fin 2) :
    losPathResp ceGeom ceParams ceX₀ k n =
      ((if k = n then (1 / 24 : ℝ) else 1 / 30 : ℝ) : ℂ) := by
  rw [losPathResp_def, ce_distToUser, show ceParams.wavelength = 1 from rfl,
    show ceParams.refGain = 1 from rfl, show ceParams.pathLossExp = 2 from rfl,
    show ceParams.ricianFactor k n = 1 / 3 from rfl]
  split_ifs
  · rw [show Complex.I * ((2 * Real.pi / 1 * 12 : ℝ) : ℂ) =
        ((12 : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) from by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I, mul_one,
      show 1 * (12 : ℝ) ^ (-(2 : ℝ)) * (1 / 3) / (1 / 3 + 1) = (1 / 24) ^ 2 from by
        norm_num [Real.rpow_neg], Real.sqrt_sq (by norm_num)]
  · rw [show Complex.I * ((2 * Real.pi / 1 * 15 : ℝ) : ℂ) =
        ((15 : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) from by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I, mul_one,
      show 1 * (15 : ℝ) ^ (-(2 : ℝ)) * (1 / 3) / (1 / 3 + 1) = (1 / 30) ^ 2 from by
        norm_num [Real.rpow_neg], Real.sqrt_sq (by norm_num)]

private def ceRealization : PathRealization 2 2 ceParams.numPaths where
  pathResp k n l :=
    if l.val = 0 then losPathResp ceGeom ceParams ceX₀ k n
    else if k = 0 ∧ n = 0 then -Complex.I
    else if k = 1 ∧ n = 1 then 10 * Complex.I
    else -losPathResp ceGeom ceParams ceX₀ k n
  aod k n l :=
    if l.val = 0 then losAoD ceGeom ceX₀ k n
    else if k = n then 0 else losAoD ceGeom ceX₀ k n

private lemma ce_pathResp00_0 : ceRealization.pathResp 0 0 (ceI0 0 0) = ((1 / 24 : ℝ) : ℂ) := by
  simp only [ceRealization, ceI0, ↓reduceIte, ce_losPathResp]

private lemma ce_pathResp00_1 : ceRealization.pathResp 0 0 (ceI1 0 0) = -Complex.I := by
  simp only [ceRealization, ceI1, Nat.one_ne_zero, ↓reduceIte, true_and]

private lemma ce_pathResp11_0 : ceRealization.pathResp 1 1 (ceI0 1 1) = ((1 / 24 : ℝ) : ℂ) := by
  simp only [ceRealization, ceI0, ↓reduceIte, ce_losPathResp]

private lemma ce_pathResp11_1 : ceRealization.pathResp 1 1 (ceI1 1 1) = 10 * Complex.I := by
  dsimp only [ceRealization, ceI1]
  simp only [Nat.one_ne_zero, ↓reduceIte,
    show ((1 : Fin 2) = 0) ↔ False from by decide, and_self]

private theorem ce_isLoSConsistent :
    IsLoSConsistent ceGeom ceParams ceX₀ ceRealization := by
  rw [isLoSConsistent_iff]
  refine ⟨fun k n hl ↦ ⟨by simp [ceRealization], by simp [ceRealization]⟩,
    fun k n l ↦ ?_⟩
  have hlt : l.val < 2 := Nat.lt_of_lt_of_eq l.isLt (ceParams_numPaths k n)
  rcases (show l.val = 0 ∨ l.val = 1 by omega) with h0 | h1
  · simp only [ceRealization, h0, ↓reduceIte, ce_losAoD, Set.mem_Icc]
    exact ⟨by linarith only [Real.pi_pos], by linarith only [Real.pi_pos]⟩
  · simp only [ceRealization, h1, Nat.one_ne_zero, ↓reduceIte, ce_losAoD, Set.mem_Icc]
    split_ifs
    · exact ⟨le_rfl, Real.pi_pos.le⟩
    · exact ⟨by linarith only [Real.pi_pos], by linarith only [Real.pi_pos]⟩

private lemma ce_hx₀ (n : Fin 2) : ceX₀ n ∈ largeRegion ceGeom n := by
  rw [mem_largeRegion_iff, ceGeom]; fin_cases n <;> norm_num [ceX₀]

private lemma ce_waveguideWavelength : ceParams.waveguideWavelength = 1 / 2 := by
  rw [ChannelParams.waveguideWavelength_def]; norm_num [ceParams]

private lemma ce_waveguideResp_norm (n : Fin 2) (t : ℝ) :
    ‖waveguideResp ceParams n t‖ = 1 := by
  rw [norm_waveguideResp, show ceParams.powerScale n = 1 from by fin_cases n <;> rfl]
  norm_num

private lemma ce_waveguideResp_half (n : Fin 2) :
    waveguideResp ceParams n (20 + 1 / 2) = 1 := by
  rw [waveguideResp_def, ce_waveguideWavelength,
    show ceParams.powerScale n = 1 from by fin_cases n <;> rfl,
    show Complex.I * ((2 * Real.pi / (1 / 2) * (20 + 1 / 2) : ℝ) : ℂ) =
      ((41 : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) from by push_cast; ring,
    Complex.exp_int_mul_two_pi_mul_I, Complex.ofReal_one, one_mul]

private lemma ce_channelMatrix_off_diag (y : Fin 2 → ℝ) {k n : Fin 2} (hne : k ≠ n) :
    userChannel ceParams ceRealization ceX₀ y k n = 0 := by
  rw [userChannel_apply]; convert mul_zero _; rw [ce_sum_paths k n]
  have hpv : phaseVec ceParams ceRealization ceX₀ k n (y n) (ceI1 k n) =
      phaseVec ceParams ceRealization ceX₀ k n (y n) (ceI0 k n) := by
    rw [phaseVec_apply, phaseVec_apply]; simp [ceRealization, ceI0, ceI1, hne]
  have hpr : ceRealization.pathResp k n (ceI1 k n) = -ceRealization.pathResp k n (ceI0 k n) := by
    simp only [ceRealization, ceI0, ceI1, ↓reduceIte, Nat.one_ne_zero]
    split_ifs with h00 h11
    · exact absurd (h00.1.trans h00.2.symm) hne
    · exact absurd (h11.1.trans h11.2.symm) hne
    · rfl
  rw [hpv, hpr, star_neg, neg_mul, add_neg_cancel]

private lemma ce_channelMatrix_diag (y : Fin 2 → ℝ) :
    channelMatrix ceParams ceRealization ceX₀ y =
      Matrix.diagonal (fun n ↦ userChannel ceParams ceRealization ceX₀ y n n) := by
  ext m k; rw [channelMatrix_apply, Matrix.diagonal_apply]
  split_ifs with h
  · subst h; rfl
  · exact ce_channelMatrix_off_diag y (Ne.symm h)

private lemma ce_h0_at_20 :
    userChannel ceParams ceRealization ceX₀ ![20, 20] 0 0 = ((1 / 24 : ℝ) : ℂ) + Complex.I := by
  rw [userChannel_apply, waveguideResp_def, ce_waveguideWavelength,
    show ceParams.powerScale 0 = 1 from rfl,
    show (![20, 20] : Fin 2 → ℝ) 0 = 20 from rfl,
    show Complex.I * ((2 * Real.pi / (1 / 2) * 20 : ℝ) : ℂ) =
      ((40 : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) from by push_cast; ring,
    Complex.exp_int_mul_two_pi_mul_I, Complex.ofReal_one, one_mul, one_mul, ce_sum_paths 0 0]
  have h0 : phaseVec ceParams ceRealization ceX₀ 0 0 20 (ceI0 0 0) = 1 := by
    rw [phaseVec_apply]; simp [ceX₀]
  have h1 : phaseVec ceParams ceRealization ceX₀ 0 0 20 (ceI1 0 0) = 1 := by
    rw [phaseVec_apply]; simp [ceX₀]
  rw [h0, h1, ce_pathResp00_0, ce_pathResp00_1]
  simp only [star_neg, Complex.star_def, Complex.conj_ofReal, Complex.conj_I, neg_neg, mul_one]

private lemma ce_h0_at_half (t : ℝ) :
    userChannel ceParams ceRealization ceX₀ ![20 + 1 / 2, t] 0 0 =
      ((1 / 24 : ℝ) : ℂ) - Complex.I := by
  rw [userChannel_apply, show (![20 + 1 / 2, t] : Fin 2 → ℝ) 0 = 20 + 1 / 2 from rfl,
    ce_waveguideResp_half, one_mul, ce_sum_paths 0 0]
  have h0 : phaseVec ceParams ceRealization ceX₀ 0 0 (20 + 1 / 2) (ceI0 0 0) = 1 := by
    rw [phaseVec_apply]; simp [ceRealization, ceI0, ce_losAoD]
  have h1 : phaseVec ceParams ceRealization ceX₀ 0 0 (20 + 1 / 2) (ceI1 0 0) = -1 := by
    rw [phaseVec_apply]
    simp only [ceRealization, ceI1, Nat.one_ne_zero, ↓reduceIte, ceX₀, Matrix.cons_val_zero,
      show ceParams.wavelength = 1 from rfl, Real.cos_zero, mul_one]
    rw [show Complex.I * ((2 * Real.pi / 1 * (20 + 1 / 2 - 20) : ℝ) : ℂ) =
      (Real.pi : ℂ) * Complex.I from by push_cast; ring, Complex.exp_pi_mul_I]
  rw [h0, h1, ce_pathResp00_0, ce_pathResp00_1]
  simp only [star_neg, Complex.star_def, Complex.conj_ofReal, Complex.conj_I, neg_neg, mul_one,
    mul_neg]
  push_cast; ring

private lemma ce_h0_normSq_at_half (t : ℝ) :
    ‖userChannel ceParams ceRealization ceX₀ ![20 + 1 / 2, t] 0 0‖ ^ 2 = 577 / 576 := by
  rw [ce_h0_at_half, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; norm_num

private lemma ce_h0_normSq_at_20 :
    ‖userChannel ceParams ceRealization ceX₀ ![20, 20] 0 0‖ ^ 2 = 577 / 576 := by
  rw [ce_h0_at_20, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; norm_num

private lemma ce_h1_normSq (s t : ℝ) :
    ‖userChannel ceParams ceRealization ceX₀ ![s, t] 1 1‖ ^ 2 =
      100 + 1 / 576 + (5 / 6) * Real.sin (2 * Real.pi * (t - 20)) := by
  rw [userChannel_apply, norm_mul, mul_pow, ce_waveguideResp_norm, one_pow, one_mul,
    show (![s, t] : Fin 2 → ℝ) 1 = t from rfl, ce_sum_paths 1 1]
  have h0 : phaseVec ceParams ceRealization ceX₀ 1 1 t (ceI0 1 1) = 1 := by
    rw [phaseVec_apply]; simp [ceRealization, ceI0, ce_losAoD]
  have h1 : phaseVec ceParams ceRealization ceX₀ 1 1 t (ceI1 1 1) =
      Complex.exp (Complex.I * ((2 * Real.pi * (t - 20) : ℝ) : ℂ)) := by
    rw [phaseVec_apply]
    simp only [ceRealization, ceI1, Nat.one_ne_zero, ↓reduceIte, Real.cos_zero, ceX₀,
      Matrix.cons_val_one, show ceParams.wavelength = 1 from rfl]
    congr 1; push_cast; ring
  rw [h0, h1, ce_pathResp11_0, ce_pathResp11_1]
  simp only [Complex.star_def, Complex.conj_ofReal, mul_one, map_mul, Complex.conj_ofNat,
    Complex.conj_I]
  rw [mul_comm Complex.I _, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  set cs : ℝ := Real.cos (2 * Real.pi * (t - 20))
  set sn : ℝ := Real.sin (2 * Real.pi * (t - 20))
  have hre : (((1 / 24 : ℝ) : ℂ) + (10 * -Complex.I) *
      ((cs : ℂ) + (sn : ℂ) * Complex.I)).re = 1 / 24 + 10 * sn := by
    simp [Complex.mul_re, Complex.I_re, Complex.I_im]
  have him : (((1 / 24 : ℝ) : ℂ) + (10 * -Complex.I) *
      ((cs : ℂ) + (sn : ℂ) * Complex.I)).im = -(10 * cs) := by
    simp [Complex.mul_im, Complex.I_re, Complex.I_im]
  rw [hre, him]
  have hsc := Real.sin_sq_add_cos_sq (2 * Real.pi * (t - 20))
  change sn ^ 2 + cs ^ 2 = 1 at hsc
  nlinarith only [hsc]

private lemma ce_h1_normSq_ge (s t : ℝ) :
    99 ≤ ‖userChannel ceParams ceRealization ceX₀ ![s, t] 1 1‖ ^ 2 := by
  rw [ce_h1_normSq]; linarith only [Real.neg_one_le_sin (2 * Real.pi * (t - 20))]

private lemma ce_zfGram_diag (y : Fin 2 → ℝ) :
    zfGram (channelMatrix ceParams ceRealization ceX₀ y) =
      Matrix.diagonal (fun n ↦
        ((‖userChannel ceParams ceRealization ceX₀ y n n‖ ^ 2 : ℝ) : ℂ)) := by
  rw [zfGram_def, ce_channelMatrix_diag y, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal]
  congr 1; ext n
  rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma ce_zfGram_posDef (y : Fin 2 → ℝ)
    (h0 : 0 < ‖userChannel ceParams ceRealization ceX₀ y 0 0‖ ^ 2) :
    (zfGram (channelMatrix ceParams ceRealization ceX₀ y)).PosDef := by
  rw [ce_zfGram_diag y]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun n ↦ by simp)) fun z hz ↦ ?_
  have h1 : 0 < ‖userChannel ceParams ceRealization ceX₀ y 1 1‖ ^ 2 := by
    have := ce_h1_normSq_ge (y 0) (y 1)
    rw [show (![y 0, y 1] : Fin 2 → ℝ) = y from by ext i; fin_cases i <;> rfl] at this
    linarith only [this]
  have hpos_r : 0 < ‖userChannel ceParams ceRealization ceX₀ y 0 0‖ ^ 2 * ‖z 0‖ ^ 2 +
      ‖userChannel ceParams ceRealization ceX₀ y 1 1‖ ^ 2 * ‖z 1‖ ^ 2 := by
    by_contra hle
    have h0' : z 0 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by
      by_contra hnz
      have hp : 0 < ‖z 0‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hnz)
      have h00 := mul_pos h0 hp
      have h11 := mul_nonneg h1.le (sq_nonneg ‖z 1‖)
      linarith only [not_lt.mp hle, h00, h11]))
    have h1' : z 1 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by
      by_contra hnz
      have hp : 0 < ‖z 1‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hnz)
      have h11 := mul_pos h1 hp
      have h00 := mul_nonneg h0.le (sq_nonneg ‖z 0‖)
      linarith only [not_lt.mp hle, h00, h11]))
    exact hz (funext fun i ↦ by fin_cases i <;> assumption)
  have hquad : star z ⬝ᵥ (Matrix.diagonal
      (fun n ↦ ((‖userChannel ceParams ceRealization ceX₀ y n n‖ ^ 2 : ℝ) : ℂ)) *ᵥ z) =
      ((‖userChannel ceParams ceRealization ceX₀ y 0 0‖ ^ 2 * ‖z 0‖ ^ 2 +
        ‖userChannel ceParams ceRealization ceX₀ y 1 1‖ ^ 2 * ‖z 1‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two, Pi.star_apply,
      Complex.ofReal_add, Complex.ofReal_mul]
    congr 1 <;>
      · rw [mul_left_comm, Complex.star_def, mul_comm ((starRingEnd ℂ) _), Complex.mul_conj,
          Complex.normSq_eq_norm_sq]
  rw [hquad, RCLike.pos_iff]
  simp only [RCLike.re_to_complex, RCLike.im_to_complex, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨hpos_r, trivial⟩

private lemma ce_Robj_at_half (t : ℝ) :
    Robj ceParams ceRealization ceX₀ 1 1 ![20 + 1 / 2, t] =
      Real.logb 2 (1 + ((576 / 577 : ℝ) +
        (100 + 1 / 576 + (5 / 6) * Real.sin (2 * Real.pi * (t - 20)))⁻¹)⁻¹) := by
  have hy0 : ‖userChannel ceParams ceRealization ceX₀ ![20 + 1 / 2, t] 0 0‖ ^ 2 = 577 / 576 :=
    ce_h0_normSq_at_half t
  have hy1 : ‖userChannel ceParams ceRealization ceX₀ ![20 + 1 / 2, t] 1 1‖ ^ 2 =
      100 + 1 / 576 + (5 / 6) * Real.sin (2 * Real.pi * (t - 20)) := ce_h1_normSq _ t
  have hinv : (zfGram (channelMatrix ceParams ceRealization ceX₀ ![20 + 1 / 2, t]))⁻¹ =
      Matrix.diagonal (fun n ↦
        (((‖userChannel ceParams ceRealization ceX₀ ![20 + 1 / 2, t] n n‖ ^ 2)⁻¹ : ℝ) : ℂ)) := by
    rw [ce_zfGram_diag]
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal]
    ext i j; rw [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with h
    · subst h; rw [← Complex.ofReal_mul, mul_inv_cancel₀, Complex.ofReal_one]
      fin_cases i
      · change ‖userChannel ceParams ceRealization ceX₀ ![20 + 1 / 2, t] 0 0‖ ^ 2 ≠ 0
        rw [hy0]; norm_num
      · change ‖userChannel ceParams ceRealization ceX₀ ![20 + 1 / 2, t] 1 1‖ ^ 2 ≠ 0
        have := ce_h1_normSq_ge (20 + 1 / 2) t; linarith only [this]
    · rfl
  rw [Robj_def, zfRate_def, hinv, Matrix.trace_diagonal, Fin.sum_univ_two,
    ← Complex.ofReal_add, Complex.ofReal_re, hy0, hy1]
  norm_num [one_div]

private lemma ce_partial_one (t : ℝ) :
    let G₁ := 100 + 1 / 576 + (5 / 6) * Real.sin (2 * Real.pi * (t - 20))
    let S := (576 / 577 : ℝ) + G₁⁻¹
    zfRatePartial ceParams 1 1 ceRealization ceX₀ ![20 + 1 / 2, t] 1 =
      (1 / (S * (S + 1) * Real.log 2)) * (G₁ ^ 2)⁻¹ *
        ((5 * Real.pi / 3) * Real.cos (2 * Real.pi * (t - 20))) := by
  intro G₁ S
  have hPos : (zfGram (channelMatrix ceParams ceRealization ceX₀ ![20 + 1 / 2, t])).PosDef :=
    ce_zfGram_posDef ![20 + 1 / 2, t] (by rw [ce_h0_normSq_at_half]; norm_num)
  have hd1 := hasDerivAt_zfRate_coord ceParams ceRealization ceX₀ ![20 + 1 / 2, t]
    one_pos one_pos 1 hPos
  have hfn_eq : (fun s ↦ zfRate 1 1 (channelMatrix ceParams ceRealization ceX₀
      (Function.update ![20 + 1 / 2, t] 1 s))) =
      fun s ↦ Real.logb 2 (1 + ((576 / 577 : ℝ) +
        (100 + 1 / 576 + (5 / 6) * Real.sin (2 * Real.pi * (s - 20)))⁻¹)⁻¹) := by
    funext s
    rw [show Function.update ![20 + 1 / 2, t] 1 s = ![20 + 1 / 2, s] from by
      ext i; fin_cases i <;> rfl, ← Robj_def, ce_Robj_at_half]
  rw [hfn_eq] at hd1
  let g₁ : ℝ → ℝ := fun s ↦ 100 + 1 / 576 + (5 / 6) * Real.sin (2 * Real.pi * (s - 20))
  have hg₁_pos : ∀ s, 99 ≤ g₁ s := fun s ↦ by
    dsimp [g₁]; linarith only [Real.neg_one_le_sin (2 * Real.pi * (s - 20))]
  have hg₁_deriv : HasDerivAt g₁ ((5 * Real.pi / 3) * Real.cos (2 * Real.pi * (t - 20))) t := by
    have hlin : HasDerivAt (fun s ↦ 2 * Real.pi * (s - 20)) (2 * Real.pi) t := by
      simpa using ((hasDerivAt_id t).sub_const 20).const_mul (2 * Real.pi)
    refine (((Real.hasDerivAt_sin _).comp t hlin).const_mul (5 / 6)).const_add
      (100 + 1 / 576) |>.congr_deriv ?_
    ring
  have hS_deriv : HasDerivAt (fun s ↦ (576 / 577 : ℝ) + (g₁ s)⁻¹)
      (-(g₁ t ^ 2)⁻¹ * ((5 * Real.pi / 3) * Real.cos (2 * Real.pi * (t - 20)))) t := by
    refine ((hg₁_deriv.fun_inv (by linarith only [hg₁_pos t])).const_add
      (576 / 577)).congr_deriv ?_
    ring
  have hS_pos : 0 < S := by
    change 0 < (576 / 577 : ℝ) + (g₁ t)⁻¹; have := hg₁_pos t; positivity
  have hlog_deriv : HasDerivAt (fun s ↦ Real.logb 2 (1 + ((576 / 577 : ℝ) + (g₁ s)⁻¹)⁻¹))
      ((1 / (S * (S + 1) * Real.log 2)) * (G₁ ^ 2)⁻¹ *
        ((5 * Real.pi / 3) * Real.cos (2 * Real.pi * (t - 20)))) t := by
    have hinvS := hS_deriv.fun_inv hS_pos.ne'
    have hadd := hinvS.const_add (1 : ℝ)
    have hlog := hadd.log (by positivity : (1 + S⁻¹) ≠ 0)
    refine (hlog.div_const (Real.log 2)).congr_deriv ?_
    have hSg : (576 / 577 : ℝ) + (g₁ t)⁻¹ = S := rfl
    have hgG : g₁ t = G₁ := rfl
    rw [hSg, hgG]
    have hSne : S ≠ 0 := hS_pos.ne'
    have hS1ne : S + 1 ≠ 0 := by linarith only [hS_pos]
    have hgne : G₁ ≠ 0 := by change g₁ t ≠ 0; linarith only [hg₁_pos t]
    field_simp [hSne, hS1ne, hgne, (Real.log_pos one_lt_two).ne']
  exact hd1.unique hlog_deriv

private lemma ce_dChannelMatrix0 :
    dChannelMatrix ceParams ceRealization ceX₀ ![20 + 1 / 2, 20] 0 0 0 =
      ((6 * Real.pi : ℝ) : ℂ) + Complex.I * ((Real.pi / 6 : ℝ) : ℂ) := by
  rw [dChannelMatrix_apply_same, show (![20 + 1 / 2, 20] : Fin 2 → ℝ) 0 = 20 + 1 / 2 from rfl,
    ce_sum_paths 0 0]
  have hwg := ce_waveguideResp_half 0
  have hp0 : phaseVec ceParams ceRealization ceX₀ 0 0 (20 + 1 / 2) (ceI0 0 0) = 1 := by
    rw [phaseVec_apply]; simp [ceRealization, ceI0, ce_losAoD]
  have hp1 : phaseVec ceParams ceRealization ceX₀ 0 0 (20 + 1 / 2) (ceI1 0 0) = -1 := by
    rw [phaseVec_apply]
    simp only [ceRealization, ceI1, Nat.one_ne_zero, ↓reduceIte, ceX₀, Matrix.cons_val_zero,
      show ceParams.wavelength = 1 from rfl, Real.cos_zero, mul_one]
    rw [show Complex.I * ((2 * Real.pi / 1 * (20 + 1 / 2 - 20) : ℝ) : ℂ) =
      (Real.pi : ℂ) * Complex.I from by push_cast; ring, Complex.exp_pi_mul_I]
  rw [dPhaseResp_def, dPhaseResp_def, ce_waveguideWavelength, hwg, hp0, hp1,
    ce_pathResp00_0, ce_pathResp00_1]
  simp only [ceRealization, ceI0, ceI1, ↓reduceIte, ce_losAoD, Real.cos_pi_div_two,
    Nat.one_ne_zero, Real.cos_zero, star_neg, Complex.star_def, Complex.conj_ofReal,
    Complex.conj_I, neg_neg, show ceParams.wavelength = 1 from rfl]
  norm_num; ring_nf; rw [Complex.I_sq]; ring

private lemma ce_zfGram_inv_at_half_20 :
    (zfGram (channelMatrix ceParams ceRealization ceX₀ ![20 + 1 / 2, 20]))⁻¹ =
      Matrix.diagonal (fun n : Fin 2 ↦
        if n = 0 then ((576 / 577 : ℝ) : ℂ) else ((576 / 57601 : ℝ) : ℂ)) := by
  rw [ce_zfGram_diag]
  refine Matrix.inv_eq_right_inv ?_; rw [Matrix.diagonal_mul_diagonal]
  ext i j; rw [Matrix.diagonal_apply, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> simp only [Fin.isValue, ↓reduceIte]
  · change ((‖userChannel ceParams ceRealization ceX₀ ![20 + 1 / 2, 20] 0 0‖ ^ 2 : ℝ) : ℂ) *
      ((576 / 577 : ℝ) : ℂ) = 1
    rw [ce_h0_normSq_at_half]; norm_num
  · rfl
  · rfl
  · change ((‖userChannel ceParams ceRealization ceX₀ ![20 + 1 / 2, 20] 1 1‖ ^ 2 : ℝ) : ℂ) *
      ((576 / 57601 : ℝ) : ℂ) = 1
    rw [ce_h1_normSq]; simp [Real.sin_zero]; norm_num

private lemma ce_dZfGram0_trace :
    let x : Fin 2 → ℝ := ![20 + 1 / 2, 20]
    let Z := zfGram (channelMatrix ceParams ceRealization ceX₀ x)
    (Z⁻¹ * dZfGram ceParams ceRealization ceX₀ x 0 * Z⁻¹).trace.re =
      (576 / 577 : ℝ) ^ 2 * (Real.pi / 6) := by
  intro x Z
  have hinv : Z⁻¹ = Matrix.diagonal (fun n : Fin 2 ↦
      if n = 0 then ((576 / 577 : ℝ) : ℂ) else ((576 / 57601 : ℝ) : ℂ)) :=
    ce_zfGram_inv_at_half_20
  have hdZ00 : dZfGram ceParams ceRealization ceX₀ x 0 0 0 = ((Real.pi / 6 : ℝ) : ℂ) := by
    rw [dZfGram_def, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.sum_univ_two]
    have hd1 : dChannelMatrix ceParams ceRealization ceX₀ x 0 1 0 = 0 :=
      dChannelMatrix_apply_of_ne ceParams ceRealization ceX₀ x (by decide) 0
    have hc1 : channelMatrix ceParams ceRealization ceX₀ x 1 0 = 0 := by
      rw [channelMatrix_apply]; exact ce_channelMatrix_off_diag _ (by decide)
    have hd0 : dChannelMatrix ceParams ceRealization ceX₀ x 0 0 0 =
        ((6 * Real.pi : ℝ) : ℂ) + Complex.I * ((Real.pi / 6 : ℝ) : ℂ) := ce_dChannelMatrix0
    have hc0 : channelMatrix ceParams ceRealization ceX₀ x 0 0 =
        ((1 / 24 : ℝ) : ℂ) - Complex.I := by
      rw [channelMatrix_apply]; exact ce_h0_at_half 20
    simp only [Matrix.conjTranspose_apply, hd1, hc1, hd0, hc0, star_zero, mul_zero,
      add_zero, star_sub, star_add, star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring_nf; rw [Complex.I_sq]; ring
  have hdZ11 : dZfGram ceParams ceRealization ceX₀ x 0 1 1 = 0 := by
    rw [dZfGram_def, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.sum_univ_two]
    have hd01 : dChannelMatrix ceParams ceRealization ceX₀ x 0 0 1 = 0 := by
      rw [dChannelMatrix_apply_same, ce_sum_paths 1 0]
      have haod : ceRealization.aod 1 0 (ceI1 1 0) = ceRealization.aod 1 0 (ceI0 1 0) := by
        simp [ceRealization, ceI0, ceI1]
      have hdp : dPhaseResp ceParams ceRealization ceX₀ 1 0 (x 0) (ceI1 1 0) =
          dPhaseResp ceParams ceRealization ceX₀ 1 0 (x 0) (ceI0 1 0) := by
        rw [dPhaseResp_def, dPhaseResp_def, phaseVec_apply, phaseVec_apply, haod]
      have hpr : ceRealization.pathResp 1 0 (ceI1 1 0) =
          -ceRealization.pathResp 1 0 (ceI0 1 0) := by
        simp [ceRealization, ceI0, ceI1]
      rw [hdp, hpr, star_neg, neg_mul, add_neg_cancel]
    have hd11 : dChannelMatrix ceParams ceRealization ceX₀ x 0 1 1 = 0 :=
      dChannelMatrix_apply_of_ne ceParams ceRealization ceX₀ x (by decide) 1
    simp only [Matrix.conjTranspose_apply, hd01, hd11, star_zero, zero_mul, mul_zero, add_zero]
  rw [hinv, Matrix.trace, Fin.sum_univ_two]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two,
    Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one, zero_mul, mul_zero, add_zero, zero_add,
    hdZ00, hdZ11]
  rw [show ((576 / 577 : ℝ) : ℂ) * ((Real.pi / 6 : ℝ) : ℂ) * ((576 / 577 : ℝ) : ℂ) =
      (((576 / 577 : ℝ) ^ 2 * (Real.pi / 6) : ℝ) : ℂ) from by push_cast; ring,
    Complex.ofReal_re]

private lemma real_log_two_bounds : (1 / 2 : ℝ) < Real.log 2 ∧ Real.log 2 < 1 := by
  have h1 : Real.log 2 < 1 := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log zero_lt_two (by linarith only [Real.exp_one_gt_d9])
  have h2 : (1 / 2 : ℝ) < Real.log 2 := by
    have hlt : Real.exp 1 < (4 : ℝ) := by linarith only [Real.exp_one_lt_d9]
    have hlog := Real.log_lt_log (Real.exp_pos 1) hlt
    rw [Real.log_exp, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow] at hlog
    norm_num at hlog
    linarith only [hlog]
  exact ⟨h2, h1⟩

/-- **Genuine PASS `Robj` boundary counterexample to Eq. (54) (`armijoAscentCond`)**:
on a non-degenerate `2 × 2` LoS-consistent PASS configuration with `2 ≤ L_{k,n}` and valid
geometry/parameters, at the non-stationary feasible boundary point `x = ![20 + 1/2, 20]` with
`ξ = 1/10`, `armijoAscentCond` (Eq. 54) fails for every `ϖ > 0`, while `repairedArmijoAscentCond`
terminates and achieves strict objective ascent. -/
theorem exists_Robj_boundary_armijo_counterexample :
    ∃ (g : PassGeometry 2 2) (p : ChannelParams 2 2) (r : PathRealization 2 2 p.numPaths)
      (x₀ : Fin 2 → ℝ) (x : EuclideanSpace ℝ (Fin 2)) (P σsq ϖ₀ δ ξ : ℝ),
      g.IsValid ∧ p.IsValid ∧ (∀ k n, 2 ≤ p.numPaths k n) ∧ IsLoSConsistent g p x₀ r ∧
      (∀ n, x₀ n ∈ largeRegion g n) ∧ x ∈ smallFeasibleBox g x₀ ∧
      0 < P ∧ 0 < σsq ∧ 0 < ϖ₀ ∧ 0 < δ ∧ δ < 1 ∧ 0 < ξ ∧ ξ < 1 ∧
      (zfGram (channelMatrix p r x₀ x.ofLp)).PosDef ∧
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ Robj p r x₀ P σsq y.ofLp)
        (innerSL ℝ (zfRateGrad p P σsq r x₀ x)) x ∧
      Optimization.projectedGradient (smallFeasibleBox g x₀)
        (-(zfRateGrad p P σsq r x₀ x)) x ≠ 0 ∧
      (∀ ϖ : ℝ, 0 < ϖ →
        ¬ armijoAscentCond g x₀ (fun y ↦ Robj p r x₀ P σsq y.ofLp)
          x (zfRateGrad p P σsq r x₀ x) ξ ϖ) ∧
      ∃ m : ℕ,
        repairedArmijoAscentCond g x₀ (fun y ↦ Robj p r x₀ P σsq y.ofLp)
          x (zfRateGrad p P σsq r x₀ x) ξ (ϖ₀ * δ ^ m) ∧
        Robj p r x₀ P σsq x.ofLp <
          Robj p r x₀ P σsq
            (pgAscentStep g x₀ x (zfRateGrad p P σsq r x₀ x) (ϖ₀ * δ ^ m)).ofLp := by
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![20 + 1 / 2, 20]
  have hx_eq : x.ofLp = ![20 + 1 / 2, 20] := rfl
  have hx_box : x ∈ smallFeasibleBox ceGeom ceX₀ := by
    rw [mem_smallFeasibleBox_iff]; intro n
    fin_cases n <;> simp [x, mem_smallRegion_iff, ceGeom, ceX₀]; norm_num
  have hPos : (zfGram (channelMatrix ceParams ceRealization ceX₀ x.ofLp)).PosDef := by
    rw [hx_eq]; exact ce_zfGram_posDef _ (by rw [ce_h0_normSq_at_half]; norm_num)
  have hgrad := hasFDerivAt_zfRate_euclidean ceParams ceRealization ceX₀ one_pos one_pos hPos
  let grad := zfRateGrad ceParams 1 1 ceRealization ceX₀ x
  have hZ_tr :
      ((zfGram (channelMatrix ceParams ceRealization ceX₀ x.ofLp))⁻¹).trace.re =
        (576 / 577 : ℝ) + 576 / 57601 := by
    rw [hx_eq, ce_zfGram_inv_at_half_20, Matrix.trace_diagonal, Fin.sum_univ_two]
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero, Complex.add_re, Complex.ofReal_re]
  set S₀ : ℝ := (576 / 577 : ℝ) + 576 / 57601
  have hgrad0_eq : grad 0 =
      1 / (S₀ * (S₀ * 1 + 1) * Real.log 2) * ((576 / 577 : ℝ) ^ 2 * (Real.pi / 6)) := by
    dsimp only [grad]; rw [zfRateGrad_apply, zfRatePartial_def]; dsimp only
    rw [hZ_tr, hx_eq, ce_dZfGram0_trace]
  have hS₀_lo : 1 ≤ S₀ := by norm_num [S₀]
  have hS₀_hi : S₀ ≤ 2 := by norm_num [S₀]
  obtain ⟨hlog_lo, hlog_hi⟩ := real_log_two_bounds
  have hgrad0_pos : 0 < grad 0 := by
    rw [hgrad0_eq]; have := Real.pi_pos; have := Real.log_pos one_lt_two; positivity
  have hgrad0_lb : 1 / 48 < grad 0 := by
    rw [hgrad0_eq]
    have hden_pos : 0 < S₀ * (S₀ * 1 + 1) * Real.log 2 := by positivity
    have hS_prod : S₀ * (S₀ * 1 + 1) ≤ 6 := by nlinarith only [hS₀_lo, hS₀_hi]
    have hden_le : S₀ * (S₀ * 1 + 1) * Real.log 2 ≤ 6 := by
      nlinarith only [hS_prod, hlog_lo, hlog_hi]
    have hinv_ge : (1 / 6 : ℝ) ≤ 1 / (S₀ * (S₀ * 1 + 1) * Real.log 2) :=
      one_div_le_one_div_of_le hden_pos hden_le
    have hfac_gt : (1 / 8 : ℝ) < (576 / 577 : ℝ) ^ 2 * (Real.pi / 6) := by
      nlinarith only [Real.pi_gt_three]
    nlinarith only [hinv_ge, hfac_gt]
  have hgrad1_eq : grad 1 =
      (1 / (S₀ * (S₀ + 1) * Real.log 2)) * ((57601 / 576 : ℝ) ^ 2)⁻¹ * (5 * Real.pi / 3) := by
    dsimp only [grad]; rw [zfRateGrad_apply, hx_eq]
    have h := ce_partial_one 20
    dsimp only at h
    simp only [sub_self, mul_zero, Real.sin_zero, Real.cos_zero, add_zero, mul_one] at h
    rw [show (100 + 1 / 576 : ℝ) = 57601 / 576 by norm_num,
      show (576 / 577 : ℝ) + (57601 / 576)⁻¹ = S₀ by norm_num [S₀]] at h
    exact h
  have hgrad1_pos : 0 < grad 1 := by
    rw [hgrad1_eq]; have := Real.pi_pos; have := Real.log_pos one_lt_two; positivity
  have hgrad1_ub : grad 1 ≤ 1 / 1500 := by
    rw [hgrad1_eq]
    have hS_prod : 2 ≤ S₀ * (S₀ + 1) := by nlinarith only [hS₀_lo]
    have hden_ge : 1 ≤ S₀ * (S₀ + 1) * Real.log 2 := by nlinarith only [hS_prod, hlog_lo]
    have hinv_le : 1 / (S₀ * (S₀ + 1) * Real.log 2) ≤ 1 := by
      simpa using one_div_le_one_div_of_le (by norm_num) hden_ge
    have hg_le : ((57601 / 576 : ℝ) ^ 2)⁻¹ ≤ 1 / 10000 := by norm_num
    have hpi_le : 5 * Real.pi / 3 ≤ 20 / 3 := by linarith only [Real.pi_lt_four]
    have hfac_nn : 0 ≤ (1 / (S₀ * (S₀ + 1) * Real.log 2)) * ((57601 / 576 : ℝ) ^ 2)⁻¹ := by
      positivity
    nlinarith only [hinv_le, hg_le, hpi_le, hfac_nn]
  have hstat : Optimization.projectedGradient (smallFeasibleBox ceGeom ceX₀) (-grad) x ≠ 0 := by
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![20 + 1 / 2, 20 + 1 / 4]
    have hy : y ∈ smallFeasibleBox ceGeom ceX₀ := by
      rw [mem_smallFeasibleBox_iff]; intro n
      fin_cases n <;> simp [y, mem_smallRegion_iff, ceGeom, ceX₀] <;> norm_num
    have hinner : 0 < ⟪grad, y - x⟫_ℝ := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [Fin.isValue, PiLp.sub_apply, RCLike.inner_apply, conj_trivial, x, y,
        Matrix.cons_val_zero, Matrix.cons_val_one, sub_self, zero_mul, add_sub_cancel_left,
        zero_add]
      linarith only [hgrad1_pos]
    intro h0
    have hle : ∀ z ∈ smallFeasibleBox ceGeom ceX₀, ⟪grad, z - x⟫_ℝ ≤ 0 :=
      ((smallFeasibleBox_criticality_tfae hx_box grad).out 2 4).mpr h0
    exact absurd (hle y hy) (not_le_of_gt hinner)
  have hf_deriv : ∀ s : ℝ,
      HasDerivAt (fun t : ℝ ↦ Robj ceParams ceRealization ceX₀ 1 1 ![20 + 1 / 2, t])
        (zfRatePartial ceParams 1 1 ceRealization ceX₀ ![20 + 1 / 2, s] 1) s := fun s ↦ by
    have hPos_s : (zfGram (channelMatrix ceParams ceRealization ceX₀ ![20 + 1 / 2, s])).PosDef :=
      ce_zfGram_posDef _ (by rw [ce_h0_normSq_at_half]; norm_num)
    have hd := hasDerivAt_zfRate_coord ceParams ceRealization ceX₀ ![20 + 1 / 2, s]
      one_pos one_pos 1 hPos_s
    rwa [show (fun t ↦ zfRate 1 1 (channelMatrix ceParams ceRealization ceX₀
          (Function.update ![20 + 1 / 2, s] 1 t))) =
        fun t ↦ Robj ceParams ceRealization ceX₀ 1 1 ![20 + 1 / 2, t] from funext fun t ↦ by
      rw [Robj_def]; congr 2; ext i; fin_cases i <;> rfl] at hd
  have hf_ub : ∀ s : ℝ,
      zfRatePartial ceParams 1 1 ceRealization ceX₀ ![20 + 1 / 2, s] 1 ≤ 1 / 700 := fun s ↦ by
    rw [ce_partial_one s]
    set G₁ : ℝ := 100 + 1 / 576 + 5 / 6 * Real.sin (2 * Real.pi * (s - 20))
    set S : ℝ := 576 / 577 + G₁⁻¹
    have hG₁_ge : 99 ≤ G₁ := by
      dsimp [G₁]; linarith only [Real.neg_one_le_sin (2 * Real.pi * (s - 20))]
    have hGinv : 0 ≤ G₁⁻¹ := by positivity
    have hS_ge : 576 / 577 ≤ S := by dsimp [S]; linarith only [hGinv]
    have hS_prod : 1 ≤ S * (S + 1) := by nlinarith only [hS_ge]
    have hden_ge : 1 / 2 ≤ S * (S + 1) * Real.log 2 := by nlinarith only [hS_prod, hlog_lo]
    have hinv_le : 1 / (S * (S + 1) * Real.log 2) ≤ 2 := by
      have := one_div_le_one_div_of_le (by norm_num) hden_ge; linarith only [this]
    have hGsq_le : (G₁ ^ 2)⁻¹ ≤ 1 / 9801 := by
      have h99 : (9801 : ℝ) ≤ G₁ ^ 2 := by nlinarith only [hG₁_ge]
      simpa [one_div] using inv_anti₀ (by norm_num) h99
    have hcos_le : 5 * Real.pi / 3 * Real.cos (2 * Real.pi * (s - 20)) ≤ 20 / 3 := by
      have h1 : 5 * Real.pi / 3 ≤ 20 / 3 := by linarith only [Real.pi_lt_four]
      have h2 := Real.cos_le_one (2 * Real.pi * (s - 20))
      have h3 : 0 ≤ 5 * Real.pi / 3 := by positivity
      nlinarith only [h1, h2, h3]
    have hprod_le : 1 / (S * (S + 1) * Real.log 2) * (G₁ ^ 2)⁻¹ ≤ 2 * (1 / 9801) :=
      mul_le_mul hinv_le hGsq_le (by positivity) (by norm_num)
    have hden_pos : 0 ≤ 1 / (S * (S + 1) * Real.log 2) * (G₁ ^ 2)⁻¹ := by positivity
    have hmul_le1 : 1 / (S * (S + 1) * Real.log 2) * (G₁ ^ 2)⁻¹ *
        (5 * Real.pi / 3 * Real.cos (2 * Real.pi * (s - 20))) ≤
        1 / (S * (S + 1) * Real.log 2) * (G₁ ^ 2)⁻¹ * (20 / 3) :=
      mul_le_mul_of_nonneg_left hcos_le hden_pos
    have hmul_le2 : 1 / (S * (S + 1) * Real.log 2) * (G₁ ^ 2)⁻¹ * (20 / 3) ≤
        2 * (1 / 9801) * (20 / 3) :=
      mul_le_mul_of_nonneg_right hprod_le (by norm_num)
    linarith only [hmul_le1, hmul_le2]
  refine ⟨ceGeom, ceParams, ceRealization, ceX₀, x, 1, 1, 1, 1 / 2, 1 / 10,
    ceGeom_isValid, ceParams_isValid, fun k n ↦ by rw [ceParams_numPaths], ce_isLoSConsistent,
    ce_hx₀, hx_box, one_pos, one_pos, one_pos, by norm_num, by norm_num, by norm_num, by norm_num,
    hPos, hgrad, hstat, ?_, ?_⟩
  · intro ϖ hϖ hcond
    rw [armijoAscentCond_iff] at hcond
    set step := pgAscentStep ceGeom ceX₀ x grad ϖ
    have hstep0 : step 0 = 20 + 1 / 2 := by
      dsimp only [step]; rw [pgAscentStep_def, boxProj_apply]
      have hx0 : x 0 = 20 + 1 / 2 := rfl
      have hce0 : ceX₀ 0 = 20 := rfl
      have hD0 : ceGeom.smallLength 0 = 1 := rfl
      rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hx0, hce0, hD0]
      have hpos_m : 0 < ϖ * grad 0 := mul_pos hϖ hgrad0_pos
      rw [max_eq_left (by linarith only [hpos_m]), min_eq_right (by linarith only [hpos_m])]
    have hstep1_ge : 20 ≤ step 1 := by
      dsimp only [step]; rw [pgAscentStep_def, boxProj_apply]
      have hx1 : x 1 = 20 := rfl
      have hce1 : ceX₀ 1 = 20 := rfl
      have hD1 : ceGeom.smallLength 1 = 1 := rfl
      rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hx1, hce1, hD1]
      have hpos_m : 0 < ϖ * grad 1 := mul_pos hϖ hgrad1_pos
      exact le_min (le_max_iff.mpr (Or.inl (by linarith only [hpos_m]))) (by norm_num)
    have hstep1_le : step 1 ≤ 20 + ϖ * grad 1 := by
      dsimp only [step]; rw [pgAscentStep_def, boxProj_apply]
      have hx1 : x 1 = 20 := rfl
      have hce1 : ceX₀ 1 = 20 := rfl
      have hD1 : ceGeom.smallLength 1 = 1 := rfl
      rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hx1, hce1, hD1]
      have hpos_m : 0 < ϖ * grad 1 := mul_pos hϖ hgrad1_pos
      exact min_le_of_left_le (max_le (le_refl _) (by linarith only [hpos_m]))
    have hstep_vec : step.ofLp = ![20 + 1 / 2, step 1] := by
      ext i; fin_cases i <;> [exact hstep0; rfl]
    let f : ℝ → ℝ := fun t ↦ Robj ceParams ceRealization ceX₀ 1 1 ![20 + 1 / 2, t]
    have hf_diff : f (step 1) - f 20 ≤ ϖ / 1050000 := by
      rcases hstep1_ge.eq_or_lt with h20 | hlt20
      · rw [← h20, sub_self]; positivity
      · have hcont : ContinuousOn f (Set.Icc 20 (step 1)) := fun s _ ↦
          (hf_deriv s).continuousAt.continuousWithinAt
        obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope f _ hlt20 hcont
          (fun s _ ↦ hf_deriv s)
        have hslope : f (step 1) - f 20 =
            zfRatePartial ceParams 1 1 ceRealization ceX₀ ![20 + 1 / 2, c] 1 * (step 1 - 20) := by
          rw [hc, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt20.ne')]
        have h1 : f (step 1) - f 20 ≤ (1 / 700) * (step 1 - 20) := by
          rw [hslope]; exact mul_le_mul_of_nonneg_right (hf_ub c) (sub_nonneg.mpr hstep1_ge)
        have h2 : step 1 - 20 ≤ ϖ * (1 / 1500) := by
          nlinarith only [hstep1_le, hgrad1_ub, hϖ]
        linarith only [h1, h2]
    have hnorm_lb : ϖ / 23040 < (1 / 10) * ϖ * ‖grad‖ ^ 2 := by
      have hgn : (1 / 2304 : ℝ) < ‖grad‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
          sq_abs, sq_abs]
        have hsq0 : (1 / 48 : ℝ) ^ 2 < grad 0 ^ 2 := by nlinarith only [hgrad0_lb]
        linarith only [hsq0, sq_nonneg (grad 1)]
      nlinarith only [hgn, hϖ]
    have hlhs : Robj ceParams ceRealization ceX₀ 1 1 step.ofLp = f (step 1) :=
      congrArg (Robj ceParams ceRealization ceX₀ 1 1) hstep_vec
    have hrhs : Robj ceParams ceRealization ceX₀ 1 1 x.ofLp = f 20 :=
      congrArg (Robj ceParams ceRealization ceX₀ 1 1) hx_eq
    rw [hlhs, hrhs] at hcond
    change f 20 + 1 / 10 * ϖ * ‖grad‖ ^ 2 ≤ f (step 1) at hcond
    linarith only [hcond, hf_diff, hnorm_lb, hϖ]
  · exact exists_repairedArmijoAscent ceGeom ceX₀ _ x grad hx_box hgrad hstat one_pos (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)

end Papers.arxiv_2610_30670

end
