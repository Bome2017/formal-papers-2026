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

public import Papers.arxiv_2610_30670.MultiUserAlg2

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Joint Intended-Domain Witness for Algorithm 2

Constructs a non-degenerate `3 × 2` LoS-consistent multi-path (`L = 4`) PASS configuration at
Table I physical scales verifying simultaneously:

- `alg2SmallIterate_strict_asc`
- `alg2SmallLoop_terminates`
- `hasFDerivAt_zfRate_euclidean`
- `alg2_feasible`, `alg2_rate_and_upperBound`, and `alg2_end_to_end`

under standard Lean axioms.

## Source correspondence

Corresponds to `PASS_two_timescale.tex` (`arXiv:2610.30670v1`),
Section IV-B, Table I, and Algorithm 2 (`\label{alg2}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2610_30670

open Real Complex Matrix
open scoped ComplexOrder InnerProductSpace

private lemma sampleSearchParams_numPaths (k : Fin 2) (n : Fin 3) :
    sampleSearchParams.numPaths k n = 4 := by rw [sampleSearchParams_def]

private lemma sampleSearchParams_powerScale (n : Fin 3) :
    sampleSearchParams.powerScale n = 1 := by
  rw [sampleSearchParams_def]; fin_cases n <;> rfl

private lemma sampleSearchParams_wavelength : sampleSearchParams.wavelength = 1 / 100 := by
  rw [sampleSearchParams_def]

private lemma sampleSearchParams_refGain : sampleSearchParams.refGain = 1 / 10000 := by
  rw [sampleSearchParams_def]

private lemma sampleSearchParams_pathLossExp : sampleSearchParams.pathLossExp = 2 := by
  rw [sampleSearchParams_def]

private lemma sampleSearchParams_ricianFactor (k : Fin 2) (n : Fin 3) :
    sampleSearchParams.ricianFactor k n = 10 := by rw [sampleSearchParams_def]

private def jI0 (k : Fin 2) (n : Fin 3) : Fin (sampleSearchParams.numPaths k n) :=
  ⟨0, by rw [sampleSearchParams_numPaths]; decide⟩

private def jI1 (k : Fin 2) (n : Fin 3) : Fin (sampleSearchParams.numPaths k n) :=
  ⟨1, by rw [sampleSearchParams_numPaths]; decide⟩

private def jI2 (k : Fin 2) (n : Fin 3) : Fin (sampleSearchParams.numPaths k n) :=
  ⟨2, by rw [sampleSearchParams_numPaths]; decide⟩

private def jI3 (k : Fin 2) (n : Fin 3) : Fin (sampleSearchParams.numPaths k n) :=
  ⟨3, by rw [sampleSearchParams_numPaths]; decide⟩

private lemma sample_sum_paths {α : Type*} [AddCommMonoid α] (k : Fin 2) (n : Fin 3)
    (f : Fin (sampleSearchParams.numPaths k n) → α) :
    ∑ l : Fin (sampleSearchParams.numPaths k n), f l =
      f (jI0 k n) + f (jI1 k n) + f (jI2 k n) + f (jI3 k n) := by
  let e : Fin 4 ≃ Fin (sampleSearchParams.numPaths k n) :=
    { toFun := Fin.cast (sampleSearchParams_numPaths k n).symm
      invFun := Fin.cast (sampleSearchParams_numPaths k n)
      left_inv := fun _ ↦ Fin.ext rfl
      right_inv := fun _ ↦ Fin.ext rfl }
  rw [← Equiv.sum_comp e f, Fin.sum_univ_four]; rfl

private def jointRealization : PathRealization 3 2 sampleSearchParams.numPaths where
  pathResp k n l :=
    if l.val = 0 then losPathResp sampleSearchGeometry sampleSearchParams sampleSearchGridX₀ k n
    else if l.val = 1 then
      (if n.val = k.val then (1 : ℂ) else 0) -
        losPathResp sampleSearchGeometry sampleSearchParams sampleSearchGridX₀ k n
    else if l.val = 2 then 10 * Complex.I
    else -(10 * Complex.I)
  aod k n l :=
    if l.val = 0 then losAoD sampleSearchGeometry sampleSearchGridX₀ k n
    else if l.val = 3 then Real.pi
    else 0

private theorem jointRealization_isLoSConsistent :
    IsLoSConsistent sampleSearchGeometry sampleSearchParams sampleSearchGridX₀
      jointRealization := by
  rw [isLoSConsistent_iff]
  refine ⟨fun k n hl ↦ ⟨by simp [jointRealization], by simp [jointRealization]⟩, fun k n l ↦ ?_⟩
  have hlt : l.val < 4 := Nat.lt_of_lt_of_eq l.isLt (sampleSearchParams_numPaths k n)
  rcases (show l.val = 0 ∨ l.val = 1 ∨ l.val = 2 ∨ l.val = 3 by omega) with h0 | h1 | h2 | h3
  · simp only [jointRealization, h0, ↓reduceIte, Set.mem_Icc]
    rw [losAoD_def]; exact ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  · simp only [jointRealization, h1, Nat.one_ne_zero, ↓reduceIte, Set.mem_Icc]
    exact ⟨le_rfl, Real.pi_pos.le⟩
  · simp only [jointRealization, h2, OfNat.ofNat_ne_zero, ↓reduceIte, Set.mem_Icc]
    exact ⟨le_rfl, Real.pi_pos.le⟩
  · simp only [jointRealization, h3, OfNat.ofNat_ne_zero, ↓reduceIte, Set.mem_Icc]
    exact ⟨Real.pi_pos.le, le_rfl⟩

private lemma joint_channelMatrix_at_x0 :
    channelMatrix sampleSearchParams jointRealization sampleSearchGridX₀ sampleSearchGridX₀ =
      Matrix.of fun (n : Fin 3) (k : Fin 2) ↦
        if n.val = k.val then waveguideResp sampleSearchParams n (sampleSearchGridX₀ n) else 0 := by
  ext n k
  rw [channelMatrix_apply, userChannel_apply, Matrix.of_apply]
  have hsum : (∑ l : Fin (sampleSearchParams.numPaths k n),
      star (jointRealization.pathResp k n l) *
        phaseVec sampleSearchParams jointRealization sampleSearchGridX₀ k n
          (sampleSearchGridX₀ n) l) =
      if n.val = k.val then (1 : ℂ) else 0 := by
    have hph : ∀ l : Fin (sampleSearchParams.numPaths k n),
        phaseVec sampleSearchParams jointRealization sampleSearchGridX₀ k n
          (sampleSearchGridX₀ n) l = 1 := fun l ↦ by rw [phaseVec_apply]; simp
    simp_rw [hph, mul_one, ← star_sum, sample_sum_paths]
    simp only [jointRealization, jI0, jI1, jI2, jI3, ↓reduceIte, Nat.one_ne_zero,
      OfNat.ofNat_ne_zero]
    norm_num
  rw [hsum]; split_ifs <;> simp

private lemma joint_zfGram_at_x0 :
    zfGram (channelMatrix sampleSearchParams jointRealization sampleSearchGridX₀
      sampleSearchGridX₀) = 1 := by
  rw [zfGram_def, joint_channelMatrix_at_x0]
  ext i j; rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three]
  simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
  have hnorm (n : Fin 3) :
      (starRingEnd ℂ) (waveguideResp sampleSearchParams n (sampleSearchGridX₀ n)) *
        waveguideResp sampleSearchParams n (sampleSearchGridX₀ n) = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_waveguideResp,
      sampleSearchParams_powerScale]
    norm_num
  fin_cases i <;> fin_cases j <;> dsimp only <;> norm_num <;> [exact hnorm 0; exact hnorm 1]

private lemma joint_zfRatePartial_zero_pos :
    0 < zfRatePartial sampleSearchParams (1 / 100) (1 / 10 ^ 12) jointRealization
      sampleSearchGridX₀ sampleSearchGridX₀ 0 := by
  rw [zfRatePartial_def, joint_zfGram_at_x0]; dsimp only
  rw [inv_one, Matrix.trace_one, Fintype.card_fin]
  have htr : (((2 : ℕ) : ℂ)).re = 2 := rfl
  rw [htr, one_mul, mul_one]
  have hpos_coeff : 0 < (1 / 100 : ℝ) / (2 * (2 * (1 / 10 ^ 12) + 1 / 100) * Real.log 2) := by
    have := Real.log_pos one_lt_two; positivity
  refine mul_pos hpos_coeff ?_
  rw [dZfGram_def, Matrix.trace_add, Complex.add_re, Matrix.trace, Matrix.trace,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Matrix.diag_apply, Complex.add_re]
  have hH01 : channelMatrix sampleSearchParams jointRealization sampleSearchGridX₀
      sampleSearchGridX₀ 0 1 = 0 := by
    rw [joint_channelMatrix_at_x0, Matrix.of_apply]; simp
  have hd01 : ∀ n ≠ (0 : Fin 3), dChannelMatrix sampleSearchParams jointRealization
      sampleSearchGridX₀ sampleSearchGridX₀ 0 n 0 = 0 := fun n hn ↦
    dChannelMatrix_apply_of_ne _ _ _ _ hn 0
  have hd11 : ∀ n ≠ (0 : Fin 3), dChannelMatrix sampleSearchParams jointRealization
      sampleSearchGridX₀ sampleSearchGridX₀ 0 n 1 = 0 := fun n hn ↦
    dChannelMatrix_apply_of_ne _ _ _ _ hn 1
  have hconj : (star (dChannelMatrix sampleSearchParams jointRealization sampleSearchGridX₀
      sampleSearchGridX₀ 0 0 0) * channelMatrix sampleSearchParams jointRealization
        sampleSearchGridX₀ sampleSearchGridX₀ 0 0).re =
      (star (channelMatrix sampleSearchParams jointRealization sampleSearchGridX₀
        sampleSearchGridX₀ 0 0) * dChannelMatrix sampleSearchParams jointRealization
          sampleSearchGridX₀ sampleSearchGridX₀ 0 0 0).re := by
    simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
  have hterm_re :
      ((((dChannelMatrix sampleSearchParams jointRealization sampleSearchGridX₀
          sampleSearchGridX₀ 0)ᴴ * channelMatrix sampleSearchParams jointRealization
          sampleSearchGridX₀ sampleSearchGridX₀) 0 0).re +
        (((dChannelMatrix sampleSearchParams jointRealization sampleSearchGridX₀
          sampleSearchGridX₀ 0)ᴴ * channelMatrix sampleSearchParams jointRealization
          sampleSearchGridX₀ sampleSearchGridX₀) 1 1).re) +
      ((((channelMatrix sampleSearchParams jointRealization sampleSearchGridX₀
          sampleSearchGridX₀)ᴴ * dChannelMatrix sampleSearchParams jointRealization
          sampleSearchGridX₀ sampleSearchGridX₀ 0) 0 0).re +
        (((channelMatrix sampleSearchParams jointRealization sampleSearchGridX₀
          sampleSearchGridX₀)ᴴ * dChannelMatrix sampleSearchParams jointRealization
          sampleSearchGridX₀ sampleSearchGridX₀ 0) 1 1).re) =
      2 * (star (channelMatrix sampleSearchParams jointRealization sampleSearchGridX₀
          sampleSearchGridX₀ 0 0) *
        dChannelMatrix sampleSearchParams jointRealization sampleSearchGridX₀
          sampleSearchGridX₀ 0 0 0).re := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three, hH01,
      hd01 1 (by decide), hd01 2 (by decide), hd11 1 (by decide), hd11 2 (by decide),
      star_zero, zero_mul, mul_zero, add_zero, Complex.zero_re]
    linarith only [hconj]
  rw [hterm_re]
  have hH00 : channelMatrix sampleSearchParams jointRealization sampleSearchGridX₀
      sampleSearchGridX₀ 0 0 = waveguideResp sampleSearchParams 0 (sampleSearchGridX₀ 0) := by
    rw [joint_channelMatrix_at_x0, Matrix.of_apply]; simp
  rw [hH00, dChannelMatrix_apply_same]
  have hw_sq : star (waveguideResp sampleSearchParams 0 (sampleSearchGridX₀ 0)) *
      waveguideResp sampleSearchParams 0 (sampleSearchGridX₀ 0) = 1 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_waveguideResp,
      sampleSearchParams_powerScale]
    norm_num
  have hsum_eq : star (waveguideResp sampleSearchParams 0 (sampleSearchGridX₀ 0)) *
      ∑ l : Fin (sampleSearchParams.numPaths 0 0),
        star (jointRealization.pathResp 0 0 l) *
          dPhaseResp sampleSearchParams jointRealization sampleSearchGridX₀ 0 0
            (sampleSearchGridX₀ 0) l =
      Complex.I * ∑ l : Fin (sampleSearchParams.numPaths 0 0),
        star (jointRealization.pathResp 0 0 l) *
          ((2 * Real.pi * (Real.cos (jointRealization.aod 0 0 l) / sampleSearchParams.wavelength +
            1 / sampleSearchParams.waveguideWavelength) : ℝ) : ℂ) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [dPhaseResp_def, phaseVec_apply, sub_self]; simp only [mul_zero, zero_mul,
      Complex.ofReal_zero, Complex.exp_zero, mul_one]
    set c : ℂ := ((2 * Real.pi * (Real.cos (jointRealization.aod 0 0 l) /
      sampleSearchParams.wavelength + 1 / sampleSearchParams.waveguideWavelength) : ℝ) : ℂ)
    calc star (waveguideResp sampleSearchParams 0 (sampleSearchGridX₀ 0)) *
          (star (jointRealization.pathResp 0 0 l) *
            (Complex.I * c * waveguideResp sampleSearchParams 0 (sampleSearchGridX₀ 0)))
        = (star (waveguideResp sampleSearchParams 0 (sampleSearchGridX₀ 0)) *
            waveguideResp sampleSearchParams 0 (sampleSearchGridX₀ 0)) *
            (Complex.I * (star (jointRealization.pathResp 0 0 l) * c)) := by ring
      _ = Complex.I * (star (jointRealization.pathResp 0 0 l) * c) := by rw [hw_sq, one_mul]
  rw [hsum_eq]
  set b₀ := losPathResp sampleSearchGeometry sampleSearchParams sampleSearchGridX₀ 0 0
  have hb₀_norm : ‖b₀‖ ≤ 1 / 100 := by
    dsimp [b₀]; rw [losPathResp_def, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I,
      mul_one]
    have hd00 : distToUser sampleSearchGeometry sampleSearchGridX₀ 0 0 = 3 := by
      refine (sq_eq_sq₀ (distToUser_nonneg _ _ _ _) (by norm_num)).mp ?_
      rw [distToUser_sq, sampleSearchGeometry_def, sampleSearchGridX₀_def]; simp
    rw [hd00, sampleSearchParams_refGain, sampleSearchParams_pathLossExp,
      sampleSearchParams_ricianFactor]
    rw [Real.sqrt_le_iff]; refine ⟨by norm_num, ?_⟩
    norm_num [Real.rpow_neg]
  set cs : ℝ := Real.cos (losAoD sampleSearchGeometry sampleSearchGridX₀ 0 0)
  have hcos_sum : ∑ l : Fin (sampleSearchParams.numPaths 0 0),
      star (jointRealization.pathResp 0 0 l) *
        ((2 * Real.pi * (Real.cos (jointRealization.aod 0 0 l) / sampleSearchParams.wavelength +
          1 / sampleSearchParams.waveguideWavelength) : ℝ) : ℂ) =
      ((2 * Real.pi / sampleSearchParams.waveguideWavelength : ℝ) : ℂ) +
        ((2 * Real.pi / sampleSearchParams.wavelength : ℝ) : ℂ) *
          (1 + star b₀ * (((cs - 1 : ℝ) : ℂ)) - ((20 : ℝ) : ℂ) * Complex.I) := by
    rw [sample_sum_paths]
    dsimp only [jointRealization, jI0, jI1, jI2, jI3]
    norm_num [Real.cos_pi, Real.cos_zero]
    rw [← Complex.ofReal_cos,
      show Real.cos (losAoD sampleSearchGeometry sampleSearchGridX₀ 0 0) = cs from rfl,
      show losPathResp sampleSearchGeometry sampleSearchParams sampleSearchGridX₀ 0 0 = b₀ from
        rfl]
    ring
  rw [hcos_sum, mul_add, Complex.add_re]
  have hre0 : (Complex.I *
      ((2 * Real.pi / sampleSearchParams.waveguideWavelength : ℝ) : ℂ)).re = 0 := by
    simp [Complex.I_re, Complex.I_im]
  rw [hre0, zero_add]
  have hre1 : (Complex.I * (((2 * Real.pi / sampleSearchParams.wavelength : ℝ) : ℂ) *
      (1 + star b₀ * (((cs - 1 : ℝ) : ℂ)) - ((20 : ℝ) : ℂ) * Complex.I))).re =
      (2 * Real.pi / sampleSearchParams.wavelength) * (20 - (star b₀).im * (cs - 1)) := by
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
      zero_sub, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, add_zero, sub_zero, mul_zero]
    ring
  rw [hre1]
  have him_bd : |(star b₀).im| ≤ 1 / 100 :=
    (Complex.abs_im_le_norm (star b₀)).trans (by simpa [norm_star] using hb₀_norm)
  have hcos_bd : |cs - 1| ≤ 2 :=
    (abs_sub _ _).trans (by
      linarith only [Real.abs_cos_le_one (losAoD sampleSearchGeometry sampleSearchGridX₀ 0 0),
        abs_one (α := ℝ)])
  have hprod_lt : (star b₀).im * (cs - 1) < 1 := by
    have hmul : |(star b₀).im * (cs - 1)| ≤ (1 / 100) * 2 := by
      rw [abs_mul]; exact mul_le_mul him_bd hcos_bd (abs_nonneg _) (by norm_num)
    linarith only [hmul, le_abs_self ((star b₀).im * (cs - 1))]
  have hscale : 0 < 2 * Real.pi / sampleSearchParams.wavelength := by
    have := Real.pi_pos; rw [sampleSearchParams_wavelength]; positivity
  nlinarith only [hprod_lt, hscale]

/-- **Non-degenerate intended-domain Algorithm 2 joint witness (`N = 3, K = 2, L = 4`)**:
verifies `alg2SmallIterate_strict_asc`, `alg2SmallLoop_terminates`, `hasFDerivAt_zfRate_euclidean`,
`alg2_feasible`, `alg2_rate_and_upperBound`, and `alg2_end_to_end` on Table I physical scales. -/
theorem exists_alg2_smallIterate_joint_witness :
    ∃ (g : PassGeometry 3 2) (p : ChannelParams 3 2) (r : PathRealization 3 2 p.numPaths)
      (Qtilde : Fin 3 → ℕ) (x₀ : Fin 3 → ℝ) (P σsq ϖ₀ δ ξ ε : ℝ) (T₁ T₃ : ℕ),
      g.IsValid ∧ p.IsValid ∧ (∀ k n, 2 ≤ p.numPaths k n) ∧ IsLoSConsistent g p x₀ r ∧
      (∀ n, 2 ≤ Qtilde n) ∧ (∀ n, x₀ n ∈ largeGrid g Qtilde n) ∧
      (∀ n, x₀ n ∈ largeRegion g n) ∧
      0 < P ∧ 0 < σsq ∧ 0 < ϖ₀ ∧ 0 < δ ∧ δ < 1 ∧ 0 < ξ ∧ ξ < 1 ∧ 0 < ε ∧
      (zfGram (channelMatrix p r x₀ x₀)).PosDef ∧
      (∀ k, 0 < l1PathBound p r k) ∧
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ Robj p r x₀ P σsq y.ofLp)
        (innerSL ℝ (zfRateGrad p P σsq r x₀ (WithLp.toLp 2 x₀))) (WithLp.toLp 2 x₀) ∧
      Robj p r x₀ P σsq (alg2SmallIterate g p r x₀ P σsq ϖ₀ δ ξ 0).ofLp <
        Robj p r x₀ P σsq (alg2SmallIterate g p r x₀ P σsq ϖ₀ δ ξ 1).ofLp ∧
      (∃ T : ℕ, 1 ≤ T ∧ (alg2SmallState g p r x₀ P σsq ϖ₀ δ ξ ε T).2 = true ∧
        Robj p r x₀ P σsq (alg2SmallLoop g p r x₀ P σsq ϖ₀ δ ξ ε T).ofLp -
          Robj p r x₀ P σsq (alg2SmallLoop g p r x₀ P σsq ϖ₀ δ ξ ε (T - 1)).ofLp < ε ∧
        ∀ t ≥ T, alg2SmallLoop g p r x₀ P σsq ϖ₀ δ ξ ε t =
          alg2SmallLoop g p r x₀ P σsq ϖ₀ δ ξ ε T) ∧
      (let x₀' := alg2LargeLoop g p Qtilde ε x₀ T₁
      let res := alg2 g p r Qtilde ε x₀ P σsq ϖ₀ δ ξ T₁ T₃
      (∀ n, x₀' n ∈ largeRegion g n) ∧ statRate g p P σsq x₀ ≤ statRate g p P σsq x₀' ∧
        (∀ n, res.1 n ∈ smallRegion g x₀' n ∧ res.1 n ∈ Set.Icc 0 g.sx) ∧
        (zfGram (channelMatrix p r x₀' res.1)).PosDef ∧ frobeniusNormSq res.2 = P ∧
        (∀ k, achievableRate (channelMatrix p r x₀' res.1) res.2 σsq k =
          zfRate P σsq (channelMatrix p r x₀' res.1)) ∧
        minAchievableRate (channelMatrix p r x₀' res.1) res.2 σsq =
          zfRate P σsq (channelMatrix p r x₀' res.1) ∧
        Robj p r x₀' P σsq x₀' ≤ minAchievableRate (channelMatrix p r x₀' res.1) res.2 σsq ∧
        minAchievableRate (channelMatrix p r x₀' res.1) res.2 σsq ≤
          rateUpperBound P σsq (l1PathBound p r)) := by
  let P : ℝ := 1 / 100
  let σsq : ℝ := 1 / 10 ^ 12
  let ϖ₀ : ℝ := 1
  let δ : ℝ := 1 / 2
  let ξ : ℝ := 1 / 10
  let ε : ℝ := 1 / 10 ^ 5
  have hD : ∀ n : Fin 3, 0 ≤ sampleSearchGeometry.smallLength n := fun n ↦ by
    rw [sampleSearchGeometry_def]; fin_cases n <;> simp
  have hP : 0 < P := by norm_num [P]
  have hσ : 0 < σsq := by norm_num [σsq]
  have hϖ₀ : 0 < ϖ₀ := by norm_num [ϖ₀]
  have hδ₀ : 0 < δ := by norm_num [δ]
  have hδ₁ : δ < 1 := by norm_num [δ]
  have hξ₀ : 0 < ξ := by norm_num [ξ]
  have hξ₁ : ξ < 1 := by norm_num [ξ]
  have hε : 0 < ε := by norm_num [ε]
  have hQ2 : ∀ n : Fin 3, 2 ≤ sampleSearchQtilde3 n := fun _ ↦ by
    rw [sampleSearchQtilde3_def]; dsimp only; decide
  have hx₀_reg : ∀ n : Fin 3, sampleSearchGridX₀ n ∈ largeRegion sampleSearchGeometry n :=
    fun n ↦ largeGrid_subset_largeRegion sampleSearchGeometry_isValid sampleSearchQtilde3 (hQ2 n)
      (sampleSearchGridX₀_mem_largeGrid3 n)
  have hPos₀ : (zfGram (channelMatrix sampleSearchParams jointRealization sampleSearchGridX₀
      sampleSearchGridX₀)).PosDef := by rw [joint_zfGram_at_x0]; exact Matrix.PosDef.one
  have hB : ∀ k : Fin 2, 0 < l1PathBound sampleSearchParams jointRealization k := fun k ↦ by
    rw [l1PathBound_def, Fin.sum_univ_three]
    have h2 : 0 < |sampleSearchParams.powerScale 0| *
        ‖jointRealization.pathResp k 0 (jI2 k 0)‖ := by
      rw [sampleSearchParams_powerScale]; simp [jI2, jointRealization]
    have hsum := lt_of_lt_of_le h2 (Finset.single_le_sum (f := fun l ↦
      |sampleSearchParams.powerScale 0| * ‖jointRealization.pathResp k 0 l‖)
      (fun _ _ ↦ by positivity) (Finset.mem_univ (jI2 k 0)))
    linarith only [sq_pos_of_pos hsum,
      sq_nonneg (∑ l, |sampleSearchParams.powerScale 1| * ‖jointRealization.pathResp k 1 l‖),
      sq_nonneg (∑ l, |sampleSearchParams.powerScale 2| * ‖jointRealization.pathResp k 2 l‖)]
  let x₀Lp := WithLp.toLp 2 sampleSearchGridX₀
  let grad := zfRateGrad sampleSearchParams P σsq jointRealization sampleSearchGridX₀ x₀Lp
  have hstat : Optimization.projectedGradient (smallFeasibleBox sampleSearchGeometry
      sampleSearchGridX₀) (-grad) x₀Lp ≠ 0 := by
    let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![sampleSearchGridX₀ 0 + 1 / 2,
      sampleSearchGridX₀ 1, sampleSearchGridX₀ 2]
    have hx₀_box : x₀Lp ∈ smallFeasibleBox sampleSearchGeometry sampleSearchGridX₀ := by
      rw [mem_smallFeasibleBox_iff]; intro n
      rw [mem_smallRegion_iff]; exact ⟨by linarith [hD n], by linarith [hD n]⟩
    have hy_box : y ∈ smallFeasibleBox sampleSearchGeometry sampleSearchGridX₀ := by
      rw [mem_smallFeasibleBox_iff]; intro n
      have hy_val : y n = if n = 0 then sampleSearchGridX₀ 0 + 1 / 2
          else sampleSearchGridX₀ n := by
        fin_cases n <;> rfl
      have hlen : sampleSearchGeometry.smallLength n = 2 := by
        rw [sampleSearchGeometry_def]; fin_cases n <;> rfl
      rw [mem_smallRegion_iff, hy_val, hlen]
      split_ifs with hn
      · subst hn; constructor <;> linarith only
      · constructor <;> linarith only
    have hinner : 0 < ⟪grad, y - x₀Lp⟫_ℝ := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      have h0 : (y - x₀Lp) 0 = 1 / 2 := by simp [x₀Lp, y]
      have h1 : (y - x₀Lp) 1 = 0 := by simp [x₀Lp, y]
      have h2 : (y - x₀Lp) 2 = 0 := by simp [x₀Lp, y]
      simp only [RCLike.inner_apply, conj_trivial, h0, h1, h2, zero_mul, add_zero]
      have hg0 : 0 < grad 0 := by
        dsimp only [grad]; rw [zfRateGrad_apply]; exact joint_zfRatePartial_zero_pos
      linarith only [hg0]
    intro h0
    have hle : ∀ z ∈ smallFeasibleBox sampleSearchGeometry sampleSearchGridX₀,
        ⟪grad, z - x₀Lp⟫_ℝ ≤ 0 :=
      ((smallFeasibleBox_criticality_tfae hx₀_box grad).out 2 4).mpr h0
    exact absurd (hle y hy_box) (not_le_of_gt hinner)
  have hasc := alg2SmallIterate_strict_asc (g := sampleSearchGeometry) sampleSearchParams
    jointRealization sampleSearchGridX₀ hD hP hσ hϖ₀ hδ₀ hδ₁ hξ₀ hξ₁ (t := 0)
    (by rwa [alg2SmallIterate_zero]) (by simpa [alg2SmallIterate_zero] using hstat)
  have hterm := alg2SmallLoop_terminates (g := sampleSearchGeometry) sampleSearchParams
    jointRealization sampleSearchGridX₀ hD hP hσ hϖ₀.le hδ₀.le hξ₀.le hε hPos₀ hB
  have hPos_alg2 : (zfGram (channelMatrix sampleSearchParams jointRealization
      (alg2LargeLoop sampleSearchGeometry sampleSearchParams sampleSearchQtilde3 ε
        sampleSearchGridX₀ 0)
      (alg2 sampleSearchGeometry sampleSearchParams jointRealization sampleSearchQtilde3 ε
        sampleSearchGridX₀ P σsq ϖ₀ δ ξ 0 1).1)).PosDef := by
    rw [alg2LargeLoop_zero, alg2_def, alg2LargeLoop_zero]
    exact alg2SmallLoop_posDef sampleSearchParams jointRealization sampleSearchGridX₀ hD
      hP hσ hϖ₀.le hδ₀.le hξ₀.le ε hPos₀ 1
  have hend := alg2_end_to_end sampleSearchGeometry_isValid sampleSearchParams jointRealization
    sampleSearchQtilde3 ε sampleSearchGridX₀ hP hσ hϖ₀.le hδ₀.le hξ₀.le 0 1 hQ2
    sampleSearchGridX₀_mem_largeGrid3 sampleSearch_grid3_statGramExcept_posDef
    (by rwa [alg2LargeLoop_zero]) hB
  have hrate := alg2_rate_and_upperBound sampleSearchGeometry_isValid sampleSearchParams
    jointRealization sampleSearchQtilde3 ε sampleSearchGridX₀ hP.le hσ hϖ₀.le hδ₀.le hξ₀.le 0 1
    hPos_alg2 hB
  refine ⟨sampleSearchGeometry, sampleSearchParams, jointRealization, sampleSearchQtilde3,
    sampleSearchGridX₀, P, σsq, ϖ₀, δ, ξ, ε, 0, 1, sampleSearchGeometry_isValid,
    sampleSearchParams_isValid, fun k n ↦ by rw [sampleSearchParams_numPaths]; norm_num,
    jointRealization_isLoSConsistent, hQ2, sampleSearchGridX₀_mem_largeGrid3, hx₀_reg,
    hP, hσ, hϖ₀, hδ₀, hδ₁, hξ₀, hξ₁, hε, hPos₀, hB,
    hasFDerivAt_zfRate_euclidean sampleSearchParams jointRealization sampleSearchGridX₀ hP hσ
      hPos₀,
    hasc, hterm, ?_⟩
  rcases hend with ⟨hx₀', hsr, hx', hPos', hfn', hmin', hmono', hub'⟩
  exact ⟨hx₀', hsr, hx', hPos', hfn', hrate.1, hmin', hmono', hub'⟩

end Papers.arxiv_2610_30670

end
