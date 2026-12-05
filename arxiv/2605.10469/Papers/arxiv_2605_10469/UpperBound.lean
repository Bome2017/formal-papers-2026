module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantinos Bampouras, Adrián Llinares,
   "The norm of the backward shift on $H^4$ is $\sqrt[4]{\varphi}$", arXiv:2605.10469,
   https://arxiv.org/abs/2605.10469. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_10469.Basic
public import Papers.arxiv_2605_10469.Embeddings
public import Papers.arxiv_2605_10469.InnerFunctions
public import PaperLib.Analysis.Complex.DiskSpace.Basic
public import PaperLib.Analysis.InnerFunctionRegularity.Basic

import PaperLib.Analysis.Complex.DiskSpace.RadialDensity
import PaperLib.Analysis.Complex.DiskSpace.QuasiRadialLimit
import PaperLib.Analysis.Complex.PolydiskHardy.Basic
import PaperLib.Analysis.UnconditionalBasisRigidity.PolydiscHardyCore
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Fourier.Uniqueness

/-!
# Upper Bound for the Backward Shift on $H^4(\mathbb{D})$

Formalization of Lemma 2.1 (`eqn:CubicBound`) and its equality characterization
(`Arxiv_NormBH4.tex:121-174`), non-contractivity of `backwardShiftCLM 4`, and Theorem 2.2
(`thm:UpperBound`, `Arxiv_NormBH4.tex:176-245`).

## Main declarations

* `Papers.«arxiv-2605.10469».cubicBound`, `Papers.«arxiv-2605.10469».cubicBound_eq_iff`
* `Papers.«arxiv-2605.10469».one_lt_norm_backwardShiftCLM_four`
* `Papers.«arxiv-2605.10469».goldenRatio_upperBound_ratFun_identity`
* `Papers.«arxiv-2605.10469».upperBound_norm_backwardShiftCLM_four`,
  `Papers.«arxiv-2605.10469».norm_backwardShiftCLM_four_pow_le`,
  `Papers.«arxiv-2605.10469».norm_backwardShiftCLM_four_le`

## Source correspondence

* §2 (pp. 3–5, `Arxiv_NormBH4.tex:121-174`): `cubicBound`, `cubicBound_eq_iff`.
* §2 (pp. 5–6, `Arxiv_NormBH4.tex:176-245`): `one_lt_norm_backwardShiftCLM_four`,
  `goldenRatio_upperBound_ratFun_identity`, `upperBound_norm_backwardShiftCLM_four`,
  `norm_backwardShiftCLM_four_pow_le`, `norm_backwardShiftCLM_four_le`.
-/

public section

open Complex Filter MeasureTheory Metric Set Topology PolydiscHardyCore
open scoped ENNReal NNReal Real ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2605_10469

open DiskHardySpace (monomial taylorCoeffCLM boundaryLp taylorCoeffCLM_monomial
  taylorCoeffCLM_eq_iteratedDeriv fourierCoeff_boundaryLp_nat fourierCoeff_boundaryLp_neg
  monomial_apply_of_mem mkOfDifferentiableOn_apply_of_mem)

/-! ### Measure Bridges and Constructing $H^2(\mathbb{D})$ Functions from $\ell^2$ -/

section HardyTwoFromSeq

private lemma ae_haar_of_ae_unitCircleMeasure {P : AddCircle (1 : ℝ) → Prop}
    (h : ∀ᵐ θ ∂unitCircleMeasure, P θ) : ∀ᵐ θ ∂AddCircle.haarAddCircle, P θ := by
  rwa [← unitCircleMeasure_def]

private lemma ae_unitCircleMeasure_of_ae_haar {P : AddCircle (1 : ℝ) → Prop}
    (h : ∀ᵐ θ ∂AddCircle.haarAddCircle, P θ) : ∀ᵐ θ ∂unitCircleMeasure, P θ := by
  rwa [unitCircleMeasure_def]

private lemma memLp_bd2 (u : DiskHardySpace 2) :
    MemLp (boundaryLp 2 u : AddCircle (1 : ℝ) → ℂ) 2 unitCircleMeasure := by
  simpa only [show ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) by norm_num] using
    Lp.memLp (boundaryLp 2 u)

private lemma mul_circleChar_mem_ball {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (θ : AddCircle (1 : ℝ)) : (r : ℂ) * circleChar θ ∈ ball (0 : ℂ) 1 := by
  rwa [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
    norm_circleChar, mul_one]

private lemma star_mul_self_eq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma eball_zero_one_eq_ball : Metric.eball (0 : ℂ) (1 : ℝ≥0∞) = ball (0 : ℂ) 1 := by
  rw [show (1 : ℝ≥0∞) = ((1 : ℝ≥0) : ℝ≥0∞) from rfl, Metric.eball_coe]; norm_num

private def intSplitEquiv : ℤ ≃ Unit ⊕ ℕ ⊕ ℕ where
  toFun | .ofNat 0 => .inl () | .ofNat (n + 1) => .inr (.inl n) | .negSucc n => .inr (.inr n)
  invFun | .inl _ => .ofNat 0 | .inr (.inl n) => .ofNat (n + 1) | .inr (.inr n) => .negSucc n
  left_inv z := by rcases z with (_ | n) | n <;> rfl
  right_inv s := by rcases s with ⟨⟩ | (n | n) <;> rfl

private lemma hasSum_int_of_nat_neg {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] {f : ℤ → E} {a b : E} (h1 : HasSum (fun n : ℕ ↦ f (n : ℤ)) a)
    (h2 : HasSum (fun n : ℕ ↦ f (Int.negSucc n)) b) : HasSum f (a + b) := by
  let e : ℕ ⊕ ℕ ≃ ℤ :=
    { toFun := Sum.elim Int.ofNat Int.negSucc, invFun | .ofNat n => .inl n | .negSucc n => .inr n
      left_inv := fun s ↦ by cases s <;> rfl, right_inv := fun z ↦ by cases z <;> rfl }
  rw [← e.hasSum_iff]; exact HasSum.sum h1 h2

private lemma hasSum_pos_of_int_symm {g : ℤ → ℝ} {L : ℝ} (hg : HasSum g L)
    (hsymm : ∀ n : ℕ, g (Int.negSucc n) = g ((n + 1 : ℕ) : ℤ)) :
    HasSum (fun n : ℕ ↦ g ((n + 1 : ℕ) : ℤ)) ((1 / 2 : ℝ) * (L - g 0)) := by
  have hpos : Summable (fun n : ℕ ↦ g ((n + 1 : ℕ) : ℤ)) :=
    hg.summable.comp_injective fun m n hmn ↦ by omega
  have hsplit : HasSum (fun s : Unit ⊕ ℕ ⊕ ℕ ↦ g (intSplitEquiv.symm s))
      (g 0 + ((∑' n : ℕ, g ((n + 1 : ℕ) : ℤ)) + ∑' n : ℕ, g ((n + 1 : ℕ) : ℤ))) :=
    HasSum.sum ((by simp : (∑ _ : Unit, g 0) = g 0) ▸ hasSum_fintype (fun _ : Unit ↦ g 0))
      (HasSum.sum hpos.hasSum (hpos.hasSum.congr_fun hsymm))
  have htsum : ∑' n : ℕ, g ((n + 1 : ℕ) : ℤ) = (1 / 2 : ℝ) * (L - g 0) := by
    linarith [hg.unique (intSplitEquiv.symm.hasSum_iff.mp hsplit)]
  exact htsum ▸ hpos.hasSum

private lemma summable_norm_mul_pow_of_lt_one {a : ℕ → ℂ} {S : ℝ}
    (ha : HasSum (fun n : ℕ ↦ ‖a n‖ ^ 2) S) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ ↦ ‖a n‖ * r ^ n) := by
  have hgeom := summable_geometric_of_lt_one (sq_nonneg r) (by nlinarith : r ^ 2 < 1)
  refine ((ha.summable.add hgeom).div_const 2).of_nonneg_of_le
    (fun n ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr0 n)) fun n ↦ ?_
  linarith [two_mul_le_add_sq ‖a n‖ (r ^ n),
    show (r ^ n) ^ 2 = (r ^ 2) ^ n by rw [← pow_mul, mul_comm n 2, pow_mul]]

private lemma powerSeries_hasFPowerSeriesOnBall {a : ℕ → ℂ} {S : ℝ}
    (ha : HasSum (fun n : ℕ ↦ ‖a n‖ ^ 2) S) :
    HasFPowerSeriesOnBall (FormalMultilinearSeries.ofScalars ℂ a).sum
      (FormalMultilinearSeries.ofScalars ℂ a) 0 1 := by
  let P := FormalMultilinearSeries.ofScalars ℂ a
  have hrad : (1 : ℝ≥0∞) ≤ P.radius := by
    by_contra! hlt
    let p : ℝ≥0 := P.radius.toNNReal; let r : ℝ≥0 := (p + 1) / 2
    have hp : (p : ℝ≥0∞) = P.radius := ENNReal.coe_toNNReal hlt.ne_top
    have hp_lt1 : (p : ℝ) < 1 := NNReal.coe_lt_coe.mpr (ENNReal.coe_lt_coe.mp (hp.symm ▸ hlt))
    have hr_coe : (r : ℝ) = ((p : ℝ) + 1) / 2 := by simp [r]
    have hr_lt1 : (r : ℝ) < 1 := by linarith
    have hr_le : (r : ℝ≥0∞) ≤ P.radius := P.le_radius_of_summable <| by
      change Summable fun n : ℕ ↦ ‖P n‖ * (r : ℝ) ^ n
      simpa only [P, FormalMultilinearSeries.ofScalars_norm] using
        summable_norm_mul_pow_of_lt_one ha r.coe_nonneg hr_lt1
    have hlt_r : P.radius < (r : ℝ≥0∞) := by
      rw [← hp, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, hr_coe]; linarith
    exact (hlt_r.trans_le hr_le).false
  exact (P.hasFPowerSeriesOnBall (zero_lt_one.trans_le hrad)).mono zero_lt_one hrad

private lemma satisfiesHardyBound_powerSeries {a : ℕ → ℂ} {S : ℝ}
    (ha : HasSum (fun n : ℕ ↦ ‖a n‖ ^ 2) S)
    (hP : HasFPowerSeriesOnBall (FormalMultilinearSeries.ofScalars ℂ a).sum
      (FormalMultilinearSeries.ofScalars ℂ a) 0 1)
    (hP_diff : DifferentiableOn ℂ (FormalMultilinearSeries.ofScalars ℂ a).sum (ball (0 : ℂ) 1)) :
    DiskHardySpace.SatisfiesHardyBound 2 (FormalMultilinearSeries.ofScalars ℂ a).sum := by
  let P := FormalMultilinearSeries.ofScalars ℂ a
  refine (DiskHardySpace.satisfiesHardyBound_iff 2 P.sum).mpr ⟨S, fun r hr ↦ ?_⟩
  have hball := mul_circleChar_mem_ball hr.1 hr.2
  let g_r : C(AddCircle (1 : ℝ), ℂ) := ⟨fun θ ↦ P.sum ((r : ℂ) * circleChar θ),
    hP_diff.continuousOn.comp_continuous (continuous_const.mul continuous_circleChar) hball⟩
  let c : ℤ → ℂ := fun k ↦ if 0 ≤ k then a k.toNat * (r : ℂ) ^ k.toNat else 0
  have hc_pos : Summable (fun n : ℕ ↦ ‖c (n : ℤ)‖) :=
    (summable_norm_mul_pow_of_lt_one ha hr.1 hr.2).congr fun n ↦ by
      dsimp only [c]; rw [ite_eq_left (Int.natCast_nonneg n), Int.toNat_natCast, norm_mul,
        norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.1]
  have hc_summ : Summable (fun k : ℤ ↦ ‖c k‖) :=
    (hasSum_int_of_nat_neg hc_pos.hasSum (hasSum_zero.congr_fun fun n ↦ by simp [c])).summable
  have hsum_gr : ∀ θ : AddCircle (1 : ℝ),
      HasSum (fun k : ℤ ↦ fourier (T := 1) k θ • c k) (g_r θ) := fun θ ↦ by
    rw [← add_zero (g_r θ)]
    refine hasSum_int_of_nat_neg ?_ (hasSum_zero.congr_fun fun n ↦ by simp [c])
    have hs := hP.hasSum (eball_zero_one_eq_ball.symm ▸ hball θ); rw [zero_add] at hs
    refine hs.congr_fun fun n ↦ ?_; dsimp only [c, P]
    rw [ite_eq_left (Int.natCast_nonneg n), Int.toNat_natCast, smul_eq_mul,
      FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, ← circleChar_pow, mul_pow]; ring
  have hfc := fourierCoeff_eq_of_hasSum_of_summable_norm hsum_gr hc_summ
  let gL2 := ContinuousMap.toLp 2 (AddCircle.haarAddCircle (T := 1)) ℂ g_r
  have hfc_gL2 : ∀ k : ℤ, fourierCoeff (gL2 : AddCircle (1 : ℝ) → ℂ) k = c k := fun k ↦ by
    rw [fourierCoeff_congr_ae (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) _ g_r), hfc]
  have hmean_eq : DiskHardySpace.radialMean 2 P.sum r =
      ∫ θ : AddCircle (1 : ℝ), ‖gL2 θ‖ ^ 2 ∂AddCircle.haarAddCircle := by
    rw [DiskHardySpace.radialMean_def, unitCircleMeasure_def]; refine integral_congr_ae ?_
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) AddCircle.haarAddCircle g_r]
      with θ hθ; change ‖g_r θ‖ ^ (2 : ℝ) = ‖gL2 θ‖ ^ 2; rw [hθ, Real.rpow_two]
  have hr_le1 : ∀ n : ℕ, ‖a n‖ ^ 2 * r ^ (2 * n) ≤ ‖a n‖ ^ 2 := fun n ↦
    mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hr.1 hr.2.le)
  have hsum_sq := ha.summable.of_nonneg_of_le
    (fun n ↦ mul_nonneg (sq_nonneg _) (pow_nonneg hr.1 _)) hr_le1
  have hz : HasSum (fun k : ℤ ↦ ‖c k‖ ^ 2) ((∑' n : ℕ, ‖a n‖ ^ 2 * r ^ (2 * n)) + 0) :=
    hasSum_int_of_nat_neg (hsum_sq.hasSum.congr_fun fun n ↦ by
      dsimp only [c]; rw [ite_eq_left (Int.natCast_nonneg n), Int.toNat_natCast, norm_mul,
        norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.1, mul_pow, ← pow_mul, mul_comm n 2])
      (hasSum_zero.congr_fun fun n ↦ by simp [c])
  rw [hmean_eq, ← tsum_sq_fourierCoeff gL2]; simp_rw [hfc_gL2]
  rw [hz.tsum_eq.trans (add_zero _), ← ha.tsum_eq]; exact hsum_sq.tsum_le_tsum hr_le1 ha.summable

private lemma exists_diskHardyTwo_of_hasSum (a : ℕ → ℂ) {S : ℝ}
    (ha : HasSum (fun n : ℕ ↦ ‖a n‖ ^ 2) S) : ∃ w : DiskHardySpace 2,
      (∀ n : ℕ, taylorCoeffCLM 2 n w = a n) ∧ ‖w‖ ^ 2 = S := by
  let P := FormalMultilinearSeries.ofScalars ℂ a; have hP := powerSeries_hasFPowerSeriesOnBall ha
  have hP_diff : DifferentiableOn ℂ P.sum (ball (0 : ℂ) 1) :=
    eball_zero_one_eq_ball ▸ hP.analyticOnNhd.differentiableOn
  let w := DiskHardySpace.mkOfDifferentiableOn P.sum hP_diff
    (satisfiesHardyBound_powerSeries ha hP hP_diff)
  have hP_w : HasFPowerSeriesOnBall w P 0 1 := ⟨hP.r_le, hP.r_pos, fun {y} hy ↦ by
    rw [zero_add, mkOfDifferentiableOn_apply_of_mem _ _ (eball_zero_one_eq_ball ▸ hy)]
    have hs := hP.hasSum hy; rwa [zero_add] at hs⟩
  have hw_coeff : ∀ n : ℕ, taylorCoeffCLM 2 n w = a n := fun n ↦ by
    have hfac := hP_w.factorial_smul 1 n
    simp only [P, FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one,
      ← iteratedDeriv_eq_iteratedFDeriv] at hfac
    rw [taylorCoeffCLM_eq_iteratedDeriv, ← hfac, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_mul]
  have hp := DiskHardySpace.parseval_diskHardySpace_two w; simp_rw [hw_coeff] at hp
  exact ⟨w, hw_coeff, hp.unique ha⟩

end HardyTwoFromSeq

/-! ### Lemma 2.1: The Cubic Riesz-Projection Inequality and Equality Cases -/

section CubicBound

private noncomputable abbrev bd4 (f : DiskHardySpace 4) : AddCircle (1 : ℝ) → ℂ :=
  (boundaryLp 4 f : AddCircle (1 : ℝ) → ℂ)

private noncomputable abbrev bd2 (u : DiskHardySpace 2) : AddCircle (1 : ℝ) → ℂ :=
  (boundaryLp 2 u : AddCircle (1 : ℝ) → ℂ)

private noncomputable abbrev bdSq (f : DiskHardySpace 4) : AddCircle (1 : ℝ) → ℂ :=
  fun θ ↦ ((‖bd4 f θ‖ ^ 2 : ℝ) : ℂ)

private lemma isDiskInnerFunction_id_mul {Θ : ℂ → ℂ} (hΘ : IsDiskInnerFunction Θ) :
    IsDiskInnerFunction (fun z ↦ z * Θ z) := by
  refine ⟨differentiableOn_id.mul hΘ.differentiableOn, fun z hz ↦ ?_, ?_⟩
  · rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg z) (hΘ.norm_le_one hz)).trans
      (mem_ball_zero_iff.mp hz).le
  · filter_upwards [hΘ.ae_tendsto_norm_one] with θ hθ
    have h1 : Tendsto (fun r : ℝ ↦ ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖)
        (𝓝[<] (1 : ℝ)) (𝓝 1) := by
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      simpa using (continuous_abs.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
    simpa [norm_mul] using h1.mul hθ

private lemma taylorCoeffCLM_toHardyTwo (n : ℕ) (f : DiskHardySpace 4) :
    taylorCoeffCLM 2 n (toHardyTwo f) = taylorCoeffCLM 4 n f := by
  rw [taylorCoeffCLM_eq_iteratedDeriv, taylorCoeffCLM_eq_iteratedDeriv,
    show (⇑(toHardyTwo f) : ℂ → ℂ) = ⇑f from funext (toHardyTwo_apply f)]

private lemma fourierCoeff_star_fun (g : AddCircle (1 : ℝ) → ℂ) (k : ℤ) :
    fourierCoeff (fun θ ↦ star (g θ)) k = star (fourierCoeff g (-k)) := by
  simp only [fourierCoeff, Complex.star_def, ← integral_conj]; congr 1; funext θ
  rw [smul_eq_mul, smul_eq_mul, map_mul, fourier_neg, neg_neg, ← Complex.star_def]

private lemma integral_sq_norm_boundaryLp_two (u : DiskHardySpace 2) :
    ∫ θ, ‖bd2 u θ‖ ^ 2 ∂unitCircleMeasure = ‖u‖ ^ 2 := by
  have hint : Integrable (fun θ ↦ ‖bd2 u θ‖ ^ 2) unitCircleMeasure := by
    simpa only [Real.norm_eq_abs, sq_abs] using (MemLp.norm (memLp_bd2 u)).integrable_sq
  have hinner : ∫ θ, ((‖bd2 u θ‖ ^ 2 : ℝ) : ℂ) ∂unitCircleMeasure = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
    rw [← hardyTwoInner_self u, hardyTwoInner_def]
    exact integral_congr_ae (Eventually.of_forall fun θ ↦ (star_mul_self_eq _).symm)
  exact Complex.ofReal_inj.mp ((Complex.ofRealCLM.integral_comp_comm hint).symm.trans hinner)

private lemma sq_norm_boundaryLp_four_spec (f : DiskHardySpace 4) :
    MemLp (bdSq f) 2 unitCircleMeasure ∧
      (∀ k : ℤ, fourierCoeff (bdSq f) (-k) = star (fourierCoeff (bdSq f) k)) ∧
      fourierCoeff (bdSq f) 0 = ((‖toHardyTwo f‖ ^ 2 : ℝ) : ℂ) ∧
      HasSum (fun n : ℕ ↦ ‖fourierCoeff (bdSq f) ((n + 1 : ℕ) : ℤ)‖ ^ 2)
        ((1 / 2 : ℝ) * (‖f‖ ^ 4 - ‖toHardyTwo f‖ ^ 4)) := by
  have hsq_ae := boundaryLp_sqToHardyTwo_ae_eq f
  have hu_memLp : MemLp (bdSq f) 2 unitCircleMeasure :=
    (memLp_bd2 (sqToHardyTwo f)).congr_norm ((Complex.continuous_ofReal.comp
      ((continuous_pow 2).comp continuous_norm)).comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable _)) <| hsq_ae.mono fun θ hθ ↦ by
      rw [hθ]; dsimp only [bdSq]
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  have hu_memHaar : MemLp (bdSq f) 2 AddCircle.haarAddCircle := unitCircleMeasure_def ▸ hu_memLp
  let uL2 := hu_memHaar.toLp (bdSq f); have huL2_ae := hu_memHaar.coeFn_toLp
  have huL2_norm_sq : ∫ θ : AddCircle (1 : ℝ), ‖uL2 θ‖ ^ 2 ∂AddCircle.haarAddCircle = ‖f‖ ^ 4 := by
    have he1 : ∫ θ : AddCircle (1 : ℝ), ‖uL2 θ‖ ^ 2 ∂AddCircle.haarAddCircle =
        ∫ θ, ‖bd2 (sqToHardyTwo f) θ‖ ^ 2 ∂unitCircleMeasure := by
      rw (occs := .pos [1]) [unitCircleMeasure_def]; refine integral_congr_ae ?_
      filter_upwards [huL2_ae, ae_haar_of_ae_unitCircleMeasure hsq_ae] with θ h1 h2
      dsimp only [bd2]; rw [h1, h2]; dsimp only [bdSq]
      rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), norm_pow]
    rw [he1, integral_sq_norm_boundaryLp_two (sqToHardyTwo f), norm_sqToHardyTwo_sq]
  have hpars_u : HasSum (fun k : ℤ ↦ ‖fourierCoeff (bdSq f) k‖ ^ 2) (‖f‖ ^ 4) :=
    (huL2_norm_sq ▸ hasSum_sq_fourierCoeff uL2).congr_fun fun k ↦ by
      rw [fourierCoeff_congr_ae huL2_ae]
  have hb_symm : ∀ k : ℤ, fourierCoeff (bdSq f) (-k) = star (fourierCoeff (bdSq f) k) := fun k ↦ by
    have h := fourierCoeff_star_fun (bdSq f) (-k)
    rwa [show (fun θ ↦ star (bdSq f θ)) = bdSq f from funext fun θ ↦ by simp [bdSq],
      neg_neg] at h
  have hb0 : fourierCoeff (bdSq f) 0 = ((‖toHardyTwo f‖ ^ 2 : ℝ) : ℂ) := by
    rw [fourierCoeff, neg_zero]; simp only [fourier_zero, one_smul]
    have heq_int : ∫ θ : AddCircle (1 : ℝ), bdSq f θ ∂AddCircle.haarAddCircle =
        ∫ θ, bd2 (toHardyTwo f) θ * star (bd2 (toHardyTwo f) θ) ∂unitCircleMeasure := by
      rw (occs := .pos [1]) [unitCircleMeasure_def]; refine integral_congr_ae ?_
      filter_upwards [ae_haar_of_ae_unitCircleMeasure (boundaryLp_toHardyTwo_ae_eq f)]
        with θ hθ; dsimp only [bdSq, bd2]; rw [hθ, star_mul_self_eq]
    rw [heq_int, ← hardyTwoInner_def, hardyTwoInner_self]
  have hpos_hasSum : HasSum (fun n : ℕ ↦ ‖fourierCoeff (bdSq f) ((n + 1 : ℕ) : ℤ)‖ ^ 2)
      ((1 / 2 : ℝ) * (‖f‖ ^ 4 - ‖toHardyTwo f‖ ^ 4)) := by
    have h1 := hasSum_pos_of_int_symm hpars_u fun n ↦ by
      change ‖fourierCoeff (bdSq f) (-((n + 1 : ℕ) : ℤ))‖ ^ 2 = _; rw [hb_symm, norm_star]
    rwa [show ‖fourierCoeff (bdSq f) 0‖ ^ 2 = ‖toHardyTwo f‖ ^ 4 by
      rw [hb0, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]; ring] at h1
  exact ⟨hu_memLp, hb_symm, hb0, hpos_hasSum⟩

private lemma cubicBound_inner_eq (f : DiskHardySpace 4) {w : DiskHardySpace 2}
    (hu_memLp : MemLp (bdSq f) 2 unitCircleMeasure)
    (hw_coeff : ∀ n : ℕ, taylorCoeffCLM 2 n w = fourierCoeff (bdSq f) ((n + 1 : ℕ) : ℤ)) :
    hardyTwoInner (sqToHardyTwo f) (toHardyTwo (backwardShiftCLM 4 f)) =
      hardyTwoInner (toHardyTwo f) w := by
  have hlhs : hardyTwoInner (sqToHardyTwo f) (toHardyTwo (backwardShiftCLM 4 f)) =
      ∫ θ : AddCircle (1 : ℝ), bd4 f θ * (circleChar θ * bdSq f θ) ∂AddCircle.haarAddCircle := by
    rw [toHardyTwo_backwardShiftCLM, hardyTwoInner_backwardShiftCLM_right, hardyTwoInner_def]
    rw (occs := .pos [1]) [unitCircleMeasure_def]; refine integral_congr_ae ?_
    filter_upwards [ae_haar_of_ae_unitCircleMeasure (boundaryLp_forwardShiftCLM_ae_eq 2
        (sqToHardyTwo f)), ae_haar_of_ae_unitCircleMeasure (boundaryLp_sqToHardyTwo_ae_eq f),
      ae_haar_of_ae_unitCircleMeasure (boundaryLp_toHardyTwo_ae_eq f)] with θ hS hsq h2
    rw [hS, hsq, h2, show circleChar θ * bd4 f θ ^ 2 * star (bd4 f θ) =
      bd4 f θ * (circleChar θ * (bd4 f θ * star (bd4 f θ))) by ring, star_mul_self_eq]
  have hu_memHaar : MemLp (bdSq f) 2 AddCircle.haarAddCircle := unitCircleMeasure_def ▸ hu_memLp
  let uL2 := hu_memHaar.toLp (bdSq f); have huL2_ae := hu_memHaar.coeFn_toLp
  let vL2 : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)) := fourierLp (T := 1) ∞ (-1) • uL2
  have hvL2_ae : (vL2 : AddCircle (1 : ℝ) → ℂ) =ᵐ[AddCircle.haarAddCircle]
      fun θ ↦ fourier (T := 1) (-1) θ * bdSq f θ := by
    filter_upwards [TauCeti.coeFn_fourierLp_smul (-1) uL2, huL2_ae] with θ h1 h2; rw [h1, h2]
  have hf_memHaar : MemLp (bd2 (toHardyTwo f)) 2 AddCircle.haarAddCircle :=
    unitCircleMeasure_def ▸ memLp_bd2 (toHardyTwo f)
  let fL2 := hf_memHaar.toLp (bd2 (toHardyTwo f))
  have hinner_eq : ⟪vL2, fL2⟫_ℂ =
      ∫ θ : AddCircle (1 : ℝ), bd4 f θ * (circleChar θ * bdSq f θ) ∂AddCircle.haarAddCircle := by
    rw [MeasureTheory.L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hvL2_ae, hf_memHaar.coeFn_toLp.trans
      (ae_haar_of_ae_unitCircleMeasure (boundaryLp_toHardyTwo_ae_eq f))] with θ hv hf
    rw [hv, hf, RCLike.inner_apply, ← Complex.star_def, star_mul',
      show star (bdSq f θ) = bdSq f θ by dsimp only [bdSq]; simp,
      show star (fourier (T := 1) (-1) θ) = circleChar θ by
        rw [Complex.star_def, ← fourier_neg, neg_neg]; rfl]
  have hfc_v : ∀ n : ℕ, ⟪vL2, fourierBasis (T := 1) (n : ℤ)⟫_ℂ =
      star (fourierCoeff (bdSq f) ((n + 1 : ℕ) : ℤ)) := fun n ↦ by
    rw [← inner_conj_symm, ← HilbertBasis.repr_apply_apply, fourierBasis_repr]
    have h := TauCeti.fourierCoeff_fourierLp_smul (-1) uL2 (n : ℤ)
    rw [show (n : ℤ) - (-1 : ℤ) = ((n + 1 : ℕ) : ℤ) by omega, fourierCoeff_congr_ae huL2_ae] at h
    dsimp only [vL2]; rw [h, ← Complex.star_def]
  have hfc_f : ∀ k : ℤ, ⟪fourierBasis (T := 1) k, fL2⟫_ℂ =
      if 0 ≤ k then taylorCoeffCLM 2 k.toNat (toHardyTwo f) else 0 := fun k ↦ by
    rw [← HilbertBasis.repr_apply_apply, fourierBasis_repr,
      fourierCoeff_congr_ae hf_memHaar.coeFn_toLp]; split_ifs with hk
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
      simpa using fourierCoeff_boundaryLp_nat 2 n (toHardyTwo f)
    · exact fourierCoeff_boundaryLp_neg 2 (not_le.mp hk) (toHardyTwo f)
  have hsum_nat : HasSum (fun n : ℕ ↦ taylorCoeffCLM 2 n (toHardyTwo f) *
      star (taylorCoeffCLM 2 n w)) ⟪vL2, fL2⟫_ℂ := by
    have hcomp := (Function.Injective.hasSum_iff Int.ofNat_injective fun k hk ↦ by
      have hk_neg : k < 0 := by
        by_contra! hle; obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hle; exact hk ⟨n, rfl⟩
      rw [hfc_f k, ite_eq_right (not_le.mpr hk_neg), mul_zero]).mpr
        (fourierBasis.hasSum_inner_mul_inner vL2 fL2)
    refine hcomp.congr_fun fun n ↦ ?_; dsimp only [Function.comp_def, Int.ofNat_eq_natCast]
    rw [hfc_v n, hfc_f (n : ℤ), ite_eq_left (Int.natCast_nonneg n), Int.toNat_natCast,
      hw_coeff n, mul_comm]
  rw [hlhs, ← hinner_eq]; exact ((hasSum_hardyTwoInner (toHardyTwo f) w).unique hsum_nat).symm

/-- Cubic Riesz-projection inequality (`eqn:CubicBound`, `Arxiv_NormBH4.tex:121-155`):
`|⟨f^2, B f⟩|^2 ≤ (1 / 2) ‖f‖_2^2 (‖f‖_4^4 - ‖f‖_2^4)` for every `f : DiskHardySpace 4`. -/
theorem cubicBound (f : DiskHardySpace 4) :
    ‖hardyTwoInner (sqToHardyTwo f) (toHardyTwo (backwardShiftCLM 4 f))‖ ^ 2 ≤
      (1 / 2 : ℝ) * ‖toHardyTwo f‖ ^ 2 * (‖f‖ ^ 4 - ‖toHardyTwo f‖ ^ 4) := by
  obtain ⟨hu_memLp, _, _, hpos_hasSum⟩ := sq_norm_boundaryLp_four_spec f
  obtain ⟨w, hw_coeff, hw_norm⟩ := exists_diskHardyTwo_of_hasSum _ hpos_hasSum
  rw [cubicBound_inner_eq f hu_memLp hw_coeff]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_hardyTwoInner_le (toHardyTwo f) w) 2).trans_eq ?_
  rw [mul_pow, hw_norm]; ring

private lemma cubicBound_eq_of_w_eq_zero (f : DiskHardySpace 4) (hto_ne : toHardyTwo f ≠ 0)
    {w : DiskHardySpace 2} (hu_memLp : MemLp (bdSq f) 2 unitCircleMeasure)
    (hw_coeff : ∀ n : ℕ, taylorCoeffCLM 2 n w = fourierCoeff (bdSq f) ((n + 1 : ℕ) : ℤ))
    (hb_symm : ∀ k : ℤ, fourierCoeff (bdSq f) (-k) = star (fourierCoeff (bdSq f) k))
    (hb0 : fourierCoeff (bdSq f) 0 = ((‖toHardyTwo f‖ ^ 2 : ℝ) : ℂ)) (hw0 : w = 0) :
    ∃ (μ : ℂ) (Θ : ℂ → ℂ) (hΘ : IsDiskInnerFunction Θ),
      f = μ • backwardShiftCLM 4 (innerToDiskHardy 4 Θ hΘ) := by
  have hu_ae_const : bdSq f =ᵐ[AddCircle.haarAddCircle] fun _ ↦ fourierCoeff (bdSq f) 0 := by
    refine (unitCircleMeasure_def ▸ hu_memLp.integrable one_le_two).ae_eq_of_forall_fourierCoeff_eq
      (integrable_const _) fun k ↦ ?_
    rw [fourierCoeff_const, Pi.single_apply]; split_ifs with hk
    · subst hk; rfl
    · rcases lt_or_gt_of_ne hk with hk_neg | hk_pos
      · obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = -((n + 1 : ℕ) : ℤ) := ⟨(-k - 1).toNat, by omega⟩
        rw [hb_symm, ← hw_coeff n, hw0, map_zero, star_zero]
      · obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = ((n + 1 : ℕ) : ℤ) := ⟨(k - 1).toNat, by omega⟩
        rw [← hw_coeff n, hw0, map_zero]
  set c : ℝ := ‖toHardyTwo f‖; have hc_pos : 0 < c := norm_pos_iff.mpr hto_ne
  let g : DiskHardySpace 4 := (c⁻¹ : ℂ) • f
  have hg_bd : ∀ᵐ θ ∂unitCircleMeasure, ‖bd4 g θ‖ = 1 := by
    refine ae_unitCircleMeasure_of_ae_haar ?_
    filter_upwards [hu_ae_const, ae_haar_of_ae_unitCircleMeasure
      (Lp.coeFn_smul (c⁻¹ : ℂ) (boundaryLp 4 f))] with θ hθ hs
    have hsq : ‖bd4 f θ‖ ^ 2 = c ^ 2 := by
      have hre := congrArg Complex.re hθ; simpa only [bdSq, hb0, c, Complex.ofReal_re] using hre
    rw [show bd4 g θ = (c⁻¹ : ℂ) * bd4 f θ by
        dsimp only [g, bd4]; rw [map_smul, hs, Pi.smul_apply, smul_eq_mul],
      norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hc_pos.le,
      (sq_eq_sq₀ (norm_nonneg _) hc_pos.le).mp hsq, inv_mul_cancel₀ hc_pos.ne']
  have hΘ := isDiskInnerFunction_id_mul (isDiskInnerFunction_of_ae_norm_boundaryLp_eq_one g hg_bd)
  refine ⟨(c : ℂ), fun z ↦ z * g z, hΘ, ?_⟩
  rw [show innerToDiskHardy 4 (fun z ↦ z * g z) hΘ = forwardShiftCLM 4 g from
      DiskHardySpace.ext fun z hz ↦ by
        rw [innerToDiskHardy_apply_of_mem 4 hΘ hz, forwardShiftCLM_apply_of_mem g hz],
    backwardShiftCLM_forwardShiftCLM_apply]
  dsimp only [g]; rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hc_pos.ne'), one_smul]

private lemma fourier_ae_eq_of_cubicBound_eq (f : DiskHardySpace 4) {w : DiskHardySpace 2}
    {lam : ℂ} (hlam : w = lam • toHardyTwo f) (hu_memLp : MemLp (bdSq f) 2 unitCircleMeasure)
    (hw_coeff : ∀ n : ℕ, taylorCoeffCLM 2 n w = fourierCoeff (bdSq f) ((n + 1 : ℕ) : ℤ))
    (hb_symm : ∀ k : ℤ, fourierCoeff (bdSq f) (-k) = star (fourierCoeff (bdSq f) k))
    (hb0 : fourierCoeff (bdSq f) 0 = ((‖toHardyTwo f‖ ^ 2 : ℝ) : ℂ)) :
    bdSq f =ᵐ[AddCircle.haarAddCircle] fun θ ↦ ((‖toHardyTwo f‖ ^ 2 : ℝ) : ℂ) +
      lam * bd4 (forwardShiftCLM 4 f) θ + star lam * star (bd4 (forwardShiftCLM 4 f) θ) := by
  let g := forwardShiftCLM 4 f; let c0 : ℂ := ((‖toHardyTwo f‖ ^ 2 : ℝ) : ℂ)
  have hg_to2 := ae_haar_of_ae_unitCircleMeasure (boundaryLp_toHardyTwo_ae_eq g).symm
  have hg_int : Integrable (bd4 g) AddCircle.haarAddCircle :=
    unitCircleMeasure_def ▸ (Lp.memLp (boundaryLp 4 g)).integrable (by norm_num)
  have hconj_int : Integrable (fun θ ↦ star (bd4 g θ)) AddCircle.haarAddCircle := by
    simpa [Complex.star_def, Complex.conjCLE_apply] using
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp hg_int
  let rhs : AddCircle (1 : ℝ) → ℂ := fun θ ↦ c0 + lam * bd4 g θ + star lam * star (bd4 g θ)
  have hrhs_int : Integrable rhs AddCircle.haarAddCircle :=
    ((integrable_const c0).add (hg_int.const_mul lam)).add (hconj_int.const_mul (star lam))
  have hg_fc_zero : fourierCoeff (bd4 g) 0 = 0 := by
    rw [fourierCoeff_congr_ae hg_to2, show (0 : ℤ) = ((0 : ℕ) : ℤ) by rfl,
      fourierCoeff_boundaryLp_nat 2 0 (toHardyTwo g), taylorCoeffCLM_eq_iteratedDeriv,
      iteratedDeriv_zero, toHardyTwo_apply]; dsimp only [g]
    rw [forwardShiftCLM_apply_of_mem _ (mem_ball_self zero_lt_one), zero_mul, mul_zero]
  have hg_fc_neg : ∀ k : ℤ, k < 0 → fourierCoeff (bd4 g) k = 0 := fun k hk ↦ by
    rw [fourierCoeff_congr_ae hg_to2]; exact fourierCoeff_boundaryLp_neg 2 hk _
  have hg_fc_succ : ∀ n : ℕ, fourierCoeff (bd4 g) ((n + 1 : ℕ) : ℤ) =
      taylorCoeffCLM 2 n (toHardyTwo f) := fun n ↦ by
    rw [fourierCoeff_congr_ae hg_to2, fourierCoeff_boundaryLp_nat 2 (n + 1) (toHardyTwo g),
      taylorCoeffCLM_toHardyTwo, ← taylorCoeffCLM_backwardShiftCLM 4 n g]
    dsimp only [g]; rw [backwardShiftCLM_forwardShiftCLM_apply, taylorCoeffCLM_toHardyTwo]
  refine (unitCircleMeasure_def ▸ hu_memLp.integrable one_le_two).ae_eq_of_forall_fourierCoeff_eq
    hrhs_int fun k ↦ ?_
  have hrhs_add : fourierCoeff rhs k = fourierCoeff (fun _ : AddCircle (1 : ℝ) ↦ c0) k +
      lam * fourierCoeff (bd4 g) k + star lam * fourierCoeff (fun θ ↦ star (bd4 g θ)) k := by
    have h1 := congrFun (fourierCoeff.add ((integrable_const c0).add (hg_int.const_mul lam))
      (hconj_int.const_mul (star lam))) k
    have h2 := congrFun (fourierCoeff.add (integrable_const c0) (hg_int.const_mul lam)) k
    exact h1.trans (by dsimp only [Pi.add_apply]; rw [h2, Pi.add_apply, fourierCoeff.const_mul,
      fourierCoeff.const_mul])
  rw [hrhs_add, fourierCoeff_const, Pi.single_apply, fourierCoeff_star_fun (bd4 g) k]
  rcases lt_trichotomy k 0 with hk_neg | rfl | hk_pos
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = -((n + 1 : ℕ) : ℤ) := ⟨(-k - 1).toNat, by omega⟩
    rw [ite_eq_right (by omega), hg_fc_neg _ hk_neg, neg_neg, hg_fc_succ n, mul_zero,
      zero_add, zero_add, ← star_mul', ← smul_eq_mul, ← map_smul, ← hlam, hw_coeff n, hb_symm]
  · rw [ite_eq_left rfl, neg_zero, hg_fc_zero, star_zero, mul_zero, mul_zero, add_zero, add_zero]
    exact hb0
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = ((n + 1 : ℕ) : ℤ) := ⟨(k - 1).toNat, by omega⟩
    rw [ite_eq_right (by omega), hg_fc_succ n, hg_fc_neg _ (by omega), star_zero, mul_zero,
      add_zero, zero_add, ← smul_eq_mul, ← map_smul, ← hlam, hw_coeff n]

private lemma cubicBound_eq_of_w_ne_zero (f : DiskHardySpace 4) (hto_ne : toHardyTwo f ≠ 0)
    {w : DiskHardySpace 2} (hw0 : w ≠ 0) (hu_memLp : MemLp (bdSq f) 2 unitCircleMeasure)
    (hw_coeff : ∀ n : ℕ, taylorCoeffCLM 2 n w = fourierCoeff (bdSq f) ((n + 1 : ℕ) : ℤ))
    (hb_symm : ∀ k : ℤ, fourierCoeff (bdSq f) (-k) = star (fourierCoeff (bdSq f) k))
    (hb0 : fourierCoeff (bdSq f) 0 = ((‖toHardyTwo f‖ ^ 2 : ℝ) : ℂ))
    (hprod_eq : ‖hardyTwoInner (toHardyTwo f) w‖ = ‖toHardyTwo f‖ * ‖w‖) :
    ∃ (μ : ℂ) (Θ : ℂ → ℂ) (hΘ : IsDiskInnerFunction Θ),
      f = μ • backwardShiftCLM 4 (innerToDiskHardy 4 Θ hΘ) := by
  obtain ⟨lam, -, hlam⟩ := (norm_hardyTwoInner_eq_iff hw0 hto_ne).mp
    (by rw [← hardyTwoInner_conj_symm, norm_star, hprod_eq, mul_comm])
  let g := forwardShiftCLM 4 f
  have hu_ae_rhs := fourier_ae_eq_of_cubicBound_eq f hlam hu_memLp hw_coeff hb_symm hb0
  have hg_norm_ae : (fun θ ↦ ((‖bd4 g θ‖ ^ 2 : ℝ) : ℂ)) =ᵐ[AddCircle.haarAddCircle] bdSq f := by
    filter_upwards [ae_haar_of_ae_unitCircleMeasure (boundaryLp_forwardShiftCLM_ae_eq 4 f)]
      with θ hθ; dsimp only [bdSq, bd4, g]; rw [hθ, norm_mul, norm_circleChar, one_mul]
  let h := g - (star lam) • monomial 4 0
  set R : ℝ := Real.sqrt (‖toHardyTwo f‖ ^ 2 + ‖lam‖ ^ 2)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity [norm_pos_iff.mpr hto_ne])
  have hR_sq : R ^ 2 = ‖toHardyTwo f‖ ^ 2 + ‖lam‖ ^ 2 := Real.sq_sqrt (by positivity)
  let q : DiskHardySpace 4 := (R⁻¹ : ℂ) • h
  have hq_bd : ∀ᵐ θ ∂unitCircleMeasure, ‖bd4 q θ‖ = 1 := by
    refine ae_unitCircleMeasure_of_ae_haar ?_
    have h1_ae : bd4 (monomial 4 0) =ᵐ[AddCircle.haarAddCircle] fun _ ↦ (1 : ℂ) := by
      refine ae_haar_of_ae_unitCircleMeasure ?_
      filter_upwards [DiskHardySpace.radialLimit_ae_eq_boundaryLp 4 (monomial 4 0)] with θ hθ
      dsimp only [bd4]; rw [← hθ, DiskHardySpace.radialLimit_eq_of_tendsto (L := 1)]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
      rw [monomial_apply_of_mem 0 (mul_circleChar_mem_ball hr.1 hr.2 θ), pow_zero]
    filter_upwards [hu_ae_rhs, hg_norm_ae, h1_ae,
      ae_haar_of_ae_unitCircleMeasure (Lp.coeFn_smul (R⁻¹ : ℂ) (boundaryLp 4 h)),
      ae_haar_of_ae_unitCircleMeasure (Lp.coeFn_sub (boundaryLp 4 g)
        (boundaryLp 4 ((star lam) • monomial 4 0))),
      ae_haar_of_ae_unitCircleMeasure (Lp.coeFn_smul (star lam) (boundaryLp 4 (monomial 4 0)))]
      with θ hu_rhs hgn h1 hq_smul hh_sub hm_smul
    have hh_val : bd4 h θ = bd4 g θ - star lam := by
      dsimp only [h, bd4] at h1 ⊢
      rw [map_sub, hh_sub, map_smul, Pi.sub_apply, hm_smul, Pi.smul_apply, h1, smul_eq_mul, mul_one]
    have hsq_h : ((‖bd4 g θ - star lam‖ ^ 2 : ℝ) : ℂ) = ((R ^ 2 : ℝ) : ℂ) := by
      rw [← star_mul_self_eq, star_sub, star_star,
        show (bd4 g θ - star lam) * (star (bd4 g θ) - lam) =
          (bd4 g θ * star (bd4 g θ) - lam * bd4 g θ - star lam * star (bd4 g θ)) + lam * star lam
          by ring,
        star_mul_self_eq (bd4 g θ), hgn, hu_rhs, star_mul_self_eq lam, hR_sq]; push_cast; ring
    have hnorm_h : ‖bd4 h θ‖ = R := by
      rw [hh_val]; exact (sq_eq_sq₀ (norm_nonneg _) hR_pos.le).mp (Complex.ofReal_inj.mp hsq_h)
    rw [show bd4 q θ = (R⁻¹ : ℂ) * bd4 h θ by
        dsimp only [q, bd4]; rw [map_smul, hq_smul, Pi.smul_apply, smul_eq_mul],
      norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hR_pos.le,
      hnorm_h, inv_mul_cancel₀ hR_pos.ne']
  have hq_inner := isDiskInnerFunction_of_ae_norm_boundaryLp_eq_one q hq_bd
  refine ⟨(R : ℂ), (q : ℂ → ℂ), hq_inner, ?_⟩
  rw [show innerToDiskHardy 4 (q : ℂ → ℂ) hq_inner = q from
      DiskHardySpace.ext fun z hz ↦ innerToDiskHardy_apply_of_mem 4 hq_inner hz]
  dsimp only [q, h, g]; rw [map_smul, smul_smul,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hR_pos.ne'), one_smul, map_sub, map_smul,
    backwardShiftCLM_forwardShiftCLM_apply, backwardShiftCLM_monomial_zero, smul_zero, sub_zero]

private lemma cubicBound_eq_of_inner (μ : ℂ) {Θ : ℂ → ℂ} (hΘ : IsDiskInnerFunction Θ) :
    let f := μ • backwardShiftCLM 4 (innerToDiskHardy 4 Θ hΘ)
    ‖hardyTwoInner (sqToHardyTwo f) (toHardyTwo (backwardShiftCLM 4 f))‖ ^ 2 =
      (1 / 2 : ℝ) * ‖toHardyTwo f‖ ^ 2 * (‖f‖ ^ 4 - ‖toHardyTwo f‖ ^ 4) := by
  let I4 := innerToDiskHardy 4 Θ hΘ; let hI := backwardShiftCLM 4 I4
  have hinner : hardyTwoInner (sqToHardyTwo (μ • hI)) (toHardyTwo (backwardShiftCLM 4 (μ • hI))) =
      -(μ ^ 2 * star μ * (Θ 0 * ((1 - ‖Θ 0‖ ^ 2 : ℝ) : ℂ))) := by
    rw [sqToHardyTwo_smul, map_smul, map_smul, toHardyTwo_backwardShiftCLM,
      hardyTwoInner_smul_left, hardyTwoInner_smul_right, hardyTwoInner_backwardShiftCLM_right,
      hardyTwoInner_forwardShiftCLM_sq_backwardShiftCLM_of_inner hΘ]; ring
  have hΘ0 : ‖Θ 0‖ ≤ 1 := hΘ.norm_le_one (mem_ball_self zero_lt_one)
  have h1sub : 0 ≤ 1 - ‖Θ 0‖ ^ 2 := by nlinarith [norm_nonneg (Θ 0)]
  change ‖hardyTwoInner (sqToHardyTwo (μ • hI)) (toHardyTwo (backwardShiftCLM 4 (μ • hI)))‖ ^ 2 =
    (1 / 2 : ℝ) * ‖toHardyTwo (μ • hI)‖ ^ 2 * (‖μ • hI‖ ^ 4 - ‖toHardyTwo (μ • hI)‖ ^ 4)
  rw [hinner, show ‖μ • hI‖ ^ 4 = ‖μ‖ ^ 4 * (1 - ‖Θ 0‖ ^ 4) by
      rw [norm_smul, mul_pow, norm_backwardShiftCLM_four_inner hΘ],
    show ‖toHardyTwo (μ • hI)‖ ^ 4 = (‖toHardyTwo (μ • hI)‖ ^ 2) ^ 2 by ring,
    show ‖toHardyTwo (μ • hI)‖ ^ 2 = ‖μ‖ ^ 2 * (1 - ‖Θ 0‖ ^ 2) by
      rw [map_smul, norm_smul, mul_pow, norm_toHardyTwo_backwardShiftCLM_four_inner hΘ],
    norm_neg, norm_mul, norm_mul, norm_mul, norm_pow, norm_star,
    Complex.norm_real, Real.norm_of_nonneg h1sub]; ring

/-- Equality characterization for `cubicBound` (`Arxiv_NormBH4.tex:126`, `156-174`): equality
holds if and only if `f` is a constant multiple of the backward shift of an inner function. -/
theorem cubicBound_eq_iff (f : DiskHardySpace 4) :
    ‖hardyTwoInner (sqToHardyTwo f) (toHardyTwo (backwardShiftCLM 4 f))‖ ^ 2 =
        (1 / 2 : ℝ) * ‖toHardyTwo f‖ ^ 2 * (‖f‖ ^ 4 - ‖toHardyTwo f‖ ^ 4) ↔
      ∃ (μ : ℂ) (Θ : ℂ → ℂ) (hΘ : IsDiskInnerFunction Θ),
        f = μ • backwardShiftCLM 4 (innerToDiskHardy 4 Θ hΘ) := by
  constructor
  · intro heq; by_cases hf0 : f = 0
    · exact ⟨0, id, isDiskInnerFunction_id, by simp [hf0]⟩
    have hto_ne : toHardyTwo f ≠ 0 := fun h ↦ hf0 (toHardyTwo_injective (by simpa using h))
    obtain ⟨hu_memLp, hb_symm, hb0, hpos_hasSum⟩ := sq_norm_boundaryLp_four_spec f
    obtain ⟨w, hw_coeff, hw_norm⟩ := exists_diskHardyTwo_of_hasSum _ hpos_hasSum
    rw [cubicBound_inner_eq f hu_memLp hw_coeff] at heq
    have hprod_eq : ‖hardyTwoInner (toHardyTwo f) w‖ = ‖toHardyTwo f‖ * ‖w‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
        (by rw [mul_pow, hw_norm]; linarith)
    by_cases hw0 : w = 0
    · exact cubicBound_eq_of_w_eq_zero f hto_ne hu_memLp hw_coeff hb_symm hb0 hw0
    · exact cubicBound_eq_of_w_ne_zero f hto_ne hw0 hu_memLp hw_coeff hb_symm hb0 hprod_eq
  · rintro ⟨μ, Θ, hΘ, rfl⟩; exact cubicBound_eq_of_inner μ hΘ

end CubicBound

/-! ### Non-Contractivity and Sharp Upper Bound on $H^4(\mathbb{D})$ -/

section UpperBoundProof

private lemma norm_sqToHardyTwo_eq_sum (f : DiskHardySpace 4) (N : ℕ)
    (hvan : ∀ n : ℕ, N ≤ n → taylorCoeffCLM 2 n (sqToHardyTwo f) = 0) :
    ‖f‖ ^ 4 = ∑ n ∈ Finset.range N, ‖taylorCoeffCLM 2 n (sqToHardyTwo f)‖ ^ 2 := by
  rw [← norm_sqToHardyTwo_sq f]; exact (DiskHardySpace.parseval_diskHardySpace_two _).unique <|
    hasSum_sum_of_ne_finset_zero fun n hn ↦ by
      rw [hvan n (not_lt.mp (Finset.mem_range.not.mp hn)), norm_zero, zero_pow two_ne_zero]

/-- Non-contractivity of `backwardShiftCLM 4`: `1 < ‖backwardShiftCLM 4‖`. -/
theorem one_lt_norm_backwardShiftCLM_four : (1 : ℝ) < ‖backwardShiftCLM 4‖ := by
  let f0 : DiskHardySpace 4 := monomial 4 0 + (3 : ℂ) • monomial 4 1 - (9 / 2 : ℂ) • monomial 4 2
  have hsq_f0 : sqToHardyTwo f0 = monomial 2 0 + (6 : ℂ) • monomial 2 1 -
      (27 : ℂ) • monomial 2 3 + (81 / 4 : ℂ) • monomial 2 4 := by
    ext z hz; simp only [f0, sqToHardyTwo_apply_of_mem _ hz, DiskHardySpace.add_apply,
      DiskHardySpace.sub_apply, DiskHardySpace.smul_apply, monomial_apply_of_mem _ hz]; ring
  have hf0_norm4 : ‖f0‖ ^ 4 = 1 + 36 + 729 + 6561 / 16 := by
    have htc : ∀ n : ℕ, taylorCoeffCLM 2 n (sqToHardyTwo f0) = if n = 0 then 1 else
        if n = 1 then 6 else if n = 3 then -27 else if n = 4 then 81 / 4 else 0 := fun n ↦ by
      rw [hsq_f0, map_add, map_sub, map_add, map_smul, map_smul, map_smul]
      simp only [taylorCoeffCLM_monomial]; rcases n with _ | _ | _ | _ | _ | k <;> norm_num
    rw [norm_sqToHardyTwo_eq_sum f0 5 fun n hn ↦ by rw [htc n]; split_ifs <;> first | omega | rfl]
    simp_rw [htc]; norm_num [Finset.sum_range_succ]
  have hBf0 : backwardShiftCLM 4 f0 = (3 : ℂ) • monomial 4 0 - (9 / 2 : ℂ) • monomial 4 1 := by
    dsimp only [f0]; rw [map_sub, map_add, map_smul, map_smul, backwardShiftCLM_monomial_zero,
      backwardShiftCLM_monomial_succ, backwardShiftCLM_monomial_succ, zero_add]
  have hsq_Bf0 : sqToHardyTwo (backwardShiftCLM 4 f0) = (9 : ℂ) • monomial 2 0 -
      (27 : ℂ) • monomial 2 1 + (81 / 4 : ℂ) • monomial 2 2 := by
    ext z hz; simp only [hBf0, sqToHardyTwo_apply_of_mem _ hz, DiskHardySpace.add_apply,
      DiskHardySpace.sub_apply, DiskHardySpace.smul_apply, monomial_apply_of_mem _ hz]; ring
  have hBf0_norm4 : ‖backwardShiftCLM 4 f0‖ ^ 4 = 81 + 729 + 6561 / 16 := by
    have htc : ∀ n : ℕ, taylorCoeffCLM 2 n (sqToHardyTwo (backwardShiftCLM 4 f0)) =
        if n = 0 then 9 else if n = 1 then -27 else if n = 2 then 81 / 4 else 0 := fun n ↦ by
      rw [hsq_Bf0, map_add, map_sub, map_smul, map_smul, map_smul]
      simp only [taylorCoeffCLM_monomial]; rcases n with _ | _ | _ | k <;> norm_num
    rw [norm_sqToHardyTwo_eq_sum (backwardShiftCLM 4 f0) 3 fun n hn ↦ by
      rw [htc n]; split_ifs <;> first | omega | rfl]
    simp_rw [htc]; norm_num [Finset.sum_range_succ]
  have hf0_pos : 0 < ‖f0‖ :=
    norm_pos_iff.mpr fun h0 ↦ by rw [h0, norm_zero] at hf0_norm4; norm_num at hf0_norm4
  have hlt_norm : ‖f0‖ < ‖backwardShiftCLM 4 f0‖ := by
    by_contra! hle; linarith [pow_le_pow_left₀ (norm_nonneg _) hle 4]
  nlinarith [(backwardShiftCLM 4).le_opNorm f0]

/-- Exact rational-function SOS identity relating `Real.goldenRatio` to `(4r + 3r^2) /
((r + 1)^2 (2r + 1))` (`Arxiv_NormBH4.tex:233-244`). -/
theorem goldenRatio_upperBound_ratFun_identity (r : ℝ) :
    Real.goldenRatio * ((r + 1) ^ 2 * (2 * r + 1)) -
        ((r + 1) ^ 2 * (2 * r + 1) + (4 * r + 3 * r ^ 2)) =
      (r - (Real.goldenRatio - 1)) ^ 2 * (2 * (Real.goldenRatio - 1) * r + Real.goldenRatio) := by
  have hsq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
  revert hsq; generalize Real.goldenRatio = φ; intro hsq
  linear_combination (4 * r ^ 2 + (6 - 2 * φ) * r + (1 - φ)) * hsq

private lemma norm_eval_zero_le_one {f : DiskHardySpace 4} (hf : ‖f‖ = 1) : ‖f 0‖ ≤ 1 := by
  simpa [hf] using DiskHardySpace.norm_apply_le f (mem_ball_self zero_lt_one)

private lemma norm_add_monomial_pow_four_le (f : DiskHardySpace 4) (hf : ‖f‖ = 1)
    {a : ℂ} (ha : ‖a‖ ≤ 1) :
    ‖f + a • monomial 4 0‖ ^ 4 ≤
      1 + 4 * (star a * hardyTwoInner (sqToHardyTwo f) (toHardyTwo f)).re + 11 * ‖a‖ ^ 2 := by
  let o2 := monomial 2 0; let u := sqToHardyTwo f
  let v := (2 * a) • toHardyTwo f + (a ^ 2) • o2
  have hsq : sqToHardyTwo (f + a • monomial 4 0) = u + v := by
    dsimp only [u, v, o2]; rw [sqToHardyTwo_add, mulToHardyTwo_smul_right,
      mulToHardyTwo_monomial_zero_right, sqToHardyTwo_smul, sqToHardyTwo_monomial_zero,
      smul_smul, add_assoc]
  have hu_norm : ‖u‖ = 1 := by dsimp only [u]; rw [norm_sqToHardyTwo, hf, one_pow]
  have hto_le : ‖toHardyTwo f‖ ≤ 1 := (norm_toHardyTwo_le f).trans_eq hf
  have h_re_inner : 2 * (hardyTwoInner u v).re =
      4 * (star a * hardyTwoInner u (toHardyTwo f)).re + 2 * (star a ^ 2 * (f 0) ^ 2).re := by
    have hin : hardyTwoInner u v =
        2 * (star a * hardyTwoInner u (toHardyTwo f)) + star a ^ 2 * (f 0) ^ 2 := by
      dsimp only [v, o2]; rw [hardyTwoInner_add_right, hardyTwoInner_smul_right,
        hardyTwoInner_smul_right, hardyTwoInner_monomial_zero_right,
        sqToHardyTwo_apply_of_mem f (mem_ball_self zero_lt_one)]
      simp only [star_mul', star_ofNat, star_pow]; ring
    rw [hin, Complex.add_re, Complex.mul_re, Complex.mul_re]; simp; ring
  have h_rem1 : 2 * (star a ^ 2 * (f 0) ^ 2).re ≤ 2 * ‖a‖ ^ 2 := by
    have h2 : ‖star a ^ 2 * (f 0) ^ 2‖ ≤ ‖a‖ ^ 2 := by
      rw [norm_mul, norm_pow, norm_pow, norm_star]; exact mul_le_of_le_one_right (sq_nonneg _)
        (pow_le_one₀ (norm_nonneg _) (norm_eval_zero_le_one hf))
    linarith [Complex.re_le_norm (star a ^ 2 * (f 0) ^ 2)]
  have hv_norm : ‖v‖ ≤ 3 * ‖a‖ := (norm_add_le _ _).trans <| by
    have h1 : ‖(2 * a) • toHardyTwo f‖ ≤ 2 * ‖a‖ := by
      rw [norm_smul, norm_mul, Complex.norm_ofNat]
      simpa using mul_le_mul_of_nonneg_left hto_le (by positivity : 0 ≤ 2 * ‖a‖)
    have h2 : ‖(a ^ 2) • o2‖ ≤ ‖a‖ := by
      rw [norm_smul, norm_pow, DiskHardySpace.norm_monomial, mul_one, sq]
      exact mul_le_of_le_one_right (norm_nonneg a) ha
    linarith
  have hv_sq : ‖v‖ ^ 2 ≤ 9 * ‖a‖ ^ 2 := by nlinarith [norm_nonneg v, norm_nonneg a]
  rw [← norm_sqToHardyTwo_sq, hsq, norm_add_sq_eq_hardyTwoInner, hu_norm, one_pow, h_re_inner]
  linarith

private lemma norm_sq_sub_real_zero_expand (f : DiskHardySpace 4) (hf : ‖f‖ = 1)
    {x : ℝ} (hf0 : f 0 = (x : ℂ)) :
    ‖backwardShiftCLM 4 f‖ ^ 4 =
      1 - 4 * x * (hardyTwoInner (sqToHardyTwo f) (toHardyTwo f)).re +
        4 * x ^ 2 * ‖toHardyTwo (backwardShiftCLM 4 f)‖ ^ 2 + 3 * x ^ 4 := by
  let o2 := monomial 2 0; let u := sqToHardyTwo f; let v := toHardyTwo f
  let c2x : ℂ := ((2 * x : ℝ) : ℂ); let cx2 : ℂ := ((x ^ 2 : ℝ) : ℂ)
  have hdecomp : sqToHardyTwo (f - (x : ℂ) • monomial 4 0) = (u - c2x • v) + cx2 • o2 := by
    dsimp only [u, v, o2, c2x, cx2]; rw [sqToHardyTwo_sub, mulToHardyTwo_smul_right,
      mulToHardyTwo_monomial_zero_right, sqToHardyTwo_smul, sqToHardyTwo_monomial_zero,
      smul_smul]; push_cast; rfl
  have hnorm_v : ‖v‖ ^ 2 = x ^ 2 + ‖toHardyTwo (backwardShiftCLM 4 f)‖ ^ 2 := by
    have hv := norm_sq_eq_eval_zero_sq_add_backwardShiftCLM_sq v; dsimp only [v] at hv ⊢
    rwa [toHardyTwo_apply_of_mem f (mem_ball_self zero_lt_one), hf0, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, ← toHardyTwo_backwardShiftCLM] at hv
  have h1 : hardyTwoInner u u = 1 := by rw [hardyTwoInner_self, norm_sqToHardyTwo, hf]; simp
  have h2 : hardyTwoInner v v = ((x ^ 2 + ‖toHardyTwo (backwardShiftCLM 4 f)‖ ^ 2 : ℝ) : ℂ) := by
    rw [hardyTwoInner_self, hnorm_v]
  have h3 : hardyTwoInner o2 o2 = 1 := by
    simp [o2, hardyTwoInner_self, DiskHardySpace.norm_monomial]
  have h21 : hardyTwoInner v u = star (hardyTwoInner u v) := (hardyTwoInner_conj_symm u v).symm
  have h13 : hardyTwoInner u o2 = cx2 := by
    dsimp only [u, o2, cx2]; rw [hardyTwoInner_monomial_zero_right,
      sqToHardyTwo_apply_of_mem f (mem_ball_self zero_lt_one), hf0]; push_cast; rfl
  have h31 : hardyTwoInner o2 u = cx2 := by
    rw [← hardyTwoInner_conj_symm, h13, Complex.star_def]; exact Complex.conj_ofReal (x ^ 2)
  have h23 : hardyTwoInner v o2 = (x : ℂ) := by
    dsimp only [v, o2]; rw [hardyTwoInner_monomial_zero_right,
      toHardyTwo_apply_of_mem f (mem_ball_self zero_lt_one), hf0]
  have h32 : hardyTwoInner o2 v = (x : ℂ) := by
    rw [← hardyTwoInner_conj_symm, h23, Complex.star_def, Complex.conj_ofReal]
  rw [norm_backwardShiftCLM_eq, hf0, ← norm_sqToHardyTwo_sq (f - (x : ℂ) • monomial 4 0),
    ← Complex.ofReal_re (‖sqToHardyTwo (f - (x : ℂ) • monomial 4 0)‖ ^ 2),
    ← hardyTwoInner_self, hdecomp]
  simp only [hardyTwoInner_add_left, hardyTwoInner_add_right, hardyTwoInner_sub_left,
    hardyTwoInner_sub_right, hardyTwoInner_smul_left, hardyTwoInner_smul_right, h1, h2, h3,
    h21, h13, h31, h23, h32, Complex.star_def, c2x, cx2, Complex.add_re, Complex.sub_re,
    Complex.mul_re, Complex.one_re, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
    Complex.conj_im]; ring

private lemma exists_normalized_maximizing_seq :
    ∃ fn : ℕ → DiskHardySpace 4,
      (∀ n : ℕ, ‖fn n‖ = 1) ∧ (∀ n : ℕ, fn n 0 = ((‖fn n 0‖ : ℝ) : ℂ)) ∧
      Tendsto (fun n : ℕ ↦ ‖backwardShiftCLM 4 (fn n)‖) atTop (𝓝 ‖backwardShiftCLM 4‖) := by
  let B := backwardShiftCLM 4; let M : ℝ := ‖B‖
  have hM_gt : 1 < M := one_lt_norm_backwardShiftCLM_four
  have hex : ∀ n : ℕ, ∃ f : DiskHardySpace 4,
      ‖f‖ = 1 ∧ f 0 = ((‖f 0‖ : ℝ) : ℂ) ∧ M - 1 / ((n : ℝ) + 2) < ‖B f‖ := fun n ↦ by
    have hr_nn : 0 ≤ M - 1 / ((n : ℝ) + 2) :=
      sub_nonneg.mpr <| ((div_le_one (by positivity)).mpr (by linarith)).trans hM_gt.le
    obtain ⟨y, hy⟩ := B.exists_mul_lt_of_lt_opNorm hr_nn
      (sub_lt_self M (by positivity : 0 < 1 / ((n : ℝ) + 2)))
    have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr fun h0 ↦ by
      subst h0; simp only [map_zero, norm_zero, mul_zero, lt_self_iff_false] at hy
    let g : DiskHardySpace 4 := (‖y‖⁻¹ : ℂ) • y
    have hg_norm : ‖g‖ = 1 := by dsimp only [g]; rw [norm_smul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hy_pos.le, inv_mul_cancel₀ hy_pos.ne']
    have hg_B : M - 1 / ((n : ℝ) + 2) < ‖B g‖ := by
      dsimp only [g]; rw [map_smul, norm_smul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hy_pos.le, inv_mul_eq_div, lt_div_iff₀ hy_pos]; exact hy
    let u : ℂ := if g 0 = 0 then 1 else ((‖g 0‖ : ℂ) / g 0)
    have hu_norm : ‖u‖ = 1 := by
      dsimp only [u]; split_ifs with h0
      · exact norm_one
      · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
          div_self (norm_ne_zero_iff.mpr h0)]
    refine ⟨u • g, by rw [norm_smul, hu_norm, hg_norm, mul_one], ?_,
      by rwa [map_smul, norm_smul, hu_norm, one_mul]⟩
    dsimp only [u]; rw [DiskHardySpace.smul_apply]; split_ifs with h0
    · simp [h0]
    · rw [div_mul_cancel₀ _ h0, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  choose fn hfn_norm hfn_zero hfn_B using hex; refine ⟨fn, hfn_norm, hfn_zero, ?_⟩
  have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, add_assoc]; norm_num
  have hlo : Tendsto (fun n : ℕ ↦ M - 1 / ((n : ℝ) + 2)) atTop (𝓝 M) := by
    simpa using tendsto_const_nhds.sub h1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
    (fun n ↦ (hfn_B n).le) fun n ↦ (B.le_opNorm (fn n)).trans_eq (by rw [hfn_norm n, mul_one])

private lemma variational_orthogonality_limit {g : ℕ → DiskHardySpace 4}
    (hg_norm : ∀ n : ℕ, ‖g n‖ = 1) {L : ℂ} (hL_mem : L ∈ Metric.closedBall (0 : ℂ) 1)
    (hB_sub_lim : Tendsto (fun n : ℕ ↦ ‖backwardShiftCLM 4 (g n)‖ ^ 4)
      atTop (𝓝 (‖backwardShiftCLM 4‖ ^ 4)))
    (hL_lim : Tendsto (fun n : ℕ ↦
      hardyTwoInner (sqToHardyTwo (g n)) (toHardyTwo (g n))) atTop (𝓝 L)) : L = 0 := by
  let B := backwardShiftCLM 4; let M : ℝ := ‖B‖
  have hM_pos : 0 < M := zero_lt_one.trans one_lt_norm_backwardShiftCLM_four
  let LSeq : ℕ → ℂ := fun n ↦ hardyTwoInner (sqToHardyTwo (g n)) (toHardyTwo (g n))
  have hineq : ∀ a : ℂ, ‖a‖ ≤ 1 → 0 ≤ 4 * (star a * L).re + 11 * ‖a‖ ^ 2 := fun a ha ↦ by
    have hpt : ∀ n : ℕ, ‖B (g n)‖ ^ 4 ≤
        M ^ 4 * (1 + 4 * (star a * LSeq n).re + 11 * ‖a‖ ^ 2) := fun n ↦ by
      have hBinv : B (g n) = B (g n + a • monomial 4 0) := by
        dsimp only [B]; rw [map_add, map_smul, backwardShiftCLM_monomial_zero, smul_zero, add_zero]
      have hpow4 : ‖B (g n)‖ ^ 4 ≤ M ^ 4 * ‖g n + a • monomial 4 0‖ ^ 4 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hBinv ▸ B.le_opNorm _) 4
      exact hpow4.trans (mul_le_mul_of_nonneg_left
        (norm_add_monomial_pow_four_le (g n) (hg_norm n) ha) (by positivity))
    have hre : Tendsto (fun n ↦ (star a * LSeq n).re) atTop (𝓝 (star a * L).re) :=
      (Complex.continuous_re.tendsto _).comp (tendsto_const_nhds.mul hL_lim)
    have hrhs_lim : Tendsto (fun n : ℕ ↦ M ^ 4 * (1 + 4 * (star a * LSeq n).re + 11 * ‖a‖ ^ 2))
        atTop (𝓝 (M ^ 4 * (1 + 4 * (star a * L).re + 11 * ‖a‖ ^ 2))) :=
      tendsto_const_nhds.mul
        ((tendsto_const_nhds.add (tendsto_const_nhds.mul hre)).add tendsto_const_nhds)
    have hlim_le := le_of_tendsto_of_tendsto hB_sub_lim hrhs_lim (Eventually.of_forall hpt)
    linarith [le_of_mul_le_mul_left (by linarith :
      M ^ 4 * 1 ≤ M ^ 4 * (1 + 4 * (star a * L).re + 11 * ‖a‖ ^ 2)) (pow_pos hM_pos 4)]
  let a0 : ℂ := ((-1 / 12 : ℝ) : ℂ) * L
  have ha0_norm : ‖a0‖ ≤ 1 := by
    have hL : ‖L‖ ≤ 1 := by simpa [mem_closedBall_zero_iff] using hL_mem
    dsimp only [a0]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]; norm_num; linarith
  have hre_a0 : (star a0 * L).re = -(1 / 12 : ℝ) * ‖L‖ ^ 2 := by
    dsimp only [a0]; rw [star_mul', Complex.star_def, Complex.conj_ofReal, mul_assoc,
      ← Complex.star_def, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, Complex.ofReal_re]; ring
  have hnorm_a0 : ‖a0‖ ^ 2 = (1 / 144 : ℝ) * ‖L‖ ^ 2 := by
    dsimp only [a0]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]; norm_num
  have ha0_ineq := hineq a0 ha0_norm; rw [hre_a0, hnorm_a0] at ha0_ineq
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg L] : ‖L‖ = 0)

private lemma upperBound_algebraic_step {x s M : ℝ} (hx_nn : 0 ≤ x) (hs_nn : 0 ≤ s)
    (hM_gt : 1 < M) (hM4_eq : M ^ 4 = 1 + 4 * x ^ 2 * s + 3 * x ^ 4)
    (hcubic_lim : x ^ 2 * (x ^ 2 + 2 * s) ^ 2 ≤ (s / 2) * (M ^ 4 - s ^ 2)) :
    M ^ 4 ≤ Real.goldenRatio := by
  have haux3 : 2 * x ^ 6 + 5 * x ^ 4 * s + 4 * x ^ 2 * s ^ 2 + s ^ 3 ≤ s := by
    rw [hM4_eq] at hcubic_lim; linarith
  have hx_pos : 0 < x := lt_of_le_of_ne hx_nn fun hx0 ↦ by
    rw [← hx0] at hM4_eq; linarith [one_lt_pow₀ hM_gt (by norm_num : 4 ≠ 0)]
  have hs_pos : 0 < s :=
    by nlinarith [sq_nonneg x, sq_nonneg s, show (0 : ℝ) < 2 * x ^ 6 by positivity]
  let r : ℝ := x ^ 2 / s; have hr_pos : 0 < r := div_pos (sq_pos_of_pos hx_pos) hs_pos
  have hx2_eq : x ^ 2 = r * s := by dsimp only [r]; field_simp [hs_pos.ne']
  have h_s2_bound : s ^ 2 * ((r + 1) ^ 2 * (2 * r + 1)) ≤ 1 := by
    have hfactor : s * (s ^ 2 * ((r + 1) ^ 2 * (2 * r + 1))) =
        2 * x ^ 6 + 5 * x ^ 4 * s + 4 * x ^ 2 * s ^ 2 + s ^ 3 := by
      rw [show x ^ 6 = (x ^ 2) ^ 3 by ring, show x ^ 4 = (x ^ 2) ^ 2 by ring, hx2_eq]; ring
    exact le_of_mul_le_mul_left (by rw [hfactor]; linarith :
      s * (s ^ 2 * ((r + 1) ^ 2 * (2 * r + 1))) ≤ s * 1) hs_pos
  have hden_pos : 0 < (r + 1) ^ 2 * (2 * r + 1) := by positivity
  have hmul := mul_le_mul_of_nonneg_right h_s2_bound (by positivity : 0 ≤ 4 * r + 3 * r ^ 2)
  have hM4_mul : M ^ 4 * ((r + 1) ^ 2 * (2 * r + 1)) =
      (r + 1) ^ 2 * (2 * r + 1) + s ^ 2 * ((r + 1) ^ 2 * (2 * r + 1)) * (4 * r + 3 * r ^ 2) := by
    rw [hM4_eq, show x ^ 4 = (x ^ 2) ^ 2 by ring, hx2_eq]; ring
  have hsos_nn : 0 ≤ (r - (Real.goldenRatio - 1)) ^ 2 *
      (2 * (Real.goldenRatio - 1) * r + Real.goldenRatio) :=
    mul_nonneg (sq_nonneg _) (by nlinarith [one_lt_goldenRatio, Real.goldenRatio_pos])
  exact le_of_mul_le_mul_right (by linarith [goldenRatio_upperBound_ratFun_identity r] :
    M ^ 4 * ((r + 1) ^ 2 * (2 * r + 1)) ≤ Real.goldenRatio * ((r + 1) ^ 2 * (2 * r + 1)))
    hden_pos

/-- Sharp $H^4$ upper bound (`thm:UpperBound`, `Arxiv_NormBH4.tex:176-245`):
`‖backwardShiftCLM 4‖ ^ 4 ≤ Real.goldenRatio`. -/
theorem upperBound_norm_backwardShiftCLM_four :
    ‖backwardShiftCLM 4‖ ^ 4 ≤ Real.goldenRatio := by
  let B := backwardShiftCLM 4; let M : ℝ := ‖B‖
  obtain ⟨fn, hfn_norm, hfn_zero, hfn_lim⟩ := exists_normalized_maximizing_seq
  let xSeq : ℕ → ℝ := fun n ↦ ‖fn n 0‖; let sSeq : ℕ → ℝ := fun n ↦ ‖toHardyTwo (B (fn n))‖ ^ 2
  let LSeq : ℕ → ℂ := fun n ↦ hardyTwoInner (sqToHardyTwo (fn n)) (toHardyTwo (fn n))
  let K : Set (ℝ × ℝ × ℂ) := Set.Icc 0 1 ×ˢ (Set.Icc 0 1 ×ˢ Metric.closedBall (0 : ℂ) 1)
  have htriple_mem : ∀ n : ℕ, (xSeq n, sSeq n, LSeq n) ∈ K := fun n ↦ by
    have hto : ‖toHardyTwo (fn n)‖ ≤ 1 := (norm_toHardyTwo_le (fn n)).trans_eq (hfn_norm n)
    refine ⟨⟨norm_nonneg _, norm_eval_zero_le_one (hfn_norm n)⟩, ⟨⟨sq_nonneg _, ?_⟩, ?_⟩⟩
    · have hv := norm_sq_eq_eval_zero_sq_add_backwardShiftCLM_sq (toHardyTwo (fn n))
      rw [← toHardyTwo_backwardShiftCLM] at hv
      nlinarith [norm_nonneg (toHardyTwo (fn n)), sq_nonneg ‖(toHardyTwo (fn n)) 0‖]
    · rw [mem_closedBall_zero_iff]
      have hcs := norm_hardyTwoInner_le (sqToHardyTwo (fn n)) (toHardyTwo (fn n))
      rw [norm_sqToHardyTwo, hfn_norm n, one_pow, one_mul] at hcs; exact hcs.trans hto
  obtain ⟨⟨x, s, L⟩, hmemK, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_closedBall 0 1))).tendsto_subseq htriple_mem
  have hs_lim : Tendsto (fun n ↦ sSeq (φ n)) atTop (𝓝 s) :=
    (continuous_fst.comp continuous_snd).tendsto _ |>.comp hφ_lim
  have hL_lim : Tendsto (fun n ↦ LSeq (φ n)) atTop (𝓝 L) :=
    (continuous_snd.comp continuous_snd).tendsto _ |>.comp hφ_lim
  have hB_sub_lim : Tendsto (fun n ↦ ‖B (fn (φ n))‖ ^ 4) atTop (𝓝 (M ^ 4)) :=
    ((continuous_pow 4).tendsto M).comp (hfn_lim.comp hφ_mono.tendsto_atTop)
  have hL_eq_zero : L = 0 :=
    variational_orthogonality_limit (fun n ↦ hfn_norm (φ n)) hmemK.2.2 hB_sub_lim hL_lim
  have hM4_eq : M ^ 4 = 1 + 4 * x ^ 2 * s + 3 * x ^ 4 := by
    have hc : Continuous (fun p : ℝ × ℝ × ℂ ↦
        1 - 4 * p.1 * p.2.2.re + 4 * p.1 ^ 2 * p.2.1 + 3 * p.1 ^ 4) := by fun_prop
    have heq := tendsto_nhds_unique hB_sub_lim (((hc.tendsto (x, s, L)).comp hφ_lim).congr
      fun n ↦ (norm_sq_sub_real_zero_expand (fn (φ n)) (hfn_norm (φ n)) (hfn_zero (φ n))).symm)
    rwa [hL_eq_zero, Complex.zero_re, mul_zero, sub_zero] at heq
  have hcubic_lim : x ^ 2 * (x ^ 2 + 2 * s) ^ 2 ≤ (s / 2) * (M ^ 4 - s ^ 2) := by
    have hpt : ∀ n : ℕ,
        ‖LSeq (φ n) - (xSeq (φ n) : ℂ) ^ 3 - 2 * (xSeq (φ n) : ℂ) * (sSeq (φ n) : ℂ)‖ ^ 2 ≤
          (1 / 2 : ℝ) * sSeq (φ n) * (‖B (fn (φ n))‖ ^ 4 - sSeq (φ n) ^ 2) := fun n ↦ by
      have hc := cubicBound (B (fn (φ n))); have hdec := hardyTwoInner_sq_self_eq (fn (φ n))
      rw [hfn_zero (φ n), Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        hardyTwoInner_forwardShiftCLM_left, ← toHardyTwo_backwardShiftCLM] at hdec
      rw [show hardyTwoInner (sqToHardyTwo (B (fn (φ n)))) (toHardyTwo (B (B (fn (φ n))))) =
          LSeq (φ n) - (xSeq (φ n) : ℂ) ^ 3 - 2 * (xSeq (φ n) : ℂ) * (sSeq (φ n) : ℂ) by
        dsimp only [LSeq, xSeq, sSeq, B] at *; push_cast at hdec ⊢; linear_combination -hdec]
        at hc
      dsimp only [sSeq]
      rwa [← show ‖toHardyTwo (B (fn (φ n)))‖ ^ 4 = sSeq (φ n) ^ 2 by dsimp only [sSeq]; ring]
    have hc1 : Continuous (fun p : ℝ × ℝ × ℂ ↦
        ‖p.2.2 - (p.1 : ℂ) ^ 3 - 2 * (p.1 : ℂ) * (p.2.1 : ℂ)‖ ^ 2) := by fun_prop
    have hlim := le_of_tendsto_of_tendsto ((hc1.tendsto (x, s, L)).comp hφ_lim)
      ((tendsto_const_nhds.mul hs_lim).mul (hB_sub_lim.sub (hs_lim.pow 2)))
      (Eventually.of_forall hpt)
    rw [hL_eq_zero, zero_sub, show ‖-(x : ℂ) ^ 3 - 2 * (x : ℂ) * (s : ℂ)‖ ^ 2 =
        x ^ 2 * (x ^ 2 + 2 * s) ^ 2 by
      rw [show -(x : ℂ) ^ 3 - 2 * (x : ℂ) * (s : ℂ) = ((-(x ^ 3 + 2 * x * s) : ℝ) : ℂ) by
        push_cast; ring, Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring] at hlim
    linarith
  exact upperBound_algebraic_step hmemK.1.1 hmemK.2.1.1 one_lt_norm_backwardShiftCLM_four
    hM4_eq hcubic_lim

/-- Pointwise $H^4$ upper bound (`thm:UpperBound`, `Arxiv_NormBH4.tex:176-181`):
`‖backwardShiftCLM 4 f‖ ^ 4 ≤ Real.goldenRatio * ‖f‖ ^ 4`. -/
theorem norm_backwardShiftCLM_four_pow_le (f : DiskHardySpace 4) :
    ‖backwardShiftCLM 4 f‖ ^ 4 ≤ Real.goldenRatio * ‖f‖ ^ 4 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) ((backwardShiftCLM 4).le_opNorm f) 4).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right upperBound_norm_backwardShiftCLM_four (by positivity)

/-- Operator-norm upper bound `‖backwardShiftCLM 4‖ ≤ Real.goldenRatio ^ (1 / 4 : ℝ)`
(`thm:UpperBound`). -/
theorem norm_backwardShiftCLM_four_le :
    ‖backwardShiftCLM 4‖ ≤ Real.goldenRatio ^ (1 / 4 : ℝ) := by
  have h1 : ‖backwardShiftCLM 4‖ = (‖backwardShiftCLM 4‖ ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_mul (norm_nonneg _), show (4 : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one]
  have h2 : ‖backwardShiftCLM 4‖ ^ (4 : ℝ) ≤ Real.goldenRatio := by
    have hr : ‖backwardShiftCLM 4‖ ^ (4 : ℝ) = ‖backwardShiftCLM 4‖ ^ (4 : ℕ) := by
      simpa only [Nat.cast_ofNat] using Real.rpow_natCast ‖backwardShiftCLM 4‖ 4
    rw [hr]; exact upperBound_norm_backwardShiftCLM_four
  rw [h1]; exact Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) h2 (by norm_num)

end UpperBoundProof

end Papers.arxiv_2605_10469
