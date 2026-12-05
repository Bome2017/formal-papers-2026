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
public import Papers.arxiv_2605_10469.UpperBound
public import Papers.arxiv_2605_10469.Extremals
public import Papers.arxiv_2605_10469.EssentialNorm
public import PaperLib.Analysis.Complex.DiskSpace.Basic
public import PaperLib.Analysis.Complex.DiskSpace.RadialDensity
public import Mathlib.Analysis.Fourier.AddCircle

import PaperLib.Analysis.Complex.DiskSpace.QuasiHardy
import PaperLib.Analysis.Complex.DiskSpace.QuasiRadialLimit
import PaperLib.Analysis.Complex.PolydiskHardy.Basic
import PaperLib.Analysis.UnconditionalBasisRigidity.PolydiscHardyCore
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Fourier.Uniqueness

/-!
# Essential Norm, Iterates of $B$, and the $H^4$ Riesz Projection

Formalization of Section 4 (`sec:ConcludingRemarks`, `Arxiv_NormBH4.tex:320-342`) of
`arXiv:2605.10469v1`: Corollary 4.1 (`essentialNorm_backwardShiftCLM_four`), monotonicity of
`‖B^n‖_p`, the Hollenbeck–Verbitsky SOS bound and Corollary 4.2, construction and exact norm
`‖P_+‖_4 = √2` of `rieszProjectionFour`, and `‖B^n‖_4 → √2`.

## Source correspondence
* §4 (pp. 7–8, `Arxiv_NormBH4.tex:322-340`): all exported theorems below.
-/

public section

open Complex Filter MeasureTheory Metric Set Topology PolydiscHardyCore
open scoped ENNReal NNReal Real ComplexConjugate

namespace Papers.arxiv_2605_10469

open DiskHardySpace (monomial taylorCoeffCLM boundaryLp taylorCoeffCLM_monomial
  taylorCoeffCLM_eq_iteratedDeriv fourierCoeff_boundaryLp_nat fourierCoeff_boundaryLp_neg
  monomial_apply_of_mem norm_monomial dense_span_monomial ext_of_taylorCoeffCLM_eq)

/-! ### Corollary 4.1 and Monotonicity of Iterate Norms -/

section CorollaryAndMonotonicity

/-- Essential norm of `backwardShiftCLM 4` on `DiskHardySpace 4` (`Arxiv_NormBH4.tex:324-326`):
`(backwardShiftCLM 4).essentialNorm = Real.goldenRatio ^ (1 / 4 : ℝ)`. -/
theorem essentialNorm_backwardShiftCLM_four :
    (backwardShiftCLM 4).essentialNorm = Real.goldenRatio ^ (1 / 4 : ℝ) := by
  rw [essentialNorm_backwardShiftCLM 4, norm_backwardShiftCLM_four]

/-- Monotonicity of iterate norms `‖backwardShiftCLM p ^ n‖` (`1 ≤ p`, `Arxiv_NormBH4.tex:328`). -/
theorem norm_backwardShiftCLM_pow_mono (p : ℝ) [Fact (1 ≤ p)] (n : ℕ) :
    ‖backwardShiftCLM p ^ n‖ ≤ ‖backwardShiftCLM p ^ (n + 1)‖ := calc
  ‖backwardShiftCLM p ^ n‖ = ‖(backwardShiftCLM p ^ (n + 1)).comp (forwardShiftCLM p)‖ := by
    rw [backwardShiftCLM_pow_succ_comp_forwardShiftCLM]
  _ ≤ ‖backwardShiftCLM p ^ (n + 1)‖ * ‖forwardShiftCLM p‖ := ContinuousLinearMap.opNorm_comp_le _ _
  _ = ‖backwardShiftCLM p ^ (n + 1)‖ := by rw [norm_forwardShiftCLM, mul_one]

/-- Every positive iterate of `backwardShiftCLM p` has norm at least `‖backwardShiftCLM p‖`. -/
theorem le_norm_backwardShiftCLM_pow {p : ℝ} [Fact (1 ≤ p)] {n : ℕ} (hn : 1 ≤ n) :
    ‖backwardShiftCLM p‖ ≤ ‖backwardShiftCLM p ^ n‖ := by
  simpa only [pow_one] using (monotone_nat_of_le_succ (norm_backwardShiftCLM_pow_mono p)) hn

end CorollaryAndMonotonicity

/-! ### Algebraic Hollenbeck–Verbitsky SOS Bound and Uniform Iterate Estimate -/

section AlgebraicSOSBound

private noncomputable abbrev bd4 (f : DiskHardySpace 4) : AddCircle (1 : ℝ) → ℂ :=
  (boundaryLp 4 f : AddCircle (1 : ℝ) → ℂ)
private noncomputable abbrev Lp4 := Lp ℂ (ENNReal.ofReal 4) unitCircleMeasure

private lemma rpow_four_eq_pow_four (x : ℝ) : x ^ (4 : ℝ) = x ^ (4 : ℕ) := by
  rw [← Real.rpow_natCast x 4]; norm_num
private lemma sqrt_two_pow_four : (Real.sqrt 2) ^ 4 = 4 := by
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (by norm_num)]; norm_num
private lemma taylorCoeffCLM_zero_eq_apply (p : ℝ) [Fact (1 ≤ p)] (f : DiskHardySpace p) :
    taylorCoeffCLM p 0 f = f 0 := by rw [taylorCoeffCLM_eq_iteratedDeriv, iteratedDeriv_zero]; simp
private lemma star_lp_sub (u v : Lp4) : star (u - v) = star u - star v := Lp.ext <| by
  filter_upwards [Lp.coeFn_star (u - v), Lp.coeFn_star u, Lp.coeFn_star v, Lp.coeFn_sub u v,
    Lp.coeFn_sub (star u) (star v)] with θ a b c d e
  rw [a, Pi.star_apply, d, Pi.sub_apply, star_sub, e, Pi.sub_apply, b, Pi.star_apply,
    c, Pi.star_apply]
private lemma star_lp_ofReal_smul (r : ℝ) (u : Lp4) : star ((r : ℂ) • u) = (r : ℂ) • star u :=
  Lp.ext <| by
    filter_upwards [Lp.coeFn_star ((r : ℂ) • u), Lp.coeFn_star u, Lp.coeFn_smul (r : ℂ) u,
      Lp.coeFn_smul (r : ℂ) (star u)] with θ a b c d
    rw [a, Pi.star_apply, c, Pi.smul_apply, smul_eq_mul, star_mul', Complex.star_def,
      Complex.conj_ofReal, ← Complex.star_def, d, Pi.smul_apply, smul_eq_mul, b, Pi.star_apply]
private lemma integrable_norm_pow_four {g : AddCircle (1 : ℝ) → ℂ}
    (hg : MemLp g (ENNReal.ofReal 4) unitCircleMeasure) :
    Integrable (fun θ ↦ ‖g θ‖ ^ 4) unitCircleMeasure := by
  simpa only [rpow_four_eq_pow_four, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 4)] using
    hg.integrable_norm_rpow (ENNReal.ofReal_pos.mpr (by norm_num)).ne' ENNReal.ofReal_ne_top
private lemma norm_lp_four_pow_four (Q : Lp4) :
    ‖Q‖ ^ 4 = ∫ θ, ‖(Q : AddCircle (1 : ℝ) → ℂ) θ‖ ^ 4 ∂unitCircleMeasure := by
  have hmem := Lp.memLp Q; set f := (Q : AddCircle (1 : ℝ) → ℂ)
  have hfi : Integrable (fun θ ↦ ‖f θ‖ ^ (4 : ℝ)) unitCircleMeasure := by
    simpa only [rpow_four_eq_pow_four] using integrable_norm_pow_four hmem
  have hlint : ∫⁻ θ, ‖f θ‖ₑ ^ (4 : ℝ) ∂unitCircleMeasure =
      ENNReal.ofReal (∫ θ, ‖f θ‖ ^ (4 : ℝ) ∂unitCircleMeasure) := by
    rw [ofReal_integral_eq_lintegral_ofReal hfi (Eventually.of_forall fun _ ↦ by positivity)]
    exact lintegral_congr fun θ ↦ by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
  rw [Lp.norm_def, eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
      ENNReal.ofReal_ne_top hmem.aestronglyMeasurable, eLpNorm', ENNReal.toReal_ofReal
      (by norm_num), ← ENNReal.toReal_rpow, ← rpow_four_eq_pow_four,
    ← Real.rpow_mul ENNReal.toReal_nonneg, one_div_mul_cancel (by norm_num : (4 : ℝ) ≠ 0),
    Real.rpow_one, hlint, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ by positivity)]
  simp_rw [rpow_four_eq_pow_four]
private lemma norm_star_lp (u : Lp4) : ‖star u‖ = ‖u‖ :=
  (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by norm_num : 4 ≠ 0)).mp <| by
    rw [norm_lp_four_pow_four, norm_lp_four_pow_four]
    exact integral_congr_ae ((Lp.coeFn_star u).mono fun θ hθ ↦ by dsimp only; rw [hθ]; simp)
private lemma norm_diskHardyFour_pow_four (f : DiskHardySpace 4) :
    ‖f‖ ^ 4 = ∫ θ, ‖bd4 f θ‖ ^ 4 ∂unitCircleMeasure := by
  rw [← (boundaryLp 4).norm_map f, norm_lp_four_pow_four]
private lemma sos_identity (x w : ℂ) :
    4 * ‖x + w‖ ^ 4 - ‖x‖ ^ 4 + 4 * (x ^ 2 * (star w) ^ 2).re =
      (2 * ‖x + w‖ ^ 2 - ‖x‖ ^ 2) ^ 2 + 2 * (2 * (x * star w).re + ‖x‖ ^ 2) ^ 2 := by
  rw [show ‖x + w‖ ^ 4 = (‖x + w‖ ^ 2) ^ 2 by ring, show ‖x‖ ^ 4 = (‖x‖ ^ 2) ^ 2 by ring,
    ← Complex.normSq_eq_norm_sq (x + w), ← Complex.normSq_eq_norm_sq x]
  simp only [Complex.normSq_apply, Complex.star_def, Complex.add_re, Complex.add_im,
    Complex.conj_re, Complex.conj_im, Complex.mul_re, Complex.mul_im, sq]; ring
private lemma integral_sq_mul_anti_eq_zero (A B_anti : DiskHardySpace 4) (hB0 : B_anti 0 = 0) :
    ∫ θ, bd4 A θ ^ 2 * bd4 B_anti θ ^ 2 ∂unitCircleMeasure = 0 := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hmem (u : DiskHardySpace 2) : MemLp (boundaryLp 2 u : AddCircle (1 : ℝ) → ℂ) 2
      (@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩) := by
    rw [← unitCircleMeasure_def, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]; exact Lp.memLp _
  have hae (u : DiskHardySpace 4) : (fun θ ↦ bd4 u θ ^ 2) =ᵐ[@AddCircle.haarAddCircle 1
      ⟨zero_lt_one⟩] (boundaryLp 2 (sqToHardyTwo u) : AddCircle (1 : ℝ) → ℂ) :=
    unitCircleMeasure_def ▸ (boundaryLp_sqToHardyTwo_ae_eq u).symm
  have hA_fc : ∀ m < (0 : ℤ), fourierCoeff (fun θ ↦ bd4 A θ ^ 2) m = 0 := fun m hm ↦ by
    rw [fourierCoeff_congr_ae (hae A)]; exact fourierCoeff_boundaryLp_neg 2 hm (sqToHardyTwo A)
  have hB_fc : ∀ m < (1 : ℤ), fourierCoeff (fun θ ↦ bd4 B_anti θ ^ 2) m = 0 := fun m hm ↦ by
    rw [fourierCoeff_congr_ae (hae B_anti)]
    rcases lt_or_eq_of_le (by omega : m ≤ 0) with hm_neg | rfl
    · exact fourierCoeff_boundaryLp_neg 2 hm_neg (sqToHardyTwo B_anti)
    · rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) by rfl, fourierCoeff_boundaryLp_nat,
        taylorCoeffCLM_zero_eq_apply, sqToHardyTwo_apply_of_mem _ (mem_ball_self zero_lt_one),
        hB0, zero_pow two_ne_zero]
  simpa [fourierCoeff, unitCircleMeasure_def] using
    ((hmem (sqToHardyTwo A)).ae_eq (hae A).symm).fourierCoeff_mul_eq_zero_of_lt_add
      ((hmem (sqToHardyTwo B_anti)).ae_eq (hae B_anti).symm) hA_fc hB_fc (n := 0) (by omega)
private lemma norm_le_sqrt_two_mul_norm_add_star (A B_anti : DiskHardySpace 4)
    (hB0 : B_anti 0 = 0) :
    ‖A‖ ≤ Real.sqrt 2 * ‖boundaryLp 4 A + star (boundaryLp 4 B_anti)‖ := by
  set Q := boundaryLp 4 A + star (boundaryLp 4 B_anti)
  have hQ_ae : (Q : AddCircle (1 : ℝ) → ℂ) =ᵐ[unitCircleMeasure]
      fun θ ↦ bd4 A θ + star (bd4 B_anti θ) := by
    filter_upwards [Lp.coeFn_add (boundaryLp 4 A) (star (boundaryLp 4 B_anti)),
      Lp.coeFn_star (boundaryLp 4 B_anti)] with θ hadd hst
    dsimp only [Q, bd4]; rw [hadd, Pi.add_apply, hst, Pi.star_apply]
  have hint (u : DiskHardySpace 4) := integrable_norm_pow_four (Lp.memLp (boundaryLp 4 u))
  have hint_prod : Integrable (fun θ ↦ bd4 A θ ^ 2 * bd4 B_anti θ ^ 2) unitCircleMeasure :=
    (((hint A).add (hint B_anti)).div_const 2).mono'
      (((Lp.memLp (boundaryLp 4 A)).aestronglyMeasurable.pow 2).mul
        ((Lp.memLp (boundaryLp 4 B_anti)).aestronglyMeasurable.pow 2))
      (Eventually.of_forall fun θ ↦ by
        rw [norm_mul, norm_pow, norm_pow]; dsimp only [Pi.add_apply]
        nlinarith [two_mul_le_add_sq (‖bd4 A θ‖ ^ 2) (‖bd4 B_anti θ‖ ^ 2),
          show ‖bd4 A θ‖ ^ 4 = (‖bd4 A θ‖ ^ 2) ^ 2 by ring,
          show ‖bd4 B_anti θ‖ ^ 4 = (‖bd4 B_anti θ‖ ^ 2) ^ 2 by ring])
  have hint_re : Integrable (fun θ ↦ (bd4 A θ ^ 2 * bd4 B_anti θ ^ 2).re) unitCircleMeasure :=
    Complex.reCLM.integrable_comp hint_prod
  have hint_re_zero : ∫ θ, (bd4 A θ ^ 2 * bd4 B_anti θ ^ 2).re ∂unitCircleMeasure = 0 := by
    change ∫ θ, Complex.reCLM (bd4 A θ ^ 2 * bd4 B_anti θ ^ 2) ∂unitCircleMeasure = 0
    rw [Complex.reCLM.integral_comp_comm hint_prod, integral_sq_mul_anti_eq_zero A B_anti hB0,
      map_zero]
  have hint_le : ‖A‖ ^ 4 ≤ 4 * ‖Q‖ ^ 4 := by
    have hsum := integrable_norm_pow_four ((Lp.memLp Q).ae_eq hQ_ae)
    have h := integral_mono (hint A) ((hsum.const_mul 4).add (hint_re.const_mul 4)) fun θ ↦ by
      dsimp only [Pi.add_apply]
      have hid := sos_identity (bd4 A θ) (star (bd4 B_anti θ)); rw [star_star] at hid
      linarith [show 0 ≤ (2 * ‖bd4 A θ + star (bd4 B_anti θ)‖ ^ 2 - ‖bd4 A θ‖ ^ 2) ^ 2 +
        2 * (2 * (bd4 A θ * bd4 B_anti θ).re + ‖bd4 A θ‖ ^ 2) ^ 2 by positivity]
    have hq_int : ∫ θ, ‖bd4 A θ + star (bd4 B_anti θ)‖ ^ 4 ∂unitCircleMeasure = ‖Q‖ ^ 4 :=
      (integral_congr_ae (hQ_ae.mono fun θ hθ ↦ by rw [hθ])).symm.trans
        (norm_lp_four_pow_four Q).symm
    simp only [Pi.add_apply] at h
    rw [← norm_diskHardyFour_pow_four A, integral_add (hsum.const_mul 4) (hint_re.const_mul 4),
      integral_const_mul, integral_const_mul, hint_re_zero, mul_zero, add_zero, hq_int] at h
    exact h
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    (by norm_num : 4 ≠ 0)).mp (hint_le.trans_eq (by rw [mul_pow, sqrt_two_pow_four]))
private lemma forwardShiftCLM_pow_monomial (p : ℝ) [Fact (1 ≤ p)] (n m : ℕ) :
    (forwardShiftCLM p ^ n) (monomial p m) = monomial p (m + n) := by
  induction n with | zero => simp | succ n ih =>
    simp [pow_succ', ContinuousLinearMap.mul_def, ih, forwardShiftCLM_monomial, add_assoc]
private lemma taylorCoeff_decomp (p : ℝ) [Fact (1 ≤ p)] (n : ℕ) (f : DiskHardySpace p) :
    f = (∑ k ∈ Finset.range n, taylorCoeffCLM p k f • monomial p k) +
      (forwardShiftCLM p ^ n) ((backwardShiftCLM p ^ n) f) := by
  induction n with | zero => simp | succ n ih =>
    have h1 := eq_add_of_sub_eq
      (forwardShiftCLM_backwardShiftCLM_apply ((backwardShiftCLM p ^ n) f)).symm
    rw [show ((backwardShiftCLM p ^ n) f) 0 = taylorCoeffCLM p n f by
      simpa [taylorCoeffCLM_zero_eq_apply] using taylorCoeffCLM_backwardShiftCLM_pow p n 0 f,
      add_comm] at h1; conv_lhs => rw [ih]
    rw [show (backwardShiftCLM p ^ n) f = taylorCoeffCLM p n f • monomial p 0 +
      forwardShiftCLM p ((backwardShiftCLM p ^ (n + 1)) f) by
      simpa only [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
        using h1, map_add, map_smul, forwardShiftCLM_pow_monomial, zero_add,
      ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← pow_succ,
      Finset.sum_range_succ, add_assoc]
private lemma boundaryLp_monomial_ae_eq (p : ℝ) [Fact (1 ≤ p)] (m : ℕ) :
    (boundaryLp p (monomial p m) : AddCircle (1 : ℝ) → ℂ) =ᵐ[unitCircleMeasure]
      fun θ ↦ circleChar θ ^ m := by
  let _ : Fact (0 < p) := ⟨lt_of_lt_of_le zero_lt_one Fact.out⟩
  filter_upwards [DiskHardySpace.radialLimit_ae_eq_boundaryLp p (monomial p m)] with θ hθ
  rw [← hθ, DiskHardySpace.radialLimit_eq_of_tendsto (L := circleChar θ ^ m)]
  have hc : ContinuousAt (fun r : ℝ ↦ (r : ℂ) ^ m * circleChar θ ^ m) 1 :=
    ((Complex.continuous_ofReal.pow m).mul_const (circleChar θ ^ m)).continuousAt
  refine (by simpa using hc.tendsto.mono_left nhdsWithin_le_nhds :
    Tendsto _ (𝓝[<] (1 : ℝ)) (𝓝 (circleChar θ ^ m))).congr' ?_
  filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
  rw [monomial_apply_of_mem m (by simpa [norm_mul, Real.norm_of_nonneg hr.1, norm_circleChar]
    using hr.2), mul_pow]
private lemma boundaryLp_sum_monomial_ae_eq {ι : Type*} (s : Finset ι) (c : ι → ℂ) (d : ι → ℕ) :
    bd4 (∑ k ∈ s, c k • monomial 4 (d k)) =ᵐ[unitCircleMeasure]
      fun θ ↦ ∑ k ∈ s, c k * circleChar θ ^ (d k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    dsimp only [bd4]; rw [Finset.sum_empty, map_zero]
    filter_upwards [Lp.coeFn_zero ℂ (ENNReal.ofReal 4) unitCircleMeasure] with θ hθ; rw [hθ]; simp
  | @insert a s has ih =>
    dsimp only [bd4] at *; rw [Finset.sum_insert has, map_add, map_smul]
    filter_upwards [Lp.coeFn_add (c a • boundaryLp 4 (monomial 4 (d a)))
        (boundaryLp 4 (∑ k ∈ s, c k • monomial 4 (d k))),
      Lp.coeFn_smul (c a) (boundaryLp 4 (monomial 4 (d a))),
      boundaryLp_monomial_ae_eq 4 (d a), ih] with θ hadd hsmul hmon hrest
    rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hmon, hrest, Finset.sum_insert has]
private lemma boundaryLp_forwardShiftCLM_pow_ae_eq (p : ℝ) [Fact (1 ≤ p)] (n : ℕ)
    (g : DiskHardySpace p) :
    (boundaryLp p ((forwardShiftCLM p ^ n) g) : AddCircle (1 : ℝ) → ℂ) =ᵐ[unitCircleMeasure]
      fun θ ↦ circleChar θ ^ n * (boundaryLp p g : AddCircle (1 : ℝ) → ℂ) θ := by
  induction n with | zero => simp | succ n ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    filter_upwards [boundaryLp_forwardShiftCLM_ae_eq p ((forwardShiftCLM p ^ n) g), ih]
      with θ hS hpow; rw [hS, hpow, pow_succ', mul_assoc]
private lemma star_circleChar_pow_mul_pow {n k : ℕ} (hk : k ≤ n) (θ : AddCircle (1 : ℝ)) :
    star (circleChar θ) ^ n * circleChar θ ^ k = star (circleChar θ) ^ (n - k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have h1 : star (circleChar θ) * circleChar θ = 1 :=
    (circleChar_inv θ).symm ▸ inv_mul_cancel₀ (circleChar_ne_zero θ)
  rw [add_tsub_cancel_left, pow_add, mul_right_comm, ← mul_pow, h1, one_pow, one_mul]
private lemma norm_shift_add_sum_eq (N : ℕ) (A : DiskHardySpace 4) (c : ℕ → ℂ) :
    ‖(forwardShiftCLM 4 ^ N) A + ∑ k ∈ Finset.range N, c k • monomial 4 k‖ =
      ‖boundaryLp 4 A + star (boundaryLp 4
        (∑ k ∈ Finset.range N, star (c k) • monomial 4 (N - k)))‖ := by
  let L := (forwardShiftCLM 4 ^ N) A + ∑ k ∈ Finset.range N, c k • monomial 4 k
  let R := boundaryLp 4 A + star (boundaryLp 4
    (∑ k ∈ Finset.range N, star (c k) • monomial 4 (N - k)))
  have hL1 : bd4 L =ᵐ[unitCircleMeasure]
      bd4 ((forwardShiftCLM 4 ^ N) A) + bd4 (∑ k ∈ Finset.range N, c k • monomial 4 k) := by
    dsimp only [bd4, L]; rw [map_add]; exact Lp.coeFn_add _ _
  have hL_ae : bd4 L =ᵐ[unitCircleMeasure] fun θ ↦
      circleChar θ ^ N * bd4 A θ + ∑ k ∈ Finset.range N, c k * circleChar θ ^ k := by
    filter_upwards [hL1, boundaryLp_forwardShiftCLM_pow_ae_eq 4 N A,
      boundaryLp_sum_monomial_ae_eq (Finset.range N) c id] with θ h1θ hS hsum
    dsimp only [bd4, id] at *; rw [h1θ, Pi.add_apply, hS, hsum]
  have hR_ae : (R : AddCircle (1 : ℝ) → ℂ) =ᵐ[unitCircleMeasure] fun θ ↦
      bd4 A θ + star (∑ k ∈ Finset.range N, star (c k) * circleChar θ ^ (N - k)) := by
    filter_upwards [Lp.coeFn_add (boundaryLp 4 A) (star (boundaryLp 4 _)),
      Lp.coeFn_star (boundaryLp 4 _), boundaryLp_sum_monomial_ae_eq (Finset.range N)
        (fun k ↦ star (c k)) (fun k ↦ N - k)] with θ hadd hst hB
    rw [hadd, Pi.add_apply, hst, Pi.star_apply]; exact congrArg (_ + star ·) hB
  refine (pow_left_inj₀ (norm_nonneg L) (norm_nonneg R) (by norm_num : 4 ≠ 0)).mp ?_
  rw [norm_diskHardyFour_pow_four L, norm_lp_four_pow_four R]; refine integral_congr_ae ?_
  filter_upwards [hL_ae, hR_ae] with θ hLθ hRθ
  have hmul : star (circleChar θ) ^ N * bd4 L θ = (R : AddCircle (1 : ℝ) → ℂ) θ := by
    rw [hLθ, hRθ, mul_add, Finset.mul_sum, star_sum, ← mul_assoc,
      star_circleChar_pow_mul_pow le_rfl, Nat.sub_self, pow_zero, one_mul]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun k hk ↦ ?_)
    rw [star_mul', star_star, star_pow, mul_left_comm,
      star_circleChar_pow_mul_pow (Finset.mem_range.mp hk).le, mul_comm]
  rw [← hmul, norm_mul, norm_pow, norm_star, norm_circleChar, one_pow, one_mul]

/-- Uniform pointwise `H^4` iterate bound (`Arxiv_NormBH4.tex:334-339`):
`‖(backwardShiftCLM 4 ^ n) f‖ ≤ Real.sqrt 2 * ‖f‖` for all `n : ℕ` and `f : DiskHardySpace 4`. -/
theorem norm_backwardShiftCLM_four_pow_apply_le (n : ℕ) (f : DiskHardySpace 4) :
    ‖(backwardShiftCLM 4 ^ n) f‖ ≤ Real.sqrt 2 * ‖f‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa only [pow_zero, one_apply_eq_self] using
      le_mul_of_one_le_left (norm_nonneg f) (Real.one_le_sqrt.mpr (by norm_num))
  let A := (backwardShiftCLM 4 ^ n) f
  let B_anti := ∑ k ∈ Finset.range n, star (taylorCoeffCLM 4 k f) • monomial 4 (n - k)
  have hB0 : B_anti 0 = 0 := by
    rw [← DiskHardySpace.evalCLM_apply 4 0 (mem_ball_self zero_lt_one), map_sum]
    exact Finset.sum_eq_zero fun k hk ↦ by
      simp [monomial_apply_of_mem _ (mem_ball_self zero_lt_one),
        Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hk)]
  have hfn : ‖f‖ = ‖boundaryLp 4 A + star (boundaryLp 4 B_anti)‖ := by
    conv_lhs => rw [taylorCoeff_decomp 4 n f, add_comm]
    exact norm_shift_add_sum_eq n A (fun k ↦ taylorCoeffCLM 4 k f)
  exact (norm_le_sqrt_two_mul_norm_add_star A B_anti hB0).trans_eq (by rw [← hfn])

/-- Uniform operator-norm bound `‖backwardShiftCLM 4 ^ n‖ ≤ Real.sqrt 2` for all `n : ℕ`. -/
theorem norm_backwardShiftCLM_four_pow_le_sqrt_two (n : ℕ) :
    ‖backwardShiftCLM 4 ^ n‖ ≤ Real.sqrt 2 :=
  ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg 2)
    (norm_backwardShiftCLM_four_pow_apply_le n)

/-- Corollary 4.2 (`Arxiv_NormBH4.tex:334-339`): for every `n ≥ 2`,
`Real.goldenRatio ^ (1 / 4 : ℝ) ≤ ‖backwardShiftCLM 4 ^ n‖ ≤ Real.sqrt 2`. -/
theorem norm_backwardShiftCLM_four_pow_bounds {n : ℕ} (hn : 2 ≤ n) :
    Real.goldenRatio ^ (1 / 4 : ℝ) ≤ ‖backwardShiftCLM 4 ^ n‖ ∧
      ‖backwardShiftCLM 4 ^ n‖ ≤ Real.sqrt 2 :=
  ⟨by rw [← norm_backwardShiftCLM_four]; exact le_norm_backwardShiftCLM_pow (by omega),
    norm_backwardShiftCLM_four_pow_le_sqrt_two n⟩

end AlgebraicSOSBound

/-! ### Construction and Boundedness of the $L^4 \to H^4$ Riesz Projection -/

section RieszProjectionConstruction

private noncomputable abbrev fourierLp4 (k : ℤ) : Lp4 :=
  @fourierLp 1 ⟨zero_lt_one⟩ (ENNReal.ofReal 4) ⟨ENNReal.one_le_ofReal.mpr (by norm_num)⟩ k
private lemma integrable_lp_four (f : Lp4) :
    Integrable (f : AddCircle (1 : ℝ) → ℂ) (@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩) := by
  simpa only [unitCircleMeasure_def] using
    (Lp.memLp f).integrable (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (by norm_num))
private lemma fourierCoeff_lp_add (f g : Lp4) (k : ℤ) :
    fourierCoeff ((f + g : Lp4) : AddCircle (1 : ℝ) → ℂ) k =
      fourierCoeff (f : AddCircle (1 : ℝ) → ℂ) k + fourierCoeff (g : AddCircle (1 : ℝ) → ℂ) k := by
  have hae : ((f + g : Lp4) : AddCircle (1 : ℝ) → ℂ) =ᵐ[@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩]
      (f : AddCircle (1 : ℝ) → ℂ) + g := by rw [← unitCircleMeasure_def]; exact Lp.coeFn_add f g
  rw [fourierCoeff_congr_ae hae]
  exact congrFun (fourierCoeff.add (integrable_lp_four f) (integrable_lp_four g)) k
private lemma fourierCoeff_lp_smul (c : ℂ) (f : Lp4) (k : ℤ) :
    fourierCoeff ((c • f : Lp4) : AddCircle (1 : ℝ) → ℂ) k =
      c * fourierCoeff (f : AddCircle (1 : ℝ) → ℂ) k := by
  have hae : ((c • f : Lp4) : AddCircle (1 : ℝ) → ℂ) =ᵐ[@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩]
      c • (f : AddCircle (1 : ℝ) → ℂ) := by rw [← unitCircleMeasure_def]; exact Lp.coeFn_smul c f
  rw [fourierCoeff_congr_ae hae]
  simpa [smul_eq_mul] using fourierCoeff.const_smul (f : AddCircle (1 : ℝ) → ℂ) c k
private lemma fourierCoeff_star_lp (u : Lp4) (k : ℤ) :
    fourierCoeff ((star u : Lp4) : AddCircle (1 : ℝ) → ℂ) k =
      star (fourierCoeff (u : AddCircle (1 : ℝ) → ℂ) (-k)) := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hae : ((star u : Lp4) : AddCircle (1 : ℝ) → ℂ) =ᵐ[@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩]
      fun θ ↦ star ((u : AddCircle (1 : ℝ) → ℂ) θ) := by
    rw [← unitCircleMeasure_def]; exact Lp.coeFn_star u
  rw [fourierCoeff_congr_ae hae]
  exact TauCeti.fourierCoeff_star (T := 1) (u : AddCircle (1 : ℝ) → ℂ) k
private lemma fourierCoeff_bd4_neg_eq_zero {R : DiskHardySpace 4} (hR0 : R 0 = 0) (n : ℕ) :
    fourierCoeff (bd4 R) (-(n : ℤ)) = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa [taylorCoeffCLM_zero_eq_apply, hR0] using fourierCoeff_boundaryLp_nat 4 0 R
  · exact fourierCoeff_boundaryLp_neg 4 (by omega) R
private lemma fourierCoeff_fourierLp4 (a m : ℤ) :
    fourierCoeff ((fourierLp4 a : Lp4) : AddCircle (1 : ℝ) → ℂ) m = if m = a then 1 else 0 :=
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩; let _ : Fact (1 ≤ ENNReal.ofReal 4) :=
    ⟨ENNReal.one_le_ofReal.mpr (by norm_num)⟩
  TauCeti.fourierCoeff_fourierLp (T := 1) (ENNReal.ofReal 4) a m
private lemma norm_fourierCoeff_le_norm_lp_four (f : Lp4) (k : ℤ) :
    ‖fourierCoeff (f : AddCircle (1 : ℝ) → ℂ) k‖ ≤ ‖f‖ := by
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal 4 :=
    ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (by norm_num)
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩; rw [fourierCoeff]
  refine (norm_integral_le_integral_norm _).trans ?_
  have heq : (∫ t : AddCircle (1 : ℝ), ‖fourier (T := 1) (-k) t •
      (f : AddCircle (1 : ℝ) → ℂ) t‖ ∂AddCircle.haarAddCircle) =
      (eLpNorm (f : AddCircle (1 : ℝ) → ℂ) 1 unitCircleMeasure).toReal := by
    rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _),
      ← ofReal_integral_norm_eq_lintegral_eNorm ((Lp.memLp f).integrable hq1),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _),
      congrArg (fun μ ↦ ∫ t : AddCircle (1 : ℝ), ‖(f : AddCircle (1 : ℝ) → ℂ) t‖ ∂μ)
        unitCircleMeasure_def]
    exact integral_congr_ae (Eventually.of_forall fun t ↦ by
      simp [smul_eq_mul, fourier_apply, Circle.norm_coe])
  rw [heq, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.memLp f).eLpNorm_ne_top (eLpNorm_le_eLpNorm_of_exponent_le hq1)
private noncomputable def trigSpan : Submodule ℂ Lp4 := Submodule.span ℂ (Set.range fourierLp4)
private lemma denseRange_trigSpan_subtypeL : DenseRange trigSpan.subtypeL := by
  simpa [DenseRange, Submodule.coe_subtypeL] using
    Submodule.dense_iff_topologicalClosure_eq_top.mpr (by
      dsimp only [trigSpan, fourierLp4]; let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
      let _ : Fact (1 ≤ ENNReal.ofReal 4) := ⟨ENNReal.one_le_ofReal.mpr (by norm_num)⟩
      exact span_fourierLp_closure_eq_top ENNReal.ofReal_ne_top)
private lemma exists_finset_sum_of_mem_span {ι E : Type*} [AddCommGroup E] [Module ℂ E]
    (f : ι → E) {x : E} (hx : x ∈ Submodule.span ℂ (Set.range f)) :
    ∃ (s : Finset ι) (c : ι → ℂ), x = ∑ k ∈ s, c k • f k := by
  classical
  induction hx using Submodule.span_induction with
  | mem _ h => obtain ⟨k, rfl⟩ := h; exact ⟨{k}, fun _ ↦ 1, by simp⟩
  | zero => exact ⟨∅, fun _ ↦ 0, by simp⟩
  | add _ _ _ _ ihx ihy =>
    obtain ⟨sx, cx, rfl⟩ := ihx; obtain ⟨sy, cy, rfl⟩ := ihy
    refine ⟨sx ∪ sy, fun k ↦ (if k ∈ sx then cx k else 0) + (if k ∈ sy then cy k else 0), ?_⟩
    simp only [add_smul, Finset.sum_add_distrib]; refine congrArg₂ (· + ·) ?_ ?_ <;>
      [rw [← Finset.sum_subset Finset.subset_union_left (fun k _ hk ↦ by simp [hk])];
       rw [← Finset.sum_subset Finset.subset_union_right (fun k _ hk ↦ by simp [hk])]] <;>
      exact Finset.sum_congr rfl fun k hk ↦ by simp [hk]
  | smul a _ _ ihx =>
    obtain ⟨sx, cx, rfl⟩ := ihx; exact ⟨sx, fun k ↦ a * cx k, by simp [Finset.smul_sum, smul_smul]⟩
private lemma taylorCoeffCLM_sum_monomial (p : ℝ) [Fact (1 ≤ p)] (N m : ℕ) (c : ℕ → ℂ) :
    taylorCoeffCLM p m (∑ k ∈ Finset.range N, c k • monomial p k) = if m < N then c m else 0 := by
  rw [map_sum]
  simp only [map_smul, taylorCoeffCLM_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hm : m < N
  · rw [Finset.sum_eq_single m (fun _ _ h ↦ ite_eq_right fun heq ↦ h heq.symm)
        (fun h ↦ (h (Finset.mem_range.mpr hm)).elim), ite_eq_left rfl, ite_eq_left hm]
  · rw [Finset.sum_eq_zero fun k hk ↦ ite_eq_right
        (by intro heq; subst heq; exact hm (Finset.mem_range.mp hk)), ite_eq_right hm]
private lemma fourierCoeff_sum_fourierLp4 (s : Finset ℤ) (c : ℤ → ℂ) (m : ℤ) :
    fourierCoeff ((∑ k ∈ s, c k • fourierLp4 k : Lp4) : AddCircle (1 : ℝ) → ℂ) m =
      if m ∈ s then c m else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hae : ((0 : Lp4) : AddCircle (1 : ℝ) → ℂ) =ᵐ[@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩]
        0 := by rw [← unitCircleMeasure_def]; exact Lp.coeFn_zero ℂ (ENNReal.ofReal 4) _
    rw [Finset.sum_empty, ite_eq_right (Finset.notMem_empty m), fourierCoeff_congr_ae hae]
    simp [fourierCoeff]
  | @insert a s has ih =>
    rw [Finset.sum_insert has, fourierCoeff_lp_add, fourierCoeff_lp_smul, ih,
      fourierCoeff_fourierLp4]; by_cases hma : m = a <;> simp [hma, has, Finset.mem_insert]
private noncomputable def rieszOnTrigFun (q : trigSpan) : DiskHardySpace 4 :=
  let N := (exists_finset_sum_of_mem_span fourierLp4 q.2).choose.sup Int.natAbs + 1
  ∑ n ∈ Finset.range N, fourierCoeff ((q : Lp4) : AddCircle (1 : ℝ) → ℂ) (n : ℤ) • monomial 4 n
private lemma taylorCoeff_rieszOnTrigFun (q : trigSpan) (m : ℕ) :
    taylorCoeffCLM 4 m (rieszOnTrigFun q) =
      fourierCoeff ((q : Lp4) : AddCircle (1 : ℝ) → ℂ) (m : ℤ) := by
  dsimp only [rieszOnTrigFun]; rw [taylorCoeffCLM_sum_monomial]; split_ifs with hm
  · rfl
  · obtain ⟨c, hq⟩ := (exists_finset_sum_of_mem_span fourierLp4 q.2).choose_spec
    set s := (exists_finset_sum_of_mem_span fourierLp4 q.2).choose
    rw [hq, fourierCoeff_sum_fourierLp4, ite_eq_right]
    intro hmem; have hle : (m : ℤ).natAbs ≤ s.sup Int.natAbs := Finset.le_sup hmem; omega
private lemma norm_rieszOnTrigFun_le (q : trigSpan) : ‖rieszOnTrigFun q‖ ≤ Real.sqrt 2 * ‖q‖ := by
  set s := (exists_finset_sum_of_mem_span fourierLp4 q.2).choose
  obtain ⟨c, hq⟩ := (exists_finset_sum_of_mem_span fourierLp4 q.2).choose_spec
  set N : ℕ := s.sup Int.natAbs + 1; let A := rieszOnTrigFun q
  let cB : ℕ → ℂ := fun j ↦
    if j = 0 then 0 else star (fourierCoeff ((q : Lp4) : AddCircle (1 : ℝ) → ℂ) (-(j : ℤ)))
  let B_anti := ∑ j ∈ Finset.range N, cB j • monomial 4 j
  have hB0 : B_anti 0 = 0 := by
    rw [← taylorCoeffCLM_zero_eq_apply, taylorCoeffCLM_sum_monomial]; simp [cB]
  let lhs := boundaryLp 4 A + star (boundaryLp 4 B_anti); have hbd_eq : lhs = (q : Lp4) := Lp.ext <|
    (integrable_lp_four lhs).ae_eq_of_forall_fourierCoeff_eq (integrable_lp_four q.1) fun k ↦ by
      dsimp only [lhs]; rw [fourierCoeff_lp_add, fourierCoeff_star_lp]
      rcases le_or_gt 0 k with hk | hk
      · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
        rw [fourierCoeff_boundaryLp_nat 4 n A, taylorCoeff_rieszOnTrigFun q n,
          fourierCoeff_bd4_neg_eq_zero hB0 n, star_zero, add_zero]
      · set m : ℕ := (-k).toNat; have hmk : (m : ℤ) = -k := Int.toNat_of_nonneg (by omega)
        rw [fourierCoeff_boundaryLp_neg 4 hk A, zero_add, ← hmk,
          fourierCoeff_boundaryLp_nat 4 m B_anti, taylorCoeffCLM_sum_monomial]
        change star (if m < N then cB m else 0) = _; by_cases hmN : m < N
        · rw [ite_eq_left hmN]; dsimp only [cB]
          rw [ite_eq_right (by omega), star_star, hmk, neg_neg]
        · rw [ite_eq_right hmN, star_zero, hq, fourierCoeff_sum_fourierLp4, ite_eq_right]
          intro hmem; have hle : k.natAbs ≤ s.sup Int.natAbs := Finset.le_sup hmem; omega
  exact (norm_le_sqrt_two_mul_norm_add_star A B_anti hB0).trans_eq
    (congrArg (fun u : Lp4 ↦ Real.sqrt 2 * ‖u‖) hbd_eq)
private noncomputable def rieszOnTrig : trigSpan →L[ℂ] DiskHardySpace 4 :=
  LinearMap.mkContinuous
    { toFun := rieszOnTrigFun
      map_add' := fun q₁ q₂ ↦ ext_of_taylorCoeffCLM_eq fun m ↦ by
        rw [taylorCoeff_rieszOnTrigFun, map_add, taylorCoeff_rieszOnTrigFun,
          taylorCoeff_rieszOnTrigFun]; exact fourierCoeff_lp_add q₁.1 q₂.1 (m : ℤ)
      map_smul' := fun c q ↦ ext_of_taylorCoeffCLM_eq fun m ↦ by
        rw [RingHom.id_apply, taylorCoeff_rieszOnTrigFun, map_smul, smul_eq_mul,
          taylorCoeff_rieszOnTrigFun]; exact fourierCoeff_lp_smul c q.1 (m : ℤ) }
    (Real.sqrt 2) norm_rieszOnTrigFun_le

/-- The Riesz projection `P_+ : L^4(𝕋) → H^4(𝔻)` (`eqn:Riesz` at `p = 4`,
`Arxiv_NormBH4.tex:329-331`). -/
noncomputable def rieszProjectionFour :
    Lp ℂ (ENNReal.ofReal 4) unitCircleMeasure →L[ℂ] DiskHardySpace 4 :=
  rieszOnTrig.extend trigSpan.subtypeL

private lemma rieszProjectionFour_subtypeL (q : trigSpan) :
    rieszProjectionFour (trigSpan.subtypeL q) = rieszOnTrigFun q :=
  ContinuousLinearMap.extend_eq _ denseRange_trigSpan_subtypeL
    (Isometry.isUniformInducing fun _ _ ↦ rfl) q

/-- Upper bound on the operator norm of `rieszProjectionFour` (`‖P_+‖_4 ≤ √2`). -/
theorem norm_rieszProjectionFour_le : ‖rieszProjectionFour‖ ≤ Real.sqrt 2 :=
  ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg 2) fun f ↦
    denseRange_trigSpan_subtypeL.induction_on f
      (isClosed_le rieszProjectionFour.continuous.norm (continuous_const.mul continuous_norm))
      fun q ↦ (rieszProjectionFour_subtypeL q).symm ▸ norm_rieszOnTrigFun_le q

/-- Compatibility of `rieszProjectionFour` with Fourier coefficients: for every
`f : L^4(𝕋)` and `n : ℕ`, `taylorCoeffCLM 4 n (rieszProjectionFour f) = fourierCoeff f n`. -/
theorem fourierCoeff_boundaryLp_rieszProjectionFour
    (f : Lp ℂ (ENNReal.ofReal 4) unitCircleMeasure) (n : ℕ) :
    DiskHardySpace.taylorCoeffCLM 4 n (rieszProjectionFour f) =
      fourierCoeff (f : AddCircle (1 : ℝ) → ℂ) (n : ℤ) := by
  let L₂ : Lp4 →L[ℂ] ℂ := LinearMap.mkContinuous
    { toFun := fun g ↦ fourierCoeff (g : AddCircle (1 : ℝ) → ℂ) (n : ℤ)
      map_add' := fun g₁ g₂ ↦ fourierCoeff_lp_add g₁ g₂ (n : ℤ)
      map_smul' := fun c g ↦ fourierCoeff_lp_smul c g (n : ℤ) }
    1 fun g ↦ by simpa using norm_fourierCoeff_le_norm_lp_four g (n : ℤ)
  refine denseRange_trigSpan_subtypeL.induction_on f
    (isClosed_eq ((taylorCoeffCLM 4 n).comp rieszProjectionFour).continuous L₂.continuous)
    fun q ↦ ?_
  change taylorCoeffCLM 4 n (rieszProjectionFour (trigSpan.subtypeL q)) =
    fourierCoeff ((trigSpan.subtypeL q : Lp4) : AddCircle (1 : ℝ) → ℂ) (n : ℤ)
  rw [rieszProjectionFour_subtypeL]; exact taylorCoeff_rieszOnTrigFun q n

/-- `rieszProjectionFour` maps the `k`-th Fourier monomial `fourierLp ... k` to
`monomial 4 k.toNat` for `0 ≤ k` and `0` for `k < 0`. -/
theorem rieszProjectionFour_fourierLp (k : ℤ) :
    rieszProjectionFour (fourierLp (T := 1) (ENNReal.ofReal 4) k) =
      if 0 ≤ k then DiskHardySpace.monomial 4 k.toNat else 0 := by
  refine ext_of_taylorCoeffCLM_eq fun m ↦ ?_
  change taylorCoeffCLM 4 m (rieszProjectionFour (fourierLp4 k)) = _
  rw [fourierCoeff_boundaryLp_rieszProjectionFour, fourierCoeff_fourierLp4]; by_cases hk : 0 ≤ k
  · have hto := Int.toNat_of_nonneg hk; rw [ite_eq_left hk, taylorCoeffCLM_monomial]
    by_cases hmk : m = k.toNat <;> simp [hmk, hto, show (m : ℤ) = k ↔ m = k.toNat by omega]
  · rw [ite_eq_right hk, map_zero, ite_eq_right (by omega)]

/-- `rieszProjectionFour` is a left inverse to `DiskHardySpace.boundaryLp 4`. -/
theorem rieszProjectionFour_boundaryLp (f : DiskHardySpace 4) :
    rieszProjectionFour (DiskHardySpace.boundaryLp 4 f) = f :=
  ext_of_taylorCoeffCLM_eq fun n ↦ by
    rw [fourierCoeff_boundaryLp_rieszProjectionFour, fourierCoeff_boundaryLp_nat 4 n f]

end RieszProjectionConstruction

/-! ### Sharp Lower Bound: `‖P_+‖_4 = √2` and `‖B^n‖_4 → √2` -/

section SharpLowerBound

private noncomputable abbrev zExp (t : ℝ) : ℂ := (1 : ℂ) - Complex.exp ((t : ℂ) * Complex.I)
private lemma norm_zExp_sq (t : ℝ) : ‖zExp t‖ ^ 2 = 4 * Real.sin (t / 2) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have h := Real.cos_two_mul' (t / 2); rw [mul_div_cancel₀ _ two_ne_zero] at h
  nlinarith [Real.sin_sq_add_cos_sq (t / 2), Real.sin_sq_add_cos_sq t]
private lemma norm_zExp_le_abs (t : ℝ) : ‖zExp t‖ ≤ |t| := by
  have h1 := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs (x := t / 2)) 2
  rw [sq_abs, abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2), div_pow] at h1
  nlinarith [norm_zExp_sq t, norm_nonneg (zExp t), abs_nonneg t]
private lemma norm_zExp_ge_of_mem_Icc {t : ℝ} (ht1 : -Real.pi ≤ t) (ht2 : t ≤ Real.pi) :
    (2 / Real.pi) * |t| ≤ ‖zExp t‖ := by
  have hsin := Real.mul_le_sin (abs_nonneg (t / 2)) <| by
    rw [abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2), div_le_div_iff_of_pos_right two_pos]
    exact abs_le.mpr ⟨ht1, ht2⟩
  have hsin_abs : Real.sin |t / 2| = |Real.sin (t / 2)| := by
    rcases le_or_gt 0 (t / 2) with h0 | h0
    · rw [abs_of_nonneg h0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith))]
    · rw [abs_of_neg h0, Real.sin_neg,
        abs_of_nonpos (Real.sin_nonpos_of_nonpos_of_neg_pi_le h0.le (by linarith))]
  rw [hsin_abs, abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)] at hsin
  have h1 := pow_le_pow_left₀ (by positivity) hsin 2; rw [sq_abs] at h1
  have hsq : ((2 / Real.pi) * |t|) ^ 2 ≤ ‖zExp t‖ ^ 2 := by
    rw [norm_zExp_sq]
    nlinarith [show 4 * (2 / Real.pi * (|t| / 2)) ^ 2 = (2 / Real.pi * |t|) ^ 2 by ring]
  nlinarith [mul_nonneg (by positivity : 0 ≤ 2 / Real.pi) (abs_nonneg t), norm_nonneg (zExp t)]
private lemma one_sub_circleChar_div_two_pi (t : ℝ) :
    (1 : ℂ) - circleChar ((t / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)) = zExp t := by
  dsimp only [zExp]; congr 2; rw [circleChar_coe_real]; congr 1; push_cast
  field_simp [Real.pi_ne_zero]
private lemma zExp_ne_zero {t : ℝ} (ht1 : -Real.pi ≤ t) (ht2 : t ≤ Real.pi) (ht0 : t ≠ 0) :
    zExp t ≠ 0 := fun h0 ↦ by
  have h := norm_zExp_ge_of_mem_Icc ht1 ht2; rw [h0, norm_zero] at h
  linarith [mul_pos (div_pos two_pos Real.pi_pos) (abs_pos.mpr ht0)]
private lemma addCircle_coe_div_two_pi_ne_zero {t : ℝ} (ht1 : -Real.pi ≤ t) (ht2 : t ≤ Real.pi)
    (ht0 : t ≠ 0) : ((t / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)) ≠ 0 := fun h0 ↦
  zExp_ne_zero ht1 ht2 ht0 <| by
    have h1 := congrArg (fun θ ↦ (1 : ℂ) - circleChar θ) h0
    rwa [one_sub_circleChar_div_two_pi, circleChar_zero, sub_self] at h1
private lemma abs_arg_zExp {t : ℝ} (ht1 : -Real.pi < t) (ht2 : t < Real.pi) (ht0 : t ≠ 0) :
    |Complex.arg (zExp t)| = (Real.pi - |t|) / 2 := by
  have hre : (zExp t).re = 2 * Real.sin (t / 2) ^ 2 := by
    simp only [zExp, Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re]
    have h := Real.cos_two_mul' (t / 2); rw [mul_div_cancel₀ _ two_ne_zero] at h
    nlinarith [Real.sin_sq_add_cos_sq (t / 2)]
  have him : (zExp t).im = -2 * Real.sin (t / 2) * Real.cos (t / 2) := by
    simp only [zExp, Complex.sub_im, Complex.one_im, Complex.exp_ofReal_mul_I_im]
    have h := Real.sin_two_mul (t / 2); rw [mul_div_cancel₀ _ two_ne_zero] at h; linarith
  have hmk (r α : ℝ) (hr : 0 < r) (hα : α ∈ Set.Ioc (-Real.pi) Real.pi)
      (hcr : r * Real.cos α = (zExp t).re) (hci : r * Real.sin α = (zExp t).im) :
      Complex.arg (zExp t) = α := by
    rw [show zExp t = (r : ℂ) * ((Real.cos α : ℂ) + (Real.sin α : ℂ) * Complex.I) from by
      rw [Complex.ext_iff]; simp only [Complex.mul_re, Complex.mul_im, Complex.add_re,
        Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      constructor <;> linarith]
    simpa [Complex.ofReal_cos, Complex.ofReal_sin] using Complex.arg_mul_cos_add_sin_mul_I hr hα
  rcases lt_or_gt_of_ne ht0 with ht_neg | ht_pos
  · have _ : Real.sin (t / 2) < 0 :=
      Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith [Real.pi_pos])
    rw [hmk (-2 * Real.sin (t / 2)) ((t + Real.pi) / 2) (by linarith) ⟨by linarith, by linarith⟩
      (by rw [hre, show (t + Real.pi) / 2 = t / 2 + Real.pi / 2 by ring,
        Real.cos_add_pi_div_two]; ring)
      (by rw [him, show (t + Real.pi) / 2 = t / 2 + Real.pi / 2 by ring,
        Real.sin_add_pi_div_two]), abs_of_pos (by linarith), abs_of_neg ht_neg]; ring
  · have _ : 0 < Real.sin (t / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
    rw [hmk (2 * Real.sin (t / 2)) ((t - Real.pi) / 2) (by linarith) ⟨by linarith, by linarith⟩
      (by rw [hre, show (t - Real.pi) / 2 = t / 2 - Real.pi / 2 by ring,
        Real.cos_sub_pi_div_two]; ring)
      (by rw [him, show (t - Real.pi) / 2 = t / 2 - Real.pi / 2 by ring,
        Real.sin_sub_pi_div_two]; ring), abs_of_neg (by linarith), abs_of_pos ht_pos]; ring
private lemma norm_cpow_sub_sqrt_two_inv_star_sq {z : ℂ} (hz : z ≠ 0) (a : ℝ) :
    ‖z ^ (-(a : ℂ)) - ((1 / Real.sqrt 2 : ℝ) : ℂ) * star (z ^ (-(a : ℂ)))‖ ^ 2 =
      (3 / 2 - Real.sqrt 2 * Real.cos (2 * a * z.arg)) * ‖z ^ (-(a : ℂ))‖ ^ 2 := by
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz; set r : ℝ := ‖z‖ ^ (-a); set φ : ℝ := -a * z.arg
  have hw_eq : z ^ (-(a : ℂ)) = (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero hz, Complex.log,
      show ((Real.log ‖z‖ : ℂ) + (z.arg : ℂ) * Complex.I) * -(a : ℂ) =
        ((Real.log ‖z‖ * (-a) : ℝ) : ℂ) + ((φ : ℂ) * Complex.I) by dsimp [φ]; push_cast; ring,
      Complex.exp_add, ← Complex.ofReal_exp, ← Real.rpow_def_of_pos hz_pos]
  have hr_norm : ‖z ^ (-(a : ℂ))‖ = r := by rw [← Complex.ofReal_neg, Complex.norm_cpow_real]
  have hstar : star (Complex.exp ((φ : ℂ) * Complex.I)) = Complex.exp ((-φ : ℝ) * Complex.I) := by
    rw [Complex.star_def, ← Complex.exp_conj]; simp
  rw [hr_norm, hw_eq, star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, hstar,
    mul_left_comm ((1 / Real.sqrt 2 : ℝ) : ℂ), ← mul_sub, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg hz_pos.le _), mul_pow, mul_comm (r ^ 2)]
  congr 1; rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul,
    sub_zero, add_zero, Real.cos_neg, Real.sin_neg]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hcos_eq : Real.cos (2 * φ) = Real.cos (2 * a * z.arg) := by
    rw [show 2 * φ = -(2 * a * z.arg) by dsimp [φ]; ring, Real.cos_neg]
  have hinv_sq : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by rw [div_pow, one_pow, hsq2]
  have h2_inv : 2 * (1 / Real.sqrt 2) = Real.sqrt 2 := by field_simp; exact hsq2.symm
  rw [← hcos_eq, Real.cos_two_mul' φ]; nlinarith [Real.sin_sq_add_cos_sq φ]
private lemma norm_sub_sqrt_two_inv_star_le (w : ℂ) :
    ‖w - ((1 / Real.sqrt 2 : ℝ) : ℂ) * star w‖ ≤ 2 * ‖w‖ := by
  have hinv1 : 1 / Real.sqrt 2 ≤ 1 :=
    (div_le_one (Real.sqrt_pos.mpr (by norm_num))).mpr (Real.one_le_sqrt.mpr (by norm_num))
  refine (norm_sub_le _ _).trans (by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_star]
    nlinarith [norm_nonneg w])
private lemma norm_zExp_cpow_pow_four (t a : ℝ) :
    ‖zExp t ^ (-(a : ℂ))‖ ^ 4 = ‖zExp t‖ ^ (-4 * a) := by
  rw [← Complex.ofReal_neg, Complex.norm_cpow_real, ← rpow_four_eq_pow_four,
    ← Real.rpow_mul (norm_nonneg _), show (-a) * 4 = -4 * a by ring]
private lemma ae_ne_zero_real : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by
  rw [ae_iff, show {t : ℝ | ¬ t ≠ 0} = {(0 : ℝ)} by ext; simp]; exact measure_singleton 0
private lemma intervalIntegrable_abs_rpow_neg {q : ℝ} (hq : q < 1) :
    IntervalIntegrable (fun t : ℝ ↦ |t| ^ (-q)) volume (-Real.pi) Real.pi := by
  have hpos : IntervalIntegrable (fun t : ℝ ↦ |t| ^ (-q)) volume 0 Real.pi :=
    (intervalIntegral.intervalIntegrable_rpow' (r := -q) (by linarith)).congr_ae <| by
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
      rw [Set.uIoc_of_le Real.pi_pos.le] at ht; rw [abs_of_pos ht.1]
  exact (by simpa only [neg_zero, abs_neg] using ((IntervalIntegrable.iff_comp_neg (a := (0 : ℝ))
    (b := Real.pi) (f := fun t : ℝ ↦ |t| ^ (-q))).mp hpos).symm :
      IntervalIntegrable _ volume (-Real.pi) 0).trans hpos
private lemma integral_unitCircleMeasure_eq_intervalIntegral_neg_pi_pi
    (F : AddCircle (1 : ℝ) → ℝ) : ∫ θ, F θ ∂unitCircleMeasure = (2 * Real.pi)⁻¹ *
      ∫ t in (-Real.pi)..Real.pi, F ((t / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)) := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  rw [unitCircleMeasure_def, AddCircle.integral_haarAddCircle,
    ← AddCircle.intervalIntegral_preimage (T := (1 : ℝ)) (-1 / 2 : ℝ),
    show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num]; simp only [inv_one, one_smul]
  let g : ℝ → ℝ := fun t ↦ F ((t / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ))
  have hsub := intervalIntegral.integral_comp_mul_left g (a := (-1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    Real.two_pi_pos.ne'
  rw [show 2 * Real.pi * (-1 / 2 : ℝ) = -Real.pi by ring,
    show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring] at hsub
  simp_rw [show ∀ x : ℝ, g (2 * Real.pi * x) = F (x : AddCircle (1 : ℝ)) from fun x ↦ by
    dsimp only [g]; rw [mul_div_cancel_left₀ _ Real.two_pi_pos.ne']] at hsub; rw [hsub, smul_eq_mul]
private lemma powerSubOne_lower_and_ratio_bound {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 4)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    let A := DiskHardySpace.powerSubOneOfPos 4 (by norm_num) (a : ℂ) (by simpa using ha1)
    let B_sym := boundaryLp 4 A + ((-1 / Real.sqrt 2 : ℝ) : ℂ) • star (boundaryLp 4 A)
    let ε₁ : ℝ := Real.sqrt 2 * (|a - 1 / 4| * Real.pi + δ / 4)
    let M_δ : ℝ := 16 / min (2 * δ / Real.pi) 1
    (2 * Real.pi)⁻¹ * (1 / (1 - 4 * a)) ≤ ‖A‖ ^ 4 ∧
      ‖B_sym‖ ^ 4 ≤ (1 / 2 + ε₁) ^ 2 * ‖A‖ ^ 4 + M_δ := by
  intro A B_sym ε₁ M_δ; let _ : Fact (0 < (4 : ℝ)) := ⟨by norm_num⟩
  let f : ℝ → ℝ := fun t ↦ ‖zExp t‖ ^ (-4 * a)
  let g : ℝ → ℝ := fun t ↦
    ‖zExp t ^ (-(a : ℂ)) - ((1 / Real.sqrt 2 : ℝ) : ℂ) * star (zExp t ^ (-(a : ℂ)))‖ ^ 4
  have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have h_ae_ne0 : ∀ᵐ t : ℝ ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      t ∈ Set.Icc (-Real.pi) Real.pi ∧ t ≠ 0 :=
    ((ae_restrict_mem (μ := volume) measurableSet_Ioc).mono fun _ h ↦
      Set.Ioc_subset_Icc_self h).and (ae_restrict_of_ae ae_ne_zero_real)
  have hrad : ∀ᵐ t : ℝ ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      DiskHardySpace.radialLimit A ((t / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)) =
        zExp t ^ (-(a : ℂ)) := h_ae_ne0.mono fun t ⟨ht, ht0⟩ ↦ by
    rw [DiskHardySpace.radialLimit_powerSubOneOfPos_of_ne_zero 4 (by norm_num) (a : ℂ)
      (by simpa using ha1) (addCircle_coe_div_two_pi_ne_zero ht.1 ht.2 ht0),
      one_sub_circleChar_div_two_pi]
  have hc_zExp : Continuous zExp := continuous_const.sub
    (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))
  have hf_int : IntervalIntegrable f volume (-Real.pi) Real.pi :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hpi_le).mpr <|
      (((intervalIntegrable_iff_integrableOn_Ioc_of_le hpi_le).mp
        ((intervalIntegrable_abs_rpow_neg (by linarith : 4 * a < 1)).const_mul
          ((2 / Real.pi) ^ (-4 * a)))).mono'
        (hc_zExp.norm.measurable.pow_const (-4 * a)).aestronglyMeasurable
        (h_ae_ne0.mono fun t ⟨ht, ht0⟩ ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
          exact ((Real.rpow_le_rpow_of_nonpos (mul_pos (by positivity) (abs_pos.mpr ht0))
            (norm_zExp_ge_of_mem_Icc ht.1 ht.2) (by linarith : -4 * a ≤ 0)).trans_eq
            (Real.mul_rpow (by positivity) (abs_nonneg t))).trans_eq (by simp [neg_mul])))
  have hg_int : IntervalIntegrable g volume (-Real.pi) Real.pi := by
    have hsub_m : Measurable (fun t : ℝ ↦ zExp t ^ (-(a : ℂ))) :=
      hc_zExp.measurable.pow measurable_const
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hpi_le).mpr
      (((intervalIntegrable_iff_integrableOn_Ioc_of_le hpi_le).mp (hf_int.const_mul 16)).mono'
        ((hsub_m.sub (measurable_const.mul (continuous_star.measurable.comp hsub_m))).norm.pow
          measurable_const).aestronglyMeasurable ((ae_restrict_mem measurableSet_Ioc).mono
          fun t _ ↦ by
            rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 4)]
            simpa only [g, f, mul_pow, show (2 : ℝ) ^ 4 = 16 by norm_num, norm_zExp_cpow_pow_four]
              using pow_le_pow_left₀ (norm_nonneg _)
                (norm_sub_sqrt_two_inv_star_le (zExp t ^ (-(a : ℂ)))) 4))
  have hA_eq : ‖A‖ ^ 4 = (2 * Real.pi)⁻¹ * ∫ t in (-Real.pi)..Real.pi, f t := by
    rw [show ‖A‖ ^ 4 = ∫ θ, ‖DiskHardySpace.radialLimit A θ‖ ^ 4 ∂unitCircleMeasure from by
        simpa only [rpow_four_eq_pow_four] using DiskHardySpace.norm_rpow_eq_integral_radialLimit A,
      integral_unitCircleMeasure_eq_intervalIntegral_neg_pi_pi]
    exact congrArg _ (intervalIntegral.integral_congr_ae (Set.uIoc_of_le hpi_le ▸
      ae_imp_of_ae_restrict (hrad.mono fun t ht ↦ by rw [ht, norm_zExp_cpow_pow_four])))
  have hB_ae : (B_sym : AddCircle (1 : ℝ) → ℂ) =ᵐ[unitCircleMeasure] fun θ ↦
      DiskHardySpace.radialLimit A θ - ((1 / Real.sqrt 2 : ℝ) : ℂ) *
        star (DiskHardySpace.radialLimit A θ) := by
    filter_upwards [Lp.coeFn_add (boundaryLp 4 A)
        (((-1 / Real.sqrt 2 : ℝ) : ℂ) • star (boundaryLp 4 A)),
      Lp.coeFn_smul ((-1 / Real.sqrt 2 : ℝ) : ℂ) (star (boundaryLp 4 A)),
      Lp.coeFn_star (boundaryLp 4 A), DiskHardySpace.radialLimit_ae_eq_boundaryLp 4 A]
      with θ hadd hsmul hst hr
    rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, hst, Pi.star_apply, ← hr, smul_eq_mul]
    push_cast; ring
  have hB_eq : ‖B_sym‖ ^ 4 = (2 * Real.pi)⁻¹ * ∫ t in (-Real.pi)..Real.pi, g t := by
    have hB_int : ∫ θ, ‖(B_sym : AddCircle (1 : ℝ) → ℂ) θ‖ ^ 4 ∂unitCircleMeasure =
        ∫ θ, ‖DiskHardySpace.radialLimit A θ - ((1 / Real.sqrt 2 : ℝ) : ℂ) *
          star (DiskHardySpace.radialLimit A θ)‖ ^ 4 ∂unitCircleMeasure :=
      integral_congr_ae (hB_ae.mono fun θ hθ ↦ by dsimp only; rw [hθ])
    rw [norm_lp_four_pow_four B_sym, hB_int,
      integral_unitCircleMeasure_eq_intervalIntegral_neg_pi_pi]
    congr 1; refine intervalIntegral.integral_congr_ae (Set.uIoc_of_le hpi_le ▸
      ae_imp_of_ae_restrict (hrad.mono fun t ht ↦ by dsimp only [g]; rw [ht]))
  have huIcc (x : ℝ) (h1 : -Real.pi ≤ x) (h2 : x ≤ Real.pi) :
      x ∈ Set.uIcc (-Real.pi) Real.pi := Set.mem_uIcc.mpr (Or.inl ⟨h1, h2⟩)
  refine ⟨?_, ?_⟩
  · rw [hA_eq]; refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr Real.two_pi_pos.le)
    have hev : ∫ t in (0 : ℝ)..(1 : ℝ), t ^ (-4 * a) = 1 / (1 - 4 * a) := by
      rw [integral_rpow (Or.inl (by linarith)), Real.one_rpow, Real.zero_rpow (by linarith),
        sub_zero, show -4 * a + 1 = 1 - 4 * a by ring, one_div]
    refine (hev ▸ intervalIntegral.integral_mono_ae_restrict zero_le_one
      (intervalIntegral.intervalIntegrable_rpow' (r := -4 * a) (by linarith))
      (hf_int.mono_set (Set.uIcc_subset_uIcc (huIcc 0 (by linarith [Real.pi_pos]) Real.pi_pos.le)
        (huIcc 1 (by linarith [Real.pi_pos]) (by linarith [Real.two_le_pi])))) ?_).trans
      (intervalIntegral.integral_mono_interval (by linarith [Real.pi_pos]) zero_le_one
        (by linarith [Real.two_le_pi]) (Eventually.of_forall fun _ ↦ by dsimp only [f]; positivity)
        hf_int)
    filter_upwards [ae_restrict_mem (measurableSet_Icc (a := (0 : ℝ)) (b := 1)),
      ae_restrict_of_ae ae_ne_zero_real] with t ht ht0
    exact Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr (zExp_ne_zero
      (by linarith [Real.pi_pos, ht.1]) (by linarith [ht.2, Real.two_le_pi]) ht0))
      ((norm_zExp_le_abs t).trans_eq (abs_of_pos (lt_of_le_of_ne ht.1 ht0.symm))) (by linarith)
  · have hδ_lt_pi : δ < Real.pi := hδ1.trans_lt (by linarith [Real.two_le_pi])
    have hnd := huIcc (-δ) (by linarith) (by linarith)
    have hd := huIcc δ (by linarith) hδ_lt_pi.le
    have hg1 := hg_int.mono_set (Set.uIcc_subset_uIcc_left hnd)
    have hg2 := hg_int.mono_set (Set.uIcc_subset_uIcc hnd hd)
    have hg3 := hg_int.mono_set (Set.uIcc_subset_uIcc_right hd)
    have h_inner_pt : ∀ t ∈ Set.Icc (-δ) δ, t ≠ 0 → g t ≤ (1 / 2 + ε₁) ^ 2 * f t :=
        fun t ht ht0 ↦ by
      have hz_ne := zExp_ne_zero (by linarith [ht.1]) (by linarith [ht.2]) ht0
      have hdiff : |2 * a * |(zExp t).arg| - Real.pi / 4| ≤ |a - 1 / 4| * Real.pi + δ / 4 := by
        rw [abs_arg_zExp (by linarith [ht.1]) (by linarith [ht.2]) ht0, show 2 * a *
          ((Real.pi - |t|) / 2) - Real.pi / 4 = (a - 1 / 4) * Real.pi + (-a * |t|) by ring]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_pos Real.pi_pos, abs_mul, abs_neg, abs_of_pos ha0, abs_abs]
        nlinarith [abs_le.mpr ht]
      have hcos_lb : 3 / 2 - Real.sqrt 2 * Real.cos (2 * a * (zExp t).arg) ≤ 1 / 2 + ε₁ := by
        rw [← Real.cos_abs (2 * a * _), abs_mul, abs_of_pos (by positivity : 0 < 2 * a)]
        have hlip := Real.abs_cos_sub_cos_le (Real.pi / 4) (2 * a * |(zExp t).arg|)
        rw [abs_sub_comm (Real.pi / 4)] at hlip
        have hcos_pi4 : Real.sqrt 2 * Real.cos (Real.pi / 4) = 1 := by
          rw [Real.cos_pi_div_four]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        have h2 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hlip.trans hdiff))
          (Real.sqrt_nonneg 2); dsimp only [ε₁]; linarith
      set w := zExp t ^ (-(a : ℂ)); have hpow4 := pow_le_pow_left₀ (sq_nonneg _) (by
        rw [norm_cpow_sub_sqrt_two_inv_star_sq hz_ne a]
        exact mul_le_mul_of_nonneg_right hcos_lb (sq_nonneg _) :
        ‖w - ((1 / Real.sqrt 2 : ℝ) : ℂ) * star w‖ ^ 2 ≤ (1 / 2 + ε₁) * ‖w‖ ^ 2) 2
      simpa only [g, f, w, ← pow_mul, mul_pow, show 2 * 2 = 4 by norm_num,
        norm_zExp_cpow_pow_four] using hpow4
    let c_δ := min (2 * δ / Real.pi) 1; have hcδ_pos : 0 < c_δ := lt_min (by positivity) zero_lt_one
    have h_outer_pt : ∀ t ∈ Set.Icc (-Real.pi) Real.pi, δ ≤ |t| → g t ≤ M_δ := fun t ht hdt ↦ by
      have hlb : c_δ ≤ ‖zExp t‖ := (min_le_left _ _).trans (((mul_le_mul_of_nonneg_left hdt
        (by positivity : 0 ≤ 2 / Real.pi)).trans (norm_zExp_ge_of_mem_Icc ht.1 ht.2)).trans_eq'
        (by ring))
      have hcpow_le : ‖zExp t ^ (-(a : ℂ))‖ ^ 4 ≤ c_δ⁻¹ := by
        rw [norm_zExp_cpow_pow_four, ← Real.rpow_neg_one c_δ]
        exact (Real.rpow_le_rpow_of_nonpos hcδ_pos hlb (by linarith)).trans
          (Real.rpow_le_rpow_of_exponent_ge hcδ_pos (min_le_right _ _) (by linarith))
      have h16 := pow_le_pow_left₀ (norm_nonneg _)
        (norm_sub_sqrt_two_inv_star_le (zExp t ^ (-(a : ℂ)))) 4
      rw [mul_pow, show (2 : ℝ) ^ 4 = 16 by norm_num] at h16
      exact h16.trans ((mul_le_mul_of_nonneg_left hcpow_le (by norm_num)).trans_eq
        (by dsimp [M_δ, c_δ]; rw [← div_eq_mul_inv]))
    have h_inner_int : ∫ t in (-δ)..δ, g t ≤ (1 / 2 + ε₁) ^ 2 * ∫ t in (-Real.pi)..Real.pi, f t :=
      (by rw [← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_mono_ae_restrict (by linarith) hg2
            ((hf_int.mono_set (Set.uIcc_subset_uIcc hnd hd)).const_mul _)
            (((ae_restrict_mem (measurableSet_Icc (a := -δ) (b := δ))).and
              (ae_restrict_of_ae ae_ne_zero_real)).mono fun t ⟨ht, ht0⟩ ↦
              h_inner_pt t ht ht0) : ∫ t in (-δ)..δ, g t ≤ (1 / 2 + ε₁) ^ 2 *
          ∫ t in (-δ)..δ, f t).trans (mul_le_mul_of_nonneg_left
        (intervalIntegral.integral_mono_interval (by linarith) (by linarith) hδ_lt_pi.le
          (Eventually.of_forall fun _ ↦ by dsimp only [f]; positivity) hf_int) (sq_nonneg _))
    have h_out (u v : ℝ) (huv : u ≤ v) (hgi : IntervalIntegrable g volume u v)
        (hs : ∀ t ∈ Set.Icc u v, t ∈ Set.Icc (-Real.pi) Real.pi ∧ δ ≤ |t|) :
        ∫ t in u..v, g t ≤ (v - u) * M_δ := (intervalIntegral.integral_mono_on huv hgi
      intervalIntegrable_const fun t ht ↦ h_outer_pt t (hs t ht).1 (hs t ht).2).trans_eq
      (by simp [intervalIntegral.integral_const, smul_eq_mul])
    have h1 : (2 * Real.pi)⁻¹ * ∫ t in (-δ)..δ, g t ≤ (1 / 2 + ε₁) ^ 2 * ‖A‖ ^ 4 := by
      rw [hA_eq, ← mul_assoc, mul_comm ((1 / 2 + ε₁) ^ 2), mul_assoc]
      exact mul_le_mul_of_nonneg_left h_inner_int (inv_nonneg.mpr Real.two_pi_pos.le)
    have h2 : ((2 * Real.pi)⁻¹ * ∫ t in (-Real.pi)..(-δ), g t) +
        ((2 * Real.pi)⁻¹ * ∫ t in δ..Real.pi, g t) ≤ M_δ := by
      have h_neg := h_out (-Real.pi) (-δ) (by linarith) hg1 fun t ht ↦
        ⟨⟨ht.1, by linarith [ht.2]⟩, by rw [abs_of_neg (by linarith [ht.2])]; linarith [ht.2]⟩
      have h_pos := h_out δ Real.pi (by linarith) hg3 fun t ht ↦
        ⟨⟨by linarith [ht.1], ht.2⟩, by rw [abs_of_pos (by linarith [ht.1])]; exact ht.1⟩
      have hsum_out : (∫ t in (-Real.pi)..(-δ), g t) + ∫ t in δ..Real.pi, g t ≤
          2 * Real.pi * M_δ := by
        linarith [mul_le_mul_of_nonneg_right (by linarith : 2 * (Real.pi - δ) ≤ 2 * Real.pi)
          (by dsimp [M_δ]; positivity : 0 ≤ M_δ)]
      rw [← mul_add]; exact (mul_le_mul_of_nonneg_left hsum_out
        (inv_nonneg.mpr Real.two_pi_pos.le)).trans_eq (by field_simp [Real.two_pi_pos.ne'])
    rw [hB_eq, ← intervalIntegral.integral_add_adjacent_intervals (hg1.trans hg2) hg3,
      ← intervalIntegral.integral_add_adjacent_intervals hg1 hg2, mul_add, mul_add]; linarith

private lemma exists_witness_gt_of_lt_sqrt_two {c : ℝ} (hc0 : 0 < c) (hc : c < Real.sqrt 2) :
    ∃ A R : DiskHardySpace 4, R 0 = 0 ∧
      c * ‖boundaryLp 4 A + star (boundaryLp 4 R)‖ < ‖A‖ := by
  let c' : ℝ := (c + Real.sqrt 2) / 2
  have hcc' : c < c' := (by dsimp [c']; linarith); have hc'pos : 0 < c' := lt_trans hc0 hcc'
  have hc'4_lt : c' ^ 4 < 4 := sqrt_two_pow_four ▸
    pow_lt_pow_left₀ (by dsimp [c']; linarith) hc'pos.le (by norm_num)
  let r₀ : ℝ := min (1 / 4) ((1 / c' ^ 4 - 1 / 4) / 3)
  have hr0_pos : 0 < r₀ := lt_min (by norm_num) <|
    div_pos (sub_pos.mpr (one_div_lt_one_div_of_lt (pow_pos hc'pos 4) hc'4_lt)) (by norm_num)
  have hr0_sq : (1 / 2 + r₀) ^ 2 + r₀ < 1 / c' ^ 4 := by
    have : r₀ ^ 2 ≤ r₀ / 4 := by nlinarith [min_le_left (1 / 4) ((1 / c' ^ 4 - 1 / 4) / 3)]
    linarith [min_le_right (1 / 4) ((1 / c' ^ 4 - 1 / 4) / 3)]
  let δ : ℝ := min 1 (r₀ / 2); have hδ0 : 0 < δ := lt_min zero_lt_one (by positivity)
  have hδ_bound : Real.sqrt 2 * (δ / 4) ≤ r₀ / 2 := by
    have : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    nlinarith [Real.sqrt_nonneg 2, min_le_right (1 : ℝ) (r₀ / 2)]
  let M_δ : ℝ := 16 / min (2 * δ / Real.pi) 1; let K_diff : ℝ := 1 / c - 1 / c'
  have hK_pos : 0 < K_diff := sub_pos.mpr (one_div_lt_one_div_of_lt hc0 hcc')
  let D : ℝ := max ((M_δ + 1) / r₀) ((1 / 4) / K_diff ^ 4)
  have hD_pos : 0 < D := lt_of_lt_of_le (by dsimp [M_δ]; positivity) (le_max_left _ _)
  let η : ℝ := min (1 / 8) (min (r₀ / (2 * Real.sqrt 2 * Real.pi)) ((1 / D) / (8 * Real.pi)))
  have hη_pos : 0 < η := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  let a : ℝ := 1 / 4 - η
  have ha0 : 0 < a := by have : η ≤ 1 / 8 := min_le_left _ _; dsimp [a]; linarith
  have ha1 : a < 1 / 4 := by dsimp [a]; linarith
  obtain ⟨hA_lb, hB_ub⟩ := powerSubOne_lower_and_ratio_bound ha0 ha1 hδ0 (min_le_left _ _)
  let A := DiskHardySpace.powerSubOneOfPos 4 (by norm_num) (a : ℂ) (by simpa using ha1)
  let R := ((-1 / Real.sqrt 2 : ℝ) : ℂ) • (A - monomial 4 0)
  change (2 * Real.pi)⁻¹ * (1 / (1 - 4 * a)) ≤ ‖A‖ ^ 4 at hA_lb
  rw [show 1 - 4 * a = 4 * η by dsimp [a]; ring] at hA_lb
  have hR0 : R 0 = 0 := by simp [R, A, monomial_apply_of_mem _ (mem_ball_self zero_lt_one),
    DiskHardySpace.powerSubOneOfPos_apply_of_mem _ _ _ _ (mem_ball_self zero_lt_one)]
  have hA_pos : 0 < ‖A‖ := (norm_nonneg A).lt_of_ne' fun h0 ↦
    (lt_of_lt_of_le (by positivity) hA_lb).ne' (by rw [h0, zero_pow (by norm_num)])
  have hD_le : D ≤ ‖A‖ ^ 4 := hA_lb.trans' <| by
    rw [inv_mul_eq_div, div_div, le_div_iff₀ (by positivity)]
    calc D * (4 * η * (2 * Real.pi)) = (8 * Real.pi * D) * η := by ring
      _ ≤ (8 * Real.pi * D) * ((1 / D) / (8 * Real.pi)) :=
          mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) (by positivity)
      _ = 1 := by field_simp [Real.pi_ne_zero, hD_pos.ne']
  have hε₁_le : Real.sqrt 2 * (|a - 1 / 4| * Real.pi + δ / 4) ≤ r₀ := by
    have habs : |a - 1 / 4| = η := by
      rw [show a - 1 / 4 = -η by dsimp [a]; ring, abs_neg, abs_of_pos hη_pos]
    have hmul : Real.sqrt 2 * (η * Real.pi) ≤ r₀ / 2 := calc
      Real.sqrt 2 * (η * Real.pi) = (Real.sqrt 2 * Real.pi) * η := by ring
      _ ≤ (Real.sqrt 2 * Real.pi) * (r₀ / (2 * Real.sqrt 2 * Real.pi)) :=
          mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) (by positivity)
      _ = r₀ / 2 := by
          field_simp [Real.pi_ne_zero, (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
    rw [habs, mul_add]; linarith
  let B_sym := boundaryLp 4 A + ((-1 / Real.sqrt 2 : ℝ) : ℂ) • star (boundaryLp 4 A)
  have hB_sym_lt : ‖B_sym‖ < ‖A‖ / c' := (pow_lt_pow_iff_left₀ (norm_nonneg B_sym)
      (div_nonneg hA_pos.le hc'pos.le) (by norm_num : 4 ≠ 0)).mp <| calc
    ‖B_sym‖ ^ 4 ≤ ((1 / 2 + r₀) ^ 2 + r₀) * ‖A‖ ^ 4 := hB_ub.trans (by
      linarith [(div_le_iff₀ hr0_pos).mp ((le_max_left _ _).trans hD_le), mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (add_le_add_right hε₁_le (1 / 2)) 2)
        (pow_nonneg (norm_nonneg A) 4)])
    _ < (1 / c' ^ 4) * ‖A‖ ^ 4 := mul_lt_mul_of_pos_right hr0_sq (pow_pos hA_pos 4)
    _ = (‖A‖ / c') ^ 4 := by field_simp [hc'pos.ne']
  have h_const_le : 1 / Real.sqrt 2 ≤ K_diff * ‖A‖ := (pow_le_pow_iff_left₀ (by positivity)
      (mul_nonneg hK_pos.le hA_pos.le) (by norm_num : 4 ≠ 0)).mp <| by
    rw [div_pow, one_pow, sqrt_two_pow_four, mul_pow]
    exact ((div_le_iff₀ (pow_pos hK_pos 4)).mp ((le_max_right _ _).trans hD_le)).trans_eq
      (mul_comm _ _)
  have hQ_lt : ‖boundaryLp 4 A + star (boundaryLp 4 R)‖ < ‖A‖ / c := by
    have hm : ‖((1 / Real.sqrt 2 : ℝ) : ℂ) • star (boundaryLp 4 (monomial 4 0))‖ =
        1 / Real.sqrt 2 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_star_lp,
        (boundaryLp 4).norm_map, norm_monomial, mul_one]
    have hQ_eq : boundaryLp 4 A + star (boundaryLp 4 R) =
        B_sym + ((1 / Real.sqrt 2 : ℝ) : ℂ) • star (boundaryLp 4 (monomial 4 0)) := by
      dsimp only [R, B_sym]; rw [map_smul, map_sub, star_lp_ofReal_smul, star_lp_sub,
        show ((-1 / Real.sqrt 2 : ℝ) : ℂ) = -((1 / Real.sqrt 2 : ℝ) : ℂ) by push_cast; ring,
        neg_smul, neg_smul, smul_sub]; abel
    rw [hQ_eq]
    calc ‖B_sym + ((1 / Real.sqrt 2 : ℝ) : ℂ) • star (boundaryLp 4 (monomial 4 0))‖
        ≤ ‖B_sym‖ + 1 / Real.sqrt 2 := (norm_add_le _ _).trans_eq (by rw [hm])
      _ < ‖A‖ / c' + K_diff * ‖A‖ := add_lt_add_of_lt_of_le hB_sym_lt h_const_le
      _ = ‖A‖ / c := by dsimp [K_diff]; ring
  exact ⟨A, R, hR0, (mul_lt_mul_of_pos_left hQ_lt hc0).trans_eq (mul_div_cancel₀ _ hc0.ne')⟩
private lemma rieszProjectionFour_add_star_eq {A R : DiskHardySpace 4} (hR0 : R 0 = 0) :
    rieszProjectionFour (boundaryLp 4 A + star (boundaryLp 4 R)) = A := ext_of_taylorCoeffCLM_eq
  fun n ↦ by rw [fourierCoeff_boundaryLp_rieszProjectionFour, fourierCoeff_lp_add,
    fourierCoeff_boundaryLp_nat 4 n A, fourierCoeff_star_lp, fourierCoeff_bd4_neg_eq_zero hR0 n,
    star_zero, add_zero]

/-- Exact operator norm of `rieszProjectionFour` (`eqn:Riesz` at `p = 4`, `Arxiv_NormBH4.tex:330`):
`‖rieszProjectionFour‖ = Real.sqrt 2`. -/
theorem norm_rieszProjectionFour : ‖rieszProjectionFour‖ = Real.sqrt 2 := by
  refine le_antisymm norm_rieszProjectionFour_le (le_of_forall_lt fun c hc ↦ ?_)
  let c' : ℝ := max c 1
  obtain ⟨A, R, hR0, hlt⟩ := exists_witness_gt_of_lt_sqrt_two (lt_of_lt_of_le zero_lt_one
    (le_max_right c 1)) (max_lt hc (Real.lt_sqrt_of_sq_lt (by norm_num)))
  set Q := boundaryLp 4 A + star (boundaryLp 4 R)
  have hmul : c' * ‖Q‖ < ‖rieszProjectionFour‖ * ‖Q‖ := calc
    c' * ‖Q‖ < ‖A‖ := hlt
    _ = ‖rieszProjectionFour Q‖ := by rw [rieszProjectionFour_add_star_eq hR0]
    _ ≤ ‖rieszProjectionFour‖ * ‖Q‖ := rieszProjectionFour.le_opNorm Q
  exact (le_max_left c 1).trans_lt (lt_of_mul_lt_mul_right hmul (norm_nonneg Q))

/-- Exact value `1 / Real.sin (Real.pi / 4) = Real.sqrt 2` matching `eqn:Riesz` at `p = 4`
(`Arxiv_NormBH4.tex:330`). -/
theorem one_div_sin_pi_div_four : 1 / Real.sin (Real.pi / 4) = Real.sqrt 2 := by
  rw [Real.sin_pi_div_four, one_div_div, div_eq_iff (Real.sqrt_pos.mpr (by norm_num)).ne',
    ← sq, Real.sq_sqrt (by norm_num)]

private lemma backwardShiftCLM_pow_forwardShiftCLM_pow (p : ℝ) [Fact (1 ≤ p)] (n : ℕ)
    (f : DiskHardySpace p) : (backwardShiftCLM p ^ n) ((forwardShiftCLM p ^ n) f) = f := by
  induction n with | zero => simp | succ n ih =>
    conv_lhs => arg 2; rw [pow_succ']
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.comp_apply, backwardShiftCLM_pow_succ_comp_forwardShiftCLM, ih]
private lemma backwardShiftCLM_pow_monomial_eq_zero (p : ℝ) [Fact (1 ≤ p)] {m N : ℕ}
    (hm : m < N) : (backwardShiftCLM p ^ N) (monomial p m) = 0 := ext_of_taylorCoeffCLM_eq fun j ↦
  by rw [taylorCoeffCLM_backwardShiftCLM_pow, taylorCoeffCLM_monomial, map_zero,
    ite_eq_right (by omega)]

/-- Asymptotic limit of the iterate norms (`eqn:Riesz` at `p = 4`, `Arxiv_NormBH4.tex:329-331`):
`‖backwardShiftCLM 4 ^ n‖ → Real.sqrt 2` as `n → ∞`. -/
theorem tendsto_norm_backwardShiftCLM_four_pow :
    Filter.Tendsto (fun n : ℕ ↦ ‖backwardShiftCLM 4 ^ n‖) Filter.atTop (𝓝 (Real.sqrt 2)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  let c : ℝ := max (1 / 2) (Real.sqrt 2 - ε / 2)
  have hc0 : 0 < c := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  obtain ⟨A, R, hR0, hlt⟩ := exists_witness_gt_of_lt_sqrt_two hc0
    (max_lt (Real.lt_sqrt_of_sq_lt (by norm_num)) (by linarith))
  set Q := boundaryLp 4 A + star (boundaryLp 4 R)
  let δ : ℝ := (‖A‖ - c * ‖Q‖) / (2 * (1 + 2 * c))
  have hδ : 0 < δ := div_pos (sub_pos.mpr hlt) (by positivity)
  obtain ⟨P, -, hPA⟩ := Metric.mem_closure_iff.mp (dense_span_monomial 4 A) δ hδ
  obtain ⟨R₀, hR₀_mem, hR₀R⟩ :=
    Metric.mem_closure_iff.mp (dense_span_monomial 4 R) (δ / 2) (half_pos hδ)
  rw [dist_comm, dist_eq_norm] at hPA hR₀R
  let R_poly := R₀ - (R₀ 0) • monomial 4 0
  have hR_poly_0 : R_poly 0 = 0 := by
    simp [R_poly, monomial_apply_of_mem 0 (mem_ball_self zero_lt_one)]
  have hR₀_0_le : ‖R₀ 0‖ ≤ ‖R₀ - R‖ := by
    have h := DiskHardySpace.norm_apply_le (R₀ - R) (mem_ball_self zero_lt_one)
    rwa [DiskHardySpace.sub_apply, hR0, sub_zero, norm_zero, add_zero, sub_zero, div_one,
      Real.one_rpow, one_mul] at h
  have hR_poly_dist : ‖R_poly - R‖ < δ := by
    rw [show R_poly - R = (R₀ - R) - (R₀ 0) • monomial 4 0 from sub_right_comm _ _ _]
    exact (norm_sub_le _ _).trans_lt (by rw [norm_smul, norm_monomial, mul_one]; linarith)
  set Q_poly := boundaryLp 4 P + star (boundaryLp 4 R_poly)
  have hcQ_lt_P : c * ‖Q_poly‖ < ‖P‖ := by
    have hsub : Q_poly - Q = boundaryLp 4 (P - A) + star (boundaryLp 4 (R_poly - R)) := by
      symm; rw [map_sub, map_sub, star_lp_sub]; exact (add_sub_add_comm _ _ _ _).symm
    have hndiff : ‖Q_poly - Q‖ ≤ ‖P - A‖ + ‖R_poly - R‖ := hsub ▸ (norm_add_le _ _).trans_eq
      (by rw [(boundaryLp 4).norm_map, norm_star_lp, (boundaryLp 4).norm_map])
    have hQ_poly_lt : ‖Q_poly‖ < ‖Q‖ + 2 * δ :=
      lt_of_le_of_lt (by simpa [add_sub_cancel] using norm_add_le Q (Q_poly - Q)) (by linarith)
    have hP_lb : ‖A‖ - δ < ‖P‖ := by linarith [norm_sub_norm_le A P, norm_sub_rev A P]
    have hgap : δ + 2 * (c * δ) = (‖A‖ - c * ‖Q‖) / 2 := by
      dsimp only [δ]; field_simp [show 1 + 2 * c ≠ 0 by positivity]
    linarith [mul_lt_mul_of_pos_left hQ_poly_lt hc0]
  obtain ⟨s, _, hR_sum⟩ := exists_finset_sum_of_mem_span (monomial 4)
    (Submodule.sub_mem _ hR₀_mem (Submodule.smul_mem _ (R₀ 0) (Submodule.subset_span ⟨0, rfl⟩)))
  let N : ℕ := s.sup id + 1
  have hR_vanish : ∀ m : ℕ, N ≤ m → taylorCoeffCLM 4 m R_poly = 0 := fun m hm ↦ by
    dsimp only [R_poly]; rw [hR_sum, map_sum]; refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_lt : k < N := Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)
    rw [map_smul, taylorCoeffCLM_monomial, ite_eq_right (by omega), smul_zero]
  let cR : ℕ → ℂ := fun k ↦ star (taylorCoeffCLM 4 (N - k) R_poly)
  have hR_anti : (∑ k ∈ Finset.range N, star (cR k) • monomial 4 (N - k)) = R_poly :=
    ext_of_taylorCoeffCLM_eq fun m ↦ by
      rw [map_sum]; simp only [map_smul, taylorCoeffCLM_monomial, smul_eq_mul, mul_ite, mul_one,
        mul_zero, cR, star_star]
      rcases eq_or_ne m 0 with rfl | hm0
      · rw [taylorCoeffCLM_zero_eq_apply, hR_poly_0]
        exact Finset.sum_eq_zero fun k hk ↦ ite_eq_right (by rw [Finset.mem_range] at hk; omega)
      · rcases le_or_gt N m with hmN | hmN
        · rw [hR_vanish m hmN]; refine Finset.sum_eq_zero fun k _ ↦ ?_
          split_ifs with h <;> [exact hR_vanish _ (h ▸ hmN); rfl]
        · rw [Finset.sum_eq_single (N - m) (fun k hk _ ↦ ite_eq_right (by
              rw [Finset.mem_range] at hk; omega))
            (fun h ↦ (h (Finset.mem_range.mpr (by omega))).elim),
            ite_eq_left (by omega), Nat.sub_sub_self hmN.le]
  let g := (forwardShiftCLM 4 ^ N) P + ∑ k ∈ Finset.range N, cR k • monomial 4 k
  have hBg : (backwardShiftCLM 4 ^ N) g = P := by
    dsimp only [g]; rw [map_add, backwardShiftCLM_pow_forwardShiftCLM_pow, map_sum,
      Finset.sum_eq_zero fun k hk ↦ by rw [map_smul, backwardShiftCLM_pow_monomial_eq_zero 4
        (Finset.mem_range.mp hk), smul_zero], add_zero]
  have hgn : ‖g‖ = ‖Q_poly‖ := by simpa only [hR_anti] using norm_shift_add_sum_eq N P cR
  have hc_lt_BN : c < ‖backwardShiftCLM 4 ^ N‖ := lt_of_mul_lt_mul_right (by
    calc c * ‖g‖ = c * ‖Q_poly‖ := by rw [hgn]
      _ < ‖(backwardShiftCLM 4 ^ N) g‖ := by rwa [hBg]
      _ ≤ ‖backwardShiftCLM 4 ^ N‖ * ‖g‖ := (backwardShiftCLM 4 ^ N).le_opNorm g) (norm_nonneg g)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hlo : Real.sqrt 2 - ε < ‖backwardShiftCLM 4 ^ n‖ :=
    (lt_of_lt_of_le (by linarith) (le_max_right _ _)).trans_le (hc_lt_BN.le.trans
      ((monotone_nat_of_le_succ (norm_backwardShiftCLM_pow_mono 4)) hn))
  have hhi := norm_backwardShiftCLM_four_pow_le_sqrt_two n
  rw [Real.dist_eq, abs_sub_lt_iff]; constructor <;> linarith

/-- Equivalent limit formulation `‖backwardShiftCLM 4 ^ n‖ → ‖rieszProjectionFour‖`. -/
theorem tendsto_norm_backwardShiftCLM_four_pow_rieszProjection :
    Filter.Tendsto (fun n : ℕ ↦ ‖backwardShiftCLM 4 ^ n‖) Filter.atTop
      (𝓝 ‖rieszProjectionFour‖) := by
  rw [norm_rieszProjectionFour]; exact tendsto_norm_backwardShiftCLM_four_pow

end SharpLowerBound

end Papers.arxiv_2605_10469
