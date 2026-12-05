module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marouan Mizmizi, Sanzhar Yergaliev, "From
   Focusing to Con-Focusing: Optimal Power Transfer in Line-of-Sight Near-Field MIMO",
   arXiv:2606.28454 (v1), https://arxiv.org/abs/2606.28454. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2606_28454.ClosedForm
public import Papers.arxiv_2606_28454.Discretization
public import Papers.arxiv_2606_28454.Eigenbound
public import Papers.arxiv_2606_28454.Model
public import Papers.arxiv_2606_28454.Oscillatory

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Lp.Matrix
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import TauCeti.Analysis.PSeries

/-!
# Free-Space Path-Loss Amplitude Perturbation Bounds

Formalization under standard Lean axioms of Proposition 1(b) (`prop:amplitude`) and Proposition S2
(`prop:pathloss`) of Marouan Mizmizi and Sanzhar Yergaliev, *From Focusing to Con-Focusing:
Optimal Power Transfer in Line-of-Sight Near-Field MIMO* (`arXiv:2606.28454v1`).

## Source correspondence

- `main.tex`, Section III.C (`prop:amplitude`(b)): `pathLossTaper`, `pathLossEta`,
  `exists_pathLoss_relative_bounds`.
- `supplementary.tex`, Appendix C (`prop:pathloss`): `one_sub_pathLossTaper_bounds`,
  `norm_focusingFieldAmp_sub_le`, `abs_focusingGainAmp_sub_continuous_le`,
  `norm_steeringFieldAmp_sub_le`, `abs_steeringGainAmp_sub_continuous_le`,
  `norm_fresnelChannelOpAmp_sub_le`, `abs_eigenboundContAmp_sub_le`,
  `abs_discreteEigenbound_fresnelChannelMatrixAmp_sub_le`,
  `abs_discreteEigenbound_losChannelMatrixAmplitude_sub_le`,
  `benchmarkLink30GHz_discretization_witness`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped InnerProductSpace Matrix Topology

namespace Papers.arxiv_2606_28454

private lemma norm_exp_neg_I_real (θ : ℝ) : ‖Complex.exp (-Complex.I * (θ : ℂ))‖ = 1 := by
  rw [show -Complex.I * (θ : ℂ) = Complex.I * ((-θ : ℝ) : ℂ) by push_cast; ring]
  exact Complex.norm_exp_I_mul_ofReal (-θ)

private lemma norm_integral_Icc_half_le {f : ℝ → ℂ} {B : ℝ}
    (h : ∀ t ∈ Icc (-1 / 2 : ℝ) (1 / 2), ‖f t‖ ≤ B) :
    ‖∫ t in (-1 / 2 : ℝ)..(1 / 2), f t‖ ≤ B := by
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := -1 / 2) (b := 1 / 2) (C := B)
    fun t ht ↦ h t (Ioc_subset_Icc_self (uIoc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2) ▸ ht))
  rwa [show |(1 / 2 : ℝ) - (-1 / 2)| = 1 by norm_num, mul_one] at h1

private lemma abs_norm_sq_sub_norm_sq_le_rel {E : Type*} [SeminormedAddCommGroup E] {z w : E}
    {δ : ℝ} (hδ : 0 ≤ δ) (h : ‖z - w‖ ≤ δ * ‖w‖) :
    |‖z‖ ^ 2 - ‖w‖ ^ 2| ≤ (2 + δ) * δ * ‖w‖ ^ 2 := by
  have hab : |‖z‖ - ‖w‖| ≤ δ * ‖w‖ := (abs_norm_sub_norm_le z w).trans h
  have hsum : ‖z‖ + ‖w‖ ≤ (2 + δ) * ‖w‖ := by linarith [(abs_le.mp hab).2]
  rw [show ‖z‖ ^ 2 - ‖w‖ ^ 2 = (‖z‖ + ‖w‖) * (‖z‖ - ‖w‖) by ring, abs_mul,
    abs_of_nonneg (add_nonneg (norm_nonneg z) (norm_nonneg w))]
  exact (mul_le_mul hsum hab (abs_nonneg _) (by positivity)).trans_eq (by ring)

private lemma apertureMeasure_eq_restrict :
    apertureMeasure = (volume : Measure ℝ).restrict (Icc (-1 / 2 : ℝ) (1 / 2)) := rfl

/-! ### Part 3: Free-Space Path-Loss Perturbation via Fourier Decomposition (`prop:pathloss`) -/

/-- Free-space spherical-wave amplitude taper $A(s; D) = (1 + s^2 / D^2)^{-1/2}$. -/
def pathLossTaper (D s : ℝ) : ℝ := 1 / Real.sqrt (1 + s ^ 2 / D ^ 2)

theorem pathLossTaper_nonneg (D s : ℝ) : 0 ≤ pathLossTaper D s :=
  div_nonneg zero_le_one (Real.sqrt_nonneg _)
theorem pathLossTaper_le_one (D s : ℝ) : pathLossTaper D s ≤ 1 := by
  rw [pathLossTaper, div_le_one (Real.sqrt_pos.mpr (by positivity))]
  exact Real.one_le_sqrt.mpr (by linarith [div_nonneg (sq_nonneg s) (sq_nonneg D)])
@[simp] theorem pathLossTaper_zero (D : ℝ) : pathLossTaper D 0 = 1 := by simp [pathLossTaper]
@[simp] theorem pathLossTaper_neg (D s : ℝ) : pathLossTaper D (-s) = pathLossTaper D s := by
  simp [pathLossTaper]

private lemma continuous_pathLossTaper (D : ℝ) : Continuous (pathLossTaper D) :=
  continuous_const.div (Continuous.sqrt (by fun_prop))
    fun _ ↦ (Real.sqrt_pos.mpr (by positivity)).ne'

/-- Exact geometric identity `D / r(x, y) = pathLossTaper D (x - y)` (`prop:amplitude`(b)). -/
theorem distance_div_pathLength_eq_pathLossTaper (L : LinearApertureLink) (x y : ℝ) :
    L.distance / pathLength L x y = pathLossTaper L.distance (x - y) := by
  have hD := L.distance_pos
  rw [pathLength_eq_sqrt, pathLossTaper,
    show L.distance ^ 2 + (x - y) ^ 2 = L.distance ^ 2 * (1 + (x - y) ^ 2 / L.distance ^ 2) by
      field_simp [hD.ne'],
    Real.sqrt_mul (sq_nonneg L.distance), Real.sqrt_sq hD.le, div_mul_eq_div_div, div_self hD.ne']

/-- Dimensionless paraxial path-loss amplitude-variation parameter
$\eta = (L_{\mathrm{t}} + L_{\mathrm{r}})^2 / (8 D^2)$ (`main.tex:901`, `supplementary.tex:241`). -/
def pathLossEta (L : LinearApertureLink) : ℝ :=
  (L.txApertureLen + L.rxApertureLen) ^ 2 / (8 * L.distance ^ 2)

theorem pathLossEta_pos (L : LinearApertureLink) : 0 < pathLossEta L := by
  have := L.txApertureLen_pos; have := L.rxApertureLen_pos; have := L.distance_pos
  rw [pathLossEta]; positivity
theorem pathLossEta_nonneg (L : LinearApertureLink) : 0 ≤ pathLossEta L := (pathLossEta_pos L).le

theorem one_sub_pathLossTaper_le_sq_div {D s : ℝ} (hD : D ≠ 0) :
    0 ≤ 1 - pathLossTaper D s ∧ 1 - pathLossTaper D s ≤ s ^ 2 / (2 * D ^ 2) := by
  refine ⟨sub_nonneg.mpr (pathLossTaper_le_one D s), ?_⟩
  set r := Real.sqrt (1 + s ^ 2 / D ^ 2)
  have hr_ge1 : 1 ≤ r := Real.one_le_sqrt.mpr (by linarith [div_nonneg (sq_nonneg s) (sq_nonneg D)])
  have hr_sq : r ^ 2 = 1 + s ^ 2 / D ^ 2 := Real.sq_sqrt (by positivity)
  rw [pathLossTaper, show 1 - 1 / r = (r ^ 2 - 1) / (r * (r + 1)) by
    field_simp [(by linarith : r ≠ 0), (by linarith : r + 1 ≠ 0)]; ring, hr_sq, add_sub_cancel_left]
  exact (div_le_div_of_nonneg_left (by positivity) zero_lt_two (by nlinarith)).trans_eq (by ring)

/-- Pointwise path-loss deviation bound across both apertures (`supplementary.tex:241`). -/
theorem one_sub_pathLossTaper_bounds (L : LinearApertureLink) {x y : ℝ}
    (hx : x ∈ Icc (-L.txApertureLen / 2) (L.txApertureLen / 2))
    (hy : y ∈ Icc (-L.rxApertureLen / 2) (L.rxApertureLen / 2)) :
    0 ≤ 1 - pathLossTaper L.distance (x - y) ∧
      1 - pathLossTaper L.distance (x - y) ≤ pathLossEta L := by
  obtain ⟨h0, hsq⟩ := one_sub_pathLossTaper_le_sq_div (s := x - y) L.distance_ne_zero
  refine ⟨h0, hsq.trans ?_⟩
  have hpow : (x - y) ^ 2 ≤ ((L.txApertureLen + L.rxApertureLen) / 2) ^ 2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg (x - y))
      (abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩) 2
  rw [pathLossEta]; exact (div_le_div_of_nonneg_right hpow (by positivity)).trans_eq (by ring)

/-- Path-loss-weighted continuous focusing field amplitude. -/
def focusingFieldAmp (L : LinearApertureLink) : ℂ :=
  ∫ u in (-1 / 2 : ℝ)..(1 / 2), ∫ v in (-1 / 2 : ℝ)..(1 / 2),
    ((pathLossTaper L.distance (L.txApertureLen * u - L.rxApertureLen * v) : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((2 * Real.pi * fresnelNumber L * u * v : ℝ) : ℂ))
/-- Path-loss-weighted continuous focusing gain $G_{\mathrm{foc}}^{\mathrm{amp}}$. -/
def focusingGainAmp (L : LinearApertureLink) : ℝ := ‖focusingFieldAmp L‖ ^ 2

/-- Path-loss-weighted continuous steering field amplitude. -/
def steeringFieldAmp (L : LinearApertureLink) : ℂ :=
  ∫ u in (-1 / 2 : ℝ)..(1 / 2), ∫ v in (-1 / 2 : ℝ)..(1 / 2),
    ((pathLossTaper L.distance (L.txApertureLen * u - L.rxApertureLen * v) : ℝ) : ℂ) *
      Complex.exp (-Complex.I *
        ((wavenumber L * (L.txApertureLen * u - L.rxApertureLen * v) ^ 2 /
          (2 * L.distance) : ℝ) : ℂ))
/-- Path-loss-weighted continuous steering gain $G_{\mathrm{FF}}^{\mathrm{amp}}$. -/
def steeringGainAmp (L : LinearApertureLink) : ℝ := ‖steeringFieldAmp L‖ ^ 2

theorem norm_focusingFieldAmp_le_one (L : LinearApertureLink) : ‖focusingFieldAmp L‖ ≤ 1 := by
  refine norm_integral_Icc_half_le fun u _ ↦ norm_integral_Icc_half_le fun v _ ↦ ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pathLossTaper_nonneg _ _),
    Complex.norm_exp_I_mul_ofReal, mul_one]; exact pathLossTaper_le_one _ _
theorem norm_steeringFieldAmp_le_one (L : LinearApertureLink) : ‖steeringFieldAmp L‖ ≤ 1 := by
  refine norm_integral_Icc_half_le fun u _ ↦ norm_integral_Icc_half_le fun v _ ↦ ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pathLossTaper_nonneg _ _),
    norm_exp_neg_I_real, mul_one]; exact pathLossTaper_le_one _ _

private lemma prod_apertureMeasure_eq :
    apertureMeasure.prod apertureMeasure =
      (volume : Measure (ℝ × ℝ)).restrict
        (Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Icc (-1 / 2 : ℝ) (1 / 2)) := by
  rw [apertureMeasure_eq_restrict, Measure.volume_eq_prod, ← Measure.prod_restrict]

private lemma integrable_of_continuous_prod {g : ℝ × ℝ → ℂ} (hg : Continuous g) :
    Integrable g (apertureMeasure.prod apertureMeasure) := by
  rw [prod_apertureMeasure_eq]
  exact hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

private lemma double_intervalIntegral_eq_prod {g : ℝ → ℝ → ℂ}
    (hg : Continuous (Function.uncurry g)) :
    (∫ u in (-1 / 2 : ℝ)..(1 / 2), ∫ v in (-1 / 2 : ℝ)..(1 / 2), g u v) =
      ∫ p : ℝ × ℝ, g p.1 p.2 ∂(apertureMeasure.prod apertureMeasure) := by
  have hle : (-1 / 2 : ℝ) ≤ 1 / 2 := by norm_num
  have h := MeasureTheory.integral_prod (μ := apertureMeasure) (ν := apertureMeasure)
    (fun p : ℝ × ℝ ↦ g p.1 p.2) (integrable_of_continuous_prod hg)
  rw [h, intervalIntegral.integral_of_le hle, ← integral_Icc_eq_integral_Ioc]
  exact setIntegral_congr_fun measurableSet_Icc fun _ _ ↦ by
    rw [intervalIntegral.integral_of_le hle, ← integral_Icc_eq_integral_Ioc]

private lemma exists_pathLossTaper_fourier_decomp {D c : ℝ} (hD : 0 < D) (hc : 0 < c) :
    ∃ coeff : ℤ → ℂ, Summable (fun n ↦ ‖coeff n‖) ∧
      (∑' n : ℤ, ‖coeff n‖) ≤ 3 * (c ^ 2 / (2 * D ^ 2)) ∧
      ∀ s ∈ Icc (-c) c, HasSum (fun n : ℤ ↦ coeff n *
        Complex.exp (Complex.I * ((Real.pi * (n : ℝ) / c * s : ℝ) : ℂ)))
        ((pathLossTaper D s - 1 : ℝ) : ℂ) := by
  set η : ℝ := c ^ 2 / (2 * D ^ 2)
  let r : ℝ → ℝ := fun s ↦ Real.sqrt (1 + s ^ 2 / D ^ 2)
  let a : ℝ → ℂ := fun s ↦ ((pathLossTaper D s - 1 : ℝ) : ℂ)
  let a' : ℝ → ℂ := fun s ↦ ((-s / (D ^ 2 * r s ^ 3) : ℝ) : ℂ)
  let a'' : ℝ → ℂ := fun s ↦ (((2 * s ^ 2 / D ^ 2 - 1) / (D ^ 2 * r s ^ 5) : ℝ) : ℂ)
  have hr_ge1 : ∀ s : ℝ, 1 ≤ r s := fun s ↦
    Real.one_le_sqrt.mpr (by linarith [div_nonneg (sq_nonneg s) (sq_nonneg D)])
  have hr_sq : ∀ s : ℝ, r s ^ 2 = 1 + s ^ 2 / D ^ 2 := fun s ↦ Real.sq_sqrt (by positivity)
  have ha_d : ∀ s : ℝ, HasDerivAt a (a' s) s := fun s ↦ by
    have hpos : 0 < 1 + s ^ 2 / D ^ 2 := by positivity
    have hr_ne : r s ≠ 0 := (lt_of_lt_of_le zero_lt_one (hr_ge1 s)).ne'
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2 / D ^ 2) (2 * s / D ^ 2) s := by
      simpa [two_mul] using (((hasDerivAt_pow 2 s).div_const (D ^ 2)).const_add 1)
    have h2 : HasDerivAt a ((-(2 * s / D ^ 2 / (2 * r s)) / r s ^ 2 : ℝ) : ℂ) s :=
      ((((h1.sqrt hpos.ne').inv hr_ne).sub_const 1).ofReal_comp).congr_of_eventuallyEq
        (.of_forall fun t ↦ by simp only [a, pathLossTaper, one_div, Pi.inv_apply])
    refine h2.congr_deriv ?_; dsimp only [a']; congr 1
    field_simp [hD.ne', hr_ne]
  have ha'_d : ∀ s : ℝ, HasDerivAt a' (a'' s) s := fun s ↦ by
    have hpos : 0 < 1 + s ^ 2 / D ^ 2 := by positivity
    have hr_ne : r s ≠ 0 := (lt_of_lt_of_le zero_lt_one (hr_ge1 s)).ne'
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2 / D ^ 2) (2 * s / D ^ 2) s := by
      simpa [two_mul] using (((hasDerivAt_pow 2 s).div_const (D ^ 2)).const_add 1)
    have hd_den : HasDerivAt (fun t : ℝ ↦ D ^ 2 * r t ^ 3) (3 * s * r s) s :=
      (((hasDerivAt_pow 3 (r s)).comp s (h1.sqrt hpos.ne')).const_mul (D ^ 2)).congr_deriv
        (by
          change D ^ 2 * (3 * r s ^ 2 * (2 * s / D ^ 2 / (2 * r s))) = 3 * s * r s
          field_simp [hD.ne', hr_ne])
    have hdiv := (((hasDerivAt_id s).neg).div hd_den (mul_ne_zero (pow_ne_zero 2 hD.ne')
      (pow_ne_zero 3 hr_ne))).ofReal_comp
    refine hdiv.congr_deriv ?_; dsimp only [a'']; congr 1
    have hdsq : D ^ 2 * r s ^ 2 = D ^ 2 + s ^ 2 := by rw [hr_sq s]; field_simp [hD.ne']
    change ((-1) * (D ^ 2 * r s ^ 3) - -s * (3 * s * r s)) / (D ^ 2 * r s ^ 3) ^ 2 = _
    rw [show (-1) * (D ^ 2 * r s ^ 3) - -s * (3 * s * r s) = r s * (2 * s ^ 2 - D ^ 2) by
      linear_combination -r s * hdsq]
    field_simp [hD.ne', hr_ne]
  have ha_c : Continuous a := continuous_iff_continuousAt.mpr fun s ↦ (ha_d s).continuousAt
  have ha'_c : Continuous a' := continuous_iff_continuousAt.mpr fun s ↦ (ha'_d s).continuousAt
  have ha''_c : Continuous a'' := Complex.continuous_ofReal.comp <|
    (by fun_prop : Continuous fun s : ℝ ↦ 2 * s ^ 2 / D ^ 2 - 1).div
      (continuous_const.mul ((Continuous.sqrt (by fun_prop)).pow 5))
      fun s ↦ mul_ne_zero (pow_ne_zero 2 hD.ne') (pow_ne_zero 5 (by linarith [hr_ge1 s]))
  have ha_bd : ∀ s ∈ Icc (-c) c, ‖a s‖ ≤ η := fun s hs ↦ by
    obtain ⟨h0, hsq⟩ := one_sub_pathLossTaper_le_sq_div (s := s) hD.ne'
    dsimp only [a]; rw [Complex.norm_real, Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg h0]
    refine hsq.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg s)
      (abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩) 2
  have ha'_end : ‖a' c - a' (-c)‖ ≤ 4 * η / c := by
    have h1 : ∀ s : ℝ, |s| = c → ‖a' s‖ ≤ 2 * η / c := fun s hs ↦ by
      have hr1 := hr_ge1 s; have hr_pos : 0 < r s := by linarith
      have hr3 : 1 ≤ r s ^ 3 := one_le_pow₀ hr1
      dsimp only [a']; rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_neg, hs,
        abs_of_pos (mul_pos (sq_pos_of_pos hD) (pow_pos hr_pos 3))]
      exact (div_le_div_of_nonneg_left hc.le (sq_pos_of_pos hD) (by nlinarith)).trans_eq
        (by dsimp only [η]; field_simp [hD.ne', hc.ne'])
    calc ‖a' c - a' (-c)‖
        ≤ ‖a' c‖ + ‖a' (-c)‖ := norm_sub_le _ _
      _ ≤ 2 * η / c + 2 * η / c := add_le_add (h1 c (abs_of_pos hc))
          (h1 (-c) (by rw [abs_neg, abs_of_pos hc]))
      _ = 4 * η / c := by ring
  have ha''_bd : ∀ s : ℝ, ‖a'' s‖ ≤ 4 * η / c ^ 2 := fun s ↦ by
    have hr1 := hr_ge1 s; have hr_pos : 0 < r s := by linarith
    dsimp only [a'']; rw [Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_pos (mul_pos (sq_pos_of_pos hD) (pow_pos hr_pos 5))]
    have hnum : |2 * s ^ 2 / D ^ 2 - 1| ≤ 2 * r s ^ 2 := by
      rw [hr_sq, mul_div_assoc]
      exact abs_le.mpr ⟨by linarith [div_nonneg (sq_nonneg s) (sq_nonneg D)],
        by linarith [div_nonneg (sq_nonneg s) (sq_nonneg D)]⟩
    have hden_pos : 0 < D ^ 2 * r s ^ 2 := by positivity
    have hden : D ^ 2 * r s ^ 2 ≤ D ^ 2 * r s ^ 5 :=
      mul_le_mul_of_nonneg_left (by
        rw [show r s ^ 5 = r s ^ 2 * r s ^ 3 by ring]
        exact le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ hr1)) (sq_nonneg D)
    exact ((div_le_div_of_nonneg_left (abs_nonneg _) hden_pos hden).trans
      (div_le_div_of_nonneg_right hnum hden_pos.le)).trans_eq
      (by dsimp only [η]; field_simp [hD.ne', hc.ne', hr_pos.ne']; ring)
  have : Fact (0 < 2 * c) := ⟨by positivity⟩
  have hlt : -c < -c + 2 * c := by linarith
  have hhi : -c + 2 * c = c := by ring
  have ha_eq : a (-c) = a c := by simp [a]
  let F : C(AddCircle (2 * c), ℂ) := ⟨AddCircle.liftIco (2 * c) (-c) a,
    AddCircle.liftIco_continuous (by rw [hhi, ha_eq]) ha_c.continuousOn⟩
  let coeff : ℤ → ℂ := fourierCoeff F
  have hfc_bd : ∀ {g : ℝ → ℂ} {M : ℝ}, (∀ s ∈ Icc (-c) c, ‖g s‖ ≤ M) →
      ∀ n : ℤ, ‖fourierCoeffOn hlt g n‖ ≤ M := fun {g} {M} hg n ↦ by
    rw [fourierCoeffOn_eq_integral, show -c + 2 * c - -c = 2 * c by ring, norm_smul,
      Real.norm_of_nonneg (by positivity : 0 ≤ 1 / (2 * c))]
    refine (mul_le_mul_of_nonneg_left
      (intervalIntegral.norm_integral_le_of_norm_le_const (C := M) fun s hs ↦ ?_)
      (by positivity)).trans_eq ?_
    · rw [uIoc_of_le hlt.le, hhi] at hs
      rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul]
      exact hg s ⟨hs.1.le, hs.2⟩
    · rw [show -c + 2 * c - -c = 2 * c by ring, abs_of_pos (by positivity)]
      field_simp [hc.ne']
  have hnorm_n : ∀ n : ℤ, ‖coeff n‖ ≤
      (if n = 0 then η else 0) + (6 * η / Real.pi ^ 2) * ((n : ℝ) ^ 2)⁻¹ := fun n ↦ by
    rw [show coeff n = fourierCoeffOn hlt a n from fourierCoeff_liftIco_eq a n]
    by_cases hn : n = 0
    · subst hn; simp only [ite_true, Int.cast_zero, zero_pow two_ne_zero, inv_zero, mul_zero,
        add_zero]; exact hfc_bd ha_bd 0
    · simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hn), zero_add]
      have hn_pos : (0 : ℝ) < |(n : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hn)
      have h1 := fourierCoeffOn_of_hasDerivAt hlt hn (fun s _ ↦ ha_d s)
        (ha'_c.intervalIntegrable _ _)
      have h2 := fourierCoeffOn_of_hasDerivAt hlt hn (fun s _ ↦ ha'_d s)
        (ha''_c.intervalIntegrable _ _)
      rw [show a (-c + 2 * c) - a (-c) = 0 by rw [hhi, ha_eq, sub_self], mul_zero, zero_sub,
        show ((-c + 2 * c : ℝ) : ℂ) - ((-c : ℝ) : ℂ) = ((2 * c : ℝ) : ℂ) by push_cast; ring] at h1
      rw [show a' (-c + 2 * c) - a' (-c) = a' c - a' (-c) by rw [hhi],
        show ((-c + 2 * c : ℝ) : ℂ) - ((-c : ℝ) : ℂ) = ((2 * c : ℝ) : ℂ) by push_cast; ring] at h2
      have hfac : ‖1 / (-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ))‖ =
          1 / (2 * Real.pi * |(n : ℝ)|) := by
        rw [norm_div, norm_one, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat,
          Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one,
          Complex.norm_intCast]
      have hbd2 : ‖fourierCoeffOn hlt a' n‖ ≤ 6 * η / (Real.pi * c * |(n : ℝ)|) := by
        rw [h2, norm_mul, hfac]
        have ht1 : ‖fourier (-n) ((-c : ℝ) : AddCircle (-c + 2 * c - -c)) * (a' c - a' (-c))‖ ≤
            4 * η / c := by
          rw [norm_mul, fourier_apply, Circle.norm_coe, one_mul]; exact ha'_end
        have ht2 : ‖((2 * c : ℝ) : ℂ) * fourierCoeffOn hlt a'' n‖ ≤ 8 * η / c := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          exact (mul_le_mul_of_nonneg_left (hfc_bd (fun s _ ↦ ha''_bd s) n)
            (by positivity)).trans_eq (by field_simp [hc.ne']; ring)
        have hsub : ‖fourier (-n) ((-c : ℝ) : AddCircle (-c + 2 * c - -c)) * (a' c - a' (-c)) -
            ((2 * c : ℝ) : ℂ) * fourierCoeffOn hlt a'' n‖ ≤ 12 * η / c :=
          (norm_sub_le _ _).trans ((add_le_add ht1 ht2).trans_eq (by ring))
        refine (mul_le_mul_of_nonneg_left hsub
          (by positivity : 0 ≤ 1 / (2 * Real.pi * |(n : ℝ)|))).trans_eq ?_
        field_simp [Real.pi_ne_zero, hc.ne', hn_pos.ne']; ring
      rw [h1, norm_mul, hfac, norm_neg, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbd2 (by positivity))
        (by positivity)).trans_eq (by
          rw [← sq_abs (n : ℝ)]; field_simp [hc.ne', Real.pi_ne_zero, hn_pos.ne'])
  have hsum_rhs : HasSum (fun n : ℤ ↦
      (if n = 0 then η else 0) + (6 * η / Real.pi ^ 2) * ((n : ℝ) ^ 2)⁻¹) (3 * η) := by
    have hsum := (hasSum_ite_eq (0 : ℤ) η).add
      (TauCeti.hasSum_int_inv_sq.mul_left (6 * η / Real.pi ^ 2))
    rwa [show η + 6 * η / Real.pi ^ 2 * (Real.pi ^ 2 / 3) = 3 * η by
      field_simp [Real.pi_ne_zero]; ring] at hsum
  have hsumm_norm : Summable (fun n : ℤ ↦ ‖coeff n‖) :=
    hsum_rhs.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hnorm_n
  refine ⟨coeff, hsumm_norm,
    (hsumm_norm.tsum_le_tsum hnorm_n hsum_rhs.summable).trans_eq hsum_rhs.tsum_eq, fun s hs ↦ ?_⟩
  have hpt := has_pointwise_sum_fourier_series_of_summable (f := F) (Summable.of_norm hsumm_norm)
    (s : AddCircle (2 * c))
  have hFs : F (s : AddCircle (2 * c)) = a s := by
    rcases hs.2.eq_or_lt with hs_eq | hlt_s
    · rw [hs_eq]
      have hcoe : (c : AddCircle (2 * c)) = ((-c : ℝ) : AddCircle (2 * c)) :=
        (congrArg ((↑) : ℝ → AddCircle (2 * c)) hhi.symm).trans
          (AddCircle.coe_add_period (2 * c) (-c))
      change AddCircle.liftIco (2 * c) (-c) a (c : AddCircle (2 * c)) = a c
      rw [hcoe, AddCircle.liftIco_coe_apply ⟨le_rfl, hlt⟩, ha_eq]
    · change AddCircle.liftIco (2 * c) (-c) a (s : AddCircle (2 * c)) = a s
      exact AddCircle.liftIco_coe_apply ⟨hs.1, hhi.symm ▸ hlt_s⟩
  rw [hFs] at hpt
  refine hpt.congr_fun fun n ↦ ?_
  rw [smul_eq_mul, fourier_coe_apply]; congr 2; push_cast; field_simp [hc.ne']

private lemma exists_link_pathLossTaper_fourier (L : LinearApertureLink) :
    let c := (L.txApertureLen + L.rxApertureLen) / 2
    ∃ coeff : ℤ → ℂ, Summable (fun n ↦ ‖coeff n‖) ∧
      (∑' n : ℤ, ‖coeff n‖) ≤ 3 * pathLossEta L ∧
      ∀ s ∈ Icc (-c) c, HasSum (fun n : ℤ ↦ coeff n *
        Complex.exp (Complex.I * ((Real.pi * (n : ℝ) / c * s : ℝ) : ℂ)))
        ((pathLossTaper L.distance s - 1 : ℝ) : ℂ) := by
  intro c
  have hc : 0 < c := by positivity [L.txApertureLen_pos, L.rxApertureLen_pos]
  obtain ⟨coeff, hsumm, hsum_le, hpt⟩ := exists_pathLossTaper_fourier_decomp L.distance_pos hc
  refine ⟨coeff, hsumm, hsum_le.trans_eq ?_, hpt⟩
  rw [pathLossEta]; dsimp only [c]; ring

private lemma norm_double_integral_pathLoss_sub_le (L : LinearApertureLink)
    (Φ : ℝ → ℝ → ℂ) (hΦ_c : Continuous (Function.uncurry Φ)) (hΦ_1 : ∀ u v, ‖Φ u v‖ ≤ 1)
    {B : ℝ} (hB : 0 ≤ B)
    (hmode : ∀ ω : ℝ, ‖∫ p : ℝ × ℝ, Complex.exp (Complex.I *
        ((ω * (L.txApertureLen * p.1 - L.rxApertureLen * p.2) : ℝ) : ℂ)) * Φ p.1 p.2
        ∂(apertureMeasure.prod apertureMeasure)‖ ≤ B) :
    ‖(∫ u in (-1 / 2 : ℝ)..(1 / 2), ∫ v in (-1 / 2 : ℝ)..(1 / 2),
        ((pathLossTaper L.distance (L.txApertureLen * u - L.rxApertureLen * v) : ℝ) : ℂ) * Φ u v) -
      ∫ u in (-1 / 2 : ℝ)..(1 / 2), ∫ v in (-1 / 2 : ℝ)..(1 / 2), Φ u v‖ ≤
      3 * pathLossEta L * B := by
  have := isProbabilityMeasure_apertureMeasure
  let μ₂ := apertureMeasure.prod apertureMeasure
  have : IsProbabilityMeasure μ₂ := Measure.prod.instIsProbabilityMeasure _ _
  set c : ℝ := (L.txApertureLen + L.rxApertureLen) / 2
  obtain ⟨coeff, hsumm, hsum_le, hpt⟩ := exists_link_pathLossTaper_fourier L
  let g₁ : ℝ → ℝ → ℂ := fun u v ↦
    ((pathLossTaper L.distance (L.txApertureLen * u - L.rxApertureLen * v) : ℝ) : ℂ) * Φ u v
  have htaper_c : Continuous (Function.uncurry g₁) :=
    (Complex.continuous_ofReal.comp ((continuous_pathLossTaper L.distance).comp (by fun_prop))).mul
      hΦ_c
  have hg₁_int : Integrable (fun p : ℝ × ℝ ↦ g₁ p.1 p.2) (apertureMeasure.prod apertureMeasure) :=
    integrable_of_continuous_prod htaper_c
  have hΦ_int : Integrable (fun p : ℝ × ℝ ↦ Φ p.1 p.2) (apertureMeasure.prod apertureMeasure) :=
    integrable_of_continuous_prod hΦ_c
  rw [double_intervalIntegral_eq_prod (g := g₁) htaper_c,
    double_intervalIntegral_eq_prod (g := Φ) hΦ_c, ← integral_sub hg₁_int hΦ_int]
  let F : ℤ → ℝ × ℝ → ℂ := fun n p ↦ coeff n * (Complex.exp (Complex.I *
    ((Real.pi * (n : ℝ) / c * (L.txApertureLen * p.1 - L.rxApertureLen * p.2) : ℝ) : ℂ)) *
      Φ p.1 p.2)
  have hF_int : ∀ n, Integrable (F n) μ₂ := fun n ↦ integrable_of_continuous_prod
    (continuous_const.mul ((by fun_prop : Continuous fun p : ℝ × ℝ ↦ Complex.exp (Complex.I *
      ((Real.pi * (n : ℝ) / c * (L.txApertureLen * p.1 - L.rxApertureLen * p.2) : ℝ) : ℂ))).mul
      hΦ_c))
  have hF_sum : Summable fun n : ℤ ↦ ∫ p, ‖F n p‖ ∂μ₂ :=
    hsumm.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun n ↦
      (integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) (integrable_const ‖coeff n‖)
        (.of_forall fun p ↦ by
          dsimp only [F]; rw [norm_mul, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
          exact mul_le_of_le_one_right (norm_nonneg _) (hΦ_1 p.1 p.2))).trans
        (by simp [probReal_univ])
  have hae : (fun p : ℝ × ℝ ↦ g₁ p.1 p.2 - Φ p.1 p.2) =ᵐ[μ₂] fun p ↦ ∑' n : ℤ, F n p := by
    have hmem : ∀ᵐ p : ℝ × ℝ ∂μ₂, p ∈ Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Icc (-1 / 2 : ℝ) (1 / 2) := by
      dsimp only [μ₂]; rw [prod_apertureMeasure_eq]
      exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)
    filter_upwards [hmem] with p hp
    have hs : L.txApertureLen * p.1 - L.rxApertureLen * p.2 ∈ Icc (-c) c := by
      have := L.txApertureLen_pos.le; have := L.rxApertureLen_pos.le
      exact ⟨by dsimp only [c]; nlinarith [hp.1.1, hp.2.2],
        by dsimp only [c]; nlinarith [hp.1.2, hp.2.1]⟩
    calc g₁ p.1 p.2 - Φ p.1 p.2
        = ((pathLossTaper L.distance (L.txApertureLen * p.1 - L.rxApertureLen * p.2) - 1 : ℝ) : ℂ) *
            Φ p.1 p.2 := by dsimp only [g₁]; push_cast; ring
      _ = ∑' n : ℤ, coeff n * Complex.exp (Complex.I *
            ((Real.pi * (n : ℝ) / c * (L.txApertureLen * p.1 - L.rxApertureLen * p.2) : ℝ) : ℂ)) *
            Φ p.1 p.2 := ((hpt _ hs).mul_right (Φ p.1 p.2)).tsum_eq.symm
      _ = ∑' n : ℤ, F n p := tsum_congr fun n ↦ by dsimp only [F]; ring
  rw [integral_congr_ae hae, ← MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum]
  have hterm : ∀ n : ℤ, ‖∫ p, F n p ∂μ₂‖ ≤ ‖coeff n‖ * B := fun n ↦ by
    dsimp only [F]; rw [integral_const_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (hmode (Real.pi * (n : ℝ) / c)) (norm_nonneg _)
  have hsm := (hsumm.mul_right B).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
  exact (norm_tsum_le_tsum_norm hsm).trans <| (hsm.tsum_le_tsum hterm (hsumm.mul_right B)).trans <|
    by rw [tsum_mul_right]; exact mul_le_mul_of_nonneg_right hsum_le hB

/-- Proposition S2(1) / Proposition 1(b) (`prop:pathloss`, `prop:amplitude`(b)):
uniform-in-$N_{\mathrm{F}}$ path-loss field perturbation bound with $1 + \log_+ N_{\mathrm{F}}$. -/
theorem norm_focusingFieldAmp_sub_le (L : LinearApertureLink) :
    ‖focusingFieldAmp L - (focusingAmp (fresnelNumber L) : ℂ)‖ ≤
      15 * pathLossEta L * (1 + max 0 (Real.log (fresnelNumber L))) / max 1 (fresnelNumber L) := by
  have := isProbabilityMeasure_apertureMeasure
  set NF := fresnelNumber L; have hNF_pos : 0 < NF := fresnelNumber_pos L
  rw [focusingFieldAmp, ← fieldIntegral_focusing_eq, fieldIntegral_def]
  simp_rw [residualPhaseWithOffset_zero, residualPhase_focusing]
  refine (norm_double_integral_pathLoss_sub_le L (fun u v ↦ Complex.exp (Complex.I *
      ((2 * Real.pi * NF * u * v : ℝ) : ℂ))) (by unfold Function.uncurry; fun_prop)
      (fun _ _ ↦ (Complex.norm_exp_I_mul_ofReal _).le)
      (B := 5 * (1 + max 0 (Real.log NF)) / max 1 NF)
      (by have : 0 ≤ 1 + max 0 (Real.log NF) := by linarith [le_max_left (0 : ℝ) (Real.log NF)]
          positivity) fun ω ↦ ?_).trans_eq (by ring)
  let h : ℝ → ℂ := fun u ↦ Complex.exp (Complex.I * ((ω * L.txApertureLen * u : ℝ) : ℂ)) *
    ∫ v in (-1 / 2 : ℝ)..(1 / 2),
      Complex.exp (Complex.I * (((2 * Real.pi * NF * u - ω * L.rxApertureLen) * v : ℝ) : ℂ))
  have hh_c : Continuous h := (by fun_prop : Continuous fun u : ℝ ↦
      Complex.exp (Complex.I * ((ω * L.txApertureLen * u : ℝ) : ℂ))).mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
      (by fun_prop : Continuous fun p : ℝ × ℝ ↦ Complex.exp (Complex.I *
        (((2 * Real.pi * NF * p.1 - ω * L.rxApertureLen) * p.2 : ℝ) : ℂ))) (-1 / 2) (1 / 2))
  have hprod : (∫ p : ℝ × ℝ, Complex.exp (Complex.I *
      ((ω * (L.txApertureLen * p.1 - L.rxApertureLen * p.2) : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((2 * Real.pi * NF * p.1 * p.2 : ℝ) : ℂ))
      ∂(apertureMeasure.prod apertureMeasure)) = ∫ u in (-1 / 2 : ℝ)..(1 / 2), h u := by
    rw [← double_intervalIntegral_eq_prod (g := fun u v ↦ Complex.exp (Complex.I *
        ((ω * (L.txApertureLen * u - L.rxApertureLen * v) : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((2 * Real.pi * NF * u * v : ℝ) : ℂ)))
      (by unfold Function.uncurry; fun_prop)]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    dsimp only [h]; rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun v _ ↦ by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [hprod]
  have hh_1 : ∀ u : ℝ, ‖h u‖ ≤ 1 := fun u ↦ by
    dsimp only [h]; rw [norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
    exact norm_integral_Icc_half_le fun _ _ ↦ (Complex.norm_exp_I_mul_ofReal _).le
  rcases le_or_gt NF 1 with hNF1 | hNF1
  · rw [max_eq_left hNF1, div_one]
    have := norm_integral_Icc_half_le (fun u _ ↦ hh_1 u)
    linarith [le_max_left (0 : ℝ) (Real.log NF)]
  · rw [max_eq_right hNF1.le]
    set u₀ : ℝ := ω * L.rxApertureLen / (2 * Real.pi * NF); set δ : ℝ := 1 / (2 * NF)
    have hδ_pos : 0 < δ := by positivity
    have h2NFδ : 2 * NF * δ = 1 := by dsimp only [δ]; field_simp [hNF_pos.ne']
    have hh_tail : ∀ u : ℝ, u ≠ u₀ → ‖h u‖ ≤ NF⁻¹ * |u - u₀|⁻¹ := fun u hu ↦ by
      set γ : ℝ := 2 * Real.pi * NF * u - ω * L.rxApertureLen
      have hγ_eq : γ = 2 * Real.pi * NF * (u - u₀) := by
        dsimp only [γ, u₀]; field_simp [Real.pi_ne_zero, hNF_pos.ne']
      have hγ_ne : γ ≠ 0 := by rw [hγ_eq]; exact mul_ne_zero (by positivity) (sub_ne_zero.mpr hu)
      have hγc_ne : Complex.I * (γ : ℂ) ≠ 0 :=
        mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hγ_ne)
      have hd : ∀ v : ℝ, HasDerivAt (fun t ↦ Complex.exp (Complex.I * ((γ * t : ℝ) : ℂ)) /
          (Complex.I * (γ : ℂ))) (Complex.exp (Complex.I * ((γ * v : ℝ) : ℂ))) v := fun v ↦
        (((by simpa using (hasDerivAt_id v).const_mul γ :
          HasDerivAt (fun t ↦ γ * t) γ v).ofReal_comp.const_mul Complex.I).cexp.div_const
            _).congr_deriv (mul_div_cancel_right₀ _ hγc_ne)
      dsimp only [h]; rw [norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ ↦ hd v)
          ((by fun_prop : Continuous fun v : ℝ ↦
            Complex.exp (Complex.I * ((γ * v : ℝ) : ℂ))).intervalIntegrable _ _), ← sub_div,
        norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      have h2 : ‖Complex.exp (Complex.I * ((γ * (1 / 2) : ℝ) : ℂ)) -
          Complex.exp (Complex.I * ((γ * (-1 / 2) : ℝ) : ℂ))‖ ≤ 2 :=
        (norm_sub_le _ _).trans (by
          rw [Complex.norm_exp_I_mul_ofReal, Complex.norm_exp_I_mul_ofReal]; norm_num)
      refine (div_le_div_of_nonneg_right h2 (abs_nonneg γ)).trans ?_
      rw [hγ_eq, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi * NF),
        show 2 / (2 * Real.pi * NF * |u - u₀|) = (1 / Real.pi) * (NF⁻¹ * |u - u₀|⁻¹) by
          field_simp [Real.pi_ne_zero, hNF_pos.ne', (abs_pos.mpr (sub_ne_zero.mpr hu)).ne']]
      exact mul_le_of_le_one_left (by positivity)
        ((div_le_one Real.pi_pos).mpr (by linarith [Real.pi_gt_three]))
    have hlog3 : Real.log (3 * NF) ≤ 2 + Real.log NF := by
      have h3e : (3 : ℝ) ≤ Real.exp 2 := by
        have h2 := Real.add_one_le_exp (1 : ℝ)
        rw [show Real.exp 2 = Real.exp 1 * Real.exp 1 by rw [← Real.exp_add]; norm_num]
        nlinarith [Real.exp_pos 1]
      rw [Real.log_mul (by norm_num) hNF_pos.ne']
      linarith [Real.log_le_log (by norm_num) h3e, Real.log_exp 2]
    have hside : ∀ (g : ℝ → ℂ) (c₀ t : ℝ), Continuous g → (-1 / 2 : ℝ) ≤ t → t ≤ 1 / 2 →
        (t < 1 / 2 → δ ≤ t - c₀) → (∀ u : ℝ, u ≠ c₀ → ‖g u‖ ≤ NF⁻¹ * |u - c₀|⁻¹) →
        ‖∫ u in t..(1 / 2 : ℝ), g u‖ ≤ (2 + Real.log NF) / NF :=
      fun g c₀ t hg_c ht_ge ht_le htc hg_t ↦ by
        rcases ht_le.eq_or_lt with rfl | htlt
        · rw [intervalIntegral.integral_same, norm_zero]
          exact div_nonneg (by linarith [Real.log_nonneg hNF1.le]) hNF_pos.le
        · have hpos_t : 0 < t - c₀ := hδ_pos.trans_le (htc htlt)
          have hc_inv : ContinuousOn (fun u : ℝ ↦ NF⁻¹ * (u - c₀)⁻¹) (Icc t (1 / 2)) :=
            (continuousOn_inv₀.comp (continuous_id.sub continuous_const).continuousOn
              fun u hu ↦ (hpos_t.trans_le (show t - c₀ ≤ u - c₀ by linarith [hu.1])).ne').const_mul
              _
          have hmono := (intervalIntegral.norm_integral_le_integral_norm ht_le).trans
            (intervalIntegral.integral_mono_on ht_le
              (hg_c.norm.intervalIntegrable (μ := volume) _ _)
              (hc_inv.intervalIntegrable_of_Icc ht_le) fun u hu ↦ by
                have hu_pos : 0 < u - c₀ := by linarith [hu.1, hpos_t]
                simpa [abs_of_pos hu_pos] using hg_t u (sub_ne_zero.mp hu_pos.ne'))
          rw [intervalIntegral.integral_const_mul,
            intervalIntegral.integral_comp_sub_right (fun x : ℝ ↦ x⁻¹) c₀,
            integral_inv_of_pos hpos_t (by linarith), ← div_eq_inv_mul] at hmono
          refine hmono.trans (div_le_div_of_nonneg_right ?_ hNF_pos.le)
          have hrat : (1 / 2 - c₀) / (t - c₀) ≤ 3 * NF := by
            rw [show (1 / 2 - c₀) / (t - c₀) = 1 + (1 / 2 - t) / (t - c₀) by
              field_simp [hpos_t.ne']; ring]
            have : (1 / 2 - t) / (t - c₀) ≤ 2 * NF := by
              rw [div_le_iff₀ hpos_t]; nlinarith [htc htlt]
            linarith
          exact (Real.log_le_log (div_pos (by linarith) hpos_t) hrat).trans hlog3
    set a : ℝ := max (-1 / 2 : ℝ) (min (1 / 2) (u₀ - δ))
    set b : ℝ := max (-1 / 2 : ℝ) (min (1 / 2) (u₀ + δ))
    have hab : a ≤ b := max_le_max_left _ (min_le_min_left _ (by linarith))
    have ha_lo : -1 / 2 ≤ a := le_max_left _ _
    have ha_hi : a ≤ 1 / 2 := max_le (by norm_num) (min_le_left _ _)
    have hba : b - a ≤ 2 * δ := by
      dsimp only [a, b]; simp only [max_def, min_def]; split_ifs <;> linarith
    have hmid : ‖∫ u in a..b, h u‖ ≤ 1 / NF := by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := 1)
        fun u _ ↦ hh_1 u
      rw [one_mul, abs_of_nonneg (sub_nonneg.mpr hab)] at h1
      exact h1.trans (hba.trans_eq (by dsimp only [δ]; field_simp [hNF_pos.ne']))
    have hR := hside h u₀ b hh_c (le_max_left _ _) (max_le (by norm_num) (min_le_left _ _))
      (fun hblt ↦ by
        have hlt2 : u₀ + δ < 1 / 2 := by
          by_contra hge; push Not at hge
          have : b = 1 / 2 := by dsimp only [b]; rw [min_eq_left hge]; norm_num
          linarith
        have hb_ge : u₀ + δ ≤ b := by
          dsimp only [b]; rw [min_eq_right hlt2.le]; exact le_max_right _ _
        linarith) hh_tail
    have hL : ‖∫ u in (-1 / 2 : ℝ)..a, h u‖ ≤ (2 + Real.log NF) / NF := by
      rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring,
        show (∫ u in (-(1 / 2))..a, h u) = ∫ u in (-a)..(1 / 2), h (-u) by
          rw [intervalIntegral.integral_comp_neg, neg_neg]]
      exact hside (fun u ↦ h (-u)) (-u₀) (-a) (hh_c.comp continuous_neg) (by linarith) (by linarith)
        (fun halt ↦ by
          have ha_gt : -1 / 2 < a := by linarith
          rcases lt_max_iff.mp ha_gt with h0 | h0
          · exact absurd h0 (lt_irrefl _)
          · have ha_eq : a = min (1 / 2) (u₀ - δ) := max_eq_right h0.le
            linarith [ha_eq.trans_le (min_le_right (1 / 2) (u₀ - δ))])
        fun u hu ↦ by
          simpa [show |-u - u₀| = |u - -u₀| by rw [show -u - u₀ = -(u - -u₀) by ring, abs_neg]]
            using hh_tail (-u) (fun heq ↦ hu (by linarith))
    have hs1 := intervalIntegral.integral_add_adjacent_intervals
      (hh_c.intervalIntegrable (μ := volume) (-1 / 2) a)
      (hh_c.intervalIntegrable (μ := volume) a (1 / 2))
    have hs2 := intervalIntegral.integral_add_adjacent_intervals
      (hh_c.intervalIntegrable (μ := volume) a b)
      (hh_c.intervalIntegrable (μ := volume) b (1 / 2))
    have htri : ‖∫ u in (-1 / 2 : ℝ)..(1 / 2), h u‖ ≤
        ‖∫ u in (-1 / 2)..a, h u‖ + (‖∫ u in a..b, h u‖ + ‖∫ u in b..(1 / 2), h u‖) := by
      rw [← hs1, ← hs2]; exact (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
    rw [max_eq_right (Real.log_nonneg hNF1.le)]
    have : (2 + Real.log NF) / NF + (1 / NF + (2 + Real.log NF) / NF) ≤
        5 * (1 + Real.log NF) / NF := by
      rw [show (2 + Real.log NF) / NF + (1 / NF + (2 + Real.log NF) / NF) =
        (5 + 2 * Real.log NF) / NF by ring]
      exact div_le_div_of_nonneg_right (by linarith [Real.log_nonneg hNF1.le]) hNF_pos.le
    linarith

/-- Proposition S2(1) / Proposition 1(b), gain level: uniform relative path-loss perturbation bound
for focusing across all Fresnel numbers. -/
theorem abs_focusingGainAmp_sub_continuous_le (L : LinearApertureLink) :
    |focusingGainAmp L - focusingGain (fresnelNumber L)| ≤
      (2 + 90 * pathLossEta L * (1 + max 0 (Real.log (fresnelNumber L)))) *
        (90 * pathLossEta L * (1 + max 0 (Real.log (fresnelNumber L)))) *
        focusingGain (fresnelNumber L) := by
  have hNF := fresnelNumber_nonneg L; have hIc := focusingAmp_pos_of_nonneg hNF
  have hlog : 0 ≤ 1 + max 0 (Real.log (fresnelNumber L)) := by
    linarith [le_max_left (0 : ℝ) (Real.log (fresnelNumber L))]
  have hinv_le : (max 1 (fresnelNumber L))⁻¹ ≤ 6 * focusingAmp (fresnelNumber L) := by
    have h6 := focusingAmp_ge_inv_six_max hNF
    rw [div_le_iff₀ (by positivity : 0 < 6 * max 1 (fresnelNumber L))] at h6
    rw [← one_div, div_le_iff₀ (by positivity : 0 < max 1 (fresnelNumber L))]; linarith
  have hdiff : ‖focusingFieldAmp L - (focusingAmp (fresnelNumber L) : ℂ)‖ ≤
      90 * pathLossEta L * (1 + max 0 (Real.log (fresnelNumber L))) *
        ‖(focusingAmp (fresnelNumber L) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg hIc.le]
    have hpre : 0 ≤ 15 * pathLossEta L * (1 + max 0 (Real.log (fresnelNumber L))) :=
      mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 15) (pathLossEta_nonneg L)) hlog
    refine (norm_focusingFieldAmp_sub_le L).trans ?_
    rw [div_eq_mul_inv]
    exact (mul_le_mul_of_nonneg_left hinv_le hpre).trans_eq (by ring)
  rw [focusingGainAmp, focusingGain_def,
    ← show ‖(focusingAmp (fresnelNumber L) : ℂ)‖ ^ 2 = focusingAmp (fresnelNumber L) ^ 2 by
      rw [Complex.norm_real, Real.norm_of_nonneg hIc.le]]
  exact abs_norm_sq_sub_norm_sq_le_rel (by positivity [pathLossEta_nonneg L]) hdiff

/-- Proposition S2(2) (`prop:pathloss`): uniform-in-$N_{\mathrm{F}}$ path-loss steering field
perturbation bound $\|\Delta I_{\mathrm{FF}}\| \le 12 \eta \min(1, \sqrt{\lambda D} /
\max(L_{\mathrm{t}}, L_{\mathrm{r}}))$. -/
theorem norm_steeringFieldAmp_sub_le (L : LinearApertureLink) :
    ‖steeringFieldAmp L - steeringAmp (fresnelNumber L) (apertureRatio L)‖ ≤
      12 * pathLossEta L *
        min 1 (Real.sqrt (L.wavelength * L.distance) / max L.txApertureLen L.rxApertureLen) := by
  have := isProbabilityMeasure_apertureMeasure
  let Φ : ℝ → ℝ → ℂ := fun u v ↦ Complex.exp (-Complex.I *
    ((wavenumber L * (L.txApertureLen * u - L.rxApertureLen * v) ^ 2 / (2 * L.distance) : ℝ) : ℂ))
  have hst : steeringAmp (fresnelNumber L) (apertureRatio L) =
      ∫ u in (-1 / 2 : ℝ)..(1 / 2), ∫ v in (-1 / 2 : ℝ)..(1 / 2), Φ u v := by
    rw [← fieldIntegral_steering_eq, fieldIntegral_def]
    refine intervalIntegral.integral_congr fun u _ ↦ intervalIntegral.integral_congr fun v _ ↦ ?_
    dsimp only [Φ]; rw [residualPhaseWithOffset_zero, residualPhase_def, txFresnelNumber_def,
      rxFresnelNumber_def, fresnelNumber_def, wavenumber_def]
    congr 1; rw [show -Complex.I * ((2 * Real.pi / L.wavelength *
        (L.txApertureLen * u - L.rxApertureLen * v) ^ 2 / (2 * L.distance) : ℝ) : ℂ) =
      Complex.I * ((-(2 * Real.pi / L.wavelength *
        (L.txApertureLen * u - L.rxApertureLen * v) ^ 2 / (2 * L.distance)) : ℝ) : ℂ) by
      push_cast; ring]
    congr 2; field_simp [L.distance_ne_zero, L.wavelength_ne_zero]; ring
  rw [steeringFieldAmp, hst]
  have hlamD : 0 < L.wavelength * L.distance := mul_pos L.wavelength_pos L.distance_pos
  have hB_nn : 0 ≤ 4 * min 1
      (Real.sqrt (L.wavelength * L.distance) / max L.txApertureLen L.rxApertureLen) :=
    mul_nonneg (by norm_num) (le_min zero_le_one (div_nonneg (Real.sqrt_nonneg _)
      (L.txApertureLen_pos.le.trans (le_max_left _ _))))
  refine (norm_double_integral_pathLoss_sub_le L Φ
    (by unfold Function.uncurry; dsimp only [Φ]; fun_prop)
    (fun _ _ ↦ (norm_exp_neg_I_real _).le) hB_nn fun ω ↦ ?_).trans_eq (by ring)
  let G : ℝ × ℝ → ℂ := fun p ↦ Complex.exp (Complex.I *
    ((ω * (L.txApertureLen * p.1 - L.rxApertureLen * p.2) : ℝ) : ℂ)) * Φ p.1 p.2
  have hG_int : Integrable G (apertureMeasure.prod apertureMeasure) :=
    integrable_of_continuous_prod (by dsimp only [G, Φ]; fun_prop)
  have hquad_len : ∀ {Len : ℝ} (hLen : 0 < Len) (β a : ℝ),
      ‖∫ s in (-1 / 2 : ℝ)..(1 / 2), Complex.exp (Complex.I *
        (((-Real.pi * (Len ^ 2 / (L.wavelength * L.distance))) * s ^ 2 + β * s + a : ℝ) : ℂ))‖ ≤
        4 * (Real.sqrt (L.wavelength * L.distance) / Len) := fun {Len} hLen β a ↦ by
    set Nlen : ℝ := Len ^ 2 / (L.wavelength * L.distance)
    have hNlen : 0 < Nlen := div_pos (sq_pos_of_pos hLen) hlamD
    have hpull : (∫ s in (-1 / 2 : ℝ)..(1 / 2),
        Complex.exp (Complex.I * (((-Real.pi * Nlen) * s ^ 2 + β * s + a : ℝ) : ℂ))) =
        Complex.exp (Complex.I * (a : ℂ)) * ∫ s in (-1 / 2 : ℝ)..(1 / 2),
          Complex.exp (Complex.I * (((-Real.pi * Nlen) * s ^ 2 + β * s : ℝ) : ℂ)) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun s _ ↦ by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hpull, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
    refine (norm_integral_exp_quadratic_unit_le (by nlinarith [Real.pi_pos])).trans ?_
    rw [abs_of_neg (by nlinarith [Real.pi_pos]), neg_mul, neg_neg, Real.sqrt_mul Real.pi_pos.le,
      show Real.sqrt Nlen = Len / Real.sqrt (L.wavelength * L.distance) by
        dsimp only [Nlen]; rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hLen.le]]
    have hpi : 1 ≤ Real.sqrt Real.pi := Real.one_le_sqrt.mpr (by linarith [Real.pi_gt_three])
    exact (div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul_of_nonneg_right hpi (by positivity))).trans_eq (by
        field_simp [hLen.ne', (Real.sqrt_pos.mpr hlamD).ne'])
  have hle : (-1 / 2 : ℝ) ≤ 1 / 2 := by norm_num
  have h1 : ‖∫ p, G p ∂(apertureMeasure.prod apertureMeasure)‖ ≤ 4 := by
    have : IsProbabilityMeasure (apertureMeasure.prod apertureMeasure) :=
      Measure.prod.instIsProbabilityMeasure _ _
    refine (norm_integral_le_integral_norm _).trans <| (integral_mono_of_nonneg
      (.of_forall fun _ ↦ norm_nonneg _) (integrable_const (1 : ℝ)) (.of_forall fun p ↦ by
        dsimp only [G, Φ]; rw [norm_mul, Complex.norm_exp_I_mul_ofReal, norm_exp_neg_I_real,
          mul_one])).trans (by simp [probReal_univ])
  have hG_phase : ∀ u v : ℝ, G (u, v) = Complex.exp (Complex.I *
      ((ω * (L.txApertureLen * u - L.rxApertureLen * v) -
        wavenumber L * (L.txApertureLen * u - L.rxApertureLen * v) ^ 2 / (2 * L.distance) : ℝ) :
          ℂ)) := fun u v ↦ by
    dsimp only [G, Φ]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hLr : ‖∫ p, G p ∂(apertureMeasure.prod apertureMeasure)‖ ≤
      4 * (Real.sqrt (L.wavelength * L.distance) / L.rxApertureLen) := by
    rw [MeasureTheory.integral_prod G hG_int, apertureMeasure_eq_restrict]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle]
    refine norm_integral_Icc_half_le fun u _ ↦ ?_
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle]
    have hcongr : (∫ v in (-1 / 2 : ℝ)..(1 / 2), G (u, v)) = ∫ v in (-1 / 2 : ℝ)..(1 / 2),
        Complex.exp (Complex.I *
          (((-Real.pi * (L.rxApertureLen ^ 2 / (L.wavelength * L.distance))) *
            v ^ 2 + (2 * Real.pi * fresnelNumber L * u - ω * L.rxApertureLen) * v +
            (ω * L.txApertureLen * u - Real.pi * txFresnelNumber L * u ^ 2) : ℝ) : ℂ)) :=
      intervalIntegral.integral_congr fun v _ ↦ by
        rw [hG_phase]; congr 3; rw [wavenumber_def, txFresnelNumber_def, fresnelNumber_def]
        field_simp [L.distance_ne_zero, L.wavelength_ne_zero]; ring
    rw [hcongr]; exact hquad_len L.rxApertureLen_pos _ _
  have hLt : ‖∫ p, G p ∂(apertureMeasure.prod apertureMeasure)‖ ≤
      4 * (Real.sqrt (L.wavelength * L.distance) / L.txApertureLen) := by
    rw [MeasureTheory.integral_prod_symm G hG_int, apertureMeasure_eq_restrict]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle]
    refine norm_integral_Icc_half_le fun v _ ↦ ?_
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle]
    have hcongr : (∫ u in (-1 / 2 : ℝ)..(1 / 2), G (u, v)) = ∫ u in (-1 / 2 : ℝ)..(1 / 2),
        Complex.exp (Complex.I *
          (((-Real.pi * (L.txApertureLen ^ 2 / (L.wavelength * L.distance))) *
            u ^ 2 + (2 * Real.pi * fresnelNumber L * v + ω * L.txApertureLen) * u +
            (-ω * L.rxApertureLen * v - Real.pi * rxFresnelNumber L * v ^ 2) : ℝ) : ℂ)) :=
      intervalIntegral.integral_congr fun u _ ↦ by
        rw [hG_phase]; congr 3; rw [wavenumber_def, rxFresnelNumber_def, fresnelNumber_def]
        field_simp [L.distance_ne_zero, L.wavelength_ne_zero]; ring
    rw [hcongr]; exact hquad_len L.txApertureLen_pos _ _
  rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 4), mul_one]
  refine le_min h1 ?_
  rcases le_total L.txApertureLen L.rxApertureLen with hle_lr | hle_lr
  · rwa [max_eq_right hle_lr]
  · rwa [max_eq_left hle_lr]

/-- Proposition S2(2), gain level: uniform relative path-loss perturbation bound for steering
across all Fresnel numbers and aperture ratios. -/
theorem abs_steeringGainAmp_sub_continuous_le (L : LinearApertureLink) :
    |steeringGainAmp L - steeringGain (fresnelNumber L) (apertureRatio L)| ≤
      (2 + 1152 * pathLossEta L) * (1152 * pathLossEta L) *
        steeringGain (fresnelNumber L) (apertureRatio L) := by
  have hmin : min 1 (Real.sqrt (L.wavelength * L.distance) / max L.txApertureLen L.rxApertureLen) ≤
      96 * ‖steeringAmp (fresnelNumber L) (apertureRatio L)‖ := by
    linarith [norm_steeringAmp_ge_min L]
  have hdiff : ‖steeringFieldAmp L - steeringAmp (fresnelNumber L) (apertureRatio L)‖ ≤
      1152 * pathLossEta L * ‖steeringAmp (fresnelNumber L) (apertureRatio L)‖ :=
    (norm_steeringFieldAmp_sub_le L).trans <| (mul_le_mul_of_nonneg_left hmin
      (mul_nonneg (by norm_num) (pathLossEta_nonneg L))).trans_eq (by ring)
  rw [steeringGainAmp, steeringGain_def]
  exact abs_norm_sq_sub_norm_sq_le_rel (by positivity [pathLossEta_nonneg L]) hdiff

/-! ### Continuous & Discrete Path-Loss Eigenbound Perturbation (Proposition S2(3)) -/

private def fresnelKernel (L : LinearApertureLink) (u v : ℝ) : ℂ :=
  Complex.exp (-Complex.I * ((Real.pi * rxFresnelNumber L * u ^ 2 : ℝ) : ℂ)) *
    Complex.exp (Complex.I * ((2 * Real.pi * fresnelNumber L * u * v : ℝ) : ℂ)) *
    Complex.exp (-Complex.I * ((Real.pi * txFresnelNumber L * v ^ 2 : ℝ) : ℂ))

private lemma norm_fresnelKernel (L : LinearApertureLink) (u v : ℝ) :
    ‖fresnelKernel L u v‖ = 1 := by
  dsimp only [fresnelKernel]
  rw [norm_mul, norm_mul, norm_exp_neg_I_real, Complex.norm_exp_I_mul_ofReal,
    norm_exp_neg_I_real, one_mul, one_mul]

private def fresnelAmpKernel (L : LinearApertureLink) (u v : ℝ) : ℂ :=
  ((pathLossTaper L.distance (L.txApertureLen * v - L.rxApertureLen * u) : ℝ) : ℂ) *
    fresnelKernel L u v

private lemma norm_fresnelAmpKernel_le_one (L : LinearApertureLink) (u v : ℝ) :
    ‖fresnelAmpKernel L u v‖ ≤ 1 := by
  dsimp only [fresnelAmpKernel]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pathLossTaper_nonneg _ _),
    norm_fresnelKernel, mul_one]; exact pathLossTaper_le_one _ _

private lemma continuous_fresnelAmpKernel (L : LinearApertureLink) :
    Continuous (Function.uncurry (fresnelAmpKernel L)) := by
  unfold Function.uncurry fresnelAmpKernel fresnelKernel
  exact (Complex.continuous_ofReal.comp
    ((continuous_pathLossTaper L.distance).comp (by fun_prop))).mul (by fun_prop)

private lemma integral_norm_le_lp (f : Lp ℂ 2 apertureMeasure) :
    ∫ v : ℝ, ‖f v‖ ∂apertureMeasure ≤ ‖f‖ := by
  have := isProbabilityMeasure_apertureMeasure
  let oneLp : Lp ℝ 2 apertureMeasure := (memLp_const (1 : ℝ)).toLp (fun _ ↦ 1)
  let normLp : Lp ℝ 2 apertureMeasure := (Lp.memLp f).norm.toLp (fun v ↦ ‖f v‖)
  have hinner : ∫ v : ℝ, ‖f v‖ ∂apertureMeasure = ⟪oneLp, normLp⟫_ℝ := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [(memLp_const (1 : ℝ)).coeFn_toLp, (Lp.memLp f).norm.coeFn_toLp] with v h1 h2
    rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_one]
  have h1 : ‖oneLp‖ = 1 := by
    rw [Lp.norm_def, eLpNorm_congr_ae (memLp_const (1 : ℝ)).coeFn_toLp,
      eLpNorm_const (1 : ℝ) two_ne_zero (NeZero.ne _), Measure.restrict_apply_univ,
      Real.volume_Icc]; norm_num
  have h2 : ‖normLp‖ = ‖f‖ := by
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (Lp.memLp f).norm.coeFn_toLp,
      eLpNorm_norm (f := (f : ℝ → ℂ))]; exact Lp.aestronglyMeasurable f
  exact hinner ▸ (real_inner_le_norm oneLp normLp).trans_eq (by rw [h1, h2, one_mul])

private lemma integrable_continuous_mul_lp {k : ℝ → ℂ} (hk : Continuous k)
    (h1 : ∀ v, ‖k v‖ ≤ 1) (f : Lp ℂ 2 apertureMeasure) :
    Integrable (fun v : ℝ ↦ k v * f v) apertureMeasure := by
  have := isProbabilityMeasure_apertureMeasure
  have hf_int : Integrable (fun v : ℝ ↦ ‖(f : ℝ → ℂ) v‖) apertureMeasure :=
    ((Lp.memLp f).integrable (by norm_num)).norm
  exact hf_int.mono' (hk.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
    (.of_forall fun v ↦ by rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (h1 v))

private lemma integrable_fresnelAmpKernel_mul (L : LinearApertureLink) (f : Lp ℂ 2 apertureMeasure)
    (u : ℝ) : Integrable (fun v : ℝ ↦ fresnelAmpKernel L u v * f v) apertureMeasure :=
  integrable_continuous_mul_lp
    ((continuous_fresnelAmpKernel L).comp (continuous_const.prodMk continuous_id))
    (norm_fresnelAmpKernel_le_one L u) f

private lemma norm_integral_fresnelAmpKernel_le (L : LinearApertureLink)
    (f : Lp ℂ 2 apertureMeasure) (u : ℝ) :
    ‖∫ v : ℝ, fresnelAmpKernel L u v * f v ∂apertureMeasure‖ ≤ ‖f‖ := by
  have := isProbabilityMeasure_apertureMeasure
  exact (norm_integral_le_integral_norm _).trans <| (integral_mono_of_nonneg
    (.of_forall fun _ ↦ norm_nonneg _) ((Lp.memLp f).integrable (by norm_num)).norm
    (.of_forall fun v ↦ by
      dsimp only; rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _)
        (norm_fresnelAmpKernel_le_one L u v))).trans (integral_norm_le_lp f)

private lemma memLp_fresnelChannelOpAmp_fun (L : LinearApertureLink) (f : Lp ℂ 2 apertureMeasure) :
    MemLp (fun u : ℝ ↦ ∫ v : ℝ, fresnelAmpKernel L u v * f v ∂apertureMeasure)
      2 apertureMeasure := by
  have := isProbabilityMeasure_apertureMeasure
  have hcont : Continuous (fun u : ℝ ↦ ∫ v : ℝ, fresnelAmpKernel L u v * f v ∂apertureMeasure) :=
    MeasureTheory.continuous_of_dominated
      (fun u ↦ (integrable_fresnelAmpKernel_mul L f u).aestronglyMeasurable)
      (fun u ↦ .of_forall fun v ↦ by
        rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _)
          (norm_fresnelAmpKernel_le_one L u v))
      ((Lp.memLp f).integrable (by norm_num)).norm
      (.of_forall fun v ↦ (((continuous_fresnelAmpKernel L).comp
        (continuous_id.prodMk continuous_const)).mul continuous_const))
  exact (memLp_const ‖f‖).mono' hcont.aestronglyMeasurable
    (.of_forall (norm_integral_fresnelAmpKernel_le L f))

/-- Continuous path-loss-weighted Fresnel channel operator
$(T^{\mathrm{amp}} f)(u) = \int_{-1/2}^{1/2} A(L_{\mathrm{t}} v - L_{\mathrm{r}} u; D)\,
K_{\mathrm{Fresnel}}(u, v)\,f(v)\,dv$ on $L^2([-1/2, 1/2])$. -/
def fresnelChannelOpAmp (L : LinearApertureLink) :
    Lp ℂ 2 apertureMeasure →L[ℂ] Lp ℂ 2 apertureMeasure :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_fresnelChannelOpAmp_fun L f).toLp _
      map_add' := fun f g ↦ by
        rw [← MemLp.toLp_add]; refine MemLp.toLp_congr _ _ (.of_forall fun u ↦ ?_)
        rw [Pi.add_apply, ← integral_add (integrable_fresnelAmpKernel_mul L f u)
          (integrable_fresnelAmpKernel_mul L g u)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add f g] with v hv; rw [hv, Pi.add_apply, mul_add]
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ (.of_forall fun u ↦ ?_)
        rw [Pi.smul_apply, smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c f] with v hv; rw [hv, Pi.smul_apply, smul_eq_mul]; ring }
    1 fun f ↦ by
      have := isProbabilityMeasure_apertureMeasure
      have hle := Lp.norm_le_of_ae_bound (norm_nonneg f) (by
        filter_upwards [(memLp_fresnelChannelOpAmp_fun L f).coeFn_toLp] with u hu
        rw [hu]; exact norm_integral_fresnelAmpKernel_le L f u)
      simpa [measureUnivNNReal, measure_univ] using hle

/-- Almost-everywhere integral kernel evaluation of `fresnelChannelOpAmp`. -/
theorem coeFn_fresnelChannelOpAmp (L : LinearApertureLink) (f : Lp ℂ 2 apertureMeasure) :
    (⇑(fresnelChannelOpAmp L f) : ℝ → ℂ) =ᵐ[apertureMeasure]
      fun u ↦ Complex.exp (-Complex.I * ((Real.pi * rxFresnelNumber L * u ^ 2 : ℝ) : ℂ)) *
        ∫ v in Icc (-1 / 2 : ℝ) (1 / 2),
          ((pathLossTaper L.distance (L.txApertureLen * v - L.rxApertureLen * u) : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((2 * Real.pi * fresnelNumber L * u * v : ℝ) : ℂ)) *
            (Complex.exp (-Complex.I * ((Real.pi * txFresnelNumber L * v ^ 2 : ℝ) : ℂ)) * f v) := by
  filter_upwards [(memLp_fresnelChannelOpAmp_fun L f).coeFn_toLp] with u hu
  change ((memLp_fresnelChannelOpAmp_fun L f).toLp _ : ℝ → ℂ) u = _
  rw [hu, ← integral_const_mul]; refine integral_congr_ae (.of_forall fun v ↦ ?_)
  dsimp only [fresnelAmpKernel, fresnelKernel]; ring

theorem norm_fresnelChannelOpAmp_le_one (L : LinearApertureLink) : ‖fresnelChannelOpAmp L‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Continuous path-loss-weighted rank-one eigenbound $G_{\mathrm{eig}}^{\mathrm{amp}}(L) =
\|T^{\mathrm{amp}}(L)\|^2$. -/
def eigenboundContAmp (L : LinearApertureLink) : ℝ := ‖fresnelChannelOpAmp L‖ ^ 2

/-- Proposition S2(3), operator-norm level: uniform-in-$N_{\mathrm{F}}$ Schur-multiplier bound
$\|T^{\mathrm{amp}}(L) - T(L)\| \le 3 \eta \|T(L)\|$. -/
theorem norm_fresnelChannelOpAmp_sub_le (L : LinearApertureLink) :
    ‖fresnelChannelOpAmp L - fresnelChannelOp L‖ ≤
      3 * pathLossEta L * ‖fresnelChannelOp L‖ := by
  have := isProbabilityMeasure_apertureMeasure
  let μ₂ := apertureMeasure.prod apertureMeasure
  have : IsProbabilityMeasure μ₂ := Measure.prod.instIsProbabilityMeasure _ _
  set c : ℝ := (L.txApertureLen + L.rxApertureLen) / 2
  obtain ⟨coeff, hsumm, hsum_le, hpt⟩ := exists_link_pathLossTaper_fourier L
  let ω : ℤ → ℝ := fun n ↦ Real.pi * (n : ℝ) / c
  let Dt : ℤ → (Lp ℂ 2 apertureMeasure ≃ₗᵢ[ℂ] Lp ℂ 2 apertureMeasure) := fun n ↦
    phaseMulEquiv (fun v ↦ ω n * L.txApertureLen * v) (by fun_prop)
  let Dr : ℤ → (Lp ℂ 2 apertureMeasure ≃ₗᵢ[ℂ] Lp ℂ 2 apertureMeasure) := fun n ↦
    phaseMulEquiv (fun u ↦ ω n * L.rxApertureLen * u) (by fun_prop)
  have hK0_c : Continuous fun p : ℝ × ℝ ↦ fresnelKernel L p.1 p.2 := by
    unfold fresnelKernel; fun_prop
  have hinner_bd : ∀ f g : Lp ℂ 2 apertureMeasure,
      ‖inner ℂ g ((fresnelChannelOpAmp L - fresnelChannelOp L) f)‖ ≤
        3 * pathLossEta L * ‖fresnelChannelOp L‖ * ‖g‖ * ‖f‖ := fun f g ↦ by
    have hgf_int : Integrable (fun p : ℝ × ℝ ↦ ‖(g : ℝ → ℂ) p.1‖ * ‖(f : ℝ → ℂ) p.2‖) μ₂ :=
      ((Lp.memLp g).integrable (by norm_num)).norm.mul_prod
        ((Lp.memLp f).integrable (by norm_num)).norm
    have hgf_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ star (g p.1) * f p.2) μ₂ :=
      ((Lp.aestronglyMeasurable g).star.comp_fst).mul ((Lp.aestronglyMeasurable f).comp_snd)
    let Φ : ℤ → ℝ × ℝ → ℂ := fun n p ↦ coeff n *
      (Complex.exp (-Complex.I * ((ω n * L.rxApertureLen * p.1 : ℝ) : ℂ)) *
        fresnelKernel L p.1 p.2 *
        Complex.exp (Complex.I * ((ω n * L.txApertureLen * p.2 : ℝ) : ℂ))) *
      (star (g p.1) * f p.2)
    have hΦ_norm : ∀ n p, ‖Φ n p‖ = ‖coeff n‖ * (‖(g : ℝ → ℂ) p.1‖ * ‖(f : ℝ → ℂ) p.2‖) :=
      fun n p ↦ by
        dsimp only [Φ]
        rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_star, norm_exp_neg_I_real,
          norm_fresnelKernel, Complex.norm_exp_I_mul_ofReal, one_mul, one_mul, mul_one]
    have hΦ_int : ∀ n, Integrable (Φ n) μ₂ := fun n ↦
      (hgf_int.const_mul ‖coeff n‖).mono'
        ((continuous_const.mul (((by fun_prop : Continuous fun p : ℝ × ℝ ↦
          Complex.exp (-Complex.I * ((ω n * L.rxApertureLen * p.1 : ℝ) : ℂ))).mul hK0_c).mul
          (by fun_prop : Continuous fun p : ℝ × ℝ ↦ Complex.exp (Complex.I *
            ((ω n * L.txApertureLen * p.2 : ℝ) : ℂ))))).aestronglyMeasurable.mul hgf_meas)
        (.of_forall fun p ↦ (hΦ_norm n p).le)
    have hΦ_sum : Summable fun n : ℤ ↦ ∫ p, ‖Φ n p‖ ∂μ₂ := by
      simp_rw [hΦ_norm, integral_const_mul]; exact hsumm.mul_right _
    have hΦ_eq : ∀ n, ∫ p, Φ n p ∂μ₂ = coeff n * inner ℂ (Dr n g) (fresnelChannelOp L (Dt n f)) :=
      fun n ↦ by
        rw [MeasureTheory.integral_prod _ (hΦ_int n), L2.inner_def, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [coeFn_phaseMulEquiv (fun u ↦ ω n * L.rxApertureLen * u) (by fun_prop) g,
          coeFn_fresnelChannelOp L (Dt n f)] with u hug huT
        rw [hug, huT, RCLike.inner_apply, map_mul, ← Complex.exp_conj]
        simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
        rw [← integral_const_mul, ← integral_mul_const, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [coeFn_phaseMulEquiv (fun v ↦ ω n * L.txApertureLen * v) (by fun_prop) f]
          with v hvf
        dsimp only [Φ, fresnelKernel]; rw [hvf, Complex.star_def, show -Complex.I *
          ((ω n * L.rxApertureLen * u : ℝ) : ℂ) = -(Complex.I *
            ((ω n * L.rxApertureLen * u : ℝ) : ℂ)) by ring]; ring
    let ΔK : ℝ × ℝ → ℂ := fun p ↦
      ((pathLossTaper L.distance (L.txApertureLen * p.2 - L.rxApertureLen * p.1) - 1 : ℝ) : ℂ) *
        fresnelKernel L p.1 p.2 * (star (g p.1) * f p.2)
    have hΔK_int : Integrable ΔK μ₂ :=
      (hgf_int.const_mul 1).mono'
        (((Complex.continuous_ofReal.comp (((continuous_pathLossTaper _).comp (by fun_prop)).sub
          continuous_const)).mul hK0_c).aestronglyMeasurable.mul hgf_meas)
        (.of_forall fun p ↦ by
          dsimp only [ΔK]; rw [norm_mul, norm_mul, norm_mul, norm_star, norm_fresnelKernel, mul_one,
            Complex.norm_real, Real.norm_eq_abs, abs_sub_comm,
            abs_of_nonneg (sub_nonneg.mpr (pathLossTaper_le_one _ _)), one_mul]
          have hnn := pathLossTaper_nonneg L.distance
            (L.txApertureLen * p.2 - L.rxApertureLen * p.1)
          exact mul_le_of_le_one_left (by positivity) (by linarith))
    have hΔK_lhs : ∫ p, ΔK p ∂μ₂ = inner ℂ g ((fresnelChannelOpAmp L - fresnelChannelOp L) f) := by
      rw [MeasureTheory.integral_prod _ hΔK_int, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (fresnelChannelOpAmp L f) (fresnelChannelOp L f),
        coeFn_fresnelChannelOpAmp L f, coeFn_fresnelChannelOp L f] with u hsub hamp hfr
      change (∫ v, ΔK (u, v) ∂apertureMeasure) = inner ℂ (g u)
        ((fresnelChannelOpAmp L f - fresnelChannelOp L f : Lp ℂ 2 apertureMeasure) u)
      rw [hsub, Pi.sub_apply, hamp, hfr, RCLike.inner_apply, mul_comm, ← Complex.star_def,
        ← mul_sub, ← mul_assoc]
      have hint2 : Integrable (fun v : ℝ ↦ fresnelKernel L u v * f v) apertureMeasure :=
        integrable_continuous_mul_lp (hK0_c.comp (continuous_const.prodMk continuous_id))
          (fun v ↦ (norm_fresnelKernel L u v).le) f
      rw [show (∫ v : ℝ, ΔK (u, v) ∂apertureMeasure) = star (g u) *
          ∫ v : ℝ, (fresnelAmpKernel L u v * f v - fresnelKernel L u v * f v) ∂apertureMeasure by
        rw [← integral_const_mul]; exact integral_congr_ae (.of_forall fun v ↦ by
          dsimp only [ΔK, fresnelAmpKernel]; push_cast; ring),
        integral_sub (integrable_fresnelAmpKernel_mul L f u) hint2, mul_sub, mul_sub]
      congr 1
      · rw [← integral_const_mul, ← integral_const_mul]
        exact integral_congr_ae (.of_forall fun v ↦ by
          dsimp only [fresnelAmpKernel, fresnelKernel]; ring)
      · rw [← integral_const_mul, ← integral_const_mul]
        exact integral_congr_ae (.of_forall fun v ↦ by dsimp only [fresnelKernel]; ring)
    have hae : ΔK =ᵐ[μ₂] fun p ↦ ∑' n : ℤ, Φ n p := by
      have hmem : ∀ᵐ p : ℝ × ℝ ∂μ₂, p ∈ Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Icc (-1 / 2 : ℝ) (1 / 2) := by
        dsimp only [μ₂]; rw [prod_apertureMeasure_eq]
        exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)
      filter_upwards [hmem] with p hp
      have hs : L.txApertureLen * p.2 - L.rxApertureLen * p.1 ∈ Icc (-c) c := by
        have := L.txApertureLen_pos.le; have := L.rxApertureLen_pos.le
        exact ⟨by dsimp only [c]; nlinarith [hp.2.1, hp.1.2],
          by dsimp only [c]; nlinarith [hp.2.2, hp.1.1]⟩
      dsimp only [ΔK]
      rw [mul_assoc,
        ← ((hpt _ hs).mul_right (fresnelKernel L p.1 p.2 * (star (g p.1) * f p.2))).tsum_eq]
      refine tsum_congr fun n ↦ ?_; dsimp only [Φ, ω, c]
      rw [show Complex.exp (Complex.I * ((Real.pi * (n : ℝ) /
          ((L.txApertureLen + L.rxApertureLen) / 2) *
          (L.txApertureLen * p.2 - L.rxApertureLen * p.1) : ℝ) : ℂ)) =
          Complex.exp (-Complex.I * ((Real.pi * (n : ℝ) /
            ((L.txApertureLen + L.rxApertureLen) / 2) * L.rxApertureLen * p.1 : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((Real.pi * (n : ℝ) /
              ((L.txApertureLen + L.rxApertureLen) / 2) * L.txApertureLen * p.2 : ℝ) : ℂ)) by
        rw [← Complex.exp_add]; congr 1; push_cast; ring]; ring
    have hrep : inner ℂ g ((fresnelChannelOpAmp L - fresnelChannelOp L) f) =
        ∑' n : ℤ, coeff n * inner ℂ (Dr n g) (fresnelChannelOp L (Dt n f)) := by
      rw [← hΔK_lhs, integral_congr_ae hae,
        ← MeasureTheory.integral_tsum_of_summable_integral_norm hΦ_int hΦ_sum]
      exact tsum_congr hΦ_eq
    rw [hrep]
    have hterm : ∀ n : ℤ, ‖coeff n * inner ℂ (Dr n g) (fresnelChannelOp L (Dt n f))‖ ≤
        ‖coeff n‖ * (‖fresnelChannelOp L‖ * ‖g‖ * ‖f‖) := fun n ↦ by
      rw [norm_mul]; refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have h1 := norm_inner_le_norm (𝕜 := ℂ) (Dr n g) (fresnelChannelOp L (Dt n f))
      rw [(Dr n).norm_map] at h1
      have h2 := ((fresnelChannelOp L).le_opNorm (Dt n f)).trans_eq (by rw [(Dt n).norm_map])
      exact h1.trans ((mul_le_mul_of_nonneg_left h2 (norm_nonneg g)).trans_eq (by ring))
    have hsm := (hsumm.mul_right (‖fresnelChannelOp L‖ * ‖g‖ * ‖f‖)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) hterm
    refine (norm_tsum_le_tsum_norm hsm).trans <|
      (hsm.tsum_le_tsum hterm (hsumm.mul_right _)).trans ?_
    rw [tsum_mul_right]
    exact (mul_le_mul_of_nonneg_right hsum_le (by positivity)).trans_eq (by ring)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity [pathLossEta_nonneg L]) fun f ↦ ?_
  set v := (fresnelChannelOpAmp L - fresnelChannelOp L) f
  have hsq : ‖v‖ ^ 2 ≤ 3 * pathLossEta L * ‖fresnelChannelOp L‖ * ‖v‖ * ‖f‖ := by
    have := hinner_bd f v
    rwa [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), norm_pow, RCLike.norm_ofReal,
      abs_of_nonneg (norm_nonneg v)] at this
  by_cases hv : ‖v‖ = 0
  · rw [hv]; positivity [pathLossEta_nonneg L]
  · have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv); nlinarith

/-- Proposition S2(3) / Proposition 1(b), continuous eigenbound level: uniform-in-$N_{\mathrm{F}}$
relative path-loss perturbation bound for `eigenboundCont`. -/
theorem abs_eigenboundContAmp_sub_le (L : LinearApertureLink) :
    |eigenboundContAmp L - eigenboundCont (fresnelNumber L)| ≤
      (2 + 3 * pathLossEta L) * (3 * pathLossEta L) * eigenboundCont (fresnelNumber L) := by
  rw [eigenboundContAmp, eigenboundCont_def, ← norm_fresnelChannelOp L]
  exact abs_norm_sq_sub_norm_sq_le_rel (by positivity [pathLossEta_nonneg L])
    (norm_fresnelChannelOpAmp_sub_le L)

/-- Discrete path-loss-weighted Fresnel channel matrix
$H_{mn}^{\mathrm{amp}} = A(x_n - y_m; D)\,H_{mn}^{\mathrm{Fresnel}}$. -/
def fresnelChannelMatrixAmp (L : LinearApertureLink) {N M : ℕ}
    (x : Fin N → ℝ) (y : Fin M → ℝ) : Matrix (Fin M) (Fin N) ℂ :=
  Matrix.of fun m n ↦
    ((pathLossTaper L.distance (x n - y m) : ℝ) : ℂ) * fresnelChannelMatrix L x y m n

@[simp]
theorem fresnelChannelMatrixAmp_apply (L : LinearApertureLink) {N M : ℕ}
    (x : Fin N → ℝ) (y : Fin M → ℝ) (m : Fin M) (n : Fin N) :
    fresnelChannelMatrixAmp L x y m n =
      ((pathLossTaper L.distance (x n - y m) : ℝ) : ℂ) * fresnelChannelMatrix L x y m n := by
  rw [fresnelChannelMatrixAmp]; rfl

/-- Discrete Schur-multiplier spectral-norm perturbation bound (`prop:pathloss`): for ANY matrix
`H` and aperture element coordinates `x, y`, multiplying entries by `pathLossTaper D (x n - y m)`
perturbs `discreteSpectralNorm` by at most `3 * pathLossEta L * discreteSpectralNorm H`. -/
theorem discreteSpectralNorm_pathLossTaper_mul_sub_le (L : LinearApertureLink) {N M : ℕ}
    (x : Fin N → ℝ) (y : Fin M → ℝ)
    (hx : ∀ n, x n ∈ Icc (-L.txApertureLen / 2) (L.txApertureLen / 2))
    (hy : ∀ m, y m ∈ Icc (-L.rxApertureLen / 2) (L.rxApertureLen / 2))
    (H : Matrix (Fin M) (Fin N) ℂ) :
    discreteSpectralNorm
        (Matrix.of (fun m n ↦ ((pathLossTaper L.distance (x n - y m) : ℝ) : ℂ) * H m n) - H) ≤
      3 * pathLossEta L * discreteSpectralNorm H := by
  set c : ℝ := (L.txApertureLen + L.rxApertureLen) / 2
  obtain ⟨coeff, hsumm, hsum_le, hpt⟩ := exists_link_pathLossTaper_fourier L
  let ω : ℤ → ℝ := fun k ↦ Real.pi * (k : ℝ) / c
  let ΔH : Matrix (Fin M) (Fin N) ℂ :=
    Matrix.of (fun m n ↦ ((pathLossTaper L.distance (x n - y m) : ℝ) : ℂ) * H m n) - H
  let Hk : ℤ → Matrix (Fin M) (Fin N) ℂ := fun k ↦
    Matrix.diagonal (fun m ↦ Complex.exp (-Complex.I * ((ω k * y m : ℝ) : ℂ))) * H *
      Matrix.diagonal (fun n ↦ Complex.exp (Complex.I * ((ω k * x n : ℝ) : ℂ)))
  have hnorm_Hk : ∀ k, discreteSpectralNorm (Hk k) = discreteSpectralNorm H := fun k ↦
    discreteSpectralNorm_diagonal_mul_mul_diagonal _ H _
      (fun _ ↦ norm_exp_neg_I_real _) (fun _ ↦ Complex.norm_exp_I_mul_ofReal _)
  have hinner_eq : ∀ (K : Matrix (Fin M) (Fin N) ℂ) (u : EuclideanSpace ℂ (Fin N))
      (v : EuclideanSpace ℂ (Fin M)),
      inner ℂ v ((Matrix.toEuclideanLin K).toContinuousLinearMap u) =
        ∑ m : Fin M, ∑ n : Fin N, star (v m) * K m n * u n := fun K u v ↦ by
    change inner ℂ v (Matrix.toEuclideanLin K u) = _
    rw [← WithLp.toLp_ofLp 2 v, ← WithLp.toLp_ofLp 2 u, Matrix.toLpLin_apply,
      EuclideanSpace.inner_toLp_toLp]
    simp only [dotProduct, Matrix.mulVec, Finset.sum_mul, Pi.star_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hη_nn := pathLossEta_nonneg L; have hH_nn := discreteSpectralNorm_nonneg H
  rw [discreteSpectralNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
  set v : EuclideanSpace ℂ (Fin M) := (Matrix.toEuclideanLin ΔH).toContinuousLinearMap u
  have hhs : HasSum (fun k : ℤ ↦ coeff k * inner ℂ v
      ((Matrix.toEuclideanLin (Hk k)).toContinuousLinearMap u)) (inner ℂ v v) := by
    have h1 : inner ℂ v v = ∑ m : Fin M, ∑ n : Fin N,
        star (v m) * (((pathLossTaper L.distance (x n - y m) - 1 : ℝ) : ℂ) * H m n) * u n := by
      dsimp only [v]; rw [hinner_eq]
      refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
      dsimp only [ΔH]; simp only [Matrix.sub_apply, Matrix.of_apply]; push_cast; ring
    rw [h1]
    have hmn : ∀ (m : Fin M) (n : Fin N), HasSum (fun k : ℤ ↦
        coeff k * (star (v m) * Hk k m n * u n))
        (star (v m) * (((pathLossTaper L.distance (x n - y m) - 1 : ℝ) : ℂ) * H m n) * u n) :=
      fun m n ↦ by
        have hs_mem : x n - y m ∈ Icc (-c) c :=
          ⟨by dsimp only [c]; linarith [(hx n).1, (hy m).2],
            by dsimp only [c]; linarith [(hx n).2, (hy m).1]⟩
        have hraw := (hpt _ hs_mem).mul_right (star (v m) * H m n * u n)
        rw [show ((pathLossTaper L.distance (x n - y m) - 1 : ℝ) : ℂ) *
            (star (v m) * H m n * u n) =
          star (v m) * (((pathLossTaper L.distance (x n - y m) - 1 : ℝ) : ℂ) * H m n) * u n by
          ring] at hraw
        refine hraw.congr_fun fun k ↦ ?_
        dsimp only [Hk]; simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
        rw [show Complex.exp (Complex.I * ((ω k * (x n - y m) : ℝ) : ℂ)) =
            Complex.exp (-Complex.I * ((ω k * y m : ℝ) : ℂ)) *
              Complex.exp (Complex.I * ((ω k * x n : ℝ) : ℂ)) by
          rw [← Complex.exp_add]; congr 1; push_cast; ring]; ring
    exact (hasSum_sum fun m _ ↦ hasSum_sum fun n _ ↦ hmn m n).congr_fun fun k ↦ by
      rw [hinner_eq, Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum]
  have hterm : ∀ k : ℤ, ‖coeff k * inner ℂ v
      ((Matrix.toEuclideanLin (Hk k)).toContinuousLinearMap u)‖ ≤
      ‖coeff k‖ * (discreteSpectralNorm H * ‖v‖ * ‖u‖) := fun k ↦ by
    rw [norm_mul]; refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have h1 :=
      norm_inner_le_norm (𝕜 := ℂ) v ((Matrix.toEuclideanLin (Hk k)).toContinuousLinearMap u)
    have h2 : ‖(Matrix.toEuclideanLin (Hk k)).toContinuousLinearMap u‖ ≤
        discreteSpectralNorm H * ‖u‖ := by
      rw [← hnorm_Hk k, discreteSpectralNorm_def]; exact ContinuousLinearMap.le_opNorm _ u
    nlinarith [norm_nonneg v]
  have hsq : ‖v‖ ^ 2 ≤ 3 * pathLossEta L * discreteSpectralNorm H * ‖v‖ * ‖u‖ := by
    have hbd := hhs.norm_le_of_bounded (hsumm.hasSum.mul_right (discreteSpectralNorm H * ‖v‖ * ‖u‖))
      hterm
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), norm_pow, RCLike.norm_ofReal,
      abs_of_nonneg (norm_nonneg v)] at hbd
    exact hbd.trans <| (mul_le_mul_of_nonneg_right hsum_le (by positivity)).trans_eq (by ring)
  by_cases hv : ‖v‖ = 0
  · change ‖v‖ ≤ _; rw [hv]; positivity
  · have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv)
    change ‖v‖ ≤ _; nlinarith

theorem discreteSpectralNorm_fresnelChannelMatrixAmp_sub_le (L : LinearApertureLink) {N M : ℕ}
    (x : Fin N → ℝ) (y : Fin M → ℝ)
    (hx : ∀ n, x n ∈ Icc (-L.txApertureLen / 2) (L.txApertureLen / 2))
    (hy : ∀ m, y m ∈ Icc (-L.rxApertureLen / 2) (L.rxApertureLen / 2)) :
    discreteSpectralNorm (fresnelChannelMatrixAmp L x y - fresnelChannelMatrix L x y) ≤
      3 * pathLossEta L * discreteSpectralNorm (fresnelChannelMatrix L x y) :=
  discreteSpectralNorm_pathLossTaper_mul_sub_le L x y hx hy (fresnelChannelMatrix L x y)

private lemma abs_discreteEigenbound_sub_le_of_spectral_sub {N M : ℕ}
    {H₁ H₂ : Matrix (Fin M) (Fin N) ℂ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hspec : discreteSpectralNorm (H₁ - H₂) ≤ δ * discreteSpectralNorm H₂) :
    |discreteEigenbound H₁ - discreteEigenbound H₂| ≤ (2 + δ) * δ * discreteEigenbound H₂ := by
  rw [discreteEigenbound_def, discreteEigenbound_def, ← sub_div, abs_div,
    show |(N : ℝ) * (M : ℝ)| = (N : ℝ) * (M : ℝ) from abs_of_nonneg (by positivity),
    ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hsub : ‖(Matrix.toEuclideanLin H₁).toContinuousLinearMap -
      (Matrix.toEuclideanLin H₂).toContinuousLinearMap‖ ≤
      δ * ‖(Matrix.toEuclideanLin H₂).toContinuousLinearMap‖ := by
    have hmap : (Matrix.toEuclideanLin (H₁ - H₂)).toContinuousLinearMap =
        (Matrix.toEuclideanLin H₁).toContinuousLinearMap -
          (Matrix.toEuclideanLin H₂).toContinuousLinearMap := by
      ext u m; simp
    simpa [discreteSpectralNorm_def, hmap] using hspec
  simpa [discreteSpectralNorm_def] using abs_norm_sq_sub_norm_sq_le_rel hδ hsub

/-- Proposition S2(3), discrete Fresnel eigenbound level. -/
theorem abs_discreteEigenbound_fresnelChannelMatrixAmp_sub_le (L : LinearApertureLink) {N M : ℕ}
    (x : Fin N → ℝ) (y : Fin M → ℝ)
    (hx : ∀ n, x n ∈ Icc (-L.txApertureLen / 2) (L.txApertureLen / 2))
    (hy : ∀ m, y m ∈ Icc (-L.rxApertureLen / 2) (L.rxApertureLen / 2)) :
    |discreteEigenbound (fresnelChannelMatrixAmp L x y) -
        discreteEigenbound (fresnelChannelMatrix L x y)| ≤
      (2 + 3 * pathLossEta L) * (3 * pathLossEta L) *
        discreteEigenbound (fresnelChannelMatrix L x y) :=
  abs_discreteEigenbound_sub_le_of_spectral_sub (by positivity [pathLossEta_nonneg L])
    (discreteSpectralNorm_fresnelChannelMatrixAmp_sub_le L x y hx hy)

/-- Proposition S2(3), exact spherical-wave discrete eigenbound level (`losChannelMatrixAmplitude`
vs `losChannelMatrix` from `Model.lean`). -/
theorem abs_discreteEigenbound_losChannelMatrixAmplitude_sub_le (L : LinearApertureLink) {N M : ℕ}
    (x : Fin N → ℝ) (y : Fin M → ℝ)
    (hx : ∀ n, x n ∈ Icc (-L.txApertureLen / 2) (L.txApertureLen / 2))
    (hy : ∀ m, y m ∈ Icc (-L.rxApertureLen / 2) (L.rxApertureLen / 2)) :
    |discreteEigenbound (losChannelMatrixAmplitude L x y) -
        discreteEigenbound (losChannelMatrix L x y)| ≤
      (2 + 3 * pathLossEta L) * (3 * pathLossEta L) *
        discreteEigenbound (losChannelMatrix L x y) := by
  have heq : losChannelMatrixAmplitude L x y =
      Matrix.of fun m n ↦ ((pathLossTaper L.distance (x n - y m) : ℝ) : ℂ) *
        losChannelMatrix L x y m n := by
    ext m n; rw [losChannelMatrixAmplitude_apply, Matrix.of_apply, losChannelMatrix_apply,
      distance_div_pathLength_eq_pathLossTaper]
  rw [heq]
  exact abs_discreteEigenbound_sub_le_of_spectral_sub (by positivity [pathLossEta_nonneg L])
    (discreteSpectralNorm_pathLossTaper_mul_sub_le L x y hx hy (losChannelMatrix L x y))

/-- **Proposition 1(b) / Proposition S2 (`prop:amplitude`(b), `prop:pathloss`) summary**:
universal positive constants `C₁, C₂, C₃` giving linear-in-`η` relative path-loss perturbation
bounds (with the exact `1 + log_+ NF` factor for focusing) in the paraxial regime. -/
theorem exists_pathLoss_relative_bounds :
    ∃ C₁ C₂ C₃ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < C₃ ∧
      (∀ L : LinearApertureLink,
        pathLossEta L * (1 + max 0 (Real.log (fresnelNumber L))) ≤ 1 →
        |focusingGainAmp L - focusingGain (fresnelNumber L)| ≤
          C₁ * pathLossEta L * (1 + max 0 (Real.log (fresnelNumber L))) *
            focusingGain (fresnelNumber L)) ∧
      (∀ L : LinearApertureLink, pathLossEta L ≤ 1 →
        |steeringGainAmp L - steeringGain (fresnelNumber L) (apertureRatio L)| ≤
          C₂ * pathLossEta L * steeringGain (fresnelNumber L) (apertureRatio L)) ∧
      (∀ L : LinearApertureLink, pathLossEta L ≤ 1 →
        |eigenboundContAmp L - eigenboundCont (fresnelNumber L)| ≤
          C₃ * pathLossEta L * eigenboundCont (fresnelNumber L)) := by
  refine ⟨8280, 1154 * 1152, 15, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · intro L hpar
    have hlog : 0 ≤ 1 + max 0 (Real.log (fresnelNumber L)) := by
      linarith [le_max_left (0 : ℝ) (Real.log (fresnelNumber L))]
    have hprod : 0 ≤ pathLossEta L * (1 + max 0 (Real.log (fresnelNumber L))) :=
      mul_nonneg (pathLossEta_nonneg L) hlog
    exact (abs_focusingGainAmp_sub_continuous_le L).trans (mul_le_mul_of_nonneg_right
      (by nlinarith) (focusingGain_pos_of_nonneg (fresnelNumber_nonneg L)).le)
  · intro L hpar
    exact (abs_steeringGainAmp_sub_continuous_le L).trans (mul_le_mul_of_nonneg_right
      (by nlinarith [pathLossEta_nonneg L])
      (steeringGain_pos (fresnelNumber_nonneg L) (apertureRatio_pos L)).le)
  · intro L hpar
    exact (abs_eigenboundContAmp_sub_le L).trans (mul_le_mul_of_nonneg_right
      (by nlinarith [pathLossEta_nonneg L]) (eigenboundCont_pos (fresnelNumber_nonneg L)).le)

/-- Intended-domain witness on the 30 GHz benchmark link (`benchmarkLink30GHz`): exact path-loss
parameter $\eta = 9 / 31250 < 10^{-3}$, satisfaction of the paraxial relative-bound hypotheses, and
explicit above-Nyquist array threshold $N \ge 5, M \ge 3$. -/
theorem benchmarkLink30GHz_discretization_witness :
    pathLossEta benchmarkLink30GHz = 9 / 31250 ∧
      pathLossEta benchmarkLink30GHz ≤ 1 ∧
      pathLossEta benchmarkLink30GHz *
          (1 + max 0 (Real.log (fresnelNumber benchmarkLink30GHz))) ≤ 1 ∧
      ∀ {N M : ℕ}, 5 ≤ N → 3 ≤ M → NyquistSampled benchmarkLink30GHz N M := by
  have hη : pathLossEta benchmarkLink30GHz = 9 / 31250 := by
    change (0.64 + 0.32) ^ 2 / (8 * 20 ^ 2) = 9 / 31250; norm_num
  have hlog : Real.log (fresnelNumber benchmarkLink30GHz) ≤ 1 := by
    rw [benchmarkLink30GHz_fresnelNumber, ← Real.log_exp 1]
    exact Real.log_le_log (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
  refine ⟨hη, by linarith, ?_, fun {N M} hN hM ↦ ?_⟩
  · rw [hη]
    have hmax : max (0 : ℝ) (Real.log (fresnelNumber benchmarkLink30GHz)) ≤ 1 :=
      max_le zero_le_one hlog
    nlinarith
  · rw [nyquistSampled_def, benchmarkLink30GHz_txFresnelNumber, benchmarkLink30GHz_rxFresnelNumber,
      benchmarkLink30GHz_fresnelNumber]
    have hNr : (5 : ℝ) ≤ N := by exact_mod_cast hN
    have hMr : (3 : ℝ) ≤ M := by exact_mod_cast hM
    exact ⟨by omega, by omega, by linarith, by linarith⟩

end Papers.arxiv_2606_28454

end
