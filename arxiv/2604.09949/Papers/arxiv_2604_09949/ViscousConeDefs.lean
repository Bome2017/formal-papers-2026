module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rishad Shahmurov, "Vorticity-Response
   Blowup in Axisymmetric Models", arXiv:2604.09949, https://arxiv.org/abs/2604.09949. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_09949.WholeLineReduction

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Viscous Cone Definitions, Uniqueness, and Parity Preservation

Formalizes the viscous cone profile definitions, classical two-channel solution structure,
weighted `L^1` uniqueness, and spatial parity preservation from Section 4 of Rishad Shahmurov,
*"Vorticity-Response Blowup in Axisymmetric Models"* (`arXiv:2604.09949`):
`IsConeProfile`, `IsInViscousCone`, `IsClassicalTwoChannelOn`, `IsClassicalTwoChannelOn.swap`,
`eq_of_isTwoChannelModel_eq_initial`, and `even_of_isTwoChannelModel_even_initial`.

## Main declarations

* `Papers.arxiv_2604_09949.IsConeProfile`, `Papers.arxiv_2604_09949.IsInViscousCone`,
  `Papers.arxiv_2604_09949.IsClassicalTwoChannelOn`: cone profiles, viscous cone membership, and
  classical regularity on `[0, T_1]`.
* `Papers.arxiv_2604_09949.IsClassicalTwoChannelOn.swap`: channel symmetry.
* `Papers.arxiv_2604_09949.eq_of_isTwoChannelModel_eq_initial`,
  `Papers.arxiv_2604_09949.even_of_isTwoChannelModel_even_initial`: uniqueness and parity
  preservation (`\nu \ge 0`).

## Source correspondence

* Source: `arXiv:2604.09949` (`main.tex`), `lem:cone` (`(eq:monotone)`, `(eq:Vsign)`,
  `(eq:supersolution)`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_09949

open Filter MeasureTheory Set Topology
open scoped ENNReal Interval Nat

section ConePredicate

/-- Even, nonnegative spatial profile that is nonincreasing on `[0, \infty)`. -/
def IsConeProfile (f : ℝ → ℝ) : Prop :=
  (∀ x, f (-x) = f x) ∧ (∀ x, 0 ≤ f x) ∧ AntitoneOn f (Ici 0)

/-- Characterization of `IsConeProfile`. -/
@[simp] theorem isConeProfile_iff (f : ℝ → ℝ) :
    IsConeProfile f ↔ (∀ x, f (-x) = f x) ∧ (∀ x, 0 ≤ f x) ∧ AntitoneOn f (Ici 0) := by rfl

/-- Evenness projection of a cone profile. -/
theorem IsConeProfile.even {f : ℝ → ℝ} (hf : IsConeProfile f) (x : ℝ) : f (-x) = f x := hf.1 x
/-- Nonnegativity projection of a cone profile. -/
theorem IsConeProfile.nonneg {f : ℝ → ℝ} (hf : IsConeProfile f) (x : ℝ) : 0 ≤ f x := hf.2.1 x
/-- Monotonicity projection of a cone profile on `[0, \infty)`. -/
theorem IsConeProfile.antitoneOn {f : ℝ → ℝ} (hf : IsConeProfile f) : AntitoneOn f (Ici 0) := hf.2.2

/-- Every cone profile attains its global maximum at the origin. -/
theorem IsConeProfile.le_zero {f : ℝ → ℝ} (hf : IsConeProfile f) (x : ℝ) : f x ≤ f 0 := by
  by_cases hx : 0 ≤ x
  · exact hf.antitoneOn self_mem_Ici hx hx
  · rw [← hf.even x]; exact hf.antitoneOn self_mem_Ici (by linarith : (0 : ℝ) ≤ -x) (by linarith)

/-- Absolute value bound by the value at the origin for a cone profile. -/
theorem IsConeProfile.abs_le_zero {f : ℝ → ℝ} (hf : IsConeProfile f) (x : ℝ) : |f x| ≤ f 0 := by
  rw [abs_of_nonneg (hf.nonneg x)]; exact hf.le_zero x

/-- The supremum of the range of a cone profile equals its value at the origin. -/
theorem IsConeProfile.sSup_eq_at_zero {f : ℝ → ℝ} (hf : IsConeProfile f) : sSup (range f) = f 0 :=
  le_antisymm (csSup_le (range_nonempty f) (by rintro _ ⟨x, rfl⟩; exact hf.le_zero x))
    (le_csSup ⟨f 0, by rintro _ ⟨x, rfl⟩; exact hf.le_zero x⟩ ⟨0, rfl⟩)

/-- A differentiable cone profile has nonpositive derivative on `[0, \infty)`. -/
theorem IsConeProfile.deriv_nonpos_of_nonneg {f : ℝ → ℝ} (hf : IsConeProfile f) {x : ℝ}
    (hx : 0 ≤ x) (hd : DifferentiableAt ℝ f x) : deriv f x ≤ 0 := by
  refine le_of_tendsto hd.hasDerivAt.tendsto_slope_zero_right ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  rw [smul_eq_mul]; exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hh.le)
    (sub_nonpos.mpr (hf.antitoneOn hx (by linarith : (0 : ℝ) ≤ x + h) (by linarith)))

private lemma deriv_neg_of_even {f : ℝ → ℝ} (heven : ∀ x, f (-x) = f x)
    (hd : Differentiable ℝ f) (x : ℝ) : deriv f (-x) = -deriv f x := by
  have hc : HasDerivAt (fun y ↦ f (-y)) (deriv f (-x) * (-1)) x :=
    (hd (-x)).hasDerivAt.comp x (hasDerivAt_neg x)
  rw [show (fun y ↦ f (-y)) = f from funext heven] at hc; linarith [hc.deriv]

/-- A differentiable cone profile has vanishing derivative at the origin. -/
theorem IsConeProfile.deriv_zero {f : ℝ → ℝ} (hf : IsConeProfile f)
    (hd : DifferentiableAt ℝ f 0) : deriv f 0 = 0 := by
  have hc : HasDerivAt (fun y ↦ f (-y)) (deriv f 0 * (-1)) 0 :=
    (by simpa only [neg_zero] using hd.hasDerivAt : HasDerivAt f (deriv f 0) (-0)).comp 0
      (hasDerivAt_neg (0 : ℝ))
  rw [show (fun y ↦ f (-y)) = f from funext hf.even] at hc; linarith [hc.deriv]

/-- A `C^2` cone profile has nonpositive second derivative at the origin. -/
theorem IsConeProfile.deriv2_zero_nonpos {f : ℝ → ℝ} (hf : IsConeProfile f)
    (hcd : ContDiffAt ℝ 2 f 0) : deriv (deriv f) 0 ≤ 0 := by
  have hd0 := hf.deriv_zero (hcd.differentiableAt (by norm_num))
  have hd' : DifferentiableAt ℝ (deriv f) 0 :=
    ((hcd.fderiv_right (m := 1) (by norm_num)).clm_apply
      (contDiffAt_const (c := (1 : ℝ)))).differentiableAt one_ne_zero
  refine le_of_tendsto hd'.hasDerivAt.tendsto_slope_zero_right ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
    (hcd.eventually (by simp : (2 : WithTop ℕ∞) ≠ ↑(⊤ : ℕ∞)))] with h (hh : 0 < h) hcdh
  rw [zero_add, hd0, sub_zero, smul_eq_mul]; exact mul_nonpos_of_nonneg_of_nonpos
    (inv_nonneg.mpr hh.le) (hf.deriv_nonpos_of_nonneg hh.le (hcdh.differentiableAt (by norm_num)))

/-- A `C^1` cone profile decaying at `+\infty` has integrable derivative with
`\int_{\mathbb{R}} |f'(x)|\,dx = 2 f(0)`. -/
theorem IsConeProfile.integrable_deriv_and_integral_abs_eq {f : ℝ → ℝ} (hf : IsConeProfile f)
    (hd : Differentiable ℝ f) (hc : Continuous (deriv f)) (hlim : Tendsto f atTop (𝓝 0)) :
    Integrable (deriv f) ∧ ∫ x, |deriv f x| = 2 * f 0 := by
  have htend : Tendsto (fun R : ℝ ↦ ∫ x in (0 : ℝ)..R, ‖deriv f x‖) atTop (𝓝 (f 0)) := by
    refine ((tendsto_const_nhds (x := f 0)).sub hlim).congr' ?_ |> fun h ↦ by simpa using h
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    have hi : ∫ x in (0 : ℝ)..R, |deriv f x| = f 0 - f R := by
      rw [intervalIntegral.integral_congr (g := fun x ↦ -deriv f x) fun x hx ↦
          abs_of_nonpos (hf.deriv_nonpos_of_nonneg ((uIcc_of_le hR ▸ hx).1) (hd x)),
        intervalIntegral.integral_neg, intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun x _ ↦ (hd x).hasDerivAt) (hc.intervalIntegrable 0 R)]; ring
    simpa only [Real.norm_eq_abs] using hi.symm
  have hint_Ioi : IntegrableOn (fun x ↦ |deriv f x|) (Ioi 0) volume := by
    change Integrable _ (volume.restrict (Ioi 0)); simpa only [Real.norm_eq_abs] using
      (integrableOn_Ioi_of_intervalIntegral_norm_tendsto (f 0) 0
        (fun _ ↦ hc.integrableOn_Ioc) tendsto_id htend).norm
  have hval_Ioi : ∫ x in Ioi (0 : ℝ), |deriv f x| = f 0 := tendsto_nhds_unique
    (intervalIntegral_tendsto_integral_Ioi (b := fun R : ℝ ↦ R) 0 hint_Ioi tendsto_id)
    (by simpa only [Real.norm_eq_abs] using htend)
  have hev : ∀ x, |deriv f (-x)| = |deriv f x| := fun x ↦ by
    rw [deriv_neg_of_even hf.even hd x, abs_neg]
  have hpre : (Neg.neg ⁻¹' Ioi (0 : ℝ)) = Iio (0 : ℝ) := by ext x; simp
  have hint_Iic : IntegrableOn (fun x ↦ |deriv f x|) (Iic 0) volume := by
    have h1 := ((Measure.measurePreserving_neg volume).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding (s := Ioi 0)).mpr hint_Ioi
    rw [hpre] at h1
    exact (h1.congr_fun (fun x _ ↦ hev x) measurableSet_Iio).congr_set_ae Iio_ae_eq_Iic.symm
  have hval_Iio : ∫ x in Iio (0 : ℝ), |deriv f x| = f 0 := by
    have h1 := (Measure.measurePreserving_neg volume).setIntegral_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding (fun x ↦ |deriv f x|) (Ioi 0)
    rw [hpre] at h1
    exact (setIntegral_congr_fun measurableSet_Iio fun x _ ↦ (hev x).symm).trans (h1.trans hval_Ioi)
  refine ⟨((integrableOn_univ.mp ((Iic_union_Ioi (a := (0 : ℝ))) ▸ hint_Iic.union hint_Ioi)).mono'
    hc.aestronglyMeasurable (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs])), ?_⟩
  rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)), setIntegral_union
    (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hint_Iic hint_Ioi,
    integral_Iic_eq_integral_Iio, hval_Iio, hval_Ioi]; ring

/-- Total-variation identity `\int_{\mathbb{R}} |f'(x)|\,dx = 2 f(0)` for a decaying `C^1` cone
profile. -/
theorem IsConeProfile.integral_abs_deriv_eq_two_mul_zero {f : ℝ → ℝ} (hf : IsConeProfile f)
    (hd : Differentiable ℝ f) (hc : Continuous (deriv f)) (hlim : Tendsto f atTop (𝓝 0)) :
    ∫ x, |deriv f x| = 2 * f 0 := (hf.integrable_deriv_and_integral_abs_eq hd hc hlim).2

/-- Viscous cone membership on a time set `T`: both channels are cone profiles, while the drift
`V(t, \cdot)` is odd and nonnegative on `[0, \infty)`. -/
def IsInViscousCone (T : Set ℝ) (aPos aNeg V : ℝ → ℝ → ℝ) : Prop :=
  (∀ t ∈ T, IsConeProfile (aPos t) ∧ IsConeProfile (aNeg t)) ∧
  (∀ t ∈ T, ∀ x, V t (-x) = -V t x) ∧ (∀ t ∈ T, ∀ x, 0 ≤ x → 0 ≤ V t x)

/-- Characterization of `IsInViscousCone`. -/
@[simp] theorem isInViscousCone_iff (T : Set ℝ) (aPos aNeg V : ℝ → ℝ → ℝ) :
    IsInViscousCone T aPos aNeg V ↔ (∀ t ∈ T, IsConeProfile (aPos t) ∧ IsConeProfile (aNeg t)) ∧
      (∀ t ∈ T, ∀ x, V t (-x) = -V t x) ∧ (∀ t ∈ T, ∀ x, 0 ≤ x → 0 ≤ V t x) := by rfl

/-- Regularity and uniform `L^1 \cap L^\infty` bounds on a compact time slab `[0, T_1]` for a
classical solution of the two-channel Riccati--diffusion system. -/
structure IsClassicalTwoChannelOn (ν T₁ : ℝ) (aPos aNeg V : ℝ → ℝ → ℝ) : Prop where
  sol : IsTwoChannelModel ν (Ioo 0 T₁) aPos aNeg V
  cont_pos : ContinuousOn (Function.uncurry aPos) (Icc 0 T₁ ×ˢ univ)
  cont_neg : ContinuousOn (Function.uncurry aNeg) (Icc 0 T₁ ×ˢ univ)
  cont_vel : ContinuousOn (Function.uncurry V) (Icc 0 T₁ ×ˢ univ)
  diff_t_pos : ∀ t ∈ Ioo 0 T₁, ∀ x, DifferentiableAt ℝ (fun s ↦ aPos s x) t
  diff_t_neg : ∀ t ∈ Ioo 0 T₁, ∀ x, DifferentiableAt ℝ (fun s ↦ aNeg s x) t
  diff_x_pos : ∀ t ∈ Ioo 0 T₁, Differentiable ℝ (aPos t)
  diff_x_neg : ∀ t ∈ Ioo 0 T₁, Differentiable ℝ (aNeg t)
  diff_xx_pos : ∀ t ∈ Ioo 0 T₁, Differentiable ℝ (spaceDeriv aPos t)
  diff_xx_neg : ∀ t ∈ Ioo 0 T₁, Differentiable ℝ (spaceDeriv aNeg t)
  diff_x_vel : ∀ t ∈ Ioo 0 T₁, Differentiable ℝ (V t)
  bdd_pos : ∃ M, ∀ t ∈ Icc 0 T₁, ∀ x, |aPos t x| ≤ M
  bdd_neg : ∃ M, ∀ t ∈ Icc 0 T₁, ∀ x, |aNeg t x| ≤ M
  bdd_x_pos : ∃ M, ∀ t ∈ Ioo 0 T₁, ∀ x, |spaceDeriv aPos t x| ≤ M
  bdd_x_neg : ∃ M, ∀ t ∈ Ioo 0 T₁, ∀ x, |spaceDeriv aNeg t x| ≤ M
  bdd_xx_pos : ∃ M, ∀ t ∈ Ioo 0 T₁, ∀ x, |spaceDeriv2 aPos t x| ≤ M
  bdd_xx_neg : ∃ M, ∀ t ∈ Ioo 0 T₁, ∀ x, |spaceDeriv2 aNeg t x| ≤ M
  bdd_t_pos : ∃ M, ∀ t ∈ Ioo 0 T₁, ∀ x, |timeDeriv aPos t x| ≤ M
  bdd_t_neg : ∃ M, ∀ t ∈ Ioo 0 T₁, ∀ x, |timeDeriv aNeg t x| ≤ M
  int_pos : ∃ L, ∀ t ∈ Icc 0 T₁, Integrable (aPos t) ∧ ∫ x, |aPos t x| ≤ L
  int_neg : ∃ L, ∀ t ∈ Icc 0 T₁, Integrable (aNeg t) ∧ ∫ x, |aNeg t x| ≤ L
  int_x_pos : ∃ L, ∀ t ∈ Ioo 0 T₁, Integrable (spaceDeriv aPos t) ∧ ∫ x, |spaceDeriv aPos t x| ≤ L
  int_x_neg : ∃ L, ∀ t ∈ Ioo 0 T₁, Integrable (spaceDeriv aNeg t) ∧ ∫ x, |spaceDeriv aNeg t x| ≤ L

/-- Swapping the two channels preserves `IsClassicalTwoChannelOn`. -/
theorem IsClassicalTwoChannelOn.swap {ν T₁ : ℝ} {aPos aNeg V : ℝ → ℝ → ℝ}
    (h : IsClassicalTwoChannelOn ν T₁ aPos aNeg V) : IsClassicalTwoChannelOn ν T₁ aNeg aPos V :=
  { sol := (isTwoChannelModel_iff ..).mpr ⟨fun t ht x ↦
      let hs := ((isTwoChannelModel_iff ..).mp h.sol).1 t ht x
      ⟨hs.2.1, hs.1, by rw [hs.2.2, add_comm]⟩, ((isTwoChannelModel_iff ..).mp h.sol).2⟩
    cont_pos := h.cont_neg, cont_neg := h.cont_pos, cont_vel := h.cont_vel
    diff_t_pos := h.diff_t_neg, diff_t_neg := h.diff_t_pos, diff_x_pos := h.diff_x_neg
    diff_x_neg := h.diff_x_pos, diff_xx_pos := h.diff_xx_neg, diff_xx_neg := h.diff_xx_pos
    diff_x_vel := h.diff_x_vel, bdd_pos := h.bdd_neg, bdd_neg := h.bdd_pos
    bdd_x_pos := h.bdd_x_neg, bdd_x_neg := h.bdd_x_pos, bdd_xx_pos := h.bdd_xx_neg
    bdd_xx_neg := h.bdd_xx_pos, bdd_t_pos := h.bdd_t_neg, bdd_t_neg := h.bdd_t_pos
    int_pos := h.int_neg, int_neg := h.int_pos, int_x_pos := h.int_x_neg
    int_x_neg := h.int_x_pos }

end ConePredicate

section UniquenessAndParity

private lemma continuous_slice_Icc {T₁ : ℝ} {g : ℝ → ℝ → ℝ}
    (hc : ContinuousOn (Function.uncurry g) (Icc 0 T₁ ×ˢ univ)) {t : ℝ} (ht : t ∈ Icc 0 T₁) :
    Continuous (g t) := hc.comp_continuous (continuous_const.prodMk continuous_id) fun _ ↦ ⟨ht, ⟨⟩⟩

private lemma int_of_bound {f g : ℝ → ℝ} (hf : AEStronglyMeasurable f volume)
    (hg : Integrable g volume) (h : ∀ x, |f x| ≤ g x) : Integrable f volume :=
  hg.mono' hf (ae_of_all _ fun x ↦ by simpa only [Real.norm_eq_abs] using h x)

private lemma closed_of_Ioo {T₁ : ℝ} (hT₁ : 0 < T₁) {f : ℝ → ℝ} {S : Set ℝ}
    (hc : ContinuousOn f (Icc 0 T₁)) (hS : IsClosed S) (hIoo : ∀ s ∈ Ioo 0 T₁, f s ∈ S)
    {t : ℝ} (ht : t ∈ Icc 0 T₁) : f t ∈ S := by
  have hsub := closure_minimal (s := Ioo 0 T₁) (t := Icc 0 T₁ ∩ f ⁻¹' S)
    (fun s hs ↦ ⟨Ioo_subset_Icc_self hs, hIoo s hs⟩)
    (hc.preimage_isClosed_of_isClosed isClosed_Icc hS)
  rw [closure_Ioo hT₁.ne] at hsub; exact (hsub ht).2

private def ratWeight (η x : ℝ) : ℝ := (1 + η * x ^ 2)⁻¹
private lemma ratWeight_pos {η : ℝ} (hη : 0 ≤ η) (x : ℝ) : 0 < ratWeight η x :=
  inv_pos.mpr (by positivity)
private lemma ratWeight_le_one {η : ℝ} (hη : 0 ≤ η) (x : ℝ) : ratWeight η x ≤ 1 :=
  inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg x])
private lemma continuous_ratWeight {η : ℝ} (hη : 0 ≤ η) : Continuous (ratWeight η) :=
  (continuous_const.add (continuous_const.mul (continuous_id.pow 2))).inv₀
    fun x ↦ (by positivity : (0 : ℝ) < 1 + η * x ^ 2).ne'

private lemma hasDerivAt_ratWeight {η : ℝ} (hη : 0 ≤ η) (x : ℝ) :
    HasDerivAt (ratWeight η) (-(2 * η * x) * ratWeight η x ^ 2) x := by
  have hq : HasDerivAt (fun y : ℝ ↦ 1 + η * y ^ 2) (2 * η * x) x :=
    ((hasDerivAt_const x (1 : ℝ)).fun_add (((hasDerivAt_id x).pow 2).const_mul η)).congr_deriv
      (by simp only [id_eq]; ring)
  exact (hq.inv (by positivity : (0 : ℝ) < 1 + η * x ^ 2).ne').congr_deriv
    (by simp only [ratWeight]; field_simp)

private lemma deriv_ratWeight_abs_le {η : ℝ} (hη : 0 ≤ η) (x : ℝ) :
    |deriv (ratWeight η) x| ≤ Real.sqrt η * ratWeight η x := by
  rw [(hasDerivAt_ratWeight hη x).deriv, abs_mul, abs_neg, abs_mul, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg hη, abs_pow,
    abs_of_pos (ratWeight_pos hη x), sq, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (ratWeight_pos hη x).le
  rw [ratWeight, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  have hsq : Real.sqrt η * (1 + η * x ^ 2) - 2 * η * |x| =
      Real.sqrt η * (1 - Real.sqrt η * |x|) ^ 2 := by
    have h1 : (Real.sqrt η * |x|) ^ 2 = η * x ^ 2 := by rw [mul_pow, Real.sq_sqrt hη, sq_abs]
    have h2 : Real.sqrt η * (Real.sqrt η * |x|) = η * |x| := by
      rw [← mul_assoc, ← sq, Real.sq_sqrt hη]
    rw [← h1, mul_assoc (2 : ℝ), ← h2]; ring
  nlinarith [show 0 ≤ Real.sqrt η * (1 - Real.sqrt η * |x|) ^ 2 by positivity]

private lemma hasDerivAt_deriv_ratWeight {η : ℝ} (hη : 0 ≤ η) (x : ℝ) :
    HasDerivAt (deriv (ratWeight η)) ((6 * η ^ 2 * x ^ 2 - 2 * η) * ratWeight η x ^ 3) x := by
  rw [show deriv (ratWeight η) = fun y ↦ -(2 * η * y) * ratWeight η y ^ 2 from
    funext fun y ↦ (hasDerivAt_ratWeight hη y).deriv]
  have hlin : HasDerivAt (fun y : ℝ ↦ -(2 * η * y)) (-(2 * η)) x :=
    (((hasDerivAt_id x).const_mul (2 * η)).fun_neg).congr_deriv (by ring)
  have hsq : HasDerivAt (fun y : ℝ ↦ ratWeight η y ^ 2)
      (2 * ratWeight η x * (-(2 * η * x) * ratWeight η x ^ 2)) x := by
    simpa only [sq] using
      ((hasDerivAt_ratWeight hη x).fun_mul (hasDerivAt_ratWeight hη x)).congr_deriv (by ring)
  have hne : (1 + η * x ^ 2 : ℝ) ≠ 0 := (by positivity : (0 : ℝ) < 1 + η * x ^ 2).ne'
  refine (hlin.fun_mul hsq).congr_deriv ?_; simp only [ratWeight]; field_simp; ring

private lemma deriv2_ratWeight_abs_le {η : ℝ} (hη : 0 ≤ η) (x : ℝ) :
    |deriv (deriv (ratWeight η)) x| ≤ 6 * η * ratWeight η x := by
  rw [(hasDerivAt_deriv_ratWeight hη x).deriv, abs_mul, abs_pow,
    abs_of_pos (ratWeight_pos hη x), pow_succ (ratWeight η x) 2, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (ratWeight_pos hη x).le
  rw [ratWeight, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity), abs_le]
  constructor <;> nlinarith [sq_nonneg x, sq_nonneg (η * x ^ 2)]

private lemma integrable_ratWeight {η : ℝ} (hη : 0 < η) : Integrable (ratWeight η) volume :=
  (integrable_inv_one_add_sq.comp_mul_left' (Real.sqrt_pos.mpr hη).ne').congr
    (ae_of_all _ fun x ↦ by simp only [ratWeight, mul_pow, Real.sq_sqrt hη.le])

private lemma integrable_deriv_ratWeight {η : ℝ} (hη : 0 < η) :
    Integrable (deriv (ratWeight η)) volume := int_of_bound (aestronglyMeasurable_deriv _ _)
  ((integrable_ratWeight hη).const_mul (Real.sqrt η)) (deriv_ratWeight_abs_le hη.le)

private lemma integrable_deriv2_ratWeight {η : ℝ} (hη : 0 < η) :
    Integrable (deriv (deriv (ratWeight η))) volume := int_of_bound (aestronglyMeasurable_deriv _ _)
  ((integrable_ratWeight hη).const_mul (6 * η)) (deriv2_ratWeight_abs_le hη.le)

private lemma integrable_ratWeight_mul {η C : ℝ} (hη : 0 < η) {f : ℝ → ℝ}
    (hfm : AEStronglyMeasurable f volume) (hfb : ∀ x, |f x| ≤ C) :
    Integrable (fun x ↦ ratWeight η x * f x) volume :=
  int_of_bound ((continuous_ratWeight hη.le).aestronglyMeasurable.mul hfm)
    ((integrable_ratWeight hη).const_mul C) fun x ↦ by
      rw [abs_mul, abs_of_pos (ratWeight_pos hη.le x), mul_comm C]
      exact mul_le_mul_of_nonneg_left (hfb x) (ratWeight_pos hη.le x).le

private def smoothAbs (ε u : ℝ) : ℝ := Real.sqrt (u ^ 2 + ε ^ 2) - ε
private lemma continuous_smoothAbs (ε : ℝ) : Continuous (smoothAbs ε) := by
  unfold smoothAbs; fun_prop
private lemma smoothAbs_nonneg {ε : ℝ} (hε : 0 ≤ ε) (u : ℝ) : 0 ≤ smoothAbs ε u := by
  simp only [smoothAbs, sub_nonneg]
  exact (Real.sqrt_sq hε).symm.trans_le (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg u]))
private lemma smoothAbs_le_abs {ε : ℝ} (hε : 0 ≤ ε) (u : ℝ) : smoothAbs ε u ≤ |u| := by
  simp only [smoothAbs, sub_le_iff_le_add]
  exact (Real.sqrt_le_sqrt (by nlinarith [sq_abs u, abs_nonneg u])).trans_eq
    (Real.sqrt_sq (by linarith [abs_nonneg u]))

private lemma hasDerivAt_smoothAbs {ε : ℝ} (hε : 0 < ε) (u : ℝ) :
    HasDerivAt (smoothAbs ε) (u / Real.sqrt (u ^ 2 + ε ^ 2)) u := by
  have hq : HasDerivAt (fun y : ℝ ↦ y ^ 2 + ε ^ 2) (2 * u) u := by
    simpa [pow_one] using ((hasDerivAt_id u).pow 2).fun_add (hasDerivAt_const u (ε ^ 2))
  exact ((hq.sqrt (by positivity : (0 : ℝ) < u ^ 2 + ε ^ 2).ne').fun_sub
    (hasDerivAt_const u ε)).congr_deriv (by ring)

private lemma hasDerivAt_smoothAbs_deriv {ε : ℝ} (hε : 0 < ε) (u : ℝ) :
    HasDerivAt (fun y ↦ y / Real.sqrt (y ^ 2 + ε ^ 2))
      (ε ^ 2 / Real.sqrt (u ^ 2 + ε ^ 2) ^ 3) u := by
  have hpos : 0 < u ^ 2 + ε ^ 2 := by positivity
  have hq : HasDerivAt (fun y : ℝ ↦ y ^ 2 + ε ^ 2) (2 * u) u := by
    simpa [pow_one] using ((hasDerivAt_id u).pow 2).fun_add (hasDerivAt_const u (ε ^ 2))
  have hr := (hq.sqrt hpos.ne').congr_deriv (by ring : 2 * u * (2 * Real.sqrt (u ^ 2 + ε ^ 2))⁻¹ =
    u / Real.sqrt (u ^ 2 + ε ^ 2))
  have hsq := Real.sq_sqrt hpos.le; have hne := (Real.sqrt_pos.mpr hpos).ne'
  refine ((hasDerivAt_id u).fun_div hr hne).congr_deriv ?_; simp only [id_eq]; field_simp
  nlinarith [hsq]

private lemma continuous_smoothAbs_deriv {ε : ℝ} (hε : 0 < ε) :
    Continuous (fun u ↦ u / Real.sqrt (u ^ 2 + ε ^ 2)) :=
  continuous_id.div (by fun_prop) fun u ↦ (Real.sqrt_pos.mpr (by positivity)).ne'

private lemma abs_smoothAbs_deriv_le_one {ε : ℝ} (hε : 0 < ε) (u : ℝ) :
    |u / Real.sqrt (u ^ 2 + ε ^ 2)| ≤ 1 := by
  have hrpos : 0 < Real.sqrt (u ^ 2 + ε ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [abs_div, abs_of_pos hrpos, div_le_one hrpos, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ε])

private lemma abs_smoothAbs_deriv_mul_le {ε : ℝ} (hε : 0 < ε) (u v : ℝ) :
    |u / Real.sqrt (u ^ 2 + ε ^ 2) * v| ≤ |v| := by
  rw [abs_mul]; exact (mul_le_mul_of_nonneg_right (abs_smoothAbs_deriv_le_one hε u)
    (abs_nonneg v)).trans_eq (one_mul _)

private lemma abs_ratWeight_smoothAbs_deriv_mul_le {ε η : ℝ} (hε : 0 < ε) (hη : 0 ≤ η)
    (x u v C : ℝ) (hv : |v| ≤ C) :
    |ratWeight η x * (u / Real.sqrt (u ^ 2 + ε ^ 2) * v)| ≤ C := by
  rw [abs_mul, abs_of_pos (ratWeight_pos hη x)]
  exact (mul_le_mul (ratWeight_le_one hη x) ((abs_smoothAbs_deriv_mul_le hε u v).trans hv)
    (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

/-- Integral Grönwall inequality for bounded measurable functions via iterated bounds. -/
private lemma gronwall_integral_of_le {T₁ M₀ K L : ℝ} (hM₀ : 0 ≤ M₀) (hK : 0 ≤ K)
    {E : ℝ → ℝ} (hE_int : ∀ t ∈ Icc 0 T₁, IntervalIntegrable E volume 0 t)
    (hE_bdd : ∀ t ∈ Icc 0 T₁, E t ≤ L)
    (hineq : ∀ t ∈ Icc 0 T₁, E t ≤ M₀ + K * ∫ s in (0 : ℝ)..t, E s)
    {t : ℝ} (ht : t ∈ Icc 0 T₁) : E t ≤ M₀ * Real.exp (K * t) := by
  have hind : ∀ n : ℕ, ∀ τ ∈ Icc 0 T₁,
      E τ ≤ M₀ * Real.exp (K * τ) + L * (K * τ) ^ n / (n ! : ℝ) := fun n ↦ by
    induction n with
    | zero => intro τ hτ; simp; linarith [hE_bdd τ hτ, show 0 ≤ M₀ * Real.exp (K * τ) by positivity]
    | succ n ih =>
      intro τ hτ
      have h1 : IntervalIntegrable (fun s ↦ M₀ * Real.exp (K * s)) volume 0 τ :=
        (by fun_prop : Continuous fun s : ℝ ↦ M₀ * Real.exp (K * s)).intervalIntegrable 0 τ
      have h2 : IntervalIntegrable (fun s ↦ L * (K * s) ^ n / (n ! : ℝ)) volume 0 τ :=
        (by fun_prop : Continuous fun s : ℝ ↦ L * (K * s) ^ n / (n ! : ℝ)).intervalIntegrable 0 τ
      have hexp : K * ∫ s in (0 : ℝ)..τ, M₀ * Real.exp (K * s) = M₀ * Real.exp (K * τ) - M₀ := by
        rw [← intervalIntegral.integral_const_mul]; simpa [mul_zero, Real.exp_zero, mul_one] using
          intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s ↦ M₀ * Real.exp (K * s))
            (f' := fun s ↦ K * (M₀ * Real.exp (K * s))) (fun s _ ↦
              (((hasDerivAt_id s).const_mul K).exp.const_mul M₀).congr_deriv (by simp; ring))
            (h1.const_mul K)
      have hrem : K * ∫ s in (0 : ℝ)..τ, L * (K * s) ^ n / (n ! : ℝ) =
          L * (K * τ) ^ (n + 1) / ((n + 1)! : ℝ) := by
        rw [show (fun s : ℝ ↦ L * (K * s) ^ n / (n ! : ℝ)) =
              fun s ↦ (L * K ^ n / (n ! : ℝ)) * s ^ n from funext fun s ↦ by rw [mul_pow]; ring,
          intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero n),
          sub_zero, Nat.factorial_succ]; push_cast
        have hne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        have hne1 : ((n : ℝ) + 1) ≠ 0 := by positivity
        rw [mul_pow, pow_succ]; field_simp; ring
      have hkm := mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on hτ.1 (hE_int τ hτ)
        (h1.add h2) fun s hs ↦ ih s ⟨hs.1, hs.2.trans hτ.2⟩) hK
      rw [intervalIntegral.integral_add h1 h2, mul_add, hexp, hrem] at hkm; linarith [hineq τ hτ]
  have hlim : Tendsto (fun n : ℕ ↦ M₀ * Real.exp (K * t) + L * ((K * t) ^ n / (n ! : ℝ)))
      atTop (𝓝 (M₀ * Real.exp (K * t) + L * 0)) := tendsto_const_nhds.add
      ((Real.summable_pow_div_factorial (K * t)).tendsto_atTop_zero.const_mul L)
  rw [mul_zero, add_zero] at hlim; exact ge_of_tendsto' hlim fun n ↦ by
    linarith [hind n t ht, show L * (K * t) ^ n / (n ! : ℝ) = L * ((K * t) ^ n / (n ! : ℝ)) by ring]

private lemma vel_eq_integral_of_isClassical {ν T₁ : ℝ} {aPos aNeg V : ℝ → ℝ → ℝ}
    (h : IsClassicalTwoChannelOn ν T₁ aPos aNeg V) {t : ℝ} (ht : t ∈ Ioo 0 T₁) (x : ℝ) :
    V t x = ∫ y in (0 : ℝ)..x, (aPos t y + aNeg t y) := by
  have hs := (isTwoChannelModel_iff ..).mp h.sol
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := V t)
    (f' := fun y ↦ aPos t y + aNeg t y) (a := 0) (b := x) (fun y _ ↦ by
      have hv := (hs.1 t ht y).2.2; rw [spaceDeriv_def] at hv; rw [← hv]
      exact (h.diff_x_vel t ht y).hasDerivAt)
    (((h.diff_x_pos t ht).continuous.add (h.diff_x_neg t ht).continuous).intervalIntegrable 0 x)
  rw [hs.2 t ht, sub_zero] at hftc; exact hftc.symm

private lemma abs_vel_le_of_integrable {aPos aNeg V : ℝ → ℝ → ℝ} {t : ℝ}
    (hV_eq : ∀ x, V t x = ∫ y in (0 : ℝ)..x, (aPos t y + aNeg t y))
    (hpos : Integrable (aPos t)) (hneg : Integrable (aNeg t)) (x : ℝ) :
    |V t x| ≤ (∫ y, |aPos t y|) + ∫ y, |aNeg t y| := by
  rw [hV_eq x]
  calc |∫ y in (0 : ℝ)..x, (aPos t y + aNeg t y)|
      ≤ ∫ y in uIoc (0 : ℝ) x, |aPos t y + aNeg t y| := by
        simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm_uIoc
          (f := fun y ↦ aPos t y + aNeg t y) (a := (0 : ℝ)) (b := x)
    _ ≤ ∫ y in uIoc (0 : ℝ) x, (|aPos t y| + |aNeg t y|) := setIntegral_mono_on
        (hpos.add hneg).abs.integrableOn (hpos.abs.add hneg.abs).integrableOn measurableSet_uIoc
        fun y _ ↦ abs_add_le (aPos t y) (aNeg t y)
    _ ≤ ∫ y, (|aPos t y| + |aNeg t y|) :=
        setIntegral_le_integral (hpos.abs.add hneg.abs) (ae_of_all _ fun _ ↦ by positivity)
    _ = (∫ y, |aPos t y|) + ∫ y, |aNeg t y| := integral_add hpos.abs hneg.abs

private lemma aestronglyMeasurable_timeDeriv_Icc {T₁ : ℝ} {g : ℝ → ℝ → ℝ}
    (hcont : ContinuousOn (Function.uncurry g) (Icc 0 T₁ ×ˢ univ))
    {t : ℝ} (ht : t ∈ Ioo 0 T₁) (hdiff : ∀ x, DifferentiableAt ℝ (fun s ↦ g s x) t) :
    AEStronglyMeasurable (timeDeriv g t) volume := by
  let δ : ℕ → ℝ := fun n ↦ (T₁ - t) / (2 * (n + 1 : ℝ))
  have hδ_pos : ∀ n, 0 < δ n := fun n ↦ div_pos (sub_pos.mpr ht.2) (by positivity)
  have hδ_tend : Tendsto δ atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr ⟨(by
      simpa [δ] using (tendsto_const_nhds (x := T₁ - t)).div_atTop (Tendsto.const_mul_atTop
        (by norm_num) (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))),
      Eventually.of_forall fun n ↦ (hδ_pos n).ne'⟩
  refine aestronglyMeasurable_of_tendsto_ae (f := fun n x ↦ (δ n)⁻¹ * (g (t + δ n) x - g t x))
    atTop (fun n ↦ (continuous_const.mul ((continuous_slice_Icc hcont
      ⟨by linarith [ht.1, hδ_pos n], by
        have : δ n ≤ (T₁ - t) / 2 := div_le_div_of_nonneg_left (sub_nonneg.mpr ht.2.le)
          (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
        linarith [ht.2]⟩).sub
      (continuous_slice_Icc hcont ⟨ht.1.le, ht.2.le⟩))).aestronglyMeasurable)
    (ae_of_all _ fun x ↦ by
      simpa only [Function.comp_def, timeDeriv_def, smul_eq_mul] using
        (hasDerivAt_iff_tendsto_slope_zero.mp (hdiff x).hasDerivAt).comp hδ_tend)

private lemma tendsto_ratWeight_smoothAbs {η M₀ : ℝ} (hη : 0 < η) {g : ℝ → ℝ}
    (hg : Continuous g) (hgb : ∀ x, |g x| ≤ 2 * M₀) :
    Tendsto (fun n : ℕ ↦ ∫ x, ratWeight η x * smoothAbs ((n : ℝ) + 1)⁻¹ (g x)) atTop
      (𝓝 (∫ x, ratWeight η x * |g x|)) := by
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  refine tendsto_integral_of_dominated_convergence (fun x ↦ (2 * M₀) * ratWeight η x)
    (fun _ ↦ ((continuous_ratWeight hη.le).mul (((Real.continuous_sqrt.comp
      ((hg.pow 2).add continuous_const)).sub continuous_const))).aestronglyMeasurable)
    ((integrable_ratWeight hη).const_mul _) (fun n ↦ ae_of_all _ fun x ↦ by
      have hε : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (ratWeight_pos hη.le x),
        abs_of_nonneg (smoothAbs_nonneg hε.le _)]
      nlinarith [(smoothAbs_le_abs hε.le _).trans (hgb x), ratWeight_pos hη.le x])
    (ae_of_all _ fun x ↦ ?_)
  have h1 := (Real.continuous_sqrt.continuousAt.tendsto.comp
    ((tendsto_const_nhds (x := g x ^ 2)).add (hinv.pow 2))).sub hinv
  exact (by simpa only [Function.comp_def, smoothAbs, zero_pow two_ne_zero, add_zero, sub_zero,
    Real.sqrt_sq_eq_abs] using h1 :
    Tendsto (fun n : ℕ ↦ smoothAbs ((n : ℝ) + 1)⁻¹ (g x)) atTop (𝓝 |g x|)).const_mul _

private lemma tendsto_ratWeight_abs {g : ℝ → ℝ} (hg : Integrable (fun x ↦ |g x|) volume) :
    Tendsto (fun n : ℕ ↦ ∫ x, ratWeight ((n : ℝ) + 1)⁻¹ x * |g x|) atTop (𝓝 (∫ x, |g x|)) := by
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  refine tendsto_integral_of_dominated_convergence (fun x ↦ |g x|)
    (fun _ ↦ (continuous_ratWeight (by positivity)).aestronglyMeasurable.mul
      hg.aestronglyMeasurable) hg (fun _ ↦ ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (ratWeight_pos (by positivity) x), abs_abs]
      exact mul_le_of_le_one_left (abs_nonneg _) (ratWeight_le_one (by positivity) x))
    (ae_of_all _ fun x ↦ ?_)
  have h1 := (tendsto_const_nhds (x := (1 : ℝ)).add (hinv.mul_const (x ^ 2))).inv₀
    (by norm_num : (1 : ℝ) + 0 * x ^ 2 ≠ 0)
  simpa only [ratWeight, zero_mul, add_zero, inv_one, one_mul] using
    (h1.mul_const |g x| : Tendsto (fun n : ℕ ↦ ratWeight ((n : ℝ) + 1)⁻¹ x * |g x|) _ _)

private lemma measurable_slice_abs_integral {T₁ t : ℝ} (ht2 : t ≤ T₁) {g : ℝ → ℝ → ℝ}
    (hg : ContinuousOn (Function.uncurry g) (Icc 0 T₁ ×ˢ univ)) :
    Measurable (fun s ↦ ∫ x, if s ∈ Ioo 0 t then |g s x| else 0) := by
  have hopen : IsOpen (Ioo 0 t ×ˢ (univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
  have hcg : ContinuousOn (fun p : ℝ × ℝ ↦ |g p.1 p.2|) (Ioo 0 t ×ˢ univ) :=
    continuous_abs.comp_continuousOn
      (hg.mono (prod_mono (fun s hs ↦ ⟨hs.1.le, hs.2.le.trans ht2⟩) Subset.rfl))
  let F : ℝ × ℝ → ℝ := fun p ↦ if p.1 ∈ Ioo 0 t then |g p.1 p.2| else 0
  have hF : Measurable F := measurable_of_isOpen fun U hU ↦ by
    have hpre := hcg.isOpen_inter_preimage hopen hU
    by_cases h0 : (0 : ℝ) ∈ U
    · convert hopen.isClosed_compl.measurableSet.union hpre.measurableSet using 1
      ext ⟨s, y⟩; by_cases hs : s ∈ Ioo 0 t
      · simp [F, mem_Ioo.mp hs]
      · simp [F, mt mem_Ioo.mpr hs, h0]
    · convert hpre.measurableSet using 1
      ext ⟨s, y⟩; by_cases hs : s ∈ Ioo 0 t
      · simp [F, mem_Ioo.mp hs]
      · simp [F, mt mem_Ioo.mpr hs, h0]
  exact hF.stronglyMeasurable.integral_prod_right'.measurable

private lemma continuousOn_ratWeight_smoothAbs {T₁ t η ε M₀ : ℝ} (hη : 0 < η) (hε : 0 ≤ ε)
    (ht2 : t ≤ T₁) {g : ℝ → ℝ → ℝ} (hg : ContinuousOn (Function.uncurry g) (Icc 0 T₁ ×ˢ univ))
    (hgb : ∀ s ∈ Icc 0 T₁, ∀ x, |g s x| ≤ 2 * M₀) :
    ContinuousOn (fun s ↦ ∫ x, ratWeight η x * smoothAbs ε (g s x)) (Icc 0 t) :=
  continuousOn_of_dominated (bound := fun x ↦ (2 * M₀) * ratWeight η x)
    (fun s hs ↦ ((continuous_ratWeight hη.le).mul ((continuous_smoothAbs ε).comp
      (continuous_slice_Icc hg ⟨hs.1, hs.2.trans ht2⟩))).aestronglyMeasurable)
    (fun s hs ↦ ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (ratWeight_pos hη.le x),
        abs_of_nonneg (smoothAbs_nonneg hε _)]
      nlinarith [(smoothAbs_le_abs hε _).trans (hgb s ⟨hs.1, hs.2.trans ht2⟩ x),
        ratWeight_pos hη.le x]) ((integrable_ratWeight hη).const_mul _)
    (ae_of_all _ fun x ↦ continuousOn_const.mul ((continuous_smoothAbs ε).comp_continuousOn
      (hg.comp (continuousOn_id.prodMk continuousOn_const) fun s hs ↦
        ⟨⟨hs.1, hs.2.trans ht2⟩, mem_univ x⟩)))

private lemma hasDerivAt_integral_ratWeight_smoothAbs {T₁ η ε M₀ Mt : ℝ} (hη : 0 < η) (hε : 0 < ε)
    {g : ℝ → ℝ → ℝ} (hg_cont : ContinuousOn (Function.uncurry g) (Icc 0 T₁ ×ˢ univ))
    (hgb : ∀ s ∈ Icc 0 T₁, ∀ x, |g s x| ≤ 2 * M₀)
    (hg_diff : ∀ s ∈ Ioo 0 T₁, ∀ x, DifferentiableAt ℝ (fun τ ↦ g τ x) s)
    (hg_dt_bdd : ∀ s ∈ Ioo 0 T₁, ∀ x, |timeDeriv g s x| ≤ Mt)
    {t : ℝ} (ht : t ∈ Ioo 0 T₁) (hdt_m : AEStronglyMeasurable (timeDeriv g t) volume) :
    let D := ∫ x, ratWeight η x * (g t x / Real.sqrt (g t x ^ 2 + ε ^ 2) * timeDeriv g t x)
    HasDerivAt (fun s ↦ ∫ x, ratWeight η x * smoothAbs ε (g s x)) D t ∧
      |D| ≤ Mt * ∫ x, ratWeight η x := by
  have hwc := continuous_ratWeight hη.le
  have hpt : ∀ s ∈ Ioo 0 T₁, ∀ x,
      |ratWeight η x * (g s x / Real.sqrt (g s x ^ 2 + ε ^ 2) * timeDeriv g s x)| ≤
        Mt * ratWeight η x := fun s hs x ↦ by
    rw [abs_mul, abs_of_pos (ratWeight_pos hη.le x), mul_comm Mt]
    exact mul_le_mul_of_nonneg_left ((abs_smoothAbs_deriv_mul_le hε (g s x) _).trans
      (hg_dt_bdd s hs x)) (ratWeight_pos hη.le x).le
  have hφ't_m : AEStronglyMeasurable
      (fun x ↦ g t x / Real.sqrt (g t x ^ 2 + ε ^ 2) * timeDeriv g t x) volume :=
    (((continuous_smoothAbs_deriv hε).comp (continuous_slice_Icc hg_cont
      (Ioo_subset_Icc_self ht))).aestronglyMeasurable).mul hdt_m
  refine ⟨(hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s x ↦ ratWeight η x * smoothAbs ε (g s x))
    (F' := fun s x ↦ ratWeight η x * (g s x / Real.sqrt (g s x ^ 2 + ε ^ 2) * timeDeriv g s x))
    (isOpen_Ioo.mem_nhds ht) (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs ↦
      (hwc.mul ((continuous_smoothAbs ε).comp (continuous_slice_Icc hg_cont
        (Ioo_subset_Icc_self hs)))).aestronglyMeasurable)
    (integrable_ratWeight_mul (C := 2 * M₀) hη ((continuous_smoothAbs ε).comp
      (continuous_slice_Icc hg_cont (Ioo_subset_Icc_self ht))).aestronglyMeasurable fun x ↦ by
        rw [abs_of_nonneg (smoothAbs_nonneg hε.le _)]
        exact (smoothAbs_le_abs hε.le _).trans (hgb t (Ioo_subset_Icc_self ht) x))
    (hwc.aestronglyMeasurable.mul hφ't_m)
    (ae_of_all _ fun x s hs ↦ by simpa only [Real.norm_eq_abs] using hpt s hs x)
    ((integrable_ratWeight hη).const_mul Mt) (ae_of_all _ fun x s hs ↦ by
      have hinner : HasDerivAt (fun τ ↦ g τ x) (timeDeriv g s x) s := by
        rw [timeDeriv_def]; exact (hg_diff s hs x).hasDerivAt
      exact ((hasDerivAt_smoothAbs hε (g s x)).comp s hinner).const_mul (ratWeight η x))).2, ?_⟩
  rw [← integral_const_mul]; refine abs_integral_le_integral_abs.trans (integral_mono
    (integrable_ratWeight_mul hη hφ't_m fun x ↦
      (abs_smoothAbs_deriv_mul_le hε (g t x) _).trans (hg_dt_bdd t ht x)).abs
    ((integrable_ratWeight hη).const_mul Mt) fun x ↦ hpt t ht x)

/-- Integration-by-parts diffusion bound for `ratWeight`: `∫ w(x) φ'(d) d'' ≤ 6 η ∫ |d|`. -/
private lemma weighted_smoothAbs_diffusion_le {ε η M₀ Mx : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (d : ℝ → ℝ) (hd_dx : Differentiable ℝ d) (hd_dxx : Differentiable ℝ (deriv d))
    (hd_int : Integrable (fun x ↦ |d x|) volume) (hd_bdd : ∀ x, |d x| ≤ 2 * M₀)
    (hdx_bdd : ∀ x, |deriv d x| ≤ Mx) (hint : Integrable (fun x ↦
      ratWeight η x * (d x / Real.sqrt (d x ^ 2 + ε ^ 2)) * deriv (deriv d) x) volume) :
    ∫ x, ratWeight η x * (d x / Real.sqrt (d x ^ 2 + ε ^ 2)) * deriv (deriv d) x ≤
      6 * η * ∫ x, |d x| := by
  let φ' := fun u ↦ u / Real.sqrt (u ^ 2 + ε ^ 2)
  let φ'' := fun u ↦ ε ^ 2 / Real.sqrt (u ^ 2 + ε ^ 2) ^ 3
  have hw' := integrable_deriv_ratWeight hη; have hw'' := integrable_deriv2_ratWeight hη
  have hdx_m : AEStronglyMeasurable (deriv d) volume := hd_dxx.continuous.aestronglyMeasurable
  have hφd_m : AEStronglyMeasurable (fun x ↦ smoothAbs ε (d x)) volume :=
    ((continuous_smoothAbs ε).comp hd_dx.continuous).aestronglyMeasurable
  have hφ'd_m : AEStronglyMeasurable (fun x ↦ φ' (d x)) volume :=
    ((continuous_smoothAbs_deriv hε).comp hd_dx.continuous).aestronglyMeasurable
  have hφd_le : ∀ x, |smoothAbs ε (d x)| ≤ 2 * M₀ := fun x ↦ by
    rw [abs_of_nonneg (smoothAbs_nonneg hε.le _)]; exact (smoothAbs_le_abs hε.le _).trans (hd_bdd x)
  have hA1 : Integrable (fun x ↦ deriv (ratWeight η) x * (φ' (d x) * deriv d x)) :=
    int_of_bound ((aestronglyMeasurable_deriv _ _).mul (hφ'd_m.mul hdx_m))
      (hw'.abs.const_mul Mx) fun x ↦ by
        rw [abs_mul]; nlinarith [(abs_smoothAbs_deriv_mul_le hε (d x) (deriv d x)).trans
          (hdx_bdd x), abs_nonneg (deriv (ratWeight η) x)]
  have hA2 : Integrable (fun x ↦ ratWeight η x * (φ'' (d x) * deriv d x ^ 2)) :=
    integrable_ratWeight_mul hη (f := fun x ↦ φ'' (d x) * deriv d x ^ 2)
      (((continuous_const.div ((by fun_prop : Continuous fun u : ℝ ↦ Real.sqrt (u ^ 2 + ε ^ 2)).pow
        3) fun u ↦ pow_ne_zero 3 (Real.sqrt_pos.mpr (by positivity)).ne').comp
        hd_dx.continuous).aestronglyMeasurable.mul (hdx_m.pow 2)) fun x ↦ by
        have hge : ε ≤ Real.sqrt (d x ^ 2 + ε ^ 2) :=
          (Real.sqrt_sq hε.le).symm.trans_le (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (d x)]))
        have hle : φ'' (d x) ≤ ε⁻¹ := (div_le_div_of_nonneg_left (sq_nonneg ε) (by positivity)
          (pow_le_pow_left₀ hε.le hge 3)).trans_eq (by field_simp)
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ φ'' (d x)), abs_pow]
        exact mul_le_mul hle (pow_le_pow_left₀ (abs_nonneg _) (hdx_bdd x) 2) (by positivity)
          (by positivity)
  have hibp1 := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun x ↦ ratWeight η x * φ' (d x))
    (u' := fun x ↦ deriv (ratWeight η) x * φ' (d x) + ratWeight η x * (φ'' (d x) * deriv d x))
    (v := deriv d) (v' := deriv (deriv d))
    (fun x _ ↦ ((hasDerivAt_ratWeight hη.le x).differentiableAt.hasDerivAt).fun_mul
      ((hasDerivAt_smoothAbs_deriv hε (d x)).comp x (hd_dx x).hasDerivAt))
    (fun x _ ↦ (hd_dxx x).hasDerivAt) hint
    ((hA1.add hA2).congr (ae_of_all _ fun _ ↦ by dsimp only [Pi.add_apply, Pi.mul_apply]; ring))
    ((integrable_ratWeight_mul hη (f := fun x ↦ φ' (d x) * deriv d x) (C := Mx)
      (hφ'd_m.mul hdx_m) fun x ↦ (abs_smoothAbs_deriv_mul_le hε (d x) _).trans (hdx_bdd x)).congr
      (ae_of_all _ fun _ ↦ by dsimp only [Pi.mul_apply]; ring))
  have hw''φ : Integrable (fun x ↦ deriv (deriv (ratWeight η)) x * smoothAbs ε (d x)) :=
    int_of_bound ((aestronglyMeasurable_deriv _ _).mul hφd_m) (hw''.abs.const_mul (2 * M₀))
      fun x ↦ by rw [abs_mul]; nlinarith [hφd_le x, abs_nonneg (deriv (deriv (ratWeight η)) x)]
  have hibp2 := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun x _ ↦ (hasDerivAt_deriv_ratWeight hη.le x).differentiableAt.hasDerivAt)
    (fun x _ ↦ (hasDerivAt_smoothAbs hε (d x)).comp x (hd_dx x).hasDerivAt) hA1 hw''φ
    (int_of_bound ((aestronglyMeasurable_deriv _ _).mul hφd_m) (hw'.abs.const_mul (2 * M₀))
      fun x ↦ by dsimp only [Pi.mul_apply, Function.comp_apply]; rw [abs_mul]
                 nlinarith [hφd_le x, abs_nonneg (deriv (ratWeight η) x)])
  have hsplit : ∫ x, (deriv (ratWeight η) x * φ' (d x) +
      ratWeight η x * (φ'' (d x) * deriv d x)) * deriv d x =
      (∫ x, deriv (ratWeight η) x * (φ' (d x) * deriv d x)) +
      ∫ x, ratWeight η x * (φ'' (d x) * deriv d x ^ 2) := by
    rw [← integral_add hA1 hA2]; congr 1; funext x; ring
  have hbd2 : ∫ x, deriv (deriv (ratWeight η)) x * smoothAbs ε (d x) ≤ 6 * η * ∫ x, |d x| := by
    rw [← integral_const_mul]; refine integral_mono hw''φ (hd_int.const_mul _) fun x ↦ ?_
    exact mul_le_mul (((le_abs_self _).trans (deriv2_ratWeight_abs_le hη.le x)).trans
      (by nlinarith [ratWeight_le_one hη.le x])) (smoothAbs_le_abs hε.le _)
      (smoothAbs_nonneg hε.le _) (by positivity)
  dsimp only [Function.comp_apply] at hibp2
  change ∫ x, deriv (ratWeight η) x * (φ' (d x) * deriv d x) = _ at hibp2
  have hnn : 0 ≤ ∫ x, ratWeight η x * (φ'' (d x) * deriv d x ^ 2) := integral_nonneg fun x ↦
    mul_nonneg (ratWeight_pos hη.le x).le (mul_nonneg (by positivity) (sq_nonneg _))
  rw [hibp1, hsplit, hibp2]; linarith

/-- One-channel weighted Kato `L^1` energy differential inequality for differences of classical
solutions (`\nu \ge 0`). -/
private lemma hasDerivAt_weighted_smoothAbs_diff_le {ν T₁ M₀ L₀ L₁ Mt ε η : ℝ}
    (hν : 0 ≤ ν) (hM₀ : 0 ≤ M₀) (hL₀ : 0 ≤ L₀) (hε : 0 < ε) (hη : 0 < η)
    {aPos₁ aNeg₁ V₁ aPos₂ aNeg₂ V₂ : ℝ → ℝ → ℝ}
    (h₁ : IsClassicalTwoChannelOn ν T₁ aPos₁ aNeg₁ V₁)
    (h₂ : IsClassicalTwoChannelOn ν T₁ aPos₂ aNeg₂ V₂)
    (hb0 : ∀ t ∈ Icc 0 T₁, ∀ x, |aPos₁ t x| ≤ M₀ ∧ |aPos₂ t x| ≤ M₀ ∧
      |aNeg₁ t x| ≤ M₀ ∧ |aNeg₂ t x| ≤ M₀)
    (hl0 : ∀ t ∈ Icc 0 T₁, (∫ x, |aPos₁ t x|) ≤ L₀ ∧ (∫ x, |aNeg₁ t x|) ≤ L₀)
    (hl1 : ∀ t ∈ Ioo 0 T₁, (∫ x, |spaceDeriv aPos₂ t x|) ≤ L₁)
    (hbt : ∀ t ∈ Ioo 0 T₁, ∀ x, |timeDeriv aPos₁ t x| + |timeDeriv aPos₂ t x| ≤ Mt)
    {t : ℝ} (ht : t ∈ Ioo 0 T₁) :
    ∃ D : ℝ, HasDerivAt (fun s ↦ ∫ x, ratWeight η x * smoothAbs ε (aPos₁ s x - aPos₂ s x)) D t ∧
      |D| ≤ (Mt * ∫ x, ratWeight η x) ∧
      D ≤ (4 * M₀ + ν * (6 * η) + 2 * Real.sqrt η * L₀) * (∫ x, |aPos₁ t x - aPos₂ t x|) +
        L₁ * ((∫ x, |aPos₁ t x - aPos₂ t x|) + ∫ x, |aNeg₁ t x - aNeg₂ t x|) := by
  let dPos := fun s x ↦ aPos₁ s x - aPos₂ s x; let dNeg := fun s x ↦ aNeg₁ s x - aNeg₂ s x
  let dV := fun s x ↦ V₁ s x - V₂ s x; let φ' := fun u ↦ u / Real.sqrt (u ^ 2 + ε ^ 2)
  obtain ⟨Mx1, hMx1⟩ := h₁.bdd_x_pos; obtain ⟨Mx2, hMx2⟩ := h₂.bdd_x_pos
  obtain ⟨Mxx1, hMxx1⟩ := h₁.bdd_xx_pos; obtain ⟨Mxx2, hMxx2⟩ := h₂.bdd_xx_pos
  have hw := integrable_ratWeight hη; have hw' := integrable_deriv_ratWeight hη
  have hwc := continuous_ratWeight hη.le; have ht_icc := Ioo_subset_Icc_self ht
  have hd_cont : ContinuousOn (Function.uncurry dPos) (Icc 0 T₁ ×ˢ univ) :=
    h₁.cont_pos.fun_sub h₂.cont_pos
  have hd_bdd_all : ∀ s ∈ Icc 0 T₁, ∀ x, |dPos s x| ≤ 2 * M₀ := fun s hs x ↦
    (abs_sub (aPos₁ s x) (aPos₂ s x)).trans (by linarith [(hb0 s hs x).1, (hb0 s hs x).2.1])
  obtain ⟨hderiv, hD_abs⟩ := hasDerivAt_integral_ratWeight_smoothAbs hη hε hd_cont hd_bdd_all
    (fun s hs x ↦ (h₁.diff_t_pos s hs x).sub (h₂.diff_t_pos s hs x))
    (fun s hs x ↦ by
      rw [timeDeriv_def, deriv_fun_sub (h₁.diff_t_pos s hs x) (h₂.diff_t_pos s hs x),
        ← timeDeriv_def aPos₁ s x, ← timeDeriv_def aPos₂ s x]
      exact (abs_sub _ _).trans (hbt s hs x))
    ht (aestronglyMeasurable_timeDeriv_Icc hd_cont ht
      fun x ↦ (h₁.diff_t_pos t ht x).sub (h₂.diff_t_pos t ht x))
  refine ⟨_, hderiv, hD_abs, ?_⟩
  have hs1 := (isTwoChannelModel_iff ..).mp h₁.sol; have hs2 := (isTwoChannelModel_iff ..).mp h₂.sol
  have hd_dx : Differentiable ℝ (dPos t) := (h₁.diff_x_pos t ht).sub (h₂.diff_x_pos t ht)
  have hdx_eq : deriv (dPos t) = fun x ↦ spaceDeriv aPos₁ t x - spaceDeriv aPos₂ t x :=
    funext fun x ↦ by simp only [dPos, spaceDeriv_def]
                      exact deriv_fun_sub (h₁.diff_x_pos t ht x) (h₂.diff_x_pos t ht x)
  have hd_dxx : Differentiable ℝ (deriv (dPos t)) := by
    rw [hdx_eq]; exact (h₁.diff_xx_pos t ht).sub (h₂.diff_xx_pos t ht)
  have hip1 := (h₁.int_pos.choose_spec t ht_icc).1; have hin1 := (h₁.int_neg.choose_spec t ht_icc).1
  have hip2 := (h₂.int_pos.choose_spec t ht_icc).1; have hin2 := (h₂.int_neg.choose_spec t ht_icc).1
  have hV₁_bdd : ∀ x, |V₁ t x| ≤ 2 * L₀ := fun x ↦ by
    have := abs_vel_le_of_integrable (vel_eq_integral_of_isClassical h₁ ht) hip1 hin1 x
    linarith [hl0 t ht_icc]
  have hdV_bdd : ∀ x, |dV t x| ≤ (∫ y, |dPos t y|) + ∫ y, |dNeg t y| := fun x ↦
    abs_vel_le_of_integrable (fun w ↦ by
      rw [show dV t w = V₁ t w - V₂ t w from rfl, vel_eq_integral_of_isClassical h₁ ht w,
        vel_eq_integral_of_isClassical h₂ ht w, ← intervalIntegral.integral_sub
        (f := fun y ↦ aPos₁ t y + aNeg₁ t y) (g := fun y ↦ aPos₂ t y + aNeg₂ t y)
        (((h₁.diff_x_pos t ht).continuous.add (h₁.diff_x_neg t ht).continuous).intervalIntegrable
          0 w) (((h₂.diff_x_pos t ht).continuous.add
          (h₂.diff_x_neg t ht).continuous).intervalIntegrable 0 w)]
      exact intervalIntegral.integral_congr fun u _ ↦ by simp only [dPos, dNeg]; ring)
      (hip1.sub hip2) (hin1.sub hin2) x
  have hd_bdd := hd_bdd_all t ht_icc
  have hdx_bdd : ∀ x, |deriv (dPos t) x| ≤ Mx1 + Mx2 := fun x ↦ by
    rw [hdx_eq]; exact (abs_sub _ _).trans (add_le_add (hMx1 t ht x) (hMx2 t ht x))
  have hdxx_bdd : ∀ x, |deriv (deriv (dPos t)) x| ≤ Mxx1 + Mxx2 := fun x ↦ by
    rw [hdx_eq, deriv_fun_sub (h₁.diff_xx_pos t ht x) (h₂.diff_xx_pos t ht x),
      ← spaceDeriv_def, ← spaceDeriv_def, ← spaceDeriv2_eq_spaceDeriv_spaceDeriv,
      ← spaceDeriv2_eq_spaceDeriv_spaceDeriv]
    exact (abs_sub _ _).trans (add_le_add (hMxx1 t ht x) (hMxx2 t ht x))
  have hpde : ∀ x, timeDeriv dPos t x = ν * deriv (deriv (dPos t)) x -
      V₁ t x * deriv (dPos t) x + (aPos₁ t x + aPos₂ t x) * dPos t x -
      dV t x * spaceDeriv aPos₂ t x := fun x ↦ by
    have hdt : timeDeriv dPos t x = timeDeriv aPos₁ t x - timeDeriv aPos₂ t x := by
      rw [timeDeriv_def, timeDeriv_def, timeDeriv_def]
      exact deriv_fun_sub (h₁.diff_t_pos t ht x) (h₂.diff_t_pos t ht x)
    have hdxx : deriv (deriv (dPos t)) x = spaceDeriv2 aPos₁ t x - spaceDeriv2 aPos₂ t x := by
      rw [hdx_eq, spaceDeriv2_eq_spaceDeriv_spaceDeriv, spaceDeriv2_eq_spaceDeriv_spaceDeriv,
        spaceDeriv_def, spaceDeriv_def]
      exact deriv_fun_sub (h₁.diff_xx_pos t ht x) (h₂.diff_xx_pos t ht x)
    have hp1 := (hs1.1 t ht x).1; have hp2 := (hs2.1 t ht x).1
    rw [hdt, hdxx, hdx_eq]; simp only [dPos, dV]; linarith
  have hdx_m : AEStronglyMeasurable (deriv (dPos t)) volume :=
    hd_dxx.continuous.aestronglyMeasurable
  have hφd_m : AEStronglyMeasurable (fun x ↦ smoothAbs ε (dPos t x)) volume :=
    ((continuous_smoothAbs ε).comp hd_dx.continuous).aestronglyMeasurable
  have hφ'd_m : AEStronglyMeasurable (fun x ↦ φ' (dPos t x)) volume :=
    ((continuous_smoothAbs_deriv hε).comp hd_dx.continuous).aestronglyMeasurable
  have hφd_le : ∀ x, |smoothAbs ε (dPos t x)| ≤ 2 * M₀ := fun x ↦ by
    rw [abs_of_nonneg (smoothAbs_nonneg hε.le _)]; exact (smoothAbs_le_abs hε.le _).trans (hd_bdd x)
  have hint_diff : Integrable (fun x ↦ ratWeight η x * φ' (dPos t x) * deriv (deriv (dPos t)) x) :=
    (integrable_ratWeight_mul hη (f := fun x ↦ φ' (dPos t x) * deriv (deriv (dPos t)) x)
      (hφ'd_m.mul (aestronglyMeasurable_deriv _ _)) fun x ↦
      (abs_smoothAbs_deriv_mul_le hε (dPos t x) _).trans (hdxx_bdd x)).congr
      (ae_of_all _ fun _ ↦ by ring)
  have hint_trans : Integrable (fun x ↦
      ratWeight η x * V₁ t x * (φ' (dPos t x) * deriv (dPos t) x)) :=
    (integrable_ratWeight_mul hη (f := fun x ↦ V₁ t x * (φ' (dPos t x) * deriv (dPos t) x))
      (C := 2 * L₀ * (Mx1 + Mx2))
      ((h₁.diff_x_vel t ht).continuous.aestronglyMeasurable.mul (hφ'd_m.mul hdx_m)) fun x ↦ by
        rw [abs_mul]; exact mul_le_mul (hV₁_bdd x)
          ((abs_smoothAbs_deriv_mul_le hε (dPos t x) _).trans (hdx_bdd x))
          (abs_nonneg _) (by positivity)).congr (ae_of_all _ fun _ ↦ by ring)
  have hint_react : Integrable (fun x ↦
      ratWeight η x * φ' (dPos t x) * ((aPos₁ t x + aPos₂ t x) * dPos t x)) :=
    (integrable_ratWeight_mul hη (f := fun x ↦ φ' (dPos t x) * ((aPos₁ t x + aPos₂ t x) * dPos t x))
      (C := (2 * M₀) * (2 * M₀)) (hφ'd_m.mul (((h₁.diff_x_pos t ht).continuous.add
      (h₂.diff_x_pos t ht).continuous).mul hd_dx.continuous).aestronglyMeasurable) fun x ↦ by
        have hb := hb0 t ht_icc x; refine (abs_smoothAbs_deriv_mul_le hε (dPos t x) _).trans ?_
        rw [abs_mul]; exact mul_le_mul ((abs_add_le _ _).trans (by linarith [hb.1, hb.2.1]))
          (hd_bdd x) (abs_nonneg _) (by positivity)).congr (ae_of_all _ fun _ ↦ by ring)
  have hint_nonloc : Integrable (fun x ↦
      ratWeight η x * φ' (dPos t x) * (dV t x * spaceDeriv aPos₂ t x)) :=
    int_of_bound ((hwc.aestronglyMeasurable.mul hφ'd_m).mul (((h₁.diff_x_vel t ht).continuous.sub
        (h₂.diff_x_vel t ht).continuous).aestronglyMeasurable.mul
        (h₂.int_x_pos.choose_spec t ht).1.aestronglyMeasurable))
      ((h₂.int_x_pos.choose_spec t ht).1.abs.const_mul ((∫ y, |dPos t y|) + ∫ y, |dNeg t y|))
      fun x ↦ by
        rw [mul_assoc]; exact abs_ratWeight_smoothAbs_deriv_mul_le hε hη.le x _ _ _
          (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hdV_bdd x) (abs_nonneg _))
  have hdPos_int_abs : Integrable (fun x ↦ |dPos t x|) volume := (hip1.sub hip2).abs
  have hterm1 := weighted_smoothAbs_diffusion_le hε hη (dPos t) hd_dx hd_dxx hdPos_int_abs hd_bdd
    hdx_bdd hint_diff
  have hterm2 : -∫ x, ratWeight η x * V₁ t x * (φ' (dPos t x) * deriv (dPos t) x) ≤
      (2 * Real.sqrt η * L₀ + 2 * M₀) * ∫ x, |dPos t x| := by
    have hB' : Integrable (fun x ↦ (deriv (ratWeight η) x * V₁ t x +
        ratWeight η x * (aPos₁ t x + aNeg₁ t x)) * smoothAbs ε (dPos t x)) volume :=
      int_of_bound ((((aestronglyMeasurable_deriv _ _).mul
          (h₁.diff_x_vel t ht).continuous.aestronglyMeasurable).add
        (hwc.aestronglyMeasurable.mul ((h₁.diff_x_pos t ht).continuous.add
          (h₁.diff_x_neg t ht).continuous).aestronglyMeasurable)).mul hφd_m)
        ((hw'.abs.const_mul (2 * L₀)).add (hw.const_mul (2 * M₀)) |>.const_mul (2 * M₀))
        fun x ↦ by
          have hb := hb0 t ht_icc x; rw [abs_mul]
          have hsum : |aPos₁ t x + aNeg₁ t x| ≤ 2 * M₀ :=
            (abs_add_le (aPos₁ t x) (aNeg₁ t x)).trans (by linarith [hb.1, hb.2.2.1])
          have h1 : |deriv (ratWeight η) x * V₁ t x + ratWeight η x * (aPos₁ t x + aNeg₁ t x)| ≤
              2 * L₀ * |deriv (ratWeight η) x| + 2 * M₀ * ratWeight η x := by
            refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [abs_mul]; nlinarith [hV₁_bdd x, abs_nonneg (deriv (ratWeight η) x)]
            · rw [abs_mul, abs_of_pos (ratWeight_pos hη.le x)]; nlinarith [ratWeight_pos hη.le x]
          have h2 := mul_le_mul h1 (hφd_le x) (abs_nonneg _)
            (by have := ratWeight_pos hη.le x; positivity)
          dsimp only [Pi.add_apply] at h2 ⊢; linarith
    have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable (fun x _ ↦ by
        have hv := (hs1.1 t ht x).2.2; rw [spaceDeriv_def] at hv
        simpa only [hv] using ((hasDerivAt_ratWeight hη.le x).differentiableAt.hasDerivAt).fun_mul
          (h₁.diff_x_vel t ht x).hasDerivAt)
      (fun x _ ↦ (hasDerivAt_smoothAbs hε (dPos t x)).comp x (hd_dx x).hasDerivAt) hint_trans hB'
      ((integrable_ratWeight_mul hη (f := fun x ↦ V₁ t x * smoothAbs ε (dPos t x))
        (C := 2 * L₀ * (2 * M₀))
        ((h₁.diff_x_vel t ht).continuous.aestronglyMeasurable.mul hφd_m) fun x ↦ by
          rw [abs_mul]; exact mul_le_mul (hV₁_bdd x) (hφd_le x) (abs_nonneg _)
            (by positivity)).congr
        (ae_of_all _ fun _ ↦ by dsimp only [Pi.mul_apply, Function.comp_apply]; ring))
    rw [hibp, neg_neg, ← integral_const_mul]
    refine integral_mono hB' (hdPos_int_abs.const_mul _) fun x ↦ ?_
    have hb := hb0 t ht_icc x
    have h1 : |deriv (ratWeight η) x| ≤ Real.sqrt η := (deriv_ratWeight_abs_le hη.le x).trans
      (by nlinarith [ratWeight_le_one hη.le x, Real.sqrt_nonneg η])
    have h2 := (le_abs_self (deriv (ratWeight η) x * V₁ t x)).trans
      ((abs_mul _ _).le.trans (mul_le_mul h1 (hV₁_bdd x) (abs_nonneg _) (by positivity)))
    have h3 : aPos₁ t x + aNeg₁ t x ≤ 2 * M₀ := (le_abs_self _).trans
      ((abs_add_le _ _).trans (by linarith [hb.1, hb.2.2.1]))
    exact mul_le_mul (by nlinarith [ratWeight_pos hη.le x, ratWeight_le_one hη.le x])
      (smoothAbs_le_abs hε.le _) (smoothAbs_nonneg hε.le _) (by positivity)
  have hterm3 : ∫ x, ratWeight η x * φ' (dPos t x) * ((aPos₁ t x + aPos₂ t x) * dPos t x) ≤
      (2 * M₀) * ∫ x, |dPos t x| := by
    rw [← integral_const_mul]
    refine integral_mono hint_react (hdPos_int_abs.const_mul _) fun x ↦ (le_abs_self _).trans ?_
    have hb := hb0 t ht_icc x; rw [mul_assoc]
    exact abs_ratWeight_smoothAbs_deriv_mul_le hε hη.le x _ _ _ (by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right
        ((abs_add_le _ _).trans (by linarith [hb.1, hb.2.1])) (abs_nonneg _))
  have hterm4 : -∫ x, ratWeight η x * φ' (dPos t x) * (dV t x * spaceDeriv aPos₂ t x) ≤
      L₁ * ((∫ x, |dPos t x|) + ∫ x, |dNeg t x|) := by
    calc -∫ x, ratWeight η x * φ' (dPos t x) * (dV t x * spaceDeriv aPos₂ t x)
        ≤ ∫ x, ((∫ y, |dPos t y|) + ∫ y, |dNeg t y|) * |spaceDeriv aPos₂ t x| :=
          (neg_le_abs _).trans (abs_integral_le_integral_abs.trans
            (integral_mono hint_nonloc.abs
              ((h₂.int_x_pos.choose_spec t ht).1.abs.const_mul _) fun x ↦ by
              rw [mul_assoc]; exact abs_ratWeight_smoothAbs_deriv_mul_le hε hη.le x _ _ _
                (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hdV_bdd x) (abs_nonneg _))))
      _ = ((∫ y, |dPos t y|) + ∫ y, |dNeg t y|) * ∫ x, |spaceDeriv aPos₂ t x| :=
          integral_const_mul _ _
      _ ≤ L₁ * ((∫ y, |dPos t y|) + ∫ y, |dNeg t y|) :=
          (mul_le_mul_of_nonneg_left (hl1 t ht) (add_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)
            (integral_nonneg fun _ ↦ abs_nonneg _))).trans_eq (mul_comm _ _)
  have hD_eq : ∫ x, ratWeight η x * (φ' (dPos t x) * timeDeriv dPos t x) =
      ν * (∫ x, ratWeight η x * φ' (dPos t x) * deriv (deriv (dPos t)) x) -
      (∫ x, ratWeight η x * V₁ t x * (φ' (dPos t x) * deriv (dPos t) x)) +
      (∫ x, ratWeight η x * φ' (dPos t x) * ((aPos₁ t x + aPos₂ t x) * dPos t x)) -
      ∫ x, ratWeight η x * φ' (dPos t x) * (dV t x * spaceDeriv aPos₂ t x) := by
    rw [show (fun x ↦ ratWeight η x * (φ' (dPos t x) * timeDeriv dPos t x)) =
      fun x ↦ ((ν * (ratWeight η x * φ' (dPos t x) * deriv (deriv (dPos t)) x) -
        ratWeight η x * V₁ t x * (φ' (dPos t x) * deriv (dPos t) x)) +
        ratWeight η x * φ' (dPos t x) * ((aPos₁ t x + aPos₂ t x) * dPos t x)) -
        ratWeight η x * φ' (dPos t x) * (dV t x * spaceDeriv aPos₂ t x) from
      funext fun x ↦ by rw [hpde x]; ring]
    erw [integral_sub (((hint_diff.const_mul ν).sub hint_trans).add hint_react) hint_nonloc,
      integral_add ((hint_diff.const_mul ν).sub hint_trans) hint_react,
      integral_sub (hint_diff.const_mul ν) hint_trans]; rw [integral_const_mul]
  have hν1 := mul_le_mul_of_nonneg_left hterm1 hν
  set Ip := ∫ x, |aPos₁ t x - aPos₂ t x|; set In := ∫ x, |aNeg₁ t x - aNeg₂ t x|
  change _ ≤ ν * (6 * η * Ip) at hν1; change _ ≤ (2 * Real.sqrt η * L₀ + 2 * M₀) * Ip at hterm2
  change _ ≤ (2 * M₀) * Ip at hterm3; change _ ≤ L₁ * (Ip + In) at hterm4
  linarith [hD_eq, hν1, hterm2, hterm3, hterm4]

/-- **Uniqueness for classical two-channel solutions**: two classical `L^1 \cap L^\infty` solutions
of the two-channel Riccati--diffusion system on `[0, T_1]` (for any `\nu \ge 0`) that share the
same initial channels coincide everywhere on `[0, T_1] \times \mathbb{R}`. -/
theorem eq_of_isTwoChannelModel_eq_initial {ν T₁ : ℝ} (hν : 0 ≤ ν) (hT₁ : 0 < T₁)
    {aPos₁ aNeg₁ V₁ aPos₂ aNeg₂ V₂ : ℝ → ℝ → ℝ}
    (h₁ : IsClassicalTwoChannelOn ν T₁ aPos₁ aNeg₁ V₁)
    (h₂ : IsClassicalTwoChannelOn ν T₁ aPos₂ aNeg₂ V₂)
    (hinit_pos : ∀ x, aPos₁ 0 x = aPos₂ 0 x) (hinit_neg : ∀ x, aNeg₁ 0 x = aNeg₂ 0 x) :
    ∀ t ∈ Icc 0 T₁, ∀ x, aPos₁ t x = aPos₂ t x ∧ aNeg₁ t x = aNeg₂ t x ∧ V₁ t x = V₂ t x := by
  obtain ⟨Mp1, hMp1⟩ := h₁.bdd_pos; obtain ⟨Mn1, hMn1⟩ := h₁.bdd_neg
  obtain ⟨Mp2, hMp2⟩ := h₂.bdd_pos; obtain ⟨Mn2, hMn2⟩ := h₂.bdd_neg
  obtain ⟨Lp1, hLp1⟩ := h₁.int_pos; obtain ⟨Ln1, hLn1⟩ := h₁.int_neg
  obtain ⟨Lp2, hLp2⟩ := h₂.int_pos; obtain ⟨Ln2, hLn2⟩ := h₂.int_neg
  obtain ⟨Lxp2, hLxp2⟩ := h₂.int_x_pos; obtain ⟨Lxn2, hLxn2⟩ := h₂.int_x_neg
  obtain ⟨Mtp1, hMtp1⟩ := h₁.bdd_t_pos; obtain ⟨Mtp2, hMtp2⟩ := h₂.bdd_t_pos
  obtain ⟨Mtn1, hMtn1⟩ := h₁.bdd_t_neg; obtain ⟨Mtn2, hMtn2⟩ := h₂.bdd_t_neg
  set M₀ := max (max Mp1 Mn1) (max Mp2 Mn2); set L₀ := max (max Lp1 Ln1) (max Lp2 Ln2)
  set L₁ := max Lxp2 Lxn2; set Mt := max (Mtp1 + Mtp2) (Mtn1 + Mtn2)
  have hM₀ : 0 ≤ M₀ := (abs_nonneg _).trans
    ((hMp1 0 (left_mem_Icc.mpr hT₁.le) 0).trans ((le_max_left _ _).trans (le_max_left _ _)))
  have hL₀ : 0 ≤ L₀ := (integral_nonneg fun _ ↦ abs_nonneg _).trans
    ((hLp1 0 (left_mem_Icc.mpr hT₁.le)).2.trans ((le_max_left _ _).trans (le_max_left _ _)))
  have hL₁ : 0 ≤ L₁ := (integral_nonneg fun _ ↦ abs_nonneg _).trans
    ((hLxp2 (T₁ / 2) ⟨half_pos hT₁, half_lt_self hT₁⟩).2.trans (le_max_left _ _))
  have hb0 : ∀ t ∈ Icc 0 T₁, ∀ x, |aPos₁ t x| ≤ M₀ ∧ |aPos₂ t x| ≤ M₀ ∧
      |aNeg₁ t x| ≤ M₀ ∧ |aNeg₂ t x| ≤ M₀ := fun t ht x ↦
    ⟨(hMp1 t ht x).trans ((le_max_left _ _).trans (le_max_left _ _)),
     (hMp2 t ht x).trans ((le_max_left _ _).trans (le_max_right _ _)),
     (hMn1 t ht x).trans ((le_max_right _ _).trans (le_max_left _ _)),
     (hMn2 t ht x).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  have hl0 : ∀ t ∈ Icc 0 T₁, (∫ x, |aPos₁ t x|) ≤ L₀ ∧ (∫ x, |aNeg₁ t x|) ≤ L₀ := fun t ht ↦
    ⟨(hLp1 t ht).2.trans ((le_max_left _ _).trans (le_max_left _ _)),
     (hLn1 t ht).2.trans ((le_max_right _ _).trans (le_max_left _ _))⟩
  let dPos := fun s x ↦ aPos₁ s x - aPos₂ s x; let dNeg := fun s x ↦ aNeg₁ s x - aNeg₂ s x
  let E := fun s ↦ (∫ x, |dPos s x|) + ∫ x, |dNeg s x|
  have hE_bdd : ∀ s ∈ Icc 0 T₁, E s ≤ 4 * L₀ := fun s hs ↦ by
    have hch : ∀ {f g : ℝ → ℝ}, Integrable f → Integrable g →
        ∫ x, |f x - g x| ≤ (∫ x, |f x|) + ∫ x, |g x| := fun {f g} hf hg ↦
      (integral_mono (hf.sub hg).abs (hf.abs.add hg.abs) fun x ↦ abs_sub (f x) (g x)).trans_eq
        (integral_add hf.abs hg.abs)
    have hp := hch (hLp1 s hs).1 (hLp2 s hs).1; have hn := hch (hLn1 s hs).1 (hLn2 s hs).1
    have h1 : ∫ x, |aPos₁ s x| ≤ L₀ :=
      (hLp1 s hs).2.trans ((le_max_left _ _).trans (le_max_left _ _))
    have h2 : ∫ x, |aPos₂ s x| ≤ L₀ :=
      (hLp2 s hs).2.trans ((le_max_left _ _).trans (le_max_right _ _))
    have h3 : ∫ x, |aNeg₁ s x| ≤ L₀ :=
      (hLn1 s hs).2.trans ((le_max_right _ _).trans (le_max_left _ _))
    have h4 : ∫ x, |aNeg₂ s x| ≤ L₀ :=
      (hLn2 s hs).2.trans ((le_max_right _ _).trans (le_max_right _ _))
    simp only [E, dPos, dNeg]; linarith
  have hE_int : ∀ t ∈ Icc 0 T₁, IntervalIntegrable E volume 0 t := fun t ht ↦ by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1]
    have hE_m : AEStronglyMeasurable E (volume.restrict (Ioo 0 t)) :=
      ((measurable_slice_abs_integral (g := dPos) ht.2 (h₁.cont_pos.fun_sub h₂.cont_pos)).add
        (measurable_slice_abs_integral (g := dNeg) ht.2
          (h₁.cont_neg.fun_sub h₂.cont_neg))).aestronglyMeasurable.restrict.congr
        (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
            dsimp only [Pi.add_apply, E]; simp only [hs, ↓reduceIte])
    exact (integrableOn_const (C := 4 * L₀) measure_Ioo_lt_top.ne).mono' hE_m (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)
        (integral_nonneg fun _ ↦ abs_nonneg _))]; exact hE_bdd s ⟨hs.1.le, hs.2.le.trans ht.2⟩)
  have hE_ineq : ∀ t ∈ Icc 0 T₁, E t ≤ (4 * M₀ + 2 * L₁) * ∫ s in (0 : ℝ)..t, E s := fun t ht ↦ by
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hη_bd : ∀ η > 0, (∫ x, ratWeight η x * |dPos t x|) + (∫ x, ratWeight η x * |dNeg t x|) ≤
        (4 * M₀ + 2 * L₁ + ν * (6 * η) + 2 * Real.sqrt η * L₀) * ∫ s in (0 : ℝ)..t, E s :=
      fun η hη ↦ by
      have hε_bd : ∀ ε > 0, (∫ x, ratWeight η x * smoothAbs ε (dPos t x)) +
            (∫ x, ratWeight η x * smoothAbs ε (dNeg t x)) ≤
            (4 * M₀ + 2 * L₁ + ν * (6 * η) + 2 * Real.sqrt η * L₀) * ∫ s in (0 : ℝ)..t, E s :=
        fun ε hε ↦ by
        let W := fun s ↦ (∫ x, ratWeight η x * smoothAbs ε (dPos s x)) +
          ∫ x, ratWeight η x * smoothAbs ε (dNeg s x)
        have hW0 : W 0 = 0 := by
          simp [W, dPos, dNeg, hinit_pos, hinit_neg, smoothAbs, Real.sqrt_sq hε.le]
        have hW_cont : ContinuousOn W (Icc 0 t) :=
          (continuousOn_ratWeight_smoothAbs (M₀ := M₀) (g := dPos) hη hε.le ht.2
            (h₁.cont_pos.fun_sub h₂.cont_pos) fun s hs x ↦ (abs_sub _ _).trans
              (by linarith [(hb0 s hs x).1, (hb0 s hs x).2.1])).add
          (continuousOn_ratWeight_smoothAbs (M₀ := M₀) (g := dNeg) hη hε.le ht.2
            (h₁.cont_neg.fun_sub h₂.cont_neg) fun s hs x ↦ (abs_sub _ _).trans
              (by linarith [(hb0 s hs x).2.2.1, (hb0 s hs x).2.2.2]))
        have hW_info : ∀ s ∈ Ioo 0 t, HasDerivAt W (deriv W s) s ∧
            |deriv W s| ≤ 2 * Mt * ∫ x, ratWeight η x ∧
            deriv W s ≤ (4 * M₀ + 2 * L₁ + ν * (6 * η) + 2 * Real.sqrt η * L₀) * E s := by
          intro s hs; have hsT : s ∈ Ioo 0 T₁ := ⟨hs.1, hs.2.trans_le ht.2⟩
          obtain ⟨Dp, hDp, hDp_a, hDp_le⟩ := hasDerivAt_weighted_smoothAbs_diff_le (L₁ := L₁)
            (Mt := Mt) hν hM₀ hL₀ hε hη h₁ h₂ hb0 hl0
            (fun τ hτ ↦ (hLxp2 τ hτ).2.trans (le_max_left _ _))
            (fun τ hτ x ↦ (add_le_add (hMtp1 τ hτ x) (hMtp2 τ hτ x)).trans (le_max_left _ _)) hsT
          obtain ⟨Dn, hDn, hDn_a, hDn_le⟩ := hasDerivAt_weighted_smoothAbs_diff_le (L₁ := L₁)
            (Mt := Mt) hν hM₀ hL₀ hε hη h₁.swap h₂.swap
            (fun τ hτ x ↦
              ⟨(hb0 τ hτ x).2.2.1, (hb0 τ hτ x).2.2.2, (hb0 τ hτ x).1, (hb0 τ hτ x).2.1⟩)
            (fun τ hτ ↦ ⟨(hl0 τ hτ).2, (hl0 τ hτ).1⟩)
            (fun τ hτ ↦ (hLxn2 τ hτ).2.trans (le_max_right _ _))
            (fun τ hτ x ↦ (add_le_add (hMtn1 τ hτ x) (hMtn2 τ hτ x)).trans (le_max_right _ _)) hsT
          have hadd := hDp.fun_add hDn; exact ⟨hadd.differentiableAt.hasDerivAt,
            by rw [hadd.deriv]; exact (abs_add_le Dp Dn).trans (by linarith),
            by rw [hadd.deriv]; simp only [E]; linarith⟩
        have hW'_int : IntervalIntegrable (deriv W) volume 0 t := by
          rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1]
          exact (integrableOn_const (C := 2 * Mt * ∫ x, ratWeight η x)
            measure_Ioo_lt_top.ne).mono' (stronglyMeasurable_deriv W).aestronglyMeasurable.restrict
            (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
                rw [Real.norm_eq_abs]; exact (hW_info s hs).2.1)
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hW_cont
          (fun s hs ↦ (hW_info s hs).1) hW'_int
        rw [hW0, sub_zero] at hftc
        have hmono : ∫ s in (0 : ℝ)..t, deriv W s ≤
            (4 * M₀ + 2 * L₁ + ν * (6 * η) + 2 * Real.sqrt η * L₀) * ∫ s in (0 : ℝ)..t, E s := by
          rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le ht.1,
            intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo,
            integral_Ioc_eq_integral_Ioo]
          exact setIntegral_mono_on
            ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mp hW'_int)
            ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mp ((hE_int t ht).const_mul _))
            measurableSet_Ioo fun s hs ↦ (hW_info s hs).2.2
        linarith
      exact le_of_tendsto'
        ((tendsto_ratWeight_smoothAbs (M₀ := M₀) hη (continuous_slice_Icc (g := dPos)
          (h₁.cont_pos.fun_sub h₂.cont_pos) ht) fun x ↦ (abs_sub _ _).trans
            (by linarith [(hb0 t ht x).1, (hb0 t ht x).2.1])).add
        (tendsto_ratWeight_smoothAbs (M₀ := M₀) hη (continuous_slice_Icc (g := dNeg)
          (h₁.cont_neg.fun_sub h₂.cont_neg) ht) fun x ↦ (abs_sub _ _).trans
            (by linarith [(hb0 t ht x).2.2.1, (hb0 t ht x).2.2.2])))
        fun n ↦ hε_bd ((n : ℝ) + 1)⁻¹ (by positivity)
    have hsq : Tendsto (fun n : ℕ ↦ Real.sqrt ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using
        Real.continuous_sqrt.continuousAt.tendsto.comp hinv
    have hrhs_lim : Tendsto (fun n : ℕ ↦ (4 * M₀ + 2 * L₁ + ν * (6 * ((n : ℝ) + 1)⁻¹) +
          2 * Real.sqrt ((n : ℝ) + 1)⁻¹ * L₀) * ∫ s in (0 : ℝ)..t, E s)
        atTop (𝓝 ((4 * M₀ + 2 * L₁) * ∫ s in (0 : ℝ)..t, E s)) := by
      simpa using (((tendsto_const_nhds (x := 4 * M₀ + 2 * L₁)).add
        ((hinv.const_mul 6).const_mul ν)).add ((hsq.const_mul 2).mul_const L₀)).mul_const
        (∫ s in (0 : ℝ)..t, E s)
    exact le_of_tendsto_of_tendsto'
      ((tendsto_ratWeight_abs ((hLp1 t ht).1.sub (hLp2 t ht).1).abs).add
        (tendsto_ratWeight_abs ((hLn1 t ht).1.sub (hLn2 t ht).1).abs))
      hrhs_lim fun n ↦ hη_bd ((n : ℝ) + 1)⁻¹ (by positivity)
  have hE_zero : ∀ t ∈ Icc 0 T₁, E t = 0 := fun t ht ↦ le_antisymm (by
      simpa using gronwall_integral_of_le (T₁ := T₁) (M₀ := 0) (K := 4 * M₀ + 2 * L₁)
        (L := 4 * L₀) le_rfl (by positivity) hE_int hE_bdd
        (fun s hs ↦ by simpa only [zero_add] using hE_ineq s hs) ht)
    (add_nonneg (integral_nonneg (μ := volume) fun _ ↦ abs_nonneg _)
      (integral_nonneg (μ := volume) fun _ ↦ abs_nonneg _))
  have ha_eq : ∀ t ∈ Icc 0 T₁, ∀ x, aPos₁ t x = aPos₂ t x ∧ aNeg₁ t x = aNeg₂ t x := fun t ht ↦ by
    have hch : ∀ {f g : ℝ → ℝ}, Continuous f → Continuous g → Integrable f → Integrable g →
        ∫ x, |f x - g x| = 0 → ∀ x, f x = g x := fun hf hg hif hig h0 x ↦ sub_eq_zero.mp
      (abs_eq_zero.mp (congrFun (Measure.eq_of_ae_eq ((integral_eq_zero_iff_of_nonneg_ae
        (ae_of_all _ fun _ ↦ abs_nonneg _) (hif.sub hig).abs).mp h0)
        (continuous_abs.comp (hf.sub hg)) continuous_const) x))
    have hEt : (∫ x, |dPos t x|) + ∫ x, |dNeg t x| = 0 := hE_zero t ht
    have := integral_nonneg (μ := volume) (f := fun x ↦ |dPos t x|) fun _ ↦ abs_nonneg _
    have := integral_nonneg (μ := volume) (f := fun x ↦ |dNeg t x|) fun _ ↦ abs_nonneg _
    exact fun x ↦ ⟨hch (continuous_slice_Icc h₁.cont_pos ht) (continuous_slice_Icc h₂.cont_pos ht)
        (hLp1 t ht).1 (hLp2 t ht).1 (by linarith) x,
      hch (continuous_slice_Icc h₁.cont_neg ht) (continuous_slice_Icc h₂.cont_neg ht)
        (hLn1 t ht).1 (hLn2 t ht).1 (by linarith) x⟩
  intro t ht x; refine ⟨(ha_eq t ht x).1, (ha_eq t ht x).2, sub_eq_zero.mp ?_⟩
  exact closed_of_Ioo hT₁ ((h₁.cont_vel.fun_sub h₂.cont_vel).comp
      (continuousOn_id.prodMk continuousOn_const) fun s hs ↦ ⟨hs, mem_univ x⟩) isClosed_singleton
    (fun s hs ↦ sub_eq_zero.mpr (by
      change V₁ s x = V₂ s x
      rw [vel_eq_integral_of_isClassical h₁ hs x, vel_eq_integral_of_isClassical h₂ hs x]
      exact intervalIntegral.integral_congr fun y _ ↦ by
        obtain ⟨hp, hn⟩ := ha_eq s (Ioo_subset_Icc_self hs) y; rw [hp, hn])) ht

private lemma spaceDeriv_reflect {f : ℝ → ℝ → ℝ} {t : ℝ} (hf : Differentiable ℝ (f t)) (x : ℝ) :
    spaceDeriv (fun s y ↦ f s (-y)) t x = -spaceDeriv f t (-x) := by
  have h1 : HasDerivAt (fun y ↦ f t (-y)) (deriv (f t) (-x) * (-1)) x :=
    (hf (-x)).hasDerivAt.comp x (hasDerivAt_neg x)
  rw [spaceDeriv_def, spaceDeriv_def, h1.deriv]; ring

private lemma spaceDeriv2_reflect {f : ℝ → ℝ → ℝ} {t : ℝ} (hf : Differentiable ℝ (f t))
    (hf' : Differentiable ℝ (spaceDeriv f t)) (x : ℝ) :
    spaceDeriv2 (fun s y ↦ f s (-y)) t x = spaceDeriv2 f t (-x) := by
  have hfun : deriv (fun y ↦ f t (-y)) = fun y ↦ -spaceDeriv f t (-y) := funext fun y ↦ by
    rw [← spaceDeriv_def (fun s z ↦ f s (-z)) t y]; exact spaceDeriv_reflect hf y
  have h1 : HasDerivAt (fun y ↦ -spaceDeriv f t (-y)) (-(deriv (spaceDeriv f t) (-x) * (-1))) x :=
    ((hf' (-x)).hasDerivAt.comp x (hasDerivAt_neg x)).neg
  rw [spaceDeriv2_def, hfun, h1.deriv, spaceDeriv2_eq_spaceDeriv_spaceDeriv, spaceDeriv_def]; ring

private lemma isClassicalTwoChannelOn_reflect {ν T₁ : ℝ} {aPos aNeg V : ℝ → ℝ → ℝ}
    (h : IsClassicalTwoChannelOn ν T₁ aPos aNeg V) :
    IsClassicalTwoChannelOn ν T₁ (fun t x ↦ aPos t (-x)) (fun t x ↦ aNeg t (-x))
      (fun t x ↦ -V t (-x)) := by
  have hs := (isTwoChannelModel_iff ..).mp h.sol
  have href : ∀ g : ℝ → ℝ, Integrable g →
      Integrable (fun x ↦ g (-x)) ∧ ∫ x, |g (-x)| = ∫ x, |g x| := fun g hg ↦
    ⟨((Measure.measurePreserving_neg volume).integrable_comp_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr hg,
      (Measure.measurePreserving_neg volume).integral_comp' (f := MeasurableEquiv.neg ℝ)
        (fun x ↦ |g x|)⟩
  have hmc : Continuous fun p : ℝ × ℝ ↦ (p.1, -p.2) := continuous_fst.prodMk continuous_snd.neg
  have hpde_r : ∀ {a : ℝ → ℝ → ℝ}, (∀ t ∈ Ioo 0 T₁, Differentiable ℝ (a t)) →
      (∀ t ∈ Ioo 0 T₁, Differentiable ℝ (spaceDeriv a t)) →
      (∀ t ∈ Ioo 0 T₁, ∀ x, timeDeriv a t x + V t x * spaceDeriv a t x =
        a t x ^ 2 + ν * spaceDeriv2 a t x) → ∀ t ∈ Ioo 0 T₁, ∀ x,
      timeDeriv (fun s y ↦ a s (-y)) t x + (-V t (-x)) * spaceDeriv (fun s y ↦ a s (-y)) t x =
        a t (-x) ^ 2 + ν * spaceDeriv2 (fun s y ↦ a s (-y)) t x := fun {a} hd hdd heq t ht x ↦ by
    have h0 := heq t ht (-x)
    rw [timeDeriv_def, ← timeDeriv_def a t (-x), spaceDeriv_reflect (hd t ht) x,
      spaceDeriv2_reflect (hd t ht) (hdd t ht) x]; linarith
  have h_dxx : ∀ {a : ℝ → ℝ → ℝ}, (∀ t ∈ Ioo 0 T₁, Differentiable ℝ (a t)) →
      (∀ t ∈ Ioo 0 T₁, Differentiable ℝ (spaceDeriv a t)) →
      ∀ t ∈ Ioo 0 T₁, Differentiable ℝ (spaceDeriv (fun s y ↦ a s (-y)) t) := fun hd hdd t ht x ↦ by
    rw [funext (spaceDeriv_reflect (hd t ht))]
    exact ((hdd t ht (-x)).comp x differentiableAt_id.neg).neg
  have h_ix : ∀ {a : ℝ → ℝ → ℝ}, (∀ t ∈ Ioo 0 T₁, Differentiable ℝ (a t)) →
      (∃ L, ∀ t ∈ Ioo 0 T₁, Integrable (spaceDeriv a t) ∧ ∫ x, |spaceDeriv a t x| ≤ L) →
      ∃ L, ∀ t ∈ Ioo 0 T₁, Integrable (spaceDeriv (fun s y ↦ a s (-y)) t) ∧
        ∫ x, |spaceDeriv (fun s y ↦ a s (-y)) t x| ≤ L := fun {a} hd ⟨L, hL⟩ ↦ ⟨L, fun t ht ↦ by
    rw [funext (spaceDeriv_reflect (hd t ht))]
    obtain ⟨hi, heq⟩ := href (spaceDeriv a t) (hL t ht).1
    exact ⟨hi.neg, by simpa only [abs_neg] using heq.le.trans (hL t ht).2⟩⟩
  exact
    { sol := (isTwoChannelModel_iff ..).mpr ⟨fun t ht x ↦
        ⟨hpde_r h.diff_x_pos h.diff_xx_pos (fun s hs' y ↦ (hs.1 s hs' y).1) t ht x,
         hpde_r h.diff_x_neg h.diff_xx_neg (fun s hs' y ↦ (hs.1 s hs' y).2.1) t ht x, by
          have hv := (hs.1 t ht (-x)).2.2
          have h1 : HasDerivAt (fun y ↦ -V t (-y)) (-(deriv (V t) (-x) * (-1))) x :=
            ((h.diff_x_vel t ht (-x)).hasDerivAt.comp x (hasDerivAt_neg x)).neg
          rw [spaceDeriv_def] at hv ⊢; rw [h1.deriv]; linarith⟩,
        fun t ht ↦ by simp [hs.2 t ht]⟩
      cont_pos := h.cont_pos.comp hmc.continuousOn fun p hp ↦ ⟨hp.1, mem_univ _⟩
      cont_neg := h.cont_neg.comp hmc.continuousOn fun p hp ↦ ⟨hp.1, mem_univ _⟩
      cont_vel := ContinuousOn.neg
        (h.cont_vel.comp hmc.continuousOn fun p hp ↦ ⟨hp.1, mem_univ _⟩)
      diff_t_pos := fun t ht x ↦ h.diff_t_pos t ht (-x)
      diff_t_neg := fun t ht x ↦ h.diff_t_neg t ht (-x)
      diff_x_pos := fun t ht x ↦ (h.diff_x_pos t ht (-x)).comp x differentiableAt_id.neg
      diff_x_neg := fun t ht x ↦ (h.diff_x_neg t ht (-x)).comp x differentiableAt_id.neg
      diff_xx_pos := h_dxx h.diff_x_pos h.diff_xx_pos
      diff_xx_neg := h_dxx h.diff_x_neg h.diff_xx_neg
      diff_x_vel := fun t ht x ↦ ((h.diff_x_vel t ht (-x)).comp x differentiableAt_id.neg).neg
      bdd_pos := let ⟨M, hM⟩ := h.bdd_pos; ⟨M, fun t ht x ↦ hM t ht (-x)⟩
      bdd_neg := let ⟨M, hM⟩ := h.bdd_neg; ⟨M, fun t ht x ↦ hM t ht (-x)⟩
      bdd_x_pos := let ⟨M, hM⟩ := h.bdd_x_pos; ⟨M, fun t ht x ↦ by
        rw [spaceDeriv_reflect (h.diff_x_pos t ht) x, abs_neg]; exact hM t ht (-x)⟩
      bdd_x_neg := let ⟨M, hM⟩ := h.bdd_x_neg; ⟨M, fun t ht x ↦ by
        rw [spaceDeriv_reflect (h.diff_x_neg t ht) x, abs_neg]; exact hM t ht (-x)⟩
      bdd_xx_pos := let ⟨M, hM⟩ := h.bdd_xx_pos; ⟨M, fun t ht x ↦ by
        rw [spaceDeriv2_reflect (h.diff_x_pos t ht) (h.diff_xx_pos t ht) x]; exact hM t ht (-x)⟩
      bdd_xx_neg := let ⟨M, hM⟩ := h.bdd_xx_neg; ⟨M, fun t ht x ↦ by
        rw [spaceDeriv2_reflect (h.diff_x_neg t ht) (h.diff_xx_neg t ht) x]; exact hM t ht (-x)⟩
      bdd_t_pos := let ⟨M, hM⟩ := h.bdd_t_pos; ⟨M, fun t ht x ↦ by
        rw [timeDeriv_def, ← timeDeriv_def aPos t (-x)]; exact hM t ht (-x)⟩
      bdd_t_neg := let ⟨M, hM⟩ := h.bdd_t_neg; ⟨M, fun t ht x ↦ by
        rw [timeDeriv_def, ← timeDeriv_def aNeg t (-x)]; exact hM t ht (-x)⟩
      int_pos := let ⟨L, hL⟩ := h.int_pos; ⟨L, fun t ht ↦
        let ⟨hi, heq⟩ := href (aPos t) (hL t ht).1; ⟨hi, heq.le.trans (hL t ht).2⟩⟩
      int_neg := let ⟨L, hL⟩ := h.int_neg; ⟨L, fun t ht ↦
        let ⟨hi, heq⟩ := href (aNeg t) (hL t ht).1; ⟨hi, heq.le.trans (hL t ht).2⟩⟩
      int_x_pos := h_ix h.diff_x_pos h.int_x_pos
      int_x_neg := h_ix h.diff_x_neg h.int_x_neg }

/-- **Parity preservation**: if the initial channels `a_+(0)` and `a_-(0)` are even, then any
classical two-channel solution on `[0, T_1]` (for `\nu \ge 0`) maintains even `a_\pm(t, \cdot)`
and odd `V(t, \cdot)` throughout `[0, T_1]`. -/
theorem even_of_isTwoChannelModel_even_initial {ν T₁ : ℝ} (hν : 0 ≤ ν) (hT₁ : 0 < T₁)
    {aPos aNeg V : ℝ → ℝ → ℝ} (h : IsClassicalTwoChannelOn ν T₁ aPos aNeg V)
    (heven_pos : ∀ x, aPos 0 (-x) = aPos 0 x) (heven_neg : ∀ x, aNeg 0 (-x) = aNeg 0 x) :
    ∀ t ∈ Icc 0 T₁, ∀ x, aPos t (-x) = aPos t x ∧ aNeg t (-x) = aNeg t x ∧ V t (-x) = -V t x := by
  have heq := eq_of_isTwoChannelModel_eq_initial hν hT₁
    (isClassicalTwoChannelOn_reflect h) h heven_pos heven_neg
  intro t ht x; obtain ⟨hp, hn, hv⟩ := heq t ht x; exact ⟨hp, hn, by linarith⟩

end UniquenessAndParity

end Papers.arxiv_2604_09949

end
