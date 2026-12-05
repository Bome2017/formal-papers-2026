module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miroslav Krstic, "The Heavy Chain PDE:
   Rapid Stabilization by Backstepping", arXiv:2609.14947 (v1),
   https://arxiv.org/abs/2609.14947. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2609_14947.AbelOperators
public import Papers.arxiv_2609_14947.KernelGains

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Explicit Abel Transmutation Equivalence and Spectral Shift

Formalizes Proposition 1 (`\label{prop:explicit}`, `\eqref{eq:expl}`--`\eqref{eq:shift}`) of
Krstic, *The Heavy Chain PDE: Rapid Stabilization by Backstepping* (`arXiv:2609.14947v1`):
pointwise and $L^2(0, 2)^2$ equivalence of `backstepTransform` and `abelBackstepRiemann` /
`abelBackstepPair` on $C^1[0, 2]$ ($u_r(0) = 0$), target recovery, Bessel eigenfunction shift,
and semigroup/inverse laws, under standard Lean axioms.
-/

public section
noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff BoundedContinuousFunction Interval

namespace Papers.arxiv_2609_14947

/-! ### Private calculus, extension, and Abel helpers -/

private theorem sin_pos_of_mem_Ioc_half_pi {θ : ℝ} (hθ : θ ∈ Ioc (0 : ℝ) (Real.pi / 2)) :
    0 < Real.sin θ := Real.sin_pos_of_mem_Ioo ⟨hθ.1, by linarith [hθ.2, Real.pi_pos]⟩

private theorem r_mul_sin_mem_Icc_02 {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 2)
    {θ : ℝ} (hθ : θ ∈ uIcc (0 : ℝ) (Real.pi / 2)) : r * Real.sin θ ∈ Icc (0 : ℝ) 2 := by
  rw [uIcc_of_le Real.pi_div_two_pos.le] at hθ
  exact ⟨mul_nonneg hr.1 (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1
    (by linarith [hθ.2, Real.pi_pos])),
    (mul_le_of_le_one_right hr.1 (Real.sin_le_one θ)).trans hr.2⟩

private theorem continuous_cosh_mul (t : ℝ) : Continuous fun y ↦ Real.cosh (t * y) :=
  Real.continuous_cosh.comp (continuous_const.mul continuous_id)

private theorem continuous_sinh_mul (t : ℝ) : Continuous fun y ↦ Real.sinh (t * y) :=
  Real.continuous_sinh.comp (continuous_const.mul continuous_id)

private def extC1 (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x < 0 then g 0 + derivWithin g (Icc 0 2) 0 * x
  else if 2 < x then g 2 + derivWithin g (Icc 0 2) 2 * (x - 2) else g x

private theorem extC1_of_mem {g : ℝ → ℝ} {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 2) : extC1 g x = g x := by
  simp only [extC1]; split_ifs <;> [linarith [hx.1]; linarith [hx.2]; rfl]

private theorem extC1_of_le_zero {g : ℝ → ℝ} {x : ℝ} (hx : x ≤ 0) :
    extC1 g x = g 0 + derivWithin g (Icc 0 2) 0 * x := by
  rcases eq_or_lt_of_le hx with rfl | h; · simp [extC1]
  · rw [extC1, ite_eq_left_iff.mpr fun hn ↦ absurd h hn]

private theorem extC1_of_two_le {g : ℝ → ℝ} {x : ℝ} (hx : 2 ≤ x) :
    extC1 g x = g 2 + derivWithin g (Icc 0 2) 2 * (x - 2) := by
  rcases eq_or_lt_of_le hx with rfl | h; · simp [extC1]
  · rw [extC1, ite_eq_right_iff.mpr fun _ ↦ by linarith,
      ite_eq_left_iff.mpr fun hn ↦ absurd h hn]

private theorem hasDerivAt_extC1 {g : ℝ → ℝ} (hg : ContDiffOn ℝ 1 g (Icc 0 2)) (x : ℝ) :
    HasDerivAt (extC1 g)
      (derivWithin g (Icc 0 2) (Set.projIcc (0 : ℝ) 2 zero_le_two x)) x := by
  have hdiff := hg.differentiableOn one_ne_zero
  let d0 := derivWithin g (Icc 0 2) 0; let d2 := derivWithin g (Icc 0 2) 2
  have hl (z : ℝ) : HasDerivAt (fun y ↦ g 0 + d0 * y) d0 z := by
    simpa using ((hasDerivAt_id z).const_mul d0).const_add (g 0)
  have hr (z : ℝ) : HasDerivAt (fun y ↦ g 2 + d2 * (y - 2)) d2 z := by
    simpa using (((hasDerivAt_id z).sub_const 2).const_mul d2).const_add (g 2)
  rcases lt_trichotomy x 0 with hx0 | rfl | hx0
  · rw [congr_arg Subtype.val (Set.projIcc_of_le_left zero_le_two hx0.le)]
    exact (hl x).congr_of_eventuallyEq
      (Filter.Eventually.mono (Iio_mem_nhds hx0) fun _ h ↦ extC1_of_le_zero h.le)
  · rw [show (Set.projIcc (0 : ℝ) 2 zero_le_two 0 : ℝ) = 0 by simp]
    have hl0 : HasDerivWithinAt (extC1 g) d0 (Iic 0) 0 :=
      (hl 0).hasDerivWithinAt.congr (fun _ h ↦ extC1_of_le_zero h) (extC1_of_le_zero le_rfl)
    have hr0 : HasDerivWithinAt (extC1 g) d0 (Icc 0 2) 0 := (hdiff 0 ⟨le_rfl, zero_le_two⟩
      ).hasDerivWithinAt.congr (fun _ h ↦ extC1_of_mem h) (extC1_of_mem ⟨le_rfl, zero_le_two⟩)
    exact (hl0.union hr0).hasDerivAt <| Filter.mem_of_superset (Iio_mem_nhds zero_lt_two)
      fun _ hy ↦ (le_or_gt _ 0).imp id fun h ↦ ⟨h.le, hy.le⟩
  · rcases lt_trichotomy x 2 with hx2 | rfl | hx2
    · rw [congr_arg Subtype.val (Set.projIcc_of_mem zero_le_two ⟨hx0.le, hx2.le⟩)]
      exact ((hdiff x ⟨hx0.le, hx2.le⟩).hasDerivWithinAt.congr (fun _ h ↦ extC1_of_mem h)
        (extC1_of_mem ⟨hx0.le, hx2.le⟩)).hasDerivAt (Icc_mem_nhds hx0 hx2)
    · rw [show (Set.projIcc (0 : ℝ) 2 zero_le_two 2 : ℝ) = 2 by simp]
      have hl2 : HasDerivWithinAt (extC1 g) d2 (Icc 0 2) 2 := (hdiff 2 ⟨zero_le_two, le_rfl⟩
        ).hasDerivWithinAt.congr (fun _ h ↦ extC1_of_mem h) (extC1_of_mem ⟨zero_le_two, le_rfl⟩)
      have hr2 : HasDerivWithinAt (extC1 g) d2 (Ici 2) 2 :=
        (hr 2).hasDerivWithinAt.congr (fun _ h ↦ extC1_of_two_le h) (extC1_of_two_le le_rfl)
      exact (hl2.union hr2).hasDerivAt <| Filter.mem_of_superset (Ioi_mem_nhds zero_lt_two)
        fun _ hy ↦ (le_or_gt _ 2).imp (fun h ↦ ⟨hy.le, h⟩) le_of_lt
    · rw [congr_arg Subtype.val (Set.projIcc_of_right_le zero_le_two hx2.le)]
      exact (hr x).congr_of_eventuallyEq
        (Filter.Eventually.mono (Ioi_mem_nhds hx2) fun _ h ↦ extC1_of_two_le h.le)

private theorem contDiff_extC1 {g : ℝ → ℝ} (hg : ContDiffOn ℝ 1 g (Icc 0 2)) :
    ContDiff ℝ 1 (extC1 g) := by
  rw [contDiff_one_iff_deriv, deriv_eq (hasDerivAt_extC1 hg)]
  exact ⟨fun x ↦ (hasDerivAt_extC1 hg x).differentiableAt,
    (hg.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_two) le_rfl).comp_continuous
      (continuous_subtype_val.comp continuous_projIcc) fun x ↦ (Set.projIcc 0 2 zero_le_two x).2⟩

private theorem abelP0_congr_on_Icc {f₁ f₂ : ℝ → ℝ} {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 2)
    (h : ∀ y ∈ Icc (0 : ℝ) 2, f₁ y = f₂ y) : abelP0 f₁ r = abelP0 f₂ r := by
  simp only [abelP0_def]; congr 1
  exact intervalIntegral.integral_congr fun θ hθ ↦ by rw [h _ (r_mul_sin_mem_Icc_02 hr hθ)]

private theorem abelP1_congr_on_Icc {f₁ f₂ : ℝ → ℝ} {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 2)
    (h : ∀ y ∈ Icc (0 : ℝ) 2, f₁ y = f₂ y) : abelP1 f₁ r = abelP1 f₂ r := by
  simp only [abelP1_def]; congr 1
  exact intervalIntegral.integral_congr fun θ hθ ↦ by rw [h _ (r_mul_sin_mem_Icc_02 hr hθ)]

private theorem abelP0Inv_congr_on_Ioo {g₁ g₂ : ℝ → ℝ} {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 2)
    (h : ∀ y ∈ Ioo (0 : ℝ) 2, g₁ y = g₂ y) : abelP0Inv g₁ r = abelP0Inv g₂ r := by
  simp only [abelP0Inv_def]; refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [Ioo_mem_nhds hr.1 hr.2] with R hR
  refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
  rw [uIcc_of_le Real.pi_div_two_pos.le] at hθ; rcases eq_or_lt_of_le hθ.1 with h0 | hpos
  · simp [← h0]
  · rw [h _ ⟨mul_pos hR.1 (sin_pos_of_mem_Ioc_half_pi ⟨hpos, hθ.2⟩),
      lt_of_le_of_lt (mul_le_of_le_one_right hR.1.le (Real.sin_le_one θ)) hR.2⟩]

private theorem abelP0_linear (a b : ℝ) {f₁ f₂ : ℝ → ℝ} (h₁ : Continuous f₁)
    (h₂ : Continuous f₂) (r : ℝ) :
    abelP0 (fun y ↦ a * f₁ y + b * f₂ y) r = a * abelP0 f₁ r + b * abelP0 f₂ r := by
  have hi (c : ℝ) {f : ℝ → ℝ} (hf : Continuous f) : IntervalIntegrable
      (fun θ ↦ c * f (r * Real.sin θ)) volume 0 (Real.pi / 2) :=
    (continuous_const.mul (hf.comp (continuous_const.mul Real.continuous_sin))).intervalIntegrable
      _ _
  simp only [abelP0_def, intervalIntegral.integral_add (hi a h₁) (hi b h₂),
    intervalIntegral.integral_const_mul]; ring

private theorem abelP1_linear (a b : ℝ) {f₁ f₂ : ℝ → ℝ} (h₁ : Continuous f₁)
    (h₂ : Continuous f₂) (r : ℝ) :
    abelP1 (fun y ↦ a * f₁ y + b * f₂ y) r = a * abelP1 f₁ r + b * abelP1 f₂ r := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp only [abelP1_def, zero_mul, intervalIntegral.integral_mul_const]; ring
  · simp only [abelP1_eq_one_div_mul_abelP0 _ hr]
    rw [show (fun y ↦ y * (a * f₁ y + b * f₂ y)) = fun y ↦ a * (y * f₁ y) + b * (y * f₂ y) from
        funext fun _ ↦ by ring,
      abelP0_linear a b (f₁ := fun y ↦ y * f₁ y) (f₂ := fun y ↦ y * f₂ y)
        (continuous_id.mul h₁) (continuous_id.mul h₂) r]; ring

private def clamp02Fun (p : C(Icc (0 : ℝ) 2, ℝ)) (y : ℝ) : ℝ :=
  p (Set.projIcc (0 : ℝ) 2 zero_le_two y)
private theorem continuous_clamp02Fun (p : C(Icc (0 : ℝ) 2, ℝ)) : Continuous (clamp02Fun p) :=
  p.continuous.comp continuous_projIcc
private theorem clamp02Fun_of_mem (p : C(Icc (0 : ℝ) 2, ℝ)) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 2) :
    clamp02Fun p y = p ⟨y, hy⟩ := by simp [clamp02Fun, Set.projIcc_of_mem zero_le_two hy]
private theorem coshContinuousMap_val (s : ℝ) (y : Icc (0 : ℝ) 2) :
    coshContinuousMap s y = Real.cosh (s * y.1) := rfl
private theorem sinhContinuousMap_val (s : ℝ) (y : Icc (0 : ℝ) 2) :
    sinhContinuousMap s y = Real.sinh (s * y.1) := rfl
private theorem continuous_comb (a b : ℝ → ℝ) (ha : Continuous a) (hb : Continuous b)
    (p q : C(Icc (0 : ℝ) 2, ℝ)) :
    Continuous fun y ↦ a y * clamp02Fun p y + b y * clamp02Fun q y :=
  (ha.mul (continuous_clamp02Fun p)).add (hb.mul (continuous_clamp02Fun q))

/-! ### Eigenfunction decomposition and hyperbolic span equivalence -/

private theorem besselI_neg_zero_one (s r : ℝ) :
    Real.besselI 0 (-s * r) = Real.besselI 0 (s * r) ∧
      Real.besselI 1 (-s * r) = -Real.besselI 1 (s * r) :=
  ⟨by simpa [neg_mul] using Real.besselI_int_neg 0 (s * r),
   by simpa [neg_mul] using Real.besselI_int_neg 1 (s * r)⟩

/-- Decomposition of $(0, I_0(s\cdot))$ into $\frac{1}{2}(\Psi_s + \Psi_{-s})$. -/
theorem riemannFromVelStrain_besselI_zero (s r : ℝ) :
    riemannFromVelStrain (fun _ ↦ 0) (fun y ↦ Real.besselI 0 (s * y)) r =
      (1 / 2 : ℝ) • (radialEigenPsi s r + radialEigenPsi (-s) r) := by
  obtain ⟨hb0, hb1⟩ := besselI_neg_zero_one s r
  simp only [riemannFromVelStrain_apply, radialEigenPsi_def, Prod.smul_mk, Prod.mk_add_mk,
    smul_eq_mul, hb0, hb1]; ext <;> ring

/-- Decomposition of $(I_1(s\cdot), 0)$ into $\frac{1}{2}(\Psi_s - \Psi_{-s})$. -/
theorem riemannFromVelStrain_besselI_one (s r : ℝ) :
    riemannFromVelStrain (fun y ↦ Real.besselI 1 (s * y)) (fun _ ↦ 0) r =
      (1 / 2 : ℝ) • (radialEigenPsi s r - radialEigenPsi (-s) r) := by
  obtain ⟨hb0, hb1⟩ := besselI_neg_zero_one s r
  simp only [riemannFromVelStrain_apply, radialEigenPsi_def, Prod.smul_mk, Prod.mk_sub_mk,
    smul_eq_mul, hb0, hb1]; ext <;> ring

private theorem continuousOn_kernels (lam : ℝ) {r : ℝ} (hr : 0 < r) :
    ContinuousOn (kernelXX lam r) (Icc 0 r) ∧ ContinuousOn (kernelXY lam r) (Icc 0 r) ∧
      ContinuousOn (kernelYX lam r) (Icc 0 r) ∧ ContinuousOn (kernelYY lam r) (Icc 0 r) := by
  have mk {K : ℝ → ℝ} {sk : ℝ → ℝ → ℝ} (hs : Continuous (Function.uncurry sk))
      (hK : ∀ yh, 0 ≤ yh → K yh = √(yh / r) / r * sk (lam * r) (yh / r)) :
      ContinuousOn K (Icc 0 r) :=
    (((Real.continuous_sqrt.comp (continuous_id.div_const r)).div_const r).mul
      (hs.comp (continuous_const.prodMk (continuous_id.div_const r)))).continuousOn.congr
      fun _ h ↦ hK _ h.1
  have hi {a b : ℝ} (ha : 0 ≤ a) : (if 0 < r ∧ 0 ≤ a then b else 0) = b :=
    ite_eq_left_iff.mpr fun hn ↦ absurd ⟨hr, ha⟩ hn
  exact ⟨mk scaledK_contDiff_one.1.continuous fun _ ↦ hi,
    mk scaledK_contDiff_one.2.1.continuous fun _ ↦ hi,
    mk scaledK_contDiff_one.2.2.1.continuous fun _ ↦ hi,
    mk scaledK_contDiff_one.2.2.2.continuous fun _ ↦ hi⟩

private theorem intervalIntegrable_backstep (lam : ℝ) {Φ : ℝ → ℝ × ℝ}
    (hΦ : ContinuousOn Φ (Icc (0 : ℝ) 2)) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 2) :
    IntervalIntegrable (fun yh ↦ kernelXX lam r yh * (Φ yh).1 + kernelXY lam r yh * (Φ yh).2)
        volume 0 r ∧
      IntervalIntegrable (fun yh ↦ kernelYX lam r yh * (Φ yh).1 + kernelYY lam r yh * (Φ yh).2)
        volume 0 r := by
  rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
  · exact ⟨IntervalIntegrable.refl, IntervalIntegrable.refl⟩
  · obtain ⟨hXX, hXY, hYX, hYY⟩ := continuousOn_kernels lam hr_pos
    have h1 := continuous_fst.comp_continuousOn (hΦ.mono (Icc_subset_Icc_right hr.2))
    have h2 := continuous_snd.comp_continuousOn (hΦ.mono (Icc_subset_Icc_right hr.2))
    exact ⟨((hXX.mul h1).add (hXY.mul h2)).intervalIntegrable_of_Icc hr.1,
      ((hYX.mul h1).add (hYY.mul h2)).intervalIntegrable_of_Icc hr.1⟩

private theorem backstepTransformPointwise_congr (lam : ℝ) {Φ₁ Φ₂ : ℝ → ℝ × ℝ}
    {r : ℝ} (hr : 0 ≤ r) (hΦ : ∀ y ∈ Icc 0 r, Φ₁ y = Φ₂ y) :
    backstepTransformPointwise lam Φ₁ r = backstepTransformPointwise lam Φ₂ r := by
  have hint (K₁ K₂ : ℝ → ℝ) : ∫ yh in (0 : ℝ)..r, K₁ yh * (Φ₁ yh).1 + K₂ yh * (Φ₁ yh).2 =
      ∫ yh in (0 : ℝ)..r, K₁ yh * (Φ₂ yh).1 + K₂ yh * (Φ₂ yh).2 :=
    intervalIntegral.integral_congr fun yh hyh ↦ by rw [uIcc_of_le hr] at hyh; rw [hΦ yh hyh]
  simp only [backstepTransformPointwise_def, hΦ r ⟨hr, le_rfl⟩, hint]

private theorem backstepTransformPointwise_linear (lam c : ℝ) {Φ₁ Φ₂ : ℝ → ℝ × ℝ}
    (h₁ : ContinuousOn Φ₁ (Icc (0 : ℝ) 2)) (h₂ : ContinuousOn Φ₂ (Icc (0 : ℝ) 2))
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 2) :
    backstepTransformPointwise lam (fun y ↦ c • Φ₁ y + Φ₂ y) r =
      c • backstepTransformPointwise lam Φ₁ r + backstepTransformPointwise lam Φ₂ r := by
  obtain ⟨hi1, hj1⟩ := intervalIntegrable_backstep lam h₁ hr
  obtain ⟨hi2, hj2⟩ := intervalIntegrable_backstep lam h₂ hr
  have hc (K₁ K₂ : ℝ → ℝ) :
      (fun yh ↦ K₁ yh * (c • Φ₁ yh + Φ₂ yh).1 + K₂ yh * (c • Φ₁ yh + Φ₂ yh).2) = fun yh ↦
        c * (K₁ yh * (Φ₁ yh).1 + K₂ yh * (Φ₁ yh).2) +
          (K₁ yh * (Φ₂ yh).1 + K₂ yh * (Φ₂ yh).2) := by funext yh; simp [smul_eq_mul]; ring
  rw [backstepTransformPointwise_def, hc _ _, hc _ _,
    intervalIntegral.integral_add (hi1.const_mul c) hi2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hj1.const_mul c) hj2, intervalIntegral.integral_const_mul]
  simp only [backstepTransformPointwise_def, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]; ext <;> ring

private theorem continuous_radialEigenPsi (s : ℝ) : Continuous (radialEigenPsi s) := by
  have hb (n : ℤ) : Continuous fun y : ℝ ↦ Real.besselI (n : ℝ) (s * y) :=
    (Real.contDiff_besselI_int n).continuous.comp (continuous_const.mul continuous_id)
  have h0 := hb 0; have h1 := hb 1; norm_num at h0 h1
  exact ((Real.continuous_sqrt.div_const 2).mul (h0.add h1)).prodMk
    ((Real.continuous_sqrt.div_const 2).mul (h1.sub h0))

private theorem continuous_riemannFromVelStrain {ur ut : ℝ → ℝ}
    (hur : Continuous ur) (hut : Continuous ut) : Continuous (riemannFromVelStrain ur ut) :=
  ((Real.continuous_sqrt.div_const 2).mul (hur.add hut)).prodMk
    ((Real.continuous_sqrt.div_const 2).mul (hur.sub hut))

private theorem integral_pair_congr_ae {r : ℝ} {u₁ u₂ v₁ v₂ : ℝ → ℝ}
    (h : ∀ᵐ θ ∂volume, θ ∈ uIoc (0 : ℝ) (Real.pi / 2) →
      u₁ (r * Real.sin θ) = u₂ (r * Real.sin θ) ∧ v₁ (r * Real.sin θ) = v₂ (r * Real.sin θ))
    (F : ℝ → ℝ → ℝ → ℝ) :
    (∫ θ in (0 : ℝ)..(Real.pi / 2), F θ (u₁ (r * Real.sin θ)) (v₁ (r * Real.sin θ))) =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), F θ (u₂ (r * Real.sin θ)) (v₂ (r * Real.sin θ)) :=
  intervalIntegral.integral_congr_ae <| h.mono fun _ hm hθ ↦ by rw [(hm hθ).1, (hm hθ).2]

private theorem abelBackstepRiemann_congr_on_Icc (lam : ℝ) {ut₁ ut₂ ur₁ ur₂ : ℝ → ℝ}
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 2) (hut : ∀ z ∈ Icc (0 : ℝ) 2, ut₁ z = ut₂ z)
    (hur : ∀ z ∈ Icc (0 : ℝ) 2, ur₁ z = ur₂ z) :
    abelBackstepRiemann lam ut₁ ur₁ r = abelBackstepRiemann lam ut₂ ur₂ r := by
  rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
  · simp [abelBackstepRiemann_def]
  · have hae : ∀ᵐ θ ∂volume, θ ∈ uIoc (0 : ℝ) (Real.pi / 2) →
        abelP0Inv ut₁ (r * Real.sin θ) = abelP0Inv ut₂ (r * Real.sin θ) ∧
        abelP1Inv ur₁ (r * Real.sin θ) = abelP1Inv ur₂ (r * Real.sin θ) := by
      filter_upwards [show ({Real.pi / 2} : Set ℝ)ᶜ ∈ ae volume from by
        rw [mem_ae_iff, compl_compl]; exact measure_singleton _] with θ hθ hmem
      rw [uIoc_of_le Real.pi_div_two_pos.le] at hmem
      have hcos := Real.cos_pos_of_mem_Ioo ⟨by linarith [hmem.1, Real.pi_pos], hmem.2.lt_of_ne hθ⟩
      have hsin_lt : Real.sin θ < 1 := lt_of_le_of_ne (Real.sin_le_one θ) fun heq ↦ by
        nlinarith [Real.sin_sq_add_cos_sq θ, heq]
      have hy : r * Real.sin θ ∈ Ioo (0 : ℝ) 2 :=
        ⟨mul_pos hr_pos (sin_pos_of_mem_Ioc_half_pi hmem), by nlinarith [hr.2, hsin_lt]⟩
      exact ⟨abelP0Inv_congr_on_Ioo hy fun _ hz ↦ hut _ (Ioo_subset_Icc_self hz),
        congr_arg _ (abelP0Inv_congr_on_Ioo hy fun z hz ↦ congrArg (z * ·)
          (hur z (Ioo_subset_Icc_self hz)))⟩
    simp only [abelBackstepRiemann_def, abelBackstepVel_def, abelBackstepStrain_def, abelP0_def,
      abelP1_def]
    rw [integral_pair_congr_ae hae fun θ u v ↦ Real.cosh (lam * (r * Real.sin θ)) * u +
        Real.sinh (lam * (r * Real.sin θ)) * v,
      integral_pair_congr_ae hae fun θ u v ↦ Real.sin θ *
        (Real.sinh (lam * (r * Real.sin θ)) * u + Real.cosh (lam * (r * Real.sin θ)) * v)]

private theorem abelBackstepRiemann_clamp (lam : ℝ) (p q : C(Icc (0 : ℝ) 2, ℝ))
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 2) :
    abelBackstepRiemann lam (abelP0 (clamp02Fun p)) (abelP1 (clamp02Fun q)) r =
      riemannFromVelStrain
        (abelP1 fun y ↦ Real.sinh (lam * y) * clamp02Fun p y +
          Real.cosh (lam * y) * clamp02Fun q y)
        (abelP0 fun y ↦ Real.cosh (lam * y) * clamp02Fun p y +
          Real.sinh (lam * y) * clamp02Fun q y) r := by
  rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
  · simp [abelBackstepRiemann_def, riemannFromVelStrain_apply]
  · have hae : ∀ᵐ θ ∂volume, θ ∈ uIoc (0 : ℝ) (Real.pi / 2) →
        abelP0Inv (abelP0 (clamp02Fun p)) (r * Real.sin θ) = clamp02Fun p (r * Real.sin θ) ∧
        abelP1Inv (abelP1 (clamp02Fun q)) (r * Real.sin θ) = clamp02Fun q (r * Real.sin θ) :=
      Filter.Eventually.of_forall fun θ hmem ↦ by
        rw [uIoc_of_le Real.pi_div_two_pos.le] at hmem
        exact ⟨abelP0Inv_abelP0_of_continuous (continuous_clamp02Fun p) _,
          abelP1Inv_abelP1_of_continuous (continuous_clamp02Fun q)
            (mul_pos hr_pos (sin_pos_of_mem_Ioc_half_pi hmem)).ne'⟩
    simp only [abelBackstepRiemann_def, riemannFromVelStrain_apply, abelBackstepVel_def,
      abelBackstepStrain_def, abelP0_def, abelP1_def]
    rw [integral_pair_congr_ae hae fun θ u v ↦ Real.cosh (lam * (r * Real.sin θ)) * u +
        Real.sinh (lam * (r * Real.sin θ)) * v,
      integral_pair_congr_ae hae fun θ u v ↦ Real.sin θ *
        (Real.sinh (lam * (r * Real.sin θ)) * u + Real.cosh (lam * (r * Real.sin θ)) * v)]

private def volterraAbelMap (lam : ℝ) (p q : C(Icc (0 : ℝ) 2, ℝ)) (r : ℝ) : ℝ × ℝ :=
  backstepTransformPointwise lam
    (riemannFromVelStrain (abelP1 (clamp02Fun q)) (abelP0 (clamp02Fun p))) r

private def directAbelMap (lam : ℝ) (p q : C(Icc (0 : ℝ) 2, ℝ)) (r : ℝ) : ℝ × ℝ :=
  abelBackstepRiemann lam (abelP0 (clamp02Fun p)) (abelP1 (clamp02Fun q)) r

private theorem volterraAbelMap_linear (lam c : ℝ) (p₁ p₂ q₁ q₂ : C(Icc (0 : ℝ) 2, ℝ))
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 2) :
    volterraAbelMap lam (c • p₁ + p₂) (c • q₁ + q₂) r =
      c • volterraAbelMap lam p₁ q₁ r + volterraAbelMap lam p₂ q₂ r := by
  have hc (p q : C(Icc (0 : ℝ) 2, ℝ)) : ContinuousOn
      (riemannFromVelStrain (abelP1 (clamp02Fun q)) (abelP0 (clamp02Fun p))) (Icc 0 2) :=
    (continuous_riemannFromVelStrain (continuous_abelP1 (continuous_clamp02Fun q))
      (continuous_abelP0 (continuous_clamp02Fun p))).continuousOn
  have hs (u₁ u₂ : C(Icc (0 : ℝ) 2, ℝ)) : clamp02Fun (c • u₁ + u₂) =
      fun z ↦ c * clamp02Fun u₁ z + 1 * clamp02Fun u₂ z :=
    funext fun z ↦ by change c * clamp02Fun u₁ z + clamp02Fun u₂ z = _; ring
  have heq : riemannFromVelStrain (abelP1 (clamp02Fun (c • q₁ + q₂)))
        (abelP0 (clamp02Fun (c • p₁ + p₂))) = fun y ↦
      c • riemannFromVelStrain (abelP1 (clamp02Fun q₁)) (abelP0 (clamp02Fun p₁)) y +
      riemannFromVelStrain (abelP1 (clamp02Fun q₂)) (abelP0 (clamp02Fun p₂)) y := by
    funext y; simp only [riemannFromVelStrain_apply]
    rw [hs, hs, abelP1_linear c 1 (continuous_clamp02Fun q₁) (continuous_clamp02Fun q₂),
      abelP0_linear c 1 (continuous_clamp02Fun p₁) (continuous_clamp02Fun p₂)]
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]; ext <;> ring
  exact (congrArg (backstepTransformPointwise lam · r) heq).trans
    (backstepTransformPointwise_linear lam c (hc p₁ q₁) (hc p₂ q₂) hr)

private theorem directAbelMap_linear (lam c : ℝ) (p₁ p₂ q₁ q₂ : C(Icc (0 : ℝ) 2, ℝ))
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 2) :
    directAbelMap lam (c • p₁ + p₂) (c • q₁ + q₂) r =
      c • directAbelMap lam p₁ q₁ r + directAbelMap lam p₂ q₂ r := by
  have hs (a b : ℝ → ℝ) :
      (fun y ↦ a y * clamp02Fun (c • p₁ + p₂) y + b y * clamp02Fun (c • q₁ + q₂) y) =
      fun y ↦ c * (a y * clamp02Fun p₁ y + b y * clamp02Fun q₁ y) +
        1 * (a y * clamp02Fun p₂ y + b y * clamp02Fun q₂ y) := funext fun y ↦ by
    change a y * (c * clamp02Fun p₁ y + clamp02Fun p₂ y) +
      b y * (c * clamp02Fun q₁ y + clamp02Fun q₂ y) = _; ring
  dsimp only [directAbelMap]; rw [abelBackstepRiemann_clamp lam _ _ hr,
    abelBackstepRiemann_clamp lam p₁ q₁ hr, abelBackstepRiemann_clamp lam p₂ q₂ hr]
  let ch := continuous_cosh_mul lam; let sh := continuous_sinh_mul lam
  simp only [riemannFromVelStrain_apply]; rw [hs _ _, hs _ _,
    abelP0_linear c 1 (continuous_comb _ _ ch sh p₁ q₁) (continuous_comb _ _ ch sh p₂ q₂) r,
    abelP1_linear c 1 (continuous_comb _ _ sh ch p₁ q₁) (continuous_comb _ _ sh ch p₂ q₂) r]
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, one_mul]; ext <;> ring

private theorem abelBackstepRiemann_hyperbolic_eq (lam s a b : ℝ) {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 2) :
    volterraAbelMap lam (a • coshContinuousMap s) (b • sinhContinuousMap s) r =
      directAbelMap lam (a • coshContinuousMap s) (b • sinhContinuousMap s) r := by
  have hp (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 2) :
      abelP0 (clamp02Fun (a • coshContinuousMap s)) y = a * Real.besselI 0 (s * y) := by
    rw [abelP0_congr_on_Icc hy (f₂ := fun z ↦ a * Real.cosh (s * z) + 0 * 0) fun _ h ↦ by
        simp [clamp02Fun_of_mem _ h, coshContinuousMap_val],
      abelP0_linear a 0 (continuous_cosh_mul s) continuous_const y, abelP0_cosh]; ring
  have hq (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 2) :
      abelP1 (clamp02Fun (b • sinhContinuousMap s)) y = b * Real.besselI 1 (s * y) := by
    rw [abelP1_congr_on_Icc hy (f₂ := fun z ↦ b * Real.sinh (s * z) + 0 * 0) fun _ h ↦ by
        simp [clamp02Fun_of_mem _ h, sinhContinuousMap_val],
      abelP1_linear b 0 (continuous_sinh_mul s) continuous_const y, abelP1_sinh]; ring
  have hΦ : ∀ y ∈ Icc 0 r, riemannFromVelStrain (abelP1 (clamp02Fun (b • sinhContinuousMap s)))
        (abelP0 (clamp02Fun (a • coshContinuousMap s))) y =
      ((a + b) / 2 : ℝ) • radialEigenPsi s y + ((a - b) / 2 : ℝ) • radialEigenPsi (-s) y := by
    intro y hy; obtain ⟨hb0, hb1⟩ := besselI_neg_zero_one s y
    have hy2 := Icc_subset_Icc_right hr.2 hy
    simp only [riemannFromVelStrain_apply, hp y hy2, hq y hy2, radialEigenPsi_def, Prod.smul_mk,
      Prod.mk_add_mk, smul_eq_mul, hb0, hb1]; ext <;> ring
  have hsm (c t : ℝ) : backstepTransformPointwise lam (fun y ↦ c • radialEigenPsi t y) r =
      c • radialEigenPsi (t + lam) r := by
    rw [← backstepTransformPointwise_radialEigenPsi lam t hr.1]
    simpa [backstepTransformPointwise_def] using backstepTransformPointwise_linear lam c
      (continuous_radialEigenPsi t).continuousOn (continuousOn_const (c := (0 : ℝ × ℝ))) hr
  have hlhs : volterraAbelMap lam (a • coshContinuousMap s) (b • sinhContinuousMap s) r =
      ((a + b) / 2 : ℝ) • radialEigenPsi (s + lam) r +
        ((a - b) / 2 : ℝ) • radialEigenPsi (-s + lam) r := by
    have hlin := backstepTransformPointwise_linear lam 1
      (Φ₁ := fun y ↦ ((a + b) / 2 : ℝ) • radialEigenPsi s y)
      (Φ₂ := fun y ↦ ((a - b) / 2 : ℝ) • radialEigenPsi (-s) y)
      ((continuous_radialEigenPsi s).const_smul ((a + b) / 2)).continuousOn
      ((continuous_radialEigenPsi (-s)).const_smul ((a - b) / 2)).continuousOn hr
    simp only [one_smul] at hlin; dsimp only [volterraAbelMap]
    rw [backstepTransformPointwise_congr lam hr.1 hΦ, hlin, hsm, hsm]
  rw [hlhs]; symm; dsimp only [directAbelMap]; rw [abelBackstepRiemann_clamp lam _ _ hr]
  simp only [riemannFromVelStrain_apply, radialEigenPsi_def]
  rw [abelP0_congr_on_Icc hr (f₂ := fun y ↦ ((a + b) / 2) * Real.cosh ((s + lam) * y) +
      ((a - b) / 2) * Real.cosh ((-s + lam) * y)) fun _ hy ↦ by
      simp only [clamp02Fun_of_mem _ hy, ContinuousMap.smul_apply, smul_eq_mul,
        coshContinuousMap_val, sinhContinuousMap_val, add_mul, neg_mul, Real.cosh_add,
        Real.cosh_neg, Real.sinh_neg]; ring,
    abelP0_linear _ _ (continuous_cosh_mul _) (continuous_cosh_mul _) r, abelP0_cosh, abelP0_cosh,
    abelP1_congr_on_Icc hr (f₂ := fun y ↦ ((a + b) / 2) * Real.sinh ((s + lam) * y) +
      ((a - b) / 2) * Real.sinh ((-s + lam) * y)) fun _ hy ↦ by
      simp only [clamp02Fun_of_mem _ hy, ContinuousMap.smul_apply, smul_eq_mul,
        coshContinuousMap_val, sinhContinuousMap_val, add_mul, neg_mul, Real.sinh_add,
        Real.cosh_neg, Real.sinh_neg]; ring,
    abelP1_linear _ _ (continuous_sinh_mul _) (continuous_sinh_mul _) r, abelP1_sinh, abelP1_sinh]
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]; ext <;> ring

private theorem eq_on_span_of_linear {gen : ℝ → C(Icc (0 : ℝ) 2, ℝ)}
    (F G : C(Icc (0 : ℝ) 2, ℝ) → ℝ × ℝ) (h0F : F 0 = (0, 0)) (h0G : G 0 = (0, 0))
    (hlinF : ∀ (c : ℝ) u v, F (c • u + v) = c • F u + F v)
    (hlinG : ∀ (c : ℝ) u v, G (c • u + v) = c • G u + G v) (hgen : ∀ s, F (gen s) = G (gen s))
    {p : C(Icc (0 : ℝ) 2, ℝ)} (hp : p ∈ Submodule.span ℝ (Set.range gen)) : F p = G p :=
  Submodule.span_induction (p := fun u _ ↦ F u = G u)
    (by rintro _ ⟨s, rfl⟩; exact hgen s) (by rw [h0F, h0G])
    (fun u v _ _ hu hv ↦ by rw [← one_smul ℝ u, hlinF 1 u v, hlinG 1 u v, hu, hv])
    (fun c u _ hu ↦ by rw [← add_zero (c • u), hlinF c u 0, hlinG c u 0, hu, h0F, h0G]) hp

/-- Pointwise agreement of `backstepTransformPointwise` and `abelBackstepRiemann` on the
hyperbolic spans `coshSpanIcc02` and `sinhSpanIcc02`. -/
theorem backstepTransformPointwise_eq_abelBackstepRiemann_of_span (lam : ℝ)
    {p q : C(Icc (0 : ℝ) 2, ℝ)} (hp : p ∈ coshSpanIcc02) (hq : q ∈ sinhSpanIcc02)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 2) :
    backstepTransformPointwise lam (riemannFromVelStrain
        (abelP1 fun y ↦ q (Set.projIcc 0 2 zero_le_two y))
        (abelP0 fun y ↦ p (Set.projIcc 0 2 zero_le_two y))) r =
      abelBackstepRiemann lam
        (abelP0 fun y ↦ p (Set.projIcc 0 2 zero_le_two y))
        (abelP1 fun y ↦ q (Set.projIcc 0 2 zero_le_two y)) r := by
  change volterraAbelMap lam p q r = directAbelMap lam p q r
  have hv0 : volterraAbelMap lam 0 0 r = (0, 0) := by
    simp [volterraAbelMap, backstepTransformPointwise_def, abelP0_def, abelP1_def, clamp02Fun,
      riemannFromVelStrain_apply]
  have hd0 : directAbelMap lam 0 0 r = (0, 0) := by
    simp [directAbelMap, abelBackstepRiemann_clamp lam 0 0 hr, abelP0_def, abelP1_def,
      clamp02Fun, riemannFromVelStrain_apply]
  have hp_eq := eq_on_span_of_linear (fun u ↦ volterraAbelMap lam u 0 r)
    (fun u ↦ directAbelMap lam u 0 r) hv0 hd0
    (fun c u v ↦ by simpa using volterraAbelMap_linear lam c u v 0 0 hr)
    (fun c u v ↦ by simpa using directAbelMap_linear lam c u v 0 0 hr)
    (fun s ↦ by simpa using abelBackstepRiemann_hyperbolic_eq lam s 1 0 hr) hp
  have hq_eq := eq_on_span_of_linear (fun v ↦ volterraAbelMap lam 0 v r)
    (fun v ↦ directAbelMap lam 0 v r) hv0 hd0
    (fun c u v ↦ by simpa using volterraAbelMap_linear lam c 0 0 u v hr)
    (fun c u v ↦ by simpa using directAbelMap_linear lam c 0 0 u v hr)
    (fun s ↦ by simpa using abelBackstepRiemann_hyperbolic_eq lam s 0 1 hr) hq
  have hL := volterraAbelMap_linear lam 1 p 0 0 q hr
  have hR := directAbelMap_linear lam 1 p 0 0 q hr
  simp only [one_smul, add_zero, zero_add] at hL hR; rw [hL, hR, hp_eq, hq_eq]

/-! ### Uniform approximation and main Abel transmutation equivalence (`prop:explicit`) -/

private theorem abs_halfPi_avg_le {g : ℝ → ℝ} {M : ℝ}
    (hg : ∀ θ ∈ Ioc (0 : ℝ) (Real.pi / 2), |g θ| ≤ M) :
    |(2 / Real.pi) * ∫ θ in (0 : ℝ)..(Real.pi / 2), g θ| ≤ M := by
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 / Real.pi), ← Real.norm_eq_abs]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ))
    (b := Real.pi / 2) (f := g) (C := M) fun θ hθ ↦ by
      rw [uIoc_of_le Real.pi_div_two_pos.le] at hθ; simpa [Real.norm_eq_abs] using hg θ hθ
  rw [sub_zero, abs_of_nonneg Real.pi_div_two_pos.le] at hle
  exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq (by field_simp [Real.pi_ne_zero])

private theorem abs_abelP_le_on_Icc {f : ℝ → ℝ} {M r : ℝ} (hr : r ∈ Icc (0 : ℝ) 2)
    (hf : ∀ y ∈ Icc (0 : ℝ) 2, |f y| ≤ M) : |abelP0 f r| ≤ M ∧ |abelP1 f r| ≤ M := by
  have hm {θ} (h : θ ∈ Ioc (0 : ℝ) (Real.pi / 2)) := hf _ (r_mul_sin_mem_Icc_02 hr <|
    (uIcc_of_le Real.pi_div_two_pos.le).symm ▸ Ioc_subset_Icc_self h)
  exact ⟨abs_halfPi_avg_le fun _ h ↦ hm h, abs_halfPi_avg_le fun θ h ↦ by
    rw [abs_mul]; exact (mul_le_mul (Real.abs_sin_le_one θ) (hm h) (abs_nonneg _)
      zero_le_one).trans_eq (one_mul _)⟩

private theorem norm_backstepTransformPointwise_le (lam : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {Φ : ℝ → ℝ × ℝ} {M r : ℝ}, 0 ≤ M →
      (∀ y ∈ Icc (0 : ℝ) 2, ‖Φ y‖ ≤ M) → r ∈ Icc (0 : ℝ) 2 →
      ‖backstepTransformPointwise lam Φ r‖ ≤ K * M := by
  obtain ⟨C, hC_pos, hC⟩ := kernel_abs_le_sqrt lam
  refine ⟨Real.exp (2 * |lam|) * (1 + 2 * C), by positivity, fun {Φ M r} hM hΦ hr ↦ ?_⟩
  have hker : ∀ yh ∈ Ioc 0 r, |kernelXX lam r yh| + |kernelXY lam r yh| +
      |kernelYX lam r yh| + |kernelYY lam r yh| ≤ C := fun yh h ↦
    (hC r yh (lt_of_lt_of_le h.1 h.2) hr.2 h.1.le h.2).trans <| by
      simpa using mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt ((div_le_one (lt_of_lt_of_le h.1 h.2)).mpr h.2)) hC_pos.le
  have hrow (a v : ℝ) (K₁ K₂ : ℝ → ℝ) (ha : |a| ≤ |lam|) (hv : |v| ≤ M)
      (hK : ∀ yh ∈ Ioc 0 r, |K₁ yh| + |K₂ yh| ≤ C) :
      ‖Real.exp (a * r) * (v - ∫ yh in (0 : ℝ)..r, K₁ yh * (Φ yh).1 + K₂ yh * (Φ yh).2)‖ ≤
        Real.exp (2 * |lam|) * (1 + 2 * C) * M := by
    set iv := ∫ yh in (0 : ℝ)..r, K₁ yh * (Φ yh).1 + K₂ yh * (Φ yh).2
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := r)
      (f := fun yh ↦ K₁ yh * (Φ yh).1 + K₂ yh * (Φ yh).2) (C := C * M) fun yh hyh ↦ by
        rw [uIoc_of_le hr.1] at hyh; have hy2 : yh ∈ Icc (0 : ℝ) 2 := ⟨hyh.1.le, hyh.2.trans hr.2⟩
        rw [Real.norm_eq_abs]; refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
        nlinarith [hK yh hyh, abs_nonneg (K₁ yh), abs_nonneg (K₂ yh),
          (Real.norm_eq_abs _ ▸ norm_fst_le (Φ yh)).trans (hΦ yh hy2),
          (Real.norm_eq_abs _ ▸ norm_snd_le (Φ yh)).trans (hΦ yh hy2)]
    rw [sub_zero, abs_of_nonneg hr.1, Real.norm_eq_abs] at hle
    have hi : |iv| ≤ 2 * C * M :=
      hle.trans ((mul_le_mul_of_nonneg_left hr.2 (mul_nonneg hC_pos.le hM)).trans_eq (by ring))
    have hexp : Real.exp (a * r) ≤ Real.exp (2 * |lam|) :=
      Real.exp_le_exp.mpr (by nlinarith [le_abs_self a, hr.1, hr.2, abs_nonneg lam])
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul hexp ((abs_sub v iv).trans (show |v| + |iv| ≤ (1 + 2 * C) * M by
      nlinarith)) (abs_nonneg _) (Real.exp_pos _).le).trans_eq (by ring)
  rw [backstepTransformPointwise_def, Prod.norm_def]
  exact max_le
    (hrow lam _ _ _ le_rfl ((Real.norm_eq_abs _ ▸ norm_fst_le _).trans (hΦ r hr)) fun yh h ↦ by
      linarith [hker yh h, abs_nonneg (kernelYX lam r yh), abs_nonneg (kernelYY lam r yh)])
    (hrow (-lam) _ _ _ (by rw [abs_neg]) ((Real.norm_eq_abs _ ▸ norm_snd_le _).trans
      (hΦ r hr)) fun yh h ↦ by
      linarith [hker yh h, abs_nonneg (kernelXX lam r yh), abs_nonneg (kernelXY lam r yh)])

private theorem norm_riemannFromVelStrain_le {ur ut : ℝ → ℝ} {r M : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 2) (hur : |ur r| ≤ M) (hut : |ut r| ≤ M) :
    ‖riemannFromVelStrain ur ut r‖ ≤ √2 * M := by
  have hc (a b : ℝ) (ha : |a| ≤ M) (hb : |b| ≤ M) : |√r / 2 * (a + b)| ≤ √2 * M := by
    rw [abs_mul, abs_of_nonneg (div_nonneg (Real.sqrt_nonneg r) zero_le_two)]
    exact (mul_le_mul (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hr.2) zero_le_two)
      ((abs_add_le _ _).trans (add_le_add ha hb)) (abs_nonneg _) (by positivity)).trans_eq
      (by ring)
  rw [Prod.norm_def, riemannFromVelStrain_apply, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_le (hc _ _ hur hut) (hc _ (-ut r) hur (by simpa [abs_neg] using hut))

private theorem continuous_abel_sides (F : C(Icc (0 : ℝ) 2, ℝ) → C(Icc (0 : ℝ) 2, ℝ) → ℝ × ℝ)
    (K : ℝ) (hlin : ∀ p₁ p₂ q₁ q₂,
      F ((-1 : ℝ) • p₁ + p₂) ((-1 : ℝ) • q₁ + q₂) = (-1 : ℝ) • F p₁ q₁ + F p₂ q₂)
    (hbnd : ∀ p q, ‖F p q‖ ≤ K * (‖p‖ + ‖q‖)) :
    (∀ q, Continuous fun p ↦ F p q) ∧ (∀ p, Continuous fun q ↦ F p q) := by
  have hcont {g : C(Icc (0 : ℝ) 2, ℝ) → ℝ × ℝ} (hg : ∀ x y, ‖g x - g y‖ ≤ K * ‖x - y‖) :
      Continuous g :=
    ((lipschitzWith_iff_dist_le_mul (K := ⟨max K 0, le_max_right K 0⟩)).mpr fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm]; exact (hg x y).trans
        (mul_le_mul_of_nonneg_right (le_max_left K 0) (norm_nonneg _))).continuous
  refine ⟨fun q ↦ hcont fun p p' ↦ ?_, fun p ↦ hcont fun q q' ↦ ?_⟩
  · have h := hlin p' p q q; simp only [neg_one_smul, neg_add_cancel, neg_add_eq_sub] at h
    rw [← h]; simpa using hbnd (p - p') 0
  · have h := hlin p p q' q; simp only [neg_one_smul, neg_add_cancel, neg_add_eq_sub] at h
    rw [← h]; simpa using hbnd 0 (q - q')

private theorem continuous_volterraAbelMap_sides (lam : ℝ) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 2) :
    (∀ q, Continuous fun p ↦ volterraAbelMap lam p q r) ∧
      (∀ p, Continuous fun q ↦ volterraAbelMap lam p q r) := by
  obtain ⟨K, hK0, hK⟩ := norm_backstepTransformPointwise_le lam
  refine continuous_abel_sides (fun p q ↦ volterraAbelMap lam p q r) (K * √2)
    (fun p₁ p₂ q₁ q₂ ↦ volterraAbelMap_linear lam (-1) p₁ p₂ q₁ q₂ hr) fun p q ↦ ?_
  exact (hK (by positivity) (fun y hy ↦ norm_riemannFromVelStrain_le hy
    ((abs_abelP_le_on_Icc hy fun _ _ ↦ ContinuousMap.norm_coe_le_norm q _).2.trans
      (le_add_of_nonneg_left (norm_nonneg p)))
    ((abs_abelP_le_on_Icc hy fun _ _ ↦ ContinuousMap.norm_coe_le_norm p _).1.trans
      (le_add_of_nonneg_right (norm_nonneg q)))) hr).trans_eq (by ring)

private theorem continuous_directAbelMap_sides (lam : ℝ) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 2) :
    (∀ q, Continuous fun p ↦ directAbelMap lam p q r) ∧
      (∀ p, Continuous fun q ↦ directAbelMap lam p q r) := by
  have hcsh (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 2) : |Real.cosh (lam * y)| ≤ Real.exp (2 * |lam|) ∧
      |Real.sinh (lam * y)| ≤ Real.exp (2 * |lam|) := by
    have hle : |lam * y| ≤ 2 * |lam| := by
      rw [abs_mul, abs_of_nonneg hy.1]; nlinarith [abs_nonneg lam, hy.2]
    have hp := Real.exp_le_exp.mpr ((le_abs_self _).trans hle)
    have hn := Real.exp_le_exp.mpr ((neg_le_abs _).trans hle)
    have hsub := abs_sub (Real.exp (lam * y)) (Real.exp (-(lam * y)))
    rw [abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)] at hsub
    rw [abs_of_pos (Real.cosh_pos _), Real.cosh_eq, Real.sinh_eq, abs_div,
      abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]; exact ⟨by linarith, by linarith⟩
  refine continuous_abel_sides (fun p q ↦ directAbelMap lam p q r) (√2 * Real.exp (2 * |lam|))
    (fun p₁ p₂ q₁ q₂ ↦ directAbelMap_linear lam (-1) p₁ p₂ q₁ q₂ hr) fun p q ↦ ?_
  dsimp only [directAbelMap]; rw [abelBackstepRiemann_clamp lam p q hr]
  have hc (a b y : ℝ) (ha : |a| ≤ Real.exp (2 * |lam|)) (hb : |b| ≤ Real.exp (2 * |lam|)) :
      |a * clamp02Fun p y + b * clamp02Fun q y| ≤ Real.exp (2 * |lam|) * (‖p‖ + ‖q‖) := by
    have hp : |clamp02Fun p y| ≤ ‖p‖ := ContinuousMap.norm_coe_le_norm p _
    have hq : |clamp02Fun q y| ≤ ‖q‖ := ContinuousMap.norm_coe_le_norm q _
    refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
    nlinarith [mul_le_mul ha hp (abs_nonneg _) (Real.exp_pos _).le,
      mul_le_mul hb hq (abs_nonneg _) (Real.exp_pos _).le]
  exact (norm_riemannFromVelStrain_le hr
    (abs_abelP_le_on_Icc hr fun y hy ↦ hc _ _ y (hcsh y hy).2 (hcsh y hy).1).2
    (abs_abelP_le_on_Icc hr fun y hy ↦ hc _ _ y (hcsh y hy).1 (hcsh y hy).2).1).trans_eq (by ring)

private theorem volterraAbelMap_eq_directAbelMap (lam : ℝ) (p : C(Icc (0 : ℝ) 2, ℝ))
    {q : C(Icc (0 : ℝ) 2, ℝ)} (hq : q ⟨0, ⟨le_rfl, zero_le_two⟩⟩ = 0)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 2) :
    volterraAbelMap lam p q r = directAbelMap lam p q r := by
  have h1 : EqOn (fun v ↦ volterraAbelMap lam p v r) (fun v ↦ directAbelMap lam p v r)
      (sinhSpanIcc02 : Set C(Icc (0 : ℝ) 2, ℝ)) := fun v hv ↦ EqOn.closure
    (fun _ hu ↦ backstepTransformPointwise_eq_abelBackstepRiemann_of_span lam hu hv hr)
    ((continuous_volterraAbelMap_sides lam hr).1 v) ((continuous_directAbelMap_sides lam hr).1 v)
    (by rw [dense_coshSpanIcc02.closure_eq]; trivial)
  exact h1.closure ((continuous_volterraAbelMap_sides lam hr).2 p)
    ((continuous_directAbelMap_sides lam hr).2 p) (by rw [closure_sinhSpanIcc02]; exact hq)

private def invP0Map {ut : ℝ → ℝ} (hut : ContDiffOn ℝ 1 ut (Icc (0 : ℝ) 2)) :
    C(Icc (0 : ℝ) 2, ℝ) :=
  ⟨fun y ↦ abelP0Inv (extC1 ut) y.1,
    (continuous_abelP0Inv (contDiff_extC1 hut)).comp continuous_subtype_val⟩

private def invP1Map {ur : ℝ → ℝ} (hur : ContDiffOn ℝ 1 ur (Icc (0 : ℝ) 2)) (hur0 : ur 0 = 0) :
    C(Icc (0 : ℝ) 2, ℝ) :=
  ⟨fun y ↦ abelP1Inv (extC1 ur) y.1, (continuous_abelP1Inv_of_eq_zero (contDiff_extC1 hur)
    (by rw [extC1_of_mem ⟨le_rfl, zero_le_two⟩, hur0])).comp continuous_subtype_val⟩

private theorem abelP0_invP0Map_eq {ut : ℝ → ℝ} (hut : ContDiffOn ℝ 1 ut (Icc (0 : ℝ) 2))
    {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 2) : abelP0 (clamp02Fun (invP0Map hut)) y = ut y := by
  rw [abelP0_congr_on_Icc hy (f₂ := abelP0Inv (extC1 ut)) fun _ h ↦ clamp02Fun_of_mem _ h,
    abelP0_abelP0Inv (contDiff_extC1 hut) y, extC1_of_mem hy]

private theorem abelP1_invP1Map_eq {ur : ℝ → ℝ} (hur : ContDiffOn ℝ 1 ur (Icc (0 : ℝ) 2))
    (hur0 : ur 0 = 0) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 2) :
    abelP1 (clamp02Fun (invP1Map hur hur0)) y = ur y := by
  rw [abelP1_congr_on_Icc hy (f₂ := abelP1Inv (extC1 ur)) fun _ h ↦ clamp02Fun_of_mem _ h,
    abelP1_abelP1Inv (contDiff_extC1 hur) (by rw [extC1_of_mem ⟨le_rfl, zero_le_two⟩, hur0]) y,
    extC1_of_mem hy]

/-- Pointwise equivalence of `backstepTransformPointwise` and `abelBackstepRiemann`
(\eqref{eq:expl}--\eqref{eq:VWtoab}, `prop:explicit`) on $C^1[0, 2]$ with $u_r(0) = 0$. -/
theorem backstepTransformPointwise_eq_abelBackstepRiemann (lam : ℝ) {ut ur : ℝ → ℝ}
    (hut : ContDiffOn ℝ 1 ut (Icc (0 : ℝ) 2)) (hur : ContDiffOn ℝ 1 ur (Icc (0 : ℝ) 2))
    (hur0 : ur 0 = 0) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 2) :
    backstepTransformPointwise lam (riemannFromVelStrain ur ut) r =
      abelBackstepRiemann lam ut ur r := by
  let p₀ := invP0Map hut; let q₀ := invP1Map hur hur0
  have hq0 : q₀ ⟨0, ⟨le_rfl, zero_le_two⟩⟩ = 0 := by simp [q₀, invP1Map, abelP1Inv_def]
  have h := volterraAbelMap_eq_directAbelMap lam p₀ hq0 hr
  dsimp only [volterraAbelMap, directAbelMap] at h
  rwa [backstepTransformPointwise_congr lam hr.1 (Φ₂ := riemannFromVelStrain ur ut)
      fun _ hy ↦ by rw [riemannFromVelStrain_apply, riemannFromVelStrain_apply,
        abelP0_invP0Map_eq hut (Icc_subset_Icc_right hr.2 hy),
        abelP1_invP1Map_eq hur hur0 (Icc_subset_Icc_right hr.2 hy)],
    abelBackstepRiemann_congr_on_Icc lam hr (fun _ h ↦ abelP0_invP0Map_eq hut h)
      (fun _ h ↦ abelP1_invP1Map_eq hur hur0 h)] at h

/-- Equivalence of `backstepTransformPointwise` and `abelBackstepPair` (`prop:explicit`). -/
theorem backstepTransformPointwise_eq_abelBackstepPair (lam : ℝ) {ut ur : ℝ → ℝ}
    (hut : ContDiffOn ℝ 1 ut (Icc (0 : ℝ) 2)) (hur : ContDiffOn ℝ 1 ur (Icc (0 : ℝ) 2))
    (hur0 : ur 0 = 0) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 2) :
    backstepTransformPointwise lam (riemannFromVelStrain ur ut) r =
      abelBackstepPair lam (riemannFromVelStrain ur ut) r :=
  (backstepTransformPointwise_eq_abelBackstepRiemann lam hut hur hur0 hr).trans
    (abelBackstepPair_riemannFromVelStrain lam ut ur hr.1).symm

/-! ### Target recovery, $L^2(0, 2)^2$ equivalence, and `prop:explicit` -/

/-- Transformed velocity recovery $\gamma = (\alpha - \beta)/\sqrt{r}$ on $(0, 2]$. -/
theorem targetVel_eq_abelBackstepVel (lam : ℝ) {ut ur : ℝ → ℝ}
    (hut : ContDiffOn ℝ 1 ut (Icc (0 : ℝ) 2)) (hur : ContDiffOn ℝ 1 ur (Icc (0 : ℝ) 2))
    (hur0 : ur 0 = 0) {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 2) :
    ((backstepTransformPointwise lam (riemannFromVelStrain ur ut) r).1 -
      (backstepTransformPointwise lam (riemannFromVelStrain ur ut) r).2) / √r =
      abelBackstepVel lam ut ur r := by
  rw [backstepTransformPointwise_eq_abelBackstepRiemann lam hut hur hur0 (Ioc_subset_Icc_self hr),
    abelBackstepRiemann_def]; dsimp only; field_simp [(Real.sqrt_pos.mpr hr.1).ne']; ring

/-- Transformed strain recovery $\delta = (\alpha + \beta)/\sqrt{r}$ on $(0, 2]$. -/
theorem targetStrain_eq_abelBackstepStrain (lam : ℝ) {ut ur : ℝ → ℝ}
    (hut : ContDiffOn ℝ 1 ut (Icc (0 : ℝ) 2)) (hur : ContDiffOn ℝ 1 ur (Icc (0 : ℝ) 2))
    (hur0 : ur 0 = 0) {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 2) :
    ((backstepTransformPointwise lam (riemannFromVelStrain ur ut) r).1 +
      (backstepTransformPointwise lam (riemannFromVelStrain ur ut) r).2) / √r =
      abelBackstepStrain lam ut ur r := by
  rw [backstepTransformPointwise_eq_abelBackstepRiemann lam hut hur hur0 (Ioc_subset_Icc_self hr),
    abelBackstepRiemann_def]; dsimp only; field_simp [(Real.sqrt_pos.mpr hr.1).ne']; ring

private def clamp02Bcf (f : ℝ → ℝ) (hf : ContinuousOn f (Icc (0 : ℝ) 2)) : ℝ →ᵇ ℝ where
  toFun x := f (Set.projIcc (0 : ℝ) 2 zero_le_two x)
  continuous_toFun := hf.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
    fun x ↦ (Set.projIcc 0 2 zero_le_two x).2
  map_bounded' := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
    exact ⟨M + M, fun x y ↦ (dist_le_norm_add_norm _ _).trans (add_le_add
      (hM _ (Set.projIcc 0 2 zero_le_two x).2) (hM _ (Set.projIcc 0 2 zero_le_two y).2))⟩

private theorem clamp02Bcf_ae_eq (f : ℝ → ℝ) (hf : ContinuousOn f (Icc (0 : ℝ) 2)) :
    (BoundedContinuousFunction.toLp 2 μ02 ℝ (clamp02Bcf f hf) : ℝ → ℝ) =ᵐ[μ02] f := by
  filter_upwards [BoundedContinuousFunction.coeFn_toLp (p := 2) (μ := μ02) (𝕜 := ℝ)
    (clamp02Bcf f hf), ae_restrict_mem measurableSet_Ioo] with x hcoe hx
  rw [hcoe]; dsimp only [clamp02Bcf, BoundedContinuousFunction.coe_mk]
  rw [Set.projIcc_of_mem zero_le_two (Ioo_subset_Icc_self hx)]

private def pairToLp (f : ℝ → ℝ × ℝ) (hf : ContinuousOn f (Icc (0 : ℝ) 2)) : L2RiemannPair :=
  WithLp.toLp 2 (BoundedContinuousFunction.toLp 2 μ02 ℝ
      (clamp02Bcf (fun r ↦ (f r).1) (continuous_fst.comp_continuousOn hf)),
    BoundedContinuousFunction.toLp 2 μ02 ℝ
      (clamp02Bcf (fun r ↦ (f r).2) (continuous_snd.comp_continuousOn hf)))

private theorem continuousOn_riemannFromVelStrain {ur ut : ℝ → ℝ}
    (hur : ContinuousOn ur (Icc (0 : ℝ) 2)) (hut : ContinuousOn ut (Icc (0 : ℝ) 2)) :
    ContinuousOn (riemannFromVelStrain ur ut) (Icc (0 : ℝ) 2) :=
  ((Real.continuous_sqrt.continuousOn.div_const 2).mul (hur.add hut)).prodMk
    ((Real.continuous_sqrt.continuousOn.div_const 2).mul (hur.sub hut))

/-- Embedding of `riemannFromVelStrain ur ut` into `L2RiemannPair` on $[0, 2]$. -/
def riemannFromVelStrainLp (ur ut : ℝ → ℝ) (hur : ContinuousOn ur (Icc (0 : ℝ) 2))
    (hut : ContinuousOn ut (Icc (0 : ℝ) 2)) : L2RiemannPair :=
  pairToLp (riemannFromVelStrain ur ut) (continuousOn_riemannFromVelStrain hur hut)

/-- Almost-everywhere first component of `riemannFromVelStrainLp`. -/
theorem riemannFromVelStrainLp_fst_ae (ur ut : ℝ → ℝ) (hur : ContinuousOn ur (Icc (0 : ℝ) 2))
    (hut : ContinuousOn ut (Icc (0 : ℝ) 2)) :
    ((riemannFromVelStrainLp ur ut hur hut).fst : ℝ → ℝ) =ᵐ[μ02]
      fun r ↦ (riemannFromVelStrain ur ut r).1 := clamp02Bcf_ae_eq _ _

/-- Almost-everywhere second component of `riemannFromVelStrainLp`. -/
theorem riemannFromVelStrainLp_snd_ae (ur ut : ℝ → ℝ) (hur : ContinuousOn ur (Icc (0 : ℝ) 2))
    (hut : ContinuousOn ut (Icc (0 : ℝ) 2)) :
    ((riemannFromVelStrainLp ur ut hur hut).snd : ℝ → ℝ) =ᵐ[μ02]
      fun r ↦ (riemannFromVelStrain ur ut r).2 := clamp02Bcf_ae_eq _ _

/-- Continuity of `abelBackstepRiemann lam ut ur` on $[0, 2]$ ($u_t, u_r \in C^1$, $u_r(0)=0$). -/
theorem continuousOn_abelBackstepRiemann (lam : ℝ) {ut ur : ℝ → ℝ}
    (hut : ContDiffOn ℝ 1 ut (Icc (0 : ℝ) 2)) (hur : ContDiffOn ℝ 1 ur (Icc (0 : ℝ) 2))
    (hur0 : ur 0 = 0) : ContinuousOn (abelBackstepRiemann lam ut ur) (Icc (0 : ℝ) 2) := by
  let p₀ := invP0Map hut; let q₀ := invP1Map hur hur0
  refine (continuous_riemannFromVelStrain
      (continuous_abelP1 (continuous_comb _ _ (continuous_sinh_mul lam)
        (continuous_cosh_mul lam) p₀ q₀))
      (continuous_abelP0 (continuous_comb _ _ (continuous_cosh_mul lam)
        (continuous_sinh_mul lam) p₀ q₀))).continuousOn.congr fun r hr ↦ ?_
  rw [← abelBackstepRiemann_clamp lam p₀ q₀ hr]
  exact abelBackstepRiemann_congr_on_Icc lam hr (fun _ h ↦ (abelP0_invP0Map_eq hut h).symm)
    (fun _ h ↦ (abelP1_invP1Map_eq hur hur0 h).symm)

/-- Embedding of `abelBackstepRiemann lam ut ur` into `L2RiemannPair` on $[0, 2]$. -/
def abelBackstepRiemannLp (lam : ℝ) (ut ur : ℝ → ℝ) (hut : ContDiffOn ℝ 1 ut (Icc (0 : ℝ) 2))
    (hur : ContDiffOn ℝ 1 ur (Icc (0 : ℝ) 2)) (hur0 : ur 0 = 0) : L2RiemannPair :=
  pairToLp (abelBackstepRiemann lam ut ur) (continuousOn_abelBackstepRiemann lam hut hur hur0)

/-- Almost-everywhere first component of `abelBackstepRiemannLp`. -/
theorem abelBackstepRiemannLp_fst_ae (lam : ℝ) (ut ur : ℝ → ℝ)
    (hut : ContDiffOn ℝ 1 ut (Icc (0 : ℝ) 2)) (hur : ContDiffOn ℝ 1 ur (Icc (0 : ℝ) 2))
    (hur0 : ur 0 = 0) : ((abelBackstepRiemannLp lam ut ur hut hur hur0).fst : ℝ → ℝ) =ᵐ[μ02]
      fun r ↦ (abelBackstepRiemann lam ut ur r).1 := clamp02Bcf_ae_eq _ _

/-- Almost-everywhere second component of `abelBackstepRiemannLp`. -/
theorem abelBackstepRiemannLp_snd_ae (lam : ℝ) (ut ur : ℝ → ℝ)
    (hut : ContDiffOn ℝ 1 ut (Icc (0 : ℝ) 2)) (hur : ContDiffOn ℝ 1 ur (Icc (0 : ℝ) 2))
    (hur0 : ur 0 = 0) : ((abelBackstepRiemannLp lam ut ur hut hur hur0).snd : ℝ → ℝ) =ᵐ[μ02]
      fun r ↦ (abelBackstepRiemann lam ut ur r).2 := clamp02Bcf_ae_eq _ _

private theorem backstep_comp_ae_eq {K₁ K₂ : ℝ → ℝ → ℝ}
    (hK₁ : ∀ xh ∈ Ioo (0 : ℝ) 2, ContinuousOn (K₁ xh) (Icc 0 xh))
    (hK₂ : ∀ xh ∈ Ioo (0 : ℝ) 2, ContinuousOn (K₂ xh) (Icc 0 xh))
    {pc V₁ V₂ p₁ p₂ : L2Riemann} {Φ₁ Φ₂ Φc tgt : ℝ → ℝ}
    (hΦ₁ : ContinuousOn Φ₁ (Icc (0 : ℝ) 2)) (hΦ₂ : ContinuousOn Φ₂ (Icc (0 : ℝ) 2))
    (hpc : (pc : ℝ → ℝ) =ᵐ[μ02] Φc) (hp₁ : (p₁ : ℝ → ℝ) =ᵐ[μ02] Φ₁)
    (hp₂ : (p₂ : ℝ → ℝ) =ᵐ[μ02] Φ₂)
    (hv₁ : (V₁ : ℝ → ℝ) =ᵐ[μ02] fun xh ↦ ∫ yh in Ioo (0 : ℝ) xh, K₁ xh yh * p₁ yh)
    (hv₂ : (V₂ : ℝ → ℝ) =ᵐ[μ02] fun xh ↦ ∫ yh in Ioo (0 : ℝ) xh, K₂ xh yh * p₂ yh)
    {b : ℝ} {tgtLp : L2Riemann} (htgt : (tgtLp : ℝ → ℝ) =ᵐ[μ02] tgt)
    (hpoint : ∀ xh ∈ Ioo (0 : ℝ) 2, Real.exp (b * xh) *
      (Φc xh - ∫ yh in (0 : ℝ)..xh, K₁ xh yh * Φ₁ yh + K₂ xh yh * Φ₂ yh) = tgt xh) :
    expScalarMultCLM b (pc - (V₁ + V₂)) = tgtLp := by
  refine Lp.ext ?_
  filter_upwards [expScalarMultCLM_ae_eq b (pc - (V₁ + V₂)), Lp.coeFn_sub pc (V₁ + V₂),
    Lp.coeFn_add V₁ V₂, hv₁, hv₂, hpc, htgt, ae_restrict_mem measurableSet_Ioo]
    with xh he1 he2 he3 h1 h2 hc ht hxh
  have hint {K Φ : ℝ → ℝ} (hK : ContinuousOn K (Icc 0 xh)) (hΦ : ContinuousOn Φ (Icc (0 : ℝ) 2)) :
      IntegrableOn (fun yh ↦ K yh * Φ yh) (Ioo (0 : ℝ) xh) volume :=
    (hK.mul (hΦ.mono (Icc_subset_Icc_right hxh.2.le))).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  have hae (K : ℝ → ℝ) (q : L2Riemann) (Φ : ℝ → ℝ) (hq : (q : ℝ → ℝ) =ᵐ[μ02] Φ) :
      ∀ᵐ yh ∂(volume.restrict (Ioo (0 : ℝ) xh)), K yh * q yh = K yh * Φ yh :=
    Eventually.mono (ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right hxh.2.le) le_rfl) hq)
      fun _ h ↦ by rw [h]
  rw [he1, he2, Pi.sub_apply, he3, Pi.add_apply, h1, h2, hc, ht,
    integral_congr_ae (hae (K₁ xh) p₁ Φ₁ hp₁), integral_congr_ae (hae (K₂ xh) p₂ Φ₂ hp₂),
    ← integral_add (hint (hK₁ xh hxh) hΦ₁) (hint (hK₂ xh hxh) hΦ₂),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hxh.1.le]
  exact hpoint xh hxh

/-- Equivalence of `backstepTransform` and `abelBackstepRiemann` (`prop:explicit`). -/
theorem backstepTransform_riemannFromVelStrainLp (lam : ℝ) {ut ur : ℝ → ℝ}
    (hut : ContDiffOn ℝ 1 ut (Icc (0 : ℝ) 2)) (hur : ContDiffOn ℝ 1 ur (Icc (0 : ℝ) 2))
    (hur0 : ur 0 = 0) :
    backstepTransform lam (riemannFromVelStrainLp ur ut hur.continuousOn hut.continuousOn) =
      abelBackstepRiemannLp lam ut ur hut hur hur0 := by
  let p := riemannFromVelStrainLp ur ut hur.continuousOn hut.continuousOn
  have hΦ := continuousOn_riemannFromVelStrain hur.continuousOn hut.continuousOn
  have hpf := riemannFromVelStrainLp_fst_ae ur ut hur.continuousOn hut.continuousOn
  have hps := riemannFromVelStrainLp_snd_ae ur ut hur.continuousOn hut.continuousOn
  have hpt {r} (hr : r ∈ Ioo (0 : ℝ) 2) :=
    backstepTransformPointwise_eq_abelBackstepRiemann lam hut hur hur0 (Ioo_subset_Icc_self hr)
  rw [backstepTransform_apply, expMultCLM_apply, backstepVolterraCLM_apply]
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · exact backstep_comp_ae_eq (fun _ h ↦ (continuousOn_kernels lam h.1).1)
      (fun _ h ↦ (continuousOn_kernels lam h.1).2.1) (continuous_fst.comp_continuousOn hΦ)
      (continuous_snd.comp_continuousOn hΦ) hpf hpf hps (volterraOpXX_ae_eq lam p.fst)
      (volterraOpXY_ae_eq lam p.snd) (abelBackstepRiemannLp_fst_ae lam ut ur hut hur hur0)
      fun _ h ↦ congrArg Prod.fst (hpt h)
  · exact backstep_comp_ae_eq (fun _ h ↦ (continuousOn_kernels lam h.1).2.2.1)
      (fun _ h ↦ (continuousOn_kernels lam h.1).2.2.2) (continuous_fst.comp_continuousOn hΦ)
      (continuous_snd.comp_continuousOn hΦ) hps hpf hps (volterraOpYX_ae_eq lam p.fst)
      (volterraOpYY_ae_eq lam p.snd) (abelBackstepRiemannLp_snd_ae lam ut ur hut hur hur0)
      fun _ h ↦ congrArg Prod.snd (hpt h)

/-- Explicit Abel transmutation equivalence and spectral shift (`\label{prop:explicit}`,
`\eqref{eq:expl}`--`\eqref{eq:shift}`). -/
theorem prop_explicit :
    (∀ (lam : ℝ) {ut ur : ℝ → ℝ} (hut : ContDiffOn ℝ 1 ut (Icc (0 : ℝ) 2))
      (hur : ContDiffOn ℝ 1 ur (Icc (0 : ℝ) 2)) (hur0 : ur 0 = 0),
      (∀ r ∈ Icc (0 : ℝ) 2,
        backstepTransformPointwise lam (riemannFromVelStrain ur ut) r =
          abelBackstepRiemann lam ut ur r ∧
        backstepTransformPointwise lam (riemannFromVelStrain ur ut) r =
          abelBackstepPair lam (riemannFromVelStrain ur ut) r) ∧
      (∀ r ∈ Ioc (0 : ℝ) 2,
        ((backstepTransformPointwise lam (riemannFromVelStrain ur ut) r).1 -
          (backstepTransformPointwise lam (riemannFromVelStrain ur ut) r).2) / √r =
            abelBackstepVel lam ut ur r ∧
        ((backstepTransformPointwise lam (riemannFromVelStrain ur ut) r).1 +
          (backstepTransformPointwise lam (riemannFromVelStrain ur ut) r).2) / √r =
            abelBackstepStrain lam ut ur r) ∧
      backstepTransform lam (riemannFromVelStrainLp ur ut hur.continuousOn hut.continuousOn) =
        abelBackstepRiemannLp lam ut ur hut hur hur0) ∧
    (∀ (s : ℝ) {r : ℝ}, 0 < r → riemannSpatialOp (radialEigenPsi s) r =
      (s * (radialEigenPsi s r).1, s * (radialEigenPsi s r).2)) ∧
    (∀ (lam s : ℝ) {r : ℝ}, 0 ≤ r →
      backstepTransformPointwise lam (radialEigenPsi s) r = radialEigenPsi (s + lam) r) ∧
    (∀ (lam s : ℝ), backstepTransform lam (radialEigenPsiLp s) = radialEigenPsiLp (s + lam)) ∧
    (∀ (mu lam : ℝ),
      (backstepTransform mu).comp (backstepTransform lam) = backstepTransform (lam + mu)) ∧
    (∀ (lam : ℝ), (backstepTransformEquiv lam).symm = backstepTransformEquiv (-lam)) :=
  ⟨fun lam _ _ hut hur hur0 ↦
    ⟨fun _ hr ↦ ⟨backstepTransformPointwise_eq_abelBackstepRiemann lam hut hur hur0 hr,
       backstepTransformPointwise_eq_abelBackstepPair lam hut hur hur0 hr⟩,
     fun _ hr ↦ ⟨targetVel_eq_abelBackstepVel lam hut hur hur0 hr,
       targetStrain_eq_abelBackstepStrain lam hut hur hur0 hr⟩,
     backstepTransform_riemannFromVelStrainLp lam hut hur hur0⟩,
   fun s _ hr ↦ riemannSpatialOp_radialEigenPsi s hr,
   fun lam s _ hr ↦ backstepTransformPointwise_radialEigenPsi lam s hr,
   backstepTransform_radialEigenPsiLp, backstepTransform_comp, backstepTransformEquiv_symm⟩

end Papers.arxiv_2609_14947
