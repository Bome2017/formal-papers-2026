module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naomichi Hatano, Gonzalo Ordonez,
   "Non-Hermitian Quantum Mechanics of Open Quantum Systems: Revisiting The One-Body Problem",
   arXiv:2602.14105 (v1), https://arxiv.org/abs/2602.14105v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_14105.ContourDeformation
public import Papers.arxiv_2602_14105.ContourDynamicsAndBessel
public import Papers.arxiv_2602_14105.QuadraticCompleteness

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Bound-State Shifted `C₃` Contour & Real-Axis Principal-Value Deformation (`arXiv:2602.14105`)

Bound-state-inclusive Brillouin-zone contour representation (`Fig. 15(c)`, `eq1190`), general
Cauchy residue contour deformation with half-residues for real-axis bound and anti-bound poles
(`Fig. 17(a)`--`(b)`, `eqG10`), and an unconditional four-regime non-vacuity witness for
`arXiv:2602.14105v1`. Proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section
namespace Papers.arxiv_2602_14105
open scoped Real Matrix Topology
open Filter Set
noncomputable section

/-! ### 1. Shifted Horizontal `C₃` Contour Representation (`Fig. 15(c)`, `eq1190`) -/

/-- Single-mode shifted Brillouin-zone integral on `k + i η` (`-π / a ≤ k ≤ π / a`), corresponding
to the circle `|λ| = e^{-η a}` and accommodating bound states `0 < ‖λ_n‖ < 1` (`Fig. 15(c)`,
`eq1190`). -/
def chiModeShifted (tb : TightBindingImpurity) (K_n : ℂ) (η t ℏ : ℝ) : ℂ :=
  ((tb.a : ℂ) / (Real.pi * Complex.I)) *
    ∫ k in (-Real.pi / tb.a)..(Real.pi / tb.a),
      Complex.exp (-Complex.I * tb.dispersion ((k : ℂ) + Complex.I * (η : ℂ)) *
          (t : ℂ) / (ℏ : ℂ)) *
        Complex.sin (((k : ℂ) + Complex.I * (η : ℂ)) * (tb.a : ℂ)) /
        (Complex.exp (-Complex.I * ((k : ℂ) + Complex.I * (η : ℂ)) * (tb.a : ℂ)) -
          Complex.exp (-Complex.I * K_n * (tb.a : ℂ)))
theorem chiModeShifted_def (tb : TightBindingImpurity) (K_n : ℂ) (η t ℏ : ℝ) :
    chiModeShifted tb K_n η t ℏ = ((tb.a : ℂ) / (Real.pi * Complex.I)) *
      ∫ k in (-Real.pi / tb.a)..(Real.pi / tb.a),
        Complex.exp (-Complex.I * tb.dispersion ((k : ℂ) + Complex.I * (η : ℂ)) *
            (t : ℂ) / (ℏ : ℂ)) *
          Complex.sin (((k : ℂ) + Complex.I * (η : ℂ)) * (tb.a : ℂ)) /
          (Complex.exp (-Complex.I * ((k : ℂ) + Complex.I * (η : ℂ)) * (tb.a : ℂ)) -
            Complex.exp (-Complex.I * K_n * (tb.a : ℂ))) := by rfl
/-- At `η = 0`, the shifted Brillouin-zone integral reduces to the unshifted `chiMode`. -/
@[simp] theorem chiModeShifted_zero (tb : TightBindingImpurity) (K_n : ℂ) (t ℏ : ℝ) :
    chiModeShifted tb K_n 0 t ℏ = chiMode tb K_n t ℏ := by simp [chiModeShifted_def, chiMode_def]
/-- Exact equivalence between the `λ`-plane circle integral `C(0, r)` and the shifted `C₃`
Brillouin-zone integral at `η = -log r / a`, valid for any `K_n` (including bound states
`0 < ‖exp(i K_n a)‖ < 1`) and any radius `0 < r` (`Fig. 15(c)`, `eq1190`). -/
theorem circleIntegral_joukowskyModeIntegrand_eq_chiModeShifted (tb : TightBindingImpurity)
    (K_n : ℂ) {r : ℝ} (hr0 : 0 < r) (t ℏ : ℝ) :
    (∮ lam in C(0, r),
        joukowskyModeIntegrand tb (Complex.exp (Complex.I * K_n * (tb.a : ℂ))) lam t ℏ) =
      chiModeShifted tb K_n (-Real.log r / tb.a) t ℏ := by
  let lam_n := Complex.exp (Complex.I * K_n * (tb.a : ℂ)); let η : ℝ := -Real.log r / tb.a
  let g : ℝ → ℂ := fun θ ↦
    deriv (circleMap 0 r) θ • joukowskyModeIntegrand tb lam_n (circleMap 0 r θ) t ℏ
  have hper : Function.Periodic g (2 * Real.pi) := fun θ ↦ by
    dsimp only [g]; rw [deriv_circleMap, deriv_circleMap, periodic_circleMap 0 r θ]
  have hshift := hper.intervalIntegral_add_eq (0 : ℝ) (-Real.pi)
  rw [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at hshift
  have hscale := intervalIntegral.integral_comp_mul_right g tb.ha.ne'
    (a := -Real.pi / tb.a) (b := Real.pi / tb.a)
  rw [div_mul_cancel₀ _ tb.ha.ne', div_mul_cancel₀ _ tb.ha.ne'] at hscale
  change (∫ θ in (0 : ℝ)..(2 * Real.pi), g θ) = _
  have hsub : (∫ θ in (-Real.pi)..Real.pi, g θ) =
      tb.a • ∫ k in (-Real.pi / tb.a)..(Real.pi / tb.a), g (k * tb.a) := by
    rw [hscale, smul_smul, mul_inv_cancel₀ tb.ha.ne', one_smul]
  rw [hshift, hsub, chiModeShifted_def, Complex.real_smul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun k _ ↦ ?_
  let κ : ℂ := (k : ℂ) + Complex.I * (η : ℂ)
  have hcm : circleMap 0 r (k * tb.a) = Complex.exp (Complex.I * κ * (tb.a : ℂ)) := by
    have harg : Complex.I * κ * (tb.a : ℂ) =
        (Real.log r : ℂ) + ((k * tb.a : ℝ) : ℂ) * Complex.I := by
      dsimp only [κ, η]; push_cast
      linear_combination -(Real.log r : ℂ) / (tb.a : ℂ) * (tb.a : ℂ) * Complex.I_sq -
        div_mul_cancel₀ (-(Real.log r : ℂ)) (Complex.ofReal_ne_zero.mpr tb.ha.ne')
    rw [harg, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hr0]; simp [circleMap]
  have hexp_E : Complex.exp (Complex.I * (tb.W : ℂ) * (t : ℂ) / (ℏ : ℂ) *
      (circleMap 0 r (k * tb.a) + (circleMap 0 r (k * tb.a))⁻¹)) =
      Complex.exp (-Complex.I * tb.dispersion κ * (t : ℂ) / (ℏ : ℂ)) := by
    rw [hcm, ← tb.energyOfLambda_exp κ, TightBindingImpurity.energyOfLambda_apply]; congr 1; ring
  have hlamn_inv : lam_n⁻¹ = Complex.exp (-Complex.I * K_n * (tb.a : ℂ)) := by
    dsimp only [lam_n]; rw [← Complex.exp_neg]; congr 1; ring
  have halg := joukowsky_to_brillouinZone_integrand tb.a κ lam_n
  dsimp only [g, κ, η] at halg ⊢
  rw [smul_eq_mul, deriv_circleMap, joukowskyModeIntegrand_def, hexp_E, hcm, ← hlamn_inv,
    ← one_div (2 * Real.pi * Complex.I)]
  linear_combination Complex.exp (-Complex.I * tb.dispersion κ * (t : ℂ) / (ℏ : ℂ)) * halg
/-- **Bound-state-inclusive operator-level `eq1190`** (`Fig. 15(c)`): for any nonzero eigenmodes
`λ_n = exp(i K_n a)` (including bound states with `0 < ‖λ_n‖ < 1`) and any inner radius `0 < r < 1`
strictly inside every `‖λ_n‖` with `‖H‖ < W (r⁻¹ - r)`, the Feshbach-projected propagator expands
over the shifted horizontal contour `k - i (log r) / a`. -/
theorem feshbachP_timeEvol_eq_eq1190_general (tb : TightBindingImpurity)
    (lam_n K_n : Fin 4 → ℂ) (Ψ : Fin 4 → (Fin 2 ⊕ Fin 2 → ℂ))
    (hEig : ∀ n, (QuadraticPencil.ofTightBinding tb).matA *ᵥ Ψ n =
      lam_n n • ((QuadraticPencil.ofTightBinding tb).matB *ᵥ Ψ n))
    (hOrth : ∀ m n, Ψ m ⬝ᵥ ((QuadraticPencil.ofTightBinding tb).matB *ᵥ Ψ n) =
      if m = n then 1 else 0)
    (hn0 : ∀ n, lam_n n ≠ 0)
    (hK : ∀ n, Complex.exp (Complex.I * K_n n * (tb.a : ℂ)) = lam_n n)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hrH : ‖tbBlockOp tb‖ < tb.W * (r⁻¹ - r)) (hrlam : ∀ n, r < ‖lam_n n‖) (t ℏ : ℝ) :
    let ψ : Fin 4 → (Fin 2 → ℂ) := fun n ↦ (QuadraticPencil.matC 2)ᵀ *ᵥ Ψ n
    feshbachP ∘L timeEvolCLM (tbBlockOp tb) t ℏ ∘L feshbachP =
      ∑ n : Fin 4, chiModeShifted tb (K_n n) (-Real.log r / tb.a) t ℏ •
        ContinuousLinearMap.blockOp (matrixToSystemOp (Matrix.vecMulVec (ψ n) (ψ n))) 0 0 0 := by
  dsimp only; rw [feshbachP_timeEvol_eq_eq1180 tb lam_n Ψ hEig hOrth hn0 hr0 hr1 hrH hrlam t ℏ]
  exact Finset.sum_congr rfl fun n _ ↦ by
    rw [← hK n, circleIntegral_joukowskyModeIntegrand_eq_chiModeShifted tb (K_n n) hr0 t ℏ]

/-! ### 2. Real-Axis Principal-Value Definitions and Single-Mode Half-Residue Deformation -/

/-- Symmetrically excised real-axis integral on `[-R, -ε] ∪ [ε, R]`, excising `(Re λ_n - δ,
Re λ_n + δ)` when `Im λ_n = 0` (`Fig. 17`, `eqG10`). -/
def realAxisModePVIntegral (tb : TightBindingImpurity) (lam_n : ℂ) (t ℏ ε R δ : ℝ) : ℂ :=
  if lam_n.im ≠ 0 then realAxisModeIntegral tb lam_n t ℏ ε R
  else if 0 < lam_n.re then
    (∫ x in (-R)..(-ε), joukowskyModeIntegrand tb lam_n (x : ℂ) t ℏ) +
    (∫ x in ε..(lam_n.re - δ), joukowskyModeIntegrand tb lam_n (x : ℂ) t ℏ) +
    (∫ x in (lam_n.re + δ)..R, joukowskyModeIntegrand tb lam_n (x : ℂ) t ℏ)
  else
    (∫ x in (-R)..(lam_n.re - δ), joukowskyModeIntegrand tb lam_n (x : ℂ) t ℏ) +
    (∫ x in (lam_n.re + δ)..(-ε), joukowskyModeIntegrand tb lam_n (x : ℂ) t ℏ) +
    (∫ x in ε..R, joukowskyModeIntegrand tb lam_n (x : ℂ) t ℏ)
theorem realAxisModePVIntegral_def (tb : TightBindingImpurity) (lam_n : ℂ) (t ℏ ε R δ : ℝ) :
    realAxisModePVIntegral tb lam_n t ℏ ε R δ =
      if lam_n.im ≠ 0 then realAxisModeIntegral tb lam_n t ℏ ε R
      else if 0 < lam_n.re then
        (∫ x in (-R)..(-ε), joukowskyModeIntegrand tb lam_n (x : ℂ) t ℏ) +
        (∫ x in ε..(lam_n.re - δ), joukowskyModeIntegrand tb lam_n (x : ℂ) t ℏ) +
        (∫ x in (lam_n.re + δ)..R, joukowskyModeIntegrand tb lam_n (x : ℂ) t ℏ)
      else
        (∫ x in (-R)..(lam_n.re - δ), joukowskyModeIntegrand tb lam_n (x : ℂ) t ℏ) +
        (∫ x in (lam_n.re + δ)..(-ε), joukowskyModeIntegrand tb lam_n (x : ℂ) t ℏ) +
        (∫ x in ε..R, joukowskyModeIntegrand tb lam_n (x : ℂ) t ℏ) := by rfl
/-- Cauchy principal value as `δ → 0⁺` of the symmetrically excised real-axis mode integral
(`eqG10`). -/
def realAxisModePV (tb : TightBindingImpurity) (lam_n : ℂ) (t ℏ ε R : ℝ) : ℂ :=
  limUnder (𝓝[>] (0 : ℝ)) (fun δ ↦ realAxisModePVIntegral tb lam_n t ℏ ε R δ)
theorem realAxisModePV_def (tb : TightBindingImpurity) (lam_n : ℂ) (t ℏ ε R : ℝ) :
    realAxisModePV tb lam_n t ℏ ε R =
      limUnder (𝓝[>] (0 : ℝ)) (fun δ ↦ realAxisModePVIntegral tb lam_n t ℏ ε R δ) := by rfl
/-- For off-real poles (`Im λ_n ≠ 0`), the Cauchy principal value coincides with
`realAxisModeIntegral`. -/
theorem realAxisModePV_of_im_ne_zero (tb : TightBindingImpurity) {lam_n : ℂ} (him : lam_n.im ≠ 0)
    (t ℏ ε R : ℝ) :
    realAxisModePV tb lam_n t ℏ ε R = realAxisModeIntegral tb lam_n t ℏ ε R := by
  rw [realAxisModePV_def, show (fun δ : ℝ ↦ realAxisModePVIntegral tb lam_n t ℏ ε R δ) =
    fun _ ↦ realAxisModeIntegral tb lam_n t ℏ ε R from
    funext fun δ ↦ by simp [realAxisModePVIntegral_def, him]]
  exact tendsto_const_nhds.limUnder_eq
/-- Operator-valued truncated real-axis Cauchy principal value integral on `SplitHilbert`
(`eqG10`). -/
def realAxisOperatorPV (tb : TightBindingImpurity) (lam_n : Fin 4 → ℂ)
    (ψ : Fin 4 → (Fin 2 → ℂ)) (t ℏ ε R : ℝ) : SplitHilbert →L[ℂ] SplitHilbert :=
  ∑ n : Fin 4, realAxisModePV tb (lam_n n) t ℏ ε R •
    ContinuousLinearMap.blockOp (matrixToSystemOp (Matrix.vecMulVec (ψ n) (ψ n))) 0 0 0
theorem realAxisOperatorPV_def (tb : TightBindingImpurity) (lam_n : Fin 4 → ℂ)
    (ψ : Fin 4 → (Fin 2 → ℂ)) (t ℏ ε R : ℝ) :
    realAxisOperatorPV tb lam_n ψ t ℏ ε R =
      ∑ n : Fin 4, realAxisModePV tb (lam_n n) t ℏ ε R •
        ContinuousLinearMap.blockOp (matrixToSystemOp (Matrix.vecMulVec (ψ n) (ψ n))) 0 0 0 := by
  rfl
private def joukowskyNum (tb : TightBindingImpurity) (lam_n z : ℂ) (t ℏ : ℝ) : ℂ :=
  -(2 * Real.pi * Complex.I)⁻¹ *
    Complex.exp (Complex.I * (tb.W : ℂ) * (t : ℂ) / (ℏ : ℂ) * (z + z⁻¹)) *
    (1 - z ^ 2) * (lam_n / z)
private lemma joukowskyNum_diffAt (tb : TightBindingImpurity) (lam_n : ℂ) {z : ℂ}
    (hz : z ≠ 0) (t ℏ : ℝ) : DifferentiableAt ℂ (fun w ↦ joukowskyNum tb lam_n w t ℏ) z := by
  dsimp only [joukowskyNum]
  exact (((Complex.differentiableAt_exp.comp z ((differentiableAt_id.add
    (differentiableAt_id.inv hz)).const_mul _)).const_mul _).mul
    ((differentiableAt_const (1 : ℂ)).sub (differentiableAt_id.pow 2))).mul
    ((differentiableAt_const lam_n).div differentiableAt_id hz)
private lemma joukowskyNum_at_pole (tb : TightBindingImpurity) {lam_n : ℂ} (hlamn : lam_n ≠ 0)
    (t ℏ : ℝ) :
    joukowskyNum tb lam_n lam_n t ℏ =
      -(2 * Real.pi * Complex.I)⁻¹ * joukowskyPoleResidue tb lam_n t ℏ := by
  rw [joukowskyNum, div_self hlamn, mul_one, joukowskyPoleResidue_def,
    TightBindingImpurity.energyOfLambda_apply,
    show Complex.I * (tb.W : ℂ) * (t : ℂ) / (ℏ : ℂ) * (lam_n + lam_n⁻¹) =
      -Complex.I * (-(tb.W : ℂ) * (lam_n + lam_n⁻¹)) * (t : ℂ) / (ℏ : ℂ) by ring]; ring
private lemma joukowskyModeIntegrand_eq_dslope_add (tb : TightBindingImpurity) {lam_n z : ℂ}
    (hlamn : lam_n ≠ 0) (hz : z ≠ 0) (hne : z ≠ lam_n) (t ℏ : ℝ) :
    joukowskyModeIntegrand tb lam_n z t ℏ =
      dslope (fun w ↦ joukowskyNum tb lam_n w t ℏ) lam_n z +
        joukowskyNum tb lam_n lam_n t ℏ * (z - lam_n)⁻¹ := by
  rw [dslope_of_ne _ hne, slope_def_field]
  have hsub : z - lam_n ≠ 0 := sub_ne_zero.mpr hne
  have hinv_sub : z⁻¹ - lam_n⁻¹ ≠ 0 := fun h ↦ hne (inv_injective (sub_eq_zero.mp h))
  rw [← div_eq_mul_inv, ← add_div, sub_add_cancel, joukowskyModeIntegrand_def, joukowskyNum,
    zpow_neg z 2, show z ^ (2 : ℤ) = z ^ 2 by norm_cast]
  field_simp [hz, hlamn, hsub, hinv_sub]; ring
private lemma dslope_joukowskyNum_diffAt (tb : TightBindingImpurity) {lam_n z : ℂ}
    (hlamn : lam_n ≠ 0) (hz : z ≠ 0) (t ℏ : ℝ) :
    DifferentiableAt ℂ (dslope (fun w ↦ joukowskyNum tb lam_n w t ℏ) lam_n) z := by
  rcases eq_or_ne z lam_n with rfl | h
  · have hd : DifferentiableOn ℂ (fun w ↦ joukowskyNum tb z w t ℏ) ({0}ᶜ : Set ℂ) :=
      fun w hw ↦ (joukowskyNum_diffAt tb z hw t ℏ).differentiableWithinAt
    exact ((hd.analyticAt (isOpen_compl_singleton.mem_nhds hlamn)).dslope z).differentiableAt
  · exact (differentiableAt_dslope_of_ne h).mpr (joukowskyNum_diffAt tb lam_n hz t ℏ)
private lemma joukowskyModeIntegrand_diffAt_pv (tb : TightBindingImpurity) {lam_n z : ℂ}
    (hz : z ≠ 0) (hne : z ≠ lam_n) (t ℏ : ℝ) :
    DifferentiableAt ℂ (fun w ↦ joukowskyModeIntegrand tb lam_n w t ℏ) z := by
  rw [show (fun w : ℂ ↦ joukowskyModeIntegrand tb lam_n w t ℏ) = fun w : ℂ ↦
      (2 * Real.pi * Complex.I)⁻¹ *
        Complex.exp (Complex.I * (tb.W : ℂ) * (t : ℂ) / (ℏ : ℂ) * (w + w⁻¹)) *
        (1 / (w⁻¹ - lam_n⁻¹)) * (-1 + w ^ (-2 : ℤ)) from
    funext fun w ↦ joukowskyModeIntegrand_def tb lam_n w t ℏ]
  exact (((Complex.differentiableAt_exp.comp z
    ((differentiableAt_id.add (differentiableAt_id.inv hz)).const_mul _)).const_mul _).mul
    ((differentiableAt_const (1 : ℂ)).div ((differentiableAt_id.inv hz).sub_const _)
      fun h ↦ hne (inv_injective (sub_eq_zero.mp h)))).mul
    ((differentiableAt_const (-1 : ℂ)).add (differentiableAt_zpow.mpr (Or.inl hz)))
private lemma circle_pt_norm_im {ρ : ℝ} (hρ : 0 < ρ) (φ : ℝ) :
    ‖(ρ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))‖ = ρ ∧
      ((ρ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))).im = ρ * Real.sin φ :=
  ⟨by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le, mul_comm Complex.I,
      Complex.norm_exp_ofReal_mul_I, mul_one],
   by rw [mul_comm Complex.I, Complex.exp_mul_I]
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Complex.add_im, Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.I_re, Complex.I_im,
        mul_one, mul_zero, zero_add]⟩
private lemma integral_comp_mul_deriv_complex_pv {a b : ℝ} {f f' : ℝ → ℝ} {g : ℝ → ℂ}
    (hf : ∀ x ∈ uIcc a b, HasDerivAt f (f' x) x) (hf' : ContinuousOn f' (uIcc a b))
    (hg : ContinuousOn g (f '' uIcc a b)) :
    (∫ x in a..b, (f' x : ℂ) * g (f x)) = ∫ y in f a..f b, g y := by
  have hfc : ContinuousOn f (uIcc a b) := fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt
  have hci : IntervalIntegrable (fun x ↦ (f' x : ℂ) * g (f x)) MeasureTheory.volume a b :=
    ((Complex.continuous_ofReal.comp_continuousOn hf').mul
      (hg.comp hfc (mapsTo_image f _))).intervalIntegrable
  have hgi : IntervalIntegrable g MeasureTheory.volume (f a) (f b) :=
    (hg.mono (intermediate_value_uIcc hfc)).intervalIntegrable
  apply Complex.ext
  · rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hci,
      ← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hgi]
    simpa [Complex.reCLM_apply, Complex.mul_re, mul_comm] using
      intervalIntegral.integral_comp_mul_deriv' hf hf' (Complex.continuous_re.comp_continuousOn hg)
  · rw [← Complex.imCLM_apply, ← Complex.imCLM.intervalIntegral_comp_comm hci,
      ← Complex.imCLM_apply, ← Complex.imCLM.intervalIntegral_comp_comm hgi]
    simpa [Complex.imCLM_apply, Complex.mul_im, mul_comm] using
      intervalIntegral.integral_comp_mul_deriv' hf hf' (Complex.continuous_im.comp_continuousOn hg)
private lemma logPullback_edges {f : ℂ → ℂ} {r₁ r₂ θ : ℝ} (hr₁ : 0 < r₁) (h12 : r₁ < r₂)
    (hθ : θ = Real.pi ∨ θ = -Real.pi)
    (hf : ∀ x : ℝ, r₁ ≤ |x| → |x| ≤ r₂ → DifferentiableAt ℂ f (x : ℂ)) :
    ((∫ u in Real.log r₁..Real.log r₂, f (Complex.exp ((u : ℂ) + (0 : ℂ) * Complex.I)) *
        Complex.exp ((u : ℂ) + (0 : ℂ) * Complex.I)) = ∫ x in r₁..r₂, f (x : ℂ)) ∧
    ((∫ u in Real.log r₁..Real.log r₂, f (Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)) *
        Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)) = -(∫ x in (-r₂)..(-r₁), f (x : ℂ))) := by
  have hr₂ : 0 < r₂ := hr₁.trans h12
  have hexp_θ : Complex.exp ((θ : ℂ) * Complex.I) = -1 := by
    rcases hθ with rfl | rfl
    · exact Complex.exp_pi_mul_I
    · rw [Complex.ofReal_neg, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  have hlog : ∀ u ∈ uIcc (Real.log r₁) (Real.log r₂), r₁ ≤ Real.exp u ∧ Real.exp u ≤ r₂ := by
    intro u hu; rw [uIcc_of_le (Real.log_le_log hr₁ h12.le)] at hu
    exact ⟨(Real.exp_log hr₁).symm.trans_le (Real.exp_le_exp.mpr hu.1),
      (Real.exp_le_exp.mpr hu.2).trans_eq (Real.exp_log hr₂)⟩
  refine ⟨?_, ?_⟩
  · have hsub := integral_comp_mul_deriv_complex_pv (a := Real.log r₁) (b := Real.log r₂)
      (f := Real.exp) (f' := Real.exp) (g := fun x : ℝ ↦ f (x : ℂ))
      (fun u _ ↦ Real.hasDerivAt_exp u) Real.continuous_exp.continuousOn fun _ ⟨u, hu, h⟩ ↦ by
        subst h; obtain ⟨h1, h2⟩ := hlog u hu; have ha := abs_of_pos (hr₁.trans_le h1)
        exact ((hf _ (by rw [ha]; exact h1) (by rw [ha]; exact h2)).continuousAt.comp
          Complex.continuous_ofReal.continuousAt).continuousWithinAt
    rw [Real.exp_log hr₁, Real.exp_log hr₂] at hsub; rw [← hsub]
    exact intervalIntegral.integral_congr fun u _ ↦ by
      simp only [zero_mul, add_zero, Complex.ofReal_exp]; ring
  · have hsub := integral_comp_mul_deriv_complex_pv (a := Real.log r₁) (b := Real.log r₂)
      (f := fun u ↦ -Real.exp u) (f' := fun u ↦ -Real.exp u) (g := fun x : ℝ ↦ f (x : ℂ))
      (fun u _ ↦ (Real.hasDerivAt_exp u).neg) Real.continuous_exp.neg.continuousOn
      fun _ ⟨u, hu, h⟩ ↦ by
        subst h; obtain ⟨h1, h2⟩ := hlog u hu; have ha := abs_of_neg (by linarith : -Real.exp u < 0)
        exact ((hf _ (by rw [ha]; linarith) (by rw [ha]; linarith)).continuousAt.comp
          Complex.continuous_ofReal.continuousAt).continuousWithinAt
    rw [Real.exp_log hr₁, Real.exp_log hr₂, intervalIntegral.integral_symm (-r₂) (-r₁)] at hsub
    rw [← hsub]; refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [show Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I) = ((-Real.exp u : ℝ) : ℂ) by
      rw [Complex.exp_add, hexp_θ, ← Complex.ofReal_exp, Complex.ofReal_neg]; ring]; ring
private lemma logPullback_vert_eq {f : ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ) (a b : ℝ) :
    Complex.I * (∫ φ in a..b, f (Complex.exp ((Real.log ρ : ℂ) + (φ : ℂ) * Complex.I)) *
        Complex.exp ((Real.log ρ : ℂ) + (φ : ℂ) * Complex.I)) =
      ∫ φ in a..b, f ((ρ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) *
        (Complex.I * ((ρ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) := by
  rw [← intervalIntegral.integral_const_mul]; refine intervalIntegral.integral_congr fun φ _ ↦ ?_
  rw [show Complex.exp ((Real.log ρ : ℂ) + (φ : ℂ) * Complex.I) =
    (ρ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) by
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hρ, mul_comm Complex.I]]; ring
private lemma half_annulus_rect_diff {f : ℂ → ℂ} {r₁ r₂ a b : ℝ} (hr₁ : 0 < r₁) (h12 : r₁ < r₂)
    (hab : a ≤ b)
    (hf : ∀ z : ℂ, r₁ ≤ ‖z‖ → ‖z‖ ≤ r₂ → ∀ θ ∈ Icc a b, z.im = ‖z‖ * Real.sin θ →
      DifferentiableAt ℂ f z) :
    DifferentiableOn ℂ (fun w ↦ f (Complex.exp w) * Complex.exp w)
      (uIcc (Real.log r₁) (Real.log r₂) ×ℂ uIcc a b) := fun u hu ↦ by
  have hre : u.re ∈ Icc (Real.log r₁) (Real.log r₂) :=
    uIcc_of_le (Real.log_le_log hr₁ h12.le) ▸ hu.1
  have him : u.im ∈ Icc a b := uIcc_of_le hab ▸ hu.2
  exact (((hf _ (by rw [Complex.norm_exp, ← Real.exp_log hr₁]; exact Real.exp_le_exp.mpr hre.1)
    (by rw [Complex.norm_exp, ← Real.exp_log (hr₁.trans h12)]; exact Real.exp_le_exp.mpr hre.2)
    u.im him (by rw [Complex.exp_im, Complex.norm_exp])).comp u
    Complex.differentiableAt_exp).mul Complex.differentiableAt_exp).differentiableWithinAt
private lemma half_annulus_upper_eq_zero_of_diff {f : ℂ → ℂ} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁)
    (h12 : r₁ < r₂)
    (hf : ∀ z : ℂ, r₁ ≤ ‖z‖ → ‖z‖ ≤ r₂ → 0 ≤ z.im → DifferentiableAt ℂ f z) :
    (∫ x in r₁..r₂, f (x : ℂ)) + (∫ x in (-r₂)..(-r₁), f (x : ℂ)) +
      (∫ φ in (0 : ℝ)..Real.pi, f ((r₂ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) *
        (Complex.I * ((r₂ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))))) -
      (∫ φ in (0 : ℝ)..Real.pi, f ((r₁ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) *
        (Complex.I * ((r₁ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))))) = 0 := by
  have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
    (fun w ↦ f (Complex.exp w) * Complex.exp w) ⟨Real.log r₁, 0⟩ ⟨Real.log r₂, Real.pi⟩
    (half_annulus_rect_diff hr₁ h12 Real.pi_pos.le fun z h1 h2 θ hθ him ↦
      hf z h1 h2 (him ▸ mul_nonneg (norm_nonneg z) (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)))
  obtain ⟨h0, hpi⟩ := logPullback_edges hr₁ h12 (Or.inl rfl) fun x h1 h2 ↦
    hf (x : ℂ) (by simpa [Complex.norm_real, Real.norm_eq_abs] using h1)
      (by simpa [Complex.norm_real, Real.norm_eq_abs] using h2) (by simp)
  dsimp only at hrect; simp only [smul_eq_mul, Complex.ofReal_zero] at hrect
  rw [h0, hpi, logPullback_vert_eq (hr₁.trans h12) 0 Real.pi,
    logPullback_vert_eq hr₁ 0 Real.pi] at hrect
  linear_combination hrect
private lemma half_annulus_lower_eq_zero_of_diff {f : ℂ → ℂ} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁)
    (h12 : r₁ < r₂)
    (hf : ∀ z : ℂ, r₁ ≤ ‖z‖ → ‖z‖ ≤ r₂ → z.im ≤ 0 → DifferentiableAt ℂ f z) :
    -(∫ x in (-r₂)..(-r₁), f (x : ℂ)) - (∫ x in r₁..r₂, f (x : ℂ)) +
      (∫ φ in (-Real.pi)..0, f ((r₂ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) *
        (Complex.I * ((r₂ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))))) -
      (∫ φ in (-Real.pi)..0, f ((r₁ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) *
        (Complex.I * ((r₁ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))))) = 0 := by
  have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
    (fun w ↦ f (Complex.exp w) * Complex.exp w) ⟨Real.log r₁, -Real.pi⟩ ⟨Real.log r₂, 0⟩
    (half_annulus_rect_diff hr₁ h12 (neg_nonpos.mpr Real.pi_pos.le) fun z h1 h2 θ hθ him ↦
      hf z h1 h2 (him ▸ mul_nonpos_of_nonneg_of_nonpos (norm_nonneg z)
        (Real.sin_nonpos_of_nonpos_of_neg_pi_le hθ.2 hθ.1)))
  obtain ⟨h0, hpi⟩ := logPullback_edges hr₁ h12 (Or.inr rfl) fun x h1 h2 ↦
    hf (x : ℂ) (by simpa [Complex.norm_real, Real.norm_eq_abs] using h1)
      (by simpa [Complex.norm_real, Real.norm_eq_abs] using h2) (by simp)
  dsimp only at hrect; simp only [smul_eq_mul, Complex.ofReal_zero] at hrect
  rw [h0, hpi, logPullback_vert_eq (hr₁.trans h12) (-Real.pi) 0,
    logPullback_vert_eq hr₁ (-Real.pi) 0] at hrect
  linear_combination hrect
private lemma log_pos_I_sub_log_neg_I {δ : ℝ} (hδ : 0 < δ) :
    Complex.log ((δ : ℂ) * Complex.I) - Complex.log (-((δ : ℂ) * Complex.I)) =
      (Real.pi : ℂ) * Complex.I := by
  have h1 : Complex.arg ((δ : ℂ) * Complex.I) = Real.pi / 2 := by
    rw [Complex.arg_real_mul _ hδ, Complex.arg_I]
  have h2 : Complex.arg (-((δ : ℂ) * Complex.I)) = -(Real.pi / 2) := by
    rw [show -((δ : ℂ) * Complex.I) = (δ : ℂ) * (-Complex.I) by ring,
      Complex.arg_real_mul _ hδ, Complex.arg_neg_I]
  exact Complex.ext (by simp [Complex.log_re]) (by simp [Complex.log_im, h1, h2])
private lemma inv_sub_slitPlane_upper {x₀ : ℝ} {z : ℂ} (him : 0 ≤ z.im) (hne : z ≠ (x₀ : ℂ)) :
    -Complex.I * (z - (x₀ : ℂ)) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff, show (-Complex.I * (z - (x₀ : ℂ))).re = z.im by simp,
    show (-Complex.I * (z - (x₀ : ℂ))).im = x₀ - z.re by simp]
  rcases eq_or_lt_of_le him with h0 | hpos
  · exact Or.inr fun h ↦ hne (Complex.ext (by simp; linarith) (by simp [← h0]))
  · exact Or.inl hpos
private lemma inv_sub_slitPlane_lower {x₀ : ℝ} {z : ℂ} (him : z.im ≤ 0) (hne : z ≠ (x₀ : ℂ)) :
    Complex.I * (z - (x₀ : ℂ)) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff, show (Complex.I * (z - (x₀ : ℂ))).re = -z.im by simp,
    show (Complex.I * (z - (x₀ : ℂ))).im = z.re - x₀ by simp]
  rcases eq_or_lt_of_le him with h0 | hneg
  · exact Or.inr fun h ↦ hne (Complex.ext (by simp; linarith) (by simp [h0]))
  · exact Or.inl (by linarith)
private lemma integral_inv_sub_comp_eq_sub {x₀ a b : ℝ} {γ γ' : ℝ → ℂ} (s : ℂ) (hs : s ≠ 0)
    (hγ : ∀ t ∈ uIcc a b, HasDerivAt γ (γ' t) t) (hγ' : ContinuousOn γ' (uIcc a b))
    (hslit : ∀ t ∈ uIcc a b, s * (γ t - (x₀ : ℂ)) ∈ Complex.slitPlane) :
    (∫ t in a..b, (γ t - (x₀ : ℂ))⁻¹ * γ' t) =
      Complex.log (s * (γ b - (x₀ : ℂ))) - Complex.log (s * (γ a - (x₀ : ℂ))) := by
  have hne : ∀ t ∈ uIcc a b, γ t - (x₀ : ℂ) ≠ 0 := fun t ht h0 ↦
    Complex.zero_notMem_slitPlane (by simpa [h0] using hslit t ht)
  have hγc : ContinuousOn γ (uIcc a b) := fun t ht ↦ (hγ t ht).continuousAt.continuousWithinAt
  have hderiv : ∀ t ∈ uIcc a b,
      HasDerivAt (fun u ↦ Complex.log (s * (γ u - (x₀ : ℂ)))) ((γ t - (x₀ : ℂ))⁻¹ * γ' t) t :=
    fun t ht ↦ (((hγ t ht).sub_const (x₀ : ℂ) |>.const_mul s).clog_real (hslit t ht)).congr_deriv
      (by field_simp [hs, hne t ht])
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (((hγc.sub continuousOn_const).inv₀ hne).mul hγ').intervalIntegrable
private abbrev singularRealSum (x₀ r R δ : ℝ) : ℂ :=
  if 0 < x₀ then (∫ x in (-R)..(-r), ((x : ℂ) - (x₀ : ℂ))⁻¹) +
      (∫ x in r..(x₀ - δ), ((x : ℂ) - (x₀ : ℂ))⁻¹) + (∫ x in (x₀ + δ)..R, ((x : ℂ) - (x₀ : ℂ))⁻¹)
  else (∫ x in (-R)..(x₀ - δ), ((x : ℂ) - (x₀ : ℂ))⁻¹) +
      (∫ x in (x₀ + δ)..(-r), ((x : ℂ) - (x₀ : ℂ))⁻¹) + (∫ x in r..R, ((x : ℂ) - (x₀ : ℂ))⁻¹)
private abbrev invSubArc (x₀ ρ φ : ℝ) : ℂ :=
  ((ρ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) - (x₀ : ℂ))⁻¹ *
    (Complex.I * ((ρ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))))
private lemma singular_real_telescoping {x₀ r R δ : ℝ} (s : ℂ) (hs : s ≠ 0) (hr0 : 0 < r)
    (hrx : r < |x₀|) (hδ0 : 0 < δ) (hδ1 : δ < |x₀| - r) (hδ2 : δ < R - |x₀|)
    (hslit : ∀ x : ℝ, x ≠ x₀ → s * ((x : ℂ) - (x₀ : ℂ)) ∈ Complex.slitPlane) :
    singularRealSum x₀ r R δ =
      Complex.log (s * (((-r : ℝ) : ℂ) - (x₀ : ℂ))) -
      Complex.log (s * (((-R : ℝ) : ℂ) - (x₀ : ℂ))) +
      Complex.log (s * ((R : ℂ) - (x₀ : ℂ))) - Complex.log (s * ((r : ℂ) - (x₀ : ℂ))) +
      Complex.log (s * (((x₀ - δ : ℝ) : ℂ) - (x₀ : ℂ))) -
      Complex.log (s * (((x₀ + δ : ℝ) : ℂ) - (x₀ : ℂ))) := by
  have hreal : ∀ {a b : ℝ}, a ≤ b → x₀ ∉ Icc a b →
      (∫ x in a..b, ((x : ℂ) - (x₀ : ℂ))⁻¹) =
        Complex.log (s * ((b : ℂ) - (x₀ : ℂ))) - Complex.log (s * ((a : ℂ) - (x₀ : ℂ))) :=
    fun hab hnot ↦ by
      simpa [mul_one] using integral_inv_sub_comp_eq_sub (γ := fun t : ℝ ↦ (t : ℂ)) (γ' :=
        fun _ ↦ 1) s hs (fun t _ ↦ Complex.ofRealCLM.hasDerivAt) continuousOn_const fun x hx ↦
          hslit x fun heq ↦ hnot (heq ▸ (uIcc_of_le hab ▸ hx))
  dsimp only [singularRealSum]; split_ifs with hpos
  · rw [abs_of_pos hpos] at hrx hδ1 hδ2
    rw [hreal (by linarith) (fun h ↦ by linarith [h.2]),
      hreal (by linarith) (fun h ↦ by linarith [h.2]),
      hreal (by linarith) (fun h ↦ by linarith [h.1])]; ring
  · have hneg : x₀ < 0 :=
      lt_of_le_of_ne (not_lt.mp hpos) fun h0 ↦ by rw [h0, abs_zero] at hrx; linarith
    rw [abs_of_neg hneg] at hrx hδ1 hδ2
    rw [hreal (by linarith) (fun h ↦ by linarith [h.2]),
      hreal (by linarith) (fun h ↦ by linarith [h.1]),
      hreal (by linarith) (fun h ↦ by linarith [h.1])]; ring
private lemma singular_arc_eq_sub {x₀ ρ a b : ℝ} (s : ℂ) (hs : s ≠ 0)
    (hslit : ∀ φ ∈ uIcc a b,
      s * ((ρ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) - (x₀ : ℂ)) ∈ Complex.slitPlane) :
    (∫ φ in a..b, invSubArc x₀ ρ φ) =
      Complex.log (s * ((ρ : ℂ) * Complex.exp (Complex.I * (b : ℂ)) - (x₀ : ℂ))) -
      Complex.log (s * ((ρ : ℂ) * Complex.exp (Complex.I * (a : ℂ)) - (x₀ : ℂ))) :=
  integral_inv_sub_comp_eq_sub s hs (fun t _ ↦ by
      have h1 : HasDerivAt (fun u : ℝ ↦ Complex.I * (u : ℂ)) Complex.I t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul Complex.I
      exact (((Complex.hasDerivAt_exp _).comp t h1).const_mul (ρ : ℂ)).congr_deriv (by ring))
    (continuous_const.mul (continuous_const.mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))).continuousOn
    hslit
private lemma singular_outer_upper {x₀ r R δ : ℝ} (hr0 : 0 < r) (hrx : r < |x₀|)
    (hxR : |x₀| < R) (hδ0 : 0 < δ) (hδ1 : δ < |x₀| - r) (hδ2 : δ < R - |x₀|) :
    singularRealSum x₀ r R δ + (∫ φ in (0 : ℝ)..Real.pi, invSubArc x₀ R φ) -
      (∫ φ in (0 : ℝ)..Real.pi, invSubArc x₀ r φ) = (Real.pi : ℂ) * Complex.I := by
  have hs : -Complex.I ≠ 0 := neg_ne_zero.mpr Complex.I_ne_zero
  have harc : ∀ {ρ : ℝ}, 0 < ρ → ρ ≠ |x₀| → (∫ φ in (0 : ℝ)..Real.pi, invSubArc x₀ ρ φ) =
      Complex.log (-Complex.I * (((-ρ : ℝ) : ℂ) - (x₀ : ℂ))) -
      Complex.log (-Complex.I * ((ρ : ℂ) - (x₀ : ℂ))) := fun {ρ} hρ hρx ↦ by
    simpa [Complex.exp_zero, mul_comm Complex.I, Complex.exp_pi_mul_I] using
      singular_arc_eq_sub (x₀ := x₀) (ρ := ρ) (a := 0) (b := Real.pi) (-Complex.I) hs fun φ hφ ↦ by
        rw [uIcc_of_le Real.pi_pos.le] at hφ; obtain ⟨hn, hi⟩ := circle_pt_norm_im hρ φ
        exact inv_sub_slitPlane_upper
          (hi ▸ mul_nonneg hρ.le (Real.sin_nonneg_of_nonneg_of_le_pi hφ.1 hφ.2))
          fun heq ↦ hρx (by rw [← hn, congrArg norm heq, Complex.norm_real, Real.norm_eq_abs])
  rw [singular_real_telescoping (-Complex.I) hs hr0 hrx hδ0 hδ1 hδ2 fun x hne ↦
      inv_sub_slitPlane_upper (by simp) (Complex.ofReal_injective.ne hne),
    harc (hr0.trans (hrx.trans hxR)) hxR.ne', harc hr0 hrx.ne,
    show -Complex.I * (((x₀ - δ : ℝ) : ℂ) - (x₀ : ℂ)) = (δ : ℂ) * Complex.I by push_cast; ring,
    show -Complex.I * (((x₀ + δ : ℝ) : ℂ) - (x₀ : ℂ)) = -((δ : ℂ) * Complex.I) by push_cast; ring]
  linear_combination log_pos_I_sub_log_neg_I hδ0
private lemma singular_outer_lower {x₀ r R δ : ℝ} (hr0 : 0 < r) (hrx : r < |x₀|)
    (hxR : |x₀| < R) (hδ0 : 0 < δ) (hδ1 : δ < |x₀| - r) (hδ2 : δ < R - |x₀|) :
    -singularRealSum x₀ r R δ + (∫ φ in (-Real.pi)..0, invSubArc x₀ R φ) -
      (∫ φ in (-Real.pi)..0, invSubArc x₀ r φ) = (Real.pi : ℂ) * Complex.I := by
  have harc : ∀ {ρ : ℝ}, 0 < ρ → ρ ≠ |x₀| → (∫ φ in (-Real.pi)..0, invSubArc x₀ ρ φ) =
      Complex.log (Complex.I * ((ρ : ℂ) - (x₀ : ℂ))) -
      Complex.log (Complex.I * (((-ρ : ℝ) : ℂ) - (x₀ : ℂ))) := fun {ρ} hρ hρx ↦ by
    have hexp_npi : Complex.exp (-(Complex.I * (Real.pi : ℂ))) = -1 := by
      rw [Complex.exp_neg, mul_comm Complex.I, Complex.exp_pi_mul_I, inv_neg, inv_one]
    simpa [Complex.exp_zero, hexp_npi] using
      singular_arc_eq_sub (x₀ := x₀) (ρ := ρ) (a := -Real.pi) (b := 0) Complex.I Complex.I_ne_zero
        fun φ hφ ↦ by
          rw [uIcc_of_le (neg_nonpos.mpr Real.pi_pos.le)] at hφ
          obtain ⟨hn, hi⟩ := circle_pt_norm_im hρ φ
          exact inv_sub_slitPlane_lower (hi ▸ mul_nonpos_of_nonneg_of_nonpos hρ.le
              (Real.sin_nonpos_of_nonpos_of_neg_pi_le hφ.2 hφ.1))
            fun heq ↦ hρx (by rw [← hn, congrArg norm heq, Complex.norm_real, Real.norm_eq_abs])
  rw [singular_real_telescoping Complex.I Complex.I_ne_zero hr0 hrx hδ0 hδ1 hδ2 fun x hne ↦
      inv_sub_slitPlane_lower (by simp) (Complex.ofReal_injective.ne hne),
    harc (hr0.trans (hrx.trans hxR)) hxR.ne', harc hr0 hrx.ne,
    show Complex.I * (((x₀ + δ : ℝ) : ℂ) - (x₀ : ℂ)) = (δ : ℂ) * Complex.I by push_cast; ring,
    show Complex.I * (((x₀ - δ : ℝ) : ℂ) - (x₀ : ℂ)) = -((δ : ℂ) * Complex.I) by push_cast; ring]
  linear_combination log_pos_I_sub_log_neg_I hδ0
private lemma continuous_joukowskyArc_pv (tb : TightBindingImpurity) {lam_n : ℂ} {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρn : ρ ≠ ‖lam_n‖) (t ℏ : ℝ) :
    Continuous (fun φ : ℝ ↦ joukowskyArcIntegrand tb lam_n t ℏ ρ φ) := by
  rw [show (fun φ : ℝ ↦ joukowskyArcIntegrand tb lam_n t ℏ ρ φ) = fun φ : ℝ ↦
      joukowskyModeIntegrand tb lam_n ((ρ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) t ℏ *
        (Complex.I * ((ρ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) from
    funext fun φ ↦ joukowskyArcIntegrand_def tb lam_n t ℏ ρ φ]
  have hc : Continuous (fun φ : ℝ ↦ (ρ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) :=
    continuous_const.mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  refine (continuous_iff_continuousAt.mpr fun φ ↦ ContinuousAt.comp
    (g := fun z : ℂ ↦ joukowskyModeIntegrand tb lam_n z t ℏ) (joukowskyModeIntegrand_diffAt_pv tb
      (norm_ne_zero_iff.mp (by rw [(circle_pt_norm_im hρ0 φ).1]; exact hρ0.ne'))
      (fun h ↦ hρn (by rw [← (circle_pt_norm_im hρ0 φ).1, congrArg norm h])) t ℏ).continuousAt
    hc.continuousAt).mul (continuous_const.mul hc)
private lemma circleIntegral_split_pv (tb : TightBindingImpurity) {lam_n : ℂ} {r : ℝ}
    (hr0 : 0 < r) (hrn : r ≠ ‖lam_n‖) (t ℏ : ℝ) :
    (∮ lam in C(0, r), joukowskyModeIntegrand tb lam_n lam t ℏ) =
      (∫ φ in (-Real.pi)..0, joukowskyArcIntegrand tb lam_n t ℏ r φ) +
        (∫ φ in (0 : ℝ)..Real.pi, joukowskyArcIntegrand tb lam_n t ℏ r φ) := by
  have hcont := continuous_joukowskyArc_pv tb hr0 hrn t ℏ
  have hper : Function.Periodic (fun φ : ℝ ↦ joukowskyArcIntegrand tb lam_n t ℏ r φ)
      (2 * Real.pi) := fun φ ↦ by
    simp only [joukowskyArcIntegrand_def]
    rw [Complex.ofReal_add, mul_add, Complex.exp_add,
      show Complex.I * ((2 * Real.pi : ℝ) : ℂ) = 2 * Real.pi * Complex.I by push_cast; ring,
      Complex.exp_two_pi_mul_I, mul_one]
  have hshift := hper.intervalIntegral_add_eq (0 : ℝ) (-Real.pi)
  rw [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at hshift
  rw [show (∮ lam in C(0, r), joukowskyModeIntegrand tb lam_n lam t ℏ) =
      ∫ φ in (0 : ℝ)..(2 * Real.pi), joukowskyArcIntegrand tb lam_n t ℏ r φ from
    intervalIntegral.integral_congr fun φ _ ↦ by
      rw [deriv_circleMap, show circleMap 0 r φ = (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) by
        simp only [circleMap, zero_add, mul_comm Complex.I], smul_eq_mul,
        joukowskyArcIntegrand_def]; ring, hshift]
  exact (intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (-Real.pi) 0) (hcont.intervalIntegrable 0 Real.pi)).symm
private lemma norm_eq_abs_re_of_im_zero {z : ℂ} (him : z.im = 0) : ‖z‖ = |z.re| :=
  (congrArg norm (Complex.ext rfl (by simp [him]) : z = (z.re : ℂ))).trans
    (by rw [Complex.norm_real, Real.norm_eq_abs])
private lemma pv_real_axis_decomp (tb : TightBindingImpurity) {lam_n : ℂ}
    (hlamn : lam_n ≠ 0) (him0 : lam_n.im = 0) {ε r R δ : ℝ}
    (hε0 : 0 < ε) (hεr : ε < r) (hrn : r < ‖lam_n‖)
    (hδ0 : 0 < δ) (hδ1 : δ < ‖lam_n‖ - r) (hδ2 : δ < R - ‖lam_n‖) (t ℏ : ℝ) :
    let g := dslope (fun w ↦ joukowskyNum tb lam_n w t ℏ) lam_n
    let c := joukowskyNum tb lam_n lam_n t ℏ; let x₀ := lam_n.re
    realAxisModePVIntegral tb lam_n t ℏ ε R δ + (∫ x in (x₀ - δ)..(x₀ + δ), g (x : ℂ)) =
      (∫ x in (-r)..(-ε), joukowskyModeIntegrand tb lam_n (x : ℂ) t ℏ) +
      (∫ x in ε..r, joukowskyModeIntegrand tb lam_n (x : ℂ) t ℏ) +
      (∫ x in (-R)..(-r), g (x : ℂ)) + (∫ x in r..R, g (x : ℂ)) +
      c * singularRealSum x₀ r R δ := by
  intro g c x₀; have hlam_eq : lam_n = (x₀ : ℂ) := Complex.ext rfl (by simp [him0])
  have hnorm_eq : ‖lam_n‖ = |x₀| := norm_eq_abs_re_of_im_zero him0
  have hint_g : ∀ (a b : ℝ), a ≤ b → (0 : ℝ) ∉ Icc a b →
      IntervalIntegrable (fun x : ℝ ↦ g (x : ℂ)) MeasureTheory.volume a b := fun a b hab h0 ↦
    ContinuousOn.intervalIntegrable fun x hx ↦ ((dslope_joukowskyNum_diffAt tb hlamn
      (Complex.ofReal_ne_zero.mpr fun h ↦ h0 (h ▸ (uIcc_of_le hab ▸ hx))) t ℏ).continuousAt.comp
      Complex.continuous_ofReal.continuousAt).continuousWithinAt
  have hint_f : ∀ (a b : ℝ), a ≤ b → (0 : ℝ) ∉ Icc a b → x₀ ∉ Icc a b →
      IntervalIntegrable (fun x : ℝ ↦ joukowskyModeIntegrand tb lam_n (x : ℂ) t ℏ)
        MeasureTheory.volume a b := fun a b hab h0 hx0 ↦
    ContinuousOn.intervalIntegrable fun x hx ↦ ((joukowskyModeIntegrand_diffAt_pv tb
      (Complex.ofReal_ne_zero.mpr fun h ↦ h0 (h ▸ (uIcc_of_le hab ▸ hx)))
      (fun h ↦ hx0 (Complex.ofReal_injective (h.trans hlam_eq) ▸ (uIcc_of_le hab ▸ hx)))
      t ℏ).continuousAt.comp Complex.continuous_ofReal.continuousAt).continuousWithinAt
  have hsplit : ∀ (a b : ℝ), a ≤ b → (0 : ℝ) ∉ Icc a b → x₀ ∉ Icc a b →
      (∫ x in a..b, joukowskyModeIntegrand tb lam_n (x : ℂ) t ℏ) =
        (∫ x in a..b, g (x : ℂ)) + c * (∫ x in a..b, ((x : ℂ) - (x₀ : ℂ))⁻¹) :=
    fun a b hab h0 hx0 ↦ by
      have hsi : IntervalIntegrable (fun x : ℝ ↦ c * ((x : ℂ) - (x₀ : ℂ))⁻¹)
          MeasureTheory.volume a b := ContinuousOn.intervalIntegrable (continuousOn_const.mul
        ((Complex.continuous_ofReal.continuousOn.sub continuousOn_const).inv₀ fun x hx h ↦
          hx0 (Complex.ofReal_injective (sub_eq_zero.mp h) ▸ (uIcc_of_le hab ▸ hx))))
      rw [← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (hint_g a b hab h0) hsi]
      exact intervalIntegral.integral_congr fun x hx ↦ by
        have hx' : x ∈ Icc a b := uIcc_of_le hab ▸ hx
        simpa [g, c, hlam_eq] using joukowskyModeIntegrand_eq_dslope_add tb hlamn
          (Complex.ofReal_ne_zero.mpr fun h ↦ h0 (h ▸ hx'))
          (fun h ↦ hx0 (Complex.ofReal_injective (h.trans hlam_eq) ▸ hx')) t ℏ
  have hmerge : ∀ (a b : ℝ), a ≤ x₀ - δ → x₀ + δ ≤ b → (0 : ℝ) ∉ Icc a b →
      (∫ x in a..(x₀ - δ), g (x : ℂ)) + (∫ x in (x₀ - δ)..(x₀ + δ), g (x : ℂ)) +
        (∫ x in (x₀ + δ)..b, g (x : ℂ)) = ∫ x in a..b, g (x : ℂ) := fun a b ha hb h0 ↦ by
    rw [intervalIntegral.integral_add_adjacent_intervals
        (hint_g a (x₀ - δ) ha fun h ↦ h0 ⟨h.1, h.2.trans (by linarith)⟩)
        (hint_g (x₀ - δ) (x₀ + δ) (by linarith) fun h ↦ h0 ⟨ha.trans h.1, h.2.trans hb⟩),
      intervalIntegral.integral_add_adjacent_intervals
        (hint_g a (x₀ + δ) (by linarith) fun h ↦ h0 ⟨h.1, h.2.trans hb⟩)
        (hint_g (x₀ + δ) b hb fun h ↦ h0 ⟨(by linarith : a ≤ x₀ + δ).trans h.1, h.2⟩)]
  rw [realAxisModePVIntegral_def, ite_eq_right_iff.mpr fun h ↦ (h him0).elim]
  dsimp only [singularRealSum]; split_ifs with hpos
  · rw [hnorm_eq, abs_of_pos hpos] at hrn hδ1 hδ2
    have hL := (intervalIntegral.integral_add_adjacent_intervals
      (hint_f (-R) (-r) (by linarith) (fun h ↦ by linarith [h.2]) (fun h ↦ by linarith [h.2]))
      (hint_f (-r) (-ε) (by linarith) (fun h ↦ by linarith [h.2]) (fun h ↦ by linarith [h.2]))).symm
    have hR := (intervalIntegral.integral_add_adjacent_intervals
      (hint_f ε r hεr.le (fun h ↦ by linarith [h.1]) (fun h ↦ by linarith [h.2]))
      (hint_f r (x₀ - δ) (by linarith) (fun h ↦ by linarith [h.1])
        (fun h ↦ by linarith [h.2]))).symm
    change ((∫ x in (-R)..(-ε), _) + (∫ x in ε..(x₀ - δ), _) + (∫ x in (x₀ + δ)..R, _)) + _ = _
    rw [hL, hR,
      hsplit (-R) (-r) (by linarith) (fun h ↦ by linarith [h.2]) (fun h ↦ by linarith [h.2]),
      hsplit r (x₀ - δ) (by linarith) (fun h ↦ by linarith [h.1]) (fun h ↦ by linarith [h.2]),
      hsplit (x₀ + δ) R (by linarith) (fun h ↦ by linarith [h.1]) (fun h ↦ by linarith [h.1])]
    linear_combination hmerge r R (by linarith) (by linarith) (fun h ↦ by linarith [h.1])
  · have hneg : x₀ < 0 := lt_of_le_of_ne (not_lt.mp hpos) fun h0 ↦ by
      rw [hnorm_eq, h0, abs_zero] at hrn; linarith
    rw [hnorm_eq, abs_of_neg hneg] at hrn hδ1 hδ2
    have hL := (intervalIntegral.integral_add_adjacent_intervals
      (hint_f (x₀ + δ) (-r) (by linarith) (fun h ↦ by linarith [h.2]) (fun h ↦ by linarith [h.1]))
      (hint_f (-r) (-ε) (by linarith) (fun h ↦ by linarith [h.2]) (fun h ↦ by linarith [h.1]))).symm
    have hR := (intervalIntegral.integral_add_adjacent_intervals
      (hint_f ε r hεr.le (fun h ↦ by linarith [h.1]) (fun h ↦ by linarith [h.1]))
      (hint_f r R (by linarith) (fun h ↦ by linarith [h.1]) (fun h ↦ by linarith [h.1]))).symm
    change ((∫ x in (-R)..(x₀ - δ), _) + (∫ x in (x₀ + δ)..(-ε), _) + (∫ x in ε..R, _)) + _ = _
    rw [hL, hR,
      hsplit (-R) (x₀ - δ) (by linarith) (fun h ↦ by linarith [h.2]) (fun h ↦ by linarith [h.2]),
      hsplit (x₀ + δ) (-r) (by linarith) (fun h ↦ by linarith [h.2]) (fun h ↦ by linarith [h.1]),
      hsplit r R (by linarith) (fun h ↦ by linarith [h.1]) (fun h ↦ by linarith [h.1])]
    linear_combination hmerge (-R) (-r) (by linarith) (by linarith) (fun h ↦ by linarith [h.2])
private lemma arc_decomp_dslope (tb : TightBindingImpurity) {lam_n : ℂ}
    (hlamn : lam_n ≠ 0) (him0 : lam_n.im = 0) {ρ a b : ℝ} (hρ0 : 0 < ρ) (hρn : ρ ≠ ‖lam_n‖)
    (t ℏ : ℝ) :
    let g := dslope (fun w ↦ joukowskyNum tb lam_n w t ℏ) lam_n
    let c := joukowskyNum tb lam_n lam_n t ℏ; let x₀ := lam_n.re
    (∫ φ in a..b, joukowskyArcIntegrand tb lam_n t ℏ ρ φ) =
      (∫ φ in a..b, g ((ρ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) *
        (Complex.I * ((ρ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))))) +
      c * (∫ φ in a..b, invSubArc x₀ ρ φ) := by
  intro g c x₀; have hlam_eq : lam_n = (x₀ : ℂ) := Complex.ext rfl (by simp [him0])
  have hc : Continuous (fun φ : ℝ ↦ (ρ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) :=
    continuous_const.mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  have hne0 : ∀ φ : ℝ, (ρ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) ≠ 0 :=
    fun φ ↦ norm_ne_zero_iff.mp (by rw [(circle_pt_norm_im hρ0 φ).1]; exact hρ0.ne')
  have hnelam : ∀ φ : ℝ, (ρ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) ≠ lam_n :=
    fun φ h ↦ hρn (by rw [← (circle_pt_norm_im hρ0 φ).1, congrArg norm h])
  have hgi : IntervalIntegrable (fun φ : ℝ ↦ g ((ρ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) *
      (Complex.I * ((ρ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))))) MeasureTheory.volume a b :=
    ((continuous_iff_continuousAt.mpr fun φ ↦ ContinuousAt.comp (g := g)
      (dslope_joukowskyNum_diffAt tb hlamn (hne0 φ) t ℏ).continuousAt hc.continuousAt).mul
      (continuous_const.mul hc)).intervalIntegrable a b
  have hsi : IntervalIntegrable
      (fun φ : ℝ ↦ c * (((ρ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) - (x₀ : ℂ))⁻¹ *
        (Complex.I * ((ρ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))))) MeasureTheory.volume a b :=
    (continuous_const.mul (((hc.sub continuous_const).inv₀ fun φ h ↦
      hnelam φ (hlam_eq ▸ sub_eq_zero.mp h)).mul (continuous_const.mul hc))).intervalIntegrable a b
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hgi hsi]
  refine intervalIntegral.integral_congr fun φ _ ↦ ?_
  rw [joukowskyArcIntegrand_def,
    joukowskyModeIntegrand_eq_dslope_add tb hlamn (hne0 φ) (hnelam φ) t ℏ, ← hlam_eq]
  dsimp only [g, c]; ring
private lemma joukowskyNum_mul_pi_I (tb : TightBindingImpurity) {lam_n : ℂ}
    (hlamn : lam_n ≠ 0) (t ℏ : ℝ) :
    joukowskyNum tb lam_n lam_n t ℏ * ((Real.pi : ℂ) * Complex.I) =
      -(1 / 2 : ℂ) * joukowskyPoleResidue tb lam_n t ℏ := by
  rw [joukowskyNum_at_pole tb hlamn t ℏ]
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, Complex.I_ne_zero]
private lemma pv_tendsto_of_eq_sub_dslope (tb : TightBindingImpurity) {lam_n L : ℂ}
    (hlamn : lam_n ≠ 0) (him : lam_n.im = 0) {ε r R : ℝ} (hε0 : 0 < ε) (hεr : ε < r)
    (hrn : r < ‖lam_n‖) (hnR : ‖lam_n‖ < R) (t ℏ : ℝ)
    (heq : ∀ δ : ℝ, 0 < δ → δ < ‖lam_n‖ - r → δ < R - ‖lam_n‖ →
      L - (∫ x in (lam_n.re - δ)..(lam_n.re + δ),
        dslope (fun w ↦ joukowskyNum tb lam_n w t ℏ) lam_n (x : ℂ)) =
      realAxisModePVIntegral tb lam_n t ℏ ε R δ) :
    Tendsto (fun δ ↦ realAxisModePVIntegral tb lam_n t ℏ ε R δ) (𝓝[>] (0 : ℝ))
        (𝓝 (realAxisModePV tb lam_n t ℏ ε R)) ∧
      realAxisModePV tb lam_n t ℏ ε R = L := by
  let δ₀ : ℝ := min (‖lam_n‖ - r) (R - ‖lam_n‖)
  have hδ₀ : 0 < δ₀ := lt_min (by linarith) (by linarith)
  have hcont : ContinuousOn (fun x : ℝ ↦
      dslope (fun w ↦ joukowskyNum tb lam_n w t ℏ) lam_n (x : ℂ))
      (Icc (lam_n.re - δ₀ / 2) (lam_n.re + δ₀ / 2)) := fun x hx ↦ by
    have hlt : δ₀ / 2 < |lam_n.re| := by
      have h1 : δ₀ ≤ ‖lam_n‖ - r := min_le_left _ _
      linarith [norm_eq_abs_re_of_im_zero him, hε0.trans hεr]
    have hx_ne : x ≠ 0 := fun h0 ↦ by
      rw [h0] at hx; rcases le_total 0 lam_n.re with h | h
      · rw [abs_of_nonneg h] at hlt; linarith [hx.1]
      · rw [abs_of_nonpos h] at hlt; linarith [hx.2]
    exact ((dslope_joukowskyNum_diffAt tb hlamn (Complex.ofReal_ne_zero.mpr hx_ne)
      t ℏ).continuousAt.comp Complex.continuous_ofReal.continuousAt).continuousWithinAt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  have hsymm : Tendsto (fun δ : ℝ ↦ ∫ x in (lam_n.re - δ)..(lam_n.re + δ),
      dslope (fun w ↦ joukowskyNum tb lam_n w t ℏ) lam_n (x : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (by
        simpa using (((continuous_id.const_mul (2 : ℝ)).const_mul (max M 0)).continuousAt.tendsto
          |>.mono_left nhdsWithin_le_nhds :
          Tendsto (fun δ : ℝ ↦ max M 0 * (2 * δ)) (𝓝[>] (0 : ℝ)) (𝓝 (max M 0 * (2 * 0))))))
    filter_upwards [Ioo_mem_nhdsGT (half_pos hδ₀)] with δ ⟨hδp, hδlt⟩
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := lam_n.re - δ)
      (b := lam_n.re + δ) (C := max M 0) fun x hx ↦ by
        rw [uIoc_of_le (by linarith)] at hx
        exact (hM x ⟨by linarith [hx.1], by linarith [hx.2]⟩).trans (le_max_left _ _)
    simpa [show (lam_n.re + δ) - (lam_n.re - δ) = 2 * δ by ring,
      abs_of_pos (by linarith : 0 < 2 * δ)] using hbd
  have htend_L : Tendsto (fun δ ↦ realAxisModePVIntegral tb lam_n t ℏ ε R δ)
      (𝓝[>] (0 : ℝ)) (𝓝 L) := by
    have hsub := tendsto_const_nhds (x := L) |>.sub hsymm
    rw [sub_zero] at hsub; refine hsub.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hδ₀] with δ ⟨hδp, hδlt⟩
    exact heq δ hδp (hδlt.trans_le (min_le_left _ _)) (hδlt.trans_le (min_le_right _ _))
  have hlim : realAxisModePV tb lam_n t ℏ ε R = L := htend_L.limUnder_eq
  exact ⟨hlim ▸ htend_L, hlim⟩
/-- **General Cauchy Residue Contour Deformation for `t > 0` (`Fig. 17(a)`, `eqG10`)**:
valid for ANY nonzero pole `λ_n` (including real-axis bound and anti-bound poles `Im λ_n = 0`),
yielding a full residue for `Im λ_n > 0`, a half-residue `(1 / 2) Res(λ_n)` for `Im λ_n = 0`,
and zero residue for `Im λ_n < 0`, together with convergence of the Cauchy principal value. -/
theorem circleIntegral_joukowskyModeIntegrand_deform_upper_pv (tb : TightBindingImpurity)
    {lam_n : ℂ} (hlamn : lam_n ≠ 0)
    {ε r R : ℝ} (hε0 : 0 < ε) (hεr : ε < r) (hrn : r < ‖lam_n‖) (hnR : ‖lam_n‖ < R) (t ℏ : ℝ) :
    Tendsto (fun δ ↦ realAxisModePVIntegral tb lam_n t ℏ ε R δ) (𝓝[>] (0 : ℝ))
      (𝓝 (realAxisModePV tb lam_n t ℏ ε R)) ∧
    (∮ lam in C(0, r), joukowskyModeIntegrand tb lam_n lam t ℏ) =
      (if 0 < lam_n.im then joukowskyPoleResidue tb lam_n t ℏ
        else if lam_n.im = 0 then (1 / 2 : ℂ) * joukowskyPoleResidue tb lam_n t ℏ else 0) +
      (∫ φ in (-Real.pi)..0, joukowskyArcIntegrand tb lam_n t ℏ ε φ) +
      (∫ φ in (0 : ℝ)..Real.pi, joukowskyArcIntegrand tb lam_n t ℏ R φ) +
      realAxisModePV tb lam_n t ℏ ε R := by
  by_cases him : lam_n.im ≠ 0
  · rw [realAxisModePV_of_im_ne_zero tb him]
    exact ⟨(show (fun δ : ℝ ↦ realAxisModePVIntegral tb lam_n t ℏ ε R δ) =
        fun _ ↦ realAxisModeIntegral tb lam_n t ℏ ε R from
      funext fun δ ↦ by simp [realAxisModePVIntegral_def, him]) ▸ tendsto_const_nhds,
      by simpa only [him, ↓reduceIte] using
        circleIntegral_joukowskyModeIntegrand_deform_upper tb hlamn him hε0 hεr hrn hnR t ℏ⟩
  · push Not at him
    have hr0 : 0 < r := hε0.trans hεr; have hrR : r < R := hrn.trans hnR
    have hnorm_eq : ‖lam_n‖ = |lam_n.re| := norm_eq_abs_re_of_im_zero him
    let L : ℂ := (∮ lam in C(0, r), joukowskyModeIntegrand tb lam_n lam t ℏ) -
      (1 / 2 : ℂ) * joukowskyPoleResidue tb lam_n t ℏ -
      (∫ φ in (-Real.pi)..0, joukowskyArcIntegrand tb lam_n t ℏ ε φ) -
      (∫ φ in (0 : ℝ)..Real.pi, joukowskyArcIntegrand tb lam_n t ℏ R φ)
    have hinner := half_annulus_lower_eq_zero_of_diff
      (f := fun z ↦ joukowskyModeIntegrand tb lam_n z t ℏ) hε0 hεr fun z hz1 hz2 _ ↦
      joukowskyModeIntegrand_diffAt_pv tb (norm_ne_zero_iff.mp (hε0.trans_le hz1).ne')
        (fun h ↦ (hz2.trans_lt hrn).ne (congrArg norm h)) t ℏ
    have hg_out := half_annulus_upper_eq_zero_of_diff
      (f := dslope (fun w ↦ joukowskyNum tb lam_n w t ℏ) lam_n) hr0 hrR fun z hz1 _ _ ↦
      dslope_joukowskyNum_diffAt tb hlamn (norm_ne_zero_iff.mp (hr0.trans_le hz1).ne') t ℏ
    have hcirc := circleIntegral_split_pv tb hr0 hrn.ne t ℏ
    have harcR := arc_decomp_dslope tb hlamn him (hr0.trans hrR) hnR.ne' t ℏ (a := 0) (b := Real.pi)
    have harcr := arc_decomp_dslope tb hlamn him hr0 hrn.ne t ℏ (a := 0) (b := Real.pi)
    obtain ⟨ht, hl⟩ := pv_tendsto_of_eq_sub_dslope tb hlamn him hε0 hεr hrn hnR t ℏ (L := L)
      fun δ hδp hδ1 hδ2 ↦ by
        have hpv := pv_real_axis_decomp tb hlamn him hε0 hεr hrn hδp hδ1 hδ2 t ℏ
        have hsing := singular_outer_upper hr0 (hnorm_eq ▸ hrn) (hnorm_eq ▸ hnR) hδp
          (hnorm_eq ▸ hδ1) (hnorm_eq ▸ hδ2)
        simp only [← joukowskyArcIntegrand_def] at hinner
        dsimp only [L] at hinner hg_out harcR harcr hpv hsing ⊢
        linear_combination -hpv + hinner - hg_out - joukowskyNum tb lam_n lam_n t ℏ * hsing -
          joukowskyNum_mul_pi_I tb hlamn t ℏ - harcR + harcr + hcirc
    exact ⟨ht, by rw [hl]; simp only [him, lt_irrefl, ↓reduceIte]; dsimp only [L]; ring⟩
/-- **General Cauchy Residue Contour Deformation for `t < 0` (`Fig. 17(b)`, `eqG10`)**:
valid for ANY nonzero pole `λ_n` (including real-axis bound and anti-bound poles `Im λ_n = 0`),
yielding a full residue for `Im λ_n < 0`, a half-residue `(1 / 2) Res(λ_n)` for `Im λ_n = 0`,
and zero residue for `Im λ_n > 0`, together with convergence of the Cauchy principal value. -/
theorem circleIntegral_joukowskyModeIntegrand_deform_lower_pv (tb : TightBindingImpurity)
    {lam_n : ℂ} (hlamn : lam_n ≠ 0)
    {ε r R : ℝ} (hε0 : 0 < ε) (hεr : ε < r) (hrn : r < ‖lam_n‖) (hnR : ‖lam_n‖ < R) (t ℏ : ℝ) :
    Tendsto (fun δ ↦ realAxisModePVIntegral tb lam_n t ℏ ε R δ) (𝓝[>] (0 : ℝ))
      (𝓝 (realAxisModePV tb lam_n t ℏ ε R)) ∧
    (∮ lam in C(0, r), joukowskyModeIntegrand tb lam_n lam t ℏ) =
      (if lam_n.im < 0 then joukowskyPoleResidue tb lam_n t ℏ
        else if lam_n.im = 0 then (1 / 2 : ℂ) * joukowskyPoleResidue tb lam_n t ℏ else 0) +
      (∫ φ in (0 : ℝ)..Real.pi, joukowskyArcIntegrand tb lam_n t ℏ ε φ) +
      (∫ φ in (-Real.pi)..0, joukowskyArcIntegrand tb lam_n t ℏ R φ) -
      realAxisModePV tb lam_n t ℏ ε R := by
  by_cases him : lam_n.im ≠ 0
  · rw [realAxisModePV_of_im_ne_zero tb him]
    exact ⟨(show (fun δ : ℝ ↦ realAxisModePVIntegral tb lam_n t ℏ ε R δ) =
        fun _ ↦ realAxisModeIntegral tb lam_n t ℏ ε R from
      funext fun δ ↦ by simp [realAxisModePVIntegral_def, him]) ▸ tendsto_const_nhds,
      by simpa only [him, ↓reduceIte] using
        circleIntegral_joukowskyModeIntegrand_deform_lower tb hlamn him hε0 hεr hrn hnR t ℏ⟩
  · push Not at him
    have hr0 : 0 < r := hε0.trans hεr; have hrR : r < R := hrn.trans hnR
    have hnorm_eq : ‖lam_n‖ = |lam_n.re| := norm_eq_abs_re_of_im_zero him
    let L : ℂ := -(∮ lam in C(0, r), joukowskyModeIntegrand tb lam_n lam t ℏ) +
      (1 / 2 : ℂ) * joukowskyPoleResidue tb lam_n t ℏ +
      (∫ φ in (0 : ℝ)..Real.pi, joukowskyArcIntegrand tb lam_n t ℏ ε φ) +
      (∫ φ in (-Real.pi)..0, joukowskyArcIntegrand tb lam_n t ℏ R φ)
    have hinner := half_annulus_upper_eq_zero_of_diff
      (f := fun z ↦ joukowskyModeIntegrand tb lam_n z t ℏ) hε0 hεr fun z hz1 hz2 _ ↦
      joukowskyModeIntegrand_diffAt_pv tb (norm_ne_zero_iff.mp (hε0.trans_le hz1).ne')
        (fun h ↦ (hz2.trans_lt hrn).ne (congrArg norm h)) t ℏ
    have hg_out := half_annulus_lower_eq_zero_of_diff
      (f := dslope (fun w ↦ joukowskyNum tb lam_n w t ℏ) lam_n) hr0 hrR fun z hz1 _ _ ↦
      dslope_joukowskyNum_diffAt tb hlamn (norm_ne_zero_iff.mp (hr0.trans_le hz1).ne') t ℏ
    have hcirc := circleIntegral_split_pv tb hr0 hrn.ne t ℏ
    have harcR := arc_decomp_dslope tb hlamn him (hr0.trans hrR) hnR.ne' t ℏ (a := -Real.pi) (b :=
      0)
    have harcr := arc_decomp_dslope tb hlamn him hr0 hrn.ne t ℏ (a := -Real.pi) (b := 0)
    obtain ⟨ht, hl⟩ := pv_tendsto_of_eq_sub_dslope tb hlamn him hε0 hεr hrn hnR t ℏ (L := L)
      fun δ hδp hδ1 hδ2 ↦ by
        have hpv := pv_real_axis_decomp tb hlamn him hε0 hεr hrn hδp hδ1 hδ2 t ℏ
        have hsing := singular_outer_lower hr0 (hnorm_eq ▸ hrn) (hnorm_eq ▸ hnR) hδp
          (hnorm_eq ▸ hδ1) (hnorm_eq ▸ hδ2)
        simp only [← joukowskyArcIntegrand_def] at hinner
        dsimp only [L] at hinner hg_out harcR harcr hpv hsing ⊢
        linear_combination -hpv - hinner + hg_out + joukowskyNum tb lam_n lam_n t ℏ * hsing +
          joukowskyNum_mul_pi_I tb hlamn t ℏ + harcR - harcr - hcirc
    exact ⟨ht, by rw [hl]; simp only [him, lt_irrefl, ↓reduceIte]; dsimp only [L]; ring⟩

/-! ### 3. General Operator-Level Contour Deformation (`t > 0` and `t < 0`, Including Real Poles) -/

private def largeAsympPV (tb : TightBindingImpurity) (lam_k : ℂ) (t ℏ R φ : ℝ) : ℂ :=
  let lam : ℂ := (R : ℂ) * Complex.exp (Complex.I * (φ : ℂ))
  (2 * (Real.pi : ℂ))⁻¹ *
    Complex.exp (Complex.I * (tb.W : ℂ) * (t : ℂ) / (ℏ : ℂ) * (lam + lam⁻¹)) * (lam_k * lam)
private lemma exists_inner_radius_pv (tb : TightBindingImpurity) (lam_n : Fin 4 → ℂ)
    (hn0 : ∀ n, lam_n n ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ‖tbBlockOp tb‖ < tb.W * (r⁻¹ - r) ∧ ∀ n, r < ‖lam_n n‖ := by
  let D : ℝ := ‖tbBlockOp tb‖ + tb.W + 1
  have hD : 0 < D := by dsimp only [D]; linarith [norm_nonneg (tbBlockOp tb), tb.hW]
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty fun n : Fin 4 ↦ ‖lam_n n‖
  have hm : 0 < m :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun n _ ↦ norm_pos_iff.mpr (hn0 n)
  let r : ℝ := min (min (1 / 2) (tb.W / (2 * D))) (m / 2)
  have hr0 : 0 < r := lt_min (lt_min (by norm_num) (div_pos tb.hW (by positivity))) (half_pos hm)
  have hr12 : r ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hrH : ‖tbBlockOp tb‖ < tb.W * (r⁻¹ - r) := by
    have h1 : 2 * D * r ≤ tb.W :=
      (le_div_iff₀' (by positivity : 0 < 2 * D)).mp ((min_le_left _ _).trans (min_le_right _ _))
    have hmul : 2 * D ≤ tb.W * r⁻¹ :=
      (by field_simp [hr0.ne'] : 2 * D = (2 * D * r) * r⁻¹).trans_le (by gcongr)
    dsimp only [D] at hmul; nlinarith [norm_nonneg (tbBlockOp tb), tb.hW]
  exact ⟨r, hr0, by linarith, hrH, fun n ↦ ((min_le_right _ _).trans_lt (half_lt_self hm)).trans_le
    (Finset.inf'_le (fun k : Fin 4 ↦ ‖lam_n k‖) (Finset.mem_univ n))⟩
private lemma sum_largeArc_eq_sub_asymp_pv (tb : TightBindingImpurity)
    (lam_n : Fin 4 → ℂ) (Ψ : Fin 4 → (Fin 2 ⊕ Fin 2 → ℂ))
    (hEig : ∀ n, (QuadraticPencil.ofTightBinding tb).matA *ᵥ Ψ n =
      lam_n n • ((QuadraticPencil.ofTightBinding tb).matB *ᵥ Ψ n))
    (hOrth : ∀ m n, Ψ m ⬝ᵥ ((QuadraticPencil.ofTightBinding tb).matB *ᵥ Ψ n) =
      if m = n then 1 else 0)
    {R : ℝ} (hR0 : 0 < R) (hRn : ∀ n, ‖lam_n n‖ < R) (a b t ℏ : ℝ) :
    let ψ : Fin 4 → (Fin 2 → ℂ) := fun n ↦ (QuadraticPencil.matC 2)ᵀ *ᵥ Ψ n
    let P_n : Fin 4 → (SplitHilbert →L[ℂ] SplitHilbert) := fun n ↦
      ContinuousLinearMap.blockOp (matrixToSystemOp (Matrix.vecMulVec (ψ n) (ψ n))) 0 0 0
    (∑ n : Fin 4, (∫ φ in a..b, joukowskyArcIntegrand tb (lam_n n) t ℏ R φ) • P_n n) =
      ∑ n : Fin 4, (∫ φ in a..b, (joukowskyArcIntegrand tb (lam_n n) t ℏ R φ -
        largeAsympPV tb (lam_n n) t ℏ R φ)) • P_n n := by
  dsimp only; set ψ : Fin 4 → (Fin 2 → ℂ) := fun n ↦ (QuadraticPencil.matC 2)ᵀ *ᵥ Ψ n
  set P_n : Fin 4 → (SplitHilbert →L[ℂ] SplitHilbert) := fun n ↦
    ContinuousLinearMap.blockOp (matrixToSystemOp (Matrix.vecMulVec (ψ n) (ψ n))) 0 0 0
  let base : ℝ → ℂ := fun φ ↦ largeAsympPV tb 1 t ℏ R φ
  have hlam_c : Continuous (fun φ : ℝ ↦ (R : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) :=
    continuous_const.mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  have hbase_c : Continuous base :=
    (continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul (hlam_c.add
      (hlam_c.inv₀ fun _ ↦
        mul_ne_zero (Complex.ofReal_ne_zero.mpr hR0.ne') (Complex.exp_ne_zero _)))))).mul
      (continuous_const.mul hlam_c)
  have hzero_P : ∑ n : Fin 4, lam_n n • P_n n = 0 := by
    have hzero :=
      sum_lam_smul_vecMulVec_eq_zero (QuadraticPencil.ofTightBinding tb) lam_n Ψ hEig hOrth
    apply ContinuousLinearMap.ext; intro y; apply WithLp.ofLp_injective 2
    have hfst : ∀ k, (∑ n : Fin 4, lam_n n • matrixToSystemOp (Matrix.vecMulVec (ψ n) (ψ n)))
        (WithLp.ofLp y).1 k = 0 := fun k ↦ by
      have hsum : ∀ v, (∑ n : Fin 4, lam_n n • matrixToSystemOp (Matrix.vecMulVec (ψ n) (ψ n)))
          v k = ((∑ n : Fin 4, lam_n n • Matrix.vecMulVec (ψ n) (ψ n)) *ᵥ WithLp.ofLp v) k :=
        fun v ↦ by
          simp [matrixToSystemOp_apply, Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul,
            mul_add, Finset.sum_add_distrib, mul_assoc]
      rw [hsum, hzero, Matrix.zero_mulVec, Pi.zero_apply]
    have hblk : ∀ s : Finset (Fin 4), ((∑ n ∈ s, lam_n n • P_n n) y) =
        WithLp.toLp 2 ((∑ n ∈ s, lam_n n • matrixToSystemOp (Matrix.vecMulVec (ψ n) (ψ n)))
          (WithLp.ofLp y).1, 0) := fun s ↦ by
      induction s using Finset.cons_induction with
      | empty => apply WithLp.ofLp_injective 2; exact Prod.ext (by simp) rfl
      | cons a s ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons, add_apply, ih]; apply WithLp.ofLp_injective 2
        exact Prod.ext (by simp [P_n, ContinuousLinearMap.blockOp_apply])
          (by simp [P_n, ContinuousLinearMap.blockOp_apply])
    rw [hblk Finset.univ]; exact Prod.ext (WithLp.ofLp_injective 2 (funext hfst)) rfl
  have hcancel : ∑ n : Fin 4, (∫ φ in a..b, lam_n n * base φ) • P_n n = 0 := by
    have h1 : ∀ n : Fin 4, (∫ φ in a..b, lam_n n * base φ) • P_n n =
        (∫ φ in a..b, base φ) • (lam_n n • P_n n) := fun n ↦ by
      rw [intervalIntegral.integral_const_mul, smul_smul, mul_comm]
    rw [Finset.sum_congr rfl fun n _ ↦ h1 n, ← Finset.smul_sum, hzero_P, smul_zero]
  rw [← sub_zero (∑ n : Fin 4, _), ← hcancel, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [← sub_smul, ← intervalIntegral.integral_sub
    ((continuous_joukowskyArc_pv tb hR0 (hRn n).ne' t ℏ).intervalIntegrable a b)
    ((hbase_c.const_mul (lam_n n)).intervalIntegrable a b)]
  exact congrArg (· • P_n n) (intervalIntegral.integral_congr fun φ _ ↦ by
    dsimp only [base, largeAsympPV]; ring)
private lemma feshbachP_timeEvol_contour_deform_pv_aux (tb : TightBindingImpurity)
    (lam_n : Fin 4 → ℂ) (Ψ : Fin 4 → (Fin 2 ⊕ Fin 2 → ℂ))
    (hEig : ∀ n, (QuadraticPencil.ofTightBinding tb).matA *ᵥ Ψ n =
      lam_n n • ((QuadraticPencil.ofTightBinding tb).matB *ᵥ Ψ n))
    (hOrth : ∀ m n, Ψ m ⬝ᵥ ((QuadraticPencil.ofTightBinding tb).matB *ᵥ Ψ n) =
      if m = n then 1 else 0)
    (hn0 : ∀ n, lam_n n ≠ 0) (t ℏ a₁ b₁ a₂ b₂ : ℝ)
    (F : ℝ → ℝ → (SplitHilbert →L[ℂ] SplitHilbert))
    (hsmall : ∀ n : Fin 4, Tendsto (fun ε : ℝ ↦ ∫ φ in a₁..b₁,
      joukowskyArcIntegrand tb (lam_n n) t ℏ ε φ) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hlarge : ∀ n : Fin 4, Tendsto (fun R : ℝ ↦ ∫ φ in a₂..b₂,
      (joukowskyArcIntegrand tb (lam_n n) t ℏ R φ - largeAsympPV tb (lam_n n) t ℏ R φ))
      atTop (𝓝 0))
    (hsplit : ∀ {ε r R : ℝ}, 0 < ε → ε < r → (∀ n, r < ‖lam_n n‖) → (∀ n, ‖lam_n n‖ < R) →
      let ψ : Fin 4 → (Fin 2 → ℂ) := fun n ↦ (QuadraticPencil.matC 2)ᵀ *ᵥ Ψ n
      let P_n : Fin 4 → (SplitHilbert →L[ℂ] SplitHilbert) := fun n ↦
        ContinuousLinearMap.blockOp (matrixToSystemOp (Matrix.vecMulVec (ψ n) (ψ n))) 0 0 0
      ∑ n : Fin 4, (∮ lam in C(0, r), joukowskyModeIntegrand tb (lam_n n) lam t ℏ) • P_n n =
        F ε R +
        (∑ n : Fin 4, (∫ φ in a₁..b₁, joukowskyArcIntegrand tb (lam_n n) t ℏ ε φ) • P_n n) +
        (∑ n : Fin 4, (∫ φ in a₂..b₂, joukowskyArcIntegrand tb (lam_n n) t ℏ R φ) • P_n n)) :
    Tendsto (fun p : ℝ × ℝ ↦ F p.1 p.2) ((𝓝[>] (0 : ℝ)) ×ˢ atTop)
      (𝓝 (feshbachP ∘L timeEvolCLM (tbBlockOp tb) t ℏ ∘L feshbachP)) := by
  let ψ : Fin 4 → (Fin 2 → ℂ) := fun n ↦ (QuadraticPencil.matC 2)ᵀ *ᵥ Ψ n
  let P_n : Fin 4 → (SplitHilbert →L[ℂ] SplitHilbert) := fun n ↦
    ContinuousLinearMap.blockOp (matrixToSystemOp (Matrix.vecMulVec (ψ n) (ψ n))) 0 0 0
  obtain ⟨r, hr0, hr1, hrH, hrlam⟩ := exists_inner_radius_pv tb lam_n hn0
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty fun n : Fin 4 ↦ ‖lam_n n‖
  have hM0 : 0 < M := lt_of_lt_of_le (norm_pos_iff.mpr (hn0 0))
    (Finset.le_sup' (fun n : Fin 4 ↦ ‖lam_n n‖) (Finset.mem_univ 0))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsum4 : ∀ {f : Fin 4 → ℝ × ℝ → ℝ},
      (∀ n, Tendsto (f n) ((𝓝[>] (0 : ℝ)) ×ˢ atTop) (𝓝 0)) →
      Tendsto (fun p ↦ ∑ n : Fin 4, f n p) ((𝓝[>] (0 : ℝ)) ×ˢ atTop) (𝓝 0) := fun hf ↦ by
    simp_rw [Fin.sum_univ_four]; simpa using (((hf 0).add (hf 1)).add (hf 2)).add (hf 3)
  have hbound_t : Tendsto (fun p : ℝ × ℝ ↦
      (∑ n : Fin 4, ‖∫ φ in a₁..b₁, joukowskyArcIntegrand tb (lam_n n) t ℏ p.1 φ‖ * ‖P_n n‖) +
      (∑ n : Fin 4, ‖∫ φ in a₂..b₂, (joukowskyArcIntegrand tb (lam_n n) t ℏ p.2 φ -
        largeAsympPV tb (lam_n n) t ℏ p.2 φ)‖ * ‖P_n n‖))
      ((𝓝[>] (0 : ℝ)) ×ˢ atTop) (𝓝 0) := by
    simpa only [add_zero] using (hsum4 fun n ↦ by
        simpa [zero_mul] using ((hsmall n).norm.comp tendsto_fst).mul_const ‖P_n n‖).add
      (hsum4 fun n ↦ by
        simpa [zero_mul] using ((hlarge n).norm.comp tendsto_snd).mul_const ‖P_n n‖)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hbound_t
  filter_upwards [tendsto_fst.eventually (Ioo_mem_nhdsGT hr0),
    tendsto_snd.eventually (eventually_gt_atTop M)] with p ⟨hε0, hεr⟩ hMR
  have hRn : ∀ n : Fin 4, ‖lam_n n‖ < p.2 := fun n ↦
    lt_of_le_of_lt (Finset.le_sup' (fun k : Fin 4 ↦ ‖lam_n k‖) (Finset.mem_univ n)) hMR
  have hT := feshbachP_timeEvol_eq_eq1180 tb lam_n Ψ hEig hOrth hn0 hr0 hr1 hrH hrlam t ℏ
  have hlg := sum_largeArc_eq_sub_asymp_pv tb lam_n Ψ hEig hOrth (hM0.trans hMR) hRn a₂ b₂ t ℏ
  have heq : feshbachP ∘L timeEvolCLM (tbBlockOp tb) t ℏ ∘L feshbachP = F p.1 p.2 +
      ((∑ n : Fin 4, (∫ φ in a₁..b₁, joukowskyArcIntegrand tb (lam_n n) t ℏ p.1 φ) • P_n n) +
       (∑ n : Fin 4, (∫ φ in a₂..b₂, (joukowskyArcIntegrand tb (lam_n n) t ℏ p.2 φ -
          largeAsympPV tb (lam_n n) t ℏ p.2 φ)) • P_n n)) := by
    dsimp only [P_n, ψ]; rw [hT, hsplit hε0 hεr hrlam hRn, hlg, add_assoc]
  rw [heq, sub_add_cancel_left, norm_neg]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun n _ ↦ norm_smul _ _))
    ((norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun n _ ↦ norm_smul _ _)))
/-- **General Operator-Level Cauchy Contour Deformation for `t > 0` (`Fig. 17(a)`, `eqG10`)**:
valid for ANY nonzero eigenmodes (including real-axis bound and anti-bound states `Im λ_n = 0`),
giving full residues for `Im λ_n > 0` and half-residues `(1 / 2) Res(λ_n)` for `Im λ_n = 0` plus
the Cauchy principal-value real-axis background integral. -/
theorem feshbachP_timeEvol_contour_deform_pos_general (tb : TightBindingImpurity)
    (lam_n : Fin 4 → ℂ) (Ψ : Fin 4 → (Fin 2 ⊕ Fin 2 → ℂ))
    (hEig : ∀ n, (QuadraticPencil.ofTightBinding tb).matA *ᵥ Ψ n =
      lam_n n • ((QuadraticPencil.ofTightBinding tb).matB *ᵥ Ψ n))
    (hOrth : ∀ m n, Ψ m ⬝ᵥ ((QuadraticPencil.ofTightBinding tb).matB *ᵥ Ψ n) =
      if m = n then 1 else 0)
    (hn0 : ∀ n, lam_n n ≠ 0) {t ℏ : ℝ} (ht : 0 < t) (hℏ : 0 < ℏ) :
    let ψ : Fin 4 → (Fin 2 → ℂ) := fun n ↦ (QuadraticPencil.matC 2)ᵀ *ᵥ Ψ n
    let P_n : Fin 4 → (SplitHilbert →L[ℂ] SplitHilbert) := fun n ↦
      ContinuousLinearMap.blockOp (matrixToSystemOp (Matrix.vecMulVec (ψ n) (ψ n))) 0 0 0
    Tendsto (fun p : ℝ × ℝ ↦ (∑ n : Fin 4,
          (if 0 < (lam_n n).im then joukowskyPoleResidue tb (lam_n n) t ℏ
            else if (lam_n n).im = 0 then (1 / 2 : ℂ) * joukowskyPoleResidue tb (lam_n n) t ℏ
            else 0) • P_n n) + realAxisOperatorPV tb lam_n ψ t ℏ p.1 p.2)
      ((𝓝[>] (0 : ℝ)) ×ˢ atTop)
      (𝓝 (feshbachP ∘L timeEvolCLM (tbBlockOp tb) t ℏ ∘L feshbachP)) := by
  intro ψ P_n
  refine feshbachP_timeEvol_contour_deform_pv_aux tb lam_n Ψ hEig hOrth hn0 t ℏ (-Real.pi) 0 0
    Real.pi (fun ε R ↦ (∑ n : Fin 4,
        (if 0 < (lam_n n).im then joukowskyPoleResidue tb (lam_n n) t ℏ
          else if (lam_n n).im = 0 then (1 / 2 : ℂ) * joukowskyPoleResidue tb (lam_n n) t ℏ
          else 0) • P_n n) + realAxisOperatorPV tb lam_n ψ t ℏ ε R)
    (fun n ↦ tendsto_smallSemicircle_upper_zero tb (hn0 n) ht hℏ)
    (fun n ↦ (tendsto_largeSemicircle_sub_asymptote_zero tb (hn0 n) hℏ).1 ht)
    fun {ε r R} hε0 hεr hrlam hRn ↦ ?_
  dsimp only; rw [realAxisOperatorPV_def]; simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [(circleIntegral_joukowskyModeIntegrand_deform_upper_pv tb (hn0 n) hε0 hεr (hrlam n)
    (hRn n) t ℏ).2]
  ext x; simp only [P_n, ψ, add_apply, smul_apply, add_smul]; abel
/-- **General Operator-Level Cauchy Contour Deformation for `t < 0` (`Fig. 17(b)`, `eqG10`)**:
valid for ANY nonzero eigenmodes (including real-axis bound and anti-bound states `Im λ_n = 0`),
giving full residues for `Im λ_n < 0` and half-residues `(1 / 2) Res(λ_n)` for `Im λ_n = 0` minus
the Cauchy principal-value real-axis background integral. -/
theorem feshbachP_timeEvol_contour_deform_neg_general (tb : TightBindingImpurity)
    (lam_n : Fin 4 → ℂ) (Ψ : Fin 4 → (Fin 2 ⊕ Fin 2 → ℂ))
    (hEig : ∀ n, (QuadraticPencil.ofTightBinding tb).matA *ᵥ Ψ n =
      lam_n n • ((QuadraticPencil.ofTightBinding tb).matB *ᵥ Ψ n))
    (hOrth : ∀ m n, Ψ m ⬝ᵥ ((QuadraticPencil.ofTightBinding tb).matB *ᵥ Ψ n) =
      if m = n then 1 else 0)
    (hn0 : ∀ n, lam_n n ≠ 0) {t ℏ : ℝ} (ht : t < 0) (hℏ : 0 < ℏ) :
    let ψ : Fin 4 → (Fin 2 → ℂ) := fun n ↦ (QuadraticPencil.matC 2)ᵀ *ᵥ Ψ n
    let P_n : Fin 4 → (SplitHilbert →L[ℂ] SplitHilbert) := fun n ↦
      ContinuousLinearMap.blockOp (matrixToSystemOp (Matrix.vecMulVec (ψ n) (ψ n))) 0 0 0
    Tendsto (fun p : ℝ × ℝ ↦ (∑ n : Fin 4,
          (if (lam_n n).im < 0 then joukowskyPoleResidue tb (lam_n n) t ℏ
            else if (lam_n n).im = 0 then (1 / 2 : ℂ) * joukowskyPoleResidue tb (lam_n n) t ℏ
            else 0) • P_n n) - realAxisOperatorPV tb lam_n ψ t ℏ p.1 p.2)
      ((𝓝[>] (0 : ℝ)) ×ˢ atTop)
      (𝓝 (feshbachP ∘L timeEvolCLM (tbBlockOp tb) t ℏ ∘L feshbachP)) := by
  intro ψ P_n
  refine feshbachP_timeEvol_contour_deform_pv_aux tb lam_n Ψ hEig hOrth hn0 t ℏ 0 Real.pi
    (-Real.pi) 0 (fun ε R ↦ (∑ n : Fin 4,
        (if (lam_n n).im < 0 then joukowskyPoleResidue tb (lam_n n) t ℏ
          else if (lam_n n).im = 0 then (1 / 2 : ℂ) * joukowskyPoleResidue tb (lam_n n) t ℏ
          else 0) • P_n n) - realAxisOperatorPV tb lam_n ψ t ℏ ε R)
    (fun n ↦ tendsto_smallSemicircle_lower_zero tb (hn0 n) ht hℏ)
    (fun n ↦ (tendsto_largeSemicircle_sub_asymptote_zero tb (hn0 n) hℏ).2 ht)
    fun {ε r R} hε0 hεr hrlam hRn ↦ ?_
  dsimp only; rw [realAxisOperatorPV_def]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [(circleIntegral_joukowskyModeIntegrand_deform_lower_pv tb (hn0 n) hε0 hεr (hrlam n)
    (hRn n) t ℏ).2]
  ext x; simp only [P_n, ψ, add_apply, sub_apply, smul_apply, add_smul, sub_smul]; abel

/-! ### 4. Unconditional Four-Regime Non-Vacuity Witness (Bound + Anti-Bound + Resonant Pair) -/

/-- Two-site tight-binding configuration `W = 1, W₁ = 1/2, V₀ = -3/2, a = 1` (`θ = 3/4`)
simultaneously realizing a real bound state (`λ₁ = 2/3`), a real anti-bound state (`λ₂ = 2`),
and a resonant/anti-resonant pair (`λ₃,₄ = (2 ± 2 i √2) / 3`). -/
def boundAndResonantConfig : TightBindingImpurity :=
  ⟨1, 1 / 2, -3 / 2, 1, by norm_num, by norm_num, by norm_num⟩
theorem boundAndResonantConfig_def :
    boundAndResonantConfig = ⟨1, 1 / 2, -3 / 2, 1, by norm_num, by norm_num, by norm_num⟩ := by
  rfl
private lemma pencilLift_dot_matB_self (tb : TightBindingImpurity) (lam c : ℂ) (v : Fin 2 → ℂ)
    (hv : v 0 ^ 2 + v 1 ^ 2 = 2) :
    pencilLift lam (c • v) ⬝ᵥ
      ((QuadraticPencil.ofTightBinding tb).matB *ᵥ pencilLift lam (c • v)) =
      c ^ 2 * (2 * (1 - (tb.theta : ℂ) * lam ^ 2)) := by
  rw [QuadraticPencil.matB_def, QuadraticPencil.ofTightBinding_thetaMat]
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fin.sum_univ_two,
    pencilLift_inl, pencilLift_inr, Pi.smul_apply, smul_eq_mul, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Matrix.one_apply, Matrix.zero_apply, Matrix.neg_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    ↓reduceIte, zero_ne_one, one_ne_zero, zero_mul, add_zero, zero_add]
  linear_combination c ^ 2 * (1 - (tb.theta : ℂ) * lam ^ 2) * hv
private lemma boundAndResonant_eval_mulVec_eq_zero {lam s : ℂ} (hs : s = 1 ∨ s = -1)
    (hpoly : (3 / 4 : ℂ) * lam ^ 2 + (-3 / 2 - s / 2) * lam + 1 = 0) :
    (QuadraticPencil.ofTightBinding boundAndResonantConfig).eval lam *ᵥ ![1, s] = 0 := by
  have hθ : (boundAndResonantConfig.theta : ℂ) = 3 / 4 := by
    simp [boundAndResonantConfig, TightBindingImpurity.theta_def, TightBindingImpurity.w₁_def]
    norm_num
  have hv0 : (boundAndResonantConfig.v₀ : ℂ) = -3 / 2 := by
    simp [boundAndResonantConfig, TightBindingImpurity.v₀_def]
  have hw1 : (boundAndResonantConfig.w₁ : ℂ) = 1 / 2 := by
    simp [boundAndResonantConfig, TightBindingImpurity.w₁_def]
  ext i
  rw [QuadraticPencil.eval_def, QuadraticPencil.ofTightBinding_thetaMat,
    QuadraticPencil.ofTightBinding_hSys, hθ, hv0, hw1]
  match i with
  | 0 =>
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, smul_eq_mul, Pi.zero_apply, ↓reduceIte, zero_ne_one]
    linear_combination hpoly
  | 1 =>
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, smul_eq_mul, Pi.zero_apply, ↓reduceIte, one_ne_zero]
    rcases hs with rfl | rfl <;> [linear_combination hpoly; linear_combination -hpoly]
private lemma boundAndResonant_spectral_data :
    let lam_n : Fin 4 → ℂ := fun
      | 0 => (2 / 3 : ℂ) | 1 => (2 : ℂ)
      | 2 => ((2 : ℂ) + 2 * Complex.I * (Real.sqrt 2 : ℂ)) / 3
      | 3 => ((2 : ℂ) - 2 * Complex.I * (Real.sqrt 2 : ℂ)) / 3
    let pv : Fin 4 → (Fin 2 → ℂ) :=
      fun | 0 => ![1, 1] | 1 => ![1, 1] | 2 => ![1, -1] | 3 => ![1, -1]
    let ψ : Fin 4 → (Fin 2 → ℂ) := fun n ↦
      Complex.exp (Complex.log ((2 * (1 - (3 / 4 : ℂ) * lam_n n ^ 2))⁻¹) / 2) • pv n
    let Ψ : Fin 4 → (Fin 2 ⊕ Fin 2 → ℂ) := fun n ↦ pencilLift (lam_n n) (ψ n)
    ((0 < ‖lam_n 0‖ ∧ ‖lam_n 0‖ < 1 ∧ (lam_n 0).im = 0) ∧ (1 < ‖lam_n 1‖ ∧ (lam_n 1).im = 0) ∧
     (1 < ‖lam_n 2‖ ∧ 0 < (lam_n 2).im) ∧ (1 < ‖lam_n 3‖ ∧ (lam_n 3).im < 0)) ∧
    (∀ n, lam_n n ≠ 0) ∧
    (∀ n, (QuadraticPencil.ofTightBinding boundAndResonantConfig).matA *ᵥ Ψ n =
      lam_n n • ((QuadraticPencil.ofTightBinding boundAndResonantConfig).matB *ᵥ Ψ n)) ∧
    (∀ m n, Ψ m ⬝ᵥ ((QuadraticPencil.ofTightBinding boundAndResonantConfig).matB *ᵥ Ψ n) =
      if m = n then 1 else 0) := by
  intro lam_n pv ψ Ψ
  let nf : Fin 4 → ℂ :=
    fun n ↦ Complex.exp (Complex.log ((2 * (1 - (3 / 4 : ℂ) * lam_n n ^ 2))⁻¹) / 2)
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq2_c : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by rw [← Complex.ofReal_pow, hsq2]; norm_num
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hre0 : (lam_n 0).re = 2 / 3 := by simp [lam_n]
  have him0 : (lam_n 0).im = 0 := by simp [lam_n]
  have hre1 : (lam_n 1).re = 2 := by simp [lam_n]
  have him1 : (lam_n 1).im = 0 := by simp [lam_n]
  have hre2 : (lam_n 2).re = 2 / 3 := by simp [lam_n]
  have him2 : (lam_n 2).im = 2 * Real.sqrt 2 / 3 := by simp [lam_n]
  have hre3 : (lam_n 3).re = 2 / 3 := by simp [lam_n]
  have him3 : (lam_n 3).im = -(2 * Real.sqrt 2 / 3) := by simp [lam_n]; ring
  have hnorm0 : ‖lam_n 0‖ = 2 / 3 := by
    rw [show lam_n 0 = ((2 / 3 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real]; norm_num
  have hnorm1 : ‖lam_n 1‖ = 2 := by
    rw [show lam_n 1 = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_real]; norm_num
  have hnorm2_gt : 1 < ‖lam_n 2‖ := by
    have h := Complex.normSq_eq_norm_sq (lam_n 2); rw [Complex.normSq_apply, hre2, him2] at h
    nlinarith [hsq2, norm_nonneg (lam_n 2)]
  have hnorm3_gt : 1 < ‖lam_n 3‖ := by
    have h := Complex.normSq_eq_norm_sq (lam_n 3); rw [Complex.normSq_apply, hre3, him3] at h
    nlinarith [hsq2, norm_nonneg (lam_n 3)]
  have hn0 : ∀ n : Fin 4, lam_n n ≠ 0 := fun n ↦ norm_pos_iff.mp <| match n with
    | 0 => by rw [hnorm0]; norm_num | 1 => by rw [hnorm1]; norm_num
    | 2 => zero_lt_one.trans hnorm2_gt | 3 => zero_lt_one.trans hnorm3_gt
  have hden : ∀ n : Fin 4, 2 * (1 - (3 / 4 : ℂ) * lam_n n ^ 2) ≠ 0 := fun n ↦ match n with
    | 0 => by norm_num [lam_n] | 1 => by norm_num [lam_n]
    | 2 => fun hc ↦ by have hi := congrArg Complex.im hc; simp [lam_n, sq] at hi; linarith
    | 3 => fun hc ↦ by have hi := congrArg Complex.im hc; simp [lam_n, sq] at hi; linarith
  have hinj : Function.Injective lam_n := fun m n h ↦ by
    have hre := congrArg Complex.re h; have him' := congrArg Complex.im h
    fin_cases m <;> fin_cases n <;> first | rfl |
      (linarith [hre0, him0, hre1, him1, hre2, him2, hre3, him3])
  have hEig : ∀ n, (QuadraticPencil.ofTightBinding boundAndResonantConfig).matA *ᵥ Ψ n =
      lam_n n • ((QuadraticPencil.ofTightBinding boundAndResonantConfig).matB *ᵥ Ψ n) := fun n ↦ by
    rw [show Ψ n = pencilLift (lam_n n) (ψ n) from rfl, matA_mulVec_eq_smul_matB_iff,
      show ψ n = nf n • pv n from rfl, Matrix.mulVec_smul]
    suffices h : (QuadraticPencil.ofTightBinding boundAndResonantConfig).eval (lam_n n) *ᵥ
        pv n = 0 by rw [h, smul_zero]
    match n with
    | 0 => exact boundAndResonant_eval_mulVec_eq_zero (Or.inl rfl) (by norm_num [lam_n])
    | 1 => exact boundAndResonant_eval_mulVec_eq_zero (Or.inl rfl) (by norm_num [lam_n])
    | 2 => exact boundAndResonant_eval_mulVec_eq_zero (Or.inr rfl) (by
        dsimp only [lam_n]
        linear_combination (1 / 3 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 * Complex.I_sq -
          (1 / 3 : ℂ) * hsq2_c)
    | 3 => exact boundAndResonant_eval_mulVec_eq_zero (Or.inr rfl) (by
        dsimp only [lam_n]
        linear_combination (1 / 3 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 * Complex.I_sq -
          (1 / 3 : ℂ) * hsq2_c)
  refine ⟨⟨⟨by rw [hnorm0]; norm_num, by rw [hnorm0]; norm_num, him0⟩,
    ⟨by rw [hnorm1]; norm_num, him1⟩, ⟨hnorm2_gt, by rw [him2]; positivity⟩,
    ⟨hnorm3_gt, by rw [him3]; linarith⟩⟩, hn0, hEig, fun m n ↦ (biorthogonal_eq980
      (QuadraticPencil.ofTightBinding boundAndResonantConfig) lam_n Ψ hEig hinj fun k ↦ ?_).1 m n⟩
  have hθ : (boundAndResonantConfig.theta : ℂ) = 3 / 4 := by
    simp [boundAndResonantConfig, TightBindingImpurity.theta_def, TightBindingImpurity.w₁_def]
    norm_num
  have hnf2 : nf k ^ 2 = (2 * (1 - (3 / 4 : ℂ) * lam_n k ^ 2))⁻¹ := by
    dsimp only [nf]; rw [sq, ← Complex.exp_add, add_halves, Complex.exp_log (inv_ne_zero (hden k))]
  have hv2 : pv k 0 ^ 2 + pv k 1 ^ 2 = 2 := by fin_cases k <;> norm_num [pv]
  rw [show Ψ k = pencilLift (lam_n k) (nf k • pv k) from rfl,
    pencilLift_dot_matB_self boundAndResonantConfig (lam_n k) (nf k) (pv k) hv2,
    hθ, hnf2, inv_mul_cancel₀ (hden k)]
/-- Unconditional four-regime witness for `boundAndResonantConfig`: exact classification of all
four simple poles (bound `λ₁ = 2/3`, anti-bound `λ₂ = 2`, resonant/anti-resonant
`λ₃,₄ = (2 ± 2 i √2)/3`), shifted `C₃` expansion (`eq1190`), and `t > 0` / `t < 0` Cauchy PV
deformations with half-residues for `λ₁, λ₂` and full residue for `λ₃` / `λ₄`. -/
theorem boundAndResonant_eq1190_and_deform_pos_neg {ℏ : ℝ} (hℏ : 0 < ℏ) :
    let lam_n : Fin 4 → ℂ := fun
      | 0 => (2 / 3 : ℂ) | 1 => (2 : ℂ)
      | 2 => ((2 : ℂ) + 2 * Complex.I * (Real.sqrt 2 : ℂ)) / 3
      | 3 => ((2 : ℂ) - 2 * Complex.I * (Real.sqrt 2 : ℂ)) / 3
    let K_n : Fin 4 → ℂ := fun n ↦ -Complex.I * Complex.log (lam_n n)
    let pv : Fin 4 → (Fin 2 → ℂ) :=
      fun | 0 => ![1, 1] | 1 => ![1, 1] | 2 => ![1, -1] | 3 => ![1, -1]
    let ψ : Fin 4 → (Fin 2 → ℂ) := fun n ↦
      Complex.exp (Complex.log ((2 * (1 - (3 / 4 : ℂ) * lam_n n ^ 2))⁻¹) / 2) • pv n
    let P_n : Fin 4 → (SplitHilbert →L[ℂ] SplitHilbert) := fun n ↦
      ContinuousLinearMap.blockOp (matrixToSystemOp (Matrix.vecMulVec (ψ n) (ψ n))) 0 0 0
    ((0 < ‖lam_n 0‖ ∧ ‖lam_n 0‖ < 1 ∧ (lam_n 0).im = 0) ∧ (1 < ‖lam_n 1‖ ∧ (lam_n 1).im = 0) ∧
     (1 < ‖lam_n 2‖ ∧ 0 < (lam_n 2).im) ∧ (1 < ‖lam_n 3‖ ∧ (lam_n 3).im < 0)) ∧
    (∃ r : ℝ, 0 < r ∧ r < ‖lam_n 0‖ ∧ r < 1 ∧
      ‖tbBlockOp boundAndResonantConfig‖ < boundAndResonantConfig.W * (r⁻¹ - r) ∧
      ∀ t : ℝ, feshbachP ∘L timeEvolCLM (tbBlockOp boundAndResonantConfig) t ℏ ∘L feshbachP =
        ∑ n : Fin 4, chiModeShifted boundAndResonantConfig (K_n n)
          (-Real.log r / boundAndResonantConfig.a) t ℏ • P_n n) ∧
    (∀ t : ℝ, 0 < t → Tendsto (fun p : ℝ × ℝ ↦
        ((1 / 2 : ℂ) * joukowskyPoleResidue boundAndResonantConfig (lam_n 0) t ℏ) • P_n 0 +
        ((1 / 2 : ℂ) * joukowskyPoleResidue boundAndResonantConfig (lam_n 1) t ℏ) • P_n 1 +
        joukowskyPoleResidue boundAndResonantConfig (lam_n 2) t ℏ • P_n 2 +
        realAxisOperatorPV boundAndResonantConfig lam_n ψ t ℏ p.1 p.2)
      ((𝓝[>] (0 : ℝ)) ×ˢ atTop)
      (𝓝 (feshbachP ∘L timeEvolCLM (tbBlockOp boundAndResonantConfig) t ℏ ∘L feshbachP))) ∧
    (∀ t : ℝ, t < 0 → Tendsto (fun p : ℝ × ℝ ↦
        ((1 / 2 : ℂ) * joukowskyPoleResidue boundAndResonantConfig (lam_n 0) t ℏ) • P_n 0 +
        ((1 / 2 : ℂ) * joukowskyPoleResidue boundAndResonantConfig (lam_n 1) t ℏ) • P_n 1 +
        joukowskyPoleResidue boundAndResonantConfig (lam_n 3) t ℏ • P_n 3 -
        realAxisOperatorPV boundAndResonantConfig lam_n ψ t ℏ p.1 p.2)
      ((𝓝[>] (0 : ℝ)) ×ˢ atTop)
      (𝓝 (feshbachP ∘L timeEvolCLM (tbBlockOp boundAndResonantConfig) t ℏ ∘L feshbachP))) := by
  intro lam_n K_n pv ψ P_n
  let Ψ : Fin 4 → (Fin 2 ⊕ Fin 2 → ℂ) := fun n ↦ pencilLift (lam_n n) (ψ n)
  obtain ⟨hclass, hn0, hEig, hOrth⟩ := boundAndResonant_spectral_data
  have hK : ∀ n : Fin 4,
      Complex.exp (Complex.I * K_n n * (boundAndResonantConfig.a : ℂ)) = lam_n n := fun n ↦ by
    rw [show (boundAndResonantConfig.a : ℂ) = 1 by simp [boundAndResonantConfig], mul_one,
      show Complex.I * K_n n = Complex.log (lam_n n) by
        dsimp only [K_n]; linear_combination -Complex.log (lam_n n) * Complex.I_sq]
    exact Complex.exp_log (hn0 n)
  have hC : ∀ n : Fin 4, (QuadraticPencil.matC 2)ᵀ *ᵥ Ψ n = ψ n := fun _ ↦
    matC_transpose_mulVec_pencilLift _ _
  have him0 : (lam_n 0).im = 0 := hclass.1.2.2; have him1 : (lam_n 1).im = 0 := hclass.2.1.2
  have him2 : 0 < (lam_n 2).im := hclass.2.2.1.2; have him3 : (lam_n 3).im < 0 := hclass.2.2.2.2
  refine ⟨hclass, ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · obtain ⟨r, hr0, hr1, hrH, hrlam⟩ := exists_inner_radius_pv boundAndResonantConfig lam_n hn0
    exact ⟨r, hr0, hrlam 0, hr1, hrH, fun t ↦ by
      simpa only [hC] using feshbachP_timeEvol_eq_eq1190_general boundAndResonantConfig lam_n K_n Ψ
        hEig hOrth hn0 hK hr0 hr1 hrH hrlam t ℏ⟩
  · refine (feshbachP_timeEvol_contour_deform_pos_general boundAndResonantConfig lam_n Ψ
      hEig hOrth hn0 ht hℏ).congr fun p ↦ ?_
    ext x; simp only [hC, Fin.sum_univ_four, him0, him1, lt_irrefl, him2, him3.not_gt, him3.ne,
      ↓reduceIte, add_apply, smul_apply, zero_smul, add_zero]; rfl
  · refine (feshbachP_timeEvol_contour_deform_neg_general boundAndResonantConfig lam_n Ψ
      hEig hOrth hn0 ht hℏ).congr fun p ↦ ?_
    ext x; simp only [hC, Fin.sum_univ_four, him0, him1, lt_irrefl, him2.not_gt, him2.ne', him3,
      ↓reduceIte, add_apply, sub_apply, smul_apply, zero_smul, add_zero]; rfl
end
end Papers.arxiv_2602_14105
