module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Vali Siadat, Wilfredo Urbina-Romero,
   "Notes on Orlicz Spaces and Interpolation", arXiv:2610.38455,
   https://arxiv.org/abs/2610.38455v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Function.NFunction

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Layercake
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Integral.Marcinkiewicz.Superlevel
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Torchinsky's Orlicz–Marcinkiewicz Interpolation Theorem

Formalization of the Orlicz-space extension of the Marcinkiewicz interpolation theorem due to
Torchinsky (1976), as presented in Section 4 of M. Vali Siadat & W. Urbina-Romero,
*Notes on Orlicz Spaces and Interpolation* (`arXiv:2610.38455`, `OrliczSpacesVali.tex`,
lines 706–853).

## Main declarations

* `Papers.arxiv_2610_38455.IsSublinearOn`:
  sublinear operator `T` on a function domain `D` (`OrliczSpacesVali.tex:706-713`).
* `Papers.arxiv_2610_38455.HasWeakType`:
  weak-type `(p, q)` condition (`OrliczSpacesVali.tex:732`).
* `Papers.arxiv_2610_38455.interpSlope`,
  `Papers.arxiv_2610_38455.interpIntercept`,
  `Papers.arxiv_2610_38455.interpIntercept_eq_paper_formula`:
  line parametrization `(ε, γ)` through `(α₀, β₀)` and `(α₁, β₁)` (`(2.1)`–`(2.2)`,
  `OrliczSpacesVali.tex:717-726`).
* `Papers.arxiv_2610_38455.torchinsky_orlicz_marcinkiewicz_unit_ball`,
  `Papers.arxiv_2610_38455.torchinsky_orlicz_marcinkiewicz`:
  Torchinsky's Orlicz–Marcinkiewicz interpolation theorem (`OrliczSpacesVali.tex:728-853`).

## Source correspondence

Corresponds to `OrliczSpacesVali.tex` (Section 4, lines 706–853):
* Sublinear operation (`OrliczSpacesVali.tex:706-713`): `IsSublinearOn`.
* Line parameters `(2.1)`–`(2.2)` (`OrliczSpacesVali.tex:717-726`): `interpSlope`,
  `interpIntercept`, `interpIntercept_eq_paper_formula`.
* Torchinsky's Orlicz–Marcinkiewicz theorem (`OrliczSpacesVali.tex:728-853`):
  `torchinsky_orlicz_marcinkiewicz_unit_ball`, `torchinsky_orlicz_marcinkiewicz`.

## Formalization Notes

* Line 732 (`OrliczSpacesVali.tex:732`): Prints `g = I f` for `g = T f`.
* Line 743 (`OrliczSpacesVali.tex:743`): Extra opening parenthesis in `\Psi((t) / t^l`.
* Line 757 (`OrliczSpacesVali.tex:757`): Prints `I = \int_N \Phi(|T f(y)| / 2K) d\nu` instead of
  `\Psi(|T f(y)| / 2K)`, and line 760 prints `\phi(\lambda)` instead of `\psi(\lambda)`.
* Line 788 (`OrliczSpacesVali.tex:788`): Prints `\Phi(s)^{1/s}` instead of `\Phi(s)^{1/\varepsilon}`
  (and `\Psi(s)^{1/q}` for `\Phi(s)^{1/\varepsilon}`).
* Line 822 (`OrliczSpacesVali.tex:822`): Prints exponents `p_0 / q_0` and `p_1 / q_1` instead of
  `q_0 / p_0` and `q_1 / p_1` (and `a(s)` for `\phi(s)`).
* Line 850 (`OrliczSpacesVali.tex:850`): In the case `0 < q_1 < q_0 \le \infty`, prints
  `\varepsilon > 0` where `\varepsilon < 0` when `p_0 < p_1`.
-/

public noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2610_38455

section SublinearOperatorsAndWeakType

/-- Sublinear operation `T : (α → ℝ) → (β → ℝ)` on a function domain `D`. -/
structure IsSublinearOn {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (T : (α → ℝ) → (β → ℝ)) (D : Set (α → ℝ)) (ν : Measure β) : Prop where
  /-- The zero function lies in the domain `D`. -/
  zero_mem : (0 : α → ℝ) ∈ D
  /-- The domain `D` is closed under pointwise addition. -/
  add_mem : ∀ {f₀ f₁ : α → ℝ}, f₀ ∈ D → f₁ ∈ D → f₀ + f₁ ∈ D
  /-- The domain `D` is closed under real scalar multiplication. -/
  smul_mem : ∀ (k : ℝ) {f : α → ℝ}, f ∈ D → (fun x ↦ k * f x) ∈ D
  /-- For each `f ∈ D`, `T f` is `ν`-a.e. strongly measurable. -/
  aestronglyMeasurable : ∀ {f : α → ℝ}, f ∈ D → AEStronglyMeasurable (T f) ν
  /-- `T` is `ν`-a.e. subadditive on `D`. -/
  add_le_ae : ∀ {f₀ f₁ : α → ℝ}, f₀ ∈ D → f₁ ∈ D →
    ∀ᵐ y ∂ν, |T (f₀ + f₁) y| ≤ |T f₀ y| + |T f₁ y|
  /-- `T` is `ν`-a.e. absolutely homogeneous on `D`. -/
  smul_eq_ae : ∀ (k : ℝ) {f : α → ℝ}, f ∈ D →
    ∀ᵐ y ∂ν, |T (fun x ↦ k * f x) y| = |k| * |T f y|

/-- A sublinear operator `T` maps `0` to `0` almost everywhere with respect to `ν`. -/
theorem IsSublinearOn.zero_ae {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {T : (α → ℝ) → (β → ℝ)} {D : Set (α → ℝ)} {ν : Measure β}
    (hT : IsSublinearOn T D ν) : T 0 =ᵐ[ν] 0 := by
  filter_upwards [hT.smul_eq_ae 0 hT.zero_mem] with y hy
  have h0 : (fun _ : α ↦ (0 : ℝ) * (0 : α → ℝ) ‹_›) = (0 : α → ℝ) := by ext; simp
  rw [h0, abs_zero, zero_mul, abs_eq_zero] at hy
  exact hy

/-- Weak-type `(p, q)` condition with constant `M ≥ 0` on a domain `D`. When `q = ∞`, weak type
`(p, ∞)` and strong type `(p, ∞)` coincide. -/
@[expose] def HasWeakType {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (T : (α → ℝ) → (β → ℝ)) (D : Set (α → ℝ)) (μ : Measure α) (ν : Measure β)
    (p q : ℝ≥0∞) (M : ℝ) : Prop :=
  0 ≤ M ∧ ∀ {f : α → ℝ}, f ∈ D → MemLp f p μ →
    if q = ∞ then
      eLpNorm (T f) ∞ ν ≤ ENNReal.ofReal M * eLpNorm f p μ
    else
      ∀ t : ℝ, 0 < t →
        ENNReal.ofReal t * ν {y | ENNReal.ofReal t < ‖T f y‖ₑ} ^ (1 / q.toReal) ≤
          ENNReal.ofReal M * eLpNorm f p μ

/-- Slope `ε = (β₀ - β₁) / (α₀ - α₁)` of the line through `(α₀, β₀)` and `(α₁, β₁)`. -/
@[expose] def interpSlope (α₀ β₀ α₁ β₁ : ℝ) : ℝ :=
  (β₀ - β₁) / (α₀ - α₁)

/-- Definitional unfolding of `interpSlope`. -/
theorem interpSlope_def (α₀ β₀ α₁ β₁ : ℝ) :
    interpSlope α₀ β₀ α₁ β₁ = (β₀ - β₁) / (α₀ - α₁) := rfl

/-- Intercept `γ = β₀ - interpSlope α₀ β₀ α₁ β₁ * α₀` of the line through `(α₀, β₀)` and
`(α₁, β₁)`. -/
@[expose] def interpIntercept (α₀ β₀ α₁ β₁ : ℝ) : ℝ :=
  β₀ - interpSlope α₀ β₀ α₁ β₁ * α₀

/-- Definitional unfolding of `interpIntercept`. -/
theorem interpIntercept_def (α₀ β₀ α₁ β₁ : ℝ) :
    interpIntercept α₀ β₀ α₁ β₁ = β₀ - (β₀ - β₁) / (α₀ - α₁) * α₀ := rfl

/-- Equivalence with the reciprocal-coordinate formula `(β₀/α₀ - β₁/α₁)/(1/α₀ - 1/α₁)` when
`α₀ ≠ α₁`, `α₀ ≠ 0`, and `α₁ ≠ 0`. -/
theorem interpIntercept_eq_paper_formula {α₀ β₀ α₁ β₁ : ℝ}
    (hα : α₀ ≠ α₁) (hα₀ : α₀ ≠ 0) (hα₁ : α₁ ≠ 0) :
    interpIntercept α₀ β₀ α₁ β₁ = (β₀ / α₀ - β₁ / α₁) / (1 / α₀ - 1 / α₁) := by
  have hsub : α₀ - α₁ ≠ 0 := sub_ne_zero.2 hα
  have hinv : 1 / α₀ - 1 / α₁ ≠ 0 := by
    rw [div_sub_div _ _ hα₀ hα₁]
    exact div_ne_zero (by simpa using sub_ne_zero.2 hα.symm) (mul_ne_zero hα₀ hα₁)
  unfold interpIntercept interpSlope
  field_simp
  ring

/-- The line `ω ↦ interpSlope α₀ β₀ α₁ β₁ * ω + interpIntercept α₀ β₀ α₁ β₁` passes through
`(α₀, β₀)`. -/
theorem interpLine_left (α₀ β₀ α₁ β₁ : ℝ) :
    interpSlope α₀ β₀ α₁ β₁ * α₀ + interpIntercept α₀ β₀ α₁ β₁ = β₀ := by
  unfold interpIntercept; ring

/-- When `α₀ ≠ α₁`, the line `ω ↦ interpSlope α₀ β₀ α₁ β₁ * ω + interpIntercept α₀ β₀ α₁ β₁`
passes through `(α₁, β₁)`. -/
theorem interpLine_right {α₀ β₀ α₁ β₁ : ℝ} (hα : α₀ ≠ α₁) :
    interpSlope α₀ β₀ α₁ β₁ * α₁ + interpIntercept α₀ β₀ α₁ β₁ = β₁ := by
  have hsub : α₀ - α₁ ≠ 0 := sub_ne_zero.2 hα
  unfold interpIntercept interpSlope
  field_simp
  ring

end SublinearOperatorsAndWeakType

section LayercakeAndMonotonicityHelpers

/-- Layercake identity `∫⁻ x, ‖h x‖ₑ ^ p ∂μ = p * ∫⁻ s in Ioi 0, s ^ (p - 1) * μ {s < ‖h‖ₑ}` for
`0 < p`. -/
theorem lintegral_enorm_rpow_eq_layercake {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {h : α → ℝ} (hh : AEStronglyMeasurable h μ) {p : ℝ} (hp : 0 < p) :
    ∫⁻ x, ‖h x‖ₑ ^ p ∂μ =
      ENNReal.ofReal p *
        ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ (p - 1)) * μ {x | ENNReal.ofReal s < ‖h x‖ₑ} := by
  rw [TauCeti.lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul μ hh.eNorm hp]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioi fun s _ ↦ mul_comm _ _

/-- Layercake representation of `∫⁻ y, Ψ(|g y| / c) ∂ν` when `Ψ t = ∫ s in 0..t, ψ s` with
monotone nonnegative `ψ`. -/
theorem lintegral_primitive_comp_abs_div_eq_layercake {β : Type*} [MeasurableSpace β]
    (ν : Measure β) {Ψ ψ : ℝ → ℝ} (hψ_mono : Monotone ψ)
    (hψ_nn : ∀ t : ℝ, 0 < t → 0 ≤ ψ t)
    (hΨ_int : ∀ t : ℝ, 0 ≤ t → Ψ t = ∫ s in (0 : ℝ)..t, ψ s)
    {g : β → ℝ} (hg : AEStronglyMeasurable g ν) {c : ℝ} (hc : 0 < c) :
    ∫⁻ y, ENNReal.ofReal (Ψ (|g y| / c)) ∂ν =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (ψ t) * ν {y | ENNReal.ofReal (c * t) < ‖g y‖ₑ} := by
  have hnn : 0 ≤ᵐ[ν] fun y ↦ |g y| / c :=
    Eventually.of_forall fun y ↦ div_nonneg (abs_nonneg _) hc.le
  have hm : AEMeasurable (fun y ↦ |g y| / c) ν := hg.norm.aemeasurable.div_const c
  have hlc := lintegral_comp_eq_lintegral_meas_lt_mul ν hnn hm
    (fun _ _ ↦ hψ_mono.intervalIntegrable)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact hψ_nn t ht)
  have hlhs : ∫⁻ y, ENNReal.ofReal (Ψ (|g y| / c)) ∂ν =
      ∫⁻ y, ENNReal.ofReal (∫ s in (0 : ℝ)..(|g y| / c), ψ s) ∂ν := by
    refine lintegral_congr fun y ↦ ?_
    rw [hΨ_int (|g y| / c) (div_nonneg (abs_nonneg _) hc.le)]
  rw [hlhs, hlc]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have hset : {a : β | t < |g a| / c} = {y : β | ENNReal.ofReal (c * t) < ‖g y‖ₑ} := by
    ext y
    simp only [mem_ofPred_eq, ← ofReal_norm, Real.norm_eq_abs,
      ENNReal.ofReal_lt_ofReal_iff_of_nonneg (mul_nonneg hc.le (le_of_lt ht)),
      lt_div_iff₀ hc, mul_comm]
  rw [hset, mul_comm]

/-- If `Ψ t = ∫ s in 0..t, ψ s` (`ψ` monotone) and `t ↦ Ψ t / t ^ q` is antitone on `(0, ∞)`,
then `ψ t ≤ q * Ψ t / t` for all `t > 0`. -/
theorem deriv_le_of_div_rpow_antitone {Ψ ψ : ℝ → ℝ} (hΨ : IsNFunction Ψ)
    (hψ_mono : Monotone ψ) (hΨ_int : ∀ t : ℝ, 0 ≤ t → Ψ t = ∫ s in (0 : ℝ)..t, ψ s)
    {q : ℝ} (hanti : AntitoneOn (fun t : ℝ ↦ Ψ t / t ^ q) (Ioi 0))
    {t : ℝ} (ht0 : 0 < t) :
    ψ t ≤ q * Ψ t / t := by
  have hΨ_nn : 0 ≤ Ψ t := hΨ.nonneg t
  have hsec : ∀ h : ℝ, 0 < h → ψ t ≤ Ψ t * (((t + h) / t) ^ q - 1) / h := fun h hh ↦ by
    have hth : 0 < t + h := by linarith
    have hdiff : h * ψ t ≤ Ψ (t + h) - Ψ t := by
      rw [hΨ_int (t + h) hth.le, hΨ_int t ht0.le,
        ← intervalIntegral.integral_add_adjacent_intervals
          hψ_mono.intervalIntegrable hψ_mono.intervalIntegrable,
        add_sub_cancel_left]
      calc h * ψ t = ∫ _s in t..(t + h), ψ t := by simp
        _ ≤ ∫ s in t..(t + h), ψ s :=
            intervalIntegral.integral_mono_on (by linarith)
              intervalIntegrable_const hψ_mono.intervalIntegrable fun s hs ↦ hψ_mono hs.1
    have hanti_th : Ψ (t + h) ≤ Ψ t * ((t + h) / t) ^ q := by
      have h1 := hanti (mem_Ioi.2 ht0) (mem_Ioi.2 hth) (by linarith)
      dsimp only at h1
      rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hth q) (Real.rpow_pos_of_pos ht0 q)] at h1
      rw [Real.div_rpow hth.le ht0.le, mul_div_assoc', le_div_iff₀ (Real.rpow_pos_of_pos ht0 q)]
      linarith
    rw [le_div_iff₀ hh, mul_comm (ψ t) h]
    linarith
  have hlim : Tendsto (fun h : ℝ ↦ Ψ t * (((t + h) / t) ^ q - 1) / h) (𝓝[>] 0)
      (𝓝 (q * Ψ t / t)) := by
    have h1 : HasDerivAt (fun x : ℝ ↦ x / t) t⁻¹ t := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id t).mul_const t⁻¹
    have h2 : HasDerivAt (fun x : ℝ ↦ Ψ t * (x / t) ^ q)
        (Ψ t * (t⁻¹ * q * (t / t) ^ (q - 1))) t :=
      (h1.rpow_const (Or.inl (div_pos ht0 ht0).ne')).const_mul (Ψ t)
    have hslope := h2.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE (0 : ℝ))
    have heq_fn : (fun h : ℝ ↦ h⁻¹ • (Ψ t * ((t + h) / t) ^ q - Ψ t * (t / t) ^ q)) =
        fun h : ℝ ↦ Ψ t * (((t + h) / t) ^ q - 1) / h := by
      ext h
      rw [div_self ht0.ne', Real.one_rpow, mul_one, smul_eq_mul, div_eq_inv_mul]
      ring
    rw [heq_fn, div_self ht0.ne', Real.one_rpow, mul_one] at hslope
    convert hslope using 2
    ring
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun h hh ↦ hsec h hh)

/-- If `Φ s = ∫ u in 0..s, φ u` (`φ` monotone) and `s ↦ Φ s / s ^ p` is monotone on `(0, ∞)`,
then `p * Φ s / s ≤ φ s` for all `s > 0`. -/
theorem le_deriv_of_div_rpow_monotone {Φ φ : ℝ → ℝ} (hΦ : IsNFunction Φ)
    (hφ_mono : Monotone φ) (hΦ_int : ∀ s : ℝ, 0 ≤ s → Φ s = ∫ u in (0 : ℝ)..s, φ u)
    {p : ℝ} (hmono : MonotoneOn (fun s : ℝ ↦ Φ s / s ^ p) (Ioi 0))
    {s : ℝ} (hs0 : 0 < s) :
    p * Φ s / s ≤ φ s := by
  have hΦ_nn : 0 ≤ Φ s := hΦ.nonneg s
  have hsec : ∀ h : ℝ, h ∈ Ioo (-s) 0 →
      (-Φ s * (((s + h) / s) ^ p - 1)) / (-h) ≤ φ s := fun h hh ↦ by
    have hsh : 0 < s + h := by linarith [hh.1]
    have hnh : 0 < -h := by linarith [hh.2]
    have hdiff : Φ s - Φ (s + h) ≤ (-h) * φ s := by
      rw [hΦ_int s hs0.le, hΦ_int (s + h) hsh.le,
        ← intervalIntegral.integral_add_adjacent_intervals
          hφ_mono.intervalIntegrable hφ_mono.intervalIntegrable,
        add_sub_cancel_left]
      calc ∫ u in (s + h)..s, φ u ≤ ∫ _u in (s + h)..s, φ s :=
            intervalIntegral.integral_mono_on (by linarith [hh.2])
              hφ_mono.intervalIntegrable intervalIntegrable_const fun u hu ↦ hφ_mono hu.2
        _ = (-h) * φ s := by simp
    have hmono_sh : Φ (s + h) ≤ Φ s * ((s + h) / s) ^ p := by
      have h1 := hmono (mem_Ioi.2 hsh) (mem_Ioi.2 hs0) (by linarith [hh.2])
      dsimp only at h1
      rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hsh p) (Real.rpow_pos_of_pos hs0 p)] at h1
      rw [Real.div_rpow hsh.le hs0.le, mul_div_assoc', le_div_iff₀ (Real.rpow_pos_of_pos hs0 p)]
      linarith
    rw [div_le_iff₀ hnh]
    linarith
  have hlim : Tendsto (fun h : ℝ ↦ (-Φ s * (((s + h) / s) ^ p - 1)) / (-h)) (𝓝[<] 0)
      (𝓝 (p * Φ s / s)) := by
    have h1 : HasDerivAt (fun x : ℝ ↦ x / s) s⁻¹ s := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id s).mul_const s⁻¹
    have h2 : HasDerivAt (fun x : ℝ ↦ Φ s * (x / s) ^ p)
        (Φ s * (s⁻¹ * p * (s / s) ^ (p - 1))) s :=
      (h1.rpow_const (Or.inl (div_pos hs0 hs0).ne')).const_mul (Φ s)
    have hslope := h2.tendsto_slope_zero.mono_left (nhdsLT_le_nhdsNE (0 : ℝ))
    have heq_fn : (fun h : ℝ ↦ h⁻¹ • (Φ s * ((s + h) / s) ^ p - Φ s * (s / s) ^ p)) =
        fun h : ℝ ↦ (-Φ s * (((s + h) / s) ^ p - 1)) / (-h) := by
      ext h
      rw [div_self hs0.ne', Real.one_rpow, mul_one, smul_eq_mul, div_eq_inv_mul]
      ring
    rw [heq_fn, div_self hs0.ne', Real.one_rpow, mul_one] at hslope
    convert hslope using 2
    ring
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.2 hs0)] with h hh using hsec h hh

private lemma rpow_neg_mul_sub_le_sub_div {x y r : ℝ} (hx : 0 < x) (hxy : x ≤ y)
    (hr0 : 0 ≤ r) (hr1 : r ≠ 1) :
    y ^ (-r) * (y - x) ≤ (y ^ (1 - r) - x ^ (1 - r)) / (1 - r) := by
  have hsub : 1 - r ≠ 0 := sub_ne_zero.2 hr1.symm
  have hder : ∀ t ∈ uIcc x y,
      HasDerivAt (fun u : ℝ ↦ u ^ (1 - r) / (1 - r)) (t ^ (-r)) t := by
    intro t ht
    rw [uIcc_of_le hxy] at ht
    have ht0 : 0 < t := hx.trans_le ht.1
    have h1 := (hasDerivAt_id t).rpow_const (p := 1 - r) (Or.inl ht0.ne')
    have heq : 1 * (1 - r) * id t ^ (1 - r - 1) / (1 - r) = t ^ (-r) := by
      simp only [id_eq]
      rw [one_mul, mul_div_cancel_left₀ _ hsub]
      congr 1
      ring
    exact heq ▸ h1.div_const (1 - r)
  have hint : IntervalIntegrable (fun u : ℝ ↦ u ^ (-r)) volume x y :=
    (ContinuousOn.rpow_const continuousOn_id fun u hu ↦ by
      rw [uIcc_of_le hxy] at hu; exact Or.inl (hx.trans_le hu.1).ne').intervalIntegrable
  rw [sub_div, ← intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint]
  calc y ^ (-r) * (y - x) = (y - x) * y ^ (-r) := mul_comm _ _
    _ = ∫ _u in x..y, y ^ (-r) := by simp
    _ ≤ ∫ u in x..y, u ^ (-r) :=
        intervalIntegral.integral_mono_on hxy intervalIntegrable_const hint fun u hu ↦
          Real.rpow_le_rpow_of_nonpos (hx.trans_le hu.1) hu.2 (neg_nonpos.2 hr0)

private lemma rpow_neg_mul_sub_le_sub_div_of_neg {x y r : ℝ} (hx : 0 < x) (hxy : x ≤ y)
    (hr0 : r < 0) :
    x ^ (-r) * (y - x) ≤ (y ^ (1 - r) - x ^ (1 - r)) / (1 - r) := by
  have hsub : 1 - r ≠ 0 := by linarith
  have hder : ∀ t ∈ uIcc x y,
      HasDerivAt (fun u : ℝ ↦ u ^ (1 - r) / (1 - r)) (t ^ (-r)) t := by
    intro t ht
    rw [uIcc_of_le hxy] at ht
    have ht0 : 0 < t := hx.trans_le ht.1
    have h1 := (hasDerivAt_id t).rpow_const (p := 1 - r) (Or.inl ht0.ne')
    have heq : 1 * (1 - r) * id t ^ (1 - r - 1) / (1 - r) = t ^ (-r) := by
      simp only [id_eq]
      rw [one_mul, mul_div_cancel_left₀ _ hsub]
      congr 1
      ring
    exact heq ▸ h1.div_const (1 - r)
  have hint : IntervalIntegrable (fun u : ℝ ↦ u ^ (-r)) volume x y :=
    (ContinuousOn.rpow_const continuousOn_id fun u hu ↦ by
      rw [uIcc_of_le hxy] at hu; exact Or.inl (hx.trans_le hu.1).ne').intervalIntegrable
  rw [sub_div, ← intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint]
  calc x ^ (-r) * (y - x) = (y - x) * x ^ (-r) := mul_comm _ _
    _ = ∫ _u in x..y, x ^ (-r) := by simp
    _ ≤ ∫ u in x..y, u ^ (-r) :=
        intervalIntegral.integral_mono_on hxy intervalIntegrable_const hint fun u hu ↦
          Real.rpow_le_rpow hx.le hu.1 (neg_nonneg.2 hr0.le)

/-- Stieltjes-type integration bound
`∫⁻ t in Ioc a b, ψ t * Ψ t ^ (-r) ≤ (Ψ b ^ (1 - r) - Ψ a ^ (1 - r)) / (1 - r)`. -/
theorem lintegral_deriv_mul_rpow_Icc_le {Ψ ψ : ℝ → ℝ} (hΨ : IsNFunction Ψ)
    (hψ_mono : Monotone ψ) (hΨ_int : ∀ t : ℝ, 0 ≤ t → Ψ t = ∫ s in (0 : ℝ)..t, ψ s)
    {a b r : ℝ} (ha : 0 < a) (hab : a < b) (hr1 : r ≠ 1) :
    ∫⁻ t in Ioc a b, ENNReal.ofReal (ψ t * Ψ t ^ (-r)) ≤
      ENNReal.ofReal ((Ψ b ^ (1 - r) - Ψ a ^ (1 - r)) / (1 - r)) := by
  have hΨ_pos : ∀ t : ℝ, 0 < t → 0 < Ψ t := fun t ht ↦ hΨ.pos_of_ne_zero ht.ne'
  have hΨ_mono : StrictMonoOn Ψ (Ici 0) := hΨ.strictMonoOn_Ici
  have hψ_nn : ∀ t : ℝ, 0 < t → 0 ≤ ψ t := fun t ht ↦ by
    by_contra! hneg
    have hle : Ψ t ≤ 0 := by
      rw [hΨ_int t ht.le]
      calc ∫ s in (0 : ℝ)..t, ψ s ≤ ∫ _s in (0 : ℝ)..t, ψ t :=
            intervalIntegral.integral_mono_on ht.le hψ_mono.intervalIntegrable
              intervalIntegrable_const fun s hs ↦ hψ_mono hs.2
        _ = t * ψ t := by simp
        _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht.le hneg.le
    linarith [hΨ_pos t ht]
  let pt : ℕ → ℕ → ℝ := fun n k ↦ a + (k : ℝ) * (b - a) / (2 : ℝ) ^ n
  have hpt_mem : ∀ n k, k ≤ 2 ^ n → pt n k ∈ Icc a b := fun n k hk ↦ by
    dsimp [pt]
    have h2n : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos zero_lt_two n
    refine ⟨le_add_of_nonneg_right (by positivity), ?_⟩
    have hk' : (k : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast hk
    have hdiv : (k : ℝ) * (b - a) / (2 : ℝ) ^ n ≤ b - a := by
      rw [div_le_iff₀ h2n]
      nlinarith
    linarith
  have hpt_step : ∀ n k, pt n (k + 1) - pt n k = (b - a) / (2 : ℝ) ^ n := fun n k ↦ by
    dsimp [pt]; push_cast; ring
  let fn : ℕ → ℝ → ℝ := fun n t ↦
    ∑ k ∈ Finset.range (2 ^ n),
      (Ioc (pt n k) (pt n (k + 1))).indicator
        (fun _ ↦ if 0 ≤ r then ψ (pt n k) * Ψ (pt n (k + 1)) ^ (-r)
                 else ψ (pt n k) * Ψ (pt n k) ^ (-r)) t
  have hfn_meas : ∀ n, Measurable (fn n) := fun n ↦
    Finset.measurable_sum _ fun k _ ↦ measurable_const.indicator measurableSet_Ioc
  have hfn_int : ∀ n,
      ∫⁻ t in Ioc a b, ENNReal.ofReal (fn n t) ≤
        ENNReal.ofReal ((Ψ b ^ (1 - r) - Ψ a ^ (1 - r)) / (1 - r)) := fun n ↦ by
    have hsum_le : ∀ t, ENNReal.ofReal (fn n t) ≤
        ∑ k ∈ Finset.range (2 ^ n),
          (Ioc (pt n k) (pt n (k + 1))).indicator
            (fun _ ↦ ENNReal.ofReal
              (if 0 ≤ r then ψ (pt n k) * Ψ (pt n (k + 1)) ^ (-r)
               else ψ (pt n k) * Ψ (pt n k) ^ (-r))) t := fun t ↦ by
      dsimp [fn]
      have hnn_term : ∀ k ∈ Finset.range (2 ^ n),
          0 ≤ (Ioc (pt n k) (pt n (k + 1))).indicator
            (fun _ ↦ if 0 ≤ r then ψ (pt n k) * Ψ (pt n (k + 1)) ^ (-r)
                     else ψ (pt n k) * Ψ (pt n k) ^ (-r)) t := fun k hk ↦ by
        have hk' : k < 2 ^ n := Finset.mem_range.1 hk
        rw [indicator]
        split_ifs
        · exact mul_nonneg (hψ_nn _ (ha.trans_le (hpt_mem n k hk'.le).1))
            (Real.rpow_nonneg (hΨ_pos _ (ha.trans_le (hpt_mem n (k + 1) (by omega)).1)).le _)
        · exact mul_nonneg (hψ_nn _ (ha.trans_le (hpt_mem n k hk'.le).1))
            (Real.rpow_nonneg (hΨ_pos _ (ha.trans_le (hpt_mem n k hk'.le).1)).le _)
        · exact le_rfl
      rw [ENNReal.ofReal_sum_of_nonneg hnn_term]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      by_cases ht : t ∈ Ioc (pt n k) (pt n (k + 1)) <;> simp [ht]
    have hlint_sum : ∀ (S : Finset ℕ) (g : ℕ → ℝ → ℝ≥0∞), (∀ k, Measurable (g k)) →
        ∫⁻ t, ∑ k ∈ S, g k t = ∑ k ∈ S, ∫⁻ t, g k t := by
      intro S g hg
      induction S using Finset.induction_on with
      | empty => simp
      | @insert k S hnot ih =>
        simp only [Finset.sum_insert hnot]
        rw [lintegral_add_left (hg k), ih]
    calc ∫⁻ t in Ioc a b, ENNReal.ofReal (fn n t)
        ≤ ∫⁻ t, ∑ k ∈ Finset.range (2 ^ n),
            (Ioc (pt n k) (pt n (k + 1))).indicator
              (fun _ ↦ ENNReal.ofReal
                (if 0 ≤ r then ψ (pt n k) * Ψ (pt n (k + 1)) ^ (-r)
                 else ψ (pt n k) * Ψ (pt n k) ^ (-r))) t :=
          (setLIntegral_le_lintegral _ _).trans (lintegral_mono hsum_le)
      _ = ∑ k ∈ Finset.range (2 ^ n),
            ∫⁻ t, (Ioc (pt n k) (pt n (k + 1))).indicator
              (fun _ ↦ ENNReal.ofReal
                (if 0 ≤ r then ψ (pt n k) * Ψ (pt n (k + 1)) ^ (-r)
                 else ψ (pt n k) * Ψ (pt n k) ^ (-r))) t :=
          hlint_sum _ _ fun k ↦ measurable_const.indicator measurableSet_Ioc
      _ ≤ ∑ k ∈ Finset.range (2 ^ n),
            ENNReal.ofReal ((Ψ (pt n (k + 1)) ^ (1 - r) - Ψ (pt n k) ^ (1 - r)) / (1 - r)) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk' : k < 2 ^ n := Finset.mem_range.1 hk
          have hpk : 0 < pt n k := ha.trans_le (hpt_mem n k hk'.le).1
          have hpk1 : 0 < pt n (k + 1) := ha.trans_le (hpt_mem n (k + 1) (by omega)).1
          have hle_pt : pt n k ≤ pt n (k + 1) := by
            linarith [hpt_step n k, div_pos (sub_pos.2 hab) (pow_pos zero_lt_two n)]
          have hΨ_le : Ψ (pt n k) ≤ Ψ (pt n (k + 1)) :=
            hΨ_mono.monotoneOn (mem_Ici.2 hpk.le) (mem_Ici.2 hpk1.le) hle_pt
          have hdiff : (pt n (k + 1) - pt n k) * ψ (pt n k) ≤ Ψ (pt n (k + 1)) - Ψ (pt n k) := by
            rw [hΨ_int (pt n (k + 1)) hpk1.le, hΨ_int (pt n k) hpk.le,
              ← intervalIntegral.integral_add_adjacent_intervals
                hψ_mono.intervalIntegrable hψ_mono.intervalIntegrable,
              add_sub_cancel_left]
            calc (pt n (k + 1) - pt n k) * ψ (pt n k)
                = ∫ _s in (pt n k)..(pt n (k + 1)), ψ (pt n k) := by simp
              _ ≤ ∫ s in (pt n k)..(pt n (k + 1)), ψ s :=
                  intervalIntegral.integral_mono_on hle_pt intervalIntegrable_const
                    hψ_mono.intervalIntegrable fun s hs ↦ hψ_mono hs.1
          have hnn_prod : 0 ≤ (if 0 ≤ r then ψ (pt n k) * Ψ (pt n (k + 1)) ^ (-r)
              else ψ (pt n k) * Ψ (pt n k) ^ (-r)) := by
            split_ifs
            · exact mul_nonneg (hψ_nn _ hpk) (Real.rpow_nonneg (hΨ_pos _ hpk1).le _)
            · exact mul_nonneg (hψ_nn _ hpk) (Real.rpow_nonneg (hΨ_pos _ hpk).le _)
          rw [lintegral_indicator measurableSet_Ioc, setLIntegral_const, Real.volume_Ioc,
            ← ENNReal.ofReal_mul hnn_prod]
          refine ENNReal.ofReal_le_ofReal ?_
          by_cases hr0 : 0 ≤ r
          · simp only [hr0, ↓reduceIte]
            calc (ψ (pt n k) * Ψ (pt n (k + 1)) ^ (-r)) * (pt n (k + 1) - pt n k)
                = Ψ (pt n (k + 1)) ^ (-r) * ((pt n (k + 1) - pt n k) * ψ (pt n k)) := by ring
              _ ≤ Ψ (pt n (k + 1)) ^ (-r) * (Ψ (pt n (k + 1)) - Ψ (pt n k)) :=
                  mul_le_mul_of_nonneg_left hdiff (Real.rpow_nonneg (hΨ_pos _ hpk1).le _)
              _ ≤ (Ψ (pt n (k + 1)) ^ (1 - r) - Ψ (pt n k) ^ (1 - r)) / (1 - r) :=
                  rpow_neg_mul_sub_le_sub_div (hΨ_pos _ hpk) hΨ_le hr0 hr1
          · simp only [hr0, ↓reduceIte]
            calc (ψ (pt n k) * Ψ (pt n k) ^ (-r)) * (pt n (k + 1) - pt n k)
                = Ψ (pt n k) ^ (-r) * ((pt n (k + 1) - pt n k) * ψ (pt n k)) := by ring
              _ ≤ Ψ (pt n k) ^ (-r) * (Ψ (pt n (k + 1)) - Ψ (pt n k)) :=
                  mul_le_mul_of_nonneg_left hdiff (Real.rpow_nonneg (hΨ_pos _ hpk).le _)
              _ ≤ (Ψ (pt n (k + 1)) ^ (1 - r) - Ψ (pt n k) ^ (1 - r)) / (1 - r) :=
                  rpow_neg_mul_sub_le_sub_div_of_neg (hΨ_pos _ hpk) hΨ_le (not_le.1 hr0)
      _ = ENNReal.ofReal ((Ψ b ^ (1 - r) - Ψ a ^ (1 - r)) / (1 - r)) := by
          have hnn_tel : ∀ k ∈ Finset.range (2 ^ n),
              0 ≤ (Ψ (pt n (k + 1)) ^ (1 - r) - Ψ (pt n k) ^ (1 - r)) / (1 - r) := fun k hk ↦ by
            have hk' : k < 2 ^ n := Finset.mem_range.1 hk
            have hpk : 0 < pt n k := ha.trans_le (hpt_mem n k hk'.le).1
            have hpk1 : 0 < pt n (k + 1) := ha.trans_le (hpt_mem n (k + 1) (by omega)).1
            have hle_pt : pt n k ≤ pt n (k + 1) := by
              linarith [hpt_step n k, div_pos (sub_pos.2 hab) (pow_pos zero_lt_two n)]
            have hΨ_le : Ψ (pt n k) ≤ Ψ (pt n (k + 1)) :=
              hΨ_mono.monotoneOn (mem_Ici.2 hpk.le) (mem_Ici.2 hpk1.le) hle_pt
            by_cases hr0 : 0 ≤ r
            · exact (mul_nonneg (Real.rpow_nonneg (hΨ_pos _ hpk1).le _)
                (sub_nonneg.2 hΨ_le)).trans
                (rpow_neg_mul_sub_le_sub_div (hΨ_pos _ hpk) hΨ_le hr0 hr1)
            · exact (mul_nonneg (Real.rpow_nonneg (hΨ_pos _ hpk).le _)
                (sub_nonneg.2 hΨ_le)).trans
                (rpow_neg_mul_sub_le_sub_div_of_neg (hΨ_pos _ hpk) hΨ_le (not_le.1 hr0))
          rw [← ENNReal.ofReal_sum_of_nonneg hnn_tel]
          simp_rw [sub_div]
          rw [Finset.sum_range_sub (fun k ↦ Ψ (pt n k) ^ (1 - r) / (1 - r))]
          have h0 : pt n 0 = a := by simp [pt]
          have hend : pt n (2 ^ n) = b := by
            dsimp [pt]
            rw [Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel_left₀ _ (pow_ne_zero n two_ne_zero)]
            ring
          rw [h0, hend, ← sub_div]
  have hae_lim : ∀ᵐ t ∂volume.restrict (Ioc a b),
      Tendsto (fun n ↦ ENNReal.ofReal (fn n t)) atTop
        (𝓝 (ENNReal.ofReal (ψ t * Ψ t ^ (-r)))) := by
    have hcnt : {t : ℝ | ¬ ContinuousAt ψ t}.Countable := hψ_mono.countable_not_continuousAt
    have hae_cont : ∀ᵐ t ∂volume.restrict (Ioc a b), ContinuousAt ψ t :=
      ae_restrict_of_ae (ae_iff.2 (by simpa using hcnt.measure_zero volume))
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hae_cont] with t ht hcont
    have huniq : ∀ n, ∃! k ∈ Finset.range (2 ^ n), t ∈ Ioc (pt n k) (pt n (k + 1)) := by
      intro n
      have h2n : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos zero_lt_two n
      let m : ℕ := ⌈(t - a) * (2 : ℝ) ^ n / (b - a)⌉₊ - 1
      have hpos_ceil : 1 ≤ ⌈(t - a) * (2 : ℝ) ^ n / (b - a)⌉₊ := by
        rw [Nat.one_le_iff_ne_zero]
        intro h0
        have hle0 : (t - a) * (2 : ℝ) ^ n / (b - a) ≤ 0 := Nat.ceil_eq_zero.1 h0
        have : t - a ≤ 0 := by
          rw [div_le_iff₀ (sub_pos.2 hab), zero_mul] at hle0
          exact nonpos_of_mul_nonpos_left hle0 h2n
        linarith [ht.1]
      have hm_lt : m < 2 ^ n := by
        dsimp [m]
        have hlt_ceil : ⌈(t - a) * (2 : ℝ) ^ n / (b - a)⌉₊ ≤ 2 ^ n := by
          rw [Nat.ceil_le, Nat.cast_pow, Nat.cast_ofNat, div_le_iff₀ (sub_pos.2 hab)]
          nlinarith [ht.2]
        omega
      have hm_lo : pt n m < t := by
        dsimp [pt, m]
        rw [Nat.cast_sub hpos_ceil, Nat.cast_one]
        have hlt_c : (⌈(t - a) * (2 : ℝ) ^ n / (b - a)⌉₊ : ℝ) - 1 <
            (t - a) * (2 : ℝ) ^ n / (b - a) := by
          linarith [Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (t - a) * (2 : ℝ) ^ n / (b - a) by
            exact div_nonneg (mul_nonneg (sub_nonneg.2 ht.1.le) h2n.le) (sub_nonneg.2 hab.le))]
        rw [lt_div_iff₀ (sub_pos.2 hab)] at hlt_c
        rw [← sub_pos]
        have : t - (a + ((⌈(t - a) * (2 : ℝ) ^ n / (b - a)⌉₊ : ℝ) - 1) * (b - a) / (2 : ℝ) ^ n) =
            ((t - a) * (2 : ℝ) ^ n - ((⌈(t - a) * (2 : ℝ) ^ n / (b - a)⌉₊ : ℝ) - 1) * (b - a)) /
              (2 : ℝ) ^ n := by field_simp; ring
        rw [this]
        exact div_pos (sub_pos.2 hlt_c) h2n
      have hm_hi : t ≤ pt n (m + 1) := by
        dsimp [pt, m]
        have hm1_cast : ((⌈(t - a) * (2 : ℝ) ^ n / (b - a)⌉₊ - 1 + 1 : ℕ) : ℝ) =
            (⌈(t - a) * (2 : ℝ) ^ n / (b - a)⌉₊ : ℝ) := by
          rw [Nat.sub_add_cancel hpos_ceil]
        rw [hm1_cast]
        have hge_c := Nat.le_ceil ((t - a) * (2 : ℝ) ^ n / (b - a))
        rw [div_le_iff₀ (sub_pos.2 hab)] at hge_c
        rw [← sub_nonneg]
        have : a + (⌈(t - a) * (2 : ℝ) ^ n / (b - a)⌉₊ : ℝ) * (b - a) / (2 : ℝ) ^ n - t =
            ((⌈(t - a) * (2 : ℝ) ^ n / (b - a)⌉₊ : ℝ) * (b - a) - (t - a) * (2 : ℝ) ^ n) /
              (2 : ℝ) ^ n := by field_simp; ring
        rw [this]
        exact div_nonneg (sub_nonneg.2 hge_c) h2n.le
      refine ⟨m, ⟨Finset.mem_range.2 hm_lt, hm_lo, hm_hi⟩, fun k ⟨_, _, hhi⟩ ↦ ?_⟩
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hk1 : k + 1 ≤ m := hlt
        have h1 : pt n (k + 1) ≤ pt n m := by dsimp [pt]; gcongr
        linarith
      · have hm1 : m + 1 ≤ k := hgt
        have h1 : pt n (m + 1) ≤ pt n k := by dsimp [pt]; gcongr
        linarith
    choose k hk_mem hk_uniq using huniq
    have hfn_eq : ∀ n, fn n t =
        if 0 ≤ r then ψ (pt n (k n)) * Ψ (pt n (k n + 1)) ^ (-r)
        else ψ (pt n (k n)) * Ψ (pt n (k n)) ^ (-r) := fun n ↦ by
      dsimp [fn]
      rw [Finset.sum_eq_single (k n)]
      · rw [indicator_of_mem (hk_mem n).2]
      · intro j hj hne
        rw [indicator_of_notMem]
        intro hmem
        exact hne (hk_uniq n j ⟨hj, hmem⟩)
      · intro hnot
        exact absurd (hk_mem n).1 hnot
    have hstep_zero : Tendsto (fun n : ℕ ↦ (b - a) / (2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
    have hlim_lo : Tendsto (fun n ↦ pt n (k n)) atTop (𝓝 t) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le
        (g := fun n ↦ t - (b - a) / (2 : ℝ) ^ n) (h := fun _ ↦ t)
        (by simpa using tendsto_const_nhds.sub hstep_zero) tendsto_const_nhds
        (fun n ↦ by linarith [(hk_mem n).2.2, hpt_step n (k n)])
        (fun n ↦ (hk_mem n).2.1.le)
    have hlim_hi : Tendsto (fun n ↦ pt n (k n + 1)) atTop (𝓝 t) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le
        (g := fun _ ↦ t) (h := fun n ↦ t + (b - a) / (2 : ℝ) ^ n)
        tendsto_const_nhds (by simpa using tendsto_const_nhds.add hstep_zero)
        (fun n ↦ (hk_mem n).2.2)
        (fun n ↦ by linarith [(hk_mem n).2.1, hpt_step n (k n)])
    have hψ_lim : Tendsto (fun n ↦ ψ (pt n (k n))) atTop (𝓝 (ψ t)) :=
      hcont.tendsto.comp hlim_lo
    have hΨ_pos_t : 0 < Ψ t := hΨ_pos t (ha.trans ht.1)
    have hΨ_rpow_lim_hi : Tendsto (fun n ↦ Ψ (pt n (k n + 1)) ^ (-r)) atTop (𝓝 (Ψ t ^ (-r))) :=
      (Real.continuousAt_rpow_const _ _ (Or.inl hΨ_pos_t.ne')).tendsto.comp
        ((hΨ.continuous.tendsto t).comp hlim_hi)
    have hΨ_rpow_lim_lo : Tendsto (fun n ↦ Ψ (pt n (k n)) ^ (-r)) atTop (𝓝 (Ψ t ^ (-r))) :=
      (Real.continuousAt_rpow_const _ _ (Or.inl hΨ_pos_t.ne')).tendsto.comp
        ((hΨ.continuous.tendsto t).comp hlim_lo)
    refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
    simp_rw [hfn_eq]
    by_cases hr0 : 0 ≤ r
    · simp only [hr0, ↓reduceIte]
      exact hψ_lim.mul hΨ_rpow_lim_hi
    · simp only [hr0, ↓reduceIte]
      exact hψ_lim.mul hΨ_rpow_lim_lo
  calc ∫⁻ t in Ioc a b, ENNReal.ofReal (ψ t * Ψ t ^ (-r))
      = ∫⁻ t in Ioc a b, Filter.atTop.liminf (fun n ↦ ENNReal.ofReal (fn n t)) :=
        lintegral_congr_ae (hae_lim.mono fun t ht ↦ ht.liminf_eq.symm)
    _ ≤ Filter.atTop.liminf (fun n ↦ ∫⁻ t in Ioc a b, ENNReal.ofReal (fn n t)) :=
        lintegral_liminf_le fun n ↦ ENNReal.measurable_ofReal.comp (hfn_meas n)
    _ ≤ ENNReal.ofReal ((Ψ b ^ (1 - r) - Ψ a ^ (1 - r)) / (1 - r)) :=
        liminf_le_of_frequently_le (Eventually.of_forall hfn_int).frequently (by isBoundedDefault)

/-- Stieltjes-type integration bound near `0` on `Ioo 0 b` for `r < 1`. -/
theorem lintegral_deriv_mul_rpow_Ioo_le {Ψ ψ : ℝ → ℝ} (hΨ : IsNFunction Ψ)
    (hψ_mono : Monotone ψ) (hΨ_int : ∀ t : ℝ, 0 ≤ t → Ψ t = ∫ s in (0 : ℝ)..t, ψ s)
    {b r : ℝ} (hb : 0 < b) (hr : r < 1) :
    ∫⁻ t in Ioo 0 b, ENNReal.ofReal (ψ t * Ψ t ^ (-r)) ≤
      ENNReal.ofReal (Ψ b ^ (1 - r) / (1 - r)) := by
  have h1r : 0 < 1 - r := sub_pos.2 hr
  let a : ℕ → ℝ := fun n ↦ b / (n + 2 : ℝ)
  have ha_pos : ∀ n, 0 < a n := fun n ↦ div_pos hb (by positivity)
  have ha_lt : ∀ n, a n < b := fun n ↦
    div_lt_self hb (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have ha_anti : Antitone a := fun m n hmn ↦
    div_le_div_of_nonneg_left hb.le (by positivity) (by gcongr)
  have ha_lim : Tendsto a atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hunion : Ioo (0 : ℝ) b = ⋃ n : ℕ, Ioo (a n) b := by
    ext t
    simp only [mem_Ioo, mem_iUnion]
    refine ⟨fun ⟨ht0, htb⟩ ↦ ?_, fun ⟨n, hlo, hhi⟩ ↦ ⟨(ha_pos n).trans hlo, hhi⟩⟩
    obtain ⟨n, hn⟩ := ((tendsto_order.1 ha_lim).2 t ht0).exists
    exact ⟨n, hn, htb⟩
  have hind : (⋃ n : ℕ, Ioo (a n) b).indicator (fun t ↦ ENNReal.ofReal (ψ t * Ψ t ^ (-r))) =
      ⨆ n : ℕ, (Ioo (a n) b).indicator (fun t ↦ ENNReal.ofReal (ψ t * Ψ t ^ (-r))) := by
    ext t
    simp only [iSup_apply]
    by_cases ht : t ∈ ⋃ n : ℕ, Ioo (a n) b
    · rw [indicator_of_mem ht]
      obtain ⟨n₀, hn₀⟩ := mem_iUnion.1 ht
      refine le_antisymm ((indicator_of_mem hn₀ _).symm.trans_le
        (le_iSup (fun n ↦ (Ioo (a n) b).indicator
          (fun t ↦ ENNReal.ofReal (ψ t * Ψ t ^ (-r))) t) n₀)) ?_
      refine iSup_le fun n ↦ ?_
      by_cases hn : t ∈ Ioo (a n) b
      · rw [indicator_of_mem hn]
      · rw [indicator_of_notMem hn]; exact zero_le
    · rw [indicator_of_notMem ht]
      symm
      refine ENNReal.iSup_eq_zero.2 fun n ↦ ?_
      rw [indicator_of_notMem fun hn ↦ ht (mem_iUnion.2 ⟨n, hn⟩)]
  calc ∫⁻ t in Ioo (0 : ℝ) b, ENNReal.ofReal (ψ t * Ψ t ^ (-r))
      = ∫⁻ t, ⨆ n, (Ioo (a n) b).indicator (fun t ↦ ENNReal.ofReal (ψ t * Ψ t ^ (-r))) t := by
          rw [hunion, ← lintegral_indicator (MeasurableSet.iUnion fun _ ↦ measurableSet_Ioo), hind]
          simp only [iSup_apply]
    _ = ⨆ n, ∫⁻ t, (Ioo (a n) b).indicator (fun t ↦ ENNReal.ofReal (ψ t * Ψ t ^ (-r))) t :=
          lintegral_iSup
            (fun n ↦ Measurable.indicator
              (ENNReal.measurable_ofReal.comp
                (hψ_mono.measurable.mul (hΨ.continuous.measurable.pow_const (-r))))
              measurableSet_Ioo)
            (fun m n hmn t ↦ indicator_le_indicator_of_subset
              (Ioo_subset_Ioo_left (ha_anti hmn)) (fun _ ↦ zero_le) t)
    _ ≤ ENNReal.ofReal (Ψ b ^ (1 - r) / (1 - r)) := by
          refine iSup_le fun n ↦ ?_
          rw [lintegral_indicator measurableSet_Ioo]
          refine (lintegral_mono_set Ioo_subset_Ioc_self).trans
            ((lintegral_deriv_mul_rpow_Icc_le hΨ hψ_mono hΨ_int
              (ha_pos n) (ha_lt n) hr.ne).trans ?_)
          refine ENNReal.ofReal_le_ofReal ?_
          gcongr
          exact sub_le_self _ (Real.rpow_nonneg (hΨ.nonneg _) _)

/-- Stieltjes-type integration bound at infinity on `Ioi a` for `1 < r`. -/
theorem lintegral_deriv_mul_rpow_Ioi_le {Ψ ψ : ℝ → ℝ} (hΨ : IsNFunction Ψ)
    (hψ_mono : Monotone ψ) (hΨ_int : ∀ t : ℝ, 0 ≤ t → Ψ t = ∫ s in (0 : ℝ)..t, ψ s)
    {a r : ℝ} (ha : 0 < a) (hr : 1 < r) :
    ∫⁻ t in Ioi a, ENNReal.ofReal (ψ t * Ψ t ^ (-r)) ≤
      ENNReal.ofReal (Ψ a ^ (1 - r) / (r - 1)) := by
  have hr1 : 0 < r - 1 := sub_pos.2 hr
  let b : ℕ → ℝ := fun n ↦ a + (n + 1 : ℝ)
  have hb_gt : ∀ n, a < b n := fun n ↦ by dsimp [b]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hb_mono : Monotone b := fun m n hmn ↦ by dsimp [b]; gcongr
  have hunion : Ioi a = ⋃ n : ℕ, Ioc a (b n) := by
    ext t
    simp only [mem_Ioi, mem_iUnion, mem_Ioc]
    refine ⟨fun hta ↦ ?_, fun ⟨n, hlo, _⟩ ↦ hlo⟩
    obtain ⟨n, hn⟩ := exists_nat_ge t
    exact ⟨n, hta, by dsimp [b]; linarith [ha]⟩
  have hind : (⋃ n : ℕ, Ioc a (b n)).indicator (fun t ↦ ENNReal.ofReal (ψ t * Ψ t ^ (-r))) =
      ⨆ n : ℕ, (Ioc a (b n)).indicator (fun t ↦ ENNReal.ofReal (ψ t * Ψ t ^ (-r))) := by
    ext t
    simp only [iSup_apply]
    by_cases ht : t ∈ ⋃ n : ℕ, Ioc a (b n)
    · rw [indicator_of_mem ht]
      obtain ⟨n₀, hn₀⟩ := mem_iUnion.1 ht
      refine le_antisymm ((indicator_of_mem hn₀ _).symm.trans_le
        (le_iSup (fun n ↦ (Ioc a (b n)).indicator
          (fun t ↦ ENNReal.ofReal (ψ t * Ψ t ^ (-r))) t) n₀)) ?_
      refine iSup_le fun n ↦ ?_
      by_cases hn : t ∈ Ioc a (b n)
      · rw [indicator_of_mem hn]
      · rw [indicator_of_notMem hn]; exact zero_le
    · rw [indicator_of_notMem ht]
      symm
      refine ENNReal.iSup_eq_zero.2 fun n ↦ ?_
      rw [indicator_of_notMem fun hn ↦ ht (mem_iUnion.2 ⟨n, hn⟩)]
  calc ∫⁻ t in Ioi a, ENNReal.ofReal (ψ t * Ψ t ^ (-r))
      = ∫⁻ t, ⨆ n, (Ioc a (b n)).indicator (fun t ↦ ENNReal.ofReal (ψ t * Ψ t ^ (-r))) t := by
          rw [hunion, ← lintegral_indicator (MeasurableSet.iUnion fun _ ↦ measurableSet_Ioc), hind]
          simp only [iSup_apply]
    _ = ⨆ n, ∫⁻ t, (Ioc a (b n)).indicator (fun t ↦ ENNReal.ofReal (ψ t * Ψ t ^ (-r))) t :=
          lintegral_iSup
            (fun n ↦ Measurable.indicator
              (ENNReal.measurable_ofReal.comp
                (hψ_mono.measurable.mul (hΨ.continuous.measurable.pow_const (-r))))
              measurableSet_Ioc)
            (fun m n hmn t ↦ indicator_le_indicator_of_subset
              (Ioc_subset_Ioc_right (hb_mono hmn)) (fun _ ↦ zero_le) t)
    _ ≤ ENNReal.ofReal (Ψ a ^ (1 - r) / (r - 1)) := by
          refine iSup_le fun n ↦ ?_
          rw [lintegral_indicator measurableSet_Ioc]
          refine (lintegral_deriv_mul_rpow_Icc_le hΨ hψ_mono hΨ_int ha (hb_gt n) hr.ne').trans ?_
          refine ENNReal.ofReal_le_ofReal ?_
          have hrew : (Ψ (b n) ^ (1 - r) - Ψ a ^ (1 - r)) / (1 - r) =
              (Ψ a ^ (1 - r) - Ψ (b n) ^ (1 - r)) / (r - 1) := by
            have : -(1 - r) = r - 1 := by ring
            rw [← neg_div_neg_eq, neg_sub, this]
          rw [hrew]
          gcongr
          exact sub_le_self _ (Real.rpow_nonneg (hΨ.nonneg _) _)

end LayercakeAndMonotonicityHelpers

end Papers.arxiv_2610_38455
