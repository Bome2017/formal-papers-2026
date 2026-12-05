module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rakesh K Jha, Akhil U Nair, Prasant
   Samantray, Sashideep Gutti, "Generation and purification of excited spacetimes using
   Schwarzian derivative", arXiv:2607.26693 (v1), https://arxiv.org/abs/2607.26693. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_26693.RindlerDescendants

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Positivity

/-!
# Vacuum Purification and Flux-Preserving Sibling Spacetimes (Sections V–VI, Appendix C)

Formalization of Sections V–VI and Appendix C (`Eqs. (6.1.0.1)–(6.1.0.4)`, `(6.1.0.18)–(6.1.0.26)`,
`(7.0.0.1)–(7.0.0.2)`, `(Diamondu)`, `(Diamondv)`, `Apn3.1–Apn3.13`, `Fig_13`, `Fig_14`) of
`arXiv:2607.26693v1`:

* Purification ODE `S(u) - (α²/2)(u')² = 0` via the Virasoro stress tensor, Polyanin–Zaitsev
  reduction, pullback metric law, and counterexample + sharp repair for the missing factor of `1/2`
  in `Eqs. (6.1.0.1)–(6.1.0.3)` / `Apn3.1–Apn3.8`.
* Right-sector and left-sector partial purifications and full Rindler purification of the `LRR1`
  diamond (`Fig_14`), including counterexample + sharp repair for the sign misprint in
  `Eq. (6.1.0.21)`.
* Flux-preserving sibling ODE `S(u₁) - (α²/2)(u₁')² = -α²/2`, Polyanin–Zaitsev derivation, and
  the nested diamond sibling family (`Fig_13`) with exact `e^{-2Δ}` conformal metric scaling,
  cocycle flux preservation, and Bogoliubov modulus invariance.
-/

public section

open Bundle Filter MeasureTheory Set Topology TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

namespace Papers.arxiv_2607_26693

/-! ### 1. Purification ODE, Polyanin–Zaitsev Reduction, and Repair (`Sec. V`, `App. C`) -/

/-- Pointwise equivalence between zero transformed stress-energy flux from a constant vacuum flux
`ħ α² / (48π)` and the Schwarzian purification ODE `S(u, x) - (α² / 2) (u'(x))² = 0`. -/
theorem purificationFlux_eq_zero_iff_ode {α ℏ : ℝ} (hℏ : ℏ ≠ 0) (u : ℝ → ℝ) (x : ℝ) :
    stressTensorTransform (fun _ ↦ ℏ * α ^ 2 / (48 * Real.pi)) u (centralCharge ℏ) x = 0 ↔
      Dynamics.schwarzian u x - (α ^ 2 / 2) * deriv u x ^ 2 = 0 := by
  have hc : -(ℏ / (24 * Real.pi)) ≠ 0 :=
    neg_ne_zero.mpr (div_ne_zero hℏ (mul_ne_zero (by norm_num) Real.pi_ne_zero))
  have hfac : stressTensorTransform (fun _ ↦ ℏ * α ^ 2 / (48 * Real.pi)) u (centralCharge ℏ) x =
      -(ℏ / (24 * Real.pi)) * (Dynamics.schwarzian u x - (α ^ 2 / 2) * deriv u x ^ 2) := by
    rw [stressTensorTransform_centralCharge]; ring
  rw [hfac, mul_eq_zero, or_iff_right hc]

/-- **General purification classification (`Eqs. (6.1.0.1)–(6.1.0.3)` repaired)**: on an open
connected interval `I`, for `α, ℏ ≠ 0` and `C³` noncritical `u`, the transformed stress tensor
vanishes on `I` iff `u(U) = α⁻¹ log |(a U + b) / (c U + d)|` for a nondegenerate Möbius map. -/
theorem purificationFlux_eq_zero_iff_log_moebius {I : Set ℝ} (hI : IsOpen I) (hIc : IsConnected I)
    {α ℏ : ℝ} (hα : α ≠ 0) (hℏ : ℏ ≠ 0) {u : ℝ → ℝ} (hu : ∀ x ∈ I, ContDiffAt ℝ 3 u x)
    (hderiv : ∀ x ∈ I, deriv u x ≠ 0) :
    (∀ x ∈ I,
        stressTensorTransform (fun _ ↦ ℏ * α ^ 2 / (48 * Real.pi)) u (centralCharge ℏ) x = 0) ↔
      ∃ a b c d : ℝ, a * d - b * c ≠ 0 ∧
        ∀ x ∈ I, c * x + d ≠ 0 ∧ 0 < (a * x + b) / (c * x + d) ∧
          u x = α⁻¹ * Real.log |(a * x + b) / (c * x + d)| :=
  (forall₂_congr fun x _ ↦ purificationFlux_eq_zero_iff_ode hℏ u x).trans
    (Dynamics.schwarzian_sub_half_sq_mul_deriv_sq_eq_zero_iff hI hIc hα hu hderiv)

private lemma iteratedDeriv_two_affine (C₁ D₁ x : ℝ) :
    iteratedDeriv 2 (fun z : ℝ ↦ C₁ * z + D₁) x = 0 := by
  have hd1 : deriv (fun z : ℝ ↦ C₁ * z + D₁) = fun _ : ℝ ↦ C₁ := by
    ext z; simp [(((hasDerivAt_id' z).const_mul C₁).add_const D₁).deriv]
  simp only [iteratedDeriv_succ, iteratedDeriv_zero, hd1, deriv_const']

private lemma iteratedDeriv_two_coshLike (A₁ B₁ k y : ℝ) :
    iteratedDeriv 2 (fun z : ℝ ↦ A₁ * Real.exp (k * z) + B₁ * Real.exp (-k * z)) y =
      k ^ 2 * (A₁ * Real.exp (k * y) + B₁ * Real.exp (-k * y)) := by
  have hd1 : deriv (fun z : ℝ ↦ A₁ * Real.exp (k * z) + B₁ * Real.exp (-k * z)) =
      fun z : ℝ ↦ k * A₁ * Real.exp (k * z) - k * B₁ * Real.exp (-k * z) := by
    ext z
    have hA : HasDerivAt (fun w ↦ A₁ * Real.exp (k * w)) (k * A₁ * Real.exp (k * z)) z :=
      ((((hasDerivAt_id' z).const_mul k).exp).const_mul A₁).congr_deriv (by ring)
    have hB : HasDerivAt (fun w ↦ B₁ * Real.exp (-k * w)) (-(k * B₁ * Real.exp (-k * z))) z :=
      ((((hasDerivAt_id' z).const_mul (-k)).exp).const_mul B₁).congr_deriv (by ring)
    have hAB : HasDerivAt (fun w ↦ A₁ * Real.exp (k * w) + B₁ * Real.exp (-k * w))
        (k * A₁ * Real.exp (k * z) - k * B₁ * Real.exp (-k * z)) z :=
      (hA.add hB).congr_deriv (by ring)
    exact hAB.deriv
  have hd2 : HasDerivAt (fun z ↦ k * A₁ * Real.exp (k * z) - k * B₁ * Real.exp (-k * z))
      (k ^ 2 * (A₁ * Real.exp (k * y) + B₁ * Real.exp (-k * y))) y := by
    have hA : HasDerivAt (fun w ↦ k * A₁ * Real.exp (k * w))
        (k ^ 2 * A₁ * Real.exp (k * y)) y :=
      ((((hasDerivAt_id' y).const_mul k).exp).const_mul (k * A₁)).congr_deriv (by ring)
    have hB : HasDerivAt (fun w ↦ k * B₁ * Real.exp (-k * w))
        (-(k ^ 2 * B₁ * Real.exp (-k * y))) y :=
      ((((hasDerivAt_id' y).const_mul (-k)).exp).const_mul (k * B₁)).congr_deriv (by ring)
    exact (hA.sub hB).congr_deriv (by ring)
  simp only [iteratedDeriv_succ, iteratedDeriv_zero, hd1, hd2.deriv]

/-- **Polyanin–Zaitsev reduction for the purification ODE (repaired `Apn3.2–Apn3.7`)**: with
`w(z) = C₁ z + D₁` (`w'' = 0`) and `u_PZ(y) = A₁ e^{(α/2)y} + B₁ e^{-(α/2)y}`, any local
conjugacy `s(u(z)) = t(z) + c₀` (`t' = w⁻²`, `s' = u_PZ⁻²`) yields `2 u''' u' - 3 (u'')² =
α² (u')⁴` and `S(u, x) - (α²/2)(u'(x))² = 0`. -/
theorem purificationODE_polyanin_zaitsev {u t s : ℝ → ℝ} {α A₁ B₁ C₁ D₁ x c₀ : ℝ}
    (hu : ContDiffAt ℝ 3 u x)
    (hw0 : C₁ * x + D₁ ≠ 0)
    (hu0 : A₁ * Real.exp ((α / 2) * u x) + B₁ * Real.exp (-(α / 2) * u x) ≠ 0)
    (hs : ContDiffAt ℝ 3 s (u x))
    (ht_deriv : ∀ᶠ z in 𝓝 x, deriv t z = (C₁ * z + D₁)⁻¹ ^ 2)
    (hs_deriv : ∀ᶠ y in 𝓝 (u x),
      deriv s y = (A₁ * Real.exp ((α / 2) * y) + B₁ * Real.exp (-(α / 2) * y))⁻¹ ^ 2)
    (hconj : ∀ᶠ z in 𝓝 x, s (u z) = t z + c₀) :
    2 * iteratedDeriv 3 u x * deriv u x - 3 * iteratedDeriv 2 u x ^ 2 = α ^ 2 * deriv u x ^ 4 ∧
      Dynamics.schwarzian u x - (α ^ 2 / 2) * deriv u x ^ 2 = 0 := by
  let w : ℝ → ℝ := fun z ↦ C₁ * z + D₁
  let uPZ : ℝ → ℝ := fun y ↦ A₁ * Real.exp ((α / 2) * y) + B₁ * Real.exp (-(α / 2) * y)
  have hw_c2 : ContDiffAt ℝ 2 w x := by fun_prop
  have huPZ_c2 : ContDiffAt ℝ 2 uPZ (u x) := by fun_prop
  have hPZ := Dynamics.schwarzian_polyanin_zaitsev hu hw_c2 hw0 huPZ_c2 hu0 hs ht_deriv hs_deriv
    hconj
  have hPZ_mul := Dynamics.schwarzian_polyanin_zaitsev_mul hu hw_c2 hw0 huPZ_c2 hu0 hs ht_deriv
    hs_deriv hconj
  have hw2 : iteratedDeriv 2 w x = 0 := iteratedDeriv_two_affine C₁ D₁ x
  have hu2 : iteratedDeriv 2 uPZ (u x) = (α / 2) ^ 2 * uPZ (u x) := by
    simpa [uPZ, neg_div] using iteratedDeriv_two_coshLike A₁ B₁ (α / 2) (u x)
  have huPZ0 : uPZ (u x) ≠ 0 := hu0
  rw [hw2, hu2] at hPZ hPZ_mul
  refine ⟨?_, ?_⟩
  · rw [hPZ_mul]; field_simp [huPZ0]; ring
  · rw [hPZ]; field_simp [huPZ0]; ring

/-- Pullback metric transformation law (`Eq. (6.1.0.4)`): postcomposing `1D` conformal charts
`Φ_U : ℝ ≃ₘ I_U` and `Φ_V : ℝ ≃ₘ I_V` with global `C^∞` diffeomorphisms `φ_U, φ_V : ℝ ≃ₘ ℝ`
multiplies `conformalWedgeMetricUV Φ_U Φ_V` by `φ_U'(U_p) φ_V'(V_p)`. -/
theorem purification_pullback_metric_rule {I_U I_V : Opens ℝ}
    (Φ_U : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ I_U) (Φ_V : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ I_V)
    (φ_U φ_V : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) (p : ℝ × ℝ) (w₁ w₂ : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    conformalWedgeMetricUV (φ_U.trans Φ_U) (φ_V.trans Φ_V) p w₁ w₂ =
      (deriv φ_U p.1 * deriv φ_V p.2) *
        conformalWedgeMetricUV Φ_U Φ_V (φ_U p.1, φ_V p.2) w₁ w₂ := by
  have hdU : deriv (fun s ↦ ((φ_U.trans Φ_U) s : ℝ)) p.1 =
      deriv (fun s ↦ (Φ_U s : ℝ)) (φ_U p.1) * deriv φ_U p.1 := by
    change deriv ((fun s ↦ (Φ_U s : ℝ)) ∘ (⇑φ_U)) p.1 = _
    have hΦ : DifferentiableAt ℝ (fun s ↦ (Φ_U s : ℝ)) (φ_U p.1) :=
      ((contMDiff_subtype_val.comp Φ_U.contMDiff).mdifferentiable (by simp) _).differentiableAt
    have hφ : DifferentiableAt ℝ (⇑φ_U) p.1 :=
      (φ_U.contMDiff.mdifferentiable (by simp) _).differentiableAt
    exact deriv_comp p.1 hΦ hφ
  have hdV : deriv (fun s ↦ ((φ_V.trans Φ_V) s : ℝ)) p.2 =
      deriv (fun s ↦ (Φ_V s : ℝ)) (φ_V p.2) * deriv φ_V p.2 := by
    change deriv ((fun s ↦ (Φ_V s : ℝ)) ∘ (⇑φ_V)) p.2 = _
    have hΦ : DifferentiableAt ℝ (fun s ↦ (Φ_V s : ℝ)) (φ_V p.2) :=
      ((contMDiff_subtype_val.comp Φ_V.contMDiff).mdifferentiable (by simp) _).differentiableAt
    have hφ : DifferentiableAt ℝ (⇑φ_V) p.2 :=
      (φ_V.contMDiff.mdifferentiable (by simp) _).differentiableAt
    exact deriv_comp p.2 hΦ hφ
  have h1 := conformalWedgeMetricUV_apply (φ_U.trans Φ_U) (φ_V.trans Φ_V) p w₁ w₂
  have h2 := conformalWedgeMetricUV_apply Φ_U Φ_V (φ_U p.1, φ_V p.2) w₁ w₂
  rw [h1, h2, hdU, hdV]
  ring

private lemma moebius_log_contDiff_and_deriv {α a b c d U_p : ℝ} (hα : α ≠ 0)
    (hdet : a * d - b * c ≠ 0) (hden : c * U_p + d ≠ 0)
    (hpos : 0 < (a * U_p + b) / (c * U_p + d)) :
    let u : ℝ → ℝ := fun y ↦ α⁻¹ * Real.log |(a * y + b) / (c * y + d)|
    ContDiffAt ℝ 3 u U_p ∧ deriv u U_p ≠ 0 ∧
      (∀ᶠ y in 𝓝 U_p, Real.exp (α * u y) = (a * y + b) / (c * y + d)) := by
  intro u
  have hcont : ContinuousAt (fun y ↦ (a * y + b) / (c * y + d)) U_p :=
    ContinuousAt.div (by fun_prop) (by fun_prop) hden
  have h_ev_pos : ∀ᶠ y in 𝓝 U_p, 0 < (a * y + b) / (c * y + d) :=
    hcont.eventually (lt_mem_nhds hpos)
  have hu_ev : u =ᶠ[𝓝 U_p] fun y ↦ α⁻¹ * Real.log ((a * y + b) / (c * y + d)) :=
    h_ev_pos.mono fun y hy ↦ by simp only [u, abs_of_pos hy]
  have hu_c3 : ContDiffAt ℝ 3 u U_p := by
    have hrat_c3 : ContDiffAt ℝ 3 (fun y ↦ (a * y + b) / (c * y + d)) U_p :=
      Dynamics.contDiffAt_three_moebius hden
    exact (contDiffAt_const.mul
      ((Real.contDiffAt_log.mpr hpos.ne').comp U_p hrat_c3)).congr_of_eventuallyEq hu_ev
  have hu_deriv : deriv u U_p ≠ 0 := by
    rw [hu_ev.deriv_eq]
    have hrat_d : HasDerivAt (fun y ↦ (a * y + b) / (c * y + d))
        (deriv (fun y ↦ (a * y + b) / (c * y + d)) U_p) U_p :=
      ((Dynamics.contDiffAt_three_moebius hden).differentiableAt (by norm_num)).hasDerivAt
    have hlog_d := (hrat_d.log hpos.ne').const_mul α⁻¹
    rw [hlog_d.deriv]
    exact mul_ne_zero (inv_ne_zero hα)
      (div_ne_zero (Dynamics.deriv_moebius_ne_zero hdet hden) hpos.ne')
  have hexp_ev : ∀ᶠ y in 𝓝 U_p, Real.exp (α * u y) = (a * y + b) / (c * y + d) :=
    h_ev_pos.mono fun y hy ↦ by
      simp only [u, abs_of_pos hy, mul_inv_cancel_left₀ hα, Real.exp_log hy]
  exact ⟨hu_c3, hu_deriv, hexp_ev⟩

/-- **Counterexample refuting `Eq. (6.1.0.1)` / `Apn3.1–Apn3.2` for `Eqs. (6.1.0.2)–(6.1.0.3)`**:
whenever `α ≠ 0`, `a d - b c ≠ 0`, `c U_p + d ≠ 0`, and `(a U_p + b)/(c U_p + d) > 0`, the map
`u(y) = α⁻¹ log |(a y + b)/(c y + d)|` satisfies `S(u) - α²(u')² = -(α²/2)(u')² ≠ 0` and
`2 u''' u' - 3(u'')² ≠ 2 α²(u')⁴`. -/
theorem not_purificationODE_source_eq_6_1_0_1 {α a b c d U_p : ℝ} (hα : α ≠ 0)
    (hdet : a * d - b * c ≠ 0) (hden : c * U_p + d ≠ 0)
    (hpos : 0 < (a * U_p + b) / (c * U_p + d)) :
    let u : ℝ → ℝ := fun y ↦ α⁻¹ * Real.log |(a * y + b) / (c * y + d)|
    Dynamics.schwarzian u U_p - α ^ 2 * deriv u U_p ^ 2 = -(α ^ 2 / 2) * deriv u U_p ^ 2 ∧
      Dynamics.schwarzian u U_p - α ^ 2 * deriv u U_p ^ 2 ≠ 0 ∧
      2 * iteratedDeriv 3 u U_p * deriv u U_p - 3 * iteratedDeriv 2 u U_p ^ 2 ≠
        2 * α ^ 2 * deriv u U_p ^ 4 := by
  intro u
  obtain ⟨hu_c3, hu_d, hexp_ev⟩ := moebius_log_contDiff_and_deriv hα hdet hden hpos
  have hS0 : Dynamics.schwarzian u U_p - (α ^ 2 / 2) * deriv u U_p ^ 2 = 0 := by
    have hcomp := Dynamics.schwarzian_exp_mul_comp hα hu_c3
    have hmoeb : Dynamics.schwarzian (fun y ↦ Real.exp (α * u y)) U_p = 0 := by
      rw [Dynamics.schwarzian_congr_nhds hexp_ev, Dynamics.schwarzian_moebius hden]
    linarith
  have hval : Dynamics.schwarzian u U_p - α ^ 2 * deriv u U_p ^ 2 =
      -(α ^ 2 / 2) * deriv u U_p ^ 2 := by linarith
  have hne : -(α ^ 2 / 2) * deriv u U_p ^ 2 ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (div_ne_zero (pow_ne_zero 2 hα) two_ne_zero))
      (pow_ne_zero 2 hu_d)
  refine ⟨hval, hval ▸ hne, ?_⟩
  intro heq
  apply hne
  have hden2 : 2 * deriv u U_p ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hu_d)
  have hS_true : Dynamics.schwarzian u U_p = α ^ 2 * deriv u U_p ^ 2 := by
    rw [Dynamics.schwarzian_eq_common_denom, heq]
    field_simp [hu_d]
  linarith

/-- Non-vacuity witness confirming that the hypotheses of `not_purificationODE_source_eq_6_1_0_1`
are jointly inhabited for every `α ≠ 0`. -/
theorem exists_purification_moebius_solution {α : ℝ} (hα : α ≠ 0) :
    ∃ (a b c d U_p : ℝ), a * d - b * c ≠ 0 ∧ c * U_p + d ≠ 0 ∧
      0 < (a * U_p + b) / (c * U_p + d) ∧
      let u : ℝ → ℝ := fun y ↦ α⁻¹ * Real.log |(a * y + b) / (c * y + d)|
      Dynamics.schwarzian u U_p - (α ^ 2 / 2) * deriv u U_p ^ 2 = 0 ∧
        Dynamics.schwarzian u U_p - α ^ 2 * deriv u U_p ^ 2 ≠ 0 := by
  refine ⟨1, 0, 0, 1, 1, by norm_num, by norm_num, by norm_num, ?_⟩
  have h := not_purificationODE_source_eq_6_1_0_1 (α := α) (a := 1) (b := 0) (c := 0) (d := 1)
    (U_p := 1) hα (by norm_num) (by norm_num) (by norm_num)
  exact ⟨by linarith [h.1], h.2.1⟩

/-- **Sharp repair for `Eqs. (6.1.0.1)–(6.1.0.3)` and `Apn3.1–Apn3.8`**: on an open connected `I`,
for `α ≠ 0` and `C³` noncritical `u`, `(i)` `S(u) - (α²/2)(u')² = 0` holds iff `u = α⁻¹ log |...|`,
and `(ii)` the unscaled ODE `S(u) - α²(u')² = 0` holds iff `u = (√2 α)⁻¹ log |...|` (matching
`Apn3.5`'s `A e^{(α/√2) y} + B e^{-(α/√2) y}`). -/
theorem purificationODE_repair {I : Set ℝ} (hI : IsOpen I) (hIc : IsConnected I) {α : ℝ}
    (hα : α ≠ 0) {u : ℝ → ℝ} (hu : ∀ x ∈ I, ContDiffAt ℝ 3 u x)
    (hderiv : ∀ x ∈ I, deriv u x ≠ 0) :
    ((∀ x ∈ I, Dynamics.schwarzian u x - (α ^ 2 / 2) * deriv u x ^ 2 = 0) ↔
        ∃ a b c d : ℝ, a * d - b * c ≠ 0 ∧
          ∀ x ∈ I, c * x + d ≠ 0 ∧ 0 < (a * x + b) / (c * x + d) ∧
            u x = α⁻¹ * Real.log |(a * x + b) / (c * x + d)|) ∧
      ((∀ x ∈ I, Dynamics.schwarzian u x - α ^ 2 * deriv u x ^ 2 = 0) ↔
        ∃ a b c d : ℝ, a * d - b * c ≠ 0 ∧
          ∀ x ∈ I, c * x + d ≠ 0 ∧ 0 < (a * x + b) / (c * x + d) ∧
            u x = (Real.sqrt 2 * α)⁻¹ * Real.log |(a * x + b) / (c * x + d)|) := by
  refine ⟨Dynamics.schwarzian_sub_half_sq_mul_deriv_sq_eq_zero_iff hI hIc hα hu hderiv, ?_⟩
  have hα' : Real.sqrt 2 * α ≠ 0 := mul_ne_zero (Real.sqrt_pos.mpr two_pos).ne' hα
  have hsq : (Real.sqrt 2 * α) ^ 2 / 2 = α ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring
  simpa only [hsq] using
    Dynamics.schwarzian_sub_half_sq_mul_deriv_sq_eq_zero_iff hI hIc hα' hu hderiv

/-! ### 2. Partial & Full Purification of `LRR1` (`Sec. V.A–B`, `Eqs. (6.1.0.18)–(6.1.0.26)`) -/

/-- Open Minkowski strip `T_M - X_M < 0 ∧ 0 < T_M + X_M < a⁻¹` purifying the right-moving `u`
sector of `LRR1` (`Eqs. (6.1.0.19)–(6.1.0.21)`). -/
@[expose] def partialPurifyRightWedge (a : ℝ) : Opens (ℝ × ℝ) :=
  minkowskiWedgeOpens (openIntervalIio 0) (openIntervalIoo 0 a⁻¹)

theorem partialPurifyRightWedge_def (a : ℝ) :
    partialPurifyRightWedge a =
      minkowskiWedgeOpens (openIntervalIio 0) (openIntervalIoo 0 a⁻¹) := by rfl

@[simp] theorem mem_partialPurifyRightWedge_iff {a : ℝ} {p : ℝ × ℝ} :
    p ∈ partialPurifyRightWedge a ↔ p.2 - p.1 < 0 ∧ (0 < p.2 + p.1 ∧ p.2 + p.1 < a⁻¹) := by
  rw [partialPurifyRightWedge_def, mem_minkowskiWedgeOpens]; simp

/-- Null diffeomorphism `(U_p, v₂) ↦ (X_M, T_M)` onto `partialPurifyRightWedge a`. -/
def partialPurifyRightDiffeomorphUV (a : ℝ) (ha : 0 < a) :
    (ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ partialPurifyRightWedge a :=
  conformalWedgeDiffeomorphUV (negExpNullMap a ha) (posNegRindlerNullMap a ha)

theorem partialPurifyRightDiffeomorphUV_def (a : ℝ) (ha : 0 < a) :
    partialPurifyRightDiffeomorphUV a ha =
      conformalWedgeDiffeomorphUV (negExpNullMap a ha) (posNegRindlerNullMap a ha) := by rfl

@[simp] theorem coe_partialPurifyRightDiffeomorphUV_apply (a : ℝ) (ha : 0 < a) (p : ℝ × ℝ) :
    (partialPurifyRightDiffeomorphUV a ha p : ℝ × ℝ) =
      ((a⁻¹ * Real.exp (-Real.exp (-a * p.2)) - (-a⁻¹ * Real.exp (-a * p.1))) / 2,
       (a⁻¹ * Real.exp (-Real.exp (-a * p.2)) + (-a⁻¹ * Real.exp (-a * p.1))) / 2) := by
  change (conformalWedgeDiffeomorphUV (negExpNullMap a ha)
    (posNegRindlerNullMap a ha) p : ℝ × ℝ) = _
  rw [coe_conformalWedgeDiffeomorphUV_apply, coe_negExpNullMap_apply,
    coe_posNegRindlerNullMap_apply]

/-- Coordinate diffeomorphism `(t_p, x_p) ↦ (X_M, T_M)` onto `partialPurifyRightWedge a`. -/
def partialPurifyRightDiffeomorphTX (a : ℝ) (ha : 0 < a) :
    (ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ partialPurifyRightWedge a :=
  conformalWedgeDiffeomorphTX (negExpNullMap a ha) (posNegRindlerNullMap a ha)

theorem partialPurifyRightDiffeomorphTX_def (a : ℝ) (ha : 0 < a) :
    partialPurifyRightDiffeomorphTX a ha =
      conformalWedgeDiffeomorphTX (negExpNullMap a ha) (posNegRindlerNullMap a ha) := by rfl

/-- On `U_p = a⁻¹ exp (a u₂) > 0`, `partialPurifyRightDiffeomorphUV` restricts identically to the
`LRR1` diamond chart (`Eq. (6.1.0.19)`). -/
theorem partialPurifyRight_extends_lrr1 (a : ℝ) (ha : 0 < a) (u₂ v₂ : ℝ) :
    (partialPurifyRightDiffeomorphUV a ha ((posExpNullMap a ha u₂ : ℝ), v₂) : ℝ × ℝ) =
      (lrr1DiffeomorphUV a ha (u₂, v₂) : ℝ × ℝ) := by
  rw [coe_partialPurifyRightDiffeomorphUV_apply, coe_lrr1DiffeomorphUV_apply,
    coe_posExpNullMap_apply]
  dsimp only
  rw [show -a * (a⁻¹ * Real.exp (a * u₂)) = -Real.exp (a * u₂) by field_simp [ha.ne']]

/-- Right-sector partially purified metric `ds² = -e^{-a(v₂ + U_p)} e^{-e^{-a v₂}} dU_p dv₂`
(repairing `Eq. (6.1.0.21)`) and `(t_p, x_p)` conformal metric. -/
theorem partialPurifyRight_metrics_apply (a : ℝ) (ha : 0 < a) (p : ℝ × ℝ)
    (w₁ w₂ : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    conformalWedgeMetricUV (negExpNullMap a ha) (posNegRindlerNullMap a ha) p w₁ w₂ =
        -(1 / 2 : ℝ) * (Real.exp (-a * (p.2 + p.1)) * Real.exp (-Real.exp (-a * p.2))) *
          ((w₁ : ℝ × ℝ).1 * (w₂ : ℝ × ℝ).2 + (w₁ : ℝ × ℝ).2 * (w₂ : ℝ × ℝ).1) ∧
      conformalWedgeMetricTX (negExpNullMap a ha) (posNegRindlerNullMap a ha) p w₁ w₂ =
        Real.exp (-2 * a * p.1 - Real.exp (-a * (p.1 + p.2))) *
          ((w₁ : ℝ × ℝ).2 * (w₂ : ℝ × ℝ).2 - (w₁ : ℝ × ℝ).1 * (w₂ : ℝ × ℝ).1) := by
  refine ⟨?_, ?_⟩
  · rw [conformalWedgeMetricUV_apply, deriv_coe_negExpNullMap, deriv_coe_posNegRindlerNullMap,
      ← Real.exp_add, ← Real.exp_add]
    congr 2; ring_nf
  · rw [conformalWedgeMetricTX_apply, deriv_coe_negExpNullMap, deriv_coe_posNegRindlerNullMap,
      ← Real.exp_add]
    congr 2; ring_nf

/-- **Counterexample refuting the sign `-a(v₂ - U_p)` in `Eq. (6.1.0.21)`**: evaluated at
`p = (1, 0)` (lying inside `U_p > 0`), `w₁ = (1, 0)`, `w₂ = (0, 1)`, the partially purified metric
does not equal `-e^{-a(v₂ - U_p)} e^{-e^{-a v₂}} dU_p dv₂` for any `a > 0`. -/
theorem not_partialPurifyRight_metricUV_eq_source_6_1_0_21 {a : ℝ} (ha : 0 < a) :
    let p : ℝ × ℝ := (1, 0)
    let w₁ : TangentSpace 𝓘(ℝ, ℝ × ℝ) p := (1, 0)
    let w₂ : TangentSpace 𝓘(ℝ, ℝ × ℝ) p := (0, 1)
    conformalWedgeMetricUV (negExpNullMap a ha) (posNegRindlerNullMap a ha) p w₁ w₂ ≠
        -(1 / 2 : ℝ) * (Real.exp (-a * (p.2 - p.1)) * Real.exp (-Real.exp (-a * p.2))) *
          ((w₁ : ℝ × ℝ).1 * (w₂ : ℝ × ℝ).2 + (w₁ : ℝ × ℝ).2 * (w₂ : ℝ × ℝ).1) ∧
      ¬ (∀ (q : ℝ × ℝ) (v₁ v₂ : TangentSpace 𝓘(ℝ, ℝ × ℝ) q),
          conformalWedgeMetricUV (negExpNullMap a ha) (posNegRindlerNullMap a ha) q v₁ v₂ =
            -(1 / 2 : ℝ) * (Real.exp (-a * (q.2 - q.1)) * Real.exp (-Real.exp (-a * q.2))) *
              ((v₁ : ℝ × ℝ).1 * (v₂ : ℝ × ℝ).2 + (v₁ : ℝ × ℝ).2 * (v₂ : ℝ × ℝ).1)) := by
  intro p w₁ w₂
  have hne : conformalWedgeMetricUV (negExpNullMap a ha) (posNegRindlerNullMap a ha) p w₁ w₂ ≠
      -(1 / 2 : ℝ) * (Real.exp (-a * (p.2 - p.1)) * Real.exp (-Real.exp (-a * p.2))) *
        ((w₁ : ℝ × ℝ).1 * (w₂ : ℝ × ℝ).2 + (w₁ : ℝ × ℝ).2 * (w₂ : ℝ × ℝ).1) := by
    rw [(partialPurifyRight_metrics_apply a ha p w₁ w₂).1]
    intro heq
    have hmul : (w₁ : ℝ × ℝ).1 * (w₂ : ℝ × ℝ).2 + (w₁ : ℝ × ℝ).2 * (w₂ : ℝ × ℝ).1 = 1 := by
      change (1 : ℝ) * 1 + 0 * 0 = 1; norm_num
    rw [hmul, mul_one, mul_one] at heq
    have hc : -(1 / 2 : ℝ) * Real.exp (-Real.exp (-a * p.2)) ≠ 0 := by positivity
    have heq' : Real.exp (-a * (p.2 + p.1)) * (-(1 / 2 : ℝ) * Real.exp (-Real.exp (-a * p.2))) =
        Real.exp (-a * (p.2 - p.1)) * (-(1 / 2 : ℝ) * Real.exp (-Real.exp (-a * p.2))) := by
      linarith
    have hexp := Real.exp_injective (mul_right_cancel₀ hc heq')
    simp only [p] at hexp
    linarith
  exact ⟨hne, fun hall ↦ hne (hall p w₁ w₂)⟩

private lemma stressTensor_invPosLog_eq_zero {a ℏ U_p : ℝ} (ha : 0 < a) (hU : 0 < U_p) :
    stressTensorTransform (fun _ ↦ ℏ * a ^ 2 / (48 * Real.pi))
      (fun s ↦ a⁻¹ * Real.log (a * s)) (centralCharge ℏ) U_p = 0 := by
  have haU : 0 < a * U_p := mul_pos ha hU
  have hev : (fun s ↦ a⁻¹ * Real.log (a * s)) =ᶠ[𝓝 U_p]
      fun s ↦ a⁻¹ * Real.log s + a⁻¹ * Real.log a :=
    Filter.eventually_of_mem (Ioi_mem_nhds hU) fun s (hs : 0 < s) ↦ by
      dsimp only
      rw [Real.log_mul ha.ne' hs.ne', mul_add, add_comm]
  have hd : deriv (fun s ↦ a⁻¹ * Real.log (a * s)) U_p = (a * U_p)⁻¹ := by
    have h := ((hasDerivAt_id' U_p).const_mul a).log haU.ne' |>.const_mul a⁻¹
    rw [h.deriv]; field_simp [ha.ne', hU.ne']
  have hS : Dynamics.schwarzian (fun s ↦ a⁻¹ * Real.log (a * s)) U_p = 1 / (2 * U_p ^ 2) := by
    rw [Dynamics.schwarzian_congr_nhds hev]
    have hd_ev : deriv (fun s ↦ a⁻¹ * Real.log s + a⁻¹ * Real.log a) =
        deriv (fun s ↦ a⁻¹ * Real.log s) := by ext s; exact deriv_add_const _
    have hS_const : Dynamics.schwarzian (fun s ↦ a⁻¹ * Real.log s + a⁻¹ * Real.log a) U_p =
        Dynamics.schwarzian (fun s ↦ a⁻¹ * Real.log s) U_p := by
      rw [Dynamics.schwarzian_def, Dynamics.schwarzian_def]
      simp only [iteratedDeriv_succ, iteratedDeriv_zero, hd_ev]
    rw [hS_const, Dynamics.schwarzian_inv_log ha.ne' hU]
  rw [stressTensorTransform_centralCharge, hd, hS]
  field_simp [ha.ne', hU.ne']
  ring

private lemma stressTensor_invNegLog_eq_zero {a ℏ V_p : ℝ} (ha : 0 < a) (hV : V_p < 0) :
    stressTensorTransform (fun _ ↦ ℏ * a ^ 2 / (48 * Real.pi))
      (fun s ↦ -a⁻¹ * Real.log (-a * s)) (centralCharge ℏ) V_p = 0 := by
  have hneg : 0 < -V_p := neg_pos.mpr hV
  have hneg_aV : 0 < -a * V_p := mul_pos_of_neg_of_neg (neg_lt_zero.mpr ha) hV
  have hev : (fun s ↦ -a⁻¹ * Real.log (-a * s)) =ᶠ[𝓝 V_p]
      fun s ↦ (-a)⁻¹ * Real.log (-s) + (-a)⁻¹ * Real.log a :=
    Filter.eventually_of_mem (Iio_mem_nhds hV) fun s (hs : s < 0) ↦ by
      dsimp only
      rw [show -a * s = a * (-s) by ring, Real.log_mul ha.ne' (neg_pos.mpr hs).ne', inv_neg,
        mul_add, add_comm]
  have hd : deriv (fun s ↦ -a⁻¹ * Real.log (-a * s)) V_p = -(a * V_p)⁻¹ := by
    have h := ((hasDerivAt_id' V_p).const_mul (-a)).log hneg_aV.ne' |>.const_mul (-a⁻¹)
    rw [h.deriv]; field_simp [ha.ne', hV.ne']
  have hS : Dynamics.schwarzian (fun s ↦ -a⁻¹ * Real.log (-a * s)) V_p = 1 / (2 * V_p ^ 2) := by
    rw [Dynamics.schwarzian_congr_nhds hev]
    have hd_ev : deriv (fun s ↦ (-a)⁻¹ * Real.log (-s) + (-a)⁻¹ * Real.log a) =
        deriv (fun s ↦ (-a)⁻¹ * Real.log (-s)) := by ext s; exact deriv_add_const _
    have hS_const : Dynamics.schwarzian (fun s ↦ (-a)⁻¹ * Real.log (-s) + (-a)⁻¹ * Real.log a) V_p =
        Dynamics.schwarzian (fun s ↦ (-a)⁻¹ * Real.log (-s)) V_p := by
      rw [Dynamics.schwarzian_def, Dynamics.schwarzian_def]
      simp only [iteratedDeriv_succ, iteratedDeriv_zero, hd_ev]
    rw [hS_const]
    have hneg_ne : -V_p ≠ 0 := hneg.ne'
    have hg_c3 : ContDiffAt ℝ 3 (fun t ↦ (-a)⁻¹ * Real.log t) (-V_p) :=
      contDiffAt_const.mul (Real.contDiffAt_log.mpr hneg_ne)
    have hdn : deriv (fun s : ℝ ↦ -s) V_p = -1 := by simp
    have hcomp := Dynamics.schwarzian_comp (f := fun t : ℝ ↦ (-a)⁻¹ * Real.log t)
      (g := fun s : ℝ ↦ -s) (x := V_p) (by fun_prop) hg_c3
      (by
        rw [(((Real.hasDerivAt_log hneg_ne).const_mul (-a)⁻¹).deriv)]
        exact mul_ne_zero (inv_ne_zero (neg_ne_zero.mpr ha.ne')) (inv_ne_zero hneg_ne))
    have hid_neg : Dynamics.schwarzian (fun s : ℝ ↦ -s) V_p = 0 := by
      have h : (fun s : ℝ ↦ -s) = fun s ↦ (-1 * s + 0) / (0 * s + 1) := by ext s; simp
      rw [h]; exact Dynamics.schwarzian_moebius (by norm_num)
    change Dynamics.schwarzian ((fun t ↦ (-a)⁻¹ * Real.log t) ∘ fun s ↦ -s) V_p = _
    rw [hcomp, hid_neg, add_zero, hdn, Dynamics.schwarzian_inv_log (neg_ne_zero.mpr ha.ne') hneg]
    ring
  rw [stressTensorTransform_centralCharge, hd, hS]
  field_simp [ha.ne', hV.ne']
  ring

/-- Right-sector partial purification is Lorentzian `(1, 1)`, causal, purifies the `U_p`-sector
flux (`T_{U_p U_p} = 0`, both relative to `R₁` and directly from `LRR1` via `u₂(U_p) =
a⁻¹ log(a U_p)` for `U_p > 0`), and retains `T_{v₂ v₂} = ℏ a² / (48π)`. -/
theorem partialPurifyRight_spacetime_and_stress {a ℏ U_p v₂ : ℝ} (ha : 0 < a) (hU : 0 < U_p) :
    TauCeti.Manifold.IsLorentzianMetric 1
        (conformalWedgeMetricUV (negExpNullMap a ha) (posNegRindlerNullMap a ha)) ∧
      TauCeti.Manifold.IsCausalSpacetime
        (conformalWedgeTimeOrientationUV (negExpNullMap a ha) (posNegRindlerNullMap a ha)) ∧
      TauCeti.Manifold.IsLorentzianMetric 1
        (conformalWedgeMetricTX (negExpNullMap a ha) (posNegRindlerNullMap a ha)) ∧
      TauCeti.Manifold.IsCausalSpacetime
        (conformalWedgeTimeOrientationTX (negExpNullMap a ha) (posNegRindlerNullMap a ha)) ∧
      stressTensorTransform (fun _ ↦ 0) (fun s ↦ (idUnivDiffeomorph s : ℝ)) (centralCharge ℏ)
        U_p = 0 ∧
      stressTensorTransform (fun _ ↦ ℏ * a ^ 2 / (48 * Real.pi))
        (fun s ↦ a⁻¹ * Real.log (a * s)) (centralCharge ℏ) U_p = 0 ∧
      stressTensorTransform (fun _ ↦ 0) (fun s ↦ (negExpNullMap a ha s : ℝ)) (centralCharge ℏ)
        v₂ = ℏ * a ^ 2 / (48 * Real.pi) :=
  ⟨isLorentzianMetric_conformalWedgeMetricUV _ _, isCausalSpacetime_conformalWedgeUV _ _,
   isLorentzianMetric_conformalWedgeMetricTX _ _, isCausalSpacetime_conformalWedgeTX _ _,
   (schwarzian_and_stress_idUniv ℏ U_p).2, stressTensor_invPosLog_eq_zero ha hU,
   (schwarzian_and_stress_negExpNullMap a ℏ ha v₂).2⟩

/-- Open Minkowski strip `-a⁻¹ < T_M - X_M < 0 ∧ 0 < T_M + X_M` purifying the left-moving `v`
sector of `LRR1` (`Fig_14`, `Eqs. (6.1.0.23)–(6.1.0.24)`). -/
@[expose] def partialPurifyLeftWedge (a : ℝ) : Opens (ℝ × ℝ) :=
  minkowskiWedgeOpens (openIntervalIoo (-a⁻¹) 0) (openIntervalIoi 0)

theorem partialPurifyLeftWedge_def (a : ℝ) :
    partialPurifyLeftWedge a =
      minkowskiWedgeOpens (openIntervalIoo (-a⁻¹) 0) (openIntervalIoi 0) := by rfl

@[simp] theorem mem_partialPurifyLeftWedge_iff {a : ℝ} {p : ℝ × ℝ} :
    p ∈ partialPurifyLeftWedge a ↔ (-a⁻¹ < p.2 - p.1 ∧ p.2 - p.1 < 0) ∧ 0 < p.2 + p.1 := by
  rw [partialPurifyLeftWedge_def, mem_minkowskiWedgeOpens]; simp

/-- Null diffeomorphism `(u₂, V_p) ↦ (X_M, T_M)` onto `partialPurifyLeftWedge a` (`Fig_14`). -/
def partialPurifyLeftDiffeomorphUV (a : ℝ) (ha : 0 < a) :
    (ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ partialPurifyLeftWedge a :=
  conformalWedgeDiffeomorphUV (negPosRindlerNullMap a ha) (posExpNullMap a ha)

theorem partialPurifyLeftDiffeomorphUV_def (a : ℝ) (ha : 0 < a) :
    partialPurifyLeftDiffeomorphUV a ha =
      conformalWedgeDiffeomorphUV (negPosRindlerNullMap a ha) (posExpNullMap a ha) := by rfl

@[simp] theorem coe_partialPurifyLeftDiffeomorphUV_apply (a : ℝ) (ha : 0 < a) (p : ℝ × ℝ) :
    (partialPurifyLeftDiffeomorphUV a ha p : ℝ × ℝ) =
      ((a⁻¹ * Real.exp (a * p.2) - (-a⁻¹ * Real.exp (-Real.exp (a * p.1)))) / 2,
       (a⁻¹ * Real.exp (a * p.2) + (-a⁻¹ * Real.exp (-Real.exp (a * p.1)))) / 2) := by
  change (conformalWedgeDiffeomorphUV (negPosRindlerNullMap a ha)
    (posExpNullMap a ha) p : ℝ × ℝ) = _
  rw [coe_conformalWedgeDiffeomorphUV_apply, coe_negPosRindlerNullMap_apply,
    coe_posExpNullMap_apply]

/-- Coordinate diffeomorphism `(t_p, x_p) ↦ (X_M, T_M)` onto `partialPurifyLeftWedge a`. -/
def partialPurifyLeftDiffeomorphTX (a : ℝ) (ha : 0 < a) :
    (ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ partialPurifyLeftWedge a :=
  conformalWedgeDiffeomorphTX (negPosRindlerNullMap a ha) (posExpNullMap a ha)

theorem partialPurifyLeftDiffeomorphTX_def (a : ℝ) (ha : 0 < a) :
    partialPurifyLeftDiffeomorphTX a ha =
      conformalWedgeDiffeomorphTX (negPosRindlerNullMap a ha) (posExpNullMap a ha) := by rfl

/-- On `V_p = -a⁻¹ exp (-a v₂) < 0`, `partialPurifyLeftDiffeomorphUV` restricts identically to the
`LRR1` diamond chart (`Eq. (6.1.0.23)`). -/
theorem partialPurifyLeft_extends_lrr1 (a : ℝ) (ha : 0 < a) (u₂ v₂ : ℝ) :
    (partialPurifyLeftDiffeomorphUV a ha (u₂, (negExpNullMap a ha v₂ : ℝ)) : ℝ × ℝ) =
      (lrr1DiffeomorphUV a ha (u₂, v₂) : ℝ × ℝ) := by
  rw [coe_partialPurifyLeftDiffeomorphUV_apply, coe_lrr1DiffeomorphUV_apply,
    coe_negExpNullMap_apply]
  dsimp only
  rw [show a * (-a⁻¹ * Real.exp (-a * v₂)) = -Real.exp (-a * v₂) by field_simp [ha.ne']]

/-- Left-sector partially purified metric `ds² = -e^{a(u₂ + V_p)} e^{-e^{a u₂}} du₂ dV_p`
(`Eq. (6.1.0.24)`) and `(t_p, x_p)` conformal metric. -/
theorem partialPurifyLeft_metrics_apply (a : ℝ) (ha : 0 < a) (p : ℝ × ℝ)
    (w₁ w₂ : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    conformalWedgeMetricUV (negPosRindlerNullMap a ha) (posExpNullMap a ha) p w₁ w₂ =
        -(1 / 2 : ℝ) * (Real.exp (a * (p.1 + p.2)) * Real.exp (-Real.exp (a * p.1))) *
          ((w₁ : ℝ × ℝ).1 * (w₂ : ℝ × ℝ).2 + (w₁ : ℝ × ℝ).2 * (w₂ : ℝ × ℝ).1) ∧
      conformalWedgeMetricTX (negPosRindlerNullMap a ha) (posExpNullMap a ha) p w₁ w₂ =
        Real.exp (2 * a * p.1 - Real.exp (a * (p.1 - p.2))) *
          ((w₁ : ℝ × ℝ).2 * (w₂ : ℝ × ℝ).2 - (w₁ : ℝ × ℝ).1 * (w₂ : ℝ × ℝ).1) := by
  refine ⟨?_, ?_⟩
  · rw [conformalWedgeMetricUV_apply, deriv_coe_negPosRindlerNullMap, deriv_coe_posExpNullMap,
      ← Real.exp_add, ← Real.exp_add]
    congr 2; ring_nf
  · rw [conformalWedgeMetricTX_apply, deriv_coe_negPosRindlerNullMap, deriv_coe_posExpNullMap,
      ← Real.exp_add]
    congr 2; ring_nf

/-- Left-sector partial purification (`Fig_14`) is Lorentzian `(1, 1)`, causal, purifies the
`V_p`-sector flux (`T_{V_p V_p} = 0`, both relative to `R₁` and from `LRR1` via `v₂(V_p) =
-a⁻¹ log(-a V_p)` for `V_p < 0`), and retains `T_{u₂ u₂} = ℏ a² / (48π)`. -/
theorem partialPurifyLeft_spacetime_and_stress {a ℏ u₂ V_p : ℝ} (ha : 0 < a) (hV : V_p < 0) :
    TauCeti.Manifold.IsLorentzianMetric 1
        (conformalWedgeMetricUV (negPosRindlerNullMap a ha) (posExpNullMap a ha)) ∧
      TauCeti.Manifold.IsCausalSpacetime
        (conformalWedgeTimeOrientationUV (negPosRindlerNullMap a ha) (posExpNullMap a ha)) ∧
      TauCeti.Manifold.IsLorentzianMetric 1
        (conformalWedgeMetricTX (negPosRindlerNullMap a ha) (posExpNullMap a ha)) ∧
      TauCeti.Manifold.IsCausalSpacetime
        (conformalWedgeTimeOrientationTX (negPosRindlerNullMap a ha) (posExpNullMap a ha)) ∧
      stressTensorTransform (fun _ ↦ 0) (fun s ↦ (posExpNullMap a ha s : ℝ)) (centralCharge ℏ)
        u₂ = ℏ * a ^ 2 / (48 * Real.pi) ∧
      stressTensorTransform (fun _ ↦ 0) (fun s ↦ (idUnivDiffeomorph s : ℝ)) (centralCharge ℏ)
        V_p = 0 ∧
      stressTensorTransform (fun _ ↦ ℏ * a ^ 2 / (48 * Real.pi))
        (fun s ↦ -a⁻¹ * Real.log (-a * s)) (centralCharge ℏ) V_p = 0 :=
  ⟨isLorentzianMetric_conformalWedgeMetricUV _ _, isCausalSpacetime_conformalWedgeUV _ _,
   isLorentzianMetric_conformalWedgeMetricTX _ _, isCausalSpacetime_conformalWedgeTX _ _,
   (schwarzian_and_stress_posExpNullMap a ℏ ha u₂).2, (schwarzian_and_stress_idUniv ℏ V_p).2,
   stressTensor_invNegLog_eq_zero ha hV⟩

/-- **Full purification of `LRR1` (`Eqs. (6.1.0.25)–(6.1.0.26)`, `Fig_14`)**: `lrr1Wedge a` is the
exact intersection of the two partial-purification strips inside `rightRindlerWedge`, `(U_p, V_p) =
(a⁻¹ e^{a u₂}, -a⁻¹ e^{-a v₂})` restricts to `lrr1DiffeomorphUV` while extending onto all of
`rightRindlerWedge` with metric `-e^{a(V_p - U_p)} dU_p dV_p` and zero flux in both sectors. -/
theorem fullPurify_recovers_rightRindler {a ℏ U_p V_p : ℝ} (ha : 0 < a) (hU : 0 < U_p)
    (hV : V_p < 0) (p : ℝ × ℝ) (w₁ w₂ : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    (lrr1Wedge a : Set (ℝ × ℝ)) =
        (partialPurifyRightWedge a : Set (ℝ × ℝ)) ∩ (partialPurifyLeftWedge a : Set (ℝ × ℝ)) ∧
      (partialPurifyRightWedge a : Set (ℝ × ℝ)) ∪ (partialPurifyLeftWedge a : Set (ℝ × ℝ)) ⊆
        (rightRindlerWedge : Set (ℝ × ℝ)) ∧
      (∀ u₂ v₂ : ℝ,
        (rightRindlerDiffeomorphUV a ha
          ((posExpNullMap a ha u₂ : ℝ), (negExpNullMap a ha v₂ : ℝ)) : ℝ × ℝ) =
          (lrr1DiffeomorphUV a ha (u₂, v₂) : ℝ × ℝ)) ∧
      conformalWedgeMetricUV (negExpNullMap a ha) (posExpNullMap a ha) p w₁ w₂ =
        -(1 / 2 : ℝ) * Real.exp (a * (p.2 - p.1)) *
          ((w₁ : ℝ × ℝ).1 * (w₂ : ℝ × ℝ).2 + (w₁ : ℝ × ℝ).2 * (w₂ : ℝ × ℝ).1) ∧
      stressTensorTransform (fun _ ↦ ℏ * a ^ 2 / (48 * Real.pi))
        (fun s ↦ a⁻¹ * Real.log (a * s)) (centralCharge ℏ) U_p = 0 ∧
      stressTensorTransform (fun _ ↦ ℏ * a ^ 2 / (48 * Real.pi))
        (fun s ↦ -a⁻¹ * Real.log (-a * s)) (centralCharge ℏ) V_p = 0 := by
  refine ⟨?_, ?_, fun u₂ v₂ ↦ ?_, (rightRindler_metrics_apply a ha p w₁ w₂).1,
    stressTensor_invPosLog_eq_zero ha hU, stressTensor_invNegLog_eq_zero ha hV⟩
  · ext q
    simp only [Set.mem_inter_iff, SetLike.mem_coe, mem_lrr1Wedge_iff,
      mem_partialPurifyRightWedge_iff, mem_partialPurifyLeftWedge_iff]
    tauto
  · rintro q (hq | hq) <;> simp only [SetLike.mem_coe, mem_partialPurifyRightWedge_iff,
      mem_partialPurifyLeftWedge_iff, mem_rightRindlerWedge_iff] at hq ⊢ <;> tauto
  · rw [coe_rightRindlerDiffeomorphUV_apply, coe_lrr1DiffeomorphUV_apply, coe_posExpNullMap_apply,
      coe_negExpNullMap_apply]
    dsimp only
    rw [show a * (-a⁻¹ * Real.exp (-a * v₂)) = -Real.exp (-a * v₂) by field_simp [ha.ne'],
      show -a * (a⁻¹ * Real.exp (a * u₂)) = -Real.exp (a * u₂) by field_simp [ha.ne']]

/-! ### 3. Flux-Preserving Sibling ODE and Diamond Siblings (`Sec. VI`, `Fig_13`, `App. C`) -/

/-- Pointwise equivalence between flux preservation `T'_{u₂ u₂} = T_{u₁ u₁} = ħ α² / (48π)` and
the sibling Schwarzian ODE `S(u₁, u₂) - (α²/2)(u₁')² = -α²/2` (`Eq. (7.0.0.1)`). -/
theorem siblingFlux_eq_iff_ode {α ℏ : ℝ} (hℏ : ℏ ≠ 0) (u₁ : ℝ → ℝ) (u₂ : ℝ) :
    stressTensorTransform (fun _ ↦ ℏ * α ^ 2 / (48 * Real.pi)) u₁ (centralCharge ℏ) u₂ =
        ℏ * α ^ 2 / (48 * Real.pi) ↔
      Dynamics.schwarzian u₁ u₂ - (α ^ 2 / 2) * deriv u₁ u₂ ^ 2 = -(α ^ 2) / 2 := by
  have hc : -(ℏ / (24 * Real.pi)) ≠ 0 :=
    neg_ne_zero.mpr (div_ne_zero hℏ (mul_ne_zero (by norm_num) Real.pi_ne_zero))
  have hdiff : stressTensorTransform (fun _ ↦ ℏ * α ^ 2 / (48 * Real.pi)) u₁
        (centralCharge ℏ) u₂ - ℏ * α ^ 2 / (48 * Real.pi) =
      -(ℏ / (24 * Real.pi)) *
        ((Dynamics.schwarzian u₁ u₂ - (α ^ 2 / 2) * deriv u₁ u₂ ^ 2) - -(α ^ 2) / 2) := by
    rw [stressTensorTransform_centralCharge]; ring
  rw [← sub_eq_zero, hdiff, mul_eq_zero, or_iff_right hc, sub_eq_zero]

/-- **General sibling classification (`Eqs. (7.0.0.1)–(7.0.0.2)`, `Apn3.9–Apn3.13`)**: on an open
connected interval `I`, for `α, ℏ ≠ 0` and `C³` noncritical `u₁`, the stress tensor remains equal
to `ħ α² / (48π)` on `I` iff `exp (α u₁)` is a nondegenerate Möbius transform of `exp (α u₂)`. -/
theorem siblingFlux_eq_iff_moebius_exp {I : Set ℝ} (hI : IsOpen I) (hIc : IsConnected I)
    {α ℏ : ℝ} (hα : α ≠ 0) (hℏ : ℏ ≠ 0) {u₁ : ℝ → ℝ} (hu₁ : ∀ x ∈ I, ContDiffAt ℝ 3 u₁ x)
    (hderiv : ∀ x ∈ I, deriv u₁ x ≠ 0) :
    (∀ u₂ ∈ I, stressTensorTransform (fun _ ↦ ℏ * α ^ 2 / (48 * Real.pi)) u₁
        (centralCharge ℏ) u₂ = ℏ * α ^ 2 / (48 * Real.pi)) ↔
      ∃ A B C D : ℝ, A * D - B * C ≠ 0 ∧ ∀ u₂ ∈ I, C * Real.exp (α * u₂) + D ≠ 0 ∧
        0 < (A * Real.exp (α * u₂) + B) / (C * Real.exp (α * u₂) + D) ∧
        Real.exp (α * u₁ u₂) = (A * Real.exp (α * u₂) + B) / (C * Real.exp (α * u₂) + D) :=
  (forall₂_congr fun u₂ _ ↦ siblingFlux_eq_iff_ode hℏ u₁ u₂).trans
    (Dynamics.schwarzian_sub_half_sq_mul_deriv_sq_eq_neg_half_sq_iff hI hIc hα hu₁ hderiv)

/-- **Polyanin–Zaitsev reduction for the sibling ODE (`Apn3.10–Apn3.12`)**: with auxiliary functions
`w(x) = C₁ e^{(α/2)x} + D₁ e^{-(α/2)x}` and `u_PZ(y) = A₁ e^{(α/2)y} + B₁ e^{-(α/2)y}`, any local
conjugacy `s(u₁(z)) = t(z) + c₀` (`t' = w⁻²`, `s' = u_PZ⁻²`) gives `2 u₁''' u₁' - 3(u₁'')² =
-α²(u₁')² + α²(u₁')⁴` and `S(u₁, x) - (α²/2)(u₁'(x))² = -α²/2`. -/
theorem siblingODE_polyanin_zaitsev {u₁ t s : ℝ → ℝ} {α A₁ B₁ C₁ D₁ x c₀ : ℝ}
    (hu₁ : ContDiffAt ℝ 3 u₁ x)
    (hw0 : C₁ * Real.exp ((α / 2) * x) + D₁ * Real.exp (-(α / 2) * x) ≠ 0)
    (hu0 : A₁ * Real.exp ((α / 2) * u₁ x) + B₁ * Real.exp (-(α / 2) * u₁ x) ≠ 0)
    (hs : ContDiffAt ℝ 3 s (u₁ x))
    (ht_deriv : ∀ᶠ z in 𝓝 x,
      deriv t z = (C₁ * Real.exp ((α / 2) * z) + D₁ * Real.exp (-(α / 2) * z))⁻¹ ^ 2)
    (hs_deriv : ∀ᶠ y in 𝓝 (u₁ x),
      deriv s y = (A₁ * Real.exp ((α / 2) * y) + B₁ * Real.exp (-(α / 2) * y))⁻¹ ^ 2)
    (hconj : ∀ᶠ z in 𝓝 x, s (u₁ z) = t z + c₀) :
    2 * iteratedDeriv 3 u₁ x * deriv u₁ x - 3 * iteratedDeriv 2 u₁ x ^ 2 =
        -(α ^ 2) * deriv u₁ x ^ 2 + α ^ 2 * deriv u₁ x ^ 4 ∧
      Dynamics.schwarzian u₁ x - (α ^ 2 / 2) * deriv u₁ x ^ 2 = -(α ^ 2) / 2 := by
  let w : ℝ → ℝ := fun z ↦ C₁ * Real.exp ((α / 2) * z) + D₁ * Real.exp (-(α / 2) * z)
  let uPZ : ℝ → ℝ := fun y ↦ A₁ * Real.exp ((α / 2) * y) + B₁ * Real.exp (-(α / 2) * y)
  have hw_c2 : ContDiffAt ℝ 2 w x := by fun_prop
  have huPZ_c2 : ContDiffAt ℝ 2 uPZ (u₁ x) := by fun_prop
  have hPZ := Dynamics.schwarzian_polyanin_zaitsev hu₁ hw_c2 hw0 huPZ_c2 hu0 hs ht_deriv hs_deriv
    hconj
  have hPZ_mul := Dynamics.schwarzian_polyanin_zaitsev_mul hu₁ hw_c2 hw0 huPZ_c2 hu0 hs ht_deriv
    hs_deriv hconj
  have hw2 : iteratedDeriv 2 w x = (α / 2) ^ 2 * w x := by
    simpa [w, neg_div] using iteratedDeriv_two_coshLike C₁ D₁ (α / 2) x
  have hu2 : iteratedDeriv 2 uPZ (u₁ x) = (α / 2) ^ 2 * uPZ (u₁ x) := by
    simpa [uPZ, neg_div] using iteratedDeriv_two_coshLike A₁ B₁ (α / 2) (u₁ x)
  have hw0' : w x ≠ 0 := hw0
  have hu0' : uPZ (u₁ x) ≠ 0 := hu0
  rw [hw2, hu2] at hPZ hPZ_mul
  refine ⟨?_, ?_⟩
  · rw [hPZ_mul]; field_simp [hw0', hu0']; ring
  · rw [hPZ]; field_simp [hw0', hu0']; ring

/-- Sibling diamond right-null Minkowski map `u₃ ↦ -a⁻¹ exp (-(exp (a u₃) + Δ))` onto
`(-a⁻¹ exp (-Δ), 0)`. -/
def diamondSiblingU (a Δ : ℝ) (ha : 0 < a) :
    ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ openIntervalIoo (-a⁻¹ * Real.exp (-Δ)) 0 :=
  diffeomorphOpensComp (negPosRindlerNullMap a ha) (fun y ↦ Real.exp (-Δ) * y)
    (fun z ↦ Real.exp Δ * z)
    (fun y (hy : y ∈ openIntervalIoo (-a⁻¹) 0) ↦ by
      rw [mem_openIntervalIoo] at hy ⊢
      have he : 0 < Real.exp (-Δ) := Real.exp_pos (-Δ)
      exact ⟨by nlinarith, mul_neg_of_pos_of_neg he hy.2⟩)
    (fun z (hz : z ∈ openIntervalIoo (-a⁻¹ * Real.exp (-Δ)) 0) ↦ by
      rw [mem_openIntervalIoo] at hz ⊢
      have he : 0 < Real.exp Δ := Real.exp_pos Δ
      have hprod : Real.exp Δ * Real.exp (-Δ) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      refine ⟨?_, mul_neg_of_pos_of_neg he hz.2⟩
      calc -a⁻¹ = -a⁻¹ * (Real.exp Δ * Real.exp (-Δ)) := by rw [hprod, mul_one]
        _ = Real.exp Δ * (-a⁻¹ * Real.exp (-Δ)) := by ring
        _ < Real.exp Δ * z := mul_lt_mul_of_pos_left hz.1 he)
    (fun y _ ↦ by
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul])
    (fun z _ ↦ by
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul])
    (fun _ _ ↦ by fun_prop) (fun _ _ ↦ by fun_prop)

/-- Sibling diamond left-null Minkowski map `v₃ ↦ a⁻¹ exp (-(exp (-a v₃) + Δ))` onto
`(0, a⁻¹ exp (-Δ))`. -/
def diamondSiblingV (a Δ : ℝ) (ha : 0 < a) :
    ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ openIntervalIoo 0 (a⁻¹ * Real.exp (-Δ)) :=
  diffeomorphOpensComp (posNegRindlerNullMap a ha) (fun y ↦ Real.exp (-Δ) * y)
    (fun z ↦ Real.exp Δ * z)
    (fun y (hy : y ∈ openIntervalIoo 0 a⁻¹) ↦ by
      rw [mem_openIntervalIoo] at hy ⊢
      have he : 0 < Real.exp (-Δ) := Real.exp_pos (-Δ)
      exact ⟨mul_pos he hy.1, by nlinarith⟩)
    (fun z (hz : z ∈ openIntervalIoo 0 (a⁻¹ * Real.exp (-Δ))) ↦ by
      rw [mem_openIntervalIoo] at hz ⊢
      have he : 0 < Real.exp Δ := Real.exp_pos Δ
      have hprod : Real.exp Δ * Real.exp (-Δ) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      refine ⟨mul_pos he hz.1, ?_⟩
      calc Real.exp Δ * z < Real.exp Δ * (a⁻¹ * Real.exp (-Δ)) :=
            mul_lt_mul_of_pos_left hz.2 he
        _ = a⁻¹ * (Real.exp Δ * Real.exp (-Δ)) := by ring
        _ = a⁻¹ := by rw [hprod, mul_one])
    (fun y _ ↦ by
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul])
    (fun z _ ↦ by
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul])
    (fun _ _ ↦ by fun_prop) (fun _ _ ↦ by fun_prop)

theorem diamondSiblingU_def (a Δ : ℝ) (ha : 0 < a) :
    Subtype.val ∘ diamondSiblingU a Δ ha =
      fun x ↦ -a⁻¹ * Real.exp (-(Real.exp (a * x) + Δ)) := by
  ext x
  change (diffeomorphOpensComp (negPosRindlerNullMap a ha) _ _ _ _ _ _ _ _ x : ℝ) = _
  rw [coe_diffeomorphOpensComp_apply, coe_negPosRindlerNullMap_apply, neg_add, Real.exp_add]
  ring

@[simp] theorem coe_diamondSiblingU_apply (a Δ : ℝ) (ha : 0 < a) (x : ℝ) :
    (diamondSiblingU a Δ ha x : ℝ) = -a⁻¹ * Real.exp (-(Real.exp (a * x) + Δ)) := by
  change (Subtype.val ∘ diamondSiblingU a Δ ha) x = _
  rw [diamondSiblingU_def]

theorem deriv_coe_diamondSiblingU (a Δ : ℝ) (ha : 0 < a) (x : ℝ) :
    deriv (fun s ↦ (diamondSiblingU a Δ ha s : ℝ)) x =
      Real.exp (-Δ) * deriv (fun s ↦ (negPosRindlerNullMap a ha s : ℝ)) x := by
  change deriv (fun s ↦ (diffeomorphOpensComp (negPosRindlerNullMap a ha) _ _ _ _ _ _ _ _ s : ℝ))
    x = _
  rw [deriv_coe_diffeomorphOpensComp,
    show deriv (fun y : ℝ ↦ Real.exp (-Δ) * y) (negPosRindlerNullMap a ha x : ℝ) = Real.exp (-Δ) by
      simp]

theorem diamondSiblingV_def (a Δ : ℝ) (ha : 0 < a) :
    Subtype.val ∘ diamondSiblingV a Δ ha =
      fun x ↦ a⁻¹ * Real.exp (-(Real.exp (-a * x) + Δ)) := by
  ext x
  change (diffeomorphOpensComp (posNegRindlerNullMap a ha) _ _ _ _ _ _ _ _ x : ℝ) = _
  rw [coe_diffeomorphOpensComp_apply, coe_posNegRindlerNullMap_apply, neg_add, Real.exp_add]
  ring

@[simp] theorem coe_diamondSiblingV_apply (a Δ : ℝ) (ha : 0 < a) (x : ℝ) :
    (diamondSiblingV a Δ ha x : ℝ) = a⁻¹ * Real.exp (-(Real.exp (-a * x) + Δ)) := by
  change (Subtype.val ∘ diamondSiblingV a Δ ha) x = _
  rw [diamondSiblingV_def]

theorem deriv_coe_diamondSiblingV (a Δ : ℝ) (ha : 0 < a) (x : ℝ) :
    deriv (fun s ↦ (diamondSiblingV a Δ ha s : ℝ)) x =
      Real.exp (-Δ) * deriv (fun s ↦ (posNegRindlerNullMap a ha s : ℝ)) x := by
  change deriv (fun s ↦ (diffeomorphOpensComp (posNegRindlerNullMap a ha) _ _ _ _ _ _ _ _ s : ℝ))
    x = _
  rw [deriv_coe_diffeomorphOpensComp,
    show deriv (fun y : ℝ ↦ Real.exp (-Δ) * y) (posNegRindlerNullMap a ha x : ℝ) = Real.exp (-Δ) by
      simp]

/-- Open Minkowski causal diamond `-a⁻¹ e^{-Δ_u} < T_M - X_M < 0 ∧ 0 < T_M + X_M < a⁻¹ e^{-Δ_v}`
of a diamond sibling (`Fig_13`). -/
@[expose] def diamondSiblingWedge (a Δ_u Δ_v : ℝ) : Opens (ℝ × ℝ) :=
  minkowskiWedgeOpens (openIntervalIoo (-a⁻¹ * Real.exp (-Δ_u)) 0)
    (openIntervalIoo 0 (a⁻¹ * Real.exp (-Δ_v)))

theorem diamondSiblingWedge_def (a Δ_u Δ_v : ℝ) :
    diamondSiblingWedge a Δ_u Δ_v =
      minkowskiWedgeOpens (openIntervalIoo (-a⁻¹ * Real.exp (-Δ_u)) 0)
        (openIntervalIoo 0 (a⁻¹ * Real.exp (-Δ_v))) := by rfl

@[simp] theorem mem_diamondSiblingWedge_iff {a Δ_u Δ_v : ℝ} {p : ℝ × ℝ} :
    p ∈ diamondSiblingWedge a Δ_u Δ_v ↔
      (-a⁻¹ * Real.exp (-Δ_u) < p.2 - p.1 ∧ p.2 - p.1 < 0) ∧
        (0 < p.2 + p.1 ∧ p.2 + p.1 < a⁻¹ * Real.exp (-Δ_v)) := by
  rw [diamondSiblingWedge_def, mem_minkowskiWedgeOpens]; simp

/-- At `Δ_u = Δ_v = 0`, `diamondSiblingWedge a 0 0` coincides with `lrr1Wedge a`. -/
theorem diamondSiblingWedge_zero_zero (a : ℝ) : diamondSiblingWedge a 0 0 = lrr1Wedge a := by
  ext p; simp

/-- Monotonicity of nested diamond sibling wedges (`Fig_13`): increasing `Δ_u, Δ_v` yields strictly
nested sub-diamonds inside `lrr1Wedge a`. -/
theorem diamondSiblingWedge_mono {a Δ_u Δ_u' Δ_v Δ_v' : ℝ} (ha : 0 < a)
    (hu : Δ_u ≤ Δ_u') (hv : Δ_v ≤ Δ_v') :
    (diamondSiblingWedge a Δ_u' Δ_v' : Set (ℝ × ℝ)) ⊆
      (diamondSiblingWedge a Δ_u Δ_v : Set (ℝ × ℝ)) := fun p hp ↦ by
  rw [SetLike.mem_coe, mem_diamondSiblingWedge_iff] at hp ⊢
  have heu : Real.exp (-Δ_u') ≤ Real.exp (-Δ_u) := Real.exp_le_exp.mpr (neg_le_neg hu)
  have hev : Real.exp (-Δ_v') ≤ Real.exp (-Δ_v) := Real.exp_le_exp.mpr (neg_le_neg hv)
  have ha_inv : 0 < a⁻¹ := inv_pos.mpr ha
  exact ⟨⟨by nlinarith, hp.1.2⟩, ⟨hp.2.1, by nlinarith⟩⟩

/-- Null diffeomorphism `(u₃, v₃) ↦ (X_M, T_M)` onto `diamondSiblingWedge a Δ_u Δ_v`. -/
def diamondSiblingDiffeomorphUV (a Δ_u Δ_v : ℝ) (ha : 0 < a) :
    (ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ diamondSiblingWedge a Δ_u Δ_v :=
  conformalWedgeDiffeomorphUV (diamondSiblingU a Δ_u ha) (diamondSiblingV a Δ_v ha)

/-- Coordinate diffeomorphism `(t₃, x₃) ↦ (X_M, T_M)` onto `diamondSiblingWedge a Δ_u Δ_v`. -/
def diamondSiblingDiffeomorphTX (a Δ_u Δ_v : ℝ) (ha : 0 < a) :
    (ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ diamondSiblingWedge a Δ_u Δ_v :=
  conformalWedgeDiffeomorphTX (diamondSiblingU a Δ_u ha) (diamondSiblingV a Δ_v ha)

/-- Exact conformal metric scaling for equal-parameter diamond siblings (`main.tex:843`): at
identical coordinate values, the sibling metric equals `e^{-2Δ}` times the `LRR1` metric in both
`(u, v)` and `(t, x)` coordinates (and `e^{-(Δ_u + Δ_v)}` in general). -/
theorem diamondSibling_metric_eq_exp_neg_two_mul_lrr1 (a Δ_u Δ_v Δ : ℝ) (ha : 0 < a) (p : ℝ × ℝ)
    (w₁ w₂ : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    conformalWedgeMetricUV (diamondSiblingU a Δ_u ha) (diamondSiblingV a Δ_v ha) p w₁ w₂ =
        Real.exp (-(Δ_u + Δ_v)) *
          conformalWedgeMetricUV (negPosRindlerNullMap a ha) (posNegRindlerNullMap a ha)
            p w₁ w₂ ∧
      conformalWedgeMetricUV (diamondSiblingU a Δ ha) (diamondSiblingV a Δ ha) p w₁ w₂ =
        Real.exp (-2 * Δ) *
          conformalWedgeMetricUV (negPosRindlerNullMap a ha) (posNegRindlerNullMap a ha)
            p w₁ w₂ ∧
      conformalWedgeMetricTX (diamondSiblingU a Δ ha) (diamondSiblingV a Δ ha) p w₁ w₂ =
        Real.exp (-2 * Δ) *
          conformalWedgeMetricTX (negPosRindlerNullMap a ha) (posNegRindlerNullMap a ha)
            p w₁ w₂ := by
  have hprod : ∀ x y : ℝ, Real.exp (-x) * Real.exp (-y) = Real.exp (-(x + y)) := fun x y ↦ by
    rw [← Real.exp_add]; congr 1; ring
  have htwo : Real.exp (-(Δ + Δ)) = Real.exp (-2 * Δ) := by congr 1; ring
  have huv1 := conformalWedgeMetricUV_apply (diamondSiblingU a Δ_u ha) (diamondSiblingV a Δ_v ha)
    p w₁ w₂
  have huv2 := conformalWedgeMetricUV_apply (diamondSiblingU a Δ ha) (diamondSiblingV a Δ ha)
    p w₁ w₂
  have huv0 := conformalWedgeMetricUV_apply (negPosRindlerNullMap a ha) (posNegRindlerNullMap a ha)
    p w₁ w₂
  have htx1 := conformalWedgeMetricTX_apply (diamondSiblingU a Δ ha) (diamondSiblingV a Δ ha)
    p w₁ w₂
  have htx0 := conformalWedgeMetricTX_apply (negPosRindlerNullMap a ha) (posNegRindlerNullMap a ha)
    p w₁ w₂
  refine ⟨?_, ?_, ?_⟩
  · rw [huv1, huv0, deriv_coe_diamondSiblingU, deriv_coe_diamondSiblingV, ← hprod]
    ring
  · rw [huv2, huv0, deriv_coe_diamondSiblingU, deriv_coe_diamondSiblingV, ← htwo, ← hprod]
    ring
  · rw [htx1, htx0, deriv_coe_diamondSiblingU, deriv_coe_diamondSiblingV, ← htwo, ← hprod]
    ring

/-- Sibling transition map `u₃ ↦ u₂(u₃) = a⁻¹ log (exp (a u₃) + Δ)` onto `(a⁻¹ log Δ, ∞)`
solving `exp (a u₃) = exp (a u₂) - Δ` (`Eq. (Diamondu)`). -/
def diamondSiblingToLrr1U (a Δ : ℝ) (ha : 0 < a) (hΔ : 0 < Δ) :
    ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ openIntervalIoi (a⁻¹ * Real.log Δ) :=
  diffeomorphOpensOfContDiff (openIntervalIoi (a⁻¹ * Real.log Δ))
    (fun u₃ ↦ a⁻¹ * Real.log (Real.exp (a * u₃) + Δ))
    (fun u₂ ↦ a⁻¹ * Real.log (Real.exp (a * u₂) - Δ))
    (fun u₃ ↦ by
      rw [mem_openIntervalIoi]
      have hlt : Δ < Real.exp (a * u₃) + Δ := lt_add_of_pos_left Δ (Real.exp_pos _)
      exact mul_lt_mul_of_pos_left (Real.log_lt_log hΔ hlt) (inv_pos.mpr ha))
    (fun u₃ ↦ by
      have hpos : 0 < Real.exp (a * u₃) + Δ := by positivity
      rw [mul_inv_cancel_left₀ ha.ne', Real.exp_log hpos, add_sub_cancel_right, Real.log_exp,
        inv_mul_cancel_left₀ ha.ne'])
    (fun u₂ hu₂ ↦ by
      rw [mem_openIntervalIoi] at hu₂
      have hlt : Δ < Real.exp (a * u₂) := by
        rw [← Real.exp_log hΔ]
        exact Real.exp_lt_exp.mpr (by
          have := mul_lt_mul_of_pos_left hu₂ ha
          rwa [mul_inv_cancel_left₀ ha.ne'] at this)
      rw [mul_inv_cancel_left₀ ha.ne', Real.exp_log (sub_pos.mpr hlt), sub_add_cancel,
        Real.log_exp, inv_mul_cancel_left₀ ha.ne'])
    (contDiff_const.mul (((contDiff_const.mul contDiff_id).exp.add contDiff_const).log
      (fun x ↦ by positivity)))
    (fun u₂ hu₂ ↦ by
      rw [mem_openIntervalIoi] at hu₂
      have hne : Real.exp (a * u₂) - Δ ≠ 0 := sub_ne_zero.mpr (by
        rw [← Real.exp_log hΔ]
        exact (Real.exp_lt_exp.mpr (by
          have := mul_lt_mul_of_pos_left hu₂ ha
          rwa [mul_inv_cancel_left₀ ha.ne'] at this)).ne')
      exact (contDiffAt_const.mul (((contDiffAt_const.mul contDiffAt_id).exp.sub
        contDiffAt_const).log hne)))

/-- Sibling transition map `v₃ ↦ v₂(v₃) = -a⁻¹ log (exp (-a v₃) + Δ)` onto `(-∞, -a⁻¹ log Δ)`
solving `exp (-a v₃) = exp (-a v₂) - Δ` (`Eq. (Diamondv)`). -/
def diamondSiblingToLrr1V (a Δ : ℝ) (ha : 0 < a) (hΔ : 0 < Δ) :
    ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ openIntervalIio (-a⁻¹ * Real.log Δ) :=
  diffeomorphOpensOfContDiff (openIntervalIio (-a⁻¹ * Real.log Δ))
    (fun v₃ ↦ -a⁻¹ * Real.log (Real.exp (-a * v₃) + Δ))
    (fun v₂ ↦ -a⁻¹ * Real.log (Real.exp (-a * v₂) - Δ))
    (fun v₃ ↦ by
      rw [mem_openIntervalIio]
      have hlt : Δ < Real.exp (-a * v₃) + Δ := lt_add_of_pos_left Δ (Real.exp_pos _)
      exact mul_lt_mul_of_neg_left (Real.log_lt_log hΔ hlt) (neg_lt_zero.mpr (inv_pos.mpr ha)))
    (fun v₃ ↦ by
      have hpos : 0 < Real.exp (-a * v₃) + Δ := by positivity
      rw [show -a * (-a⁻¹ * Real.log (Real.exp (-a * v₃) + Δ)) =
          Real.log (Real.exp (-a * v₃) + Δ) by field_simp [ha.ne'],
        Real.exp_log hpos, add_sub_cancel_right, Real.log_exp]
      field_simp [ha.ne'])
    (fun v₂ hv₂ ↦ by
      rw [mem_openIntervalIio] at hv₂
      have hlt : Δ < Real.exp (-a * v₂) := by
        rw [← Real.exp_log hΔ]
        exact Real.exp_lt_exp.mpr (by
          have := mul_lt_mul_of_neg_left hv₂ (neg_lt_zero.mpr ha)
          rw [show -a * (-a⁻¹ * Real.log Δ) = Real.log Δ by field_simp [ha.ne']] at this
          exact this)
      rw [show -a * (-a⁻¹ * Real.log (Real.exp (-a * v₂) - Δ)) =
          Real.log (Real.exp (-a * v₂) - Δ) by field_simp [ha.ne'],
        Real.exp_log (sub_pos.mpr hlt), sub_add_cancel, Real.log_exp]
      field_simp [ha.ne'])
    (contDiff_const.mul (((contDiff_const.mul contDiff_id).exp.add contDiff_const).log
      (fun x ↦ by positivity)))
    (fun v₂ hv₂ ↦ by
      rw [mem_openIntervalIio] at hv₂
      have hne : Real.exp (-a * v₂) - Δ ≠ 0 := sub_ne_zero.mpr (by
        rw [← Real.exp_log hΔ]
        exact (Real.exp_lt_exp.mpr (by
          have := mul_lt_mul_of_neg_left hv₂ (neg_lt_zero.mpr ha)
          rw [show -a * (-a⁻¹ * Real.log Δ) = Real.log Δ by field_simp [ha.ne']] at this
          exact this)).ne')
      exact (contDiffAt_const.mul (((contDiffAt_const.mul contDiffAt_id).exp.sub
        contDiffAt_const).log hne)))

@[simp] theorem coe_diamondSiblingToLrr1U_apply (a Δ : ℝ) (ha : 0 < a) (hΔ : 0 < Δ) (u₃ : ℝ) :
    (diamondSiblingToLrr1U a Δ ha hΔ u₃ : ℝ) = a⁻¹ * Real.log (Real.exp (a * u₃) + Δ) := by
  change (diffeomorphOpensOfContDiff _ _ _ _ _ _ _ _ u₃ : ℝ) = _
  rw [coe_diffeomorphOpensOfContDiff_apply]

@[simp] theorem coe_diamondSiblingToLrr1V_apply (a Δ : ℝ) (ha : 0 < a) (hΔ : 0 < Δ) (v₃ : ℝ) :
    (diamondSiblingToLrr1V a Δ ha hΔ v₃ : ℝ) = -a⁻¹ * Real.log (Real.exp (-a * v₃) + Δ) := by
  change (diffeomorphOpensOfContDiff _ _ _ _ _ _ _ _ v₃ : ℝ) = _
  rw [coe_diffeomorphOpensOfContDiff_apply]

/-- Defining sibling coordinate relations `e^{a u₃} = e^{a u₂} - Δ` and `e^{-a v₃} =
e^{-a v₂} - Δ` (`Eqs. (Diamondu)–(Diamondv)`), Rindler shift identities `u₁ = a⁻¹ e^{a u₃} + Δ/a`
and `v₁ = -a⁻¹ e^{-a v₃} - Δ/a`, and Minkowski chart factorization through `lrr1DiffeomorphUV`. -/
theorem diamondSibling_coordinate_identities {a Δ : ℝ} (ha : 0 < a) (hΔ : 0 < Δ) (u₃ v₃ : ℝ) :
    Real.exp (a * u₃) = Real.exp (a * (diamondSiblingToLrr1U a Δ ha hΔ u₃ : ℝ)) - Δ ∧
      Real.exp (-a * v₃) = Real.exp (-a * (diamondSiblingToLrr1V a Δ ha hΔ v₃ : ℝ)) - Δ ∧
      (posExpNullMap a ha (diamondSiblingToLrr1U a Δ ha hΔ u₃ : ℝ) : ℝ) =
        (posExpNullMap a ha u₃ : ℝ) + Δ / a ∧
      (negExpNullMap a ha (diamondSiblingToLrr1V a Δ ha hΔ v₃ : ℝ) : ℝ) =
        (negExpNullMap a ha v₃ : ℝ) - Δ / a ∧
      (lrr1DiffeomorphUV a ha ((diamondSiblingToLrr1U a Δ ha hΔ u₃ : ℝ),
          (diamondSiblingToLrr1V a Δ ha hΔ v₃ : ℝ)) : ℝ × ℝ) =
        (diamondSiblingDiffeomorphUV a Δ Δ ha (u₃, v₃) : ℝ × ℝ) := by
  have hu : Real.exp (a * (diamondSiblingToLrr1U a Δ ha hΔ u₃ : ℝ)) = Real.exp (a * u₃) + Δ := by
    rw [coe_diamondSiblingToLrr1U_apply, mul_inv_cancel_left₀ ha.ne', Real.exp_log (by positivity)]
  have hv : Real.exp (-a * (diamondSiblingToLrr1V a Δ ha hΔ v₃ : ℝ)) = Real.exp (-a * v₃) + Δ := by
    rw [coe_diamondSiblingToLrr1V_apply,
      show -a * (-a⁻¹ * Real.log (Real.exp (-a * v₃) + Δ)) =
        Real.log (Real.exp (-a * v₃) + Δ) by field_simp [ha.ne'],
      Real.exp_log (by positivity)]
  refine ⟨by linarith, by linarith, ?_, ?_, ?_⟩
  · rw [coe_posExpNullMap_apply, coe_posExpNullMap_apply, hu]; ring
  · rw [coe_negExpNullMap_apply, coe_negExpNullMap_apply, hv]; ring
  · change (lrr1DiffeomorphUV a ha ((diamondSiblingToLrr1U a Δ ha hΔ u₃ : ℝ),
        (diamondSiblingToLrr1V a Δ ha hΔ v₃ : ℝ)) : ℝ × ℝ) =
      (conformalWedgeDiffeomorphUV (diamondSiblingU a Δ ha) (diamondSiblingV a Δ ha)
        (u₃, v₃) : ℝ × ℝ)
    rw [coe_lrr1DiffeomorphUV_apply, coe_conformalWedgeDiffeomorphUV_apply,
      coe_diamondSiblingU_apply, coe_diamondSiblingV_apply]
    dsimp only
    rw [hu, hv, neg_add, neg_add, Real.exp_add, Real.exp_add]

/-- **Diamond sibling spacetime, flux preservation (`Eq. (7.0.0.1)`), and Bogoliubov invariance**:
for `a, Δ_u, Δ_v > 0`, the sibling spacetime is Lorentzian `(1, 1)` and causal in `(u₃, v₃)` and
`(t₃, x₃)`, both sector transition maps satisfy `Eq. (7.0.0.1)` and preserve the constant flux
`ħ a² / (48π)`, and shifting the Rindler coordinate by a constant preserves every chiral
Bogoliubov amplitude modulus `‖∫ exp(i ω₀ (u₁(s) + c)) F s‖`. -/
theorem diamondSibling_spacetime_flux_and_bogoliubov {a Δ_u Δ_v ℏ u₃ v₃ : ℝ}
    (ha : 0 < a) (hΔu : 0 < Δ_u) (hΔv : 0 < Δ_v) :
    TauCeti.Manifold.IsLorentzianMetric 1
        (conformalWedgeMetricUV (diamondSiblingU a Δ_u ha) (diamondSiblingV a Δ_v ha)) ∧
      TauCeti.Manifold.IsCausalSpacetime
        (conformalWedgeTimeOrientationUV (diamondSiblingU a Δ_u ha) (diamondSiblingV a Δ_v ha)) ∧
      TauCeti.Manifold.IsLorentzianMetric 1
        (conformalWedgeMetricTX (diamondSiblingU a Δ_u ha) (diamondSiblingV a Δ_v ha)) ∧
      TauCeti.Manifold.IsCausalSpacetime
        (conformalWedgeTimeOrientationTX (diamondSiblingU a Δ_u ha) (diamondSiblingV a Δ_v ha)) ∧
      Dynamics.schwarzian (fun s ↦ (diamondSiblingToLrr1U a Δ_u ha hΔu s : ℝ)) u₃ -
        (a ^ 2 / 2) *
          deriv (fun s ↦ (diamondSiblingToLrr1U a Δ_u ha hΔu s : ℝ)) u₃ ^ 2 = -(a ^ 2) / 2 ∧
      Dynamics.schwarzian (fun s ↦ (diamondSiblingToLrr1V a Δ_v ha hΔv s : ℝ)) v₃ -
        (a ^ 2 / 2) *
          deriv (fun s ↦ (diamondSiblingToLrr1V a Δ_v ha hΔv s : ℝ)) v₃ ^ 2 = -(a ^ 2) / 2 ∧
      stressTensorTransform (fun _ ↦ ℏ * a ^ 2 / (48 * Real.pi))
        (fun s ↦ (diamondSiblingToLrr1U a Δ_u ha hΔu s : ℝ)) (centralCharge ℏ) u₃ =
        ℏ * a ^ 2 / (48 * Real.pi) ∧
      stressTensorTransform (fun _ ↦ ℏ * a ^ 2 / (48 * Real.pi))
        (fun s ↦ (diamondSiblingToLrr1V a Δ_v ha hΔv s : ℝ)) (centralCharge ℏ) v₃ =
        ℏ * a ^ 2 / (48 * Real.pi) ∧
      (∀ (ω₀ c : ℝ) (u₁₀ : ℝ → ℝ) (F : ℝ → ℂ),
        ‖∫ s : ℝ, Complex.exp (Complex.I * ((ω₀ * (u₁₀ s + c) : ℝ) : ℂ)) * F s‖ =
          ‖∫ s : ℝ, Complex.exp (Complex.I * ((ω₀ * u₁₀ s : ℝ) : ℂ)) * F s‖) := by
  let fU : ℝ → ℝ := fun s ↦ (diamondSiblingToLrr1U a Δ_u ha hΔu s : ℝ)
  let fV : ℝ → ℝ := fun s ↦ (diamondSiblingToLrr1V a Δ_v ha hΔv s : ℝ)
  have hfU_ode : Dynamics.schwarzian fU u₃ - (a ^ 2 / 2) * deriv fU u₃ ^ 2 = -(a ^ 2) / 2 := by
    have hmoeb : ∀ s : ℝ, 0 * Real.exp (a * s) + 1 ≠ 0 ∧
        0 < (1 * Real.exp (a * s) + Δ_u) / (0 * Real.exp (a * s) + 1) ∧
        Real.exp (a * fU s) = (1 * Real.exp (a * s) + Δ_u) / (0 * Real.exp (a * s) + 1) := by
      intro s
      refine ⟨by simp, by simp only [zero_mul, zero_add, div_one, one_mul]; positivity, ?_⟩
      simp only [fU, coe_diamondSiblingToLrr1U_apply, mul_inv_cancel_left₀ ha.ne',
        Real.exp_log (by positivity : 0 < Real.exp (a * s) + Δ_u), zero_mul, zero_add, div_one,
        one_mul]
    have hc3 : ∀ s ∈ (Set.univ : Set ℝ), ContDiffAt ℝ 3 fU s := fun s _ ↦ by
      have heq : fU = fun y ↦ a⁻¹ * Real.log (Real.exp (a * y) + Δ_u) := by
        ext y; simp [fU]
      rw [heq]; fun_prop (disch := positivity)
    have hd : ∀ s ∈ (Set.univ : Set ℝ), deriv fU s ≠ 0 := fun s _ ↦ by
      have heq : fU = fun y ↦ a⁻¹ * Real.log (Real.exp (a * y) + Δ_u) := by
        ext y; simp [fU]
      rw [heq]
      have h := (((((hasDerivAt_id' s).const_mul a).exp).add_const Δ_u).log
        (by positivity : Real.exp (a * s) + Δ_u ≠ 0)).const_mul a⁻¹
      rw [h.deriv]
      exact mul_ne_zero (inv_ne_zero ha.ne')
        (div_ne_zero (by simp [ha.ne']) (by positivity))
    exact ((Dynamics.schwarzian_sub_half_sq_mul_deriv_sq_eq_neg_half_sq_iff isOpen_univ
      isConnected_univ ha.ne' hc3 hd).mpr ⟨1, Δ_u, 0, 1, by norm_num, fun s _ ↦ hmoeb s⟩)
      u₃ (Set.mem_univ u₃)
  have hfV_ode : Dynamics.schwarzian fV v₃ - (a ^ 2 / 2) * deriv fV v₃ ^ 2 = -(a ^ 2) / 2 := by
    have hmoeb : ∀ s : ℝ, Δ_v * Real.exp (a * s) + 1 ≠ 0 ∧
        0 < (1 * Real.exp (a * s) + 0) / (Δ_v * Real.exp (a * s) + 1) ∧
        Real.exp (a * fV s) = (1 * Real.exp (a * s) + 0) / (Δ_v * Real.exp (a * s) + 1) := by
      intro s
      refine ⟨by positivity, by positivity, ?_⟩
      simp only [fV, coe_diamondSiblingToLrr1V_apply, one_mul, add_zero]
      rw [show a * (-a⁻¹ * Real.log (Real.exp (-a * s) + Δ_v)) =
          -Real.log (Real.exp (-a * s) + Δ_v) by field_simp [ha.ne'],
        Real.exp_neg, Real.exp_log (by positivity : 0 < Real.exp (-a * s) + Δ_v)]
      have hpos : Real.exp (a * s) ≠ 0 := Real.exp_ne_zero _
      rw [show -a * s = -(a * s) by ring, Real.exp_neg]
      field_simp [hpos]; ring
    have hc3 : ∀ s ∈ (Set.univ : Set ℝ), ContDiffAt ℝ 3 fV s := fun s _ ↦ by
      have heq : fV = fun y ↦ -a⁻¹ * Real.log (Real.exp (-a * y) + Δ_v) := by
        ext y; simp [fV]
      rw [heq]; fun_prop (disch := positivity)
    have hd : ∀ s ∈ (Set.univ : Set ℝ), deriv fV s ≠ 0 := fun s _ ↦ by
      have heq : fV = fun y ↦ -a⁻¹ * Real.log (Real.exp (-a * y) + Δ_v) := by
        ext y; simp [fV]
      rw [heq]
      have h := (((((hasDerivAt_id' s).const_mul (-a)).exp).add_const Δ_v).log
        (by positivity : Real.exp (-a * s) + Δ_v ≠ 0)).const_mul (-a⁻¹)
      rw [h.deriv]
      exact mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero ha.ne'))
        (div_ne_zero (by simp [ha.ne']) (by positivity))
    exact ((Dynamics.schwarzian_sub_half_sq_mul_deriv_sq_eq_neg_half_sq_iff isOpen_univ
      isConnected_univ ha.ne' hc3 hd).mpr ⟨1, 0, Δ_v, 1, by norm_num, fun s _ ↦ hmoeb s⟩)
      v₃ (Set.mem_univ v₃)
  refine ⟨isLorentzianMetric_conformalWedgeMetricUV _ _, isCausalSpacetime_conformalWedgeUV _ _,
    isLorentzianMetric_conformalWedgeMetricTX _ _, isCausalSpacetime_conformalWedgeTX _ _,
    hfU_ode, hfV_ode, ?_, ?_, fun ω₀ c u₁₀ F ↦ ?_⟩
  · rw [stressTensorTransform_centralCharge]
    have hS : Dynamics.schwarzian fU u₃ = (a ^ 2 / 2) * deriv fU u₃ ^ 2 - a ^ 2 / 2 := by
      linarith
    rw [hS]; ring
  · rw [stressTensorTransform_centralCharge]
    have hS : Dynamics.schwarzian fV v₃ = (a ^ 2 / 2) * deriv fV v₃ ^ 2 - a ^ 2 / 2 := by
      linarith
    rw [hS]; ring
  · have hphase : (fun s : ℝ ↦ Complex.exp (Complex.I * ((ω₀ * (u₁₀ s + c) : ℝ) : ℂ)) * F s) =
        fun s ↦ Complex.exp (Complex.I * ((ω₀ * c : ℝ) : ℂ)) *
          (Complex.exp (Complex.I * ((ω₀ * u₁₀ s : ℝ) : ℂ)) * F s) := by
      ext s
      rw [show Complex.I * ((ω₀ * (u₁₀ s + c) : ℝ) : ℂ) =
          Complex.I * ((ω₀ * c : ℝ) : ℂ) + Complex.I * ((ω₀ * u₁₀ s : ℝ) : ℂ) by
          push_cast; ring, Complex.exp_add, mul_assoc]
    rw [hphase, integral_const_mul, norm_mul,
      show ‖Complex.exp (Complex.I * ((ω₀ * c : ℝ) : ℂ))‖ = 1 by
        rw [Complex.norm_exp]; simp,
      one_mul]

end Papers.arxiv_2607_26693

end
