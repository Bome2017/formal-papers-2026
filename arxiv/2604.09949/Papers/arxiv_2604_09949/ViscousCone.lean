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

public import Papers.arxiv_2604_09949.Fujita
public import Papers.arxiv_2604_09949.ViscousConeDefs

import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv
import TauCeti.Analysis.PDE.MaximumPrinciple.Parabolic.WholeLine

/-!
# Viscous Cone Invariance and Center Riccati Upper Bound

Formalizes the viscous cone invariance theorem (`lem:cone`) and the center Riccati differential
upper bound (`(eq:center-upper)`) from Section 4 of Rishad Shahmurov, *"Vorticity-Response Blowup
in Axisymmetric Models"* (`arXiv:2604.09949`):

1. `deriv_channel_pde`: differentiated channel PDEs `(h_\pm)_t + V (h_\pm)_x = \nu (h_\pm)_{xx} +
   (a_\pm - a_\mp) h_\pm` for `h_\pm = (a_\pm)_x`.
2. `nonneg_of_isTwoChannelModel`: nonnegativity preservation for `\nu \ge 0` via the whole-line
   parabolic comparison principle.
3. `halfLine_nonpos_of_parabolic_subsolution`: half-line parabolic maximum principle on
   `[0, T_1] \times [0, \infty)`.
4. `cone_invariance_of_isTwoChannelModel`: invariance of `IsInViscousCone`, monotonicity
   `(a_\pm)_x \le 0` on `[0, \infty)`, and pointwise Fujita supersolution inequalities on
   `(0, T_1)`.
5. `center_riccati_upper_bound`: for any solution in the viscous cone on `[0, T_1]`, the peak
   amplitude `A_j(t) = a_j(t, 0) = \sup_x a_j(t, x)` satisfies `A_j'(t) \le A_j(t)^2` and hence
   `A_j(t) \le A_j(0) / (1 - t A_j(0))` for `t A_j(0) < 1`.

## Main declarations

* `Papers.arxiv_2604_09949.deriv_channel_pde`: differentiated PDE for `(a_\pm)_x`.
* `Papers.arxiv_2604_09949.nonneg_of_isTwoChannelModel`: nonnegativity preservation.
* `Papers.arxiv_2604_09949.halfLine_nonpos_of_parabolic_subsolution`: half-line maximum principle.
* `Papers.arxiv_2604_09949.cone_invariance_of_isTwoChannelModel`: viscous cone invariance and
  Fujita supersolution inequalities.
* `Papers.arxiv_2604_09949.center_riccati_upper_bound`: center Riccati upper bound.

## Source correspondence

* Source: `arXiv:2604.09949` (`main.tex`).
* `lem:cone` (`(eq:monotone)`, `(eq:Vsign)`, `(eq:supersolution)`, `(eq:hpm)`) --
  `deriv_channel_pde`, `nonneg_of_isTwoChannelModel`, `halfLine_nonpos_of_parabolic_subsolution`,
  `cone_invariance_of_isTwoChannelModel`.
* `(eq:center-upper)` (within proof of `thm:main`) -- `center_riccati_upper_bound`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_09949

open Filter MeasureTheory Set Topology
open scoped ENNReal Interval

section ConeInvariance

private abbrev coord1 : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ :=
  PiLp.equivOfUnique 2 ℝ fun _ : Fin 1 ↦ ℝ

private lemma closed_of_Ioo' {T₁ : ℝ} (hT₁ : 0 < T₁) {f : ℝ → ℝ} {S : Set ℝ}
    (hcont : ContinuousOn f (Icc 0 T₁)) (hS : IsClosed S) (hIoo : ∀ s ∈ Ioo 0 T₁, f s ∈ S)
    {t : ℝ} (ht : t ∈ Icc 0 T₁) : f t ∈ S := by
  have hsub := closure_minimal (s := Ioo 0 T₁) (t := Icc 0 T₁ ∩ f ⁻¹' S)
    (fun s hs ↦ ⟨Ioo_subset_Icc_self hs, hIoo s hs⟩)
    (hcont.preimage_isClosed_of_isClosed isClosed_Icc hS)
  rw [closure_Ioo hT₁.ne] at hsub; exact (hsub ht).2

private lemma vel_eq_integral' {ν T₁ : ℝ} {aPos aNeg V : ℝ → ℝ → ℝ}
    (h : IsClassicalTwoChannelOn ν T₁ aPos aNeg V) {t : ℝ} (ht : t ∈ Ioo 0 T₁) (x : ℝ) :
    V t x = ∫ y in (0 : ℝ)..x, (aPos t y + aNeg t y) := by
  have hs := (isTwoChannelModel_iff ..).mp h.sol
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := V t) (f' := fun y ↦ aPos t y + aNeg t y) (a := 0) (b := x)
    (fun y _ ↦ by
      have hv := (hs.1 t ht y).2.2; rw [spaceDeriv_def] at hv; rw [← hv]
      exact (h.diff_x_vel t ht y).hasDerivAt)
    (((h.diff_x_pos t ht).continuous.add (h.diff_x_neg t ht).continuous).intervalIntegrable 0 x)
  rw [hs.2 t ht, sub_zero] at hftc; exact hftc.symm

private lemma abs_vel_le' {aPos aNeg V : ℝ → ℝ → ℝ} {t : ℝ}
    (hV_eq : ∀ x, V t x = ∫ y in (0 : ℝ)..x, (aPos t y + aNeg t y))
    (hpos : Integrable (aPos t)) (hneg : Integrable (aNeg t)) (x : ℝ) :
    |V t x| ≤ (∫ y, |aPos t y|) + ∫ y, |aNeg t y| := by
  rw [hV_eq x]
  calc |∫ y in (0 : ℝ)..x, (aPos t y + aNeg t y)|
      ≤ ∫ y in uIoc (0 : ℝ) x, |aPos t y + aNeg t y| := by
        simpa only [Real.norm_eq_abs] using
          intervalIntegral.norm_integral_le_integral_norm_uIoc (f := fun y ↦ aPos t y + aNeg t y)
            (a := (0 : ℝ)) (b := x)
    _ ≤ ∫ y in uIoc (0 : ℝ) x, (|aPos t y| + |aNeg t y|) :=
        setIntegral_mono_on (hpos.add hneg).abs.integrableOn (hpos.abs.add hneg.abs).integrableOn
          measurableSet_uIoc fun y _ ↦ abs_add_le _ _
    _ ≤ ∫ y, (|aPos t y| + |aNeg t y|) :=
        setIntegral_le_integral (hpos.abs.add hneg.abs) (ae_of_all _ fun y ↦ by positivity)
    _ = (∫ y, |aPos t y|) + ∫ y, |aNeg t y| := integral_add hpos.abs hneg.abs

private lemma sum_mul_fderiv_fderiv_add_fderiv_comp_coord1 (f : ℝ → ℝ) (A B : ℝ)
    (z : EuclideanSpace ℝ (Fin 1)) :
    ∑ i, ∑ j, Matrix.of (fun _ _ : Fin 1 ↦ A) i j *
        fderiv ℝ (fderiv ℝ (f ∘ coord1)) z (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1) +
      fderiv ℝ (f ∘ coord1) z (EuclideanSpace.single 0 B) =
      A * deriv (deriv f) (coord1 z) + B * deriv f (coord1 z) := by
  rw [coord1.comp_right_fderiv]; simp [coord1.fderiv_fderiv_comp_right_apply]

/-- **Differentiated channel PDEs**: along any smooth solution `(a_+, a_-, V)` of the two-channel
system, the spatial derivatives `h_\pm = (a_\pm)_x` satisfy
`(h_\pm)_t + V (h_\pm)_x = \nu (h_\pm)_{xx} + (a_\pm - a_\mp) h_\pm`. -/
theorem deriv_channel_pde {ν : ℝ} {T : Set ℝ} (hT : IsOpen T) {aPos aNeg V : ℝ → ℝ → ℝ}
    (hcd_pos : ContDiffOn ℝ 3 (Function.uncurry aPos) (T ×ˢ univ))
    (hcd_neg : ContDiffOn ℝ 3 (Function.uncurry aNeg) (T ×ˢ univ))
    (hV : ∀ t ∈ T, Differentiable ℝ (V t)) (hsol : IsTwoChannelModel ν T aPos aNeg V) :
    ∀ t ∈ T, ∀ x,
      (timeDeriv (spaceDeriv aPos) t x + V t x * spaceDeriv (spaceDeriv aPos) t x =
        ν * spaceDeriv2 (spaceDeriv aPos) t x + (aPos t x - aNeg t x) * spaceDeriv aPos t x) ∧
      (timeDeriv (spaceDeriv aNeg) t x + V t x * spaceDeriv (spaceDeriv aNeg) t x =
        ν * spaceDeriv2 (spaceDeriv aNeg) t x + (aNeg t x - aPos t x) * spaceDeriv aNeg t x) := by
  have hone : ∀ {aSelf aOther : ℝ → ℝ → ℝ},
      ContDiffOn ℝ 3 (Function.uncurry aSelf) (T ×ˢ univ) →
      (∀ t ∈ T, ∀ x, timeDeriv aSelf t x + V t x * spaceDeriv aSelf t x =
          aSelf t x ^ 2 + ν * spaceDeriv2 aSelf t x ∧ spaceDeriv V t x = aSelf t x + aOther t x) →
      ∀ t ∈ T, ∀ x,
        timeDeriv (spaceDeriv aSelf) t x + V t x * spaceDeriv (spaceDeriv aSelf) t x =
          ν * spaceDeriv2 (spaceDeriv aSelf) t x +
            (aSelf t x - aOther t x) * spaceDeriv aSelf t x :=
    fun {aSelf aOther} hcd hsys t ht x ↦ by
    have hfat := hcd.contDiffAt ((hT.prod isOpen_univ).mem_nhds
      (show (t, x) ∈ T ×ˢ univ from ⟨ht, mem_univ x⟩))
    have hmk : DifferentiableAt ℝ (Prod.mk t) x :=
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x).differentiableAt
    have h_a : DifferentiableAt ℝ (aSelf t) x := (hfat.differentiableAt (by norm_num)).comp x hmk
    have h_at : DifferentiableAt ℝ (timeDeriv aSelf t) x := by
      have hclm := (hfat.fderiv_right (m := 2) (by norm_num)).clm_apply
        (contDiffAt_const (c := ((1, 0) : ℝ × ℝ)))
      have hev : (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry aSelf) p (1, 0)) =ᶠ[𝓝 (t, x)]
          Function.uncurry (timeDeriv aSelf) := by
        filter_upwards [hfat.eventually (by simp : (3 : WithTop ℕ∞) ≠ ↑(⊤ : ℕ∞))] with p hp
        have hhd := ((hp.differentiableAt (by norm_num)).hasFDerivAt.comp p.1
          (hasFDerivAt_prodMk_left (𝕜 := ℝ) p.1 p.2)).hasDerivAt
        rw [Function.uncurry_apply_pair, timeDeriv_def]
        exact hhd.deriv.symm
      exact ((hclm.congr_of_eventuallyEq hev.symm).differentiableAt (by norm_num)).comp x hmk
    have h_ax_cd := contDiffAt_spaceDeriv_of_contDiffOn hT hcd ht x
    have h_ax : DifferentiableAt ℝ (spaceDeriv aSelf t) x :=
      (h_ax_cd.differentiableAt (by norm_num)).comp x hmk
    have h_axx : DifferentiableAt ℝ (spaceDeriv2 aSelf t) x := by
      have hclm := (h_ax_cd.fderiv_right (m := 1) (by norm_num)).clm_apply
        (contDiffAt_const (c := ((0, 1) : ℝ × ℝ)))
      have hev : (fun p : ℝ × ℝ ↦
          fderiv ℝ (Function.uncurry (spaceDeriv aSelf)) p (0, 1)) =ᶠ[𝓝 (t, x)]
          Function.uncurry (spaceDeriv2 aSelf) := by
        filter_upwards [h_ax_cd.eventually (by simp : (2 : WithTop ℕ∞) ≠ ↑(⊤ : ℕ∞))] with p hp
        have hhd := ((hp.differentiableAt (by norm_num)).hasFDerivAt.comp p.2
          (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2)).hasDerivAt
        rw [Function.uncurry_apply_pair, spaceDeriv2_eq_spaceDeriv_spaceDeriv, spaceDeriv_def]
        exact hhd.deriv.symm
      exact ((hclm.congr_of_eventuallyEq hev.symm).differentiableAt one_ne_zero).comp x hmk
    have hLHS := h_at.hasDerivAt.fun_add ((hV t ht x).hasDerivAt.fun_mul h_ax.hasDerivAt)
    have hRHS := (h_a.hasDerivAt.pow 2).fun_add (h_axx.hasDerivAt.const_mul ν)
    have hfun : (fun y ↦ timeDeriv aSelf t y + V t y * spaceDeriv aSelf t y) =
        fun y ↦ aSelf t y ^ 2 + ν * spaceDeriv2 aSelf t y := funext fun y ↦ (hsys t ht y).1
    have heq : spaceDeriv (timeDeriv aSelf) t x +
        (spaceDeriv V t x * spaceDeriv aSelf t x + V t x * spaceDeriv (spaceDeriv aSelf) t x) =
        2 * aSelf t x * spaceDeriv aSelf t x + ν * spaceDeriv (spaceDeriv2 aSelf) t x := by
      have hd := hLHS.deriv.symm.trans ((congrArg (fun f ↦ deriv f x) hfun).trans hRHS.deriv)
      norm_num at hd; simp only [spaceDeriv_def] at hd ⊢; linarith
    have hcomm := timeDeriv_spaceDeriv_eq_spaceDeriv_timeDeriv (hfat.of_le (m := 2) (by norm_num))
    rw [← hcomm, (hsys t ht x).2, spaceDeriv_spaceDeriv2_eq_spaceDeriv2_spaceDeriv] at heq; linarith
  have hs := (isTwoChannelModel_iff ..).mp hsol
  exact fun t ht x ↦ ⟨hone hcd_pos (fun s hs' y ↦ ⟨(hs.1 s hs' y).1, (hs.1 s hs' y).2.2⟩) t ht x,
    hone hcd_neg (fun s hs' y ↦ ⟨(hs.1 s hs' y).2.1, by rw [(hs.1 s hs' y).2.2, add_comm]⟩) t ht x⟩

/-- **Nonnegativity preservation (`\nu \ge 0`)**: for any bounded classical solution of the
two-channel system on `[0, T_1]` with linearly bounded drift and nonnegative initial channels,
both channels remain nonnegative on `[0, T_1] \times \mathbb{R}`. -/
theorem nonneg_of_isTwoChannelModel {ν T₁ β : ℝ} (hν : 0 ≤ ν) {aPos aNeg V : ℝ → ℝ → ℝ}
    (hsol : IsTwoChannelModel ν (Ioo 0 T₁) aPos aNeg V)
    (hcont_pos : ContinuousOn (Function.uncurry aPos) (Icc 0 T₁ ×ˢ univ))
    (hcont_neg : ContinuousOn (Function.uncurry aNeg) (Icc 0 T₁ ×ˢ univ))
    (hbdd_pos : ∃ M, ∀ t ∈ Icc 0 T₁, ∀ x, |aPos t x| ≤ M)
    (hbdd_neg : ∃ M, ∀ t ∈ Icc 0 T₁, ∀ x, |aNeg t x| ≤ M)
    (hV : ∀ ⦃t⦄, t ∈ Ioo 0 T₁ → ∀ x, |V t x| ≤ β * (1 + |x|))
    (hcd_pos : ∀ ⦃t⦄, t ∈ Ioo 0 T₁ → ∀ x, ContDiffAt ℝ 2 (aPos t) x)
    (hcd_neg : ∀ ⦃t⦄, t ∈ Ioo 0 T₁ → ∀ x, ContDiffAt ℝ 2 (aNeg t) x)
    (hdiff_pos : ∀ ⦃t⦄, t ∈ Ioo 0 T₁ → ∀ x, DifferentiableAt ℝ (fun s ↦ aPos s x) t)
    (hdiff_neg : ∀ ⦃t⦄, t ∈ Ioo 0 T₁ → ∀ x, DifferentiableAt ℝ (fun s ↦ aNeg s x) t)
    (hinit_pos : ∀ x, 0 ≤ aPos 0 x) (hinit_neg : ∀ x, 0 ≤ aNeg 0 x) :
    ∀ t ∈ Icc 0 T₁, ∀ x, 0 ≤ aPos t x ∧ 0 ≤ aNeg t x := by
  have hone : ∀ {a : ℝ → ℝ → ℝ},
      (∀ t ∈ Ioo 0 T₁, ∀ x, timeDeriv a t x + V t x * spaceDeriv a t x =
        a t x ^ 2 + ν * spaceDeriv2 a t x) →
      ContinuousOn (Function.uncurry a) (Icc 0 T₁ ×ˢ univ) →
      (∃ M, ∀ t ∈ Icc 0 T₁, ∀ x, |a t x| ≤ M) →
      (∀ ⦃t⦄, t ∈ Ioo 0 T₁ → ∀ x, ContDiffAt ℝ 2 (a t) x) →
      (∀ ⦃t⦄, t ∈ Ioo 0 T₁ → ∀ x, DifferentiableAt ℝ (fun s ↦ a s x) t) →
      (∀ x, 0 ≤ a 0 x) → ∀ t ∈ Icc 0 T₁, ∀ x, 0 ≤ a t x := by
    intro a heq hcont ⟨M, hM⟩ hcd hdiff hinit
    have hbdd_sub : BddAbove (Function.uncurry ((0 : ℝ → ℝ → ℝ) - a) '' (Icc 0 T₁ ×ˢ univ)) := by
      refine ⟨M, ?_⟩; rintro _ ⟨⟨t, x⟩, ⟨ht, -⟩, rfl⟩
      change 0 - a t x ≤ M; linarith [(abs_le.mp (hM t ht x)).1]
    have hcomp := TauCeti.PDE.le_of_deriv_sub_mul_deriv_deriv_add_mul_deriv_add_mul_le_of_le_initial
      (a := fun _ _ ↦ ν) (b := fun t x ↦ -V t x) (c := a) (u := fun _ _ ↦ 0) (v := a) (T := T₁)
      (Lam := ν) (β := β) (γ := M) (fun _ _ _ ↦ hν) (fun _ _ x ↦ by nlinarith [sq_nonneg x])
      (fun t ht x ↦ by rw [abs_neg]; exact hV ht x)
      (fun t ht x ↦ (abs_le.mp (hM t (Ioo_subset_Icc_self ht) x)).2)
      continuousOn_const hcont hbdd_sub (fun _ _ _ ↦ contDiffAt_const) hcd
      (fun _ _ _ ↦ differentiableAt_const _) hdiff
      (fun t ht x ↦ by
        have h0 := heq t ht x; rw [timeDeriv_def, spaceDeriv_def, spaceDeriv2_def] at h0
        simp only [deriv_const', mul_zero, add_zero, sub_zero]
        nlinarith [h0]) hinit
    exact fun t ht x ↦ hcomp ht x
  have hs := (isTwoChannelModel_iff ..).mp hsol
  exact fun t ht x ↦ ⟨hone (fun s hs' y ↦ (hs.1 s hs' y).1) hcont_pos hbdd_pos hcd_pos hdiff_pos
      hinit_pos t ht x,
    hone (fun s hs' y ↦ (hs.1 s hs' y).2.1) hcont_neg hbdd_neg hcd_neg hdiff_neg hinit_neg t ht x⟩

/-- **Half-line parabolic maximum principle (`\nu \ge 0`)**: if `h` is continuous and bounded above
on `[0, T_1] \times [0, \infty)`, satisfies `h_t \le \nu h_{xx} - V h_x + c h` on
`(0, T_1) \times (0, \infty)` with `|V(t, x)| \le \beta (1 + |x|)` and `c(t, x) \le \gamma`, and
satisfies `h(0, x) \le 0` for `x \ge 0` and `h(t, 0) \le 0` for `t \in [0, T_1]`, then
`h(t, x) \le 0` on `[0, T_1] \times [0, \infty)`. -/
theorem halfLine_nonpos_of_parabolic_subsolution {ν T₁ β γ : ℝ} (hν : 0 ≤ ν)
    {h V c : ℝ → ℝ → ℝ}
    (hV : ∀ ⦃t⦄, t ∈ Ioo 0 T₁ → ∀ x, 0 < x → |V t x| ≤ β * (1 + |x|))
    (hc : ∀ ⦃t⦄, t ∈ Ioo 0 T₁ → ∀ x, 0 < x → c t x ≤ γ)
    (hcont : ContinuousOn (Function.uncurry h) (Icc 0 T₁ ×ˢ Ici 0))
    (hbdd : ∃ M, ∀ t ∈ Icc 0 T₁, ∀ x, 0 ≤ x → h t x ≤ M)
    (hcd : ∀ ⦃t⦄, t ∈ Ioo 0 T₁ → ∀ x, 0 < x → ContDiffAt ℝ 2 (h t) x)
    (hdiff : ∀ ⦃t⦄, t ∈ Ioo 0 T₁ → ∀ x, 0 < x → DifferentiableAt ℝ (fun s ↦ h s x) t)
    (hsub : ∀ ⦃t⦄, t ∈ Ioo 0 T₁ → ∀ x, 0 < x →
      timeDeriv h t x ≤ ν * spaceDeriv2 h t x - V t x * spaceDeriv h t x + c t x * h t x)
    (hinit : ∀ x, 0 ≤ x → h 0 x ≤ 0) (hzero : ∀ t ∈ Icc 0 T₁, h t 0 ≤ 0) :
    ∀ t ∈ Icc 0 T₁, ∀ x, 0 ≤ x → h t x ≤ 0 := by
  intro t₁ ht₁ x₁ hx₁
  rcases le_or_gt T₁ 0 with hTle | hTpos
  · have ht0 : t₁ = 0 := le_antisymm (ht₁.2.trans hTle) ht₁.1; subst ht0; exact hinit x₁ hx₁
  obtain ⟨Mh, hMh⟩ := hbdd
  set M : ℝ := max Mh 0; set γ' : ℝ := max γ 0; set β' : ℝ := |β|; set Λ : ℝ := 2 * ν + 3 * β' + 1
  have hM : 0 ≤ M := le_max_right _ _; have hγ' : 0 ≤ γ' := le_max_right _ _
  have hΛ : 0 < Λ := by positivity
  have hε_le : ∀ ε > 0, Real.exp (-(γ' * t₁)) * h t₁ x₁ ≤
      ε * Real.exp (Λ * t₁) * (1 + x₁ ^ 2) := by
    intro ε hε
    set R : ℝ := max (x₁ + 1) (Real.sqrt (M / ε) + 1)
    have hR_gt : x₁ < R := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hR_pos : 0 < R := hx₁.trans_lt hR_gt
    have hR_sq : M / ε ≤ 1 + R ^ 2 := by
      have := le_max_right (x₁ + 1) (Real.sqrt (M / ε) + 1)
      have hsq : M / ε = Real.sqrt (M / ε) ^ 2 := (Real.sq_sqrt (by positivity)).symm
      nlinarith [Real.sqrt_nonneg (M / ε)]
    let w : ℝ → ℝ → ℝ := fun t x ↦
      Real.exp (-(γ' * t)) * h t x - ε * Real.exp (Λ * t) * (1 + x ^ 2)
    let K : Set (EuclideanSpace ℝ (Fin 1)) := coord1.symm '' Icc 0 R
    have hK_int : interior K = coord1.symm '' Ioo 0 R := by
      have h1 := (coord1.symm.toHomeomorph.image_interior (Icc 0 R)).symm
      rw [interior_Icc] at h1; exact h1
    have hK_fr : frontier K = coord1.symm '' {0, R} := by
      have h1 := (coord1.symm.toHomeomorph.image_frontier (Icc 0 R)).symm
      rw [frontier_Icc hR_pos.le] at h1; exact h1
    have hmp :=
      TauCeti.PDE.le_of_deriv_le_sum_mul_fderiv_fderiv_add_fderiv_add_mul_le_parabolicBoundary
      (K := K) (T := T₁) (a := fun _ _ ↦ Matrix.of fun _ _ ↦ ν)
      (b := fun t z ↦ EuclideanSpace.single 0 (-V t (coord1 z)))
      (c := fun t z ↦ c t (coord1 z) - γ') (u := fun t ↦ w t ∘ coord1) (m := 0)
      (isCompact_Icc.image coord1.symm.continuous)
      (fun _ _ _ _ ξ ↦ by
        simp only [Matrix.toQuadraticForm'_apply, dotProduct, Matrix.mulVec, Matrix.of_apply,
          Fin.sum_univ_one]
        nlinarith [mul_self_nonneg (ξ 0)])
      (fun t ht z hz ↦ by
        rw [hK_int] at hz; rcases hz with ⟨y, hy, rfl⟩
        simp only [ContinuousLinearEquiv.apply_symm_apply, sub_nonpos]
        exact (hc ht y hy.1).trans (le_max_left _ _))
      le_rfl
      (((by fun_prop : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦
          Real.exp (-(γ' * p.1))).continuousOn.mul
        (hcont.comp (continuous_id.prodMap coord1.continuous).continuousOn
          (by rintro ⟨t, z⟩ ⟨ht, y, hy, rfl⟩; exact ⟨ht, by simpa using hy.1⟩))).sub
        (by fun_prop : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦
          ε * Real.exp (Λ * p.1) * (1 + (coord1 p.2) ^ 2)).continuousOn)
      (fun t ht z hz ↦ by
        rw [hK_int] at hz; rcases hz with ⟨y, hy, rfl⟩
        exact (((contDiffAt_const.mul (hcd ht y hy.1)).sub
          (contDiffAt_const.mul (contDiffAt_const.add (contDiffAt_id.pow 2)))).comp
          (coord1.symm y) coord1.contDiff.contDiffAt))
      (fun t ht z hz ↦ by
        rw [hK_int] at hz; rcases hz with ⟨y, hy, rfl⟩
        simp only [Function.comp_def, ContinuousLinearEquiv.apply_symm_apply, w]
        exact (((((hasDerivAt_id t).const_mul γ').neg.exp).differentiableAt.mul
          (hdiff ht y hy.1)).sub
          (((((hasDerivAt_id t).const_mul Λ).exp).const_mul ε).mul_const
            (1 + y ^ 2)).differentiableAt))
      (fun t ht z hz ↦ by
        rw [hK_int] at hz; rcases hz with ⟨y, hy, rfl⟩
        rw [sum_mul_fderiv_fderiv_add_fderiv_comp_coord1]
        simp only [Function.comp_def, ContinuousLinearEquiv.apply_symm_apply]
        have hwt : HasDerivAt (fun s ↦ w s y) (-(γ' * Real.exp (-(γ' * t))) * h t y +
            Real.exp (-(γ' * t)) * timeDeriv h t y - ε * (Λ * Real.exp (Λ * t)) * (1 + y ^ 2))
            t := by
          have he1 : HasDerivAt (fun s ↦ Real.exp (-(γ' * s)))
              (-(γ' * Real.exp (-(γ' * t)))) t := by
            simpa [mul_comm] using ((hasDerivAt_id t).const_mul γ').neg.exp
          have he2 : HasDerivAt (fun s ↦ Real.exp (Λ * s)) (Λ * Real.exp (Λ * t)) t := by
            simpa [mul_comm] using ((hasDerivAt_id t).const_mul Λ).exp
          exact (he1.fun_mul (by rw [timeDeriv_def]; exact (hdiff ht y hy.1).hasDerivAt)).fun_sub
            ((he2.const_mul ε).mul_const (1 + y ^ 2))
        have hwx_at : ∀ {u : ℝ}, ContDiffAt ℝ 2 (h t) u →
            deriv (w t) u = Real.exp (-(γ' * t)) * deriv (h t) u - ε * Real.exp (Λ * t) * (2 * u) :=
          fun {u} hcu ↦ by
            have h1 : HasDerivAt (fun v : ℝ ↦ 1 + v ^ 2) (2 * u) u := by
              simpa [pow_one] using (hasDerivAt_const u (1 : ℝ)).fun_add ((hasDerivAt_id u).pow 2)
            exact (((hcu.differentiableAt (by norm_num)).hasDerivAt.const_mul _).fun_sub
              (h1.const_mul (ε * Real.exp (Λ * t)))).deriv
        have hwx : deriv (w t) y = Real.exp (-(γ' * t)) * spaceDeriv h t y -
            ε * Real.exp (Λ * t) * (2 * y) := by rw [spaceDeriv_def]; exact hwx_at (hcd ht y hy.1)
        have hwxx : deriv (deriv (w t)) y = Real.exp (-(γ' * t)) * spaceDeriv2 h t y -
            ε * Real.exp (Λ * t) * 2 := by
          have hcdh := hcd ht y hy.1
          have hev : deriv (w t) =ᶠ[𝓝 y] fun u ↦
              Real.exp (-(γ' * t)) * deriv (h t) u - ε * Real.exp (Λ * t) * (2 * u) :=
            (hcdh.eventually (by simp : (2 : WithTop ℕ∞) ≠ ↑(⊤ : ℕ∞))).mono fun _ hu ↦ hwx_at hu
          have hd' : DifferentiableAt ℝ (deriv (h t)) y :=
            ((hcdh.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
              one_ne_zero
          have h1 : HasDerivAt (fun u ↦ Real.exp (-(γ' * t)) * deriv (h t) u -
              ε * Real.exp (Λ * t) * (2 * u))
              (Real.exp (-(γ' * t)) * spaceDeriv2 h t y - ε * Real.exp (Λ * t) * 2) y := by
            rw [spaceDeriv2_def]
            refine (hd'.hasDerivAt.const_mul _).fun_sub ?_
            simpa using ((hasDerivAt_id y).const_mul 2).const_mul (ε * Real.exp (Λ * t))
          rw [hev.deriv_eq, h1.deriv]
        rw [hwt.deriv, hwx, hwxx]
        have hVy : |2 * V t y * y| ≤ 3 * β' * (1 + y ^ 2) := by
          have h1 := (hV ht y hy.1).trans
            (mul_le_mul_of_nonneg_right (le_abs_self β) (by positivity))
          rw [abs_of_pos hy.1] at h1
          have h2 : |2 * V t y * y| = 2 * |V t y| * y := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hy.1]
          rw [h2]
          nlinarith [sq_nonneg (y - 1), abs_nonneg β, mul_le_mul_of_nonneg_right h1 hy.1.le]
        have hbar : 2 * ν - 2 * V t y * y ≤ Λ * (1 + y ^ 2) := by
          simp only [Λ]; nlinarith [sq_nonneg y, (abs_le.mp hVy).1]
        have hcle : c t y ≤ γ' := (hc ht y hy.1).trans (le_max_left γ 0)
        have hc_bar : 0 ≤ -(c t y - γ') * (ε * Real.exp (Λ * t) * (1 + y ^ 2)) :=
          mul_nonneg (by linarith [hcle]) (by positivity)
        simp only [w]
        nlinarith [mul_le_mul_of_nonneg_left (hsub ht y hy.1) (Real.exp_pos (-(γ' * t))).le,
          mul_le_mul_of_nonneg_left hbar (mul_pos hε (Real.exp_pos (Λ * t))).le])
      (fun z hz ↦ by
        rcases hz with ⟨y, hy, rfl⟩
        simp only [Function.comp_def, ContinuousLinearEquiv.apply_symm_apply, w, mul_zero,
          neg_zero, Real.exp_zero, one_mul]
        nlinarith [hinit y hy.1, sq_nonneg y])
      (fun t ht z hz ↦ by
        rw [hK_fr] at hz; rcases hz with ⟨y, hy, rfl⟩
        simp only [Function.comp_def, ContinuousLinearEquiv.apply_symm_apply, w]
        rcases hy with rfl | rfl
        · nlinarith [hzero t ht, Real.exp_pos (-(γ' * t)), mul_pos hε (Real.exp_pos (Λ * t))]
        · have he1 : Real.exp (-(γ' * t)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
          have he2 : 1 ≤ Real.exp (Λ * t) := Real.one_le_exp (by nlinarith [ht.1])
          have hM_le : h t R ≤ M := (hMh t ht R hR_pos.le).trans (le_max_left _ _)
          have hεR : M ≤ ε * (1 + R ^ 2) := by linarith [(div_le_iff₀ hε).mp hR_sq]
          nlinarith [mul_le_mul_of_nonneg_left hM_le (Real.exp_pos (-(γ' * t))).le,
            mul_le_mul_of_nonneg_right he1 hM, mul_le_mul_of_nonneg_left he2 hε.le])
    have hpt := hmp ht₁ ⟨x₁, ⟨hx₁, hR_gt.le⟩, rfl⟩
    simp only [Function.comp_def, ContinuousLinearEquiv.apply_symm_apply, w] at hpt
    linarith
  have hnonpos : Real.exp (-(γ' * t₁)) * h t₁ x₁ ≤ 0 := by
    by_contra hpos; push Not at hpos
    set C : ℝ := Real.exp (Λ * t₁) * (1 + x₁ ^ 2)
    have hC : 0 < C := by positivity
    have hlt := hε_le (Real.exp (-(γ' * t₁)) * h t₁ x₁ / (2 * C)) (by positivity)
    have hrew : Real.exp (-(γ' * t₁)) * h t₁ x₁ / (2 * C) * C =
        Real.exp (-(γ' * t₁)) * h t₁ x₁ / 2 := by field_simp
    linarith [show Real.exp (-(γ' * t₁)) * h t₁ x₁ ≤ Real.exp (-(γ' * t₁)) * h t₁ x₁ / 2 by
      calc Real.exp (-(γ' * t₁)) * h t₁ x₁
          ≤ Real.exp (-(γ' * t₁)) * h t₁ x₁ / (2 * C) * C := by simpa only [C, mul_assoc] using hlt
        _ = Real.exp (-(γ' * t₁)) * h t₁ x₁ / 2 := hrew]
  exact nonpos_of_mul_nonpos_right hnonpos (Real.exp_pos _)

/-- **Viscous cone invariance**: for `\nu \ge 0` and any classical two-channel solution on
`[0, T_1]` that is jointly `C^3` on `(0, T_1) \times \mathbb{R}` with continuous spatial
derivatives on `[0, T_1] \times \mathbb{R}` and differentiable cone-profile initial data
`a_\pm(0)`, the solution remains inside the viscous cone on `[0, T_1]`, satisfies
`(a_\pm)_x(t, x) \le 0` for `x \ge 0`, and both channels are pointwise Fujita supersolutions on
`(0, T_1)`. -/
theorem cone_invariance_of_isTwoChannelModel {ν T₁ : ℝ} (hν : 0 ≤ ν) (hT₁ : 0 < T₁)
    {aPos aNeg V : ℝ → ℝ → ℝ} (hreg : IsClassicalTwoChannelOn ν T₁ aPos aNeg V)
    (hcd_pos : ContDiffOn ℝ 3 (Function.uncurry aPos) (Ioo 0 T₁ ×ˢ univ))
    (hcd_neg : ContDiffOn ℝ 3 (Function.uncurry aNeg) (Ioo 0 T₁ ×ˢ univ))
    (hcont_x_pos : ContinuousOn (Function.uncurry (spaceDeriv aPos)) (Icc 0 T₁ ×ˢ univ))
    (hcont_x_neg : ContinuousOn (Function.uncurry (spaceDeriv aNeg)) (Icc 0 T₁ ×ˢ univ))
    (hinit_pos : IsConeProfile (aPos 0)) (hinit_neg : IsConeProfile (aNeg 0))
    (hinit_diff_pos : Differentiable ℝ (aPos 0)) (hinit_diff_neg : Differentiable ℝ (aNeg 0)) :
    IsInViscousCone (Icc 0 T₁) aPos aNeg V ∧
      (∀ t ∈ Icc 0 T₁, ∀ x, 0 ≤ x → spaceDeriv aPos t x ≤ 0 ∧ spaceDeriv aNeg t x ≤ 0) ∧
      IsFujitaSupersolution ν (Ioo 0 T₁) aPos ∧ IsFujitaSupersolution ν (Ioo 0 T₁) aNeg := by
  have hpar := even_of_isTwoChannelModel_even_initial hν hT₁ hreg hinit_pos.even hinit_neg.even
  obtain ⟨Lp, hLp⟩ := hreg.int_pos; obtain ⟨Ln, hLn⟩ := hreg.int_neg
  have hLp0 : 0 ≤ Lp :=
    (integral_nonneg fun _ ↦ abs_nonneg _).trans (hLp 0 (left_mem_Icc.mpr hT₁.le)).2
  have hLn0 : 0 ≤ Ln :=
    (integral_nonneg fun _ ↦ abs_nonneg _).trans (hLn 0 (left_mem_Icc.mpr hT₁.le)).2
  have hV_bdd : ∀ ⦃t⦄, t ∈ Ioo 0 T₁ → ∀ x, |V t x| ≤ (Lp + Ln) * (1 + |x|) := fun t ht x ↦ by
    have h1 := abs_vel_le' (vel_eq_integral' hreg ht)
      (hLp t (Ioo_subset_Icc_self ht)).1 (hLn t (Ioo_subset_Icc_self ht)).1 x
    have h2 : |V t x| ≤ Lp + Ln := by
      linarith [(hLp t (Ioo_subset_Icc_self ht)).2, (hLn t (Ioo_subset_Icc_self ht)).2]
    nlinarith [abs_nonneg x]
  have hopen : IsOpen (Ioo 0 T₁ ×ˢ (univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
  have hnonneg := nonneg_of_isTwoChannelModel hν hreg.sol hreg.cont_pos hreg.cont_neg
    hreg.bdd_pos hreg.bdd_neg hV_bdd
    (fun t ht x ↦ ((hcd_pos.contDiffAt (hopen.mem_nhds ⟨ht, mem_univ x⟩)).of_le (m := 2)
      (by norm_num)).comp x (contDiffAt_const.prodMk contDiffAt_id))
    (fun t ht x ↦ ((hcd_neg.contDiffAt (hopen.mem_nhds ⟨ht, mem_univ x⟩)).of_le (m := 2)
      (by norm_num)).comp x (contDiffAt_const.prodMk contDiffAt_id))
    (fun t ht x ↦ hreg.diff_t_pos t ht x) (fun t ht x ↦ hreg.diff_t_neg t ht x)
    hinit_pos.nonneg hinit_neg.nonneg
  have hdpde := deriv_channel_pde isOpen_Ioo hcd_pos hcd_neg hreg.diff_x_vel hreg.sol
  obtain ⟨Mp, hMp⟩ := hreg.bdd_pos; obtain ⟨Mn, hMn⟩ := hreg.bdd_neg
  have hmono_ch : ∀ {aSelf aOther : ℝ → ℝ → ℝ},
      ContinuousOn (Function.uncurry (spaceDeriv aSelf)) (Icc 0 T₁ ×ˢ univ) →
      ContDiffOn ℝ 3 (Function.uncurry aSelf) (Ioo 0 T₁ ×ˢ univ) →
      (∃ M, ∀ t ∈ Ioo 0 T₁, ∀ x, |spaceDeriv aSelf t x| ≤ M) →
      (∃ γ, ∀ t ∈ Ioo 0 T₁, ∀ x, aSelf t x - aOther t x ≤ γ) →
      (∀ t ∈ Ioo 0 T₁, ∀ x,
        timeDeriv (spaceDeriv aSelf) t x + V t x * spaceDeriv (spaceDeriv aSelf) t x =
          ν * spaceDeriv2 (spaceDeriv aSelf) t x +
            (aSelf t x - aOther t x) * spaceDeriv aSelf t x) →
      (∀ t ∈ Ioo 0 T₁, Differentiable ℝ (aSelf t)) →
      (∀ t ∈ Icc 0 T₁, ∀ x, aSelf t (-x) = aSelf t x) →
      IsConeProfile (aSelf 0) → Differentiable ℝ (aSelf 0) →
      ∀ t ∈ Icc 0 T₁, ∀ x, 0 ≤ x → spaceDeriv aSelf t x ≤ 0 :=
    fun {aSelf aOther} hcx hcd ⟨Mx, hMx⟩ ⟨γ, hγ⟩ hdeq hdx hev hinit hinit_d ↦
    halfLine_nonpos_of_parabolic_subsolution hν (β := Lp + Ln) (γ := γ)
      (fun t ht x _ ↦ hV_bdd ht x) (fun t ht x _ ↦ hγ t ht x)
      (hcx.mono (prod_mono Subset.rfl (subset_univ _)))
      ⟨max Mx 0, fun t ht x _ ↦ closed_of_Ioo' hT₁
        (hcx.comp (continuousOn_id.prodMk continuousOn_const) fun s hs ↦ ⟨hs, mem_univ x⟩)
        isClosed_Iic (fun s hs ↦ ((abs_le.mp (hMx s hs x)).2).trans (le_max_left _ _)) ht⟩
      (fun t ht x _ ↦ (contDiffAt_spaceDeriv_of_contDiffOn isOpen_Ioo hcd ht x).comp x
        (contDiffAt_const.prodMk contDiffAt_id))
      (fun t ht x _ ↦ by
        change DifferentiableAt ℝ (Function.uncurry (spaceDeriv aSelf) ∘ fun s ↦ (s, x)) t
        exact ((contDiffAt_spaceDeriv_of_contDiffOn isOpen_Ioo hcd ht x).differentiableAt
          (by norm_num)).comp t (hasFDerivAt_prodMk_left (𝕜 := ℝ) t x).differentiableAt)
      (fun t ht x _ ↦ by linarith [hdeq t ht x])
      (fun x hx ↦ by rw [spaceDeriv_def]; exact hinit.deriv_nonpos_of_nonneg hx (hinit_d x))
      (fun t ht ↦ (closed_of_Ioo' hT₁
        (hcx.comp (continuousOn_id.prodMk continuousOn_const) fun s hs ↦ ⟨hs, mem_univ 0⟩)
        isClosed_singleton (fun s hs ↦ by
          change spaceDeriv aSelf s 0 = 0
          have h0 : HasDerivAt (aSelf s) (deriv (aSelf s) 0) (-0) := by
            simpa only [neg_zero] using (hdx s hs 0).hasDerivAt
          have hcomp : HasDerivAt (fun y ↦ aSelf s (-y)) (deriv (aSelf s) 0 * (-1)) 0 :=
            h0.comp 0 (hasDerivAt_neg (0 : ℝ))
          rw [show (fun y ↦ aSelf s (-y)) = aSelf s from
            funext (hev s (Ioo_subset_Icc_self hs))] at hcomp
          rw [spaceDeriv_def]; linarith [hcomp.deriv]) ht).le)
  have hdx_pos := hmono_ch hcont_x_pos hcd_pos hreg.bdd_x_pos
    ⟨Mp + Mn, fun t ht x ↦ by linarith [(abs_le.mp (hMp t (Ioo_subset_Icc_self ht) x)).2,
      (abs_le.mp (hMn t (Ioo_subset_Icc_self ht) x)).1]⟩
    (fun t ht x ↦ (hdpde t ht x).1) hreg.diff_x_pos (fun t ht x ↦ (hpar t ht x).1)
    hinit_pos hinit_diff_pos
  have hdx_neg := hmono_ch hcont_x_neg hcd_neg hreg.bdd_x_neg
    ⟨Mn + Mp, fun t ht x ↦ by linarith [(abs_le.mp (hMn t (Ioo_subset_Icc_self ht) x)).2,
      (abs_le.mp (hMp t (Ioo_subset_Icc_self ht) x)).1]⟩
    (fun t ht x ↦ (hdpde t ht x).2) hreg.diff_x_neg (fun t ht x ↦ (hpar t ht x).2.1)
    hinit_neg hinit_diff_neg
  have hanti_of : ∀ {a : ℝ → ℝ → ℝ}, ContinuousOn (Function.uncurry a) (Icc 0 T₁ ×ˢ univ) →
      (∀ t ∈ Ioo 0 T₁, Differentiable ℝ (a t)) →
      (∀ t ∈ Ioo 0 T₁, ∀ x, 0 ≤ x → spaceDeriv a t x ≤ 0) →
      ∀ t ∈ Icc 0 T₁, AntitoneOn (a t) (Ici 0) := fun hcont hdiff hdx t ht x hx y hy hxy ↦
    sub_nonpos.mp (closed_of_Ioo' hT₁
      ((hcont.comp (continuousOn_id.prodMk continuousOn_const) fun s hs ↦ ⟨hs, mem_univ y⟩).sub
        (hcont.comp (continuousOn_id.prodMk continuousOn_const) fun s hs ↦ ⟨hs, mem_univ x⟩))
      isClosed_Iic (fun s hs ↦ sub_nonpos.mpr (antitoneOn_of_deriv_nonpos (convex_Ici 0)
        (hdiff s hs).continuous.continuousOn (fun z _ ↦ (hdiff s hs z).differentiableWithinAt)
        (fun z hz ↦ by rw [interior_Ici] at hz; rw [← spaceDeriv_def]; exact hdx s hs z hz.le)
        hx hy hxy)) ht)
  have hV_nonneg : ∀ t ∈ Icc 0 T₁, ∀ x, 0 ≤ x → 0 ≤ V t x := fun t ht x hx ↦
    closed_of_Ioo' hT₁
      (hreg.cont_vel.comp (continuousOn_id.prodMk continuousOn_const) fun s hs ↦ ⟨hs, mem_univ x⟩)
      isClosed_Ici (fun s hs ↦ by
        change 0 ≤ V s x
        rw [vel_eq_integral' hreg hs x, intervalIntegral.integral_of_le hx]
        exact setIntegral_nonneg measurableSet_Ioc fun y _ ↦
          add_nonneg (hnonneg s (Ioo_subset_Icc_self hs) y).1
            (hnonneg s (Ioo_subset_Icc_self hs) y).2) ht
  have hsuper_of : ∀ {a : ℝ → ℝ → ℝ},
      (∀ t ∈ Ioo 0 T₁, ∀ x, timeDeriv a t x + V t x * spaceDeriv a t x =
        a t x ^ 2 + ν * spaceDeriv2 a t x) →
      (∀ t ∈ Ioo 0 T₁, Differentiable ℝ (a t)) → (∀ t ∈ Icc 0 T₁, ∀ x, a t (-x) = a t x) →
      (∀ t ∈ Icc 0 T₁, ∀ x, 0 ≤ x → spaceDeriv a t x ≤ 0) → IsFujitaSupersolution ν (Ioo 0 T₁) a :=
    fun {a} heq hdiff hev hdx ↦ by
    rw [isFujitaSupersolution_iff]; intro t ht x
    have hprod : V t x * spaceDeriv a t x ≤ 0 := by
      by_cases hx : 0 ≤ x
      · exact mul_nonpos_of_nonneg_of_nonpos (hV_nonneg t (Ioo_subset_Icc_self ht) x hx)
          (hdx t (Ioo_subset_Icc_self ht) x hx)
      · have hnx : 0 ≤ -x := by linarith
        have hVx : V t x ≤ 0 := by
          have hodd := (hpar t (Ioo_subset_Icc_self ht) (-x)).2.2; rw [neg_neg] at hodd
          linarith [hV_nonneg t (Ioo_subset_Icc_self ht) (-x) hnx]
        have hax : 0 ≤ spaceDeriv a t x := by
          have h0 : HasDerivAt (a t) (deriv (a t) (-x)) (-x) := ((hdiff t ht) (-x)).hasDerivAt
          have hcomp : HasDerivAt (fun y ↦ a t (-y)) (deriv (a t) (-x) * (-1)) x :=
            h0.comp x (hasDerivAt_neg x)
          rw [show (fun y ↦ a t (-y)) = a t from
            funext (hev t (Ioo_subset_Icc_self ht))] at hcomp
          have hodd : deriv (a t) (-x) = -deriv (a t) x := by linarith [hcomp.deriv]
          have hneg_le := hdx t (Ioo_subset_Icc_self ht) (-x) hnx
          rw [spaceDeriv_def] at hneg_le; rw [spaceDeriv_def]; linarith
        exact mul_nonpos_of_nonpos_of_nonneg hVx hax
    linarith [heq t ht x]
  have hs := (isTwoChannelModel_iff ..).mp hreg.sol
  refine ⟨?_, fun t ht x hx ↦ ⟨hdx_pos t ht x hx, hdx_neg t ht x hx⟩,
    hsuper_of (fun t ht x ↦ (hs.1 t ht x).1) hreg.diff_x_pos (fun t ht x ↦ (hpar t ht x).1) hdx_pos,
    hsuper_of (fun t ht x ↦ (hs.1 t ht x).2.1) hreg.diff_x_neg
      (fun t ht x ↦ (hpar t ht x).2.1) hdx_neg⟩
  rw [isInViscousCone_iff]
  exact ⟨fun t ht ↦
      ⟨(isConeProfile_iff _).mpr ⟨fun x ↦ (hpar t ht x).1, fun x ↦ (hnonneg t ht x).1,
        hanti_of hreg.cont_pos hreg.diff_x_pos
          (fun s hs ↦ hdx_pos s (Ioo_subset_Icc_self hs)) t ht⟩,
       (isConeProfile_iff _).mpr ⟨fun x ↦ (hpar t ht x).2.1, fun x ↦ (hnonneg t ht x).2,
        hanti_of hreg.cont_neg hreg.diff_x_neg
          (fun s hs ↦ hdx_neg s (Ioo_subset_Icc_self hs)) t ht⟩⟩,
    fun t ht x ↦ (hpar t ht x).2.2, hV_nonneg⟩

private lemma scalar_riccati_upper {T₁ : ℝ} {A : ℝ → ℝ}
    (hcont : ContinuousOn A (Icc 0 T₁))
    (hdiff : ∀ s ∈ Ioo 0 T₁, DifferentiableAt ℝ A s)
    (hnn : ∀ s ∈ Icc 0 T₁, 0 ≤ A s)
    (hineq : ∀ s ∈ Ioo 0 T₁, deriv A s ≤ A s ^ 2)
    {t : ℝ} (ht : t ∈ Icc 0 T₁) (htA : t * A 0 < 1) :
    A t ≤ A 0 / (1 - t * A 0) := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simp
  have hden_pos : 0 < 1 - t * A 0 := sub_pos.mpr htA
  let ε0 : ℝ := (1 - t * A 0) / (2 * t)
  have hε0 : 0 < ε0 := div_pos hden_pos (by positivity)
  have hε_bound : ∀ ε : ℝ, 0 < ε → ε ≤ ε0 →
      (A t + ε) * (1 - t * (A 0 + ε)) ≤ A 0 + ε := by
    intro ε hε hε_le
    have hεt : t * (A 0 + ε) < 1 := by
      have h1 : t * ε ≤ (1 - t * A 0) / 2 := by
        calc t * ε ≤ t * ε0 := mul_le_mul_of_nonneg_left hε_le ht_pos.le
          _ = (1 - t * A 0) / 2 := by simp only [ε0]; field_simp
      linarith
    let φ : ℝ → ℝ := fun s ↦ (A s + ε)⁻¹ + s
    have hpos : ∀ s ∈ Icc 0 t, 0 < A s + ε := fun s hs ↦
      add_pos_of_nonneg_of_pos (hnn s ⟨hs.1, hs.2.trans ht.2⟩) hε
    have hφ_cont : ContinuousOn φ (Icc 0 t) :=
      ((hcont.mono (Icc_subset_Icc_right ht.2)).add continuousOn_const).inv₀
        (fun s hs ↦ (hpos s hs).ne') |>.add continuousOn_id
    have hφ_mono : MonotoneOn φ (Icc 0 t) := monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      hφ_cont (fun s hs ↦ by
        rw [interior_Icc] at hs
        have hsd : s ∈ Ioo 0 T₁ := ⟨hs.1, hs.2.trans_le ht.2⟩
        exact (((hdiff s hsd).add_const ε).inv
          (hpos s (Ioo_subset_Icc_self hs)).ne').add differentiableAt_id |>.differentiableWithinAt)
      (fun s hs ↦ by
        rw [interior_Icc] at hs
        have hsd : s ∈ Ioo 0 T₁ := ⟨hs.1, hs.2.trans_le ht.2⟩
        have hp := hpos s (Ioo_subset_Icc_self hs)
        have h1 : HasDerivAt (fun τ ↦ (A τ + ε)⁻¹) (-(deriv A s / (A s + ε) ^ 2)) s :=
          (((hdiff s hsd).hasDerivAt.add_const ε).fun_inv hp.ne').congr_deriv (neg_div _ _)
        have hda : HasDerivAt φ (-(deriv A s / (A s + ε) ^ 2) + 1) s :=
          h1.add (hasDerivAt_id s)
        rw [hda.deriv]
        have hsq : deriv A s ≤ (A s + ε) ^ 2 :=
          (hineq s hsd).trans (by nlinarith [hnn s (Ioo_subset_Icc_self hsd), hε])
        have hdiv : deriv A s / (A s + ε) ^ 2 ≤ 1 := div_le_one_of_le₀ hsq (sq_nonneg _)
        linarith)
    have h0t := hφ_mono (left_mem_Icc.mpr ht_pos.le) (right_mem_Icc.mpr ht_pos.le) ht_pos.le
    simp only [φ, add_zero] at h0t
    have hmul : (A 0 + ε) * (A t + ε) * (A 0 + ε)⁻¹ ≤
        (A 0 + ε) * (A t + ε) * ((A t + ε)⁻¹ + t) :=
      mul_le_mul_of_nonneg_left h0t
        (mul_pos (hpos 0 (left_mem_Icc.mpr ht_pos.le)) (hpos t (right_mem_Icc.mpr ht_pos.le))).le
    have hne0 := (hpos 0 (left_mem_Icc.mpr ht_pos.le)).ne'
    have hnet := (hpos t (right_mem_Icc.mpr ht_pos.le)).ne'
    have hl : (A 0 + ε) * (A t + ε) * (A 0 + ε)⁻¹ = A t + ε := by field_simp
    have hr : (A 0 + ε) * (A t + ε) * ((A t + ε)⁻¹ + t) =
        A 0 + ε + (A t + ε) * (t * (A 0 + ε)) := by field_simp
    linarith
  have hlim : (A t + 0) * (1 - t * (A 0 + 0)) ≤ A 0 + 0 := by
    let seq : ℕ → ℝ := fun n ↦ ε0 / ((n : ℝ) + 1)
    have htend : Tendsto seq atTop (𝓝 0) :=
      (tendsto_const_nhds (x := ε0)).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hLHS : Tendsto (fun n ↦ (A t + seq n) * (1 - t * (A 0 + seq n))) atTop
        (𝓝 ((A t + 0) * (1 - t * (A 0 + 0)))) :=
      ((tendsto_const_nhds.add htend).mul
        (tendsto_const_nhds.sub (tendsto_const_nhds.mul (tendsto_const_nhds.add htend))))
    have hRHS : Tendsto (fun n ↦ A 0 + seq n) atTop (𝓝 (A 0 + 0)) :=
      tendsto_const_nhds.add htend
    exact le_of_tendsto_of_tendsto' hLHS hRHS fun n ↦ by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      exact hε_bound (seq n) (div_pos hε0 (by positivity))
        (div_le_self hε0.le hn1)
  have hlim' : A t * (1 - t * A 0) ≤ A 0 := by simpa only [add_zero] using hlim
  exact (le_div_iff₀ hden_pos).mpr hlim'

/-- **Center Riccati upper bound (`(eq:center-upper)`)**: for a classical two-channel solution
`(a_+, a_-, V)` in the viscous cone on `[0, T_1]` with `\nu \ge 0` that is `C^2` in space at the
origin on `(0, T_1)`, each peak amplitude `A_j(t) := a_j(t, 0) = \sup_x a_j(t, x)` satisfies
`A_j'(t) \le A_j(t)^2` on `(0, T_1)` and consequently `A_j(t) \le A_j(0) / (1 - t A_j(0))` for
every `t \in [0, T_1]` with `t A_j(0) < 1`. -/
theorem center_riccati_upper_bound {ν T₁ : ℝ} (hν : 0 ≤ ν)
    {aPos aNeg V : ℝ → ℝ → ℝ}
    (hreg : IsClassicalTwoChannelOn ν T₁ aPos aNeg V)
    (hcone : IsInViscousCone (Icc 0 T₁) aPos aNeg V)
    (hcd_pos : ∀ t ∈ Ioo 0 T₁, ContDiffAt ℝ 2 (aPos t) 0)
    (hcd_neg : ∀ t ∈ Ioo 0 T₁, ContDiffAt ℝ 2 (aNeg t) 0) :
    (∀ t ∈ Ioo 0 T₁, timeDeriv aPos t 0 ≤ aPos t 0 ^ 2 ∧ timeDeriv aNeg t 0 ≤ aNeg t 0 ^ 2) ∧
    (∀ t ∈ Icc 0 T₁, sSup (range (aPos t)) = aPos t 0 ∧ sSup (range (aNeg t)) = aNeg t 0) ∧
    (∀ t ∈ Icc 0 T₁, t * aPos 0 0 < 1 → aPos t 0 ≤ aPos 0 0 / (1 - t * aPos 0 0)) ∧
    (∀ t ∈ Icc 0 T₁, t * aNeg 0 0 < 1 → aNeg t 0 ≤ aNeg 0 0 / (1 - t * aNeg 0 0)) := by
  have hs := (isTwoChannelModel_iff ..).mp hreg.sol
  have hone_ineq : ∀ {a : ℝ → ℝ → ℝ},
      (∀ t ∈ Ioo 0 T₁, timeDeriv a t 0 + V t 0 * spaceDeriv a t 0 =
        a t 0 ^ 2 + ν * spaceDeriv2 a t 0) →
      (∀ t ∈ Icc 0 T₁, IsConeProfile (a t)) →
      (∀ t ∈ Ioo 0 T₁, ContDiffAt ℝ 2 (a t) 0) →
      ∀ t ∈ Ioo 0 T₁, timeDeriv a t 0 ≤ a t 0 ^ 2 := by
    intro a hpde hprof hcd t ht
    have hV0 : V t 0 = 0 := hs.2 t ht
    have hdx0 : spaceDeriv a t 0 = 0 := by
      rw [spaceDeriv_def]
      exact (hprof t (Ioo_subset_Icc_self ht)).deriv_zero
        ((hcd t ht).differentiableAt (by norm_num))
    have hdxx0 : spaceDeriv2 a t 0 ≤ 0 := by
      rw [spaceDeriv2_def]
      exact (hprof t (Ioo_subset_Icc_self ht)).deriv2_zero_nonpos (hcd t ht)
    have heq := hpde t ht
    rw [hV0, hdx0, mul_zero, add_zero] at heq
    nlinarith
  have hineq_pos : ∀ t ∈ Ioo 0 T₁, timeDeriv aPos t 0 ≤ aPos t 0 ^ 2 :=
    hone_ineq (fun t ht ↦ (hs.1 t ht 0).1)
      (fun t ht ↦ (((isInViscousCone_iff ..).mp hcone).1 t ht).1) hcd_pos
  have hineq_neg : ∀ t ∈ Ioo 0 T₁, timeDeriv aNeg t 0 ≤ aNeg t 0 ^ 2 :=
    hone_ineq (fun t ht ↦ (hs.1 t ht 0).2.1)
      (fun t ht ↦ (((isInViscousCone_iff ..).mp hcone).1 t ht).2) hcd_neg
  have hsup : ∀ t ∈ Icc 0 T₁, sSup (range (aPos t)) = aPos t 0 ∧ sSup (range (aNeg t)) = aNeg t 0 :=
    fun t ht ↦
      ⟨(((isInViscousCone_iff ..).mp hcone).1 t ht).1.sSup_eq_at_zero,
       (((isInViscousCone_iff ..).mp hcone).1 t ht).2.sSup_eq_at_zero⟩
  have hbd_pos : ∀ t ∈ Icc 0 T₁, t * aPos 0 0 < 1 → aPos t 0 ≤ aPos 0 0 / (1 - t * aPos 0 0) :=
    fun t ht htA ↦ scalar_riccati_upper (A := fun s ↦ aPos s 0)
      (hreg.cont_pos.comp (continuousOn_id.prodMk continuousOn_const) fun s hs' ↦ ⟨hs', mem_univ 0⟩)
      (fun s hs' ↦ hreg.diff_t_pos s hs' 0)
      (fun s hs' ↦ (((isInViscousCone_iff ..).mp hcone).1 s hs').1.nonneg 0)
      (fun s hs' ↦ by rw [← timeDeriv_def]; exact hineq_pos s hs') ht htA
  have hbd_neg : ∀ t ∈ Icc 0 T₁, t * aNeg 0 0 < 1 → aNeg t 0 ≤ aNeg 0 0 / (1 - t * aNeg 0 0) :=
    fun t ht htA ↦ scalar_riccati_upper (A := fun s ↦ aNeg s 0)
      (hreg.cont_neg.comp (continuousOn_id.prodMk continuousOn_const) fun s hs' ↦ ⟨hs', mem_univ 0⟩)
      (fun s hs' ↦ hreg.diff_t_neg s hs' 0)
      (fun s hs' ↦ (((isInViscousCone_iff ..).mp hcone).1 s hs').2.nonneg 0)
      (fun s hs' ↦ by rw [← timeDeriv_def]; exact hineq_neg s hs') ht htA
  exact ⟨fun t ht ↦ ⟨hineq_pos t ht, hineq_neg t ht⟩, hsup, hbd_pos, hbd_neg⟩

end ConeInvariance

end Papers.arxiv_2604_09949

end
