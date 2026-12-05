module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ning-An Lai, Cui Ren, Takiko Sasaki,
   Hiroyuki Takamura, "Lifespan estimate for one dimensional wave equation with semilinear terms
   of spatial derivative", arXiv:2605.07310, https://arxiv.org/abs/2605.07310. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_07310.Defs
import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Papers.arxiv_2605_07310.LiZhouLemma
import Papers.arxiv_2605_07310.Representation
import TauCeti.Analysis.Calculus.FDeriv.Prod

/-!
# Blow-Up via Exponential Test Functions and Li–Zhou Differential Inequality (Theorem 2.2)

This module formalizes Section 4 of `arXiv:2605.07310`, establishing finite-time blow-up and sharp
lifespan upper bounds under the integral sign condition of Theorem 2.2 and Remark 2.2
(`LRST_arXiv.tex:337-356, 1320-1448`).

## Main declarations

- `testFunctional`: exponential spatial-derivative functional
  $F(t) = \int_{-(t+R)}^{t+R} \psi(x) u_x(x, t)\,dx$.
- `testFunctional_eq_integral_testPhi`: integration-by-parts identity
  $F(t) = \int_{-(t+R)}^{t+R} \phi(x) u(x, t)\,dx$.
- `testFunctional_odi_identity`: second-order identity
  $F''(t) - F(t) = \int_{-(t+R)}^{t+R} |u_x(x, t)|^p \langle x \rangle^{-a} \phi(x)\,dx$.
- `integral_testPhi_japaneseWeight_le`: weighted exponential integral estimate (Lai–Tu Lemma 3.1)
  $\int_{-(t+R)}^{t+R} \phi(x) \langle x \rangle^\beta\,dx \le C_{\beta, R} e^t (1 + t)^\beta$.
- `testFunctional_holder_bound`, `testFunctional_nonlinear_lower`: Hölder bounds.
- `dampedTestFunctional`, `dampedTestFunctional_odi`: transformation $G(t) = e^{-t} F(t)$ and
  damped differential inequality $G''(t) + 2 G'(t) \ge M_6 |G(t)|^p / (1 + t)^a$.
- `integral_testPsi_deriv_eq_integral_testPhi`, `initial_sign_iff_testPhi`: Remark 2.2
  integration-by-parts equivalence for the initial data (`LRST_arXiv.tex:350-356`).
- `thm2_blowup_subcritical`, `thm2_blowup_critical`, `thm2_blowup`: Theorem 2.2.
- `thm2_lifespan_subcritical`, `thm2_lifespan_critical`: lifespan upper bounds (`T(\varepsilon)`).

## Source correspondence

- `arXiv:2605.07310`, Section 2, Theorem 2.2 & Remark 2.2 (`LRST_arXiv.tex:337-356`):
  `integral_testPsi_deriv_eq_integral_testPhi`, `initial_sign_iff_testPhi`,
  `thm2_blowup_subcritical`, `thm2_blowup_critical`, `thm2_blowup`,
  `thm2_lifespan_subcritical`, `thm2_lifespan_critical`.
- `arXiv:2605.07310`, Section 4 (`\label{F}`, `LRST_arXiv.tex:1320-1448`):
  `testFunctional`, `testFunctional_eq_integral_testPhi`, `testFunctional_odi_identity`,
  `integral_testPhi_japaneseWeight_le`, `testFunctional_holder_bound`,
  `testFunctional_nonlinear_lower`, `dampedTestFunctional`, `dampedTestFunctional_odi`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_07310

open Set Filter Topology MeasureTheory intervalIntegral
open scoped ENNReal

/-! ### Basic continuity and support-truncation helpers -/

private lemma continuous_testPhi : Continuous testPhi := by
  rw [show testPhi = fun x : ℝ ↦ Real.exp x + Real.exp (-x) from funext testPhi_def]
  exact Real.continuous_exp.add (Real.continuous_exp.comp continuous_neg)

private lemma continuous_testPsi : Continuous testPsi := by
  rw [show testPsi = fun x : ℝ ↦ -Real.exp x + Real.exp (-x) from funext testPsi_def]
  exact Real.continuous_exp.neg.add (Real.continuous_exp.comp continuous_neg)

private lemma continuous_japaneseWeight_local (β : ℝ) : Continuous (japaneseWeight β) := by
  rw [show japaneseWeight β = fun x : ℝ ↦ (1 + x ^ 2) ^ (β / 2) from
    funext (japaneseWeight_def β)]
  exact (continuous_const.add (continuous_id.pow 2)).rpow_const fun x ↦
    Or.inl (show (1 : ℝ) + x ^ 2 ≠ 0 by positivity)

private lemma intervalIntegral_extend_symm {L M : ℝ} {φ : ℝ → ℝ}
    (hL : 0 ≤ L) (hLM : L ≤ M) (hφ_cont : Continuous φ)
    (hsupp : ∀ x : ℝ, L ≤ |x| → φ x = 0) :
    ∫ x in (-L)..L, φ x = ∫ x in (-M)..M, φ x := by
  have hint : ∀ a b : ℝ, IntervalIntegrable φ volume a b :=
    fun a b ↦ hφ_cont.intervalIntegrable (μ := volume) a b
  have hleft : ∫ x in (-M)..(-L), φ x = 0 := by
    refine (intervalIntegral.integral_congr fun x hx ↦ ?_).trans intervalIntegral.integral_zero
    rw [uIcc_of_le (by linarith)] at hx
    exact hsupp x (by rw [abs_of_nonpos (by linarith [hx.2])]; linarith [hx.2])
  have hright : ∫ x in L..M, φ x = 0 := by
    refine (intervalIntegral.integral_congr fun x hx ↦ ?_).trans intervalIntegral.integral_zero
    rw [uIcc_of_le hLM] at hx
    exact hsupp x (by rw [abs_of_nonneg (by linarith [hx.1])]; exact hx.1)
  have h1 := intervalIntegral.integral_add_adjacent_intervals (hint (-M) (-L)) (hint (-L) L)
  have h2 := intervalIntegral.integral_add_adjacent_intervals (hint (-M) L) (hint L M)
  linarith

private lemma integral_univ_eq_intervalIntegral_of_abs_gt {R : ℝ} {φ : ℝ → ℝ}
    (hsupp : ∀ x : ℝ, R < |x| → φ x = 0) :
    (∫ x : ℝ, φ x) = ∫ x in (-R - 1)..(R + 1), φ x := by
  symm
  refine intervalIntegral.integral_eq_integral_of_support_subset fun x hx ↦ ?_
  have hx_le : |x| ≤ R := by
    by_contra hgt
    exact hx (hsupp x (not_le.mp hgt))
  rcases abs_le.mp hx_le with ⟨h1, h2⟩
  exact ⟨by linarith, by linarith⟩

/-! ### Remark 2.2: Integration by parts for initial data (`LRST_arXiv.tex:350-356`) -/

/-- **Remark 2.2** (`LRST_arXiv.tex:350-356`): for any $h \in C^1(\mathbb{R})$ vanishing outside
$[-R, R]$ ($R \ge 0$), integration by parts gives
$\int_{\mathbb{R}} (-e^x + e^{-x}) h'(x)\,dx = \int_{\mathbb{R}} (e^x + e^{-x}) h(x)\,dx$. -/
theorem integral_testPsi_deriv_eq_integral_testPhi {R : ℝ} {h : ℝ → ℝ}
    (hR : 0 ≤ R) (hh_c1 : ContDiff ℝ 1 h) (hsupp : ∀ x : ℝ, R < |x| → h x = 0) :
    (∫ x : ℝ, testPsi x * deriv h x) = ∫ x : ℝ, testPhi x * h x := by
  have hh_diff : Differentiable ℝ h := hh_c1.differentiable one_ne_zero
  have hh'_cont : Continuous (deriv h) := hh_c1.continuous_deriv le_rfl
  have hh'_supp : ∀ x : ℝ, R < |x| → deriv h x = 0 := fun x hx ↦ by
    have hev : h =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_abs).mem_nhds hx) hsupp
    rw [hev.deriv_eq, deriv_const]
  have hL : (∫ x : ℝ, testPsi x * deriv h x) =
      ∫ x in (-R - 1)..(R + 1), testPsi x * deriv h x :=
    integral_univ_eq_intervalIntegral_of_abs_gt fun x hx ↦ by
      rw [hh'_supp x hx, mul_zero]
  have hR_int : (∫ x : ℝ, testPhi x * h x) = ∫ x in (-R - 1)..(R + 1), testPhi x * h x :=
    integral_univ_eq_intervalIntegral_of_abs_gt fun x hx ↦ by rw [hsupp x hx, mul_zero]
  rw [hL, hR_int]
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := testPsi) (u' := fun x ↦ -testPhi x) (v := h) (v' := deriv h)
    (a := -R - 1) (b := R + 1)
    (fun x _ ↦ hasDerivAt_testPsi x)
    (fun x _ ↦ (hh_diff x).hasDerivAt)
    (continuous_testPhi.neg.intervalIntegrable (μ := volume) _ _)
    (hh'_cont.intervalIntegrable (μ := volume) _ _)
  have hb1 : h (R + 1) = 0 := hsupp (R + 1) (by rw [abs_of_pos (by linarith)]; linarith)
  have hb2 : h (-R - 1) = 0 := hsupp (-R - 1) (by rw [abs_of_neg (by linarith)]; linarith)
  rw [hibp, hb1, hb2, mul_zero, mul_zero, sub_zero, zero_sub]
  simp only [neg_mul, intervalIntegral.integral_neg, neg_neg]

/-- **Remark 2.2** (`LRST_arXiv.tex:350-356`, initial-condition equivalence): under
`HasCompactInitialData f g R`, the derivative-form initial data hypotheses (`\eqref{initial}`) are
equivalent to the undifferentiated $\phi$-weighted integral hypotheses on $f$ and $g - f$. -/
theorem initial_sign_iff_testPhi {R : ℝ} {f g : ℝ → ℝ} (hdata : HasCompactInitialData f g R) :
    (0 ≤ ∫ x : ℝ, testPsi x * deriv f x) ∧
      (0 < ∫ x : ℝ, testPsi x * (deriv g x - deriv f x)) ↔
    (0 ≤ ∫ x : ℝ, testPhi x * f x) ∧
      (0 < ∫ x : ℝ, testPhi x * (g x - f x)) := by
  have hR0 : 0 ≤ R := le_trans zero_le_one hdata.one_le_R
  have hf_c1 : ContDiff ℝ 1 f := hdata.contDiff_f.of_le (by norm_num)
  have hgf_c1 : ContDiff ℝ 1 (fun x ↦ g x - f x) := hdata.contDiff_g.sub hf_c1
  have h1 := integral_testPsi_deriv_eq_integral_testPhi hR0 hf_c1
    (fun _ hx ↦ hdata.f_eq_zero_of_abs_gt hx)
  have h2 := integral_testPsi_deriv_eq_integral_testPhi hR0 hgf_c1 fun x hx ↦ by
    simp [hdata.g_eq_zero_of_abs_gt hx, hdata.f_eq_zero_of_abs_gt hx]
  have hderiv_sub : (fun x ↦ testPsi x * (deriv g x - deriv f x)) =
      fun x ↦ testPsi x * deriv (fun y ↦ g y - f y) x := by
    ext x
    congr 1
    exact (((hdata.contDiff_g.differentiable one_ne_zero x).hasDerivAt.sub
      (hf_c1.differentiable one_ne_zero x).hasDerivAt).deriv).symm
  rw [h1, hderiv_sub, h2]

/-! ### Weighted test functional $F(t)$ and differential identity -/

/-- Exponential spatial-derivative functional (`LRST_arXiv.tex:1337`):
$F(t) := \int_{-(t+R)}^{t+R} \psi(x) u_x(x, t)\,dx$. -/
noncomputable def testFunctional (R : ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x in (-(t + R))..(t + R), testPsi x * deriv (fun y ↦ u y t) x

lemma testFunctional_def (R : ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) :
    testFunctional R u t = ∫ x in (-(t + R))..(t + R), testPsi x * deriv (fun y ↦ u y t) x := by
  rfl

private lemma classicalSolution_slice_props {p a ε T : ℝ} {f g : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsClassicalSolution p a ε T f g u) (hT : 0 < T) :
    let S : Set (ℝ × ℝ) := univ ×ˢ Ico 0 T
    let D₁ := fderivWithin ℝ (Function.uncurry u) S
    let D₂ := fderivWithin ℝ D₁ S
    ContinuousOn D₁ S ∧ ContinuousOn D₂ S ∧
    (∀ y, ∀ s ∈ Ico 0 T,
      HasDerivAt (fun z ↦ u z s) (D₁ (y, s) (1, 0)) y ∧
      deriv (fun z ↦ u z s) y = D₁ (y, s) (1, 0)) ∧
    (∀ y, D₁ (y, 0) (0, 1) = ε * g y) ∧
    (∀ y, ∀ s ∈ Ico 0 T,
      HasDerivWithinAt (fun r ↦ u y r) (D₁ (y, s) (0, 1)) (Ico 0 T) s ∧
      HasDerivWithinAt (fun r ↦ D₁ (y, r) (0, 1)) (D₂ (y, s) (0, 1) (0, 1)) (Ico 0 T) s ∧
      HasDerivAt (fun z ↦ D₁ (z, s) (1, 0)) (D₂ (y, s) (1, 0) (1, 0)) y) ∧
    (∀ y, ∀ s ∈ Ioo 0 T,
      D₂ (y, s) (0, 1) (0, 1) - D₂ (y, s) (1, 0) (1, 0) =
        |deriv (fun z ↦ u z s) y| ^ p * japaneseWeight (-a) y) := by
  intro S D₁ D₂
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod (uniqueDiffOn_Ico 0 T)
  have hD₁_c1 : ContDiffOn ℝ 1 D₁ S := hu.contDiffOn_u.fderivWithin hS (by norm_num)
  have hU_fd : ∀ q ∈ S, HasFDerivWithinAt (Function.uncurry u) (D₁ q) S q := fun q hq ↦
    (hu.contDiffOn_u.differentiableOn (by norm_num) q hq).hasFDerivWithinAt
  have hD₁_fd : ∀ q ∈ S, HasFDerivWithinAt D₁ (D₂ q) S q := fun q hq ↦
    (hD₁_c1.differentiableOn one_ne_zero q hq).hasFDerivWithinAt
  have hux : ∀ y, ∀ s ∈ Ico 0 T,
      HasDerivAt (fun z ↦ u z s) (D₁ (y, s) (1, 0)) y ∧
      deriv (fun z ↦ u z s) y = D₁ (y, s) (1, 0) := fun y s hs ↦ by
    have hg : HasDerivWithinAt (fun z : ℝ ↦ (z, s)) ((1 : ℝ), (0 : ℝ)) univ y :=
      (TauCeti.hasDerivAt_prodMk_left y s).hasDerivWithinAt
    have hda : HasDerivWithinAt (Function.uncurry u ∘ fun z : ℝ ↦ (z, s))
        (D₁ (y, s) (1, 0)) univ y :=
      (hU_fd (y, s) (Set.mk_mem_prod (mem_univ y) hs)).comp_hasDerivWithinAt y hg
        fun z _ ↦ Set.mk_mem_prod (mem_univ z) hs
    have hda' : HasDerivAt (fun z ↦ u z s) (D₁ (y, s) (1, 0)) y := by
      simpa only [Function.comp_def, Function.uncurry_apply_pair] using
        hasDerivWithinAt_univ.mp hda
    exact ⟨hda', hda'.deriv⟩
  have hut0 : ∀ y, D₁ (y, 0) (0, 1) = ε * g y := fun y ↦ by
    have h1 : HasDerivWithinAt (fun r ↦ u y r) (D₁ (y, 0) (0, 1)) (Ico 0 T) 0 :=
      (hU_fd (y, 0) (Set.mk_mem_prod (mem_univ y) ⟨le_rfl, hT⟩)).comp_hasDerivWithinAt 0
        ((TauCeti.hasDerivAt_prodMk_right y 0).hasDerivWithinAt (s := Ico 0 T))
        fun r hr ↦ Set.mk_mem_prod (mem_univ y) hr
    have huniq := uniqueDiffOn_Ico 0 T 0 ⟨le_rfl, hT⟩
    rw [← h1.derivWithin huniq, ((hu.init_ut y).mono Ico_subset_Ici_self).derivWithin huniq]
  have hslice : ∀ y, ∀ s ∈ Ico 0 T,
      HasDerivWithinAt (fun r ↦ u y r) (D₁ (y, s) (0, 1)) (Ico 0 T) s ∧
      HasDerivWithinAt (fun r ↦ D₁ (y, r) (0, 1)) (D₂ (y, s) (0, 1) (0, 1)) (Ico 0 T) s ∧
      HasDerivAt (fun z ↦ D₁ (z, s) (1, 0)) (D₂ (y, s) (1, 0) (1, 0)) y := fun y s hs ↦ by
    have hut_w : HasDerivWithinAt (fun r ↦ u y r) (D₁ (y, s) (0, 1)) (Ico 0 T) s :=
      (hU_fd (y, s) (Set.mk_mem_prod (mem_univ y) hs)).comp_hasDerivWithinAt s
        ((TauCeti.hasDerivAt_prodMk_right y s).hasDerivWithinAt (s := Ico 0 T))
        fun r hr ↦ Set.mk_mem_prod (mem_univ y) hr
    have hD₁_t : HasDerivWithinAt (fun r ↦ D₁ (y, r)) (D₂ (y, s) (0, 1)) (Ico 0 T) s :=
      (hD₁_fd (y, s) (Set.mk_mem_prod (mem_univ y) hs)).comp_hasDerivWithinAt s
        ((TauCeti.hasDerivAt_prodMk_right y s).hasDerivWithinAt (s := Ico 0 T))
        fun r hr ↦ Set.mk_mem_prod (mem_univ y) hr
    have hutt_w : HasDerivWithinAt (fun r ↦ D₁ (y, r) (0, 1)) (D₂ (y, s) (0, 1) (0, 1))
        (Ico 0 T) s :=
      (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp_hasDerivWithinAt s hD₁_t
    have hD₁_x : HasDerivAt (fun z ↦ D₁ (z, s)) (D₂ (y, s) (1, 0)) y :=
      hasDerivWithinAt_univ.mp
        ((hD₁_fd (y, s) (Set.mk_mem_prod (mem_univ y) hs)).comp_hasDerivWithinAt
          y (TauCeti.hasDerivAt_prodMk_left y s).hasDerivWithinAt
          fun z _ ↦ Set.mk_mem_prod (mem_univ z) hs)
    have huxx_a : HasDerivAt (fun z ↦ D₁ (z, s) (1, 0)) (D₂ (y, s) (1, 0) (1, 0)) y :=
      (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp_hasDerivAt y hD₁_x
    exact ⟨hut_w, hutt_w, huxx_a⟩
  refine ⟨hD₁_c1.continuousOn, hD₁_c1.continuousOn_fderivWithin hS le_rfl, hux, hut0, hslice,
    fun y s hs ↦ ?_⟩
  have hutt_eq : D₂ (y, s) (0, 1) (0, 1) = deriv (fun r ↦ deriv (fun τ ↦ u y τ) r) s := by
    have hev : (fun r ↦ deriv (fun τ ↦ u y τ) r) =ᶠ[𝓝 s] fun r ↦ D₁ (y, r) (0, 1) := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr
      exact (((hslice y r (Ioo_subset_Ico_self hr)).1).hasDerivAt
        (Ico_mem_nhds hr.1 hr.2)).deriv
    rw [hev.deriv_eq, (((hslice y s (Ioo_subset_Ico_self hs)).2.1).hasDerivAt
      (Ico_mem_nhds hs.1 hs.2)).deriv]
  have huxx_eq : D₂ (y, s) (1, 0) (1, 0) = deriv (fun z ↦ deriv (fun w ↦ u w s) z) y := by
    rw [show (fun z ↦ deriv (fun w ↦ u w s) z) = fun z ↦ D₁ (z, s) (1, 0) from
      funext fun z ↦ (hux z s (Ioo_subset_Ico_self hs)).2,
      (hslice y s (Ioo_subset_Ico_self hs)).2.2.deriv]
  rw [hutt_eq, huxx_eq]
  exact hu.pde y s hs

/-- Integration by parts for $F(t)$ (`LRST_arXiv.tex:1331-1338`):
$F(t) = \int_{-(t+R)}^{t+R} \phi(x) u(x, t)\,dx$ for $t \in [0, T)$. -/
theorem testFunctional_eq_integral_testPhi {p a ε R T : ℝ} {f g : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hp : 1 < p) (hdata : HasCompactInitialData f g R)
    (hu : IsClassicalSolution p a ε T f g u) {t : ℝ} (ht : t ∈ Ico 0 T) :
    testFunctional R u t = ∫ x in (-(t + R))..(t + R), testPhi x * u x t := by
  obtain ⟨hD₁_cont, _, hux, _, _, _⟩ := classicalSolution_slice_props hu (lt_of_le_of_lt ht.1 ht.2)
  have hux_cont : Continuous fun x ↦ deriv (fun y ↦ u y t) x := by
    rw [show (fun x ↦ deriv (fun y ↦ u y t) x) =
      fun x ↦ fderivWithin ℝ (Function.uncurry u) (univ ×ˢ Ico 0 T) (x, t) (1, 0) from
      funext fun x ↦ (hux x t ht).2]
    exact continuousOn_univ.mp
      ((hD₁_cont.clm_apply continuousOn_const).comp (continuousOn_id.prodMk continuousOn_const)
        fun x _ ↦ ⟨Set.mem_univ x, ht⟩)
  rw [testFunctional_def]
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := testPsi) (u' := fun x ↦ -testPhi x) (v := fun x ↦ u x t)
    (v' := fun x ↦ deriv (fun y ↦ u y t) x) (a := -(t + R)) (b := t + R)
    (fun x _ ↦ hasDerivAt_testPsi x)
    (fun x _ ↦ (hux x t ht).2 ▸ (hux x t ht).1)
    (continuous_testPhi.neg.intervalIntegrable (μ := volume) _ _)
    (hux_cont.intervalIntegrable (μ := volume) _ _)
  have htR_pos : 0 < t + R := by linarith [ht.1, hdata.one_le_R]
  have hb1 : u (t + R) t = 0 :=
    isClassicalSolution_eq_zero_of_abs_ge hp hdata hu ht (by rw [abs_of_pos htR_pos])
  have hb2 : u (-(t + R)) t = 0 :=
    isClassicalSolution_eq_zero_of_abs_ge hp hdata hu ht (by rw [abs_neg, abs_of_pos htR_pos])
  rw [hibp, hb1, hb2, mul_zero, mul_zero, sub_zero, zero_sub]
  simp only [neg_mul, intervalIntegral.integral_neg, neg_neg]

/-- Full $C^2$ regularity, initial values, and second-order differential identity
for $F(t) = \text{testFunctional } R\ u\ t$ on $[0, T)$: there exist continuous derivatives
$F', F''$ on $[0, T)$ with $F(0) = \varepsilon \int_{\mathbb{R}} \psi f'$,
$F'(0) = \varepsilon \int_{\mathbb{R}} \psi g'$, and
$F''(t) - F(t) = \int_{-(t+R)}^{t+R} |u_x(x, t)|^p \langle x \rangle^{-a} \phi(x)\,dx$ on
$(0, T)$. -/
theorem testFunctional_odi_identity {p a ε R T : ℝ} {f g : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hp : 1 < p) (hT : 0 < T) (hdata : HasCompactInitialData f g R)
    (hu : IsClassicalSolution p a ε T f g u) :
    ∃ F' F'' : ℝ → ℝ,
      ContinuousOn (testFunctional R u) (Ico 0 T) ∧
      ContinuousOn F' (Ico 0 T) ∧
      ContinuousOn F'' (Ico 0 T) ∧
      (∀ t ∈ Ioo 0 T, HasDerivAt (testFunctional R u) (F' t) t) ∧
      (∀ t ∈ Ioo 0 T, HasDerivAt F' (F'' t) t) ∧
      testFunctional R u 0 = ε * ∫ x : ℝ, testPsi x * deriv f x ∧
      F' 0 = ε * ∫ x : ℝ, testPsi x * deriv g x ∧
      (∀ t ∈ Ioo 0 T, F'' t - testFunctional R u t =
        ∫ x in (-(t + R))..(t + R),
          |deriv (fun y ↦ u y t) x| ^ p * japaneseWeight (-a) x * testPhi x) := by
  set S : Set (ℝ × ℝ) := univ ×ˢ Ico 0 T
  set D₁ := fderivWithin ℝ (Function.uncurry u) S
  set D₂ := fderivWithin ℝ D₁ S
  obtain ⟨hD₁_cont, hD₂_cont, hux, hut0, hslice, hpde⟩ := classicalSolution_slice_props hu hT
  set ut : ℝ → ℝ → ℝ := fun x t ↦ D₁ (x, t) (0, 1)
  set utt : ℝ → ℝ → ℝ := fun x t ↦ D₂ (x, t) (0, 1) (0, 1)
  set uxx : ℝ → ℝ → ℝ := fun x t ↦ D₂ (x, t) (1, 0) (1, 0)
  have hut_cont : ContinuousOn (Function.uncurry ut) S := hD₁_cont.clm_apply continuousOn_const
  have hutt_cont : ContinuousOn (Function.uncurry utt) S :=
    (hD₂_cont.clm_apply continuousOn_const).clm_apply continuousOn_const
  have huxx_cont : ContinuousOn (Function.uncurry uxx) S :=
    (hD₂_cont.clm_apply continuousOn_const).clm_apply continuousOn_const
  have hut_zero : ∀ x : ℝ, ∀ t ∈ Ico 0 T, t + R < |x| → ut x t = 0 := fun x t ht hx ↦ by
    have hopen : IsOpen {q : ℝ × ℝ | q.2 + R < |q.1|} :=
      isOpen_lt (continuous_snd.add continuous_const) (continuous_abs.comp continuous_fst)
    have hnhds : {q : ℝ × ℝ | q.2 + R < |q.1|} ∈ 𝓝 (x, t) := hopen.mem_nhds hx
    have hmem : ∀ᶠ r in 𝓝[Ico 0 T] t, r + R < |x| := nhdsWithin_le_nhds
      ((TauCeti.hasDerivAt_prodMk_right x t).continuousAt.preimage_mem_nhds hnhds)
    have hev : (fun r ↦ u x r) =ᶠ[𝓝[Ico 0 T] t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [eventually_mem_nhdsWithin, hmem] with r hr hxr
      exact isClassicalSolution_eq_zero_of_abs_gt hp hdata hu hr hxr
    have hd0 : HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ)) 0 (Ico 0 T) t := hasDerivWithinAt_const t _ 0
    have huniq := uniqueDiffOn_Ico 0 T t ht
    have hd1 := ((hslice x t ht).1).congr_of_eventuallyEq hev.symm
      (isClassicalSolution_eq_zero_of_abs_gt hp hdata hu ht hx).symm
    rw [show ut x t = D₁ (x, t) (0, 1) from rfl, ← hd1.derivWithin huniq, hd0.derivWithin huniq]
  have hut_zero_ge : ∀ x : ℝ, ∀ t ∈ Ico 0 T, t + R ≤ |x| → ut x t = 0 := fun x t ht hx ↦ by
    have hcont_x : Continuous fun y ↦ ut y t :=
      continuousOn_univ.mp (intervalIntegral.continuousOn_slice_left hut_cont ht)
    rcases lt_or_eq_of_le hx with hlt | heq
    · exact hut_zero x t ht hlt
    · set σ : ℝ := if 0 ≤ x then 1 else -1
      have hseq : Tendsto (fun n : ℕ ↦ x + σ * (1 / ((n : ℝ) + 1))) atTop (𝓝 x) := by
        simpa only [mul_zero, add_zero] using (tendsto_const_nhds (x := x)).add
          (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul σ)
      refine tendsto_nhds_unique ((hcont_x.continuousAt.tendsto.comp hseq).congr fun n ↦
        hut_zero _ t ht ?_) tendsto_const_nhds
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      by_cases hx0 : 0 ≤ x
      · simp only [σ, hx0, ite_true, one_mul]
        rw [abs_of_nonneg (by linarith), heq, abs_of_nonneg hx0]; linarith
      · simp only [σ, hx0, ite_false, neg_one_mul]; push Not at hx0
        rw [abs_of_neg (by linarith), heq, abs_of_neg hx0]; linarith
  have hutt_zero_ge : ∀ x : ℝ, ∀ t ∈ Ico 0 T, t + R < |x| → utt x t = 0 := fun x t ht hx ↦ by
    have hopen : IsOpen {q : ℝ × ℝ | q.2 + R < |q.1|} :=
      isOpen_lt (continuous_snd.add continuous_const) (continuous_abs.comp continuous_fst)
    have hnhds : {q : ℝ × ℝ | q.2 + R < |q.1|} ∈ 𝓝 (x, t) := hopen.mem_nhds hx
    have hmem : ∀ᶠ r in 𝓝[Ico 0 T] t, r + R < |x| := nhdsWithin_le_nhds
      ((TauCeti.hasDerivAt_prodMk_right x t).continuousAt.preimage_mem_nhds hnhds)
    have hev : (fun r ↦ ut x r) =ᶠ[𝓝[Ico 0 T] t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [eventually_mem_nhdsWithin, hmem] with r hr hxr
      exact hut_zero x r hr hxr
    have hd0 : HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ)) 0 (Ico 0 T) t := hasDerivWithinAt_const t _ 0
    have huniq := uniqueDiffOn_Ico 0 T t ht
    have hd1 := ((hslice x t ht).2.1).congr_of_eventuallyEq hev.symm (hut_zero x t ht hx).symm
    rw [show utt x t = D₂ (x, t) (0, 1) (0, 1) from rfl,
      ← hd1.derivWithin huniq, hd0.derivWithin huniq]
  set F' : ℝ → ℝ := fun t ↦ ∫ x in (-(t + R + 1))..(t + R + 1), testPhi x * ut x t
  set F'' : ℝ → ℝ := fun t ↦ ∫ x in (-(t + R + 1))..(t + R + 1), testPhi x * utt x t
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hdata.one_le_R
  have hF_trunc : ∀ M : ℝ, ∀ t ∈ Ico 0 T, t + R ≤ M →
      testFunctional R u t = ∫ x in (-M)..M, testPhi x * u x t := fun M t ht hM ↦ by
    rw [testFunctional_eq_integral_testPhi hp hdata hu ht]
    refine intervalIntegral_extend_symm (by linarith [ht.1]) hM
      (continuous_testPhi.mul
        (continuousOn_univ.mp
          (intervalIntegral.continuousOn_slice_left hu.contDiffOn_u.continuousOn ht)))
      fun x hx ↦ ?_
    rw [isClassicalSolution_eq_zero_of_abs_ge hp hdata hu ht hx, mul_zero]
  have hF'_trunc : ∀ M : ℝ, ∀ t ∈ Ico 0 T, t + R ≤ M →
      F' t = ∫ x in (-M)..M, testPhi x * ut x t := fun M t ht hM ↦ by
    have hcont_t : Continuous fun x ↦ testPhi x * ut x t :=
      continuous_testPhi.mul
        (continuousOn_univ.mp (intervalIntegral.continuousOn_slice_left hut_cont ht))
    have h1 := intervalIntegral_extend_symm (L := t + R) (M := t + R + 1) (by linarith [ht.1])
      (by linarith) hcont_t fun x hx ↦ by rw [hut_zero_ge x t ht hx, mul_zero]
    have h2 := intervalIntegral_extend_symm (L := t + R) (M := M) (by linarith [ht.1])
      hM hcont_t fun x hx ↦ by rw [hut_zero_ge x t ht hx, mul_zero]
    dsimp only [F']; linarith
  have hF''_trunc : ∀ M : ℝ, ∀ t ∈ Ico 0 T, t + R + 1 ≤ M →
      F'' t = ∫ x in (-M)..M, testPhi x * utt x t := fun M t ht hM ↦ by
    have hcont_t : Continuous fun x ↦ testPhi x * utt x t :=
      continuous_testPhi.mul
        (continuousOn_univ.mp (intervalIntegral.continuousOn_slice_left hutt_cont ht))
    exact intervalIntegral_extend_symm (L := t + R + 1) (M := M) (by linarith [ht.1])
      hM hcont_t fun x hx ↦ by rw [hutt_zero_ge x t ht (by linarith), mul_zero]
  have hcont_box : ∀ H : ℝ → ℝ → ℝ, ContinuousOn (Function.uncurry H) S →
      ContinuousOn (fun t ↦ ∫ x in (-(t + R + 1))..(t + R + 1), testPhi x * H x t) (Ico 0 T) := by
    intro H hH t₀ ht₀
    obtain ⟨T₁, hT₁_gt, hT₁_lt⟩ := exists_between ht₀.2
    set M : ℝ := T₁ + R + 1
    have hrect : Icc (-M) M ×ˢ Icc 0 T₁ ⊆ S :=
      prod_mono (subset_univ _) fun s hs ↦ ⟨hs.1, hs.2.trans_lt hT₁_lt⟩
    have hK : ContinuousOn (Function.uncurry fun x t ↦ testPhi x * H x t)
        (Icc (-M) M ×ˢ Icc 0 T₁) :=
      ((continuous_testPhi.comp continuous_fst).continuousOn).mul (hH.mono hrect)
    have hr_cont : ContinuousOn (fun t : ℝ ↦ -(t + R + 1)) (Icc 0 T₁) := by fun_prop
    have hs_cont : ContinuousOn (fun t : ℝ ↦ t + R + 1) (Icc 0 T₁) := by fun_prop
    have hmov := intervalIntegral.continuousOn_integral_of_continuousOn hK hr_cont hs_cont
      (fun t ht ↦ ⟨by dsimp [M]; linarith [ht.2], by dsimp [M]; linarith [ht.1, ht.2, hR_pos]⟩)
      (fun t ht ↦ ⟨by dsimp [M]; linarith [ht.1, ht.2, hR_pos], by dsimp [M]; linarith [ht.2]⟩)
    refine (hmov t₀ ⟨ht₀.1, hT₁_gt.le⟩).mono_of_mem_nhdsWithin ?_
    exact Filter.mem_of_superset (inter_mem_nhdsWithin (Ico 0 T) (Iic_mem_nhds hT₁_gt))
      fun t ht ↦ ⟨ht.1.1, ht.2⟩
  have hF_cont : ContinuousOn (testFunctional R u) (Ico 0 T) :=
    (hcont_box u hu.contDiffOn_u.continuousOn).congr fun t ht ↦
      hF_trunc (t + R + 1) t ht (by linarith)
  have hF'_cont : ContinuousOn F' (Ico 0 T) := hcont_box ut hut_cont
  have hF''_cont : ContinuousOn F'' (Ico 0 T) := hcont_box utt hutt_cont
  have hF_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt (testFunctional R u) (F' t) t := fun t₀ ht₀ ↦ by
    set δ : ℝ := min t₀ (T - t₀) / 2
    have hδ_pos : 0 < δ := by dsimp [δ]; positivity [ht₀.1, sub_pos.mpr ht₀.2]
    have hδ_sub : Icc (t₀ - δ) (t₀ + δ) ⊆ Ioo 0 T := fun r hr ↦ by
      have h1 : δ ≤ t₀ / 2 := div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two
      have h2 : δ ≤ (T - t₀) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
      exact ⟨by linarith [hr.1, ht₀.1], by linarith [hr.2, ht₀.2]⟩
    set M : ℝ := t₀ + δ + R + 1
    have hrect : Icc (-M) M ×ˢ Icc (t₀ - δ) (t₀ + δ) ⊆ S :=
      prod_mono (subset_univ _) (hδ_sub.trans Ioo_subset_Ico_self)
    have hleib := intervalIntegral.hasDerivAt_integral_of_continuousOn
      (F := fun x t ↦ testPhi x * u x t) (Ft := fun x t ↦ testPhi x * ut x t)
      (r := fun _ ↦ -M) (s := fun _ ↦ M) (A := -M) (B := M) (δ := δ) (t₀ := t₀) hδ_pos
      (((continuous_testPhi.comp continuous_fst).continuousOn).mul
        (hu.contDiffOn_u.continuousOn.mono hrect))
      (((continuous_testPhi.comp continuous_fst).continuousOn).mul (hut_cont.mono hrect))
      (fun x _ t ht ↦ (((hslice x t (Ioo_subset_Ico_self (hδ_sub ht))).1).hasDerivAt
        (Ico_mem_nhds (hδ_sub ht).1 (hδ_sub ht).2)).const_mul (testPhi x))
      (Filter.Eventually.of_forall fun _ ↦ ⟨le_rfl, by dsimp [M]; linarith [ht₀.1, hR_pos]⟩)
      (Filter.Eventually.of_forall fun _ ↦ ⟨by dsimp [M]; linarith [ht₀.1, hR_pos], le_rfl⟩)
      (hasDerivAt_const t₀ (-M)) (hasDerivAt_const t₀ M)
    have hev : testFunctional R u =ᶠ[𝓝 t₀] fun t ↦ ∫ x in (-M)..M, testPhi x * u x t := by
      filter_upwards [Ioo_mem_nhds (sub_lt_self t₀ hδ_pos) (lt_add_of_pos_right t₀ hδ_pos)]
        with t ht
      exact hF_trunc M t (Ioo_subset_Ico_self (hδ_sub ⟨ht.1.le, ht.2.le⟩))
        (by dsimp [M]; linarith [ht.2])
    refine (hleib.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [mul_zero, mul_zero, sub_self, zero_add,
      ← hF'_trunc M t₀ (Ioo_subset_Ico_self ht₀) (by dsimp [M]; linarith)]
  have hF'_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt F' (F'' t) t := fun t₀ ht₀ ↦ by
    set δ : ℝ := min t₀ (T - t₀) / 2
    have hδ_pos : 0 < δ := by dsimp [δ]; positivity [ht₀.1, sub_pos.mpr ht₀.2]
    have hδ_sub : Icc (t₀ - δ) (t₀ + δ) ⊆ Ioo 0 T := fun r hr ↦ by
      have h1 : δ ≤ t₀ / 2 := div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two
      have h2 : δ ≤ (T - t₀) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
      exact ⟨by linarith [hr.1, ht₀.1], by linarith [hr.2, ht₀.2]⟩
    set M : ℝ := t₀ + δ + R + 1
    have hrect : Icc (-M) M ×ˢ Icc (t₀ - δ) (t₀ + δ) ⊆ S :=
      prod_mono (subset_univ _) (hδ_sub.trans Ioo_subset_Ico_self)
    have hleib := intervalIntegral.hasDerivAt_integral_of_continuousOn
      (F := fun x t ↦ testPhi x * ut x t) (Ft := fun x t ↦ testPhi x * utt x t)
      (r := fun _ ↦ -M) (s := fun _ ↦ M) (A := -M) (B := M) (δ := δ) (t₀ := t₀) hδ_pos
      (((continuous_testPhi.comp continuous_fst).continuousOn).mul (hut_cont.mono hrect))
      (((continuous_testPhi.comp continuous_fst).continuousOn).mul (hutt_cont.mono hrect))
      (fun x _ t ht ↦ (((hslice x t (Ioo_subset_Ico_self (hδ_sub ht))).2.1).hasDerivAt
        (Ico_mem_nhds (hδ_sub ht).1 (hδ_sub ht).2)).const_mul (testPhi x))
      (Filter.Eventually.of_forall fun _ ↦ ⟨le_rfl, by dsimp [M]; linarith [ht₀.1, hR_pos]⟩)
      (Filter.Eventually.of_forall fun _ ↦ ⟨by dsimp [M]; linarith [ht₀.1, hR_pos], le_rfl⟩)
      (hasDerivAt_const t₀ (-M)) (hasDerivAt_const t₀ M)
    have hev : F' =ᶠ[𝓝 t₀] fun t ↦ ∫ x in (-M)..M, testPhi x * ut x t := by
      filter_upwards [Ioo_mem_nhds (sub_lt_self t₀ hδ_pos) (lt_add_of_pos_right t₀ hδ_pos)]
        with t ht
      exact hF'_trunc M t (Ioo_subset_Ico_self (hδ_sub ⟨ht.1.le, ht.2.le⟩))
        (by dsimp [M]; linarith [ht.2])
    refine (hleib.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [mul_zero, mul_zero, sub_self, zero_add,
      ← hF''_trunc M t₀ (Ioo_subset_Ico_self ht₀) (by dsimp [M]; linarith)]
  have hF0 : testFunctional R u 0 = ε * ∫ x : ℝ, testPsi x * deriv f x := by
    rw [testFunctional_def]
    have hux0 : ∀ x : ℝ, deriv (fun y ↦ u y 0) x = ε * deriv f x := fun x ↦ by
      rw [show (fun y ↦ u y 0) = fun y ↦ ε * f y from funext hu.init_u]
      exact (((hdata.contDiff_f.of_le (by norm_num)).differentiable one_ne_zero x).hasDerivAt
        |>.const_mul ε).deriv
    simp only [zero_add, hux0]
    have hmul : (fun x ↦ testPsi x * (ε * deriv f x)) = fun x ↦ ε * (testPsi x * deriv f x) := by
      ext x; ring
    have hf_int : (∫ x in (-(R + 1))..(R + 1), testPsi x * deriv f x) =
        ∫ x : ℝ, testPsi x * deriv f x := by
      rw [show -(R + 1) = -R - 1 by ring]
      exact (integral_univ_eq_intervalIntegral_of_abs_gt fun x hx ↦ by
        rw [hdata.deriv_f_eq_zero_of_abs_gt hx, mul_zero]).symm
    rw [hmul, intervalIntegral.integral_const_mul, ← hf_int]
    congr 1
    have hf'_zero_ge : ∀ x : ℝ, R ≤ |x| → deriv f x = 0 := fun x hx ↦ by
      have hcont : Continuous (deriv f) := hdata.contDiff_f.continuous_deriv (by norm_num)
      rcases lt_or_eq_of_le hx with hlt | heq
      · exact hdata.deriv_f_eq_zero_of_abs_gt hlt
      · set σ : ℝ := if 0 ≤ x then 1 else -1
        have hseq : Tendsto (fun n : ℕ ↦ x + σ * (1 / ((n : ℝ) + 1))) atTop (𝓝 x) := by
          simpa only [mul_zero, add_zero] using (tendsto_const_nhds (x := x)).add
            (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul σ)
        refine tendsto_nhds_unique ((hcont.continuousAt.tendsto.comp hseq).congr fun n ↦
          hdata.deriv_f_eq_zero_of_abs_gt ?_) tendsto_const_nhds
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        by_cases hx0 : 0 ≤ x
        · simp only [σ, hx0, ite_true, one_mul]
          rw [abs_of_nonneg (by linarith), heq, abs_of_nonneg hx0]; linarith
        · simp only [σ, hx0, ite_false, neg_one_mul]; push Not at hx0
          rw [abs_of_neg (by linarith), heq, abs_of_neg hx0]; linarith
    exact intervalIntegral_extend_symm hR_pos.le (by linarith)
      (continuous_testPsi.mul (hdata.contDiff_f.continuous_deriv (by norm_num)))
      fun x hx ↦ by rw [hf'_zero_ge x hx, mul_zero]
  have hF'0 : F' 0 = ε * ∫ x : ℝ, testPsi x * deriv g x := by
    dsimp only [F', ut, D₁, S]
    simp only [zero_add, hut0]
    have hmul : (fun x ↦ testPhi x * (ε * g x)) = fun x ↦ ε * (testPhi x * g x) := by
      ext x; ring
    have hg_int : (∫ x in (-(R + 1))..(R + 1), testPhi x * g x) =
        ∫ x : ℝ, testPhi x * g x := by
      rw [show -(R + 1) = -R - 1 by ring]
      exact (integral_univ_eq_intervalIntegral_of_abs_gt fun x hx ↦ by
        rw [hdata.g_eq_zero_of_abs_gt hx, mul_zero]).symm
    rw [hmul, intervalIntegral.integral_const_mul,
      integral_testPsi_deriv_eq_integral_testPhi hR_pos.le hdata.contDiff_g
        (fun _ hx ↦ hdata.g_eq_zero_of_abs_gt hx), hg_int]
  refine ⟨F', F'', hF_cont, hF'_cont, hF''_cont, hF_deriv, hF'_deriv, hF0, hF'0, fun t ht ↦ ?_⟩
  set L : ℝ := t + R + 1
  have ht_ico : t ∈ Ico 0 T := Ioo_subset_Ico_self ht
  have hux_cont : Continuous fun x ↦ D₁ (x, t) (1, 0) :=
    continuousOn_univ.mp
      ((hD₁_cont.clm_apply continuousOn_const).comp (continuousOn_id.prodMk continuousOn_const)
        fun x _ ↦ ⟨Set.mem_univ x, ht_ico⟩)
  have huxx_slice_cont : Continuous fun x ↦ uxx x t :=
    continuousOn_univ.mp (intervalIntegral.continuousOn_slice_left huxx_cont ht_ico)
  have hutt_slice_cont : Continuous fun x ↦ utt x t :=
    continuousOn_univ.mp (intervalIntegral.continuousOn_slice_left hutt_cont ht_ico)
  have hibp_xx : ∫ x in (-L)..L, testPhi x * uxx x t = testFunctional R u t := by
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := testPhi) (u' := fun x ↦ -testPsi x) (v := fun x ↦ D₁ (x, t) (1, 0))
      (v' := fun x ↦ uxx x t) (a := -L) (b := L)
      (fun x _ ↦ hasDerivAt_testPhi x)
      (fun x _ ↦ (hslice x t ht_ico).2.2)
      (continuous_testPsi.neg.intervalIntegrable (μ := volume) _ _)
      (huxx_slice_cont.intervalIntegrable (μ := volume) _ _)
    have hb1 : D₁ (L, t) (1, 0) = 0 := by
      rw [← (hux L t ht_ico).2]
      exact isClassicalSolution_deriv_x_eq_zero_of_abs_ge hp hdata hu ht_ico
        (by rw [abs_of_pos (by dsimp [L]; linarith [ht.1])]; dsimp [L]; linarith)
    have hb2 : D₁ (-L, t) (1, 0) = 0 := by
      rw [← (hux (-L) t ht_ico).2]
      exact isClassicalSolution_deriv_x_eq_zero_of_abs_ge hp hdata hu ht_ico
        (by rw [abs_neg, abs_of_pos (by dsimp [L]; linarith [ht.1])]; dsimp [L]; linarith)
    rw [hibp, hb1, hb2, mul_zero, mul_zero, sub_zero, zero_sub]
    simp only [neg_mul, intervalIntegral.integral_neg, neg_neg]
    have hcongr : (fun x ↦ testPsi x * D₁ (x, t) (1, 0)) =
        fun x ↦ testPsi x * deriv (fun y ↦ u y t) x := by
      ext x; rw [(hux x t ht_ico).2]
    rw [hcongr, testFunctional_def]
    exact (intervalIntegral_extend_symm (by linarith [ht.1]) (by dsimp [L]; linarith)
      (continuous_testPsi.mul
        (by rw [← funext fun x ↦ (hux x t ht_ico).2] at hux_cont; exact hux_cont))
      fun x hx ↦ by
        simp only [Pi.mul_apply]
        rw [isClassicalSolution_deriv_x_eq_zero_of_abs_ge hp hdata hu ht_ico hx, mul_zero]).symm
  have hdiff_int : F'' t - testFunctional R u t =
      ∫ x in (-L)..L, testPhi x * (utt x t - uxx x t) := by
    rw [← hibp_xx]
    dsimp only [F'', L]
    have hsub := intervalIntegral.integral_sub
      ((continuous_testPhi.mul hutt_slice_cont).intervalIntegrable
        (μ := volume) (-(t + R + 1)) (t + R + 1))
      ((continuous_testPhi.mul huxx_slice_cont).intervalIntegrable
        (μ := volume) (-(t + R + 1)) (t + R + 1))
    simp only [Pi.mul_apply] at hsub
    rw [← hsub]
    exact intervalIntegral.integral_congr fun x _ ↦ (mul_sub (testPhi x) (utt x t) (uxx x t)).symm
  rw [hdiff_int]
  have hpde_int : (fun x ↦ testPhi x * (utt x t - uxx x t)) =
      fun x ↦ |deriv (fun y ↦ u y t) x| ^ p * japaneseWeight (-a) x * testPhi x := by
    ext x
    rw [hpde x t ht, mul_comm]
  rw [hpde_int]
  have hux_slice_cont : Continuous fun x ↦ deriv (fun y ↦ u y t) x := by
    rw [show (fun x ↦ deriv (fun y ↦ u y t) x) = fun x ↦ D₁ (x, t) (1, 0) from
      funext fun x ↦ (hux x t ht_ico).2]
    exact hux_cont
  have hrhs_cont : Continuous fun x ↦
      |deriv (fun y ↦ u y t) x| ^ p * japaneseWeight (-a) x * testPhi x :=
    ((hux_slice_cont.abs.rpow_const fun _ ↦ Or.inr (by linarith)).mul
      (continuous_japaneseWeight_local (-a))).mul continuous_testPhi
  exact (intervalIntegral_extend_symm (by linarith [ht.1]) (by dsimp [L]; linarith) hrhs_cont
    fun x hx ↦ by
      rw [isClassicalSolution_deriv_x_eq_zero_of_abs_ge hp hdata hu ht_ico hx, abs_zero,
        Real.zero_rpow (by linarith), zero_mul, zero_mul]).symm

/-! ### Weighted integral estimate (Lai–Tu Lemma 3.1) and Hölder bound -/

/-- Explicit positive constant bounding $\int_{-(t+R)}^{t+R} \phi(x) \langle x \rangle^\beta\,dx
\le C_{\beta, R} e^t (1 + t)^\beta$ for all $\beta \in \mathbb{R}$, $R \ge 1$, and $t \ge 0$. -/
noncomputable def weightIntegralConst (β R : ℝ) : ℝ :=
  4 * max (2 ^ (-β / 2)) 1 *
    if 0 ≤ β then (1 + R) ^ β * Real.exp R
    else 4 ^ (-β) * (Nat.ceil (-β)).factorial + (2 : ℝ) ^ (-β) * Real.exp R

lemma weightIntegralConst_pos {β R : ℝ} (hR : 1 ≤ R) : 0 < weightIntegralConst β R := by
  dsimp [weightIntegralConst]
  have hmax : (0 : ℝ) < max ((2 : ℝ) ^ (-β / 2)) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine mul_pos (mul_pos (by norm_num) hmax) ?_
  split_ifs with hβ
  · exact mul_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.exp_pos R)
  · have h1 : 0 < (4 : ℝ) ^ (-β) * (Nat.ceil (-β)).factorial :=
      mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
        (Nat.cast_pos.mpr (Nat.factorial_pos _))
    have h2 : 0 < (2 : ℝ) ^ (-β) * Real.exp R :=
      mul_pos (Real.rpow_pos_of_pos two_pos _) (Real.exp_pos R)
    linarith

/-- Weighted exponential integral estimate (Lai–Tu Lemma 3.1, `LRST_arXiv.tex:1350-1369`):
for all $\beta \in \mathbb{R}$, $R \ge 1$, and $t \ge 0$,
$$\int_{-(t+R)}^{t+R} \phi(x) \langle x \rangle^\beta\,dx
  \le C_{\beta, R} e^t (1 + t)^\beta.$$ -/
theorem integral_testPhi_japaneseWeight_le {β R t : ℝ} (hR : 1 ≤ R) (ht : 0 ≤ t) :
    ∫ x in (-(t + R))..(t + R), testPhi x * japaneseWeight β x ≤
      weightIntegralConst β R * Real.exp t * (1 + t) ^ β := by
  set L : ℝ := t + R
  have hL : 0 ≤ L := by dsimp [L]; linarith
  have hint_fn : ∀ a b : ℝ,
      IntervalIntegrable (fun x ↦ testPhi x * japaneseWeight β x) volume a b :=
    fun a b ↦ (continuous_testPhi.mul (continuous_japaneseWeight_local β)).intervalIntegrable
      (μ := volume) a b
  have heven : ∫ x in (-L)..L, testPhi x * japaneseWeight β x =
      2 * ∫ x in (0 : ℝ)..L, testPhi x * japaneseWeight β x := by
    have hadj := (intervalIntegral.integral_add_adjacent_intervals
      (hint_fn (-L) 0) (hint_fn 0 L)).symm
    have hneg : ∫ x in (-L)..(0 : ℝ), testPhi x * japaneseWeight β x =
        ∫ x in (0 : ℝ)..L, testPhi x * japaneseWeight β x := by
      have hc := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := L)
        (fun x ↦ testPhi x * japaneseWeight β x)
      simp only [neg_zero] at hc
      rw [← hc]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      simp [testPhi_def, japaneseWeight_neg_arg, add_comm]
    linarith
  rw [heven]
  set K₀ : ℝ := max (2 ^ (-β / 2)) 1
  have hK₀_pos : 0 < K₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hpt : ∀ x ∈ Icc (0 : ℝ) L,
      testPhi x * japaneseWeight β x ≤ 2 * K₀ * (Real.exp x * (1 + x) ^ β) := fun x hx ↦ by
    have hφ : testPhi x ≤ 2 * Real.exp x := by
      rw [testPhi_def]
      have hexp : Real.exp (-x) ≤ Real.exp x := Real.exp_le_exp.mpr (by linarith [hx.1])
      linarith
    have hjw : japaneseWeight β x ≤ K₀ * (1 + x) ^ β := by
      simpa only [K₀, abs_of_nonneg hx.1] using japaneseWeight_le_one_add_abs_pow β x
    calc testPhi x * japaneseWeight β x
        ≤ (2 * Real.exp x) * (K₀ * (1 + x) ^ β) :=
          mul_le_mul hφ hjw (japaneseWeight_nonneg β x) (by positivity)
      _ = 2 * K₀ * (Real.exp x * (1 + x) ^ β) := by ring
  have hcont_rhs : ContinuousOn (fun x ↦ Real.exp x * (1 + x) ^ β) (Icc 0 L) :=
    Real.continuous_exp.continuousOn.mul
      ((continuousOn_const.add continuousOn_id).rpow_const fun x hx ↦
        Or.inl (show (1 : ℝ) + x ≠ 0 by linarith [hx.1]))
  have hmono1 : ∫ x in (0 : ℝ)..L, testPhi x * japaneseWeight β x ≤
      2 * K₀ * ∫ x in (0 : ℝ)..L, Real.exp x * (1 + x) ^ β := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hL (hint_fn 0 L)
      ((hcont_rhs.mono (by rw [uIcc_of_le hL])).intervalIntegrable.const_mul _) hpt
  have hexp_int : ∀ a b : ℝ, a ≤ b → ∫ x in a..b, Real.exp x ≤ Real.exp b := fun a b hab ↦ by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab Real.continuous_exp.continuousOn
      (fun x _ ↦ Real.hasDerivAt_exp x) (Real.continuous_exp.intervalIntegrable (μ := volume) a b)]
    linarith [Real.exp_pos a]
  by_cases hβ : 0 ≤ β
  · have hbound_x : ∀ x ∈ Icc (0 : ℝ) L,
        Real.exp x * (1 + x) ^ β ≤ (1 + R) ^ β * (1 + t) ^ β * Real.exp x := fun x hx ↦ by
      have h1x : 1 + x ≤ (1 + R) * (1 + t) := by dsimp [L] at hx; nlinarith [hx.2]
      have hrp : (1 + x) ^ β ≤ ((1 + R) * (1 + t)) ^ β :=
        Real.rpow_le_rpow (by linarith [hx.1]) h1x hβ
      rw [Real.mul_rpow (by linarith) (by linarith)] at hrp
      calc Real.exp x * (1 + x) ^ β
          ≤ Real.exp x * ((1 + R) ^ β * (1 + t) ^ β) :=
            mul_le_mul_of_nonneg_left hrp (Real.exp_pos x).le
        _ = (1 + R) ^ β * (1 + t) ^ β * Real.exp x := by ring
    have hmono2 : ∫ x in (0 : ℝ)..L, Real.exp x * (1 + x) ^ β ≤
        (1 + R) ^ β * Real.exp R * Real.exp t * (1 + t) ^ β := by
      have hm := intervalIntegral.integral_mono_on hL
        ((hcont_rhs.mono (by rw [uIcc_of_le hL])).intervalIntegrable)
        ((Real.continuous_exp.intervalIntegrable (μ := volume) 0 L).const_mul _) hbound_x
      rw [intervalIntegral.integral_const_mul] at hm
      have hexpL : Real.exp L = Real.exp t * Real.exp R := by dsimp [L]; rw [Real.exp_add]
      have h2 := mul_le_mul_of_nonneg_left (hexp_int 0 L hL)
        (mul_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ 1 + R) β)
          (Real.rpow_nonneg (by linarith : 0 ≤ 1 + t) β))
      rw [hexpL] at h2
      linarith [show (1 + R) ^ β * (1 + t) ^ β * (Real.exp t * Real.exp R) =
        (1 + R) ^ β * Real.exp R * Real.exp t * (1 + t) ^ β by ring]
    have hc_eq : weightIntegralConst β R = 4 * K₀ * ((1 + R) ^ β * Real.exp R) := by
      dsimp [weightIntegralConst, K₀]; simp [hβ]
    rw [hc_eq]
    nlinarith [hK₀_pos]
  · push Not at hβ
    have h1 : 0 < -β := by linarith
    have ht2_nn : 0 ≤ t / 2 := div_nonneg ht zero_le_two
    have hsub1 : uIcc (0 : ℝ) (t / 2) ⊆ Icc 0 L := by
      rw [uIcc_of_le ht2_nn]; exact Icc_subset_Icc_right (by dsimp [L]; linarith)
    have hsub2 : uIcc (t / 2) L ⊆ Icc 0 L := by
      rw [uIcc_of_le (by dsimp [L]; linarith)]; exact Icc_subset_Icc_left ht2_nn
    have hint_0_t2 : IntervalIntegrable (fun x ↦ Real.exp x * (1 + x) ^ β) volume 0 (t / 2) :=
      (hcont_rhs.mono hsub1).intervalIntegrable (μ := volume)
    have hint_t2_L : IntervalIntegrable (fun x ↦ Real.exp x * (1 + x) ^ β) volume (t / 2) L :=
      (hcont_rhs.mono hsub2).intervalIntegrable (μ := volume)
    have hadj := (intervalIntegral.integral_add_adjacent_intervals hint_0_t2 hint_t2_L).symm
    have hpart1 : ∫ x in (0 : ℝ)..(t / 2), Real.exp x * (1 + x) ^ β ≤
        (4 : ℝ) ^ (-β) * (Nat.ceil (-β)).factorial * Real.exp t * (1 + t) ^ β := by
      have hm1 : ∫ x in (0 : ℝ)..(t / 2), Real.exp x * (1 + x) ^ β ≤
          ∫ x in (0 : ℝ)..(t / 2), Real.exp x := by
        refine intervalIntegral.integral_mono_on ht2_nn hint_0_t2
          (Real.continuous_exp.intervalIntegrable (μ := volume) 0 (t / 2)) fun x hx ↦ ?_
        have hrp : (1 + x) ^ β ≤ 1 := by
          simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one (by linarith [hx.1] : 1 ≤ 1 + x) hβ.le
        exact mul_le_of_le_one_right (Real.exp_pos x).le hrp
      set k : ℕ := Nat.ceil (-β)
      have hk_ge : -β ≤ (k : ℝ) := Nat.le_ceil (-β)
      have hexp_half : Real.exp (t / 2) ≤
          (4 : ℝ) ^ (-β) * (k.factorial : ℝ) * Real.exp t * (1 + t) ^ β := by
        have hfac1 : (1 : ℝ) ≤ k.factorial := Nat.one_le_cast.mpr (Nat.factorial_pos k)
        have hfac_pos : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
        have h4pos : (0 : ℝ) < (4 : ℝ) ^ (-β) := Real.rpow_pos_of_pos (by norm_num) _
        have h1t_pos : 0 < 1 + t := by linarith
        have hrpow_inv : (1 + t) ^ (-β) * (1 + t) ^ β = 1 := by
          rw [← Real.rpow_add h1t_pos, neg_add_cancel, Real.rpow_zero]
        have hbd_neg : (1 + t) ^ (-β) ≤ (4 : ℝ) ^ (-β) * (k.factorial : ℝ) * Real.exp (t / 2) := by
          by_cases ht2 : t ≤ 2
          · have h1t_le : 1 + t ≤ 4 := by linarith
            have hrp : (1 + t) ^ (-β) ≤ (4 : ℝ) ^ (-β) :=
              Real.rpow_le_rpow h1t_pos.le h1t_le h1.le
            have hexp1 : (1 : ℝ) ≤ Real.exp (t / 2) := Real.one_le_exp ht2_nn
            have h1 : (4 : ℝ) ^ (-β) ≤ (4 : ℝ) ^ (-β) * (k.factorial : ℝ) :=
              le_mul_of_one_le_right h4pos.le hfac1
            have h2 : (4 : ℝ) ^ (-β) * (k.factorial : ℝ) ≤
                (4 : ℝ) ^ (-β) * (k.factorial : ℝ) * Real.exp (t / 2) :=
              le_mul_of_one_le_right (mul_nonneg h4pos.le hfac_pos.le) hexp1
            linarith
          · push Not at ht2
            have h1t_le : 1 + t ≤ 4 * (t / 2) := by linarith
            have hrp : (1 + t) ^ (-β) ≤ (4 * (t / 2)) ^ (-β) :=
              Real.rpow_le_rpow h1t_pos.le h1t_le h1.le
            rw [Real.mul_rpow (by norm_num) ht2_nn] at hrp
            have ht2_gt1 : 1 ≤ t / 2 := by linarith
            have hpow_le : (t / 2) ^ (-β) ≤ (t / 2) ^ k := by
              rw [← Real.rpow_natCast]
              exact Real.rpow_le_rpow_of_exponent_le ht2_gt1 hk_ge
            have hpow_exp : (t / 2) ^ k ≤ (k.factorial : ℝ) * Real.exp (t / 2) := by
              have h := (div_le_iff₀ hfac_pos).mp (Real.pow_div_factorial_le_exp (t / 2) ht2_nn k)
              linarith [show Real.exp (t / 2) * (k.factorial : ℝ) =
                (k.factorial : ℝ) * Real.exp (t / 2) by ring]
            calc (1 + t) ^ (-β)
                ≤ (4 : ℝ) ^ (-β) * (t / 2) ^ (-β) := hrp
              _ ≤ (4 : ℝ) ^ (-β) * ((k.factorial : ℝ) * Real.exp (t / 2)) :=
                  mul_le_mul_of_nonneg_left (hpow_le.trans hpow_exp) h4pos.le
              _ = (4 : ℝ) ^ (-β) * (k.factorial : ℝ) * Real.exp (t / 2) := by ring
        have hexp_split : Real.exp t = Real.exp (t / 2) * Real.exp (t / 2) := by
          rw [← Real.exp_add]; congr 1; ring
        have hmul := mul_le_mul_of_nonneg_right hbd_neg
          (mul_nonneg (Real.exp_pos (t / 2)).le (Real.rpow_nonneg h1t_pos.le β))
        have h1_eq : (1 + t) ^ (-β) * (Real.exp (t / 2) * (1 + t) ^ β) = Real.exp (t / 2) := by
          calc (1 + t) ^ (-β) * (Real.exp (t / 2) * (1 + t) ^ β)
              = ((1 + t) ^ (-β) * (1 + t) ^ β) * Real.exp (t / 2) := by ring
            _ = Real.exp (t / 2) := by rw [hrpow_inv, one_mul]
        have h2_eq : (4 : ℝ) ^ (-β) * (k.factorial : ℝ) * Real.exp (t / 2) *
            (Real.exp (t / 2) * (1 + t) ^ β) =
            (4 : ℝ) ^ (-β) * (k.factorial : ℝ) * Real.exp t * (1 + t) ^ β := by
          rw [hexp_split]; ring
        linarith
      exact hm1.trans ((hexp_int 0 (t / 2) ht2_nn).trans hexp_half)
    have hpart2 : ∫ x in (t / 2)..L, Real.exp x * (1 + x) ^ β ≤
        (2 : ℝ) ^ (-β) * Real.exp R * Real.exp t * (1 + t) ^ β := by
      have hbound2 : ∀ x ∈ Icc (t / 2) L,
          Real.exp x * (1 + x) ^ β ≤ (2 : ℝ) ^ (-β) * (1 + t) ^ β * Real.exp x := fun x hx ↦ by
        have hlow : (1 + t) / 2 ≤ 1 + x := by linarith [hx.1]
        have hrp : (1 + x) ^ β ≤ ((1 + t) / 2) ^ β :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hlow hβ.le
        have hdiv : ((1 + t) / 2) ^ β = (2 : ℝ) ^ (-β) * (1 + t) ^ β := by
          rw [Real.div_rpow (by linarith) zero_le_two, div_eq_mul_inv,
            ← Real.rpow_neg zero_le_two, mul_comm]
        rw [hdiv] at hrp
        calc Real.exp x * (1 + x) ^ β
            ≤ Real.exp x * ((2 : ℝ) ^ (-β) * (1 + t) ^ β) :=
              mul_le_mul_of_nonneg_left hrp (Real.exp_pos x).le
          _ = (2 : ℝ) ^ (-β) * (1 + t) ^ β * Real.exp x := by ring
      have hm2 := intervalIntegral.integral_mono_on (by dsimp [L]; linarith) hint_t2_L
        ((Real.continuous_exp.intervalIntegrable (μ := volume) (t / 2) L).const_mul _) hbound2
      rw [intervalIntegral.integral_const_mul] at hm2
      have hexpL : Real.exp L = Real.exp t * Real.exp R := by dsimp [L]; rw [Real.exp_add]
      have h2 := mul_le_mul_of_nonneg_left (hexp_int (t / 2) L (by dsimp [L]; linarith))
        (mul_nonneg (Real.rpow_nonneg zero_le_two (-β))
          (Real.rpow_nonneg (by linarith : 0 ≤ 1 + t) β))
      rw [hexpL] at h2
      linarith [show (2 : ℝ) ^ (-β) * (1 + t) ^ β * (Real.exp t * Real.exp R) =
        (2 : ℝ) ^ (-β) * Real.exp R * Real.exp t * (1 + t) ^ β by ring]
    have hc_eq : weightIntegralConst β R =
        4 * K₀ * ((4 : ℝ) ^ (-β) * (Nat.ceil (-β)).factorial + (2 : ℝ) ^ (-β) * Real.exp R) := by
      dsimp [weightIntegralConst, K₀]; simp [not_le.mpr hβ]
    rw [hc_eq]
    nlinarith [hK₀_pos]

/-- Nonlinear coefficient $M_6(p, a, R) > 0$ appearing in the differential inequality. -/
noncomputable def blowupNonlinConst (p a R : ℝ) : ℝ :=
  (weightIntegralConst (a / (p - 1)) R) ^ (-(p - 1))

lemma blowupNonlinConst_pos {p a R : ℝ} (hR : 1 ≤ R) : 0 < blowupNonlinConst p a R :=
  Real.rpow_pos_of_pos (weightIntegralConst_pos hR) _

/-- Hölder inequality bound (`\label{Nonlin}`, `LRST_arXiv.tex:1346-1355`):
$|F(t)| \le \left(\int_{-(t+R)}^{t+R} |u_x|^p \langle x \rangle^{-a} \phi\,dx\right)^{1/p}
\left(\int_{-(t+R)}^{t+R} \phi \langle x \rangle^{a/(p-1)}\,dx\right)^{(p-1)/p}$. -/
theorem testFunctional_holder_bound {p a ε R T : ℝ} {f g : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hp : 1 < p) (hdata : HasCompactInitialData f g R)
    (hu : IsClassicalSolution p a ε T f g u) {t : ℝ} (ht : t ∈ Ico 0 T) :
    |testFunctional R u t| ≤
      (∫ x in (-(t + R))..(t + R),
        |deriv (fun y ↦ u y t) x| ^ p * japaneseWeight (-a) x * testPhi x) ^ (1 / p) *
      (∫ x in (-(t + R))..(t + R),
        testPhi x * japaneseWeight (a / (p - 1)) x) ^ ((p - 1) / p) := by
  obtain ⟨hD₁_cont, _, hux, _, _, _⟩ := classicalSolution_slice_props hu (lt_of_le_of_lt ht.1 ht.2)
  have hux_cont : Continuous fun x ↦ deriv (fun y ↦ u y t) x := by
    rw [show (fun x ↦ deriv (fun y ↦ u y t) x) =
      fun x ↦ fderivWithin ℝ (Function.uncurry u) (univ ×ˢ Ico 0 T) (x, t) (1, 0) from
      funext fun x ↦ (hux x t ht).2]
    exact continuousOn_univ.mp
      ((hD₁_cont.clm_apply continuousOn_const).comp (continuousOn_id.prodMk continuousOn_const)
        fun x _ ↦ ⟨Set.mem_univ x, ht⟩)
  set L : ℝ := t + R
  have hL_pos : 0 < L := by dsimp [L]; linarith [ht.1, hdata.one_le_R]
  have hp_pos : 0 < p := by linarith
  have hp1_pos : 0 < p - 1 := by linarith
  set q : ℝ := p / (p - 1)
  have hq_pos : 0 < q := div_pos hp_pos hp1_pos
  have hpq : Real.HolderConjugate p q := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp, ?_⟩
    dsimp [q]; field_simp [hp_pos.ne', hp1_pos.ne']; ring
  let A : ℝ → ℝ := fun x ↦ |deriv (fun y ↦ u y t) x| ^ p * japaneseWeight (-a) x * testPhi x
  let B : ℝ → ℝ := fun x ↦ testPhi x * japaneseWeight (a / (p - 1)) x
  have hA_cont : Continuous A :=
    ((hux_cont.abs.rpow_const fun _ ↦ Or.inr hp_pos.le).mul
      (continuous_japaneseWeight_local (-a))).mul continuous_testPhi
  have hB_cont : Continuous B := continuous_testPhi.mul (continuous_japaneseWeight_local _)
  have hA_nn : ∀ x : ℝ, 0 ≤ A x := fun x ↦
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (japaneseWeight_nonneg _ _))
      (testPhi_pos x).le
  have hB_nn : ∀ x : ℝ, 0 ≤ B x := fun x ↦
    mul_nonneg (testPhi_pos x).le (japaneseWeight_nonneg _ _)
  set IA : ℝ := ∫ x in (-L)..L, A x
  set IB : ℝ := ∫ x in (-L)..L, B x
  have hIA_nn : 0 ≤ IA := intervalIntegral.integral_nonneg (by linarith) fun x _ ↦ hA_nn x
  have hIB_pos : 0 < IB := by
    dsimp only [IB]
    rw [intervalIntegral.integral_of_le (by linarith)]
    refine (MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall hB_nn) hB_cont.integrableOn_Ioc).mpr ?_
    have hsub : Ioc (-L) L ⊆ Function.support B := fun x _ hx ↦
      (mul_pos (testPhi_pos x) (japaneseWeight_pos _ x)).ne' hx
    rw [Set.inter_eq_right.mpr hsub, Real.volume_Ioc]
    exact ENNReal.ofReal_pos.mpr (by linarith)
  have hq_inv : (p - 1) / p = 1 / q := by dsimp [q]; field_simp [hp_pos.ne', hp1_pos.ne']
  rw [hq_inv]
  have hF_abs : |testFunctional R u t| ≤ ∫ x in (-L)..L, |testPsi x * deriv (fun y ↦ u y t) x| := by
    rw [testFunctional_def]
    exact intervalIntegral.abs_integral_le_integral_abs (by linarith)
  by_cases hIA0 : IA = 0
  · have hA_zero_on : ∀ x ∈ Icc (-L) L, A x = 0 := by
      have h0 : ∫ x in Ioc (-L) L, A x = 0 := by
        rw [← intervalIntegral.integral_of_le (by linarith)]; exact hIA0
      have hsupp_empty : Function.support A ∩ Ioc (-L) L = ∅ := by
        by_contra hne
        push Not at hne
        obtain ⟨x₀, hx₀A, hx₀I⟩ := hne
        have hpos_int : 0 < ∫ x in Ioc (-L) L, A x :=
          (MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
            (Filter.Eventually.of_forall hA_nn) (hA_cont.integrableOn_Ioc (μ := volume))).mpr ?_
        · linarith
        · obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp (isOpen_ne.preimage hA_cont) x₀ hx₀A
          set m := min (L / 2) (δ / 2)
          have hm_pos : 0 < m := lt_min (half_pos hL_pos) (half_pos hδ_pos)
          set y₀ : ℝ := if x₀ ≤ 0 then x₀ + m else x₀ - m
          have hy₀_dist : dist y₀ x₀ < δ := by
            rw [Real.dist_eq]
            by_cases hx0 : x₀ ≤ 0
            · simp only [y₀, hx0, ↓reduceIte, add_sub_cancel_left, abs_of_pos hm_pos]
              linarith [min_le_right (L / 2) (δ / 2)]
            · simp only [y₀, hx0, ↓reduceIte, sub_sub_cancel_left, abs_neg, abs_of_pos hm_pos]
              linarith [min_le_right (L / 2) (δ / 2)]
          have hy₀_ioo : y₀ ∈ Ioo (-L) L := by
            by_cases hx0 : x₀ ≤ 0
            · simp only [y₀, hx0, ↓reduceIte]
              exact ⟨by linarith [hx₀I.1], by linarith [min_le_left (L / 2) (δ / 2)]⟩
            · push Not at hx0
              simp only [y₀, not_le.mpr hx0, ↓reduceIte]
              exact ⟨by linarith [min_le_left (L / 2) (δ / 2)], by linarith [hx₀I.2]⟩
          obtain ⟨δ', hδ'_pos, hball'⟩ := Metric.isOpen_iff.mp
            ((isOpen_ne.preimage hA_cont).inter isOpen_Ioo) y₀ ⟨hball hy₀_dist, hy₀_ioo⟩
          refine lt_of_lt_of_le ?_ (measure_mono (fun y hy ↦ by
            have := hball' hy; exact ⟨this.1, Ioo_subset_Ioc_self this.2⟩))
          rw [Real.volume_ball]; exact ENNReal.ofReal_pos.mpr (by positivity)
      intro x hx
      by_contra hAx
      have hne_open : IsOpen {y : ℝ | A y ≠ 0} := isOpen_ne.preimage hA_cont
      obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hne_open x hAx
      set m := min L (δ / 2)
      have hm_pos : 0 < m := lt_min hL_pos (half_pos hδ_pos)
      set y : ℝ := if x ≤ 0 then x + m else x - m
      have hy_dist : dist y x < δ := by
        rw [Real.dist_eq]
        by_cases hx0 : x ≤ 0
        · simp only [y, hx0, ↓reduceIte, add_sub_cancel_left, abs_of_pos hm_pos]
          linarith [min_le_right L (δ / 2)]
        · simp only [y, hx0, ↓reduceIte, sub_sub_cancel_left, abs_neg, abs_of_pos hm_pos]
          linarith [min_le_right L (δ / 2)]
      have hy_mem : y ∈ Function.support A ∩ Ioc (-L) L := by
        refine ⟨hball hy_dist, ?_⟩
        by_cases hx0 : x ≤ 0
        · simp only [y, hx0, ↓reduceIte]
          exact ⟨by linarith [hx.1], by linarith [min_le_left L (δ / 2)]⟩
        · push Not at hx0
          simp only [y, not_le.mpr hx0, ↓reduceIte]
          exact ⟨by linarith [min_le_left L (δ / 2)], by linarith [hx.2]⟩
      rw [hsupp_empty] at hy_mem
      exact hy_mem
    have hzero_int : ∫ x in (-L)..L, |testPsi x * deriv (fun y ↦ u y t) x| = 0 := by
      refine (intervalIntegral.integral_congr fun x hx ↦ ?_).trans intervalIntegral.integral_zero
      rw [uIcc_of_le (by linarith)] at hx
      have hAx : A x = 0 := hA_zero_on x hx
      have hux_zero : deriv (fun y ↦ u y t) x = 0 := by
        have h1 : |deriv (fun y ↦ u y t) x| ^ p = 0 := by
          have := mul_eq_zero.mp hAx
          rcases this with h2 | hφ0
          · rcases mul_eq_zero.mp h2 with h3 | hj0
            · exact h3
            · exact absurd hj0 (japaneseWeight_pos _ x).ne'
          · exact absurd hφ0 (testPhi_pos x).ne'
        have habs0 : |deriv (fun y ↦ u y t) x| = 0 := by
          by_contra hne
          have hpos_rpow : 0 < |deriv (fun y ↦ u y t) x| ^ p :=
            Real.rpow_pos_of_pos (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)) p
          exact absurd h1 hpos_rpow.ne'
        exact abs_eq_zero.mp habs0
      simp [hux_zero]
    rw [hIA0, Real.zero_rpow (one_div_ne_zero hp_pos.ne'), zero_mul]
    linarith [hF_abs, hzero_int]
  · have hIA_pos : 0 < IA := lt_of_le_of_ne hIA_nn (Ne.symm hIA0)
    have hpt : ∀ x ∈ Icc (-L) L,
        |testPsi x * deriv (fun y ↦ u y t) x| ≤
          IA ^ (1 / p) * IB ^ (1 / q) * (A x / (p * IA) + B x / (q * IB)) := fun x _ ↦ by
      have hψ_le : |testPsi x * deriv (fun y ↦ u y t) x| ≤
          testPhi x * |deriv (fun y ↦ u y t) x| := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (abs_testPsi_le_testPhi x) (abs_nonneg _)
      set α : ℝ := (A x / IA) ^ (1 / p)
      set β : ℝ := (B x / IB) ^ (1 / q)
      have hα_nn : 0 ≤ α := Real.rpow_nonneg (div_nonneg (hA_nn x) hIA_nn) _
      have hβ_nn : 0 ≤ β := Real.rpow_nonneg (div_nonneg (hB_nn x) hIB_pos.le) _
      have hyoung := Real.young_inequality_of_nonneg hα_nn hβ_nn hpq
      have hαp : α ^ p = A x / IA := by
        dsimp [α]; rw [← Real.rpow_mul (div_nonneg (hA_nn x) hIA_nn), one_div_mul_cancel hp_pos.ne',
          Real.rpow_one]
      have hβq : β ^ q = B x / IB := by
        dsimp [β]
        rw [← Real.rpow_mul (div_nonneg (hB_nn x) hIB_pos.le), one_div_mul_cancel hq_pos.ne',
          Real.rpow_one]
      rw [hαp, hβq] at hyoung
      have hprod_eq : IA ^ (1 / p) * IB ^ (1 / q) * (α * β) =
          testPhi x * |deriv (fun y ↦ u y t) x| := by
        dsimp [α, β]
        rw [Real.div_rpow (hA_nn x) hIA_nn, Real.div_rpow (hB_nn x) hIB_pos.le]
        have hcancelA : IA ^ (1 / p) * (A x ^ (1 / p) / IA ^ (1 / p)) = A x ^ (1 / p) :=
          mul_div_cancel₀ _ (Real.rpow_pos_of_pos hIA_pos _).ne'
        have hcancelB : IB ^ (1 / q) * (B x ^ (1 / q) / IB ^ (1 / q)) = B x ^ (1 / q) :=
          mul_div_cancel₀ _ (Real.rpow_pos_of_pos hIB_pos _).ne'
        have hrearr : IA ^ (1 / p) * IB ^ (1 / q) *
            (A x ^ (1 / p) / IA ^ (1 / p) * (B x ^ (1 / q) / IB ^ (1 / q))) =
            (IA ^ (1 / p) * (A x ^ (1 / p) / IA ^ (1 / p))) *
              (IB ^ (1 / q) * (B x ^ (1 / q) / IB ^ (1 / q))) := by ring
        rw [hrearr, hcancelA, hcancelB]
        have hA_pow : A x ^ (1 / p) =
            |deriv (fun y ↦ u y t) x| * japaneseWeight (-a) x ^ (1 / p) * testPhi x ^ (1 / p) := by
          dsimp only [A]
          have hnn1 : 0 ≤ |deriv (fun y ↦ u y t) x| ^ p * japaneseWeight (-a) x :=
            mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (japaneseWeight_nonneg _ _)
          rw [Real.mul_rpow hnn1 (testPhi_pos x).le,
            Real.mul_rpow (Real.rpow_nonneg (abs_nonneg _) _) (japaneseWeight_nonneg _ _),
            ← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
        have hB_pow : B x ^ (1 / q) =
            testPhi x ^ (1 / q) * japaneseWeight (a / (p - 1)) x ^ (1 / q) := by
          dsimp only [B]
          exact Real.mul_rpow (testPhi_pos x).le (japaneseWeight_nonneg _ _)
        have hw_cancel :
            japaneseWeight (-a) x ^ (1 / p) * japaneseWeight (a / (p - 1)) x ^ (1 / q) = 1 := by
          rw [japaneseWeight_def, japaneseWeight_def,
            ← Real.rpow_mul (by positivity : 0 ≤ 1 + x ^ 2),
            ← Real.rpow_mul (by positivity : 0 ≤ 1 + x ^ 2),
            ← Real.rpow_add (by positivity : 0 < 1 + x ^ 2)]
          have hexp0 : (-a) / 2 * (1 / p) + (a / (p - 1)) / 2 * (1 / q) = 0 := by
            dsimp [q]; field_simp [hp_pos.ne', hp1_pos.ne']; ring
          rw [hexp0, Real.rpow_zero]
        have hφ_cancel : testPhi x ^ (1 / p) * testPhi x ^ (1 / q) = testPhi x := by
          simp only [one_div]
          rw [← Real.rpow_add (testPhi_pos x), hpq.inv_add_inv_eq_one, Real.rpow_one]
        rw [hA_pow, hB_pow]
        calc |deriv (fun y ↦ u y t) x| * japaneseWeight (-a) x ^ (1 / p) * testPhi x ^ (1 / p) *
              (testPhi x ^ (1 / q) * japaneseWeight (a / (p - 1)) x ^ (1 / q))
            = (testPhi x ^ (1 / p) * testPhi x ^ (1 / q)) *
                (japaneseWeight (-a) x ^ (1 / p) * japaneseWeight (a / (p - 1)) x ^ (1 / q)) *
                |deriv (fun y ↦ u y t) x| := by ring
          _ = testPhi x * |deriv (fun y ↦ u y t) x| := by rw [hφ_cancel, hw_cancel, mul_one]
      have hmul := mul_le_mul_of_nonneg_left hyoung
        (mul_nonneg (Real.rpow_nonneg hIA_nn (1 / p)) (Real.rpow_nonneg hIB_pos.le (1 / q)))
      have hdiv_eq : A x / IA / p + B x / IB / q = A x / (p * IA) + B x / (q * IB) := by
        rw [div_div, div_div, mul_comm IA p, mul_comm IB q]
      rw [hprod_eq, hdiv_eq] at hmul
      exact hψ_le.trans hmul
    have hint_lhs : IntervalIntegrable (fun x ↦ |testPsi x * deriv (fun y ↦ u y t) x|)
        volume (-L) L :=
      (continuous_testPsi.mul hux_cont).abs.intervalIntegrable (μ := volume) _ _
    have hint_A : IntervalIntegrable (fun x ↦ A x / (p * IA)) volume (-L) L :=
      (hA_cont.div_const _).intervalIntegrable (μ := volume) _ _
    have hint_B : IntervalIntegrable (fun x ↦ B x / (q * IB)) volume (-L) L :=
      (hB_cont.div_const _).intervalIntegrable (μ := volume) _ _
    have hmono := intervalIntegral.integral_mono_on (by linarith) hint_lhs
      ((hint_A.add hint_B).const_mul _) hpt
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hint_A hint_B,
      intervalIntegral.integral_div, intervalIntegral.integral_div] at hmono
    have hsum1 : IA / (p * IA) + IB / (q * IB) = 1 := by
      rw [div_mul_cancel_right₀ hIA_pos.ne', div_mul_cancel_right₀ hIB_pos.ne']
      exact hpq.inv_add_inv_eq_one
    rw [hsum1, mul_one] at hmono
    exact hF_abs.trans hmono

/-- Combined nonlinear lower bound (`\label{non1}`, `LRST_arXiv.tex:1357-1363`):
$$M_6 \frac{|F(t)|^p}{(1 + t)^a e^{(p - 1)t}}
  \le \int_{-(t+R)}^{t+R} |u_x(x, t)|^p \langle x \rangle^{-a} \phi(x)\,dx.$$ -/
theorem testFunctional_nonlinear_lower {p a ε R T : ℝ} {f g : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hp : 1 < p) (hdata : HasCompactInitialData f g R)
    (hu : IsClassicalSolution p a ε T f g u) {t : ℝ} (ht : t ∈ Ico 0 T) :
    blowupNonlinConst p a R * |testFunctional R u t| ^ p /
      ((1 + t) ^ a * Real.exp ((p - 1) * t)) ≤
    ∫ x in (-(t + R))..(t + R),
      |deriv (fun y ↦ u y t) x| ^ p * japaneseWeight (-a) x * testPhi x := by
  have hp_pos : 0 < p := by linarith
  have hp1_pos : 0 < p - 1 := by linarith
  have h1t_pos : 0 < 1 + t := by linarith [ht.1]
  set IA : ℝ := ∫ x in (-(t + R))..(t + R),
    |deriv (fun y ↦ u y t) x| ^ p * japaneseWeight (-a) x * testPhi x
  set IB : ℝ := ∫ x in (-(t + R))..(t + R), testPhi x * japaneseWeight (a / (p - 1)) x
  set Cw : ℝ := weightIntegralConst (a / (p - 1)) R
  have hCw_pos : 0 < Cw := weightIntegralConst_pos hdata.one_le_R
  have hIA_nn : 0 ≤ IA := intervalIntegral.integral_nonneg (by linarith [ht.1, hdata.one_le_R])
    fun x _ ↦ mul_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (japaneseWeight_nonneg _ _)) (testPhi_pos x).le
  have hIB_nn : 0 ≤ IB := intervalIntegral.integral_nonneg (by linarith [ht.1, hdata.one_le_R])
    fun x _ ↦ mul_nonneg (testPhi_pos x).le (japaneseWeight_nonneg _ _)
  have hholder := testFunctional_holder_bound hp hdata hu ht
  have hIB_bd : IB ≤ Cw * Real.exp t * (1 + t) ^ (a / (p - 1)) :=
    integral_testPhi_japaneseWeight_le hdata.one_le_R ht.1
  have hpow : |testFunctional R u t| ^ p ≤ IA * IB ^ (p - 1) := by
    calc |testFunctional R u t| ^ p
        ≤ (IA ^ (1 / p) * IB ^ ((p - 1) / p)) ^ p :=
          Real.rpow_le_rpow (abs_nonneg _) hholder hp_pos.le
      _ = (IA ^ (1 / p)) ^ p * (IB ^ ((p - 1) / p)) ^ p :=
          Real.mul_rpow (Real.rpow_nonneg hIA_nn _) (Real.rpow_nonneg hIB_nn _)
      _ = IA * IB ^ (p - 1) := by
          rw [← Real.rpow_mul hIA_nn, one_div_mul_cancel hp_pos.ne', Real.rpow_one,
            ← Real.rpow_mul hIB_nn, div_mul_cancel₀ _ hp_pos.ne']
  have hIB_pow : IB ^ (p - 1) ≤ Cw ^ (p - 1) * ((1 + t) ^ a * Real.exp ((p - 1) * t)) := by
    calc IB ^ (p - 1)
        ≤ (Cw * Real.exp t * (1 + t) ^ (a / (p - 1))) ^ (p - 1) :=
          Real.rpow_le_rpow hIB_nn hIB_bd hp1_pos.le
      _ = (Cw * Real.exp t) ^ (p - 1) * ((1 + t) ^ (a / (p - 1))) ^ (p - 1) :=
          Real.mul_rpow (by positivity) (Real.rpow_nonneg h1t_pos.le _)
      _ = Cw ^ (p - 1) * (Real.exp t) ^ (p - 1) * ((1 + t) ^ (a / (p - 1))) ^ (p - 1) := by
          rw [Real.mul_rpow hCw_pos.le (Real.exp_pos t).le]
      _ = Cw ^ (p - 1) * ((1 + t) ^ a * Real.exp ((p - 1) * t)) := by
          rw [← Real.exp_mul, ← Real.rpow_mul h1t_pos.le, div_mul_cancel₀ _ hp1_pos.ne']
          ring_nf
  have htot : |testFunctional R u t| ^ p ≤
      IA * (Cw ^ (p - 1) * ((1 + t) ^ a * Real.exp ((p - 1) * t))) :=
    hpow.trans (mul_le_mul_of_nonneg_left hIB_pow hIA_nn)
  have hden_pos : 0 < Cw ^ (p - 1) * ((1 + t) ^ a * Real.exp ((p - 1) * t)) :=
    mul_pos (Real.rpow_pos_of_pos hCw_pos _)
      (mul_pos (Real.rpow_pos_of_pos h1t_pos _) (Real.exp_pos _))
  have hdiv : |testFunctional R u t| ^ p /
      (Cw ^ (p - 1) * ((1 + t) ^ a * Real.exp ((p - 1) * t))) ≤ IA :=
    (div_le_iff₀ hden_pos).mpr htot
  have heq : blowupNonlinConst p a R * |testFunctional R u t| ^ p /
      ((1 + t) ^ a * Real.exp ((p - 1) * t)) =
      |testFunctional R u t| ^ p /
        (Cw ^ (p - 1) * ((1 + t) ^ a * Real.exp ((p - 1) * t))) := by
    rw [blowupNonlinConst, Real.rpow_neg hCw_pos.le]
    dsimp only [Cw]
    field_simp [(Real.rpow_pos_of_pos hCw_pos _).ne',
      (Real.rpow_pos_of_pos h1t_pos _).ne', (Real.exp_pos _).ne']
  linarith

/-! ### Damped functional $G(t) = e^{-t} F(t)$ -/

/-- Exponentially damped test functional (`LRST_arXiv.tex:1380`):
$G(t) := e^{-t} F(t)$. -/
noncomputable def dampedTestFunctional (R : ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-t) * testFunctional R u t

lemma dampedTestFunctional_def (R : ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) :
    dampedTestFunctional R u t = Real.exp (-t) * testFunctional R u t := by
  rfl

/-- Second-order ordinary differential inequality (`\label{Gt}`, `LRST_arXiv.tex:1387-1404`) for
$G(t) = e^{-t} F(t)$:
$G''(t) + 2 G'(t) \ge M_6 |G(t)|^p / (1 + t)^a$ on $(0, T)$, together with initial values
$G(0) = \varepsilon \int_{\mathbb{R}} \psi f'$ and
$G'(0) = \varepsilon \int_{\mathbb{R}} \psi (g' - f')$. -/
theorem dampedTestFunctional_odi {p a ε R T : ℝ} {f g : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hp : 1 < p) (hT : 0 < T) (hdata : HasCompactInitialData f g R)
    (hu : IsClassicalSolution p a ε T f g u) :
    ∃ G' G'' : ℝ → ℝ,
      ContinuousOn (dampedTestFunctional R u) (Ico 0 T) ∧
      ContinuousOn G' (Ico 0 T) ∧
      ContinuousOn G'' (Ico 0 T) ∧
      (∀ t ∈ Ioo 0 T, HasDerivAt (dampedTestFunctional R u) (G' t) t) ∧
      (∀ t ∈ Ioo 0 T, HasDerivAt G' (G'' t) t) ∧
      dampedTestFunctional R u 0 = ε * ∫ x : ℝ, testPsi x * deriv f x ∧
      G' 0 = ε * ∫ x : ℝ, testPsi x * (deriv g x - deriv f x) ∧
      (∀ t ∈ Ioo 0 T,
        blowupNonlinConst p a R * |dampedTestFunctional R u t| ^ p / (1 + t) ^ a ≤
          G'' t + 2 * G' t) := by
  obtain ⟨F', F'', hF_cont, hF'_cont, hF''_cont, hF_d, hF'_d, hF0, hF'0, hF_ode⟩ :=
    testFunctional_odi_identity hp hT hdata hu
  set G' : ℝ → ℝ := fun t ↦ Real.exp (-t) * (F' t - testFunctional R u t)
  set G'' : ℝ → ℝ := fun t ↦ Real.exp (-t) * (F'' t - 2 * F' t + testFunctional R u t)
  have hexp_cont : ContinuousOn (fun t : ℝ ↦ Real.exp (-t)) (Ico 0 T) :=
    (Real.continuous_exp.comp continuous_neg).continuousOn
  have hexp_d : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := fun t ↦
    ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).congr_deriv (by ring)
  refine ⟨G', G'', hexp_cont.mul hF_cont, hexp_cont.mul (hF'_cont.sub hF_cont),
    hexp_cont.mul ((hF''_cont.sub (continuousOn_const.mul hF'_cont)).add hF_cont),
    fun t ht ↦ ?_, fun t ht ↦ ?_, ?_, ?_, fun t ht ↦ ?_⟩
  · have h1 := (hexp_d t).mul (hF_d t ht)
    refine h1.congr_deriv ?_
    dsimp only [G', Pi.sub_apply]; ring
  · have h1 := (hexp_d t).mul ((hF'_d t ht).sub (hF_d t ht))
    refine h1.congr_deriv ?_
    dsimp only [G'', Pi.sub_apply]; ring
  · rw [dampedTestFunctional_def, neg_zero, Real.exp_zero, one_mul, hF0]
  · dsimp only [G']
    have hg'_cont : Continuous (deriv g) := hdata.contDiff_g.continuous_deriv le_rfl
    have hf'_cont : Continuous (deriv f) := hdata.contDiff_f.continuous_deriv (by norm_num)
    have h1 : (∫ x : ℝ, testPsi x * deriv g x) =
        ∫ x in (-R - 1)..(R + 1), testPsi x * deriv g x :=
      integral_univ_eq_intervalIntegral_of_abs_gt fun x hx ↦ by
        rw [hdata.deriv_g_eq_zero_of_abs_gt hx, mul_zero]
    have h2 : (∫ x : ℝ, testPsi x * deriv f x) =
        ∫ x in (-R - 1)..(R + 1), testPsi x * deriv f x :=
      integral_univ_eq_intervalIntegral_of_abs_gt fun x hx ↦ by
        rw [hdata.deriv_f_eq_zero_of_abs_gt hx, mul_zero]
    have h3 : (∫ x : ℝ, testPsi x * (deriv g x - deriv f x)) =
        ∫ x in (-R - 1)..(R + 1), testPsi x * (deriv g x - deriv f x) :=
      integral_univ_eq_intervalIntegral_of_abs_gt fun x hx ↦ by
        rw [hdata.deriv_g_eq_zero_of_abs_gt hx, hdata.deriv_f_eq_zero_of_abs_gt hx,
          sub_zero, mul_zero]
    rw [neg_zero, Real.exp_zero, one_mul, hF'0, hF0, ← mul_sub, h1, h2, h3]
    congr 1
    have hsub_int := intervalIntegral.integral_sub
      ((continuous_testPsi.mul hg'_cont).intervalIntegrable (μ := volume) (-R - 1) (R + 1))
      ((continuous_testPsi.mul hf'_cont).intervalIntegrable (μ := volume) (-R - 1) (R + 1))
    simp only [Pi.mul_apply] at hsub_int
    rw [← hsub_int]
    exact intervalIntegral.integral_congr fun x _ ↦ (mul_sub _ _ _).symm
  · have hsum : G'' t + 2 * G' t = Real.exp (-t) * (F'' t - testFunctional R u t) := by
      dsimp only [G'', G']; ring
    rw [hsum, hF_ode t ht]
    have hnonlin := testFunctional_nonlinear_lower hp hdata hu (Ioo_subset_Ico_self ht)
    have hmul := mul_le_mul_of_nonneg_left hnonlin (Real.exp_pos (-t)).le
    refine le_trans ?_ hmul
    rw [dampedTestFunctional_def, abs_mul, abs_of_pos (Real.exp_pos (-t)),
      Real.mul_rpow (Real.exp_pos (-t)).le (abs_nonneg _), ← Real.exp_mul]
    have hexp_eq : Real.exp (-t * p) = Real.exp (-t) * (Real.exp ((p - 1) * t))⁻¹ := by
      rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
    rw [hexp_eq]
    have h1t_pos : 0 < 1 + t := by linarith [ht.1]
    field_simp [(Real.rpow_pos_of_pos h1t_pos a).ne', (Real.exp_pos ((p - 1) * t)).ne']
    ring_nf; rfl

private lemma dampedFunctional_blowup_bounds {p a ε R T : ℝ} {f g : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hp : 1 < p) (hT : 0 < T) (hdata : HasCompactInitialData f g R)
    (hu : IsClassicalSolution p a ε T f g u) (hε : 0 < ε)
    (hf_init : 0 ≤ ∫ x : ℝ, testPsi x * deriv f x)
    (hgf_init : 0 < ∫ x : ℝ, testPsi x * (deriv g x - deriv f x)) :
    let I₁ := ∫ x : ℝ, testPsi x * deriv f x
    let I₂ := ∫ x : ℝ, testPsi x * (deriv g x - deriv f x)
    let c_init := I₁ + ((1 - Real.exp (-2)) / 2) * I₂
    let M₆ := blowupNonlinConst p a R
    ContinuousOn (dampedTestFunctional R u) (Ico 1 T) ∧
    (∀ t ∈ Ico (1 : ℝ) T, ε * c_init ≤ dampedTestFunctional R u t) ∧
    (∀ t ∈ Ico (1 : ℝ) T,
      M₆ * ∫ s in (1 : ℝ)..t, Real.exp (-2 * s) *
        ∫ r in (1 : ℝ)..s, Real.exp (2 * r) * |dampedTestFunctional R u r| ^ p / (1 + r) ^ a ≤
          dampedTestFunctional R u t) := by
  intro I₁ I₂ c_init M₆
  have hp_pos : 0 < p := by linarith
  have hM₆ : 0 < M₆ := blowupNonlinConst_pos hdata.one_le_R
  obtain ⟨G', G'', hG_cont, hG'_cont, hG''_cont, hG_d, hG'_d, hG0, hG'0, hG_ode⟩ :=
    dampedTestFunctional_odi hp hT hdata hu
  have hG_int0 := liZhou_integral_of_odi hp_pos hG_cont hG'_cont hG''_cont hG_d hG'_d hG_ode
  refine ⟨hG_cont.mono (Ico_subset_Ico_left zero_le_one), fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have h0 := hG_int0 t ⟨zero_le_one.trans ht.1, ht.2⟩
    have hexp_le : Real.exp (-2 * t) ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith [ht.1])
    have hdbl_nn : 0 ≤ M₆ * ∫ s in (0 : ℝ)..t, Real.exp (-2 * s) *
        ∫ r in (0 : ℝ)..s, Real.exp (2 * r) * |dampedTestFunctional R u r| ^ p / (1 + r) ^ a :=
      mul_nonneg hM₆.le (intervalIntegral.integral_nonneg (zero_le_one.trans ht.1) fun s hs ↦
        mul_nonneg (Real.exp_pos _).le (intervalIntegral.integral_nonneg hs.1 fun r hr ↦
          div_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (abs_nonneg _) _))
            (Real.rpow_pos_of_pos (by linarith [hr.1]) _).le))
    have hinit_ge :
        ε * c_init ≤ dampedTestFunctional R u 0 + ((1 - Real.exp (-2 * t)) / 2) * G' 0 := by
      rw [hG0, hG'0]
      have hmul_eq : ε * c_init =
          (ε * ∫ x : ℝ, testPsi x * deriv f x) +
            ((1 - Real.exp (-2)) / 2) * (ε * ∫ x : ℝ, testPsi x * (deriv g x - deriv f x)) := by
        dsimp only [c_init, I₁, I₂]; ring
      rw [hmul_eq]
      nlinarith [mul_nonneg hε.le hgf_init.le]
    linarith
  · have h0 := hG_int0 t ⟨zero_le_one.trans ht.1, ht.2⟩
    have hinit_nn : 0 ≤ dampedTestFunctional R u 0 + ((1 - Real.exp (-2 * t)) / 2) * G' 0 := by
      rw [hG0, hG'0]
      have hexp_le : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
      exact add_nonneg (mul_nonneg hε.le hf_init)
        (mul_nonneg (by linarith) (mul_nonneg hε.le hgf_init.le))
    let f_in : ℝ → ℝ := fun r ↦
      Real.exp (2 * r) * |dampedTestFunctional R u r| ^ p / (1 + r) ^ a
    have hf_cont : ContinuousOn f_in (Icc 0 t) := by
      refine ((continuous_const.mul continuous_id).rexp.continuousOn.mul ?_).div ?_ ?_
      · exact (hG_cont.mono (Icc_subset_Ico_right ht.2)).abs.rpow_const fun _ _ ↦ Or.inr hp_pos.le
      · exact (continuousOn_const.add continuousOn_id).rpow_const fun r hr ↦
          Or.inl (show (1 : ℝ) + r ≠ 0 by linarith [hr.1])
      · intro r hr; exact (Real.rpow_pos_of_pos (by linarith [hr.1]) _).ne'
    have hf_nn : ∀ r ∈ Icc 0 t, 0 ≤ f_in r := fun r hr ↦
      div_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (abs_nonneg _) _))
        (Real.rpow_pos_of_pos (by linarith [hr.1]) _).le
    have hf_int : ∀ u' v', u' ∈ Icc 0 t → v' ∈ Icc 0 t → IntervalIntegrable f_in volume u' v' :=
      fun _ _ hu' hv' ↦ (hf_cont.mono (uIcc_subset_Icc hu' hv')).intervalIntegrable
    have hprim0 :
        ContinuousOn (fun s ↦ Real.exp (-2 * s) * ∫ r in (0 : ℝ)..s, f_in r) (Icc 0 t) := by
      have h1 := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0) (b := t)
        (by
          rw [uIcc_of_le (zero_le_one.trans ht.1)]
          exact hf_cont.integrableOn_Icc (μ := volume))
      rw [uIcc_of_le (zero_le_one.trans ht.1)] at h1
      exact (continuous_const.mul continuous_id).rexp.continuousOn.mul h1
    have hprim1 :
        ContinuousOn (fun s ↦ Real.exp (-2 * s) * ∫ r in (1 : ℝ)..s, f_in r) (Icc 1 t) := by
      have h1 := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 1) (b := t)
        (by
          rw [uIcc_of_le ht.1]
          exact (hf_cont.mono (Icc_subset_Icc_left zero_le_one)).integrableOn_Icc (μ := volume))
      rw [uIcc_of_le ht.1] at h1
      exact (continuous_const.mul continuous_id).rexp.continuousOn.mul h1
    have hinner :
        ∀ s ∈ Icc 1 t, ∫ r in (1 : ℝ)..s, f_in r ≤ ∫ r in (0 : ℝ)..s, f_in r := fun s hs ↦ by
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hf_int 0 1 ⟨le_rfl, zero_le_one.trans ht.1⟩ ⟨zero_le_one, ht.1⟩)
        (hf_int 1 s ⟨zero_le_one, ht.1⟩ ⟨zero_le_one.trans hs.1, hs.2⟩)
      have hnn : 0 ≤ ∫ r in (0 : ℝ)..1, f_in r :=
        intervalIntegral.integral_nonneg zero_le_one fun r hr ↦ hf_nn r ⟨hr.1, hr.2.trans ht.1⟩
      linarith
    have ho1 : ∫ s in (1 : ℝ)..t, Real.exp (-2 * s) * ∫ r in (1 : ℝ)..s, f_in r ≤
        ∫ s in (1 : ℝ)..t, Real.exp (-2 * s) * ∫ r in (0 : ℝ)..s, f_in r :=
      intervalIntegral.integral_mono_on ht.1
        ((hprim1.mono (by rw [uIcc_of_le ht.1])).intervalIntegrable (μ := volume))
        ((hprim0.mono
          (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_left zero_le_one)).intervalIntegrable
          (μ := volume))
        fun s hs ↦ mul_le_mul_of_nonneg_left (hinner s hs) (Real.exp_pos _).le
    have ho2 : ∫ s in (1 : ℝ)..t, Real.exp (-2 * s) * ∫ r in (0 : ℝ)..s, f_in r ≤
        ∫ s in (0 : ℝ)..t, Real.exp (-2 * s) * ∫ r in (0 : ℝ)..s, f_in r := by
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        ((hprim0.mono
          (by rw [uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right ht.1)).intervalIntegrable
          (μ := volume))
        ((hprim0.mono
          (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_left zero_le_one)).intervalIntegrable
          (μ := volume))
      have hnn : 0 ≤ ∫ s in (0 : ℝ)..1, Real.exp (-2 * s) * ∫ r in (0 : ℝ)..s, f_in r :=
        intervalIntegral.integral_nonneg zero_le_one fun s hs ↦
          mul_nonneg (Real.exp_pos _).le (intervalIntegral.integral_nonneg hs.1 fun r hr ↦
            hf_nn r ⟨hr.1, hr.2.trans (hs.2.trans ht.1)⟩)
      linarith
    exact (mul_le_mul_of_nonneg_left (ho1.trans ho2) hM₆.le).trans (by linarith)

/-- **Theorem 2.2** (`\label{thm2}`, subcritical case $a < 1$, `LRST_arXiv.tex:337-348, 1417-1448`):
for $p > 1$, $a < 1$, compactly supported initial data $(f, g) \in C_0^2(\mathbb{R}) \times
C_0^1(\mathbb{R})$ satisfying (`\eqref{initial}`), there exist positive constants
$C, \varepsilon_1 > 0$ independent of $\varepsilon$ such that for all
$\varepsilon \in (0, \varepsilon_1]$ and all $T > C \varepsilon^{-(p - 1) / (1 - a)}$, no classical
$C^2$ solution exists on $\mathbb{R} \times [0, T)$. -/
theorem thm2_blowup_subcritical {p a R : ℝ} {f g : ℝ → ℝ}
    (hp : 1 < p) (ha : a < 1) (hdata : HasCompactInitialData f g R)
    (hf_init : 0 ≤ ∫ x : ℝ, testPsi x * deriv f x)
    (hgf_init : 0 < ∫ x : ℝ, testPsi x * (deriv g x - deriv f x)) :
    ∃ C > 0, ∃ ε₁ > 0, ∀ ε T : ℝ, 0 < ε → ε ≤ ε₁ →
      C * ε ^ (-(p - 1) / (1 - a)) < T →
      ¬ ∃ u : ℝ → ℝ → ℝ, IsClassicalSolution p a ε T f g u := by
  have hp1_pos : 0 < p - 1 := by linarith
  have h1a_pos : 0 < 1 - a := by linarith
  set I₁ : ℝ := ∫ x : ℝ, testPsi x * deriv f x
  set I₂ : ℝ := ∫ x : ℝ, testPsi x * (deriv g x - deriv f x)
  set c_init : ℝ := I₁ + ((1 - Real.exp (-2)) / 2) * I₂
  have hc_init : 0 < c_init := by
    have hexp2 : Real.exp (-2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    dsimp [c_init]; nlinarith
  set M₆ : ℝ := blowupNonlinConst p a R
  have hM₆ : 0 < M₆ := blowupNonlinConst_pos hdata.one_le_R
  set C : ℝ := (liZhouConst M₆ p a 0 * c_init⁻¹) ^ ((p - 1) / (1 - a))
  have hC : 0 < C :=
    Real.rpow_pos_of_pos (mul_pos (liZhouConst_pos hp hM₆) (inv_pos.mpr hc_init)) _
  set B₀ : ℝ := 2 * liZhouSubLimit p
  have hB₀ : 0 < B₀ := mul_pos two_pos (liZhouSubLimit_pos hp)
  set ε₁ : ℝ := (C / B₀) ^ ((1 - a) / (p - 1))
  have hε₁ : 0 < ε₁ := Real.rpow_pos_of_pos (div_pos hC hB₀) _
  refine ⟨C, hC, ε₁, hε₁, fun ε T hε hε_le hT_gt ⟨u, hu⟩ ↦ ?_⟩
  have hT_pos : 0 < T := lt_trans (mul_pos hC (Real.rpow_pos_of_pos hε _)) hT_gt
  obtain ⟨hG_cont1, hG_low1, hG_int1⟩ :=
    dampedFunctional_blowup_bounds hp hT_pos hdata hu hε hf_init hgf_init
  set M₁ : ℝ := ε * c_init
  have hM₁ : 0 < M₁ := mul_pos hε hc_init
  have hblow := liZhou_subcritical_blowup_zero ha hp zero_lt_one hM₁ hM₆
    hG_cont1 hG_low1 hG_int1
  have hpow_eq : (liZhouConst M₆ p a 0 * M₁⁻¹) ^ ((p - 1) / (1 - a)) =
      C * ε ^ (-(p - 1) / (1 - a)) := by
    have hinv : liZhouConst M₆ p a 0 * M₁⁻¹ = (liZhouConst M₆ p a 0 * c_init⁻¹) * ε⁻¹ := by
      dsimp only [M₁]; rw [mul_inv]; ring
    have hbase_nn : 0 ≤ liZhouConst M₆ p a 0 * c_init⁻¹ :=
      mul_nonneg (liZhouConst_pos hp hM₆).le (inv_nonneg.mpr hc_init.le)
    rw [hinv, Real.mul_rpow hbase_nn (inv_nonneg.mpr hε.le), Real.inv_rpow hε.le,
      ← Real.rpow_neg hε.le, ← neg_div]
  have hB₀_le : B₀ ≤ C * ε ^ (-(p - 1) / (1 - a)) := by
    have hε_pow : ε ^ ((p - 1) / (1 - a)) ≤ C / B₀ := by
      calc ε ^ ((p - 1) / (1 - a))
          ≤ ε₁ ^ ((p - 1) / (1 - a)) := Real.rpow_le_rpow hε.le hε_le (by positivity)
        _ = C / B₀ := by
            dsimp only [ε₁]
            have hexp_one : (1 - a) / (p - 1) * ((p - 1) / (1 - a)) = 1 := by
              field_simp [hp1_pos.ne', h1a_pos.ne']
            rw [← Real.rpow_mul (div_nonneg hC.le hB₀.le), hexp_one, Real.rpow_one]
    have hmul := mul_le_mul_of_nonneg_left hε_pow hB₀.le
    rw [mul_div_cancel₀ _ hB₀.ne'] at hmul
    have hprod := mul_le_mul_of_nonneg_right hmul (Real.rpow_nonneg hε.le (-(p - 1) / (1 - a)))
    have hexp0 : (p - 1) / (1 - a) + -(p - 1) / (1 - a) = 0 := by ring
    rw [mul_assoc, ← Real.rpow_add hε, hexp0, Real.rpow_zero, mul_one] at hprod
    exact hprod
  have hmax_le : max (2 * liZhouSubLimit p * max (1 : ℝ) 1)
      ((liZhouConst M₆ p a 0 * M₁⁻¹) ^ ((p - 1) / (1 - a))) ≤
      C * ε ^ (-(p - 1) / (1 - a)) := by
    rw [max_self, mul_one]
    exact max_le hB₀_le hpow_eq.le
  linarith

/-- **Theorem 2.2** (`\label{thm2}`, critical case $a = 1$, `LRST_arXiv.tex:337-348, 1417-1448`):
for $p > 1$, $a = 1$, compactly supported initial data $(f, g) \in C_0^2(\mathbb{R}) \times
C_0^1(\mathbb{R})$ satisfying (`\eqref{initial}`), there exist positive constants
$C, \varepsilon_1 > 0$ independent of $\varepsilon$ such that for all
$\varepsilon \in (0, \varepsilon_1]$ and all $T > \exp(C \varepsilon^{-(p - 1)})$, no classical
$C^2$ solution exists on $\mathbb{R} \times [0, T)$. -/
theorem thm2_blowup_critical {p R : ℝ} {f g : ℝ → ℝ}
    (hp : 1 < p) (hdata : HasCompactInitialData f g R)
    (hf_init : 0 ≤ ∫ x : ℝ, testPsi x * deriv f x)
    (hgf_init : 0 < ∫ x : ℝ, testPsi x * (deriv g x - deriv f x)) :
    ∃ C > 0, ∃ ε₁ > 0, ∀ ε T : ℝ, 0 < ε → ε ≤ ε₁ →
      Real.exp (C * ε ^ (-(p - 1))) < T →
      ¬ ∃ u : ℝ → ℝ → ℝ, IsClassicalSolution p 1 ε T f g u := by
  have hp1_pos : 0 < p - 1 := by linarith
  set I₁ : ℝ := ∫ x : ℝ, testPsi x * deriv f x
  set I₂ : ℝ := ∫ x : ℝ, testPsi x * (deriv g x - deriv f x)
  set c_init : ℝ := I₁ + ((1 - Real.exp (-2)) / 2) * I₂
  have hc_init : 0 < c_init := by
    have hexp2 : Real.exp (-2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    dsimp [c_init]; nlinarith
  set M₆ : ℝ := blowupNonlinConst p 1 R
  have hM₆ : 0 < M₆ := blowupNonlinConst_pos hdata.one_le_R
  set C : ℝ := max 4 ((c_init⁻¹ * liZhouConst M₆ p 1 0) ^ (p - 1))
  have hC : 0 < C := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  set ε₁ : ℝ := (C / 4) ^ (1 / (p - 1))
  have hε₁ : 0 < ε₁ := Real.rpow_pos_of_pos (div_pos hC (by norm_num)) _
  refine ⟨C, hC, ε₁, hε₁, fun ε T hε hε_le hT_gt ⟨u, hu⟩ ↦ ?_⟩
  have hT_pos : 0 < T := lt_trans (Real.exp_pos _) hT_gt
  obtain ⟨hG_cont1, hG_low1, hG_int1⟩ :=
    dampedFunctional_blowup_bounds hp hT_pos hdata hu hε hf_init hgf_init
  set M₁ : ℝ := ε * c_init
  have hM₁ : 0 < M₁ := mul_pos hε hc_init
  have hblow := liZhou_critical_blowup hp zero_lt_one hM₁ hM₆ hG_cont1 hG_low1 (by
    intro t ht
    simpa only [Real.rpow_one] using hG_int1 t ht)
  have hpow_eq : (M₁⁻¹ * liZhouConst M₆ p 1 0) ^ (p - 1) ≤ C * ε ^ (-(p - 1)) := by
    have hinv : M₁⁻¹ * liZhouConst M₆ p 1 0 = (c_init⁻¹ * liZhouConst M₆ p 1 0) * ε⁻¹ := by
      dsimp only [M₁]; rw [mul_inv]; ring
    have hbase_nn : 0 ≤ c_init⁻¹ * liZhouConst M₆ p 1 0 :=
      mul_nonneg (inv_nonneg.mpr hc_init.le) (liZhouConst_pos hp hM₆).le
    rw [hinv, Real.mul_rpow hbase_nn (inv_nonneg.mpr hε.le), Real.inv_rpow hε.le,
      ← Real.rpow_neg hε.le]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hε.le _)
  have h4_le : (2 * max (1 : ℝ) 1) ^ 2 ≤ C * ε ^ (-(p - 1)) := by
    rw [max_self]
    have hε_pow : ε ^ (p - 1) ≤ C / 4 := by
      calc ε ^ (p - 1)
          ≤ ε₁ ^ (p - 1) := Real.rpow_le_rpow hε.le hε_le hp1_pos.le
        _ = C / 4 := by
            dsimp only [ε₁]; rw [← Real.rpow_mul (div_nonneg hC.le (by norm_num)),
              one_div_mul_cancel hp1_pos.ne', Real.rpow_one]
    have hmul := mul_le_mul_of_nonneg_right hε_pow (Real.rpow_nonneg hε.le (-(p - 1)))
    rw [← Real.rpow_add hε, add_neg_cancel, Real.rpow_zero] at hmul
    linarith
  have hmax_le : max ((2 * max (1 : ℝ) 1) ^ 2)
      (Real.exp ((M₁⁻¹ * liZhouConst M₆ p 1 0) ^ (p - 1))) ≤
      Real.exp (C * ε ^ (-(p - 1))) :=
    max_le
      ((by linarith [Real.add_one_le_exp ((2 * max (1 : ℝ) 1) ^ 2)] :
          (2 * max (1 : ℝ) 1) ^ 2 ≤ Real.exp ((2 * max (1 : ℝ) 1) ^ 2)).trans
        (Real.exp_le_exp.mpr h4_le))
      (Real.exp_le_exp.mpr hpow_eq)
  linarith [hblow.trans hmax_le]

/-- **Theorem 2.2** (`\label{thm2}`, combined statement for $a \le 1$, `LRST_arXiv.tex:337-348`):
finite-time blow-up of classical solutions when $a < 1$ or $a = 1$. -/
theorem thm2_blowup {p a R : ℝ} {f g : ℝ → ℝ}
    (hp : 1 < p) (ha : a ≤ 1) (hdata : HasCompactInitialData f g R)
    (hf_init : 0 ≤ ∫ x : ℝ, testPsi x * deriv f x)
    (hgf_init : 0 < ∫ x : ℝ, testPsi x * (deriv g x - deriv f x)) :
    ∃ C > 0, ∃ ε₁ > 0, ∀ ε T : ℝ, 0 < ε → ε ≤ ε₁ →
      (a < 1 → C * ε ^ (-(p - 1) / (1 - a)) < T) →
      (a = 1 → Real.exp (C * ε ^ (-(p - 1))) < T) →
      ¬ ∃ u : ℝ → ℝ → ℝ, IsClassicalSolution p a ε T f g u := by
  rcases lt_or_eq_of_le ha with ha1 | rfl
  · obtain ⟨C, hC, ε₁, hε₁, hsub⟩ := thm2_blowup_subcritical hp ha1 hdata hf_init hgf_init
    exact ⟨C, hC, ε₁, hε₁, fun ε T hε hε_le hlt _ ↦ hsub ε T hε hε_le (hlt ha1)⟩
  · obtain ⟨C, hC, ε₁, hε₁, hcrit⟩ := thm2_blowup_critical hp hdata hf_init hgf_init
    exact ⟨C, hC, ε₁, hε₁, fun ε T hε hε_le _ heq ↦ hcrit ε T hε hε_le (heq rfl)⟩

/-- **Remark 2.2** (`LRST_arXiv.tex:324-334` via `\ref{thm2}`, subcritical case $a < 1$):
lifespan upper bound $T(\varepsilon) \le C \varepsilon^{-(p - 1) / (1 - a)}$. -/
theorem thm2_lifespan_subcritical {p a R : ℝ} {f g : ℝ → ℝ}
    (hp : 1 < p) (ha : a < 1) (hdata : HasCompactInitialData f g R)
    (hf_init : 0 ≤ ∫ x : ℝ, testPsi x * deriv f x)
    (hgf_init : 0 < ∫ x : ℝ, testPsi x * (deriv g x - deriv f x)) :
    ∃ C > 0, ∃ ε₁ > 0, ∀ ε : ℝ, 0 < ε → ε ≤ ε₁ →
      lifespan p a ε f g ≤ ENNReal.ofReal (C * ε ^ (-(p - 1) / (1 - a))) := by
  obtain ⟨C, hC, ε₁, hε₁, hsub⟩ := thm2_blowup_subcritical hp ha hdata hf_init hgf_init
  exact ⟨C, hC, ε₁, hε₁, fun ε hε hε_le ↦
    lifespan_le_of_not_exists fun T hT_gt ↦ hsub ε T hε hε_le hT_gt⟩

/-- **Remark 2.2** (`LRST_arXiv.tex:324-334` via `\ref{thm2}`, critical case $a = 1$):
lifespan upper bound $T(\varepsilon) \le \exp(C \varepsilon^{-(p - 1)})$. -/
theorem thm2_lifespan_critical {p R : ℝ} {f g : ℝ → ℝ}
    (hp : 1 < p) (hdata : HasCompactInitialData f g R)
    (hf_init : 0 ≤ ∫ x : ℝ, testPsi x * deriv f x)
    (hgf_init : 0 < ∫ x : ℝ, testPsi x * (deriv g x - deriv f x)) :
    ∃ C > 0, ∃ ε₁ > 0, ∀ ε : ℝ, 0 < ε → ε ≤ ε₁ →
      lifespan p 1 ε f g ≤ ENNReal.ofReal (Real.exp (C * ε ^ (-(p - 1)))) := by
  obtain ⟨C, hC, ε₁, hε₁, hcrit⟩ := thm2_blowup_critical hp hdata hf_init hgf_init
  exact ⟨C, hC, ε₁, hε₁, fun ε hε hε_le ↦
    lifespan_le_of_not_exists fun T hT_gt ↦ hcrit ε T hε hε_le hT_gt⟩

end Papers.arxiv_2605_07310
