module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Barthwal, Lilu Sahu, "Well-posedness
   for a class of $n\times n$ hyperbolic systems and shock stability for the viscous
   approximation", arXiv:2609.13989, https://arxiv.org/abs/2609.13989. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Papers.arxiv_2609_13989.Defs

import all Papers.arxiv_2609_13989.Defs
import PaperLib.Analysis.BochnerCompactness.KolmogorovRiesz
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2609_13989.CompactnessHelpers
import Papers.arxiv_2609_13989.VarthetaContraction
import Papers.arxiv_2609_13989.VelocityEstimate
import Papers.arxiv_2609_13989.ViscousDecoupling
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Space-Time `L¹_loc` Precompactness of the Viscous Velocity Family (`arxiv-2609.13989`)

This module completes the formalization of Lemma 4.1 (`lemma: L1_compact`) in Section 4 of
Rahul Barthwal & Lilu Sahu (2026), *"Well-posedness for a class of $n\times n$ hyperbolic systems
and shock stability for the viscous approximation"*, `arXiv:2609.13989`:
- `local_spatial_translation_bound`: uniform local `L¹(B_R)` spatial translation modulus `(4.15)`
  for `W^ε = (V^ε)^(1/k)`, combining `vartheta_translation_bound` with the `W₀^ε` gradient bound
  via `ContDiff.lintegral_enorm_comp_add_sub_rpow_le`.
- `time_translation_bound`: uniform local `L¹(B_R)` time equicontinuity `(4.21)` for `W^ε`,
  via spatial bump mollification, the `W` PDE `(4.4)`, integration by parts, and `h = τ^(1/3)`.
- `lemma_4_1_L1_loc_precompact_of_bounded` & `lemma_4_1_L1_loc_precompact`: relative compactness
  of `{V^ε}_{0 < ε ≤ 1}` in `L¹_loc(Ω_T)` via `MeasureTheory.totallyBounded_Lp_iff`, deriving the
  uniform invariant interval `[m₀, M₀]` from `Vsol_mem_Icc_of_isScalarVelocitySol`.

## Source correspondence

- `main.tex`, Section 4 (`lemma: L1_compact`, lines 1481-1852):
  - Spatial translation / `BV_loc` estimate `(4.12)-(4.16)`: `local_spatial_translation_bound`.
  - Time equicontinuity `(4.17)-(4.21)`: `time_translation_bound`.
  - Space-time `L¹_loc(Ω_T)` precompactness: `lemma_4_1_L1_loc_precompact_of_bounded`,
    `lemma_4_1_L1_loc_precompact`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for paper-level findings.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_13989

open MeasureTheory Set Filter Topology InnerProductSpace Metric
open scoped ContDiff Gradient ENNReal Interval

/-! ### 1. Local Spatial Translation Estimate `(4.12)-(4.16)` -/

section SpatialTranslation

private lemma integrable_wDiff_vartheta {d : ℕ} {k M₀ : ℝ} (hk : 0 < k)
    {W₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hW₀_cont : Continuous W₀)
    (hW₀_nn : ∀ x, 0 ≤ W₀ x) (hW₀_le : ∀ x, W₀ x ≤ M₀ ^ (1 / k))
    (y : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun x ↦ |W₀ (x + y) - W₀ x| * vartheta x) volume := by
  have h1k : 0 ≤ (1 / k : ℝ) := by positivity
  have hcont : Continuous (fun x ↦ |W₀ (x + y) - W₀ x| * vartheta x) :=
    ((hW₀_cont.comp (continuous_id.add continuous_const)).sub hW₀_cont).abs.mul
      contDiff_vartheta.continuous
  refine (integrable_vartheta.const_mul (2 * (M₀ ^ (1 / k)))).mono'
    hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  have hnn : 0 ≤ |W₀ (x + y) - W₀ x| * vartheta x :=
    mul_nonneg (abs_nonneg _) (vartheta_pos x).le
  rw [Real.norm_of_nonneg hnn]
  have hbd : |W₀ (x + y) - W₀ x| ≤ 2 * (M₀ ^ (1 / k)) :=
    (abs_sub _ _).trans (by
      rw [abs_of_nonneg (hW₀_nn _), abs_of_nonneg (hW₀_nn _)]
      linarith [hW₀_le (x + y), hW₀_le x])
  exact mul_le_mul_of_nonneg_right hbd (vartheta_pos x).le

/-- **Uniform local `L¹(B_R)` spatial translation bound** `(4.15)` for `W^ε = (V^ε)^(1/k)`:
uniformly for `ε ∈ (0, 1]`, `t ∈ [0, T]`, and `y ∈ ℝ^d`,
`∫_{B_R} |W^ε(x + y, t) - W^ε(x, t)| dx ≤ C_R ‖y‖`. -/
theorem local_spatial_translation_bound {d : ℕ} {k T m₀ M₀ Λ₀ : ℝ}
    (hk : 0 < k) (hT : 0 < T) (hm₀ : 0 < m₀) (hm₀M₀ : m₀ ≤ M₀) (hΛ₀ : 0 ≤ Λ₀) (R : ℝ) :
    ∃ C_R : ℝ, 0 ≤ C_R ∧
      ∀ {ε : ℝ}, ε ∈ Ioc 0 1 → ∀ {V₀ : EuclideanSpace ℝ (Fin d) → ℝ}
        {Vsol : EuclideanSpace ℝ (Fin d) → ℝ → ℝ},
        IsScalarVelocitySol ε k T V₀ Vsol →
        ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ Vsol p.2 p.1)
          (Icc 0 T ×ˢ univ) →
        ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
          deriv (fun s ↦ Vsol p.2 s) p.1) (Icc 0 T ×ˢ univ) →
        (∀ x, ∀ t ∈ Icc 0 T, m₀ ≤ Vsol x t ∧ Vsol x t ≤ M₀) →
        Integrable (fun x ↦ ‖gradient V₀ x‖) volume →
        (∫ x, ‖gradient V₀ x‖ ≤ Λ₀) →
        ∀ (y : EuclideanSpace ℝ (Fin d)), ∀ t ∈ Icc 0 T,
          ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
            |Vsol (x + y) t ^ (1 / k) - Vsol x t ^ (1 / k)| ≤ C_R * ‖y‖ := by
  obtain ⟨C_G, hC_G_nn, hCK⟩ := vartheta_translation_bound (d := d) hk hT hm₀ hm₀M₀
  have hM₀_pos : 0 < M₀ := hm₀.trans_le hm₀M₀
  let R₀ : ℝ := max R 0
  let w_R : ℝ := Real.exp (√(1 + R₀ ^ 2))
  let C_W₀ : ℝ := (1 / k) * max (m₀ ^ (1 / k - 1)) (M₀ ^ (1 / k - 1))
  let C_R : ℝ := w_R * Real.exp (C_G * T) * (C_W₀ * Λ₀)
  have hC_W₀_nn : 0 ≤ C_W₀ :=
    mul_nonneg (by positivity) (le_max_of_le_left (Real.rpow_nonneg hm₀.le _))
  have hC_R_nn : 0 ≤ C_R := mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    (mul_nonneg hC_W₀_nn hΛ₀)
  refine ⟨C_R, hC_R_nn, ?_⟩
  intro ε hε V₀ Vsol hsol hcont_V hcont_Vt hbounds hgrad_int hgrad_le y t ht
  have hT0 : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.mpr hT.le
  have hV₀_eq : V₀ = fun x ↦ Vsol x 0 := funext fun x ↦ (hsol.1 x).symm
  have hV₀_cd : ContDiff ℝ 1 V₀ := by
    rw [hV₀_eq]; exact (hsol.2.1 0 hT0).of_le (by norm_num)
  have hV₀_pos : ∀ x, 0 < V₀ x := fun x ↦ by
    rw [hV₀_eq]; exact hsol.2.2.2.2.1 x 0 hT0
  have hV₀_bd : ∀ x, m₀ ≤ V₀ x ∧ V₀ x ≤ M₀ := fun x ↦ by
    rw [hV₀_eq]; exact hbounds x 0 hT0
  let W₀ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ V₀ x ^ (1 / k)
  have hW₀_cd : ContDiff ℝ 1 W₀ := contDiff_rpow_pos hV₀_cd hV₀_pos (1 / k)
  have hW₀_lint : ∫⁻ x, ‖W₀ (x + y) - W₀ x‖ₑ ≤ ‖y‖ₑ * ∫⁻ x, ‖fderiv ℝ W₀ x‖ₑ := by
    simpa [ENNReal.rpow_one] using
      hW₀_cd.lintegral_enorm_comp_add_sub_rpow_le (mu := volume) le_rfl y
  have hfd_bd : ∀ x, ‖fderiv ℝ W₀ x‖ ≤ C_W₀ * ‖gradient V₀ x‖ := fun x ↦ by
    have hfd : fderiv ℝ W₀ x = ((1 / k) * V₀ x ^ (1 / k - 1)) • fderiv ℝ V₀ x :=
      ((Real.hasDerivAt_rpow_const (p := 1 / k) (Or.inl (hV₀_pos x).ne')).comp_hasFDerivAt x
        ((hV₀_cd.differentiable one_ne_zero x).hasFDerivAt)).fderiv
    have hpow_le : V₀ x ^ (1 / k - 1) ≤ max (m₀ ^ (1 / k - 1)) (M₀ ^ (1 / k - 1)) := by
      by_cases hp : 0 ≤ 1 / k - 1
      · exact (Real.rpow_le_rpow (hV₀_pos x).le (hV₀_bd x).2 hp).trans (le_max_right _ _)
      · exact (Real.rpow_le_rpow_of_nonpos hm₀ (hV₀_bd x).1 (not_le.mp hp).le).trans
          (le_max_left _ _)
    have hc_nn : 0 ≤ (1 / k) * V₀ x ^ (1 / k - 1) :=
      mul_nonneg (by positivity) (Real.rpow_nonneg (hV₀_pos x).le _)
    have hng : ‖fderiv ℝ V₀ x‖ = ‖gradient V₀ x‖ :=
      ((toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.norm_map (fderiv ℝ V₀ x)).symm
    rw [hfd, norm_smul, Real.norm_of_nonneg hc_nn, hng]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le (by positivity))
      (norm_nonneg _)
  have hgrad_lint : ∫⁻ x, ‖fderiv ℝ W₀ x‖ₑ ≤ ENNReal.ofReal (C_W₀ * Λ₀) := by
    have h1 : ∫⁻ x, ‖fderiv ℝ W₀ x‖ₑ ≤ ∫⁻ x, ENNReal.ofReal C_W₀ * ‖gradient V₀ x‖ₑ := by
      refine lintegral_mono fun x ↦ ?_
      rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hC_W₀_nn]
      exact ENNReal.ofReal_le_ofReal (hfd_bd x)
    have h2 : ∫⁻ x, ENNReal.ofReal C_W₀ * ‖gradient V₀ x‖ₑ =
        ENNReal.ofReal C_W₀ * ∫⁻ x, ‖gradient V₀ x‖ₑ := lintegral_const_mul' _ _ (by finiteness)
    have h3 : ∫⁻ x, ‖gradient V₀ x‖ₑ = ENNReal.ofReal (∫ x, ‖gradient V₀ x‖) := by
      rw [ofReal_integral_eq_lintegral_ofReal hgrad_int (ae_of_all _ fun _ ↦ norm_nonneg _)]
      exact lintegral_congr fun x ↦ by rw [ofReal_norm]
    calc ∫⁻ x, ‖fderiv ℝ W₀ x‖ₑ ≤ ENNReal.ofReal C_W₀ * ∫⁻ x, ‖gradient V₀ x‖ₑ := h1.trans_eq h2
      _ = ENNReal.ofReal C_W₀ * ENNReal.ofReal (∫ x, ‖gradient V₀ x‖) := by rw [h3]
      _ ≤ ENNReal.ofReal C_W₀ * ENNReal.ofReal Λ₀ :=
          mul_le_mul_right (ENNReal.ofReal_le_ofReal hgrad_le) _
      _ = ENNReal.ofReal (C_W₀ * Λ₀) := (ENNReal.ofReal_mul hC_W₀_nn).symm
  have hW₀_int : Integrable (fun x ↦ |W₀ (x + y) - W₀ x| * vartheta x) volume :=
    integrable_wDiff_vartheta hk hW₀_cd.continuous
      (fun x ↦ Real.rpow_nonneg (hV₀_pos x).le _)
      (fun x ↦ Real.rpow_le_rpow (hV₀_pos x).le (hV₀_bd x).2 (by positivity)) y
  have h_init_le : ∫ x, |V₀ (x + y) ^ (1 / k) - V₀ x ^ (1 / k)| * vartheta x ≤
      C_W₀ * Λ₀ * ‖y‖ := by
    have h_ofReal : ENNReal.ofReal (∫ x, |W₀ (x + y) - W₀ x| * vartheta x) ≤
        ENNReal.ofReal (C_W₀ * Λ₀ * ‖y‖) := by
      rw [ofReal_integral_eq_lintegral_ofReal hW₀_int
        (ae_of_all _ fun _ ↦ mul_nonneg (abs_nonneg _) (vartheta_pos _).le)]
      have hl : ∫⁻ x, ENNReal.ofReal (|W₀ (x + y) - W₀ x| * vartheta x) ≤
          ∫⁻ x, ‖W₀ (x + y) - W₀ x‖ₑ := lintegral_mono fun x ↦ by
        rw [← Real.norm_eq_abs, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (norm_nonneg _) (vartheta_le_one x))
      have hr : ‖y‖ₑ * ∫⁻ x, ‖fderiv ℝ W₀ x‖ₑ ≤ ENNReal.ofReal (C_W₀ * Λ₀ * ‖y‖) := by
        rw [← ofReal_norm]
        refine (mul_le_mul_right hgrad_lint _).trans_eq ?_
        rw [← ENNReal.ofReal_mul (norm_nonneg y), mul_comm ‖y‖]
      exact (hl.trans hW₀_lint).trans hr
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h_ofReal
  have hck := hCK hε hsol hcont_V hcont_Vt hbounds y t ht
  have hexp_le : Real.exp (C_G * t) ≤ Real.exp (C_G * T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hC_G_nn)
  have h_vartheta_t : ∫ x, |Vsol (x + y) t ^ (1 / k) - Vsol x t ^ (1 / k)| * vartheta x ≤
      Real.exp (C_G * T) * (C_W₀ * Λ₀ * ‖y‖) :=
    hck.trans (mul_le_mul hexp_le h_init_le
      (integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (vartheta_pos _).le)
      (Real.exp_pos _).le)
  have h_wR_ge : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R, 1 ≤ w_R * vartheta x := by
    intro x hx
    have hx_le : ‖x‖ ≤ R₀ := (mem_closedBall_zero_iff.mp hx).trans (le_max_left _ _)
    have hsq_le : √(1 + ‖x‖ ^ 2) ≤ √(1 + R₀ ^ 2) :=
      Real.sqrt_le_sqrt (by nlinarith [norm_nonneg x, le_max_right R 0])
    calc (1 : ℝ) = Real.exp (√(1 + R₀ ^ 2) - √(1 + R₀ ^ 2)) := by simp
      _ ≤ Real.exp (√(1 + R₀ ^ 2) - √(1 + ‖x‖ ^ 2)) := Real.exp_le_exp.mpr (by linarith)
      _ = w_R * vartheta x := by
          rw [vartheta_apply, TauCeti.PDE.japaneseBracket_apply, sub_eq_add_neg, Real.exp_add]
  have hW_t_cont : Continuous (fun x ↦ Vsol x t ^ (1 / k)) :=
    (contDiff_rpow_pos (hsol.2.1 t ht) (fun x ↦ hsol.2.2.2.2.1 x t ht) (1 / k)).continuous
  have hdiff_cont : Continuous (fun x ↦ |Vsol (x + y) t ^ (1 / k) - Vsol x t ^ (1 / k)|) :=
    ((hW_t_cont.comp (continuous_id.add continuous_const)).sub hW_t_cont).abs
  have hint_lhs : IntegrableOn (fun x ↦ |Vsol (x + y) t ^ (1 / k) - Vsol x t ^ (1 / k)|)
      (closedBall (0 : EuclideanSpace ℝ (Fin d)) R) volume :=
    hdiff_cont.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)
  have hint_rhs : Integrable (fun x ↦ w_R * (|Vsol (x + y) t ^ (1 / k) - Vsol x t ^ (1 / k)| *
      vartheta x)) volume :=
    (integrable_wDiff_vartheta hk hW_t_cont
      (fun x ↦ Real.rpow_nonneg (hsol.2.2.2.2.1 x t ht).le _)
      (fun x ↦ Real.rpow_le_rpow (hsol.2.2.2.2.1 x t ht).le (hbounds x t ht).2 (by positivity))
      y).const_mul w_R
  calc ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
        |Vsol (x + y) t ^ (1 / k) - Vsol x t ^ (1 / k)|
      ≤ ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
          w_R * (|Vsol (x + y) t ^ (1 / k) - Vsol x t ^ (1 / k)| * vartheta x) := by
        refine setIntegral_mono_on hint_lhs hint_rhs.integrableOn measurableSet_closedBall
          fun x hx ↦ ?_
        calc |Vsol (x + y) t ^ (1 / k) - Vsol x t ^ (1 / k)|
            = |Vsol (x + y) t ^ (1 / k) - Vsol x t ^ (1 / k)| * 1 := (mul_one _).symm
          _ ≤ |Vsol (x + y) t ^ (1 / k) - Vsol x t ^ (1 / k)| * (w_R * vartheta x) :=
              mul_le_mul_of_nonneg_left (h_wR_ge x hx) (abs_nonneg _)
          _ = w_R * (|Vsol (x + y) t ^ (1 / k) - Vsol x t ^ (1 / k)| * vartheta x) := by ring
    _ ≤ ∫ x, w_R * (|Vsol (x + y) t ^ (1 / k) - Vsol x t ^ (1 / k)| * vartheta x) :=
        setIntegral_le_integral hint_rhs (ae_of_all _ fun _ ↦
          mul_nonneg (Real.exp_pos _).le (mul_nonneg (abs_nonneg _) (vartheta_pos _).le))
    _ = w_R * ∫ x, |Vsol (x + y) t ^ (1 / k) - Vsol x t ^ (1 / k)| * vartheta x :=
        integral_const_mul _ _
    _ ≤ w_R * (Real.exp (C_G * T) * (C_W₀ * Λ₀ * ‖y‖)) :=
        mul_le_mul_of_nonneg_left h_vartheta_t (Real.exp_pos _).le
    _ = C_R * ‖y‖ := by dsimp only [C_R]; ring

end SpatialTranslation

/-! ### 2. Mollification and Uniform Time Translation Estimate `(4.17)-(4.21)` -/

section TimeTranslation

private lemma coordPartial_const_mul {d : ℕ} (j : Fin d) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (a : ℝ) (x : EuclideanSpace ℝ (Fin d)) (hf : DifferentiableAt ℝ f x) :
    coordPartial j (fun z ↦ a * f z) x = a * coordPartial j f x := by
  rw [coordPartial_apply, coordPartial_apply, (hf.hasFDerivAt.const_mul a).fderiv]; simp

private lemma coordPartial_sub_smul {d : ℕ} (j : Fin d) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (c : ℝ) (x u : EuclideanSpace ℝ (Fin d)) (hf : DifferentiableAt ℝ f (x - c • u)) :
    coordPartial j (fun z ↦ f (x - c • z)) u = (-c) * coordPartial j f (x - c • u) := by
  have heq : (fun z ↦ f (x - c • z)) = fun z ↦ (fun y ↦ f (y + x)) ((-c) • z) := by
    ext z; dsimp only; rw [neg_smul, neg_add_eq_sub]
  have hpt : (-c) • u + x = x - c • u := by rw [neg_smul, neg_add_eq_sub]
  have hdiff : DifferentiableAt ℝ (fun y ↦ f (y + x)) ((-c) • u) := by
    have hcomp : (fun y ↦ f (y + x)) = f ∘ (· + x) := rfl
    rw [hcomp]
    exact (hpt ▸ hf).comp ((-c) • u) (differentiableAt_id.add_const x)
  rw [heq, coordPartial_comp_smul j (-c) u hdiff, coordPartial_comp_add_right j (hpt ▸ hf), hpt]

private lemma laplacian_sub_smul {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 2 f) (c : ℝ) (x u : EuclideanSpace ℝ (Fin d)) :
    Laplacian.laplacian (fun z ↦ f (x - c • z)) u = c ^ 2 * Laplacian.laplacian f (x - c • u) := by
  have hcd : ContDiff ℝ 2 (fun z ↦ f (x - c • z)) :=
    hf.comp (contDiff_const.sub (contDiff_id.const_smul c))
  rw [laplacian_eq_sum_coordPartial hcd u, laplacian_eq_sum_coordPartial hf (x - c • u),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hfn : coordPartial j (fun z ↦ f (x - c • z)) =
      fun z ↦ (-c) * coordPartial j f (x - c • z) := funext fun z ↦
    coordPartial_sub_smul j c x z ((hf.differentiable (by norm_num)) (x - c • z))
  have hdf : ContDiff ℝ 1 (coordPartial j f) := contDiff_coordPartial_of_two hf j
  have hdg : DifferentiableAt ℝ (fun z ↦ coordPartial j f (x - c • z)) u :=
    ((hdf.differentiable one_ne_zero) (x - c • u)).comp u
      ((differentiableAt_const x).sub ((differentiableAt_const c).smul differentiableAt_id))
  rw [hfn, coordPartial_const_mul j (-c) u hdg,
    coordPartial_sub_smul j c x u ((hdf.differentiable one_ne_zero) (x - c • u))]
  ring

private lemma moll_time_slice_bound {d : ℕ} {ε k T M₀ : ℝ} (hk : 0 < k) (hε : ε ∈ Ioc 0 1)
    (hm₀_pos : 0 < M₀) (ρ : EuclideanSpace ℝ (Fin d) → ℝ) (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_supp : HasCompactSupport ρ)
    {V₀ : EuclideanSpace ℝ (Fin d) → ℝ} {Vsol : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hsol : IsScalarVelocitySol ε k T V₀ Vsol)
    (hbounds : ∀ x, ∀ t ∈ Icc 0 T, Vsol x t ≤ M₀)
    {h : ℝ} (hh : 0 < h) (x : EuclideanSpace ℝ (Fin d)) {s : ℝ} (hs : s ∈ Icc 0 T) :
    let W := fun y r ↦ Vsol y r ^ (1 / k)
    let M_pow := M₀ ^ ((k + 1) / k)
    let I_dρ := ∑ j : Fin d, ∫ u, |coordPartial j ρ u|
    let I_Δρ := ∫ u, |Laplacian.laplacian ρ u|
    |∫ u, ρ u * deriv (fun r ↦ W (x - h • u) r) s| ≤
      (M_pow * I_dρ + (k / (k + 1)) * M_pow * I_Δρ) * (h⁻¹ + (h ^ 2)⁻¹) := by
  intro W M_pow I_dρ I_Δρ
  have hρ1 : ContDiff ℝ 1 ρ := hρ_cd.of_le (by simp)
  have hρ2 : ContDiff ℝ 2 ρ := hρ_cd.of_le (by simp)
  have hV_cd2 : ContDiff ℝ 2 (fun y ↦ Vsol y s) := hsol.2.1 s hs
  have hV_pos : ∀ y, 0 < Vsol y s := fun y ↦ hsol.2.2.2.2.1 y s hs
  have hW_cd2 : ContDiff ℝ 2 (fun y ↦ W y s) := contDiff_rpow_pos hV_cd2 hV_pos (1 / k)
  have hW_pos : ∀ y, 0 < W y s := fun y ↦ Real.rpow_pos_of_pos (hV_pos y) _
  have hF_cd1 : ContDiff ℝ 1 (fun y ↦ F_scalar k (W y s)) := by
    simp_rw [F_scalar_apply]
    exact contDiff_rpow_pos (hW_cd2.of_le (by norm_num)) hW_pos (k + 1)
  have hB_cd2 : ContDiff ℝ 2 (fun y ↦ B_scalar k (W y s)) := by
    simp_rw [B_scalar_apply]
    exact contDiff_const.mul (contDiff_rpow_pos hW_cd2 hW_pos (k + 1))
  let f_u : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ F_scalar k (W (x - h • u) s)
  let b_u : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ B_scalar k (W (x - h • u) s)
  have haff : ContDiff ℝ 2 (fun u : EuclideanSpace ℝ (Fin d) ↦ x - h • u) :=
    contDiff_const.sub (contDiff_id.const_smul h)
  have hf_cd1 : ContDiff ℝ 1 f_u := hF_cd1.comp (haff.of_le (by norm_num))
  have hb_cd2 : ContDiff ℝ 2 b_u := hB_cd2.comp haff
  have hW_le : ∀ y, W y s ^ (k + 1) ≤ M_pow := fun y ↦ by
    have h1 : W y s ≤ M₀ ^ (1 / k) :=
      Real.rpow_le_rpow (hV_pos y).le (hbounds y s hs) (by positivity)
    have h2 : W y s ^ (k + 1) ≤ (M₀ ^ (1 / k)) ^ (k + 1) :=
      Real.rpow_le_rpow (hW_pos y).le h1 (by positivity)
    rwa [← Real.rpow_mul hm₀_pos.le, show (1 / k) * (k + 1) = (k + 1) / k by ring] at h2
  have hconv_j : ∀ j : Fin d,
      |∫ u, ρ u * (-coordPartial j (fun y ↦ F_scalar k (W y s)) (x - h • u))| ≤
        h⁻¹ * (M_pow * ∫ u, |coordPartial j ρ u|) := fun j ↦ by
    have hpt : (fun u ↦ ρ u * (-coordPartial j (fun y ↦ F_scalar k (W y s)) (x - h • u))) =
        fun u ↦ h⁻¹ * (ρ u * coordPartial j f_u u) := funext fun u ↦ by
      have hcp := coordPartial_sub_smul j h x u ((hF_cd1.differentiable one_ne_zero) (x - h • u))
      change ρ u * (-coordPartial j (fun y ↦ F_scalar k (W y s)) (x - h • u)) =
        h⁻¹ * (ρ u * coordPartial j f_u u)
      rw [hcp]; field_simp [hh.ne']
    rw [hpt, integral_const_mul, integral_mul_coordPartial_eq_neg j hρ1 hρ_supp hf_cd1,
      abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hh)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hh).le
    have hint1 : Integrable (fun u ↦ coordPartial j ρ u * f_u u) :=
      ((continuous_coordPartial hρ1 j).mul hf_cd1.continuous).integrable_of_hasCompactSupport
        (hasCompactSupport_coordPartial hρ_supp j).mul_right
    have hint2 : Integrable (fun u ↦ |coordPartial j ρ u| * M_pow) :=
      ((continuous_coordPartial hρ1 j).abs.mul continuous_const).integrable_of_hasCompactSupport
        (hasCompactSupport_coordPartial hρ_supp j).abs.mul_right
    calc |∫ u, coordPartial j ρ u * f_u u|
        ≤ ∫ u, |coordPartial j ρ u * f_u u| := abs_integral_le_integral_abs
      _ ≤ ∫ u, |coordPartial j ρ u| * M_pow := by
          refine integral_mono hint1.abs hint2 fun u ↦ ?_
          rw [abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          dsimp only [f_u]
          rw [F_scalar_apply, abs_of_pos (Real.rpow_pos_of_pos (hW_pos _) _)]
          exact hW_le _
      _ = M_pow * ∫ u, |coordPartial j ρ u| := by rw [integral_mul_const, mul_comm]
  have hdiff_bd :
      |ε * ∫ u, ρ u * Laplacian.laplacian (fun y ↦ B_scalar k (W y s)) (x - h • u)| ≤
        (h ^ 2)⁻¹ * ((k / (k + 1)) * M_pow * I_Δρ) := by
    have hpt : (fun u ↦ ρ u * Laplacian.laplacian (fun y ↦ B_scalar k (W y s)) (x - h • u)) =
        fun u ↦ (h ^ 2)⁻¹ * (Laplacian.laplacian b_u u * ρ u) := funext fun u ↦ by
      rw [laplacian_sub_smul hB_cd2 h x u]
      have hh2 : h ^ 2 ≠ 0 := pow_ne_zero 2 hh.ne'
      field_simp [hh2]
    rw [hpt, integral_const_mul, integral_laplacian_mul_eq hb_cd2 hρ2 hρ_supp, abs_mul,
      abs_of_pos hε.1, abs_mul, abs_of_pos (inv_pos.mpr (pow_pos hh 2))]
    have hint1 : Integrable (fun u ↦ b_u u * Laplacian.laplacian ρ u) :=
      (hb_cd2.continuous.mul hρ2.continuous_laplacian).integrable_of_hasCompactSupport
        (hasCompactSupport_laplacian hρ2 hρ_supp).mul_left
    have hint2 : Integrable (fun u ↦ ((k / (k + 1)) * M_pow) * |Laplacian.laplacian ρ u|) :=
      (continuous_const.mul hρ2.continuous_laplacian.abs).integrable_of_hasCompactSupport
        (hasCompactSupport_laplacian hρ2 hρ_supp).abs.mul_left
    have hint_le : |∫ u, b_u u * Laplacian.laplacian ρ u| ≤
        (k / (k + 1)) * M_pow * I_Δρ := by
      calc |∫ u, b_u u * Laplacian.laplacian ρ u|
          ≤ ∫ u, |b_u u * Laplacian.laplacian ρ u| := abs_integral_le_integral_abs
        _ ≤ ∫ u, ((k / (k + 1)) * M_pow) * |Laplacian.laplacian ρ u| := by
            refine integral_mono hint1.abs hint2 fun u ↦ ?_
            rw [abs_mul]; refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
            dsimp only [b_u]
            rw [B_scalar_apply, abs_mul, abs_of_pos (by positivity : 0 < k / (k + 1)),
              abs_of_pos (Real.rpow_pos_of_pos (hW_pos _) _)]
            exact mul_le_mul_of_nonneg_left (hW_le _) (by positivity)
        _ = (k / (k + 1)) * M_pow * I_Δρ := integral_const_mul _ _
    have h1 : (h ^ 2)⁻¹ * |∫ u, b_u u * Laplacian.laplacian ρ u| ≤
        (h ^ 2)⁻¹ * ((k / (k + 1)) * M_pow * I_Δρ) :=
      mul_le_mul_of_nonneg_left hint_le (by positivity)
    exact (mul_le_mul_of_nonneg_right hε.2 (by positivity)).trans (by simpa using h1)
  have hF_int : ∀ j : Fin d,
      Integrable (fun u ↦ ρ u * (-coordPartial j (fun y ↦ F_scalar k (W y s)) (x - h • u))) :=
    fun j ↦ (hρ1.continuous.mul ((continuous_coordPartial hF_cd1 j).comp
      haff.continuous).neg).integrable_of_hasCompactSupport hρ_supp.mul_right
  have hB_int : Integrable
      (fun u ↦ ε * (ρ u * Laplacian.laplacian (fun y ↦ B_scalar k (W y s)) (x - h • u))) :=
    (continuous_const.mul (hρ1.continuous.mul (hB_cd2.continuous_laplacian.comp
      haff.continuous))).integrable_of_hasCompactSupport hρ_supp.mul_right.mul_left
  have hpde_eq : (fun u ↦ ρ u * deriv (fun r ↦ W (x - h • u) r) s) =
      fun u ↦ (∑ j : Fin d, ρ u * (-coordPartial j (fun y ↦ F_scalar k (W y s)) (x - h • u))) +
        ε * (ρ u * Laplacian.laplacian (fun y ↦ B_scalar k (W y s)) (x - h • u)) :=
      funext fun u ↦ by
    have hp := W_pde_identity hk hsol (x - h • u) hs
    dsimp only at hp
    have hdt : deriv (fun r ↦ W (x - h • u) r) s =
        -∑ j : Fin d, coordPartial j (fun y ↦ F_scalar k (W y s)) (x - h • u) +
          ε * Laplacian.laplacian (fun y ↦ B_scalar k (W y s)) (x - h • u) := by
      linarith
    rw [hdt, mul_add, ← Finset.sum_neg_distrib, Finset.mul_sum]; ring
  rw [hpde_eq, integral_add (integrable_finsetSum _ fun j _ ↦ hF_int j) hB_int,
    integral_finsetSum _ fun j _ ↦ hF_int j, integral_const_mul]
  have hsum_bd : |∑ j : Fin d, ∫ u, ρ u * (-coordPartial j (fun y ↦ F_scalar k (W y s))
      (x - h • u))| ≤ h⁻¹ * (M_pow * I_dρ) := by
    calc |∑ j : Fin d, _| ≤ ∑ j : Fin d, |∫ u, ρ u *
          (-coordPartial j (fun y ↦ F_scalar k (W y s)) (x - h • u))| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin d, h⁻¹ * (M_pow * ∫ u, |coordPartial j ρ u|) :=
          Finset.sum_le_sum fun j _ ↦ hconv_j j
      _ = h⁻¹ * (M_pow * I_dρ) := by
          simp_rw [← Finset.mul_sum, I_dρ]
  have htri := (abs_add_le _ _).trans (add_le_add hsum_bd hdiff_bd)
  refine htri.trans ?_
  have hnn1 : 0 ≤ M_pow * I_dρ := mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
  have hnn2 : 0 ≤ (k / (k + 1)) * M_pow * I_Δρ :=
    mul_nonneg (mul_nonneg (by positivity) (by positivity)) (integral_nonneg fun _ ↦ abs_nonneg _)
  nlinarith [inv_pos.mpr hh, inv_pos.mpr (pow_pos hh 2)]

/-- **Uniform local `L¹(B_R)` time equicontinuity** `(4.17)-(4.21)` for `W^ε = (V^ε)^(1/k)`:
for `ε ∈ (0, 1]`, `0 ≤ t ≤ t + τ ≤ T`, and `τ ∈ (0, 1]`,
`∫_{B_R} |W^ε(x, t + τ) - W^ε(x, t)| dx ≤ C_R' τ^(1/3)`. -/
theorem time_translation_bound {d : ℕ} {k T m₀ M₀ Λ₀ : ℝ}
    (hk : 0 < k) (hT : 0 < T) (hm₀ : 0 < m₀) (hm₀M₀ : m₀ ≤ M₀) (hΛ₀ : 0 ≤ Λ₀) (R : ℝ) :
    ∃ C_R : ℝ, 0 ≤ C_R ∧
      ∀ {ε : ℝ}, ε ∈ Ioc 0 1 → ∀ {V₀ : EuclideanSpace ℝ (Fin d) → ℝ}
        {Vsol : EuclideanSpace ℝ (Fin d) → ℝ → ℝ},
        IsScalarVelocitySol ε k T V₀ Vsol →
        ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ Vsol p.2 p.1)
          (Icc 0 T ×ˢ univ) →
        ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
          deriv (fun s ↦ Vsol p.2 s) p.1) (Icc 0 T ×ˢ univ) →
        (∀ x, ∀ t ∈ Icc 0 T, m₀ ≤ Vsol x t ∧ Vsol x t ≤ M₀) →
        Integrable (fun x ↦ ‖gradient V₀ x‖) volume →
        (∫ x, ‖gradient V₀ x‖ ≤ Λ₀) →
        ∀ {t τ : ℝ}, 0 ≤ t → τ ∈ Ioc 0 1 → t + τ ≤ T →
          ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
            |Vsol x (t + τ) ^ (1 / k) - Vsol x t ^ (1 / k)| ≤ C_R * τ ^ (1 / 3 : ℝ) := by
  obtain ⟨C_S, hC_S_nn, hspat⟩ := local_spatial_translation_bound (d := d) hk hT hm₀ hm₀M₀ hΛ₀ R
  have hM₀_pos : 0 < M₀ := hm₀.trans_le hm₀M₀
  let b_m : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let ρ : EuclideanSpace ℝ (Fin d) → ℝ := b_m.normed volume
  have hρ_nn : ∀ u, 0 ≤ ρ u := b_m.nonneg_normed
  have hρ_cd : ContDiff ℝ ∞ ρ := b_m.contDiff_normed
  have hρ_supp : HasCompactSupport ρ := b_m.hasCompactSupport_normed
  have hρ_int1 : ∫ u, ρ u = 1 := b_m.integral_normed
  have hρ_ball : ∀ u ∉ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, ρ u = 0 := fun u hu ↦ by
    have hnot : u ∉ tsupport ρ := by rwa [b_m.tsupport_normed_eq]
    exact image_eq_zero_of_notMem_tsupport hnot
  let K_R : Set (EuclideanSpace ℝ (Fin d)) := closedBall 0 R
  let K_1 : Set (EuclideanSpace ℝ (Fin d)) := closedBall 0 1
  let I_dρ : ℝ := ∑ j : Fin d, ∫ u, |coordPartial j ρ u|
  let I_Δρ : ℝ := ∫ u, |Laplacian.laplacian ρ u|
  let V_ball : ℝ := volume.real K_R
  let M_pow : ℝ := M₀ ^ ((k + 1) / k)
  let C_pde : ℝ := M_pow * I_dρ + (k / (k + 1)) * M_pow * I_Δρ
  let C_R : ℝ := 2 * C_S + 2 * V_ball * C_pde
  have hI_dρ_nn : 0 ≤ I_dρ := Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ abs_nonneg _
  have hI_Δρ_nn : 0 ≤ I_Δρ := integral_nonneg fun _ ↦ abs_nonneg _
  have hC_pde_nn : 0 ≤ C_pde :=
    add_nonneg (mul_nonneg (by positivity) hI_dρ_nn) (mul_nonneg (by positivity) hI_Δρ_nn)
  have hC_R_nn : 0 ≤ C_R := add_nonneg (by positivity) (mul_nonneg (by positivity) hC_pde_nn)
  refine ⟨C_R, hC_R_nn, ?_⟩
  intro ε hε V₀ Vsol hsol hcont_V hcont_Vt hbounds hgrad_int hgrad_le t τ ht0 hτ htτT
  let h : ℝ := τ ^ (1 / 3 : ℝ)
  have hh_pos : 0 < h := Real.rpow_pos_of_pos hτ.1 _
  have hh_le_one : h ≤ 1 := Real.rpow_le_one hτ.1.le hτ.2 (by positivity)
  have hh_cube : h ^ 3 = τ := by
    dsimp only [h]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hτ.1.le]
    norm_num
  let W : EuclideanSpace ℝ (Fin d) → ℝ → ℝ := fun y s ↦ Vsol y s ^ (1 / k)
  let W_h : EuclideanSpace ℝ (Fin d) → ℝ → ℝ := fun x s ↦ ∫ u, ρ u * W (x - h • u) s
  have hW_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ W p.2 p.1)
      (Icc 0 T ×ˢ univ) :=
    hcont_V.rpow_const fun p hp ↦ Or.inl (hsol.2.2.2.2.1 p.2 p.1 hp.1).ne'
  have hW_dt_cont : ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ deriv (fun r ↦ W p.2 r) p.1)
      (Icc 0 T ×ˢ univ) := by
    have hdt : Set.EqOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ deriv (fun r ↦ W p.2 r) p.1)
        (fun p ↦ (1 / k) * Vsol p.2 p.1 ^ (1 / k - 1) * deriv (fun r ↦ Vsol p.2 r) p.1)
        (Icc 0 T ×ˢ univ) := fun p hp ↦
      ((Real.hasDerivAt_rpow_const (p := 1 / k) (Or.inl (hsol.2.2.2.2.1 p.2 p.1 hp.1).ne')).comp
        p.1 (hsol.2.2.2.1 p.2 p.1 hp.1).hasDerivAt).deriv
    refine ContinuousOn.congr ?_ hdt
    exact (continuousOn_const.mul (hcont_V.rpow_const fun p hp ↦
      Or.inl (hsol.2.2.2.2.1 p.2 p.1 hp.1).ne')).mul hcont_Vt
  have hWh_cont : ∀ {s : ℝ}, s ∈ Icc 0 T → Continuous (fun x ↦ W_h x s) := fun {s} hs ↦ by
    have hWs_cont : Continuous (fun y ↦ W y s) :=
      (contDiff_rpow_pos (hsol.2.1 s hs) (fun y ↦ hsol.2.2.2.2.1 y s hs) (1 / k)).continuous
    obtain ⟨M_wh, hM_wh⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).bddAbove_image
      (hρ_cd.continuous.norm.continuousOn)
    have hbd_wh : ∀ x u, ‖ρ u * W (x - h • u) s‖ ≤ (max M_wh 0) * (M₀ ^ (1 / k)) := fun x u ↦ by
      rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (hsol.2.2.2.2.1 _ s hs).le _)]
      have hWle : W (x - h • u) s ≤ M₀ ^ (1 / k) :=
        Real.rpow_le_rpow (hsol.2.2.2.2.1 _ s hs).le (hbounds _ s hs).2 (by positivity)
      by_cases hu : u ∈ K_1
      · have hρle : ‖ρ u‖ ≤ max M_wh 0 := (hM_wh ⟨u, hu, rfl⟩).trans (le_max_left _ _)
        exact mul_le_mul hρle hWle
          (Real.rpow_nonneg (hsol.2.2.2.2.1 _ s hs).le _) (le_max_right _ _)
      · rw [hρ_ball u hu, norm_zero, zero_mul]
        exact mul_nonneg (le_max_right _ _) (Real.rpow_nonneg hM₀_pos.le _)
    have hK1_fin : IsFiniteMeasure (volume.restrict K_1) :=
      ⟨by simpa [Measure.restrict_apply_univ] using (isCompact_closedBall (0 : _) 1).measure_lt_top⟩
    have hcont_set : Continuous (fun x ↦ ∫ u in K_1, ρ u * W (x - h • u) s) :=
      continuous_of_dominated (μ := volume.restrict K_1)
        (bound := fun _ ↦ (max M_wh 0) * (M₀ ^ (1 / k)))
        (fun x ↦ (hρ_cd.continuous.mul (hWs_cont.comp (f := fun u ↦ x - h • u)
          (continuous_const.sub
            (continuous_id.const_smul h)))).aestronglyMeasurable.restrict)
        (fun x ↦ ae_of_all _ (hbd_wh x)) (integrable_const _)
        (ae_of_all _ fun u ↦ continuous_const.mul
          (hWs_cont.comp (f := fun x ↦ x - h • u) (continuous_id.sub continuous_const)))
    refine hcont_set.congr fun x ↦ ?_
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu ↦ by simp [hρ_ball u hu]
  have hspat_err : ∀ {s : ℝ}, s ∈ Icc 0 T →
      ∫ x in K_R, |W_h x s - W x s| ≤ C_S * h := fun {s} hs ↦ by
    have hWs_cont : Continuous (fun y ↦ W y s) :=
      (contDiff_rpow_pos (hsol.2.1 s hs) (fun y ↦ hsol.2.2.2.2.1 y s hs) (1 / k)).continuous
    have h_pt : ∀ x, |W_h x s - W x s| ≤ ∫ u, ρ u * |W (x - h • u) s - W x s| := fun x ↦ by
      have hi1 : Integrable (fun u ↦ ρ u * W (x - h • u) s) :=
        (hρ_cd.continuous.mul (hWs_cont.comp (f := fun u ↦ x - h • u)
          (continuous_const.sub (continuous_id.const_smul h)))).integrable_of_hasCompactSupport
          hρ_supp.mul_right
      have hi2 : Integrable (fun u ↦ ρ u * W x s) :=
        (hρ_cd.continuous.mul continuous_const).integrable_of_hasCompactSupport hρ_supp.mul_right
      have hsub : W_h x s - W x s = ∫ u, ρ u * (W (x - h • u) s - W x s) := by
        dsimp only [W_h]
        have hwx : W x s = ∫ u, ρ u * W x s := by rw [integral_mul_const, hρ_int1, one_mul]
        conv_lhs => rw [hwx, ← integral_sub hi1 hi2]
        exact integral_congr_ae (ae_of_all _ fun u ↦ by dsimp only; rw [mul_sub])
      rw [hsub]
      calc |∫ u, ρ u * (W (x - h • u) s - W x s)|
          ≤ ∫ u, |ρ u * (W (x - h • u) s - W x s)| := abs_integral_le_integral_abs
        _ = ∫ u, ρ u * |W (x - h • u) s - W x s| :=
            integral_congr_ae (ae_of_all _ fun u ↦ by
              dsimp only; rw [abs_mul, abs_of_nonneg (hρ_nn u)])
    have hint_lhs : IntegrableOn (fun x ↦ |W_h x s - W x s|) K_R volume :=
      ((hWh_cont hs).sub hWs_cont).abs.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)
    let F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
      fun p ↦ ρ p.2 * |W (p.1 - h • p.2) s - W p.1 s|
    have hF_cont : Continuous F :=
      (hρ_cd.continuous.comp continuous_snd).mul
        (((hWs_cont.comp (f := fun p ↦ p.1 - h • p.2)
            (continuous_fst.sub (continuous_snd.const_smul h))).sub
          (hWs_cont.comp (f := Prod.fst) continuous_fst)).abs)
    have hF_int : Integrable F ((volume.restrict K_R).prod (volume.restrict K_1)) := by
      have h1 := hF_cont.continuousOn.integrableOn_compact (μ := (volume : Measure _))
        ((isCompact_closedBall (0 : _) R).prod (isCompact_closedBall (0 : _) 1))
      rwa [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h1
    have hswap : ∫ x in K_R, ∫ u, F (x, u) = ∫ u in K_1, ∫ x in K_R, F (x, u) := by
      have hset : ∫ x in K_R, ∫ u, F (x, u) = ∫ x in K_R, ∫ u in K_1, F (x, u) :=
        setIntegral_congr_fun measurableSet_closedBall fun x _ ↦
          (setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu ↦ by
            simp [F, hρ_ball u hu]).symm
      rw [hset]
      exact (integral_prod F hF_int).symm.trans (integral_prod_symm F hF_int)
    have hint_rhs : IntegrableOn (fun x ↦ ∫ u, F (x, u)) K_R volume := by
      have h1 := hF_int.integral_prod_left
      refine h1.congr (ae_of_all _ fun x ↦ ?_)
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu ↦ by simp [F, hρ_ball u hu]
    calc ∫ x in K_R, |W_h x s - W x s|
        ≤ ∫ x in K_R, ∫ u, F (x, u) :=
          setIntegral_mono_on hint_lhs hint_rhs measurableSet_closedBall fun x _ ↦ h_pt x
      _ = ∫ u in K_1, ∫ x in K_R, F (x, u) := hswap
      _ ≤ ∫ u in K_1, ρ u * (C_S * h) := by
          refine setIntegral_mono_on ?_
            ((hρ_cd.continuous.mul continuous_const).continuousOn.integrableOn_compact
              (isCompact_closedBall 0 1)) measurableSet_closedBall fun u hu ↦ ?_
          · exact hF_int.integral_prod_right
          · have hpull : ∫ x in K_R, F (x, u) =
                ρ u * ∫ x in K_R, |W (x + (-h • u)) s - W x s| := by
              change ∫ x in K_R, ρ u * |W (x - h • u) s - W x s| = _
              rw [integral_const_mul]
              congr 1; refine setIntegral_congr_fun measurableSet_closedBall fun x _ ↦ ?_
              simp only [neg_smul, sub_eq_add_neg]
            rw [hpull]
            refine mul_le_mul_of_nonneg_left ?_ (hρ_nn u)
            have hnorm_le : ‖-h • u‖ ≤ h := by
              rw [neg_smul, norm_neg, norm_smul, Real.norm_of_nonneg hh_pos.le]
              exact mul_le_of_le_one_right hh_pos.le (mem_closedBall_zero_iff.mp hu)
            exact (hspat hε hsol hcont_V hcont_Vt hbounds hgrad_int hgrad_le (-h • u) s hs).trans
              (mul_le_mul_of_nonneg_left hnorm_le hC_S_nn)
      _ = C_S * h := by
          rw [integral_mul_const, setIntegral_eq_integral_of_forall_compl_eq_zero
            (fun u hu ↦ hρ_ball u hu), hρ_int1, one_mul]
  have hWh_time : ∀ x : EuclideanSpace ℝ (Fin d),
      |W_h x (t + τ) - W_h x t| ≤ τ * (C_pde * (h⁻¹ + (h ^ 2)⁻¹)) := fun x ↦ by
    have hIcc_sub : Icc t (t + τ) ⊆ Icc 0 T := Icc_subset_Icc ht0 htτT
    let g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
      fun s u ↦ ρ u * deriv (fun r ↦ W (x - h • u) r) s
    have hg_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ g p.1 p.2)
        (Icc t (t + τ) ×ˢ univ) := by
      have h1 : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ ρ p.2)
          (Icc t (t + τ) ×ˢ univ) := (hρ_cd.continuous.comp continuous_snd).continuousOn
      have h2 : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
          deriv (fun r ↦ W (x - h • p.2) r) p.1) (Icc t (t + τ) ×ˢ univ) :=
        hW_dt_cont.comp (f := fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ (p.1, x - h • p.2))
          (continuous_fst.prodMk
            (continuous_const.sub (continuous_snd.const_smul h))).continuousOn
          fun p hp ↦ ⟨hIcc_sub hp.1, mem_univ _⟩
      exact h1.mul h2
    have hg_supp : ∀ s ∈ Icc t (t + τ), ∀ u ∉ K_1, g s u = 0 := fun _ _ u hu ↦ by
      simp [g, hρ_ball u hu]
    have hftc : ∀ u, ρ u * (W (x - h • u) (t + τ) - W (x - h • u) t) =
        ∫ s in t..(t + τ), g s u := fun u ↦ by
      have hc : ContinuousOn (fun s ↦ ρ u * W (x - h • u) s) (Icc t (t + τ)) :=
        continuousOn_const.mul ((hW_cont.mono (prod_mono hIcc_sub le_rfl)).comp
          (f := fun s : ℝ ↦ (s, x - h • u))
          (continuous_id.prodMk continuous_const).continuousOn fun s hs ↦ ⟨hs, mem_univ _⟩)
      have hd : ∀ s ∈ Ioo t (t + τ),
          HasDerivAt (fun r ↦ ρ u * W (x - h • u) r) (g s u) s := fun s hs ↦ by
        have hsT : s ∈ Icc 0 T := hIcc_sub (Ioo_subset_Icc_self hs)
        have hW_d : DifferentiableAt ℝ (fun r ↦ W (x - h • u) r) s :=
          ((Real.hasDerivAt_rpow_const (p := 1 / k)
            (Or.inl (hsol.2.2.2.2.1 (x - h • u) s hsT).ne')).comp s
            (hsol.2.2.2.1 (x - h • u) s hsT).hasDerivAt).differentiableAt
        exact (hW_d.hasDerivAt.const_mul (ρ u))
      have hi : IntervalIntegrable (fun s ↦ g s u) volume t (t + τ) :=
        (hg_cont.comp (f := fun s : ℝ ↦ (s, u))
          (continuous_id.prodMk continuous_const).continuousOn
          fun s hs ↦ ⟨hs, mem_univ _⟩).intervalIntegrable_of_Icc (by linarith [hτ.1])
      rw [mul_sub, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith [hτ.1])
        hc hd hi]
    have hi_end : ∀ s ∈ Icc 0 T, Integrable (fun u ↦ ρ u * W (x - h • u) s) := fun s hs ↦
      (hρ_cd.continuous.mul (((contDiff_rpow_pos (hsol.2.1 s hs)
        (fun y ↦ hsol.2.2.2.2.1 y s hs) (1 / k)).continuous).comp (f := fun u ↦ x - h • u)
        (continuous_const.sub (continuous_id.const_smul h)))).integrable_of_hasCompactSupport
        hρ_supp.mul_right
    have hdiff_eq : W_h x (t + τ) - W_h x t = ∫ s in t..(t + τ), ∫ u, g s u := by
      dsimp only [W_h]
      rw [← integral_sub (hi_end (t + τ) ⟨by linarith [hτ.1], htτT⟩)
        (hi_end t ⟨ht0, by linarith [hτ.1]⟩)]
      simp_rw [← mul_sub, hftc]
      exact (integral_intervalIntegral_swap_Icc (by linarith [hτ.1])
        (isCompact_closedBall 0 1) hg_cont hg_supp).symm
    rw [hdiff_eq]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := t) (b := t + τ)
      (f := fun s ↦ ∫ u, g s u) (C := C_pde * (h⁻¹ + (h ^ 2)⁻¹)) fun s hs ↦ by
        rw [uIoc_of_le (by linarith [hτ.1])] at hs
        dsimp only [C_pde, M_pow, I_dρ, I_Δρ, g]
        rw [Real.norm_eq_abs]
        exact moll_time_slice_bound hk hε hM₀_pos ρ hρ_cd hρ_supp hsol
          (fun y r hr ↦ (hbounds y r hr).2) hh_pos x (hIcc_sub ⟨hs.1.le, hs.2⟩)
    simpa [Real.norm_eq_abs, abs_of_pos hτ.1, mul_comm] using hbd
  have hint_tτ : IntegrableOn (fun x ↦ |W x (t + τ) - W_h x (t + τ)|) K_R volume :=
    ((((contDiff_rpow_pos (hsol.2.1 (t + τ) ⟨by linarith [hτ.1], htτT⟩)
      (fun y ↦ hsol.2.2.2.2.1 y (t + τ) ⟨by linarith [hτ.1], htτT⟩) (1 / k)).continuous).sub
      (hWh_cont ⟨by linarith [hτ.1], htτT⟩)).abs).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 R)
  have hint_t : IntegrableOn (fun x ↦ |W_h x t - W x t|) K_R volume :=
    (((hWh_cont ⟨ht0, by linarith [hτ.1]⟩).sub
      ((contDiff_rpow_pos (hsol.2.1 t ⟨ht0, by linarith [hτ.1]⟩)
        (fun y ↦ hsol.2.2.2.2.1 y t ⟨ht0, by linarith [hτ.1]⟩)
        (1 / k)).continuous)).abs).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 R)
  have hint_mid : IntegrableOn (fun x ↦ |W_h x (t + τ) - W_h x t|) K_R volume :=
    (((hWh_cont ⟨by linarith [hτ.1], htτT⟩).sub
      (hWh_cont ⟨ht0, by linarith [hτ.1]⟩)).abs).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 R)
  have hint_main : IntegrableOn (fun x ↦ |W x (t + τ) - W x t|) K_R volume :=
    ((((contDiff_rpow_pos (hsol.2.1 (t + τ) ⟨by linarith [hτ.1], htτT⟩)
      (fun y ↦ hsol.2.2.2.2.1 y (t + τ) ⟨by linarith [hτ.1], htτT⟩) (1 / k)).continuous).sub
      ((contDiff_rpow_pos (hsol.2.1 t ⟨ht0, by linarith [hτ.1]⟩)
        (fun y ↦ hsol.2.2.2.2.1 y t ⟨ht0, by linarith [hτ.1]⟩)
        (1 / k)).continuous)).abs).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 R)
  have h_tri_int : ∫ x in K_R, |W x (t + τ) - W x t| ≤
      (∫ x in K_R, |W x (t + τ) - W_h x (t + τ)|) + (∫ x in K_R, |W_h x (t + τ) - W_h x t|) +
        (∫ x in K_R, |W_h x t - W x t|) := by
    have h1 : ∫ x in K_R, |W x (t + τ) - W x t| ≤
        ∫ x in K_R, |W x (t + τ) - W_h x (t + τ)| +
          (|W_h x (t + τ) - W_h x t| + |W_h x t - W x t|) :=
      setIntegral_mono_on hint_main (hint_tτ.add (hint_mid.add hint_t))
        measurableSet_closedBall fun x _ ↦
          (abs_sub_le _ (W_h x (t + τ)) _).trans
            (add_le_add le_rfl (abs_sub_le _ (W_h x t) _))
    have hadd1 := integral_add (μ := volume.restrict K_R) hint_tτ (hint_mid.add hint_t)
    have hadd2 := integral_add (μ := volume.restrict K_R) hint_mid hint_t
    dsimp only [Pi.add_apply] at h1 hadd1 hadd2
    linarith
  have h_err1 : ∫ x in K_R, |W x (t + τ) - W_h x (t + τ)| ≤ C_S * h := by
    simpa only [abs_sub_comm] using hspat_err ⟨by linarith [hτ.1], htτT⟩
  have h_err2 : ∫ x in K_R, |W_h x t - W x t| ≤ C_S * h :=
    hspat_err ⟨ht0, by linarith [hτ.1]⟩
  have h_mid : ∫ x in K_R, |W_h x (t + τ) - W_h x t| ≤
      V_ball * (τ * (C_pde * (h⁻¹ + (h ^ 2)⁻¹))) := by
    have hconst := setIntegral_mono_on hint_mid
      (integrableOn_const (μ := volume) (s := K_R)
        (hs := (isCompact_closedBall 0 R).measure_lt_top.ne))
      measurableSet_closedBall fun x _ ↦ hWh_time x
    simpa [V_ball, smul_eq_mul, mul_comm] using hconst
  have h_alg : τ * (h⁻¹ + (h ^ 2)⁻¹) ≤ 2 * h := by
    rw [← hh_cube]
    have h1 : h ^ 3 * h⁻¹ ≤ h := by
      have : h ^ 3 * h⁻¹ = h * h := by field_simp [hh_pos.ne']
      rw [this]; exact mul_le_of_le_one_right hh_pos.le hh_le_one
    have h2 : h ^ 3 * (h ^ 2)⁻¹ = h := by field_simp [hh_pos.ne']
    rw [mul_add, h2]; linarith
  calc ∫ x in K_R, |W x (t + τ) - W x t|
      ≤ C_S * h + V_ball * (τ * (C_pde * (h⁻¹ + (h ^ 2)⁻¹))) + C_S * h := by linarith
    _ = 2 * C_S * h + V_ball * C_pde * (τ * (h⁻¹ + (h ^ 2)⁻¹)) := by ring
    _ ≤ 2 * C_S * h + V_ball * C_pde * (2 * h) := by gcongr
    _ = C_R * τ ^ (1 / 3 : ℝ) := by dsimp only [C_R, h]; ring

end TimeTranslation

/-! ### 3. Space-Time `L¹_loc(Ω_T)` Precompactness (`lemma: L1_compact`) -/

section Precompactness

private lemma norm_spacetimeSpace_le {d : ℕ} (h : EuclideanSpace ℝ (Fin (d + 1))) :
    ‖spacetimeSpace h‖ ≤ ‖h‖ := by
  have hsq : ‖spacetimeSpace h‖ ^ 2 ≤ ‖h‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
    have hsum : ∑ j : Fin d, ‖spacetimeSpace h j‖ ^ 2 = ∑ j : Fin d, ‖h j.castSucc‖ ^ 2 := rfl
    rw [hsum]
    exact le_add_of_nonneg_right (sq_nonneg _)
  nlinarith [norm_nonneg (spacetimeSpace h), norm_nonneg h]

private lemma abs_spacetimeTime_le {d : ℕ} (h : EuclideanSpace ℝ (Fin (d + 1))) :
    |spacetimeTime h| ≤ ‖h‖ := by
  change |h (Fin.last d)| ≤ ‖h‖
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le h (Fin.last d)

private lemma spacetimeSpace_add {d : ℕ} (z h : EuclideanSpace ℝ (Fin (d + 1))) :
    spacetimeSpace (z + h) = spacetimeSpace z + spacetimeSpace h := by
  ext j; rfl

private lemma spacetimeTime_add {d : ℕ} (z h : EuclideanSpace ℝ (Fin (d + 1))) :
    spacetimeTime (z + h) = spacetimeTime z + spacetimeTime h := rfl

private lemma continuousOn_spacetime_V {d : ℕ} {T : ℝ}
    (B : Set (EuclideanSpace ℝ (Fin (d + 1))))
    (hB_sub : ∀ z ∈ B, spacetimeTime z ∈ Icc 0 T)
    {Vsol : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hcont_V : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ Vsol p.2 p.1)
      (Icc 0 T ×ˢ univ)) :
    ContinuousOn (fun z ↦ Vsol (spacetimeSpace z) (spacetimeTime z)) B :=
  hcont_V.comp (f := fun z ↦ (spacetimeTime z, spacetimeSpace z))
    (continuous_swap.comp (spacetimeCLE d).symm.continuous).continuousOn
    fun z hz ↦ ⟨hB_sub z hz, mem_univ _⟩

private lemma memLp_indicator_of_compact_box {d : ℕ} {T : ℝ}
    (B : Set (EuclideanSpace ℝ (Fin (d + 1)))) (hB : IsCompact B)
    (hB_sub : ∀ z ∈ B, spacetimeTime z ∈ Icc 0 T)
    {Vsol : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hcont_V : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ Vsol p.2 p.1)
      (Icc 0 T ×ˢ univ)) :
    MemLp (B.indicator fun z ↦ Vsol (spacetimeSpace z) (spacetimeTime z)) 1 volume :=
  memLp_one_iff_integrable.mpr
    (((continuousOn_spacetime_V B hB_sub hcont_V).integrableOn_compact hB).integrable_indicator
      hB.measurableSet)

private lemma totallyBounded_indicator_box {d : ℕ} {k T m₀ M₀ Λ₀ R : ℝ}
    (hk : 0 < k) (hT : 0 < T) (hm₀ : 0 < m₀) (hm₀M₀ : m₀ ≤ M₀) (hΛ₀ : 0 ≤ Λ₀)
    {V₀ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {Vsol : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hsol : ∀ {ε}, ε ∈ Ioc 0 1 → IsScalarVelocitySol ε k T (V₀ ε) (Vsol ε))
    (hcont_V : ∀ {ε}, ε ∈ Ioc 0 1 →
      ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ Vsol ε p.2 p.1) (Icc 0 T ×ˢ univ))
    (hcont_Vt : ∀ {ε}, ε ∈ Ioc 0 1 →
      ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        deriv (fun s ↦ Vsol ε p.2 s) p.1) (Icc 0 T ×ˢ univ))
    (hbounds : ∀ {ε}, ε ∈ Ioc 0 1 →
      ∀ x, ∀ t ∈ Icc 0 T, m₀ ≤ Vsol ε x t ∧ Vsol ε x t ≤ M₀)
    (hgrad_int : ∀ {ε}, ε ∈ Ioc 0 1 → Integrable (fun x ↦ ‖gradient (V₀ ε) x‖) volume)
    (hgrad_le : ∀ {ε}, ε ∈ Ioc 0 1 → ∫ x, ‖gradient (V₀ ε) x‖ ≤ Λ₀) :
    let B : Set (EuclideanSpace ℝ (Fin (d + 1))) :=
      spacetimeCLE d '' (closedBall (0 : EuclideanSpace ℝ (Fin d)) R ×ˢ Icc 0 T)
    let F : Set (Lp ℝ 1 (volume : Measure (EuclideanSpace ℝ (Fin (d + 1))))) :=
      { f | ∃ ε ∈ Ioc 0 1, ∀ᵐ z ∂volume,
        f z = B.indicator (fun w ↦ Vsol ε (spacetimeSpace w) (spacetimeTime w)) z }
    TotallyBounded F := by
  intro B F
  have hB_compact : IsCompact B :=
    ((isCompact_closedBall (0 : _) R).prod isCompact_Icc).image (spacetimeCLE d).continuous
  have hB_sub : ∀ z ∈ B, spacetimeTime z ∈ Icc 0 T := by
    rintro _ ⟨⟨x, t⟩, ⟨_, ht⟩, rfl⟩
    change spacetimeTime (spacetimePack x t) ∈ Icc 0 T
    rwa [spacetimeTime_pack]
  rw [totallyBounded_Lp_iff (p := 1) ENNReal.one_ne_top F]
  refine ⟨?_, ?_, ?_⟩
  · -- 1. `IsLpEquivanishing F`
    rw [isLpEquivanishing_iff_exists_single ENNReal.one_ne_top]
    obtain ⟨R₁, hR₁⟩ := hB_compact.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin (d + 1)))
    refine fun η hη ↦ ⟨R₁, fun f hf ↦ ?_⟩
    obtain ⟨ε, hε, hae⟩ := hf
    have hzero : ∀ᵐ z ∂volume.restrict {z : EuclideanSpace ℝ (Fin (d + 1)) | R₁ < ‖z‖},
        ‖f z‖ ^ (1 : ℝ≥0∞).toReal = 0 := by
      filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem
        (isOpen_lt continuous_const continuous_norm).measurableSet] with z hfz hz
      have hnotB : z ∉ B := fun hzB ↦ by
        have hle := mem_closedBall_zero_iff.mp (hR₁ hzB)
        have hlt : R₁ < ‖z‖ := hz
        linarith
      rw [hfz, Set.indicator_of_notMem hnotB, norm_zero, ENNReal.toReal_one, Real.rpow_one]
    rwa [integral_congr_ae hzero, integral_zero]
  · -- 2. `IsLpEquicontinuous F`
    rw [isLpEquicontinuous_iff_integral ENNReal.one_ne_top]
    obtain ⟨C_S, hC_S_nn, hspat⟩ := local_spatial_translation_bound (d := d) hk hT hm₀ hm₀M₀ hΛ₀ R
    obtain ⟨C_T, hC_T_nn, htime⟩ := time_translation_bound (d := d) hk hT hm₀ hm₀M₀ hΛ₀ R
    have hM₀_pos : 0 < M₀ := hm₀.trans_le hm₀M₀
    let w_lo : ℝ := m₀ ^ (1 / k)
    let w_hi : ℝ := M₀ ^ (1 / k)
    have hw_lo_pos : 0 < w_lo := Real.rpow_pos_of_pos hm₀ _
    let C_Lip : ℝ := k * max (w_lo ^ (k - 1)) (w_hi ^ (k - 1))
    have hC_Lip_nn : 0 ≤ C_Lip :=
      mul_nonneg hk.le (le_max_of_le_left (Real.rpow_nonneg hw_lo_pos.le _))
    have h1B_int :
        Integrable (B.indicator fun _ : EuclideanSpace ℝ (Fin (d + 1)) ↦ (1 : ℝ)) volume :=
      (continuousOn_const.integrableOn_compact hB_compact).integrable_indicator
        hB_compact.measurableSet
    have htend_sym : Tendsto (fun h : EuclideanSpace ℝ (Fin (d + 1)) ↦
        ∫ z, ‖B.indicator (fun _ ↦ (1 : ℝ)) (z + h) -
          B.indicator (fun _ ↦ (1 : ℝ)) z‖) (𝓝 0) (𝓝 0) := by
      have hlim := h1B_int.tendsto_integral_norm_translate_sub
        (c := fun h : EuclideanSpace ℝ (Fin (d + 1)) ↦ -h)
        (b := (0 : EuclideanSpace ℝ (Fin (d + 1))))
        (l := 𝓝 (0 : EuclideanSpace ℝ (Fin (d + 1))))
        (by simpa only [neg_zero] using
          ((continuous_neg (G := EuclideanSpace ℝ (Fin (d + 1)))).continuousAt (x := 0)).tendsto)
      simpa [sub_neg_eq_add, sub_zero] using hlim
    intro η hη
    have hsym_ev : ∃ δ₁ > 0, ∀ h : EuclideanSpace ℝ (Fin (d + 1)), ‖h‖ < δ₁ →
        M₀ * ∫ z, |B.indicator (fun _ ↦ (1 : ℝ)) (z + h) -
          B.indicator (fun _ ↦ (1 : ℝ)) z| < η / 2 := by
      obtain ⟨δ₁, hδ₁, hδ₁'⟩ :=
        Metric.tendsto_nhds_nhds.mp htend_sym (η / (2 * (M₀ + 1))) (by positivity)
      refine ⟨δ₁, hδ₁, fun h hh ↦ ?_⟩
      have hlt : ∫ z, ‖B.indicator (fun _ ↦ (1 : ℝ)) (z + h) -
          B.indicator (fun _ ↦ (1 : ℝ)) z‖ < η / (2 * (M₀ + 1)) :=
        lt_of_le_of_lt (le_abs_self _)
          (by simpa [Real.dist_eq] using hδ₁' (by simpa [dist_zero_right] using hh))
      have hle : M₀ * ∫ z, |B.indicator (fun _ ↦ (1 : ℝ)) (z + h) -
          B.indicator (fun _ ↦ (1 : ℝ)) z| ≤ M₀ * (η / (2 * (M₀ + 1))) := by
        simpa [Real.norm_eq_abs] using mul_le_mul_of_nonneg_left hlt.le hM₀_pos.le
      have hlt2 : M₀ * (η / (2 * (M₀ + 1))) < η / 2 := by
        have hM : M₀ / (M₀ + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
        calc M₀ * (η / (2 * (M₀ + 1))) = (M₀ / (M₀ + 1)) * (η / 2) := by
              field_simp [(by positivity : M₀ + 1 ≠ 0)]
          _ < 1 * (η / 2) := mul_lt_mul_of_pos_right hM (by positivity)
          _ = η / 2 := one_mul _
      exact hle.trans_lt hlt2
    obtain ⟨δ₁, hδ₁, hδ₁_bd⟩ := hsym_ev
    let K_st : ℝ := C_Lip * (T * C_S + T * C_T) + 1
    have hK_st_pos : 0 < K_st := by
      have : 0 ≤ C_Lip * (T * C_S + T * C_T) :=
        mul_nonneg hC_Lip_nn (add_nonneg (mul_nonneg hT.le hC_S_nn) (mul_nonneg hT.le hC_T_nn))
      linarith
    let δ₂ : ℝ := min 1 ((η / (4 * K_st)) ^ (3 : ℕ))
    have hδ₂ : 0 < δ₂ := lt_min one_pos (pow_pos (by positivity) 3)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun h hh f hf ↦ ?_⟩
    obtain ⟨ε, hε, hae⟩ := hf
    have hh1 : ‖h‖ < δ₁ := hh.trans_le (min_le_left _ _)
    have hh2 : ‖h‖ < δ₂ := hh.trans_le (min_le_right _ _)
    have hh_le_one : ‖h‖ ≤ 1 := (hh2.trans_le (min_le_left _ _)).le
    have hh_rpow : ‖h‖ ^ (1 / 3 : ℝ) < η / (4 * K_st) := by
      have hlt : ‖h‖ < (η / (4 * K_st)) ^ (3 : ℕ) := hh2.trans_le (min_le_right _ _)
      have hpow : ‖h‖ ^ (1 / 3 : ℝ) < ((η / (4 * K_st)) ^ (3 : ℝ)) ^ (1 / 3 : ℝ) := by
        refine Real.rpow_lt_rpow (norm_nonneg _) ?_ (by positivity)
        simpa [Real.rpow_natCast] using hlt
      rwa [← Real.rpow_mul (by positivity), show (3 : ℝ) * (1 / 3 : ℝ) = 1 by norm_num,
        Real.rpow_one] at hpow
    have hh_le_rpow : ‖h‖ ≤ ‖h‖ ^ (1 / 3 : ℝ) := by
      rcases eq_or_lt_of_le (norm_nonneg h) with h0 | hpos
      · rw [← h0]; simp
      · calc ‖h‖ = ‖h‖ ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ ‖h‖ ^ (1 / 3 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hpos hh_le_one (by norm_num)
    let g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ :=
      fun z ↦ Vsol ε (spacetimeSpace z) (spacetimeTime z)
    have hmem_g : MemLp (B.indicator g) 1 volume :=
      memLp_indicator_of_compact_box B hB_compact hB_sub (hcont_V hε)
    have hint_g : Integrable (B.indicator g) volume := memLp_one_iff_integrable.mp hmem_g
    have hint_g_add : Integrable (fun z ↦ B.indicator g (z + h)) volume :=
      ((measurePreserving_add_right volume h).integrable_comp_emb
        (Homeomorph.addRight h).measurableEmbedding).mpr hint_g
    have hint_diff : Integrable (fun z ↦ B.indicator g (z + h) - B.indicator g z) volume :=
      hint_g_add.sub hint_g
    let B_int : Set (EuclideanSpace ℝ (Fin (d + 1))) := B ∩ (· + h) ⁻¹' B
    have hB_int_meas : MeasurableSet B_int :=
      hB_compact.measurableSet.inter
        (hB_compact.measurableSet.preimage (continuous_id.add continuous_const).measurable)
    have hcongr_f : ∫ z, ‖f (z + h) - f z‖ ^ (1 : ℝ≥0∞).toReal =
        ∫ z, |B.indicator g (z + h) - B.indicator g z| := by
      refine integral_congr_ae ?_
      filter_upwards [hae, (measurePreserving_add_right volume h).quasiMeasurePreserving.ae_eq_comp
        hae] with z hz1 hz2
      simp only [Function.comp_apply] at hz2
      rw [hz1, hz2, Real.norm_eq_abs, ENNReal.toReal_one, Real.rpow_one]
    have hpt_split : ∀ z, |B.indicator g (z + h) - B.indicator g z| ≤
        B_int.indicator (fun z ↦ |g (z + h) - g z|) z +
          M₀ * |B.indicator (fun _ ↦ (1 : ℝ)) (z + h) - B.indicator (fun _ ↦ (1 : ℝ)) z| := by
      intro z
      by_cases hz : z ∈ B <;> by_cases hzh : z + h ∈ B
      · have hbi : z ∈ B_int := ⟨hz, hzh⟩
        simp [B_int, hbi, hz, hzh]
      · have hnbi : z ∉ B_int := fun h' ↦ hzh h'.2
        have hgz : |g z| ≤ M₀ := by
          have hz_t := hB_sub z hz
          have hbd := hbounds hε (spacetimeSpace z) (spacetimeTime z) hz_t
          rw [abs_of_pos (hm₀.trans_le hbd.1)]
          exact hbd.2
        simp [B_int, hnbi, hz, hzh, hgz]
      · have hnbi : z ∉ B_int := fun h' ↦ hz h'.1
        have hgzh : |g (z + h)| ≤ M₀ := by
          have hzh_t := hB_sub (z + h) hzh
          have hbd := hbounds hε (spacetimeSpace (z + h)) (spacetimeTime (z + h)) hzh_t
          rw [abs_of_pos (hm₀.trans_le hbd.1)]
          exact hbd.2
        simp [B_int, hnbi, hz, hzh, hgzh]
      · have hnbi : z ∉ B_int := fun h' ↦ hz h'.1
        simp [B_int, hnbi, hz, hzh]
    have h_int_Bint : Integrable (B_int.indicator fun z ↦ |g (z + h) - g z|) volume := by
      have hc1 : ContinuousOn g B_int :=
        (continuousOn_spacetime_V B hB_sub (hcont_V hε)).mono inter_subset_left
      have hc2 : ContinuousOn (fun z ↦ g (z + h)) B_int :=
        (continuousOn_spacetime_V B hB_sub (hcont_V hε)).comp
          (f := fun z ↦ z + h) (continuous_id.add continuous_const).continuousOn
          fun _ hz ↦ hz.2
      have hBint_comp : IsCompact B_int :=
        hB_compact.inter_right (hB_compact.isClosed.preimage (continuous_id.add continuous_const))
      exact ((hc2.sub hc1).abs.integrableOn_compact hBint_comp).integrable_indicator
        hB_int_meas
    let y : EuclideanSpace ℝ (Fin d) := spacetimeSpace h
    let τ : ℝ := spacetimeTime h
    have hy_le : ‖y‖ ≤ ‖h‖ := norm_spacetimeSpace_le h
    have hτ_le : |τ| ≤ ‖h‖ := abs_spacetimeTime_le h
    have hτ_abs_le_one : |τ| ≤ 1 := hτ_le.trans hh_le_one
    let W : EuclideanSpace ℝ (Fin d) → ℝ → ℝ := fun x s ↦ Vsol ε x s ^ (1 / k)
    let I_t : Set ℝ := Icc (max 0 (-τ)) (min T (T - τ))
    let S_box : Set (EuclideanSpace ℝ (Fin d) × ℝ) := closedBall 0 R ×ˢ I_t
    let D_w : EuclideanSpace ℝ (Fin d) × ℝ → ℝ :=
      fun p ↦ |W (p.1 + y) (p.2 + τ) - W p.1 p.2|
    have hIt_sub : I_t ⊆ Icc 0 T := fun s hs ↦
      ⟨(le_max_left 0 (-τ)).trans hs.1, hs.2.trans (min_le_left T (T - τ))⟩
    have hIt_shift : ∀ s ∈ I_t, s + τ ∈ Icc 0 T := fun s hs ↦
      ⟨by linarith [(le_max_right 0 (-τ)).trans hs.1],
        by linarith [hs.2.trans (min_le_right T (T - τ))]⟩
    have hS_compact : IsCompact S_box := (isCompact_closedBall 0 R).prod isCompact_Icc
    have hD_cont : ContinuousOn D_w S_box := by
      have hW_p : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ W p.2 p.1)
          (Icc 0 T ×ˢ univ) :=
        (hcont_V hε).rpow_const fun p hp ↦ Or.inl ((hsol hε).2.2.2.2.1 p.2 p.1 hp.1).ne'
      have hW1 : ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ W p.1 p.2) S_box :=
        hW_p.comp (f := Prod.swap) continuous_swap.continuousOn
          fun p hp ↦ ⟨hIt_sub hp.2, mem_univ _⟩
      have hW2 : ContinuousOn
          (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ W (p.1 + y) (p.2 + τ)) S_box :=
        hW_p.comp (f := fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ (p.2 + τ, p.1 + y))
          ((continuous_snd.add continuous_const).prodMk
            (continuous_fst.add continuous_const)).continuousOn
          fun p hp ↦ ⟨hIt_shift p.2 hp.2, mem_univ _⟩
      exact (hW2.sub hW1).abs
    have hD_prod : Integrable D_w
        ((volume.restrict (closedBall 0 R)).prod (volume.restrict I_t)) := by
      have h1 := hD_cont.integrableOn_compact (μ := (volume : Measure _)) hS_compact
      rwa [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h1
    have hS_int : Integrable (S_box.indicator D_w) (volume.prod volume) := by
      have h1 := (hD_cont.integrableOn_compact (μ := (volume : Measure _))
        hS_compact).integrable_indicator hS_compact.measurableSet
      rwa [Measure.volume_eq_prod] at h1
    have hS_comp_int :
        Integrable (fun z ↦ C_Lip * S_box.indicator D_w ((spacetimeMeasEquiv d).symm z))
          volume :=
      (((measurePreserving_spacetimeMeasEquiv d).symm.integrable_comp_emb
        (spacetimeMeasEquiv d).symm.measurableEmbedding).mpr hS_int).const_mul C_Lip
    have h_Bint_le : ∀ z, B_int.indicator (fun z ↦ |g (z + h) - g z|) z ≤
        C_Lip * S_box.indicator D_w ((spacetimeMeasEquiv d).symm z) := fun z ↦ by
      by_cases hz : z ∈ B_int
      · have hzB : z ∈ B := hz.1
        have hzhB : z + h ∈ B := hz.2
        obtain ⟨⟨x, s⟩, ⟨hxR, hsT⟩, hzx⟩ := id hzB
        obtain ⟨⟨x', s'⟩, ⟨_, hs'T⟩, hzxh⟩ := id hzhB
        have hxz : spacetimeSpace z = x := by rw [← hzx]; exact spacetimeSpace_pack x s
        have hsz : spacetimeTime z = s := by rw [← hzx]; exact spacetimeTime_pack x s
        have hszh : spacetimeTime (z + h) = s' := by rw [← hzxh]; exact spacetimeTime_pack x' s'
        have hs'eq : spacetimeTime z + τ = s' := by rw [← spacetimeTime_add, hszh]
        have hz_box : (spacetimeMeasEquiv d).symm z ∈ S_box := by
          change (spacetimeSpace z, spacetimeTime z) ∈ closedBall 0 R ×ˢ I_t
          refine ⟨by rwa [hxz], ⟨max_le ?_ ?_, le_min ?_ ?_⟩⟩
          · linarith [hsz, hsT.1]
          · linarith [hs'eq, hs'T.1]
          · linarith [hsz, hsT.2]
          · linarith [hs'eq, hs'T.2]
        rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz_box]
        have hg_eq : g z = W (spacetimeSpace z) (spacetimeTime z) ^ k := by
          dsimp only [g, W]
          rw [← Real.rpow_mul ((hsol hε).2.2.2.2.1 _ _ (hB_sub z hzB)).le,
            one_div_mul_cancel hk.ne', Real.rpow_one]
        have hgh_eq : g (z + h) = W (spacetimeSpace z + y) (spacetimeTime z + τ) ^ k := by
          dsimp only [g, W]
          rw [← spacetimeSpace_add, ← spacetimeTime_add,
            ← Real.rpow_mul ((hsol hε).2.2.2.2.1 _ _ (hB_sub (z + h) hzhB)).le,
            one_div_mul_cancel hk.ne', Real.rpow_one]
        have hw1 : W (spacetimeSpace z + y) (spacetimeTime z + τ) ∈ Icc w_lo w_hi := by
          have hbd := hbounds hε (spacetimeSpace (z + h)) (spacetimeTime (z + h))
            (hB_sub (z + h) hzhB)
          rw [spacetimeSpace_add, spacetimeTime_add] at hbd
          exact ⟨Real.rpow_le_rpow hm₀.le hbd.1 (by positivity),
            Real.rpow_le_rpow (hm₀.le.trans hbd.1) hbd.2 (by positivity)⟩
        have hw2 : W (spacetimeSpace z) (spacetimeTime z) ∈ Icc w_lo w_hi := by
          have hbd := hbounds hε (spacetimeSpace z) (spacetimeTime z) (hB_sub z hzB)
          exact ⟨Real.rpow_le_rpow hm₀.le hbd.1 (by positivity),
            Real.rpow_le_rpow (hm₀.le.trans hbd.1) hbd.2 (by positivity)⟩
        rw [hg_eq, hgh_eq]
        exact abs_rpow_sub_le hk hw_lo_pos hw1 hw2
      · rw [Set.indicator_of_notMem hz]
        exact mul_nonneg hC_Lip_nn (Set.indicator_nonneg (fun _ _ ↦ abs_nonneg _) _)
    have h_inner_bd : ∀ s ∈ I_t,
        ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin d)) R, D_w (x, s) ≤
          (C_S + C_T) * ‖h‖ ^ (1 / 3 : ℝ) := fun s hs ↦ by
      have hsT : s ∈ Icc 0 T := hIt_sub hs
      have hsτT : s + τ ∈ Icc 0 T := hIt_shift s hs
      have hW_cont_r : ∀ r ∈ Icc 0 T, Continuous (fun x ↦ W x r) := fun r hr ↦
        (contDiff_rpow_pos ((hsol hε).2.1 r hr)
          (fun x ↦ (hsol hε).2.2.2.2.1 x r hr) (1 / k)).continuous
      have hsp_int : IntegrableOn (fun x ↦ |W (x + y) (s + τ) - W x (s + τ)|)
          (closedBall 0 R) volume :=
        (((hW_cont_r (s + τ) hsτT).comp (continuous_id.add continuous_const)).sub
          (hW_cont_r (s + τ) hsτT)).abs.continuousOn.integrableOn_compact
          (isCompact_closedBall 0 R)
      have htm_int : IntegrableOn (fun x ↦ |W x (s + τ) - W x s|)
          (closedBall 0 R) volume :=
        ((hW_cont_r (s + τ) hsτT).sub (hW_cont_r s hsT)).abs.continuousOn.integrableOn_compact
          (isCompact_closedBall 0 R)
      have hdw_int : IntegrableOn (fun x ↦ D_w (x, s)) (closedBall 0 R) volume :=
        (((hW_cont_r (s + τ) hsτT).comp (continuous_id.add continuous_const)).sub
          (hW_cont_r s hsT)).abs.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)
      have htri : ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin d)) R, D_w (x, s) ≤
          (∫ x in closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
            |W (x + y) (s + τ) - W x (s + τ)|) +
            ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin d)) R, |W x (s + τ) - W x s| := by
        rw [← integral_add hsp_int htm_int]
        exact setIntegral_mono_on hdw_int (hsp_int.add htm_int) measurableSet_closedBall
          fun x _ ↦ abs_sub_le _ _ _
      have hsp_le : ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
            |W (x + y) (s + τ) - W x (s + τ)| ≤ C_S * ‖h‖ ^ (1 / 3 : ℝ) := by
        have h1 := hspat hε (hsol hε) (hcont_V hε) (hcont_Vt hε) (hbounds hε)
          (hgrad_int hε) (hgrad_le hε) y (s + τ) hsτT
        exact h1.trans (mul_le_mul_of_nonneg_left (hy_le.trans hh_le_rpow) hC_S_nn)
      have htm_le : ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
            |W x (s + τ) - W x s| ≤ C_T * ‖h‖ ^ (1 / 3 : ℝ) := by
        rcases lt_trichotomy τ 0 with hτneg | hτ0 | hτpos
        · have hτ' : (-τ) ∈ Ioc 0 1 := ⟨neg_pos.mpr hτneg, by linarith [neg_le_abs τ]⟩
          have h1 := htime hε (hsol hε) (hcont_V hε) (hcont_Vt hε) (hbounds hε)
            (hgrad_int hε) (hgrad_le hε) (t := s + τ) (τ := -τ) hsτT.1 hτ'
            (by linarith [hsT.2])
          have heq : (fun x ↦ |W x (s + τ) - W x s|) =
              fun x ↦ |W x (s + τ + -τ) - W x (s + τ)| := by
            ext x; simp [abs_sub_comm]
          have hrpow : (-τ) ^ (1 / 3 : ℝ) ≤ ‖h‖ ^ (1 / 3 : ℝ) :=
            Real.rpow_le_rpow (neg_pos.mpr hτneg).le
              ((abs_of_neg hτneg).symm.trans_le hτ_le) (by positivity)
          rw [heq]
          exact h1.trans (mul_le_mul_of_nonneg_left hrpow hC_T_nn)
        · have hz : (fun x ↦ |W x (s + τ) - W x s|) = fun _ ↦ 0 :=
            funext fun x ↦ by rw [hτ0]; simp
          rw [hz, integral_zero]
          exact mul_nonneg hC_T_nn (Real.rpow_nonneg (norm_nonneg _) _)
        · have hτ' : τ ∈ Ioc 0 1 := ⟨hτpos, (le_abs_self τ).trans hτ_abs_le_one⟩
          have h1 := htime hε (hsol hε) (hcont_V hε) (hcont_Vt hε) (hbounds hε)
            (hgrad_int hε) (hgrad_le hε) (t := s) (τ := τ) hsT.1 hτ' hsτT.2
          have hrpow : τ ^ (1 / 3 : ℝ) ≤ ‖h‖ ^ (1 / 3 : ℝ) :=
            Real.rpow_le_rpow hτpos.le ((le_abs_self τ).trans hτ_le) (by positivity)
          exact h1.trans (mul_le_mul_of_nonneg_left hrpow hC_T_nn)
      linarith
    have h_Bint_bd : ∫ z, B_int.indicator (fun z ↦ |g (z + h) - g z|) z < η / 2 := by
      have h_vol : volume.real I_t ≤ T := by
        calc volume.real I_t ≤ volume.real (Icc (0 : ℝ) T) :=
              measureReal_mono hIt_sub isCompact_Icc.measure_lt_top.ne
          _ = T := by simp [Real.volume_real_Icc_of_le hT.le]
      have h_time_int : ∫ s in I_t, ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
            D_w (x, s) ≤ (T * C_S + T * C_T) * ‖h‖ ^ (1 / 3 : ℝ) := by
        have hI_comp : IsCompact I_t := isCompact_Icc
        have hmono := setIntegral_mono_on hD_prod.integral_prod_right
          (integrableOn_const (hs := hI_comp.measure_lt_top.ne))
          measurableSet_Icc h_inner_bd
        rw [setIntegral_const, smul_eq_mul] at hmono
        have hle : volume.real I_t * ((C_S + C_T) * ‖h‖ ^ (1 / 3 : ℝ)) ≤
            T * ((C_S + C_T) * ‖h‖ ^ (1 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_right h_vol (by positivity)
        linarith
      have hcalc : ∫ z, B_int.indicator (fun z ↦ |g (z + h) - g z|) z ≤
          C_Lip * ((T * C_S + T * C_T) * ‖h‖ ^ (1 / 3 : ℝ)) := by
        calc ∫ z, B_int.indicator (fun z ↦ |g (z + h) - g z|) z
            ≤ ∫ z, C_Lip * S_box.indicator D_w ((spacetimeMeasEquiv d).symm z) :=
              integral_mono h_int_Bint hS_comp_int h_Bint_le
          _ = C_Lip * ∫ z, S_box.indicator D_w ((spacetimeMeasEquiv d).symm z) :=
              integral_const_mul _ _
          _ = C_Lip * ∫ p, S_box.indicator D_w p ∂(volume.prod volume) := by
              congr 1
              exact (measurePreserving_spacetimeMeasEquiv d).symm.integral_comp'
                (f := (spacetimeMeasEquiv d).symm) (S_box.indicator D_w)
          _ = C_Lip * ∫ s in I_t, ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
                D_w (x, s) := by
              congr 1
              rw [← Measure.volume_eq_prod, integral_indicator hS_compact.measurableSet,
                Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ hD_prod]
          _ ≤ C_Lip * ((T * C_S + T * C_T) * ‖h‖ ^ (1 / 3 : ℝ)) :=
              mul_le_mul_of_nonneg_left h_time_int hC_Lip_nn
      have hlt_kst : C_Lip * ((T * C_S + T * C_T) * ‖h‖ ^ (1 / 3 : ℝ)) < η / 4 := by
        have hk_le : C_Lip * (T * C_S + T * C_T) ≤ K_st := by dsimp only [K_st]; linarith
        calc C_Lip * ((T * C_S + T * C_T) * ‖h‖ ^ (1 / 3 : ℝ))
            = C_Lip * (T * C_S + T * C_T) * ‖h‖ ^ (1 / 3 : ℝ) := by ring
          _ ≤ K_st * ‖h‖ ^ (1 / 3 : ℝ) := mul_le_mul_of_nonneg_right hk_le (by positivity)
          _ < K_st * (η / (4 * K_st)) := mul_lt_mul_of_pos_left hh_rpow hK_st_pos
          _ = η / 4 := by field_simp [hK_st_pos.ne']
      linarith [hcalc, hlt_kst]
    have h1B_add_int : Integrable (fun z ↦ B.indicator (fun _ ↦ (1 : ℝ)) (z + h)) volume :=
      ((measurePreserving_add_right volume h).integrable_comp_emb
        (Homeomorph.addRight h).measurableEmbedding).mpr h1B_int
    have h1B_diff_int : Integrable (fun z ↦
        |B.indicator (fun _ ↦ (1 : ℝ)) (z + h) - B.indicator (fun _ ↦ (1 : ℝ)) z|) volume :=
      (h1B_add_int.sub h1B_int).abs
    calc ∫ z, ‖f (z + h) - f z‖ ^ (1 : ℝ≥0∞).toReal
        = ∫ z, |B.indicator g (z + h) - B.indicator g z| := hcongr_f
      _ ≤ ∫ z, B_int.indicator (fun z ↦ |g (z + h) - g z|) z +
            M₀ * |B.indicator (fun _ ↦ (1 : ℝ)) (z + h) - B.indicator (fun _ ↦ (1 : ℝ)) z| :=
          integral_mono hint_diff.abs (h_int_Bint.add (h1B_diff_int.const_mul M₀)) hpt_split
      _ = (∫ z, B_int.indicator (fun z ↦ |g (z + h) - g z|) z) +
            M₀ * ∫ z, |B.indicator (fun _ ↦ (1 : ℝ)) (z + h) -
              B.indicator (fun _ ↦ (1 : ℝ)) z| := by
          rw [integral_add h_int_Bint (h1B_diff_int.const_mul M₀), integral_const_mul]
      _ < η / 2 + η / 2 := add_lt_add h_Bint_bd (hδ₁_bd h hh1)
      _ = η := add_halves η
  · -- 3. `IsTotallyBoundedInMean F`
    rw [isTotallyBoundedInMean_def]
    intro s _ hs_meas
    have hM₀_pos : 0 < M₀ := hm₀.trans_le hm₀M₀
    let C : ℝ := M₀ * volume.real B
    refine (isCompact_closedBall (0 : ℝ) C).totallyBounded.subset ?_
    rintro _ ⟨f, ⟨ε, hε, hae⟩, rfl⟩
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
    have hint_B : Integrable (fun z ↦ B.indicator (fun _ ↦ M₀) z) volume :=
      (continuousOn_const.integrableOn_compact hB_compact).integrable_indicator
        hB_compact.measurableSet
    have hmem : MemLp (B.indicator fun w ↦ Vsol ε (spacetimeSpace w) (spacetimeTime w)) 1 volume :=
      memLp_indicator_of_compact_box B hB_compact hB_sub (hcont_V hε)
    have hint_f : Integrable (⇑f) volume := memLp_one_iff_integrable.mp (Lp.memLp f)
    calc |∫ z in s, f z| ≤ ∫ z in s, |f z| := abs_integral_le_integral_abs
      _ ≤ ∫ z, |f z| :=
          setIntegral_le_integral hint_f.abs (ae_of_all _ fun _ ↦ abs_nonneg _)
      _ = ∫ z, |B.indicator (fun w ↦ Vsol ε (spacetimeSpace w) (spacetimeTime w)) z| :=
          integral_congr_ae (hae.mono fun _ h ↦ by dsimp only; rw [h])
      _ ≤ ∫ z, B.indicator (fun _ ↦ M₀) z := by
          refine integral_mono ((memLp_one_iff_integrable.mp hmem).abs) hint_B fun z ↦ ?_
          by_cases hz : z ∈ B
          · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz]
            have hbd := hbounds hε (spacetimeSpace z) (spacetimeTime z) (hB_sub z hz)
            rw [abs_of_pos (hm₀.trans_le hbd.1)]
            exact hbd.2
          · simp [hz]
      _ = C := by
          rw [integral_indicator hB_compact.measurableSet, setIntegral_const, smul_eq_mul,
            mul_comm]

/-- **`L¹_loc(Ω_T)` relative compactness under uniform positive invariant bounds**: for any family
`{V^ε}_{ε ∈ (0, 1]}` of classical solutions to `(3.4)` bounded in `[m₀, M₀]` with uniform `L¹`
initial gradient bound `Λ₀`, its restriction to any compact `K ⊆ Ω_T` is totally bounded and
relatively compact in `L¹(K)`. -/
theorem lemma_4_1_L1_loc_precompact_of_bounded {d : ℕ} {k T m₀ M₀ Λ₀ : ℝ}
    (hk : 0 < k) (hT : 0 < T) (hm₀ : 0 < m₀) (hm₀M₀ : m₀ ≤ M₀) (hΛ₀ : 0 ≤ Λ₀)
    {V₀ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {Vsol : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hsol : ∀ {ε}, ε ∈ Ioc 0 1 → IsScalarVelocitySol ε k T (V₀ ε) (Vsol ε))
    (hcont_V : ∀ {ε}, ε ∈ Ioc 0 1 →
      ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ Vsol ε p.2 p.1) (Icc 0 T ×ˢ univ))
    (hcont_Vt : ∀ {ε}, ε ∈ Ioc 0 1 →
      ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        deriv (fun s ↦ Vsol ε p.2 s) p.1) (Icc 0 T ×ˢ univ))
    (hbounds : ∀ {ε}, ε ∈ Ioc 0 1 →
      ∀ x, ∀ t ∈ Icc 0 T, m₀ ≤ Vsol ε x t ∧ Vsol ε x t ≤ M₀)
    (hgrad_int : ∀ {ε}, ε ∈ Ioc 0 1 → Integrable (fun x ↦ ‖gradient (V₀ ε) x‖) volume)
    (hgrad_le : ∀ {ε}, ε ∈ Ioc 0 1 → ∫ x, ‖gradient (V₀ ε) x‖ ≤ Λ₀)
    (K_st : Set (EuclideanSpace ℝ (Fin (d + 1)))) (hK_compact : IsCompact K_st)
    (hK_sub : K_st ⊆ (omegaT d T : Set _)) :
    let S_K : Set (Lp ℝ 1 (volume.restrict K_st)) :=
      { f | ∃ ε ∈ Ioc 0 1, ∀ᵐ z ∂volume.restrict K_st,
        f z = Vsol ε (spacetimeSpace z) (spacetimeTime z) }
    (∀ ε ∈ Ioc 0 1, ∃ f ∈ S_K, ∀ᵐ z ∂volume.restrict K_st,
      f z = Vsol ε (spacetimeSpace z) (spacetimeTime z)) ∧
    TotallyBounded S_K ∧ IsCompact (closure S_K) := by
  intro S_K
  have hsp_cont : Continuous (spacetimeSpace (d := d)) :=
    continuous_fst.comp (spacetimeCLE d).symm.continuous
  obtain ⟨R, hR⟩ := (hK_compact.image hsp_cont).isBounded.subset_closedBall
    (0 : EuclideanSpace ℝ (Fin d))
  let B : Set (EuclideanSpace ℝ (Fin (d + 1))) :=
    spacetimeCLE d '' (closedBall (0 : EuclideanSpace ℝ (Fin d)) R ×ˢ Icc 0 T)
  have hB_compact : IsCompact B :=
    ((isCompact_closedBall (0 : _) R).prod isCompact_Icc).image (spacetimeCLE d).continuous
  have hB_sub : ∀ z ∈ B, spacetimeTime z ∈ Icc 0 T := by
    rintro _ ⟨⟨x, t⟩, ⟨_, ht⟩, rfl⟩
    change spacetimeTime (spacetimePack x t) ∈ Icc 0 T
    rwa [spacetimeTime_pack]
  have hK_sub_B : K_st ⊆ B := fun z hz ↦ by
    have hzΩ : spacetimeTime z ∈ Ioo 0 T := hK_sub hz
    refine ⟨(spacetimeSpace z, spacetimeTime z), ⟨hR ⟨z, hz, rfl⟩, Ioo_subset_Icc_self hzΩ⟩, ?_⟩
    exact spacetimePack_space_time z
  let F : Set (Lp ℝ 1 (volume : Measure (EuclideanSpace ℝ (Fin (d + 1))))) :=
    { g | ∃ ε ∈ Ioc 0 1, ∀ᵐ z ∂volume,
      g z = B.indicator (fun w ↦ Vsol ε (spacetimeSpace w) (spacetimeTime w)) z }
  have hF_tb : TotallyBounded F :=
    totallyBounded_indicator_box hk hT hm₀ hm₀M₀ hΛ₀ hsol hcont_V hcont_Vt hbounds hgrad_int
      hgrad_le
  let resK : Lp ℝ 1 (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) →
      Lp ℝ 1 (volume.restrict K_st) :=
    fun g ↦ ((Lp.memLp g).restrict K_st).toLp g
  have hresK_lip : ∀ g₁ g₂, dist (resK g₁) (resK g₂) ≤ dist g₁ g₂ := fun g₁ g₂ ↦ by
    rw [dist_eq_norm, dist_eq_norm, Lp.norm_def, Lp.norm_def]
    have h1 := ((Lp.memLp g₁).restrict K_st).coeFn_toLp
    have h2 := ((Lp.memLp g₂).restrict K_st).coeFn_toLp
    have hsub_K := Lp.coeFn_sub (resK g₁) (resK g₂)
    have hsub_V := Lp.coeFn_sub g₁ g₂
    have hae_eq : (⇑(resK g₁ - resK g₂)) =ᵐ[volume.restrict K_st] (⇑g₁ - ⇑g₂) := by
      filter_upwards [hsub_K, h1, h2] with z hsz hz1 hz2
      simp only [Pi.sub_apply] at hsz hz1 hz2 ⊢
      rw [hsz, hz1, hz2]
    have he1 : eLpNorm (⇑(resK g₁ - resK g₂)) 1 (volume.restrict K_st) ≤
        eLpNorm (⇑(g₁ - g₂)) 1 volume := by
      rw [eLpNorm_congr_ae hae_eq]
      calc eLpNorm (⇑g₁ - ⇑g₂) 1 (volume.restrict K_st)
          ≤ eLpNorm (⇑g₁ - ⇑g₂) 1 volume := eLpNorm_mono_measure _ Measure.restrict_le_self
        _ = eLpNorm (⇑(g₁ - g₂)) 1 volume := eLpNorm_congr_ae hsub_V.symm
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) he1
  have hresK_uc : UniformContinuous resK := Metric.uniformContinuous_iff.mpr fun η hη ↦
    ⟨η, hη, fun {g₁ g₂} h ↦ lt_of_le_of_lt (hresK_lip g₁ g₂) h⟩
  have hS_sub_img : S_K ⊆ resK '' F := by
    rintro f ⟨ε, hε, hf_ae⟩
    have hmem : MemLp (B.indicator fun w ↦ Vsol ε (spacetimeSpace w) (spacetimeTime w)) 1 volume :=
      memLp_indicator_of_compact_box B hB_compact hB_sub (hcont_V hε)
    let g := hmem.toLp (B.indicator fun w ↦ Vsol ε (spacetimeSpace w) (spacetimeTime w))
    have hgF : g ∈ F := ⟨ε, hε, hmem.coeFn_toLp⟩
    refine ⟨g, hgF, Lp.ext ?_⟩
    have hae1 : (⇑(resK g)) =ᵐ[volume.restrict K_st] ⇑g :=
      ((Lp.memLp g).restrict K_st).coeFn_toLp
    have hae2 : (⇑g) =ᵐ[volume.restrict K_st]
        B.indicator (fun w ↦ Vsol ε (spacetimeSpace w) (spacetimeTime w)) :=
      ae_restrict_of_ae hmem.coeFn_toLp
    filter_upwards [hae1, hae2, hf_ae, ae_restrict_mem hK_compact.measurableSet] with
      z hz1 hz2 hzf hzK
    rw [hz1, hz2, Set.indicator_of_mem (hK_sub_B hzK), hzf]
  have hS_tb : TotallyBounded S_K := (hF_tb.image hresK_uc).subset hS_sub_img
  have hS_nonempty : ∀ ε ∈ Ioc 0 1, ∃ f ∈ S_K, ∀ᵐ z ∂volume.restrict K_st,
      f z = Vsol ε (spacetimeSpace z) (spacetimeTime z) := fun ε hε ↦ by
    have hcont_K : ContinuousOn (fun z ↦ Vsol ε (spacetimeSpace z) (spacetimeTime z)) K_st :=
      (continuousOn_spacetime_V B hB_sub (hcont_V hε)).mono hK_sub_B
    have hmem_K : MemLp (fun z ↦ Vsol ε (spacetimeSpace z) (spacetimeTime z)) 1
        (volume.restrict K_st) :=
      memLp_one_iff_integrable.mpr (hcont_K.integrableOn_compact hK_compact)
    exact ⟨hmem_K.toLp _, ⟨ε, hε, hmem_K.coeFn_toLp⟩, hmem_K.coeFn_toLp⟩
  exact ⟨hS_nonempty, hS_tb,
    isCompact_iff_totallyBounded_isComplete.mpr ⟨hS_tb.closure, isClosed_closure.isComplete⟩⟩

/-- **Lemma 4.1 (`lemma: L1_compact`, `main.tex:1481-1502`)**: under Assumption 1.1 with initial
data `U₀^ε ∈ [m, M]^n ⊆ 𝒰` (`0 < m < M`) and uniform `L¹` bound `∫ |∇V₀^ε| ≤ Λ₀`, any bounded
classical solutions `V^ε` of `(3.4)-(3.12)` for `ε ∈ (0, 1]` are precompact in `L¹_loc(Ω_T)`. -/
theorem lemma_4_1_L1_loc_precompact {n d : ℕ} (hn : 0 < n) {k c T m M Λ₀ : ℝ}
    (hk : 0 < k) (hT : 0 < T) (hm : 0 < m) (hM : m < M) (hΛ₀ : 0 ≤ Λ₀)
    {G K : Set (EuclideanSpace ℝ (Fin (n - 1)))} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : IsAdmissibleVelocity hn k c G K V)
    (hbox : { U : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, U i ∈ Icc m M } ⊆
      stateSpaceU hn c K)
    {U₀ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hU₀_box : ∀ {ε}, ε ∈ Ioc 0 1 → ∀ x (i : Fin n), U₀ ε x i ∈ Icc m M)
    (hgrad_int : ∀ {ε}, ε ∈ Ioc 0 1 →
      Integrable (fun x ↦ ‖gradient (fun y ↦ V (U₀ ε y)) x‖) volume)
    (hgrad_le : ∀ {ε}, ε ∈ Ioc 0 1 → ∫ x, ‖gradient (fun y ↦ V (U₀ ε y)) x‖ ≤ Λ₀)
    {Vsol : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hsol : ∀ {ε}, ε ∈ Ioc 0 1 → IsScalarVelocitySol ε k T (fun x ↦ V (U₀ ε x)) (Vsol ε))
    (hcont_V : ∀ {ε}, ε ∈ Ioc 0 1 →
      ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ Vsol ε p.2 p.1) (Icc 0 T ×ˢ univ))
    (hcont_Vt : ∀ {ε}, ε ∈ Ioc 0 1 →
      ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        deriv (fun s ↦ Vsol ε p.2 s) p.1) (Icc 0 T ×ˢ univ))
    (hbdd : ∀ {ε}, ε ∈ Ioc 0 1 → ∃ M_V M_g : ℝ, ∀ t ∈ Icc 0 T,
      ∀ x : EuclideanSpace ℝ (Fin d), Vsol ε x t ≤ M_V ∧ ‖gradient (fun y ↦ Vsol ε y t) x‖ ≤ M_g)
    (K_st : Set (EuclideanSpace ℝ (Fin (d + 1)))) (hK_compact : IsCompact K_st)
    (hK_sub : K_st ⊆ (omegaT d T : Set _)) :
    let S_K : Set (Lp ℝ 1 (volume.restrict K_st)) :=
      { f | ∃ ε ∈ Ioc 0 1, ∀ᵐ z ∂volume.restrict K_st,
        f z = Vsol ε (spacetimeSpace z) (spacetimeTime z) }
    (∀ ε ∈ Ioc 0 1, ∃ f ∈ S_K, ∀ᵐ z ∂volume.restrict K_st,
      f z = Vsol ε (spacetimeSpace z) (spacetimeTime z)) ∧
    TotallyBounded S_K ∧ IsCompact (closure S_K) := by
  let box : Set (EuclideanSpace ℝ (Fin n)) := { U | ∀ i : Fin n, U i ∈ Icc m M }
  let m₀ : ℝ := sInf (V '' box)
  let M₀ : ℝ := sSup (V '' box)
  have hV_ad := hV
  rw [isAdmissibleVelocity_iff] at hV_ad
  have hbox_eq : box = (EuclideanSpace.equiv (Fin n) ℝ).symm ''
      Set.pi univ (fun _ : Fin n ↦ Icc m M) := by
    ext U
    simp only [box, mem_ofPred_eq, mem_image, mem_univ_pi]
    exact ⟨fun hU ↦ ⟨U, hU, by ext i; rfl⟩, fun ⟨_, hy, rfl⟩ i ↦ hy i⟩
  have hbox_compact : IsCompact box := by
    rw [hbox_eq]
    exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image (by fun_prop)
  let ones : EuclideanSpace ℝ (Fin n) := (WithLp.equiv 2 (Fin n → ℝ)).symm fun _ ↦ 1
  have hm_mem : m • ones ∈ box := fun _ ↦ by
    simp only [PiLp.smul_apply, smul_eq_mul, mem_Icc, ones, WithLp.equiv_symm_apply, mul_one]
    exact ⟨le_rfl, hM.le⟩
  have hsub_cone : box ⊆ coneC hn G := fun U hU ↦
    (mem_coneC_iff hn G U).mpr
      ⟨lt_of_lt_of_le hm (by rw [firstCoord_apply]; exact (hU ⟨0, hn⟩).1),
        hV_ad.2.2.2.2.2.2.1 (hbox hU).2⟩
  have hV_cont : ContinuousOn V box := hV_ad.2.2.2.2.2.2.2.1.continuousOn.mono hsub_cone
  have himg_compact : IsCompact (V '' box) := hbox_compact.image_of_continuousOn hV_cont
  have himg_ne : (V '' box).Nonempty := ⟨V (m • ones), m • ones, hm_mem, rfl⟩
  have hm₀_mem : m₀ ∈ V '' box := himg_compact.sInf_mem himg_ne
  obtain ⟨U_lo, hU_lo_mem, hU_lo_eq⟩ := id hm₀_mem
  have hm₀_pos : 0 < m₀ := by
    rw [← hU_lo_eq]
    exact hV_ad.2.2.2.2.2.2.2.2.1 U_lo (hsub_cone hU_lo_mem)
  have hm₀M₀ : m₀ ≤ M₀ := le_csSup himg_compact.bddAbove hm₀_mem
  have hbounds : ∀ {ε}, ε ∈ Ioc 0 1 →
      ∀ x, ∀ t ∈ Icc 0 T, m₀ ≤ Vsol ε x t ∧ Vsol ε x t ≤ M₀ := by
    intro ε hε x t ht
    have hinit : ∀ y : EuclideanSpace ℝ (Fin d), m₀ ≤ V (U₀ ε y) ∧ V (U₀ ε y) ≤ M₀ := fun y ↦
      ⟨csInf_le himg_compact.bddBelow ⟨U₀ ε y, hU₀_box hε y, rfl⟩,
        le_csSup himg_compact.bddAbove ⟨U₀ ε y, hU₀_box hε y, rfl⟩⟩
    exact Vsol_mem_Icc_of_isScalarVelocitySol hε.1 hk (hsol hε) (hcont_V hε) (hbdd hε) hinit
      t ht x
  exact lemma_4_1_L1_loc_precompact_of_bounded hk hT hm₀_pos hm₀M₀ hΛ₀ hsol hcont_V hcont_Vt
    hbounds hgrad_int hgrad_le K_st hK_compact hK_sub

end Precompactness

end Papers.arxiv_2609_13989
