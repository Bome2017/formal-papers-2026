module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Genheng Zhao, "A note on large clusters of
   $E_2$-numbers", arXiv:2609.35548, https://arxiv.org/abs/2609.35548. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_35548.SonoPositivity
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Smooth Approximation and $L^2(\mathcal{R}_k)$ Continuity of Sono's Functionals

Formalization of Lemma 4.3 (`lem:smoothing`) from Section 4 of Genheng Zhao,
*A note on large clusters of $E_2$-numbers* (`arXiv:2609.35548`):
quantitative $L^2(\mathcal{R}_k)$ continuity of $I_k, J_k^{(m)}, L_{k,0}^{(m)}, M_{k,0}^{(m)},
\mathcal{E}_{k,\eta}$ (`tendsto_sonoIntegral{I,J,L,M}_of_tendsto_eLpNorm`,
`tendsto_sonoFunctionalE_of_tendsto_eLpNorm`), open simplex geometry (`openSimplex`,
`openSimplex_subset_interior_simplexRk`, `volume_simplexRk_sdiff_openSimplex_eq_zero`), and
density of $C_c^\infty(\mathcal{R}_k^\circ)$ in $L^2(\mathcal{R}_k)$ preserving strict
positivity (`exists_contDiff_tsupport_subset_interior_eLpNorm_sub_lt`,
`exists_contDiff_interior_sonoApprox`, `exists_contDiff_interior_sonoPositivity`,
`exists_contDiff_interior_sonoRatio_gt`), together with `\eqref{eq:B-operator}`
(`integral_fiberB_sq_le` in `Papers.arxiv_2609_35548.SonoPositivity`).
-/

public section

namespace Papers.arxiv_2609_35548

open ContinuousLinearMap Filter Finset MeasureTheory Metric SemiprimeSieve Set
open scoped Convolution ENNReal Pointwise Topology

/-! ### Quantitative $L^2(\mathcal{R}_k)$ continuity of Sono's functionals -/

private theorem extendSimplex_sub {k : ℕ} (G F : (Fin k → ℝ) → ℝ) :
    extendSimplex (G - F) = extendSimplex G - extendSimplex F := by
  ext u; by_cases hu : u ∈ simplexRk k <;> simp [extendSimplex_def, hu]

private theorem norm_toLp_extendSimplex_sq {k : ℕ} {F : (Fin k → ℝ) → ℝ}
    (hF : MemLp (extendSimplex F) 2 volume) :
    ‖hF.toLp (extendSimplex F)‖ ^ 2 = sonoIntegralI k F := by
  rw [MemLp.norm_toLp_sq, sonoIntegralI_eq_integral_extendSimplex_sq]
  simp_rw [Real.norm_eq_abs, sq_abs]

private theorem integrable_mul_of_memLp {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {u v : α → ℝ} (hu : MemLp u 2 ν) (hv : MemLp v 2 ν) : Integrable (fun x ↦ u x * v x) ν := by
  refine (hu.integrable_sq.add hv.integrable_sq).mono'
    (hu.aestronglyMeasurable.mul hv.aestronglyMeasurable) (Eventually.of_forall fun x ↦ ?_)
  dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs, abs_mul]
  nlinarith [sq_nonneg (|u x| - |v x|), sq_abs (u x), sq_abs (v x)]

private theorem abs_integral_mul_le_of_memLp {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {u v : α → ℝ} (hu : MemLp u 2 ν) (hv : MemLp v 2 ν) :
    |∫ x, u x * v x ∂ν| ≤ ‖hu.toLp u‖ * ‖hv.toLp v‖ := by
  have hint : ∫ x, u x * v x ∂ν = inner ℝ (hu.toLp u) (hv.toLp v) := by
    rw [MeasureTheory.L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with x hxu hxv; simp [hxu, hxv, mul_comm]
  rw [hint]; exact abs_real_inner_le_norm _ _

private theorem abs_sq_norm_sub_sq_norm_le {α : Type*} [MeasurableSpace α] {ν : Measure α}
    (a b : Lp ℝ 2 ν) : |‖b‖ ^ 2 - ‖a‖ ^ 2| ≤ ‖b - a‖ * (2 * ‖a‖ + ‖b - a‖) := by
  rw [show ‖b‖ ^ 2 - ‖a‖ ^ 2 = (‖b‖ - ‖a‖) * (‖b‖ + ‖a‖) by ring, abs_mul,
    abs_of_nonneg (add_nonneg (norm_nonneg b) (norm_nonneg a))]
  refine mul_le_mul (abs_norm_sub_norm_le b a) ?_ (by positivity) (norm_nonneg _)
  linarith [show ‖b‖ ≤ ‖a‖ + ‖b - a‖ by simpa [add_comm] using norm_le_norm_add_norm_sub' b a]

private theorem norm_toLp_tailFiber_le {k : ℕ} (m : Fin k) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1)
    {F : (Fin k → ℝ) → ℝ} (hF : MemLp (extendSimplex F) 2 volume) :
    ‖(memLp_tailFiber m hc hF).toLp (tailFiber m F c)‖ ≤ ‖hF.toLp (extendSimplex F)‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [MemLp.norm_toLp_sq, norm_toLp_extendSimplex_sq]; simp_rw [Real.norm_eq_abs, sq_abs]
  exact (integral_tailFiber_sq_le m hc hF).trans
    (mul_le_of_le_one_left (sonoIntegralI_nonneg k F) (by linarith [hc.1]))

private theorem norm_toLp_fiberA_le {k : ℕ} (m : Fin k) {F : (Fin k → ℝ) → ℝ}
    (hF : MemLp (extendSimplex F) 2 volume) :
    ‖(memLp_fiberA m hF).toLp (fiberA m F)‖ ≤ ‖hF.toLp (extendSimplex F)‖ := by
  have h0 := norm_toLp_tailFiber_le m ⟨le_rfl, zero_le_one⟩ hF
  have hae : tailFiber m F 0 =ᵐ[volume.restrict (unitCubeHat m)] fiberA m F :=
    Eventually.of_forall fun _ ↦ tailFiber_zero m F _
  rwa [Lp.norm_toLp, eLpNorm_congr_ae hae, ← Lp.norm_toLp (fiberA m F) (memLp_fiberA m hF)] at h0

private theorem norm_toLp_sub_eq_toReal {k : ℕ} {F G : (Fin k → ℝ) → ℝ}
    (hF : MemLp (extendSimplex F) 2 volume) (hG : MemLp (extendSimplex G) 2 volume) :
    ‖hG.toLp (extendSimplex G) - hF.toLp (extendSimplex F)‖ =
      (eLpNorm (extendSimplex G - extendSimplex F) 2 volume).toReal := by
  rw [← Lp.norm_toLp _ (hG.sub hF), Lp.norm_toLp, toReal_eLpNorm]
  refine Lp.norm_eq_lpNorm_of_ae_eq ?_
  filter_upwards [Lp.coeFn_sub (hG.toLp _) (hF.toLp _), hG.coeFn_toLp, hF.coeFn_toLp]
    with u hu h1 h2; rw [hu, Pi.sub_apply, h1, h2, Pi.sub_apply]

private theorem abs_integral_fiberA_mul_tailFiber_sub_le {k : ℕ} (m : Fin k) {c : ℝ}
    (hc : c ∈ Icc (0 : ℝ) 1) {F G : (Fin k → ℝ) → ℝ}
    (hF : MemLp (extendSimplex F) 2 volume) (hG : MemLp (extendSimplex G) 2 volume) :
    |(∫ uHat in unitCubeHat m, fiberA m G uHat * tailFiber m G c uHat) -
        (∫ uHat in unitCubeHat m, fiberA m F uHat * tailFiber m F c uHat)| ≤
      (eLpNorm (extendSimplex G - extendSimplex F) 2 volume).toReal *
        (2 * ‖hF.toLp (extendSimplex F)‖ +
          (eLpNorm (extendSimplex G - extendSimplex F) 2 volume).toReal) := by
  let μm := volume.restrict (unitCubeHat m)
  have hGF : MemLp (extendSimplex (G - F)) 2 volume := by rw [extendSimplex_sub]; exact hG.sub hF
  have hD : ‖hGF.toLp (extendSimplex (G - F))‖ =
      (eLpNorm (extendSimplex G - extendSimplex F) 2 volume).toReal := by
    rw [Lp.norm_toLp, extendSimplex_sub]
  have hAG := memLp_fiberA m hG; have hTG := memLp_tailFiber m hc hG
  have hAF := memLp_fiberA m hF; have hTF := memLp_tailFiber m hc hF
  have hAGF := memLp_fiberA m hGF; have hTGF := memLp_tailFiber m hc hGF
  have hae : ∀ᵐ uHat ∂μm, fiberA m G uHat * tailFiber m G c uHat -
        fiberA m F uHat * tailFiber m F c uHat =
      fiberA m (G - F) uHat * tailFiber m G c uHat +
        fiberA m F uHat * tailFiber m (G - F) c uHat := by
    filter_upwards [ae_restrict_of_ae (fiberA_sub_ae m hG hF),
      ae_restrict_of_ae (tailFiber_sub_ae m c hG hF)] with uHat hA hT; rw [hA, hT]; ring
  have hsplit : (∫ uHat, fiberA m G uHat * tailFiber m G c uHat ∂μm) -
        (∫ uHat, fiberA m F uHat * tailFiber m F c uHat ∂μm) =
      (∫ uHat, fiberA m (G - F) uHat * tailFiber m G c uHat ∂μm) +
        (∫ uHat, fiberA m F uHat * tailFiber m (G - F) c uHat ∂μm) := by
    rw [← integral_sub (integrable_mul_of_memLp hAG hTG) (integrable_mul_of_memLp hAF hTF),
      integral_congr_ae hae,
      integral_add (integrable_mul_of_memLp hAGF hTG) (integrable_mul_of_memLp hAF hTGF)]
  have hG_le : ‖hTG.toLp (tailFiber m G c)‖ ≤
      ‖hF.toLp (extendSimplex F)‖ + ‖hGF.toLp (extendSimplex (G - F))‖ := by
    refine (norm_toLp_tailFiber_le m hc hG).trans ?_
    have htri := norm_le_norm_add_norm_sub' (hG.toLp (extendSimplex G)) (hF.toLp (extendSimplex F))
    rw [norm_toLp_sub_eq_toReal hF hG, ← hD] at htri; linarith
  have hb1 := (abs_integral_mul_le_of_memLp hAGF hTG).trans
    (mul_le_mul (norm_toLp_fiberA_le m hGF) hG_le (norm_nonneg _) (norm_nonneg _))
  have hb2 := (abs_integral_mul_le_of_memLp hAF hTGF).trans (mul_le_mul
    (norm_toLp_fiberA_le m hF) (norm_toLp_tailFiber_le m hc hGF) (norm_nonneg _) (norm_nonneg _))
  rw [hsplit, ← hD]; exact (abs_add_le _ _).trans (by nlinarith)

private theorem abs_integral_tailFiber_sq_sub_le {k : ℕ} (m : Fin k) {c : ℝ}
    (hc : c ∈ Icc (0 : ℝ) 1) {F G : (Fin k → ℝ) → ℝ}
    (hF : MemLp (extendSimplex F) 2 volume) (hG : MemLp (extendSimplex G) 2 volume) :
    |(∫ uHat in unitCubeHat m, (tailFiber m G c uHat) ^ 2) -
        (∫ uHat in unitCubeHat m, (tailFiber m F c uHat) ^ 2)| ≤
      (eLpNorm (extendSimplex G - extendSimplex F) 2 volume).toReal *
        (2 * ‖hF.toLp (extendSimplex F)‖ +
          (eLpNorm (extendSimplex G - extendSimplex F) 2 volume).toReal) := by
  let μm := volume.restrict (unitCubeHat m)
  have hGF : MemLp (extendSimplex (G - F)) 2 volume := by rw [extendSimplex_sub]; exact hG.sub hF
  let Tf := (memLp_tailFiber m hc hF).toLp (tailFiber m F c)
  let Tg := (memLp_tailFiber m hc hG).toLp (tailFiber m G c)
  have hnorm_sub : ‖Tg - Tf‖ ≤ (eLpNorm (extendSimplex G - extendSimplex F) 2 volume).toReal := by
    have hae : ((Tg - Tf : Lp ℝ 2 μm) : ({i : Fin k // i ≠ m} → ℝ) → ℝ) =ᵐ[μm]
        tailFiber m (G - F) c := by
      filter_upwards [Lp.coeFn_sub Tg Tf, (memLp_tailFiber m hc hG).coeFn_toLp,
        (memLp_tailFiber m hc hF).coeFn_toLp, ae_restrict_of_ae (tailFiber_sub_ae m c hG hF)]
        with uHat hsub h1 h2 hT; rw [hsub, Pi.sub_apply, h1, h2, ← hT]
    rw [Lp.norm_eq_lpNorm_of_ae_eq hae, ← toReal_eLpNorm,
      ← Lp.norm_toLp _ (memLp_tailFiber m hc hGF), ← Lp.norm_toLp _ (hG.sub hF)]
    simpa only [← extendSimplex_sub] using norm_toLp_tailFiber_le m hc hGF
  have hsq : ∀ (H : (Fin k → ℝ) → ℝ) (hH : MemLp (extendSimplex H) 2 volume),
      (∫ uHat in unitCubeHat m, (tailFiber m H c uHat) ^ 2) =
        ‖(memLp_tailFiber m hc hH).toLp (tailFiber m H c)‖ ^ 2 := fun H hH ↦ by
    rw [MemLp.norm_toLp_sq]; simp_rw [Real.norm_eq_abs, sq_abs]
  rw [hsq G hG, hsq F hF]; have hTf_le := norm_toLp_tailFiber_le m hc hF
  exact (abs_sq_norm_sub_sq_norm_le Tf Tg).trans (by gcongr)

private theorem tendsto_eLpNorm_toReal_mul {k : ℕ} {ι : Type*} {l : Filter ι}
    {F : (Fin k → ℝ) → ℝ} {F_j : ι → (Fin k → ℝ) → ℝ} (hF : MemLp (extendSimplex F) 2 volume)
    (ht : Tendsto (fun j ↦ eLpNorm (extendSimplex (F_j j) - extendSimplex F) 2 volume) l (𝓝 0)) :
    Tendsto (fun j ↦ (eLpNorm (extendSimplex (F_j j) - extendSimplex F) 2 volume).toReal *
      (2 * ‖hF.toLp (extendSimplex F)‖ +
        (eLpNorm (extendSimplex (F_j j) - extendSimplex F) 2 volume).toReal)) l (𝓝 0) := by
  have ht0 : Tendsto (fun j ↦ (eLpNorm (extendSimplex (F_j j) - extendSimplex F) 2 volume).toReal)
      l (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp ht
  simpa using ht0.mul (tendsto_const_nhds.add ht0)

private theorem tendsto_weighted_tail_integral_of_tendsto_eLpNorm {k : ℕ} {θ η : ℝ}
    (hη₀ : 0 < η) (hηθ : η < θ / 2) (hθ₂ : θ < 2) (p : ℕ)
    (Φ : ((Fin k → ℝ) → ℝ) → ℝ → ℝ) {ι : Type*} {l : Filter ι}
    {F : (Fin k → ℝ) → ℝ} {F_j : ι → (Fin k → ℝ) → ℝ}
    (hF : MemLp (extendSimplex F) 2 volume)
    (ht : Tendsto (fun j ↦ eLpNorm (extendSimplex (F_j j) - extendSimplex F) 2 volume) l (𝓝 0))
    (hΦ_F : ContinuousOn (Φ F) (Icc 0 1)) (hΦ_Fj : ∀ j, ContinuousOn (Φ (F_j j)) (Icc 0 1))
    (hΦ_bd : ∀ j, ∀ c ∈ Icc (0 : ℝ) 1, |Φ (F_j j) c - Φ F c| ≤
      (eLpNorm (extendSimplex (F_j j) - extendSimplex F) 2 volume).toReal *
        (2 * ‖hF.toLp (extendSimplex F)‖ +
          (eLpNorm (extendSimplex (F_j j) - extendSimplex F) 2 volume).toReal)) :
    Tendsto (fun j ↦ ∫ ξ in η..(θ / 2), ((θ / 2) ^ p / (ξ * (1 - ξ))) * Φ (F_j j) (2 * ξ / θ))
      l (𝓝 (∫ ξ in η..(θ / 2), ((θ / 2) ^ p / (ξ * (1 - ξ))) * Φ F (2 * ξ / θ))) := by
  have hθ₀ : 0 < θ := by linarith
  have hden_ne : ∀ ξ ∈ uIcc η (θ / 2), ξ * (1 - ξ) ≠ 0 := fun ξ hξ ↦ by
    rw [uIcc_of_le hηθ.le] at hξ
    exact mul_ne_zero (hη₀.trans_le hξ.1).ne' (by linarith [hξ.2] : 1 - ξ ≠ 0)
  have hc_sub : ∀ ξ ∈ uIcc η (θ / 2), 2 * ξ / θ ∈ Icc (0 : ℝ) 1 := fun ξ hξ ↦ by
    rw [uIcc_of_le hηθ.le] at hξ
    exact ⟨div_nonneg (by linarith [hξ.1]) hθ₀.le, (div_le_one hθ₀).mpr (by linarith [hξ.2])⟩
  have hw_cont : ContinuousOn (fun ξ : ℝ ↦ (θ / 2) ^ p / (ξ * (1 - ξ))) (uIcc η (θ / 2)) :=
    continuousOn_const.div (by fun_prop) hden_ne
  let C : ℝ := (θ / 2) ^ p * (Real.log ((1 - η) / η) - Real.log ((2 - θ) / θ))
  have hlim : Tendsto (fun j ↦ C * ((eLpNorm (extendSimplex (F_j j) - extendSimplex F)
        2 volume).toReal * (2 * ‖hF.toLp (extendSimplex F)‖ +
          (eLpNorm (extendSimplex (F_j j) - extendSimplex F) 2 volume).toReal))) l (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := C)).mul (tendsto_eLpNorm_toReal_mul hF ht)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ ?_) hlim
  have hIG : IntervalIntegrable (fun ξ ↦ ((θ / 2) ^ p / (ξ * (1 - ξ))) * Φ (F_j j) (2 * ξ / θ))
      volume η (θ / 2) := (hw_cont.mul ((hΦ_Fj j).comp (by fun_prop) hc_sub)).intervalIntegrable
  have hIF : IntervalIntegrable (fun ξ ↦ ((θ / 2) ^ p / (ξ * (1 - ξ))) * Φ F (2 * ξ / θ))
      volume η (θ / 2) := (hw_cont.mul (hΦ_F.comp (by fun_prop) hc_sub)).intervalIntegrable
  let D_bd := (eLpNorm (extendSimplex (F_j j) - extendSimplex F) 2 volume).toReal *
    (2 * ‖hF.toLp (extendSimplex F)‖ +
      (eLpNorm (extendSimplex (F_j j) - extendSimplex F) 2 volume).toReal)
  have hmaj : IntervalIntegrable (fun ξ ↦ ((θ / 2) ^ p / (ξ * (1 - ξ))) * D_bd)
      volume η (θ / 2) := (hw_cont.mul continuousOn_const).intervalIntegrable
  rw [← intervalIntegral.integral_sub hIG hIF]
  refine (intervalIntegral.norm_integral_le_integral_norm hηθ.le).trans
    ((intervalIntegral.integral_mono_on hηθ.le (hIG.sub hIF).norm hmaj fun ξ hξ ↦ ?_).trans_eq
      ?_)
  · have hw_nn : 0 ≤ (θ / 2) ^ p / (ξ * (1 - ξ)) :=
      div_nonneg (by positivity) (mul_nonneg (hη₀.trans_le hξ.1).le (by linarith [hξ.2]))
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg hw_nn]
    exact mul_le_mul_of_nonneg_left
      (hΦ_bd j _ (hc_sub ξ ((uIcc_of_le hηθ.le).symm ▸ hξ))) hw_nn
  · rw [show (fun ξ ↦ ((θ / 2) ^ p / (ξ * (1 - ξ))) * D_bd) =
        fun ξ ↦ (1 / (ξ * (1 - ξ))) * ((θ / 2) ^ p * D_bd) from funext fun ξ ↦ by ring,
      intervalIntegral.integral_mul_const, intervalIntegral_one_div_mul_one_sub hη₀ hηθ.le hθ₂]
    dsimp [C, D_bd]; ring

/-- **Lemma 4.3** (`lem:smoothing`, $I_k$ continuity): if $F_j \to F$ in $L^2(\mathcal{R}_k)$,
then $I_k(F_j) \to I_k(F)$. -/
theorem tendsto_sonoIntegralI_of_tendsto_eLpNorm {k : ℕ} {ι : Type*} {l : Filter ι}
    {F : (Fin k → ℝ) → ℝ} {F_j : ι → (Fin k → ℝ) → ℝ}
    (hF : MemLp (extendSimplex F) 2 volume) (hFj : ∀ j, MemLp (extendSimplex (F_j j)) 2 volume)
    (ht : Tendsto (fun j ↦ eLpNorm (extendSimplex (F_j j) - extendSimplex F) 2 volume) l (𝓝 0)) :
    Tendsto (fun j ↦ sonoIntegralI k (F_j j)) l (𝓝 (sonoIntegralI k F)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ ?_) (tendsto_eLpNorm_toReal_mul hF ht)
  rw [← norm_toLp_extendSimplex_sq (hFj j), ← norm_toLp_extendSimplex_sq hF,
    ← norm_toLp_sub_eq_toReal hF (hFj j)]
  exact abs_sq_norm_sub_sq_norm_le _ _

/-- **Lemma 4.3** (`lem:smoothing`, $J_k^{(m)}$ continuity): if $F_j \to F$ in
$L^2(\mathcal{R}_k)$, then $J_k^{(m)}(F_j) \to J_k^{(m)}(F)$. -/
theorem tendsto_sonoIntegralJ_of_tendsto_eLpNorm {k : ℕ} (m : Fin k) {ι : Type*} {l : Filter ι}
    {F : (Fin k → ℝ) → ℝ} {F_j : ι → (Fin k → ℝ) → ℝ}
    (hF : MemLp (extendSimplex F) 2 volume) (hFj : ∀ j, MemLp (extendSimplex (F_j j)) 2 volume)
    (ht : Tendsto (fun j ↦ eLpNorm (extendSimplex (F_j j) - extendSimplex F) 2 volume) l (𝓝 0)) :
    Tendsto (fun j ↦ sonoIntegralJ m (F_j j)) l (𝓝 (sonoIntegralJ m F)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ ?_) (tendsto_eLpNorm_toReal_mul hF ht)
  rw [Real.norm_eq_abs, sonoIntegralJ_def, sonoIntegralJ_def]
  simpa only [← tailFiber_zero] using
    abs_integral_tailFiber_sq_sub_le m ⟨le_rfl, zero_le_one⟩ hF (hFj j)

/-- **Lemma 4.3** (`lem:smoothing`, $L_{k,0}^{(m)}$ continuity): if $F_j \to F$ in
$L^2(\mathcal{R}_k)$ and $0 < \eta < \theta / 2 < 1$, then
$L_{k,0}^{(m)}(F_j) \to L_{k,0}^{(m)}(F)$. -/
theorem tendsto_sonoIntegralL_of_tendsto_eLpNorm {k : ℕ} (m : Fin k) {θ η : ℝ}
    (hη₀ : 0 < η) (hηθ : η < θ / 2) (hθ₂ : θ < 2) {ι : Type*} {l : Filter ι}
    {F : (Fin k → ℝ) → ℝ} {F_j : ι → (Fin k → ℝ) → ℝ}
    (hF : MemLp (extendSimplex F) 2 volume) (hFj : ∀ j, MemLp (extendSimplex (F_j j)) 2 volume)
    (ht : Tendsto (fun j ↦ eLpNorm (extendSimplex (F_j j) - extendSimplex F) 2 volume) l (𝓝 0)) :
    Tendsto (fun j ↦ sonoIntegralL m θ η (F_j j)) l (𝓝 (sonoIntegralL m θ η F)) := by
  have hθ₀ : 0 < θ := by linarith
  simp_rw [sonoIntegralL_eq_tailFiber m hθ₀ hηθ.le]
  simpa only [pow_one] using tendsto_weighted_tail_integral_of_tendsto_eLpNorm hη₀ hηθ hθ₂ 1
    (fun H c ↦ ∫ uHat in unitCubeHat m, fiberA m H uHat * tailFiber m H c uHat) hF ht
    (continuousOn_integral_fiberA_mul_tailFiber m hF)
    (fun j ↦ continuousOn_integral_fiberA_mul_tailFiber m (hFj j))
    (fun j _ hc ↦ abs_integral_fiberA_mul_tailFiber_sub_le m hc hF (hFj j))

/-- **Lemma 4.3** (`lem:smoothing`, $M_{k,0}^{(m)}$ continuity): if $F_j \to F$ in
$L^2(\mathcal{R}_k)$ and $0 < \eta < \theta / 2 < 1$, then
$M_{k,0}^{(m)}(F_j) \to M_{k,0}^{(m)}(F)$. -/
theorem tendsto_sonoIntegralM_of_tendsto_eLpNorm {k : ℕ} (m : Fin k) {θ η : ℝ}
    (hη₀ : 0 < η) (hηθ : η < θ / 2) (hθ₂ : θ < 2) {ι : Type*} {l : Filter ι}
    {F : (Fin k → ℝ) → ℝ} {F_j : ι → (Fin k → ℝ) → ℝ}
    (hF : MemLp (extendSimplex F) 2 volume) (hFj : ∀ j, MemLp (extendSimplex (F_j j)) 2 volume)
    (ht : Tendsto (fun j ↦ eLpNorm (extendSimplex (F_j j) - extendSimplex F) 2 volume) l (𝓝 0)) :
    Tendsto (fun j ↦ sonoIntegralM m θ η (F_j j)) l (𝓝 (sonoIntegralM m θ η F)) := by
  have hθ₀ : 0 < θ := by linarith
  simp_rw [sonoIntegralM_eq_tailFiber m hθ₀ hηθ.le]
  exact tendsto_weighted_tail_integral_of_tendsto_eLpNorm hη₀ hηθ hθ₂ 2
    (fun H c ↦ ∫ uHat in unitCubeHat m, (tailFiber m H c uHat) ^ 2) hF ht
    (continuousOn_integral_tailFiber_sq m hF)
    (fun j ↦ continuousOn_integral_tailFiber_sq m (hFj j))
    (fun j _ hc ↦ abs_integral_tailFiber_sq_sub_le m hc hF (hFj j))

/-- **Lemma 4.3** (`lem:smoothing`, $\mathcal{E}_{k,\eta}$ continuity): if $F_j \to F$ in
$L^2(\mathcal{R}_k)$ and $0 < \eta < \theta / 2 < 1$, then
$\mathcal{E}_{k,\eta}(F_j) \to \mathcal{E}_{k,\eta}(F)$. -/
theorem tendsto_sonoFunctionalE_of_tendsto_eLpNorm {k : ℕ} {θ η : ℝ}
    (hη₀ : 0 < η) (hηθ : η < θ / 2) (hθ₂ : θ < 2) {ι : Type*} {l : Filter ι}
    {F : (Fin k → ℝ) → ℝ} {F_j : ι → (Fin k → ℝ) → ℝ}
    (hF : MemLp (extendSimplex F) 2 volume) (hFj : ∀ j, MemLp (extendSimplex (F_j j)) 2 volume)
    (ht : Tendsto (fun j ↦ eLpNorm (extendSimplex (F_j j) - extendSimplex F) 2 volume) l (𝓝 0)) :
    Tendsto (fun j ↦ sonoFunctionalE k θ η (F_j j)) l (𝓝 (sonoFunctionalE k θ η F)) := by
  simp_rw [sonoFunctionalE_def]
  exact ((tendsto_const_nhds.mul (tendsto_finsetSum Finset.univ fun m _ ↦
      tendsto_sonoIntegralL_of_tendsto_eLpNorm m hη₀ hηθ hθ₂ hF hFj ht)).add
    (tendsto_const_nhds.mul (tendsto_finsetSum Finset.univ fun m _ ↦
      tendsto_sonoIntegralJ_of_tendsto_eLpNorm m hF hFj ht))).add
    (tendsto_finsetSum Finset.univ fun m _ ↦
      tendsto_sonoIntegralM_of_tendsto_eLpNorm m hη₀ hηθ hθ₂ hF hFj ht)

/-! ### Open simplex geometry and density of $C_c^\infty(\mathcal{R}_k^\circ)$ -/

private theorem isOpen_simplexBand (k : ℕ) (c₁ c₂ : ℝ) :
    IsOpen {u : Fin k → ℝ | (∀ i, c₁ < u i) ∧ ∑ i, u i < c₂} :=
  (by simpa only [Set.ofPred_forall] using isOpen_iInter_of_finite fun i ↦
    isOpen_lt continuous_const (continuous_apply i) :
      IsOpen {u : Fin k → ℝ | ∀ i, c₁ < u i}).inter
    (isOpen_lt (by fun_prop : Continuous fun u : Fin k → ℝ ↦ ∑ i, u i) continuous_const)

/-- The open standard $k$-simplex
$\{u \in (0, \infty)^k : \sum_{i=1}^k u_i < 1\} \subseteq \mathcal{R}_k^\circ$. -/
def openSimplex (k : ℕ) : Set (Fin k → ℝ) :=
  {u : Fin k → ℝ | (∀ i, 0 < u i) ∧ ∑ i, u i < 1}

/-- Definitional formula for `openSimplex`. -/
theorem openSimplex_def (k : ℕ) :
    openSimplex k = {u : Fin k → ℝ | (∀ i, 0 < u i) ∧ ∑ i, u i < 1} := by rfl

/-- Membership characterization for `openSimplex`. -/
@[simp, grind =]
theorem mem_openSimplex_iff {k : ℕ} {u : Fin k → ℝ} :
    u ∈ openSimplex k ↔ (∀ i, 0 < u i) ∧ ∑ i, u i < 1 := by rfl

/-- `openSimplex k` is open in $\mathbb{R}^k$. -/
theorem isOpen_openSimplex (k : ℕ) : IsOpen (openSimplex k) := isOpen_simplexBand k 0 1

/-- `openSimplex k` is contained in `SemiprimeSieve.simplexRk k`. -/
theorem openSimplex_subset_simplexRk (k : ℕ) : openSimplex k ⊆ simplexRk k := fun _ hu ↦ by
  rw [mem_simplexRk_iff]; rw [mem_openSimplex_iff] at hu; exact ⟨fun i ↦ (hu.1 i).le, hu.2.le⟩

/-- `openSimplex k` is contained in the interior of `SemiprimeSieve.simplexRk k`. -/
theorem openSimplex_subset_interior_simplexRk (k : ℕ) :
    openSimplex k ⊆ interior (simplexRk k) :=
  interior_maximal (openSimplex_subset_simplexRk k) (isOpen_openSimplex k)

/-- The boundary difference $\mathcal{R}_k \setminus \mathrm{openSimplex}(k)$ has Lebesgue measure
zero. -/
theorem volume_simplexRk_sdiff_openSimplex_eq_zero (k : ℕ) :
    volume (simplexRk k \ openSimplex k) = 0 := by
  rcases eq_or_ne k 0 with rfl | hk
  · rw [show simplexRk 0 \ openSimplex 0 = ∅ by ext u; simp, measure_empty]
  · have hsub : simplexRk k \ openSimplex k ⊆
        (⋃ i : Fin k, {u : Fin k → ℝ | u i = 0}) ∪ {u : Fin k → ℝ | ∑ i, u i = 1} := by
      rintro u ⟨hR, hnot⟩
      rw [mem_simplexRk_iff] at hR; rw [mem_openSimplex_iff] at hnot
      by_cases hall : ∀ i, 0 < u i
      · exact Or.inr (le_antisymm hR.2 (not_lt.mp fun hlt ↦ hnot ⟨hall, hlt⟩))
      · push Not at hall; obtain ⟨i, hi⟩ := hall
        exact Or.inl (mem_iUnion.mpr ⟨i, le_antisymm hi (hR.1 i)⟩)
    refine measure_mono_null hsub (measure_union_null (measure_iUnion_null fun i ↦ ?_) ?_)
    · let K : Submodule ℝ (Fin k → ℝ) :=
        { carrier := {u | u i = 0}, zero_mem' := rfl
          add_mem' := fun hx hy ↦ by simp only [Set.mem_ofPred_eq, Pi.add_apply] at *; linarith
          smul_mem' := fun _ _ hx ↦ by
            simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul] at *; simp [hx] }
      exact Measure.addHaar_submodule volume K fun htop ↦ by
        simpa [K] using (htop ▸ Submodule.mem_top : Pi.single i (1 : ℝ) ∈ K)
    · let S : Submodule ℝ (Fin k → ℝ) :=
        { carrier := {u | ∑ i, u i = 0}, zero_mem' := by simp
          add_mem' := fun hx hy ↦ by
            simp only [Set.mem_ofPred_eq, Pi.add_apply, Finset.sum_add_distrib] at *; linarith
          smul_mem' := fun _ _ hx ↦ by
            simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at *
            simp [hx] }
      let v₀ : Fin k → ℝ := Pi.single ⟨0, Nat.pos_of_ne_zero hk⟩ (1 : ℝ)
      have hne : S ≠ ⊤ := fun htop ↦ by simpa [S, v₀] using (htop ▸ Submodule.mem_top : v₀ ∈ S)
      have heq : {u : Fin k → ℝ | ∑ i, u i = 1} = v₀ +ᵥ (S : Set (Fin k → ℝ)) := by
        ext u; simp only [Set.mem_ofPred_eq, Set.mem_vadd_set, SetLike.mem_coe]
        refine ⟨fun hu ↦ ⟨u - v₀, ?_, add_sub_cancel v₀ u⟩, ?_⟩
        · change ∑ i, (u - v₀) i = 0; simp [Pi.sub_apply, Finset.sum_sub_distrib, v₀, hu]
        · rintro ⟨w, hw, rfl⟩; change ∑ i, w i = 0 at hw; simp [v₀, Finset.sum_add_distrib, hw]
      rw [heq, measure_vadd]; exact Measure.addHaar_submodule volume S hne

/-- Any continuous function on $\mathbb{R}^k$ satisfies `MemLp (extendSimplex G) 2 volume`. -/
theorem memLp_extendSimplex_of_continuous {k : ℕ} {G : (Fin k → ℝ) → ℝ} (hG : Continuous G) :
    MemLp (extendSimplex G) 2 volume := by
  rw [memLp_extendSimplex_iff]
  have : IsFiniteMeasure (volume.restrict (simplexRk k)) :=
    isFiniteMeasure_restrict.mpr (isCompact_simplexRk k).measure_lt_top.ne
  obtain ⟨C, hC⟩ := (isCompact_simplexRk k).exists_bound_of_continuousOn hG.continuousOn
  exact MemLp.of_bound hG.aestronglyMeasurable C
    (ae_restrict_of_forall_mem (measurableSet_simplexRk k) fun u hu ↦ hC u hu)

/-- **Lemma 4.3** (`lem:smoothing`, density of $C_c^\infty(\mathcal{R}_k^\circ)$): every function
$F$ with $\widetilde{F} \in L^2(\mathbb{R}^k)$ can be approximated arbitrarily closely in
$L^2(\mathcal{R}_k)$ by a function $G \in C_c^\infty(\mathcal{R}_k^\circ)$. -/
theorem exists_contDiff_tsupport_subset_interior_eLpNorm_sub_lt (k : ℕ) (F : (Fin k → ℝ) → ℝ)
    (hF : MemLp (extendSimplex F) 2 volume) {ε : ℝ} (hε : 0 < ε) :
    ∃ G : (Fin k → ℝ) → ℝ, ContDiff ℝ (⊤ : ℕ∞) G ∧ HasCompactSupport G ∧
        tsupport G ⊆ interior (simplexRk k) ∧ (∀ u, u ∉ simplexRk k → G u = 0) ∧
        (eLpNorm (extendSimplex G - extendSimplex F) 2 volume).toReal < ε := by
  let a : ℕ → ℝ := fun n ↦ (1 : ℝ) / ((n : ℝ) + 2)
  let W : ℕ → Set (Fin k → ℝ) := fun n ↦ {u | (∀ i, a n < u i) ∧ ∑ i, u i < 1 - a n}
  have hW_open : ∀ n, IsOpen (W n) := fun n ↦ isOpen_simplexBand k (a n) (1 - a n)
  have hW_cl_sub : ∀ n, closure (W n) ⊆ openSimplex k := fun n ↦ by
    let C : Set (Fin k → ℝ) := {u | (∀ i, a n ≤ u i) ∧ ∑ i, u i ≤ 1 - a n}
    have hC_closed : IsClosed C :=
      (by simpa only [Set.ofPred_forall] using isClosed_iInter fun i ↦
        isClosed_le continuous_const (continuous_apply i) :
          IsClosed {u : Fin k → ℝ | ∀ i, a n ≤ u i}).inter
        (isClosed_le (by fun_prop : Continuous fun u : Fin k → ℝ ↦ ∑ i, u i) continuous_const)
    refine (closure_minimal (s := W n) (t := C) (fun u hu ↦ ⟨fun i ↦ (hu.1 i).le, hu.2.le⟩)
      hC_closed).trans fun u hu ↦ ?_
    have ha_pos : 0 < a n := by dsimp [a]; positivity
    exact ⟨fun i ↦ ha_pos.trans_le (hu.1 i), lt_of_le_of_lt hu.2 (by linarith)⟩
  have hW_sub : ∀ n, W n ⊆ simplexRk k := fun n ↦
    subset_closure.trans ((hW_cl_sub n).trans (openSimplex_subset_simplexRk k))
  let fn : ℕ → (Fin k → ℝ) → ℝ := fun n ↦ (W n).indicator (extendSimplex F)
  have hfn_mem : ∀ n, MemLp (fn n) 2 volume := fun n ↦
    hF.indicator (hW_open n).measurableSet.nullMeasurableSet
  have ha_lim : Tendsto a atTop (𝓝 0) := tendsto_const_nhds.div_atTop
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hae_lim : ∀ᵐ u ∂volume,
      Tendsto (fun n ↦ (fn n u - extendSimplex F u) ^ 2) atTop (𝓝 0) := by
    have hnull : ∀ᵐ u ∂volume, u ∉ simplexRk k \ openSimplex k := ae_iff.mpr (by
      simpa only [not_not, Set.ofPred_mem_eq] using volume_simplexRk_sdiff_openSimplex_eq_zero k)
    filter_upwards [hnull] with u hu
    by_cases hU : u ∈ openSimplex k
    · have h1 : ∀ᶠ n : ℕ in atTop, ∀ i : Fin k, a n < u i := by
        rw [Filter.eventually_all]; exact fun i ↦ ha_lim.eventually (gt_mem_nhds (hU.1 i))
      have h2 : ∀ᶠ n : ℕ in atTop, ∑ i, u i < 1 - a n :=
        (by simpa using tendsto_const_nhds.sub ha_lim :
          Tendsto (fun n ↦ 1 - a n) atTop (𝓝 1)).eventually (lt_mem_nhds hU.2)
      exact tendsto_const_nhds.congr' ((h1.and h2).mono fun n ⟨hn1, hn2⟩ ↦ by
        simp [fn, Set.indicator_of_mem (show u ∈ W n from ⟨hn1, hn2⟩)])
    · have hnotR : u ∉ simplexRk k := fun hR ↦ hu ⟨hR, hU⟩
      exact tendsto_const_nhds.congr fun n ↦ by
        simp [fn, Set.indicator_of_notMem (fun hW ↦ hnotR (hW_sub n hW)),
          extendSimplex_of_notMem F hnotR]
  have hdom : Tendsto (fun n ↦ ∫ u, (fn n u - extendSimplex F u) ^ 2) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence (fun u ↦ (extendSimplex F u) ^ 2)
      (fun n ↦ (((hfn_mem n).sub hF).aestronglyMeasurable).pow 2) hF.integrable_sq
      (fun n ↦ Eventually.of_forall fun u ↦ by
        dsimp only [Pi.pow_apply, Pi.sub_apply]; rw [Real.norm_of_nonneg (sq_nonneg _)]
        by_cases hu : u ∈ W n <;> simp [fn, hu, sq_nonneg]) hae_lim
  obtain ⟨n, hn⟩ := (hdom.eventually (gt_mem_nhds (sq_pos_of_pos (half_pos hε)))).exists
  let f₀ : (Fin k → ℝ) → ℝ := fn n
  have hf₀_mem : MemLp f₀ 2 volume := hfn_mem n
  have hf₀_dist : (eLpNorm (f₀ - extendSimplex F) 2 volume).toReal < ε / 2 := by
    have hsq : (eLpNorm (f₀ - extendSimplex F) 2 volume).toReal ^ 2 =
        ∫ u, (f₀ u - extendSimplex F u) ^ 2 := by
      rw [← Lp.norm_toLp _ (hf₀_mem.sub hF), MemLp.norm_toLp_sq]
      simp_rw [Real.norm_eq_abs, sq_abs]; rfl
    exact lt_of_pow_lt_pow_left₀ 2 (half_pos hε).le (hsq.symm ▸ hn)
  have hKc : IsCompact (closure (W n)) := IsCompact.of_isClosed_subset (isCompact_simplexRk k)
    isClosed_closure ((hW_cl_sub n).trans (openSimplex_subset_simplexRk k))
  obtain ⟨δ, hδ, hδU⟩ := hKc.exists_cthickening_subset_open (isOpen_openSimplex k) (hW_cl_sub n)
  let φ : ℕ → ContDiffBump (0 : Fin k → ℝ) := ContDiffBump.shrinking hδ
  have hconv : Tendsto (fun j ↦ (eLpNorm ((φ j).normed volume ⋆[lsmul ℝ ℝ, volume] f₀ - f₀)
      2 volume).toReal) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
        (TauCeti.tendsto_eLpNorm_normed_convolution_sub (E := Fin k → ℝ) (F := ℝ)
          (mu := volume) (by norm_num) (ContDiffBump.tendsto_rOut_shrinking hδ) hf₀_mem)
  obtain ⟨j, hj⟩ := (hconv.eventually (gt_mem_nhds (half_pos hε))).exists
  let G : (Fin k → ℝ) → ℝ := (φ j).normed volume ⋆[lsmul ℝ ℝ, volume] f₀
  have hG_cd : ContDiff ℝ (⊤ : ℕ∞) G := (φ j).hasCompactSupport_normed.contDiff_convolution_left
    (lsmul ℝ ℝ) ((φ j).contDiff_normed (n := (⊤ : ℕ∞))) (hf₀_mem.locallyIntegrable one_le_two)
  have hts_f₀ : tsupport f₀ ⊆ closure (W n) := closure_minimal (fun u hu ↦ by
    by_contra hnot; exact hu (Set.indicator_of_notMem (fun hW ↦ hnot (subset_closure hW)) _))
    isClosed_closure
  have hts_int : tsupport G ⊆ interior (simplexRk k) := by
    refine ((ContDiffBump.tsupport_normed_convolution_subset (φ j)).trans ?_).trans
      (openSimplex_subset_interior_simplexRk k)
    rintro x ⟨y, hy, z, hz, rfl⟩
    refine hδU (mem_cthickening_of_dist_le (y + z) z δ (closure (W n)) (hts_f₀ hz) ?_)
    rw [mem_closedBall, dist_zero_right] at hy; rw [dist_eq_norm, add_sub_cancel_right]
    exact hy.trans (by rw [ContDiffBump.rOut_shrinking]; exact div_le_self hδ.le (by simp))
  have hG_out : ∀ u, u ∉ simplexRk k → G u = 0 := fun u hu ↦ by
    by_contra hnz; exact hu (hts_int.trans interior_subset (subset_closure hnz))
  have hG_ext : extendSimplex G = G := by
    ext u; by_cases hu : u ∈ simplexRk k
    · exact extendSimplex_of_mem G hu
    · rw [extendSimplex_of_notMem G hu, hG_out u hu]
  have hG_mem : MemLp G 2 volume := hG_ext ▸ memLp_extendSimplex_of_continuous hG_cd.continuous
  have htri : (eLpNorm (extendSimplex G - extendSimplex F) 2 volume).toReal ≤
      (eLpNorm (G - f₀) 2 volume).toReal + (eLpNorm (f₀ - extendSimplex F) 2 volume).toReal := by
    rw [hG_ext, show G - extendSimplex F = (G - f₀) + (f₀ - extendSimplex F) by
      ext x; simp only [Pi.sub_apply, Pi.add_apply]; ring]
    exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨(hG_mem.sub hf₀_mem).eLpNorm_ne_top,
      (hf₀_mem.sub hF).eLpNorm_ne_top⟩) (eLpNorm_add_le one_le_two)).trans_eq
      (ENNReal.toReal_add (hG_mem.sub hf₀_mem).eLpNorm_ne_top (hf₀_mem.sub hF).eLpNorm_ne_top)
  exact ⟨G, hG_cd, IsCompact.of_isClosed_subset (isCompact_simplexRk k) (isClosed_tsupport G)
    (hts_int.trans interior_subset), hts_int, hG_out, htri.trans_lt (by linarith)⟩

/-- **Lemma 4.3** (`lem:smoothing`, simultaneous $I_k$ and $\mathcal{E}_{k,\eta}$ approximation):
any $F$ with $\widetilde{F} \in L^2(\mathbb{R}^k)$ can be approximated within $\delta > 0$ in both
$I_k$ and $\mathcal{E}_{k,\eta}$ by a function $G \in C_c^\infty(\mathcal{R}_k^\circ)$. -/
theorem exists_contDiff_interior_sonoApprox (k : ℕ) (θ η : ℝ)
    (_hθ₀ : 0 < θ) (hθ₂ : θ < 2) (hη₀ : 0 < η) (hη₁ : η < θ / 2)
    (F : (Fin k → ℝ) → ℝ) (hF : MemLp (extendSimplex F) 2 volume) {δ : ℝ} (hδ : 0 < δ) :
    ∃ G : (Fin k → ℝ) → ℝ, ContDiff ℝ (⊤ : ℕ∞) G ∧ HasCompactSupport G ∧
        tsupport G ⊆ interior (simplexRk k) ∧ (∀ u, u ∉ simplexRk k → G u = 0) ∧
        |sonoIntegralI k G - sonoIntegralI k F| < δ ∧
        |sonoFunctionalE k θ η G - sonoFunctionalE k θ η F| < δ := by
  choose G hG_cd hG_cs hG_int hG_out hG_dist using
    fun n : ℕ ↦ exists_contDiff_tsupport_subset_interior_eLpNorm_sub_lt k F hF
      (by positivity : 0 < (1 : ℝ) / ((n : ℝ) + 1))
  have hG_mem : ∀ n, MemLp (extendSimplex (G n)) 2 volume := fun n ↦
    memLp_extendSimplex_of_continuous (hG_cd n).continuous
  have hht : Tendsto (fun n ↦ eLpNorm (extendSimplex (G n) - extendSimplex F) 2 volume)
      atTop (𝓝 0) := by
    have htoReal : Tendsto (fun n ↦
        (eLpNorm (extendSimplex (G n) - extendSimplex F) 2 volume).toReal) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun n ↦ (hG_dist n).le)
        (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    have hofReal : Tendsto (fun n ↦ ENNReal.ofReal
        (eLpNorm (extendSimplex (G n) - extendSimplex F) 2 volume).toReal) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp htoReal
    exact hofReal.congr fun n ↦ ENNReal.ofReal_toReal ((hG_mem n).sub hF).eLpNorm_ne_top
  obtain ⟨n, hnI, hnE⟩ := ((tendsto_sonoIntegralI_of_tendsto_eLpNorm hF hG_mem hht).eventually
    (Metric.ball_mem_nhds _ hδ) |>.and
    ((tendsto_sonoFunctionalE_of_tendsto_eLpNorm hη₀ hη₁ hθ₂ hF hG_mem hht).eventually
      (Metric.ball_mem_nhds _ hδ))).exists
  exact ⟨G n, hG_cd n, hG_cs n, hG_int n, hG_out n,
    by simpa [Real.dist_eq] using hnI, by simpa [Real.dist_eq] using hnE⟩

private theorem sonoFunctional_sub_linear_lt {a b a₀ b₀ c M δ : ℝ} (hM : 0 < M)
    (hδ : δ = M / (2 * (|c| + 1))) (ha : |a - a₀| < δ) (hb : |b - b₀| < δ) :
    |(a - c * b) - (a₀ - c * b₀)| < M := by
  have h1 : |(a - c * b) - (a₀ - c * b₀)| ≤ |a - a₀| + |c| * |b - b₀| := by
    rw [show (a - c * b) - (a₀ - c * b₀) = (a - a₀) - c * (b - b₀) by ring]
    simpa only [abs_mul] using abs_sub (a - a₀) (c * (b - b₀))
  have h2 : |a - a₀| + |c| * |b - b₀| < δ + |c| * δ :=
    add_lt_add_of_lt_of_le ha (mul_le_mul_of_nonneg_left hb.le (abs_nonneg c))
  have h3 : δ + |c| * δ = M / 2 := by rw [hδ]; field_simp; ring
  linarith [half_lt_self hM]

/-- **Lemma 4.3** (`lem:smoothing`, strict Sono positivity replacement): if
$\mathcal{E}_{k,\eta}(F) - \frac{\rho\theta}{2} I_k(F) > 0$ for $F \in L^2(\mathcal{R}_k)$, then
the same strict inequality holds for some $G \in C_c^\infty(\mathcal{R}_k^\circ)$. -/
theorem exists_contDiff_interior_sonoPositivity {k : ℕ} {θ η ρ : ℝ}
    (hθ₀ : 0 < θ) (hθ₂ : θ < 2) (hη₀ : 0 < η) (hη₁ : η < θ / 2)
    {F : (Fin k → ℝ) → ℝ} (hF : MemLp (extendSimplex F) 2 volume)
    (hpos : 0 < sonoFunctionalE k θ η F - (ρ * θ / 2) * sonoIntegralI k F) :
    ∃ G : (Fin k → ℝ) → ℝ, ContDiff ℝ (⊤ : ℕ∞) G ∧ HasCompactSupport G ∧
        tsupport G ⊆ interior (simplexRk k) ∧ (∀ u, u ∉ simplexRk k → G u = 0) ∧
        0 < sonoFunctionalE k θ η G - (ρ * θ / 2) * sonoIntegralI k G := by
  let c : ℝ := ρ * θ / 2; let M : ℝ := sonoFunctionalE k θ η F - c * sonoIntegralI k F
  obtain ⟨G, hG_cd, hG_cs, hG_int, hG_out, hI, hE⟩ := exists_contDiff_interior_sonoApprox
    k θ η hθ₀ hθ₂ hη₀ hη₁ F hF (by positivity : 0 < M / (2 * (|c| + 1)))
  have hdiff := sonoFunctional_sub_linear_lt (show 0 < M from hpos) rfl hE hI
  exact ⟨G, hG_cd, hG_cs, hG_int, hG_out,
    by dsimp [c, M] at hdiff ⊢; linarith [(abs_lt.mp hdiff).1]⟩

/-- Ratio-preserving smooth replacement corollary of Lemma 4.3: if $I_k(F) > 0$ and
$\frac{\mathcal{E}_{k,\eta}(F)}{(\theta / 2) I_k(F)} > \rho$, then the same holds for some
$G \in C_c^\infty(\mathcal{R}_k^\circ)$ with $I_k(G) > 0$. -/
theorem exists_contDiff_interior_sonoRatio_gt {k : ℕ} {θ η ρ : ℝ}
    (hθ₀ : 0 < θ) (hθ₂ : θ < 2) (hη₀ : 0 < η) (hη₁ : η < θ / 2)
    {F : (Fin k → ℝ) → ℝ} (hF : MemLp (extendSimplex F) 2 volume)
    (hI_pos : 0 < sonoIntegralI k F)
    (hratio : ρ < sonoFunctionalE k θ η F / ((θ / 2) * sonoIntegralI k F)) :
    ∃ G : (Fin k → ℝ) → ℝ, ContDiff ℝ (⊤ : ℕ∞) G ∧ HasCompactSupport G ∧
        tsupport G ⊆ interior (simplexRk k) ∧ (∀ u, u ∉ simplexRk k → G u = 0) ∧
        0 < sonoIntegralI k G ∧ ρ < sonoFunctionalE k θ η G / ((θ / 2) * sonoIntegralI k G) ∧
        0 < sonoFunctionalE k θ η G - (ρ * θ / 2) * sonoIntegralI k G := by
  let c : ℝ := ρ * θ / 2; let M : ℝ := sonoFunctionalE k θ η F - c * sonoIntegralI k F
  have hM : 0 < M := by
    have hlt := (lt_div_iff₀ (mul_pos (half_pos hθ₀) hI_pos)).mp hratio; dsimp [M, c]; linarith
  obtain ⟨G, hG_cd, hG_cs, hG_int, hG_out, hI, hE⟩ := exists_contDiff_interior_sonoApprox k θ η
    hθ₀ hθ₂ hη₀ hη₁ F hF (lt_min (half_pos hI_pos) (by positivity) :
      0 < min (sonoIntegralI k F / 2) (M / (2 * (|c| + 1))))
  have hIG_pos : 0 < sonoIntegralI k G := by
    linarith [(abs_lt.mp (hI.trans_le (min_le_left _ _))).1]
  have hdiff := sonoFunctional_sub_linear_lt hM rfl
    (hE.trans_le (min_le_right _ _)) (hI.trans_le (min_le_right _ _))
  have hposG : 0 < sonoFunctionalE k θ η G - (ρ * θ / 2) * sonoIntegralI k G := by
    dsimp [c, M] at hdiff ⊢; linarith [(abs_lt.mp hdiff).1]
  exact ⟨G, hG_cd, hG_cs, hG_int, hG_out, hIG_pos,
    (lt_div_iff₀ (mul_pos (half_pos hθ₀) hIG_pos)).mpr (by linarith), hposG⟩

end Papers.arxiv_2609_35548
