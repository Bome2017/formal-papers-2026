module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khanh Chau Le, Thi My Kieu Tran, "A phase
   field model of coupled crack and dislocations: emission, blunting, and the necessity of
   dissipative toughening", arXiv:2608.04781 (v1), https://arxiv.org/abs/2608.04781v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_04781.CharacteristicSlice

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Prod

/-!
# 2D Characteristic Reduction, Size Effect, and Free-Surface Sources

Formalization of Sections 3.3–3.4 and the two-dimensional characteristic coordinate reduction of
Appendix A from `arXiv:2608.04781v1` (`PCD_F.tex`) under standard Lean axioms, deriving:
- Fubini chord decomposition along slip characteristics and 2D-to-1D tube concentration;
- the constrained-shear threshold $\gamma_{\mathrm{en}} = \frac{2k}{b\rho_s h}$ and small-grain
  $d^{-1}$ Hall–Petch yield scaling $\tau_y(d) = \frac{2 q_c}{d}$;
- free-surface transit slip, grazing-characteristic degeneracy at a convex free arc, and
  passivated threshold restoration.

## Source correspondence (`PCD_F.tex`)

- `\label{app:duality}`, `\eqref{eq:1dcrit}`: `slipFrame`, `slipCoordMap`, `slipCoordEquiv`,
  `slipCoordEquiv_measurePreserving`, `chordSlice`, `setIntegral_eq_integral_chordSlice`,
  `firstVariation2D_of_chordSlice`, `chordCriterion1D_of_tubeConcentration`.
- `\label{sec:crit-shear}`, `\eqref{eq:gammaen}`, `\eqref{eq:hallpetch}`:
  `constrainedShearThreshold`, `constrainedShear_criterion_iff`, `constrainedShear_c1_iff`,
  `hallPetchYieldStress`, `hallPetch_criterion_iff`, `hallPetchYieldStress_strictAntiOn`,
  `hallPetchYieldStress_inv_scaling`.
- `\label{sec:crit-surface}`: `transitSlip_work`, `grazing_convexArc_chords_exist`,
  `grazing_shortChord_balance_fails`, `grazing_passivated_restoration`, `unitDisk_grazing_witness`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Set
open scoped InnerProductSpace Interval

namespace Papers.arxiv_2608_04781

/-! ### 1. 2D-to-1D Characteristic Coordinate Reduction -/

section CharacteristicReduction

/-- Linear isometry equivalence rotating standard coordinates $(s, t)$ to the orthonormal slip
frame $s\,\mathbf{s}(\varphi) + t\,\mathbf{m}(\varphi)$. -/
noncomputable def slipFrame (φ : ℝ) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun v := v 0 • slipDir φ + v 1 • slipNormal φ
  invFun x := WithLp.toLp 2 ![⟪slipDir φ, x⟫_ℝ, ⟪slipNormal φ, x⟫_ℝ]
  map_add' u v := by
    change (u.ofLp 0 + v.ofLp 0) • slipDir φ + (u.ofLp 1 + v.ofLp 1) • slipNormal φ = _
    rw [add_smul, add_smul]
    abel
  map_smul' c v := by
    change (c * v.ofLp 0) • slipDir φ + (c * v.ofLp 1) • slipNormal φ = _
    simp only [RingHom.id_apply, smul_add, smul_smul]
  left_inv v := by
    ext i; fin_cases i
    · change ⟪slipDir φ, v 0 • slipDir φ + v 1 • slipNormal φ⟫_ℝ = v 0
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
        inner_slipDir_self, inner_slipDir_slipNormal]; ring
    · change ⟪slipNormal φ, v 0 • slipDir φ + v 1 • slipNormal φ⟫_ℝ = v 1
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_comm (slipDir φ) (slipNormal φ), inner_slipDir_slipNormal,
        inner_slipNormal_self]; ring
  right_inv x := by
    ext i; fin_cases i
    · change (⟪slipDir φ, x⟫_ℝ • slipDir φ + ⟪slipNormal φ, x⟫_ℝ • slipNormal φ) 0 = x 0
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, Fin.sum_univ_two,
        slipDir_zero, slipDir_one, slipNormal_zero, slipNormal_one, RCLike.inner_apply,
        conj_trivial]
      linear_combination x 0 * Real.cos_sq_add_sin_sq φ
    · change (⟪slipDir φ, x⟫_ℝ • slipDir φ + ⟪slipNormal φ, x⟫_ℝ • slipNormal φ) 1 = x 1
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, Fin.sum_univ_two,
        slipDir_zero, slipDir_one, slipNormal_zero, slipNormal_one, RCLike.inner_apply,
        conj_trivial]
      linear_combination x 1 * Real.cos_sq_add_sin_sq φ
  norm_map' v := by
    change ‖v 0 • slipDir φ + v 1 • slipNormal φ‖ = ‖v‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_add_sq_real, norm_smul, norm_smul,
      Real.norm_eq_abs, Real.norm_eq_abs, real_inner_smul_left, real_inner_smul_right,
      inner_slipDir_slipNormal, mul_zero, mul_zero, mul_zero, add_zero]
    have hs1 : ‖slipDir φ‖ = 1 := by rw [norm_eq_sqrt_real_inner, inner_slipDir_self, Real.sqrt_one]
    have hm1 : ‖slipNormal φ‖ = 1 := by
      rw [norm_eq_sqrt_real_inner, inner_slipNormal_self, Real.sqrt_one]
    rw [hs1, hm1, mul_one, mul_one, sq_abs, sq_abs, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs]

@[simp, grind =]
lemma slipFrame_apply (φ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    slipFrame φ v = v 0 • slipDir φ + v 1 • slipNormal φ := by
  simp [slipFrame]

/-- Characteristic coordinate map $(s, t) \mapsto s\,\mathbf{s}(\varphi) +
t\,\mathbf{m}(\varphi)$. -/
noncomputable def slipCoordMap (φ : ℝ) (st : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  st.1 • slipDir φ + st.2 • slipNormal φ

lemma slipCoordMap_def (φ : ℝ) (st : ℝ × ℝ) :
    slipCoordMap φ st = st.1 • slipDir φ + st.2 • slipNormal φ := by rw [slipCoordMap]

lemma slipCoordMap_inner_slipDir (φ s t : ℝ) : ⟪slipDir φ, slipCoordMap φ (s, t)⟫_ℝ = s := by
  rw [slipCoordMap_def, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    inner_slipDir_self, inner_slipDir_slipNormal]; ring

lemma slipCoordMap_inner_slipNormal (φ s t : ℝ) :
    ⟪slipNormal φ, slipCoordMap φ (s, t)⟫_ℝ = t := by
  rw [slipCoordMap_def, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_comm (slipDir φ) (slipNormal φ), inner_slipDir_slipNormal,
    inner_slipNormal_self]; ring

/-- Measurable equivalence $(s, t) \in \mathbb{R}^2 \simeq^m \mathbb{R}^2$ implementing the
characteristic slip coordinates. -/
noncomputable def slipCoordEquiv (φ : ℝ) : (ℝ × ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
  ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow).symm.trans
    (slipFrame φ).toMeasurableEquiv

@[simp, grind =]
theorem slipCoordEquiv_apply (φ : ℝ) (st : ℝ × ℝ) :
    slipCoordEquiv φ st = slipCoordMap φ st := by
  rw [slipCoordEquiv, MeasurableEquiv.trans_apply, LinearIsometryEquiv.coe_toMeasurableEquiv,
    slipFrame_apply, slipCoordMap_def]; rfl

/-- The coordinate map $(s, t) \mapsto s\,\mathbf{s}(\varphi) + t\,\mathbf{m}(\varphi)$ preserves
two-dimensional Lebesgue measure ($da = ds\,dt$). -/
theorem slipCoordEquiv_measurePreserving (φ : ℝ) :
    MeasurePreserving (slipCoordEquiv φ) volume volume :=
  (slipFrame φ).measurePreserving.comp
    ((volume_preserving_finTwoArrow ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin 2))).symm

/-- Characteristic chord slice $\{s \in \mathbb{R} \mid s\,\mathbf{s}(\varphi) +
t\,\mathbf{m}(\varphi) \in \Omega\}$. -/
def chordSlice (Ω : Set (EuclideanSpace ℝ (Fin 2))) (φ t : ℝ) : Set ℝ :=
  {s | slipCoordMap φ (s, t) ∈ Ω}

@[simp, grind =]
lemma mem_chordSlice_iff {Ω : Set (EuclideanSpace ℝ (Fin 2))} {φ t s : ℝ} :
    s ∈ chordSlice Ω φ t ↔ slipCoordMap φ (s, t) ∈ Ω := by rfl

private lemma continuous_slipCoordMap_fst (φ t : ℝ) :
    Continuous fun s : ℝ ↦ slipCoordMap φ (s, t) := by
  rw [show (fun s : ℝ ↦ slipCoordMap φ (s, t)) = fun s ↦ s • slipDir φ + t • slipNormal φ from
    funext fun s ↦ slipCoordMap_def φ (s, t)]
  fun_prop

private lemma integral_chordSlice_aux (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (hΩ : MeasurableSet Ω) (f : EuclideanSpace ℝ (Fin 2) → ℝ) (φ t : ℝ) :
    ∫ s : ℝ, Ω.indicator f (slipCoordMap φ (s, t)) =
      ∫ s in chordSlice Ω φ t, f (slipCoordMap φ (s, t)) := by
  have hslice_meas : MeasurableSet (chordSlice Ω φ t) :=
    hΩ.preimage (continuous_slipCoordMap_fst φ t).measurable
  rw [← integral_indicator hslice_meas]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_); dsimp only
  by_cases hs : s ∈ chordSlice Ω φ t
  · rw [indicator_of_mem hs, indicator_of_mem (mem_chordSlice_iff.mp hs)]
  · rw [indicator_of_notMem hs, indicator_of_notMem (mt mem_chordSlice_iff.mpr hs)]

private lemma integrable_chordSlice_of_integrableOn {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : MeasurableSet Ω) {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : IntegrableOn f Ω volume) (φ : ℝ) :
    Integrable (fun t : ℝ ↦ ∫ s in chordSlice Ω φ t, f (slipCoordMap φ (s, t))) volume := by
  have heq : Integrable (fun st : ℝ × ℝ ↦ (Ω.indicator f) (slipCoordEquiv φ st))
      (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact ((slipCoordEquiv_measurePreserving φ).integrable_comp_emb
      (slipCoordEquiv φ).measurableEmbedding).mpr ((integrable_indicator_iff hΩ).mpr hf)
  refine heq.integral_prod_right.congr (Filter.Eventually.of_forall fun t ↦ ?_)
  simp_rw [slipCoordEquiv_apply]; exact integral_chordSlice_aux Ω hΩ f φ t

/-- Fubini chord decomposition: $\int_\Omega f(x)\,da = \int_{\mathbb{R}}
\big(\int_{\mathrm{chord}(t)} f(s\,\mathbf{s}(\varphi) + t\,\mathbf{m}(\varphi))\,ds\big)\,dt$. -/
theorem setIntegral_eq_integral_chordSlice {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : MeasurableSet Ω) {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : IntegrableOn f Ω volume) (φ : ℝ) :
    ∫ x in Ω, f x =
      ∫ t : ℝ, ∫ s in chordSlice Ω φ t, f (slipCoordMap φ (s, t)) := by
  rw [← integral_indicator hΩ,
    ← (slipCoordEquiv_measurePreserving φ).integral_comp' (Ω.indicator f)]
  have hf_int : Integrable (fun st : ℝ × ℝ ↦ Ω.indicator f (slipCoordEquiv φ st))
      (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact ((slipCoordEquiv_measurePreserving φ).integrable_comp_emb
      (slipCoordEquiv φ).measurableEmbedding).mpr ((integrable_indicator_iff hΩ).mpr hf)
  rw [Measure.volume_eq_prod, integral_prod_symm _ hf_int]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  simp_rw [slipCoordEquiv_apply]; exact integral_chordSlice_aux Ω hΩ f φ t

/-- Directional derivative along the characteristic: differentiating $s \mapsto \beta(s\,\mathbf{s}
+ t\,\mathbf{m})$ yields $\partial_s \beta$. -/
theorem deriv_comp_slipCoordMap {β : EuclideanSpace ℝ (Fin 2) → ℝ} {φ s t : ℝ}
    (hβ : DifferentiableAt ℝ β (slipCoordMap φ (s, t))) :
    deriv (fun s' ↦ β (slipCoordMap φ (s', t))) s =
      slipDirDeriv φ β (slipCoordMap φ (s, t)) := by
  have hline : HasDerivAt (fun s' : ℝ ↦ slipCoordMap φ (s', t)) (slipDir φ) s := by
    rw [show (fun s' : ℝ ↦ slipCoordMap φ (s', t)) =
        fun s' : ℝ ↦ s' • slipDir φ + t • slipNormal φ from
      funext fun s' ↦ slipCoordMap_def φ (s', t)]
    convert ((hasDerivAt_id s).smul_const (slipDir φ)).add_const (t • slipNormal φ) using 1
    · rfl
    · exact (one_smul ℝ (slipDir φ)).symm
  change deriv (β ∘ fun s' ↦ slipCoordMap φ (s', t)) s = _
  rw [(hβ.hasFDerivAt.comp_hasDerivAt s hline).deriv, slipDirDeriv_def]

/-- **2D sufficiency from 1D chord stability** (`\eqref{eq:1dcrit}`): if almost every characteristic
chord slice satisfies the 1D inequality, the 2D first-variation criterion holds on $\Omega$. -/
theorem firstVariation2D_of_chordSlice {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : MeasurableSet Ω) {τ δβ : EuclideanSpace ℝ (Fin 2) → ℝ} {φ qc : ℝ}
    (hτβ : IntegrableOn (fun x ↦ τ x * δβ x) Ω volume)
    (hbv : IntegrableOn (fun x ↦ |slipDirDeriv φ δβ x|) Ω volume)
    (hslice : ∀ᵐ t : ℝ ∂volume,
      |∫ s in chordSlice Ω φ t, τ (slipCoordMap φ (s, t)) * δβ (slipCoordMap φ (s, t))| ≤
        qc * ∫ s in chordSlice Ω φ t, |slipDirDeriv φ δβ (slipCoordMap φ (s, t))|) :
    |∫ x in Ω, τ x * δβ x| ≤ qc * ∫ x in Ω, |slipDirDeriv φ δβ x| := by
  rw [setIntegral_eq_integral_chordSlice hΩ hτβ φ, setIntegral_eq_integral_chordSlice hΩ hbv φ]
  have hint_w := integrable_chordSlice_of_integrableOn hΩ hτβ φ
  have hint_bv := integrable_chordSlice_of_integrableOn hΩ hbv φ
  calc |∫ t : ℝ, ∫ s in chordSlice Ω φ t, τ (slipCoordMap φ (s, t)) * δβ (slipCoordMap φ (s, t))|
      ≤ ∫ t : ℝ,
          |∫ s in chordSlice Ω φ t, τ (slipCoordMap φ (s, t)) * δβ (slipCoordMap φ (s, t))| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ t : ℝ, qc * ∫ s in chordSlice Ω φ t, |slipDirDeriv φ δβ (slipCoordMap φ (s, t))| :=
        integral_mono_ae hint_w.abs (hint_bv.const_mul qc) hslice
    _ = qc * ∫ t : ℝ, ∫ s in chordSlice Ω φ t, |slipDirDeriv φ δβ (slipCoordMap φ (s, t))| :=
        integral_const_mul _ _

private lemma setIntegral_strip_eq {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : MeasurableSet Ω)
    {φ t₀ δ₀ δ L : ℝ} (hδ : 0 < δ) (hδ4 : δ ≤ δ₀ / 4) (hL : 0 < L)
    (hstrip : ∀ t ∈ Ioo (t₀ - δ₀) (t₀ + δ₀), chordSlice Ω φ t = Icc 0 L)
    {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg_cont : ContinuousOn g (slipCoordMap φ '' (Icc 0 L ×ˢ Icc (t₀ - δ) (t₀ + δ))))
    (hg_supp : ∀ x, ⟪slipNormal φ, x⟫_ℝ ∉ Ioo (t₀ - δ) (t₀ + δ) → g x = 0) :
    IntegrableOn g Ω volume ∧
      ∫ x in Ω, g x = ∫ t in (t₀ - δ)..(t₀ + δ), ∫ s in (0 : ℝ)..L, g (slipCoordMap φ (s, t)) := by
  have hmap : Continuous (slipCoordMap φ) := by
    rw [show slipCoordMap φ = fun st ↦ st.1 • slipDir φ + st.2 • slipNormal φ from
      funext (slipCoordMap_def φ)]; fun_prop
  have hcompact : IsCompact (slipCoordMap φ '' (Icc 0 L ×ˢ Icc (t₀ - δ) (t₀ + δ))) :=
    (isCompact_Icc.prod isCompact_Icc).image hmap
  have hint_Ω : IntegrableOn g Ω volume := by
    rw [← integrable_indicator_iff hΩ]
    refine ((integrable_indicator_iff hcompact.measurableSet).mpr
      (hg_cont.integrableOn_compact (μ := volume) hcompact)).congr
      (Filter.Eventually.of_forall fun x ↦ ?_)
    by_cases hxΩ : x ∈ Ω
    · by_cases hbox : x ∈ slipCoordMap φ '' (Icc 0 L ×ˢ Icc (t₀ - δ) (t₀ + δ))
      · rw [indicator_of_mem hxΩ, indicator_of_mem hbox]
      · rw [indicator_of_mem hxΩ, indicator_of_notMem hbox]
        have hx_coord : slipCoordMap φ (⟪slipDir φ, x⟫_ℝ, ⟪slipNormal φ, x⟫_ℝ) = x :=
          (slipFrame φ).right_inv x
        have hnot : ⟪slipNormal φ, x⟫_ℝ ∉ Ioo (t₀ - δ) (t₀ + δ) := fun hm ↦ by
          have hm0 : ⟪slipNormal φ, x⟫_ℝ ∈ Ioo (t₀ - δ₀) (t₀ + δ₀) :=
            ⟨by linarith [hm.1], by linarith [hm.2]⟩
          have hs : ⟪slipDir φ, x⟫_ℝ ∈ Icc 0 L := by
            rw [← hstrip _ hm0, mem_chordSlice_iff, hx_coord]; exact hxΩ
          exact hbox ⟨(_, _), ⟨hs, Ioo_subset_Icc_self hm⟩, hx_coord⟩
        exact (hg_supp x hnot).symm
    · by_cases hbox : x ∈ slipCoordMap φ '' (Icc 0 L ×ˢ Icc (t₀ - δ) (t₀ + δ))
      · rcases hbox with ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩
        exact False.elim (hxΩ (by
          rw [← mem_chordSlice_iff, hstrip t ⟨by linarith [ht.1], by linarith [ht.2]⟩]; exact hs))
      · rw [indicator_of_notMem hxΩ, indicator_of_notMem hbox]
  refine ⟨hint_Ω, ?_⟩
  rw [setIntegral_eq_integral_chordSlice hΩ hint_Ω φ]
  have hsplit : ∫ t : ℝ, ∫ s in chordSlice Ω φ t, g (slipCoordMap φ (s, t)) =
      ∫ t in Ioo (t₀ - δ) (t₀ + δ), ∫ s in chordSlice Ω φ t, g (slipCoordMap φ (s, t)) := by
    rw [← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    by_cases ht : t ∈ Ioo (t₀ - δ) (t₀ + δ)
    · rw [indicator_of_mem ht]
    · rw [indicator_of_notMem ht]
      exact setIntegral_eq_zero_of_forall_eq_zero fun s _ ↦
        hg_supp _ (by rwa [slipCoordMap_inner_slipNormal])
  rw [hsplit, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith : t₀ - δ ≤ t₀ + δ)]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards with t ht; rw [uIoc_of_le (by linarith)] at ht
  rw [hstrip t ⟨by linarith [ht.1], by linarith [ht.2]⟩,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hL.le]

/-- **Tube concentration along a characteristic strip**: if the 2D
criterion holds for all $C^1$ trials supported transversely within $t \in (t_0 - \delta_0,
t_0 + \delta_0)$ (vanishing on prescribed pinned ends), then the 1D inequality (`\eqref{eq:1dcrit}`)
holds on the central chord $t = t_0$. -/
theorem chordCriterion1D_of_tubeConcentration {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : MeasurableSet Ω) {τ : EuclideanSpace ℝ (Fin 2) → ℝ} {φ t₀ δ₀ L qc : ℝ}
    (hδ₀ : 0 < δ₀) (hL : 0 < L)
    (hstrip : ∀ t ∈ Ioo (t₀ - δ₀) (t₀ + δ₀), chordSlice Ω φ t = Icc 0 L)
    (hτ : ContinuousOn τ (slipCoordMap φ '' (Icc 0 L ×ˢ Icc (t₀ - δ₀ / 2) (t₀ + δ₀ / 2))))
    (pin0 pinL : Bool)
    (h2d : ∀ δβ : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiff ℝ 1 δβ →
      (∀ x, ⟪slipNormal φ, x⟫_ℝ ∉ Ioo (t₀ - δ₀) (t₀ + δ₀) → δβ x = 0) →
      (pin0 = true → ∀ t ∈ Ioo (t₀ - δ₀) (t₀ + δ₀), δβ (slipCoordMap φ (0, t)) = 0) →
      (pinL = true → ∀ t ∈ Ioo (t₀ - δ₀) (t₀ + δ₀), δβ (slipCoordMap φ (L, t)) = 0) →
      |∫ x in Ω, τ x * δβ x| ≤ qc * ∫ x in Ω, |slipDirDeriv φ δβ x|) :
    ∀ v : ℝ → ℝ, ContDiff ℝ 1 v → (pin0 = true → v 0 = 0) → (pinL = true → v L = 0) →
      |∫ s in (0 : ℝ)..L, τ (slipCoordMap φ (s, t₀)) * v s| ≤
        qc * ∫ s in (0 : ℝ)..L, |deriv v s| := by
  intro v hv hv0 hvL; by_contra hlt; push Not at hlt
  set gap : ℝ := |∫ s in (0 : ℝ)..L, τ (slipCoordMap φ (s, t₀)) * v s| -
    qc * ∫ s in (0 : ℝ)..L, |deriv v s|
  have hgap : 0 < gap := sub_pos.mpr hlt
  have hmap : Continuous (slipCoordMap φ) := by
    rw [show slipCoordMap φ = fun st ↦ st.1 • slipDir φ + st.2 • slipNormal φ from
      funext (slipCoordMap_def φ)]; fun_prop
  have hτ_cp : ContinuousOn (fun st ↦ τ (slipCoordMap φ st))
      (Icc 0 L ×ˢ Icc (t₀ - δ₀ / 2) (t₀ + δ₀ / 2)) :=
    hτ.comp hmap.continuousOn (mapsTo_image _ _)
  have hτ_uc := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hτ_cp
  obtain ⟨M₀, hM₀⟩ := hv.contDiffOn.absolutelyContinuousOnInterval.exists_bound
  set M : ℝ := max M₀ 1
  have hvM : ∀ s ∈ Icc 0 L, |v s| ≤ M := fun s hs ↦
    (hM₀ s (by rwa [uIcc_of_le hL.le])).trans (le_max_left _ _)
  set eps : ℝ := gap / (2 * M * L)
  rw [Metric.uniformContinuousOn_iff] at hτ_uc
  obtain ⟨d, hdpos, hdu⟩ := hτ_uc eps (by positivity)
  set δ : ℝ := min (δ₀ / 4) (d / 4); have hδ : 0 < δ := by positivity
  have hδ4 : δ ≤ δ₀ / 4 := min_le_left _ _
  let η : ℝ → ℝ := fun t ↦ (1 / (2 * δ)) * c1Bump ((t - (t₀ - δ)) / (2 * δ))
  let δβ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ v ⟪slipDir φ, x⟫_ℝ * η ⟪slipNormal φ, x⟫_ℝ
  have hη_c1 : ContDiff ℝ 1 η :=
    contDiff_const.mul (contDiff_one_c1Bump.comp ((contDiff_id.sub contDiff_const).div_const _))
  have hη_nn : ∀ t, 0 ≤ η t := fun t ↦ mul_nonneg (by positivity) (c1Bump_nonneg _)
  have hη_supp : ∀ t, t ∉ Ioo (t₀ - δ) (t₀ + δ) → η t = 0 := fun t ht ↦ by
    have hnot : (t - (t₀ - δ)) / (2 * δ) ∉ Ioo 0 1 := fun h ↦ by
      apply ht; rw [mem_Ioo, lt_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)] at h
      exact ⟨by linarith, by linarith⟩
    dsimp only [η]; rw [c1Bump_eq_zero_of_not_mem_Ioo hnot, mul_zero]
  have hη_int : ∫ t in (t₀ - δ)..(t₀ + δ), η t = 1 := by
    rw [show (fun t ↦ η t) = fun t ↦ (2 * δ)⁻¹ • c1Bump (t / (2 * δ) - (t₀ - δ) / (2 * δ)) from
      funext fun t ↦ by dsimp only [η]; rw [smul_eq_mul, one_div, sub_div] ]
    rw [intervalIntegral.integral_smul,
      intervalIntegral.inv_smul_integral_comp_div_sub c1Bump (2 * δ) ((t₀ - δ) / (2 * δ)),
      show (t₀ - δ) / (2 * δ) - (t₀ - δ) / (2 * δ) = 0 by ring,
      show (t₀ + δ) / (2 * δ) - (t₀ - δ) / (2 * δ) = 1 by field_simp; ring,
      integral_c1Bump_unit]
  have hδβ_c1 : ContDiff ℝ 1 δβ :=
    (hv.comp (innerSL ℝ (slipDir φ)).contDiff).mul
      (hη_c1.comp (innerSL ℝ (slipNormal φ)).contDiff)
  have h2d_bound := h2d δβ hδβ_c1
    (fun x hx ↦ by
      dsimp only [δβ]; rw [hη_supp _ (fun h ↦ hx ⟨by linarith [h.1], by linarith [h.2]⟩), mul_zero])
    (fun hp t _ ↦ by dsimp only [δβ]; rw [slipCoordMap_inner_slipDir, hv0 hp, zero_mul])
    (fun hp t _ ↦ by dsimp only [δβ]; rw [slipCoordMap_inner_slipDir, hvL hp, zero_mul])
  have hderiv_δβ :
      ∀ s t, slipDirDeriv φ δβ (slipCoordMap φ (s, t)) = deriv v s * η t := fun s t ↦ by
    rw [← deriv_comp_slipCoordMap (hδβ_c1.differentiable (by decide) _)]
    rw [show (fun s' ↦ δβ (slipCoordMap φ (s', t))) = fun s' ↦ v s' * η t from funext fun s' ↦ by
      dsimp only [δβ]; rw [slipCoordMap_inner_slipDir, slipCoordMap_inner_slipNormal] ]
    exact ((hv.differentiable (by decide) s).hasDerivAt.mul_const (η t)).deriv
  have hw_strip := setIntegral_strip_eq hΩ hδ hδ4 hL hstrip (g := fun x ↦ τ x * δβ x)
    ((hτ.mono (image_mono (prod_mono_right (Icc_subset_Icc (by linarith) (by linarith))))).mul
      hδβ_c1.continuous.continuousOn)
    (fun x hx ↦ by dsimp only [δβ]; rw [hη_supp _ hx, mul_zero, mul_zero])
  have hbv_strip := setIntegral_strip_eq hΩ hδ hδ4 hL hstrip
    (g := fun x ↦ |slipDirDeriv φ δβ x|)
    (by
      rw [show (fun x ↦ |slipDirDeriv φ δβ x|) = fun x ↦ |fderiv ℝ δβ x (slipDir φ)| from
        funext fun x ↦ by rw [slipDirDeriv_def] ]
      exact ((ContinuousLinearMap.apply ℝ ℝ (slipDir φ)).continuous.comp
        (hδβ_c1.continuous_fderiv (by decide))).abs.continuousOn)
    (fun x hx ↦ by
      have hx_coord : slipCoordMap φ (⟪slipDir φ, x⟫_ℝ, ⟪slipNormal φ, x⟫_ℝ) = x :=
        (slipFrame φ).right_inv x
      rw [← hx_coord, hderiv_δβ, hη_supp _ hx, mul_zero, abs_zero])
  have h2d_w : ∫ x in Ω, τ x * δβ x =
      ∫ t in (t₀ - δ)..(t₀ + δ), η t * ∫ s in (0 : ℝ)..L, τ (slipCoordMap φ (s, t)) * v s := by
    rw [hw_strip.2]; refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    dsimp only [δβ]; rw [slipCoordMap_inner_slipDir, slipCoordMap_inner_slipNormal]; ring
  have h2d_bv : ∫ x in Ω, |slipDirDeriv φ δβ x| = ∫ s in (0 : ℝ)..L, |deriv v s| := by
    rw [hbv_strip.2]
    have hcon : ∫ t in (t₀ - δ)..(t₀ + δ), ∫ s in (0 : ℝ)..L,
        |slipDirDeriv φ δβ (slipCoordMap φ (s, t))| =
        ∫ t in (t₀ - δ)..(t₀ + δ), η t * ∫ s in (0 : ℝ)..L, |deriv v s| := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [hderiv_δβ s t, abs_mul, abs_of_nonneg (hη_nn t), mul_comm]
    rw [hcon, intervalIntegral.integral_mul_const, hη_int, one_mul]
  have hclose : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ),
      |(∫ s in (0 : ℝ)..L, τ (slipCoordMap φ (s, t)) * v s) -
        (∫ s in (0 : ℝ)..L, τ (slipCoordMap φ (s, t₀)) * v s)| ≤ gap / 2 := fun t ht ↦ by
    have ht_half : t ∈ Icc (t₀ - δ₀ / 2) (t₀ + δ₀ / 2) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have ht0_half : t₀ ∈ Icc (t₀ - δ₀ / 2) (t₀ + δ₀ / 2) := ⟨by linarith, by linarith⟩
    have hpair1 : Continuous (fun s : ℝ ↦ (s, t)) := by fun_prop
    have hpair0 : Continuous (fun s : ℝ ↦ (s, t₀)) := by fun_prop
    have hi1 : IntervalIntegrable (fun s ↦ τ (slipCoordMap φ (s, t)) * v s) volume 0 L :=
      ((hτ_cp.comp hpair1.continuousOn fun s hs ↦ ⟨hs, ht_half⟩).mul
        hv.continuous.continuousOn).intervalIntegrable_of_Icc (μ := volume) hL.le
    have hi2 : IntervalIntegrable (fun s ↦ τ (slipCoordMap φ (s, t₀)) * v s) volume 0 L :=
      ((hτ_cp.comp hpair0.continuousOn fun s hs ↦ ⟨hs, ht0_half⟩).mul
        hv.continuous.continuousOn).intervalIntegrable_of_Icc (μ := volume) hL.le
    rw [← intervalIntegral.integral_sub hi1 hi2]
    calc |∫ s in (0 : ℝ)..L, (τ (slipCoordMap φ (s, t)) * v s - τ (slipCoordMap φ (s, t₀)) * v s)|
        ≤ ∫ s in (0 : ℝ)..L, |τ (slipCoordMap φ (s, t)) * v s - τ (slipCoordMap φ (s, t₀)) * v s| :=
          intervalIntegral.abs_integral_le_integral_abs hL.le
      _ ≤ ∫ _ in (0 : ℝ)..L, eps * M := by
          refine intervalIntegral.integral_mono_on hL.le (hi1.sub hi2).abs
            intervalIntegrable_const fun s hs ↦ ?_
          rw [← sub_mul, abs_mul]
          have hdist : dist (s, t) (s, t₀) < d := by
            rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
            dsimp only
            exact abs_lt.mpr
              ⟨by linarith [ht.1, show δ ≤ d / 4 from min_le_right _ _],
               by linarith [ht.2, show δ ≤ d / 4 from min_le_right _ _]⟩
          have hτd := hdu (s, t) ⟨hs, ht_half⟩ (s, t₀) ⟨hs, ht0_half⟩ hdist
          rw [Real.dist_eq] at hτd
          exact mul_le_mul hτd.le (hvM s hs) (abs_nonneg _) (by positivity)
      _ = gap / 2 := by
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
          dsimp only [eps]; field_simp; exact mul_inv_cancel₀ (by positivity : M ≠ 0)
  have hw_close :
      |(∫ x in Ω, τ x * δβ x) - ∫ s in (0 : ℝ)..L, τ (slipCoordMap φ (s, t₀)) * v s| ≤
        gap / 2 := by
    rw [h2d_w]; set I0 := ∫ s in (0 : ℝ)..L, τ (slipCoordMap φ (s, t₀)) * v s
    have hi_slice := integrable_chordSlice_of_integrableOn hΩ hw_strip.1 φ
    have hi_int : IntervalIntegrable
        (fun t ↦ η t * ∫ s in (0 : ℝ)..L, τ (slipCoordMap φ (s, t)) * v s)
        volume (t₀ - δ) (t₀ + δ) := by
      have hsub_eq : EqOn
          (fun t ↦ ∫ s in chordSlice Ω φ t, τ (slipCoordMap φ (s, t)) * δβ (slipCoordMap φ (s, t)))
          (fun t ↦ η t * ∫ s in (0 : ℝ)..L, τ (slipCoordMap φ (s, t)) * v s)
          (Ioc (t₀ - δ) (t₀ + δ)) := by
        intro t ht; dsimp only
        rw [hstrip t ⟨by linarith [ht.1], by linarith [ht.2]⟩,
          integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hL.le,
          ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        dsimp only [δβ]; rw [slipCoordMap_inner_slipDir, slipCoordMap_inner_slipNormal]; ring
      exact ⟨hi_slice.integrableOn.congr_fun hsub_eq measurableSet_Ioc,
        by rw [Ioc_eq_empty (by linarith : ¬ t₀ + δ < t₀ - δ)]; exact integrableOn_empty⟩
    have hi_c : IntervalIntegrable (fun t ↦ η t * I0) volume (t₀ - δ) (t₀ + δ) :=
      (hη_c1.continuous.mul continuous_const).intervalIntegrable _ _
    rw [show (∫ t in (t₀ - δ)..(t₀ + δ), η t * ∫ s in (0 : ℝ)..L, τ (slipCoordMap φ (s, t)) * v s)
        - I0 = ∫ t in (t₀ - δ)..(t₀ + δ),
          ((η t * ∫ s in (0 : ℝ)..L, τ (slipCoordMap φ (s, t)) * v s) - η t * I0) by
      nth_rw 1 [ ← show ∫ t in (t₀ - δ)..(t₀ + δ), η t * I0 = I0 by
        rw [intervalIntegral.integral_mul_const, hη_int, one_mul] ]
      exact (intervalIntegral.integral_sub hi_int hi_c).symm]
    calc |∫ t in (t₀ - δ)..(t₀ + δ),
          ((η t * ∫ s in (0 : ℝ)..L, τ (slipCoordMap φ (s, t)) * v s) - η t * I0)|
        ≤ ∫ t in (t₀ - δ)..(t₀ + δ),
          |(η t * ∫ s in (0 : ℝ)..L, τ (slipCoordMap φ (s, t)) * v s) - η t * I0| :=
          intervalIntegral.abs_integral_le_integral_abs (by linarith)
      _ ≤ ∫ t in (t₀ - δ)..(t₀ + δ), η t * (gap / 2) := by
          refine intervalIntegral.integral_mono_on (by linarith) (hi_int.sub hi_c).abs
            ((hη_c1.continuous.mul continuous_const).intervalIntegrable _ _) fun t ht ↦ ?_
          rw [show (η t * ∫ s in (0 : ℝ)..L, τ (slipCoordMap φ (s, t)) * v s) - η t * I0 =
              η t * ((∫ s in (0 : ℝ)..L, τ (slipCoordMap φ (s, t)) * v s) - I0) by ring,
            abs_mul, abs_of_nonneg (hη_nn t)]
          exact mul_le_mul_of_nonneg_left (hclose t ht) (hη_nn t)
      _ = gap / 2 := by rw [intervalIntegral.integral_mul_const, hη_int, one_mul]
  have hfinal := abs_sub_abs_le_abs_sub
    (∫ s in (0 : ℝ)..L, τ (slipCoordMap φ (s, t₀)) * v s) (∫ x in Ω, τ x * δβ x)
  have habs_symm :
      |(∫ s in (0 : ℝ)..L, τ (slipCoordMap φ (s, t₀)) * v s) - ∫ x in Ω, τ x * δβ x| =
        |(∫ x in Ω, τ x * δβ x) - ∫ s in (0 : ℝ)..L, τ (slipCoordMap φ (s, t₀)) * v s| :=
    abs_sub_comm _ _
  rw [h2d_bv] at h2d_bound; linarith

end CharacteristicReduction

/-! ### 2. Constrained-Shear Identity and Small-Grain $d^{-1}$ Scaling
-/

section ConstrainedShearAndHallPetch

/-- Critical energetic shear strain threshold $\gamma_{\mathrm{en}} = \frac{2k}{b \rho_s h}$
(`\eqref{eq:gammaen}`). -/
noncomputable def constrainedShearThreshold (k b rhos h : ℝ) : ℝ := 2 * k / (b * rhos * h)

lemma constrainedShearThreshold_def (k b rhos h : ℝ) :
    constrainedShearThreshold k b rhos h = 2 * k / (b * rhos * h) := by
  rw [constrainedShearThreshold]

/-- Small-grain energetic yield stress $\tau_y(d) = \frac{2 q_c}{d}$ (`\eqref{eq:hallpetch}`). -/
noncomputable def hallPetchYieldStress (mu k b rhos d : ℝ) : ℝ :=
  2 * thresholdModulus mu k b rhos / d

lemma hallPetchYieldStress_def (mu k b rhos d : ℝ) :
    hallPetchYieldStress mu k b rhos d = 2 * thresholdModulus mu k b rhos / d := by
  rw [hallPetchYieldStress]

theorem hallPetchYieldStress_eq (mu k b rhos d : ℝ) :
    hallPetchYieldStress mu k b rhos d = 2 * mu * k / (b * rhos * d) := by
  rw [hallPetchYieldStress_def, thresholdModulus_def, dislocLength_def]; ring

theorem chordPotential_const (c s : ℝ) : chordPotential (fun _ ↦ c) s = c * s := by
  rw [chordPotential_def, intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring

theorem chordOsc_linear {c L : ℝ} (hL : 0 ≤ L) : chordOsc (fun s ↦ c * s) L = |c| * L := by
  have hcont : ContinuousOn (fun s ↦ c * s) (Icc 0 L) := Continuous.continuousOn (by fun_prop)
  refine le_antisymm ?_ ?_
  · refine chordOsc_le_of_forall_abs_sub hL hcont fun s₁ hs₁ s₂ hs₂ ↦ ?_
    rw [show c * s₁ - c * s₂ = c * (s₁ - s₂) by ring, abs_mul]
    exact mul_le_mul_of_nonneg_left
      (abs_le.mpr ⟨by linarith [hs₁.1, hs₂.2], by linarith [hs₁.2, hs₂.1]⟩) (abs_nonneg _)
  · have h1 := abs_sub_le_chordOsc hL hcont (right_mem_Icc.mpr hL) (left_mem_Icc.mpr hL)
    rwa [mul_zero, sub_zero, abs_mul, abs_of_nonneg hL] at h1

/-- Oscillation of the linear potential $Q(s) = \mu\gamma s$ under uniform shear stress
$\tau = \mu\gamma$: $\mathrm{osc}_{[0,h]} Q = \mu|\gamma|h$. -/
theorem constrainedShear_osc {mu gamma h : ℝ} (hmu : 0 ≤ mu) (hh : 0 ≤ h) :
    chordOsc (chordPotential (fun _ ↦ mu * gamma)) h = mu * |gamma| * h := by
  rw [show chordPotential (fun _ ↦ mu * gamma) = fun s ↦ (mu * gamma) * s from
    funext (chordPotential_const (mu * gamma)), chordOsc_linear hh, abs_mul, abs_of_nonneg hmu,
    mul_assoc]

/-- **Constrained-shear identity** (`\eqref{eq:gammaen}`): for uniform resolved stress
$\tau = \mu\gamma$ across thickness $h > 0$, $\mathrm{osc}_{[0,h]} Q \le 2 q_c$ iff
$|\gamma| \le \frac{2k}{b\rho_s h}$. -/
theorem constrainedShear_criterion_iff {mu gamma k b rhos h : ℝ}
    (hmu : 0 < mu) (hb : b ≠ 0) (hrhos : rhos ≠ 0) (hh : 0 < h) :
    chordOsc (chordPotential (fun _ ↦ mu * gamma)) h ≤ 2 * thresholdModulus mu k b rhos ↔
      |gamma| ≤ constrainedShearThreshold k b rhos h := by
  rw [constrainedShear_osc hmu.le hh.le, thresholdModulus_def, dislocLength_def,
    constrainedShearThreshold_def]
  have hpos : 0 < mu * h := mul_pos hmu hh
  rw [show 2 * (mu * k * (1 / (b * rhos))) = (mu * h) * (2 * k / (b * rhos * h)) by field_simp,
    show mu * |gamma| * h = (mu * h) * |gamma| by ring]
  exact mul_le_mul_iff_right₀ hpos

/-- Equivalence of the constrained-shear bound with the pinned–pinned $C^1$ criterion on $[0, h]$.
-/
theorem constrainedShear_c1_iff {mu gamma k b rhos h : ℝ}
    (hmu : 0 < mu) (hb : b ≠ 0) (hrhos : rhos ≠ 0) (hh : 0 < h) :
    (∀ v : ℝ → ℝ, ContDiff ℝ 1 v → v 0 = 0 → v h = 0 →
      |∫ s in (0 : ℝ)..h, (mu * gamma) * v s| ≤
        thresholdModulus mu k b rhos * ∫ s in (0 : ℝ)..h, |deriv v s|) ↔
      |gamma| ≤ constrainedShearThreshold k b rhos h :=
  (pinnedPinned_c1_iff_chordOsc hh continuousOn_const).trans
    (constrainedShear_criterion_iff hmu hb hrhos hh)

/-- **Small-grain Hall–Petch $d^{-1}$ yield criterion** (`\eqref{eq:hallpetch}`). -/
theorem hallPetch_criterion_iff {tau0 mu k b rhos d : ℝ} (hd : 0 < d) :
    chordOsc (chordPotential (fun _ ↦ tau0)) d ≤ 2 * thresholdModulus mu k b rhos ↔
      |tau0| ≤ hallPetchYieldStress mu k b rhos d := by
  rw [show chordPotential (fun _ ↦ tau0) = fun s ↦ tau0 * s from funext (chordPotential_const tau0),
    chordOsc_linear hd.le, hallPetchYieldStress_def, le_div_iff₀ hd]

/-- Strictly decreasing $d^{-1}$ grain-size dependence of the energetic yield stress $\tau_y(d)$. -/
theorem hallPetchYieldStress_strictAntiOn {mu k b rhos : ℝ}
    (hmu : 0 < mu) (hk : 0 < k) (hb : 0 < b) (hrhos : 0 < rhos) :
    StrictAntiOn (hallPetchYieldStress mu k b rhos) (Ioi 0) := by
  intro d₁ hd₁ _ _ h12
  rw [hallPetchYieldStress_def, hallPetchYieldStress_def]
  have hqc : 0 < thresholdModulus mu k b rhos := by
    rw [thresholdModulus_def, dislocLength_def]; positivity
  exact div_lt_div_of_pos_left (by positivity) hd₁ h12

/-- Exact $d^{-1}$ scaling law: $\tau_y(a d) = a^{-1} \tau_y(d)$. -/
theorem hallPetchYieldStress_inv_scaling (mu k b rhos d a : ℝ) :
    hallPetchYieldStress mu k b rhos (a * d) = a⁻¹ * hallPetchYieldStress mu k b rhos d := by
  rw [hallPetchYieldStress_def, hallPetchYieldStress_def]; ring

end ConstrainedShearAndHallPetch

/-! ### 3. Free Surfaces as Dislocation Sources and Grazing Degeneracy
-/

section FreeSurfacesAndGrazing

private lemma transitSlip_bv_cost_zero (L c₀ : ℝ) :
    ∫ s in (0 : ℝ)..L, |deriv (fun _ : ℝ ↦ c₀) s| = 0 := by simp

/-- A constant slip field $\beta \equiv c_0$ costs zero dislocation density in 2D. -/
theorem transitSlip_bv_cost_zero_2d (φ c₀ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    slipDirDeriv φ (fun _ ↦ c₀) x = 0 := by simp [slipDirDeriv_def]

/-- Work extracted by a chord-constant transit slip $v \equiv c_0$ along a characteristic chord. -/
theorem transitSlip_work (x₀ : EuclideanSpace ℝ (Fin 2)) (φ : ℝ)
    (τ : EuclideanSpace ℝ (Fin 2) → ℝ) (L c₀ : ℝ) :
    ∫ s in (0 : ℝ)..L, chordStress x₀ φ τ s * c₀ =
      c₀ * ∫ s in (0 : ℝ)..L, chordStress x₀ φ τ s := by
  rw [intervalIntegral.integral_mul_const, mul_comm]

private lemma transitSlip_work_ne_zero_iff (τ : ℝ → ℝ) (L : ℝ) {c₀ : ℝ} (hc₀ : c₀ ≠ 0) :
    ∫ s in (0 : ℝ)..L, τ s * c₀ ≠ 0 ↔ ∫ s in (0 : ℝ)..L, τ s ≠ 0 := by
  rw [intervalIntegral.integral_mul_const, mul_comm, mul_ne_zero_iff]
  exact and_iff_right hc₀

/-- Near the tangency point of a strictly convex free arc $t = f(s)$, every sufficiently small
height $t > 0$ cuts a free–free grazing chord $[a, b]$ arbitrarily close to $0$. -/
theorem grazing_convexArc_chords_exist {f : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hf_cont : ContinuousOn f (Icc (-r) r)) (hf0 : f 0 = 0)
    (hf_left : StrictAntiOn f (Icc (-r) 0)) (hf_right : StrictMonoOn f (Icc 0 r))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ t₀ > 0, ∀ t ∈ Ioo 0 t₀, ∃ a ∈ Ioo (-δ) 0, ∃ b ∈ Ioo 0 δ,
      f a = t ∧ f b = t ∧ (∀ s ∈ Icc a b, f s ≤ t) := by
  set d := min r (δ / 2); have hd : 0 < d := by positivity
  have hdr : d ≤ r := min_le_left _ _
  have hdδ : d < δ := by linarith [show d ≤ δ / 2 from min_le_right _ _]
  have hfl : 0 < f (-d) := by
    rw [← hf0]
    exact hf_left ⟨by linarith, by linarith⟩ (right_mem_Icc.mpr (by linarith)) (by linarith)
  have hfr : 0 < f d := by
    rw [← hf0]; exact hf_right (left_mem_Icc.mpr hr.le) ⟨hd.le, hdr⟩ hd
  refine ⟨min (f (-d)) (f d), lt_min hfl hfr, fun t ht ↦ ?_⟩
  obtain ⟨a, ha_mem, hfa⟩ := intermediate_value_Icc' (by linarith : -d ≤ 0)
    (hf_cont.mono (Icc_subset_Icc (by linarith) hr.le))
    (Ioo_subset_Icc_self ⟨by rw [hf0]; exact ht.1, ht.2.trans_le (min_le_left _ _)⟩)
  obtain ⟨b, hb_mem, hfb⟩ := intermediate_value_Icc (by linarith : (0 : ℝ) ≤ d)
    (hf_cont.mono (Icc_subset_Icc (by linarith) hdr))
    (Ioo_subset_Icc_self ⟨by rw [hf0]; exact ht.1, ht.2.trans_le (min_le_right _ _)⟩)
  have ha0 : a < 0 :=
    (lt_or_eq_of_le ha_mem.2).resolve_right (fun h ↦ by rw [h, hf0] at hfa; linarith [ht.1])
  have hb0 : 0 < b :=
    (lt_or_eq_of_le hb_mem.1).resolve_right (fun h ↦ by rw [← h, hf0] at hfb; linarith [ht.1])
  refine ⟨a, ⟨by linarith [ha_mem.1], ha0⟩, b, ⟨hb0, by linarith [hb_mem.2]⟩, hfa, hfb,
    fun s hs ↦ ?_⟩
  rcases le_total s 0 with hs0 | hs0
  · rw [← hfa]
    exact hf_left.antitoneOn ⟨by linarith [ha_mem.1], ha_mem.2⟩
      ⟨by linarith [ha_mem.1, hs.1], hs0⟩ hs.1
  · rw [← hfb]
    exact hf_right.monotoneOn ⟨hs0, by linarith [hb_mem.2, hs.2]⟩
      ⟨hb_mem.1, hb_mem.2.trans hdr⟩ hs.2

/-- **Grazing free-surface degeneracy**: if $\tau$ is continuous
around a tangency point $x_0$ of a convex free arc with $\tau(x_0) \ne 0$, then on all
sufficiently short grazing chords cut by $f(s) = t$, free–free chord balance fails and the
threshold vanishes. -/
theorem grazing_shortChord_balance_fails {f : ℝ → ℝ} {r r₀ : ℝ} (hr : 0 < r) (hr₀ : 0 < r₀)
    (hf_cont : ContinuousOn f (Icc (-r) r)) (hf0 : f 0 = 0)
    (hf_left : StrictAntiOn f (Icc (-r) 0)) (hf_right : StrictMonoOn f (Icc 0 r))
    {τ2d : EuclideanSpace ℝ (Fin 2) → ℝ} {x₀ : EuclideanSpace ℝ (Fin 2)} {φ : ℝ}
    (hτ_cont : ContinuousOn τ2d (Metric.ball x₀ r₀)) (hτ_ne : τ2d x₀ ≠ 0) :
    ∃ t₀ > 0, ∀ t ∈ Ioo 0 t₀, ∃ a b : ℝ, a < 0 ∧ 0 < b ∧ f a = t ∧ f b = t ∧
      (∫ s in (0 : ℝ)..(b - a), τ2d (slipLine x₀ φ (a + s) + t • slipNormal φ)) ≠ 0 ∧
      (∀ qc : ℝ, ¬ ∀ v : ℝ → ℝ, ContDiff ℝ 1 v →
        |∫ s in (0 : ℝ)..(b - a), τ2d (slipLine x₀ φ (a + s) + t • slipNormal φ) * v s| ≤
          qc * ∫ s in (0 : ℝ)..(b - a), |deriv v s|) := by
  have hτ_at : ContinuousAt τ2d x₀ := hτ_cont.continuousAt (Metric.ball_mem_nhds x₀ hr₀)
  have hcomp_cont : ContinuousAt (fun p : ℝ × ℝ ↦ τ2d (slipLine x₀ φ p.1 + p.2 • slipNormal φ))
      ((0 : ℝ), (0 : ℝ)) := by
    refine hτ_at.comp_of_eq ?_ (by simp)
    rw [show (fun p : ℝ × ℝ ↦ slipLine x₀ φ p.1 + p.2 • slipNormal φ) =
      fun p ↦ (x₀ + p.1 • slipDir φ) + p.2 • slipNormal φ from
      funext fun p ↦ by rw [slipLine_def] ]
    exact Continuous.continuousAt (by fun_prop)
  rw [Metric.continuousAt_iff] at hcomp_cont
  obtain ⟨δ₁, hδ₁, hclose⟩ := hcomp_cont (|τ2d x₀| / 2) (by positivity)
  set δ : ℝ := min δ₁ (r₀ / 2); have hδ : 0 < δ := by positivity
  obtain ⟨t₀, ht₀, hchords⟩ := grazing_convexArc_chords_exist hr hf_cont hf0 hf_left hf_right
    (half_pos hδ)
  refine ⟨min t₀ (δ / 2), lt_min ht₀ (half_pos hδ), fun t ht ↦ ?_⟩
  obtain ⟨a, ha, b, hb, hfa, hfb, _⟩ := hchords t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
  have hL : 0 < b - a := by linarith [ha.2, hb.1]
  have hs1 : ‖slipDir φ‖ = 1 := by rw [norm_eq_sqrt_real_inner, inner_slipDir_self, Real.sqrt_one]
  have hm1 : ‖slipNormal φ‖ = 1 := by
    rw [norm_eq_sqrt_real_inner, inner_slipNormal_self, Real.sqrt_one]
  let g : ℝ → ℝ := fun s ↦ τ2d (slipLine x₀ φ (a + s) + t • slipNormal φ)
  have hmem_ball : ∀ s ∈ Icc 0 (b - a),
      slipLine x₀ φ (a + s) + t • slipNormal φ ∈ Metric.ball x₀ r₀ := fun s hs ↦ by
    have has_abs : |a + s| < δ / 2 :=
      abs_lt.mpr ⟨by linarith [ha.1, hs.1], by linarith [hb.2, hs.2]⟩
    have ht_abs : |t| < δ / 2 := by rw [abs_of_pos ht.1]; exact ht.2.trans_le (min_le_right _ _)
    rw [Metric.mem_ball, dist_eq_norm, slipLine_def, add_assoc, add_sub_cancel_left]
    calc ‖(a + s) • slipDir φ + t • slipNormal φ‖
        ≤ ‖(a + s) • slipDir φ‖ + ‖t • slipNormal φ‖ := norm_add_le _ _
      _ = |a + s| + |t| := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hs1, hm1, mul_one, mul_one]
      _ < δ := by linarith
      _ ≤ r₀ / 2 := min_le_right _ _
      _ < r₀ := by linarith
  have hcont_g : ContinuousOn g (Icc 0 (b - a)) := by
    refine hτ_cont.comp (Continuous.continuousOn ?_) hmem_ball
    rw [show (fun s : ℝ ↦ slipLine x₀ φ (a + s) + t • slipNormal φ) =
      fun s ↦ (x₀ + (a + s) • slipDir φ) + t • slipNormal φ from
      funext fun s ↦ by rw [slipLine_def] ]
    fun_prop
  have hsign : ∀ s ∈ Icc 0 (b - a),
      (0 < τ2d x₀ → |τ2d x₀| / 2 ≤ g s) ∧ (τ2d x₀ < 0 → g s ≤ -(|τ2d x₀| / 2)) := fun s hs ↦ by
    have has_abs : |a + s| < δ / 2 :=
      abs_lt.mpr ⟨by linarith [ha.1, hs.1], by linarith [hb.2, hs.2]⟩
    have ht_abs : |t| < δ / 2 := by rw [abs_of_pos ht.1]; exact ht.2.trans_le (min_le_right _ _)
    have hdist : dist (a + s, t) ((0 : ℝ), (0 : ℝ)) < δ₁ := by
      rw [Prod.dist_eq, max_lt_iff]; simp only [Real.dist_eq, sub_zero]
      exact ⟨by linarith [show δ ≤ δ₁ from min_le_left _ _],
             by linarith [show δ ≤ δ₁ from min_le_left _ _]⟩
    have hc := hclose hdist
    dsimp only at hc
    rw [show slipLine x₀ φ 0 + (0 : ℝ) • slipNormal φ = x₀ by simp, Real.dist_eq] at hc
    have h1 := (abs_lt.mp hc).1; have h2 := (abs_lt.mp hc).2
    refine ⟨fun hp ↦ ?_, fun hn ↦ ?_⟩
    · rw [abs_of_pos hp] at h1 ⊢; linarith
    · rw [abs_of_neg hn] at h2 ⊢; linarith
  have hint_ne : ∫ s in (0 : ℝ)..(b - a), g s ≠ 0 := by
    have hi_g := hcont_g.intervalIntegrable_of_Icc (μ := volume) hL.le
    rcases lt_or_gt_of_ne hτ_ne with hneg | hpos
    · have hle : ∫ s in (0 : ℝ)..(b - a), g s ≤ (b - a) * (-(|τ2d x₀| / 2)) :=
        (intervalIntegral.integral_mono_on hL.le hi_g intervalIntegrable_const
          fun s hs ↦ (hsign s hs).2 hneg).trans_eq
          (by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul])
      linarith [mul_neg_of_pos_of_neg hL (neg_neg_of_pos (half_pos (abs_pos.mpr hτ_ne)))]
    · have hge : (b - a) * (|τ2d x₀| / 2) ≤ ∫ s in (0 : ℝ)..(b - a), g s :=
        (by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] :
          (b - a) * (|τ2d x₀| / 2) = ∫ _ in (0 : ℝ)..(b - a), |τ2d x₀| / 2).trans_le
          (intervalIntegral.integral_mono_on hL.le intervalIntegrable_const hi_g
            fun s hs ↦ (hsign s hs).1 hpos)
      linarith [mul_pos hL (half_pos (abs_pos.mpr hτ_ne))]
  exact ⟨a, b, ha.2, hb.1, hfa, hfb, hint_ne,
    fun qc ↦ freeFree_threshold_vanishes_of_integral_ne_zero hint_ne qc⟩

private lemma grazing_passivated_restoration_pos {τ : ℝ → ℝ} {L qc : ℝ} (hL : 0 < L)
    (hτ : ContinuousOn τ (Icc 0 L)) (hp : ∀ s ∈ Icc 0 L, 0 < τ s) :
    0 < |∫ s in (0 : ℝ)..L, τ s| ∧
      ((∀ v : ℝ → ℝ, ContDiff ℝ 1 v → v 0 = 0 →
        |∫ s in (0 : ℝ)..L, τ s * v s| ≤ qc * ∫ s in (0 : ℝ)..L, |deriv v s|) ↔
        |∫ s in (0 : ℝ)..L, τ s| ≤ qc) ∧
      ((∀ v : ℝ → ℝ, ContDiff ℝ 1 v → v 0 = 0 → v L = 0 →
        |∫ s in (0 : ℝ)..L, τ s * v s| ≤ qc * ∫ s in (0 : ℝ)..L, |deriv v s|) ↔
        (1 / 2 : ℝ) * |∫ s in (0 : ℝ)..L, τ s| ≤ qc) := by
  have h0 : 0 < ∫ s in (0 : ℝ)..L, τ s :=
    intervalIntegral.integral_pos hL hτ (fun s hs ↦ (hp s ⟨hs.1.le, hs.2⟩).le)
      ⟨0, left_mem_Icc.mpr hL.le, hp 0 (left_mem_Icc.mpr hL.le)⟩
  have hQ_range : ∀ s ∈ Icc 0 L,
      0 ≤ chordPotential τ s ∧ chordPotential τ s ≤ ∫ u in (0 : ℝ)..L, τ u := fun s hs ↦ by
    have his := (hτ.mono (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc (μ := volume) hs.1
    have hsl := (hτ.mono (Icc_subset_Icc_left hs.1)).intervalIntegrable_of_Icc (μ := volume) hs.2
    have hadd := intervalIntegral.integral_add_adjacent_intervals his hsl
    have h1 : 0 ≤ chordPotential τ s := by
      rw [chordPotential_def]; exact intervalIntegral.integral_nonneg hs.1
        fun u hu ↦ (hp u ⟨hu.1, hu.2.trans hs.2⟩).le
    have h2 : 0 ≤ ∫ u in s..L, τ u :=
      intervalIntegral.integral_nonneg hs.2 fun u hu ↦ (hp u ⟨hs.1.trans hu.1, hu.2⟩).le
    exact ⟨h1, by rw [chordPotential_def]; linarith⟩
  have htail_le : ∀ s ∈ Icc 0 L, |∫ u in s..L, τ u| ≤ |∫ u in (0 : ℝ)..L, τ u| := fun s hs ↦ by
    have hsub := chordPotential_sub_end hτ hs
    obtain ⟨h1, h2⟩ := hQ_range s hs
    have hQL : chordPotential τ L = ∫ u in (0 : ℝ)..L, τ u := chordPotential_def τ L
    rw [abs_of_nonneg h0.le,
      show |∫ u in s..L, τ u| = ∫ u in s..L, τ u from abs_of_nonneg (by linarith)]
    linarith
  have hosc_eq : chordOsc (chordPotential τ) L = |∫ s in (0 : ℝ)..L, τ s| := by
    have hQcont := continuousOn_chordPotential hL.le hτ
    refine le_antisymm (chordOsc_le_of_forall_abs_sub hL.le hQcont fun s₁ hs₁ s₂ hs₂ ↦ ?_) ?_
    · obtain ⟨h1a, h1b⟩ := hQ_range s₁ hs₁; obtain ⟨h2a, h2b⟩ := hQ_range s₂ hs₂
      rw [abs_of_nonneg h0.le, abs_le]; exact ⟨by linarith, by linarith⟩
    · have h1 := abs_sub_le_chordOsc hL.le hQcont (right_mem_Icc.mpr hL.le) (left_mem_Icc.mpr hL.le)
      rwa [chordPotential_zero, sub_zero, chordPotential_def] at h1
  refine ⟨abs_pos.mpr h0.ne', ?_, ?_⟩
  · rw [pinnedFree_c1_iff hL hτ]
    exact ⟨fun h ↦ h 0 (left_mem_Icc.mpr hL.le), fun h s hs ↦ (htail_le s hs).trans h⟩
  · rw [pinnedPinned_c1_iff_chordOsc hL hτ, hosc_eq]; constructor <;> intro h <;> linarith

/-- **Passivated threshold restoration**: when a chord $[0, L]$
($0 < L$) has continuous constant-sign stress $\tau$, passivating one end (Case (ii)) restores a
sharp nonzero finite threshold $q_c^* = |\int_0^L \tau| > 0$, and passivating both ends (Case (i))
restores $q_c^* = \frac{1}{2}|\int_0^L \tau| > 0$. -/
theorem grazing_passivated_restoration {τ : ℝ → ℝ} {L qc : ℝ} (hL : 0 < L)
    (hτ : ContinuousOn τ (Icc 0 L))
    (hpos : (∀ s ∈ Icc 0 L, 0 < τ s) ∨ (∀ s ∈ Icc 0 L, τ s < 0)) :
    0 < |∫ s in (0 : ℝ)..L, τ s| ∧
      ((∀ v : ℝ → ℝ, ContDiff ℝ 1 v → v 0 = 0 →
        |∫ s in (0 : ℝ)..L, τ s * v s| ≤ qc * ∫ s in (0 : ℝ)..L, |deriv v s|) ↔
        |∫ s in (0 : ℝ)..L, τ s| ≤ qc) ∧
      ((∀ v : ℝ → ℝ, ContDiff ℝ 1 v → v 0 = 0 → v L = 0 →
        |∫ s in (0 : ℝ)..L, τ s * v s| ≤ qc * ∫ s in (0 : ℝ)..L, |deriv v s|) ↔
        (1 / 2 : ℝ) * |∫ s in (0 : ℝ)..L, τ s| ≤ qc) := by
  rcases hpos with hp | hn
  · exact grazing_passivated_restoration_pos hL hτ hp
  · obtain ⟨h0, h1, h2⟩ := grazing_passivated_restoration_pos (qc := qc) hL hτ.neg
      (fun s hs ↦ neg_pos.mpr (hn s hs))
    have hneg_int : |∫ s in (0 : ℝ)..L, (-τ) s| = |∫ s in (0 : ℝ)..L, τ s| := by
      simp_rw [Pi.neg_apply, intervalIntegral.integral_neg, abs_neg]
    have hneg_work : ∀ v : ℝ → ℝ,
        |∫ s in (0 : ℝ)..L, (-τ) s * v s| = |∫ s in (0 : ℝ)..L, τ s * v s| := fun v ↦ by
      rw [show (fun s ↦ (-τ) s * v s) = fun s ↦ -(τ s * v s) from funext fun s ↦ by simp,
        intervalIntegral.integral_neg, abs_neg]
    rw [hneg_int] at h0 h1 h2
    simp_rw [hneg_work] at h1 h2
    exact ⟨h0, h1, h2⟩

/-- Concrete geometric witness of grazing tangency on the unit disk
$\mathcal{D} = \{(x, y) \mid x^2 + y^2 \le 1\}$ (`\eqref{eq:domain}`) at the north pole $(0, 1)$
along $\varphi = 0$. -/
theorem unitDisk_grazing_witness {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 - Real.sqrt (3 / 4)) :
    ∃ a b : ℝ, a < 0 ∧ 0 < b ∧
      (∀ s ∈ Icc a b, WithLp.toLp 2 ![s, 1 - t] ∈ outerDisk) ∧
      a ^ 2 + (1 - t) ^ 2 = 1 ∧ b ^ 2 + (1 - t) ^ 2 = 1 := by
  set a : ℝ := -Real.sqrt (1 - (1 - t) ^ 2); set b : ℝ := Real.sqrt (1 - (1 - t) ^ 2)
  have ht_pos : 0 < 1 - (1 - t) ^ 2 := by
    have h1 : 1 - t < 1 := by linarith
    have h2 : 0 < 1 - t := by linarith [Real.sqrt_nonneg (3 / 4 : ℝ)]
    nlinarith
  have ha_neg : a < 0 := by dsimp only [a]; linarith [Real.sqrt_pos.mpr ht_pos]
  have hb_pos : 0 < b := Real.sqrt_pos.mpr ht_pos
  have ha_sq : a ^ 2 = 1 - (1 - t) ^ 2 := by dsimp only [a]; rw [neg_sq, Real.sq_sqrt ht_pos.le]
  have hb_sq : b ^ 2 = 1 - (1 - t) ^ 2 := by dsimp only [b]; rw [Real.sq_sqrt ht_pos.le]
  refine ⟨a, b, ha_neg, hb_pos, fun s hs ↦ ?_, by linarith, by linarith⟩
  rw [mem_outerDisk_iff]
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have h1 : -b ≤ s := by dsimp only [a, b] at *; linarith [hs.1]
  have h2 : s ≤ b := hs.2
  have habs : s ^ 2 ≤ b ^ 2 := sq_le_sq.mpr (by rw [abs_of_pos hb_pos, abs_le]; exact ⟨h1, h2⟩)
  linarith

end FreeSurfacesAndGrazing

end Papers.arxiv_2608_04781
