module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Trí Minh Lê,
"Power-law asymptotics of fractional L^p polar projection bodies",
arXiv:2601.05153 (v1), https://arxiv.org/abs/2601.05153.
Original paper copyright (c) 2026 Trí Minh Lê, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv_2601_05153/README.md.
-/

public import Papers.arxiv_2601_05153.AsymmetricBodies
public import Papers.arxiv_2601_05153.SymmetricDilationLimits

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Topology.UniformSpace.HeineCantor

/-!
# Asymmetric Gauge Convergence, Gagliardo Identities, and Volume/Dilation Asymptotics

Asymmetric uniform gauge bounds, spherical convergence limits ($p \to \infty$ and $s \to 1^-$),
anisotropic Gagliardo-to-dual-mixed-volume identities (`\eqref{PS-frac}`), and volume, dual mixed
volume (`\label{prop.lim.pm}`), and power-law dilation asymptotics (`\label{prop.limit.1/p.pm}`)
(`arXiv:2601.05153v1`) under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2601_05153

open Filter MeasureTheory Metric Set TopologicalSpace Topology
open TauCeti (W1p)
open AnisotropicSobolev
open Convex (erayGauge IsBoundedStarBody IsStarSetBody starDualMixedVolume starDilationFactor
  starDilation)
open scoped ENNReal InnerProductSpace NNReal Pointwise

private lemma tendstoUniformly_pow_sphere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {Gfam : ℝ → E → ℝ} {e : ℝ → ℝ} {g : sphere (0 : E) 1 → ℝ}
    {l : Filter ℝ} {S : Set ℝ} {C α : ℝ} (hS : S ∈ l) (hg : Continuous g)
    (hpt : ∀ ξ : sphere (0 : E) 1, Tendsto (fun a ↦ Gfam a ξ.1 ^ e a) l (𝓝 (g ξ))) (hC : 0 ≤ C)
    (hα : 0 < α) (hαe : ∀ a ∈ S, α ≤ e a) (h0 : ∀ a ∈ S, Gfam a 0 ^ e a = 0)
    (hnn : ∀ a ∈ S, ∀ x, 0 ≤ Gfam a x)
    (hhom : ∀ a ∈ S, ∀ c : ℝ, 0 < c → ∀ x, Gfam a (c • x) = c * Gfam a x)
    (hsub : ∀ a ∈ S, ∀ ξ η, Gfam a (ξ + η) ^ e a ≤ Gfam a ξ ^ e a + Gfam a η ^ e a)
    (hsph : ∀ a ∈ S, ∀ u : sphere (0 : E) 1, Gfam a u.1 ^ e a ≤ C) :
    TendstoUniformly (fun a (ξ : sphere (0 : E) 1) ↦ Gfam a ξ.1 ^ e a) g l :=
  tendstoUniformly_sphere_of_subadd_bound (G := fun a x ↦ Gfam a x ^ e a) hS hg hpt hC hα hsub
    fun a ha δ hδ1 ↦ by
    by_cases hδ : δ = 0
    · subst hδ; rw [h0 a ha, norm_zero, Real.zero_rpow hα.ne', mul_zero]
    · have hn := norm_pos_iff.2 hδ; have hsm := hhom a ha ‖δ‖ hn (‖δ‖⁻¹ • δ)
      rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul] at hsm
      exact (show Gfam a δ ^ e a = ‖δ‖ ^ e a * Gfam a (‖δ‖⁻¹ • δ) ^ e a by
        rw [hsm, Real.mul_rpow hn.le (hnn a ha _)]).trans_le <| (mul_le_mul
        (Real.rpow_le_rpow_of_exponent_ge hn hδ1 (hαe a ha)) (hsph a ha ⟨_, by
          rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']⟩)
        (Real.rpow_nonneg (hnn a ha _) _) (Real.rpow_nonneg hn.le α)).trans_eq (mul_comm _ _)
private lemma polar_univ_sub {E : Type*} [Zero E] [Subsingleton E] {g : E → ℝ} (h0 : g 0 = 0) :
    {x : E | g x ≤ 1} = univ := by ext x; simp [Subsingleton.elim x 0, h0]
private lemma compact_sphere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : CompactSpace (sphere (0 : E) 1) :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E) 1)
private lemma univ_sphere_ne {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] :
    (univ : Set (sphere (0 : E) 1)).Nonempty :=
  @univ_nonempty _ (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
private lemma rpow_mul_inv {x p s : ℝ} (hx : 0 ≤ x) (hp : p ≠ 0) :
    (x ^ (p * s)) ^ (1 / p) = x ^ s := by
  rw [← Real.rpow_mul hx, show p * s * (1 / p) = s by field_simp [hp]]
private lemma rpow_inv {x s : ℝ} (hx : 0 ≤ x) (hs : s ≠ 0) : (x ^ s) ^ (1 / s) = x := by
  rw [← Real.rpow_mul hx, mul_one_div_cancel hs, Real.rpow_one]
private lemma ev_Ioo {a : ℝ} (ha : a < 1) : ∀ᶠ s in 𝓝[<] (1 : ℝ), s ∈ Ioo a 1 :=
  eventually_mem_set.2 (Ioo_mem_nhdsLT ha)
private lemma tendsto_nhdsLT_one_of_cont {g : ℝ → ℝ} {L : ℝ} (hc : ContinuousAt g 1)
    (h1 : g 1 = L) : Tendsto g (𝓝[<] 1) (𝓝 L) := h1 ▸ hc.tendsto.mono_left nhdsWithin_le_nhds
private lemma mul_real_le_setIntegral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s t : Set α} (hs : MeasurableSet s) (hμ : μ s ≠ ⊤) (hst : s ⊆ t) {c : ℝ} {g : α → ℝ}
    (hg : IntegrableOn g t μ) (hnn : ∀ᵐ x ∂μ.restrict t, 0 ≤ g x) (hle : ∀ x ∈ s, c ≤ g x) :
    c * μ.real s ≤ ∫ x in t, g x ∂μ :=
  (le_of_eq (by rw [setIntegral_const, smul_eq_mul, mul_comm])).trans ((setIntegral_mono_on
    (integrableOn_const hμ) (hg.mono_set hst) hs hle).trans (setIntegral_mono_set hg hnn
      hst.eventuallySubset))
private lemma mul_real_le_integral {α : Type*} [MeasurableSpace α] {μ : Measure α} {s : Set α}
    (hs : MeasurableSet s) (hμ : μ s ≠ ⊤) {c : ℝ} {g : α → ℝ} (hg : Integrable g μ)
    (hnn : ∀ x, 0 ≤ g x) (hle : ∀ x ∈ s, c ≤ g x) : c * μ.real s ≤ ∫ x, g x ∂μ := by
  simpa only [setIntegral_univ] using mul_real_le_setIntegral hs hμ (subset_univ s)
    hg.integrableOn (.of_forall hnn) hle

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma memLp_value_neg {u : W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume) : MemLp (W1p.value (-u) : E → ℝ) 1 volume :=
  hv1.neg.ae_eq ((W1p.value_neg_ae u).symm.filter_mono (ae_mono (by simp)))
private lemma memLp_gradient_neg {u : W1p (volume : Measure E) ⊤ ∞}
    (hg1 : MemLp (W1p.gradient u : E → E) 1 volume) : MemLp (W1p.gradient (-u) : E → E) 1 volume :=
  hg1.neg.ae_eq <| by
    rw [W1p.gradient_neg]; exact (Lp.coeFn_neg _).symm.filter_mono (ae_mono (by simp))
private lemma integrable_posPart_sub_rpow {u : W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume) {p : ℝ} (hp : 1 ≤ p) (δ : E) (t : ℝ) :
    Integrable (fun x : E ↦
      max (continuousRep u (x + t • δ) - continuousRep u x) 0 ^ p) volume := by
  have hfp := memLp_continuousRep_of_one u hv1
    (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp)
  have h := ((hfp.comp_measurePreserving (measurePreserving_add_right volume (t • δ))).sub
    hfp).pos_part.integrable_norm_rpow (by positivity) ENNReal.ofReal_ne_top
  simp only [ENNReal.toReal_ofReal (zero_lt_one.trans_le hp).le,
    Real.norm_of_nonneg (le_max_right _ _)] at h; exact h.congr (.of_forall fun _ ↦ rfl)
private lemma lintegral_ofReal_posPart_sub_rpow {u : W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume) {p : ℝ} (hp : 1 ≤ p) (δ : E) (t : ℝ) :
    (∫⁻ x : E, ENNReal.ofReal (max (continuousRep u (x + t • δ) -
        continuousRep u x) 0 ^ p)) = ENNReal.ofReal (∫ x : E,
      max (continuousRep u (x + t • δ) - continuousRep u x) 0 ^ p) :=
  (ofReal_integral_eq_lintegral_ofReal (integrable_posPart_sub_rpow hv1 hp δ t)
    (.of_forall fun _ ↦ Real.rpow_nonneg (le_max_right _ _) p)).symm
private lemma measurable_ofReal_posPart_sub_rpow (u : W1p (volume : Measure E) ⊤ ∞)
    (p : ℝ) (δ : E) : Measurable fun x : E ↦
    ENNReal.ofReal (max (continuousRep u (x + δ) - continuousRep u x) 0 ^ p) :=
  let hm := (continuous_continuousRep u).measurable
  ENNReal.measurable_ofReal.comp
    ((((hm.comp (measurable_id.add_const δ)).sub hm).max measurable_const).pow_const p)
private lemma tendsto_const_rpow_one_div_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun p : ℝ ↦ (p * c) ^ (1 / p)) atTop (𝓝 1) := by
  simpa only [Real.rpow_zero, mul_one] using (tendsto_rpow_div.mul ((tendsto_const_nhds
    (x := c)).rpow ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id)
    (Or.inl hc.ne'))).congr' ((eventually_ge_atTop (0 : ℝ)).mono fun _ hp ↦
      (Real.mul_rpow hp hc.le).symm)
private lemma measurable_anisoGagliardoPos {K : Set E} (hK : IsBoundedStarBody K)
    (u : W1p (volume : Measure E) ⊤ ∞) (p α : ℝ) : Measurable fun xy : E × E ↦
    max (continuousRep u xy.1 - continuousRep u xy.2) 0 ^ p /
      (erayGauge K (xy.1 - xy.2)).toReal ^ α :=
  let hm := (continuous_continuousRep u).measurable
  ((((hm.comp measurable_fst).sub (hm.comp measurable_snd)).max measurable_const).pow_const p).div
    ((hK.continuous_erayGauge_ambient.measurable.comp (measurable_fst.sub measurable_snd)).pow_const
      α)

/-! ### 1. Asymmetric uniform upper bounds and pointwise gauge convergence -/

theorem exists_uniform_upper_bound_fracLpPolarPosGauge {u : W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume) (hg1 : MemLp (W1p.gradient u : E → E) 1 volume)
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : ∃ M > 0, ∃ p₀ > 1, ∀ p ≥ p₀, ∀ ξ : sphere (0 : E) 1,
    fracLpPolarPosGauge s p (continuousRep u) ξ.1 ≤ M :=
  let ⟨M, hM, p₀, hp₀, hub⟩ := exists_uniform_upper_bound_fracLpPolarGauge hv1 hg1 hs
  ⟨M, hM, p₀, hp₀, fun p hp ξ ↦
    (fracLpPolarPosGauge_le_fracLpPolarGauge hv1 hg1 hs (hp₀.le.trans hp) ξ.1).trans (hub p hp ξ)⟩
theorem exists_uniform_upper_bound_fracLpPolarNegGauge {u : W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume) (hg1 : MemLp (W1p.gradient u : E → E) 1 volume)
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : ∃ M > 0, ∃ p₀ > 1, ∀ p ≥ p₀, ∀ ξ : sphere (0 : E) 1,
    fracLpPolarNegGauge s p (continuousRep u) ξ.1 ≤ M := by
  simp_rw [fracLpPolarNegGauge_eq_pos_neg, ← continuousRep_neg]
  exact exists_uniform_upper_bound_fracLpPolarPosGauge (memLp_value_neg hv1)
    (memLp_gradient_neg hg1) hs
theorem exists_holder_and_fracLinftyPolarPosGauge_bound (u : W1p (volume : Measure E) ⊤ ∞) :
    ∃ M > 0, (∀ x y : E, ∀ s ∈ Ioo (0 : ℝ) 1,
        |continuousRep u x - continuousRep u y| ≤ M * ‖x - y‖ ^ s) ∧
      (∀ ξ : sphere (0 : E) 1, ∀ s ∈ Ioo (1 / 2 : ℝ) 1,
        fracLinftyPolarPosGauge s (continuousRep u) ξ.1 ≤ 1 + M ^ 2) :=
  let ⟨M, hM, hhold, hlinf⟩ := exists_holder_and_fracLinftyPolarGauge_bound u
  ⟨M, hM, hhold, fun ξ s hs ↦ (fracLinftyPolarPosGauge_le_fracLinftyPolarGauge u
    ⟨by linarith [hs.1], hs.2⟩ ξ.1).trans (hlinf ξ s hs)⟩
theorem exists_holder_and_fracLinftyPolarNegGauge_bound (u : W1p (volume : Measure E) ⊤ ∞) :
    ∃ M > 0, (∀ x y : E, ∀ s ∈ Ioo (0 : ℝ) 1,
        |continuousRep u x - continuousRep u y| ≤ M * ‖x - y‖ ^ s) ∧
      (∀ ξ : sphere (0 : E) 1, ∀ s ∈ Ioo (1 / 2 : ℝ) 1,
        fracLinftyPolarNegGauge s (continuousRep u) ξ.1 ≤ 1 + M ^ 2) :=
  let ⟨M, hM, hhold, hlinf⟩ := exists_holder_and_fracLinftyPolarGauge_bound u
  ⟨M, hM, hhold, fun ξ s hs ↦ (fracLinftyPolarNegGauge_le_fracLinftyPolarGauge u
    ⟨by linarith [hs.1], hs.2⟩ ξ.1).trans (hlinf ξ s hs)⟩
theorem lpPolarPosGauge_le_add {u : W1p (volume : Measure E) ⊤ ∞}
    (hg1 : MemLp (W1p.gradient u : E → E) 1 volume) {p : ℝ} (hp : 1 < p) (ξ : sphere (0 : E) 1) :
    lpPolarPosGauge p u ξ.1 ≤ (eLpNorm (W1p.gradient u : E → E) ⊤ volume).toReal +
      (eLpNorm (W1p.gradient u : E → E) 1 volume).toReal :=
  (lpPolarPosGauge_le_lpPolarGauge hg1 hp.le ξ.1).trans (lpPolarGauge_le_add hg1 hp ξ)
theorem lpPolarNegGauge_le_add {u : W1p (volume : Measure E) ⊤ ∞}
    (hg1 : MemLp (W1p.gradient u : E → E) 1 volume) {p : ℝ} (hp : 1 < p) (ξ : sphere (0 : E) 1) :
    lpPolarNegGauge p u ξ.1 ≤ (eLpNorm (W1p.gradient u : E → E) ⊤ volume).toReal +
      (eLpNorm (W1p.gradient u : E → E) 1 volume).toReal :=
  (lpPolarNegGauge_le_lpPolarGauge hg1 hp.le ξ.1).trans (lpPolarGauge_le_add hg1 hp ξ)

/-- Pointwise convergence $\|\xi\|_{\Pi^{*,s}_{p,\pm} \widetilde{u}} \to
\|\xi\|_{\Pi^{*,s}_{\infty,\pm} \widetilde{u}}$ as $p \to \infty$ for every $\xi \in E$. -/
theorem tendsto_fracLpPolarPosGauge_atTop {u : W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume) (hg1 : MemLp (W1p.gradient u : E → E) 1 volume)
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ξ : E) :
    Tendsto (fun p : ℝ ↦ fracLpPolarPosGauge s p (continuousRep u) ξ) atTop
      (𝓝 (fracLinftyPolarPosGauge s (continuousRep u) ξ)) := by
  set f := continuousRep u; set G := fracLinftyPolarPosGauge s f ξ
  rcases (fracLinftyPolarPosGauge_nonneg s f ξ).eq_or_lt with hG0 | hG_pos
  · rw [show G = 0 from hG0.symm]
    refine tendsto_const_nhds.congr' ((eventually_gt_atTop (1 : ℝ)).mono fun p hp ↦ ?_)
    have hp0 := zero_lt_one.trans hp
    have hq (t : ℝ) (ht : 0 < t) (x : E) : max (f (x + t • ξ) - f x) 0 = 0 := le_antisymm
      (((div_le_iff₀ (Real.rpow_pos_of_pos ht s)).1 ((div_rpow_le_fracLinftyPolarPosGauge_rpow u
        hs x ξ ht).trans_eq (by rw [← hG0, Real.zero_rpow hs.1.ne']))).trans_eq (zero_mul _))
      (le_max_right _ _)
    dsimp only; rw [fracLpPolarPosGauge_def, setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by
      simp [hq t ht, Real.zero_rpow hp0.ne'], mul_zero,
      Real.zero_rpow (one_div_ne_zero (mul_ne_zero hp0.ne' hs.1.ne'))]
  · have hGs_pos := Real.rpow_pos_of_pos hG_pos s; have h1s := sub_pos.2 hs.2
    suffices htend_s : Tendsto (fun p : ℝ ↦ fracLpPolarPosGauge s p f ξ ^ s) atTop (𝓝 (G ^ s)) by
      have hlim := htend_s.rpow (tendsto_const_nhds (x := 1 / s)) (Or.inl hGs_pos.ne')
      rw [rpow_inv hG_pos.le hs.1.ne'] at hlim
      exact hlim.congr' ((eventually_ge_atTop (1 : ℝ)).mono fun p hp ↦ by dsimp only; rw [rpow_inv
        (fracLpPolarPosGauge_nonneg hs.2.le (zero_le_one.trans hp) f ξ) hs.1.ne'])
    set J := ∫ t in Ioi (0 : ℝ), t ^ (-(s + 1)) * ∫ x : E, |f (x + t • ξ) - f x| ∂volume
    have hJ_nn : 0 ≤ J := setIntegral_nonneg measurableSet_Ioi fun _ ht ↦
      mul_nonneg (Real.rpow_nonneg ht.out.le _) (integral_nonneg fun _ ↦ abs_nonneg _)
    have hf1 := memLp_one_iff_integrable.1 (memLp_one_continuousRep u hv1)
    have hub_p (p : ℝ) (hp : 1 < p) : fracLpPolarPosGauge s p f ξ ^ s ≤
        (p * ((1 - s) * (J + 1))) ^ (1 / p) * G ^ (s * (1 - 1 / p)) := by
      have hp0 := zero_lt_one.trans hp; have hgp := fracLpPolarPosGauge_nonneg hs.2.le hp0.le f ξ
      have hi : ∫ t in Ioi (0 : ℝ), t ^ (-(p * s) - 1) *
            ∫ x : E, max (f (x + t • ξ) - f x) 0 ^ p ∂volume ≤ G ^ (s * (p - 1)) * (J + 1) := by
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (by linarith : J ≤ J + 1)
          (Real.rpow_nonneg hG_pos.le _))
        rw [← integral_const_mul]; refine setIntegral_mono_ae_restrict
          (integrableOn_Ioi_rpow_mul_integral_posPart_sub_rpow u hv1 hg1 ξ hp.le hs)
          ((integrableOn_Ioi_rpow_mul_integral_abs_sub u hv1 hg1 ξ hs).const_mul _)
          ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ ?_)
        have hx : ∫ x : E, max (f (x + t • ξ) - f x) 0 ^ p ∂volume ≤
            (G ^ s * t ^ s) ^ (p - 1) * ∫ x : E, |f (x + t • ξ) - f x| ∂volume := by
          rw [← integral_const_mul]; refine integral_mono (integrable_posPart_sub_rpow hv1 hp.le ξ
            t) (((hf1.comp_add_right (t • ξ)).sub hf1).abs.const_mul _) fun x ↦ ?_
          rw [← sub_add_cancel p 1, Real.rpow_add_one' (le_max_right _ _) (by linarith),
            add_sub_cancel_right]
          exact mul_le_mul (Real.rpow_le_rpow (le_max_right _ _) ((div_le_iff₀
            (Real.rpow_pos_of_pos ht s)).1 (div_rpow_le_fracLinftyPolarPosGauge_rpow u hs x ξ ht))
            (sub_nonneg.2 hp.le)) (max_le (le_abs_self _) (abs_nonneg _)) (le_max_right _ _)
            (Real.rpow_nonneg (mul_nonneg hGs_pos.le (Real.rpow_nonneg ht.out.le s)) _)
        refine (mul_le_mul_of_nonneg_left hx (Real.rpow_nonneg ht.out.le _)).trans_eq ?_
        rw [Real.mul_rpow hGs_pos.le (Real.rpow_nonneg ht.out.le s), ← Real.rpow_mul hG_pos.le,
          ← Real.rpow_mul ht.out.le, show t ^ (-(p * s) - 1) * (G ^ (s * (p - 1)) *
            t ^ (s * (p - 1)) * ∫ x : E, |f (x + t • ξ) - f x| ∂volume) = G ^ (s * (p - 1)) *
            ((t ^ (-(p * s) - 1) * t ^ (s * (p - 1))) * ∫ x : E, |f (x + t • ξ) - f x| ∂volume)
          by ring, ← Real.rpow_add ht.out, show -(p * s) - 1 + s * (p - 1) = -(s + 1) by ring]
      have hrt := Real.rpow_le_rpow (Real.rpow_nonneg hgp _) ((fracLpPolarPosGauge_rpow hs hp0 f
        ξ).trans_le (mul_le_mul_of_nonneg_left hi (mul_nonneg hp0.le h1s.le)))
        (one_div_nonneg.2 hp0.le)
      rwa [rpow_mul_inv hgp hp0.ne', show p * (1 - s) * (G ^ (s * (p - 1)) * (J + 1)) =
        p * ((1 - s) * (J + 1)) * G ^ (s * (p - 1)) by ring, Real.mul_rpow (mul_nonneg hp0.le
        (mul_nonneg h1s.le (by linarith))) (Real.rpow_nonneg hG_pos.le _),
        ← Real.rpow_mul hG_pos.le, show s * (p - 1) * (1 / p) = s * (1 - 1 / p) by
        field_simp [hp0.ne']] at hrt
    refine Metric.tendsto_nhds.2 fun η hη ↦ ?_
    have hup_lim : Tendsto (fun p : ℝ ↦ (p * ((1 - s) * (J + 1))) ^ (1 / p) *
        G ^ (s * (1 - 1 / p))) atTop (𝓝 (G ^ s)) := by
      simpa only [one_mul, sub_zero, mul_one, id_eq] using
        (tendsto_const_rpow_one_div_atTop (mul_pos h1s (by linarith))).mul
          ((tendsto_const_nhds (x := G)).rpow ((tendsto_const_nhds (x := s)).mul
            ((tendsto_const_nhds (x := (1 : ℝ))).sub
              ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id))) (Or.inl hG_pos.ne'))
    set ε := min (η / 2) (G ^ s / 2); have hε_pos := lt_min (half_pos hη) (half_pos hGs_pos)
    have hGs_sub : 0 < G ^ s - ε := by linarith [min_le_right (η / 2) (G ^ s / 2)]
    obtain ⟨_, ⟨⟨x₀, t₀⟩, -, rfl⟩, _⟩ := (lt_csSup_iff (bddAbove_fracLinftyPosQuotient u hs ξ)
      (univ_nonempty.image _)).1 (by rw [← fracLinftyPolarPosGauge_rpow hs.1.ne']; linarith :
        G ^ s - ε / 2 < sSup ((fun q : E × {t : ℝ // 0 < t} ↦
          max (f (q.1 + q.2.1 • ξ) - f q.1) 0 / q.2.1 ^ s) '' univ))
    obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := continuousAt_iff.1 (show ContinuousAt (fun q : E × ℝ ↦
        max (f (q.1 + q.2 • ξ) - f q.1) 0 / q.2 ^ s) (x₀, t₀.1) from
      ((((continuous_continuousRep u).comp (continuous_fst.add (continuous_snd.smul
        continuous_const))).sub ((continuous_continuousRep u).comp continuous_fst)).max
        continuous_const).continuousAt.div (continuousAt_snd.rpow continuousAt_const
        (Or.inl t₀.2.ne')) (Real.rpow_pos_of_pos t₀.2 s).ne') (ε / 2) (half_pos hε_pos)
    set δ := min (δ₀ / 2) (t₀.1 / 2); have hδ_pos := lt_min (half_pos hδ₀_pos) (half_pos t₀.2)
    set Vδ := (volume : Measure E).real (ball x₀ δ)
    have hVδ_pos : 0 < Vδ := ENNReal.toReal_pos (isOpen_ball.measure_pos
      (volume : Measure E) (nonempty_ball.2 hδ_pos)).ne' measure_ball_lt_top.ne
    set C_low := (1 - s) * Vδ * (2 * δ / (t₀.1 + δ))
    have hC_low_pos : 0 < C_low := by positivity [add_pos t₀.2 hδ_pos]
    have hlow_p (p : ℝ) (hp : 1 ≤ p) :
        (p * C_low) ^ (1 / p) * (G ^ s - ε) ≤ fracLpPolarPosGauge s p f ξ ^ s := by
      have hp0 := zero_lt_one.trans_le hp
      have hint_p := integrableOn_Ioi_rpow_mul_integral_posPart_sub_rpow u hv1 hg1 ξ hp hs
      have hsub_t : Ioo (t₀.1 - δ) (t₀.1 + δ) ⊆ Ioi (0 : ℝ) :=
        fun _ ht ↦ mem_Ioi.2 (by linarith [ht.1, t₀.2, min_le_right (δ₀ / 2) (t₀.1 / 2)])
      have hint_sub : 2 * δ * ((G ^ s - ε) ^ p * Vδ * (t₀.1 + δ)⁻¹) ≤ ∫ t in Ioi (0 : ℝ),
          t ^ (-(p * s) - 1) * ∫ x : E, max (f (x + t • ξ) - f x) 0 ^ p ∂volume := by
        have hvol : (volume : Measure ℝ).real (Ioo (t₀.1 - δ) (t₀.1 + δ)) = 2 * δ := by
          rw [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]; ring
        rw [mul_comm (2 * δ), ← hvol]
        refine mul_real_le_setIntegral measurableSet_Ioo (by
            rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top) hsub_t hint_p
          ((ae_restrict_mem measurableSet_Ioi).mono fun _ ht ↦ mul_nonneg (Real.rpow_nonneg
            ht.out.le _) (integral_nonneg fun _ ↦ Real.rpow_nonneg (le_max_right _ _) p))
          fun t ht ↦ ?_
        have ht_pos := hsub_t ht
        have hpt_low : (G ^ s - ε) ^ p * Vδ * (t₀.1 + δ)⁻¹ ≤
            t ^ (-(p * s) - 1) * ((G ^ s - ε) ^ p * t ^ (p * s) * Vδ) :=
          (mul_le_mul_of_nonneg_left (inv_anti₀ ht_pos ht.2.le) (mul_nonneg
            (Real.rpow_nonneg hGs_sub.le p) hVδ_pos.le)).trans_eq (by rw [← Real.rpow_neg_one,
            ← show -(p * s) - 1 + p * s = -1 by ring, Real.rpow_add ht_pos]; ring)
        have hball : (G ^ s - ε) ^ p * t ^ (p * s) * Vδ ≤
            ∫ x : E, max (f (x + t • ξ) - f x) 0 ^ p ∂volume :=
          mul_real_le_integral measurableSet_ball measure_ball_lt_top.ne
            (integrable_posPart_sub_rpow hv1 hp ξ t)
            (fun _ ↦ Real.rpow_nonneg (le_max_right _ _) p) fun x hx ↦ by
            have hc := hδ₀ (x := (x, t)) (by
              rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, abs_lt]
              exact ⟨(mem_ball.1 hx).trans <| (min_le_left _ _).trans_lt (half_lt_self hδ₀_pos),
                by linarith [ht.1, min_le_left (δ₀ / 2) (t₀.1 / 2)],
                by linarith [ht.2, min_le_left (δ₀ / 2) (t₀.1 / 2)]⟩)
            rw [Real.dist_eq, abs_lt] at hc; rw [← mul_comm s p, Real.rpow_mul ht_pos.le,
              ← Real.mul_rpow hGs_sub.le (Real.rpow_nonneg ht_pos.le s)]
            exact Real.rpow_le_rpow (mul_nonneg hGs_sub.le (Real.rpow_nonneg ht_pos.le s))
              ((le_div_iff₀ (Real.rpow_pos_of_pos ht_pos s)).1 (by linarith [hc.1])) hp0.le
        exact hpt_low.trans (mul_le_mul_of_nonneg_left hball (Real.rpow_nonneg ht_pos.le _))
      simpa only [rpow_mul_inv (fracLpPolarPosGauge_nonneg hs.2.le hp0.le f ξ) hp0.ne',
        Real.mul_rpow (mul_nonneg hp0.le hC_low_pos.le) (Real.rpow_nonneg hGs_sub.le p),
        ← Real.rpow_mul hGs_sub.le, mul_one_div_cancel hp0.ne', Real.rpow_one] using
        Real.rpow_le_rpow (mul_nonneg (mul_nonneg hp0.le hC_low_pos.le)
          (Real.rpow_nonneg hGs_sub.le p)) ((le_of_eq (by dsimp [C_low]; rw [div_eq_mul_inv]; ring)
          ).trans ((mul_le_mul_of_nonneg_left hint_sub (mul_nonneg hp0.le h1s.le)).trans_eq
            (fracLpPolarPosGauge_rpow hs hp0 f ξ).symm)) (one_div_nonneg.2 hp0.le)
    have hlow_lim : Tendsto (fun p : ℝ ↦ (p * C_low) ^ (1 / p) * (G ^ s - ε)) atTop
        (𝓝 (G ^ s - ε)) := by
      simpa only [one_mul] using
        (tendsto_const_rpow_one_div_atTop hC_low_pos).mul tendsto_const_nhds
    filter_upwards [eventually_gt_atTop (1 : ℝ),
      hup_lim.eventually (Iio_mem_nhds (by linarith : G ^ s < G ^ s + η)),
      hlow_lim.eventually (Ioi_mem_nhds (by
        linarith [min_le_left (η / 2) (G ^ s / 2)] : G ^ s - η < G ^ s - ε))] with p hp1 hup hlo
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hlo.trans_le (hlow_p p hp1.le)], by linarith [(hub_p p hp1).trans_lt hup]⟩
theorem tendsto_fracLpPolarNegGauge_atTop {u : W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume) (hg1 : MemLp (W1p.gradient u : E → E) 1 volume)
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ξ : E) :
    Tendsto (fun p : ℝ ↦ fracLpPolarNegGauge s p (continuousRep u) ξ) atTop
      (𝓝 (fracLinftyPolarNegGauge s (continuousRep u) ξ)) := by
  simp_rw [← fracLpPolarPosGauge_neg, ← fracLinftyPolarPosGauge_neg]
  exact tendsto_fracLpPolarPosGauge_atTop hv1 hg1 hs (-ξ)
theorem tendsto_lpPolarPosGauge_atTop {u : W1p (volume : Measure E) ⊤ ∞}
    (hg1 : MemLp (W1p.gradient u : E → E) 1 volume) (ξ : E) :
    Tendsto (fun p : ℝ ↦ lpPolarPosGauge p u ξ) atTop (𝓝 (linftyPolarPosGauge u ξ)) :=
  (tendsto_toReal_eLpNorm_atTop_of_one_top
    (by simpa only [real_inner_comm] using hg1.const_inner ξ :
      MemLp (fun x : E ↦ ⟪W1p.gradient u x, ξ⟫_ℝ) 1 volume).pos_part.eLpNorm_ne_top
    (memLp_top_posPart_inner_gradient u ξ).eLpNorm_ne_top).congr'
    ((eventually_ge_atTop (1 : ℝ)).mono fun _ hp ↦
      (lpPolarPosGauge_eq_toReal_eLpNorm hg1 hp ξ).symm)
theorem tendsto_lpPolarNegGauge_atTop {u : W1p (volume : Measure E) ⊤ ∞}
    (hg1 : MemLp (W1p.gradient u : E → E) 1 volume) (ξ : E) :
    Tendsto (fun p : ℝ ↦ lpPolarNegGauge p u ξ) atTop (𝓝 (linftyPolarNegGauge u ξ)) := by
  simp_rw [← lpPolarPosGauge_neg, ← linftyPolarPosGauge_neg]
  exact tendsto_lpPolarPosGauge_atTop hg1 (-ξ)

/-- Endpoint convergence $\|\xi\|_{\Pi^{*,s}_{\infty,\pm} \widetilde{u}} \to
\|\xi\|_{\Pi^*_{\infty,\pm} u}$ as $s \to 1^-$ for every $\xi \in E$. -/
theorem tendsto_fracLinftyPolarPosGauge_nhdsLT_one (u : W1p (volume : Measure E) ⊤ ∞) (ξ : E) :
    Tendsto (fun s : ℝ ↦ fracLinftyPolarPosGauge s (continuousRep u) ξ) (𝓝[<] 1)
      (𝓝 (linftyPolarPosGauge u ξ)) := by
  set f := continuousRep u; set L := linftyPolarPosGauge u ξ
  have hL_nn := linftyPolarPosGauge_nonneg u ξ; set B := 2 * ‖W1p.value u‖ + 1
  have hB : 0 < B := by positivity
  have hub_s (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) :
      fracLinftyPolarPosGauge s f ξ ≤ L * B ^ ((1 - s) / s) := by
    have hq_le : fracLinftyPolarPosGauge s f ξ ^ s ≤ L ^ s * B ^ (1 - s) := by
      rw [fracLinftyPolarPosGauge_rpow hs.1.ne']; refine csSup_le (univ_nonempty.image _) ?_
      rintro _ ⟨⟨x, t⟩, -, rfl⟩; set Δ := max (f (x + t.1 • ξ) - f x) 0
      have hΔ_bdd : Δ ≤ B := max_le ((le_abs_self _).trans <| by
        linarith [abs_sub (f (x + t.1 • ξ)) (f x), abs_continuousRep_le u (x + t.1 • ξ),
          abs_continuousRep_le u x]) hB.le
      refine (div_le_iff₀ (Real.rpow_pos_of_pos t.2 s)).2 ?_
      rcases (le_max_right (f (x + t.1 • ξ) - f x) 0).eq_or_lt with h0 | hpos
      · change Δ ≤ _; rw [show Δ = 0 from h0.symm]
        exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hL_nn s) (Real.rpow_nonneg hB.le _))
          (Real.rpow_nonneg t.2.le s)
      · calc Δ = Δ ^ s * Δ ^ (1 - s) := by rw [← Real.rpow_add hpos, add_sub_cancel, Real.rpow_one]
          _ ≤ (t.1 * L) ^ s * B ^ (1 - s) := mul_le_mul (Real.rpow_le_rpow hpos.le
              (max_le (continuousRep_sub_le_essSup u x ξ t.2.le) (mul_nonneg t.2.le hL_nn))
              hs.1.le) (Real.rpow_le_rpow hpos.le hΔ_bdd (sub_nonneg.2 hs.2.le))
              (Real.rpow_nonneg hpos.le _) (Real.rpow_nonneg (mul_nonneg t.2.le hL_nn) s)
          _ = L ^ s * B ^ (1 - s) * t.1 ^ s := by rw [Real.mul_rpow t.2.le hL_nn]; ring
    have hrt := Real.rpow_le_rpow (Real.rpow_nonneg (fracLinftyPolarPosGauge_nonneg s f ξ) s)
      hq_le (one_div_nonneg.2 hs.1.le)
    rwa [rpow_inv (fracLinftyPolarPosGauge_nonneg s f ξ) hs.1.ne',
      Real.mul_rpow (Real.rpow_nonneg hL_nn s) (Real.rpow_nonneg hB.le _),
      rpow_inv hL_nn hs.1.ne', ← Real.rpow_mul hB.le,
      show (1 - s) * (1 / s) = (1 - s) / s by ring] at hrt
  have hup_lim : Tendsto (fun s : ℝ ↦ L * B ^ ((1 - s) / s)) (𝓝[<] 1) (𝓝 L) :=
    tendsto_nhdsLT_one_of_cont (continuousAt_const.mul (continuousAt_const.rpow
      ((continuousAt_const.sub continuousAt_id).div continuousAt_id one_ne_zero) (Or.inl hB.ne')))
      (by simp)
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  have hlow_ev : ∀ᶠ s in 𝓝[<] (1 : ℝ), L - ε < fracLinftyPolarPosGauge s f ξ := by
    rcases lt_or_ge (L - ε) 0 with hneg | _
    · exact .of_forall fun s ↦ hneg.trans_le (fracLinftyPolarPosGauge_nonneg s f ξ)
    · set c := L - ε / 2; have hc_pos : 0 < c := by dsimp [c]; linarith
      set g : E → ℝ := fun x ↦ max ⟪W1p.gradient u x, ξ⟫_ℝ 0
      have hmeas_pos : (volume : Measure E) {x : E | c < g x} ≠ 0 := fun h0 ↦ by
        have hle : eLpNorm g ⊤ volume ≤ ENNReal.ofReal c := (eLpNorm_exponent_top
          (memLp_top_posPart_inner_gradient u ξ).aestronglyMeasurable).trans_le
          (eLpNormEssSup_le_of_ae_bound ((ae_iff.2 (by simpa only [not_le] using h0 :
            (volume : Measure E) {x | ¬g x ≤ c} = 0)).mono fun x hx ↦ by
            rw [Real.norm_of_nonneg (le_max_right _ _)]; exact hx))
        have hL_le : L ≤ c := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
          (ENNReal.toReal_ofReal hc_pos.le); dsimp [c] at hL_le; linarith
      obtain ⟨x₀, hx₀_gt, hdiff, hfd⟩ : ∃ x₀, c < g x₀ ∧ DifferentiableAt ℝ f x₀ ∧
          fderiv ℝ f x₀ = innerSL ℝ (W1p.gradient u x₀) := by
        by_contra! hne; exact hmeas_pos (measure_mono_null (show {x : E | c < g x} ⊆ {x : E |
          ¬(DifferentiableAt ℝ f x ∧ fderiv ℝ f x = innerSL ℝ (W1p.gradient u x))} from
          fun x hx ⟨h1, h2⟩ ↦ hne x hx h1 h2) (ae_iff.1
            ((ae_differentiableAt_continuousRep u).and (fderiv_continuousRep_ae_eq u))))
      have hx₀_inner := (lt_max_iff.1 hx₀_gt).resolve_right hc_pos.not_gt
      have hderiv : HasDerivAt (fun t : ℝ ↦ f (x₀ + t • ξ)) ⟪W1p.gradient u x₀, ξ⟫_ℝ 0 := by
        have hcomp : HasDerivAt (f ∘ fun t : ℝ ↦ x₀ + t • ξ) ⟪W1p.gradient u x₀, ξ⟫_ℝ 0 := by
          simpa only [zero_smul, add_zero, hfd, innerSL_apply_apply, one_smul, id_eq] using
            (by simpa only [zero_smul, add_zero] using hdiff :
              DifferentiableAt ℝ f (x₀ + (0 : ℝ) • ξ)).hasFDerivAt.comp_hasDerivAt 0
              (((hasDerivAt_id (0 : ℝ)).smul_const ξ).const_add x₀)
        exact hcomp
      set a := L - 3 * ε / 4; have ha_pos : 0 < a := by dsimp [a]; linarith
      obtain ⟨t₀, ht₀_pos, ht₀_gt⟩ := (Filter.Eventually.and
        (self_mem_nhdsWithin (s := Ioi (0 : ℝ))) ((hderiv.tendsto_slope_zero_right.congr fun t ↦ by
          simp [smul_eq_mul, div_eq_inv_mul] : Tendsto (fun t : ℝ ↦ (f (x₀ + t • ξ) - f x₀) / t)
          (𝓝[>] 0) (𝓝 ⟪W1p.gradient u x₀, ξ⟫_ℝ)).eventually (Ioi_mem_nhds (by
          dsimp [a, c] at hx₀_inner ⊢; linarith : a < ⟪W1p.gradient u x₀, ξ⟫_ℝ)))).exists
      have hlow_s (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) :
          a ^ (1 / s) * t₀ ^ (1 / s - 1) ≤ fracLinftyPolarPosGauge s f ξ := by
        have hq : a * t₀ ^ (1 - s) ≤ fracLinftyPolarPosGauge s f ξ ^ s :=
          (le_of_eq (by rw [div_eq_mul_inv, ← Real.rpow_neg ht₀_pos.le, mul_assoc,
            ← Real.rpow_one_add' ht₀_pos.le (by linarith [hs.2]), sub_eq_add_neg])).trans <|
          (div_le_div_of_nonneg_right (((lt_div_iff₀ ht₀_pos).1 ht₀_gt).le.trans
            (le_max_left _ 0)) (Real.rpow_nonneg ht₀_pos.le s)).trans
            (div_rpow_le_fracLinftyPolarPosGauge_rpow u hs x₀ ξ ht₀_pos)
        simpa only [rpow_inv (fracLinftyPolarPosGauge_nonneg s f ξ) hs.1.ne',
          Real.mul_rpow ha_pos.le (Real.rpow_nonneg ht₀_pos.le _), ← Real.rpow_mul ht₀_pos.le,
          show (1 - s) * (1 / s) = 1 / s - 1 by field_simp [hs.1.ne']] using
          Real.rpow_le_rpow (mul_nonneg ha_pos.le (Real.rpow_nonneg ht₀_pos.le _)) hq
            (one_div_nonneg.2 hs.1.le)
      have ha_lim : Tendsto (fun s : ℝ ↦ a ^ (1 / s) * t₀ ^ (1 / s - 1)) (𝓝[<] 1) (𝓝 a) :=
        tendsto_nhdsLT_one_of_cont ((continuousAt_const.rpow (continuousAt_const.div continuousAt_id
          one_ne_zero) (Or.inl ha_pos.ne')).mul (continuousAt_const.rpow ((continuousAt_const.div
          continuousAt_id one_ne_zero).sub continuousAt_const) (Or.inl ht₀_pos.ne'))) (by simp)
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one,
        ha_lim.eventually (Ioi_mem_nhds (by dsimp [a]; linarith : L - ε < a))] with s hs hsa
      exact hsa.trans_le (hlow_s s hs)
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one, hlow_ev,
    hup_lim.eventually (Iio_mem_nhds (by linarith : L < L + ε))] with s hs hlo hup
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith [(hub_s s hs).trans_lt hup]⟩
theorem tendsto_fracLinftyPolarNegGauge_nhdsLT_one (u : W1p (volume : Measure E) ⊤ ∞) (ξ : E) :
    Tendsto (fun s : ℝ ↦ fracLinftyPolarNegGauge s (continuousRep u) ξ) (𝓝[<] 1)
      (𝓝 (linftyPolarNegGauge u ξ)) := by
  simp_rw [← fracLinftyPolarPosGauge_neg, ← linftyPolarPosGauge_neg]
  exact tendsto_fracLinftyPolarPosGauge_nhdsLT_one u (-ξ)
theorem tendsto_fracLpPolarPosGauge_nhdsLT_one {u : W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume) (hg1 : MemLp (W1p.gradient u : E → E) 1 volume)
    {p : ℝ} (hp : 1 ≤ p) (ξ : E) :
    Tendsto (fun s : ℝ ↦ fracLpPolarPosGauge s p (continuousRep u) ξ) (𝓝[<] 1)
      (𝓝 (lpPolarPosGauge p u ξ)) :=
  let hp0 := zero_lt_one.trans_le hp
  (tendsto_integral_Ioi_posPart_sub_rpow u hv1 hg1 ξ hp).rpow
    (tendsto_nhdsLT_one_of_cont (continuousAt_const.div (continuousAt_const.mul continuousAt_id)
      (by simp [hp0.ne'])) (by simp)) (Or.inr (one_div_pos.2 hp0))
theorem tendsto_fracLpPolarNegGauge_nhdsLT_one {u : W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume) (hg1 : MemLp (W1p.gradient u : E → E) 1 volume)
    {p : ℝ} (hp : 1 ≤ p) (ξ : E) :
    Tendsto (fun s : ℝ ↦ fracLpPolarNegGauge s p (continuousRep u) ξ) (𝓝[<] 1)
      (𝓝 (lpPolarNegGauge p u ξ)) := by
  simp_rw [← fracLpPolarPosGauge_neg, ← lpPolarPosGauge_neg]
  exact tendsto_fracLpPolarPosGauge_nhdsLT_one hv1 hg1 hp (-ξ)

/-! ### 2. Uniform spherical convergence and lower bounds for asymmetric gauges -/

theorem fracLpPolarPosGauge_rpow_s_add_le {u : W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume) (hg1 : MemLp (W1p.gradient u : E → E) 1 volume)
    {s p : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hp : 1 ≤ p) (ξ η : E) :
    fracLpPolarPosGauge s p (continuousRep u) (ξ + η) ^ s ≤
      fracLpPolarPosGauge s p (continuousRep u) ξ ^ s +
        fracLpPolarPosGauge s p (continuousRep u) η ^ s := by
  set f := continuousRep u; have hp0 := zero_lt_one.trans_le hp
  have hp1s := mul_pos hp0 (sub_pos.2 hs.2)
  have hp_enn : 1 ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  set ν : Measure (ℝ × E) := ((volume : Measure ℝ).restrict (Ioi 0)).prod volume
  set w : ℝ → ℝ := fun t ↦ (p * (1 - s) * max t 0 ^ (-(p * s) - 1)) ^ (1 / p)
  have hw_nn (t : ℝ) : 0 ≤ w t :=
    Real.rpow_nonneg (mul_nonneg hp1s.le (Real.rpow_nonneg (le_max_right t 0) _)) _
  have hf_m := (continuous_continuousRep u).measurable
  set Φ : E → ℝ × E → ℝ := fun δ tx ↦ w tx.1 * max (f (tx.2 + tx.1 • δ) - f tx.2) 0
  have hΦ_m (δ : E) : Measurable (Φ δ) :=
    (((measurable_const.mul ((measurable_id.max measurable_const).pow_const _)).pow_const _).comp
      measurable_fst).mul (((hf_m.comp (measurable_snd.add (measurable_fst.smul_const δ))).sub
        (hf_m.comp measurable_snd)).max measurable_const)
  have hel_eq (δ : E) :
      eLpNorm (Φ δ) (ENNReal.ofReal p) ν = ENNReal.ofReal (fracLpPolarPosGauge s p f δ ^ s) := by
    have hlint : ∫⁻ tx : ℝ × E, ‖Φ δ tx‖ₑ ^ p ∂ν =
        ENNReal.ofReal (fracLpPolarPosGauge s p f δ ^ (p * s)) := by
      rw [lintegral_prod _ (((hΦ_m δ).eNorm).pow_const p).aemeasurable, lintegral_congr_ae
        ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ by
          have hc := mul_nonneg hp1s.le (Real.rpow_nonneg ht.out.le (-(p * s) - 1))
          have hw_p : w t ^ p = p * (1 - s) * t ^ (-(p * s) - 1) := by
            dsimp [w]; rw [max_eq_left ht.out.le, ← Real.rpow_mul hc,
              one_div_mul_cancel hp0.ne', Real.rpow_one]
          simp_rw [show ∀ x : E, ‖Φ δ (t, x)‖ₑ ^ p = ENNReal.ofReal (w t ^ p) *
              ENNReal.ofReal (max (f (x + t • δ) - f x) 0 ^ p) from fun x ↦ by
            dsimp [Φ]; rw [Real.eNorm_of_nonneg (mul_nonneg (hw_nn t) (le_max_right _ _)),
              ← ENNReal.ofReal_rpow_of_nonneg (hw_nn t) hp0.le, ← ENNReal.ofReal_rpow_of_nonneg
              (le_max_right _ _) hp0.le, ← ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
              ← ENNReal.ofReal_mul (hw_nn t)]]
          rw [lintegral_const_mul _ (measurable_ofReal_posPart_sub_rpow u p (t • δ)),
            lintegral_ofReal_posPart_sub_rpow hv1 hp δ t, hw_p,
            ← ENNReal.ofReal_mul hc, mul_assoc]),
        ← ofReal_integral_eq_lintegral_ofReal
          ((integrableOn_Ioi_rpow_mul_integral_posPart_sub_rpow
          u hv1 hg1 δ hp hs).const_mul _) ((ae_restrict_mem measurableSet_Ioi).mono fun _ ht ↦
            mul_nonneg hp1s.le (mul_nonneg (Real.rpow_nonneg ht.out.le _) (integral_nonneg fun _ ↦
              Real.rpow_nonneg (le_max_right _ _) p))),
        integral_const_mul, ← fracLpPolarPosGauge_rpow hs hp0 f δ]
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top
      (hΦ_m δ).aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le, hlint,
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (fracLpPolarPosGauge_nonneg hs.2.le hp0.le f
        δ) _) (one_div_nonneg.2 hp0.le), rpow_mul_inv (fracLpPolarPosGauge_nonneg hs.2.le hp0.le f
        δ) hp0.ne']
  set Ψ : ℝ × E → ℝ := fun tx ↦ Φ ξ (tx.1, tx.2 + tx.1 • η)
  have hΨ_m : Measurable Ψ :=
    (hΦ_m ξ).comp (measurable_fst.prodMk (measurable_snd.add (measurable_fst.smul_const η)))
  have hΨ_el : eLpNorm Ψ (ENNReal.ofReal p) ν = eLpNorm (Φ ξ) (ENNReal.ofReal p) ν := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top
      hΨ_m.aestronglyMeasurable, eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2
      hp0).ne' ENNReal.ofReal_ne_top (hΦ_m ξ).aestronglyMeasurable, lintegral_prod _
      (hΨ_m.eNorm.pow_const _).aemeasurable, lintegral_prod _ ((hΦ_m ξ).eNorm.pow_const _
      ).aemeasurable]
    congr 1; exact lintegral_congr fun t ↦ lintegral_add_right_eq_self
      (fun x : E ↦ ‖Φ ξ (t, x)‖ₑ ^ (ENNReal.ofReal p).toReal) (t • η)
  have hmono : eLpNorm (Φ (ξ + η)) (ENNReal.ofReal p) ν ≤ eLpNorm (Ψ + Φ η) (ENNReal.ofReal p) ν :=
    eLpNorm_mono (hΦ_m (ξ + η)).aestronglyMeasurable fun tx ↦ by
      have hnn (a : ℝ) := mul_nonneg (hw_nn tx.1) (le_max_right a 0)
      rw [Real.norm_of_nonneg (hnn _), Pi.add_apply, Real.norm_of_nonneg (add_nonneg (hnn _)
        (hnn _))]
      dsimp [Φ, Ψ]; rw [← mul_add, show tx.2 + tx.1 • (ξ + η) = (tx.2 + tx.1 • η) + tx.1 • ξ by
        rw [smul_add, ← add_assoc, add_right_comm]]
      have h1 := le_max_left (f ((tx.2 + tx.1 • η) + tx.1 • ξ) - f (tx.2 + tx.1 • η)) 0
      have h2 := le_max_left (f (tx.2 + tx.1 • η) - f tx.2) 0
      exact mul_le_mul_of_nonneg_left (max_le (by linarith)
        (add_nonneg (le_max_right _ _) (le_max_right _ _))) (hw_nn tx.1)
  have hnn (δ : E) := Real.rpow_nonneg (fracLpPolarPosGauge_nonneg hs.2.le hp0.le f δ) s
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (hnn ξ) (hnn η))).1 <| (hel_eq (ξ + η)
    ).symm.trans_le <| (hmono.trans (eLpNorm_add_le hp_enn)).trans_eq
    (by rw [hΨ_el, hel_eq ξ, hel_eq η, ← ENNReal.ofReal_add (hnn ξ) (hnn η)])
theorem fracLpPolarNegGauge_rpow_s_add_le {u : W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume) (hg1 : MemLp (W1p.gradient u : E → E) 1 volume)
    {s p : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hp : 1 ≤ p) (ξ η : E) :
    fracLpPolarNegGauge s p (continuousRep u) (ξ + η) ^ s ≤
      fracLpPolarNegGauge s p (continuousRep u) ξ ^ s +
        fracLpPolarNegGauge s p (continuousRep u) η ^ s := by
  simp_rw [fracLpPolarNegGauge_eq_pos_neg, ← continuousRep_neg]
  exact fracLpPolarPosGauge_rpow_s_add_le (memLp_value_neg hv1) (memLp_gradient_neg hg1) hs hp ξ η
theorem tendstoUniformly_lpPolarPosGauge_sphere_atTop {u : W1p (volume : Measure E) ⊤ ∞}
    (hg1 : MemLp (W1p.gradient u : E → E) 1 volume) :
    TendstoUniformly (fun (p : ℝ) (ξ : sphere (0 : E) 1) ↦ lpPolarPosGauge p u ξ.1)
      (fun ξ ↦ linftyPolarPosGauge u ξ.1) atTop := by
  simpa only [Real.rpow_one] using tendstoUniformly_pow_sphere (Ioi_mem_atTop (1 : ℝ))
    (g := fun ξ : sphere (0 : E) 1 ↦ linftyPolarPosGauge u ξ.1)
    ((continuous_linftyPolarPosGauge u).comp continuous_subtype_val)
    (fun ξ ↦ by simpa only [Real.rpow_one] using tendsto_lpPolarPosGauge_atTop hg1 ξ.1)
    (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) zero_lt_one (fun _ _ ↦ le_rfl)
    (fun p hp ↦ by rw [Real.rpow_one, lpPolarPosGauge_zero (zero_lt_one.trans hp).ne'])
    (fun p _ ↦ lpPolarPosGauge_nonneg p u)
    (fun p hp _ hc ↦ lpPolarPosGauge_smul_pos (zero_lt_one.trans hp) u hc)
    (fun p hp ξ η ↦ by simpa only [Real.rpow_one] using lpPolarPosGauge_add_le hg1 hp.le ξ η)
    (fun p hp u₀ ↦ by simpa only [Real.rpow_one] using lpPolarPosGauge_le_add hg1 hp u₀)
theorem tendstoUniformly_lpPolarNegGauge_sphere_atTop {u : W1p (volume : Measure E) ⊤ ∞}
    (hg1 : MemLp (W1p.gradient u : E → E) 1 volume) :
    TendstoUniformly (fun (p : ℝ) (ξ : sphere (0 : E) 1) ↦ lpPolarNegGauge p u ξ.1)
      (fun ξ ↦ linftyPolarNegGauge u ξ.1) atTop := by
  simp_rw [lpPolarNegGauge_eq_pos_neg, linftyPolarNegGauge_eq_pos_neg]
  exact tendstoUniformly_lpPolarPosGauge_sphere_atTop (memLp_gradient_neg hg1)
theorem exists_uniform_lower_bound_lpPolarPosGauge [Nontrivial E]
    {u : W1p (volume : Measure E) ⊤ ∞} (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume)
    (hg1 : MemLp (W1p.gradient u : E → E) 1 volume) (hu : u ≠ 0) :
    ∃ c₀ > 0, ∃ p₀ > 1, ∀ p ≥ p₀, ∀ ξ : sphere (0 : E) 1, c₀ ≤ lpPolarPosGauge p u ξ.1 := by
  have := compact_sphere (E := E)
  obtain ⟨ξ₀, -, hmin⟩ := isCompact_univ.exists_isMinOn univ_sphere_ne
    ((continuous_linftyPolarPosGauge u).comp continuous_subtype_val).continuousOn
  set m := linftyPolarPosGauge u ξ₀.1; have hm := linftyPolarPosGauge_pos_of_mem_sphere hv1 hu ξ₀
  obtain ⟨P, hP⟩ := (tendstoUniformly_iff.1 (tendstoUniformly_lpPolarPosGauge_sphere_atTop hg1)
    (m / 2) (half_pos hm)).exists_forall_of_atTop
  refine ⟨m / 2, half_pos hm, max P 2, lt_of_lt_of_le one_lt_two (le_max_right _ _),
    fun p hp ξ ↦ ?_⟩
  have hd := hP p ((le_max_left _ _).trans hp) ξ; rw [Real.dist_eq, abs_lt] at hd
  have hle : m ≤ linftyPolarPosGauge u ξ.1 := hmin (mem_univ ξ); linarith
theorem exists_uniform_lower_bound_lpPolarNegGauge [Nontrivial E]
    {u : W1p (volume : Measure E) ⊤ ∞} (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume)
    (hg1 : MemLp (W1p.gradient u : E → E) 1 volume) (hu : u ≠ 0) :
    ∃ c₀ > 0, ∃ p₀ > 1, ∀ p ≥ p₀, ∀ ξ : sphere (0 : E) 1, c₀ ≤ lpPolarNegGauge p u ξ.1 := by
  simp_rw [lpPolarNegGauge_eq_pos_neg]
  exact exists_uniform_lower_bound_lpPolarPosGauge (memLp_value_neg hv1) (memLp_gradient_neg hg1)
    (neg_ne_zero.2 hu)
theorem tendstoUniformly_fracLpPolarPosGauge_rpow_atTop {u : W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume) (hg1 : MemLp (W1p.gradient u : E → E) 1 volume)
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    TendstoUniformly (fun (p : ℝ) (ξ : sphere (0 : E) 1) ↦
        fracLpPolarPosGauge s p (continuousRep u) ξ.1 ^ s)
      (fun ξ ↦ fracLinftyPolarPosGauge s (continuousRep u) ξ.1 ^ s) atTop :=
  let f := continuousRep u
  let ⟨M, hM_pos, p₀, hp₀, hub⟩ := exists_uniform_upper_bound_fracLpPolarPosGauge hv1 hg1 hs
  tendstoUniformly_pow_sphere (Ici_mem_atTop p₀)
    (((continuous_fracLinftyPolarPosGauge u hs).comp continuous_subtype_val).rpow_const
      fun _ ↦ Or.inr hs.1.le)
    (fun ξ ↦ (tendsto_fracLpPolarPosGauge_atTop hv1 hg1 hs ξ.1).rpow_const (Or.inr hs.1.le))
    (Real.rpow_nonneg hM_pos.le s) hs.1 (fun _ _ ↦ le_rfl)
    (fun p hp ↦ by simp [fracLpPolarPosGauge_zero hs.1.ne'
      (zero_lt_one.trans (hp₀.trans_le hp)).ne', Real.zero_rpow hs.1.ne'])
    (fun p hp ↦ fracLpPolarPosGauge_nonneg hs.2.le (zero_lt_one.trans (hp₀.trans_le hp)).le f)
    (fun p hp _ hc ↦ fracLpPolarPosGauge_smul_pos hs (zero_lt_one.trans (hp₀.trans_le hp)) f hc)
    (fun _ hp ↦ fracLpPolarPosGauge_rpow_s_add_le hv1 hg1 hs (hp₀.le.trans hp))
    fun p hp u₀ ↦ Real.rpow_le_rpow
      (fracLpPolarPosGauge_nonneg hs.2.le (zero_lt_one.trans (hp₀.trans_le hp)).le f u₀.1)
      (hub p hp u₀) hs.1.le
theorem tendstoUniformly_fracLpPolarNegGauge_rpow_atTop {u : W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume) (hg1 : MemLp (W1p.gradient u : E → E) 1 volume)
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    TendstoUniformly (fun (p : ℝ) (ξ : sphere (0 : E) 1) ↦
        fracLpPolarNegGauge s p (continuousRep u) ξ.1 ^ s)
      (fun ξ ↦ fracLinftyPolarNegGauge s (continuousRep u) ξ.1 ^ s) atTop := by
  simp_rw [fracLpPolarNegGauge_eq_pos_neg, fracLinftyPolarNegGauge_eq_pos_neg,
    ← continuousRep_neg]
  exact tendstoUniformly_fracLpPolarPosGauge_rpow_atTop (memLp_value_neg hv1)
    (memLp_gradient_neg hg1) hs
theorem tendstoUniformly_fracLinftyPolarPosGauge_rpow_nhdsLT_one
    (u : W1p (volume : Measure E) ⊤ ∞) :
    TendstoUniformly (fun (s : ℝ) (ξ : sphere (0 : E) 1) ↦
        fracLinftyPolarPosGauge s (continuousRep u) ξ.1 ^ s)
      (fun ξ ↦ linftyPolarPosGauge u ξ.1) (𝓝[<] 1) :=
  let f := continuousRep u
  let ⟨M, hM_pos, hM, _⟩ := exists_holder_and_fracLinftyPolarPosGauge_bound u
  tendstoUniformly_pow_sphere (Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1))
    ((continuous_linftyPolarPosGauge u).comp continuous_subtype_val)
    (fun ξ ↦ tendsto_rpow_id_nhdsLT_one (.of_forall fun s ↦ fracLinftyPolarPosGauge_nonneg s f ξ.1)
      (tendsto_fracLinftyPolarPosGauge_nhdsLT_one u ξ.1))
    hM_pos.le (by norm_num : (0 : ℝ) < 1 / 2) (fun _ hs ↦ hs.1.le)
    (fun s hs ↦ by simp [fracLinftyPolarPosGauge_zero (by linarith [hs.1] : s ≠ 0),
      Real.zero_rpow (by linarith [hs.1] : s ≠ 0)])
    (fun s _ ↦ fracLinftyPolarPosGauge_nonneg s f)
    (fun s hs _ hc ↦ fracLinftyPolarPosGauge_smul_pos (by linarith [hs.1]) f hc)
    (fun _ hs ↦ fracLinftyPolarPosGauge_rpow_add_le u ⟨by linarith [hs.1], hs.2⟩)
    fun s hs u₀ ↦ by
      have hs01 : s ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
      rw [fracLinftyPolarPosGauge_rpow hs01.1.ne']; refine csSup_le (univ_nonempty.image _) ?_
      rintro _ ⟨⟨x, t⟩, -, rfl⟩; have hq := hM (x + t.1 • u₀.1) x s hs01
      rw [add_sub_cancel_left, norm_smul, mem_sphere_zero_iff_norm.1 u₀.2, mul_one,
        Real.norm_of_nonneg t.2.le] at hq
      exact (div_le_iff₀ (Real.rpow_pos_of_pos t.2 s)).2
        (max_le ((le_abs_self _).trans hq) (mul_nonneg hM_pos.le (Real.rpow_nonneg t.2.le s)))
theorem tendstoUniformly_fracLinftyPolarNegGauge_rpow_nhdsLT_one
    (u : W1p (volume : Measure E) ⊤ ∞) :
    TendstoUniformly (fun (s : ℝ) (ξ : sphere (0 : E) 1) ↦
        fracLinftyPolarNegGauge s (continuousRep u) ξ.1 ^ s)
      (fun ξ ↦ linftyPolarNegGauge u ξ.1) (𝓝[<] 1) := by
  simp_rw [fracLinftyPolarNegGauge_eq_pos_neg, linftyPolarNegGauge_eq_pos_neg,
    ← continuousRep_neg]
  exact tendstoUniformly_fracLinftyPolarPosGauge_rpow_nhdsLT_one (-u)
theorem tendstoUniformly_fracLpPolarPosGauge_rpow_nhdsLT_one {u : W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume) (hg1 : MemLp (W1p.gradient u : E → E) 1 volume)
    {p : ℝ} (hp : 1 ≤ p) :
    TendstoUniformly (fun (s : ℝ) (ξ : sphere (0 : E) 1) ↦
        fracLpPolarPosGauge s p (continuousRep u) ξ.1 ^ s)
      (fun ξ ↦ lpPolarPosGauge p u ξ.1) (𝓝[<] 1) := by
  set f := continuousRep u; have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hK_nn : 0 ≤ (∫ x : E, ‖W1p.gradient u x‖ ^ p ∂volume +
      2 ^ p * ∫ x : E, |f x| ^ p ∂volume) ^ (1 / p) :=
    Real.rpow_nonneg (add_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
      (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p))) _
  refine tendstoUniformly_pow_sphere (Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1))
    ((continuous_lpPolarPosGauge hg1 hp).comp continuous_subtype_val)
    (fun ξ ↦ tendsto_rpow_id_nhdsLT_one ((ev_Ioo zero_lt_one).mono fun s hs ↦
      fracLpPolarPosGauge_nonneg hs.2.le hp0.le f ξ.1)
      (tendsto_fracLpPolarPosGauge_nhdsLT_one hv1 hg1 hp ξ.1))
    hK_nn (by norm_num : (0 : ℝ) < 1 / 2) (fun _ hs ↦ hs.1.le)
    (fun s hs ↦ by simp [fracLpPolarPosGauge_zero (by linarith [hs.1] : s ≠ 0) hp0.ne',
      Real.zero_rpow (by linarith [hs.1] : s ≠ 0)])
    (fun s hs ↦ fracLpPolarPosGauge_nonneg hs.2.le hp0.le f)
    (fun s hs _ hc ↦ fracLpPolarPosGauge_smul_pos ⟨by linarith [hs.1], hs.2⟩ hp0 f hc)
    (fun _ hs ↦ fracLpPolarPosGauge_rpow_s_add_le hv1 hg1 ⟨by linarith [hs.1], hs.2⟩ hp)
    fun s hs u₀ ↦ by
      have hs01 : s ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
      have hu_unif := mul_integral_Ioi_posPart_sub_rpow_le_uniform u hv1 hg1 hp hs
        (mem_sphere_zero_iff_norm.1 u₀.2).le
      rw [← fracLpPolarPosGauge_rpow hs01 hp0 f u₀.1] at hu_unif
      have hr := Real.rpow_le_rpow
        (Real.rpow_nonneg (fracLpPolarPosGauge_nonneg hs01.2.le hp0.le f u₀.1) _)
        hu_unif (one_div_nonneg.2 hp0.le)
      rwa [rpow_mul_inv (fracLpPolarPosGauge_nonneg hs01.2.le hp0.le f u₀.1) hp0.ne'] at hr
theorem tendstoUniformly_fracLpPolarNegGauge_rpow_nhdsLT_one {u : W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume) (hg1 : MemLp (W1p.gradient u : E → E) 1 volume)
    {p : ℝ} (hp : 1 ≤ p) :
    TendstoUniformly (fun (s : ℝ) (ξ : sphere (0 : E) 1) ↦
        fracLpPolarNegGauge s p (continuousRep u) ξ.1 ^ s)
      (fun ξ ↦ lpPolarNegGauge p u ξ.1) (𝓝[<] 1) := by
  simp_rw [fracLpPolarNegGauge_eq_pos_neg, lpPolarNegGauge_eq_pos_neg, ← continuousRep_neg]
  exact tendstoUniformly_fracLpPolarPosGauge_rpow_nhdsLT_one (memLp_value_neg hv1)
    (memLp_gradient_neg hg1) hp
theorem exists_uniform_bounds_fracLpPolarPosGauge_nhdsLT_one [Nontrivial E]
    {u : W1p (volume : Measure E) ⊤ ∞} (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume)
    (hg1 : MemLp (W1p.gradient u : E → E) 1 volume) (hu : u ≠ 0) {p : ℝ} (hp : 1 ≤ p) :
    ∃ c₀ > 0, ∃ M₀ > 0, ∀ᶠ s in 𝓝[<] (1 : ℝ), ∀ ξ : sphere (0 : E) 1,
      c₀ ≤ fracLpPolarPosGauge s p (continuousRep u) ξ.1 ∧
        fracLpPolarPosGauge s p (continuousRep u) ξ.1 ≤ M₀ := by
  set f := continuousRep u; have hp0 : 0 < p := zero_lt_one.trans_le hp
  have := compact_sphere (E := E)
  have hcont : Continuous fun ξ : sphere (0 : E) 1 ↦ lpPolarPosGauge p u ξ.1 :=
    (continuous_lpPolarPosGauge hg1 hp).comp continuous_subtype_val
  obtain ⟨ξ_min, -, hmin⟩ := isCompact_univ.exists_isMinOn univ_sphere_ne hcont.continuousOn
  obtain ⟨ξ_max, -, hmax⟩ := isCompact_univ.exists_isMaxOn univ_sphere_ne hcont.continuousOn
  set m := lpPolarPosGauge p u ξ_min.1; set M := lpPolarPosGauge p u ξ_max.1 + 1
  have hm := lpPolarPosGauge_pos_of_mem_sphere hv1 hg1 hu hp ξ_min
  have hc_pos := lt_min (half_pos hm) zero_lt_one
  refine ⟨min (m / 2) 1 ^ (2 : ℝ), Real.rpow_pos_of_pos hc_pos 2, (M + m / 2) ^ (2 : ℝ),
    Real.rpow_pos_of_pos (by linarith [lpPolarPosGauge_nonneg p u ξ_max.1]) 2, ?_⟩
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1),
    tendstoUniformly_iff.1 (tendstoUniformly_fracLpPolarPosGauge_rpow_nhdsLT_one hv1 hg1 hp)
      (m / 2) (half_pos hm)] with s hs hd ξ
  have hs01 : s ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
  have hdist := hd ξ; rw [Real.dist_eq, abs_lt] at hdist
  have hmin_le : m ≤ lpPolarPosGauge p u ξ.1 := hmin (mem_univ ξ)
  have hmax_le : lpPolarPosGauge p u ξ.1 ≤ lpPolarPosGauge p u ξ_max.1 := hmax (mem_univ ξ)
  have hexp_le2 : 1 / s ≤ 2 := (div_le_iff₀ hs01.1).2 (by linarith [hs.1])
  rw [← rpow_inv (fracLpPolarPosGauge_nonneg hs01.2.le hp0.le f ξ.1) hs01.1.ne']
  exact ⟨(Real.rpow_le_rpow_of_exponent_ge hc_pos (min_le_right _ _) hexp_le2).trans
      (Real.rpow_le_rpow hc_pos.le (by linarith [min_le_left (m / 2) 1])
        (one_div_nonneg.2 hs01.1.le)),
    (Real.rpow_le_rpow (Real.rpow_nonneg (fracLpPolarPosGauge_nonneg hs01.2.le hp0.le f ξ.1) s)
      (by dsimp [M]; linarith) (one_div_nonneg.2 hs01.1.le)).trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith [lpPolarPosGauge_nonneg p u ξ_max.1])
        hexp_le2)⟩
theorem exists_uniform_bounds_fracLpPolarNegGauge_nhdsLT_one [Nontrivial E]
    {u : W1p (volume : Measure E) ⊤ ∞} (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume)
    (hg1 : MemLp (W1p.gradient u : E → E) 1 volume) (hu : u ≠ 0) {p : ℝ} (hp : 1 ≤ p) :
    ∃ c₀ > 0, ∃ M₀ > 0, ∀ᶠ s in 𝓝[<] (1 : ℝ), ∀ ξ : sphere (0 : E) 1,
      c₀ ≤ fracLpPolarNegGauge s p (continuousRep u) ξ.1 ∧
        fracLpPolarNegGauge s p (continuousRep u) ξ.1 ≤ M₀ := by
  simp_rw [fracLpPolarNegGauge_eq_pos_neg, ← continuousRep_neg]
  exact exists_uniform_bounds_fracLpPolarPosGauge_nhdsLT_one (memLp_value_neg hv1)
    (memLp_gradient_neg hg1) (neg_ne_zero.2 hu) hp

/-! ### 3. Asymmetric anisotropic Gagliardo-to-dual-mixed-volume identities -/

/-- **Asymmetric Gagliardo-to-dual-mixed-volume identities** (`\eqref{PS-frac}`). -/
theorem lintegral_anisoGagliardoPos_eq_starDualMixedVolume [Nontrivial E] {K : Set E}
    (hK : IsBoundedStarBody K) {s p : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hp : 1 ≤ p)
    {u : W1p (volume : Measure E) ⊤ ∞} (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume)
    (hg1 : MemLp (W1p.gradient u : E → E) 1 volume) :
    (∫⁻ x : E, ∫⁻ y : E, ENNReal.ofReal
        (max (continuousRep u x - continuousRep u y) 0 ^ p /
          (erayGauge K (x - y)).toReal ^ ((Module.finrank ℝ E : ℝ) + p * s))) =
      ENNReal.ofReal (((Module.finrank ℝ E : ℝ) / (p * (1 - s))) *
        starDualMixedVolume (-(p * s)) K (fracLpPolarPosBody s p (continuousRep u))) := by
  set f := continuousRep u; set n := Module.finrank ℝ E; set α := (n : ℝ) + p * s
  have hn_pos : 0 < n := Module.finrank_pos; have hp0 := zero_lt_one.trans_le hp
  have hp1s := mul_pos hp0 (sub_pos.2 hs.2)
  have hf_m := (continuous_continuousRep u).measurable
  have hm_xy : Measurable fun x : E × E ↦ ENNReal.ofReal
      (max (f x.1 - f x.2) 0 ^ p / (erayGauge K (x.1 - x.2)).toReal ^ α) :=
    ENNReal.measurable_ofReal.comp (measurable_anisoGagliardoPos hK u p α)
  have hm_yz : Measurable fun yz : E × E ↦ ENNReal.ofReal
      (max (f (yz.1 + yz.2) - f yz.1) 0 ^ p / (erayGauge K yz.2).toReal ^ α) :=
    ENNReal.measurable_ofReal.comp ((((((hf_m.comp (measurable_fst.add measurable_snd)).sub
      (hf_m.comp measurable_fst)).max measurable_const).pow_const p)).div
      ((hK.continuous_erayGauge_ambient.measurable.comp measurable_snd).pow_const α))
  rw [lintegral_lintegral_swap hm_xy.aemeasurable]
  simp_rw [fun y : E ↦ (by
    rw [← lintegral_add_right_eq_self (fun x : E ↦ ENNReal.ofReal
      (max (f x - f y) 0 ^ p / (erayGauge K (x - y)).toReal ^ α)) y]
    exact lintegral_congr fun z ↦ by rw [add_sub_cancel_right, add_comm z y] :
    (∫⁻ x : E, ENNReal.ofReal (max (f x - f y) 0 ^ p / (erayGauge K (x - y)).toReal ^ α)) =
      ∫⁻ z : E, ENNReal.ofReal (max (f (y + z) - f y) 0 ^ p / (erayGauge K z).toReal ^ α))]
  rw [lintegral_lintegral_swap hm_yz.aemeasurable]
  set H : E → ℝ≥0∞ := fun z ↦
    ∫⁻ y : E, ENNReal.ofReal (max (f (y + z) - f y) 0 ^ p / (erayGauge K z).toReal ^ α)
  change ∫⁻ z : E, H z = _
  rw [TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hm_yz.lintegral_prod_left']
  have hray (ξ : sphere (0 : E) 1) :
      (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (Module.finrank ℝ E - 1)) * H (t • ξ.1)) =
        ENNReal.ofReal ((p * (1 - s))⁻¹ *
          ((erayGauge K ξ.1).toReal ^ (-α) * fracLpPolarPosGauge s p f ξ.1 ^ (p * s))) := by
    have hgK := hK.toReal_erayGauge_pos (ne_zero_of_mem_sphere ξ.2)
    have hint_t := integrableOn_Ioi_rpow_mul_integral_posPart_sub_rpow u hv1 hg1 ξ.1 hp hs
    have hae_t : AEMeasurable (fun t : ℝ ↦ ENNReal.ofReal
        (t ^ (-(p * s) - 1) * ∫ y : E, max (f (y + t • ξ.1) - f y) 0 ^ p ∂volume))
        ((volume : Measure ℝ).restrict (Ioi 0)) :=
      ENNReal.measurable_ofReal.comp_aemeasurable hint_t.aestronglyMeasurable.aemeasurable
    rw [setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
        have ht0 : 0 < t := ht; have hden := Real.rpow_pos_of_pos (mul_pos ht0 hgK) α
        have hH : H (t • ξ.1) = ENNReal.ofReal (((t * (erayGauge K ξ.1).toReal) ^ α)⁻¹) *
            ENNReal.ofReal (∫ y : E, max (f (y + t • ξ.1) - f y) 0 ^ p ∂volume) := by
          dsimp [H]; simp_rw [toReal_erayGauge_smul_pos K ht0 ξ.1, div_eq_inv_mul,
            ENNReal.ofReal_mul (inv_nonneg.2 hden.le)]
          rw [lintegral_const_mul _ (measurable_ofReal_posPart_sub_rpow u p (t • ξ.1)),
            lintegral_ofReal_posPart_sub_rpow hv1 hp ξ.1 t]
        have hrad : t ^ (n - 1) * ((t * (erayGauge K ξ.1).toReal) ^ α)⁻¹ =
            (erayGauge K ξ.1).toReal ^ (-α) * t ^ (-(p * s) - 1) := by
          rw [Real.mul_rpow ht0.le hgK.le, mul_inv, ← Real.rpow_neg ht0.le,
            ← Real.rpow_neg hgK.le, ← Real.rpow_natCast t (n - 1), Nat.cast_sub hn_pos,
            Nat.cast_one, show t ^ ((n : ℝ) - 1) * (t ^ (-α) * (erayGauge K ξ.1).toReal ^ (-α)) =
              (erayGauge K ξ.1).toReal ^ (-α) * (t ^ ((n : ℝ) - 1) * t ^ (-α)) by ring,
            ← Real.rpow_add ht0, show (n : ℝ) - 1 + -α = -(p * s) - 1 by dsimp [α]; ring]
        change ENNReal.ofReal (t ^ (n - 1)) * H (t • ξ.1) = ENNReal.ofReal ((erayGauge K
          ξ.1).toReal ^ (-α)) * ENNReal.ofReal (t ^ (-(p * s) - 1) *
            ∫ y : E, max (f (y + t • ξ.1) - f y) 0 ^ p ∂volume)
        rw [hH, ← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg ht0.le _), hrad,
          ENNReal.ofReal_mul (Real.rpow_nonneg hgK.le _), mul_assoc,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg ht0.le _)],
      lintegral_const_mul'' _ hae_t,
      ← ofReal_integral_eq_lintegral_ofReal hint_t ((ae_restrict_mem measurableSet_Ioi).mono
        fun _ ht ↦ mul_nonneg (Real.rpow_nonneg ht.out.le _)
          (integral_nonneg fun _ ↦ Real.rpow_nonneg (le_max_right _ _) p)),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hgK.le _)]
    congr 1; rw [← inv_mul_cancel_left₀ hp1s.ne' (∫ t in Ioi (0 : ℝ), t ^ (-(p * s) - 1) *
      ∫ y : E, max (f (y + t • ξ.1) - f y) 0 ^ p ∂volume), ← fracLpPolarPosGauge_rpow hs hp0 f ξ.1]
    ring
  have := compact_sphere (E := E)
  have hψ_cont : Continuous fun ξ : sphere (0 : E) 1 ↦ (p * (1 - s))⁻¹ *
      ((erayGauge K ξ.1).toReal ^ (-α) * fracLpPolarPosGauge s p f ξ.1 ^ (p * s)) :=
    continuous_const.mul ((hK.continuous_erayGauge.rpow_const fun ξ ↦
      Or.inl (hK.toReal_erayGauge_pos (ne_zero_of_mem_sphere ξ.2)).ne').mul
      (((continuous_fracLpPolarPosGauge hv1 hg1 hs hp).comp continuous_subtype_val).rpow_const
        fun _ ↦ Or.inr (mul_pos hp0 hs.1).le))
  rw [lintegral_congr hray, ← ofReal_integral_eq_lintegral_ofReal
    (hψ_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (.of_forall fun ξ ↦ mul_nonneg (inv_nonneg.2 hp1s.le) (mul_nonneg
      (Real.rpow_nonneg ENNReal.toReal_nonneg _)
      (Real.rpow_nonneg (fracLpPolarPosGauge_nonneg hs.2.le hp0.le f ξ.1) _)))]
  congr 1; rw [integral_const_mul, Convex.starDualMixedVolume_def,
    show (fun ξ : sphere (0 : E) 1 ↦ (erayGauge K ξ.1).toReal ^ (-α) *
        fracLpPolarPosGauge s p f ξ.1 ^ (p * s)) = fun ξ : sphere (0 : E) 1 ↦
      (erayGauge K ξ.1).toReal ^ (-(n : ℝ) + -(p * s)) *
        (erayGauge (fracLpPolarPosBody s p f) ξ.1).toReal ^ (- -(p * s)) from
      funext fun ξ ↦ by rw [toReal_erayGauge_fracLpPolarPosBody hs hp0 f ξ.1, neg_neg,
        show -α = -(n : ℝ) + -(p * s) by dsimp [α]; ring]]
  have hn_ne : (Module.finrank ℝ E : ℝ) ≠ 0 := (Nat.cast_pos.2 hn_pos).ne'
  dsimp only [n]; field_simp [hn_ne, hp1s.ne']
theorem lintegral_anisoGagliardoNeg_eq_starDualMixedVolume [Nontrivial E] {K : Set E}
    (hK : IsBoundedStarBody K) {s p : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hp : 1 ≤ p)
    {u : W1p (volume : Measure E) ⊤ ∞} (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume)
    (hg1 : MemLp (W1p.gradient u : E → E) 1 volume) :
    (∫⁻ x : E, ∫⁻ y : E, ENNReal.ofReal
        (max (-(continuousRep u x - continuousRep u y)) 0 ^ p /
          (erayGauge K (x - y)).toReal ^ ((Module.finrank ℝ E : ℝ) + p * s))) =
      ENNReal.ofReal (((Module.finrank ℝ E : ℝ) / (p * (1 - s))) *
        starDualMixedVolume (-(p * s)) K (fracLpPolarNegBody s p (continuousRep u))) := by
  have h := lintegral_anisoGagliardoPos_eq_starDualMixedVolume hK hs hp
    (memLp_value_neg hv1) (memLp_gradient_neg hg1)
  rw [continuousRep_neg, ← fracLpPolarNegBody_eq_pos_neg] at h
  simpa only [Pi.neg_apply, neg_sub_neg, neg_sub] using h
theorem integrable_anisoGagliardoPos [Nontrivial E] {K : Set E} (hK : IsBoundedStarBody K)
    {s p : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hp : 1 ≤ p) {u : W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume) (hg1 : MemLp (W1p.gradient u : E → E) 1 volume) :
    Integrable (fun xy : E × E ↦
        max (continuousRep u xy.1 - continuousRep u xy.2) 0 ^ p /
          (erayGauge K (xy.1 - xy.2)).toReal ^ ((Module.finrank ℝ E : ℝ) + p * s))
      ((volume : Measure E).prod (volume : Measure E)) := by
  have hm := measurable_anisoGagliardoPos hK u p ((Module.finrank ℝ E : ℝ) + p * s)
  have hm_of : Measurable fun xy : E × E ↦ ENNReal.ofReal
      (max (continuousRep u xy.1 - continuousRep u xy.2) 0 ^ p /
        (erayGauge K (xy.1 - xy.2)).toReal ^ ((Module.finrank ℝ E : ℝ) + p * s)) :=
    ENNReal.measurable_ofReal.comp hm
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ div_nonneg
      (Real.rpow_nonneg (le_max_right _ _) p) (Real.rpow_nonneg ENNReal.toReal_nonneg _)),
    lintegral_prod _ hm_of.aemeasurable,
    lintegral_anisoGagliardoPos_eq_starDualMixedVolume hK hs hp hv1 hg1]
  exact ENNReal.ofReal_lt_top
theorem integrable_anisoGagliardoNeg [Nontrivial E] {K : Set E} (hK : IsBoundedStarBody K)
    {s p : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hp : 1 ≤ p) {u : W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume) (hg1 : MemLp (W1p.gradient u : E → E) 1 volume) :
    Integrable (fun xy : E × E ↦
        max (-(continuousRep u xy.1 - continuousRep u xy.2)) 0 ^ p /
          (erayGauge K (xy.1 - xy.2)).toReal ^ ((Module.finrank ℝ E : ℝ) + p * s))
      ((volume : Measure E).prod (volume : Measure E)) := by
  have h := integrable_anisoGagliardoPos hK hs hp (memLp_value_neg hv1) (memLp_gradient_neg hg1)
  rw [continuousRep_neg] at h; simpa only [Pi.neg_apply, neg_sub_neg, neg_sub] using h
theorem integral_anisoGagliardoPos_eq_starDualMixedVolume [Nontrivial E] {K : Set E}
    (hK : IsBoundedStarBody K) {s p : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hp : 1 ≤ p)
    {u : W1p (volume : Measure E) ⊤ ∞} (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume)
    (hg1 : MemLp (W1p.gradient u : E → E) 1 volume) :
    (∫ x : E, ∫ y : E, max (continuousRep u x - continuousRep u y) 0 ^ p /
        (erayGauge K (x - y)).toReal ^ ((Module.finrank ℝ E : ℝ) + p * s) ∂volume ∂volume) =
      ((Module.finrank ℝ E : ℝ) / (p * (1 - s))) *
        starDualMixedVolume (-(p * s)) K (fracLpPolarPosBody s p (continuousRep u)) := by
  have hint := integrable_anisoGagliardoPos hK hs hp hv1 hg1
  have hm_of : Measurable fun xy : E × E ↦ ENNReal.ofReal
      (max (continuousRep u xy.1 - continuousRep u xy.2) 0 ^ p /
        (erayGauge K (xy.1 - xy.2)).toReal ^ ((Module.finrank ℝ E : ℝ) + p * s)) :=
    ENNReal.measurable_ofReal.comp (measurable_anisoGagliardoPos hK u p _)
  rw [← integral_prod _ hint, integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ div_nonneg
    (Real.rpow_nonneg (le_max_right _ _) p) (Real.rpow_nonneg ENNReal.toReal_nonneg _)) hint.1,
    lintegral_prod _ hm_of.aemeasurable,
    lintegral_anisoGagliardoPos_eq_starDualMixedVolume hK hs hp hv1 hg1,
    ENNReal.toReal_ofReal (mul_nonneg (div_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (zero_le_one.trans hp) (sub_nonneg.2 hs.2.le)))
      (Convex.starDualMixedVolume_nonneg _ _ _))]
theorem integral_anisoGagliardoNeg_eq_starDualMixedVolume [Nontrivial E] {K : Set E}
    (hK : IsBoundedStarBody K) {s p : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hp : 1 ≤ p)
    {u : W1p (volume : Measure E) ⊤ ∞} (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume)
    (hg1 : MemLp (W1p.gradient u : E → E) 1 volume) :
    (∫ x : E, ∫ y : E, max (-(continuousRep u x - continuousRep u y)) 0 ^ p /
        (erayGauge K (x - y)).toReal ^ ((Module.finrank ℝ E : ℝ) + p * s) ∂volume ∂volume) =
      ((Module.finrank ℝ E : ℝ) / (p * (1 - s))) *
        starDualMixedVolume (-(p * s)) K (fracLpPolarNegBody s p (continuousRep u)) := by
  have h := integral_anisoGagliardoPos_eq_starDualMixedVolume hK hs hp
    (memLp_value_neg hv1) (memLp_gradient_neg hg1)
  rw [continuousRep_neg, ← fracLpPolarNegBody_eq_pos_neg] at h
  simpa only [Pi.neg_apply, neg_sub_neg, neg_sub] using h

/-! ### 4. Proposition 5.3: Volume and dual mixed volume asymptotics -/

private def VolDmvLimits {ι : Type*} (Lfam : ι → Set E) (L : Set E) (l : Filter ι) : Prop :=
  Tendsto (fun i ↦ (volume : Measure E).real (Lfam i)) l (𝓝 ((volume : Measure E).real L)) ∧
    ∀ {K : Set E} {q : ℝ}, ((IsStarSetBody K ∧ (Module.finrank ℝ E : ℝ) < q) ∨
        (IsBoundedStarBody K ∧ q < (Module.finrank ℝ E : ℝ) ∧ q ≠ 0)) →
      Tendsto (fun i ↦ starDualMixedVolume q K (Lfam i)) l (𝓝 (starDualMixedVolume q K L))
private lemma tendsto_vol_and_dmv {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (Lfam : ι → Set E) (L : Set E) (gfam : ι → E → ℝ) (g : E → ℝ) (hL : IsBoundedStarBody L)
    (hLfam : ∀ᶠ i in l, IsBoundedStarBody (Lfam i))
    (hsub : Subsingleton E → L = univ ∧ ∀ᶠ i in l, Lfam i = univ)
    (hgf : ∀ᶠ i in l, ∀ ξ : sphere (0 : E) 1, (erayGauge (Lfam i) ξ.1).toReal = gfam i ξ.1)
    (hg : ∀ ξ : sphere (0 : E) 1, (erayGauge L ξ.1).toReal = g ξ.1)
    (hbds : Nontrivial E → ∃ c > 0, ∃ M > 0, ∀ᶠ i in l, ∀ ξ : sphere (0 : E) 1,
      c ≤ gfam i ξ.1 ∧ gfam i ξ.1 ≤ M)
    (hlim : ∀ ξ : sphere (0 : E) 1, Tendsto (fun i ↦ gfam i ξ.1) l (𝓝 (g ξ.1))) :
    VolDmvLimits Lfam L l :=
  let hlo := fun hnt ↦ let ⟨c, hc, _, _, h⟩ := hbds hnt; ⟨c, hc, h.mono fun _ hi ξ ↦ (hi ξ).1⟩
  ⟨tendsto_volume_of_polar hL hLfam hsub hgf hg hlo hlim, fun hKq ↦ hKq.elim
    (fun ⟨hK, hq⟩ ↦ tendsto_dmv_gt_of_polar hK hq hL hLfam hgf hg hlo hlim)
    (fun ⟨hK, hq, _⟩ ↦ tendsto_dmv_lt_of_polar hK hq hL hLfam hgf hg hbds hlim)⟩
private lemma fracLpPos_atTop_limits {u : W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume) (hg1 : MemLp (W1p.gradient u : E → E) 1 volume)
    (hu : u ≠ 0) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    VolDmvLimits (fun p : ℝ ↦ fracLpPolarPosBody s p (continuousRep u))
      (fracLinftyPolarPosBody s (continuousRep u)) atTop :=
  let f := continuousRep u
  tendsto_vol_and_dmv _ _ (fun p ↦ fracLpPolarPosGauge s p f) (fracLinftyPolarPosGauge s f)
    (isBoundedStarBody_fracLinftyPolarPosBody hv1 hu hs)
    ((eventually_ge_atTop (1 : ℝ)).mono fun _ hp ↦ isBoundedStarBody_fracLpPolarPosBody hv1 hg1 hu
      hs hp) (fun _ ↦ ⟨polar_univ_sub (fracLinftyPolarPosGauge_zero hs.1.ne' f),
      (eventually_gt_atTop (0 : ℝ)).mono fun _ hp ↦
        polar_univ_sub (fracLpPolarPosGauge_zero hs.1.ne' hp.ne' f)⟩)
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ hp ξ ↦ toReal_erayGauge_fracLpPolarPosBody hs hp f
      ξ.1) (fun ξ ↦ toReal_erayGauge_fracLinftyPolarPosBody hs.1 f ξ.1)
    (fun _ ↦ let ⟨c₀, hc₀, p₁, _, hlo⟩ :=
      exists_uniform_lower_bound_fracLpPolarPosGauge hv1 hg1 hu hs
      let ⟨M₀, hM₀, p₂, _, hhi⟩ := exists_uniform_upper_bound_fracLpPolarPosGauge hv1 hg1 hs
      ⟨c₀, hc₀, M₀, hM₀, (eventually_ge_atTop (max p₁ p₂)).mono fun p hp ξ ↦
        ⟨hlo p ((le_max_left _ _).trans hp) ξ, hhi p ((le_max_right _ _).trans hp) ξ⟩⟩)
    (fun ξ ↦ tendsto_fracLpPolarPosGauge_atTop hv1 hg1 hs ξ.1)
private lemma lpPos_atTop_limits {u : W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume) (hg1 : MemLp (W1p.gradient u : E → E) 1 volume)
    (hu : u ≠ 0) : VolDmvLimits (fun p : ℝ ↦ lpPolarPosBody p u) (linftyPolarPosBody u) atTop :=
  tendsto_vol_and_dmv _ _ (fun p ↦ lpPolarPosGauge p u) (linftyPolarPosGauge u)
    (isBoundedStarBody_linftyPolarPosBody hv1 hu)
    ((eventually_ge_atTop (1 : ℝ)).mono fun _ hp ↦ isBoundedStarBody_lpPolarPosBody hv1 hg1 hu hp)
    (fun _ ↦ ⟨polar_univ_sub (linftyPolarPosGauge_zero u),
      (eventually_gt_atTop (0 : ℝ)).mono fun _ hp ↦ polar_univ_sub (lpPolarPosGauge_zero hp.ne' u)⟩)
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ hp ξ ↦ toReal_erayGauge_lpPolarPosBody hp u ξ.1)
    (fun ξ ↦ toReal_erayGauge_linftyPolarPosBody u ξ.1)
    (fun _ ↦ let ⟨c₀, hc₀, p₀, hp₀, hlo⟩ := exists_uniform_lower_bound_lpPolarPosGauge hv1 hg1 hu
      let M₀ := (eLpNorm (W1p.gradient u : E → E) ⊤ volume).toReal +
        (eLpNorm (W1p.gradient u : E → E) 1 volume).toReal + 1
      ⟨c₀, hc₀, M₀, by positivity, (eventually_ge_atTop p₀).mono fun p hp ξ ↦
        ⟨hlo p hp ξ, (lpPolarPosGauge_le_add hg1 (hp₀.trans_le hp) ξ).trans (by linarith)⟩⟩)
    (fun ξ ↦ tendsto_lpPolarPosGauge_atTop hg1 ξ.1)
private lemma fracLinftyPos_nhds_limits {u : W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume) (hu : u ≠ 0) :
    VolDmvLimits (fun s : ℝ ↦ fracLinftyPolarPosBody s (continuousRep u))
      (linftyPolarPosBody u) (𝓝[<] 1) :=
  let f := continuousRep u
  tendsto_vol_and_dmv _ _ (fun s ↦ fracLinftyPolarPosGauge s f) (linftyPolarPosGauge u)
    (isBoundedStarBody_linftyPolarPosBody hv1 hu)
    ((ev_Ioo zero_lt_one).mono fun _ hs ↦ isBoundedStarBody_fracLinftyPolarPosBody hv1 hu hs)
    (fun _ ↦ ⟨polar_univ_sub (linftyPolarPosGauge_zero u), (ev_Ioo zero_lt_one).mono fun _ hs ↦
      polar_univ_sub (fracLinftyPolarPosGauge_zero hs.1.ne' f)⟩)
    ((ev_Ioo zero_lt_one).mono fun _ hs ξ ↦ toReal_erayGauge_fracLinftyPolarPosBody hs.1 f ξ.1)
    (fun ξ ↦ toReal_erayGauge_linftyPolarPosBody u ξ.1)
    (fun _ ↦ let ⟨c₀, hc₀, _, hs₀, hlo⟩ := exists_uniform_lower_bound_fracLinftyPolarPosGauge hv1 hu
      let ⟨M, _, _, hub⟩ := exists_holder_and_fracLinftyPolarPosGauge_bound u
      ⟨c₀, hc₀, 1 + M ^ 2, by positivity,
        (ev_Ioo (max_lt hs₀.2 (by norm_num : (1 / 2 : ℝ) < 1))).mono fun s hs ξ ↦
          ⟨hlo s ⟨(le_max_left _ _).trans_lt hs.1, hs.2⟩ ξ,
            hub ξ s ⟨(le_max_right _ _).trans_lt hs.1, hs.2⟩⟩⟩)
    (fun ξ ↦ tendsto_fracLinftyPolarPosGauge_nhdsLT_one u ξ.1)

/-- **Proposition 5.3**: volume and dual mixed volume asymptotics (`\label{prop.lim.pm}`). -/
theorem tendsto_volume_fracLpPolarPosBody_atTop {u : W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume) (hg1 : MemLp (W1p.gradient u : E → E) 1 volume)
    (hu : u ≠ 0) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun p : ℝ ↦ (volume : Measure E).real (fracLpPolarPosBody s p (continuousRep u)))
      atTop (𝓝 ((volume : Measure E).real (fracLinftyPolarPosBody s (continuousRep u)))) :=
  (fracLpPos_atTop_limits hv1 hg1 hu hs).1
theorem tendsto_volume_fracLpPolarNegBody_atTop {u : W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume) (hg1 : MemLp (W1p.gradient u : E → E) 1 volume)
    (hu : u ≠ 0) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun p : ℝ ↦ (volume : Measure E).real (fracLpPolarNegBody s p (continuousRep u)))
      atTop (𝓝 ((volume : Measure E).real (fracLinftyPolarNegBody s (continuousRep u)))) := by
  simp_rw [fracLpPolarNegBody_eq_pos_neg, fracLinftyPolarNegBody_eq_pos_neg,
    ← continuousRep_neg]
  exact tendsto_volume_fracLpPolarPosBody_atTop (memLp_value_neg hv1) (memLp_gradient_neg hg1)
    (neg_ne_zero.2 hu) hs
theorem tendsto_volume_lpPolarPosBody_atTop {u : W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume) (hg1 : MemLp (W1p.gradient u : E → E) 1 volume)
    (hu : u ≠ 0) : Tendsto (fun p : ℝ ↦ (volume : Measure E).real (lpPolarPosBody p u))
    atTop (𝓝 ((volume : Measure E).real (linftyPolarPosBody u))) :=
  (lpPos_atTop_limits hv1 hg1 hu).1
theorem tendsto_volume_lpPolarNegBody_atTop {u : W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume) (hg1 : MemLp (W1p.gradient u : E → E) 1 volume)
    (hu : u ≠ 0) : Tendsto (fun p : ℝ ↦ (volume : Measure E).real (lpPolarNegBody p u))
    atTop (𝓝 ((volume : Measure E).real (linftyPolarNegBody u))) := by
  simp_rw [lpPolarNegBody_eq_pos_neg, linftyPolarNegBody_eq_pos_neg]
  exact tendsto_volume_lpPolarPosBody_atTop (memLp_value_neg hv1) (memLp_gradient_neg hg1)
    (neg_ne_zero.2 hu)
theorem tendsto_volume_fracLinftyPolarPosBody_nhdsLT_one {u : W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume) (hu : u ≠ 0) :
    Tendsto (fun s : ℝ ↦ (volume : Measure E).real (fracLinftyPolarPosBody s (continuousRep u)))
      (𝓝[<] 1) (𝓝 ((volume : Measure E).real (linftyPolarPosBody u))) :=
  (fracLinftyPos_nhds_limits hv1 hu).1
theorem tendsto_volume_fracLinftyPolarNegBody_nhdsLT_one {u : W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume) (hu : u ≠ 0) :
    Tendsto (fun s : ℝ ↦ (volume : Measure E).real (fracLinftyPolarNegBody s (continuousRep u)))
      (𝓝[<] 1) (𝓝 ((volume : Measure E).real (linftyPolarNegBody u))) := by
  simp_rw [fracLinftyPolarNegBody_eq_pos_neg, linftyPolarNegBody_eq_pos_neg,
    ← continuousRep_neg]
  exact tendsto_volume_fracLinftyPolarPosBody_nhdsLT_one (memLp_value_neg hv1) (neg_ne_zero.2 hu)
theorem tendsto_starDualMixedVolume_fracLpPolarPosBody_atTop {K : Set E} {q : ℝ}
    (hKq : (IsStarSetBody K ∧ (Module.finrank ℝ E : ℝ) < q) ∨
      (IsBoundedStarBody K ∧ q < (Module.finrank ℝ E : ℝ) ∧ q ≠ 0))
    {u : W1p (volume : Measure E) ⊤ ∞} (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume)
    (hg1 : MemLp (W1p.gradient u : E → E) 1 volume) (hu : u ≠ 0) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun p : ℝ ↦ starDualMixedVolume q K (fracLpPolarPosBody s p (continuousRep u)))
      atTop (𝓝 (starDualMixedVolume q K (fracLinftyPolarPosBody s (continuousRep u)))) :=
  (fracLpPos_atTop_limits hv1 hg1 hu hs).2 hKq
theorem tendsto_starDualMixedVolume_fracLpPolarNegBody_atTop {K : Set E} {q : ℝ}
    (hKq : (IsStarSetBody K ∧ (Module.finrank ℝ E : ℝ) < q) ∨
      (IsBoundedStarBody K ∧ q < (Module.finrank ℝ E : ℝ) ∧ q ≠ 0))
    {u : W1p (volume : Measure E) ⊤ ∞} (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume)
    (hg1 : MemLp (W1p.gradient u : E → E) 1 volume) (hu : u ≠ 0) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun p : ℝ ↦ starDualMixedVolume q K (fracLpPolarNegBody s p (continuousRep u)))
      atTop (𝓝 (starDualMixedVolume q K (fracLinftyPolarNegBody s (continuousRep u)))) := by
  simp_rw [fracLpPolarNegBody_eq_pos_neg, fracLinftyPolarNegBody_eq_pos_neg,
    ← continuousRep_neg]
  exact tendsto_starDualMixedVolume_fracLpPolarPosBody_atTop hKq (memLp_value_neg hv1)
    (memLp_gradient_neg hg1) (neg_ne_zero.2 hu) hs
theorem tendsto_starDualMixedVolume_lpPolarPosBody_atTop {K : Set E} {q : ℝ}
    (hKq : (IsStarSetBody K ∧ (Module.finrank ℝ E : ℝ) < q) ∨
      (IsBoundedStarBody K ∧ q < (Module.finrank ℝ E : ℝ) ∧ q ≠ 0))
    {u : W1p (volume : Measure E) ⊤ ∞} (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume)
    (hg1 : MemLp (W1p.gradient u : E → E) 1 volume) (hu : u ≠ 0) :
    Tendsto (fun p : ℝ ↦ starDualMixedVolume q K (lpPolarPosBody p u))
      atTop (𝓝 (starDualMixedVolume q K (linftyPolarPosBody u))) :=
  (lpPos_atTop_limits hv1 hg1 hu).2 hKq
theorem tendsto_starDualMixedVolume_lpPolarNegBody_atTop {K : Set E} {q : ℝ}
    (hKq : (IsStarSetBody K ∧ (Module.finrank ℝ E : ℝ) < q) ∨
      (IsBoundedStarBody K ∧ q < (Module.finrank ℝ E : ℝ) ∧ q ≠ 0))
    {u : W1p (volume : Measure E) ⊤ ∞} (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume)
    (hg1 : MemLp (W1p.gradient u : E → E) 1 volume) (hu : u ≠ 0) :
    Tendsto (fun p : ℝ ↦ starDualMixedVolume q K (lpPolarNegBody p u))
      atTop (𝓝 (starDualMixedVolume q K (linftyPolarNegBody u))) := by
  simp_rw [lpPolarNegBody_eq_pos_neg, linftyPolarNegBody_eq_pos_neg]
  exact tendsto_starDualMixedVolume_lpPolarPosBody_atTop hKq (memLp_value_neg hv1)
    (memLp_gradient_neg hg1) (neg_ne_zero.2 hu)
theorem tendsto_starDualMixedVolume_fracLinftyPolarPosBody_nhdsLT_one {K : Set E} {q : ℝ}
    (hKq : (IsStarSetBody K ∧ (Module.finrank ℝ E : ℝ) < q) ∨
      (IsBoundedStarBody K ∧ q < (Module.finrank ℝ E : ℝ) ∧ q ≠ 0))
    {u : W1p (volume : Measure E) ⊤ ∞} (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume) (hu : u ≠ 0) :
    Tendsto (fun s : ℝ ↦ starDualMixedVolume q K (fracLinftyPolarPosBody s (continuousRep u)))
      (𝓝[<] 1) (𝓝 (starDualMixedVolume q K (linftyPolarPosBody u))) :=
  (fracLinftyPos_nhds_limits hv1 hu).2 hKq
theorem tendsto_starDualMixedVolume_fracLinftyPolarNegBody_nhdsLT_one {K : Set E} {q : ℝ}
    (hKq : (IsStarSetBody K ∧ (Module.finrank ℝ E : ℝ) < q) ∨
      (IsBoundedStarBody K ∧ q < (Module.finrank ℝ E : ℝ) ∧ q ≠ 0))
    {u : W1p (volume : Measure E) ⊤ ∞} (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume) (hu : u ≠ 0) :
    Tendsto (fun s : ℝ ↦ starDualMixedVolume q K (fracLinftyPolarNegBody s (continuousRep u)))
      (𝓝[<] 1) (𝓝 (starDualMixedVolume q K (linftyPolarNegBody u))) := by
  simp_rw [fracLinftyPolarNegBody_eq_pos_neg, linftyPolarNegBody_eq_pos_neg,
    ← continuousRep_neg]
  exact tendsto_starDualMixedVolume_fracLinftyPolarPosBody_nhdsLT_one hKq (memLp_value_neg hv1)
    (neg_ne_zero.2 hu)

/-! ### 5. Proposition 5.4: Power-law dual mixed volume and star-dilation asymptotics -/

/-- **Proposition 5.4**: power-law dual mixed volume and star-dilation asymptotics
(`\label{prop.limit.1/p.pm}`). -/
theorem tendsto_starDualMixedVolume_neg_mul_fracLpPolarPosBody_rpow_atTop {K : Set E}
    (hK : IsBoundedStarBody K) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    {u : W1p (volume : Measure E) ⊤ ∞} (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume)
    (hg1 : MemLp (W1p.gradient u : E → E) 1 volume) :
    Tendsto (fun p : ℝ ↦ starDualMixedVolume (-s * p) K
        (fracLpPolarPosBody s p (continuousRep u)) ^ (1 / p))
      atTop (𝓝 (starDilationFactor s K (fracLinftyPolarPosBody s (continuousRep u)))) :=
  let f := continuousRep u
  tendsto_starDualMixedVolume_neg_mul_rpow_of_unif hK s
    (G := fun ξ ↦ fracLinftyPolarPosGauge s f ξ.1 ^ s)
    (Gfam := fun p ξ ↦ fracLpPolarPosGauge s p f ξ.1 ^ s)
    (((continuous_fracLinftyPolarPosGauge u hs).comp continuous_subtype_val).rpow_const
      fun _ ↦ Or.inr hs.1.le) (fun ξ ↦ Real.rpow_nonneg (fracLinftyPolarPosGauge_nonneg s f ξ.1)
        s) ((eventually_ge_atTop (1 : ℝ)).mono fun _ hp ↦ ((continuous_fracLpPolarPosGauge hv1
      hg1 hs hp).comp continuous_subtype_val).rpow_const fun _ ↦ Or.inr hs.1.le)
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ hp ξ ↦
      Real.rpow_nonneg (fracLpPolarPosGauge_nonneg hs.2.le hp.le f ξ.1) s)
    (tendstoUniformly_fracLpPolarPosGauge_rpow_atTop hv1 hg1 hs)
    (fun ξ ↦ by rw [toReal_erayGauge_fracLinftyPolarPosBody hs.1 f ξ.1])
    ((eventually_gt_atTop (0 : ℝ)).mono fun p hp ξ ↦ by
      rw [toReal_erayGauge_fracLpPolarPosBody hs hp f ξ.1,
        ← Real.rpow_mul (fracLpPolarPosGauge_nonneg hs.2.le hp.le f ξ.1)])
theorem tendsto_starDualMixedVolume_neg_mul_fracLpPolarNegBody_rpow_atTop {K : Set E}
    (hK : IsBoundedStarBody K) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    {u : W1p (volume : Measure E) ⊤ ∞} (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume)
    (hg1 : MemLp (W1p.gradient u : E → E) 1 volume) :
    Tendsto (fun p : ℝ ↦ starDualMixedVolume (-s * p) K
        (fracLpPolarNegBody s p (continuousRep u)) ^ (1 / p))
      atTop (𝓝 (starDilationFactor s K (fracLinftyPolarNegBody s (continuousRep u)))) := by
  simp_rw [fracLpPolarNegBody_eq_pos_neg, fracLinftyPolarNegBody_eq_pos_neg,
    ← continuousRep_neg]
  exact tendsto_starDualMixedVolume_neg_mul_fracLpPolarPosBody_rpow_atTop hK hs
    (memLp_value_neg hv1) (memLp_gradient_neg hg1)
theorem tendsto_starDualMixedVolume_neg_lpPolarPosBody_rpow_atTop {K : Set E}
    (hK : IsBoundedStarBody K) {u : W1p (volume : Measure E) ⊤ ∞}
    (hg1 : MemLp (W1p.gradient u : E → E) 1 volume) :
    Tendsto (fun p : ℝ ↦ starDualMixedVolume (-p) K (lpPolarPosBody p u) ^ (1 / p))
      atTop (𝓝 (starDilation K (linftyPolarPosBody u))) := by
  rw [Convex.starDilation_def]
  simpa only [neg_one_mul] using tendsto_starDualMixedVolume_neg_mul_rpow_of_unif hK 1
    (G := fun ξ ↦ linftyPolarPosGauge u ξ.1) (Gfam := fun p ξ ↦ lpPolarPosGauge p u ξ.1)
    ((continuous_linftyPolarPosGauge u).comp continuous_subtype_val)
    (fun ξ ↦ linftyPolarPosGauge_nonneg u ξ.1)
    ((eventually_ge_atTop (1 : ℝ)).mono fun _ hp ↦
      (continuous_lpPolarPosGauge hg1 hp).comp continuous_subtype_val)
    ((eventually_gt_atTop (0 : ℝ)).mono fun p _ ξ ↦ lpPolarPosGauge_nonneg p u ξ.1)
    (tendstoUniformly_lpPolarPosGauge_sphere_atTop hg1)
    (fun ξ ↦ by rw [toReal_erayGauge_linftyPolarPosBody u ξ.1, Real.rpow_one])
    ((eventually_gt_atTop (0 : ℝ)).mono fun p hp ξ ↦ by
      rw [toReal_erayGauge_lpPolarPosBody hp u ξ.1, one_mul])
theorem tendsto_starDualMixedVolume_neg_lpPolarNegBody_rpow_atTop {K : Set E}
    (hK : IsBoundedStarBody K) {u : W1p (volume : Measure E) ⊤ ∞}
    (hg1 : MemLp (W1p.gradient u : E → E) 1 volume) :
    Tendsto (fun p : ℝ ↦ starDualMixedVolume (-p) K (lpPolarNegBody p u) ^ (1 / p))
      atTop (𝓝 (starDilation K (linftyPolarNegBody u))) := by
  simp_rw [lpPolarNegBody_eq_pos_neg, linftyPolarNegBody_eq_pos_neg]
  exact tendsto_starDualMixedVolume_neg_lpPolarPosBody_rpow_atTop hK
    (memLp_gradient_neg hg1)
theorem tendsto_starDilationFactor_fracLinftyPolarPosBody_nhdsLT_one {K : Set E}
    (hK : IsBoundedStarBody K) (u : W1p (volume : Measure E) ⊤ ∞) :
    Tendsto (fun s : ℝ ↦
        starDilationFactor s K (fracLinftyPolarPosBody s (continuousRep u)))
      (𝓝[<] 1) (𝓝 (starDilation K (linftyPolarPosBody u))) := by
  by_cases hnt : Nontrivial E
  · have := compact_sphere (E := E)
    have hgK_pos (ξ : sphere (0 : E) 1) : 0 < (erayGauge K ξ.1).toReal :=
      hK.toReal_erayGauge_pos (ne_zero_of_mem_sphere ξ.2)
    set gK : ℝ → sphere (0 : E) 1 → ℝ := fun s ξ ↦ (erayGauge K ξ.1).toReal ^ (-s)
    have hgK1 : Continuous (gK 1) :=
      hK.continuous_erayGauge.rpow_const fun ξ ↦ Or.inl (hgK_pos ξ).ne'
    have hgKs : TendstoUniformly gK (gK 1) (𝓝[<] 1) := tendstoUniformlyOn_univ.1 <|
      ((hK.continuous_erayGauge.comp continuous_snd).rpow continuous_fst.neg fun q ↦
        Or.inl (hgK_pos q.2).ne').tendstoUniformlyOn_of_tendsto isCompact_univ nhdsWithin_le_nhds
    have hsup := tendsto_sSup_sphere_of_tendstoUniformly
      ((ev_Ioo zero_lt_one).mono fun s hs ↦
        (show Continuous (gK s) from
          hK.continuous_erayGauge.rpow_const fun ξ ↦ Or.inl (hgK_pos ξ).ne').mul
          (((continuous_fracLinftyPolarPosGauge u hs).comp continuous_subtype_val).rpow_const
            fun _ ↦ Or.inr hs.1.le))
      (hgK1.mul ((continuous_linftyPolarPosGauge u).comp continuous_subtype_val))
      (tendstoUniformly_mul_sphere hgK1
        ((continuous_linftyPolarPosGauge u).comp continuous_subtype_val) hgKs
        (tendstoUniformly_fracLinftyPolarPosGauge_rpow_nhdsLT_one u))
    have hψ : sSup ((gK 1 * linftyPolarPosGauge u ∘ Subtype.val) '' univ) =
        starDilation K (linftyPolarPosBody u) := by
      rw [Convex.starDilation_def, Convex.starDilationFactor_def]; congr 2; ext ξ
      simp only [Pi.mul_apply, Function.comp_apply, gK, toReal_erayGauge_linftyPolarPosBody,
        Real.rpow_one]
    rw [← hψ]; refine hsup.congr' ((ev_Ioo zero_lt_one).mono fun s hs ↦ ?_)
    dsimp only; rw [Convex.starDilationFactor_def]; congr 2; ext ξ
    simp only [Pi.mul_apply, Function.comp_apply, gK, toReal_erayGauge_fracLinftyPolarPosBody hs.1]
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have hemp : (univ : Set (sphere (0 : E) 1)) = ∅ := by
      ext ξ; exact False.elim (ne_zero_of_mem_sphere ξ.2 (Subsingleton.elim ξ.1 0))
    simp only [Convex.starDilation_def, Convex.starDilationFactor_def, hemp, image_empty,
      Real.sSup_empty, tendsto_const_nhds]
theorem tendsto_starDilationFactor_fracLinftyPolarNegBody_nhdsLT_one {K : Set E}
    (hK : IsBoundedStarBody K) (u : W1p (volume : Measure E) ⊤ ∞) :
    Tendsto (fun s : ℝ ↦
        starDilationFactor s K (fracLinftyPolarNegBody s (continuousRep u)))
      (𝓝[<] 1) (𝓝 (starDilation K (linftyPolarNegBody u))) := by
  simp_rw [fracLinftyPolarNegBody_eq_pos_neg, linftyPolarNegBody_eq_pos_neg,
    ← continuousRep_neg]
  exact tendsto_starDilationFactor_fracLinftyPolarPosBody_nhdsLT_one hK (-u)

end

end Papers.arxiv_2601_05153
