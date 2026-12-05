module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niko Nikov, Leonardo Tolomeo, "Gaussian
   measures under the Navier-Stokes and heat flows are mutually singular", arXiv:2610.23591,
   https://arxiv.org/abs/2610.23591. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_23591.MildSolutions
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Classical Local Well-Posedness, Flow Map, Blowup Alternative, and Borel Measurability

Formalizes local well-posedness of periodic Navier–Stokes mild solutions in
$\dot{H}^\sigma(\mathbb{T}^d)$ ($\sigma > d / 2 + 6$), the domain $\mathrm{WP}(t)$ and its
distributional image, the flow map $\Phi_t$ (`nseFlow`), maximal
existence time $T^\ast(u_0)$ (`maxExistTime`), semigroup consistency, the blowup alternative
(line 1218), openness and continuity of $\mathrm{WP}(t)$ and $\Phi_t$, and Borel measurability
`\label{item:M3}` and `\label{item:M4}` from Niko Nikov and Leonardo Tolomeo, *"Gaussian measures
under the Navier–Stokes and heat flows are mutually singular"*, `arXiv:2610.23591`.

## Source correspondence

* `draft_34_submission.tex` (`arXiv:2610.23591`):
  Section 1.1 (`\label{eqn:WP defn}`, lines 162–168), Section 1.2 (`\label{subsec:notation}`,
  lines 283–285), and Section 5.2 (`\label{subsec:pf pf}`,
  blowup alternative at lines 1205–1219).

## Formalization Notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2610_23591

open MeasureTheory Complex UnitAddTorus Filter
open scoped BigOperators Real InnerProductSpace ComplexConjugate Topology ENNReal NNReal

/-! ### 1. Banach Contraction Local Existence and Uniform Ball Stability -/

private theorem inv_sqrt_two_mul_eq (x : ℝ) (hx : 0 ≤ x) :
    (Real.sqrt (2 * x))⁻¹ = (Real.sqrt 2)⁻¹ * x ^ (-1 / 2 : ℝ) := by
  rw [Real.sqrt_mul (by norm_num), mul_inv, mul_comm (Real.sqrt 2)⁻¹, Real.sqrt_eq_rpow,
    ← Real.rpow_neg hx, show -(1 / 2 : ℝ) = -1 / 2 by ring, mul_comm]

private theorem integrableOn_inv_sqrt_sub {t₀ t : ℝ} (ht : t₀ ≤ t) :
    IntegrableOn (fun r ↦ (Real.sqrt (2 * (t - r)))⁻¹) (Set.Ioc t₀ t) volume := by
  have hi := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t - t₀)
    (r := -1 / 2) (by norm_num)).comp_sub_left t |>.symm
  rw [sub_sub_cancel, sub_zero] at hi
  refine ((hi.const_mul (Real.sqrt 2)⁻¹).congr_ae ?_).1
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with r hr
  rw [Set.uIoc_of_le ht] at hr; exact (inv_sqrt_two_mul_eq (t - r) (sub_nonneg.mpr hr.2)).symm

private theorem integral_inv_sqrt_sub {t₀ t : ℝ} (ht : t₀ ≤ t) :
    ∫ r in Set.Ioc t₀ t, (Real.sqrt (2 * (t - r)))⁻¹ = Real.sqrt (2 * (t - t₀)) := by
  rw [← intervalIntegral.integral_of_le ht]
  have hcongr : ∫ r in t₀..t, (Real.sqrt (2 * (t - r)))⁻¹ =
      ∫ r in t₀..t, (Real.sqrt 2)⁻¹ * (t - r) ^ (-1 / 2 : ℝ) :=
    intervalIntegral.integral_congr_ae (Eventually.of_forall fun r hr ↦ by
      rw [Set.uIoc_of_le ht] at hr; exact inv_sqrt_two_mul_eq (t - r) (sub_nonneg.mpr hr.2))
  rw [hcongr, intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_left
    (fun x : ℝ ↦ x ^ (-1 / 2 : ℝ)) t, sub_self, integral_rpow (Or.inl (by norm_num)),
    Real.zero_rpow (by norm_num), sub_zero, show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num,
    Real.sqrt_mul (by norm_num), ← Real.sqrt_eq_rpow]
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [hs2]; rw [Real.sq_sqrt (by norm_num)]; ring

private theorem norm_heatSemigroupTo_sub_one_le {d : ℕ} (σ : ℝ) {t : ℝ} (ht : 0 < t)
    (u : Hdot d (σ - 1)) : ‖heatSemigroupTo (σ - 1) σ ht u‖ ≤ (Real.sqrt (2 * t))⁻¹ * ‖u‖ := by
  rw [← embed_heatSemigroupTo (by linarith : σ ≤ σ - 1 + 1) ht u]
  exact (Hdot.norm_embed_le _ _).trans (norm_heatSemigroupTo_add_one_le (σ - 1) ht u)

private theorem norm_duhamelNSE_sub_le {d : ℕ} {σ : ℝ} (hσ : (d : ℝ) / 2 + 1 < σ)
    {u v : ℝ → Hdot d σ} {t₀ T t D : ℝ} (hu : ContinuousOn u (Set.Icc t₀ T))
    (hv : ContinuousOn v (Set.Icc t₀ T)) (ht : t ∈ Set.Icc t₀ T) (hD : 0 ≤ D)
    (hbd : ∀ r ∈ Set.Ioc t₀ t, ‖nseBOn hσ (u r) - nseBOn hσ (v r)‖ ≤ D) :
    ‖duhamelNSE hσ u t₀ t - duhamelNSE hσ v t₀ t‖ ≤ Real.sqrt (2 * (t - t₀)) * D := by
  have hiu := integrableOn_duhamelNSEIntegrand hσ hu ht
  have hiv := integrableOn_duhamelNSEIntegrand hσ hv ht
  rw [duhamelNSE_def, duhamelNSE_def, ← integral_sub hiu hiv]
  refine (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on (hiu.sub hiv).norm
    ((integrableOn_inv_sqrt_sub ht.1).mul_const D) measurableSet_Ioc fun r hr ↦ ?_).trans_eq ?_)
  · rw [Pi.sub_apply]
    by_cases hrt : r < t
    · rw [duhamelNSEIntegrand_of_lt hσ u hrt, duhamelNSEIntegrand_of_lt hσ v hrt, ← map_sub]
      exact (norm_heatSemigroupTo_sub_one_le σ (sub_pos.mpr hrt) _).trans
        (mul_le_mul_of_nonneg_left (hbd r hr) (by positivity))
    · rw [duhamelNSEIntegrand_of_le hσ u (not_lt.mp hrt),
        duhamelNSEIntegrand_of_le hσ v (not_lt.mp hrt), sub_self, norm_zero]
      exact mul_nonneg (by positivity) hD
  · rw [integral_mul_const, integral_inv_sqrt_sub ht.1]

private def clampI {δ : ℝ} (hδ : 0 ≤ δ) (r : ℝ) : Set.Icc (0 : ℝ) δ :=
  ⟨max 0 (min r δ), le_max_left _ _, max_le hδ (min_le_right _ _)⟩
private theorem continuous_clampI {δ : ℝ} (hδ : 0 ≤ δ) : Continuous (clampI hδ) :=
  Continuous.subtype_mk (continuous_const.max (continuous_id.min continuous_const)) _
private theorem clampI_of_mem {δ : ℝ} (hδ : 0 ≤ δ) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) δ) :
    clampI hδ r = ⟨r, hr⟩ := Subtype.ext (by simp [clampI, min_eq_left hr.2, max_eq_right hr.1])

/-- Uniform local existence and Lipschitz ball stability for mild solutions of the periodic
Navier–Stokes equations in $\dot{H}^\sigma(\mathbb{T}^d)$ ($\sigma > d / 2 + 6$). -/
theorem exists_local_mildSolution_ball {d : ℕ} {σ : ℝ} (hσ : (d : ℝ) / 2 + 6 < σ)
    {R : ℝ} (hR : 0 ≤ R) :
    ∃ δ > 0,
      (∀ u₀ : Hdot d σ, IsDivFree u₀ → ‖u₀‖ ≤ R →
        ∃ u : ℝ → Hdot d σ, IsMildSolution d σ hσ δ u ∧ u 0 = u₀) ∧
      (∀ u₀ v₀ : Hdot d σ, IsDivFree u₀ → IsDivFree v₀ → ‖u₀‖ ≤ R → ‖v₀‖ ≤ R →
        ∀ u v : ℝ → Hdot d σ, IsMildSolution d σ hσ δ u → u 0 = u₀ →
          IsMildSolution d σ hσ δ v → v 0 = v₀ →
          ∀ t ∈ Set.Icc 0 δ, ‖u t - v t‖ ≤ 2 * ‖u₀ - v₀‖) := by
  have hσ1 : (d : ℝ) / 2 + 1 < σ := by linarith
  obtain ⟨C₁, hC₁, hbd₁⟩ := norm_nseBOn_le hσ1; obtain ⟨C₂, hC₂, hbd₂⟩ := norm_nseBOn_sub_le hσ1
  set C₀ : ℝ := max C₁ C₂; have hC₀ : 0 < C₀ := lt_of_lt_of_le hC₁ (le_max_left _ _)
  have hB1 (w : Hdot d σ) : ‖nseBOn hσ1 w‖ ≤ C₀ * ‖w‖ ^ 2 :=
    (hbd₁ w).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  have hB2 (w₁ w₂ : Hdot d σ) :
      ‖nseBOn hσ1 w₁ - nseBOn hσ1 w₂‖ ≤ C₀ * (‖w₁‖ + ‖w₂‖) * ‖w₁ - w₂‖ :=
    (hbd₂ w₁ w₂).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (norm_nonneg _))
  set M : ℝ := 2 * R + 1
  have hM0 : 0 ≤ M := by linarith
  have hMp : 0 < M := by linarith
  have hC1 : 0 < C₀ + 1 := by linarith
  set δ : ℝ := min 1 (1 / (64 * (C₀ + 1) ^ 2 * M ^ 2 + 1))
  have hδ : 0 < δ := lt_min zero_lt_one (one_div_pos.mpr (by positivity))
  have hsqrt_le : Real.sqrt (2 * δ) ≤ 1 / (4 * (C₀ + 1) * M) := by
    have h1 : 2 * δ ≤ 2 / (64 * (C₀ + 1) ^ 2 * M ^ 2 + 1) :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)).trans_eq (by ring)
    have h2 : 2 / (64 * (C₀ + 1) ^ 2 * M ^ 2 + 1) ≤ 1 / (16 * (C₀ + 1) ^ 2 * M ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [sq_nonneg ((C₀ + 1) * M)]
    exact (Real.sqrt_le_sqrt (h1.trans (h2.trans_eq
      (by rw [div_pow, one_pow]; congr 1; ring)))).trans_eq (Real.sqrt_sq (by positivity))
  have hsqrt_map : Real.sqrt (2 * δ) * (C₀ * M ^ 2) ≤ (R + 1) / 2 := by
    have h1 := mul_le_mul hsqrt_le (mul_le_mul_of_nonneg_right
      (show C₀ ≤ C₀ + 1 by linarith) (sq_nonneg M)) (by positivity) (by positivity)
    have h2 : (1 / (4 * (C₀ + 1) * M)) * ((C₀ + 1) * M ^ 2) = M / 4 := by
      field_simp [hMp.ne', hC1.ne']
    linarith [h1.trans_eq h2, show M / 4 ≤ (R + 1) / 2 by dsimp [M]; linarith]
  have hsqrt_lip : Real.sqrt (2 * δ) * (2 * C₀ * M) ≤ 1 / 2 :=
    (mul_le_mul hsqrt_le (show 2 * C₀ * M ≤ 2 * (C₀ + 1) * M by nlinarith)
      (by positivity) (by positivity)).trans_eq (by field_simp [hMp.ne', hC1.ne']; norm_num)
  let I := Set.Icc (0 : ℝ) δ
  let extF (f : BoundedContinuousFunction I (Hdot d σ)) (r : ℝ) : Hdot d σ := f (clampI hδ.le r)
  have hext_cont (f : BoundedContinuousFunction I (Hdot d σ)) : Continuous (extF f) :=
    f.continuous.comp (continuous_clampI hδ.le)
  have hext_mem (f : BoundedContinuousFunction I (Hdot d σ)) {r : ℝ} (hr : r ∈ I) :
      extF f r = f ⟨r, hr⟩ := congrArg f (clampI_of_mem hδ.le hr)
  have hdu_bd (u₀ : Hdot d σ) (f : BoundedContinuousFunction I (Hdot d σ)) (t : I) :
      ‖heatSemigroup t.1 u₀ + duhamelNSE hσ1 (extF f) 0 t.1‖ ≤
        ‖u₀‖ + Real.sqrt (2 * δ) * (C₀ * ‖f‖ ^ 2) :=
    (norm_add_le _ _).trans (add_le_add (norm_heatSemigroup_le _ _)
      ((norm_duhamelNSE_le_of_bound hσ1 t.2.1 (by positivity)
        (integrableOn_duhamelNSEIntegrand hσ1 (hext_cont f).continuousOn t.2) fun r _ ↦
        (hB1 (extF f r)).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (f.norm_coe_le_norm _) 2) hC₀.le)).trans
        (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith [t.2.2])) (by positivity))))
  let picard (u₀ : Hdot d σ) (f : BoundedContinuousFunction I (Hdot d σ)) :
      BoundedContinuousFunction I (Hdot d σ) :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun t : I ↦ heatSemigroup t.1 u₀ + duhamelNSE hσ1 (extF f) 0 t.1)
      (((continuous_heatSemigroup_apply u₀).comp continuous_subtype_val).add
        ((continuousOn_duhamelNSE hσ1 (hext_cont f).continuousOn).comp_continuous
          continuous_subtype_val fun t ↦ t.2))
      (‖u₀‖ + Real.sqrt (2 * δ) * (C₀ * ‖f‖ ^ 2)) (hdu_bd u₀ f)
  let K : Set (BoundedContinuousFunction I (Hdot d σ)) :=
    {f | (∀ t : I, IsDivFree (f t)) ∧ ‖f‖ ≤ M}
  have hK_closed : IsClosed K := by
    rw [show K = (⋂ t : I, {f : BoundedContinuousFunction I (Hdot d σ) |
        f t ∈ (HdotDiv d σ : Set (Hdot d σ))}) ∩ {f | ‖f‖ ≤ M} by ext f; simp [K]]
    exact (isClosed_iInter fun t ↦ isClosed_hdotDiv.preimage
      (BoundedContinuousFunction.lipschitz_eval_const t).continuous).inter
        (isClosed_le continuous_norm continuous_const)
  have h0_mem : (0 : BoundedContinuousFunction I (Hdot d σ)) ∈ K :=
    ⟨fun _ ↦ isDivFree_zero, by simpa using hM0⟩
  have hmaps : ∀ {u₀ : Hdot d σ}, IsDivFree u₀ → ‖u₀‖ ≤ R → Set.MapsTo (picard u₀) K K := by
    intro u₀ hu₀ hRu₀ f hf
    refine ⟨fun t ↦ ?_, (BoundedContinuousFunction.norm_le hM0).mpr fun t ↦ ?_⟩
    · simp only [picard, BoundedContinuousFunction.coe_ofNormedAddCommGroup, ← mem_hdotDiv_iff]
      exact (HdotDiv d σ).add_mem (mem_hdotDiv_iff.mpr (isDivFree_heatSemigroup t.1 hu₀))
        (mem_hdotDiv_iff.mpr (isDivFree_duhamelNSE hσ1 _ 0 t.1))
    · have h1 : ‖u₀‖ + Real.sqrt (2 * δ) * (C₀ * ‖f‖ ^ 2) ≤ R + Real.sqrt (2 * δ) * (C₀ * M ^ 2) :=
        add_le_add hRu₀ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) hf.2 2) hC₀.le) (Real.sqrt_nonneg _))
      have hbdM : R + (R + 1) / 2 ≤ M := by dsimp [M]; linarith
      exact (hdu_bd u₀ f t).trans (by linarith [h1, hsqrt_map, hbdM])
  have hlip (u₀ : Hdot d σ) {f g : BoundedContinuousFunction I (Hdot d σ)}
      (hf : ‖f‖ ≤ M) (hg : ‖g‖ ≤ M) : ‖picard u₀ f - picard u₀ g‖ ≤ (1 / 2 : ℝ) * ‖f - g‖ := by
    refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun t ↦ ?_
    change ‖(picard u₀ f) t - (picard u₀ g) t‖ ≤ (1 / 2 : ℝ) * ‖f - g‖
    simp only [picard, BoundedContinuousFunction.coe_ofNormedAddCommGroup, add_sub_add_left_eq_sub]
    have hdu := norm_duhamelNSE_sub_le hσ1 (hext_cont f).continuousOn (hext_cont g).continuousOn
      t.2 (by positivity : 0 ≤ 2 * C₀ * M * ‖f - g‖) fun r _ ↦ by
        have hfg : ‖extF f r‖ + ‖extF g r‖ ≤ 2 * M := by
          dsimp only [extF]
          linarith [f.norm_coe_le_norm (clampI hδ.le r), g.norm_coe_le_norm (clampI hδ.le r)]
        exact (hB2 (extF f r) (extF g r)).trans ((mul_le_mul (mul_le_mul_of_nonneg_left hfg hC₀.le)
          ((f - g).norm_coe_le_norm (clampI hδ.le r)) (norm_nonneg _) (by positivity)).trans_eq
          (by ring))
    exact ((hdu.trans (mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt (show 2 * (t.1 - 0) ≤ 2 * δ by linarith [t.2.2]))
      (by positivity))).trans_eq (by ring)).trans
        (mul_le_mul_of_nonneg_right hsqrt_lip (norm_nonneg _))
  have hfp : ∀ {u₀ : Hdot d σ}, IsDivFree u₀ → ‖u₀‖ ≤ R →
      ∃ f ∈ K, picard u₀ f = f ∧ IsMildSolution d σ hσ δ (extF f) ∧ extF f 0 = u₀ := by
    intro u₀ hu₀ hRu₀; have hm := hmaps hu₀ hRu₀
    have hcon : ContractingWith (1 / 2 : ℝ≥0) (hm.restrict (picard u₀) K K) :=
      ⟨by norm_num, LipschitzWith.of_dist_le_mul fun f g ↦ by
        change dist (picard u₀ f.1) (picard u₀ g.1) ≤ (1 / 2 : ℝ) * dist f.1 g.1
        rw [dist_eq_norm, dist_eq_norm]; exact hlip u₀ f.2.2 g.2.2⟩
    obtain ⟨f, hfK, hfix, _⟩ :=
      hcon.exists_fixedPoint' hK_closed.isComplete hm h0_mem (edist_ne_top _ _)
    have hf0 : extF f 0 = u₀ := by
      rw [hext_mem f ⟨le_rfl, hδ.le⟩, ← hfix]; simp [picard, heatSemigroup_zero]
    exact ⟨f, hfK, hfix, isMildSolution_iff.mpr <|
      isMildSolutionOn_of_duhamel hσ hδ.le (hext_cont f).continuousOn (hf0 ▸ hu₀) fun t ht ↦ by
        rw [show extF f t = (picard u₀ f) ⟨t, ht⟩ by rw [hfix, hext_mem f ht], hf0]
        simp [picard], hf0⟩
  refine ⟨δ, hδ, fun u₀ hu₀ hRu₀ ↦ ?_, fun u₀ v₀ hu₀ hv₀ hRu₀ hRv₀ u v hu hu0 hv hv0 t ht ↦ ?_⟩
  · obtain ⟨f, _, _, hmild, hf0⟩ := hfp hu₀ hRu₀; exact ⟨extF f, hmild, hf0⟩
  · obtain ⟨f, hfK, hfix_f, hmf, hf0⟩ := hfp hu₀ hRu₀
    obtain ⟨g, hgK, hfix_g, hmg, hg0⟩ := hfp hv₀ hRv₀
    have hdiff_init : ‖picard u₀ g - picard v₀ g‖ ≤ ‖u₀ - v₀‖ :=
      (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun s ↦ by
        change ‖(picard u₀ g) s - (picard v₀ g) s‖ ≤ ‖u₀ - v₀‖
        simp only [picard, BoundedContinuousFunction.coe_ofNormedAddCommGroup,
          add_sub_add_right_eq_sub, ← map_sub]; exact norm_heatSemigroup_le _ _
    have htri : ‖f - g‖ ≤ (1 / 2 : ℝ) * ‖f - g‖ + ‖u₀ - v₀‖ :=
      calc ‖f - g‖ = ‖picard u₀ f - picard v₀ g‖ := by rw [hfix_f, hfix_g]
        _ ≤ ‖picard u₀ f - picard u₀ g‖ + ‖picard u₀ g - picard v₀ g‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ (1 / 2 : ℝ) * ‖f - g‖ + ‖u₀ - v₀‖ := add_le_add (hlip u₀ hfK.2 hgK.2) hdiff_init
    have hfg_norm : ‖f - g‖ ≤ 2 * ‖u₀ - v₀‖ := by linarith
    rw [eqOn_of_isMildSolution hu hmf (hu0.trans hf0.symm) ht,
      eqOn_of_isMildSolution hv hmg (hv0.trans hg0.symm) ht, hext_mem f ht, hext_mem g ht]
    exact ((f - g).norm_coe_le_norm ⟨t, ht⟩).trans hfg_norm

/-! ### 2. Well-Posedness Domain `WPSet`, Flow Map `nseFlow`, and `maxExistTime` -/

/-- Classical $\dot{H}^\sigma(\mathbb{T}^d)$ well-posedness domain $\mathrm{WP}(t)$ at time $t$. -/
def WPSet (d : ℕ) (σ : ℝ) (hσ : (d : ℝ) / 2 + 6 < σ) (t : ℝ) : Set (Hdot d σ) :=
  {u₀ | ∃ u : ℝ → Hdot d σ, IsMildSolution d σ hσ t u ∧ u 0 = u₀}
theorem WPSet_def (d : ℕ) (σ : ℝ) (hσ : (d : ℝ) / 2 + 6 < σ) (t : ℝ) :
    WPSet d σ hσ t = {u₀ | ∃ u : ℝ → Hdot d σ, IsMildSolution d σ hσ t u ∧ u 0 = u₀} := by rfl
theorem mem_WPSet_iff {d : ℕ} {σ : ℝ} {hσ : (d : ℝ) / 2 + 6 < σ} {t : ℝ} {u₀ : Hdot d σ} :
    u₀ ∈ WPSet d σ hσ t ↔ ∃ u : ℝ → Hdot d σ, IsMildSolution d σ hσ t u ∧ u 0 = u₀ := by rfl

/-- Distributional image $\mathrm{WP}(t) \subseteq \mathscr{D}'(\mathbb{T}^d; \mathbb{R}^d)$ of
the classical well-posedness domain. -/
def WPSetDist (d : ℕ) (σ : ℝ) (hσ : (d : ℝ) / 2 + 6 < σ) (t : ℝ) : Set (PeriodicVecDist d) :=
  Hdot.toDist '' WPSet d σ hσ t
theorem WPSetDist_def (d : ℕ) (σ : ℝ) (hσ : (d : ℝ) / 2 + 6 < σ) (t : ℝ) :
    WPSetDist d σ hσ t = Hdot.toDist '' WPSet d σ hσ t := by rfl
@[simp] theorem toDist_mem_WPSetDist_iff {d : ℕ} {σ : ℝ} {hσ : (d : ℝ) / 2 + 6 < σ} {t : ℝ}
    {u₀ : Hdot d σ} : Hdot.toDist u₀ ∈ WPSetDist d σ hσ t ↔ u₀ ∈ WPSet d σ hσ t :=
  Hdot.toDist_injective.mem_set_image

/-- Equivalence between `WPSet` membership and existence of a unique mild solution on $[0, t]$. -/
theorem mem_WPSet_iff_existsUnique {d : ℕ} {σ : ℝ} {hσ : (d : ℝ) / 2 + 6 < σ} {t : ℝ}
    {u₀ : Hdot d σ} :
    u₀ ∈ WPSet d σ hσ t ↔ ∃ u : ℝ → Hdot d σ, IsMildSolution d σ hσ t u ∧ u 0 = u₀ ∧
      ∀ v : ℝ → Hdot d σ, IsMildSolution d σ hσ t v → v 0 = u₀ → Set.EqOn v u (Set.Icc 0 t) := by
  rw [mem_WPSet_iff]
  exact ⟨fun ⟨u, hu, hu0⟩ ↦ ⟨u, hu, hu0, fun _ hv hv0 ↦
    eqOn_of_isMildSolution hv hu (hv0.trans hu0.symm)⟩, fun ⟨u, hu, hu0, _⟩ ↦ ⟨u, hu, hu0⟩⟩

/-- Navier–Stokes solution map $\Phi_t : \dot{H}^\sigma(\mathbb{T}^d) \to
\dot{H}^\sigma(\mathbb{T}^d)$, extended by $0$ outside $\mathrm{WP}(t)$. -/
def nseFlow (d : ℕ) (σ : ℝ) (hσ : (d : ℝ) / 2 + 6 < σ) (t : ℝ) (u₀ : Hdot d σ) : Hdot d σ := by
  classical exact if h : u₀ ∈ WPSet d σ hσ t then (mem_WPSet_iff.mp h).choose t else 0
theorem nseFlow_def (d : ℕ) (σ : ℝ) (hσ : (d : ℝ) / 2 + 6 < σ) (t : ℝ) (u₀ : Hdot d σ) :
    nseFlow d σ hσ t u₀ = by
      classical exact if h : u₀ ∈ WPSet d σ hσ t then (mem_WPSet_iff.mp h).choose t else 0 := by
  rfl
theorem nseFlow_eq_of_isMildSolution {d : ℕ} {σ : ℝ} {hσ : (d : ℝ) / 2 + 6 < σ} {t : ℝ}
    {u₀ : Hdot d σ} {u : ℝ → Hdot d σ} (hu : IsMildSolution d σ hσ t u) (hu0 : u 0 = u₀) :
    nseFlow d σ hσ t u₀ = u t := by
  classical
  have hmem : u₀ ∈ WPSet d σ hσ t := mem_WPSet_iff.mpr ⟨u, hu, hu0⟩
  rw [nseFlow_def, dite_eq_left hmem]
  exact eqOn_of_isMildSolution (mem_WPSet_iff.mp hmem).choose_spec.1 hu
    ((mem_WPSet_iff.mp hmem).choose_spec.2.trans hu0.symm) ⟨(isMildSolution_iff.mp hu).le, le_rfl⟩
theorem nseFlow_of_not_mem {d : ℕ} {σ : ℝ} {hσ : (d : ℝ) / 2 + 6 < σ} {t : ℝ} {u₀ : Hdot d σ}
    (h : u₀ ∉ WPSet d σ hσ t) : nseFlow d σ hσ t u₀ = 0 := by
  classical rw [nseFlow_def, dite_eq_right h]
theorem isMildSolution_nseFlow {d : ℕ} {σ : ℝ} {hσ : (d : ℝ) / 2 + 6 < σ} {T : ℝ}
    {u₀ : Hdot d σ} (h : u₀ ∈ WPSet d σ hσ T) :
    IsMildSolution d σ hσ T (fun t ↦ nseFlow d σ hσ t u₀) := by
  obtain ⟨u, hu, hu0⟩ := mem_WPSet_iff.mp h
  exact isMildSolution_iff.mpr ((isMildSolution_iff.mp hu).congr fun t ht ↦
    (nseFlow_eq_of_isMildSolution
      (isMildSolution_iff.mpr ((isMildSolution_iff.mp hu).mono le_rfl ht.1 ht.2)) hu0).symm)
theorem isDivFree_of_mem_WPSet {d : ℕ} {σ : ℝ} {hσ : (d : ℝ) / 2 + 6 < σ} {t : ℝ}
    {u₀ : Hdot d σ} (h : u₀ ∈ WPSet d σ hσ t) : IsDivFree u₀ := by
  obtain ⟨u, hu, hu0⟩ := mem_WPSet_iff.mp h
  exact hu0 ▸ (isMildSolution_iff.mp hu).isDivFree ⟨le_rfl, (isMildSolution_iff.mp hu).le⟩
theorem isDivFree_nseFlow {d : ℕ} {σ : ℝ} {hσ : (d : ℝ) / 2 + 6 < σ} (t : ℝ) (u₀ : Hdot d σ) :
    IsDivFree (nseFlow d σ hσ t u₀) := by
  by_cases h : u₀ ∈ WPSet d σ hσ t
  · obtain ⟨u, hu, hu0⟩ := mem_WPSet_iff.mp h; rw [nseFlow_eq_of_isMildSolution hu hu0]
    exact (isMildSolution_iff.mp hu).isDivFree ⟨(isMildSolution_iff.mp hu).le, le_rfl⟩
  · rw [nseFlow_of_not_mem h]; exact isDivFree_zero
private theorem isMildSolution_zero_const {d : ℕ} {σ : ℝ} (hσ : (d : ℝ) / 2 + 6 < σ)
    {u₀ : Hdot d σ} (hu₀ : IsDivFree u₀) : IsMildSolution d σ hσ 0 (fun _ ↦ u₀) :=
  isMildSolution_iff.mpr (isMildSolutionOn_of_duhamel hσ le_rfl continuousOn_const hu₀ fun t ht ↦ by
    have ht0 : t = 0 := le_antisymm ht.2 ht.1; subst ht0; simp [heatSemigroup_zero])
@[simp] theorem nseFlow_zero {d : ℕ} {σ : ℝ} {hσ : (d : ℝ) / 2 + 6 < σ} {u₀ : Hdot d σ}
    (hu₀ : IsDivFree u₀) : nseFlow d σ hσ 0 u₀ = u₀ :=
  nseFlow_eq_of_isMildSolution (isMildSolution_zero_const hσ hu₀) rfl
theorem WPSet_zero_eq (d : ℕ) (σ : ℝ) (hσ : (d : ℝ) / 2 + 6 < σ) :
    WPSet d σ hσ 0 = {u₀ | IsDivFree u₀} := by
  ext u₀; rw [mem_WPSet_iff]
  exact ⟨fun h ↦ isDivFree_of_mem_WPSet (mem_WPSet_iff.mpr h),
    fun hu₀ ↦ ⟨fun _ ↦ u₀, isMildSolution_zero_const hσ hu₀, rfl⟩⟩
theorem WPSet_of_neg {d : ℕ} {σ : ℝ} {hσ : (d : ℝ) / 2 + 6 < σ} {t : ℝ} (ht : t < 0) :
    WPSet d σ hσ t = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ h ↦
  let ⟨_, hu, _⟩ := mem_WPSet_iff.mp h; ht.not_ge (isMildSolution_iff.mp hu).le
theorem WPSet_mono {d : ℕ} {σ : ℝ} {hσ : (d : ℝ) / 2 + 6 < σ} {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) : WPSet d σ hσ t ⊆ WPSet d σ hσ s := fun _ h ↦
  let ⟨u, hu, hu0⟩ := mem_WPSet_iff.mp h
  mem_WPSet_iff.mpr ⟨u, isMildSolution_iff.mpr ((isMildSolution_iff.mp hu).mono le_rfl hs hst), hu0⟩

theorem mem_WPSet_add_iff {d : ℕ} {σ : ℝ} {hσ : (d : ℝ) / 2 + 6 < σ} {s r : ℝ} (hs : 0 ≤ s)
    (hr : 0 ≤ r) (u₀ : Hdot d σ) :
    u₀ ∈ WPSet d σ hσ (s + r) ↔ u₀ ∈ WPSet d σ hσ s ∧ nseFlow d σ hσ s u₀ ∈ WPSet d σ hσ r := by
  constructor
  · intro h
    obtain ⟨u, hu, hu0⟩ := mem_WPSet_iff.mp h; have hu' := isMildSolution_iff.mp hu
    have hus := nseFlow_eq_of_isMildSolution
      (isMildSolution_iff.mpr (hu'.mono le_rfl hs (by linarith))) hu0
    refine ⟨mem_WPSet_iff.mpr ⟨u, isMildSolution_iff.mpr (hu'.mono le_rfl hs (by linarith)), hu0⟩,
      mem_WPSet_iff.mpr ⟨fun τ ↦ u (s + τ),
        by simpa using isMildSolution_shift_iff.mpr (hu'.mono hs (by linarith) le_rfl),
        by simpa using hus.symm⟩⟩
  · rintro ⟨hs_m, hr_m⟩
    obtain ⟨u₁, hu₁, hu₁0⟩ := mem_WPSet_iff.mp hs_m; obtain ⟨u₂, hu₂, hu₂0⟩ := mem_WPSet_iff.mp hr_m
    let u : ℝ → Hdot d σ := fun τ ↦ if τ ≤ s then u₁ τ else u₂ (τ - s)
    have hus : u₁ s = u₂ 0 := by rw [← nseFlow_eq_of_isMildSolution hu₁ hu₁0, hu₂0]
    have hu_eq_1 : Set.EqOn u u₁ (Set.Icc 0 s) := fun τ hτ ↦
      ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hτ.2)
    have hu_eq_2 : Set.EqOn (fun τ ↦ u (s + τ)) u₂ (Set.Icc 0 r) := fun τ hτ ↦ by
      dsimp only [u]; rcases eq_or_lt_of_le hτ.1 with rfl | hpos
      · simp [hus]
      · rw [ite_eq_right_iff.mpr fun hle ↦ by linarith, add_sub_cancel_left]
    have hm2 : IsMildSolutionOn d σ hσ s (s + r) u := isMildSolution_shift_iff.mp (by
      rw [add_sub_cancel_left]
      exact isMildSolution_iff.mpr ((isMildSolution_iff.mp hu₂).congr hu_eq_2.symm))
    refine mem_WPSet_iff.mpr
      ⟨u, isMildSolution_iff.mpr (((isMildSolution_iff.mp hu₁).congr hu_eq_1.symm).trans hm2), ?_⟩
    dsimp only [u]; rw [ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hs), hu₁0]

theorem nseFlow_add {d : ℕ} {σ : ℝ} {hσ : (d : ℝ) / 2 + 6 < σ} {s r : ℝ} (hs : 0 ≤ s)
    (hr : 0 ≤ r) {u₀ : Hdot d σ} (h : u₀ ∈ WPSet d σ hσ (s + r)) :
    nseFlow d σ hσ (s + r) u₀ = nseFlow d σ hσ r (nseFlow d σ hσ s u₀) := by
  obtain ⟨u, hu, hu0⟩ := mem_WPSet_iff.mp h; have hu' := isMildSolution_iff.mp hu
  have hus := nseFlow_eq_of_isMildSolution
    (isMildSolution_iff.mpr (hu'.mono le_rfl hs (by linarith))) hu0
  have hshift : IsMildSolution d σ hσ r (fun τ ↦ u (s + τ)) := by
    simpa using isMildSolution_shift_iff.mpr (hu'.mono hs (by linarith) le_rfl)
  rw [nseFlow_eq_of_isMildSolution hu hu0,
    nseFlow_eq_of_isMildSolution hshift (by simpa using hus.symm)]

/-- Maximal forward existence time $T^\ast(u_0) \in [0, \infty]$ of the classical mild solution
starting from $u_0 \in \dot{H}^\sigma(\mathbb{T}^d)$. -/
def maxExistTime (d : ℕ) (σ : ℝ) (hσ : (d : ℝ) / 2 + 6 < σ) (u₀ : Hdot d σ) : ℝ≥0∞ :=
  sSup {r : ℝ≥0∞ | ∃ t : ℝ, 0 ≤ t ∧ ENNReal.ofReal t = r ∧ u₀ ∈ WPSet d σ hσ t}
theorem maxExistTime_def (d : ℕ) (σ : ℝ) (hσ : (d : ℝ) / 2 + 6 < σ) (u₀ : Hdot d σ) :
    maxExistTime d σ hσ u₀ =
      sSup {r : ℝ≥0∞ | ∃ t : ℝ, 0 ≤ t ∧ ENNReal.ofReal t = r ∧ u₀ ∈ WPSet d σ hσ t} := by rfl

theorem zero_lt_maxExistTime {d : ℕ} {σ : ℝ} {hσ : (d : ℝ) / 2 + 6 < σ} {u₀ : Hdot d σ}
    (hu₀ : IsDivFree u₀) : 0 < maxExistTime d σ hσ u₀ := by
  obtain ⟨δ, hδ, hex, _⟩ := exists_local_mildSolution_ball hσ (norm_nonneg u₀)
  obtain ⟨u, hu, hu0⟩ := hex u₀ hu₀ le_rfl
  exact (ENNReal.ofReal_pos.mpr hδ).trans_le
    (le_sSup ⟨δ, hδ.le, rfl, mem_WPSet_iff.mpr ⟨u, hu, hu0⟩⟩)

theorem mem_WPSet_iff_ofReal_lt_maxExistTime {d : ℕ} {σ : ℝ} {hσ : (d : ℝ) / 2 + 6 < σ}
    {t : ℝ} (ht : 0 ≤ t) {u₀ : Hdot d σ} :
    u₀ ∈ WPSet d σ hσ t ↔ ENNReal.ofReal t < maxExistTime d σ hσ u₀ := by
  constructor
  · intro hmem
    obtain ⟨δ, hδ, hex, _⟩ :=
      exists_local_mildSolution_ball hσ (norm_nonneg (nseFlow d σ hσ t u₀))
    obtain ⟨v, hv, hv0⟩ := hex (nseFlow d σ hσ t u₀) (isDivFree_nseFlow t u₀) le_rfl
    have hadd : u₀ ∈ WPSet d σ hσ (t + δ) :=
      (mem_WPSet_add_iff ht hδ.le u₀).mpr ⟨hmem, mem_WPSet_iff.mpr ⟨v, hv, hv0⟩⟩
    exact ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)).trans_le
      (le_sSup ⟨t + δ, by linarith, rfl, hadd⟩)
  · intro hlt; obtain ⟨r, ⟨s, hs, rfl, hs_mem⟩, htr⟩ := lt_sSup_iff.mp hlt
    exact WPSet_mono ht ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht).mp htr).le hs_mem

/-- Finite-time blowup alternative (Section 5.2, line 1218): if $u_0$ is divergence-free and
$T^\ast(u_0) < \infty$, then $\lim_{t \uparrow T^\ast(u_0)} \|\Phi_t(u_0)\|_{\dot{H}^\sigma} =
\infty$. -/
theorem blowup_alternative {d : ℕ} {σ : ℝ} {hσ : (d : ℝ) / 2 + 6 < σ} {u₀ : Hdot d σ}
    (hu₀ : IsDivFree u₀) (hfin : maxExistTime d σ hσ u₀ < ⊤) :
    Filter.Tendsto (fun t ↦ ‖nseFlow d σ hσ t u₀‖)
      (𝓝[<] (maxExistTime d σ hσ u₀).toReal) Filter.atTop := by
  set T : ℝ := (maxExistTime d σ hσ u₀).toReal
  have hT_pos : 0 < T := ENNReal.toReal_pos (zero_lt_maxExistTime hu₀).ne' hfin.ne
  have hT_eq : ENNReal.ofReal T = maxExistTime d σ hσ u₀ := ENNReal.ofReal_toReal hfin.ne
  rw [Filter.tendsto_atTop]; intro R
  obtain ⟨δ, hδ, hex, _⟩ := exists_local_mildSolution_ball hσ (le_max_right R 0)
  refine Filter.eventually_of_mem (Ioo_mem_nhdsLT (max_lt hT_pos (by linarith) :
    max 0 (T - δ / 2) < T)) fun t ht ↦ ?_
  have ht0 : 0 ≤ t := (le_max_left 0 _).trans ht.1.le
  have htu₀ : u₀ ∈ WPSet d σ hσ t := (mem_WPSet_iff_ofReal_lt_maxExistTime ht0).mpr <| by
    rw [← hT_eq]; exact (ENNReal.ofReal_lt_ofReal_iff hT_pos).mpr ht.2
  by_contra hlt
  obtain ⟨v, hv, hv0⟩ := hex (nseFlow d σ hσ t u₀) (isDivFree_nseFlow t u₀)
    ((not_le.mp hlt).le.trans (le_max_left R 0))
  have hadd : u₀ ∈ WPSet d σ hσ (t + δ) :=
    (mem_WPSet_add_iff ht0 hδ.le u₀).mpr ⟨htu₀, mem_WPSet_iff.mpr ⟨v, hv, hv0⟩⟩
  have hlt_T : ENNReal.ofReal (t + δ) < ENNReal.ofReal T :=
    hT_eq.symm ▸ (mem_WPSet_iff_ofReal_lt_maxExistTime (by linarith)).mp hadd
  linarith [(ENNReal.ofReal_lt_ofReal_iff hT_pos).mp hlt_T, ht.1, le_max_right 0 (T - δ / 2)]

/-! ### 3. Openness, Continuous Dependence, and Borel Measurability `(M3)` and `(M4)` -/

private theorem step_stability_induction {d : ℕ} {σ : ℝ} (hσ : (d : ℝ) / 2 + 6 < σ)
    {R δ : ℝ} (hδ : 0 < δ)
    (hball : ∀ x y : Hdot d σ, IsDivFree x → IsDivFree y → ‖x‖ ≤ R → ‖y‖ ≤ R →
      x ∈ WPSet d σ hσ δ ∧ (∀ ux uy : ℝ → Hdot d σ, IsMildSolution d σ hσ δ ux → ux 0 = x →
        IsMildSolution d σ hσ δ uy → uy 0 = y →
        ∀ s ∈ Set.Icc 0 δ, ‖ux s - uy s‖ ≤ 2 * ‖x - y‖)) (k : ℕ) :
    ∀ {T₀ : ℝ} {u₀ : Hdot d σ}, 0 ≤ T₀ → T₀ ≤ (k : ℝ) * δ → u₀ ∈ WPSet d σ hσ T₀ →
      (∀ τ ∈ Set.Icc 0 T₀, ‖nseFlow d σ hσ τ u₀‖ + 1 ≤ R) →
      ∀ v₀ : Hdot d σ, IsDivFree v₀ → ‖v₀ - u₀‖ < (1 / 2 : ℝ) ^ k →
        v₀ ∈ WPSet d σ hσ T₀ ∧ ∀ τ ∈ Set.Icc 0 T₀,
          ‖nseFlow d σ hσ τ v₀ - nseFlow d σ hσ τ u₀‖ ≤ 2 ^ k * ‖v₀ - u₀‖ := by
  induction k with
  | zero =>
    intro T₀ u₀ hT0 hTk hu₀ _ v₀ hv₀ _
    have hT_eq : T₀ = 0 := le_antisymm (by simpa using hTk) hT0; subst hT_eq
    refine ⟨(Set.ext_iff.mp (WPSet_zero_eq d σ hσ) v₀).mpr hv₀, fun τ hτ ↦ ?_⟩
    have hτ0 : τ = 0 := le_antisymm hτ.2 hτ.1; subst hτ0
    simp [nseFlow_zero hv₀, nseFlow_zero (isDivFree_of_mem_WPSet hu₀)]
  | succ k ih =>
    intro T₀ u₀ hT0 hTk hu₀ hbd v₀ hv₀ hnorm
    set T₁ : ℝ := min T₀ ((k : ℝ) * δ)
    have hT₁_0 : 0 ≤ T₁ := le_min hT0 (mul_nonneg (Nat.cast_nonneg k) hδ.le)
    have hT₁_T₀ : T₁ ≤ T₀ := min_le_left _ _
    have hrem_δ : T₀ - T₁ ≤ δ := by
      rcases le_total T₀ ((k : ℝ) * δ) with h | h
      · simp [T₁, h, hδ.le]
      · simp only [T₁, min_eq_right h]; push_cast at hTk; linarith
    obtain ⟨hv₁, hlip₁⟩ := ih hT₁_0 (min_le_right _ _) (WPSet_mono hT₁_0 hT₁_T₀ hu₀)
      (fun τ hτ ↦ hbd τ ⟨hτ.1, hτ.2.trans hT₁_T₀⟩) v₀ hv₀
      (hnorm.trans_le (pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ k)))
    set u₁ := nseFlow d σ hσ T₁ u₀; set v₁ := nseFlow d σ hσ T₁ v₀
    have hu₁_bd : ‖u₁‖ + 1 ≤ R := hbd T₁ ⟨hT₁_0, hT₁_T₀⟩
    have huv₁ : ‖v₁ - u₁‖ ≤ 2 ^ k * ‖v₀ - u₀‖ := hlip₁ T₁ ⟨hT₁_0, le_rfl⟩
    have huv₁_lt : ‖v₁ - u₁‖ < 1 / 2 := huv₁.trans_lt <| (mul_lt_mul_of_pos_left hnorm
      (by positivity)).trans_eq (by rw [pow_succ, ← mul_assoc, ← mul_pow]; norm_num)
    have hv₁_bd : ‖v₁‖ ≤ R := by
      have htri : ‖v₁‖ ≤ ‖u₁‖ + ‖v₁ - u₁‖ := by
        simpa [sub_eq_add_neg, add_comm] using norm_add_le u₁ (v₁ - u₁)
      linarith
    obtain ⟨hu₁_wp, hstab⟩ := hball u₁ v₁ (isDivFree_nseFlow T₁ u₀) (isDivFree_nseFlow T₁ v₀)
      (by linarith) hv₁_bd
    obtain ⟨hv₁_wp, _⟩ := hball v₁ u₁ (isDivFree_nseFlow T₁ v₀) (isDivFree_nseFlow T₁ u₀)
      hv₁_bd (by linarith)
    have hv₀_T₀ : v₀ ∈ WPSet d σ hσ T₀ := by
      rw [show T₀ = T₁ + (T₀ - T₁) by ring]
      exact (mem_WPSet_add_iff hT₁_0 (sub_nonneg.mpr hT₁_T₀) v₀).mpr
        ⟨hv₁, WPSet_mono (sub_nonneg.mpr hT₁_T₀) hrem_δ hv₁_wp⟩
    refine ⟨hv₀_T₀, fun τ hτ ↦ ?_⟩
    rcases le_total τ T₁ with hτ₁ | hτ₁
    · exact (hlip₁ τ ⟨hτ.1, hτ₁⟩).trans (mul_le_mul_of_nonneg_right
        (by rw [pow_succ]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k]) (norm_nonneg _))
    · have hτ_T₁ : 0 ≤ τ - T₁ := sub_nonneg.mpr hτ₁
      have heq_u : nseFlow d σ hσ τ u₀ = nseFlow d σ hσ (τ - T₁) u₁ := by
        simpa [add_sub_cancel] using nseFlow_add hT₁_0 hτ_T₁
          (by rw [add_sub_cancel]; exact WPSet_mono hτ.1 hτ.2 hu₀)
      have heq_v : nseFlow d σ hσ τ v₀ = nseFlow d σ hσ (τ - T₁) v₁ := by
        simpa [add_sub_cancel] using nseFlow_add hT₁_0 hτ_T₁
          (by rw [add_sub_cancel]; exact WPSet_mono hτ.1 hτ.2 hv₀_T₀)
      rw [heq_u, heq_v]
      have hstab_τ := hstab (fun s ↦ nseFlow d σ hσ s u₁) (fun s ↦ nseFlow d σ hσ s v₁)
        (isMildSolution_nseFlow hu₁_wp) (nseFlow_zero (isDivFree_nseFlow T₁ u₀))
        (isMildSolution_nseFlow hv₁_wp) (nseFlow_zero (isDivFree_nseFlow T₁ v₀))
        (τ - T₁) ⟨hτ_T₁, by linarith [hτ.2]⟩
      have hstab_rev : ‖nseFlow d σ hσ (τ - T₁) v₁ - nseFlow d σ hσ (τ - T₁) u₁‖ ≤
          2 * ‖v₁ - u₁‖ := by rwa [norm_sub_rev, norm_sub_rev v₁ u₁]
      exact hstab_rev.trans ((mul_le_mul_of_nonneg_left huv₁ (by norm_num)).trans_eq
        (by rw [pow_succ]; ring))

/-- Step-along-time openness and Lipschitz stability around any well-posed initial datum
$u_0 \in \mathrm{WP}(t)$. -/
theorem exists_ball_subset_WPSet_lipschitz {d : ℕ} {σ : ℝ} {hσ : (d : ℝ) / 2 + 6 < σ}
    {t : ℝ} (ht : 0 ≤ t) {u₀ : Hdot d σ} (hu₀ : u₀ ∈ WPSet d σ hσ t) :
    ∃ (r L : ℝ), 0 < r ∧ 0 < L ∧ ∀ v₀ : Hdot d σ, IsDivFree v₀ → ‖v₀ - u₀‖ < r →
      v₀ ∈ WPSet d σ hσ t ∧
        ∀ τ ∈ Set.Icc 0 t, ‖nseFlow d σ hσ τ v₀ - nseFlow d σ hσ τ u₀‖ ≤ L * ‖v₀ - u₀‖ := by
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := 0) (b := t)).exists_bound_of_continuousOn
    (isMildSolution_iff.mp (isMildSolution_nseFlow hu₀)).continuousOn
  set R : ℝ := max M₀ 0 + 1
  obtain ⟨δ, hδ, hex, hstab⟩ := exists_local_mildSolution_ball hσ (by positivity : 0 ≤ R)
  obtain ⟨k, hk⟩ := exists_nat_ge (t / δ)
  exact ⟨(1 / 2 : ℝ) ^ k, 2 ^ k, by positivity, by positivity, fun v₀ hv₀ hnorm ↦
    step_stability_induction hσ hδ (fun x y hx hy hRx hRy ↦
      ⟨let ⟨u, hu, hu0⟩ := hex x hx hRx; mem_WPSet_iff.mpr ⟨u, hu, hu0⟩,
        hstab x y hx hy hRx hRy⟩) k ht ((div_le_iff₀ hδ).mp hk) hu₀
      (fun τ hτ ↦ by linarith [hM₀ τ hτ, le_max_left M₀ 0]) v₀ hv₀ hnorm⟩

/-- Openness of $\mathrm{WP}(t)$ inside $\dot{H}^\sigma_{\mathrm{div}}(\mathbb{T}^d)$ for
every $t \ge 0$. -/
theorem isOpen_subtype_WPSet {d : ℕ} {σ : ℝ} {hσ : (d : ℝ) / 2 + 6 < σ} (t : ℝ) (ht : 0 ≤ t) :
    IsOpen {u : HdotDiv d σ | (u : Hdot d σ) ∈ WPSet d σ hσ t} := by
  rw [Metric.isOpen_iff]; rintro u hu
  obtain ⟨r, _, hr, _, hsub⟩ := exists_ball_subset_WPSet_lipschitz ht hu
  refine ⟨r, hr, fun v hv ↦ ?_⟩
  rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm] at hv
  exact (hsub v (mem_hdotDiv_iff.mp v.2) hv).1

/-- Continuity of $\Phi_t : \mathrm{WP}(t) \to \dot{H}^\sigma(\mathbb{T}^d)$ for $t \ge 0$. -/
theorem continuousOn_nseFlow {d : ℕ} {σ : ℝ} {hσ : (d : ℝ) / 2 + 6 < σ} (t : ℝ) (ht : 0 ≤ t) :
    ContinuousOn (nseFlow d σ hσ t) (WPSet d σ hσ t) := by
  rw [Metric.continuousOn_iff]; intro u₀ hu₀ ε hε
  obtain ⟨r, L, hr, hL, hsub⟩ := exists_ball_subset_WPSet_lipschitz ht hu₀
  refine ⟨min r (ε / L), lt_min hr (div_pos hε hL), fun v₀ hv₀ hdist ↦ ?_⟩
  rw [dist_eq_norm] at hdist ⊢
  exact ((hsub v₀ (isDivFree_of_mem_WPSet hv₀) (hdist.trans_le (min_le_left _ _))).2 t
    ⟨ht, le_rfl⟩).trans_lt ((mul_lt_mul_of_pos_left (hdist.trans_le (min_le_right _ _))
      hL).trans_eq (mul_div_cancel₀ ε hL.ne'))

/-- Joint openness of $\{(t, u_0) \in (0, \infty) \times \dot{H}^\sigma_{\mathrm{div}}(\mathbb{T}^d)
: u_0 \in \mathrm{WP}(t)\}$. -/
theorem isOpen_joint_WPSet {d : ℕ} {σ : ℝ} (hσ : (d : ℝ) / 2 + 6 < σ) :
    IsOpen {p : ℝ × HdotDiv d σ | 0 < p.1 ∧ (p.2 : Hdot d σ) ∈ WPSet d σ hσ p.1} := by
  rw [isOpen_iff_forall_mem_open]; rintro ⟨t, u⟩ ⟨ht, hu⟩
  set v : Hdot d σ := nseFlow d σ hσ t (u : Hdot d σ)
  obtain ⟨δ, hδ, hex, _⟩ := exists_local_mildSolution_ball hσ (by positivity : 0 ≤ ‖v‖ + 1)
  obtain ⟨r, L, hr, hL, hsub⟩ := exists_ball_subset_WPSet_lipschitz ht.le hu
  refine ⟨Set.Ioo (t / 2) (t + δ) ×ˢ Metric.ball u (min r (1 / L)), fun ⟨s, w⟩ ⟨hs, hw⟩ ↦ ?_,
    isOpen_Ioo.prod Metric.isOpen_ball,
    ⟨⟨by linarith, by linarith⟩, Metric.mem_ball_self (lt_min hr (one_div_pos.mpr hL))⟩⟩
  have hs0 : 0 < s := by linarith [hs.1]
  rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm] at hw
  have hw_step := hsub (w : Hdot d σ) (mem_hdotDiv_iff.mp w.2) (hw.trans_le (min_le_left _ _))
  refine ⟨hs0, ?_⟩
  rcases le_or_gt s t with hst | hts
  · exact WPSet_mono hs0.le hst hw_step.1
  · set wt := nseFlow d σ hσ t (w : Hdot d σ)
    have hw_lip : ‖wt - v‖ < 1 := (hw_step.2 t ⟨ht.le, le_rfl⟩).trans_lt
      ((mul_lt_mul_of_pos_left (hw.trans_le (min_le_right _ _)) hL).trans_eq
        (mul_div_cancel₀ 1 hL.ne'))
    have hw_norm : ‖wt‖ ≤ ‖v‖ + 1 := by
      have htri : ‖wt‖ ≤ ‖v‖ + ‖wt - v‖ := by
        simpa [sub_eq_add_neg, add_comm] using norm_add_le v (wt - v)
      linarith
    obtain ⟨sol, hsol, hsol0⟩ := hex wt (isDivFree_nseFlow t _) hw_norm
    rw [show s = t + (s - t) by ring]
    exact (mem_WPSet_add_iff ht.le (sub_nonneg.mpr hts.le) _).mpr ⟨hw_step.1,
      WPSet_mono (sub_nonneg.mpr hts.le) (by linarith [hs.2])
        (mem_WPSet_iff.mpr ⟨sol, hsol, hsol0⟩)⟩

private theorem continuousOn_joint_nseFlow_nonneg {d : ℕ} {σ : ℝ} (hσ : (d : ℝ) / 2 + 6 < σ) :
    ContinuousOn (fun p : ℝ × Hdot d σ ↦ nseFlow d σ hσ p.1 p.2)
      {p : ℝ × Hdot d σ | 0 ≤ p.1 ∧ p.2 ∈ WPSet d σ hσ p.1} := by
  rw [Metric.continuousOn_iff]; rintro ⟨t₀, u₀⟩ ⟨ht₀, hu₀⟩ ε hε
  obtain ⟨δ, hδ, hex, _⟩ := exists_local_mildSolution_ball hσ (norm_nonneg (nseFlow d σ hσ t₀ u₀))
  obtain ⟨v, hv, hv0⟩ := hex (nseFlow d σ hσ t₀ u₀) (isDivFree_nseFlow t₀ u₀) le_rfl
  have hu₀_ext : u₀ ∈ WPSet d σ hσ (t₀ + δ) :=
    (mem_WPSet_add_iff ht₀ hδ.le u₀).mpr ⟨hu₀, mem_WPSet_iff.mpr ⟨v, hv, hv0⟩⟩
  obtain ⟨η, hη, ht_cont⟩ := Metric.continuousOn_iff.mp
    (isMildSolution_iff.mp (isMildSolution_nseFlow hu₀_ext)).continuousOn
    t₀ ⟨ht₀, by linarith⟩ (ε / 2) (half_pos hε)
  obtain ⟨r, L, hr, hL, hsub⟩ :=
    exists_ball_subset_WPSet_lipschitz (by linarith : 0 ≤ t₀ + δ) hu₀_ext
  set ρ : ℝ := min (min δ η) (min r (ε / (2 * L)))
  refine ⟨ρ, lt_min (lt_min hδ hη) (lt_min hr (div_pos hε (by positivity))),
    fun ⟨s, v₀⟩ ⟨hs0, hv₀⟩ hp ↦ ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at hp
  have hs_lt_δ : s < t₀ + δ := by
    have := lt_of_lt_of_le hp.1 ((min_le_left _ _).trans (min_le_left _ _))
    rw [Real.dist_eq, abs_lt] at this; linarith
  have hv_dist : ‖v₀ - u₀‖ < ρ := by rw [← dist_eq_norm]; exact hp.2
  have h1 : ‖nseFlow d σ hσ s v₀ - nseFlow d σ hσ s u₀‖ < ε / 2 :=
    ((hsub v₀ (isDivFree_of_mem_WPSet hv₀) (hv_dist.trans_le
      ((min_le_right _ _).trans (min_le_left _ _)))).2 s ⟨hs0, hs_lt_δ.le⟩).trans_lt
      ((mul_lt_mul_of_pos_left (hv_dist.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
        hL).trans_eq (by field_simp [hL.ne']))
  have h2 : ‖nseFlow d σ hσ s u₀ - nseFlow d σ hσ t₀ u₀‖ < ε / 2 := by
    rw [← dist_eq_norm]
    exact ht_cont s ⟨hs0, hs_lt_δ.le⟩ (hp.1.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  rw [dist_eq_norm]; exact ((norm_sub_le_norm_sub_add_norm_sub _ (nseFlow d σ hσ s u₀) _).trans_lt
    (add_lt_add h1 h2)).trans_eq (add_halves ε)

/-- Joint continuity of $(t, u_0) \mapsto \Phi_t(u_0)$ on $\{(t, u_0) \in (0, \infty) \times
\dot{H}^\sigma_{\mathrm{div}}(\mathbb{T}^d) : u_0 \in \mathrm{WP}(t)\}$. -/
theorem continuousOn_joint_nseFlow {d : ℕ} {σ : ℝ} (hσ : (d : ℝ) / 2 + 6 < σ) :
    ContinuousOn (fun p : ℝ × Hdot d σ ↦ nseFlow d σ hσ p.1 p.2)
      {p : ℝ × Hdot d σ | 0 < p.1 ∧ IsDivFree p.2 ∧ p.2 ∈ WPSet d σ hσ p.1} :=
  (continuousOn_joint_nseFlow_nonneg hσ).mono fun _ hp ↦ ⟨hp.1.le, hp.2.2⟩

/-- Property `(M3)` (domain part): $\mathrm{WP}(t)$ is Borel measurable in
$\dot{H}^\sigma(\mathbb{T}^d)$ for every $t \in \mathbb{R}$. -/
theorem measurableSet_WPSet {d : ℕ} {σ : ℝ} (hσ : (d : ℝ) / 2 + 6 < σ) (t : ℝ) :
    MeasurableSet (WPSet d σ hσ t) := by
  by_cases ht : t < 0
  · rw [WPSet_of_neg ht]; exact MeasurableSet.empty
  · obtain ⟨U, hU, hpre⟩ :=
      isOpen_induced_iff.mp (isOpen_subtype_WPSet (hσ := hσ) t (not_lt.mp ht))
    have heq : WPSet d σ hσ t = (HdotDiv d σ : Set (Hdot d σ)) ∩ U := by
      ext u₀; refine ⟨fun hu₀ ↦ ⟨mem_hdotDiv_iff.mpr (isDivFree_of_mem_WPSet hu₀), ?_⟩,
        fun ⟨hdiv, huU⟩ ↦ ?_⟩
      · exact show (⟨u₀, mem_hdotDiv_iff.mpr (isDivFree_of_mem_WPSet hu₀)⟩ : HdotDiv d σ) ∈
          Subtype.val ⁻¹' U from hpre ▸ hu₀
      · have hmem : (⟨u₀, hdiv⟩ : HdotDiv d σ) ∈ Subtype.val ⁻¹' U := huU; rwa [hpre] at hmem
    rw [heq]; exact isClosed_hdotDiv.measurableSet.inter hU.measurableSet

/-- Property `(M3)` (distributional domain part): $\mathrm{WP}(t)$ is a Borel
subset of $\mathscr{D}'(\mathbb{T}^d; \mathbb{R}^d)$ for every $t \in \mathbb{R}$. -/
theorem measurableSet_WPSetDist {d : ℕ} {σ : ℝ} (hσ : (d : ℝ) / 2 + 6 < σ) (t : ℝ) :
    MeasurableSet (WPSetDist d σ hσ t) :=
  Hdot.measurableEmbedding_toDist.measurableSet_image.mpr (measurableSet_WPSet hσ t)

/-- Property `(M3)` (map part): the solution map $\Phi_t$ is Borel measurable on
$\dot{H}^\sigma(\mathbb{T}^d)$ for every $t \in \mathbb{R}$. -/
theorem measurable_nseFlow {d : ℕ} {σ : ℝ} (hσ : (d : ℝ) / 2 + 6 < σ) (t : ℝ) :
    Measurable (nseFlow d σ hσ t) := by
  by_cases ht : t < 0
  · rw [show nseFlow d σ hσ t = fun _ ↦ 0 from funext fun u₀ ↦
      nseFlow_of_not_mem (by rw [WPSet_of_neg ht]; exact Set.notMem_empty u₀)]
    exact measurable_const
  · classical
    rw [show nseFlow d σ hσ t = (WPSet d σ hσ t).piecewise (nseFlow d σ hσ t) 0 from funext fun u₀
      ↦ by by_cases h : u₀ ∈ WPSet d σ hσ t <;> simp [Set.piecewise, h, nseFlow_of_not_mem]]
    exact (continuousOn_nseFlow t (not_lt.mp ht)).measurable_piecewise continuousOn_const
      (measurableSet_WPSet hσ t)

/-- Borel inverse of `Hdot.toDist` on $\mathscr{D}'(\mathbb{T}^d; \mathbb{R}^d)$, extended by $0$
outside $\dot{H}^s(\mathbb{T}^d)$. -/
def toHdotOrZero (d : ℕ) (s : ℝ) (T : PeriodicVecDist d) : Hdot d s := by
  classical exact if h : T ∈ Set.range (Hdot.toDist (d := d) (s := s)) then h.choose else 0
theorem toHdotOrZero_def (d : ℕ) (s : ℝ) (T : PeriodicVecDist d) :
    toHdotOrZero d s T = by
      classical exact if h : T ∈ Set.range (Hdot.toDist (d := d) (s := s)) then h.choose else 0 :=
  by rfl
@[simp] theorem toHdotOrZero_toDist {d : ℕ} {s : ℝ} (u : Hdot d s) :
    toHdotOrZero d s (Hdot.toDist u) = u := by
  classical have h : Hdot.toDist u ∈ Set.range (Hdot.toDist (d := d) (s := s)) := ⟨u, rfl⟩
  rw [toHdotOrZero_def, dite_eq_left h]; exact Hdot.toDist_injective h.choose_spec
theorem toDist_toHdotOrZero {d : ℕ} {s : ℝ} {T : PeriodicVecDist d}
    (h : T ∈ Set.range (Hdot.toDist (d := d) (s := s))) :
    Hdot.toDist (toHdotOrZero d s T) = T := by
  classical rw [toHdotOrZero_def, dite_eq_left h]; exact h.choose_spec
theorem toHdotOrZero_of_notMem {d : ℕ} {s : ℝ} {T : PeriodicVecDist d}
    (h : T ∉ Set.range (Hdot.toDist (d := d) (s := s))) : toHdotOrZero d s T = 0 := by
  classical rw [toHdotOrZero_def, dite_eq_right h]
theorem measurable_toHdotOrZero (d : ℕ) (s : ℝ) : Measurable (toHdotOrZero d s) := by
  intro A hA; by_cases h0 : (0 : Hdot d s) ∈ A
  · have hpre : toHdotOrZero d s ⁻¹' A =
        (Hdot.toDist '' A) ∪ (Set.range (Hdot.toDist (d := d) (s := s)))ᶜ := by
      ext T; refine ⟨fun hT ↦ ?_, fun hT ↦ ?_⟩
      · by_cases hr : T ∈ Set.range (Hdot.toDist (d := d) (s := s))
        · exact Or.inl ⟨toHdotOrZero d s T, hT, toDist_toHdotOrZero hr⟩
        · exact Or.inr hr
      · rcases hT with ⟨u, huA, rfl⟩ | hnr
        · simpa using huA
        · rw [Set.mem_preimage, toHdotOrZero_of_notMem hnr]; exact h0
    rw [hpre]; exact (Hdot.measurableEmbedding_toDist.measurableSet_image.mpr hA).union
      Hdot.measurableSet_range_toDist.compl
  · have hpre : toHdotOrZero d s ⁻¹' A = Hdot.toDist '' A := by
      ext T; refine ⟨fun hT ↦ ?_, fun ⟨u, huA, hEq⟩ ↦ ?_⟩
      · have hr : T ∈ Set.range (Hdot.toDist (d := d) (s := s)) := by
          by_contra hnr; rw [Set.mem_preimage, toHdotOrZero_of_notMem hnr] at hT; exact h0 hT
        exact ⟨toHdotOrZero d s T, hT, toDist_toHdotOrZero hr⟩
      · subst hEq; simpa using huA
    rw [hpre]; exact Hdot.measurableEmbedding_toDist.measurableSet_image.mpr hA

/-- Joint Borel measurability of the well-posedness locus in
$\mathbb{R} \times \dot{H}^\sigma(\mathbb{T}^d)$. -/
theorem measurableSet_joint_WPSet {d : ℕ} {σ : ℝ} (hσ : (d : ℝ) / 2 + 6 < σ) :
    MeasurableSet {p : ℝ × Hdot d σ | 0 < p.1 ∧ p.2 ∈ WPSet d σ hσ p.1} := by
  have hind : Topology.IsInducing (Prod.map (id : ℝ → ℝ) (Subtype.val : HdotDiv d σ → Hdot d σ)) :=
    Topology.IsInducing.id.prodMap Topology.IsInducing.subtypeVal
  obtain ⟨U, hU, hpre⟩ := hind.isOpen_iff.mp (isOpen_joint_WPSet hσ)
  have heq : {p : ℝ × Hdot d σ | 0 < p.1 ∧ p.2 ∈ WPSet d σ hσ p.1} =
      (Set.univ ×ˢ (HdotDiv d σ : Set (Hdot d σ))) ∩ U := by
    ext ⟨t, u₀⟩; refine ⟨fun ⟨ht, hu₀⟩ ↦ ?_, fun ⟨⟨_, hu_div⟩, huU⟩ ↦ ?_⟩
    · have hdiv := mem_hdotDiv_iff.mpr (isDivFree_of_mem_WPSet hu₀)
      exact ⟨⟨trivial, hdiv⟩, show (t, (⟨u₀, hdiv⟩ : HdotDiv d σ)) ∈
        Prod.map (id : ℝ → ℝ) (Subtype.val : HdotDiv d σ → Hdot d σ) ⁻¹' U from hpre ▸ ⟨ht, hu₀⟩⟩
    · have hmem : (t, (⟨u₀, hu_div⟩ : HdotDiv d σ)) ∈
          Prod.map (id : ℝ → ℝ) (Subtype.val : HdotDiv d σ → Hdot d σ) ⁻¹' U := huU
      rwa [hpre] at hmem
  rw [heq]; exact (MeasurableSet.univ.prod isClosed_hdotDiv.measurableSet).inter hU.measurableSet

/-- Joint Borel measurability of $(t, u_0) \mapsto \Phi_t(u_0)$ on
$\mathbb{R} \times \dot{H}^\sigma(\mathbb{T}^d)$. -/
theorem measurable_joint_nseFlow {d : ℕ} {σ : ℝ} (hσ : (d : ℝ) / 2 + 6 < σ) :
    Measurable (fun p : ℝ × Hdot d σ ↦ nseFlow d σ hσ p.1 p.2) := by
  classical
  let D : Set (ℝ × Hdot d σ) := {p | 0 ≤ p.1 ∧ p.2 ∈ WPSet d σ hσ p.1}
  have hD_meas : MeasurableSet D := by
    have hD_eq : D = {p : ℝ × Hdot d σ | 0 < p.1 ∧ p.2 ∈ WPSet d σ hσ p.1} ∪
        ({(0 : ℝ)} ×ˢ (HdotDiv d σ : Set (Hdot d σ))) := by
      ext ⟨t, u₀⟩
      simp only [D, Set.mem_ofPred_eq, Set.mem_union, Set.mem_prod, Set.mem_singleton_iff]
      refine ⟨fun ⟨ht, hu₀⟩ ↦ (eq_or_lt_of_le ht).elim
        (fun h0 ↦ Or.inr ⟨h0.symm, mem_hdotDiv_iff.mpr (isDivFree_of_mem_WPSet hu₀)⟩)
        (fun hpos ↦ Or.inl ⟨hpos, hu₀⟩), fun h ↦ h.elim (fun ⟨hpos, hu₀⟩ ↦ ⟨hpos.le, hu₀⟩)
        (fun ⟨h0, hdiv⟩ ↦ ⟨h0.symm.le, h0 ▸ (Set.ext_iff.mp (WPSet_zero_eq d σ hσ) u₀).mpr
          (mem_hdotDiv_iff.mp hdiv)⟩)⟩
    rw [hD_eq]; exact (measurableSet_joint_WPSet hσ).union
      ((measurableSet_singleton 0).prod isClosed_hdotDiv.measurableSet)
  rw [show (fun p : ℝ × Hdot d σ ↦ nseFlow d σ hσ p.1 p.2) =
      D.piecewise (fun p : ℝ × Hdot d σ ↦ nseFlow d σ hσ p.1 p.2) 0 from funext fun p ↦ by
    by_cases hp : p ∈ D
    · simp [Set.piecewise, hp]
    · have hnot : p.2 ∉ WPSet d σ hσ p.1 := fun hmem ↦ (lt_or_ge p.1 0).elim
        (fun hneg ↦ by rw [WPSet_of_neg hneg] at hmem; exact hmem) (fun hnn ↦ hp ⟨hnn, hmem⟩)
      simp [Set.piecewise, hp, nseFlow_of_not_mem hnot]]
  exact (continuousOn_joint_nseFlow_nonneg hσ).measurable_piecewise continuousOn_const hD_meas

/-- Property `(M4)` (joint well-posedness locus):
$\{(t, u_0) \in (0, \infty) \times \mathscr{D}'(\mathbb{T}^d) : u_0 \in \mathrm{WP}(t)\}$ is
measurable with respect to $\mathcal{B}(\mathbb{R}) \otimes \mathcal{B}(\mathscr{D}')$. -/
theorem measurableSet_joint_WPSetDist {d : ℕ} {σ : ℝ} (hσ : (d : ℝ) / 2 + 6 < σ) :
    MeasurableSet {p : ℝ × PeriodicVecDist d | 0 < p.1 ∧ p.2 ∈ WPSetDist d σ hσ p.1} := by
  have heq : {p : ℝ × PeriodicVecDist d | 0 < p.1 ∧ p.2 ∈ WPSetDist d σ hσ p.1} =
      (Set.univ ×ˢ Set.range (Hdot.toDist (d := d) (s := σ))) ∩
        ((fun p : ℝ × PeriodicVecDist d ↦ (p.1, toHdotOrZero d σ p.2)) ⁻¹'
          {q : ℝ × Hdot d σ | 0 < q.1 ∧ q.2 ∈ WPSet d σ hσ q.1}) := by
    ext ⟨t, T⟩
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, true_and,
      Set.mem_preimage, WPSetDist_def, Set.mem_image]
    constructor
    · rintro ⟨ht, u, hu, rfl⟩; exact ⟨⟨u, rfl⟩, ht, by simpa using hu⟩
    · rintro ⟨hr, ht, hwp⟩; exact ⟨ht, toHdotOrZero d σ T, hwp, toDist_toHdotOrZero hr⟩
  rw [heq]; exact (MeasurableSet.univ.prod Hdot.measurableSet_range_toDist).inter
    ((measurableSet_joint_WPSet hσ).preimage
      (measurable_fst.prodMk ((measurable_toHdotOrZero d σ).comp measurable_snd)))

/-- Property `(M4)` (joint flow measurability):
$(t, T) \mapsto \Phi_t(T_{\dot{H}^\sigma})$ is measurable with respect to
$\mathcal{B}(\mathbb{R}) \otimes \mathcal{B}(\mathscr{D}')$. -/
theorem measurable_joint_nseFlowDist {d : ℕ} {σ : ℝ} (hσ : (d : ℝ) / 2 + 6 < σ) :
    Measurable (fun p : ℝ × PeriodicVecDist d ↦ nseFlow d σ hσ p.1 (toHdotOrZero d σ p.2)) :=
  (measurable_joint_nseFlow hσ).comp
    (measurable_fst.prodMk ((measurable_toHdotOrZero d σ).comp measurable_snd))

/-! ### 4. Non-Vacuity on the Zero Solution -/

theorem zero_mem_WPSet {d : ℕ} {σ : ℝ} (hσ : (d : ℝ) / 2 + 6 < σ) {t : ℝ} (ht : 0 ≤ t) :
    (0 : Hdot d σ) ∈ WPSet d σ hσ t := by
  refine mem_WPSet_iff.mpr ⟨fun _ ↦ 0, isMildSolution_iff.mpr ?_, rfl⟩
  refine isMildSolutionOn_of_duhamel hσ ht continuousOn_const isDivFree_zero fun τ _ ↦ ?_
  have hdu : duhamelNSE (by linarith : (d : ℝ) / 2 + 1 < σ) (fun _ ↦ (0 : Hdot d σ)) 0 τ = 0 := by
    rw [duhamelNSE_def]; refine setIntegral_eq_zero_of_forall_eq_zero fun r _ ↦ ?_
    by_cases hrτ : r < τ
    · rw [duhamelNSEIntegrand_of_lt _ _ hrτ, nseBOn_zero, map_zero]
    · rw [duhamelNSEIntegrand_of_le _ _ (not_lt.mp hrτ)]
  simp [hdu]

theorem maxExistTime_zero_eq_top {d : ℕ} {σ : ℝ} (hσ : (d : ℝ) / 2 + 6 < σ) :
    maxExistTime d σ hσ (0 : Hdot d σ) = ⊤ := by
  by_contra hne
  set T : ℝ := (maxExistTime d σ hσ (0 : Hdot d σ)).toReal
  have hle : ENNReal.ofReal (T + 1) ≤ maxExistTime d σ hσ (0 : Hdot d σ) :=
    le_sSup ⟨T + 1, by positivity, rfl, zero_mem_WPSet hσ (by positivity)⟩
  linarith [(ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    ((ENNReal.ofReal_toReal hne).symm ▸ hle)]

end Papers.arxiv_2610_23591
