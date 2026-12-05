module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sören von der Gracht, Alexander Lohse,
   "Design of Hierarchical Excitable Networks", arXiv:2603.06157 (v2),
   https://arxiv.org/abs/2603.06157v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_06157.SimplexSimplexNonConn

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Slice Heteroclinic Non-Connection and Complete Two-Level Realization

Completes the formalization of Section 2.1 (`subsec:ex-het`), Theorem `thm:simplex_simplex`,
Section 3.4, and Section 3.5 (`subsec:modification`) of *Design of Hierarchical Excitable Networks*
(`arXiv:2603.06157v2`).

## Main declarations

* `simplexSimplexAdaptedVF_no_sub_slice_heteroclinic_of_neg`: when `α j i m < 0` (`i ≠ m`),
  no maximal trajectory of `simplexSimplexAdaptedVF` initialized in `affineSlice N n j` forms a
  heteroclinic connection `[subEqSet j i → subEqSet j m]`.
* `hasExcitableConn_of_mem_trajAlphaLimit`, `excitableThreshold_eq_zero_of_mem_trajAlphaLimit`:
  any point `ξ ∈ trajAlphaLimit J γ` of a trajectory converging forward into `S₂` gives an
  excitable connection `[{ξ} → S₂]_δ` for every `δ > 0`, hence zero threshold and non-properness
  (Section 2.1 depth-2 cycle-to-equilibrium example).
* `hasExcitableConn_of_hasHeteroclinicConn`: every heteroclinic connection `[S₁ → S₂]` produces
  an excitable connection `[S₁ → S₂]_δ` for every `δ > 0`.
* `IsHierarchicalTwoPlaneRealization`: full two-level hierarchical realization predicate combining
  lower-level heteroclinic and 2-plane excitable realizations in `affineSlice N n j` with
  superstructure excitable realization and 2-plane non-connection / non-heteroclinic obstructions.
* `simplexSimplexAdaptedVF_realizes_hierarchical`: main two-level realization theorem for
  `simplexSimplexAdaptedVF` (`0 < ε < 2`, `0 < Φ, Ψ, Ω`) under `IsSimplexCoeff`.
* `simplexSimplexVF_realizes_hierarchical`,
  `simplexSimplexVF_realizes_hierarchical_of_lt_sqrt2_div_2`: specializations to `simplexSimplexVF`
  (`Φ = Ψ = Ω = 1`, including `0 < ε < √2 / 2`).
* `excitableThreshold_eq_zero_of_forall_pos`, `not_isProperExcitableConn_of_forall_pos`,
  `simplexSimplexAdaptedVF_excitableThreshold_eq_zero`: zero threshold and non-properness of
  superstructure excitable connections (`Section 3.4`).
* `simplexSimplexAdaptedVF_excitableConn_not_heteroclinic`: witnesses each superstructure
  excitable connection `[subNetwork ... j → subNetwork ... k]_δ` with a maximal trajectory whose
  `α`-limit set is empty (`trajAlphaLimit J γ = ∅`).

## Source correspondence

* `paper1_revision.tex:165-167, 180-186` (Section 2.1, `subsec:ex-het`: depth-2 heteroclinic
  examples, excitable threshold, and zero-threshold excitable connections).
* `paper1_revision.tex:300-358` (`thm:simplex_simplex`: two-level hierarchical realization).
* `paper1_revision.tex:375-380` (Section 3.4: thresholds and non-properness of excitable
  connections).
* `paper1_revision.tex:383-405` (Section 3.5, `subsec:modification`: time-scale parameters).

## Formalization notes

* Non-connection in `paper1_revision.tex:209, 302, 351` holds inside the coordinate 2-planes
  `{X_l = 0 | l ≠ j, k}` (`IsHierarchicalTwoPlaneRealization`) rather than globally across
  length-2 paths (`Errata`).
-/

@[expose] public section

namespace Papers.arxiv_2603_06157

open Filter Metric Set Topology

section SliceHeteroclinicObstruction

private lemma mapClusterPt_congr_eq_tail {X : Type*} [TopologicalSpace X]
    {F : Filter ℝ} {u v : ℝ → X} (h : ∀ᶠ t in F, u t = v t) {z : X}
    (hz : MapClusterPt z F u) : MapClusterPt z F v := by
  rw [mapClusterPt_iff_frequently] at hz ⊢
  intro U hU
  exact (hz U hU).mp (Filter.Eventually.mono h fun _ heq hu ↦ heq ▸ hu)

private lemma eq_of_mapClusterPt_tendsto_tail {E : Type*} [TopologicalSpace E] [T2Space E]
    {L : Filter ℝ} {γ : ℝ → E} {w ξ : E} (hw : MapClusterPt w L γ)
    (hlim : Tendsto γ L (𝓝 ξ)) : w = ξ := by
  by_contra hne
  obtain ⟨U, V, hUo, hVo, hwU, hξV, hdisj⟩ := t2_separation hne
  have hfreq := (mapClusterPt_iff_frequently.mp hw) U (hUo.mem_nhds hwU)
  have hev := hlim.eventually (hVo.mem_nhds hξV)
  obtain ⟨t, htV, htU⟩ := (hev.and_frequently hfreq).exists
  exact hdisj.notMem_of_mem_left htU htV

private lemma tendsto_atBot_of_mapClusterPt_singleton_tail {E : Type*} [MetricSpace E]
    [ProperSpace E] {η : ℝ → E} (hη : Continuous η) {x : E}
    (hcl : MapClusterPt x atBot η) (huniq : ∀ z, MapClusterPt z atBot η → z = x) :
    Tendsto η atBot (𝓝 x) := by
  by_contra hnot
  rw [Metric.tendsto_nhds] at hnot
  push Not at hnot
  obtain ⟨r, hr, hfreq_out⟩ := hnot
  have hfreq_in : ∃ᶠ t in atBot, dist (η t) x < r / 2 :=
    (mapClusterPt_iff_frequently.mp hcl) (Metric.ball x (r / 2))
      (Metric.ball_mem_nhds x (half_pos hr))
  have hfreq_sph : ∃ᶠ t in atBot, η t ∈ Metric.sphere x (r / 2) := by
    rw [Filter.frequently_atBot] at hfreq_out hfreq_in ⊢
    intro M
    obtain ⟨t₁, ht₁M, ht₁⟩ := hfreq_in M
    obtain ⟨t₂, ht₂t₁, ht₂⟩ := hfreq_out t₁
    obtain ⟨t, ht, hdist⟩ := intermediate_value_Icc' ht₂t₁
      (hη.dist continuous_const).continuousOn ⟨ht₁.le, (half_le_self hr.le).trans ht₂⟩
    exact ⟨t, ht.2.trans ht₁M, by simpa [Metric.mem_sphere] using hdist⟩
  have hcomp : IsCompact (Metric.sphere x (r / 2)) := isCompact_sphere x (r / 2)
  have hfreq_map : ∃ᶠ y in Filter.map η atBot, y ∈ Metric.sphere x (r / 2) :=
    Filter.frequently_map.mpr hfreq_sph
  obtain ⟨z, hz_sph, hz_cl⟩ := hcomp.exists_clusterPt_of_frequently hfreq_map
  have hz_eq := huniq z hz_cl
  rw [hz_eq, Metric.mem_sphere, dist_self] at hz_sph
  linarith

/-- Global heteroclinic non-connection for `simplexVF M`: if `i ≠ m` and `M i m < 0`, then
no heteroclinic connection `HasHeteroclinicConn (simplexVF M) {basisVec i} {basisVec m}`
exists on `EuclideanSpace ℝ (Fin d)`. -/
private lemma simplexVF_not_heteroclinic_of_neg {d : ℕ}
    {M : Matrix (Fin d) (Fin d) ℝ} {i m : Fin d} (him : i ≠ m) (him_neg : M i m < 0)
    (hhet : HasHeteroclinicConn (simplexVF M) {basisVec i} {basisVec m}) : False := by
  classical
  rcases hhet with ⟨J, η, hmax, ha_ne, ha_sub, ho_ne, ho_sub⟩
  have hη : IsIntegralCurve (simplexVF M) J η := hmax.1
  have hIic : Iic (0 : ℝ) ⊆ J := by
    by_contra hnot
    rw [trajAlphaLimit_def] at ha_ne
    simp [hnot] at ha_ne
  have hIci : Ici (0 : ℝ) ⊆ J := by
    by_contra hnot
    rw [trajOmegaLimit_def] at ho_ne
    simp [hnot] at ho_ne
  have hJ_univ : J = univ := by
    ext t
    refine ⟨fun _ ↦ mem_univ t, fun _ ↦ ?_⟩
    rcases le_total 0 t with ht | ht
    · exact hIci ht
    · exact hIic ht
  have hη_cont : Continuous η := continuous_iff_continuousAt.mpr fun t ↦
    (hη.2.2.2 t (hJ_univ ▸ mem_univ t)).continuousAt
  have hcl_i : MapClusterPt (basisVec i) atBot η := by
    rcases ha_ne with ⟨z, hz⟩
    have hzeq : z = basisVec i := mem_singleton_iff.mp (ha_sub hz)
    subst hzeq
    rwa [trajAlphaLimit_of_Iic_subset hIic, mem_omegaLimit_singleton_iff_mapClusterPt] at hz
  have hbot := tendsto_atBot_of_mapClusterPt_singleton_tail hη_cont hcl_i fun z hz ↦
    mem_singleton_iff.mp (ha_sub (by
      rwa [trajAlphaLimit_of_Iic_subset hIic, mem_omegaLimit_singleton_iff_mapClusterPt]))
  have hη0_ne : η 0 m ≠ 0 := fun h0 ↦ by
    rcases ho_ne with ⟨z, hz⟩
    have hzeq : z = basisVec m := mem_singleton_iff.mp (ho_sub hz)
    subst hzeq
    rw [trajOmegaLimit_of_Ici_subset hIci, mem_omegaLimit_singleton_iff_mapClusterPt] at hz
    have hpr := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) m).continuous
    have hz_m : MapClusterPt (basisVec m m) atTop (fun t ↦ η t m) :=
      mapClusterPt_iff_frequently.mpr fun V hV ↦
        (mapClusterPt_iff_frequently.mp hz) _ (hpr.continuousAt.preimage_mem_nhds hV)
    have ht0 : Tendsto (fun t ↦ η t m) atTop (𝓝 0) := tendsto_const_nhds.congr'
      (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦
        (simplexVF_coord_zero hη h0 t (hIci ht)).symm)
    simpa using eq_of_mapClusterPt_tendsto_tail hz_m ht0
  let u : ℝ → ℝ := fun t ↦ (η t m) ^ 2
  let g : ℝ → ℝ := fun t ↦ 1 - ‖η t‖ ^ 2 + ∑ q : Fin d, M q m * (η t q) ^ 2
  have hu_deriv : ∀ t ∈ univ, HasDerivAt u ((2 * g t) * u t) t := fun t _ ↦ by
    refine (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) m).hasFDerivAt.comp_hasDerivAt t
      (hη.2.2.2 t (hJ_univ ▸ mem_univ t))).pow 2).congr_deriv ?_
    change (2 : ℕ) * (η t m) ^ (2 - 1) * simplexVF M (η t) m = (2 * g t) * u t
    simp only [simplexVF_apply, g, u]
    ring
  have hg_cont : ContinuousOn (fun t ↦ 2 * g t) univ := Continuous.continuousOn <|
    continuous_const.mul ((continuous_const.sub (hη_cont.norm.pow 2)).add
      (continuous_finsetSum _ fun q _ ↦ continuous_const.mul
        (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) q).continuous.comp hη_cont).pow 2)))
  have hu_pos : ∀ t : ℝ, 0 < u t := fun t ↦ pos_of_hasDerivAt_eq_mul ordConnected_univ
    (mem_univ _) hg_cont hu_deriv (sq_pos_of_ne_zero hη0_ne) t (mem_univ t)
  have hg_bot : Tendsto g atBot (𝓝 (M i m)) := by
    let G : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun x ↦ 1 - ‖x‖ ^ 2 + ∑ q : Fin d, M q m * (x q) ^ 2
    have hG_cont : Continuous G := (continuous_const.sub (continuous_norm.pow 2)).add
      (continuous_finsetSum _ fun q _ ↦ continuous_const.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) q).continuous.pow 2))
    have hGi : G (basisVec i) = M i m := by
      dsimp only [G]
      rw [norm_sq_basisVec, sub_self, zero_add, Finset.sum_eq_single i]
      · simp
      · intro _ _ hqi; simp [hqi]
      · intro hi; exact False.elim (hi (Finset.mem_univ _))
    have hcomp : Tendsto (fun t ↦ G (η t)) atBot (𝓝 (G (basisVec i))) :=
      hG_cont.continuousAt.tendsto.comp hbot
    rw [hGi] at hcomp
    exact hcomp
  obtain ⟨T₀, hT₀⟩ := eventually_atBot.mp
    (hg_bot.eventually (Iio_mem_nhds (by linarith : M i m < M i m / 2)))
  let v : ℝ → ℝ := fun s ↦ Real.log (u (T₀ - s))
  have hv_deriv : ∀ s : ℝ, HasDerivAt v (-2 * g (T₀ - s)) s := fun s ↦ by
    have hd := (Real.hasDerivAt_log (hu_pos (T₀ - s)).ne').comp s
      ((hu_deriv (T₀ - s) (mem_univ _)).comp s ((hasDerivAt_id' s).const_sub T₀))
    refine hd.congr_deriv ?_
    have hne : u (T₀ - s) ≠ 0 := (hu_pos (T₀ - s)).ne'
    field_simp [hne]
  have hv_ge : ∀ s ≥ 0, v 0 + (-M i m) * s ≤ v s := fun s hs ↦ by
    rcases eq_or_lt_of_le hs with rfl | hs_pos
    · simp
    · obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope v _ hs_pos
        (fun r _ ↦ (hv_deriv r).continuousAt.continuousWithinAt) (fun r _ ↦ hv_deriv r)
      have hgξ : g (T₀ - ξ) ≤ M i m / 2 := (hT₀ (T₀ - ξ) (by linarith [hξ.1])).le
      have hslope : -M i m ≤ (v s - v 0) / (s - 0) := hmv ▸ (by linarith)
      rw [sub_zero] at hslope
      linarith [(le_div_iff₀ hs_pos).mp hslope]
  have hu_bot : Tendsto u atBot (𝓝 0) := by
    have hm := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) m).continuous.continuousAt.tendsto.comp
      hbot
    simpa [u, him.symm] using hm.pow 2
  have hv_top : Tendsto v atTop atTop :=
    tendsto_atTop_mono' atTop (eventually_ge_atTop (0 : ℝ) |>.mono hv_ge)
      (tendsto_const_nhds.add_atTop (Tendsto.const_mul_atTop (neg_pos.mpr him_neg) tendsto_id))
  obtain ⟨s, hs_big, hs_small⟩ := ((hv_top.eventually (eventually_gt_atTop (0 : ℝ))).and
    ((hu_bot.comp (tendsto_const_nhds.add_atBot tendsto_neg_atTop_atBot)).eventually
      (Iio_mem_nhds one_pos))).exists
  have hlog_neg : v s < 0 := Real.log_neg (hu_pos (T₀ - s)) hs_small
  linarith

/-- **Lower-level slice heteroclinic non-connection (`thm:simplex_simplex`)**:
when `α j i m < 0` (`i ≠ m`), `0 < ε`, `0 < Ψ`, and `∀ l, a l l = 0`, no maximal integral curve
of `simplexSimplexAdaptedVF a α ε Φ Ψ Ω` initialized in `affineSlice N n j` forms a heteroclinic
connection `[subEqSet j i → subEqSet j m]`. -/
theorem simplexSimplexAdaptedVF_no_sub_slice_heteroclinic_of_neg {N : ℕ} {n : Fin N → ℕ}
    {a : Matrix (Fin N) (Fin N) ℝ} (ha : ∀ l, a l l = 0)
    {α : ∀ l : Fin N, Matrix (Fin (n l)) (Fin (n l)) ℝ}
    {ε Φ Ψ Ω : ℝ} (hε : 0 < ε) (hΨ : 0 < Ψ) (j : Fin N) {i m : Fin (n j)}
    (him : i ≠ m) (him_neg : α j i m < 0) :
    ∀ J γ, IsMaximalIntegralCurve (simplexSimplexAdaptedVF a α ε Φ Ψ Ω) J γ →
      γ 0 ∈ affineSlice N n j →
      ¬ ((trajAlphaLimit J γ).Nonempty ∧ trajAlphaLimit J γ ⊆ subEqSet j i ∧
        (trajOmegaLimit J γ).Nonempty ∧ trajOmegaLimit J γ ⊆ subEqSet j m) := by
  intro J γ hmax hslice ⟨ha_ne, ha_sub, ho_ne, ho_sub⟩
  have hmem := simplexSimplexAdaptedVF_mem_affineSlice ha α hε Φ Ψ Ω j hmax.1 hslice
  let η : ℝ → EuclideanSpace ℝ (Fin (n j)) := fun t ↦ subProj (γ t) j
  have hγ_eq : ∀ t ∈ J, γ t = sliceEmbed j (η t) := fun t ht ↦ (hmem t ht).1
  have hη_ic : IsIntegralCurve (fun y ↦ Ψ • simplexVF (α j) y) J η := by
    rw [← isIntegralCurve_sliceEmbed_iff ha α ε Φ Ψ Ω j]
    refine ⟨hmax.1.1, hmax.1.2.1, hmax.1.2.2.1, fun t ht ↦ ?_⟩
    have hev : (fun r ↦ sliceEmbed j (η r)) =ᶠ[𝓝 t] γ := by
      filter_upwards [hmax.1.1.mem_nhds ht] with r hr
      exact (hγ_eq r hr).symm
    have hd_eq : (fun r ↦ sliceEmbed j (η r)) t = γ t := (hγ_eq t ht).symm
    have hdt := (hmax.1.2.2.2 t ht).congr_of_eventuallyEq hev
    rwa [← hd_eq] at hdt
  have hη_max : IsMaximalIntegralCurve (fun y ↦ Ψ • simplexVF (α j) y) J η := by
    refine ⟨hη_ic, fun J' η' hη' h0 t ht ↦ ?_⟩
    have hγ' := (isIntegralCurve_sliceEmbed_iff ha α ε Φ Ψ Ω j).mpr hη'
    have h0' : sliceEmbed j (η' 0) = γ 0 := by rw [h0, hγ_eq 0 hmax.1.2.2.1]
    exact hmax.2 J' (fun r ↦ sliceEmbed j (η' r)) hγ' h0' ht
  let J₀ : Set ℝ := (fun t ↦ Ψ⁻¹ * t) ⁻¹' J
  let η₀ : ℝ → EuclideanSpace ℝ (Fin (n j)) := fun t ↦ η (Ψ⁻¹ * t)
  have hη₀_max : IsMaximalIntegralCurve (simplexVF (α j)) J₀ η₀ := by
    refine ⟨isIntegralCurve_unscale hη_ic hΨ, fun J' δ' hδ' h0' t ht ↦ ?_⟩
    have hsc := isIntegralCurve_smul hδ' hΨ
    have hsub' := hη_max.2 _ _ hsc (by simpa [η₀] using h0')
    have hmem' : Ψ⁻¹ * t ∈ (fun u ↦ Ψ * u) ⁻¹' J' := by
      change Ψ * (Ψ⁻¹ * t) ∈ J'
      rwa [← mul_assoc, mul_inv_cancel₀ hΨ.ne', one_mul]
    exact hsub' hmem'
  have hsc := isMaximalIntegralCurve_smul_limits hη₀_max hΨ
  have hη_eq : η = fun t ↦ η₀ (Ψ * t) := by
    ext t q
    simp only [η₀]
    rw [← mul_assoc, inv_mul_cancel₀ hΨ.ne', one_mul]
  have hJ_eq : J = (fun t ↦ Ψ * t) ⁻¹' J₀ := by
    ext t
    simp only [J₀, mem_preimage]
    rw [← mul_assoc, inv_mul_cancel₀ hΨ.ne', one_mul]
  have hlim_o : trajOmegaLimit J γ = sliceEmbed j '' trajOmegaLimit J₀ η₀ := by
    have hlim_γ : trajOmegaLimit J γ = trajOmegaLimit J (fun t ↦ sliceEmbed j (η t)) := by
      classical
      by_cases hI : Ici (0 : ℝ) ⊆ J
      · rw [trajOmegaLimit_of_Ici_subset hI, trajOmegaLimit_of_Ici_subset hI]
        ext z
        simp only [mem_omegaLimit_singleton_iff_mapClusterPt]
        have hev : ∀ᶠ t in atTop, sliceEmbed j (η t) = γ t := by
          filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
          exact (hγ_eq t (hI ht)).symm
        exact ⟨fun hz ↦ mapClusterPt_congr_eq_tail (Filter.EventuallyEq.symm hev) hz,
          fun hz ↦ mapClusterPt_congr_eq_tail hev hz⟩
      · rw [trajOmegaLimit_def, trajOmegaLimit_def]; simp [hI]
    have hlim₀ : trajOmegaLimit J η = trajOmegaLimit J₀ η₀ := by
      conv_lhs => rw [hJ_eq, hη_eq]
      exact hsc.2.1
    rw [hlim_γ, (sliceEmbed_trajLimits j J η).1, hlim₀]
  have hlim_a : trajAlphaLimit J γ = sliceEmbed j '' trajAlphaLimit J₀ η₀ := by
    have hlim_γ : trajAlphaLimit J γ = trajAlphaLimit J (fun t ↦ sliceEmbed j (η t)) := by
      classical
      by_cases hI : Iic (0 : ℝ) ⊆ J
      · rw [trajAlphaLimit_of_Iic_subset hI, trajAlphaLimit_of_Iic_subset hI]
        ext z
        simp only [mem_omegaLimit_singleton_iff_mapClusterPt]
        have hev : ∀ᶠ t in atBot, sliceEmbed j (η t) = γ t := by
          filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
          exact (hγ_eq t (hI ht)).symm
        exact ⟨fun hz ↦ mapClusterPt_congr_eq_tail (Filter.EventuallyEq.symm hev) hz,
          fun hz ↦ mapClusterPt_congr_eq_tail hev hz⟩
      · rw [trajAlphaLimit_def, trajAlphaLimit_def]; simp [hI]
    have hlim₀ : trajAlphaLimit J η = trajAlphaLimit J₀ η₀ := by
      conv_lhs => rw [hJ_eq, hη_eq]
      exact hsc.2.2
    rw [hlim_γ, (sliceEmbed_trajLimits j J η).2, hlim₀]
  have hinj := (isometry_iff_dist_eq.mpr (dist_sliceEmbed (N := N) (n := n) j)).injective
  have hη₀_a_ne : (trajAlphaLimit J₀ η₀).Nonempty := by
    rcases ha_ne with ⟨z, hz⟩
    rw [hlim_a] at hz
    rcases hz with ⟨y, hy, _⟩
    exact ⟨y, hy⟩
  have hη₀_a_sub : trajAlphaLimit J₀ η₀ ⊆ {basisVec i} := fun y hy ↦ by
    have hz : sliceEmbed j y ∈ trajAlphaLimit J γ := hlim_a ▸ ⟨y, hy, rfl⟩
    have hmem := ha_sub hz
    rw [subEqSet_def, mem_singleton_iff] at hmem
    exact mem_singleton_iff.mpr (hinj hmem)
  have hη₀_o_ne : (trajOmegaLimit J₀ η₀).Nonempty := by
    rcases ho_ne with ⟨z, hz⟩
    rw [hlim_o] at hz
    rcases hz with ⟨y, hy, _⟩
    exact ⟨y, hy⟩
  have hη₀_o_sub : trajOmegaLimit J₀ η₀ ⊆ {basisVec m} := fun y hy ↦ by
    have hz : sliceEmbed j y ∈ trajOmegaLimit J γ := hlim_o ▸ ⟨y, hy, rfl⟩
    have hmem := ho_sub hz
    rw [subEqSet_def, mem_singleton_iff] at hmem
    exact mem_singleton_iff.mpr (hinj hmem)
  exact simplexVF_not_heteroclinic_of_neg him him_neg
    ⟨J₀, η₀, hη₀_max, hη₀_a_ne, hη₀_a_sub, hη₀_o_ne, hη₀_o_sub⟩

end SliceHeteroclinicObstruction

section CompleteTwoLevelRealization

/-- **Section 2.1 depth-2 example (`paper1_revision.tex:165-167, 184-186`)**: for a `C¹` vector
field `f` on a Banach space, any point `ξ ∈ trajAlphaLimit J γ` along a maximal integral curve
`(J, γ)` whose `ω`-limit set is non-empty and contained in `S₂` yields an excitable connection
`[{ξ} → S₂]_δ` for every amplitude `δ > 0`. -/
theorem hasExcitableConn_of_mem_trajAlphaLimit {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : E → E} (hf : ContDiff ℝ 1 f)
    {J : Set ℝ} {γ : ℝ → E} (hmax : IsMaximalIntegralCurve f J γ) {S₂ : Set E}
    (ho_ne : (trajOmegaLimit J γ).Nonempty) (ho_sub : trajOmegaLimit J γ ⊆ S₂)
    {ξ : E} (hξ : ξ ∈ trajAlphaLimit J γ) :
    ∀ {δ : ℝ}, 0 < δ → HasExcitableConn f δ {ξ} S₂ := by
  intro δ hδ
  classical
  have hIic : Iic (0 : ℝ) ⊆ J := by
    by_contra hnot
    rw [trajAlphaLimit_def] at hξ
    simp [hnot] at hξ
  have hIci : Ici (0 : ℝ) ⊆ J := by
    by_contra hnot
    rw [trajOmegaLimit_def] at ho_ne
    simp [hnot] at ho_ne
  have hJ_univ : J = univ := by
    ext t
    refine ⟨fun _ ↦ mem_univ t, fun _ ↦ ?_⟩
    rcases le_total 0 t with ht | ht
    · exact hIci ht
    · exact hIic ht
  rw [trajAlphaLimit_of_Iic_subset hIic, mem_omegaLimit_singleton_iff_mapClusterPt] at hξ
  have hfreq := (mapClusterPt_iff_frequently.mp hξ) (Metric.ball ξ δ) (Metric.ball_mem_nhds ξ hδ)
  obtain ⟨s, hs_ball⟩ := hfreq.exists
  have hsJ : s ∈ J := hJ_univ.symm ▸ mem_univ s
  let J' : Set ℝ := (fun t ↦ s + t) ⁻¹' J
  let γ' : ℝ → E := fun t ↦ γ (s + t)
  have hmax' := isMaximalIntegralCurve_shift hf hmax hsJ
  have hJ'_univ : J' = univ := by simp [J', hJ_univ]
  have hIci' : Ici (0 : ℝ) ⊆ J' := hJ'_univ.symm ▸ subset_univ _
  have hom_eq : trajOmegaLimit J' γ' = trajOmegaLimit J γ := by
    rw [trajOmegaLimit_of_Ici_subset hIci', trajOmegaLimit_of_Ici_subset hIci]
    ext w
    simp only [mem_omegaLimit_singleton_iff_mapClusterPt, γ']
    exact mapClusterPt_shift_atTop_iff γ s w
  refine ⟨J', γ', hmax', ?_, hom_eq ▸ ho_ne, hom_eq ▸ ho_sub⟩
  rw [Metric.mem_thickening_iff]
  exact ⟨ξ, mem_singleton ξ, by simpa [γ'] using Metric.mem_ball.mp hs_ball⟩

/-- Any heteroclinic connection `[S₁ → S₂]` of a `C¹` vector field `f` on a Banach space
automatically produces an excitable connection `[S₁ → S₂]_δ` for every amplitude `δ > 0`
(`paper1_revision.tex:182`: heteroclinic connections have threshold zero). -/
theorem hasExcitableConn_of_hasHeteroclinicConn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : E → E} (hf : ContDiff ℝ 1 f)
    {S₁ S₂ : Set E} (hhet : HasHeteroclinicConn f S₁ S₂) {δ : ℝ} (hδ : 0 < δ) :
    HasExcitableConn f δ S₁ S₂ := by
  rcases hhet with ⟨J, γ, hmax, ⟨z, hz⟩, ha_sub, ho_ne, ho_sub⟩
  obtain ⟨J', γ', hmax', hthick, ho'_ne, ho'_sub⟩ :=
    hasExcitableConn_of_mem_trajAlphaLimit hf hmax ho_ne ho_sub hz hδ
  rw [Metric.mem_thickening_iff] at hthick
  rcases hthick with ⟨w, hw, hdw⟩
  exact ⟨J', γ', hmax',
    Metric.mem_thickening_iff.mpr ⟨z, ha_sub hz, (mem_singleton_iff.mp hw) ▸ hdw⟩,
    ho'_ne, ho'_sub⟩

/-- A vector field `f : HierSpace N n → HierSpace N n` realizes the two-level collection
`(Γ, G)` in the two-plane sense with respect to subnetworks `Nset : Fin N → Set (HierSpace N n)`
and lower-level equilibrium sets `S j i` if:
1. Each `Nset j` is non-empty, flow-invariant, and contained in `affineSlice N n j`, and the
   `Nset j` are pairwise disjoint;
2. Each `G j` is realized on `S j` inside `Nset j` (heteroclinically inside `affineSlice N n j`,
   excitably for all `δ > 0`, and with 2-plane non-connection inside `affineSlice N n j`);
3. Every superstructure edge `Γ.Adj j k` gives `[Nset j → Nset k]_δ` for all `δ > 0`, every
   non-edge gives 2-plane non-connection in `{X_l = 0 | l ≠ j, k}` for small `δ₀ > 0`, and no
   trajectory in `{X_l = 0 | l ≠ j, k}` forms a heteroclinic connection `[Nset j → Nset k]`. -/
def IsHierarchicalTwoPlaneRealization {N : ℕ} {n : Fin N → ℕ}
    (f : HierSpace N n → HierSpace N n)
    (Γ : Digraph (Fin N)) (G : ∀ j : Fin N, Digraph (Fin (n j)))
    (S : ∀ j : Fin N, Fin (n j) → Set (HierSpace N n))
    (Nset : Fin N → Set (HierSpace N n)) : Prop :=
  (∀ j, (Nset j).Nonempty ∧ IsFlowInvariant f (Nset j) ∧ Nset j ⊆ affineSlice N n j) ∧
    Pairwise (fun j k ↦ Disjoint (Nset j) (Nset k)) ∧
    (∀ j,
      (∀ i, (S j i).Nonempty ∧ IsFlowInvariant f (S j i) ∧ S j i ⊆ Nset j) ∧
        Pairwise (fun i m : Fin (n j) ↦ Disjoint (S j i) (S j m)) ∧
        (∀ i m, i ≠ m → (G j).Adj i m →
          HasHeteroclinicConn f (S j i) (S j m) ∧
          ∀ {δ : ℝ}, 0 < δ → HasExcitableConn f δ (S j i) (S j m)) ∧
        (∀ i m, i ≠ m → ¬ (G j).Adj i m →
          ∃ δ > 0, ∀ J γ, IsMaximalIntegralCurve f J γ →
            γ 0 ∈ affineSlice N n j →
            (∀ l, l ≠ i → l ≠ m → subProj (γ 0) j l = 0) →
            dist (γ 0) (sliceEmbed j (basisVec i)) < δ →
            ¬ ((trajOmegaLimit J γ).Nonempty ∧ trajOmegaLimit J γ ⊆ S j m)) ∧
        (∀ i m, i ≠ m → ¬ (G j).Adj i m →
          ∀ J γ, IsMaximalIntegralCurve f J γ →
            γ 0 ∈ affineSlice N n j →
            ¬ ((trajAlphaLimit J γ).Nonempty ∧ trajAlphaLimit J γ ⊆ S j i ∧
              (trajOmegaLimit J γ).Nonempty ∧ trajOmegaLimit J γ ⊆ S j m))) ∧
    (∀ j k, j ≠ k → Γ.Adj j k →
      ∀ {δ : ℝ}, 0 < δ → HasExcitableConn f δ (Nset j) (Nset k)) ∧
    (∀ j k, j ≠ k → ¬ Γ.Adj j k →
      ∃ δ₀ > 0, ∀ J γ, IsMaximalIntegralCurve f J γ →
        (∀ l, l ≠ j → l ≠ k → γ 0 (Sum.inl l) = 0) →
        γ 0 ∈ Metric.thickening δ₀ (Nset j) →
        ¬ ((trajOmegaLimit J γ).Nonempty ∧ trajOmegaLimit J γ ⊆ Nset k)) ∧
    (∀ j k, j ≠ k → ∀ J γ, IsMaximalIntegralCurve f J γ →
      (∀ l, l ≠ j → l ≠ k → γ 0 (Sum.inl l) = 0) →
      ¬ ((trajAlphaLimit J γ).Nonempty ∧ trajAlphaLimit J γ ⊆ Nset j ∧
        (trajOmegaLimit J γ).Nonempty ∧ trajOmegaLimit J γ ⊆ Nset k))

/-- Definitional unfolding of `IsHierarchicalTwoPlaneRealization`. -/
lemma isHierarchicalTwoPlaneRealization_def {N : ℕ} {n : Fin N → ℕ}
    (f : HierSpace N n → HierSpace N n)
    (Γ : Digraph (Fin N)) (G : ∀ j : Fin N, Digraph (Fin (n j)))
    (S : ∀ j : Fin N, Fin (n j) → Set (HierSpace N n))
    (Nset : Fin N → Set (HierSpace N n)) :
    IsHierarchicalTwoPlaneRealization f Γ G S Nset =
      ((∀ j, (Nset j).Nonempty ∧ IsFlowInvariant f (Nset j) ∧ Nset j ⊆ affineSlice N n j) ∧
        Pairwise (fun j k ↦ Disjoint (Nset j) (Nset k)) ∧
        (∀ j,
          (∀ i, (S j i).Nonempty ∧ IsFlowInvariant f (S j i) ∧ S j i ⊆ Nset j) ∧
            Pairwise (fun i m : Fin (n j) ↦ Disjoint (S j i) (S j m)) ∧
            (∀ i m, i ≠ m → (G j).Adj i m →
              HasHeteroclinicConn f (S j i) (S j m) ∧
              ∀ {δ : ℝ}, 0 < δ → HasExcitableConn f δ (S j i) (S j m)) ∧
            (∀ i m, i ≠ m → ¬ (G j).Adj i m →
              ∃ δ > 0, ∀ J γ, IsMaximalIntegralCurve f J γ →
                γ 0 ∈ affineSlice N n j →
                (∀ l, l ≠ i → l ≠ m → subProj (γ 0) j l = 0) →
                dist (γ 0) (sliceEmbed j (basisVec i)) < δ →
                ¬ ((trajOmegaLimit J γ).Nonempty ∧ trajOmegaLimit J γ ⊆ S j m)) ∧
            (∀ i m, i ≠ m → ¬ (G j).Adj i m →
              ∀ J γ, IsMaximalIntegralCurve f J γ →
                γ 0 ∈ affineSlice N n j →
                ¬ ((trajAlphaLimit J γ).Nonempty ∧ trajAlphaLimit J γ ⊆ S j i ∧
                  (trajOmegaLimit J γ).Nonempty ∧ trajOmegaLimit J γ ⊆ S j m))) ∧
        (∀ j k, j ≠ k → Γ.Adj j k →
          ∀ {δ : ℝ}, 0 < δ → HasExcitableConn f δ (Nset j) (Nset k)) ∧
        (∀ j k, j ≠ k → ¬ Γ.Adj j k →
          ∃ δ₀ > 0, ∀ J γ, IsMaximalIntegralCurve f J γ →
            (∀ l, l ≠ j → l ≠ k → γ 0 (Sum.inl l) = 0) →
            γ 0 ∈ Metric.thickening δ₀ (Nset j) →
            ¬ ((trajOmegaLimit J γ).Nonempty ∧ trajOmegaLimit J γ ⊆ Nset k)) ∧
        (∀ j k, j ≠ k → ∀ J γ, IsMaximalIntegralCurve f J γ →
          (∀ l, l ≠ j → l ≠ k → γ 0 (Sum.inl l) = 0) →
          ¬ ((trajAlphaLimit J γ).Nonempty ∧ trajAlphaLimit J γ ⊆ Nset j ∧
            (trajOmegaLimit J γ).Nonempty ∧ trajOmegaLimit J γ ⊆ Nset k))) :=
  rfl

/-- Characterization of `IsHierarchicalTwoPlaneRealization`. -/
@[simp]
theorem isHierarchicalTwoPlaneRealization_iff {N : ℕ} {n : Fin N → ℕ}
    {f : HierSpace N n → HierSpace N n}
    {Γ : Digraph (Fin N)} {G : ∀ j : Fin N, Digraph (Fin (n j))}
    {S : ∀ j : Fin N, Fin (n j) → Set (HierSpace N n)}
    {Nset : Fin N → Set (HierSpace N n)} :
    IsHierarchicalTwoPlaneRealization f Γ G S Nset ↔
      (∀ j, (Nset j).Nonempty ∧ IsFlowInvariant f (Nset j) ∧ Nset j ⊆ affineSlice N n j) ∧
        Pairwise (fun j k ↦ Disjoint (Nset j) (Nset k)) ∧
        (∀ j,
          (∀ i, (S j i).Nonempty ∧ IsFlowInvariant f (S j i) ∧ S j i ⊆ Nset j) ∧
            Pairwise (fun i m : Fin (n j) ↦ Disjoint (S j i) (S j m)) ∧
            (∀ i m, i ≠ m → (G j).Adj i m →
              HasHeteroclinicConn f (S j i) (S j m) ∧
              ∀ {δ : ℝ}, 0 < δ → HasExcitableConn f δ (S j i) (S j m)) ∧
            (∀ i m, i ≠ m → ¬ (G j).Adj i m →
              ∃ δ > 0, ∀ J γ, IsMaximalIntegralCurve f J γ →
                γ 0 ∈ affineSlice N n j →
                (∀ l, l ≠ i → l ≠ m → subProj (γ 0) j l = 0) →
                dist (γ 0) (sliceEmbed j (basisVec i)) < δ →
                ¬ ((trajOmegaLimit J γ).Nonempty ∧ trajOmegaLimit J γ ⊆ S j m)) ∧
            (∀ i m, i ≠ m → ¬ (G j).Adj i m →
              ∀ J γ, IsMaximalIntegralCurve f J γ →
                γ 0 ∈ affineSlice N n j →
                ¬ ((trajAlphaLimit J γ).Nonempty ∧ trajAlphaLimit J γ ⊆ S j i ∧
                  (trajOmegaLimit J γ).Nonempty ∧ trajOmegaLimit J γ ⊆ S j m))) ∧
        (∀ j k, j ≠ k → Γ.Adj j k →
          ∀ {δ : ℝ}, 0 < δ → HasExcitableConn f δ (Nset j) (Nset k)) ∧
        (∀ j k, j ≠ k → ¬ Γ.Adj j k →
          ∃ δ₀ > 0, ∀ J γ, IsMaximalIntegralCurve f J γ →
            (∀ l, l ≠ j → l ≠ k → γ 0 (Sum.inl l) = 0) →
            γ 0 ∈ Metric.thickening δ₀ (Nset j) →
            ¬ ((trajOmegaLimit J γ).Nonempty ∧ trajOmegaLimit J γ ⊆ Nset k)) ∧
        (∀ j k, j ≠ k → ∀ J γ, IsMaximalIntegralCurve f J γ →
          (∀ l, l ≠ j → l ≠ k → γ 0 (Sum.inl l) = 0) →
          ¬ ((trajAlphaLimit J γ).Nonempty ∧ trajAlphaLimit J γ ⊆ Nset j ∧
            (trajOmegaLimit J γ).Nonempty ∧ trajOmegaLimit J γ ⊆ Nset k)) :=
  .rfl

/-- **Main Two-Level Hierarchical Realization Theorem
(`thm:simplex_simplex`, `subsec:modification`)**:
for any oriented (`1`- and `2`-cycle-free) superstructure digraph `Γ : Digraph (Fin N)`, oriented
substructure digraphs `G : ∀ j : Fin N, Digraph (Fin (n j))` with `0 < n j`, matrices satisfying
`IsSimplexCoeff`, bump width `0 < ε < 2` (in particular `0 < ε < √2 / 2`), and positive
time-scale parameters `Φ, Ψ, Ω > 0`, the adapted system `simplexSimplexAdaptedVF a α ε Φ Ψ Ω`
realizes `(Γ, G)` in the two-plane sense (`IsHierarchicalTwoPlaneRealization`) on `subEqSet`
and `subNetwork a α ε Φ Ψ Ω`. -/
theorem simplexSimplexAdaptedVF_realizes_hierarchical {N : ℕ} {n : Fin N → ℕ}
    (hn : ∀ j, 0 < n j)
    {Γ : Digraph (Fin N)} (hΓ : Γ.IsOriented)
    {G : ∀ j : Fin N, Digraph (Fin (n j))} (hG : ∀ j, (G j).IsOriented)
    {a : Matrix (Fin N) (Fin N) ℝ} (ha : IsSimplexCoeff Γ a)
    {α : ∀ j : Fin N, Matrix (Fin (n j)) (Fin (n j)) ℝ} (hα : ∀ j, IsSimplexCoeff (G j) (α j))
    {ε Φ Ψ Ω : ℝ} (hε0 : 0 < ε) (hε2 : ε < 2) (hΦ : 0 < Φ) (hΨ : 0 < Ψ) (hΩ : 0 < Ω) :
    IsHierarchicalTwoPlaneRealization (simplexSimplexAdaptedVF a α ε Φ Ψ Ω) Γ G
      (subEqSet (N := N) (n := n)) (subNetwork a α ε Φ Ψ Ω) := by
  refine ⟨fun j ↦ ⟨subNetwork_nonempty a α ε Φ Ψ Ω j (hn j),
      subNetwork_flowInvariant ha.1 hε0 Φ Ψ Ω j (fun i ↦ (hα j).1 i),
      subNetwork_subset_affineSlice a α ε Φ Ψ Ω j⟩,
    subNetwork_pairwise_disjoint a α ε Φ Ψ Ω, ?_, ?_, ?_, ?_⟩
  · intro j
    refine ⟨fun i ↦ ⟨singleton_nonempty _,
        simplexSimplexAdaptedVF_subEqSet_invariant ha.1 hε0 Φ Ψ Ω j i ((hα j).1 i),
        subEqSet_subset_subNetwork a α ε Φ Ψ Ω j i⟩, ?_, ?_, ?_, ?_⟩
    · intro i m him
      rw [subEqSet_def, subEqSet_def, disjoint_singleton]
      intro heq
      have hcoord := congrArg (fun v : HierSpace N n ↦ v (Sum.inr ⟨j, i⟩)) heq
      simp [him] at hcoord
    · intro i m him hadj
      have him_pos : 0 < α j i m := (hα j).2.1 i m him hadj
      have hmi_neg : α j m i < 0 := (hα j).2.2 m i him.symm (hG j hadj)
      exact simplexSimplexAdaptedVF_sub_conn ha.1 hε0 hΨ j him ((hα j).1 i) ((hα j).1 m)
        him_pos hmi_neg
    · intro i m him hnot
      exact simplexSimplexAdaptedVF_no_sub_slice_conn_of_neg ha.1 hε0 hΨ j him ((hα j).1 i)
        ((hα j).2.2 i m him hnot)
    · intro i m him hnot
      exact simplexSimplexAdaptedVF_no_sub_slice_heteroclinic_of_neg ha.1 hε0 hΨ j him
        ((hα j).2.2 i m him hnot)
  · intro j k hjk hadj δ hδ
    have hjk_pos : 0 < a j k := ha.2.1 j k hjk hadj
    have hkj_neg : a k j < 0 := ha.2.2 k j hjk.symm (hΓ hadj)
    exact simplexSimplexAdaptedVF_excitableConn ha.1 (fun l i ↦ (hα l).1 i) hε0 hε2 hΦ hΨ hΩ
      hjk hjk_pos hkj_neg ⟨0, hn j⟩ ⟨0, hn k⟩ hδ
  · intro j k hjk hnot
    exact simplexSimplexAdaptedVF_no_super_slice_conn ha.1 α ε Ψ Ω hΦ hjk
      (ha.2.2 j k hjk hnot)
  · intro j k hjk J γ hmax hplane
    have hneg_of_pos : 0 < a j k → a k j < 0 := fun hpos ↦ by
      by_cases hadj : Γ.Adj j k
      · exact ha.2.2 k j hjk.symm (hΓ hadj)
      · exact absurd hpos (not_lt_of_gt (ha.2.2 j k hjk hadj))
    have hjk_ne : a j k ≠ 0 := by
      by_cases hadj : Γ.Adj j k
      · exact (ha.2.1 j k hjk hadj).ne'
      · exact (ha.2.2 j k hjk hadj).ne
    exact simplexSimplexAdaptedVF_not_heteroclinic_in_twoPlane ha.1 α hε0 hε2 hΦ hΩ hjk
      hneg_of_pos hjk_ne J γ hmax hplane

/-- Specialization of `simplexSimplexAdaptedVF_realizes_hierarchical` to the unadapted system
`simplexSimplexVF a α ε` (`Φ = Ψ = Ω = 1`, `\eqref{eq:simplex_simplex}`, `thm:simplex_simplex`). -/
theorem simplexSimplexVF_realizes_hierarchical {N : ℕ} {n : Fin N → ℕ}
    (hn : ∀ j, 0 < n j)
    {Γ : Digraph (Fin N)} (hΓ : Γ.IsOriented)
    {G : ∀ j : Fin N, Digraph (Fin (n j))} (hG : ∀ j, (G j).IsOriented)
    {a : Matrix (Fin N) (Fin N) ℝ} (ha : IsSimplexCoeff Γ a)
    {α : ∀ j : Fin N, Matrix (Fin (n j)) (Fin (n j)) ℝ} (hα : ∀ j, IsSimplexCoeff (G j) (α j))
    {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε < 2) :
    IsHierarchicalTwoPlaneRealization (simplexSimplexVF a α ε) Γ G
      (subEqSet (N := N) (n := n)) (subNetwork a α ε 1 1 1) :=
  simplexSimplexAdaptedVF_realizes_hierarchical hn hΓ hG ha hα hε0 hε2 one_pos one_pos one_pos

/-- Specialization of `simplexSimplexVF_realizes_hierarchical` under the paper's bump-width
hypothesis `0 < ε < √2 / 2` (`thm:simplex_simplex`, `paper1_revision.tex:302`), deduced from
`√2 / 2 < 2`. -/
theorem simplexSimplexVF_realizes_hierarchical_of_lt_sqrt2_div_2 {N : ℕ} {n : Fin N → ℕ}
    (hn : ∀ j, 0 < n j)
    {Γ : Digraph (Fin N)} (hΓ : Γ.IsOriented)
    {G : ∀ j : Fin N, Digraph (Fin (n j))} (hG : ∀ j, (G j).IsOriented)
    {a : Matrix (Fin N) (Fin N) ℝ} (ha : IsSimplexCoeff Γ a)
    {α : ∀ j : Fin N, Matrix (Fin (n j)) (Fin (n j)) ℝ} (hα : ∀ j, IsSimplexCoeff (G j) (α j))
    {ε : ℝ} (hε0 : 0 < ε) (hε_sqrt : ε < Real.sqrt 2 / 2) :
    IsHierarchicalTwoPlaneRealization (simplexSimplexVF a α ε) Γ G
      (subEqSet (N := N) (n := n)) (subNetwork a α ε 1 1 1) := by
  have hsqrt2 : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  exact simplexSimplexVF_realizes_hierarchical hn hΓ hG ha hα hε0 (by linarith)

/-- If an excitable connection `[S₁ → S₂]_δ` exists for every `δ > 0`, then the excitable
connection threshold `excitableThreshold f S₁ S₂` vanishes
(`paper1_revision.tex:180-182, 375-380`, Section 3.4). -/
theorem excitableThreshold_eq_zero_of_forall_pos {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → E} {S₁ S₂ : Set E}
    (hall : ∀ {δ : ℝ}, 0 < δ → HasExcitableConn f δ S₁ S₂) :
    excitableThreshold f S₁ S₂ = 0 := by
  rw [excitableThreshold_def]
  refine le_antisymm ?_ (Real.sInf_nonneg fun δ h ↦ h.1.le)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  exact csInf_le ⟨0, fun _ h ↦ h.1.le⟩ ⟨hε, hall hε⟩

/-- If an excitable connection `[S₁ → S₂]_δ` exists for every `δ > 0`, then no excitable
connection `[S₁ → S₂]_δ` is proper (`paper1_revision.tex:375-380`, Section 3.4). -/
theorem not_isProperExcitableConn_of_forall_pos {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → E} {S₁ S₂ : Set E}
    (hall : ∀ {δ : ℝ}, 0 < δ → HasExcitableConn f δ S₁ S₂) {δ : ℝ} :
    ¬ IsProperExcitableConn f δ S₁ S₂ := by
  rintro ⟨_, _, δ', hδ', hno⟩
  exact hno (hall hδ'.1)

/-- **Section 2.1 depth-2 example (`paper1_revision.tex:165-167, 184-186`)**: for a `C¹` vector
field `f` on a Banach space, any point `ξ ∈ trajAlphaLimit J γ` along a maximal integral curve
`(J, γ)` with non-empty `ω`-limit contained in `S₂` has excitable threshold
`excitableThreshold f {ξ} S₂ = 0` and no proper excitable connection `[{ξ} → S₂]_δ`. -/
theorem excitableThreshold_eq_zero_of_mem_trajAlphaLimit {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : E → E} (hf : ContDiff ℝ 1 f)
    {J : Set ℝ} {γ : ℝ → E} (hmax : IsMaximalIntegralCurve f J γ) {S₂ : Set E}
    (ho_ne : (trajOmegaLimit J γ).Nonempty) (ho_sub : trajOmegaLimit J γ ⊆ S₂)
    {ξ : E} (hξ : ξ ∈ trajAlphaLimit J γ) :
    excitableThreshold f {ξ} S₂ = 0 ∧ ∀ {δ : ℝ}, ¬ IsProperExcitableConn f δ {ξ} S₂ :=
  ⟨excitableThreshold_eq_zero_of_forall_pos
      (hasExcitableConn_of_mem_trajAlphaLimit hf hmax ho_ne ho_sub hξ),
    not_isProperExcitableConn_of_forall_pos
      (hasExcitableConn_of_mem_trajAlphaLimit hf hmax ho_ne ho_sub hξ)⟩

/-- **Zero threshold and non-properness of superstructure excitable connections (`Section 3.4`,
`paper1_revision.tex:180-182, 375-380`)**: whenever `j ≠ k`, `a l l = 0`, `α l i i = 0`,
`a j k > 0`, `a k j < 0`, `0 < ε < 2`, and `0 < Φ, Ψ, Ω`, the superstructure excitable connections
between `subNetwork a α ε Φ Ψ Ω j` and `subNetwork a α ε Φ Ψ Ω k` have threshold zero and are
not proper for any `δ > 0`. -/
theorem simplexSimplexAdaptedVF_excitableThreshold_eq_zero {N : ℕ} {n : Fin N → ℕ}
    {a : Matrix (Fin N) (Fin N) ℝ} (ha_diag : ∀ l, a l l = 0)
    {α : ∀ l : Fin N, Matrix (Fin (n l)) (Fin (n l)) ℝ} (hα_diag : ∀ l i, α l i i = 0)
    {ε Φ Ψ Ω : ℝ} (hε0 : 0 < ε) (hε2 : ε < 2) (hΦ : 0 < Φ) (hΨ : 0 < Ψ) (hΩ : 0 < Ω)
    {j k : Fin N} (hjk : j ≠ k) (hpos : 0 < a j k) (hneg : a k j < 0)
    (i₀ : Fin (n j)) (m₀ : Fin (n k)) :
    excitableThreshold (simplexSimplexAdaptedVF a α ε Φ Ψ Ω)
      (subNetwork a α ε Φ Ψ Ω j) (subNetwork a α ε Φ Ψ Ω k) = 0 ∧
    ∀ {δ : ℝ}, 0 < δ → ¬ IsProperExcitableConn (simplexSimplexAdaptedVF a α ε Φ Ψ Ω) δ
      (subNetwork a α ε Φ Ψ Ω j) (subNetwork a α ε Φ Ψ Ω k) :=
  ⟨excitableThreshold_eq_zero_of_forall_pos
      (simplexSimplexAdaptedVF_excitableConn ha_diag hα_diag hε0 hε2 hΦ hΨ hΩ hjk hpos hneg i₀ m₀),
    fun {_} _ ↦ not_isProperExcitableConn_of_forall_pos
      (simplexSimplexAdaptedVF_excitableConn
        ha_diag hα_diag hε0 hε2 hΦ hΨ hΩ hjk hpos hneg i₀ m₀)⟩

/-- **Non-heteroclinic excitable connection witness (`thm:simplex_simplex`, `Section 3.4`)**:
for any `j ≠ k` with `a j j = a k k = 0`, `0 < a j k`, `a k j < 0`, `∀ l i, α l i i = 0`,
`0 < ε < 2`, `0 < Φ, Ψ, Ω`, `i₀ : Fin (n j)`, `m₀ : Fin (n k)`, and `δ > 0`, there exists a
maximal trajectory `(J, γ)` witnessing `[subNetwork ... j → subNetwork ... k]_δ` whose `α`-limit
set is empty (`trajAlphaLimit J γ = ∅`), so it is not a heteroclinic connection of any depth
(`paper1_revision.tex:302, 353-358, 380`). -/
theorem simplexSimplexAdaptedVF_excitableConn_not_heteroclinic {N : ℕ} {n : Fin N → ℕ}
    {a : Matrix (Fin N) (Fin N) ℝ} (ha_diag : ∀ l, a l l = 0)
    {α : ∀ l : Fin N, Matrix (Fin (n l)) (Fin (n l)) ℝ} (hα_diag : ∀ l i, α l i i = 0)
    {ε Φ Ψ Ω : ℝ} (hε0 : 0 < ε) (hε2 : ε < 2) (hΦ : 0 < Φ) (hΨ : 0 < Ψ) (hΩ : 0 < Ω)
    {j k : Fin N} (hjk : j ≠ k) (hpos : 0 < a j k) (hneg : a k j < 0)
    (i₀ : Fin (n j)) (m₀ : Fin (n k)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ J γ, IsMaximalIntegralCurve (simplexSimplexAdaptedVF a α ε Φ Ψ Ω) J γ ∧
      γ 0 ∈ Metric.thickening δ (subNetwork a α ε Φ Ψ Ω j) ∧
      (trajOmegaLimit J γ).Nonempty ∧
      trajOmegaLimit J γ ⊆ subNetwork a α ε Φ Ψ Ω k ∧
      trajAlphaLimit J γ = ∅ := by
  obtain ⟨X₀, hX₀_max, hX₀_bot, hX₀_top, _⟩ :=
    simplexVF_twoDim_exists hjk (ha_diag j) (ha_diag k) hpos hneg
  have hX₀_ev := Metric.tendsto_nhds.mp hX₀_bot (δ / 2) (half_pos hδ)
  rw [eventually_atBot] at hX₀_ev
  obtain ⟨s, hs⟩ := hX₀_ev
  let X : ℝ → EuclideanSpace ℝ (Fin N) := fun t ↦ X₀ (s + Φ * t)
  have hX_deriv : ∀ t : ℝ, HasDerivAt X (Φ • simplexVF a (X t)) t := fun t ↦ by
    have hd : HasDerivAt (fun r : ℝ ↦ s + Φ * r) Φ t := by
      simpa using ((hasDerivAt_id' t).const_mul Φ).const_add s
    exact (hX₀_max.1.2.2.2 (s + Φ * t) (mem_univ _)).scomp t hd
  have hX_bot : Tendsto X atBot (𝓝 (basisVec j)) := by
    have hlin : Tendsto (fun t : ℝ ↦ s + Φ * t) atBot atBot :=
      tendsto_atBot_add_const_left atBot s (Tendsto.const_mul_atBot hΦ tendsto_id)
    exact hX₀_bot.comp hlin
  have hX_top : Tendsto X atTop (𝓝 (basisVec k)) := by
    have hlin : Tendsto (fun t : ℝ ↦ s + Φ * t) atTop atTop :=
      tendsto_atTop_add_const_left atTop s (Tendsto.const_mul_atTop hΦ tendsto_id)
    exact hX₀_top.comp hlin
  have hX0_dist : dist (X 0) (basisVec j) < δ / 2 := by
    simpa [X] using hs s le_rfl
  obtain ⟨J, γ, hmax, hthick, ho_ne, ho_sub, hsup0⟩ :=
    simplexSimplexAdaptedVF_excitableConn_of_super_traj hα_diag hε0 hε2 hΨ hΩ hjk i₀ m₀ hδ
      (fun t _ ↦ hX_deriv t) hX_top hX0_dist
  have hsup_eq : ∀ t ∈ J, superProj (γ t) = X t := by
    have hX_ic :
        IsIntegralCurve (fun v : EuclideanSpace ℝ (Fin N) ↦ Φ • simplexVF a v) univ X :=
      ⟨isOpen_univ, ordConnected_univ, mem_univ _, fun t _ ↦ hX_deriv t⟩
    have hvf_cont : ContDiff ℝ 1 (fun v : EuclideanSpace ℝ (Fin N) ↦ Φ • simplexVF a v) :=
      (contDiff_const (c := Φ)).smul (simplexVF_contDiff a)
    have heq := eqOn_inter_of_isIntegralCurve_of_contDiff hvf_cont
      (superProj_isIntegralCurve hmax.1) hX_ic hsup0
    exact fun t ht ↦ heq ⟨ht, mem_univ t⟩
  refine ⟨J, γ, hmax, hthick, ho_ne, ho_sub, ?_⟩
  refine simplexSimplexAdaptedVF_not_heteroclinic_of_super_tendsto ha_diag α hε0 hε2 hΩ hjk
    hmax.1 ho_ne ho_sub fun hIic ↦ ?_
  refine hX_bot.congr' ?_
  filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
  exact (hsup_eq t (hIic ht)).symm

end CompleteTwoLevelRealization

end Papers.arxiv_2603_06157
