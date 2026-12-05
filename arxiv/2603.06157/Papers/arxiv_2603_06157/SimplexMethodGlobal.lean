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

public import Papers.arxiv_2603_06157.SimplexSimplexBase

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Global Heteroclinic Realization and Structural Completeness

Completes global `IsHeteroclinicRealization` for the Ashwin--Postlethwaite simplex vector field
(`simplexVF`), singleton limit-set characterizations, coordinate-subspace invariance, and adapted
`ℤ₂^N` non-equivariance (`arXiv:2603.06157v2`).

## Main declarations

* `tendsto_atBot_of_trajAlphaLimit_subset_singleton`,
  `tendsto_atTop_of_trajOmegaLimit_subset_singleton`: in a proper normed space, a trajectory whose
  non-empty `α`- or `ω`-limit set is contained in `{ξ}` converges to `ξ` as `t → -∞` or
  `t → +∞`.
* `hasHeteroclinicConn_singleton_iff`, `hasExcitableConn_singleton_iff`: characterizations of
  singleton heteroclinic and excitable connections in terms of `Tendsto`.
* `simplexVF_not_hasHeteroclinicConn_of_neg`: global heteroclinic non-connection `[e_i → e_k]`
  when `a i k < 0` (`i ≠ k`).
* `simplexVF_realizes_heteroclinic_of_isSimplexCoeff`: global `IsHeteroclinicRealization` for
  `simplexVF a` on oriented digraphs under `IsSimplexCoeff`.
* `simplexVF_coordSubspace_invariant`, `simplexSimplexAdaptedVF_coordSubspace_invariant`,
  `simplexSimplexHeteroclinicVF_coordSubspace_invariant`: flow invariance of arbitrary coordinate
  subspaces.
* `simplexSimplexAdaptedVF_not_super_reflection_equivariant`: failure of superstructure
  `ℤ₂^N` reflection equivariance for `simplexSimplexAdaptedVF` whenever `Ω ≠ 0` (`ε > 0`).
-/

@[expose] public section

namespace Papers.arxiv_2603_06157

open Filter Metric Set Topology

section SingletonLimits

/-- Helper: in a `T2Space`, if `MapClusterPt w L γ` and `Tendsto γ L (𝓝 ξ)`, then `w = ξ`. -/
private lemma eq_of_mapClusterPt_tendsto {E : Type*} [TopologicalSpace E] [T2Space E]
    {L : Filter ℝ} {γ : ℝ → E} {w ξ : E} (hw : MapClusterPt w L γ)
    (hlim : Tendsto γ L (𝓝 ξ)) : w = ξ := by
  by_contra hne
  obtain ⟨U, V, hUo, hVo, hwU, hξV, hdisj⟩ := t2_separation hne
  have hfreq := (mapClusterPt_iff_frequently.mp hw) U (hUo.mem_nhds hwU)
  have hev := hlim.eventually (hVo.mem_nhds hξV)
  obtain ⟨t, htV, htU⟩ := (hev.and_frequently hfreq).exists
  exact hdisj.notMem_of_mem_left htU htV

/-- **1a. Convergence from singleton `α`-limit**:
for an integral curve `γ` on `J` in a proper normed space `E`, if `trajAlphaLimit J γ` is
non-empty and contained in `{ξ}`, then `Tendsto γ atBot (𝓝 ξ)`. -/
theorem tendsto_atBot_of_trajAlphaLimit_subset_singleton
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {f : E → E} {J : Set ℝ} {γ : ℝ → E} {ξ : E}
    (hγ : IsIntegralCurve f J γ) (hne : (trajAlphaLimit J γ).Nonempty)
    (hsub : trajAlphaLimit J γ ⊆ {ξ}) :
    Tendsto γ atBot (𝓝 ξ) := by
  classical
  have hIic : Iic (0 : ℝ) ⊆ J := by
    by_contra hnot
    rw [trajAlphaLimit_def] at hne
    simp [hnot] at hne
  rcases hne with ⟨z, hz⟩
  have hz_eq : z = ξ := mem_singleton_iff.mp (hsub hz)
  subst hz_eq
  rw [trajAlphaLimit_of_Iic_subset hIic, mem_omegaLimit_singleton_iff_mapClusterPt] at hz
  by_contra hnot_tend
  rw [Metric.tendsto_nhds] at hnot_tend
  push Not at hnot_tend
  rcases hnot_tend with ⟨ε, hε, hfreq_far⟩
  let r : ℝ := ε / 2
  have hr_pos : 0 < r := half_pos hε
  have hfreq_sphere : ∃ᶠ t in atBot, γ t ∈ Metric.sphere z r := by
    rw [Filter.frequently_atBot]
    intro a
    have hfreq_near := (mapClusterPt_iff_frequently.mp hz) (Metric.ball z r)
      (Metric.ball_mem_nhds z hr_pos)
    rw [Filter.frequently_atBot] at hfreq_near hfreq_far
    obtain ⟨t₂, ht₂_le, ht₂_far⟩ := hfreq_far (min a 0)
    obtain ⟨t₁, ht₁_le, ht₁_near⟩ := hfreq_near t₂
    have ht₁_le0 : t₁ ≤ 0 := ht₁_le.trans (ht₂_le.trans (min_le_right a 0))
    have ht₂_le0 : t₂ ≤ 0 := ht₂_le.trans (min_le_right a 0)
    have hIcc : Icc t₁ t₂ ⊆ J := fun t ht ↦ hIic (ht.2.trans ht₂_le0)
    have hcont : ContinuousOn (fun t ↦ dist (γ t) z) (Icc t₁ t₂) := fun t ht ↦
      ContinuousAt.continuousWithinAt ((hγ.2.2.2 t (hIcc ht)).continuousAt.dist continuousAt_const)
    have hd₁ : dist (γ t₁) z < r := Metric.mem_ball.mp ht₁_near
    have hd₂ : r ≤ dist (γ t₂) z := (half_le_self hε.le).trans ht₂_far
    obtain ⟨s, hs, hds⟩ :=
      intermediate_value_Icc ht₁_le hcont ⟨hd₁.le, hd₂⟩
    exact ⟨s, hs.2.trans (ht₂_le.trans (min_le_left a 0)), Metric.mem_sphere.mpr hds⟩
  have hcomp : IsCompact (Metric.sphere z r) := isCompact_sphere z r
  have hfreq_map : ∃ᶠ x in Filter.map γ atBot, x ∈ Metric.sphere z r :=
    Filter.frequently_map.mpr hfreq_sphere
  obtain ⟨w, hw_sph, hw_cl⟩ := hcomp.exists_clusterPt_of_frequently hfreq_map
  have hw_alpha : w ∈ trajAlphaLimit J γ := by
    rw [trajAlphaLimit_of_Iic_subset hIic, mem_omegaLimit_singleton_iff_mapClusterPt]
    exact hw_cl
  have hw_eq : w = z := mem_singleton_iff.mp (hsub hw_alpha)
  rw [hw_eq, Metric.mem_sphere, dist_self] at hw_sph
  linarith

/-- **1b. Convergence from singleton `ω`-limit**:
for an integral curve `γ` on `J` in a proper normed space `E`, if `trajOmegaLimit J γ` is
non-empty and contained in `{ξ}`, then `Tendsto γ atTop (𝓝 ξ)`. -/
theorem tendsto_atTop_of_trajOmegaLimit_subset_singleton
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {f : E → E} {J : Set ℝ} {γ : ℝ → E} {ξ : E}
    (hγ : IsIntegralCurve f J γ) (hne : (trajOmegaLimit J γ).Nonempty)
    (hsub : trajOmegaLimit J γ ⊆ {ξ}) :
    Tendsto γ atTop (𝓝 ξ) := by
  classical
  have hIci : Ici (0 : ℝ) ⊆ J := by
    by_contra hnot
    rw [trajOmegaLimit_def] at hne
    simp [hnot] at hne
  rcases hne with ⟨z, hz⟩
  have hz_eq : z = ξ := mem_singleton_iff.mp (hsub hz)
  subst hz_eq
  rw [trajOmegaLimit_of_Ici_subset hIci, mem_omegaLimit_singleton_iff_mapClusterPt] at hz
  by_contra hnot_tend
  rw [Metric.tendsto_nhds] at hnot_tend
  push Not at hnot_tend
  rcases hnot_tend with ⟨ε, hε, hfreq_far⟩
  let r : ℝ := ε / 2
  have hr_pos : 0 < r := half_pos hε
  have hfreq_sphere : ∃ᶠ t in atTop, γ t ∈ Metric.sphere z r := by
    rw [Filter.frequently_atTop]
    intro a
    have hfreq_near := (mapClusterPt_iff_frequently.mp hz) (Metric.ball z r)
      (Metric.ball_mem_nhds z hr_pos)
    rw [Filter.frequently_atTop] at hfreq_near hfreq_far
    obtain ⟨t₁, ht₁_ge, ht₁_far⟩ := hfreq_far (max a 0)
    obtain ⟨t₂, ht₂_ge, ht₂_near⟩ := hfreq_near t₁
    have ht₁_ge0 : 0 ≤ t₁ := (le_max_right a 0).trans ht₁_ge
    have hIcc : Icc t₁ t₂ ⊆ J := fun t ht ↦ hIci (ht₁_ge0.trans ht.1)
    have hcont : ContinuousOn (fun t ↦ dist (γ t) z) (Icc t₁ t₂) := fun t ht ↦
      ContinuousAt.continuousWithinAt ((hγ.2.2.2 t (hIcc ht)).continuousAt.dist continuousAt_const)
    have hd₁ : r ≤ dist (γ t₁) z := (half_le_self hε.le).trans ht₁_far
    have hd₂ : dist (γ t₂) z < r := Metric.mem_ball.mp ht₂_near
    obtain ⟨s, hs, hds⟩ :=
      intermediate_value_Icc' ht₂_ge hcont ⟨hd₂.le, hd₁⟩
    exact ⟨s, (le_max_left a 0).trans (ht₁_ge.trans hs.1), Metric.mem_sphere.mpr hds⟩
  have hcomp : IsCompact (Metric.sphere z r) := isCompact_sphere z r
  have hfreq_map : ∃ᶠ x in Filter.map γ atTop, x ∈ Metric.sphere z r :=
    Filter.frequently_map.mpr hfreq_sphere
  obtain ⟨w, hw_sph, hw_cl⟩ := hcomp.exists_clusterPt_of_frequently hfreq_map
  have hw_omega : w ∈ trajOmegaLimit J γ := by
    rw [trajOmegaLimit_of_Ici_subset hIci, mem_omegaLimit_singleton_iff_mapClusterPt]
    exact hw_cl
  have hw_eq : w = z := mem_singleton_iff.mp (hsub hw_omega)
  rw [hw_eq, Metric.mem_sphere, dist_self] at hw_sph
  linarith

/-- **2a. Singleton heteroclinic connection characterization**:
in a proper normed space `E`, `HasHeteroclinicConn f {ξ₁} {ξ₂}` holds if and only if there is a
maximal integral curve `(J, γ)` defined on `ℝ` (`Iic 0 ⊆ J` and `Ici 0 ⊆ J`) converging to `ξ₁`
at `atBot` and to `ξ₂` at `atTop`. -/
theorem hasHeteroclinicConn_singleton_iff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {f : E → E} {ξ₁ ξ₂ : E} :
    HasHeteroclinicConn f {ξ₁} {ξ₂} ↔
      ∃ J γ, IsMaximalIntegralCurve f J γ ∧
        Iic (0 : ℝ) ⊆ J ∧ Ici (0 : ℝ) ⊆ J ∧
        Tendsto γ atBot (𝓝 ξ₁) ∧ Tendsto γ atTop (𝓝 ξ₂) := by
  classical
  constructor
  · rintro ⟨J, γ, hmax, ha_ne, ha_sub, ho_ne, ho_sub⟩
    have hIic : Iic (0 : ℝ) ⊆ J := by
      by_contra hnot
      rw [trajAlphaLimit_def] at ha_ne
      simp [hnot] at ha_ne
    have hIci : Ici (0 : ℝ) ⊆ J := by
      by_contra hnot
      rw [trajOmegaLimit_def] at ho_ne
      simp [hnot] at ho_ne
    exact ⟨J, γ, hmax, hIic, hIci,
      tendsto_atBot_of_trajAlphaLimit_subset_singleton hmax.1 ha_ne ha_sub,
      tendsto_atTop_of_trajOmegaLimit_subset_singleton hmax.1 ho_ne ho_sub⟩
  · rintro ⟨J, γ, hmax, hIic, hIci, hbot, htop⟩
    refine ⟨J, γ, hmax, ⟨ξ₁, ?_⟩, ?_, ⟨ξ₂, ?_⟩, ?_⟩
    · rw [trajAlphaLimit_of_Iic_subset hIic, mem_omegaLimit_singleton_iff_mapClusterPt]
      exact hbot.mapClusterPt
    · rw [trajAlphaLimit_of_Iic_subset hIic]
      intro w hw
      rw [mem_omegaLimit_singleton_iff_mapClusterPt] at hw
      exact mem_singleton_iff.mpr (eq_of_mapClusterPt_tendsto hw hbot)
    · rw [trajOmegaLimit_of_Ici_subset hIci, mem_omegaLimit_singleton_iff_mapClusterPt]
      exact htop.mapClusterPt
    · rw [trajOmegaLimit_of_Ici_subset hIci]
      intro w hw
      rw [mem_omegaLimit_singleton_iff_mapClusterPt] at hw
      exact mem_singleton_iff.mpr (eq_of_mapClusterPt_tendsto hw htop)

/-- **2b. Singleton excitable connection characterization**:
in a proper normed space `E`, `HasExcitableConn f δ {ξ₁} {ξ₂}` holds if and only if there is a
maximal integral curve `(J, γ)` with `Ici 0 ⊆ J`, `dist (γ 0) ξ₁ < δ`, and
`Tendsto γ atTop (𝓝 ξ₂)`. -/
theorem hasExcitableConn_singleton_iff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {f : E → E} {δ : ℝ} {ξ₁ ξ₂ : E} :
    HasExcitableConn f δ {ξ₁} {ξ₂} ↔
      ∃ J γ, IsMaximalIntegralCurve f J γ ∧
        Ici (0 : ℝ) ⊆ J ∧ dist (γ 0) ξ₁ < δ ∧ Tendsto γ atTop (𝓝 ξ₂) := by
  classical
  constructor
  · rintro ⟨J, γ, hmax, hthick, ho_ne, ho_sub⟩
    rw [Metric.mem_thickening_iff] at hthick
    rcases hthick with ⟨w, hw, hdw⟩
    rw [mem_singleton_iff] at hw
    subst hw
    have hIci : Ici (0 : ℝ) ⊆ J := by
      by_contra hnot
      rw [trajOmegaLimit_def] at ho_ne
      simp [hnot] at ho_ne
    exact ⟨J, γ, hmax, hIci, hdw,
      tendsto_atTop_of_trajOmegaLimit_subset_singleton hmax.1 ho_ne ho_sub⟩
  · rintro ⟨J, γ, hmax, hIci, hdist, htop⟩
    refine ⟨J, γ, hmax, ?_, ⟨ξ₂, ?_⟩, ?_⟩
    · rw [Metric.mem_thickening_iff]
      exact ⟨ξ₁, mem_singleton _, hdist⟩
    · rw [trajOmegaLimit_of_Ici_subset hIci, mem_omegaLimit_singleton_iff_mapClusterPt]
      exact htop.mapClusterPt
    · rw [trajOmegaLimit_of_Ici_subset hIci]
      intro w hw
      rw [mem_omegaLimit_singleton_iff_mapClusterPt] at hw
      exact mem_singleton_iff.mpr (eq_of_mapClusterPt_tendsto hw htop)

end SingletonLimits

section GlobalHeteroclinicRealization

/-- **3a. Global heteroclinic non-connection for `simplexVF`**:
if `i ≠ k` and `a i k < 0`, there is no heteroclinic connection
`HasHeteroclinicConn (simplexVF a) {basisVec i} {basisVec k}` in `EuclideanSpace ℝ (Fin n)`. -/
theorem simplexVF_not_hasHeteroclinicConn_of_neg {n : ℕ} {a : Matrix (Fin n) (Fin n) ℝ}
    {i k : Fin n} (hik : i ≠ k) (hik_neg : a i k < 0) :
    ¬ HasHeteroclinicConn (simplexVF a) {basisVec i} {basisVec k} := by
  rw [hasHeteroclinicConn_singleton_iff]
  rintro ⟨J, γ, hmax, hIic, hIci, hbot, htop⟩
  have hJ_univ : J = univ := by
    ext t
    refine ⟨fun _ ↦ mem_univ t, fun _ ↦ ?_⟩
    rcases le_total 0 t with ht | ht
    · exact hIci ht
    · exact hIic ht
  have hγ_cont : Continuous γ := continuous_iff_continuousAt.mpr fun t ↦
    (hmax.1.2.2.2 t (hJ_univ ▸ mem_univ t)).continuousAt
  by_cases hγ0 : γ 0 k = 0
  · have hcoord_top : Tendsto (fun t ↦ γ t k) atTop (𝓝 (basisVec k k)) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) k).continuous.continuousAt.tendsto.comp htop
    have hzero_top : Tendsto (fun t ↦ γ t k) atTop (𝓝 0) :=
      tendsto_const_nhds.congr' (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦
        (simplexVF_coord_zero hmax.1 hγ0 t (hIci ht)).symm)
    have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique hzero_top (by simpa using hcoord_top)
    exact zero_ne_one h01
  · let u : ℝ → ℝ := fun t ↦ (γ t k) ^ 2
    let g : ℝ → ℝ := fun t ↦ 1 - ‖γ t‖ ^ 2 + ∑ q : Fin n, a q k * (γ t q) ^ 2
    have hu_deriv : ∀ t ∈ univ, HasDerivAt u ((2 * g t) * u t) t := fun t _ ↦ by
      refine (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) k).hasFDerivAt.comp_hasDerivAt t
        (hmax.1.2.2.2 t (hJ_univ ▸ mem_univ t))).pow 2).congr_deriv ?_
      change (2 : ℕ) * (γ t k) ^ (2 - 1) * simplexVF a (γ t) k = (2 * g t) * u t
      simp only [simplexVF_apply, g, u]
      ring
    have hg_cont : ContinuousOn (fun t ↦ 2 * g t) univ := Continuous.continuousOn <|
      continuous_const.mul ((continuous_const.sub (hγ_cont.norm.pow 2)).add
        (continuous_finsetSum _ fun q _ ↦ continuous_const.mul
          (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) q).continuous.comp hγ_cont).pow 2)))
    have hu_pos : ∀ t : ℝ, 0 < u t := fun t ↦ pos_of_hasDerivAt_eq_mul ordConnected_univ
      (mem_univ _) hg_cont hu_deriv (sq_pos_of_ne_zero hγ0) t (mem_univ t)
    have hg_bot : Tendsto g atBot (𝓝 (a i k)) := by
      let G : EuclideanSpace ℝ (Fin n) → ℝ :=
        fun x ↦ 1 - ‖x‖ ^ 2 + ∑ q : Fin n, a q k * (x q) ^ 2
      have hG_cont : Continuous G := (continuous_const.sub (continuous_norm.pow 2)).add
        (continuous_finsetSum _ fun q _ ↦ continuous_const.mul
          ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) q).continuous.pow 2))
      have hGi : G (basisVec i) = a i k := by
        dsimp only [G]
        rw [norm_sq_basisVec, sub_self, zero_add, Finset.sum_eq_single i]
        · simp
        · intro _ _ hqi; simp [hqi]
        · intro hi; exact False.elim (hi (Finset.mem_univ _))
      have hcomp : Tendsto (fun t ↦ G (γ t)) atBot (𝓝 (G (basisVec i))) :=
        hG_cont.continuousAt.tendsto.comp hbot
      rwa [hGi] at hcomp
    obtain ⟨T₀, hT₀⟩ := eventually_atBot.mp
      (hg_bot.eventually (Iio_mem_nhds (by linarith : a i k < a i k / 2)))
    let v : ℝ → ℝ := fun s ↦ Real.log (u (T₀ - s))
    have hv_deriv : ∀ s : ℝ, HasDerivAt v (-2 * g (T₀ - s)) s := fun s ↦ by
      have hd := (Real.hasDerivAt_log (hu_pos (T₀ - s)).ne').comp s
        ((hu_deriv (T₀ - s) (mem_univ _)).comp s ((hasDerivAt_id' s).const_sub T₀))
      refine hd.congr_deriv ?_
      have hne : u (T₀ - s) ≠ 0 := (hu_pos (T₀ - s)).ne'
      field_simp [hne]
    have hv_ge : ∀ s ≥ 0, v 0 + (-a i k) * s ≤ v s := fun s hs ↦ by
      rcases eq_or_lt_of_le hs with rfl | hs_pos
      · simp
      · obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope v _ hs_pos
          (fun r _ ↦ (hv_deriv r).continuousAt.continuousWithinAt) (fun r _ ↦ hv_deriv r)
        have hgξ : g (T₀ - ξ) ≤ a i k / 2 := (hT₀ (T₀ - ξ) (by linarith [hξ.1])).le
        have hslope : -a i k ≤ (v s - v 0) / (s - 0) := hmv ▸ (by linarith)
        rw [sub_zero] at hslope
        linarith [(le_div_iff₀ hs_pos).mp hslope]
    have hu_bot : Tendsto u atBot (𝓝 0) := by
      have hk_bot :=
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) k).continuous.continuousAt.tendsto.comp hbot
      simpa [u, hik.symm] using hk_bot.pow 2
    have hv_top : Tendsto v atTop atTop :=
      tendsto_atTop_mono' atTop (eventually_ge_atTop (0 : ℝ) |>.mono hv_ge)
        (tendsto_const_nhds.add_atTop
          (Tendsto.const_mul_atTop (neg_pos.mpr hik_neg) tendsto_id))
    obtain ⟨s, hs_big, hs_small⟩ := ((hv_top.eventually (eventually_gt_atTop (0 : ℝ))).and
      ((hu_bot.comp (tendsto_const_nhds.add_atBot tendsto_neg_atTop_atBot)).eventually
        (Iio_mem_nhds one_pos))).exists
    have hlog_neg : v s < 0 := Real.log_neg (hu_pos (T₀ - s)) hs_small
    linarith

/-- **3b. Global `IsHeteroclinicRealization` for `simplexVF a` under `\eqref{eq:simplex_coeff}`**:
for any oriented (`1`- and `2`-cycle-free) finite digraph `G : Digraph (Fin n)` and matrix `a`
satisfying `IsSimplexCoeff G a`, `simplexVF a` realizes `G` globally as a heteroclinic network
on `{basisVec i}`. -/
theorem simplexVF_realizes_heteroclinic_of_isSimplexCoeff {n : ℕ} {G : Digraph (Fin n)}
    (hG : G.IsOriented) {a : Matrix (Fin n) (Fin n) ℝ} (ha : IsSimplexCoeff G a) :
    IsHeteroclinicRealization (simplexVF a) G (fun i ↦ {basisVec i}) := by
  refine ⟨fun i ↦ ⟨singleton_nonempty _, simplexVF_singleton_basisVec_invariant ha.1 i⟩,
    ?_, fun i k hik ↦ ?_⟩
  · intro i k hik
    rw [disjoint_singleton]
    intro heq
    have hcomp := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) heq
    simp [hik] at hcomp
  · constructor
    · intro hconn
      by_contra hnot
      exact simplexVF_not_hasHeteroclinicConn_of_neg hik (ha.2.2 i k hik hnot) hconn
    · intro hadj
      exact simplexVF_hasHeteroclinicConn_of_pos_neg hik (ha.1 i) (ha.1 k)
        (ha.2.1 i k hik hadj) (ha.2.2 k i hik.symm (hG hadj))

end GlobalHeteroclinicRealization

section CoordinateSubspacesAndSymmetry

/-- **4a. Flow invariance of arbitrary coordinate subspaces for `simplexVF`**:
for any predicate `P : Fin n → Prop`, the coordinate subspace `{x | ∀ i, P i → x i = 0}` is
flow-invariant under `simplexVF a` (`paper1_revision.tex:232`). -/
theorem simplexVF_coordSubspace_invariant {n : ℕ} (a : Matrix (Fin n) (Fin n) ℝ)
    (P : Fin n → Prop) :
    IsFlowInvariant (simplexVF a) {x : EuclideanSpace ℝ (Fin n) | ∀ i, P i → x i = 0} :=
  fun _ _ hmax h0 t ht i hi ↦ simplexVF_coord_zero hmax.1 (h0 i hi) t ht

/-- **4b. Flow invariance of arbitrary coordinate subspaces for `simplexSimplexAdaptedVF`**:
for any predicates `P : Fin N → Prop` and `Q : ∀ j : Fin N, Fin (n j) → Prop`, the coordinate
subspace `{x | (∀ j, P j → x (Sum.inl j) = 0) ∧ (∀ j i, Q j i → x (Sum.inr ⟨j, i⟩) = 0)}` is
flow-invariant under `simplexSimplexAdaptedVF a α ε Φ Ψ Ω` whenever `0 < ε`
(`paper1_revision.tex:371`). -/
theorem simplexSimplexAdaptedVF_coordSubspace_invariant {N : ℕ} {n : Fin N → ℕ}
    (a : Matrix (Fin N) (Fin N) ℝ) (α : ∀ j : Fin N, Matrix (Fin (n j)) (Fin (n j)) ℝ)
    {ε : ℝ} (hε : 0 < ε) (Φ Ψ Ω : ℝ)
    (P : Fin N → Prop) (Q : ∀ j : Fin N, Fin (n j) → Prop) :
    IsFlowInvariant (simplexSimplexAdaptedVF a α ε Φ Ψ Ω)
      {x : HierSpace N n |
        (∀ j, P j → x (Sum.inl j) = 0) ∧ (∀ j i, Q j i → x (Sum.inr ⟨j, i⟩) = 0)} :=
  fun _ _ hmax h0 t ht ↦
    ⟨fun j hj ↦ simplexSimplexAdaptedVF_super_coord_zero ε Φ Ψ Ω hmax.1 (h0.1 j hj) t ht,
     fun j i hij ↦ simplexSimplexAdaptedVF_sub_coord_zero hε Φ Ψ Ω hmax.1 (h0.2 j i hij) t ht⟩

/-- **4c. Flow invariance of arbitrary coordinate subspaces for `simplexSimplexHeteroclinicVF`**:
for any predicates `P : Fin N → Prop` and `Q : ∀ j : Fin N, Fin (n j) → Prop`, the coordinate
subspace `{x | (∀ j, P j → x (Sum.inl j) = 0) ∧ (∀ j i, Q j i → x (Sum.inr ⟨j, i⟩) = 0)}` is
flow-invariant under `simplexSimplexHeteroclinicVF a α ε` whenever `0 < ε`
(`paper1_revision.tex:875-877`). -/
theorem simplexSimplexHeteroclinicVF_coordSubspace_invariant {N : ℕ} {n : Fin N → ℕ}
    (a : Matrix (Fin N) (Fin N) ℝ) (α : ∀ j : Fin N, Matrix (Fin (n j)) (Fin (n j)) ℝ)
    {ε : ℝ} (hε : 0 < ε) (P : Fin N → Prop) (Q : ∀ j : Fin N, Fin (n j) → Prop) :
    IsFlowInvariant (simplexSimplexHeteroclinicVF a α ε)
      {x : HierSpace N n |
        (∀ j, P j → x (Sum.inl j) = 0) ∧ (∀ j i, Q j i → x (Sum.inr ⟨j, i⟩) = 0)} := by
  intro J γ hmax h0 t ht
  have hcont : ContinuousOn γ J := fun s hs ↦
    (hmax.1.2.2.2 s hs).continuousAt.continuousWithinAt
  have hsuper_cont : ContinuousOn (fun s ↦ superProj (γ s)) J :=
    (superProj_contDiff (m := 1)).continuous.comp_continuousOn hcont
  refine ⟨fun j hj ↦ ?_, fun j i hij ↦ ?_⟩
  · let g : ℝ → ℝ := fun s ↦ 1 - ‖superProj (γ s)‖ ^ 2 +
      ∑ k : Fin N, a k j * (superProj (γ s) k) ^ 2
    have hg : ContinuousOn g J := (continuousOn_const.sub
      ((continuous_norm.pow 2).comp_continuousOn hsuper_cont)).add
        (continuousOn_finsetSum Finset.univ fun k _ ↦ continuousOn_const.mul
          (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin N) k).continuous.comp_continuousOn
            hsuper_cont).pow 2))
    refine eq_zero_of_hasDerivAt_eq_mul (u := fun s ↦ γ s (Sum.inl j))
      hmax.1.2.1 hmax.1.2.2.1 hg (fun s hs ↦ ?_) (h0.1 j hj) t ht
    have hd := (EuclideanSpace.proj (𝕜 := ℝ) (ι := HierIdx N n)
      (Sum.inl j)).hasFDerivAt.comp_hasDerivAt s (hmax.1.2.2.2 s hs)
    refine hd.congr_deriv ?_
    change simplexSimplexHeteroclinicVF a α ε (γ s) (Sum.inl j) = g s * γ s (Sum.inl j)
    simp only [simplexSimplexHeteroclinicVF_inl, simplexVF_apply, superProj_apply, g]
    ring
  · have hsub_cont : ContinuousOn (fun s ↦ subProj (γ s) j) J :=
      (subProj_contDiff (m := 1) j).continuous.comp_continuousOn hcont
    have hb_cont : ContinuousOn (fun s ↦ subBumpFn ε j (superProj (γ s))) J :=
      (subBumpFn_contDiff (m := 1) hε j).continuous.comp_continuousOn hsuper_cont
    have hcoord_cont : ContinuousOn (fun s ↦ γ s (Sum.inr ⟨j, i⟩)) J :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := HierIdx N n)
        (Sum.inr (⟨j, i⟩ : Σ l, Fin (n l)))).continuous.comp_continuousOn hcont
    let g : ℝ → ℝ := fun s ↦
      (1 - ‖subProj (γ s) j‖ ^ 2 + ∑ k : Fin (n j), α j k i * (subProj (γ s) j k) ^ 2) *
        subBumpFn ε j (superProj (γ s)) -
      (1 - subBumpFn ε j (superProj (γ s))) * (1 - γ s (Sum.inr ⟨j, i⟩))
    have hg : ContinuousOn g J := by
      refine ContinuousOn.sub ?_ ((continuousOn_const.sub hb_cont).mul
        (continuousOn_const.sub hcoord_cont))
      refine ContinuousOn.mul ((continuousOn_const.sub
        ((continuous_norm.pow 2).comp_continuousOn hsub_cont)).add ?_) hb_cont
      exact continuousOn_finsetSum Finset.univ fun k _ ↦ continuousOn_const.mul
        (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin (n j)) k).continuous.comp_continuousOn
          hsub_cont).pow 2)
    refine eq_zero_of_hasDerivAt_eq_mul (u := fun s ↦ γ s (Sum.inr ⟨j, i⟩))
      hmax.1.2.1 hmax.1.2.2.1 hg (fun s hs ↦ ?_) (h0.2 j i hij) t ht
    have hd := (EuclideanSpace.proj (𝕜 := ℝ) (ι := HierIdx N n)
      (Sum.inr (⟨j, i⟩ : Σ l, Fin (n l)))).hasFDerivAt.comp_hasDerivAt s (hmax.1.2.2.2 s hs)
    refine hd.congr_deriv ?_
    change simplexSimplexHeteroclinicVF a α ε (γ s) (Sum.inr ⟨j, i⟩) =
      g s * γ s (Sum.inr ⟨j, i⟩)
    simp only [simplexSimplexHeteroclinicVF_inr, simplexVF_apply, subProj_apply, g]
    ring

/-- **4d. Failure of superstructure `ℤ₂^N` reflection equivariance for `simplexSimplexAdaptedVF`**:
for any `ε > 0` and `Ω ≠ 0`, flipping the superstructure sign `X ↦ -X` fails to commute with
`simplexSimplexAdaptedVF a α ε Φ Ψ Ω` at `x₀ = sliceEmbed 0 (basisVec i₀)` (`α 0 i₀ i₀ = 0`). -/
theorem simplexSimplexAdaptedVF_not_super_reflection_equivariant
    {N : ℕ} [NeZero N] {n : Fin N → ℕ} (hn0 : 0 < n 0)
    (a : Matrix (Fin N) (Fin N) ℝ) (α : ∀ j : Fin N, Matrix (Fin (n j)) (Fin (n j)) ℝ)
    (hα : α 0 ⟨0, hn0⟩ ⟨0, hn0⟩ = 0) {ε : ℝ} (hε0 : 0 < ε) (Φ Ψ : ℝ) {Ω : ℝ} (hΩ : Ω ≠ 0) :
    let i₀ : Fin (n 0) := ⟨0, hn0⟩
    let x₀ : HierSpace N n := sliceEmbed 0 (basisVec i₀)
    let negSuper : HierSpace N n → HierSpace N n := fun x ↦
      WithLp.toLp 2 fun idx ↦
        match idx with
        | Sum.inl j => -x (Sum.inl j)
        | Sum.inr p => x (Sum.inr p)
    simplexSimplexAdaptedVF a α ε Φ Ψ Ω (negSuper x₀) ≠
      negSuper (simplexSimplexAdaptedVF a α ε Φ Ψ Ω x₀) := by
  intro i₀ x₀ negSuper hEq
  have hcomp := congrArg (fun v : HierSpace N n ↦ v (Sum.inr ⟨0, i₀⟩)) hEq
  have hnorm4 : ‖-basisVec (0 : Fin N) - basisVec 0‖ ^ 2 = 4 := by
    have heq : -basisVec (0 : Fin N) - basisVec 0 = (-2 : ℝ) • basisVec 0 := by
      ext j
      simp only [PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, basisVec_apply, smul_eq_mul]
      split_ifs <;> ring
    rw [heq, norm_smul, Real.norm_eq_abs, mul_pow, norm_sq_basisVec]
    norm_num
  have hsuper_neg : superProj (negSuper x₀) = -basisVec 0 := by
    ext j
    simp [negSuper, x₀]
  have hbump_lt : subBumpFn ε 0 (superProj (negSuper x₀)) < 1 := by
    rw [hsuper_neg, subBumpFn_def, hnorm4]
    exact bumpFn_lt_one_of_pos hε0 (by norm_num)
  have hsuper_pos : superProj x₀ = basisVec 0 := by
    simp [x₀]
  have hbump1 : subBumpFn ε 0 (superProj x₀) = 1 := by
    rw [hsuper_pos, subBumpFn_basisVec_self]
  have hneg_sub : subProj (negSuper x₀) 0 = basisVec i₀ := by
    ext m
    simp [negSuper, x₀, i₀]
  have hneg_val : negSuper x₀ (Sum.inr ⟨0, i₀⟩) = 1 := by
    simp [negSuper, x₀, i₀]
  have hsub_val : subProj x₀ 0 = basisVec i₀ := by
    simp [x₀]
  have hzero : simplexVF (α 0) (basisVec i₀) i₀ = 0 := by
    rw [simplexVF_apply, norm_sq_basisVec, sub_self, zero_add]
    have hsum : ∑ k : Fin (n 0), α 0 k i₀ * (basisVec i₀ k) ^ 2 = 0 := by
      rw [Finset.sum_eq_single i₀]
      · simp [i₀, hα]
      · intro k _ hk
        simp [hk]
      · intro h
        exact False.elim (h (Finset.mem_univ _))
    rw [hsum, mul_zero]
  have hlhs : simplexSimplexAdaptedVF a α ε Φ Ψ Ω (negSuper x₀) (Sum.inr ⟨0, i₀⟩) =
      -Ω * (1 - subBumpFn ε 0 (superProj (negSuper x₀))) := by
    rw [simplexSimplexAdaptedVF_inr, hneg_sub, hzero, hneg_val]
    ring
  have hrhs : negSuper (simplexSimplexAdaptedVF a α ε Φ Ψ Ω x₀) (Sum.inr ⟨0, i₀⟩) = 0 := by
    change (simplexSimplexAdaptedVF a α ε Φ Ψ Ω x₀) (Sum.inr ⟨0, i₀⟩) = 0
    simp only [simplexSimplexAdaptedVF_inr, hbump1, hsub_val,
      sub_self, mul_zero, zero_mul, sub_zero, mul_one]
    rw [hzero, mul_zero]
  rw [hlhs, hrhs] at hcomp
  have hsub_ne : 1 - subBumpFn ε 0 (superProj (negSuper x₀)) ≠ 0 := sub_ne_zero.mpr hbump_lt.ne'
  have hprod : (-Ω) * (1 - subBumpFn ε 0 (superProj (negSuper x₀))) = 0 := by
    simpa [neg_mul] using hcomp
  rcases mul_eq_zero.mp hprod with hΩ0 | h1b
  · exact hΩ (neg_eq_zero.mp hΩ0)
  · exact hsub_ne h1b

end CoordinateSubspacesAndSymmetry

end Papers.arxiv_2603_06157
