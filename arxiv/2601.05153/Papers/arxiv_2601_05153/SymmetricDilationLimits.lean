module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trí Minh Lê, "Power-law asymptotics of
   fractional $L^p$ polar projection bodies", arXiv:2601.05153,
   https://arxiv.org/abs/2601.05153. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Trí Minh Lê,
"Power-law asymptotics of fractional L^p polar projection bodies",
arXiv:2601.05153 (v1), https://arxiv.org/abs/2601.05153.
Original paper copyright (c) 2026 Trí Minh Lê, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv-2601.05153/README.md.
-/

public import Papers.arxiv_2601_05153.SymmetricVolumeLimits

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Topology.UniformSpace.Ascoli
import TauCeti.Topology.UniformSpace.HeineCantor

/-!
# Symmetric Power-Law Dilation Limits and Iterated Limit Commutativity

This module proves the power-law limits of negative-index dual mixed volumes
$\widetilde{V}_{-sp}(K, \Pi^{*,s}_p \widetilde{u})^{1/p}$ to star dilation factors as
$p \to \infty$ and $s \to 1^-$, together with the commutativity of the iterated limits
$p \to \infty$ and $s \to 1^-$ for Minkowski gauges, volumes, dual mixed volumes, and power-law
dual mixed volumes under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2601.05153».tendsto_starDualMixedVolume_neg_mul_fracLpPolarBody_rpow_atTop`,
  `Papers.«arxiv-2601.05153».tendsto_starDualMixedVolume_neg_lpPolarBody_rpow_atTop`,
  `Papers.«arxiv-2601.05153».tendsto_starDilationFactor_fracLinftyPolarBody_nhdsLT_one`,
  `Papers.«arxiv-2601.05153».tendsto_starDualMixedVolume_neg_mul_fracLpPolarBody_rpow_nhdsLT_one`:
  power-law convergence of $\widetilde{V}_{-sp}(K, \Pi^{*,s}_p f)^{1/p}$ to star dilation factors.
* `Papers.«arxiv-2601.05153».iteratedLimit_fracLpPolarGauge_comm`,
  `Papers.«arxiv-2601.05153».iteratedLimit_volume_fracLpPolarBody_comm`,
  `Papers.«arxiv-2601.05153».iteratedLimit_starDualMixedVolume_fracLpPolarBody_comm`,
  `Papers.«arxiv-2601.05153».iteratedLimit_starDualMixedVolume_rpow_fracLpPolarBody_comm`:
  commutativity of the iterated limits $p \to \infty$ and $s \to 1^-$.

## Source correspondence

* `arXiv:2601.05153v1`, `\label{sec:asymptotics}`:
  * `\label{def.dila}` and `\label{thm.mixed-dila}`:
    `tendsto_starDualMixedVolume_neg_mul_fracLpPolarBody_rpow_atTop`,
    `tendsto_starDualMixedVolume_neg_lpPolarBody_rpow_atTop`,
    `tendsto_starDilationFactor_fracLinftyPolarBody_nhdsLT_one`.
  * `\label{fig:two-limit-diagrams}` and `\label{fig:vtil^1/p}`:
    `tendsto_starDualMixedVolume_neg_mul_fracLpPolarBody_rpow_nhdsLT_one`,
    `iteratedLimit_fracLpPolarGauge_comm`, `iteratedLimit_volume_fracLpPolarBody_comm`,
    `iteratedLimit_starDualMixedVolume_fracLpPolarBody_comm`,
    `iteratedLimit_starDualMixedVolume_rpow_fracLpPolarBody_comm`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ENNReal InnerProductSpace NNReal Pointwise

namespace Papers.arxiv_2601_05153

open AnisotropicSobolev
/-! ### 4. Power-Law Dual Mixed Volume and Star-Dilation Asymptotics -/

section PowerLawDilationAsymptotics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem tendsto_weighted_integral_sphere_rpow_of_tendstoUniformly [Nontrivial E]
    {w : sphere (0 : E) 1 → ℝ} (hw_cont : Continuous w) (hw_pos : ∀ ξ, 0 < w ξ)
    {Φ : ℝ → sphere (0 : E) 1 → ℝ} (hΦ_cont : ∀ᶠ p in atTop, Continuous (Φ p))
    (hΦ_nn : ∀ᶠ p in atTop, ∀ ξ, 0 ≤ Φ p ξ)
    {φ : sphere (0 : E) 1 → ℝ} (hφ_cont : Continuous φ) (hφ_nn : ∀ ξ, 0 ≤ φ ξ)
    (hunif : TendstoUniformly Φ φ atTop) :
    Tendsto (fun p : ℝ ↦
      (∫ ξ : sphere (0 : E) 1, w ξ * Φ p ξ ^ p ∂(volume : Measure E).toSphere) ^ (1 / p))
      atTop (𝓝 (sSup (φ '' Set.univ))) := by
  set σ : Measure (sphere (0 : E) 1) := (volume : Measure E).toSphere
  have : CompactSpace (sphere (0 : E) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E) 1)
  have hne : (Set.univ : Set (sphere (0 : E) 1)).Nonempty :=
    @Set.univ_nonempty _ (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  obtain ⟨ξ_min, -, hmin⟩ := isCompact_univ.exists_isMinOn hne hw_cont.continuousOn
  obtain ⟨ξ_max, -, hmax⟩ := isCompact_univ.exists_isMaxOn hne hw_cont.continuousOn
  obtain ⟨ξ_φ, -, hφ_max⟩ := isCompact_univ.exists_isMaxOn hne hφ_cont.continuousOn
  set m : ℝ := w ξ_min
  set M : ℝ := w ξ_max
  have hm_pos : 0 < m := hw_pos ξ_min
  have hM_pos : 0 < M := hw_pos ξ_max
  have hφ_bdd : BddAbove (φ '' Set.univ) := (isCompact_univ.image hφ_cont).bddAbove
  have hexp0 : Tendsto (fun p : ℝ ↦ 1 / p) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have hm_lim : Tendsto (fun p : ℝ ↦ m ^ (1 / p)) atTop (𝓝 1) := by
    simpa only [Real.rpow_zero] using (tendsto_const_nhds (x := m)).rpow hexp0 (Or.inl hm_pos.ne')
  have hM_lim : Tendsto (fun p : ℝ ↦ M ^ (1 / p)) atTop (𝓝 1) := by
    simpa only [Real.rpow_zero] using (tendsto_const_nhds (x := M)).rpow hexp0 (Or.inl hM_pos.ne')
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  set η : ℝ := ε / 3
  have hη : 0 < η := by dsimp [η]; positivity
  set φ_up : sphere (0 : E) 1 → ℝ := fun ξ ↦ φ ξ + η
  set φ_lo : sphere (0 : E) 1 → ℝ := fun ξ ↦ max (φ ξ - η) 0
  have hφ_up_cont : Continuous φ_up := hφ_cont.add continuous_const
  have hφ_lo_cont : Continuous φ_lo := (hφ_cont.sub continuous_const).max continuous_const
  have hup_lim : Tendsto (fun p : ℝ ↦ M ^ (1 / p) *
      (∫ ξ, φ_up ξ ^ p ∂σ) ^ (1 / p)) atTop (𝓝 (sSup (φ_up '' Set.univ))) := by
    simpa only [one_mul] using hM_lim.mul
      (Convex.tendsto_integral_sphere_rpow_one_div_atTop hφ_up_cont
        (fun ξ ↦ add_nonneg (hφ_nn ξ) hη.le))
  have hlo_lim : Tendsto (fun p : ℝ ↦ m ^ (1 / p) *
      (∫ ξ, φ_lo ξ ^ p ∂σ) ^ (1 / p)) atTop (𝓝 (sSup (φ_lo '' Set.univ))) := by
    simpa only [one_mul] using hm_lim.mul
      (Convex.tendsto_integral_sphere_rpow_one_div_atTop hφ_lo_cont (fun _ ↦ le_max_right _ _))
  have hsup_up : sSup (φ_up '' Set.univ) ≤ sSup (φ '' Set.univ) + η :=
    csSup_le (hne.image _) fun _ ⟨ξ, _, h⟩ ↦
      h ▸ add_le_add (le_csSup hφ_bdd ⟨ξ, mem_univ ξ, rfl⟩) le_rfl
  have hsup_lo : sSup (φ '' Set.univ) - η ≤ sSup (φ_lo '' Set.univ) := by
    have hmax_eq : sSup (φ '' Set.univ) = φ ξ_φ :=
      le_antisymm (csSup_le (hne.image _) fun _ ⟨ξ, _, h⟩ ↦ h ▸ hφ_max (mem_univ ξ))
        (le_csSup hφ_bdd ⟨ξ_φ, mem_univ ξ_φ, rfl⟩)
    rw [hmax_eq]
    exact (le_max_left (φ ξ_φ - η) 0).trans
      (le_csSup (isCompact_univ.image hφ_lo_cont).bddAbove ⟨ξ_φ, mem_univ ξ_φ, rfl⟩)
  filter_upwards [eventually_gt_atTop (0 : ℝ), hΦ_cont, hΦ_nn,
    Metric.tendstoUniformly_iff.1 hunif η hη,
    hup_lim.eventually (Iio_mem_nhds (by dsimp [η] at hsup_up ⊢; linarith :
      sSup (φ_up '' Set.univ) < sSup (φ '' Set.univ) + ε)),
    hlo_lim.eventually (Ioi_mem_nhds (by dsimp [η] at hsup_lo ⊢; linarith :
      sSup (φ '' Set.univ) - ε < sSup (φ_lo '' Set.univ)))]
    with p hp0 hp_cont hp_nn hp_dist hp_up hp_lo
  have hint_wΦ : Integrable (fun ξ ↦ w ξ * Φ p ξ ^ p) σ :=
    (hw_cont.mul (hp_cont.rpow_const fun _ ↦ Or.inr hp0.le)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_up : Integrable (fun ξ ↦ φ_up ξ ^ p) σ :=
    (hφ_up_cont.rpow_const fun _ ↦ Or.inr hp0.le).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_lo : Integrable (fun ξ ↦ φ_lo ξ ^ p) σ :=
    (hφ_lo_cont.rpow_const fun _ ↦ Or.inr hp0.le).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hle_up : (∫ ξ, w ξ * Φ p ξ ^ p ∂σ) ^ (1 / p) ≤
      M ^ (1 / p) * (∫ ξ, φ_up ξ ^ p ∂σ) ^ (1 / p) := by
    have h1 : ∫ ξ, w ξ * Φ p ξ ^ p ∂σ ≤ M * ∫ ξ, φ_up ξ ^ p ∂σ := by
      rw [← integral_const_mul]
      refine integral_mono hint_wΦ (hint_up.const_mul M) fun ξ ↦ ?_
      have hd := hp_dist ξ; rw [Real.dist_eq, abs_lt] at hd
      exact mul_le_mul (hmax (mem_univ ξ))
        (Real.rpow_le_rpow (hp_nn ξ) (by dsimp [φ_up]; linarith) hp0.le)
        (Real.rpow_nonneg (hp_nn ξ) p) hM_pos.le
    have hint_nn : 0 ≤ ∫ ξ, w ξ * Φ p ξ ^ p ∂σ :=
      integral_nonneg fun ξ ↦ mul_nonneg (hw_pos ξ).le (Real.rpow_nonneg (hp_nn ξ) p)
    have hup_nn : 0 ≤ ∫ ξ, φ_up ξ ^ p ∂σ :=
      integral_nonneg fun ξ ↦ Real.rpow_nonneg (add_nonneg (hφ_nn ξ) hη.le) p
    exact (Real.rpow_le_rpow hint_nn h1 (one_div_nonneg.2 hp0.le)).trans_eq
      (Real.mul_rpow hM_pos.le hup_nn)
  have hge_lo : m ^ (1 / p) * (∫ ξ, φ_lo ξ ^ p ∂σ) ^ (1 / p) ≤
      (∫ ξ, w ξ * Φ p ξ ^ p ∂σ) ^ (1 / p) := by
    have h1 : m * ∫ ξ, φ_lo ξ ^ p ∂σ ≤ ∫ ξ, w ξ * Φ p ξ ^ p ∂σ := by
      rw [← integral_const_mul]
      refine integral_mono (hint_lo.const_mul m) hint_wΦ fun ξ ↦ ?_
      have hd := hp_dist ξ; rw [Real.dist_eq, abs_lt] at hd
      exact mul_le_mul (hmin (mem_univ ξ))
        (Real.rpow_le_rpow (le_max_right _ _) (max_le (by linarith) (hp_nn ξ)) hp0.le)
        (Real.rpow_nonneg (le_max_right _ _) p) (hw_pos ξ).le
    have hlo_nn : 0 ≤ ∫ ξ, φ_lo ξ ^ p ∂σ :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (le_max_right _ _) p
    exact (Real.mul_rpow hm_pos.le hlo_nn).symm.trans_le
      (Real.rpow_le_rpow (mul_nonneg hm_pos.le hlo_nn) h1 (one_div_nonneg.2 hp0.le))
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

theorem tendsto_starDualMixedVolume_neg_mul_rpow_of_unif
    {K : Set E} (hK : Convex.IsBoundedStarBody K) (s : ℝ)
    {Lfam : ℝ → Set E} {L : Set E}
    {Gfam : ℝ → sphere (0 : E) 1 → ℝ} {G : sphere (0 : E) 1 → ℝ}
    (hG_cont : Continuous G) (hG_nn : ∀ ξ, 0 ≤ G ξ)
    (hGfam_cont : ∀ᶠ p in atTop, Continuous (Gfam p))
    (hGfam_nn : ∀ᶠ p in atTop, ∀ ξ, 0 ≤ Gfam p ξ)
    (hunif : TendstoUniformly Gfam G atTop)
    (hgL : ∀ ξ : sphere (0 : E) 1, (Convex.erayGauge L ξ.1).toReal ^ s = G ξ)
    (hgLfam : ∀ᶠ p in atTop, ∀ ξ : sphere (0 : E) 1,
      (Convex.erayGauge (Lfam p) ξ.1).toReal ^ (s * p) = Gfam p ξ ^ p) :
    Tendsto (fun p : ℝ ↦ Convex.starDualMixedVolume (-s * p) K (Lfam p) ^ (1 / p))
      atTop (𝓝 (Convex.starDilationFactor s K L)) := by
  by_cases hnt : Nontrivial E
  · set n : ℝ := (Module.finrank ℝ E : ℝ)
    have hn_pos : 0 < n := Nat.cast_pos.2 Module.finrank_pos
    set w : sphere (0 : E) 1 → ℝ := fun ξ ↦ n⁻¹ * (Convex.erayGauge K ξ.1).toReal ^ (-n)
    set gK : sphere (0 : E) 1 → ℝ := fun ξ ↦ (Convex.erayGauge K ξ.1).toReal ^ (-s)
    have hw_cont : Continuous w :=
      continuous_const.mul (hK.continuous_erayGauge.rpow_const fun ξ ↦
        Or.inl (hK.toReal_erayGauge_pos (ne_zero_of_mem_sphere ξ.2)).ne')
    have hw_pos : ∀ ξ, 0 < w ξ := fun ξ ↦
      mul_pos (inv_pos.2 hn_pos)
        (Real.rpow_pos_of_pos (hK.toReal_erayGauge_pos (ne_zero_of_mem_sphere ξ.2)) _)
    have hgK_cont : Continuous gK :=
      hK.continuous_erayGauge.rpow_const fun ξ ↦
        Or.inl (hK.toReal_erayGauge_pos (ne_zero_of_mem_sphere ξ.2)).ne'
    have hgK_unif : TendstoUniformly (fun (_ : ℝ) ↦ gK) gK atTop :=
      Metric.tendstoUniformly_iff.2 fun _ hε ↦ .of_forall fun _ _ ↦ by simpa using hε
    have hprod_unif : TendstoUniformly (fun p ξ ↦ gK ξ * Gfam p ξ) (fun ξ ↦ gK ξ * G ξ) atTop :=
      tendstoUniformly_mul_sphere hgK_cont hG_cont hgK_unif hunif
    have hmain := tendsto_weighted_integral_sphere_rpow_of_tendstoUniformly hw_cont hw_pos
      (hGfam_cont.mono fun _ hc ↦ hgK_cont.mul hc)
      (hGfam_nn.mono fun _ hnn ξ ↦ mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _) (hnn ξ))
      (hgK_cont.mul hG_cont)
      (fun ξ ↦ mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _) (hG_nn ξ))
      hprod_unif
    have hsup_eq : sSup ((fun ξ ↦ gK ξ * G ξ) '' Set.univ) = Convex.starDilationFactor s K L := by
      rw [Convex.starDilationFactor_def]; congr 2; ext ξ; dsimp [gK]; rw [hgL ξ]
    rw [← hsup_eq]
    refine hmain.congr' ((eventually_gt_atTop (0 : ℝ) |>.and (hGfam_nn.and hgLfam)).mono
      fun p ⟨_, hnn_p, hgp⟩ ↦ ?_)
    congr 1
    rw [Convex.starDualMixedVolume_def, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    have hg_pos : 0 < (Convex.erayGauge K ξ.1).toReal :=
      hK.toReal_erayGauge_pos (ne_zero_of_mem_sphere ξ.2)
    dsimp [w, gK, n]
    rw [show -(-s * p) = s * p by ring, hgp ξ,
      Real.mul_rpow (Real.rpow_nonneg hg_pos.le _) (hnn_p ξ),
      ← Real.rpow_mul hg_pos.le,
      show -(Module.finrank ℝ E : ℝ) + -s * p = -(Module.finrank ℝ E : ℝ) + (-s) * p by ring,
      Real.rpow_add hg_pos]
    ring
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have hsph_empty : (Set.univ : Set (sphere (0 : E) 1)) = ∅ := by
      ext ξ; exact False.elim (ne_zero_of_mem_sphere ξ.2 (Subsingleton.elim ξ.1 0))
    have hd0 : Convex.starDilationFactor s K L = 0 := by
      rw [Convex.starDilationFactor_def, hsph_empty, image_empty, Real.sSup_empty]
    rw [hd0]
    refine tendsto_const_nhds.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun p hp ↦ ?_)
    dsimp only
    have hv0 : Convex.starDualMixedVolume (-s * p) K (Lfam p) = 0 := by
      simp [Convex.starDualMixedVolume_def, Module.finrank_eq_zero_of_subsingleton]
    rw [hv0, Real.zero_rpow (one_div_ne_zero hp.ne')]

/-- **Power-law dual mixed volume limit as $p \to \infty$ (fractional case)**: for any bounded
star body $K$, $s \in (0, 1)$, and $u \in W^{1,1}(E) \cap W^{1,\infty}(E)$,
$$\lim_{p \to \infty} \widetilde{V}_{-sp}(K, \Pi^{*,s}_p \widetilde{u})^{1/p}
  = \mathrm{dila}_s(K, \Pi^{*,s}_\infty \widetilde{u}).$$ -/
theorem tendsto_starDualMixedVolume_neg_mul_fracLpPolarBody_rpow_atTop
    {K : Set E} (hK : Convex.IsBoundedStarBody K) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (TauCeti.W1p.value u : E → ℝ) 1 volume)
    (hg1 : MemLp (TauCeti.W1p.gradient u : E → E) 1 volume) :
    Tendsto (fun p : ℝ ↦
      Convex.starDualMixedVolume (-s * p) K
        (fracLpPolarBody s p (continuousRep u)) ^ (1 / p))
      atTop (𝓝 (Convex.starDilationFactor s K
        (fracLinftyPolarBody s (continuousRep u)))) := by
  set f := continuousRep u
  exact tendsto_starDualMixedVolume_neg_mul_rpow_of_unif hK s
    (G := fun ξ ↦ fracLinftyPolarGauge s f ξ.1 ^ s)
    (Gfam := fun p ξ ↦ fracLpPolarGauge s p f ξ.1 ^ s)
    (((continuous_fracLinftyPolarGauge u hs).comp continuous_subtype_val).rpow_const
      fun _ ↦ Or.inr hs.1.le)
    (fun ξ ↦ Real.rpow_nonneg (fracLinftyPolarGauge_nonneg s f ξ.1) s)
    ((eventually_ge_atTop (1 : ℝ)).mono fun _ hp ↦
      ((continuous_fracLpPolarGauge hv1 hg1 hs hp).comp continuous_subtype_val).rpow_const
        fun _ ↦ Or.inr hs.1.le)
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ hp ξ ↦
      Real.rpow_nonneg (fracLpPolarGauge_nonneg hs.2.le hp.le f ξ.1) s)
    (tendstoUniformly_fracLpPolarGauge_rpow_atTop hv1 hg1 hs)
    (fun ξ ↦ by rw [toReal_erayGauge_fracLinftyPolarBody hs.1 f ξ.1])
    ((eventually_gt_atTop (0 : ℝ)).mono fun p hp ξ ↦ by
      rw [toReal_erayGauge_fracLpPolarBody hs hp f ξ.1,
        ← Real.rpow_mul (fracLpPolarGauge_nonneg hs.2.le hp.le f ξ.1)])

/-- **Power-law dual mixed volume limit as $p \to \infty$ (local case)**: for any bounded star
body $K$ and $u \in W^{1,\infty}(E)$ with $\nabla u \in L^1(E)$,
$$\lim_{p \to \infty} \widetilde{V}_{-p}(K, \Pi^*_p u)^{1/p}
  = \mathrm{dila}(K, \Pi^*_\infty u).$$ -/
theorem tendsto_starDualMixedVolume_neg_lpPolarBody_rpow_atTop
    {K : Set E} (hK : Convex.IsBoundedStarBody K)
    {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hg1 : MemLp (TauCeti.W1p.gradient u : E → E) 1 volume) :
    Tendsto (fun p : ℝ ↦ Convex.starDualMixedVolume (-p) K (lpPolarBody p u) ^ (1 / p))
      atTop (𝓝 (Convex.starDilation K (linftyPolarBody u))) := by
  rw [Convex.starDilation_def]
  have h1 := tendsto_starDualMixedVolume_neg_mul_rpow_of_unif hK 1
    (G := fun ξ ↦ linftyPolarGauge u ξ.1)
    (Gfam := fun p ξ ↦ lpPolarGauge p u ξ.1)
    ((continuous_linftyPolarGauge u).comp continuous_subtype_val)
    (fun ξ ↦ linftyPolarGauge_nonneg u ξ.1)
    ((eventually_ge_atTop (1 : ℝ)).mono fun _ hp ↦
      (continuous_lpPolarGauge hg1 hp).comp continuous_subtype_val)
    ((eventually_gt_atTop (0 : ℝ)).mono fun p _ ξ ↦ lpPolarGauge_nonneg p u ξ.1)
    (tendstoUniformly_lpPolarGauge_sphere_atTop hg1)
    (fun ξ ↦ by rw [toReal_erayGauge_linftyPolarBody u ξ.1, Real.rpow_one])
    ((eventually_gt_atTop (0 : ℝ)).mono fun p hp ξ ↦ by
      rw [toReal_erayGauge_lpPolarBody hp u ξ.1, one_mul])
  simpa only [neg_one_mul] using h1

/-- **Star dilation factor convergence as $s \to 1^-$**: for any bounded star body $K$ and
$u \in W^{1,\infty}(E)$,
$$\lim_{s \to 1^-} \mathrm{dila}_s(K, \Pi^{*,s}_\infty \widetilde{u})
  = \mathrm{dila}(K, \Pi^*_\infty u).$$ -/
theorem tendsto_starDilationFactor_fracLinftyPolarBody_nhdsLT_one
    {K : Set E} (hK : Convex.IsBoundedStarBody K)
    (u : TauCeti.W1p (volume : Measure E) ⊤ ∞) :
    Tendsto (fun s : ℝ ↦
      Convex.starDilationFactor s K (fracLinftyPolarBody s (continuousRep u)))
      (𝓝[<] 1) (𝓝 (Convex.starDilation K (linftyPolarBody u))) := by
  set f := continuousRep u
  by_cases hnt : Nontrivial E
  · have : CompactSpace (sphere (0 : E) 1) :=
      isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E) 1)
    set gK_fam : ℝ → sphere (0 : E) 1 → ℝ :=
      fun s ξ ↦ (Convex.erayGauge K ξ.1).toReal ^ (-s)
    have hgK_joint : Continuous (Function.uncurry gK_fam) :=
      (hK.continuous_erayGauge.comp continuous_snd).rpow continuous_fst.neg fun q ↦
        Or.inl (hK.toReal_erayGauge_pos (ne_zero_of_mem_sphere q.2.2)).ne'
    have hgK_unif : TendstoUniformly gK_fam (gK_fam 1) (𝓝[<] 1) :=
      tendstoUniformlyOn_univ.1 <|
        hgK_joint.tendstoUniformlyOn_of_tendsto isCompact_univ nhdsWithin_le_nhds
    have hgK1_cont : Continuous (gK_fam 1) :=
      hK.continuous_erayGauge.rpow_const fun ξ ↦
        Or.inl (hK.toReal_erayGauge_pos (ne_zero_of_mem_sphere ξ.2)).ne'
    set Ψ : ℝ → sphere (0 : E) 1 → ℝ :=
      fun s ξ ↦ gK_fam s ξ * fracLinftyPolarGauge s f ξ.1 ^ s
    set ψ : sphere (0 : E) 1 → ℝ := fun ξ ↦ gK_fam 1 ξ * linftyPolarGauge u ξ.1
    have hunif : TendstoUniformly Ψ ψ (𝓝[<] 1) :=
      tendstoUniformly_mul_sphere hgK1_cont
        ((continuous_linftyPolarGauge u).comp continuous_subtype_val)
        hgK_unif (tendstoUniformly_fracLinftyPolarGauge_rpow_nhdsLT_one u)
    have hsup := tendsto_sSup_sphere_of_tendstoUniformly
      ((Filter.eventually_mem_set.2 (Ioo_mem_nhdsLT zero_lt_one)).mono fun s hs ↦
        (hK.continuous_erayGauge.rpow_const fun ξ ↦
          Or.inl (hK.toReal_erayGauge_pos (ne_zero_of_mem_sphere ξ.2)).ne').mul
          (((continuous_fracLinftyPolarGauge u hs).comp continuous_subtype_val).rpow_const
            fun _ ↦ Or.inr hs.1.le))
      (hgK1_cont.mul ((continuous_linftyPolarGauge u).comp continuous_subtype_val))
      hunif
    have hψ_eq : sSup (ψ '' Set.univ) = Convex.starDilation K (linftyPolarBody u) := by
      rw [Convex.starDilation_def, Convex.starDilationFactor_def]; congr 2; ext ξ
      dsimp [ψ, gK_fam]; rw [toReal_erayGauge_linftyPolarBody u ξ.1, Real.rpow_one]
    rw [← hψ_eq]
    refine hsup.congr' ((Filter.eventually_mem_set.2 (Ioo_mem_nhdsLT zero_lt_one)).mono
      fun s hs ↦ ?_)
    dsimp only
    rw [Convex.starDilationFactor_def]; congr 2; ext ξ
    dsimp [Ψ, gK_fam]; rw [toReal_erayGauge_fracLinftyPolarBody hs.1 f ξ.1]
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have hsph_empty : (Set.univ : Set (sphere (0 : E) 1)) = ∅ := by
      ext ξ; exact False.elim (ne_zero_of_mem_sphere ξ.2 (Subsingleton.elim ξ.1 0))
    have h0 : ∀ s : ℝ, ∀ L : Set E, Convex.starDilationFactor s K L = 0 := fun s L ↦ by
      rw [Convex.starDilationFactor_def, hsph_empty, image_empty, Real.sSup_empty]
    rw [Convex.starDilation_def, h0]
    exact tendsto_const_nhds.congr fun s ↦ (h0 s _).symm

/-- **Power-law dual mixed volume convergence as $s \to 1^-$ ($L^p$ case)**: for any bounded star
body $K$, $1 \le p$, and $u \in W^{1,1}(E) \cap W^{1,\infty}(E)$,
$$\lim_{s \to 1^-} \widetilde{V}_{-sp}(K, \Pi^{*,s}_p \widetilde{u})^{1/p}
  = \widetilde{V}_{-p}(K, \Pi^*_p u)^{1/p}.$$ -/
theorem tendsto_starDualMixedVolume_neg_mul_fracLpPolarBody_rpow_nhdsLT_one
    {K : Set E} (hK : Convex.IsBoundedStarBody K)
    {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (TauCeti.W1p.value u : E → ℝ) 1 volume)
    (hg1 : MemLp (TauCeti.W1p.gradient u : E → E) 1 volume)
    {p : ℝ} (hp : 1 ≤ p) :
    Tendsto (fun s : ℝ ↦
      Convex.starDualMixedVolume (-s * p) K
        (fracLpPolarBody s p (continuousRep u)) ^ (1 / p))
      (𝓝[<] 1) (𝓝 (Convex.starDualMixedVolume (-p) K (lpPolarBody p u) ^ (1 / p))) := by
  set f := continuousRep u
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  by_cases hnt : Nontrivial E
  · have : CompactSpace (sphere (0 : E) 1) :=
      isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E) 1)
    set n : ℝ := (Module.finrank ℝ E : ℝ)
    have hK_joint : Continuous fun q : ℝ × sphere (0 : E) 1 ↦
        (Convex.erayGauge K q.2.1).toReal ^ (-n + -q.1 * p) :=
      (hK.continuous_erayGauge.comp continuous_snd).rpow
        (continuous_const.add (continuous_fst.neg.mul continuous_const))
        fun q ↦ Or.inl (hK.toReal_erayGauge_pos (ne_zero_of_mem_sphere q.2.2)).ne'
    obtain ⟨CK, hCK⟩ :=
      (((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod isCompact_univ).image hK_joint).bddAbove
    have hCK_nn : 0 ≤ CK := by
      obtain ⟨ξ₀, hξ₀⟩ := (NormedSpace.sphere_nonempty (E := E)).2 (zero_le_one : (0 : ℝ) ≤ 1)
      exact (Real.rpow_nonneg ENNReal.toReal_nonneg _).trans
        (hCK ⟨((1 : ℝ), ⟨ξ₀, hξ₀⟩), ⟨⟨zero_le_one, le_rfl⟩, mem_univ _⟩, rfl⟩)
    set E_max : ℝ := ∫ x : E, ‖TauCeti.W1p.gradient u x‖ ^ p ∂(volume : Measure E) +
      2 ^ p * ∫ x : E, |f x| ^ p ∂(volume : Measure E)
    have hdmv : Tendsto (fun s : ℝ ↦
        Convex.starDualMixedVolume (-s * p) K (fracLpPolarBody s p f))
        (𝓝[<] 1) (𝓝 (Convex.starDualMixedVolume (-p) K (lpPolarBody p u))) := by
      simp_rw [Convex.starDualMixedVolume_def]
      refine tendsto_const_nhds.mul (tendsto_integral_filter_of_norm_le_const ?_
        ⟨CK * E_max, ?_⟩ ?_)
      · filter_upwards [Filter.eventually_mem_set.2 (Ioo_mem_nhdsLT zero_lt_one)] with s hs
        refine ((hK.continuous_erayGauge.rpow_const fun ξ ↦
          Or.inl (hK.toReal_erayGauge_pos (ne_zero_of_mem_sphere ξ.2)).ne').mul
            ?_).aestronglyMeasurable
        have hcongr : (fun ξ : sphere (0 : E) 1 ↦
            (Convex.erayGauge (fracLpPolarBody s p f) ξ.1).toReal ^ (-(-s * p))) =
            fun ξ : sphere (0 : E) 1 ↦ fracLpPolarGauge s p f ξ.1 ^ (s * p) := by
          ext ξ
          rw [toReal_erayGauge_fracLpPolarBody hs hp0 f ξ.1, show -(-s * p) = s * p by ring]
        rw [hcongr]
        exact (((continuous_fracLpPolarGauge hv1 hg1 hs hp).comp
          continuous_subtype_val).rpow_const fun _ ↦ Or.inr (mul_pos hs.1 hp0).le)
      · filter_upwards [Filter.eventually_mem_set.2
          (Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1))] with s hs
        have hs01 : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
        refine .of_forall fun ξ ↦ ?_
        rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)
          (Real.rpow_nonneg ENNReal.toReal_nonneg _)),
          toReal_erayGauge_fracLpPolarBody hs01 hp0 f ξ.1,
          show -(-s * p) = p * s by ring, fracLpPolarGauge_rpow hs01 hp0 f ξ.1]
        have h1 : (Convex.erayGauge K ξ.1).toReal ^ (-n + -s * p) ≤ CK :=
          hCK ⟨(s, ξ), ⟨⟨hs01.1.le, hs01.2.le⟩, mem_univ ξ⟩, rfl⟩
        have h2 := mul_integral_Ioi_abs_sub_rpow_le_uniform u hv1 hg1 hp hs
          (mem_sphere_zero_iff_norm.1 ξ.2).le
        exact mul_le_mul h1 h2
          (mul_nonneg (mul_nonneg hp0.le (sub_nonneg.2 hs01.2.le))
            (setIntegral_nonneg measurableSet_Ioi fun _ ht ↦
              mul_nonneg (Real.rpow_nonneg ht.out.le _)
                (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)))
          hCK_nn
      · refine .of_forall fun ξ ↦ ?_
        have hK_lim : Tendsto (fun s : ℝ ↦
            (Convex.erayGauge K ξ.1).toReal ^ (-n + -s * p)) (𝓝[<] 1)
            (𝓝 ((Convex.erayGauge K ξ.1).toReal ^ (-n + -p))) := by
          have hc : ContinuousAt (fun s : ℝ ↦
              (Convex.erayGauge K ξ.1).toReal ^ (-n + -s * p)) 1 :=
            continuousAt_const.rpow
              (continuousAt_const.add (continuousAt_id.neg.mul continuousAt_const))
              (Or.inl (hK.toReal_erayGauge_pos (ne_zero_of_mem_sphere ξ.2)).ne')
          simpa only [neg_one_mul] using hc.tendsto.mono_left nhdsWithin_le_nhds
        have hL_lim : Tendsto (fun s : ℝ ↦
            (Convex.erayGauge (fracLpPolarBody s p f) ξ.1).toReal ^ (-(-s * p))) (𝓝[<] 1)
            (𝓝 ((Convex.erayGauge (lpPolarBody p u) ξ.1).toReal ^ (-(-p)))) := by
          rw [toReal_erayGauge_lpPolarBody hp0 u ξ.1, neg_neg, lpPolarGauge_rpow hp0.ne']
          refine (tendsto_integral_Ioi_abs_sub_rpow u hv1 hg1 ξ.1 hp).congr' ?_
          filter_upwards [Filter.eventually_mem_set.2 (Ioo_mem_nhdsLT zero_lt_one)] with s hs
          rw [toReal_erayGauge_fracLpPolarBody hs hp0 f ξ.1,
            show -(-s * p) = p * s by ring, fracLpPolarGauge_rpow hs hp0 f ξ.1]
        exact hK_lim.mul hL_lim
    exact hdmv.rpow_const (Or.inr (one_div_nonneg.2 hp0.le))
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have h0 : ∀ q : ℝ, ∀ L : Set E, Convex.starDualMixedVolume q K L = 0 := fun q L ↦ by
      simp [Convex.starDualMixedVolume_def, Module.finrank_eq_zero_of_subsingleton]
    simp_rw [h0]
    exact tendsto_const_nhds

end PowerLawDilationAsymptotics

/-! ### 5. Commutativity of Iterated Limits ($p \to \infty$ and $s \to 1^-$) -/

section IteratedLimitCommutativity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem iteratedLimit_comm_of_square {F : ℝ → ℝ → ℝ} {g₁ g₂ : ℝ → ℝ} {L : ℝ}
    (h1_in : ∀ s ∈ Set.Ioo (0 : ℝ) 1, Tendsto (fun p : ℝ ↦ F s p) atTop (𝓝 (g₁ s)))
    (h1_out : Tendsto g₁ (𝓝[<] 1) (𝓝 L))
    (h2_in : ∀ p : ℝ, 1 ≤ p → Tendsto (fun s : ℝ ↦ F s p) (𝓝[<] 1) (𝓝 (g₂ p)))
    (h2_out : Tendsto g₂ atTop (𝓝 L)) :
    Tendsto (fun s : ℝ ↦ limUnder atTop (fun p : ℝ ↦ F s p)) (𝓝[<] 1) (𝓝 L) ∧
      Tendsto (fun p : ℝ ↦ limUnder (𝓝[<] (1 : ℝ)) (fun s : ℝ ↦ F s p)) atTop (𝓝 L) ∧
      limUnder (𝓝[<] (1 : ℝ)) (fun s : ℝ ↦ limUnder atTop (fun p : ℝ ↦ F s p)) =
        limUnder atTop (fun p : ℝ ↦ limUnder (𝓝[<] (1 : ℝ)) (fun s : ℝ ↦ F s p)) := by
  have : (𝓝[<] (1 : ℝ)).NeBot := nhdsLT_one_neBot
  have ht1 : Tendsto (fun s : ℝ ↦ limUnder atTop (fun p : ℝ ↦ F s p)) (𝓝[<] 1) (𝓝 L) :=
    h1_out.congr' ((Filter.eventually_mem_set.2 (Ioo_mem_nhdsLT zero_lt_one)).mono
      fun s hs ↦ (h1_in s hs).limUnder_eq.symm)
  have ht2 : Tendsto (fun p : ℝ ↦ limUnder (𝓝[<] (1 : ℝ)) (fun s : ℝ ↦ F s p)) atTop (𝓝 L) :=
    h2_out.congr' ((eventually_ge_atTop (1 : ℝ)).mono fun p hp ↦ (h2_in p hp).limUnder_eq.symm)
  exact ⟨ht1, ht2, ht1.limUnder_eq.trans ht2.limUnder_eq.symm⟩

/-- **Commutativity of iterated limits for Minkowski gauges**: for any
$u \in W^{1,1}(E) \cap W^{1,\infty}(E)$ and $\xi \in E$, the iterated limits
$\lim_{s \to 1^-} \lim_{p \to \infty} \|\xi\|_{\Pi^{*,s}_p \widetilde{u}}$ and
$\lim_{p \to \infty} \lim_{s \to 1^-} \|\xi\|_{\Pi^{*,s}_p \widetilde{u}}$ both exist and equal
$\|\xi\|_{\Pi^*_\infty u}$. -/
theorem iteratedLimit_fracLpPolarGauge_comm
    {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (TauCeti.W1p.value u : E → ℝ) 1 volume)
    (hg1 : MemLp (TauCeti.W1p.gradient u : E → E) 1 volume) (ξ : E) :
    Tendsto
        (fun s : ℝ ↦
          limUnder atTop (fun p : ℝ ↦ fracLpPolarGauge s p (continuousRep u) ξ))
        (𝓝[<] 1) (𝓝 (linftyPolarGauge u ξ)) ∧
      Tendsto
        (fun p : ℝ ↦
          limUnder (𝓝[<] (1 : ℝ))
            (fun s : ℝ ↦ fracLpPolarGauge s p (continuousRep u) ξ))
        atTop (𝓝 (linftyPolarGauge u ξ)) ∧
      limUnder (𝓝[<] (1 : ℝ))
          (fun s : ℝ ↦
            limUnder atTop (fun p : ℝ ↦ fracLpPolarGauge s p (continuousRep u) ξ)) =
        limUnder atTop
          (fun p : ℝ ↦
            limUnder (𝓝[<] (1 : ℝ))
              (fun s : ℝ ↦ fracLpPolarGauge s p (continuousRep u) ξ)) :=
  iteratedLimit_comm_of_square
    (fun _ hs ↦ tendsto_fracLpPolarGauge_atTop hv1 hg1 hs ξ)
    (tendsto_fracLinftyPolarGauge_nhdsLT_one u ξ)
    (fun _ hp ↦ tendsto_fracLpPolarGauge_nhdsLT_one hv1 hg1 hp ξ)
    (tendsto_lpPolarGauge_atTop hg1 ξ)

/-- **Commutativity of iterated limits for polar body volumes**: for any nonzero
$u \in W^{1,1}(E) \cap W^{1,\infty}(E)$, the iterated limits
$\lim_{s \to 1^-} \lim_{p \to \infty} |\Pi^{*,s}_p \widetilde{u}|$ and
$\lim_{p \to \infty} \lim_{s \to 1^-} |\Pi^{*,s}_p \widetilde{u}|$ both exist and equal
$|\Pi^*_\infty u|$. -/
theorem iteratedLimit_volume_fracLpPolarBody_comm
    {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (TauCeti.W1p.value u : E → ℝ) 1 volume)
    (hg1 : MemLp (TauCeti.W1p.gradient u : E → E) 1 volume) (hu : u ≠ 0) :
    Tendsto
        (fun s : ℝ ↦
          limUnder atTop (fun p : ℝ ↦
            (volume : Measure E).real (fracLpPolarBody s p (continuousRep u))))
        (𝓝[<] 1) (𝓝 ((volume : Measure E).real (linftyPolarBody u))) ∧
      Tendsto
        (fun p : ℝ ↦
          limUnder (𝓝[<] (1 : ℝ)) (fun s : ℝ ↦
            (volume : Measure E).real (fracLpPolarBody s p (continuousRep u))))
        atTop (𝓝 ((volume : Measure E).real (linftyPolarBody u))) ∧
      limUnder (𝓝[<] (1 : ℝ))
          (fun s : ℝ ↦ limUnder atTop (fun p : ℝ ↦
            (volume : Measure E).real (fracLpPolarBody s p (continuousRep u)))) =
        limUnder atTop
          (fun p : ℝ ↦ limUnder (𝓝[<] (1 : ℝ)) (fun s : ℝ ↦
            (volume : Measure E).real (fracLpPolarBody s p (continuousRep u)))) :=
  iteratedLimit_comm_of_square
    (fun _ hs ↦ tendsto_volume_fracLpPolarBody_atTop hv1 hg1 hu hs)
    (tendsto_volume_fracLinftyPolarBody_nhdsLT_one hv1 hu)
    (fun _ hp ↦ tendsto_volume_fracLpPolarBody_nhdsLT_one hv1 hg1 hu hp)
    (tendsto_volume_lpPolarBody_atTop hv1 hg1 hu)

/-- **Commutativity of iterated limits for dual mixed volumes**: under either supercritical or
subcritical star-body assumptions on $(K, q)$, for any nonzero
$u \in W^{1,1}(E) \cap W^{1,\infty}(E)$, the iterated limits of
$\widetilde{V}_q(K, \Pi^{*,s}_p \widetilde{u})$ as $p \to \infty$ and $s \to 1^-$ both exist and
equal $\widetilde{V}_q(K, \Pi^*_\infty u)$. -/
theorem iteratedLimit_starDualMixedVolume_fracLpPolarBody_comm
    {K : Set E} {q : ℝ}
    (hKq : (Convex.IsStarSetBody K ∧ (Module.finrank ℝ E : ℝ) < q) ∨
      (Convex.IsBoundedStarBody K ∧ q < (Module.finrank ℝ E : ℝ) ∧ q ≠ 0))
    {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (TauCeti.W1p.value u : E → ℝ) 1 volume)
    (hg1 : MemLp (TauCeti.W1p.gradient u : E → E) 1 volume) (hu : u ≠ 0) :
    Tendsto
        (fun s : ℝ ↦
          limUnder atTop (fun p : ℝ ↦
            Convex.starDualMixedVolume q K
              (fracLpPolarBody s p (continuousRep u))))
        (𝓝[<] 1) (𝓝 (Convex.starDualMixedVolume q K (linftyPolarBody u))) ∧
      Tendsto
        (fun p : ℝ ↦
          limUnder (𝓝[<] (1 : ℝ)) (fun s : ℝ ↦
            Convex.starDualMixedVolume q K
              (fracLpPolarBody s p (continuousRep u))))
        atTop (𝓝 (Convex.starDualMixedVolume q K (linftyPolarBody u))) ∧
      limUnder (𝓝[<] (1 : ℝ))
          (fun s : ℝ ↦ limUnder atTop (fun p : ℝ ↦
            Convex.starDualMixedVolume q K
              (fracLpPolarBody s p (continuousRep u)))) =
        limUnder atTop
          (fun p : ℝ ↦ limUnder (𝓝[<] (1 : ℝ)) (fun s : ℝ ↦
            Convex.starDualMixedVolume q K
              (fracLpPolarBody s p (continuousRep u)))) :=
  iteratedLimit_comm_of_square
    (fun _ hs ↦ tendsto_starDualMixedVolume_fracLpPolarBody_atTop hKq hv1 hg1 hu hs)
    (tendsto_starDualMixedVolume_fracLinftyPolarBody_nhdsLT_one hKq hv1 hu)
    (fun _ hp ↦ tendsto_starDualMixedVolume_fracLpPolarBody_nhdsLT_one hKq hv1 hg1 hu hp)
    (tendsto_starDualMixedVolume_lpPolarBody_atTop hKq hv1 hg1 hu)

/-- **Commutativity of iterated limits for power-law dual mixed volumes**: for any bounded star
body $K$ and $u \in W^{1,1}(E) \cap W^{1,\infty}(E)$, the iterated limits of
$\widetilde{V}_{-sp}(K, \Pi^{*,s}_p \widetilde{u})^{1/p}$ as $p \to \infty$ and $s \to 1^-$ both
exist and equal $\mathrm{dila}(K, \Pi^*_\infty u)$. -/
theorem iteratedLimit_starDualMixedVolume_rpow_fracLpPolarBody_comm
    {K : Set E} (hK : Convex.IsBoundedStarBody K)
    {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (TauCeti.W1p.value u : E → ℝ) 1 volume)
    (hg1 : MemLp (TauCeti.W1p.gradient u : E → E) 1 volume) :
    Tendsto
        (fun s : ℝ ↦
          limUnder atTop (fun p : ℝ ↦
            Convex.starDualMixedVolume (-s * p) K
              (fracLpPolarBody s p (continuousRep u)) ^ (1 / p)))
        (𝓝[<] 1) (𝓝 (Convex.starDilation K (linftyPolarBody u))) ∧
      Tendsto
        (fun p : ℝ ↦
          limUnder (𝓝[<] (1 : ℝ)) (fun s : ℝ ↦
            Convex.starDualMixedVolume (-s * p) K
              (fracLpPolarBody s p (continuousRep u)) ^ (1 / p)))
        atTop (𝓝 (Convex.starDilation K (linftyPolarBody u))) ∧
      limUnder (𝓝[<] (1 : ℝ))
          (fun s : ℝ ↦ limUnder atTop (fun p : ℝ ↦
            Convex.starDualMixedVolume (-s * p) K
              (fracLpPolarBody s p (continuousRep u)) ^ (1 / p))) =
        limUnder atTop
          (fun p : ℝ ↦ limUnder (𝓝[<] (1 : ℝ)) (fun s : ℝ ↦
            Convex.starDualMixedVolume (-s * p) K
              (fracLpPolarBody s p (continuousRep u)) ^ (1 / p))) :=
  iteratedLimit_comm_of_square
    (fun _ hs ↦
      tendsto_starDualMixedVolume_neg_mul_fracLpPolarBody_rpow_atTop hK hs hv1 hg1)
    (tendsto_starDilationFactor_fracLinftyPolarBody_nhdsLT_one hK u)
    (fun _ hp ↦
      tendsto_starDualMixedVolume_neg_mul_fracLpPolarBody_rpow_nhdsLT_one hK hv1 hg1 hp)
    (tendsto_starDualMixedVolume_neg_lpPolarBody_rpow_atTop hK hg1)

end IteratedLimitCommutativity

end Papers.arxiv_2601_05153
