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

public import Papers.arxiv_2601_05153.SymmetricDilationLimits

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.Sequences

/-!
# Endpoint Lipschitz/Hölder Isoperimetric Inequalities and Radial Symmetry

This module proves the finite-$p$ functional affine fractional isoperimetric inequality
`\eqref{iso-p}` and its dilate equality characterization, Corollary 5.7 (`\label{prop.endpoint}`,
endpoints `\eqref{eq:endpoint-H}` and `\eqref{eq:endpoint-L}`, dilate equality sufficiency, and
subsequence rigidity from equality in `\eqref{iso-p}` and uniform `\eqref{equa-endpoint}`), and
Remark 5.8(2) on radial symmetry and Euclidean-ball equality under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2601_05153.starDualMixedVolume_neg_mul_fracLpPolarBody_rpow_ge`,
  `Papers.arxiv_2601_05153.starDualMixedVolume_neg_mul_fracLpPolarBody_rpow_eq_iff_dilate`:
  finite-$p$ functional affine fractional isoperimetric inequality `\eqref{iso-p}` and equality.
* `Papers.arxiv_2601_05153.starDilationFactor_fracLinftyPolarBody_ge_volume_rpow`,
  `Papers.arxiv_2601_05153.anisoHolderSeminorm_ge_volume_rpow`,
  `Papers.arxiv_2601_05153.starDilation_linftyPolarBody_ge_volume_rpow`,
  `Papers.arxiv_2601_05153.sSup_sphere_linftyPolarGauge_ge_volume_rpow`:
  endpoint inequalities `\eqref{eq:endpoint-H}` and `\eqref{eq:endpoint-L}` (Corollary 5.7).
* `Papers.arxiv_2601_05153.starDilationFactor_fracLinftyPolarBody_eq_volume_rpow_of_dilate`,
  `Papers.arxiv_2601_05153.anisoHolderSeminorm_eq_volume_rpow_of_dilate`,
  `Papers.arxiv_2601_05153.starDilation_linftyPolarBody_eq_volume_rpow_of_dilate`,
  `Papers.arxiv_2601_05153.sSup_sphere_linftyPolarGauge_eq_volume_rpow_of_dilate`,
  `Papers.arxiv_2601_05153.exists_dilate_fracLinftyPolarBody_of_forall_eq_iso_p`,
  `Papers.arxiv_2601_05153.exists_dilate_linftyPolarBody_of_forall_dilate`:
  dilate equality sufficiency and subsequence rigidity in Corollary 5.7.
* `Papers.arxiv_2601_05153.fracLinftyPolarGauge_const_on_sphere_of_isRadial`,
  `Papers.arxiv_2601_05153.linftyPolarGauge_const_on_sphere_of_isRadial`,
  `Papers.arxiv_2601_05153.fracLinftyPolarBody_isDilate_closedBall_of_isRadial`,
  `Papers.arxiv_2601_05153.linftyPolarBody_isDilate_closedBall_of_isRadial`,
  `Papers.arxiv_2601_05153.anisoHolderSeminorm_closedBall_eq_of_isRadial`,
  `Papers.arxiv_2601_05153.sSup_sphere_linftyPolarGauge_closedBall_eq_of_isRadial`:
  Remark 5.8(2) on radial symmetry and Euclidean-ball equality.

## Source correspondence

* `arXiv:2601.05153v1`, `\label{sec:asymmetric}` (`\label{prop.endpoint}`,
  `\eqref{dual-mixed-ineq}`, `\eqref{eq:endpoint-H}`, `\eqref{eq:endpoint-L}`, `\eqref{iso-p}`,
  `\eqref{equa-endpoint}`, and Remark 5.8(2)).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ENNReal InnerProductSpace NNReal Pointwise

namespace Papers.arxiv_2601_05153

open AnisotropicSobolev

section FinitePAndEndpointIsoperimetric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Finite-$p$ functional affine fractional isoperimetric inequality** (`\eqref{iso-p}`): for
any bounded star body $K \subseteq E$, $s \in (0, 1)$, $p \ge 1$, and nonzero
$u \in W^{1,1}(E) \cap W^{1,\infty}(E)$,
$$\widetilde{V}_{-sp}(K, \Pi^{*,s}_p \widetilde{u})^{1/p}
  \ge |K|^{1/p + s/n} |\Pi^{*,s}_p \widetilde{u}|^{-s/n}.$$ -/
theorem starDualMixedVolume_neg_mul_fracLpPolarBody_rpow_ge [Nontrivial E]
    {K : Set E} (hK : Convex.IsBoundedStarBody K) {s p : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    (hp : 1 ≤ p) {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (TauCeti.W1p.value u : E → ℝ) 1 volume)
    (hg1 : MemLp (TauCeti.W1p.gradient u : E → E) 1 volume) (hu : u ≠ 0) :
    (volume : Measure E).real K ^ (1 / p + s / (Module.finrank ℝ E : ℝ)) *
        (volume : Measure E).real (fracLpPolarBody s p (continuousRep u)) ^
          (-s / (Module.finrank ℝ E : ℝ)) ≤
      Convex.starDualMixedVolume (-s * p) K
        (fracLpPolarBody s p (continuousRep u)) ^ (1 / p) := by
  set L := fracLpPolarBody s p (continuousRep u)
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.2 Module.finrank_pos
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hq : -s * p < 0 := mul_neg_of_neg_of_pos (neg_lt_zero.2 hs.1) hp0
  have hL : Convex.IsBoundedStarBody L := isBoundedStarBody_fracLpPolarBody hv1 hg1 hu hs hp
  have hdmv := Convex.starDualMixedVolume_ge_volume_rpow_of_neg hq hK hL
  have hVK_nn : 0 ≤ (volume : Measure E).real K := ENNReal.toReal_nonneg
  have hVL_nn : 0 ≤ (volume : Measure E).real L := ENNReal.toReal_nonneg
  have hrpow := Real.rpow_le_rpow
    (mul_nonneg (Real.rpow_nonneg hVK_nn _) (Real.rpow_nonneg hVL_nn _))
    hdmv (one_div_nonneg.2 hp0.le)
  rw [Real.mul_rpow (Real.rpow_nonneg hVK_nn _) (Real.rpow_nonneg hVL_nn _),
    ← Real.rpow_mul hVK_nn, ← Real.rpow_mul hVL_nn] at hrpow
  have hexpK : (n - -s * p) / n * (1 / p) = 1 / p + s / n := by
    field_simp [hn_pos.ne', hp0.ne']
    ring
  have hexpL : -s * p / n * (1 / p) = -s / n := by
    field_simp [hn_pos.ne', hp0.ne']
  rwa [hexpK, hexpL] at hrpow

/-- **Equality characterization in `\eqref{iso-p}`**: equality holds in
`starDualMixedVolume_neg_mul_fracLpPolarBody_rpow_ge` if and only if
$\Pi^{*,s}_p \widetilde{u}$ is a positive spherical dilate of $K$. -/
theorem starDualMixedVolume_neg_mul_fracLpPolarBody_rpow_eq_iff_dilate [Nontrivial E]
    {K : Set E} (hK : Convex.IsBoundedStarBody K) {s p : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    (hp : 1 ≤ p) {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (TauCeti.W1p.value u : E → ℝ) 1 volume)
    (hg1 : MemLp (TauCeti.W1p.gradient u : E → E) 1 volume) (hu : u ≠ 0) :
    Convex.starDualMixedVolume (-s * p) K
          (fracLpPolarBody s p (continuousRep u)) ^ (1 / p) =
        (volume : Measure E).real K ^ (1 / p + s / (Module.finrank ℝ E : ℝ)) *
          (volume : Measure E).real (fracLpPolarBody s p (continuousRep u)) ^
            (-s / (Module.finrank ℝ E : ℝ)) ↔
      ∃ c > 0, ∀ ξ : sphere (0 : E) 1,
        fracLpPolarGauge s p (continuousRep u) ξ.1 =
          c * (Convex.erayGauge K ξ.1).toReal := by
  set f := continuousRep u
  set L := fracLpPolarBody s p f
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.2 Module.finrank_pos
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hq : -s * p < 0 := mul_neg_of_neg_of_pos (neg_lt_zero.2 hs.1) hp0
  have hL : Convex.IsBoundedStarBody L := isBoundedStarBody_fracLpPolarBody hv1 hg1 hu hs hp
  have hVK_nn : 0 ≤ (volume : Measure E).real K := ENNReal.toReal_nonneg
  have hVL_nn : 0 ≤ (volume : Measure E).real L := ENNReal.toReal_nonneg
  have hrhs_pow :
      ((volume : Measure E).real K ^ (1 / p + s / n) *
          (volume : Measure E).real L ^ (-s / n)) ^ p =
        (volume : Measure E).real K ^ ((n - -s * p) / n) *
          (volume : Measure E).real L ^ (-s * p / n) := by
    rw [Real.mul_rpow (Real.rpow_nonneg hVK_nn _) (Real.rpow_nonneg hVL_nn _),
      ← Real.rpow_mul hVK_nn, ← Real.rpow_mul hVL_nn]
    have hK_exp : (1 / p + s / n) * p = (n - -s * p) / n := by
      field_simp [hn_pos.ne', hp0.ne']
      ring
    have hL_exp : (-s / n) * p = -s * p / n := by
      field_simp [hn_pos.ne']
    rw [hK_exp, hL_exp]
  have heq_iff :
      Convex.starDualMixedVolume (-s * p) K L ^ (1 / p) =
          (volume : Measure E).real K ^ (1 / p + s / n) *
            (volume : Measure E).real L ^ (-s / n) ↔
        Convex.starDualMixedVolume (-s * p) K L =
          (volume : Measure E).real K ^ ((n - -s * p) / n) *
            (volume : Measure E).real L ^ (-s * p / n) := by
    constructor
    · intro h
      have hpow := congrArg (fun x : ℝ ↦ x ^ p) h
      rw [← Real.rpow_mul (Convex.starDualMixedVolume_nonneg _ _ _),
        one_div_mul_cancel hp0.ne', Real.rpow_one, hrhs_pow] at hpow
      exact hpow
    · intro h
      have hroot := congrArg (fun x : ℝ ↦ x ^ (1 / p)) h
      rw [← hrhs_pow, ← Real.rpow_mul (mul_nonneg (Real.rpow_nonneg hVK_nn _)
        (Real.rpow_nonneg hVL_nn _)), mul_one_div_cancel hp0.ne', Real.rpow_one] at hroot
      exact hroot
  rw [heq_iff, Convex.starDualMixedVolume_eq_volume_rpow_iff_dilate hq hK hL]
  refine ⟨fun ⟨c, hc, hd⟩ ↦ ⟨c, hc, fun ξ ↦ ?_⟩, fun ⟨c, hc, hd⟩ ↦ ⟨c, hc, fun ξ ↦ ?_⟩⟩
  · have h := hd ξ
    rwa [toReal_erayGauge_fracLpPolarBody hs hp0 f ξ.1] at h
  · have h := hd ξ
    rwa [toReal_erayGauge_fracLpPolarBody hs hp0 f ξ.1]

/-- **Corollary 5.7** (`\label{prop.endpoint}`, dilation form of `\eqref{eq:endpoint-H}`): for
any bounded star body $K \subseteq E$, $s \in (0, 1)$, and nonzero
$u \in W^{1,1}(E) \cap W^{1,\infty}(E)$,
$$\mathrm{dila}_s(K, \Pi^{*,s}_\infty \widetilde{u})
  \ge |K|^{s/n} |\Pi^{*,s}_\infty \widetilde{u}|^{-s/n}.$$ -/
theorem starDilationFactor_fracLinftyPolarBody_ge_volume_rpow [Nontrivial E]
    {K : Set E} (hK : Convex.IsBoundedStarBody K) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (TauCeti.W1p.value u : E → ℝ) 1 volume)
    (hg1 : MemLp (TauCeti.W1p.gradient u : E → E) 1 volume) (hu : u ≠ 0) :
    (volume : Measure E).real K ^ (s / (Module.finrank ℝ E : ℝ)) *
        (volume : Measure E).real (fracLinftyPolarBody s (continuousRep u)) ^
          (-s / (Module.finrank ℝ E : ℝ)) ≤
      Convex.starDilationFactor s K (fracLinftyPolarBody s (continuousRep u)) := by
  set f := continuousRep u
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  have hVK_pos : 0 < (volume : Measure E).real K :=
    ENNReal.toReal_pos hK.volume_pos.ne' hK.volume_lt_top.ne
  have hL_lim := isBoundedStarBody_fracLinftyPolarBody hv1 hu hs
  have hVL_pos : 0 < (volume : Measure E).real (fracLinftyPolarBody s f) :=
    ENNReal.toReal_pos hL_lim.volume_pos.ne' hL_lim.volume_lt_top.ne
  have hexp0 : Tendsto (fun p : ℝ ↦ 1 / p + s / n) atTop (𝓝 (s / n)) := by
    have h0 : Tendsto (fun p : ℝ ↦ (1 : ℝ) / p) atTop (𝓝 (0 : ℝ)) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa only [zero_add] using h0.add tendsto_const_nhds
  have hK_lim :
      Tendsto (fun p : ℝ ↦ (volume : Measure E).real K ^ (1 / p + s / n)) atTop
        (𝓝 ((volume : Measure E).real K ^ (s / n))) :=
    tendsto_const_nhds.rpow hexp0 (Or.inl hVK_pos.ne')
  have hL_vol_lim :
      Tendsto
        (fun p : ℝ ↦ (volume : Measure E).real (fracLpPolarBody s p f) ^ (-s / n))
        atTop (𝓝 ((volume : Measure E).real (fracLinftyPolarBody s f) ^ (-s / n))) :=
    (tendsto_volume_fracLpPolarBody_atTop hv1 hg1 hu hs).rpow tendsto_const_nhds
      (Or.inl hVL_pos.ne')
  have h_lhs_lim := hK_lim.mul hL_vol_lim
  have h_rhs_lim := tendsto_starDualMixedVolume_neg_mul_fracLpPolarBody_rpow_atTop hK hs hv1 hg1
  exact le_of_tendsto_of_tendsto h_lhs_lim h_rhs_lim
    ((eventually_ge_atTop (1 : ℝ)).mono fun _ hp ↦
      starDualMixedVolume_neg_mul_fracLpPolarBody_rpow_ge hK hs hp hv1 hg1 hu)

/-- **Corollary 5.7** (`\label{prop.endpoint}`, anisotropic Hölder form `\eqref{eq:endpoint-H}`):
for any bounded star body $K \subseteq E$, $s \in (0, 1)$, and nonzero
$u \in W^{1,1}(E) \cap W^{1,\infty}(E)$,
$$\sup_{x \ne y} \frac{|\widetilde{u}(x) - \widetilde{u}(y)|}{\|x - y\|_K^s}
  \ge |K|^{s/n} |\Pi^{*,s}_\infty \widetilde{u}|^{-s/n}.$$ -/
theorem anisoHolderSeminorm_ge_volume_rpow [Nontrivial E]
    {K : Set E} (hK : Convex.IsBoundedStarBody K) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (TauCeti.W1p.value u : E → ℝ) 1 volume)
    (hg1 : MemLp (TauCeti.W1p.gradient u : E → E) 1 volume) (hu : u ≠ 0) :
    (volume : Measure E).real K ^ (s / (Module.finrank ℝ E : ℝ)) *
        (volume : Measure E).real (fracLinftyPolarBody s (continuousRep u)) ^
          (-s / (Module.finrank ℝ E : ℝ)) ≤
      Convex.anisoHolderSeminorm s K (continuousRep u) :=
  (starDilationFactor_fracLinftyPolarBody_ge_volume_rpow hK hs hv1 hg1 hu).trans_eq
    (starDilationFactor_fracLinftyPolarBody_eq_anisoHolderSeminorm hs hK u)

/-- **Corollary 5.7** (`\label{prop.endpoint}`, dilation form of `\eqref{eq:endpoint-L}`):
for any bounded star body $K \subseteq E$ and nonzero $u \in W^{1,1}(E) \cap W^{1,\infty}(E)$,
$$\mathrm{dila}(K, \Pi^*_\infty u)
  \ge |K|^{1/n} |\Pi^*_\infty u|^{-1/n}.$$ -/
theorem starDilation_linftyPolarBody_ge_volume_rpow [Nontrivial E]
    {K : Set E} (hK : Convex.IsBoundedStarBody K)
    {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (TauCeti.W1p.value u : E → ℝ) 1 volume)
    (hg1 : MemLp (TauCeti.W1p.gradient u : E → E) 1 volume) (hu : u ≠ 0) :
    (volume : Measure E).real K ^ (1 / (Module.finrank ℝ E : ℝ)) *
        (volume : Measure E).real (linftyPolarBody u) ^ (-1 / (Module.finrank ℝ E : ℝ)) ≤
      Convex.starDilation K (linftyPolarBody u) := by
  have : (𝓝[<] (1 : ℝ)).NeBot := nhdsLT_one_neBot
  set f := continuousRep u
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  have hVK_pos : 0 < (volume : Measure E).real K :=
    ENNReal.toReal_pos hK.volume_pos.ne' hK.volume_lt_top.ne
  have hL_lim := isBoundedStarBody_linftyPolarBody hv1 hu
  have hVL_pos : 0 < (volume : Measure E).real (linftyPolarBody u) :=
    ENNReal.toReal_pos hL_lim.volume_pos.ne' hL_lim.volume_lt_top.ne
  have hK_exp : Tendsto (fun s : ℝ ↦ s / n) (𝓝[<] 1) (𝓝 (1 / n)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).div_const n
  have hK_lim :
      Tendsto (fun s : ℝ ↦ (volume : Measure E).real K ^ (s / n)) (𝓝[<] 1)
        (𝓝 ((volume : Measure E).real K ^ (1 / n))) :=
    tendsto_const_nhds.rpow hK_exp (Or.inl hVK_pos.ne')
  have hL_exp : Tendsto (fun s : ℝ ↦ -s / n) (𝓝[<] 1) (𝓝 (-1 / n)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).neg.div_const n
  have hL_vol_lim :
      Tendsto (fun s : ℝ ↦ (volume : Measure E).real (fracLinftyPolarBody s f) ^ (-s / n))
        (𝓝[<] 1) (𝓝 ((volume : Measure E).real (linftyPolarBody u) ^ (-1 / n))) :=
    (tendsto_volume_fracLinftyPolarBody_nhdsLT_one hv1 hu).rpow hL_exp (Or.inl hVL_pos.ne')
  have h_lhs_lim := hK_lim.mul hL_vol_lim
  have h_rhs_lim := tendsto_starDilationFactor_fracLinftyPolarBody_nhdsLT_one hK u
  exact le_of_tendsto_of_tendsto h_lhs_lim h_rhs_lim
    ((Filter.eventually_mem_set.2 (Ioo_mem_nhdsLT zero_lt_one)).mono fun _ hs ↦
      starDilationFactor_fracLinftyPolarBody_ge_volume_rpow hK hs hv1 hg1 hu)

/-- **Corollary 5.7** (`\label{prop.endpoint}`, spherical supremum form `\eqref{eq:endpoint-L}`):
for any bounded star body $K \subseteq E$ and nonzero $u \in W^{1,1}(E) \cap W^{1,\infty}(E)$,
$$\sup_{\xi \in \mathbb{S}_E} \frac{\|\langle \nabla u, \xi \rangle\|_{L^\infty}}{\|\xi\|_K}
  \ge |K|^{1/n} |\Pi^*_\infty u|^{-1/n}.$$ -/
theorem sSup_sphere_linftyPolarGauge_ge_volume_rpow [Nontrivial E]
    {K : Set E} (hK : Convex.IsBoundedStarBody K)
    {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (TauCeti.W1p.value u : E → ℝ) 1 volume)
    (hg1 : MemLp (TauCeti.W1p.gradient u : E → E) 1 volume) (hu : u ≠ 0) :
    (volume : Measure E).real K ^ (1 / (Module.finrank ℝ E : ℝ)) *
        (volume : Measure E).real (linftyPolarBody u) ^ (-1 / (Module.finrank ℝ E : ℝ)) ≤
      sSup ((fun ξ : sphere (0 : E) 1 ↦
        linftyPolarGauge u ξ.1 / (Convex.erayGauge K ξ.1).toReal) '' Set.univ) :=
  (starDilation_linftyPolarBody_ge_volume_rpow hK hv1 hg1 hu).trans_eq
    (starDilation_linftyPolarBody_eq_sSup_sphere K u)

/-- **Dilate equality sufficiency in `\eqref{eq:endpoint-H}`** (dilation factor form):
if $\Pi^{*,s}_\infty \widetilde{u}$ is a positive spherical dilate of $K$, then exact equality
holds in `starDilationFactor_fracLinftyPolarBody_ge_volume_rpow`. -/
theorem starDilationFactor_fracLinftyPolarBody_eq_volume_rpow_of_dilate [Nontrivial E]
    {K : Set E} (hK : Convex.IsBoundedStarBody K) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (TauCeti.W1p.value u : E → ℝ) 1 volume) (hu : u ≠ 0)
    (hdil : ∃ c > 0, ∀ ξ : sphere (0 : E) 1,
      fracLinftyPolarGauge s (continuousRep u) ξ.1 =
        c * (Convex.erayGauge K ξ.1).toReal) :
    Convex.starDilationFactor s K (fracLinftyPolarBody s (continuousRep u)) =
      (volume : Measure E).real K ^ (s / (Module.finrank ℝ E : ℝ)) *
        (volume : Measure E).real (fracLinftyPolarBody s (continuousRep u)) ^
          (-s / (Module.finrank ℝ E : ℝ)) := by
  set f := continuousRep u
  have hL := isBoundedStarBody_fracLinftyPolarBody hv1 hu hs
  obtain ⟨c, hc, hgauge⟩ := hdil
  refine (Convex.starDilationFactor_eq_volume_ratio_of_dilate hK hL ⟨c, hc, fun ξ ↦ ?_⟩).symm
  rw [toReal_erayGauge_fracLinftyPolarBody hs.1 f ξ.1, hgauge ξ]

/-- **Dilate equality sufficiency in `\eqref{eq:endpoint-H}`** (anisotropic Hölder form):
if $\Pi^{*,s}_\infty \widetilde{u}$ is a positive spherical dilate of $K$, then exact equality
holds in `anisoHolderSeminorm_ge_volume_rpow`. -/
theorem anisoHolderSeminorm_eq_volume_rpow_of_dilate [Nontrivial E]
    {K : Set E} (hK : Convex.IsBoundedStarBody K) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (TauCeti.W1p.value u : E → ℝ) 1 volume) (hu : u ≠ 0)
    (hdil : ∃ c > 0, ∀ ξ : sphere (0 : E) 1,
      fracLinftyPolarGauge s (continuousRep u) ξ.1 =
        c * (Convex.erayGauge K ξ.1).toReal) :
    Convex.anisoHolderSeminorm s K (continuousRep u) =
      (volume : Measure E).real K ^ (s / (Module.finrank ℝ E : ℝ)) *
        (volume : Measure E).real (fracLinftyPolarBody s (continuousRep u)) ^
          (-s / (Module.finrank ℝ E : ℝ)) :=
  (starDilationFactor_fracLinftyPolarBody_eq_anisoHolderSeminorm hs hK u).symm.trans
    (starDilationFactor_fracLinftyPolarBody_eq_volume_rpow_of_dilate hK hs hv1 hu hdil)

/-- **Dilate equality sufficiency in `\eqref{eq:endpoint-L}`** (dilation form):
if $\Pi^*_\infty u$ is a positive spherical dilate of $K$, then exact equality holds in
`starDilation_linftyPolarBody_ge_volume_rpow`. -/
theorem starDilation_linftyPolarBody_eq_volume_rpow_of_dilate [Nontrivial E]
    {K : Set E} (hK : Convex.IsBoundedStarBody K)
    {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (TauCeti.W1p.value u : E → ℝ) 1 volume) (hu : u ≠ 0)
    (hdil : ∃ c > 0, ∀ ξ : sphere (0 : E) 1,
      linftyPolarGauge u ξ.1 = c * (Convex.erayGauge K ξ.1).toReal) :
    Convex.starDilation K (linftyPolarBody u) =
      (volume : Measure E).real K ^ (1 / (Module.finrank ℝ E : ℝ)) *
        (volume : Measure E).real (linftyPolarBody u) ^ (-1 / (Module.finrank ℝ E : ℝ)) := by
  have hL := isBoundedStarBody_linftyPolarBody hv1 hu
  obtain ⟨c, hc, hgauge⟩ := hdil
  rw [Convex.starDilation_def]
  refine (Convex.starDilationFactor_eq_volume_ratio_of_dilate hK hL ⟨c, hc, fun ξ ↦ ?_⟩).symm
  rw [toReal_erayGauge_linftyPolarBody u ξ.1, hgauge ξ]

/-- **Dilate equality sufficiency in `\eqref{eq:endpoint-L}`** (spherical supremum form):
if $\Pi^*_\infty u$ is a positive spherical dilate of $K$, then exact equality holds in
`sSup_sphere_linftyPolarGauge_ge_volume_rpow`. -/
theorem sSup_sphere_linftyPolarGauge_eq_volume_rpow_of_dilate [Nontrivial E]
    {K : Set E} (hK : Convex.IsBoundedStarBody K)
    {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (TauCeti.W1p.value u : E → ℝ) 1 volume) (hu : u ≠ 0)
    (hdil : ∃ c > 0, ∀ ξ : sphere (0 : E) 1,
      linftyPolarGauge u ξ.1 = c * (Convex.erayGauge K ξ.1).toReal) :
    sSup ((fun ξ : sphere (0 : E) 1 ↦
        linftyPolarGauge u ξ.1 / (Convex.erayGauge K ξ.1).toReal) '' Set.univ) =
      (volume : Measure E).real K ^ (1 / (Module.finrank ℝ E : ℝ)) *
        (volume : Measure E).real (linftyPolarBody u) ^ (-1 / (Module.finrank ℝ E : ℝ)) :=
  (starDilation_linftyPolarBody_eq_sSup_sphere K u).symm.trans
    (starDilation_linftyPolarBody_eq_volume_rpow_of_dilate hK hv1 hu hdil)

/-- **Subsequence rigidity for `\eqref{eq:endpoint-H}`** (proof of Corollary 5.7, lines
1807–1818): if equality holds in `\eqref{iso-p}` for every $p > 1$ at fixed $s \in (0, 1)$, then
$\Pi^{*,s}_\infty \widetilde{u}$ is a positive spherical dilate of $K$ (so equality holds in
`\eqref{eq:endpoint-H}`). -/
theorem exists_dilate_fracLinftyPolarBody_of_forall_eq_iso_p [Nontrivial E]
    {K : Set E} (hK : Convex.IsBoundedStarBody K) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (TauCeti.W1p.value u : E → ℝ) 1 volume)
    (hg1 : MemLp (TauCeti.W1p.gradient u : E → E) 1 volume) (hu : u ≠ 0)
    (heq : ∀ p : ℝ, 1 < p →
      Convex.starDualMixedVolume (-s * p) K
          (fracLpPolarBody s p (continuousRep u)) ^ (1 / p) =
        (volume : Measure E).real K ^ (1 / p + s / (Module.finrank ℝ E : ℝ)) *
          (volume : Measure E).real (fracLpPolarBody s p (continuousRep u)) ^
            (-s / (Module.finrank ℝ E : ℝ))) :
    ∃ c > 0, ∀ ξ : sphere (0 : E) 1,
      fracLinftyPolarGauge s (continuousRep u) ξ.1 =
        c * (Convex.erayGauge K ξ.1).toReal := by
  set f := continuousRep u
  have : CompactSpace (sphere (0 : E) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E) 1)
  have hne : (Set.univ : Set (sphere (0 : E) 1)).Nonempty :=
    @Set.univ_nonempty _ (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  obtain ⟨ξ₀, -⟩ := hne
  have hgK_pos : 0 < (Convex.erayGauge K ξ₀.1).toReal :=
    hK.toReal_erayGauge_pos (ne_zero_of_mem_sphere ξ₀.2)
  obtain ⟨c₀, hc₀, p₁, hp₁, hlo⟩ := exists_uniform_lower_bound_fracLpPolarGauge hv1 hg1 hu hs
  obtain ⟨M₀, hM₀, p₂, hp₂, hhi⟩ := exists_uniform_upper_bound_fracLpPolarGauge hv1 hg1 hs
  set P₀ : ℝ := max p₁ p₂ + 1
  have hP₀_gt1 : 1 < P₀ :=
    lt_of_lt_of_le (hp₁.trans_le (le_max_left p₁ p₂)) (by dsimp [P₀]; linarith)
  have hdil : ∀ p : ℝ, 1 < p →
      ∃ c > 0, ∀ ξ : sphere (0 : E) 1,
        fracLpPolarGauge s p f ξ.1 = c * (Convex.erayGauge K ξ.1).toReal := fun p hp ↦
    (starDualMixedVolume_neg_mul_fracLpPolarBody_rpow_eq_iff_dilate hK hs hp.le hv1 hg1 hu).1
      (heq p hp)
  choose c hc_pos hc_eq using hdil
  set m₀ : ℝ := c₀ / (Convex.erayGauge K ξ₀.1).toReal
  set m₁ : ℝ := M₀ / (Convex.erayGauge K ξ₀.1).toReal
  have hm₀_pos : 0 < m₀ := div_pos hc₀ hgK_pos
  have hm₀_le_m₁ : m₀ ≤ m₁ := by
    have h1 := hlo P₀ (le_trans (le_max_left _ _) (by dsimp [P₀]; linarith)) ξ₀
    have h2 := hhi P₀ (le_trans (le_max_right _ _) (by dsimp [P₀]; linarith)) ξ₀
    exact div_le_div_of_nonneg_right (h1.trans h2) hgK_pos.le
  set pseq : ℕ → ℝ := fun k ↦ P₀ + k
  have hpseq_gt1 : ∀ k : ℕ, 1 < pseq k := fun k ↦ hP₀_gt1.trans_le (by dsimp [pseq]; linarith)
  have hpseq_atTop : Tendsto pseq atTop atTop :=
    tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop
  set cseq : ℕ → ℝ := fun k ↦ c (pseq k) (hpseq_gt1 k)
  have hcseq_mem : ∀ k : ℕ, cseq k ∈ Set.Icc m₀ m₁ := fun k ↦ by
    have hk_p₁ : p₁ ≤ pseq k := (le_max_left p₁ p₂).trans (by dsimp [pseq, P₀]; linarith)
    have hk_p₂ : p₂ ≤ pseq k := (le_max_right p₁ p₂).trans (by dsimp [pseq, P₀]; linarith)
    have hlo_k := hlo (pseq k) hk_p₁ ξ₀
    have hhi_k := hhi (pseq k) hk_p₂ ξ₀
    rw [hc_eq (pseq k) (hpseq_gt1 k) ξ₀] at hlo_k hhi_k
    exact ⟨(div_le_iff₀ hgK_pos).2 hlo_k, (le_div_iff₀ hgK_pos).2 hhi_k⟩
  obtain ⟨c_bar, hc_bar_mem, φ, hφ_mono, hc_lim⟩ :=
    isCompact_Icc.tendsto_subseq hcseq_mem
  have hc_bar_pos : 0 < c_bar := hm₀_pos.trans_le hc_bar_mem.1
  refine ⟨c_bar, hc_bar_pos, fun ξ ↦ ?_⟩
  have h_lhs :
      Tendsto (fun k : ℕ ↦ fracLpPolarGauge s (pseq (φ k)) f ξ.1) atTop
        (𝓝 (fracLinftyPolarGauge s f ξ.1)) :=
    (tendsto_fracLpPolarGauge_sphere_atTop hv1 hg1 hs ξ).comp
      (hpseq_atTop.comp hφ_mono.tendsto_atTop)
  have h_rhs :
      Tendsto (fun k : ℕ ↦ cseq (φ k) * (Convex.erayGauge K ξ.1).toReal) atTop
        (𝓝 (c_bar * (Convex.erayGauge K ξ.1).toReal)) :=
    hc_lim.mul_const _
  have h_eq :
      (fun k : ℕ ↦ fracLpPolarGauge s (pseq (φ k)) f ξ.1) =
        fun k : ℕ ↦ cseq (φ k) * (Convex.erayGauge K ξ.1).toReal :=
    funext fun k ↦ hc_eq (pseq (φ k)) (hpseq_gt1 (φ k)) ξ
  rw [h_eq] at h_lhs
  exact tendsto_nhds_unique h_lhs h_rhs

/-- **Subsequence rigidity for `\eqref{eq:endpoint-L}`** (proof of Corollary 5.7, lines
1822–1831): if for every $s \in (0, 1)$, $\Pi^{*,s}_\infty \widetilde{u}$ is a positive
spherical dilate of $K$, then $\Pi^*_\infty u$ is a positive spherical dilate of $K$ (so equality
holds in `\eqref{eq:endpoint-L}`). -/
theorem exists_dilate_linftyPolarBody_of_forall_dilate [Nontrivial E]
    {K : Set E} (hK : Convex.IsBoundedStarBody K)
    {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (TauCeti.W1p.value u : E → ℝ) 1 volume) (hu : u ≠ 0)
    (hdil : ∀ s : ℝ, s ∈ Set.Ioo (0 : ℝ) 1 →
      ∃ c > 0, ∀ ξ : sphere (0 : E) 1,
        fracLinftyPolarGauge s (continuousRep u) ξ.1 =
          c * (Convex.erayGauge K ξ.1).toReal) :
    ∃ c > 0, ∀ ξ : sphere (0 : E) 1,
      linftyPolarGauge u ξ.1 = c * (Convex.erayGauge K ξ.1).toReal := by
  set f := continuousRep u
  have hne : (Set.univ : Set (sphere (0 : E) 1)).Nonempty :=
    @Set.univ_nonempty _ (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  obtain ⟨ξ₀, -⟩ := hne
  have hgK_pos : 0 < (Convex.erayGauge K ξ₀.1).toReal :=
    hK.toReal_erayGauge_pos (ne_zero_of_mem_sphere ξ₀.2)
  obtain ⟨c₀, hc₀, s₀, hs₀, hlo⟩ := exists_uniform_lower_bound_fracLinftyPolarGauge hv1 hu
  obtain ⟨M, _, _, hub⟩ := exists_holder_and_fracLinftyPolarGauge_bound u
  set s_min : ℝ := max s₀ (1 / 2)
  have hs_min_lt : s_min < 1 := max_lt hs₀.2 (by norm_num)
  have hs_min_pos : 0 < s_min := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  set δ : ℝ := 1 - s_min
  have hδ_pos : 0 < δ := sub_pos.2 hs_min_lt
  set sseq : ℕ → ℝ := fun k ↦ 1 - δ / ((k : ℝ) + 2)
  have hsseq_gt_smin : ∀ k : ℕ, s_min < sseq k := fun k ↦ by
    have hk2 : (1 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hdiv : δ / ((k : ℝ) + 2) < δ := div_lt_self hδ_pos hk2
    dsimp [sseq, δ]; linarith
  have hsseq_mem_Ioo : ∀ k : ℕ, sseq k ∈ Set.Ioo (0 : ℝ) 1 := fun k ↦ by
    have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    exact ⟨hs_min_pos.trans (hsseq_gt_smin k), by dsimp [sseq]; linarith [div_pos hδ_pos hk2]⟩
  have hsseq_nhdsLT : Tendsto sseq atTop (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun k ↦ (hsseq_mem_Ioo k).2⟩
    have h0 : Tendsto (fun k : ℕ ↦ δ / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [sub_zero] using tendsto_const_nhds.sub h0
  choose c hc_pos hc_eq using hdil
  set m₀ : ℝ := c₀ / (Convex.erayGauge K ξ₀.1).toReal
  set m₁ : ℝ := (1 + M ^ 2) / (Convex.erayGauge K ξ₀.1).toReal
  have hm₀_pos : 0 < m₀ := div_pos hc₀ hgK_pos
  set cseq : ℕ → ℝ := fun k ↦ c (sseq k) (hsseq_mem_Ioo k)
  have hcseq_mem : ∀ k : ℕ, cseq k ∈ Set.Icc m₀ m₁ := fun k ↦ by
    have hgt : s_min < sseq k := hsseq_gt_smin k
    have hlo_k := hlo (sseq k) ⟨(le_max_left s₀ (1 / 2)).trans_lt hgt,
      (hsseq_mem_Ioo k).2⟩ ξ₀
    have hhi_k := hub ξ₀ (sseq k) ⟨(le_max_right s₀ (1 / 2)).trans_lt hgt,
      (hsseq_mem_Ioo k).2⟩
    rw [hc_eq (sseq k) (hsseq_mem_Ioo k) ξ₀] at hlo_k hhi_k
    exact ⟨(div_le_iff₀ hgK_pos).2 hlo_k, (le_div_iff₀ hgK_pos).2 hhi_k⟩
  obtain ⟨c_bar, hc_bar_mem, φ, hφ_mono, hc_lim⟩ :=
    isCompact_Icc.tendsto_subseq hcseq_mem
  have hc_bar_pos : 0 < c_bar := hm₀_pos.trans_le hc_bar_mem.1
  refine ⟨c_bar, hc_bar_pos, fun ξ ↦ ?_⟩
  have h_lhs :
      Tendsto (fun k : ℕ ↦ fracLinftyPolarGauge (sseq (φ k)) f ξ.1) atTop
        (𝓝 (linftyPolarGauge u ξ.1)) :=
    (tendsto_fracLinftyPolarGauge_sphere_nhdsLT_one u ξ).comp
      (hsseq_nhdsLT.comp hφ_mono.tendsto_atTop)
  have h_rhs :
      Tendsto (fun k : ℕ ↦ cseq (φ k) * (Convex.erayGauge K ξ.1).toReal) atTop
        (𝓝 (c_bar * (Convex.erayGauge K ξ.1).toReal)) :=
    hc_lim.mul_const _
  have h_eq :
      (fun k : ℕ ↦ fracLinftyPolarGauge (sseq (φ k)) f ξ.1) =
        fun k : ℕ ↦ cseq (φ k) * (Convex.erayGauge K ξ.1).toReal :=
    funext fun k ↦ hc_eq (sseq (φ k)) (hsseq_mem_Ioo (φ k)) ξ
  rw [h_eq] at h_lhs
  exact tendsto_nhds_unique h_lhs h_rhs

end FinitePAndEndpointIsoperimetric

section RadialSymmetry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- If `continuousRep u` is invariant under orthogonal linear isometries (equivalently, radial),
then `fracLinftyPolarGauge s (continuousRep u)` is invariant under every orthogonal equivalence
`T : E ≃ₗᵢ[ℝ] E`. -/
theorem fracLinftyPolarGauge_linearIsometryEquiv_of_isRadial
    (u : TauCeti.W1p (volume : Measure E) ⊤ ∞)
    (hrad : Function.IsRadial (continuousRep u))
    (s : ℝ) (T : E ≃ₗᵢ[ℝ] E) (ξ : E) :
    fracLinftyPolarGauge s (continuousRep u) (T ξ) =
      fracLinftyPolarGauge s (continuousRep u) ξ := by
  set f := continuousRep u
  have hinv : ∀ z : E, f (T z) = f z := fun z ↦ hrad (T.norm_map z)
  rw [fracLinftyPolarGauge_def, fracLinftyPolarGauge_def]
  congr 2
  ext y
  simp only [mem_image, mem_univ, true_and]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨x, t⟩, rfl⟩
    refine ⟨⟨T.symm x, t⟩, ?_⟩
    have h1 : T (T.symm x + t.1 • ξ) = x + t.1 • T ξ := by
      rw [map_add, map_smul, T.apply_symm_apply]
    have h2 : T (T.symm x) = x := T.apply_symm_apply x
    rw [← hinv (T.symm x + t.1 • ξ), h1, ← hinv (T.symm x), h2]
  · rintro ⟨⟨x, t⟩, rfl⟩
    refine ⟨⟨T x, t⟩, ?_⟩
    have h1 : T (x + t.1 • ξ) = T x + t.1 • T ξ := by rw [map_add, map_smul]
    rw [← h1, hinv (x + t.1 • ξ), hinv x]

/-- If `continuousRep u` is radially symmetric, then `linftyPolarGauge u` is invariant under
every orthogonal equivalence `T : E ≃ₗᵢ[ℝ] E`. -/
theorem linftyPolarGauge_linearIsometryEquiv_of_isRadial
    (u : TauCeti.W1p (volume : Measure E) ⊤ ∞)
    (hrad : Function.IsRadial (continuousRep u))
    (T : E ≃ₗᵢ[ℝ] E) (ξ : E) :
    linftyPolarGauge u (T ξ) = linftyPolarGauge u ξ := by
  set f := continuousRep u
  have hinv : f ∘ T = f := funext fun z ↦ hrad (T.norm_map z)
  have hgrad_ae : ∀ᵐ x ∂(volume : Measure E),
      ⟪TauCeti.W1p.gradient u (T x), T ξ⟫_ℝ = ⟪TauCeti.W1p.gradient u x, ξ⟫_ℝ := by
    have hmp := T.measurePreserving
    have hdiff_x := ae_differentiableAt_continuousRep u
    have hdiff_Tx := hmp.quasiMeasurePreserving.ae (ae_differentiableAt_continuousRep u)
    have hfd_x := fderiv_continuousRep_ae_eq u
    have hfd_Tx := hmp.quasiMeasurePreserving.ae (fderiv_continuousRep_ae_eq u)
    filter_upwards [hdiff_x, hdiff_Tx, hfd_x, hfd_Tx] with x hdx hdTx hfx hfTx
    have hcomp : HasFDerivAt (f ∘ T)
        ((fderiv ℝ f (T x)).comp T.toContinuousLinearEquiv.toContinuousLinearMap) x :=
      hdTx.hasFDerivAt.comp x T.toContinuousLinearEquiv.hasFDerivAt
    rw [hinv] at hcomp
    have hfeq := hcomp.fderiv.symm.trans hdx.hasFDerivAt.fderiv
    have happ := congrArg (fun L : E →L[ℝ] ℝ ↦ L ξ) hfeq
    dsimp only [ContinuousLinearMap.comp_apply] at happ
    change fderiv ℝ f (T x) (T ξ) = fderiv ℝ f x ξ at happ
    rwa [hfTx, hfx, innerSL_apply_apply, innerSL_apply_apply] at happ
  have hmem := memLp_top_inner_gradient u ξ
  have heLp_eq :
      eLpNorm (fun x : E ↦ ⟪TauCeti.W1p.gradient u (T x), T ξ⟫_ℝ) ⊤ volume =
        eLpNorm (fun x : E ↦ ⟪TauCeti.W1p.gradient u x, ξ⟫_ℝ) ⊤ volume :=
    eLpNorm_congr_ae hgrad_ae
  have heLp_comp :
      eLpNorm ((fun x : E ↦ ⟪TauCeti.W1p.gradient u x, T ξ⟫_ℝ) ∘ T) ⊤ volume =
        eLpNorm (fun x : E ↦ ⟪TauCeti.W1p.gradient u x, T ξ⟫_ℝ) ⊤ volume :=
    eLpNorm_comp_measurePreserving (memLp_top_inner_gradient u (T ξ)).aestronglyMeasurable
      T.measurePreserving
  rw [linftyPolarGauge_def, linftyPolarGauge_def, ← heLp_comp]
  exact congrArg ENNReal.toReal heLp_eq

/-- **Remark 5.8(2) (radial symmetry, fractional case)**: if `continuousRep u` is radially
symmetric, then `fracLinftyPolarGauge s (continuousRep u)` is constant on `sphere (0 : E) 1`,
proved via Householder reflection `(ℝ ∙ (ξ.1 - η.1))ᗮ.reflection`. -/
theorem fracLinftyPolarGauge_const_on_sphere_of_isRadial
    (u : TauCeti.W1p (volume : Measure E) ⊤ ∞)
    (hrad : Function.IsRadial (continuousRep u))
    (s : ℝ) (ξ η : sphere (0 : E) 1) :
    fracLinftyPolarGauge s (continuousRep u) ξ.1 =
      fracLinftyPolarGauge s (continuousRep u) η.1 := by
  have hnorm : ‖ξ.1‖ = ‖η.1‖ := by
    rw [mem_sphere_zero_iff_norm.1 ξ.2, mem_sphere_zero_iff_norm.1 η.2]
  set T : E ≃ₗᵢ[ℝ] E := (ℝ ∙ (ξ.1 - η.1))ᗮ.reflection
  have hTξ : T ξ.1 = η.1 := Submodule.reflection_sub hnorm
  rw [← hTξ]
  exact (fracLinftyPolarGauge_linearIsometryEquiv_of_isRadial u hrad s T ξ.1).symm

/-- **Remark 5.8(2) (radial symmetry, local $L^\infty$ case)**: if `continuousRep u` is radially
symmetric, then `linftyPolarGauge u` is constant on `sphere (0 : E) 1`, proved via Householder
reflection `(ℝ ∙ (ξ.1 - η.1))ᗮ.reflection`. -/
theorem linftyPolarGauge_const_on_sphere_of_isRadial
    (u : TauCeti.W1p (volume : Measure E) ⊤ ∞)
    (hrad : Function.IsRadial (continuousRep u))
    (ξ η : sphere (0 : E) 1) :
    linftyPolarGauge u ξ.1 = linftyPolarGauge u η.1 := by
  have hnorm : ‖ξ.1‖ = ‖η.1‖ := by
    rw [mem_sphere_zero_iff_norm.1 ξ.2, mem_sphere_zero_iff_norm.1 η.2]
  set T : E ≃ₗᵢ[ℝ] E := (ℝ ∙ (ξ.1 - η.1))ᗮ.reflection
  have hTξ : T ξ.1 = η.1 := Submodule.reflection_sub hnorm
  rw [← hTξ]
  exact (linftyPolarGauge_linearIsometryEquiv_of_isRadial u hrad T ξ.1).symm

/-- **Remark 5.8(2) (dilate of $B^n$, fractional case)**: for nonzero radially symmetric
$u \in W^{1,1}(E) \cap W^{1,\infty}(E)$ in a nontrivial space $E$ and $s \in (0, 1)$,
$\Pi^{*,s}_\infty \widetilde{u}$ is a positive spherical dilate of `Metric.closedBall (0 : E) 1`. -/
theorem fracLinftyPolarBody_isDilate_closedBall_of_isRadial [Nontrivial E]
    {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (TauCeti.W1p.value u : E → ℝ) 1 volume) (hu : u ≠ 0)
    (hrad : Function.IsRadial (continuousRep u))
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ c > 0, ∀ ξ : sphere (0 : E) 1,
      fracLinftyPolarGauge s (continuousRep u) ξ.1 =
        c * (Convex.erayGauge (Metric.closedBall (0 : E) 1) ξ.1).toReal := by
  obtain ⟨ξ₀, hξ₀⟩ := (NormedSpace.sphere_nonempty (E := E)).2 (zero_le_one : (0 : ℝ) ≤ 1)
  set η₀ : sphere (0 : E) 1 := ⟨ξ₀, hξ₀⟩
  refine ⟨fracLinftyPolarGauge s (continuousRep u) η₀.1,
    fracLinftyPolarGauge_pos_of_mem_sphere hv1 hu hs η₀, fun ξ ↦ ?_⟩
  rw [Convex.erayGauge_closedBall zero_lt_one ξ.1, mem_sphere_zero_iff_norm.1 ξ.2, div_one,
    ENNReal.toReal_ofReal zero_le_one, mul_one]
  exact fracLinftyPolarGauge_const_on_sphere_of_isRadial u hrad s ξ η₀

/-- **Remark 5.8(2) (dilate of $B^n$, local case)**: for nonzero radially symmetric
$u \in W^{1,1}(E) \cap W^{1,\infty}(E)$ in a nontrivial space $E$, $\Pi^*_\infty u$ is a
positive spherical dilate of `Metric.closedBall (0 : E) 1`. -/
theorem linftyPolarBody_isDilate_closedBall_of_isRadial [Nontrivial E]
    {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (TauCeti.W1p.value u : E → ℝ) 1 volume) (hu : u ≠ 0)
    (hrad : Function.IsRadial (continuousRep u)) :
    ∃ c > 0, ∀ ξ : sphere (0 : E) 1,
      linftyPolarGauge u ξ.1 =
        c * (Convex.erayGauge (Metric.closedBall (0 : E) 1) ξ.1).toReal := by
  obtain ⟨ξ₀, hξ₀⟩ := (NormedSpace.sphere_nonempty (E := E)).2 (zero_le_one : (0 : ℝ) ≤ 1)
  set η₀ : sphere (0 : E) 1 := ⟨ξ₀, hξ₀⟩
  refine ⟨linftyPolarGauge u η₀.1, linftyPolarGauge_pos_of_mem_sphere hv1 hu η₀, fun ξ ↦ ?_⟩
  rw [Convex.erayGauge_closedBall zero_lt_one ξ.1, mem_sphere_zero_iff_norm.1 ξ.2, div_one,
    ENNReal.toReal_ofReal zero_le_one, mul_one]
  exact linftyPolarGauge_const_on_sphere_of_isRadial u hrad ξ η₀

/-- **Remark 5.8(2) (Euclidean-ball equality in `\eqref{eq:endpoint-H}`)**: for nonzero radially
symmetric $u \in W^{1,1}(E) \cap W^{1,\infty}(E)$ in a nontrivial space $E$, equality holds in
`\eqref{eq:endpoint-H}` with $K = \overline{B}(0, 1)$. -/
theorem anisoHolderSeminorm_closedBall_eq_of_isRadial [Nontrivial E]
    {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (TauCeti.W1p.value u : E → ℝ) 1 volume) (hu : u ≠ 0)
    (hrad : Function.IsRadial (continuousRep u))
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    Convex.anisoHolderSeminorm s (Metric.closedBall (0 : E) 1) (continuousRep u) =
      (volume : Measure E).real (Metric.closedBall (0 : E) 1) ^
          (s / (Module.finrank ℝ E : ℝ)) *
        (volume : Measure E).real (fracLinftyPolarBody s (continuousRep u)) ^
          (-s / (Module.finrank ℝ E : ℝ)) :=
  anisoHolderSeminorm_eq_volume_rpow_of_dilate (Convex.isBoundedStarBody_closedBall zero_lt_one)
    hs hv1 hu (fracLinftyPolarBody_isDilate_closedBall_of_isRadial hv1 hu hrad hs)

/-- **Remark 5.8(2) (Euclidean-ball equality in `\eqref{eq:endpoint-L}`)**: for nonzero radially
symmetric $u \in W^{1,1}(E) \cap W^{1,\infty}(E)$ in a nontrivial space $E$, equality holds in
`\eqref{eq:endpoint-L}` with $K = \overline{B}(0, 1)$. -/
theorem sSup_sphere_linftyPolarGauge_closedBall_eq_of_isRadial [Nontrivial E]
    {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (TauCeti.W1p.value u : E → ℝ) 1 volume) (hu : u ≠ 0)
    (hrad : Function.IsRadial (continuousRep u)) :
    sSup ((fun ξ : sphere (0 : E) 1 ↦
        linftyPolarGauge u ξ.1 / (Convex.erayGauge (Metric.closedBall (0 : E) 1) ξ.1).toReal) ''
        Set.univ) =
      (volume : Measure E).real (Metric.closedBall (0 : E) 1) ^
          (1 / (Module.finrank ℝ E : ℝ)) *
        (volume : Measure E).real (linftyPolarBody u) ^
          (-1 / (Module.finrank ℝ E : ℝ)) :=
  sSup_sphere_linftyPolarGauge_eq_volume_rpow_of_dilate
    (Convex.isBoundedStarBody_closedBall zero_lt_one) hv1 hu
    (linftyPolarBody_isDilate_closedBall_of_isRadial hv1 hu hrad)

end RadialSymmetry

end Papers.arxiv_2601_05153
