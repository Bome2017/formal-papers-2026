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

public import Papers.arxiv_2601_05153.AsymmetricAsymptotics
public import PaperLib.Analysis.Sobolev.AnisotropicPolyaSzego.PolyaSzego

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Endpoint and Fractional $L^\infty$ Pólya–Szegő Inequalities

$L^\infty$ anisotropic Pólya–Szegő inequalities (`\label{prop.PS-sup}`, `\eqref{PS-Holder}`),
finite-$p$ dual mixed volume Pólya–Szegő inequalities (`\eqref{PS-frac}`), aligned affine
$\mathrm{SL}(E)$ and centered-ellipsoid equality cases, and a 2D unaligned centered-ellipse
counterexample (`arXiv:2601.05153v1`) under standard Lean axioms.

## Source correspondence

* `arXiv:2601.05153v1`, `\label{sec:asymmetric}` (`\label{prop.PS-sup}`, `\eqref{PS-Holder}`,
  `\eqref{PS-frac}`), using $K^\star = \mathrm{symmetrizedBall}(K)$ from the middle integral of
  `\eqref{PS-frac}` rather than the misprinted $K$ on its final line.
* Equality in Corollary 5.5 (p. 16) requires $K$ to be aligned with $\phi$
  ($\|z\|_K = \|\phi z\|_{K^\star}$); `exists_counterexample_cor_PS_sup_unaligned_fin2` constructs
  a 2D unaligned unit-area ellipse and radial tent with strict inequality in (i) and (ii).
-/

public section

noncomputable section

namespace Papers.arxiv_2601_05153

open Filter MeasureTheory Metric Set TopologicalSpace Topology
open TauCeti (W1p)
open AnisotropicSobolev
open Convex (IsBoundedStarBody anisoHolderNegSeminorm anisoHolderPosSeminorm anisoHolderSeminorm
  erayGauge starDilation starDilationFactor starDualMixedVolume)
open scoped ENNReal InnerProductSpace NNReal Pointwise

private lemma ev_Ioo01 : ∀ᶠ s in 𝓝[<] (1 : ℝ), s ∈ Ioo (0 : ℝ) 1 :=
  eventually_mem_set.2 (Ioo_mem_nhdsLT zero_lt_one)
private lemma le_of_tendsto_nhdsLT_one {f g : ℝ → ℝ} {a b : ℝ}
    (ha : Tendsto f (𝓝[<] 1) (𝓝 a)) (hb : Tendsto g (𝓝[<] 1) (𝓝 b))
    (hle : ∀ s ∈ Ioo (0 : ℝ) 1, f s ≤ g s) : a ≤ b :=
  have : (𝓝[<] (1 : ℝ)).NeBot := nhdsLT_one_neBot
  le_of_tendsto_of_tendsto ha hb (ev_Ioo01.mono hle)
private lemma sSup_sphere_eq_of_aniso_eq {f g h1 h2 : ℝ → ℝ} {s1 s2 d1 d2 : ℝ}
    (hs1 : s1 = d1) (hs2 : s2 = d2)
    (ht1 : Tendsto f (𝓝[<] 1) (𝓝 d1)) (ht2 : Tendsto g (𝓝[<] 1) (𝓝 d2))
    (hf1 : ∀ s ∈ Ioo (0 : ℝ) 1, f s = h1 s) (hf2 : ∀ s ∈ Ioo (0 : ℝ) 1, g s = h2 s)
    (heq : ∀ s ∈ Ioo (0 : ℝ) 1, h1 s = h2 s) : s1 = s2 :=
  have : (𝓝[<] (1 : ℝ)).NeBot := nhdsLT_one_neBot
  hs1.trans ((tendsto_nhds_unique ht1 (ht2.congr' (ev_Ioo01.mono fun s hs ↦
    (hf2 s hs).trans ((heq s hs).symm.trans (hf1 s hs).symm)))).trans hs2.symm)
private lemma strict_sSup_sphere_of_aniso {f g h1 h2 : ℝ → ℝ} {s1 s2 d1 d2 : ℝ}
    (hs1 : s1 = d1) (hs2 : s2 = d2)
    (ht1 : Tendsto f (𝓝[<] 1) (𝓝 d1)) (ht2 : Tendsto g (𝓝[<] 1) (𝓝 d2))
    (hf1 : ∀ s ∈ Ioo (0 : ℝ) 1, f s = h1 s) (hf2 : ∀ s ∈ Ioo (0 : ℝ) 1, g s = h2 s)
    (hle : ∀ s ∈ Ioo (0 : ℝ) 1, h1 s ≤ 1) (hge : ∀ s ∈ Ioo (0 : ℝ) 1, (2 : ℝ) ^ s ≤ h2 s) :
    s1 < s2 := by
  have hd1 : d1 ≤ 1 :=
    le_of_tendsto_nhdsLT_one ht1 tendsto_const_nhds fun s hs ↦ (hf1 s hs).symm ▸ hle s hs
  have hlim : Tendsto (fun s : ℝ ↦ (2 : ℝ) ^ s) (𝓝[<] 1) (𝓝 2) := by
    have hc : ContinuousAt (fun s : ℝ ↦ (2 : ℝ) ^ s) 1 :=
      continuousAt_const.rpow continuousAt_id (Or.inl two_ne_zero)
    simpa only [Real.rpow_one] using hc.tendsto.mono_left nhdsWithin_le_nhds
  rw [hs1, hs2]
  exact hd1.trans_lt (one_lt_two.trans_le
    (le_of_tendsto_nhdsLT_one hlim ht2 fun s hs ↦ (hge s hs).trans_eq (hf2 s hs).symm))
private lemma dmv_le_of_lintegral {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] {s p : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hp : 1 < p)
    {I1 I2 : ℝ≥0∞} {V1 V2 : ℝ} (hV2 : 0 ≤ V2) (hle : I1 ≤ I2)
    (h1 : I1 = ENNReal.ofReal (((Module.finrank ℝ E : ℝ) / (p * (1 - s))) * V1))
    (h2 : I2 = ENNReal.ofReal (((Module.finrank ℝ E : ℝ) / (p * (1 - s))) * V2)) : V1 ≤ V2 := by
  have hc : 0 < (Module.finrank ℝ E : ℝ) / (p * (1 - s)) :=
    div_pos (Nat.cast_pos.2 Module.finrank_pos) (mul_pos (zero_lt_one.trans hp) (sub_pos.2 hs.2))
  rw [h1, h2, ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc.le hV2)] at hle
  exact le_of_mul_le_mul_left hle hc

section GeneralDimension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Schwarz symmetrization preserves `L¹(E)` regularity of both value and weak gradient on
`W^{1,∞}(E)`. -/
theorem schwarzSymmTop_mem_w11_inter_w1infty {u : W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume) :
    MemLp (W1p.value (schwarzSymmTop u) : E → ℝ) 1 volume ∧
      MemLp (W1p.gradient (schwarzSymmTop u) : E → E) 1 volume :=
  ⟨memLp_one_value_schwarzSymmTop u hv1, memLp_one_gradient_schwarzSymmTop u hv1⟩

/-- Finite-`p` fractional positive-part Pólya–Szegő inequality in dual mixed volume form. -/
theorem starDualMixedVolume_neg_mul_fracLpPolarPosBody_schwarzSymmTop_le [Nontrivial E]
    {K : Set E} (hK : IsBoundedStarBody K) {s p : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hp : 1 < p)
    {u : W1p (volume : Measure E) ⊤ ∞} (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume)
    (hg1 : MemLp (W1p.gradient u : E → E) 1 volume) (hnn : 0 ≤ᵐ[volume] (W1p.value u : E → ℝ)) :
    starDualMixedVolume (-(p * s)) (symmetrizedBall volume K)
        (fracLpPolarPosBody s p (continuousRep (schwarzSymmTop u))) ≤
      starDualMixedVolume (-(p * s)) K (fracLpPolarPosBody s p (continuousRep u)) := by
  have ⟨hv', hg'⟩ := schwarzSymmTop_mem_w11_inter_w1infty hv1
  have h1 := lintegral_anisoGagliardoPos_eq_starDualMixedVolume hK.symmetrizedBall hs hp.le hv' hg'
  have hle := lintegral_anisoGagliardoPos_schwarzFun_le hp hs hK u hv1 hnn
  rw [← continuousRep_schwarzSymmTop u] at hle
  exact dmv_le_of_lintegral hs hp (Convex.starDualMixedVolume_nonneg _ _ _) hle h1
    (lintegral_anisoGagliardoPos_eq_starDualMixedVolume hK hs hp.le hv1 hg1)
/-- Finite-`p` fractional negative-part Pólya–Szegő inequality in dual mixed volume form. -/
theorem starDualMixedVolume_neg_mul_fracLpPolarNegBody_schwarzSymmTop_le [Nontrivial E]
    {K : Set E} (hK : IsBoundedStarBody K) {s p : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hp : 1 < p)
    {u : W1p (volume : Measure E) ⊤ ∞} (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume)
    (hg1 : MemLp (W1p.gradient u : E → E) 1 volume) (hnn : 0 ≤ᵐ[volume] (W1p.value u : E → ℝ)) :
    starDualMixedVolume (-(p * s)) (symmetrizedBall volume K)
        (fracLpPolarNegBody s p (continuousRep (schwarzSymmTop u))) ≤
      starDualMixedVolume (-(p * s)) K (fracLpPolarNegBody s p (continuousRep u)) := by
  have ⟨hv', hg'⟩ := schwarzSymmTop_mem_w11_inter_w1infty hv1
  have h1 := lintegral_anisoGagliardoNeg_eq_starDualMixedVolume hK.symmetrizedBall hs hp.le hv' hg'
  have hle := lintegral_anisoGagliardoNeg_schwarzFun_le hp hs hK u hv1 hnn
  rw [← continuousRep_schwarzSymmTop u] at hle
  exact dmv_le_of_lintegral hs hp (Convex.starDualMixedVolume_nonneg _ _ _) hle h1
    (lintegral_anisoGagliardoNeg_eq_starDualMixedVolume hK hs hp.le hv1 hg1)
/-- Finite-`p` fractional symmetric Pólya–Szegő inequality in dual mixed volume form. -/
theorem starDualMixedVolume_neg_mul_fracLpPolarBody_schwarzSymmTop_le [Nontrivial E]
    {K : Set E} (hK : IsBoundedStarBody K) {s p : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hp : 1 < p)
    {u : W1p (volume : Measure E) ⊤ ∞} (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume)
    (hg1 : MemLp (W1p.gradient u : E → E) 1 volume) (hnn : 0 ≤ᵐ[volume] (W1p.value u : E → ℝ)) :
    starDualMixedVolume (-(p * s)) (symmetrizedBall volume K)
        (fracLpPolarBody s p (continuousRep (schwarzSymmTop u))) ≤
      starDualMixedVolume (-(p * s)) K (fracLpPolarBody s p (continuousRep u)) := by
  have ⟨hv', hg'⟩ := schwarzSymmTop_mem_w11_inter_w1infty hv1
  have h1 := lintegral_anisoGagliardo_eq_starDualMixedVolume hK.symmetrizedBall hs hp.le hv' hg'
  have hle := lintegral_anisoGagliardo_schwarzFun_le hp hs hK u hv1 hnn
  rw [← continuousRep_schwarzSymmTop u] at hle
  exact dmv_le_of_lintegral hs hp (Convex.starDualMixedVolume_nonneg _ _ _) hle h1
    (lintegral_anisoGagliardo_eq_starDualMixedVolume hK hs hp.le hv1 hg1)

/-- Positive one-sided anisotropic `s`-Hölder Pólya–Szegő inequality for `W^{1,1} ∩ W^{1,∞}`. -/
theorem anisoHolderPosSeminorm_schwarzSymmTop_le {K : Set E} (hK : IsBoundedStarBody K)
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) {u : W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume) (hnn : 0 ≤ᵐ[volume] (W1p.value u : E → ℝ)) :
    anisoHolderPosSeminorm s (symmetrizedBall volume K)
        (continuousRep (schwarzSymmTop u)) ≤
      anisoHolderPosSeminorm s K (continuousRep u) := by
  rw [continuousRep_schwarzSymmTop]
  exact anisoHolderPosSeminorm_schwarzFun_le hs hK u hv1 hnn
/-- Negative one-sided anisotropic `s`-Hölder Pólya–Szegő inequality for `W^{1,1} ∩ W^{1,∞}`. -/
theorem anisoHolderNegSeminorm_schwarzSymmTop_le {K : Set E} (hK : IsBoundedStarBody K)
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) {u : W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume) (hnn : 0 ≤ᵐ[volume] (W1p.value u : E → ℝ)) :
    anisoHolderNegSeminorm s (symmetrizedBall volume K)
        (continuousRep (schwarzSymmTop u)) ≤
      anisoHolderNegSeminorm s K (continuousRep u) := by
  rw [continuousRep_schwarzSymmTop]
  exact anisoHolderNegSeminorm_schwarzFun_le hs hK u hv1 hnn
/-- Symmetric anisotropic `s`-Hölder Pólya–Szegő inequality for `W^{1,1} ∩ W^{1,∞}`. -/
theorem anisoHolderSeminorm_schwarzSymmTop_le {K : Set E} (hK : IsBoundedStarBody K)
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) {u : W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume) (hnn : 0 ≤ᵐ[volume] (W1p.value u : E → ℝ)) :
    anisoHolderSeminorm s (symmetrizedBall volume K)
        (continuousRep (schwarzSymmTop u)) ≤
      anisoHolderSeminorm s K (continuousRep u) := by
  rw [continuousRep_schwarzSymmTop]
  exact anisoHolderSeminorm_schwarzFun_le hs hK u hv1 hnn
/-- Positive one-sided `s`-star dilation Pólya–Szegő inequality for `fracLinftyPolarPosBody`. -/
theorem starDilationFactor_fracLinftyPolarPosBody_schwarzSymmTop_le {K : Set E}
    (hK : IsBoundedStarBody K) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    {u : W1p (volume : Measure E) ⊤ ∞} (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume)
    (hnn : 0 ≤ᵐ[volume] (W1p.value u : E → ℝ)) :
    starDilationFactor s (symmetrizedBall volume K)
        (fracLinftyPolarPosBody s (continuousRep (schwarzSymmTop u))) ≤
      starDilationFactor s K (fracLinftyPolarPosBody s (continuousRep u)) := by
  rw [starDilationFactor_fracLinftyPolarPosBody_eq_anisoHolderPosSeminorm hs hK.symmetrizedBall,
    starDilationFactor_fracLinftyPolarPosBody_eq_anisoHolderPosSeminorm hs hK]
  exact anisoHolderPosSeminorm_schwarzSymmTop_le hK hs hv1 hnn
/-- Negative one-sided `s`-star dilation Pólya–Szegő inequality for `fracLinftyPolarNegBody`. -/
theorem starDilationFactor_fracLinftyPolarNegBody_schwarzSymmTop_le {K : Set E}
    (hK : IsBoundedStarBody K) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    {u : W1p (volume : Measure E) ⊤ ∞} (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume)
    (hnn : 0 ≤ᵐ[volume] (W1p.value u : E → ℝ)) :
    starDilationFactor s (symmetrizedBall volume K)
        (fracLinftyPolarNegBody s (continuousRep (schwarzSymmTop u))) ≤
      starDilationFactor s K (fracLinftyPolarNegBody s (continuousRep u)) := by
  rw [starDilationFactor_fracLinftyPolarNegBody_eq_anisoHolderNegSeminorm hs hK.symmetrizedBall,
    starDilationFactor_fracLinftyPolarNegBody_eq_anisoHolderNegSeminorm hs hK]
  exact anisoHolderNegSeminorm_schwarzSymmTop_le hK hs hv1 hnn
/-- Symmetric `s`-star dilation Pólya–Szegő inequality for `fracLinftyPolarBody`. -/
theorem starDilationFactor_fracLinftyPolarBody_schwarzSymmTop_le {K : Set E}
    (hK : IsBoundedStarBody K) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    {u : W1p (volume : Measure E) ⊤ ∞} (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume)
    (hnn : 0 ≤ᵐ[volume] (W1p.value u : E → ℝ)) :
    starDilationFactor s (symmetrizedBall volume K)
        (fracLinftyPolarBody s (continuousRep (schwarzSymmTop u))) ≤
      starDilationFactor s K (fracLinftyPolarBody s (continuousRep u)) := by
  rw [starDilationFactor_fracLinftyPolarBody_eq_anisoHolderSeminorm hs hK.symmetrizedBall,
    starDilationFactor_fracLinftyPolarBody_eq_anisoHolderSeminorm hs hK]
  exact anisoHolderSeminorm_schwarzSymmTop_le hK hs hv1 hnn
/-- Endpoint positive one-sided `L^∞` gradient Pólya–Szegő inequality in star dilation form. -/
theorem starDilation_linftyPolarPosBody_schwarzSymmTop_le {K : Set E}
    (hK : IsBoundedStarBody K) {u : W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume) (hnn : 0 ≤ᵐ[volume] (W1p.value u : E → ℝ)) :
    starDilation (symmetrizedBall volume K) (linftyPolarPosBody (schwarzSymmTop u)) ≤
      starDilation K (linftyPolarPosBody u) :=
  le_of_tendsto_nhdsLT_one
    (tendsto_starDilationFactor_fracLinftyPolarPosBody_nhdsLT_one hK.symmetrizedBall _)
    (tendsto_starDilationFactor_fracLinftyPolarPosBody_nhdsLT_one hK u)
    fun _ hs ↦ starDilationFactor_fracLinftyPolarPosBody_schwarzSymmTop_le hK hs hv1 hnn
/-- Endpoint negative one-sided `L^∞` gradient Pólya–Szegő inequality in star dilation form. -/
theorem starDilation_linftyPolarNegBody_schwarzSymmTop_le {K : Set E}
    (hK : IsBoundedStarBody K) {u : W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume) (hnn : 0 ≤ᵐ[volume] (W1p.value u : E → ℝ)) :
    starDilation (symmetrizedBall volume K) (linftyPolarNegBody (schwarzSymmTop u)) ≤
      starDilation K (linftyPolarNegBody u) :=
  le_of_tendsto_nhdsLT_one
    (tendsto_starDilationFactor_fracLinftyPolarNegBody_nhdsLT_one hK.symmetrizedBall _)
    (tendsto_starDilationFactor_fracLinftyPolarNegBody_nhdsLT_one hK u)
    fun _ hs ↦ starDilationFactor_fracLinftyPolarNegBody_schwarzSymmTop_le hK hs hv1 hnn
/-- Endpoint symmetric `L^∞` gradient Pólya–Szegő inequality in star dilation form. -/
theorem starDilation_linftyPolarBody_schwarzSymmTop_le {K : Set E}
    (hK : IsBoundedStarBody K) {u : W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume) (hnn : 0 ≤ᵐ[volume] (W1p.value u : E → ℝ)) :
    starDilation (symmetrizedBall volume K) (linftyPolarBody (schwarzSymmTop u)) ≤
      starDilation K (linftyPolarBody u) :=
  le_of_tendsto_nhdsLT_one
    (tendsto_starDilationFactor_fracLinftyPolarBody_nhdsLT_one hK.symmetrizedBall _)
    (tendsto_starDilationFactor_fracLinftyPolarBody_nhdsLT_one hK u)
    fun _ hs ↦ starDilationFactor_fracLinftyPolarBody_schwarzSymmTop_le hK hs hv1 hnn
/-- Endpoint positive one-sided `L^∞` gradient Pólya–Szegő inequality in spherical supremum
form. -/
theorem sSup_sphere_linftyPolarPosGauge_schwarzSymmTop_le {K : Set E}
    (hK : IsBoundedStarBody K) {u : W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume) (hnn : 0 ≤ᵐ[volume] (W1p.value u : E → ℝ)) :
    sSup ((fun ξ : sphere (0 : E) 1 ↦ linftyPolarPosGauge (schwarzSymmTop u) ξ.1 /
        (erayGauge (symmetrizedBall volume K) ξ.1).toReal) '' univ) ≤
      sSup ((fun ξ : sphere (0 : E) 1 ↦
        linftyPolarPosGauge u ξ.1 / (erayGauge K ξ.1).toReal) '' univ) := by
  simpa only [← starDilation_linftyPolarPosBody_eq_sSup_sphere] using
    starDilation_linftyPolarPosBody_schwarzSymmTop_le hK hv1 hnn
/-- Endpoint negative one-sided `L^∞` gradient Pólya–Szegő inequality in spherical supremum
form. -/
theorem sSup_sphere_linftyPolarNegGauge_schwarzSymmTop_le {K : Set E}
    (hK : IsBoundedStarBody K) {u : W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume) (hnn : 0 ≤ᵐ[volume] (W1p.value u : E → ℝ)) :
    sSup ((fun ξ : sphere (0 : E) 1 ↦ linftyPolarNegGauge (schwarzSymmTop u) ξ.1 /
        (erayGauge (symmetrizedBall volume K) ξ.1).toReal) '' univ) ≤
      sSup ((fun ξ : sphere (0 : E) 1 ↦
        linftyPolarNegGauge u ξ.1 / (erayGauge K ξ.1).toReal) '' univ) := by
  simpa only [← starDilation_linftyPolarNegBody_eq_sSup_sphere] using
    starDilation_linftyPolarNegBody_schwarzSymmTop_le hK hv1 hnn
/-- Endpoint symmetric `L^∞` gradient Pólya–Szegő inequality in spherical supremum form. -/
theorem sSup_sphere_linftyPolarGauge_schwarzSymmTop_le {K : Set E}
    (hK : IsBoundedStarBody K) {u : W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume) (hnn : 0 ≤ᵐ[volume] (W1p.value u : E → ℝ)) :
    sSup ((fun ξ : sphere (0 : E) 1 ↦ linftyPolarGauge (schwarzSymmTop u) ξ.1 /
        (erayGauge (symmetrizedBall volume K) ξ.1).toReal) '' univ) ≤
      sSup ((fun ξ : sphere (0 : E) 1 ↦
        linftyPolarGauge u ξ.1 / (erayGauge K ξ.1).toReal) '' univ) := by
  simpa only [← starDilation_linftyPolarBody_eq_sSup_sphere] using
    starDilation_linftyPolarBody_schwarzSymmTop_le hK hv1 hnn

/-- Aligned affine `SL(E)` equality for `anisoHolderPosSeminorm`. -/
theorem anisoHolderPosSeminorm_schwarzSymmTop_compAffineSL_eq (φ : E ≃ₗ[ℝ] E)
    (hdet : |LinearMap.det φ.toLinearMap| = 1) (b : E) (s : ℝ) {K : Set E}
    (halign : ∀ z : E, (erayGauge K z).toReal =
      (erayGauge (symmetrizedBall volume K) (φ z)).toReal)
    (u : W1p (volume : Measure E) ⊤ ∞) :
    anisoHolderPosSeminorm s (symmetrizedBall volume K)
        (continuousRep
          (schwarzSymmTop (compAffineSL φ hdet b (schwarzSymmTop u)))) =
      anisoHolderPosSeminorm s K
        (continuousRep (compAffineSL φ hdet b (schwarzSymmTop u))) := by
  rw [continuousRep_schwarzSymmTop]
  exact (anisoHolderPosSeminorm_compAffineSL_schwarzSymmTop_eq φ hdet b s halign u).symm
/-- Aligned affine `SL(E)` equality for `anisoHolderNegSeminorm`. -/
theorem anisoHolderNegSeminorm_schwarzSymmTop_compAffineSL_eq (φ : E ≃ₗ[ℝ] E)
    (hdet : |LinearMap.det φ.toLinearMap| = 1) (b : E) (s : ℝ) {K : Set E}
    (halign : ∀ z : E, (erayGauge K z).toReal =
      (erayGauge (symmetrizedBall volume K) (φ z)).toReal)
    (u : W1p (volume : Measure E) ⊤ ∞) :
    anisoHolderNegSeminorm s (symmetrizedBall volume K)
        (continuousRep
          (schwarzSymmTop (compAffineSL φ hdet b (schwarzSymmTop u)))) =
      anisoHolderNegSeminorm s K
        (continuousRep (compAffineSL φ hdet b (schwarzSymmTop u))) := by
  rw [continuousRep_schwarzSymmTop]
  exact (anisoHolderNegSeminorm_compAffineSL_schwarzSymmTop_eq φ hdet b s halign u).symm
/-- Aligned affine `SL(E)` equality for `anisoHolderSeminorm`. -/
theorem anisoHolderSeminorm_schwarzSymmTop_compAffineSL_eq (φ : E ≃ₗ[ℝ] E)
    (hdet : |LinearMap.det φ.toLinearMap| = 1) (b : E) (s : ℝ) {K : Set E}
    (halign : ∀ z : E, (erayGauge K z).toReal =
      (erayGauge (symmetrizedBall volume K) (φ z)).toReal)
    (u : W1p (volume : Measure E) ⊤ ∞) :
    anisoHolderSeminorm s (symmetrizedBall volume K)
        (continuousRep
          (schwarzSymmTop (compAffineSL φ hdet b (schwarzSymmTop u)))) =
      anisoHolderSeminorm s K
        (continuousRep (compAffineSL φ hdet b (schwarzSymmTop u))) := by
  rw [continuousRep_schwarzSymmTop]
  exact (anisoHolderSeminorm_compAffineSL_schwarzSymmTop_eq φ hdet b s halign u).symm
/-- Aligned affine `SL(E)` equality for the positive one-sided endpoint `L^∞` gradient Pólya–Szegő
inequality. -/
theorem sSup_sphere_linftyPolarPosGauge_schwarzSymmTop_compAffineSL_eq (φ : E ≃ₗ[ℝ] E)
    (hdet : |LinearMap.det φ.toLinearMap| = 1) (b : E) {K : Set E} (hK : IsBoundedStarBody K)
    (halign : ∀ z : E, (erayGauge K z).toReal =
      (erayGauge (symmetrizedBall volume K) (φ z)).toReal)
    (u : W1p (volume : Measure E) ⊤ ∞) :
    sSup ((fun ξ : sphere (0 : E) 1 ↦ linftyPolarPosGauge
        (schwarzSymmTop (compAffineSL φ hdet b (schwarzSymmTop u))) ξ.1 /
        (erayGauge (symmetrizedBall volume K) ξ.1).toReal) '' univ) =
      sSup ((fun ξ : sphere (0 : E) 1 ↦
        linftyPolarPosGauge (compAffineSL φ hdet b (schwarzSymmTop u)) ξ.1 /
          (erayGauge K ξ.1).toReal) '' univ) :=
  sSup_sphere_eq_of_aniso_eq (starDilation_linftyPolarPosBody_eq_sSup_sphere _ _).symm
    (starDilation_linftyPolarPosBody_eq_sSup_sphere _ _).symm
    (tendsto_starDilationFactor_fracLinftyPolarPosBody_nhdsLT_one hK.symmetrizedBall _)
    (tendsto_starDilationFactor_fracLinftyPolarPosBody_nhdsLT_one hK _)
    (fun _ hs ↦ starDilationFactor_fracLinftyPolarPosBody_eq_anisoHolderPosSeminorm hs
      hK.symmetrizedBall _)
    (fun _ hs ↦ starDilationFactor_fracLinftyPolarPosBody_eq_anisoHolderPosSeminorm hs hK _)
    fun s _ ↦ anisoHolderPosSeminorm_schwarzSymmTop_compAffineSL_eq φ hdet b s halign u
/-- Aligned affine `SL(E)` equality for the negative one-sided endpoint `L^∞` gradient Pólya–Szegő
inequality. -/
theorem sSup_sphere_linftyPolarNegGauge_schwarzSymmTop_compAffineSL_eq (φ : E ≃ₗ[ℝ] E)
    (hdet : |LinearMap.det φ.toLinearMap| = 1) (b : E) {K : Set E} (hK : IsBoundedStarBody K)
    (halign : ∀ z : E, (erayGauge K z).toReal =
      (erayGauge (symmetrizedBall volume K) (φ z)).toReal)
    (u : W1p (volume : Measure E) ⊤ ∞) :
    sSup ((fun ξ : sphere (0 : E) 1 ↦ linftyPolarNegGauge
        (schwarzSymmTop (compAffineSL φ hdet b (schwarzSymmTop u))) ξ.1 /
        (erayGauge (symmetrizedBall volume K) ξ.1).toReal) '' univ) =
      sSup ((fun ξ : sphere (0 : E) 1 ↦
        linftyPolarNegGauge (compAffineSL φ hdet b (schwarzSymmTop u)) ξ.1 /
          (erayGauge K ξ.1).toReal) '' univ) :=
  sSup_sphere_eq_of_aniso_eq (starDilation_linftyPolarNegBody_eq_sSup_sphere _ _).symm
    (starDilation_linftyPolarNegBody_eq_sSup_sphere _ _).symm
    (tendsto_starDilationFactor_fracLinftyPolarNegBody_nhdsLT_one hK.symmetrizedBall _)
    (tendsto_starDilationFactor_fracLinftyPolarNegBody_nhdsLT_one hK _)
    (fun _ hs ↦ starDilationFactor_fracLinftyPolarNegBody_eq_anisoHolderNegSeminorm hs
      hK.symmetrizedBall _)
    (fun _ hs ↦ starDilationFactor_fracLinftyPolarNegBody_eq_anisoHolderNegSeminorm hs hK _)
    fun s _ ↦ anisoHolderNegSeminorm_schwarzSymmTop_compAffineSL_eq φ hdet b s halign u
/-- Aligned affine `SL(E)` equality for the symmetric endpoint `L^∞` gradient Pólya–Szegő
inequality. -/
theorem sSup_sphere_linftyPolarGauge_schwarzSymmTop_compAffineSL_eq (φ : E ≃ₗ[ℝ] E)
    (hdet : |LinearMap.det φ.toLinearMap| = 1) (b : E) {K : Set E} (hK : IsBoundedStarBody K)
    (halign : ∀ z : E, (erayGauge K z).toReal =
      (erayGauge (symmetrizedBall volume K) (φ z)).toReal)
    (u : W1p (volume : Measure E) ⊤ ∞) :
    sSup ((fun ξ : sphere (0 : E) 1 ↦ linftyPolarGauge
        (schwarzSymmTop (compAffineSL φ hdet b (schwarzSymmTop u))) ξ.1 /
        (erayGauge (symmetrizedBall volume K) ξ.1).toReal) '' univ) =
      sSup ((fun ξ : sphere (0 : E) 1 ↦
        linftyPolarGauge (compAffineSL φ hdet b (schwarzSymmTop u)) ξ.1 /
          (erayGauge K ξ.1).toReal) '' univ) :=
  sSup_sphere_eq_of_aniso_eq (starDilation_linftyPolarBody_eq_sSup_sphere _ _).symm
    (starDilation_linftyPolarBody_eq_sSup_sphere _ _).symm
    (tendsto_starDilationFactor_fracLinftyPolarBody_nhdsLT_one hK.symmetrizedBall _)
    (tendsto_starDilationFactor_fracLinftyPolarBody_nhdsLT_one hK _)
    (fun _ hs ↦ starDilationFactor_fracLinftyPolarBody_eq_anisoHolderSeminorm hs
      hK.symmetrizedBall _)
    (fun _ hs ↦ starDilationFactor_fracLinftyPolarBody_eq_anisoHolderSeminorm hs hK _)
    fun s _ ↦ anisoHolderSeminorm_schwarzSymmTop_compAffineSL_eq φ hdet b s halign u
/-- Centered ellipsoid instantiation of the fractional anisotropic `s`-Hölder equality cases when
`K = φ.symm '' closedBall 0 R` (`0 < R`) is aligned with `φ`. -/
theorem anisoHolder_ellipsoid_compAffineSL_eq (φ : E ≃ₗ[ℝ] E)
    (hdet : |LinearMap.det φ.toLinearMap| = 1) (b : E) {R : ℝ} (hR : 0 < R) (s : ℝ)
    (u : W1p (volume : Measure E) ⊤ ∞) :
    let K : Set E := φ.symm '' closedBall (0 : E) R
    let w := compAffineSL φ hdet b (schwarzSymmTop u)
    anisoHolderPosSeminorm s (symmetrizedBall volume K) (continuousRep (schwarzSymmTop w)) =
        anisoHolderPosSeminorm s K (continuousRep w) ∧
      anisoHolderNegSeminorm s (symmetrizedBall volume K)
          (continuousRep (schwarzSymmTop w)) =
        anisoHolderNegSeminorm s K (continuousRep w) ∧
      anisoHolderSeminorm s (symmetrizedBall volume K)
          (continuousRep (schwarzSymmTop w)) =
        anisoHolderSeminorm s K (continuousRep w) :=
  let halign := (Convex.isBoundedStarBody_symm_image_closedBall_aligned φ hdet hR).2.2
  ⟨anisoHolderPosSeminorm_schwarzSymmTop_compAffineSL_eq φ hdet b s halign u,
    anisoHolderNegSeminorm_schwarzSymmTop_compAffineSL_eq φ hdet b s halign u,
    anisoHolderSeminorm_schwarzSymmTop_compAffineSL_eq φ hdet b s halign u⟩
/-- Centered ellipsoid instantiation of the endpoint `s = 1` gradient `L^∞` equality cases when
`K = φ.symm '' closedBall 0 R` (`0 < R`) is aligned with `φ`. -/
theorem sSup_sphere_linftyPolar_ellipsoid_compAffineSL_eq (φ : E ≃ₗ[ℝ] E)
    (hdet : |LinearMap.det φ.toLinearMap| = 1) (b : E) {R : ℝ} (hR : 0 < R)
    (u : W1p (volume : Measure E) ⊤ ∞) :
    let K : Set E := φ.symm '' closedBall (0 : E) R
    let w := compAffineSL φ hdet b (schwarzSymmTop u)
    sSup ((fun ξ : sphere (0 : E) 1 ↦ linftyPolarPosGauge (schwarzSymmTop w) ξ.1 /
        (erayGauge (symmetrizedBall volume K) ξ.1).toReal) '' univ) =
      sSup ((fun ξ : sphere (0 : E) 1 ↦
        linftyPolarPosGauge w ξ.1 / (erayGauge K ξ.1).toReal) '' univ) ∧
    sSup ((fun ξ : sphere (0 : E) 1 ↦ linftyPolarNegGauge (schwarzSymmTop w) ξ.1 /
        (erayGauge (symmetrizedBall volume K) ξ.1).toReal) '' univ) =
      sSup ((fun ξ : sphere (0 : E) 1 ↦
        linftyPolarNegGauge w ξ.1 / (erayGauge K ξ.1).toReal) '' univ) ∧
    sSup ((fun ξ : sphere (0 : E) 1 ↦ linftyPolarGauge (schwarzSymmTop w) ξ.1 /
        (erayGauge (symmetrizedBall volume K) ξ.1).toReal) '' univ) =
      sSup ((fun ξ : sphere (0 : E) 1 ↦
        linftyPolarGauge w ξ.1 / (erayGauge K ξ.1).toReal) '' univ) :=
  let ⟨hK, _, halign⟩ := Convex.isBoundedStarBody_symm_image_closedBall_aligned φ hdet hR
  ⟨sSup_sphere_linftyPolarPosGauge_schwarzSymmTop_compAffineSL_eq φ hdet b hK halign u,
    sSup_sphere_linftyPolarNegGauge_schwarzSymmTop_compAffineSL_eq φ hdet b hK halign u,
    sSup_sphere_linftyPolarGauge_schwarzSymmTop_compAffineSL_eq φ hdet b hK halign u⟩

end GeneralDimension

section CounterexampleFin2

private def diagShearFin2 : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x 0 / 2, 2 * x 1]
  invFun y := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![2 * y 0, y 1 / 2]
  map_add' _ _ := by ext i; fin_cases i <;> simp <;> ring
  map_smul' _ _ := by ext i; fin_cases i <;> simp <;> ring
  left_inv _ := by ext i; fin_cases i <;> simp; ring
  right_inv _ := by ext i; fin_cases i <;> simp; ring
private lemma det_diagShearFin2 : LinearMap.det diagShearFin2.toLinearMap = 1 := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, b, diagShearFin2]
private lemma tent_le_ball_rpow {x y : EuclideanSpace ℝ (Fin 2)} {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    |max (1 - ‖x‖) 0 - max (1 - ‖y‖) 0| ≤ ‖x - y‖ ^ s := by
  have hlip1 : |max (1 - ‖x‖) 0 - max (1 - ‖y‖) 0| ≤ ‖x - y‖ := by
    have h1 := (LipschitzWith.id.max_const (0 : ℝ)).dist_le_mul (1 - ‖x‖) (1 - ‖y‖)
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq,
      show (1 - ‖x‖) - (1 - ‖y‖) = ‖y‖ - ‖x‖ by ring] at h1
    exact h1.trans ((abs_norm_sub_norm_le y x).trans_eq (norm_sub_rev y x))
  have hsup1 : |max (1 - ‖x‖) 0 - max (1 - ‖y‖) 0| ≤ 1 := abs_le.2 ⟨by
    linarith [le_max_right (1 - ‖x‖) 0, max_le (by linarith [norm_nonneg y] : 1 - ‖y‖ ≤ 1)
      zero_le_one], by
    linarith [le_max_right (1 - ‖y‖) 0, max_le (by linarith [norm_nonneg x] : 1 - ‖x‖ ≤ 1)
      zero_le_one]⟩
  rcases le_or_gt ‖x - y‖ 1 with hd1 | hd1
  · rcases eq_or_lt_of_le (norm_nonneg (x - y)) with hd0 | hd_pos
    · rw [← hd0] at hlip1 ⊢; simpa [Real.zero_rpow hs.1.ne'] using hlip1
    · exact hlip1.trans (by conv_lhs => rw [← Real.rpow_one ‖x - y‖]
                            exact Real.rpow_le_rpow_of_exponent_ge hd_pos hd1 hs.2.le)
  · exact hsup1.trans (Real.one_le_rpow hd1.le hs.1.le)

/-- Two-dimensional counterexample to the unaligned centered-ellipsoid equality claim in both
parts of the `L^∞` Pólya–Szegő theorem (`u(x) = max (1 - ‖x‖) 0` and
`K = {x | (x 0 / 2)^2 + (2 * x 1)^2 ≤ 1}`, giving `RHS ≤ 1 < 2 ≤ LHS` for `+`, `-`, symmetric). -/
theorem exists_counterexample_cor_PS_sup_unaligned_fin2 :
    ∃ (u : W1p (volume : Measure (EuclideanSpace ℝ (Fin 2))) ⊤ ∞)
      (K : Set (EuclideanSpace ℝ (Fin 2)))
      (ψ : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2)),
      continuousRep u = (fun x ↦ max (1 - ‖x‖) 0) ∧
      MemLp (W1p.value u : EuclideanSpace ℝ (Fin 2) → ℝ) 1 volume ∧
      MemLp (W1p.gradient u :
        EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) 1 volume ∧
      0 ≤ᵐ[volume] (W1p.value u : EuclideanSpace ℝ (Fin 2) → ℝ) ∧ u ≠ 0 ∧
      schwarzSymmTop u = u ∧
      u = compAffineSL (LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2)))
        (by simp) 0 (schwarzSymmTop u) ∧
      LinearMap.det ψ.toLinearMap = 1 ∧
      K = ψ.symm '' closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
      K = {x : EuclideanSpace ℝ (Fin 2) | (x 0 / 2) ^ 2 + (2 * x 1) ^ 2 ≤ 1} ∧
      IsBoundedStarBody K ∧
      volume K = volume (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      symmetrizedBall volume K = ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
      (∀ s ∈ Ioo (0 : ℝ) 1,
        anisoHolderPosSeminorm s (symmetrizedBall volume K)
            (continuousRep (schwarzSymmTop u)) <
          anisoHolderPosSeminorm s K (continuousRep u) ∧
        anisoHolderNegSeminorm s (symmetrizedBall volume K)
            (continuousRep (schwarzSymmTop u)) <
          anisoHolderNegSeminorm s K (continuousRep u) ∧
        anisoHolderSeminorm s (symmetrizedBall volume K)
            (continuousRep (schwarzSymmTop u)) <
          anisoHolderSeminorm s K (continuousRep u)) ∧
      sSup ((fun ξ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
          linftyPolarPosGauge (schwarzSymmTop u) ξ.1 /
            (erayGauge (symmetrizedBall volume K) ξ.1).toReal) '' univ) <
        sSup ((fun ξ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
          linftyPolarPosGauge u ξ.1 / (erayGauge K ξ.1).toReal) '' univ) ∧
      sSup ((fun ξ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
          linftyPolarNegGauge (schwarzSymmTop u) ξ.1 /
            (erayGauge (symmetrizedBall volume K) ξ.1).toReal) '' univ) <
        sSup ((fun ξ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
          linftyPolarNegGauge u ξ.1 / (erayGauge K ξ.1).toReal) '' univ) ∧
      sSup ((fun ξ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
          linftyPolarGauge (schwarzSymmTop u) ξ.1 /
            (erayGauge (symmetrizedBall volume K) ξ.1).toReal) '' univ) <
        sSup ((fun ξ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
          linftyPolarGauge u ξ.1 / (erayGauge K ξ.1).toReal) '' univ) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin 2)) :=
    Module.nontrivial_of_finrank_pos (by simp : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))
  obtain ⟨u, hrep, hv1, hg1, h0_one⟩ := exists_tent_w1p_top_memLp_one
  have hnn_ae : 0 ≤ᵐ[volume] (W1p.value u : EuclideanSpace ℝ (Fin 2) → ℝ) :=
    (continuousRep_ae_eq u).symm.mono fun x hx ↦ by
      change (0 : ℝ) ≤ (W1p.value u : EuclideanSpace ℝ (Fin 2) → ℝ) x
      rw [hx, hrep]; exact le_max_right _ _
  have hne : u ≠ 0 := fun h0 ↦ by
    have hv : continuousRep u 0 = 0 := by rw [h0, continuousRep_zero, Pi.zero_apply]
    linarith [hv, h0_one]
  let K : Set (EuclideanSpace ℝ (Fin 2)) :=
    diagShearFin2.symm '' closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
  have hdet_abs : |LinearMap.det diagShearFin2.toLinearMap| = 1 := by
    rw [det_diagShearFin2, abs_one]
  obtain ⟨hK_body, hK_vol, -⟩ :=
    Convex.isBoundedStarBody_symm_image_closedBall_aligned diagShearFin2 hdet_abs zero_lt_one
  have hK_ell : K = diagShearFin2.symm '' closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := rfl
  have hK_eq : K = {x : EuclideanSpace ℝ (Fin 2) | (x 0 / 2) ^ 2 + (2 * x 1) ^ 2 ≤ 1} := by
    ext x; simp only [K, mem_image, mem_closedBall_zero_iff, mem_ofPred_eq]
    have hns : ‖diagShearFin2 x‖ ^ 2 = (x 0 / 2) ^ 2 + (2 * x 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      change ‖x 0 / 2‖ ^ 2 + ‖2 * x 1‖ ^ 2 = _; simp only [Real.norm_eq_abs, sq_abs]
    refine ⟨fun ⟨y, hy, hyx⟩ ↦ ?_,
      fun hx ↦ ⟨diagShearFin2 x, by nlinarith [norm_nonneg (diagShearFin2 x)],
        diagShearFin2.symm_apply_apply x⟩⟩
    have hn : ‖diagShearFin2 x‖ ≤ 1 := by rwa [← hyx, diagShearFin2.apply_symm_apply]
    nlinarith [norm_nonneg (diagShearFin2 x)]
  have hsu : schwarzFun u = continuousRep u :=
    schwarzFun_eq_continuousRep_of_radial_antitone u
      (fun x ↦ by rw [hrep]; exact le_max_right _ _)
      fun x y hxy ↦ by rw [hrep]; exact max_le_max_right 0 (sub_le_sub_left hxy 1)
  have hsw : schwarzSymmTop u = u := W1p.ext_value <| Lp.ext <|
    ((value_schwarzSymmTop_ae u).trans
      ((EventuallyEq.of_eq hsu).trans (continuousRep_ae_eq u))).filter_mono
      (ae_mono Measure.restrict_le_self)
  have hcomp : u = compAffineSL (LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2)))
      (by simp) 0 (schwarzSymmTop u) := (W1p.ext_value <| Lp.ext <|
    ((value_compAffineSL_ae _ _ 0 (schwarzSymmTop u)).trans
      (by simp [hsw])).filter_mono (ae_mono Measure.restrict_le_self)).symm
  have hKstar : symmetrizedBall volume K = ball (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    symmetrizedBall_eq_ball_of_measure_ball_eq volume
      (by rw [hK_vol, Measure.addHaar_closedBall_eq_addHaar_ball volume 0 1])
  have hnegK : -K = K := by
    ext x; simpa only [Set.mem_neg, hK_eq, mem_ofPred_eq] using
      show ((-x) 0 / 2) ^ 2 + (2 * (-x) 1) ^ 2 ≤ 1 ↔ (x 0 / 2) ^ 2 + (2 * x 1) ^ 2 ≤ 1 by
        simp [neg_div]
  have hstar_le : ∀ s ∈ Ioo (0 : ℝ) 1, anisoHolderSeminorm s (symmetrizedBall volume K)
        (continuousRep (schwarzSymmTop u)) ≤ 1 := fun s hs ↦ by
    rw [hsw]
    refine (anisoHolderSeminorm_le_iff u hs hK_body.symmetrizedBall zero_le_one).2 fun x y ↦ ?_
    rw [one_mul, hKstar, Convex.erayGauge_ball zero_lt_one, div_one,
      ENNReal.toReal_ofReal (norm_nonneg _), hrep]; exact tent_le_ball_rpow hs
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hgauge_e₀ : (erayGauge K ((0 : EuclideanSpace ℝ (Fin 2)) - e₀)).toReal = 1 / 2 := by
    rw [hK_ell, Convex.erayGauge_image_linearEquiv, LinearEquiv.symm_symm,
      Convex.erayGauge_closedBall zero_lt_one, div_one, ENNReal.toReal_ofReal (norm_nonneg _),
      zero_sub, map_neg, norm_neg]
    have hsq : ‖diagShearFin2 e₀‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [diagShearFin2, e₀]
    nlinarith [norm_nonneg (diagShearFin2 e₀)]
  have hK_pos_ge : ∀ s ∈ Ioo (0 : ℝ) 1,
      (2 : ℝ) ^ s ≤ anisoHolderPosSeminorm s K (continuousRep u) := fun s hs ↦ by
    rw [Convex.anisoHolderPosSeminorm_def]
    refine le_csSup (bddAbove_anisoHolderPosSeminorm u hs hK_body)
      ⟨⟨(0, e₀), fun h ↦ by have := congrArg norm h; simp [he₀] at this⟩, trivial, ?_⟩
    simp only [hgauge_e₀, hrep, norm_zero, sub_zero, he₀, sub_self, max_eq_left zero_le_one,
      max_self, one_div, Real.inv_rpow zero_le_two, inv_inv]
  have h1_lt_2s : ∀ {s : ℝ}, s ∈ Ioo (0 : ℝ) 1 → (1 : ℝ) < (2 : ℝ) ^ s := fun {s} hs ↦ by
    simpa only [Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hs.1
  refine ⟨u, K, diagShearFin2, hrep, hv1, hg1, hnn_ae, hne, hsw, hcomp, det_diagShearFin2, hK_ell,
    hK_eq, hK_body, hK_vol, hKstar, fun s hs ↦ ?_, ?_, ?_, ?_⟩
  · have hpos_star_le : anisoHolderPosSeminorm s (symmetrizedBall volume K)
        (continuousRep (schwarzSymmTop u)) ≤ 1 :=
      ((le_max_left _ _).trans_eq (anisoHolderSeminorm_eq_max
        (schwarzSymmTop u) hs hK_body.symmetrizedBall).symm).trans (hstar_le s hs)
    have hneg_star_le : anisoHolderNegSeminorm s (symmetrizedBall volume K)
        (continuousRep (schwarzSymmTop u)) ≤ 1 :=
      ((le_max_right _ _).trans_eq (anisoHolderSeminorm_eq_max
        (schwarzSymmTop u) hs hK_body.symmetrizedBall).symm).trans (hstar_le s hs)
    have hpos_lt := hpos_star_le.trans_lt ((h1_lt_2s hs).trans_le (hK_pos_ge s hs))
    have hK_neg_ge : (2 : ℝ) ^ s ≤ anisoHolderNegSeminorm s K (continuousRep u) := by
      rw [Convex.anisoHolderNegSeminorm_eq_pos_neg_set (E := EuclideanSpace ℝ (Fin 2)), hnegK]
      exact hK_pos_ge s hs
    have hneg_lt := hneg_star_le.trans_lt ((h1_lt_2s hs).trans_le hK_neg_ge)
    have hK_pos_le : anisoHolderPosSeminorm s K (continuousRep u) ≤
        anisoHolderSeminorm s K (continuousRep u) :=
      (le_max_left _ _).trans_eq (anisoHolderSeminorm_eq_max u hs hK_body).symm
    have hsym_lt := (hstar_le s hs).trans_lt ((h1_lt_2s hs).trans_le
      ((hK_pos_ge s hs).trans hK_pos_le))
    exact ⟨hpos_lt, hneg_lt, hsym_lt⟩
  · exact strict_sSup_sphere_of_aniso (starDilation_linftyPolarPosBody_eq_sSup_sphere _ _).symm
      (starDilation_linftyPolarPosBody_eq_sSup_sphere _ _).symm
      (tendsto_starDilationFactor_fracLinftyPolarPosBody_nhdsLT_one hK_body.symmetrizedBall _)
      (tendsto_starDilationFactor_fracLinftyPolarPosBody_nhdsLT_one hK_body u)
      (fun _ hs ↦ starDilationFactor_fracLinftyPolarPosBody_eq_anisoHolderPosSeminorm hs
        hK_body.symmetrizedBall _)
      (fun _ hs ↦ starDilationFactor_fracLinftyPolarPosBody_eq_anisoHolderPosSeminorm hs hK_body u)
      (fun s hs ↦ ((le_max_left _ _).trans_eq (anisoHolderSeminorm_eq_max
        (schwarzSymmTop u) hs hK_body.symmetrizedBall).symm).trans (hstar_le s hs))
      hK_pos_ge
  · exact strict_sSup_sphere_of_aniso (starDilation_linftyPolarNegBody_eq_sSup_sphere _ _).symm
      (starDilation_linftyPolarNegBody_eq_sSup_sphere _ _).symm
      (tendsto_starDilationFactor_fracLinftyPolarNegBody_nhdsLT_one hK_body.symmetrizedBall _)
      (tendsto_starDilationFactor_fracLinftyPolarNegBody_nhdsLT_one hK_body u)
      (fun _ hs ↦ starDilationFactor_fracLinftyPolarNegBody_eq_anisoHolderNegSeminorm hs
        hK_body.symmetrizedBall _)
      (fun _ hs ↦ starDilationFactor_fracLinftyPolarNegBody_eq_anisoHolderNegSeminorm hs hK_body u)
      (fun s hs ↦ ((le_max_right _ _).trans_eq (anisoHolderSeminorm_eq_max
        (schwarzSymmTop u) hs hK_body.symmetrizedBall).symm).trans (hstar_le s hs))
      fun s hs ↦ by
        rw [Convex.anisoHolderNegSeminorm_eq_pos_neg_set (E := EuclideanSpace ℝ (Fin 2)), hnegK]
        exact hK_pos_ge s hs
  · exact strict_sSup_sphere_of_aniso (starDilation_linftyPolarBody_eq_sSup_sphere _ _).symm
      (starDilation_linftyPolarBody_eq_sSup_sphere _ _).symm
      (tendsto_starDilationFactor_fracLinftyPolarBody_nhdsLT_one hK_body.symmetrizedBall _)
      (tendsto_starDilationFactor_fracLinftyPolarBody_nhdsLT_one hK_body u)
      (fun _ hs ↦ starDilationFactor_fracLinftyPolarBody_eq_anisoHolderSeminorm hs
        hK_body.symmetrizedBall _)
      (fun _ hs ↦ starDilationFactor_fracLinftyPolarBody_eq_anisoHolderSeminorm hs hK_body u)
      hstar_le fun s hs ↦ by
        rw [anisoHolderSeminorm_eq_max u hs hK_body]
        exact (hK_pos_ge s hs).trans (le_max_left _ _)

end CounterexampleFin2

end Papers.arxiv_2601_05153
