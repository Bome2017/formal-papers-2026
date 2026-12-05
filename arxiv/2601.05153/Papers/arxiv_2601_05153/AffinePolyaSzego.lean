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
public import Papers.arxiv_2601_05153.EndpointIsoperimetric
public import PaperLib.Analysis.Sobolev.AnisotropicPolyaSzego.PolyaSzego

import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Affine Fractional and Endpoint $L^\infty$ Pólya–Szegő Inequalities and Asymmetric Endpoints

Finite-$p$ affine fractional Pólya–Szegő inequalities `\eqref{PS-vol}`, Corollary 5.6(i)–(ii),
`SL(E)` and translation equivariance and equality in Corollary 5.6, Remark 5.8(1) asymmetric
endpoint Lipschitz/Hölder isoperimetric inequalities and dilate equality sufficiency, and a 2D
joint non-vacuity witness (`arXiv:2601.05153v1`) under standard Lean axioms.

## Source correspondence

* `arXiv:2601.05153v1`, `\label{sec:asymmetric}` (Corollary 5.6, `\eqref{PS-vol}`,
  `SL(n)` + translation equality case, and Remark 5.8(1)).
* In `\eqref{PS-vol}` (p. 17, line 1723), the second inequality prints $|\Pi^{*,s}_p f|^{-s/n}$ on
  the right-hand side instead of $|\Pi^{*,s}_p f^\star|^{-s/n}$; `volume_fracLpPolarBody_rpow_ge`
  proves the intended symmetral inequality matching Corollary 5.6(i) and
  [Haddad–Ludwig 2024, Theorems 13–14].
-/

public section

noncomputable section

namespace Papers.arxiv_2601_05153

open Filter MeasureTheory Metric Set TopologicalSpace Topology
open TauCeti (W1p)
open AnisotropicSobolev
open Convex (IsBoundedStarBody anisoHolderNegSeminorm anisoHolderPosSeminorm erayGauge
  starDilation starDilationFactor starDualMixedVolume)
open scoped ENNReal InnerProductSpace NNReal Pointwise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

section AffinePolyaSzego

private lemma schwarzSymmTop_ne_zero {u : W1p (volume : Measure E) ⊤ ∞}
    (hnn : 0 ≤ᵐ[volume] (W1p.value u : E → ℝ)) (hu : u ≠ 0) : schwarzSymmTop u ≠ 0 :=
  mt (continuousRep_eq_zero_iff (schwarzSymmTop u)).2 <|
    continuousRep_schwarzSymmTop_ne_zero_of_ne_zero u hnn <|
      mt (continuousRep_eq_zero_iff u).1 hu

private lemma ps_vol_helper [Nontrivial E] {s p : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hp : 1 < p)
    {u : W1p (volume : Measure E) ⊤ ∞} (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume)
    (hg1 : MemLp (W1p.gradient u : E → E) 1 volume) (hnn : 0 ≤ᵐ[volume] (W1p.value u : E → ℝ))
    (hu : u ≠ 0) {B : (E → ℝ) → Set E} (Φ : ℝ → ℝ)
    (hB : ∀ {v : W1p (volume : Measure E) ⊤ ∞}, MemLp (W1p.value v : E → ℝ) 1 volume →
      MemLp (W1p.gradient v : E → E) 1 volume → v ≠ 0 → IsBoundedStarBody (B (continuousRep v)))
    (hG : ∀ {K : Set E} {v : W1p (volume : Measure E) ⊤ ∞}, IsBoundedStarBody K →
      MemLp (W1p.value v : E → ℝ) 1 volume → MemLp (W1p.gradient v : E → E) 1 volume →
      (∫⁻ x : E, ∫⁻ y : E, ENNReal.ofReal (Φ (continuousRep v x - continuousRep v y) ^ p /
        (erayGauge K (x - y)).toReal ^ ((Module.finrank ℝ E : ℝ) + p * s))) =
      ENNReal.ofReal (((Module.finrank ℝ E : ℝ) / (p * (1 - s))) *
        starDualMixedVolume (-(p * s)) K (B (continuousRep v))))
    (hle : ∀ {K : Set E}, IsBoundedStarBody K →
      (∫⁻ x : E, ∫⁻ y : E, ENNReal.ofReal (Φ (schwarzFun u x - schwarzFun u y) ^ p /
        (erayGauge (symmetrizedBall volume K) (x - y)).toReal ^
          ((Module.finrank ℝ E : ℝ) + p * s))) ≤
      ∫⁻ x : E, ∫⁻ y : E, ENNReal.ofReal (Φ (continuousRep u x - continuousRep u y) ^ p /
        (erayGauge K (x - y)).toReal ^ ((Module.finrank ℝ E : ℝ) + p * s))) :
    (volume : Measure E).real (B (continuousRep (schwarzSymmTop u))) ^
        (-s / (Module.finrank ℝ E : ℝ)) ≤
      (volume : Measure E).real (B (continuousRep u)) ^ (-s / (Module.finrank ℝ E : ℝ)) := by
  set K := B (continuousRep u); set L := B (continuousRep (schwarzSymmTop u))
  have hK := hB hv1 hg1 hu
  have hL := hB (memLp_one_value_schwarzSymmTop u hv1)
    (memLp_one_gradient_schwarzSymmTop u hv1) (schwarzSymmTop_ne_zero hnn hu)
  have h1 := hle hK
  rw [← continuousRep_schwarzSymmTop u,
    hG hK.symmetrizedBall (memLp_one_value_schwarzSymmTop u hv1)
      (memLp_one_gradient_schwarzSymmTop u hv1),
    hG hK hv1 hg1, Convex.starDualMixedVolume_self (-(p * s)) hK] at h1
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.2 Module.finrank_pos; have hp0 : 0 < p := zero_lt_one.trans hp
  have hc_pos : 0 < n / (p * (1 - s)) := div_pos hn_pos (mul_pos hp0 (sub_pos.2 hs.2))
  have hVK_pos : 0 < (volume : Measure E).real K :=
    ENNReal.toReal_pos hK.volume_pos.ne' hK.volume_lt_top.ne
  have hVL_pos : 0 < (volume : Measure E).real L :=
    ENNReal.toReal_pos hL.volume_pos.ne' hL.volume_lt_top.ne
  have hdmv := (Convex.starDualMixedVolume_ge_volume_rpow_of_neg
    (neg_lt_zero.2 (mul_pos hp0 hs.1)) hK.symmetrizedBall hL).trans <| le_of_mul_le_mul_left
    ((ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc_pos.le ENNReal.toReal_nonneg)).1 h1) hc_pos
  change (volume : Measure E).real (symmetrizedBall volume K) ^ ((n - -(p * s)) / n) *
      (volume : Measure E).real L ^ (-(p * s) / n) ≤ (volume : Measure E).real K at hdmv
  rw [show (volume : Measure E).real (symmetrizedBall volume K) = (volume : Measure E).real K by
      simp [Measure.real, measure_symmetrizedBall],
    sub_neg_eq_add, show (n + p * s) / n = 1 + p * s / n by field_simp [hn_pos.ne'],
    Real.rpow_add hVK_pos, Real.rpow_one, mul_assoc] at hdmv
  have h1' : (volume : Measure E).real K ^ (p * s / n) *
      (volume : Measure E).real L ^ (-(p * s) / n) ≤ 1 :=
    le_of_mul_le_mul_left (hdmv.trans_eq (mul_one _).symm) hVK_pos
  have hmul := mul_le_mul_of_nonneg_left h1' (Real.rpow_pos_of_pos hVK_pos (-(p * s) / n)).le
  rw [← mul_assoc, ← Real.rpow_add hVK_pos, show -(p * s) / n + p * s / n = 0 by ring,
    Real.rpow_zero, one_mul, mul_one] at hmul
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hVL_pos.le _) hmul (one_div_nonneg.2 hp0.le)
  rwa [← Real.rpow_mul hVL_pos.le, ← Real.rpow_mul hVK_pos.le,
    show -(p * s) / n * (1 / p) = -s / n by field_simp [hp0.ne', hn_pos.ne']] at hpow

/-- Finite-$p$ affine fractional Pólya–Szegő inequality (positive part, `\eqref{PS-vol}`). -/
theorem volume_fracLpPolarPosBody_rpow_ge [Nontrivial E] {s p : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (hp : 1 < p) {u : W1p (volume : Measure E) ⊤ ∞} (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume)
    (hg1 : MemLp (W1p.gradient u : E → E) 1 volume) (hnn : 0 ≤ᵐ[volume] (W1p.value u : E → ℝ))
    (hu : u ≠ 0) :
    (volume : Measure E).real (fracLpPolarPosBody s p (continuousRep (schwarzSymmTop u))) ^
        (-s / (Module.finrank ℝ E : ℝ)) ≤
      (volume : Measure E).real (fracLpPolarPosBody s p (continuousRep u)) ^
        (-s / (Module.finrank ℝ E : ℝ)) :=
  ps_vol_helper hs hp hv1 hg1 hnn hu (fun r ↦ max r 0) (fun h1 h2 h3 ↦
    isBoundedStarBody_fracLpPolarPosBody h1 h2 h3 hs hp.le) (fun hK h1 h2 ↦
    lintegral_anisoGagliardoPos_eq_starDualMixedVolume hK hs hp.le h1 h2) fun hK ↦
    lintegral_anisoGagliardoPos_schwarzFun_le hp hs hK u hv1 hnn
/-- Finite-$p$ affine fractional Pólya–Szegő inequality (negative part, `\eqref{PS-vol}`). -/
theorem volume_fracLpPolarNegBody_rpow_ge [Nontrivial E] {s p : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (hp : 1 < p) {u : W1p (volume : Measure E) ⊤ ∞} (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume)
    (hg1 : MemLp (W1p.gradient u : E → E) 1 volume) (hnn : 0 ≤ᵐ[volume] (W1p.value u : E → ℝ))
    (hu : u ≠ 0) :
    (volume : Measure E).real (fracLpPolarNegBody s p (continuousRep (schwarzSymmTop u))) ^
        (-s / (Module.finrank ℝ E : ℝ)) ≤
      (volume : Measure E).real (fracLpPolarNegBody s p (continuousRep u)) ^
        (-s / (Module.finrank ℝ E : ℝ)) :=
  ps_vol_helper hs hp hv1 hg1 hnn hu (fun r ↦ max (-r) 0) (fun h1 h2 h3 ↦
    isBoundedStarBody_fracLpPolarNegBody h1 h2 h3 hs hp.le) (fun hK h1 h2 ↦
    lintegral_anisoGagliardoNeg_eq_starDualMixedVolume hK hs hp.le h1 h2) fun hK ↦
    lintegral_anisoGagliardoNeg_schwarzFun_le hp hs hK u hv1 hnn
/-- Finite-$p$ affine fractional Pólya–Szegő inequality (symmetric, `\eqref{PS-vol}`). -/
theorem volume_fracLpPolarBody_rpow_ge [Nontrivial E] {s p : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (hp : 1 < p) {u : W1p (volume : Measure E) ⊤ ∞} (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume)
    (hg1 : MemLp (W1p.gradient u : E → E) 1 volume) (hnn : 0 ≤ᵐ[volume] (W1p.value u : E → ℝ))
    (hu : u ≠ 0) :
    (volume : Measure E).real (fracLpPolarBody s p (continuousRep (schwarzSymmTop u))) ^
        (-s / (Module.finrank ℝ E : ℝ)) ≤
      (volume : Measure E).real (fracLpPolarBody s p (continuousRep u)) ^
        (-s / (Module.finrank ℝ E : ℝ)) :=
  ps_vol_helper hs hp hv1 hg1 hnn hu abs (fun h1 h2 h3 ↦
    isBoundedStarBody_fracLpPolarBody h1 h2 h3 hs hp.le) (fun hK h1 h2 ↦
    lintegral_anisoGagliardo_eq_starDualMixedVolume hK hs hp.le h1 h2) fun hK ↦
    lintegral_anisoGagliardo_schwarzFun_le hp hs hK u hv1 hnn

private lemma cor56_limit_helper {ι : Type*} {l : Filter ι} [l.NeBot]
    {Fs Fu : ι → Set E} {Ls Lu : Set E} {e : ι → ℝ} {r : ℝ}
    (hLs : IsBoundedStarBody Ls) (hLu : IsBoundedStarBody Lu)
    (htend_s : Tendsto (fun i ↦ (volume : Measure E).real (Fs i)) l
      (𝓝 ((volume : Measure E).real Ls)))
    (htend_u : Tendsto (fun i ↦ (volume : Measure E).real (Fu i)) l
      (𝓝 ((volume : Measure E).real Lu)))
    (he : Tendsto e l (𝓝 r))
    (hle : ∀ᶠ i in l, (volume : Measure E).real (Fs i) ^ e i ≤
      (volume : Measure E).real (Fu i) ^ e i) :
    (volume : Measure E).real Ls ^ r ≤ (volume : Measure E).real Lu ^ r :=
  le_of_tendsto_of_tendsto
    (htend_s.rpow he (Or.inl (ENNReal.toReal_pos hLs.volume_pos.ne' hLs.volume_lt_top.ne).ne'))
    (htend_u.rpow he (Or.inl (ENNReal.toReal_pos hLu.volume_pos.ne' hLu.volume_lt_top.ne).ne'))
    hle

/-- **Corollary 5.6(i) (positive part)**: affine fractional $L^\infty$ Pólya–Szegő inequality. -/
theorem volume_fracLinftyPolarPosBody_rpow_ge [Nontrivial E] {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    {u : W1p (volume : Measure E) ⊤ ∞} (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume)
    (hg1 : MemLp (W1p.gradient u : E → E) 1 volume) (hnn : 0 ≤ᵐ[volume] (W1p.value u : E → ℝ))
    (hu : u ≠ 0) :
    (volume : Measure E).real (fracLinftyPolarPosBody s
        (continuousRep (schwarzSymmTop u))) ^ (-s / (Module.finrank ℝ E : ℝ)) ≤
      (volume : Measure E).real (fracLinftyPolarPosBody s (continuousRep u)) ^
        (-s / (Module.finrank ℝ E : ℝ)) :=
  have hsu := schwarzSymmTop_ne_zero hnn hu; have hv_s := memLp_one_value_schwarzSymmTop u hv1
  cor56_limit_helper (isBoundedStarBody_fracLinftyPolarPosBody hv_s hsu hs)
    (isBoundedStarBody_fracLinftyPolarPosBody hv1 hu hs)
    (tendsto_volume_fracLpPolarPosBody_atTop hv_s (memLp_one_gradient_schwarzSymmTop u hv1) hsu
      hs) (tendsto_volume_fracLpPolarPosBody_atTop hv1 hg1 hu hs) tendsto_const_nhds
    ((eventually_gt_atTop (1 : ℝ)).mono fun _ hp ↦
      volume_fracLpPolarPosBody_rpow_ge hs hp hv1 hg1 hnn hu)
/-- **Corollary 5.6(i) (negative part)**: affine fractional $L^\infty$ Pólya–Szegő inequality. -/
theorem volume_fracLinftyPolarNegBody_rpow_ge [Nontrivial E] {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    {u : W1p (volume : Measure E) ⊤ ∞} (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume)
    (hg1 : MemLp (W1p.gradient u : E → E) 1 volume) (hnn : 0 ≤ᵐ[volume] (W1p.value u : E → ℝ))
    (hu : u ≠ 0) :
    (volume : Measure E).real (fracLinftyPolarNegBody s
        (continuousRep (schwarzSymmTop u))) ^ (-s / (Module.finrank ℝ E : ℝ)) ≤
      (volume : Measure E).real (fracLinftyPolarNegBody s (continuousRep u)) ^
        (-s / (Module.finrank ℝ E : ℝ)) :=
  have hsu := schwarzSymmTop_ne_zero hnn hu; have hv_s := memLp_one_value_schwarzSymmTop u hv1
  cor56_limit_helper (isBoundedStarBody_fracLinftyPolarNegBody hv_s hsu hs)
    (isBoundedStarBody_fracLinftyPolarNegBody hv1 hu hs)
    (tendsto_volume_fracLpPolarNegBody_atTop hv_s (memLp_one_gradient_schwarzSymmTop u hv1) hsu
      hs) (tendsto_volume_fracLpPolarNegBody_atTop hv1 hg1 hu hs) tendsto_const_nhds
    ((eventually_gt_atTop (1 : ℝ)).mono fun _ hp ↦
      volume_fracLpPolarNegBody_rpow_ge hs hp hv1 hg1 hnn hu)
/-- **Corollary 5.6(i) (symmetric)**: affine fractional $L^\infty$ Pólya–Szegő inequality. -/
theorem volume_fracLinftyPolarBody_rpow_ge [Nontrivial E] {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    {u : W1p (volume : Measure E) ⊤ ∞} (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume)
    (hg1 : MemLp (W1p.gradient u : E → E) 1 volume) (hnn : 0 ≤ᵐ[volume] (W1p.value u : E → ℝ))
    (hu : u ≠ 0) :
    (volume : Measure E).real (fracLinftyPolarBody s (continuousRep (schwarzSymmTop u))) ^
        (-s / (Module.finrank ℝ E : ℝ)) ≤
      (volume : Measure E).real (fracLinftyPolarBody s (continuousRep u)) ^
        (-s / (Module.finrank ℝ E : ℝ)) :=
  have hsu := schwarzSymmTop_ne_zero hnn hu; have hv_s := memLp_one_value_schwarzSymmTop u hv1
  cor56_limit_helper (isBoundedStarBody_fracLinftyPolarBody hv_s hsu hs)
    (isBoundedStarBody_fracLinftyPolarBody hv1 hu hs)
    (tendsto_volume_fracLpPolarBody_atTop hv_s (memLp_one_gradient_schwarzSymmTop u hv1) hsu hs)
    (tendsto_volume_fracLpPolarBody_atTop hv1 hg1 hu hs) tendsto_const_nhds
    ((eventually_gt_atTop (1 : ℝ)).mono fun _ hp ↦
      volume_fracLpPolarBody_rpow_ge hs hp hv1 hg1 hnn hu)

/-- **Corollary 5.6(ii) (positive part)**: affine endpoint $L^\infty$ Pólya–Szegő inequality. -/
theorem volume_linftyPolarPosBody_rpow_ge [Nontrivial E] {u : W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume) (hg1 : MemLp (W1p.gradient u : E → E) 1 volume)
    (hnn : 0 ≤ᵐ[volume] (W1p.value u : E → ℝ)) (hu : u ≠ 0) :
    (volume : Measure E).real (linftyPolarPosBody (schwarzSymmTop u)) ^
        (-1 / (Module.finrank ℝ E : ℝ)) ≤
      (volume : Measure E).real (linftyPolarPosBody u) ^ (-1 / (Module.finrank ℝ E : ℝ)) :=
  have := nhdsLT_one_neBot; have hsu := schwarzSymmTop_ne_zero hnn hu
  have hv_s := memLp_one_value_schwarzSymmTop u hv1
  cor56_limit_helper (isBoundedStarBody_linftyPolarPosBody hv_s hsu)
    (isBoundedStarBody_linftyPolarPosBody hv1 hu)
    (tendsto_volume_fracLinftyPolarPosBody_nhdsLT_one hv_s hsu)
    (tendsto_volume_fracLinftyPolarPosBody_nhdsLT_one hv1 hu)
    ((tendsto_id.mono_left nhdsWithin_le_nhds).neg.div_const _)
    ((Filter.eventually_mem_set.2 (Ioo_mem_nhdsLT zero_lt_one)).mono fun _ hs ↦
      volume_fracLinftyPolarPosBody_rpow_ge hs hv1 hg1 hnn hu)
/-- **Corollary 5.6(ii) (negative part)**: affine endpoint $L^\infty$ Pólya–Szegő inequality. -/
theorem volume_linftyPolarNegBody_rpow_ge [Nontrivial E] {u : W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume) (hg1 : MemLp (W1p.gradient u : E → E) 1 volume)
    (hnn : 0 ≤ᵐ[volume] (W1p.value u : E → ℝ)) (hu : u ≠ 0) :
    (volume : Measure E).real (linftyPolarNegBody (schwarzSymmTop u)) ^
        (-1 / (Module.finrank ℝ E : ℝ)) ≤
      (volume : Measure E).real (linftyPolarNegBody u) ^ (-1 / (Module.finrank ℝ E : ℝ)) :=
  have := nhdsLT_one_neBot; have hsu := schwarzSymmTop_ne_zero hnn hu
  have hv_s := memLp_one_value_schwarzSymmTop u hv1
  cor56_limit_helper (isBoundedStarBody_linftyPolarNegBody hv_s hsu)
    (isBoundedStarBody_linftyPolarNegBody hv1 hu)
    (tendsto_volume_fracLinftyPolarNegBody_nhdsLT_one hv_s hsu)
    (tendsto_volume_fracLinftyPolarNegBody_nhdsLT_one hv1 hu)
    ((tendsto_id.mono_left nhdsWithin_le_nhds).neg.div_const _)
    ((Filter.eventually_mem_set.2 (Ioo_mem_nhdsLT zero_lt_one)).mono fun _ hs ↦
      volume_fracLinftyPolarNegBody_rpow_ge hs hv1 hg1 hnn hu)
/-- **Corollary 5.6(ii) (symmetric)**: affine endpoint $L^\infty$ Pólya–Szegő inequality. -/
theorem volume_linftyPolarBody_rpow_ge [Nontrivial E] {u : W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume) (hg1 : MemLp (W1p.gradient u : E → E) 1 volume)
    (hnn : 0 ≤ᵐ[volume] (W1p.value u : E → ℝ)) (hu : u ≠ 0) :
    (volume : Measure E).real (linftyPolarBody (schwarzSymmTop u)) ^
        (-1 / (Module.finrank ℝ E : ℝ)) ≤
      (volume : Measure E).real (linftyPolarBody u) ^ (-1 / (Module.finrank ℝ E : ℝ)) :=
  have := nhdsLT_one_neBot; have hsu := schwarzSymmTop_ne_zero hnn hu
  have hv_s := memLp_one_value_schwarzSymmTop u hv1
  cor56_limit_helper (isBoundedStarBody_linftyPolarBody hv_s hsu)
    (isBoundedStarBody_linftyPolarBody hv1 hu)
    (tendsto_volume_fracLinftyPolarBody_nhdsLT_one hv_s hsu)
    (tendsto_volume_fracLinftyPolarBody_nhdsLT_one hv1 hu)
    ((tendsto_id.mono_left nhdsWithin_le_nhds).neg.div_const _)
    ((Filter.eventually_mem_set.2 (Ioo_mem_nhdsLT zero_lt_one)).mono fun _ hs ↦
      volume_fracLinftyPolarBody_rpow_ge hs hv1 hg1 hnn hu)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma sSup_fracLinfty_compAffine_eq (Φ : ℝ → ℝ) (φ : E ≃ₗ[ℝ] E) (b : E) (s : ℝ)
    (f : E → ℝ) (ξ : E) :
    sSup ((fun q : E × {t : ℝ // 0 < t} ↦
        Φ (f (φ (q.1 + q.2.1 • ξ) + b) - f (φ q.1 + b)) / q.2.1 ^ s) '' univ) =
      sSup ((fun q : E × {t : ℝ // 0 < t} ↦
        Φ (f (q.1 + q.2.1 • φ ξ) - f q.1) / q.2.1 ^ s) '' univ) := by
  congr 1; ext y; simp only [mem_image, mem_univ, true_and]
  refine ⟨fun ⟨⟨x, t⟩, h⟩ ↦ ⟨⟨φ x + b, t⟩, ?_⟩, fun ⟨⟨x, t⟩, h⟩ ↦ ⟨⟨φ.symm (x - b), t⟩, ?_⟩⟩
  · simpa only [map_add, map_smul, add_right_comm (φ x) (t.1 • φ ξ) b] using h
  · have hx : φ (φ.symm (x - b)) + b = x := by simp
    simpa only [map_add, map_smul, add_right_comm (φ (φ.symm (x - b))) (t.1 • φ ξ) b, hx] using h
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma polarSet_comp_linearEquiv (φ : E ≃ₗ[ℝ] E) {S₁ S₂ : Set E} {g₁ g₂ : E → ℝ}
    (hS₁ : S₁ = {ξ : E | g₁ ξ ≤ 1}) (hS₂ : S₂ = {ξ : E | g₂ ξ ≤ 1}) (hg : ∀ ξ, g₁ ξ = g₂ (φ ξ)) :
    S₁ = φ.symm '' S₂ := by
  rw [hS₁, hS₂]; ext ξ; simp only [mem_ofPred_eq, hg, mem_image]
  exact ⟨fun h ↦ ⟨φ ξ, h, φ.symm_apply_apply ξ⟩, fun ⟨_, _, h⟩ ↦ by rwa [← h, φ.apply_symm_apply]⟩

/-- `SL(E)` and translation equivariance for `fracLinftyPolarPosGauge`. -/
theorem fracLinftyPolarPosGauge_compAffineSL (φ : E ≃ₗ[ℝ] E)
    (hdet : |LinearMap.det φ.toLinearMap| = 1) (b : E) (s : ℝ) (v : W1p (volume : Measure E) ⊤ ∞)
    (ξ : E) :
    fracLinftyPolarPosGauge s (continuousRep (compAffineSL φ hdet b v)) ξ =
      fracLinftyPolarPosGauge s (continuousRep v) (φ ξ) := by
  rw [fracLinftyPolarPosGauge_def, fracLinftyPolarPosGauge_def]; congr 1
  simpa only [continuousRep_compAffineSL] using
    sSup_fracLinfty_compAffine_eq (fun r ↦ max r 0) φ b s (continuousRep v) ξ
/-- `SL(E)` and translation equivariance for `fracLinftyPolarNegGauge`. -/
theorem fracLinftyPolarNegGauge_compAffineSL (φ : E ≃ₗ[ℝ] E)
    (hdet : |LinearMap.det φ.toLinearMap| = 1) (b : E) (s : ℝ) (v : W1p (volume : Measure E) ⊤ ∞)
    (ξ : E) :
    fracLinftyPolarNegGauge s (continuousRep (compAffineSL φ hdet b v)) ξ =
      fracLinftyPolarNegGauge s (continuousRep v) (φ ξ) := by
  rw [← fracLinftyPolarPosGauge_neg, fracLinftyPolarPosGauge_compAffineSL, map_neg,
    fracLinftyPolarPosGauge_neg]
/-- `SL(E)` and translation equivariance for `fracLinftyPolarGauge`. -/
theorem fracLinftyPolarGauge_compAffineSL (φ : E ≃ₗ[ℝ] E)
    (hdet : |LinearMap.det φ.toLinearMap| = 1) (b : E) (s : ℝ) (v : W1p (volume : Measure E) ⊤ ∞)
    (ξ : E) :
    fracLinftyPolarGauge s (continuousRep (compAffineSL φ hdet b v)) ξ =
      fracLinftyPolarGauge s (continuousRep v) (φ ξ) := by
  rw [fracLinftyPolarGauge_def, fracLinftyPolarGauge_def]; congr 1
  simpa only [continuousRep_compAffineSL] using
    sSup_fracLinfty_compAffine_eq abs φ b s (continuousRep v) ξ
/-- `SL(E)` and translation equivariance for `fracLinftyPolarPosBody`. -/
theorem fracLinftyPolarPosBody_compAffineSL (φ : E ≃ₗ[ℝ] E)
    (hdet : |LinearMap.det φ.toLinearMap| = 1) (b : E) (s : ℝ) (v : W1p (volume : Measure E) ⊤ ∞) :
    fracLinftyPolarPosBody s (continuousRep (compAffineSL φ hdet b v)) =
      φ.symm '' fracLinftyPolarPosBody s (continuousRep v) :=
  polarSet_comp_linearEquiv φ (fracLinftyPolarPosBody_def _ _) (fracLinftyPolarPosBody_def _ _)
    (fracLinftyPolarPosGauge_compAffineSL φ hdet b s v)
/-- `SL(E)` and translation equivariance for `fracLinftyPolarNegBody`. -/
theorem fracLinftyPolarNegBody_compAffineSL (φ : E ≃ₗ[ℝ] E)
    (hdet : |LinearMap.det φ.toLinearMap| = 1) (b : E) (s : ℝ) (v : W1p (volume : Measure E) ⊤ ∞) :
    fracLinftyPolarNegBody s (continuousRep (compAffineSL φ hdet b v)) =
      φ.symm '' fracLinftyPolarNegBody s (continuousRep v) :=
  polarSet_comp_linearEquiv φ (fracLinftyPolarNegBody_def _ _) (fracLinftyPolarNegBody_def _ _)
    (fracLinftyPolarNegGauge_compAffineSL φ hdet b s v)
/-- `SL(E)` and translation equivariance for `fracLinftyPolarBody`. -/
theorem fracLinftyPolarBody_compAffineSL (φ : E ≃ₗ[ℝ] E)
    (hdet : |LinearMap.det φ.toLinearMap| = 1) (b : E) (s : ℝ) (v : W1p (volume : Measure E) ⊤ ∞) :
    fracLinftyPolarBody s (continuousRep (compAffineSL φ hdet b v)) =
      φ.symm '' fracLinftyPolarBody s (continuousRep v) :=
  polarSet_comp_linearEquiv φ (fracLinftyPolarBody_def _ _) (fracLinftyPolarBody_def _ _)
    (fracLinftyPolarGauge_compAffineSL φ hdet b s v)

private lemma eLpNorm_compAffineSL_inner_eq (Φ : ℝ → ℝ) (hΦ : Continuous Φ) (φ : E ≃ₗ[ℝ] E)
    (hdet : |LinearMap.det φ.toLinearMap| = 1) (b : E) (v : W1p (volume : Measure E) ⊤ ∞) (ξ : E) :
    eLpNorm (fun x : E ↦ Φ ⟪W1p.gradient (compAffineSL φ hdet b v) x, ξ⟫_ℝ) ⊤ volume =
      eLpNorm (fun x : E ↦ Φ ⟪W1p.gradient v x, φ ξ⟫_ℝ) ⊤ volume := by
  have hae : (fun x : E ↦ Φ ⟪W1p.gradient (compAffineSL φ hdet b v) x, ξ⟫_ℝ) =ᵐ[volume]
      ((fun y : E ↦ Φ ⟪W1p.gradient v y, φ ξ⟫_ℝ) ∘ fun x : E ↦ φ x + b) := by
    filter_upwards [gradient_compAffineSL_ae φ hdet b v] with x hx
    dsimp only [Function.comp_apply]
    rw [hx, ContinuousLinearMap.adjoint_inner_left φ.toContinuousLinearMap]; rfl
  rw [eLpNorm_congr_ae hae, eLpNorm_comp_measurePreserving
    (hΦ.comp_aestronglyMeasurable (memLp_top_inner_gradient v (φ ξ)).aestronglyMeasurable)
    (measurePreserving_linearEquiv_add φ hdet b)]

/-- `SL(E)` and translation equivariance for `linftyPolarPosGauge`. -/
theorem linftyPolarPosGauge_compAffineSL (φ : E ≃ₗ[ℝ] E)
    (hdet : |LinearMap.det φ.toLinearMap| = 1) (b : E) (v : W1p (volume : Measure E) ⊤ ∞) (ξ : E) :
    linftyPolarPosGauge (compAffineSL φ hdet b v) ξ = linftyPolarPosGauge v (φ ξ) :=
  congrArg ENNReal.toReal <| eLpNorm_compAffineSL_inner_eq (fun r ↦ max r 0)
    (continuous_id.max continuous_const) φ hdet b v ξ
/-- `SL(E)` and translation equivariance for `linftyPolarNegGauge`. -/
theorem linftyPolarNegGauge_compAffineSL (φ : E ≃ₗ[ℝ] E)
    (hdet : |LinearMap.det φ.toLinearMap| = 1) (b : E) (v : W1p (volume : Measure E) ⊤ ∞) (ξ : E) :
    linftyPolarNegGauge (compAffineSL φ hdet b v) ξ = linftyPolarNegGauge v (φ ξ) := by
  rw [← linftyPolarPosGauge_neg, linftyPolarPosGauge_compAffineSL, map_neg, linftyPolarPosGauge_neg]
/-- `SL(E)` and translation equivariance for `linftyPolarGauge`. -/
theorem linftyPolarGauge_compAffineSL (φ : E ≃ₗ[ℝ] E) (hdet : |LinearMap.det φ.toLinearMap| = 1)
    (b : E) (v : W1p (volume : Measure E) ⊤ ∞) (ξ : E) :
    linftyPolarGauge (compAffineSL φ hdet b v) ξ = linftyPolarGauge v (φ ξ) :=
  congrArg ENNReal.toReal <| eLpNorm_compAffineSL_inner_eq id continuous_id φ hdet b v ξ
/-- `SL(E)` and translation equivariance for `linftyPolarPosBody`. -/
theorem linftyPolarPosBody_compAffineSL (φ : E ≃ₗ[ℝ] E) (hdet : |LinearMap.det φ.toLinearMap| = 1)
    (b : E) (v : W1p (volume : Measure E) ⊤ ∞) :
    linftyPolarPosBody (compAffineSL φ hdet b v) = φ.symm '' linftyPolarPosBody v :=
  polarSet_comp_linearEquiv φ (linftyPolarPosBody_def _) (linftyPolarPosBody_def _)
    (linftyPolarPosGauge_compAffineSL φ hdet b v)
/-- `SL(E)` and translation equivariance for `linftyPolarNegBody`. -/
theorem linftyPolarNegBody_compAffineSL (φ : E ≃ₗ[ℝ] E) (hdet : |LinearMap.det φ.toLinearMap| = 1)
    (b : E) (v : W1p (volume : Measure E) ⊤ ∞) :
    linftyPolarNegBody (compAffineSL φ hdet b v) = φ.symm '' linftyPolarNegBody v :=
  polarSet_comp_linearEquiv φ (linftyPolarNegBody_def _) (linftyPolarNegBody_def _)
    (linftyPolarNegGauge_compAffineSL φ hdet b v)
/-- `SL(E)` and translation equivariance for `linftyPolarBody`. -/
theorem linftyPolarBody_compAffineSL (φ : E ≃ₗ[ℝ] E) (hdet : |LinearMap.det φ.toLinearMap| = 1)
    (b : E) (v : W1p (volume : Measure E) ⊤ ∞) :
    linftyPolarBody (compAffineSL φ hdet b v) = φ.symm '' linftyPolarBody v :=
  polarSet_comp_linearEquiv φ (linftyPolarBody_def _) (linftyPolarBody_def _)
    (linftyPolarGauge_compAffineSL φ hdet b v)

private lemma volume_compAffineSL_eq_helper (B : W1p (volume : Measure E) ⊤ ∞ → Set E)
    (φ : E ≃ₗ[ℝ] E) (hdet : |LinearMap.det φ.toLinearMap| = 1) (b : E) (r : ℝ)
    (u : W1p (volume : Measure E) ⊤ ∞)
    (hcomp : B (compAffineSL φ hdet b (schwarzSymmTop u)) =
      φ.symm '' B (schwarzSymmTop u)) :
    let w := compAffineSL φ hdet b (schwarzSymmTop u)
    (volume : Measure E).real (B w) ^ r =
      (volume : Measure E).real (B (schwarzSymmTop w)) ^ r := by
  have hss : schwarzSymmTop (schwarzSymmTop u) = schwarzSymmTop u := by
    rw [← sub_eq_zero, ← continuousRep_eq_zero_iff, continuousRep_sub,
      continuousRep_schwarzSymmTop, schwarzFun_schwarzSymmTop,
      ← continuousRep_schwarzSymmTop, sub_self]
  have ha := congrArg abs <| show LinearMap.det φ.symm.toLinearMap * LinearMap.det φ.toLinearMap =
      1 by rw [← LinearMap.det_comp, LinearEquiv.comp_coe, φ.self_trans_symm,
      LinearEquiv.refl_toLinearMap, LinearMap.det_id]
  rw [abs_mul, hdet, mul_one, abs_one] at ha
  dsimp only; rw [hcomp, schwarzSymmTop_compAffineSL, hss]
  change (volume : Measure E).real (φ.symm.toLinearMap '' B (schwarzSymmTop u)) ^ r = _
  rw [Measure.real, Measure.addHaar_image_linearMap, ha, ENNReal.ofReal_one, one_mul]; rfl

/-- **Corollary 5.6(i) equality case (positive part)** under `SL(E)` + translation. -/
theorem volume_fracLinftyPolarPosBody_compAffineSL_eq (φ : E ≃ₗ[ℝ] E)
    (hdet : |LinearMap.det φ.toLinearMap| = 1) (b : E) (s : ℝ) (u : W1p (volume : Measure E) ⊤ ∞) :
    let w := compAffineSL φ hdet b (schwarzSymmTop u)
    (volume : Measure E).real (fracLinftyPolarPosBody s (continuousRep w)) ^
        (-s / (Module.finrank ℝ E : ℝ)) =
      (volume : Measure E).real (fracLinftyPolarPosBody s (continuousRep
        (schwarzSymmTop w))) ^ (-s / (Module.finrank ℝ E : ℝ)) :=
  volume_compAffineSL_eq_helper (fun v ↦ fracLinftyPolarPosBody s (continuousRep v))
    φ hdet b _ u (fracLinftyPolarPosBody_compAffineSL φ hdet b s _)
/-- **Corollary 5.6(i) equality case (negative part)** under `SL(E)` + translation. -/
theorem volume_fracLinftyPolarNegBody_compAffineSL_eq (φ : E ≃ₗ[ℝ] E)
    (hdet : |LinearMap.det φ.toLinearMap| = 1) (b : E) (s : ℝ) (u : W1p (volume : Measure E) ⊤ ∞) :
    let w := compAffineSL φ hdet b (schwarzSymmTop u)
    (volume : Measure E).real (fracLinftyPolarNegBody s (continuousRep w)) ^
        (-s / (Module.finrank ℝ E : ℝ)) =
      (volume : Measure E).real (fracLinftyPolarNegBody s (continuousRep
        (schwarzSymmTop w))) ^ (-s / (Module.finrank ℝ E : ℝ)) :=
  volume_compAffineSL_eq_helper (fun v ↦ fracLinftyPolarNegBody s (continuousRep v))
    φ hdet b _ u (fracLinftyPolarNegBody_compAffineSL φ hdet b s _)
/-- **Corollary 5.6(i) equality case (symmetric)** under `SL(E)` + translation. -/
theorem volume_fracLinftyPolarBody_compAffineSL_eq (φ : E ≃ₗ[ℝ] E)
    (hdet : |LinearMap.det φ.toLinearMap| = 1) (b : E) (s : ℝ) (u : W1p (volume : Measure E) ⊤ ∞) :
    let w := compAffineSL φ hdet b (schwarzSymmTop u)
    (volume : Measure E).real (fracLinftyPolarBody s (continuousRep w)) ^
        (-s / (Module.finrank ℝ E : ℝ)) =
      (volume : Measure E).real (fracLinftyPolarBody s (continuousRep (schwarzSymmTop w))) ^
        (-s / (Module.finrank ℝ E : ℝ)) :=
  volume_compAffineSL_eq_helper (fun v ↦ fracLinftyPolarBody s (continuousRep v))
    φ hdet b _ u (fracLinftyPolarBody_compAffineSL φ hdet b s _)
/-- **Corollary 5.6(ii) equality case (positive part)** under `SL(E)` + translation. -/
theorem volume_linftyPolarPosBody_compAffineSL_eq (φ : E ≃ₗ[ℝ] E)
    (hdet : |LinearMap.det φ.toLinearMap| = 1) (b : E) (u : W1p (volume : Measure E) ⊤ ∞) :
    let w := compAffineSL φ hdet b (schwarzSymmTop u)
    (volume : Measure E).real (linftyPolarPosBody w) ^ (-1 / (Module.finrank ℝ E : ℝ)) =
      (volume : Measure E).real (linftyPolarPosBody (schwarzSymmTop w)) ^
        (-1 / (Module.finrank ℝ E : ℝ)) :=
  volume_compAffineSL_eq_helper linftyPolarPosBody φ hdet b _ u
    (linftyPolarPosBody_compAffineSL φ hdet b _)
/-- **Corollary 5.6(ii) equality case (negative part)** under `SL(E)` + translation. -/
theorem volume_linftyPolarNegBody_compAffineSL_eq (φ : E ≃ₗ[ℝ] E)
    (hdet : |LinearMap.det φ.toLinearMap| = 1) (b : E) (u : W1p (volume : Measure E) ⊤ ∞) :
    let w := compAffineSL φ hdet b (schwarzSymmTop u)
    (volume : Measure E).real (linftyPolarNegBody w) ^ (-1 / (Module.finrank ℝ E : ℝ)) =
      (volume : Measure E).real (linftyPolarNegBody (schwarzSymmTop w)) ^
        (-1 / (Module.finrank ℝ E : ℝ)) :=
  volume_compAffineSL_eq_helper linftyPolarNegBody φ hdet b _ u
    (linftyPolarNegBody_compAffineSL φ hdet b _)
/-- **Corollary 5.6(ii) equality case (symmetric)** under `SL(E)` + translation. -/
theorem volume_linftyPolarBody_compAffineSL_eq (φ : E ≃ₗ[ℝ] E)
    (hdet : |LinearMap.det φ.toLinearMap| = 1) (b : E) (u : W1p (volume : Measure E) ⊤ ∞) :
    let w := compAffineSL φ hdet b (schwarzSymmTop u)
    (volume : Measure E).real (linftyPolarBody w) ^ (-1 / (Module.finrank ℝ E : ℝ)) =
      (volume : Measure E).real (linftyPolarBody (schwarzSymmTop w)) ^
        (-1 / (Module.finrank ℝ E : ℝ)) :=
  volume_compAffineSL_eq_helper linftyPolarBody φ hdet b _ u
    (linftyPolarBody_compAffineSL φ hdet b _)
end AffinePolyaSzego

section AsymmetricEndpointIsoperimetric

private lemma starDilationFactor_eq_volume_ratio_of_gauge_dilate [Nontrivial E] {s : ℝ}
    {K L : Set E} (hK : IsBoundedStarBody K) (hL : IsBoundedStarBody L) {g : E → ℝ}
    (hg_eray : ∀ ξ : sphere (0 : E) 1, (erayGauge L ξ.1).toReal = g ξ.1)
    (hdil : ∃ c > 0, ∀ ξ : sphere (0 : E) 1, g ξ.1 = c * (erayGauge K ξ.1).toReal) :
    starDilationFactor s K L = (volume : Measure E).real K ^ (s / (Module.finrank ℝ E : ℝ)) *
      (volume : Measure E).real L ^ (-s / (Module.finrank ℝ E : ℝ)) :=
  let ⟨c, hc, hg⟩ := hdil; (Convex.starDilationFactor_eq_volume_ratio_of_dilate hK hL
    ⟨c, hc, fun ξ ↦ (hg_eray ξ).trans (hg ξ)⟩).symm

/-- **Remark 5.8(1) (positive anisotropic Hölder endpoint isoperimetric inequality)**. -/
theorem anisoHolderPosSeminorm_ge_volume_rpow [Nontrivial E] {K : Set E} (hK : IsBoundedStarBody K)
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) {u : W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume) (hu : u ≠ 0) :
    (volume : Measure E).real K ^ (s / (Module.finrank ℝ E : ℝ)) *
        (volume : Measure E).real (fracLinftyPolarPosBody s (continuousRep u)) ^
          (-s / (Module.finrank ℝ E : ℝ)) ≤ anisoHolderPosSeminorm s K (continuousRep u) :=
  (Convex.starDilationFactor_ge_volume_ratio hs.1 hK
    (isBoundedStarBody_fracLinftyPolarPosBody hv1 hu hs)).trans_eq
    (starDilationFactor_fracLinftyPolarPosBody_eq_anisoHolderPosSeminorm hs hK u)
/-- **Remark 5.8(1) (negative anisotropic Hölder endpoint isoperimetric inequality)**. -/
theorem anisoHolderNegSeminorm_ge_volume_rpow [Nontrivial E] {K : Set E} (hK : IsBoundedStarBody K)
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) {u : W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume) (hu : u ≠ 0) :
    (volume : Measure E).real K ^ (s / (Module.finrank ℝ E : ℝ)) *
        (volume : Measure E).real (fracLinftyPolarNegBody s (continuousRep u)) ^
          (-s / (Module.finrank ℝ E : ℝ)) ≤ anisoHolderNegSeminorm s K (continuousRep u) :=
  (Convex.starDilationFactor_ge_volume_ratio hs.1 hK
    (isBoundedStarBody_fracLinftyPolarNegBody hv1 hu hs)).trans_eq
    (starDilationFactor_fracLinftyPolarNegBody_eq_anisoHolderNegSeminorm hs hK u)
/-- **Remark 5.8(1) (dilate equality sufficiency, positive Hölder form)**. -/
theorem anisoHolderPosSeminorm_eq_volume_rpow_of_dilate [Nontrivial E] {K : Set E}
    (hK : IsBoundedStarBody K) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) {u : W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume) (hu : u ≠ 0)
    (hdil : ∃ c > 0, ∀ ξ : sphere (0 : E) 1,
      fracLinftyPolarPosGauge s (continuousRep u) ξ.1 = c * (erayGauge K ξ.1).toReal) :
    anisoHolderPosSeminorm s K (continuousRep u) =
      (volume : Measure E).real K ^ (s / (Module.finrank ℝ E : ℝ)) * (volume : Measure E).real
        (fracLinftyPolarPosBody s (continuousRep u)) ^ (-s / (Module.finrank ℝ E : ℝ)) :=
  (starDilationFactor_fracLinftyPolarPosBody_eq_anisoHolderPosSeminorm hs hK u).symm.trans <|
    starDilationFactor_eq_volume_ratio_of_gauge_dilate hK (isBoundedStarBody_fracLinftyPolarPosBody
      hv1 hu hs) (fun ξ ↦ toReal_erayGauge_fracLinftyPolarPosBody hs.1 _ ξ.1) hdil
/-- **Remark 5.8(1) (dilate equality sufficiency, negative Hölder form)**. -/
theorem anisoHolderNegSeminorm_eq_volume_rpow_of_dilate [Nontrivial E] {K : Set E}
    (hK : IsBoundedStarBody K) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) {u : W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume) (hu : u ≠ 0)
    (hdil : ∃ c > 0, ∀ ξ : sphere (0 : E) 1,
      fracLinftyPolarNegGauge s (continuousRep u) ξ.1 = c * (erayGauge K ξ.1).toReal) :
    anisoHolderNegSeminorm s K (continuousRep u) =
      (volume : Measure E).real K ^ (s / (Module.finrank ℝ E : ℝ)) * (volume : Measure E).real
        (fracLinftyPolarNegBody s (continuousRep u)) ^ (-s / (Module.finrank ℝ E : ℝ)) :=
  (starDilationFactor_fracLinftyPolarNegBody_eq_anisoHolderNegSeminorm hs hK u).symm.trans <|
    starDilationFactor_eq_volume_ratio_of_gauge_dilate hK (isBoundedStarBody_fracLinftyPolarNegBody
      hv1 hu hs) (fun ξ ↦ toReal_erayGauge_fracLinftyPolarNegBody hs.1 _ ξ.1) hdil
/-- **Remark 5.8(1) (positive spherical Lipschitz endpoint isoperimetric inequality)**. -/
theorem sSup_sphere_linftyPolarPosGauge_ge_volume_rpow [Nontrivial E] {K : Set E}
    (hK : IsBoundedStarBody K) {u : W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume) (hu : u ≠ 0) :
    (volume : Measure E).real K ^ (1 / (Module.finrank ℝ E : ℝ)) *
        (volume : Measure E).real (linftyPolarPosBody u) ^ (-1 / (Module.finrank ℝ E : ℝ)) ≤
      sSup ((fun ξ : sphere (0 : E) 1 ↦
        linftyPolarPosGauge u ξ.1 / (erayGauge K ξ.1).toReal) '' univ) :=
  (Convex.starDilationFactor_ge_volume_ratio zero_lt_one hK
    (isBoundedStarBody_linftyPolarPosBody hv1 hu)).trans_eq
    (by rw [← Convex.starDilation_def, starDilation_linftyPolarPosBody_eq_sSup_sphere])
/-- **Remark 5.8(1) (negative spherical Lipschitz endpoint isoperimetric inequality)**. -/
theorem sSup_sphere_linftyPolarNegGauge_ge_volume_rpow [Nontrivial E] {K : Set E}
    (hK : IsBoundedStarBody K) {u : W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume) (hu : u ≠ 0) :
    (volume : Measure E).real K ^ (1 / (Module.finrank ℝ E : ℝ)) *
        (volume : Measure E).real (linftyPolarNegBody u) ^ (-1 / (Module.finrank ℝ E : ℝ)) ≤
      sSup ((fun ξ : sphere (0 : E) 1 ↦
        linftyPolarNegGauge u ξ.1 / (erayGauge K ξ.1).toReal) '' univ) :=
  (Convex.starDilationFactor_ge_volume_ratio zero_lt_one hK
    (isBoundedStarBody_linftyPolarNegBody hv1 hu)).trans_eq
    (by rw [← Convex.starDilation_def, starDilation_linftyPolarNegBody_eq_sSup_sphere])
/-- **Remark 5.8(1) (dilate equality sufficiency, positive spherical Lipschitz form)**. -/
theorem sSup_sphere_linftyPolarPosGauge_eq_volume_rpow_of_dilate [Nontrivial E] {K : Set E}
    (hK : IsBoundedStarBody K) {u : W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume) (hu : u ≠ 0)
    (hdil : ∃ c > 0, ∀ ξ : sphere (0 : E) 1,
      linftyPolarPosGauge u ξ.1 = c * (erayGauge K ξ.1).toReal) :
    sSup ((fun ξ : sphere (0 : E) 1 ↦
        linftyPolarPosGauge u ξ.1 / (erayGauge K ξ.1).toReal) '' univ) =
      (volume : Measure E).real K ^ (1 / (Module.finrank ℝ E : ℝ)) *
        (volume : Measure E).real (linftyPolarPosBody u) ^ (-1 / (Module.finrank ℝ E : ℝ)) :=
  (starDilation_linftyPolarPosBody_eq_sSup_sphere K u).symm.trans <| by
    rw [Convex.starDilation_def]; exact starDilationFactor_eq_volume_ratio_of_gauge_dilate hK
      (isBoundedStarBody_linftyPolarPosBody hv1 hu)
      (fun ξ ↦ toReal_erayGauge_linftyPolarPosBody u ξ.1) hdil
/-- **Remark 5.8(1) (dilate equality sufficiency, negative spherical Lipschitz form)**. -/
theorem sSup_sphere_linftyPolarNegGauge_eq_volume_rpow_of_dilate [Nontrivial E] {K : Set E}
    (hK : IsBoundedStarBody K) {u : W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume) (hu : u ≠ 0)
    (hdil : ∃ c > 0, ∀ ξ : sphere (0 : E) 1,
      linftyPolarNegGauge u ξ.1 = c * (erayGauge K ξ.1).toReal) :
    sSup ((fun ξ : sphere (0 : E) 1 ↦
        linftyPolarNegGauge u ξ.1 / (erayGauge K ξ.1).toReal) '' univ) =
      (volume : Measure E).real K ^ (1 / (Module.finrank ℝ E : ℝ)) *
        (volume : Measure E).real (linftyPolarNegBody u) ^ (-1 / (Module.finrank ℝ E : ℝ)) :=
  (starDilation_linftyPolarNegBody_eq_sSup_sphere K u).symm.trans <| by
    rw [Convex.starDilation_def]; exact starDilationFactor_eq_volume_ratio_of_gauge_dilate hK
      (isBoundedStarBody_linftyPolarNegBody hv1 hu)
      (fun ξ ↦ toReal_erayGauge_linftyPolarNegBody u ξ.1) hdil
end AsymmetricEndpointIsoperimetric

section JointNonVacuityWitness
/-- **Joint non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`**: the compactly supported tent `u`
(`continuousRep u x = max (1 - ‖x‖) 0`) and `K = closedBall 0 1` jointly satisfy all regularity,
nonnegativity, nonzeroness, star-body, and positive finite volume hypotheses. -/
theorem exists_joint_nonvacuity_witness_fin2 :
    ∃ (u : W1p (volume : Measure (EuclideanSpace ℝ (Fin 2))) ⊤ ∞)
      (K : Set (EuclideanSpace ℝ (Fin 2))),
      MemLp (W1p.value u : EuclideanSpace ℝ (Fin 2) → ℝ) 1 volume ∧
      MemLp (W1p.gradient u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) 1 volume ∧
      0 ≤ᵐ[volume] (W1p.value u : EuclideanSpace ℝ (Fin 2) → ℝ) ∧ u ≠ 0 ∧ IsBoundedStarBody K ∧
      0 < (volume : Measure (EuclideanSpace ℝ (Fin 2))).real K ∧
      0 < (volume : Measure (EuclideanSpace ℝ (Fin 2))).real
        (fracLinftyPolarBody (1 / 2) (continuousRep u)) ∧
      0 < (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (linftyPolarBody u) := by
  obtain ⟨u, hrep, hv1, hg1, h0⟩ := exists_tent_w1p_top_memLp_one
  have hnn : 0 ≤ᵐ[volume] (W1p.value u : EuclideanSpace ℝ (Fin 2) → ℝ) :=
    (continuousRep_ae_eq u).mono fun x hx ↦ by
      rw [Pi.zero_apply, ← hx, hrep]; exact le_max_right _ _
  have hu : u ≠ 0 := fun hzero ↦ zero_ne_one (by rwa [hzero, continuousRep_zero] at h0)
  set K : Set (EuclideanSpace ℝ (Fin 2)) := closedBall 0 1
  have hK := Convex.isBoundedStarBody_closedBall (E := EuclideanSpace ℝ (Fin 2)) zero_lt_one
  have hL1 := isBoundedStarBody_fracLinftyPolarBody hv1 hu (by norm_num : (1 / 2 : ℝ) ∈ Ioo 0 1)
  have hL2 := isBoundedStarBody_linftyPolarBody hv1 hu
  exact ⟨u, K, hv1, hg1, hnn, hu, hK, ENNReal.toReal_pos hK.volume_pos.ne' hK.volume_lt_top.ne,
    ENNReal.toReal_pos hL1.volume_pos.ne' hL1.volume_lt_top.ne,
    ENNReal.toReal_pos hL2.volume_pos.ne' hL2.volume_lt_top.ne⟩
end JointNonVacuityWitness

end Papers.arxiv_2601_05153
