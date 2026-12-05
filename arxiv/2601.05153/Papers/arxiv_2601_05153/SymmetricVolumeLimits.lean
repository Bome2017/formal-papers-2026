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

public import Papers.arxiv_2601_05153.GaugeConvergence
public import PaperLib.Geometry.Convex.StarDualMixed.DualMixedVolume
public import PaperLib.Analysis.Sobolev.AnisotropicPolyaSzego.PolyaSzego

import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Separation.Hausdorff
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.Topology.UniformSpace.Ascoli
import TauCeti.Topology.UniformSpace.HeineCantor

/-!
# Symmetric Gagliardo Identities, Volume Limits, and Dual Mixed Volume Limits

This module establishes the anisotropic Gagliardo-to-dual-mixed-volume and dilation-to-Hölder
identities, uniform spherical gauge convergence toolkit lemmas, and the asymptotic limits as
$p \to \infty$ and $s \to 1^-$ of the volumes and dual mixed volumes of symmetric fractional and
classical polar projection bodies $\Pi^{*,s}_p f$, $\Pi^{*,s}_\infty f$, $\Pi^*_p u$, and
$\Pi^*_\infty u$ under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2601.05153».lintegral_anisoGagliardo_eq_starDualMixedVolume`,
  `Papers.«arxiv-2601.05153».integrable_anisoGagliardo`,
  `Papers.«arxiv-2601.05153».integral_anisoGagliardo_eq_starDualMixedVolume`,
  `Papers.«arxiv-2601.05153».integral_anisoGagliardo_eq_integral_erayRadial`,
  `Papers.«arxiv-2601.05153».exists_counterexample_remark_3_2_fin2`:
  anisotropic Gagliardo-to-dual-mixed-volume and radial identities, plus a 2D counterexample to
  Remark 3.2's unscaled middle sphere integral.
* `Papers.«arxiv-2601.05153».starDilationFactor_fracLinftyPolarBody_eq_anisoHolderSeminorm`,
  `Papers.«arxiv-2601.05153».starDilation_linftyPolarBody_eq_sSup_sphere`,
  `Papers.«arxiv-2601.05153».starDualMixedVolume_neg_mul_fracLpPolarBody_le_anisoGagliardo_one`:
  identifications of scaled star dilation factors with anisotropic Hölder seminorms and spherical
  suprema, and the anisotropic Gagliardo interpolation upper bound.
* `Papers.«arxiv-2601.05153».tendsto_volume_fracLpPolarBody_atTop`,
  `Papers.«arxiv-2601.05153».tendsto_volume_lpPolarBody_atTop`,
  `Papers.«arxiv-2601.05153».tendsto_volume_fracLinftyPolarBody_nhdsLT_one`,
  `Papers.«arxiv-2601.05153».tendsto_volume_fracLpPolarBody_nhdsLT_one`:
  volume convergence of fractional and classical polar projection bodies as $p \to \infty$ and
  $s \to 1^-$.
* `Papers.«arxiv-2601.05153».tendsto_starDualMixedVolume_fracLpPolarBody_atTop`,
  `Papers.«arxiv-2601.05153».tendsto_starDualMixedVolume_lpPolarBody_atTop`,
  `Papers.«arxiv-2601.05153».tendsto_starDualMixedVolume_fracLinftyPolarBody_nhdsLT_one`,
  `Papers.«arxiv-2601.05153».tendsto_starDualMixedVolume_fracLpPolarBody_nhdsLT_one`:
  dual mixed volume convergence across supercritical and subcritical regimes.

## Source correspondence

* `arXiv:2601.05153v1`, `\label{sec:linfty-bodies}` and `\label{sec:asymptotics}`:
  * Remark 3.2 (`Tri_2025_PowerLaw_ProjectionBodies.tex:461–467`) and `\eqref{dila-holder}`:
    `lintegral_anisoGagliardo_eq_starDualMixedVolume`,
    `integral_anisoGagliardo_eq_starDualMixedVolume`,
    `integral_anisoGagliardo_eq_integral_erayRadial`,
    `exists_counterexample_remark_3_2_fin2`,
    `starDilationFactor_fracLinftyPolarBody_eq_anisoHolderSeminorm`,
    `starDilation_linftyPolarBody_eq_sSup_sphere`.
  * `\label{thm.volume}`: `tendsto_volume_fracLpPolarBody_atTop`,
    `tendsto_volume_lpPolarBody_atTop`, `tendsto_volume_fracLinftyPolarBody_nhdsLT_one`.
  * `\label{thm.mixed}`: `tendsto_starDualMixedVolume_fracLpPolarBody_atTop`,
    `tendsto_starDualMixedVolume_lpPolarBody_atTop`,
    `tendsto_starDualMixedVolume_fracLinftyPolarBody_nhdsLT_one`.
  * `\label{fig:two-limit-diagrams}` (volume and dual mixed volume edges):
    `tendsto_volume_fracLpPolarBody_nhdsLT_one`,
    `tendsto_starDualMixedVolume_fracLpPolarBody_nhdsLT_one`.

## Formalization notes

* `arXiv:2601.05153v1`, Remark 3.2 (p. 7, lines 461–467): the middle spherical integral omits
  the prefactor $1 / (p(1 - s))$ required to match the outer expressions whenever
  $p(1 - s) \ne 1$; `integral_anisoGagliardo_eq_integral_erayRadial` formalizes the repaired
  identity and `exists_counterexample_remark_3_2_fin2` constructs a 2D counterexample (`p = 4`,
  `s = 1 / 2`, unit disk, radial tent) where the outer expressions equal half the unscaled sphere
  integral.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ENNReal InnerProductSpace NNReal Pointwise

namespace Papers.arxiv_2601_05153

open TauCeti (W1p)
open AnisotropicSobolev
/-! ### 1. Anisotropic Gagliardo and Star-Dilation Identities -/

section BasicSphereHelpers

theorem ne_zero_of_mem_sphere {E : Type*} [NormedAddCommGroup E]
    {u : E} (hu : u ∈ sphere (0 : E) 1) : u ≠ 0 := by
  intro h0
  exact zero_ne_one (by simpa [h0] using mem_sphere_zero_iff_norm.mp hu : (0 : ℝ) = 1)

theorem toReal_erayGauge_smul_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Set E) {t : ℝ} (ht : 0 < t) (x : E) :
    (Convex.erayGauge K (t • x)).toReal = t * (Convex.erayGauge K x).toReal := by
  have hc : 0 < Real.toNNReal t := Real.toNNReal_pos.2 ht
  have h1 := Convex.erayGauge_smul_pos K hc x
  rw [Real.coe_toNNReal t ht.le] at h1
  rw [h1, ENNReal.toReal_mul, ENNReal.coe_toReal, Real.coe_toNNReal t ht.le]

theorem nhdsLT_one_neBot : (𝓝[<] (1 : ℝ)).NeBot :=
  mem_closure_iff_nhdsWithin_neBot.1 <| Metric.mem_closure_iff.2 fun ε hε ↦
    ⟨1 - ε / 2, show 1 - ε / 2 < 1 by linarith, by
      rw [Real.dist_eq, show 1 - (1 - ε / 2) = ε / 2 by ring, abs_of_pos (half_pos hε)]
      exact half_lt_self hε⟩

theorem tendsto_rpow_id_nhdsLT_one {g : ℝ → ℝ} {L : ℝ}
    (hnn : ∀ᶠ s in 𝓝[<] (1 : ℝ), 0 ≤ g s) (hlim : Tendsto g (𝓝[<] 1) (𝓝 L)) :
    Tendsto (fun s : ℝ ↦ g s ^ s) (𝓝[<] 1) (𝓝 L) := by
  have : (𝓝[<] (1 : ℝ)).NeBot := nhdsLT_one_neBot
  have hL_nn : 0 ≤ L := ge_of_tendsto hlim hnn
  rcases hL_nn.eq_or_lt with rfl | hL_pos
  · refine squeeze_zero' (hnn.mono fun s hs ↦ Real.rpow_nonneg hs s)
      (g := fun s ↦ g s ^ (1 / 2 : ℝ)) ?_ ?_
    · filter_upwards [hnn, Filter.eventually_mem_set.2
        (Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)),
        hlim.eventually (Iio_mem_nhds zero_lt_one)] with s hs_nn hs_int hs_lt1
      rcases hs_nn.eq_or_lt with h0 | hpos
      · rw [← h0, Real.zero_rpow (by linarith [hs_int.1]), Real.zero_rpow (by norm_num)]
      · exact Real.rpow_le_rpow_of_exponent_ge hpos hs_lt1.le hs_int.1.le
    · simpa only [Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] using
        hlim.rpow_const (Or.inr (by norm_num : (0 : ℝ) ≤ 1 / 2))
  · have hr := hlim.rpow (tendsto_id.mono_left nhdsWithin_le_nhds) (Or.inl hL_pos.ne')
    simpa only [id_eq, Real.rpow_one] using hr

end BasicSphereHelpers

section Identities

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma measurable_anisoGagliardoIntegrand {K : Set E} (hK : Convex.IsBoundedStarBody K)
    (u : W1p (volume : Measure E) ⊤ ∞) (p α : ℝ) :
    Measurable fun xy : E × E ↦
      |continuousRep u xy.1 - continuousRep u xy.2| ^ p /
        (Convex.erayGauge K (xy.1 - xy.2)).toReal ^ α := by
  have hf : Measurable (continuousRep u) := (continuous_continuousRep u).measurable
  have hg : Measurable fun z : E ↦ (Convex.erayGauge K z).toReal :=
    hK.continuous_erayGauge_ambient.measurable
  exact ((continuous_abs.measurable.comp
    ((hf.comp measurable_fst).sub (hf.comp measurable_snd))).pow_const p).div
    ((hg.comp (measurable_fst.sub measurable_snd)).pow_const α)

/-- **Anisotropic Gagliardo-to-dual-mixed-volume identity** (`lintegral` form): for any bounded
star body $K \subseteq E$ in a nontrivial space $E$, $s \in (0, 1)$, $1 \le p$, and
$u \in W^{1,1}(E) \cap W^{1,\infty}(E)$,
$$\int_E^- \int_E^- \frac{|\widetilde{u}(x) - \widetilde{u}(y)|^p}{\|x - y\|_K^{n + ps}} \, dy \, dx
  = \frac{n}{p(1 - s)} \widetilde{V}_{-ps}(K, \Pi^{*,s}_p \widetilde{u}).$$ -/
theorem lintegral_anisoGagliardo_eq_starDualMixedVolume [Nontrivial E] {K : Set E}
    (hK : Convex.IsBoundedStarBody K) {s p : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hp : 1 ≤ p)
    {u : W1p (volume : Measure E) ⊤ ∞} (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume)
    (hg1 : MemLp (W1p.gradient u : E → E) 1 volume) :
    (∫⁻ x : E, ∫⁻ y : E,
        ENNReal.ofReal
          (|continuousRep u x - continuousRep u y| ^ p /
            (Convex.erayGauge K (x - y)).toReal ^ ((Module.finrank ℝ E : ℝ) + p * s))) =
      ENNReal.ofReal (((Module.finrank ℝ E : ℝ) / (p * (1 - s))) *
        Convex.starDualMixedVolume (-(p * s)) K
          (fracLpPolarBody s p (continuousRep u))) := by
  set f := continuousRep u
  set n : ℕ := Module.finrank ℝ E
  have hn_pos : 0 < n := Module.finrank_pos
  have hn_rpos : 0 < (n : ℝ) := Nat.cast_pos.2 hn_pos
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hp1s : 0 < p * (1 - s) := mul_pos hp0 (sub_pos.2 hs.2)
  set α : ℝ := (n : ℝ) + p * s
  have hm_xy : Measurable fun xy : E × E ↦
      ENNReal.ofReal (|f xy.1 - f xy.2| ^ p / (Convex.erayGauge K (xy.1 - xy.2)).toReal ^ α) :=
    ENNReal.measurable_ofReal.comp (measurable_anisoGagliardoIntegrand hK u p α)
  have hf_m : Measurable f := (continuous_continuousRep u).measurable
  have hg_m : Measurable fun z : E ↦ (Convex.erayGauge K z).toReal :=
    hK.continuous_erayGauge_ambient.measurable
  have hm_yz : Measurable fun yz : E × E ↦
      ENNReal.ofReal (|f (yz.1 + yz.2) - f yz.1| ^ p /
        (Convex.erayGauge K yz.2).toReal ^ α) :=
    ENNReal.measurable_ofReal.comp
      (((continuous_abs.measurable.comp
        ((hf_m.comp (measurable_fst.add measurable_snd)).sub
          (hf_m.comp measurable_fst))).pow_const p).div
        ((hg_m.comp measurable_snd).pow_const α))
  have hf_p : MemLp f (ENNReal.ofReal p) volume := memLp_continuousRep_of_one u hv1
      (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp)
  have hint_diff : ∀ z : E, Integrable (fun y : E ↦ |f (y + z) - f y| ^ p) volume := fun z ↦ by
    have hd := (hf_p.comp_measurePreserving (measurePreserving_add_right volume z)).sub hf_p
    have hi := hd.integrable_norm_rpow (by positivity) ENNReal.ofReal_ne_top
    simp only [ENNReal.toReal_ofReal hp0.le, Real.norm_eq_abs] at hi
    exact hi.congr (.of_forall fun _ ↦ rfl)
  have hswap1 :
      (∫⁻ x : E, ∫⁻ y : E,
          ENNReal.ofReal (|f x - f y| ^ p / (Convex.erayGauge K (x - y)).toReal ^ α)) =
        ∫⁻ z : E, ∫⁻ y : E,
          ENNReal.ofReal (|f (y + z) - f y| ^ p / (Convex.erayGauge K z).toReal ^ α) := by
    rw [lintegral_lintegral_swap hm_xy.aemeasurable]
    have htr : ∀ y : E,
        (∫⁻ x : E, ENNReal.ofReal (|f x - f y| ^ p / (Convex.erayGauge K (x - y)).toReal ^ α)) =
          ∫⁻ z : E,
            ENNReal.ofReal (|f (y + z) - f y| ^ p / (Convex.erayGauge K z).toReal ^ α) := by
      intro y
      rw [← lintegral_add_right_eq_self
        (fun x : E ↦ ENNReal.ofReal (|f x - f y| ^ p / (Convex.erayGauge K (x - y)).toReal ^ α))
        y]
      refine lintegral_congr fun z ↦ ?_
      rw [add_sub_cancel_right, add_comm z y]
    simp_rw [htr]
    exact lintegral_lintegral_swap hm_yz.aemeasurable
  rw [hswap1]
  set H : E → ℝ≥0∞ := fun z ↦
    ∫⁻ y : E, ENNReal.ofReal (|f (y + z) - f y| ^ p / (Convex.erayGauge K z).toReal ^ α)
  have hH_meas : Measurable H := hm_yz.lintegral_prod_left'
  change ∫⁻ z : E, H z = _
  rw [TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hH_meas]
  have hray : ∀ ξ : sphere (0 : E) 1,
      (∫⁻ t in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (t ^ (Module.finrank ℝ E - 1)) * H (t • ξ.1)) =
        ENNReal.ofReal ((p * (1 - s))⁻¹ *
          ((Convex.erayGauge K ξ.1).toReal ^ (-α) *
            fracLpPolarGauge s p f ξ.1 ^ (p * s))) := by
    intro ξ
    have hξ0 : ξ.1 ≠ 0 := ne_zero_of_mem_sphere ξ.2
    have hgK : 0 < (Convex.erayGauge K ξ.1).toReal := hK.toReal_erayGauge_pos hξ0
    have hH_t : ∀ t ∈ Set.Ioi (0 : ℝ),
        ENNReal.ofReal (t ^ (Module.finrank ℝ E - 1)) * H (t • ξ.1) =
          ENNReal.ofReal ((Convex.erayGauge K ξ.1).toReal ^ (-α)) *
            ENNReal.ofReal (t ^ (-(p * s) - 1) *
              ∫ y : E, |f (y + t • ξ.1) - f y| ^ p ∂(volume : Measure E)) := by
      intro t ht
      have ht_pos : 0 < t := ht
      have hg_smul : (Convex.erayGauge K (t • ξ.1)).toReal =
          t * (Convex.erayGauge K ξ.1).toReal := toReal_erayGauge_smul_pos K ht_pos ξ.1
      have hden_pos : 0 < (t * (Convex.erayGauge K ξ.1).toReal) ^ α :=
        Real.rpow_pos_of_pos (mul_pos ht_pos hgK) α
      have hH_eval : H (t • ξ.1) =
          ENNReal.ofReal (((t * (Convex.erayGauge K ξ.1).toReal) ^ α)⁻¹) *
            ENNReal.ofReal (∫ y : E, |f (y + t • ξ.1) - f y| ^ p ∂(volume : Measure E)) := by
        dsimp [H]
        have hpt : ∀ y : E,
            ENNReal.ofReal (|f (y + t • ξ.1) - f y| ^ p /
                (Convex.erayGauge K (t • ξ.1)).toReal ^ α) =
              ENNReal.ofReal (((t * (Convex.erayGauge K ξ.1).toReal) ^ α)⁻¹) *
                ENNReal.ofReal (|f (y + t • ξ.1) - f y| ^ p) := fun y ↦ by
          rw [hg_smul, div_eq_inv_mul,
            ENNReal.ofReal_mul (inv_nonneg.2 hden_pos.le)]
        simp_rw [hpt]
        have hm_y : Measurable fun y : E ↦ ENNReal.ofReal (|f (y + t • ξ.1) - f y| ^ p) :=
          ENNReal.measurable_ofReal.comp
            ((continuous_abs.measurable.comp
              ((hf_m.comp (measurable_id.add_const _)).sub hf_m)).pow_const p)
        rw [lintegral_const_mul _ hm_y,
          ← ofReal_integral_eq_lintegral_ofReal (hint_diff (t • ξ.1))
            (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)]
      rw [hH_eval, ← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg ht_pos.le _)]
      have hrad_eq : t ^ (Module.finrank ℝ E - 1) *
            ((t * (Convex.erayGauge K ξ.1).toReal) ^ α)⁻¹ =
          (Convex.erayGauge K ξ.1).toReal ^ (-α) * t ^ (-(p * s) - 1) := by
        change t ^ (n - 1) * ((t * (Convex.erayGauge K ξ.1).toReal) ^ α)⁻¹ = _
        rw [Real.mul_rpow ht_pos.le hgK.le, mul_inv, ← Real.rpow_neg ht_pos.le,
          ← Real.rpow_neg hgK.le, ← Real.rpow_natCast t (n - 1),
          Nat.cast_sub hn_pos]
        calc t ^ ((n : ℝ) - (1 : ℕ)) * (t ^ (-α) * (Convex.erayGauge K ξ.1).toReal ^ (-α))
            = (Convex.erayGauge K ξ.1).toReal ^ (-α) *
                (t ^ ((n : ℝ) - 1) * t ^ (-α)) := by push_cast; ring
          _ = (Convex.erayGauge K ξ.1).toReal ^ (-α) * t ^ (-(p * s) - 1) := by
              rw [← Real.rpow_add ht_pos]; congr 2; dsimp [α]; ring
      rw [hrad_eq, ENNReal.ofReal_mul (Real.rpow_nonneg hgK.le _), mul_assoc,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg ht_pos.le _)]
    rw [setLIntegral_congr_fun measurableSet_Ioi hH_t]
    have hint_t := integrableOn_Ioi_rpow_mul_integral_abs_sub_rpow u hv1 hg1 ξ.1 hp hs
    have hae_t : AEMeasurable
        (fun t : ℝ ↦ ENNReal.ofReal (t ^ (-(p * s) - 1) *
          ∫ y : E, |f (y + t • ξ.1) - f y| ^ p ∂(volume : Measure E)))
        ((volume : Measure ℝ).restrict (Set.Ioi 0)) :=
      ENNReal.measurable_ofReal.comp_aemeasurable hint_t.aestronglyMeasurable.aemeasurable
    rw [lintegral_const_mul'' _ hae_t,
      ← ofReal_integral_eq_lintegral_ofReal hint_t
        ((ae_restrict_mem measurableSet_Ioi).mono fun _ ht ↦
          mul_nonneg (Real.rpow_nonneg ht.out.le _)
            (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hgK.le _)]
    congr 1
    have hfp := fracLpPolarGauge_rpow hs hp0 f ξ.1
    have h_int_eq : (∫ t in Set.Ioi (0 : ℝ), t ^ (-(p * s) - 1) *
          ∫ y : E, |f (y + t • ξ.1) - f y| ^ p ∂(volume : Measure E)) =
        (p * (1 - s))⁻¹ * fracLpPolarGauge s p f ξ.1 ^ (p * s) := by
      rw [hfp, inv_mul_cancel_left₀ hp1s.ne']
    rw [h_int_eq]; ring
  rw [lintegral_congr hray]
  set ψ : sphere (0 : E) 1 → ℝ := fun ξ ↦
    (p * (1 - s))⁻¹ *
      ((Convex.erayGauge K ξ.1).toReal ^ (-α) * fracLpPolarGauge s p f ξ.1 ^ (p * s))
  have hψ_cont : Continuous ψ := by
    refine continuous_const.mul ?_
    refine (hK.continuous_erayGauge.rpow_const fun ξ ↦
      Or.inl (hK.toReal_erayGauge_pos (ne_zero_of_mem_sphere ξ.2)).ne').mul ?_
    exact ((continuous_fracLpPolarGauge hv1 hg1 hs hp).comp continuous_subtype_val).rpow_const
      fun _ ↦ Or.inr (mul_pos hp0 hs.1).le
  have hψ_nn : ∀ ξ : sphere (0 : E) 1, 0 ≤ ψ ξ := fun ξ ↦
    mul_nonneg (inv_nonneg.2 hp1s.le)
      (mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)
        (Real.rpow_nonneg (fracLpPolarGauge_nonneg hs.2.le hp0.le f ξ.1) _))
  have : CompactSpace (sphere (0 : E) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have hψ_int : Integrable ψ (volume : Measure E).toSphere :=
    hψ_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← ofReal_integral_eq_lintegral_ofReal hψ_int (.of_forall hψ_nn)]
  congr 1
  dsimp [ψ]
  rw [integral_const_mul, Convex.starDualMixedVolume_def]
  have hcongr : (fun ξ : sphere (0 : E) 1 ↦
        (Convex.erayGauge K ξ.1).toReal ^ (-α) * fracLpPolarGauge s p f ξ.1 ^ (p * s)) =
      fun ξ : sphere (0 : E) 1 ↦
        (Convex.erayGauge K ξ.1).toReal ^ (-(n : ℝ) + -(p * s)) *
          (Convex.erayGauge (fracLpPolarBody s p f) ξ.1).toReal ^ (- -(p * s)) := by
    ext ξ
    rw [toReal_erayGauge_fracLpPolarBody hs hp0 f ξ.1, neg_neg,
      show -α = -(n : ℝ) + -(p * s) by dsimp [α]; ring]
  rw [hcongr]
  have hn_ne : (Module.finrank ℝ E : ℝ) ≠ 0 := hn_rpos.ne'
  dsimp only [n]
  field_simp [hn_ne, hp1s.ne']

/-- Integrability of the anisotropic Gagliardo difference quotient on $E \times E$ for any
bounded star body $K$, $s \in (0, 1)$, $1 \le p$, and $u \in W^{1,1}(E) \cap W^{1,\infty}(E)$. -/
theorem integrable_anisoGagliardo [Nontrivial E] {K : Set E}
    (hK : Convex.IsBoundedStarBody K) {s p : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hp : 1 ≤ p)
    {u : W1p (volume : Measure E) ⊤ ∞} (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume)
    (hg1 : MemLp (W1p.gradient u : E → E) 1 volume) :
    Integrable
      (fun xy : E × E ↦
        |continuousRep u xy.1 - continuousRep u xy.2| ^ p /
          (Convex.erayGauge K (xy.1 - xy.2)).toReal ^ ((Module.finrank ℝ E : ℝ) + p * s))
      ((volume : Measure E).prod (volume : Measure E)) := by
  set α : ℝ := (Module.finrank ℝ E : ℝ) + p * s
  have hm := measurable_anisoGagliardoIntegrand hK u p α
  have hm_of : Measurable fun xy : E × E ↦
      ENNReal.ofReal (|continuousRep u xy.1 - continuousRep u xy.2| ^ p /
        (Convex.erayGauge K (xy.1 - xy.2)).toReal ^ α) :=
    ENNReal.measurable_ofReal.comp hm
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal
      (.of_forall fun xy ↦ div_nonneg (Real.rpow_nonneg (abs_nonneg _) p)
        (Real.rpow_nonneg ENNReal.toReal_nonneg α)),
    lintegral_prod _ hm_of.aemeasurable,
    lintegral_anisoGagliardo_eq_starDualMixedVolume hK hs hp hv1 hg1]
  exact ENNReal.ofReal_lt_top

/-- **Anisotropic Gagliardo-to-dual-mixed-volume identity** (Bochner integral form):
$$\int_E \int_E \frac{|\widetilde{u}(x) - \widetilde{u}(y)|^p}{\|x - y\|_K^{n + ps}} \, dy \, dx
  = \frac{n}{p(1 - s)} \widetilde{V}_{-ps}(K, \Pi^{*,s}_p \widetilde{u}).$$ -/
theorem integral_anisoGagliardo_eq_starDualMixedVolume [Nontrivial E] {K : Set E}
    (hK : Convex.IsBoundedStarBody K) {s p : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hp : 1 ≤ p)
    {u : W1p (volume : Measure E) ⊤ ∞} (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume)
    (hg1 : MemLp (W1p.gradient u : E → E) 1 volume) :
    (∫ x : E, ∫ y : E,
        |continuousRep u x - continuousRep u y| ^ p /
          (Convex.erayGauge K (x - y)).toReal ^ ((Module.finrank ℝ E : ℝ) + p * s)
        ∂(volume : Measure E) ∂(volume : Measure E)) =
      ((Module.finrank ℝ E : ℝ) / (p * (1 - s))) *
        Convex.starDualMixedVolume (-(p * s)) K
          (fracLpPolarBody s p (continuousRep u)) := by
  set α : ℝ := (Module.finrank ℝ E : ℝ) + p * s
  have hint := integrable_anisoGagliardo hK hs hp hv1 hg1
  have hm_of : Measurable fun xy : E × E ↦
      ENNReal.ofReal (|continuousRep u xy.1 - continuousRep u xy.2| ^ p /
        (Convex.erayGauge K (xy.1 - xy.2)).toReal ^ α) :=
    ENNReal.measurable_ofReal.comp (measurable_anisoGagliardoIntegrand hK u p α)
  have hnn : 0 ≤ᵐ[(volume : Measure E).prod (volume : Measure E)] fun xy : E × E ↦
      |continuousRep u xy.1 - continuousRep u xy.2| ^ p /
        (Convex.erayGauge K (xy.1 - xy.2)).toReal ^ α :=
    .of_forall fun _ ↦ div_nonneg (Real.rpow_nonneg (abs_nonneg _) p)
      (Real.rpow_nonneg ENNReal.toReal_nonneg α)
  have hrhs_nn : 0 ≤ ((Module.finrank ℝ E : ℝ) / (p * (1 - s))) *
      Convex.starDualMixedVolume (-(p * s)) K
        (fracLpPolarBody s p (continuousRep u)) :=
    mul_nonneg (div_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (zero_le_one.trans hp) (sub_nonneg.2 hs.2.le)))
      (Convex.starDualMixedVolume_nonneg _ _ _)
  rw [← integral_prod _ hint]
  have hof := ofReal_integral_eq_lintegral_ofReal hint hnn
  rw [lintegral_prod _ hm_of.aemeasurable,
    lintegral_anisoGagliardo_eq_starDualMixedVolume hK hs hp hv1 hg1] at hof
  have h_int_nn : 0 ≤ ∫ xy : E × E,
      |continuousRep u xy.1 - continuousRep u xy.2| ^ p /
        (Convex.erayGauge K (xy.1 - xy.2)).toReal ^ α
      ∂((volume : Measure E).prod (volume : Measure E)) := integral_nonneg_of_ae hnn
  exact (ENNReal.ofReal_eq_ofReal_iff h_int_nn hrhs_nn).1 hof

/-- **Radial representation of the anisotropic Gagliardo energy** for nonzero
$u \in W^{1,1}(E) \cap W^{1,\infty}(E)$:
$$\int_E \int_E \frac{|\widetilde{u}(x) - \widetilde{u}(y)|^p}{\|x - y\|_K^{n + ps}} \, dy \, dx
  = \frac{1}{p(1 - s)} \int_{\mathbb{S}_E} \rho_K(\xi)^{n + ps}
    \rho_{\Pi^{*,s}_p \widetilde{u}}(\xi)^{-ps} \, d\sigma(\xi).$$ -/
theorem integral_anisoGagliardo_eq_integral_erayRadial [Nontrivial E] {K : Set E}
    (hK : Convex.IsBoundedStarBody K) {s p : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hp : 1 ≤ p)
    {u : W1p (volume : Measure E) ⊤ ∞} (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume)
    (hg1 : MemLp (W1p.gradient u : E → E) 1 volume) (hu : u ≠ 0) :
    (∫ x : E, ∫ y : E,
        |continuousRep u x - continuousRep u y| ^ p /
          (Convex.erayGauge K (x - y)).toReal ^ ((Module.finrank ℝ E : ℝ) + p * s)
        ∂(volume : Measure E) ∂(volume : Measure E)) =
      ((1 : ℝ) / (p * (1 - s))) *
        ∫ ξ : sphere (0 : E) 1,
          (Convex.erayRadial K ξ.1).toReal ^ ((Module.finrank ℝ E : ℝ) + p * s) *
            (Convex.erayRadial (fracLpPolarBody s p (continuousRep u)) ξ.1).toReal ^
              (-(p * s)) ∂(volume : Measure E).toSphere := by
  have hL : Convex.IsBoundedStarBody (fracLpPolarBody s p (continuousRep u)) :=
    isBoundedStarBody_fracLpPolarBody hv1 hg1 hu hs hp
  have hn_ne : (Module.finrank ℝ E : ℝ) ≠ 0 := (Nat.cast_pos.2 Module.finrank_pos).ne'
  rw [integral_anisoGagliardo_eq_starDualMixedVolume hK hs hp hv1 hg1,
    Convex.starDualMixedVolume_eq_integral_erayRadial (-(p * s)) hK hL, sub_neg_eq_add]
  field_simp [hn_ne]

/-- **Dilation-to-anisotropic-Hölder identity**: for $s \in (0, 1)$, any bounded star body $K$,
and any $u \in W^{1,\infty}(E)$,
$$\mathrm{dila}_s(K, \Pi^{*,s}_\infty \widetilde{u}) = [\widetilde{u}]_{C^{0,s}_K}.$$ -/
theorem starDilationFactor_fracLinftyPolarBody_eq_anisoHolderSeminorm
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) {K : Set E} (hK : Convex.IsBoundedStarBody K)
    (u : W1p (volume : Measure E) ⊤ ∞) :
    Convex.starDilationFactor s K (fracLinftyPolarBody s (continuousRep u)) =
      Convex.anisoHolderSeminorm s K (continuousRep u) := by
  set f := continuousRep u
  by_cases hnt : Nontrivial E
  · have : Nonempty (sphere (0 : E) 1) := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
    refine le_antisymm ?_ ?_
    · rw [Convex.starDilationFactor_def]
      refine csSup_le (Set.univ_nonempty.image _) ?_
      rintro _ ⟨ξ, -, rfl⟩
      have hξ0 : ξ.1 ≠ 0 := ne_zero_of_mem_sphere ξ.2
      have hgK : 0 < (Convex.erayGauge K ξ.1).toReal := hK.toReal_erayGauge_pos hξ0
      have hgK_s : 0 < (Convex.erayGauge K ξ.1).toReal ^ s := Real.rpow_pos_of_pos hgK s
      dsimp only
      rw [toReal_erayGauge_fracLinftyPolarBody hs.1 f ξ.1, Real.rpow_neg hgK.le,
        inv_mul_le_iff₀ hgK_s, mul_comm, fracLinftyPolarGauge_rpow hs.1.ne' f ξ.1]
      refine csSup_le (Set.univ_nonempty.image _) ?_
      rintro _ ⟨⟨x, t⟩, -, rfl⟩
      rw [div_le_iff₀ (Real.rpow_pos_of_pos t.2 s)]
      have hsub := abs_continuousRep_sub_le_anisoHolderSeminorm u hs hK
        (x + t.1 • ξ.1) x
      rw [add_sub_cancel_left, toReal_erayGauge_smul_pos K t.2 ξ.1,
        Real.mul_rpow t.2.le hgK.le] at hsub
      linarith
    · rw [anisoHolderSeminorm_le_iff u hs hK
        (Convex.starDilationFactor_nonneg s K (fracLinftyPolarBody s f))]
      have hL_star : Convex.IsStarSetBody (fracLinftyPolarBody s f) :=
        Convex.IsStarSetBody.of_gauge (continuous_fracLinftyPolarGauge u hs)
          (fracLinftyPolarGauge_nonneg s f)
          (fun _ hc z ↦ fracLinftyPolarGauge_smul_pos hs.1 f hc z)
      intro x y
      by_cases hxy : x = y
      · subst hxy
        simp [Convex.erayGauge_zero_of_zero_mem hK.zero_mem, Real.zero_rpow hs.1.ne']
      · set t : ℝ := ‖x - y‖
        have ht : 0 < t := norm_pos_iff.2 (sub_ne_zero.2 hxy)
        have hξ_mem : t⁻¹ • (x - y) ∈ sphere (0 : E) 1 := by
          rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg ht.le,
            inv_mul_cancel₀ ht.ne']
        set ξ : sphere (0 : E) 1 := ⟨t⁻¹ • (x - y), hξ_mem⟩
        have hxy_eq : x - y = t • ξ.1 := by
          dsimp [ξ]; rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
        have hx_eq : x = y + t • ξ.1 := by rw [← hxy_eq, add_sub_cancel]
        have hgK : 0 < (Convex.erayGauge K ξ.1).toReal :=
          hK.toReal_erayGauge_pos (ne_zero_of_mem_sphere ξ.2)
        have hq := div_rpow_le_fracLinftyPolarGauge_rpow u hs y ξ.1 ht
        have hdil := Convex.le_starDilationFactor hs.1.le hK hL_star ξ
        rw [toReal_erayGauge_fracLinftyPolarBody hs.1 f ξ.1, Real.rpow_neg hgK.le] at hdil
        have hfp_le : fracLinftyPolarGauge s f ξ.1 ^ s ≤
            Convex.starDilationFactor s K (fracLinftyPolarBody s f) *
              (Convex.erayGauge K ξ.1).toReal ^ s := by
          have hmul := mul_le_mul_of_nonneg_right hdil (Real.rpow_nonneg hgK.le s)
          rwa [mul_right_comm, inv_mul_cancel₀ (Real.rpow_pos_of_pos hgK s).ne', one_mul] at hmul
        have h1 := (div_le_iff₀ (Real.rpow_pos_of_pos ht s)).1 (hq.trans hfp_le)
        rw [hx_eq, add_sub_cancel_left, toReal_erayGauge_smul_pos K ht ξ.1,
          Real.mul_rpow ht.le hgK.le]
        linarith
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have hsph_empty : (Set.univ : Set (sphere (0 : E) 1)) = ∅ := by
      ext ξ
      exact False.elim (ne_zero_of_mem_sphere ξ.2 (Subsingleton.elim ξ.1 0))
    have hpair_empty : (Set.univ : Set {p : E × E // p.1 ≠ p.2}) = ∅ := by
      ext q
      exact False.elim (q.2 (Subsingleton.elim q.1.1 q.1.2))
    rw [Convex.starDilationFactor_def, Convex.anisoHolderSeminorm_def, hsph_empty, hpair_empty,
      image_empty, image_empty]

/-- Spherical supremum representation of `Convex.starDilation K (linftyPolarBody u)`. -/
theorem starDilation_linftyPolarBody_eq_sSup_sphere (K : Set E)
    (u : W1p (volume : Measure E) ⊤ ∞) :
    Convex.starDilation K (linftyPolarBody u) =
      sSup ((fun ξ : sphere (0 : E) 1 ↦
        linftyPolarGauge u ξ.1 / (Convex.erayGauge K ξ.1).toReal) '' Set.univ) := by
  rw [Convex.starDilation_def, Convex.starDilationFactor_def]
  congr 2
  ext ξ
  rw [toReal_erayGauge_linftyPolarBody u ξ.1, Real.rpow_neg_one, Real.rpow_one,
    div_eq_mul_inv, mul_comm]

/-- Anisotropic Gagliardo interpolation upper bound connecting $\widetilde{V}_{-sp}$ to the
$s$-scaled dilation factor and the $p = 1$ anisotropic Gagliardo integral. -/
theorem starDualMixedVolume_neg_mul_fracLpPolarBody_le_anisoGagliardo_one [Nontrivial E]
    {K : Set E} (hK : Convex.IsBoundedStarBody K) {s p : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    (hp : 1 < p) {u : W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume)
    (hg1 : MemLp (W1p.gradient u : E → E) 1 volume) :
    ((Module.finrank ℝ E : ℝ) / (p * (1 - s))) *
        Convex.starDualMixedVolume (-(p * s)) K
          (fracLpPolarBody s p (continuousRep u)) ≤
      Convex.starDilationFactor s K
          (fracLinftyPolarBody s (continuousRep u)) ^ (p - 1) *
        ∫ x : E, ∫ y : E,
          |continuousRep u x - continuousRep u y| /
            (Convex.erayGauge K (x - y)).toReal ^ ((Module.finrank ℝ E : ℝ) + s)
          ∂(volume : Measure E) ∂(volume : Measure E) := by
  set f := continuousRep u
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  set D := Convex.starDilationFactor s K (fracLinftyPolarBody s f)
  have hD_eq : D = Convex.anisoHolderSeminorm s K f :=
    starDilationFactor_fracLinftyPolarBody_eq_anisoHolderSeminorm hs hK u
  have hD_nn : 0 ≤ D := Convex.starDilationFactor_nonneg s K _
  have hint_p := integrable_anisoGagliardo hK hs hp.le hv1 hg1
  have hint_1 := integrable_anisoGagliardo hK hs le_rfl hv1 hg1
  have hp1_congr : (fun xy : E × E ↦ |f xy.1 - f xy.2| ^ (1 : ℝ) /
        (Convex.erayGauge K (xy.1 - xy.2)).toReal ^ (n + 1 * s)) =
      fun xy : E × E ↦ |f xy.1 - f xy.2| / (Convex.erayGauge K (xy.1 - xy.2)).toReal ^ (n + s) := by
    ext xy; rw [Real.rpow_one, one_mul]
  rw [hp1_congr] at hint_1
  rw [← integral_anisoGagliardo_eq_starDualMixedVolume hK hs hp.le hv1 hg1,
    ← integral_prod _ hint_p, ← integral_prod _ hint_1, ← integral_const_mul]
  refine integral_mono hint_p (hint_1.const_mul _) fun xy ↦ ?_
  dsimp only
  by_cases hxy : xy.1 = xy.2
  · rw [hxy, sub_self, abs_zero, Real.zero_rpow (zero_lt_one.trans hp).ne', zero_div, zero_div,
      mul_zero]
  · have hgK : 0 < (Convex.erayGauge K (xy.1 - xy.2)).toReal :=
      hK.toReal_erayGauge_pos (sub_ne_zero.2 hxy)
    have hholder : |f xy.1 - f xy.2| ≤ D * (Convex.erayGauge K (xy.1 - xy.2)).toReal ^ s := by
      rw [hD_eq]
      exact abs_continuousRep_sub_le_anisoHolderSeminorm u hs hK xy.1 xy.2
    have hpow : |f xy.1 - f xy.2| ^ (p - 1) ≤
        D ^ (p - 1) * (Convex.erayGauge K (xy.1 - xy.2)).toReal ^ (s * (p - 1)) := by
      calc |f xy.1 - f xy.2| ^ (p - 1)
          ≤ (D * (Convex.erayGauge K (xy.1 - xy.2)).toReal ^ s) ^ (p - 1) :=
            Real.rpow_le_rpow (abs_nonneg _) hholder (sub_nonneg.2 hp.le)
        _ = D ^ (p - 1) * (Convex.erayGauge K (xy.1 - xy.2)).toReal ^ (s * (p - 1)) := by
            rw [Real.mul_rpow hD_nn (Real.rpow_nonneg hgK.le s), ← Real.rpow_mul hgK.le]
    have hsplit_num : |f xy.1 - f xy.2| ^ p =
        |f xy.1 - f xy.2| ^ (p - 1) * |f xy.1 - f xy.2| := by
      calc |f xy.1 - f xy.2| ^ p = |f xy.1 - f xy.2| ^ ((p - 1) + 1) := by congr 1; ring
        _ = _ := Real.rpow_add_one' (abs_nonneg _) (by linarith)
    have hsplit_den : (Convex.erayGauge K (xy.1 - xy.2)).toReal ^ (n + p * s) =
        (Convex.erayGauge K (xy.1 - xy.2)).toReal ^ (s * (p - 1)) *
          (Convex.erayGauge K (xy.1 - xy.2)).toReal ^ (n + s) := by
      rw [← Real.rpow_add hgK]; congr 1; ring
    have hgs_pos : 0 < (Convex.erayGauge K (xy.1 - xy.2)).toReal ^ (s * (p - 1)) :=
      Real.rpow_pos_of_pos hgK _
    rw [hsplit_num, hsplit_den]
    calc (|f xy.1 - f xy.2| ^ (p - 1) * |f xy.1 - f xy.2|) /
            ((Convex.erayGauge K (xy.1 - xy.2)).toReal ^ (s * (p - 1)) *
              (Convex.erayGauge K (xy.1 - xy.2)).toReal ^ (n + s))
        ≤ (D ^ (p - 1) * (Convex.erayGauge K (xy.1 - xy.2)).toReal ^ (s * (p - 1)) *
            |f xy.1 - f xy.2|) /
            ((Convex.erayGauge K (xy.1 - xy.2)).toReal ^ (s * (p - 1)) *
              (Convex.erayGauge K (xy.1 - xy.2)).toReal ^ (n + s)) := by
          refine div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hpow (abs_nonneg _)) ?_
          exact mul_nonneg hgs_pos.le (Real.rpow_nonneg hgK.le _)
      _ = D ^ (p - 1) * (|f xy.1 - f xy.2| /
            (Convex.erayGauge K (xy.1 - xy.2)).toReal ^ (n + s)) := by
          field_simp [hgs_pos.ne', (Real.rpow_pos_of_pos hgK (n + s)).ne']

end Identities

/-- **Counterexample to the unscaled middle equality in Remark 3.2**: on
`EuclideanSpace ℝ (Fin 2)` with `K = closedBall 0 1`, radial tent `u`
(`continuousRep u x = max (1 - ‖x‖) 0`), `s = 1 / 2`, and `p = 4` (`p * (1 - s) = 2 ≠ 1`), both
outer expressions in Remark 3.2 equal half the unscaled sphere integral and are strictly smaller
than it. -/
theorem exists_counterexample_remark_3_2_fin2 :
    ∃ (u : W1p (volume : Measure (EuclideanSpace ℝ (Fin 2))) ⊤ ∞)
      (K : Set (EuclideanSpace ℝ (Fin 2))) (s p : ℝ),
      s ∈ Set.Ioo (0 : ℝ) 1 ∧ 1 < p ∧ p * (1 - s) ≠ 1 ∧ Convex.IsBoundedStarBody K ∧
      MemLp (W1p.value u : EuclideanSpace ℝ (Fin 2) → ℝ) 1 volume ∧
      MemLp (W1p.gradient u :
        EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) 1 volume ∧ u ≠ 0 ∧
      let E2 := EuclideanSpace ℝ (Fin 2)
      let G := ∫ x : E2, ∫ y : E2, |continuousRep u x - continuousRep u y| ^ p /
        (Convex.erayGauge K (x - y)).toReal ^ ((Module.finrank ℝ E2 : ℝ) + p * s)
        ∂(volume : Measure E2) ∂(volume : Measure E2)
      let V := ((Module.finrank ℝ E2 : ℝ) / (p * (1 - s))) *
        Convex.starDualMixedVolume (-(p * s)) K (fracLpPolarBody s p (continuousRep u))
      let S := ∫ ξ : sphere (0 : E2) 1,
        (Convex.erayRadial K ξ.1).toReal ^ ((Module.finrank ℝ E2 : ℝ) + p * s) *
          (Convex.erayRadial (fracLpPolarBody s p (continuousRep u)) ξ.1).toReal ^ (-(p * s))
        ∂(volume : Measure E2).toSphere
      0 < G ∧ G = V ∧ G = ((1 : ℝ) / (p * (1 - s))) * S ∧ G < S := by
  have : Nontrivial (EuclideanSpace ℝ (Fin 2)) :=
    Module.nontrivial_of_finrank_pos (by simp : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))
  let E2 := EuclideanSpace ℝ (Fin 2)
  obtain ⟨u, _, hv1, hg1, h0⟩ := exists_tent_w1p_top_memLp_one
  have hu : u ≠ 0 := fun h ↦ by rw [h, continuousRep_zero, Pi.zero_apply] at h0; norm_num at h0
  let K : Set E2 := closedBall 0 1
  have hK : Convex.IsBoundedStarBody K := Convex.isBoundedStarBody_closedBall zero_lt_one
  have hs : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have hp : (1 : ℝ) < 4 := by norm_num
  have hps : (4 : ℝ) * (1 - 1 / 2) = 2 := by norm_num
  let G := ∫ x : E2, ∫ y : E2, |continuousRep u x - continuousRep u y| ^ (4 : ℝ) /
    (Convex.erayGauge K (x - y)).toReal ^ ((Module.finrank ℝ E2 : ℝ) + 4 * (1 / 2))
    ∂(volume : Measure E2) ∂(volume : Measure E2)
  let S := ∫ ξ : sphere (0 : E2) 1,
    (Convex.erayRadial K ξ.1).toReal ^ ((Module.finrank ℝ E2 : ℝ) + 4 * (1 / 2)) *
      (Convex.erayRadial (fracLpPolarBody (1 / 2) 4 (continuousRep u)) ξ.1).toReal ^
        (-((4 : ℝ) * (1 / 2))) ∂(volume : Measure E2).toSphere
  have hG_V : G = ((Module.finrank ℝ E2 : ℝ) / ((4 : ℝ) * (1 - 1 / 2))) *
      Convex.starDualMixedVolume (-((4 : ℝ) * (1 / 2))) K
        (fracLpPolarBody (1 / 2) 4 (continuousRep u)) :=
    integral_anisoGagliardo_eq_starDualMixedVolume hK hs hp.le hv1 hg1
  have hG_S : G = ((1 : ℝ) / ((4 : ℝ) * (1 - 1 / 2))) * S :=
    integral_anisoGagliardo_eq_integral_erayRadial hK hs hp.le hv1 hg1 hu
  have hdmv_pos : 0 < Convex.starDualMixedVolume (-((4 : ℝ) * (1 / 2))) K
      (fracLpPolarBody (1 / 2) 4 (continuousRep u)) :=
    Convex.starDualMixedVolume_pos _ hK (isBoundedStarBody_fracLpPolarBody hv1 hg1 hu hs hp.le)
  have hG_pos : 0 < G := hG_V ▸ mul_pos (div_pos (Nat.cast_pos.2 Module.finrank_pos) (by linarith))
    hdmv_pos
  have hG_lt_S : G < S := by rw [hps, one_div] at hG_S; linarith
  exact ⟨u, K, 1 / 2, 4, hs, hp, by linarith, hK, hv1, hg1, hu, hG_pos, hG_V, hG_S, hG_lt_S⟩

/-! ### 2. Uniform Spherical Gauge Convergence and Volume Asymptotics -/

section UniformSphereToolkit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private lemma bound_of_sphere_homog {G : E → ℝ} {C α β : ℝ}
    (_hC : 0 ≤ C) (hα : 0 < α) (hαβ : α ≤ β) (h0 : G 0 = 0) (hnn : ∀ x, 0 ≤ G x)
    (hhom : ∀ c : ℝ, 0 < c → ∀ x : E, G (c • x) = c ^ β * G x)
    (hsph : ∀ u : sphere (0 : E) 1, G u.1 ≤ C) {δ : E} (hδ1 : ‖δ‖ ≤ 1) :
    G δ ≤ C * ‖δ‖ ^ α := by
  by_cases hδ : δ = 0
  · subst hδ; rw [h0, norm_zero, Real.zero_rpow hα.ne', mul_zero]
  · have hn : 0 < ‖δ‖ := norm_pos_iff.2 hδ
    have hmem : ‖δ‖⁻¹ • δ ∈ sphere (0 : E) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    have hsm := hhom ‖δ‖ hn (‖δ‖⁻¹ • δ)
    rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul] at hsm
    calc G δ = ‖δ‖ ^ β * G (‖δ‖⁻¹ • δ) := hsm
      _ ≤ ‖δ‖ ^ α * C :=
          mul_le_mul (Real.rpow_le_rpow_of_exponent_ge hn hδ1 hαβ) (hsph ⟨_, hmem⟩)
            (hnn _) (Real.rpow_nonneg hn.le α)
      _ = C * ‖δ‖ ^ α := mul_comm _ _

theorem tendstoUniformly_sphere_of_subadd_bound {ι : Type*} {l : Filter ι}
    {G : ι → E → ℝ} {g : sphere (0 : E) 1 → ℝ} {A : Set ι} (hA : A ∈ l)
    (hg : Continuous g)
    (hpt : ∀ ξ : sphere (0 : E) 1, Tendsto (fun i ↦ G i ξ.1) l (𝓝 (g ξ)))
    {C α : ℝ} (hC : 0 ≤ C) (hα : 0 < α)
    (hsub : ∀ i ∈ A, ∀ x y : E, G i (x + y) ≤ G i x + G i y)
    (hbnd : ∀ i ∈ A, ∀ δ : E, ‖δ‖ ≤ 1 → G i δ ≤ C * ‖δ‖ ^ α) :
    TendstoUniformly (fun i (ξ : sphere (0 : E) 1) ↦ G i ξ.1) g l := by
  classical
  set F' : ι → sphere (0 : E) 1 → ℝ := fun i ξ ↦ if i ∈ A then G i ξ.1 else g ξ
  have hequi : EquicontinuousOn F' Set.univ := by
    intro ξ _
    rw [equicontinuousWithinAt_univ, Metric.equicontinuousAt_iff]
    intro ε hε
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.1 hg.continuousAt ε hε
    have hC1 : 0 < C + 1 := by linarith
    set δ₂ : ℝ := min 1 ((ε / (C + 1)) ^ (1 / α))
    have hδ₂_pos : 0 < δ₂ := lt_min zero_lt_one (Real.rpow_pos_of_pos (div_pos hε hC1) _)
    refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun η hη i ↦ ?_⟩
    dsimp [F']
    split_ifs with hi
    · have hd_eq : ‖ξ.1 - η.1‖ = dist η ξ := by
        rw [Subtype.dist_eq, dist_eq_norm, norm_sub_rev]
      have hd_lt2 : ‖ξ.1 - η.1‖ < δ₂ := hd_eq ▸ hη.trans_le (min_le_right _ _)
      have hd_le1 : ‖ξ.1 - η.1‖ ≤ 1 := hd_lt2.le.trans (min_le_left _ _)
      have hrpow : ‖ξ.1 - η.1‖ ^ α < ε / (C + 1) := by
        have h1 := Real.rpow_lt_rpow (norm_nonneg _) (hd_lt2.trans_le (min_le_right _ _)) hα
        rwa [← Real.rpow_mul (div_nonneg hε.le hC1.le), one_div_mul_cancel hα.ne',
          Real.rpow_one] at h1
      have hhold : |G i ξ.1 - G i η.1| ≤ C * ‖ξ.1 - η.1‖ ^ α := by
        rw [abs_le]
        have h1 := (sub_add_cancel ξ.1 η.1 ▸ hsub i hi (ξ.1 - η.1) η.1).trans
          (add_le_add (hbnd i hi (ξ.1 - η.1) hd_le1) le_rfl)
        have h2 := (sub_add_cancel η.1 ξ.1 ▸ hsub i hi (η.1 - ξ.1) ξ.1).trans
          (add_le_add (norm_sub_rev ξ.1 η.1 ▸
            hbnd i hi (η.1 - ξ.1) (norm_sub_rev ξ.1 η.1 ▸ hd_le1)) le_rfl)
        exact ⟨by linarith, by linarith⟩
      rw [Real.dist_eq]
      calc |G i ξ.1 - G i η.1|
          ≤ C * ‖ξ.1 - η.1‖ ^ α := hhold
        _ ≤ (C + 1) * ‖ξ.1 - η.1‖ ^ α :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (norm_nonneg _) α)
        _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left hrpow hC1
        _ = ε := mul_div_cancel₀ ε hC1.ne'
    · rw [dist_comm]
      exact hδ₁ (hη.trans_le (min_le_left _ _))
  have : CompactSpace (sphere (0 : E) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have hA_ev : ∀ᶠ i in l, i ∈ A := Filter.eventually_mem_set.2 hA
  have hpt' : ∀ ξ ∈ (Set.univ : Set (sphere (0 : E) 1)),
      Tendsto (fun i ↦ F' i ξ) l (𝓝 (g ξ)) := fun ξ _ ↦
    (hpt ξ).congr' (hA_ev.mono fun i hi ↦ (ite_eq_left_iff.2 fun h ↦ absurd hi h).symm)
  rw [← tendstoUniformlyOn_univ]
  exact (hequi.tendstoUniformlyOn_of_tendsto isCompact_univ hpt').congr
    (hA_ev.mono fun i hi _ _ ↦ ite_eq_left_iff.2 fun h ↦ absurd hi h)

theorem tendstoUniformly_mul_sphere {ι : Type*} {l : Filter ι}
    {F G : ι → sphere (0 : E) 1 → ℝ} {f g : sphere (0 : E) 1 → ℝ}
    (hf_cont : Continuous f) (hg_cont : Continuous g)
    (hF : TendstoUniformly F f l) (hG : TendstoUniformly G g l) :
    TendstoUniformly (fun i ξ ↦ F i ξ * G i ξ) (fun ξ ↦ f ξ * g ξ) l := by
  have : CompactSpace (sphere (0 : E) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  obtain ⟨Cf, hCf⟩ := (isCompact_univ.image hf_cont.norm).bddAbove
  obtain ⟨Cg, hCg⟩ := (isCompact_univ.image hg_cont.norm).bddAbove
  set M : ℝ := max (max Cf Cg) 1 + 1
  have hM_pos : 0 < M := by positivity
  have h3M : 0 < 3 * M := by positivity
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [Metric.tendstoUniformly_iff.1 hF 1 zero_lt_one,
    Metric.tendstoUniformly_iff.1 hF (ε / (3 * M)) (div_pos hε h3M),
    Metric.tendstoUniformly_iff.1 hG (ε / (3 * M)) (div_pos hε h3M)] with i hi1 hiF hiG ξ
  have hf_le : |f ξ| ≤ Cf := hCf ⟨ξ, mem_univ ξ, rfl⟩
  have hg_le : |g ξ| ≤ Cg := hCg ⟨ξ, mem_univ ξ, rfl⟩
  have hCf_le : Cf ≤ max (max Cf Cg) 1 := (le_max_left _ _).trans (le_max_left _ _)
  have hCg_le : Cg ≤ max (max Cf Cg) 1 := (le_max_right _ _).trans (le_max_left _ _)
  have hFi_le : |F i ξ| ≤ M := by
    have hd := hi1 ξ; rw [Real.dist_eq, abs_sub_comm] at hd
    have htri := abs_sub_abs_le_abs_sub (F i ξ) (f ξ)
    dsimp [M]; linarith
  have hgi_le : |g ξ| ≤ M := by dsimp [M]; linarith
  have hdF := hiF ξ; rw [Real.dist_eq, abs_sub_comm] at hdF
  have hdG := hiG ξ; rw [Real.dist_eq, abs_sub_comm] at hdG
  rw [Real.dist_eq, abs_sub_comm]
  calc |F i ξ * G i ξ - f ξ * g ξ|
      = |F i ξ * (G i ξ - g ξ) + (F i ξ - f ξ) * g ξ| := by ring_nf
    _ ≤ |F i ξ| * |G i ξ - g ξ| + |F i ξ - f ξ| * |g ξ| := by
        simpa only [abs_mul] using abs_add_le (F i ξ * (G i ξ - g ξ)) ((F i ξ - f ξ) * g ξ)
    _ ≤ M * (ε / (3 * M)) + (ε / (3 * M)) * M :=
        add_le_add (mul_le_mul hFi_le hdG.le (abs_nonneg _) hM_pos.le)
          (mul_le_mul hdF.le hgi_le (abs_nonneg _) (div_nonneg hε.le h3M.le))
    _ < ε := by
        have hsum : M * (ε / (3 * M)) + (ε / (3 * M)) * M = 2 * ε / 3 := by
          field_simp [hM_pos.ne']; ring
        linarith

theorem tendsto_sSup_sphere_of_tendstoUniformly [Nontrivial E] {ι : Type*} {l : Filter ι}
    {Ψ : ι → sphere (0 : E) 1 → ℝ} {ψ : sphere (0 : E) 1 → ℝ}
    (hΨ_cont : ∀ᶠ i in l, Continuous (Ψ i)) (hψ_cont : Continuous ψ)
    (hunif : TendstoUniformly Ψ ψ l) :
    Tendsto (fun i ↦ sSup (Ψ i '' Set.univ)) l (𝓝 (sSup (ψ '' Set.univ))) := by
  have : CompactSpace (sphere (0 : E) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have : Nonempty (sphere (0 : E) 1) := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  have hψ_bdd : BddAbove (ψ '' Set.univ) := (isCompact_univ.image hψ_cont).bddAbove
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  filter_upwards [hΨ_cont, Metric.tendstoUniformly_iff.1 hunif (ε / 2) (half_pos hε)]
    with i hi_cont hi_dist
  have hi_bdd : BddAbove (Ψ i '' Set.univ) := (isCompact_univ.image hi_cont).bddAbove
  have h1 : sSup (Ψ i '' Set.univ) ≤ sSup (ψ '' Set.univ) + ε / 2 :=
    csSup_le (Set.univ_nonempty.image _) fun _ ⟨ξ, _, h⟩ ↦ by
      subst h
      have hd := hi_dist ξ; rw [Real.dist_eq, abs_lt] at hd
      linarith [le_csSup hψ_bdd ⟨ξ, mem_univ ξ, rfl⟩]
  have h2 : sSup (ψ '' Set.univ) ≤ sSup (Ψ i '' Set.univ) + ε / 2 :=
    csSup_le (Set.univ_nonempty.image _) fun _ ⟨ξ, _, h⟩ ↦ by
      subst h
      have hd := hi_dist ξ; rw [Real.dist_eq, abs_lt] at hd
      linarith [le_csSup hi_bdd ⟨ξ, mem_univ ξ, rfl⟩]
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

end UniformSphereToolkit

section VolumeAndGaugeConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem tendstoUniformly_lpPolarGauge_sphere_atTop
    {u : W1p (volume : Measure E) ⊤ ∞}
    (hg1 : MemLp (W1p.gradient u : E → E) 1 volume) :
    TendstoUniformly (fun (p : ℝ) (ξ : sphere (0 : E) 1) ↦ lpPolarGauge p u ξ.1)
      (fun ξ ↦ linftyPolarGauge u ξ.1) atTop := by
  set C : ℝ := (eLpNorm (W1p.gradient u : E → E) ⊤ volume).toReal +
    (eLpNorm (W1p.gradient u : E → E) 1 volume).toReal
  have hC : 0 ≤ C := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  refine tendstoUniformly_sphere_of_subadd_bound (Ioi_mem_atTop (1 : ℝ))
    ((continuous_linftyPolarGauge u).comp continuous_subtype_val)
    (tendsto_lpPolarGauge_sphere_atTop hg1) hC zero_lt_one
    (fun _ hp ↦ lpPolarGauge_add_le hg1 hp.le) fun p hp δ hδ1 ↦
      bound_of_sphere_homog hC zero_lt_one le_rfl
        (lpPolarGauge_zero (zero_lt_one.trans hp).ne' u) (lpPolarGauge_nonneg p u)
        (fun c hc x ↦ by
          rw [Real.rpow_one]
          exact lpPolarGauge_smul_pos (zero_lt_one.trans hp) u hc x)
        (lpPolarGauge_le_add hg1 hp) hδ1

theorem exists_uniform_lower_bound_lpPolarGauge [Nontrivial E]
    {u : W1p (volume : Measure E) ⊤ ∞} (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume)
    (hg1 : MemLp (W1p.gradient u : E → E) 1 volume) (hu : u ≠ 0) :
    ∃ c₀ > 0, ∃ p₀ > 1, ∀ p ≥ p₀, ∀ ξ : sphere (0 : E) 1, c₀ ≤ lpPolarGauge p u ξ.1 := by
  have : CompactSpace (sphere (0 : E) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have hne : (Set.univ : Set (sphere (0 : E) 1)).Nonempty :=
    @Set.univ_nonempty _ (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  have hcont : Continuous fun ξ : sphere (0 : E) 1 ↦ linftyPolarGauge u ξ.1 :=
    (continuous_linftyPolarGauge u).comp continuous_subtype_val
  obtain ⟨ξ₀, -, hmin⟩ := isCompact_univ.exists_isMinOn hne hcont.continuousOn
  set m : ℝ := linftyPolarGauge u ξ₀.1
  have hm : 0 < m := linftyPolarGauge_pos_of_mem_sphere hv1 hu ξ₀
  obtain ⟨P, hP⟩ := (Metric.tendstoUniformly_iff.1
    (tendstoUniformly_lpPolarGauge_sphere_atTop hg1) (m / 2) (half_pos hm)).exists_forall_of_atTop
  refine ⟨m / 2, half_pos hm, max P 2, lt_of_lt_of_le one_lt_two (le_max_right _ _),
    fun p hp ξ ↦ ?_⟩
  have hd := hP p ((le_max_left _ _).trans hp) ξ
  rw [Real.dist_eq, abs_lt] at hd
  have hle : m ≤ linftyPolarGauge u ξ.1 := hmin (mem_univ ξ)
  linarith

private lemma fracLpPolarGauge_rpow_s_add_le {u : W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume)
    (hg1 : MemLp (W1p.gradient u : E → E) 1 volume)
    {s p : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hp : 1 ≤ p) (ξ η : E) :
    fracLpPolarGauge s p (continuousRep u) (ξ + η) ^ s ≤
      fracLpPolarGauge s p (continuousRep u) ξ ^ s +
        fracLpPolarGauge s p (continuousRep u) η ^ s := by
  set f := continuousRep u
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hp1s : 0 < p * (1 - s) := mul_pos hp0 (sub_pos.2 hs.2)
  have hp_enn : 1 ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  set μ_t : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioi 0)
  set ν : Measure (ℝ × E) := μ_t.prod (volume : Measure E)
  set w : ℝ → ℝ := fun t ↦ (p * (1 - s) * t ^ (-(p * s) - 1)) ^ (1 / p)
  have hw_m : Measurable w := (measurable_const.mul (measurable_id.pow_const _)).pow_const _
  have hf_m : Measurable f := (continuous_continuousRep u).measurable
  set Φ : E → ℝ × E → ℝ := fun δ tx ↦ w tx.1 * (f (tx.2 + tx.1 • δ) - f tx.2)
  have hΦ_m : ∀ δ : E, Measurable (Φ δ) := fun δ ↦ (hw_m.comp measurable_fst).mul
      ((hf_m.comp (measurable_snd.add (measurable_fst.smul_const δ))).sub
        (hf_m.comp measurable_snd))
  have hf_p : MemLp f (ENNReal.ofReal p) volume := memLp_continuousRep_of_one u hv1 hp_enn
  have hint_x : ∀ (δ : E) (t : ℝ), Integrable (fun x : E ↦ |f (x + t • δ) - f x| ^ p) volume :=
    fun δ t ↦ by
      have hd := (hf_p.comp_measurePreserving (measurePreserving_add_right volume (t • δ))).sub hf_p
      have hi := hd.integrable_norm_rpow (by positivity) ENNReal.ofReal_ne_top
      simp only [ENNReal.toReal_ofReal hp0.le, Real.norm_eq_abs] at hi
      exact hi.congr (.of_forall fun _ ↦ rfl)
  have hlint_eq : ∀ δ : E,
      ∫⁻ tx : ℝ × E, ‖Φ δ tx‖ₑ ^ p ∂ν =
        ENNReal.ofReal (fracLpPolarGauge s p f δ ^ (p * s)) := fun δ ↦ by
    have hm_enorm : Measurable fun tx : ℝ × E ↦ ‖Φ δ tx‖ₑ ^ p := ((hΦ_m δ).eNorm).pow_const p
    rw [lintegral_prod _ hm_enorm.aemeasurable]
    have hcongr_t : ∀ᵐ t ∂μ_t,
        (∫⁻ x : E, ‖Φ δ (t, x)‖ₑ ^ p ∂(volume : Measure E)) =
          ENNReal.ofReal (p * (1 - s) * (t ^ (-(p * s) - 1) *
            ∫ x : E, |f (x + t • δ) - f x| ^ p ∂(volume : Measure E))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht_pos : 0 < t := ht
      have hc_nn : 0 ≤ p * (1 - s) * t ^ (-(p * s) - 1) :=
        mul_nonneg hp1s.le (Real.rpow_nonneg ht_pos.le _)
      have hw_nn : 0 ≤ w t := Real.rpow_nonneg hc_nn (1 / p)
      have hw_p : w t ^ p = p * (1 - s) * t ^ (-(p * s) - 1) := by
        dsimp [w]
        rw [← Real.rpow_mul hc_nn, one_div_mul_cancel hp0.ne', Real.rpow_one]
      have hx_pt : ∀ x : E,
          ‖Φ δ (t, x)‖ₑ ^ p =
            ENNReal.ofReal (w t ^ p) * ENNReal.ofReal (|f (x + t • δ) - f x| ^ p) := fun x ↦ by
        dsimp [Φ]
        rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_nonneg hw_nn,
          ← ENNReal.ofReal_rpow_of_nonneg hw_nn hp0.le,
          ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le,
          ← ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
          ← ENNReal.ofReal_mul hw_nn]
      simp_rw [hx_pt]
      have hm_x : Measurable fun x : E ↦ ENNReal.ofReal (|f (x + t • δ) - f x| ^ p) :=
        ENNReal.measurable_ofReal.comp
          ((continuous_abs.measurable.comp
            ((hf_m.comp (measurable_id.add_const _)).sub hf_m)).pow_const p)
      rw [lintegral_const_mul _ hm_x,
        ← ofReal_integral_eq_lintegral_ofReal (hint_x δ t)
          (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p),
        hw_p, ← ENNReal.ofReal_mul hc_nn, mul_assoc]
    rw [lintegral_congr_ae hcongr_t]
    have hint_Ioi :=
      (integrableOn_Ioi_rpow_mul_integral_abs_sub_rpow u hv1 hg1 δ hp hs).const_mul
        (p * (1 - s))
    rw [← ofReal_integral_eq_lintegral_ofReal hint_Ioi
      ((ae_restrict_mem measurableSet_Ioi).mono fun _ ht ↦
        mul_nonneg hp1s.le (mul_nonneg (Real.rpow_nonneg ht.out.le _)
          (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p))),
      integral_const_mul, ← fracLpPolarGauge_rpow hs hp0 f δ]
  have hel_eq : ∀ δ : E,
      eLpNorm (Φ δ) (ENNReal.ofReal p) ν =
        ENNReal.ofReal (fracLpPolarGauge s p f δ ^ s) := fun δ ↦ by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hp0).ne'
      ENNReal.ofReal_ne_top (hΦ_m δ).aestronglyMeasurable,
      ENNReal.toReal_ofReal hp0.le, hlint_eq δ,
      ← ENNReal.ofReal_rpow_of_nonneg (fracLpPolarGauge_nonneg hs.2.le hp0.le f δ)
        (mul_nonneg hp0.le hs.1.le),
      ← ENNReal.ofReal_rpow_of_nonneg (fracLpPolarGauge_nonneg hs.2.le hp0.le f δ) hs.1.le,
      ← ENNReal.rpow_mul, show p * s * (1 / p) = s by field_simp [hp0.ne']]
  set Ψ : ℝ × E → ℝ := fun tx ↦ Φ ξ (tx.1, tx.2 + tx.1 • η)
  have hΨ_m : Measurable Ψ :=
    (hΦ_m ξ).comp (measurable_fst.prodMk (measurable_snd.add (measurable_fst.smul_const η)))
  have hΨ_el : eLpNorm Ψ (ENNReal.ofReal p) ν = eLpNorm (Φ ξ) (ENNReal.ofReal p) ν := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hp0).ne'
      ENNReal.ofReal_ne_top hΨ_m.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hp0).ne'
        ENNReal.ofReal_ne_top (hΦ_m ξ).aestronglyMeasurable]
    congr 1
    rw [lintegral_prod _ (hΨ_m.eNorm.pow_const _).aemeasurable,
      lintegral_prod _ ((hΦ_m ξ).eNorm.pow_const _).aemeasurable]
    refine lintegral_congr fun t ↦ ?_
    dsimp [Ψ]
    exact lintegral_add_right_eq_self
      (fun x : E ↦ ‖Φ ξ (t, x)‖ₑ ^ (ENNReal.ofReal p).toReal) (t • η)
  have hsum : Φ (ξ + η) = Ψ + Φ η := by
    ext ⟨t, x⟩
    dsimp [Φ, Ψ]
    have hsh : x + t • (ξ + η) = (x + t • η) + t • ξ := by
      rw [smul_add, ← add_assoc, add_right_comm]
    rw [hsh]; ring
  have hle : eLpNorm (Φ (ξ + η)) (ENNReal.ofReal p) ν ≤
      ENNReal.ofReal (fracLpPolarGauge s p f ξ ^ s) +
        ENNReal.ofReal (fracLpPolarGauge s p f η ^ s) := by
    rw [hsum, ← hel_eq ξ, ← hel_eq η, ← hΨ_el]
    exact eLpNorm_add_le hp_enn
  rw [hel_eq (ξ + η),
    ← ENNReal.ofReal_add (Real.rpow_nonneg (fracLpPolarGauge_nonneg hs.2.le hp0.le f ξ) s)
      (Real.rpow_nonneg (fracLpPolarGauge_nonneg hs.2.le hp0.le f η) s)] at hle
  exact (ENNReal.ofReal_le_ofReal_iff
    (add_nonneg (Real.rpow_nonneg (fracLpPolarGauge_nonneg hs.2.le hp0.le f ξ) s)
      (Real.rpow_nonneg (fracLpPolarGauge_nonneg hs.2.le hp0.le f η) s))).1 hle

theorem tendstoUniformly_fracLpPolarGauge_rpow_atTop
    {u : W1p (volume : Measure E) ⊤ ∞} (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume)
    (hg1 : MemLp (W1p.gradient u : E → E) 1 volume)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    TendstoUniformly
      (fun (p : ℝ) (ξ : sphere (0 : E) 1) ↦
        fracLpPolarGauge s p (continuousRep u) ξ.1 ^ s)
      (fun ξ ↦ fracLinftyPolarGauge s (continuousRep u) ξ.1 ^ s) atTop := by
  set f := continuousRep u
  obtain ⟨M, hM_pos, p₀, hp₀, hub⟩ := exists_uniform_upper_bound_fracLpPolarGauge hv1 hg1 hs
  refine tendstoUniformly_sphere_of_subadd_bound (Ici_mem_atTop p₀)
    (((continuous_fracLinftyPolarGauge u hs).comp continuous_subtype_val).rpow_const
      fun _ ↦ Or.inr hs.1.le)
    (fun ξ ↦ (tendsto_fracLpPolarGauge_sphere_atTop hv1 hg1 hs ξ).rpow_const (Or.inr hs.1.le))
    (Real.rpow_nonneg hM_pos.le s) hs.1
    (fun _ hp ↦ fracLpPolarGauge_rpow_s_add_le hv1 hg1 hs (hp₀.le.trans hp))
    fun p hp δ hδ1 ↦ by
      have hp0 : 0 < p := zero_lt_one.trans (hp₀.trans_le hp)
      exact bound_of_sphere_homog (Real.rpow_nonneg hM_pos.le s) hs.1 le_rfl
        (by simp [fracLpPolarGauge_zero hs.1.ne' hp0.ne', Real.zero_rpow hs.1.ne'])
        (fun x ↦ Real.rpow_nonneg (fracLpPolarGauge_nonneg hs.2.le hp0.le f x) s)
        (fun c hc x ↦ by
          rw [fracLpPolarGauge_smul_pos hs hp0 f hc x,
            Real.mul_rpow hc.le (fracLpPolarGauge_nonneg hs.2.le hp0.le f x)])
        (fun u₀ ↦ Real.rpow_le_rpow (fracLpPolarGauge_nonneg hs.2.le hp0.le f u₀.1)
          (hub p hp u₀) hs.1.le) hδ1

theorem tendstoUniformly_fracLinftyPolarGauge_rpow_nhdsLT_one
    (u : W1p (volume : Measure E) ⊤ ∞) :
    TendstoUniformly
      (fun (s : ℝ) (ξ : sphere (0 : E) 1) ↦
        fracLinftyPolarGauge s (continuousRep u) ξ.1 ^ s)
      (fun ξ ↦ linftyPolarGauge u ξ.1) (𝓝[<] 1) := by
  set f := continuousRep u
  obtain ⟨M, hM_pos, hM, _⟩ := exists_holder_and_fracLinftyPolarGauge_bound u
  refine tendstoUniformly_sphere_of_subadd_bound
    (Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1))
    ((continuous_linftyPolarGauge u).comp continuous_subtype_val)
    (fun ξ ↦ tendsto_rpow_id_nhdsLT_one (.of_forall fun s ↦ fracLinftyPolarGauge_nonneg s f ξ.1)
      (tendsto_fracLinftyPolarGauge_sphere_nhdsLT_one u ξ))
    hM_pos.le (by norm_num : (0 : ℝ) < 1 / 2)
    (fun _ hs ↦ fracLinftyPolarGauge_rpow_add_le u ⟨by linarith [hs.1], hs.2⟩)
    fun s hs δ hδ1 ↦ by
      have hs01 : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
      exact bound_of_sphere_homog hM_pos.le (by norm_num) hs.1.le
        (by simp [fracLinftyPolarGauge_zero hs01.1.ne', Real.zero_rpow hs01.1.ne'])
        (fun x ↦ Real.rpow_nonneg (fracLinftyPolarGauge_nonneg s f x) s)
        (fun c hc x ↦ by
          rw [fracLinftyPolarGauge_smul_pos hs01.1 f hc x,
            Real.mul_rpow hc.le (fracLinftyPolarGauge_nonneg s f x)])
        (fun u₀ ↦ by
          rw [fracLinftyPolarGauge_rpow hs01.1.ne']
          refine csSup_le (Set.univ_nonempty.image _) ?_
          rintro _ ⟨⟨x, t⟩, -, rfl⟩
          have hq := hM (x + t.1 • u₀.1) x s hs01
          rw [add_sub_cancel_left, norm_smul, mem_sphere_zero_iff_norm.1 u₀.2, mul_one,
            Real.norm_of_nonneg t.2.le] at hq
          exact (div_le_iff₀ (Real.rpow_pos_of_pos t.2 s)).2 hq) hδ1

theorem tendstoUniformly_fracLpPolarGauge_rpow_nhdsLT_one
    {u : W1p (volume : Measure E) ⊤ ∞} (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume)
    (hg1 : MemLp (W1p.gradient u : E → E) 1 volume) {p : ℝ} (hp : 1 ≤ p) :
    TendstoUniformly
      (fun (s : ℝ) (ξ : sphere (0 : E) 1) ↦
        fracLpPolarGauge s p (continuousRep u) ξ.1 ^ s)
      (fun ξ ↦ lpPolarGauge p u ξ.1) (𝓝[<] 1) := by
  set f := continuousRep u
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  set K_p : ℝ := (∫ x : E, ‖W1p.gradient u x‖ ^ p ∂(volume : Measure E) +
    2 ^ p * ∫ x : E, |f x| ^ p ∂(volume : Measure E)) ^ (1 / p)
  have hK_nn : 0 ≤ K_p := Real.rpow_nonneg
    (add_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
      (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p))) _
  refine tendstoUniformly_sphere_of_subadd_bound
    (Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1))
    ((continuous_lpPolarGauge hg1 hp).comp continuous_subtype_val)
    (fun ξ ↦ tendsto_rpow_id_nhdsLT_one
      ((Filter.eventually_mem_set.2 (Ioo_mem_nhdsLT zero_lt_one)).mono fun s hs ↦
        fracLpPolarGauge_nonneg hs.2.le hp0.le f ξ.1)
      (tendsto_fracLpPolarGauge_nhdsLT_one hv1 hg1 hp ξ.1))
    hK_nn (by norm_num : (0 : ℝ) < 1 / 2)
    (fun _ hs ↦ fracLpPolarGauge_rpow_s_add_le hv1 hg1 ⟨by linarith [hs.1], hs.2⟩ hp)
    fun s hs δ hδ1 ↦ by
      have hs01 : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
      exact bound_of_sphere_homog hK_nn (by norm_num) hs.1.le
        (by simp [fracLpPolarGauge_zero hs01.1.ne' hp0.ne', Real.zero_rpow hs01.1.ne'])
        (fun x ↦ Real.rpow_nonneg (fracLpPolarGauge_nonneg hs01.2.le hp0.le f x) s)
        (fun c hc x ↦ by
          rw [fracLpPolarGauge_smul_pos hs01 hp0 f hc x,
            Real.mul_rpow hc.le (fracLpPolarGauge_nonneg hs01.2.le hp0.le f x)])
        (fun u₀ ↦ by
          have hunif_u := mul_integral_Ioi_abs_sub_rpow_le_uniform u hv1 hg1 hp hs
            (mem_sphere_zero_iff_norm.1 u₀.2).le
          rw [← fracLpPolarGauge_rpow hs01 hp0 f u₀.1] at hunif_u
          have hr := Real.rpow_le_rpow
            (Real.rpow_nonneg (fracLpPolarGauge_nonneg hs01.2.le hp0.le f u₀.1) _)
            hunif_u (one_div_nonneg.2 hp0.le)
          rwa [← Real.rpow_mul (fracLpPolarGauge_nonneg hs01.2.le hp0.le f u₀.1),
            show p * s * (1 / p) = s by field_simp [hp0.ne']] at hr) hδ1

theorem exists_uniform_bounds_fracLpPolarGauge_nhdsLT_one [Nontrivial E]
    {u : W1p (volume : Measure E) ⊤ ∞} (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume)
    (hg1 : MemLp (W1p.gradient u : E → E) 1 volume) (hu : u ≠ 0)
    {p : ℝ} (hp : 1 ≤ p) :
    ∃ c₀ > 0, ∃ M₀ > 0, ∀ᶠ s in 𝓝[<] (1 : ℝ), ∀ ξ : sphere (0 : E) 1,
      c₀ ≤ fracLpPolarGauge s p (continuousRep u) ξ.1 ∧
        fracLpPolarGauge s p (continuousRep u) ξ.1 ≤ M₀ := by
  set f := continuousRep u
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have : CompactSpace (sphere (0 : E) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have hne : (Set.univ : Set (sphere (0 : E) 1)).Nonempty :=
    @Set.univ_nonempty _ (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  have hcont : Continuous fun ξ : sphere (0 : E) 1 ↦ lpPolarGauge p u ξ.1 :=
    (continuous_lpPolarGauge hg1 hp).comp continuous_subtype_val
  obtain ⟨ξ_min, -, hmin⟩ := isCompact_univ.exists_isMinOn hne hcont.continuousOn
  obtain ⟨ξ_max, -, hmax⟩ := isCompact_univ.exists_isMaxOn hne hcont.continuousOn
  set m : ℝ := lpPolarGauge p u ξ_min.1
  set M : ℝ := lpPolarGauge p u ξ_max.1 + 1
  have hm : 0 < m := lpPolarGauge_pos_of_mem_sphere hv1 hg1 hu hp ξ_min
  have hM1 : 1 ≤ M := by linarith [lpPolarGauge_nonneg p u ξ_max.1]
  set c_base : ℝ := min (m / 2) 1
  have hc_pos : 0 < c_base := lt_min (half_pos hm) zero_lt_one
  have hunif := Metric.tendstoUniformly_iff.1
    (tendstoUniformly_fracLpPolarGauge_rpow_nhdsLT_one hv1 hg1 hp) (m / 2) (half_pos hm)
  refine ⟨c_base ^ (2 : ℝ), Real.rpow_pos_of_pos hc_pos 2,
    (M + m / 2) ^ (2 : ℝ), Real.rpow_pos_of_pos (by linarith) 2, ?_⟩
  filter_upwards [Filter.eventually_mem_set.2 (Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)),
    hunif] with s hs hd ξ
  have hs01 : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
  have hdist := hd ξ; rw [Real.dist_eq, abs_lt] at hdist
  have hlo_s : c_base ≤ fracLpPolarGauge s p f ξ.1 ^ s := by
    have hc_le : c_base ≤ m / 2 := min_le_left _ _
    have hmin_le : m ≤ lpPolarGauge p u ξ.1 := hmin (mem_univ ξ)
    linarith
  have hhi_s : fracLpPolarGauge s p f ξ.1 ^ s ≤ M + m / 2 := by
    have : lpPolarGauge p u ξ.1 ≤ lpPolarGauge p u ξ_max.1 := hmax (mem_univ ξ)
    dsimp [M]; linarith
  have hexp_le2 : 1 / s ≤ 2 := (div_le_iff₀ hs01.1).2 (by linarith [hs.1])
  rw [show fracLpPolarGauge s p f ξ.1 = (fracLpPolarGauge s p f ξ.1 ^ s) ^ (1 / s) by
    rw [← Real.rpow_mul (fracLpPolarGauge_nonneg hs01.2.le hp0.le f ξ.1),
      mul_one_div_cancel hs01.1.ne', Real.rpow_one]]
  exact ⟨(Real.rpow_le_rpow_of_exponent_ge hc_pos (min_le_right _ _) hexp_le2).trans
      (Real.rpow_le_rpow hc_pos.le hlo_s (one_div_nonneg.2 hs01.1.le)),
    (Real.rpow_le_rpow (Real.rpow_nonneg (fracLpPolarGauge_nonneg hs01.2.le hp0.le f ξ.1) s)
      hhi_s (one_div_nonneg.2 hs01.1.le)).trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith) hexp_le2)⟩

theorem tendsto_volume_of_polar {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {Lfam : ι → Set E} {L : Set E} {gfam : ι → E → ℝ} {g : E → ℝ}
    (hL : Convex.IsBoundedStarBody L) (hLfam : ∀ᶠ i in l, Convex.IsBoundedStarBody (Lfam i))
    (hsub : Subsingleton E → L = Set.univ ∧ ∀ᶠ i in l, Lfam i = Set.univ)
    (hg_fam : ∀ᶠ i in l, ∀ ξ : sphere (0 : E) 1,
      (Convex.erayGauge (Lfam i) ξ.1).toReal = gfam i ξ.1)
    (hg : ∀ ξ : sphere (0 : E) 1, (Convex.erayGauge L ξ.1).toReal = g ξ.1)
    (hlow : Nontrivial E → ∃ c > 0, ∀ᶠ i in l, ∀ ξ : sphere (0 : E) 1, c ≤ gfam i ξ.1)
    (hlim : ∀ ξ : sphere (0 : E) 1, Tendsto (fun i ↦ gfam i ξ.1) l (𝓝 (g ξ.1))) :
    Tendsto (fun i ↦ (volume : Measure E).real (Lfam i)) l
      (𝓝 ((volume : Measure E).real L)) := by
  by_cases hnt : Nontrivial E
  · obtain ⟨c, hc, hbc⟩ := hlow hnt
    refine Convex.tendsto_volume_real_of_tendsto_erayGauge hL hLfam
      ⟨c, hc, (hg_fam.and hbc).mono fun i ⟨hgi, hci⟩ ↦ .of_forall fun ξ ↦ by
        rw [hgi ξ]; exact hci ξ⟩
      (.of_forall fun ξ ↦ by
        rw [hg ξ]; exact (hlim ξ).congr' (hg_fam.mono fun i hgi ↦ (hgi ξ).symm))
  · rw [not_nontrivial_iff_subsingleton] at hnt
    obtain ⟨hL_u, hLfam_u⟩ := hsub hnt
    rw [hL_u]
    exact tendsto_const_nhds.congr' (hLfam_u.mono fun i hi ↦ by dsimp only; rw [hi])

theorem tendsto_dmv_gt_of_polar {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {K : Set E} (hK : Convex.IsStarSetBody K) {q : ℝ} (hq : (Module.finrank ℝ E : ℝ) < q)
    {Lfam : ι → Set E} {L : Set E} {gfam : ι → E → ℝ} {g : E → ℝ}
    (hL : Convex.IsBoundedStarBody L) (hLfam : ∀ᶠ i in l, Convex.IsBoundedStarBody (Lfam i))
    (hg_fam : ∀ᶠ i in l, ∀ ξ : sphere (0 : E) 1,
      (Convex.erayGauge (Lfam i) ξ.1).toReal = gfam i ξ.1)
    (hg : ∀ ξ : sphere (0 : E) 1, (Convex.erayGauge L ξ.1).toReal = g ξ.1)
    (hlow : Nontrivial E → ∃ c > 0, ∀ᶠ i in l, ∀ ξ : sphere (0 : E) 1, c ≤ gfam i ξ.1)
    (hlim : ∀ ξ : sphere (0 : E) 1, Tendsto (fun i ↦ gfam i ξ.1) l (𝓝 (g ξ.1))) :
    Tendsto (fun i ↦ Convex.starDualMixedVolume q K (Lfam i)) l
      (𝓝 (Convex.starDualMixedVolume q K L)) := by
  by_cases hnt : Nontrivial E
  · obtain ⟨c, hc, hbc⟩ := hlow hnt
    exact Convex.tendsto_starDualMixedVolume_of_gt_finrank hK hL hq hLfam
      ⟨c, hc, (hg_fam.and hbc).mono fun i ⟨hgi, hci⟩ ↦ .of_forall fun ξ ↦ by
        rw [hgi ξ]; exact hci ξ⟩
      (.of_forall fun ξ ↦ by
        rw [hg ξ]; exact (hlim ξ).congr' (hg_fam.mono fun i hgi ↦ (hgi ξ).symm))
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have h0 : ∀ S : Set E, Convex.starDualMixedVolume q K S = 0 := fun S ↦ by
      simp [Convex.starDualMixedVolume_def, Module.finrank_eq_zero_of_subsingleton]
    simp_rw [h0]; exact tendsto_const_nhds

theorem tendsto_dmv_lt_of_polar {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {K : Set E} (hK : Convex.IsBoundedStarBody K) {q : ℝ} (hq : q < (Module.finrank ℝ E : ℝ))
    {Lfam : ι → Set E} {L : Set E} {gfam : ι → E → ℝ} {g : E → ℝ}
    (hL : Convex.IsBoundedStarBody L) (hLfam : ∀ᶠ i in l, Convex.IsBoundedStarBody (Lfam i))
    (hg_fam : ∀ᶠ i in l, ∀ ξ : sphere (0 : E) 1,
      (Convex.erayGauge (Lfam i) ξ.1).toReal = gfam i ξ.1)
    (hg : ∀ ξ : sphere (0 : E) 1, (Convex.erayGauge L ξ.1).toReal = g ξ.1)
    (hbds : Nontrivial E → ∃ c > 0, ∃ M > 0, ∀ᶠ i in l, ∀ ξ : sphere (0 : E) 1,
      c ≤ gfam i ξ.1 ∧ gfam i ξ.1 ≤ M)
    (hlim : ∀ ξ : sphere (0 : E) 1, Tendsto (fun i ↦ gfam i ξ.1) l (𝓝 (g ξ.1))) :
    Tendsto (fun i ↦ Convex.starDualMixedVolume q K (Lfam i)) l
      (𝓝 (Convex.starDualMixedVolume q K L)) := by
  by_cases hnt : Nontrivial E
  · obtain ⟨c, hc, M, hM, hcm⟩ := hbds hnt
    exact Convex.tendsto_starDualMixedVolume_of_lt_finrank hK hL hq hLfam
      ⟨c, hc, M, hM, (hg_fam.and hcm).mono fun i ⟨hgi, hbi⟩ ↦ .of_forall fun ξ ↦ by
        rw [hgi ξ]; exact hbi ξ⟩
      (.of_forall fun ξ ↦ by
        rw [hg ξ]; exact (hlim ξ).congr' (hg_fam.mono fun i hgi ↦ (hgi ξ).symm))
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have h0 : ∀ S : Set E, Convex.starDualMixedVolume q K S = 0 := fun S ↦ by
      simp [Convex.starDualMixedVolume_def, Module.finrank_eq_zero_of_subsingleton]
    simp_rw [h0]; exact tendsto_const_nhds

/-- **Volume convergence as $p \to \infty$ (fractional case)**: for any nonzero
$u \in W^{1,1}(E) \cap W^{1,\infty}(E)$ and $s \in (0, 1)$,
$$\lim_{p \to \infty} |\Pi^{*,s}_p \widetilde{u}| = |\Pi^{*,s}_\infty \widetilde{u}|.$$ -/
theorem tendsto_volume_fracLpPolarBody_atTop {u : W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume)
    (hg1 : MemLp (W1p.gradient u : E → E) 1 volume) (hu : u ≠ 0)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun p : ℝ ↦ (volume : Measure E).real (fracLpPolarBody s p (continuousRep u)))
      atTop (𝓝 ((volume : Measure E).real (fracLinftyPolarBody s (continuousRep u)))) :=
  tendsto_volume_of_polar (isBoundedStarBody_fracLinftyPolarBody hv1 hu hs)
    ((eventually_ge_atTop 1).mono fun _ hp ↦ isBoundedStarBody_fracLpPolarBody hv1 hg1 hu hs hp)
    (fun _ ↦ ⟨by ext x; simp [Subsingleton.elim x 0, fracLinftyPolarGauge_zero hs.1.ne'],
      (eventually_gt_atTop (0 : ℝ)).mono fun p hp ↦ by
        ext x; simp [Subsingleton.elim x 0, fracLpPolarGauge_zero hs.1.ne' hp.ne']⟩)
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ hp ξ ↦ toReal_erayGauge_fracLpPolarBody hs hp _ ξ.1)
    (fun ξ ↦ toReal_erayGauge_fracLinftyPolarBody hs.1 _ ξ.1)
    (fun _ ↦ let ⟨c₀, hc₀, p₀, _, hlo⟩ := exists_uniform_lower_bound_fracLpPolarGauge hv1 hg1 hu hs
      ⟨c₀, hc₀, (eventually_ge_atTop p₀).mono hlo⟩)
    (tendsto_fracLpPolarGauge_sphere_atTop hv1 hg1 hs)

/-- **Volume convergence as $p \to \infty$ (local case)**: for any nonzero
$u \in W^{1,1}(E) \cap W^{1,\infty}(E)$,
$$\lim_{p \to \infty} |\Pi^*_p u| = |\Pi^*_\infty u|.$$ -/
theorem tendsto_volume_lpPolarBody_atTop {u : W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume)
    (hg1 : MemLp (W1p.gradient u : E → E) 1 volume) (hu : u ≠ 0) :
    Tendsto (fun p : ℝ ↦ (volume : Measure E).real (lpPolarBody p u))
      atTop (𝓝 ((volume : Measure E).real (linftyPolarBody u))) :=
  tendsto_volume_of_polar (isBoundedStarBody_linftyPolarBody hv1 hu)
    ((eventually_ge_atTop (1 : ℝ)).mono fun _ hp ↦ isBoundedStarBody_lpPolarBody hv1 hg1 hu hp)
    (fun _ ↦ ⟨by ext x; simp [Subsingleton.elim x 0],
      (eventually_gt_atTop (0 : ℝ)).mono fun p hp ↦ by
        ext x; simp [Subsingleton.elim x 0, lpPolarGauge_zero hp.ne']⟩)
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ hp ξ ↦ toReal_erayGauge_lpPolarBody hp u ξ.1)
    (fun ξ ↦ toReal_erayGauge_linftyPolarBody u ξ.1)
    (fun _ ↦ let ⟨c₀, hc₀, p₀, _, hlo⟩ := exists_uniform_lower_bound_lpPolarGauge hv1 hg1 hu
      ⟨c₀, hc₀, (eventually_ge_atTop p₀).mono hlo⟩)
    (tendsto_lpPolarGauge_sphere_atTop hg1)

/-- **Volume convergence as $s \to 1^-$ ($L^\infty$ case)**: for any nonzero
$u \in W^{1,1}(E) \cap W^{1,\infty}(E)$,
$$\lim_{s \to 1^-} |\Pi^{*,s}_\infty \widetilde{u}| = |\Pi^*_\infty u|.$$ -/
theorem tendsto_volume_fracLinftyPolarBody_nhdsLT_one
    {u : W1p (volume : Measure E) ⊤ ∞} (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume) (hu : u ≠ 0) :
    Tendsto (fun s : ℝ ↦ (volume : Measure E).real (fracLinftyPolarBody s (continuousRep u)))
      (𝓝[<] 1) (𝓝 ((volume : Measure E).real (linftyPolarBody u))) :=
  tendsto_volume_of_polar (isBoundedStarBody_linftyPolarBody hv1 hu)
    ((eventually_mem_set.2 (Ioo_mem_nhdsLT zero_lt_one)).mono fun _ hs ↦
      isBoundedStarBody_fracLinftyPolarBody hv1 hu hs)
    (fun _ ↦ ⟨by ext x; simp [Subsingleton.elim x 0],
      (Filter.eventually_mem_set.2 (Ioo_mem_nhdsLT zero_lt_one)).mono fun s hs ↦ by
        ext x; simp [Subsingleton.elim x 0, fracLinftyPolarGauge_zero hs.1.ne']⟩)
    ((eventually_mem_set.2 (Ioo_mem_nhdsLT zero_lt_one)).mono fun _ hs ξ ↦
      toReal_erayGauge_fracLinftyPolarBody hs.1 _ ξ.1)
    (fun ξ ↦ toReal_erayGauge_linftyPolarBody u ξ.1)
    (fun _ ↦ let ⟨c₀, hc₀, s₀, hs₀, hlo⟩ := exists_uniform_lower_bound_fracLinftyPolarGauge hv1 hu
      ⟨c₀, hc₀, (Filter.eventually_mem_set.2 (Ioo_mem_nhdsLT hs₀.2)).mono hlo⟩)
    (tendsto_fracLinftyPolarGauge_sphere_nhdsLT_one u)

/-- **Volume convergence as $s \to 1^-$ ($L^p$ case)**: for any nonzero
$u \in W^{1,1}(E) \cap W^{1,\infty}(E)$ and $1 \le p$,
$$\lim_{s \to 1^-} |\Pi^{*,s}_p \widetilde{u}| = |\Pi^*_p u|.$$ -/
theorem tendsto_volume_fracLpPolarBody_nhdsLT_one
    {u : W1p (volume : Measure E) ⊤ ∞} (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume)
    (hg1 : MemLp (W1p.gradient u : E → E) 1 volume) (hu : u ≠ 0)
    {p : ℝ} (hp : 1 ≤ p) :
    Tendsto (fun s : ℝ ↦ (volume : Measure E).real (fracLpPolarBody s p (continuousRep u)))
      (𝓝[<] 1) (𝓝 ((volume : Measure E).real (lpPolarBody p u))) :=
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  tendsto_volume_of_polar (isBoundedStarBody_lpPolarBody hv1 hg1 hu hp)
    ((Filter.eventually_mem_set.2 (Ioo_mem_nhdsLT zero_lt_one)).mono fun _ hs ↦
      isBoundedStarBody_fracLpPolarBody hv1 hg1 hu hs hp)
    (fun _ ↦ ⟨by ext x; simp [Subsingleton.elim x 0, lpPolarGauge_zero hp0.ne'],
      (Filter.eventually_mem_set.2 (Ioo_mem_nhdsLT zero_lt_one)).mono fun s hs ↦ by
        ext x; simp [Subsingleton.elim x 0, fracLpPolarGauge_zero hs.1.ne' hp0.ne']⟩)
    ((Filter.eventually_mem_set.2 (Ioo_mem_nhdsLT zero_lt_one)).mono fun _ hs ξ ↦
      toReal_erayGauge_fracLpPolarBody hs hp0 _ ξ.1)
    (fun ξ ↦ toReal_erayGauge_lpPolarBody hp0 u ξ.1)
    (fun _ ↦ let ⟨c₀, hc₀, _, _, hbds⟩ :=
      exists_uniform_bounds_fracLpPolarGauge_nhdsLT_one hv1 hg1 hu hp
      ⟨c₀, hc₀, hbds.mono fun _ h ξ ↦ (h ξ).1⟩)
    (fun ξ ↦ tendsto_fracLpPolarGauge_nhdsLT_one hv1 hg1 hp ξ.1)

/-! ### 3. Dual Mixed Volume Asymptotics -/

/-- Supercritical ($q > \dim E$) dual mixed volume convergence as $p \to \infty$ for
$\Pi^{*,s}_p \widetilde{u}$ against a possibly-unbounded star body $K$. -/
theorem tendsto_starDualMixedVolume_fracLpPolarBody_atTop_of_gt_finrank
    {K : Set E} (hK : Convex.IsStarSetBody K) {q : ℝ} (hq : (Module.finrank ℝ E : ℝ) < q)
    {u : W1p (volume : Measure E) ⊤ ∞} (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume)
    (hg1 : MemLp (W1p.gradient u : E → E) 1 volume) (hu : u ≠ 0)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun p : ℝ ↦ Convex.starDualMixedVolume q K (fracLpPolarBody s p (continuousRep u)))
      atTop (𝓝 (Convex.starDualMixedVolume q K (fracLinftyPolarBody s (continuousRep u)))) :=
  tendsto_dmv_gt_of_polar hK hq (isBoundedStarBody_fracLinftyPolarBody hv1 hu hs)
    ((eventually_ge_atTop 1).mono fun _ hp ↦ isBoundedStarBody_fracLpPolarBody hv1 hg1 hu hs hp)
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ hp ξ ↦ toReal_erayGauge_fracLpPolarBody hs hp _ ξ.1)
    (fun ξ ↦ toReal_erayGauge_fracLinftyPolarBody hs.1 _ ξ.1)
    (fun _ ↦ let ⟨c₀, hc₀, p₀, _, hlo⟩ := exists_uniform_lower_bound_fracLpPolarGauge hv1 hg1 hu hs
      ⟨c₀, hc₀, (eventually_ge_atTop p₀).mono hlo⟩)
    (tendsto_fracLpPolarGauge_sphere_atTop hv1 hg1 hs)

/-- Subcritical ($q < \dim E$) dual mixed volume convergence as $p \to \infty$ for
$\Pi^{*,s}_p \widetilde{u}$ against a bounded star body $K$. -/
theorem tendsto_starDualMixedVolume_fracLpPolarBody_atTop_of_lt_finrank
    {K : Set E} (hK : Convex.IsBoundedStarBody K) {q : ℝ} (hq : q < (Module.finrank ℝ E : ℝ))
    {u : W1p (volume : Measure E) ⊤ ∞} (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume)
    (hg1 : MemLp (W1p.gradient u : E → E) 1 volume) (hu : u ≠ 0)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun p : ℝ ↦ Convex.starDualMixedVolume q K (fracLpPolarBody s p (continuousRep u)))
      atTop (𝓝 (Convex.starDualMixedVolume q K (fracLinftyPolarBody s (continuousRep u)))) :=
  tendsto_dmv_lt_of_polar hK hq (isBoundedStarBody_fracLinftyPolarBody hv1 hu hs)
    ((eventually_ge_atTop 1).mono fun _ hp ↦ isBoundedStarBody_fracLpPolarBody hv1 hg1 hu hs hp)
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ hp ξ ↦ toReal_erayGauge_fracLpPolarBody hs hp _ ξ.1)
    (fun ξ ↦ toReal_erayGauge_fracLinftyPolarBody hs.1 _ ξ.1)
    (fun _ ↦ by
      obtain ⟨c₀, hc₀, p₁, _, hlo⟩ := exists_uniform_lower_bound_fracLpPolarGauge hv1 hg1 hu hs
      obtain ⟨M₀, hM₀, p₂, _, hhi⟩ := exists_uniform_upper_bound_fracLpPolarGauge hv1 hg1 hs
      exact ⟨c₀, hc₀, M₀, hM₀, (eventually_ge_atTop (max p₁ p₂)).mono fun p hp ξ ↦
        ⟨hlo p ((le_max_left _ _).trans hp) ξ, hhi p ((le_max_right _ _).trans hp) ξ⟩⟩)
    (tendsto_fracLpPolarGauge_sphere_atTop hv1 hg1 hs)

/-- **Dual mixed volume convergence as $p \to \infty$ (fractional case)**: unified statement
covering both $(K \text{ star body}, q > \dim E)$ and
$(K \text{ bounded star body}, q \in (-\infty, \dim E) \setminus \{0\})$. -/
theorem tendsto_starDualMixedVolume_fracLpPolarBody_atTop
    {K : Set E} {q : ℝ}
    (hKq : (Convex.IsStarSetBody K ∧ (Module.finrank ℝ E : ℝ) < q) ∨
      (Convex.IsBoundedStarBody K ∧ q < (Module.finrank ℝ E : ℝ) ∧ q ≠ 0))
    {u : W1p (volume : Measure E) ⊤ ∞} (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume)
    (hg1 : MemLp (W1p.gradient u : E → E) 1 volume) (hu : u ≠ 0)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun p : ℝ ↦ Convex.starDualMixedVolume q K (fracLpPolarBody s p (continuousRep u)))
      atTop (𝓝 (Convex.starDualMixedVolume q K (fracLinftyPolarBody s (continuousRep u)))) := by
  rcases hKq with ⟨hK, hq⟩ | ⟨hK, hq, _⟩
  · exact tendsto_starDualMixedVolume_fracLpPolarBody_atTop_of_gt_finrank hK hq hv1 hg1 hu hs
  · exact tendsto_starDualMixedVolume_fracLpPolarBody_atTop_of_lt_finrank hK hq hv1 hg1 hu hs

/-- Supercritical ($q > \dim E$) dual mixed volume convergence as $p \to \infty$ for
$\Pi^*_p u$ against a possibly-unbounded star body $K$. -/
theorem tendsto_starDualMixedVolume_lpPolarBody_atTop_of_gt_finrank
    {K : Set E} (hK : Convex.IsStarSetBody K) {q : ℝ} (hq : (Module.finrank ℝ E : ℝ) < q)
    {u : W1p (volume : Measure E) ⊤ ∞} (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume)
    (hg1 : MemLp (W1p.gradient u : E → E) 1 volume) (hu : u ≠ 0) :
    Tendsto (fun p : ℝ ↦ Convex.starDualMixedVolume q K (lpPolarBody p u))
      atTop (𝓝 (Convex.starDualMixedVolume q K (linftyPolarBody u))) :=
  tendsto_dmv_gt_of_polar hK hq (isBoundedStarBody_linftyPolarBody hv1 hu)
    ((eventually_ge_atTop (1 : ℝ)).mono fun _ hp ↦ isBoundedStarBody_lpPolarBody hv1 hg1 hu hp)
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ hp ξ ↦ toReal_erayGauge_lpPolarBody hp u ξ.1)
    (fun ξ ↦ toReal_erayGauge_linftyPolarBody u ξ.1)
    (fun _ ↦ let ⟨c₀, hc₀, p₀, _, hlo⟩ := exists_uniform_lower_bound_lpPolarGauge hv1 hg1 hu
      ⟨c₀, hc₀, (eventually_ge_atTop p₀).mono hlo⟩)
    (tendsto_lpPolarGauge_sphere_atTop hg1)

/-- Subcritical ($q < \dim E$) dual mixed volume convergence as $p \to \infty$ for
$\Pi^*_p u$ against a bounded star body $K$. -/
theorem tendsto_starDualMixedVolume_lpPolarBody_atTop_of_lt_finrank
    {K : Set E} (hK : Convex.IsBoundedStarBody K) {q : ℝ} (hq : q < (Module.finrank ℝ E : ℝ))
    {u : W1p (volume : Measure E) ⊤ ∞} (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume)
    (hg1 : MemLp (W1p.gradient u : E → E) 1 volume) (hu : u ≠ 0) :
    Tendsto (fun p : ℝ ↦ Convex.starDualMixedVolume q K (lpPolarBody p u))
      atTop (𝓝 (Convex.starDualMixedVolume q K (linftyPolarBody u))) :=
  tendsto_dmv_lt_of_polar hK hq (isBoundedStarBody_linftyPolarBody hv1 hu)
    ((eventually_ge_atTop (1 : ℝ)).mono fun _ hp ↦ isBoundedStarBody_lpPolarBody hv1 hg1 hu hp)
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ hp ξ ↦ toReal_erayGauge_lpPolarBody hp u ξ.1)
    (fun ξ ↦ toReal_erayGauge_linftyPolarBody u ξ.1)
    (fun _ ↦ by
      obtain ⟨c₀, hc₀, p₀, hp₀, hlo⟩ := exists_uniform_lower_bound_lpPolarGauge hv1 hg1 hu
      set M₀ : ℝ := (eLpNorm (W1p.gradient u : E → E) ⊤ volume).toReal +
        (eLpNorm (W1p.gradient u : E → E) 1 volume).toReal + 1
      have hM₀ : 0 < M₀ :=
        add_pos_of_nonneg_of_pos (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
          zero_lt_one
      exact ⟨c₀, hc₀, M₀, hM₀, (eventually_ge_atTop p₀).mono fun p hp ξ ↦
        ⟨hlo p hp ξ, (lpPolarGauge_le_add hg1 (hp₀.trans_le hp) ξ).trans
          (by dsimp [M₀]; linarith)⟩⟩)
    (tendsto_lpPolarGauge_sphere_atTop hg1)

/-- **Dual mixed volume convergence as $p \to \infty$ (local case)**: unified statement
covering both $(K \text{ star body}, q > \dim E)$ and
$(K \text{ bounded star body}, q \in (-\infty, \dim E) \setminus \{0\})$. -/
theorem tendsto_starDualMixedVolume_lpPolarBody_atTop
    {K : Set E} {q : ℝ}
    (hKq : (Convex.IsStarSetBody K ∧ (Module.finrank ℝ E : ℝ) < q) ∨
      (Convex.IsBoundedStarBody K ∧ q < (Module.finrank ℝ E : ℝ) ∧ q ≠ 0))
    {u : W1p (volume : Measure E) ⊤ ∞} (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume)
    (hg1 : MemLp (W1p.gradient u : E → E) 1 volume) (hu : u ≠ 0) :
    Tendsto (fun p : ℝ ↦ Convex.starDualMixedVolume q K (lpPolarBody p u))
      atTop (𝓝 (Convex.starDualMixedVolume q K (linftyPolarBody u))) := by
  rcases hKq with ⟨hK, hq⟩ | ⟨hK, hq, _⟩
  · exact tendsto_starDualMixedVolume_lpPolarBody_atTop_of_gt_finrank hK hq hv1 hg1 hu
  · exact tendsto_starDualMixedVolume_lpPolarBody_atTop_of_lt_finrank hK hq hv1 hg1 hu

/-- Supercritical ($q > \dim E$) dual mixed volume convergence as $s \to 1^-$ for
$\Pi^{*,s}_\infty \widetilde{u}$ against a possibly-unbounded star body $K$. -/
theorem tendsto_starDualMixedVolume_fracLinftyPolarBody_nhdsLT_one_of_gt_finrank
    {K : Set E} (hK : Convex.IsStarSetBody K) {q : ℝ} (hq : (Module.finrank ℝ E : ℝ) < q)
    {u : W1p (volume : Measure E) ⊤ ∞} (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume) (hu : u ≠ 0) :
    Tendsto (fun s : ℝ ↦ Convex.starDualMixedVolume q K (fracLinftyPolarBody s (continuousRep u)))
      (𝓝[<] 1) (𝓝 (Convex.starDualMixedVolume q K (linftyPolarBody u))) :=
  tendsto_dmv_gt_of_polar hK hq (isBoundedStarBody_linftyPolarBody hv1 hu)
    ((eventually_mem_set.2 (Ioo_mem_nhdsLT zero_lt_one)).mono fun _ hs ↦
      isBoundedStarBody_fracLinftyPolarBody hv1 hu hs)
    ((eventually_mem_set.2 (Ioo_mem_nhdsLT zero_lt_one)).mono fun _ hs ξ ↦
      toReal_erayGauge_fracLinftyPolarBody hs.1 _ ξ.1)
    (fun ξ ↦ toReal_erayGauge_linftyPolarBody u ξ.1)
    (fun _ ↦ let ⟨c₀, hc₀, _, hs₀, hlo⟩ := exists_uniform_lower_bound_fracLinftyPolarGauge hv1 hu
      ⟨c₀, hc₀, (Filter.eventually_mem_set.2 (Ioo_mem_nhdsLT hs₀.2)).mono hlo⟩)
    (tendsto_fracLinftyPolarGauge_sphere_nhdsLT_one u)

/-- Subcritical ($q < \dim E$) dual mixed volume convergence as $s \to 1^-$ for
$\Pi^{*,s}_\infty \widetilde{u}$ against a bounded star body $K$. -/
theorem tendsto_starDualMixedVolume_fracLinftyPolarBody_nhdsLT_one_of_lt_finrank
    {K : Set E} (hK : Convex.IsBoundedStarBody K) {q : ℝ} (hq : q < (Module.finrank ℝ E : ℝ))
    {u : W1p (volume : Measure E) ⊤ ∞} (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume) (hu : u ≠ 0) :
    Tendsto (fun s : ℝ ↦ Convex.starDualMixedVolume q K (fracLinftyPolarBody s (continuousRep u)))
      (𝓝[<] 1) (𝓝 (Convex.starDualMixedVolume q K (linftyPolarBody u))) :=
  tendsto_dmv_lt_of_polar hK hq (isBoundedStarBody_linftyPolarBody hv1 hu)
    ((eventually_mem_set.2 (Ioo_mem_nhdsLT zero_lt_one)).mono fun _ hs ↦
      isBoundedStarBody_fracLinftyPolarBody hv1 hu hs)
    ((eventually_mem_set.2 (Ioo_mem_nhdsLT zero_lt_one)).mono fun _ hs ξ ↦
      toReal_erayGauge_fracLinftyPolarBody hs.1 _ ξ.1)
    (fun ξ ↦ toReal_erayGauge_linftyPolarBody u ξ.1)
    (fun _ ↦ by
      obtain ⟨c₀, hc₀, s₀, hs₀, hlo⟩ := exists_uniform_lower_bound_fracLinftyPolarGauge hv1 hu
      obtain ⟨M, _, _, hub⟩ := exists_holder_and_fracLinftyPolarGauge_bound u
      exact ⟨c₀, hc₀, 1 + M ^ 2, by positivity,
        (Filter.eventually_mem_set.2
          (Ioo_mem_nhdsLT (max_lt hs₀.2 (by norm_num : (1 / 2 : ℝ) < 1)))).mono
          fun s hs ξ ↦ ⟨hlo s ⟨(le_max_left _ _).trans_lt hs.1, hs.2⟩ ξ,
            hub ξ s ⟨(le_max_right _ _).trans_lt hs.1, hs.2⟩⟩⟩)
    (tendsto_fracLinftyPolarGauge_sphere_nhdsLT_one u)

/-- **Dual mixed volume convergence as $s \to 1^-$ ($L^\infty$ case)**: unified statement
covering both $(K \text{ star body}, q > \dim E)$ and
$(K \text{ bounded star body}, q \in (-\infty, \dim E) \setminus \{0\})$. -/
theorem tendsto_starDualMixedVolume_fracLinftyPolarBody_nhdsLT_one
    {K : Set E} {q : ℝ}
    (hKq : (Convex.IsStarSetBody K ∧ (Module.finrank ℝ E : ℝ) < q) ∨
      (Convex.IsBoundedStarBody K ∧ q < (Module.finrank ℝ E : ℝ) ∧ q ≠ 0))
    {u : W1p (volume : Measure E) ⊤ ∞} (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume) (hu : u ≠ 0) :
    Tendsto (fun s : ℝ ↦ Convex.starDualMixedVolume q K (fracLinftyPolarBody s (continuousRep u)))
      (𝓝[<] 1) (𝓝 (Convex.starDualMixedVolume q K (linftyPolarBody u))) := by
  rcases hKq with ⟨hK, hq⟩ | ⟨hK, hq, _⟩
  · exact tendsto_starDualMixedVolume_fracLinftyPolarBody_nhdsLT_one_of_gt_finrank hK hq hv1 hu
  · exact tendsto_starDualMixedVolume_fracLinftyPolarBody_nhdsLT_one_of_lt_finrank hK hq hv1 hu

/-- Supercritical ($q > \dim E$) dual mixed volume convergence as $s \to 1^-$ for
$\Pi^{*,s}_p \widetilde{u}$ against a possibly-unbounded star body $K$. -/
theorem tendsto_starDualMixedVolume_fracLpPolarBody_nhdsLT_one_of_gt_finrank
    {K : Set E} (hK : Convex.IsStarSetBody K) {q : ℝ} (hq : (Module.finrank ℝ E : ℝ) < q)
    {u : W1p (volume : Measure E) ⊤ ∞} (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume)
    (hg1 : MemLp (W1p.gradient u : E → E) 1 volume) (hu : u ≠ 0)
    {p : ℝ} (hp : 1 ≤ p) :
    Tendsto (fun s : ℝ ↦ Convex.starDualMixedVolume q K (fracLpPolarBody s p (continuousRep u)))
      (𝓝[<] 1) (𝓝 (Convex.starDualMixedVolume q K (lpPolarBody p u))) :=
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  tendsto_dmv_gt_of_polar hK hq (isBoundedStarBody_lpPolarBody hv1 hg1 hu hp)
    ((Filter.eventually_mem_set.2 (Ioo_mem_nhdsLT zero_lt_one)).mono fun _ hs ↦
      isBoundedStarBody_fracLpPolarBody hv1 hg1 hu hs hp)
    ((Filter.eventually_mem_set.2 (Ioo_mem_nhdsLT zero_lt_one)).mono fun _ hs ξ ↦
      toReal_erayGauge_fracLpPolarBody hs hp0 _ ξ.1)
    (fun ξ ↦ toReal_erayGauge_lpPolarBody hp0 u ξ.1)
    (fun _ ↦ let ⟨c₀, hc₀, _, _, hbds⟩ :=
      exists_uniform_bounds_fracLpPolarGauge_nhdsLT_one hv1 hg1 hu hp
      ⟨c₀, hc₀, hbds.mono fun _ h ξ ↦ (h ξ).1⟩)
    (fun ξ ↦ tendsto_fracLpPolarGauge_nhdsLT_one hv1 hg1 hp ξ.1)

/-- Subcritical ($q < \dim E$) dual mixed volume convergence as $s \to 1^-$ for
$\Pi^{*,s}_p \widetilde{u}$ against a bounded star body $K$. -/
theorem tendsto_starDualMixedVolume_fracLpPolarBody_nhdsLT_one_of_lt_finrank
    {K : Set E} (hK : Convex.IsBoundedStarBody K) {q : ℝ} (hq : q < (Module.finrank ℝ E : ℝ))
    {u : W1p (volume : Measure E) ⊤ ∞} (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume)
    (hg1 : MemLp (W1p.gradient u : E → E) 1 volume) (hu : u ≠ 0)
    {p : ℝ} (hp : 1 ≤ p) :
    Tendsto (fun s : ℝ ↦ Convex.starDualMixedVolume q K (fracLpPolarBody s p (continuousRep u)))
      (𝓝[<] 1) (𝓝 (Convex.starDualMixedVolume q K (lpPolarBody p u))) :=
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  tendsto_dmv_lt_of_polar hK hq (isBoundedStarBody_lpPolarBody hv1 hg1 hu hp)
    ((Filter.eventually_mem_set.2 (Ioo_mem_nhdsLT zero_lt_one)).mono fun _ hs ↦
      isBoundedStarBody_fracLpPolarBody hv1 hg1 hu hs hp)
    ((Filter.eventually_mem_set.2 (Ioo_mem_nhdsLT zero_lt_one)).mono fun _ hs ξ ↦
      toReal_erayGauge_fracLpPolarBody hs hp0 _ ξ.1)
    (fun ξ ↦ toReal_erayGauge_lpPolarBody hp0 u ξ.1)
    (fun _ ↦ exists_uniform_bounds_fracLpPolarGauge_nhdsLT_one hv1 hg1 hu hp)
    (fun ξ ↦ tendsto_fracLpPolarGauge_nhdsLT_one hv1 hg1 hp ξ.1)

/-- **Dual mixed volume convergence as $s \to 1^-$ ($L^p$ case)**: unified statement covering
both $(K \text{ star body}, q > \dim E)$ and
$(K \text{ bounded star body}, q \in (-\infty, \dim E) \setminus \{0\})$. -/
theorem tendsto_starDualMixedVolume_fracLpPolarBody_nhdsLT_one
    {K : Set E} {q : ℝ}
    (hKq : (Convex.IsStarSetBody K ∧ (Module.finrank ℝ E : ℝ) < q) ∨
      (Convex.IsBoundedStarBody K ∧ q < (Module.finrank ℝ E : ℝ) ∧ q ≠ 0))
    {u : W1p (volume : Measure E) ⊤ ∞} (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume)
    (hg1 : MemLp (W1p.gradient u : E → E) 1 volume) (hu : u ≠ 0)
    {p : ℝ} (hp : 1 ≤ p) :
    Tendsto (fun s : ℝ ↦ Convex.starDualMixedVolume q K (fracLpPolarBody s p (continuousRep u)))
      (𝓝[<] 1) (𝓝 (Convex.starDualMixedVolume q K (lpPolarBody p u))) := by
  rcases hKq with ⟨hK, hq⟩ | ⟨hK, hq, _⟩
  · exact tendsto_starDualMixedVolume_fracLpPolarBody_nhdsLT_one_of_gt_finrank hK hq hv1 hg1 hu hp
  · exact tendsto_starDualMixedVolume_fracLpPolarBody_nhdsLT_one_of_lt_finrank hK hq hv1 hg1 hu hp

end VolumeAndGaugeConvergence


end Papers.arxiv_2601_05153
