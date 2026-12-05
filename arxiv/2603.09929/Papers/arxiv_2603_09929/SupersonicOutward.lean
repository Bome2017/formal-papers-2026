module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo Abreu, Geng Chen, Faris El-Katri,
   Erivaldo Lima, "Complex Dynamics of Wave-Character Transitions in Radially Symmetric
   Isentropic Euler Flows: Theory and Numerics", arXiv:2603.09929 (v1),
   https://arxiv.org/abs/2603.09929. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2603_09929.Characteristics

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.Compact

/-!
# Outward Supersonic Regime (Section 3.1: Theorems 3.1, 3.2, and 3.3)

Formalizes the invariant velocity domain, wave-character transition rules, and invariant
rarefaction/compression domains for the outward supersonic regime ($0 < c_1 < c_2$, $\gamma = 3$)
from Section 3 and Section 3.1 of Abreu, Chen, El-Katri, and Lima (`arXiv:2603.09929v1`):

1. **Theorem 3.1** (lines 307–326): invariant velocity domain on `D([a, b], T)` when
   `c₁(r, 0) > 0` on `[a, b]` — `c₁(r, t) ≥ min_{r₀ ∈ [a, b]} c₁(r₀, 0)` and
   `c₂(r, t) ≤ sup_{r₀ ∈ [a, b]} c₂(r₀, 0) = ‖c₂(·, 0)‖_{L^∞([a, b])}` (for `a < b`).
2. **Theorem 3.2** (`\label{thm:inward_wave_supersonic}`, lines 341–400): all four wave-character
   transition rules when `0 < c₁ < c₂` (symmetric $R \Rightarrow C \to R$ and
   $C \Rightarrow R \to C$ coupling between the 1-wave and 2-wave families).
3. **Theorem 3.3** (lines 405–485): invariant rarefaction domain (`α > 0, β > 0`) and invariant
   compression domain (`α < 0, β < 0`) on `D([a, b], T)` for outward supersonic data.

## Main declarations

* `charSpeed1_ge_init_along_flow`, `outward_supersonic_velocity_invariant_domain`,
  `outward_supersonic_velocity_invariant_domain_eLpNorm`: Theorem 3.1.
* `outward_supersonic_twoWave_CToR_of_oneRarefaction`,
  `outward_supersonic_twoWave_RToC_of_oneCompression`,
  `outward_supersonic_oneWave_CToR_of_twoRarefaction`,
  `outward_supersonic_oneWave_RToC_of_twoCompression`,
  `outward_supersonic_wave_character_transitions`: Theorem 3.2.
* `outward_supersonic_invariant_rarefaction`, `outward_supersonic_invariant_compression`:
  Theorem 3.3 (Cases 1 and 2).

## Source correspondence

Source: `msVersion02Mar26.tex` (`arXiv:2603.09929v1`).
- Theorem 3.1 (lines 307–326): `outward_supersonic_velocity_invariant_domain`,
  `outward_supersonic_velocity_invariant_domain_eLpNorm`.
- Theorem 3.2 (`\label{thm:inward_wave_supersonic}`, lines 341–400):
  `outward_supersonic_wave_character_transitions`.
- Theorem 3.3 (lines 405–485): `outward_supersonic_invariant_rarefaction`,
  `outward_supersonic_invariant_compression`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2603_09929

open Set Filter Topology Metric MeasureTheory

/-! ### 0. Continuous `L^∞` Essential-Supremum Bridge on `[a, b]` -/

section EssSupBridges

/-- For a continuous nonnegative function `f` on a non-degenerate closed interval `[a, b]`
(`a < b`), its `L^∞` seminorm `eLpNorm f ⊤ (volume.restrict (Icc a b))` has `.toReal` equal to
`sSup (f '' Icc a b)`. -/
private lemma eLpNorm_top_toReal_eq_sSup_Icc {a b : ℝ} {f : ℝ → ℝ}
    (hab : a < b) (hf_cont : ContinuousOn f (Icc a b)) (hf_nn : ∀ r ∈ Icc a b, 0 ≤ f r) :
    (eLpNorm f ⊤ (volume.restrict (Icc a b))).toReal = sSup (f '' Icc a b) := by
  have hne : (Icc a b).Nonempty := ⟨a, left_mem_Icc.mpr hab.le⟩
  obtain ⟨r₀, hr₀, hr₀_max⟩ := isCompact_Icc.exists_isMaxOn hne hf_cont
  set M : ℝ := f r₀
  have hM_eq : sSup (f '' Icc a b) = M :=
    IsGreatest.csSup_eq ⟨⟨r₀, hr₀, rfl⟩, fun y ⟨r, hr, hry⟩ ↦ hry ▸ hr₀_max hr⟩
  rw [hM_eq]
  have hM_nn : 0 ≤ M := hf_nn r₀ hr₀
  have hf_meas : AEStronglyMeasurable f (volume.restrict (Icc a b)) :=
    hf_cont.aestronglyMeasurable measurableSet_Icc
  have hle : eLpNorm f ⊤ (volume.restrict (Icc a b)) ≤ ENNReal.ofReal M := by
    rw [eLpNorm_exponent_top hf_meas]
    refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    rw [Real.eNorm_eq_ofReal (hf_nn r hr)]
    exact ENNReal.ofReal_le_ofReal (hr₀_max hr)
  have hfin : eLpNorm f ⊤ (volume.restrict (Icc a b)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have hle_real : (eLpNorm f ⊤ (volume.restrict (Icc a b))).toReal ≤ M := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rwa [ENNReal.toReal_ofReal hM_nn] at this
  have hge_real : M ≤ (eLpNorm f ⊤ (volume.restrict (Icc a b))).toReal := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    by_cases hεM : M ≤ ε
    · linarith [ENNReal.toReal_nonneg (a := eLpNorm f ⊤ (volume.restrict (Icc a b)))]
    · push Not at hεM
      have hcont_at : ContinuousWithinAt f (Icc a b) r₀ := hf_cont r₀ hr₀
      have hev : ∀ᶠ r in 𝓝[Icc a b] r₀, M - ε < f r :=
        hcont_at.tendsto.eventually (Ioi_mem_nhds (by linarith))
      obtain ⟨δ, hδ, hδ_prop⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev)
      let u : ℝ := max a (r₀ - δ / 2)
      let v : ℝ := min b (r₀ + δ / 2)
      have huv : u < v := by
        dsimp only [u, v]
        refine max_lt (lt_min hab (by linarith [hr₀.1]))
          (lt_min (by linarith [hr₀.2]) (by linarith))
      have hIoo_sub : Ioo u v ⊆ Icc a b := fun r hr ↦
        ⟨(le_max_left _ _).trans hr.1.le, hr.2.le.trans (min_le_left _ _)⟩
      have hIoo_gt : ∀ r ∈ Ioo u v, ENNReal.ofReal (M - ε) < ‖f r‖ₑ := by
        intro r hr
        have hr_Icc : r ∈ Icc a b := hIoo_sub hr
        have hdist : dist r r₀ < δ := by
          rw [Real.dist_eq, abs_lt]
          have h1 : r₀ - δ / 2 < r := lt_of_le_of_lt (le_max_right _ _) hr.1
          have h2 : r < r₀ + δ / 2 := lt_of_lt_of_le hr.2 (min_le_right _ _)
          exact ⟨by linarith, by linarith⟩
        have hgt : M - ε < f r := hδ_prop hdist hr_Icc
        rw [Real.eNorm_eq_ofReal (hf_nn r hr_Icc)]
        exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (sub_nonneg.mpr hεM.le) hgt)).mpr hgt
      have hmeas_pos : 0 < volume.restrict (Icc a b) {r | ENNReal.ofReal (M - ε) < ‖f r‖ₑ} := by
        have hsub : Ioo u v ⊆ {r | ENNReal.ofReal (M - ε) < ‖f r‖ₑ} := hIoo_gt
        calc (0 : ENNReal) < volume (Ioo u v) := by
              rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr huv)
          _ = volume.restrict (Icc a b) (Ioo u v) := by
              rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr hIoo_sub]
          _ ≤ volume.restrict (Icc a b) {r | ENNReal.ofReal (M - ε) < ‖f r‖ₑ} :=
              measure_mono hsub
      have hle_ess : ENNReal.ofReal (M - ε) ≤ eLpNorm f ⊤ (volume.restrict (Icc a b)) := by
        rw [eLpNorm_exponent_top hf_meas]
        by_contra hnot
        push Not at hnot
        have hae : ∀ᵐ r ∂volume.restrict (Icc a b), ‖f r‖ₑ ≤ ENNReal.ofReal (M - ε) := by
          filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := volume.restrict (Icc a b))] with r hr
          exact hr.trans hnot.le
        have hzero : volume.restrict (Icc a b) {r | ENNReal.ofReal (M - ε) < ‖f r‖ₑ} = 0 := by
          rw [ae_iff] at hae
          convert hae using 2
          ext r; simp only [not_le]
        exact hmeas_pos.ne' hzero
      have htoReal := ENNReal.toReal_mono hfin hle_ess
      rw [ENNReal.toReal_ofReal (sub_nonneg.mpr hεM.le)] at htoReal
      linarith
  exact le_antisymm hle_real hge_real

end EssSupBridges

/-! ### 1. Theorem 3.1: Invariant Velocity Domain for Outward Supersonic Data -/

section Theorem31

/-- Along any 1-characteristic curve `γ` on `[0, T]` starting at `0 < c₁(γ 0, 0)` of a `C¹`
radially symmetric `γ = 3` Euler solution with `0 ≤ m`, the characteristic speed `c₁(γ t, t)`
is monotonically nondecreasing and therefore satisfies `c₁(γ 0, 0) ≤ c₁(γ t, t)` on `[0, T]`. -/
theorem charSpeed1_ge_init_along_flow {m K T : ℝ} {U : Set (ℝ × ℝ)}
    {ρ u : ℝ × ℝ → ℝ} {γ : ℝ → ℝ}
    (hT : 0 ≤ T) (hU : IsOpen U) (hm : 0 ≤ m) (hK : 0 < K)
    (hsol : IsRadialEulerSolution m K 3 U ρ u)
    (hρ : ContDiffOn ℝ 1 ρ U) (hu : ContDiffOn ℝ 1 u U)
    (hγ : ∀ t ∈ Icc 0 T, (γ t, t) ∈ U ∧ HasDerivAt γ (charSpeed1 K 3 ρ u (γ t, t)) t)
    (hc1_init : 0 < charSpeed1 K 3 ρ u (γ 0, 0)) :
    MonotoneOn (fun t ↦ charSpeed1 K 3 ρ u (γ t, t)) (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, charSpeed1 K 3 ρ u (γ 0, 0) ≤ charSpeed1 K 3 ρ u (γ t, t) := by
  set c₁ := charSpeed1 K 3 ρ u
  set c₂ := charSpeed2 K 3 ρ u
  let g : ℝ → ℝ := fun t ↦ c₁ (γ t, t)
  let g' : ℝ → ℝ := fun t ↦ (m / (4 * γ t)) * ((c₂ (γ t, t)) ^ 2 - (c₁ (γ t, t)) ^ 2)
  have hg_deriv : ∀ t ∈ Icc 0 T, HasDerivAt g (g' t) t := fun t ht ↦ by
    have hmem := (hγ t ht).1
    have hρd := (hρ.contDiffAt (hU.mem_nhds hmem)).differentiableAt one_ne_zero
    have hud := (hu.contDiffAt (hU.mem_nhds hmem)).differentiableAt one_ne_zero
    exact hasDerivAt_charSpeed1_along_flow hK hsol hmem hρd hud (hγ t ht).2
  have hg_cont : ContinuousOn g (Icc 0 T) := fun t ht ↦
    (hg_deriv t ht).continuousAt.continuousWithinAt
  have hg_pos : ∀ t ∈ Icc 0 T, 0 < g t := by
    rcases eq_or_lt_of_le hm with rfl | hm_pos
    · have hzero : ∀ t ∈ Icc 0 T, g' t = 0 := fun t _ ↦ by simp [g']
      have hconst : ∀ t ∈ Icc 0 T, g t = g 0 := fun t ht ↦ by
        have hle := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T) hg_cont
          (fun s hs ↦ (hg_deriv s (interior_subset hs)).hasDerivWithinAt)
          (fun s hs ↦ by rw [hzero s (interior_subset hs)]) (left_mem_Icc.mpr hT) ht ht.1
        have hge := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) hg_cont
          (fun s hs ↦ (hg_deriv s (interior_subset hs)).hasDerivWithinAt)
          (fun s hs ↦ by rw [hzero s (interior_subset hs)]) (left_mem_Icc.mpr hT) ht ht.1
        exact le_antisymm hge hle
      intro t ht; rw [hconst t ht]; exact hc1_init
    · have hpos_Ioc := pos_on_Ioc_of_start_nonneg_of_pos_at_zero hT hg_cont hg_deriv
        (fun t ht hzero ↦ by
          have hmem := (hγ t ht).1
          have hr_pos : 0 < γ t := (hsol _ hmem).1
          have hc2_pos : 0 < c₂ (γ t, t) := by
            have hlt := charSpeed1_lt_charSpeed2 (u := u) hK (by norm_num : (0 : ℝ) < 3)
              (hsol _ hmem).2.1
            linarith [hzero]
          dsimp only [g']
          rw [show c₁ (γ t, t) = 0 from hzero]
          have hsq : 0 < (c₂ (γ t, t)) ^ 2 - 0 ^ 2 := by nlinarith
          exact mul_pos (div_pos hm_pos (by positivity)) hsq)
        hc1_init.le
      intro t ht
      rcases eq_or_lt_of_le ht.1 with rfl | hpos
      · exact hc1_init
      · exact hpos_Ioc t ⟨hpos, ht.2⟩
  have hmono : MonotoneOn g (Icc 0 T) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T) hg_cont
      (fun t ht ↦ (hg_deriv t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht ↦ ?_)
    have ht_Icc : t ∈ Icc 0 T := interior_subset ht
    have hmem := (hγ t ht_Icc).1
    have hr_pos : 0 < γ t := (hsol _ hmem).1
    have hc1_pos : 0 < c₁ (γ t, t) := hg_pos t ht_Icc
    have hlt : c₁ (γ t, t) < c₂ (γ t, t) :=
      charSpeed1_lt_charSpeed2 hK (by norm_num : (0 : ℝ) < 3) (hsol _ hmem).2.1
    dsimp only [g']
    exact mul_nonneg (div_nonneg hm (by positivity)) (by nlinarith)
  exact ⟨hmono, fun t ht ↦ hmono (left_mem_Icc.mpr hT) ht ht.1⟩

/-- Invariant velocity domain for outward supersonic data: if `(ρ, u)` is a `C¹` radially
symmetric `γ = 3` Euler solution on open `U` with `0 ≤ m`, `0 < K`, `a ≤ b`, `0 ≤ T`,
characteristic flows `ξ, ψ` on `[a, b] × [0, T]`, and `0 < c₁(r, 0)` on `[a, b]`, then for all
`p ∈ D([a, b], T)`:
1. `0 < sInf ((fun r ↦ c₁ (r, 0)) '' Icc a b) ≤ c₁ p`,
2. `c₁ p < c₂ p ≤ sSup ((fun r ↦ c₂ (r, 0)) '' Icc a b)`. -/
theorem outward_supersonic_velocity_invariant_domain {m K a b T : ℝ} {U : Set (ℝ × ℝ)}
    {ρ u ξ ψ : ℝ × ℝ → ℝ}
    (hab : a ≤ b) (hT : 0 ≤ T) (hU : IsOpen U) (hm : 0 ≤ m) (hK : 0 < K)
    (hsol : IsRadialEulerSolution m K 3 U ρ u)
    (hρ : ContDiffOn ℝ 1 ρ U) (hu : ContDiffOn ℝ 1 u U)
    (hξ : IsCharFlow (charSpeed1 K 3 ρ u) (Icc a b) T U ξ)
    (hψ : IsCharFlow (charSpeed2 K 3 ρ u) (Icc a b) T U ψ)
    (hinit : ∀ r ∈ Icc a b, 0 < charSpeed1 K 3 ρ u (r, 0)) :
    0 < sInf ((fun r ↦ charSpeed1 K 3 ρ u (r, 0)) '' Icc a b) ∧
    ∀ p ∈ domainOfInfluence ξ ψ (Icc a b) T,
      sInf ((fun r ↦ charSpeed1 K 3 ρ u (r, 0)) '' Icc a b) ≤ charSpeed1 K 3 ρ u p ∧
      charSpeed1 K 3 ρ u p < charSpeed2 K 3 ρ u p ∧
      charSpeed2 K 3 ρ u p ≤ sSup ((fun r ↦ charSpeed2 K 3 ρ u (r, 0)) '' Icc a b) := by
  set c₁ := charSpeed1 K 3 ρ u
  set c₂ := charSpeed2 K 3 ρ u
  set D := domainOfInfluence ξ ψ (Icc a b) T
  have hc₁_c1 : ContDiffOn ℝ 1 c₁ U := contDiffOn_charSpeed1_gamma_three hρ hu
  have hc₂_c1 : ContDiffOn ℝ 1 c₂ U := contDiffOn_charSpeed2_gamma_three hρ hu
  have hspeed : ∀ p ∈ U, c₁ p < c₂ p := fun p hp ↦
    charSpeed1_lt_charSpeed2 hK (by norm_num : (0 : ℝ) < 3) (hsol p hp).2.1
  have hinit_sub : ∀ r ∈ Icc a b, (r, 0) ∈ U := fun r hr ↦ by
    have h0 := ((hξ.2 r hr).2 0 (left_mem_Icc.mpr hT)).1
    rwa [(hξ.2 r hr).1] at h0
  have hc1_init_cont : ContinuousOn (fun r ↦ c₁ (r, 0)) (Icc a b) :=
    hc₁_c1.continuousOn.comp (continuousOn_id.prodMk continuousOn_const) hinit_sub
  have hc2_init_cont : ContinuousOn (fun r ↦ c₂ (r, 0)) (Icc a b) :=
    hc₂_c1.continuousOn.comp (continuousOn_id.prodMk continuousOn_const) hinit_sub
  have hne : (Icc a b).Nonempty := ⟨a, left_mem_Icc.mpr hab⟩
  obtain ⟨rmin, hrmin, hrmin_le⟩ := isCompact_Icc.exists_isMinOn hne hc1_init_cont
  obtain ⟨rmax, hrmax, hrmax_ge⟩ := isCompact_Icc.exists_isMaxOn hne hc2_init_cont
  have hsInf_eq : sInf ((fun r ↦ c₁ (r, 0)) '' Icc a b) = c₁ (rmin, 0) :=
    IsLeast.csInf_eq ⟨⟨rmin, hrmin, rfl⟩, fun y ⟨r, hr, hry⟩ ↦ hry ▸ hrmin_le hr⟩
  have hsSup_eq : sSup ((fun r ↦ c₂ (r, 0)) '' Icc a b) = c₂ (rmax, 0) :=
    IsGreatest.csSup_eq ⟨⟨rmax, hrmax, rfl⟩, fun y ⟨r, hr, hry⟩ ↦ hry ▸ hrmax_ge hr⟩
  have hsInf_pos : 0 < sInf ((fun r ↦ c₁ (r, 0)) '' Icc a b) := by
    rw [hsInf_eq]; exact hinit rmin hrmin
  -- Step 1: lower bound on c₁ throughout D([a, b], T)
  have hc1_lb : ∀ p ∈ D, sInf ((fun r ↦ c₁ (r, 0)) '' Icc a b) ≤ c₁ p := by
    rintro ⟨r, t⟩ ⟨ht, _, _, r₂, hr₂, _, hξr⟩
    have hge := (charSpeed1_ge_init_along_flow hT hU hm hK hsol hρ hu (hξ.2 r₂ hr₂).2
      (by rw [(hξ.2 r₂ hr₂).1]; exact hinit r₂ hr₂)).2 t ht
    rw [(hξ.2 r₂ hr₂).1, hξr] at hge
    rw [hsInf_eq]
    exact (hrmin_le hr₂).trans hge
  refine ⟨hsInf_pos, fun p hpD ↦ ⟨hc1_lb p hpD,
    hspeed p (domainOfInfluence_subset_of_isCharFlow hξ hpD), ?_⟩⟩
  -- Step 2: upper bound on c₂ along backward-invariant 2-characteristic ψ(r₁, ·)
  rcases p with ⟨r, t⟩
  have hptD : (r, t) ∈ D := hpD
  obtain ⟨ht, r₁, hr₁, _, _, hψr, _⟩ := hpD
  let g : ℝ → ℝ := fun s ↦ c₂ (ψ (r₁, s), s)
  have hψ_mem : ∀ s ∈ Icc 0 t, (ψ (r₁, s), s) ∈ D := fun s hs ↦
    backward_mem_domainOfInfluence_psi hab hU hc₁_c1 hc₂_c1 hspeed hξ hψ hr₁
      (by rw [hψr]; exact hptD) hs
  have hg_deriv : ∀ s ∈ Icc 0 t, HasDerivAt g
      (-((m / (4 * ψ (r₁, s))) *
        ((c₂ (ψ (r₁, s), s)) ^ 2 - (c₁ (ψ (r₁, s), s)) ^ 2))) s := fun s hs ↦ by
    have hfl := (hψ.2 r₁ hr₁).2 s ⟨hs.1, hs.2.trans ht.2⟩
    have hρd := (hρ.contDiffAt (hU.mem_nhds hfl.1)).differentiableAt one_ne_zero
    have hud := (hu.contDiffAt (hU.mem_nhds hfl.1)).differentiableAt one_ne_zero
    exact hasDerivAt_charSpeed2_along_flow hK hsol hfl.1 hρd hud hfl.2
  have hg_anti : AntitoneOn g (Icc 0 t) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t)
      (fun s hs ↦ (hg_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hg_deriv s (interior_subset hs)).hasDerivWithinAt)
      (fun s hs ↦ ?_)
    have hs_Icc : s ∈ Icc 0 t := interior_subset hs
    have hsD := hψ_mem s hs_Icc
    have hsU := domainOfInfluence_subset_of_isCharFlow hξ hsD
    have hr_pos : 0 < ψ (r₁, s) := (hsol _ hsU).1
    have hc1_pos : 0 < c₁ (ψ (r₁, s), s) := hsInf_pos.trans_le (hc1_lb _ hsD)
    have hlt : c₁ (ψ (r₁, s), s) < c₂ (ψ (r₁, s), s) := hspeed _ hsU
    have hnn : 0 ≤ (m / (4 * ψ (r₁, s))) *
        ((c₂ (ψ (r₁, s), s)) ^ 2 - (c₁ (ψ (r₁, s), s)) ^ 2) :=
      mul_nonneg (div_nonneg hm (by positivity)) (by nlinarith)
    linarith
  have hle_init : c₂ (r, t) ≤ c₂ (r₁, 0) := by
    have h := hg_anti (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1) ht.1
    dsimp only [g] at h
    rwa [hψr, (hψ.2 r₁ hr₁).1] at h
  rw [hsSup_eq]
  exact hle_init.trans (hrmax_ge hr₁)

/-- `L^∞` form of the outward supersonic velocity invariant domain: when `a < b`, the upper
bound on `c₂` over `D([a, b], T)` reads `c₂ p ≤ ‖c₂(·, 0)‖_{L^∞([a, b])}` in terms of
`MeasureTheory.eLpNorm`. -/
theorem outward_supersonic_velocity_invariant_domain_eLpNorm {m K a b T : ℝ} {U : Set (ℝ × ℝ)}
    {ρ u ξ ψ : ℝ × ℝ → ℝ}
    (hab : a < b) (hT : 0 ≤ T) (hU : IsOpen U) (hm : 0 ≤ m) (hK : 0 < K)
    (hsol : IsRadialEulerSolution m K 3 U ρ u)
    (hρ : ContDiffOn ℝ 1 ρ U) (hu : ContDiffOn ℝ 1 u U)
    (hξ : IsCharFlow (charSpeed1 K 3 ρ u) (Icc a b) T U ξ)
    (hψ : IsCharFlow (charSpeed2 K 3 ρ u) (Icc a b) T U ψ)
    (hinit : ∀ r ∈ Icc a b, 0 < charSpeed1 K 3 ρ u (r, 0)) :
    ∀ p ∈ domainOfInfluence ξ ψ (Icc a b) T,
      sInf ((fun r ↦ charSpeed1 K 3 ρ u (r, 0)) '' Icc a b) ≤ charSpeed1 K 3 ρ u p ∧
      charSpeed2 K 3 ρ u p ≤
        (eLpNorm (fun r ↦ charSpeed2 K 3 ρ u (r, 0)) ⊤ (volume.restrict (Icc a b))).toReal := by
  have hthm := outward_supersonic_velocity_invariant_domain hab.le hT hU hm hK hsol hρ hu hξ hψ
    hinit
  have hinit_sub : ∀ r ∈ Icc a b, (r, 0) ∈ U := fun r hr ↦ by
    have h0 := ((hξ.2 r hr).2 0 (left_mem_Icc.mpr hT)).1
    rwa [(hξ.2 r hr).1] at h0
  have hc2_cont : ContinuousOn (fun r ↦ charSpeed2 K 3 ρ u (r, 0)) (Icc a b) :=
    (contDiffOn_charSpeed2_gamma_three hρ hu).continuousOn.comp
      (continuousOn_id.prodMk continuousOn_const) hinit_sub
  have hc2_nn : ∀ r ∈ Icc a b, 0 ≤ charSpeed2 K 3 ρ u (r, 0) := fun r hr ↦
    ((hinit r hr).trans
      (charSpeed1_lt_charSpeed2 hK (by norm_num : (0 : ℝ) < 3)
        (hsol _ (hinit_sub r hr)).2.1)).le
  rw [eLpNorm_top_toReal_eq_sSup_Icc hab hc2_cont hc2_nn]
  exact fun p hp ↦ ⟨(hthm.2 p hp).1, (hthm.2 p hp).2.2⟩

end Theorem31

/-! ### 2. Theorem 3.2: Wave-Character Transitions in Outward Supersonic Flow -/

section Theorem32

/-- Outward supersonic wave-character transition (`0 < c₁ < c₂`, 1-rarefaction driving 2-wave):
if the 1-wave is rarefactive (`β > 0`) at a zero of `α` along a 2-characteristic, then the
2-wave transitions strictly from compression to rarefaction (`C → R`) and cannot transition
from `R` to `C`. -/
theorem outward_supersonic_twoWave_CToR_of_oneRarefaction {m K : ℝ} {U : Set (ℝ × ℝ)}
    {ρ u : ℝ × ℝ → ℝ} {γ : ℝ → ℝ} {tStar : ℝ}
    (hU : IsOpen U) (hm : 0 < m) (hK : 0 < K)
    (hsol : IsRadialEulerSolution m K 3 U ρ u)
    (hρ : ContDiffOn ℝ 2 ρ U) (hu : ContDiffOn ℝ 2 u U)
    (hmem : (γ tStar, tStar) ∈ U)
    (hγ : HasDerivAt γ (charSpeed2 K 3 ρ u (γ tStar, tStar)) tStar)
    (hc1_pos : 0 < charSpeed1 K 3 ρ u (γ tStar, tStar))
    (h1R : IsOneRarefaction m K 3 ρ u (γ tStar, tStar))
    (hα0 : gradAlpha m K 3 ρ u (γ tStar, tStar) = 0) :
    ChangesCToR (fun t ↦ gradAlpha m K 3 ρ u (γ t, t)) tStar ∧
      ¬ ChangesRToC (fun t ↦ gradAlpha m K 3 ρ u (γ t, t)) tStar := by
  have hc2_pos : 0 < charSpeed2 K 3 ρ u (γ tStar, tStar) :=
    hc1_pos.trans (charSpeed1_lt_charSpeed2 hK (by norm_num) (hsol _ hmem).2.1)
  have hr_pos : 0 < γ tStar := (hsol _ hmem).1
  have hd := hasDerivAt_gradAlpha_along_flow hU hK hsol hρ hu hmem hc1_pos.ne' hc2_pos.ne' hγ
  refine changesCToR_of_hasDerivAt_pos hd hα0 ?_
  rw [hα0]
  have hβ_pos : 0 < gradBeta m K 3 ρ u (γ tStar, tStar) := h1R
  have hcoeff : 0 < m * (charSpeed1 K 3 ρ u (γ tStar, tStar)) ^ 2 /
      (2 * γ tStar * charSpeed2 K 3 ρ u (γ tStar, tStar)) :=
    div_pos (mul_pos hm (sq_pos_of_pos hc1_pos)) (by positivity)
  nlinarith

/-- Outward supersonic wave-character transition (`0 < c₁ < c₂`, 1-compression driving 2-wave):
if the 1-wave is compressive (`β < 0`) at a zero of `α` along a 2-characteristic, then the
2-wave transitions strictly from rarefaction to compression (`R → C`) and cannot transition
from `C` to `R`. -/
theorem outward_supersonic_twoWave_RToC_of_oneCompression {m K : ℝ} {U : Set (ℝ × ℝ)}
    {ρ u : ℝ × ℝ → ℝ} {γ : ℝ → ℝ} {tStar : ℝ}
    (hU : IsOpen U) (hm : 0 < m) (hK : 0 < K)
    (hsol : IsRadialEulerSolution m K 3 U ρ u)
    (hρ : ContDiffOn ℝ 2 ρ U) (hu : ContDiffOn ℝ 2 u U)
    (hmem : (γ tStar, tStar) ∈ U)
    (hγ : HasDerivAt γ (charSpeed2 K 3 ρ u (γ tStar, tStar)) tStar)
    (hc1_pos : 0 < charSpeed1 K 3 ρ u (γ tStar, tStar))
    (h1C : IsOneCompression m K 3 ρ u (γ tStar, tStar))
    (hα0 : gradAlpha m K 3 ρ u (γ tStar, tStar) = 0) :
    ChangesRToC (fun t ↦ gradAlpha m K 3 ρ u (γ t, t)) tStar ∧
      ¬ ChangesCToR (fun t ↦ gradAlpha m K 3 ρ u (γ t, t)) tStar := by
  have hc2_pos : 0 < charSpeed2 K 3 ρ u (γ tStar, tStar) :=
    hc1_pos.trans (charSpeed1_lt_charSpeed2 hK (by norm_num) (hsol _ hmem).2.1)
  have hr_pos : 0 < γ tStar := (hsol _ hmem).1
  have hd := hasDerivAt_gradAlpha_along_flow hU hK hsol hρ hu hmem hc1_pos.ne' hc2_pos.ne' hγ
  refine changesRToC_of_hasDerivAt_neg hd hα0 ?_
  rw [hα0]
  have hβ_neg : gradBeta m K 3 ρ u (γ tStar, tStar) < 0 := h1C
  have hcoeff : 0 < m * (charSpeed1 K 3 ρ u (γ tStar, tStar)) ^ 2 /
      (2 * γ tStar * charSpeed2 K 3 ρ u (γ tStar, tStar)) :=
    div_pos (mul_pos hm (sq_pos_of_pos hc1_pos)) (by positivity)
  nlinarith

/-- Outward supersonic wave-character transition (`0 < c₁ < c₂`, 2-rarefaction driving 1-wave):
if the 2-wave is rarefactive (`α > 0`) at a zero of `β` along a 1-characteristic, then the
1-wave transitions strictly from compression to rarefaction (`C → R`) and cannot transition
from `R` to `C`. -/
theorem outward_supersonic_oneWave_CToR_of_twoRarefaction {m K : ℝ} {U : Set (ℝ × ℝ)}
    {ρ u : ℝ × ℝ → ℝ} {γ : ℝ → ℝ} {tStar : ℝ}
    (hU : IsOpen U) (hm : 0 < m) (hK : 0 < K)
    (hsol : IsRadialEulerSolution m K 3 U ρ u)
    (hρ : ContDiffOn ℝ 2 ρ U) (hu : ContDiffOn ℝ 2 u U)
    (hmem : (γ tStar, tStar) ∈ U)
    (hγ : HasDerivAt γ (charSpeed1 K 3 ρ u (γ tStar, tStar)) tStar)
    (hc1_pos : 0 < charSpeed1 K 3 ρ u (γ tStar, tStar))
    (h2R : IsTwoRarefaction m K 3 ρ u (γ tStar, tStar))
    (hβ0 : gradBeta m K 3 ρ u (γ tStar, tStar) = 0) :
    ChangesCToR (fun t ↦ gradBeta m K 3 ρ u (γ t, t)) tStar ∧
      ¬ ChangesRToC (fun t ↦ gradBeta m K 3 ρ u (γ t, t)) tStar := by
  have hc2_pos : 0 < charSpeed2 K 3 ρ u (γ tStar, tStar) :=
    hc1_pos.trans (charSpeed1_lt_charSpeed2 hK (by norm_num) (hsol _ hmem).2.1)
  have hr_pos : 0 < γ tStar := (hsol _ hmem).1
  have hd := hasDerivAt_gradBeta_along_flow hU hK hsol hρ hu hmem hc1_pos.ne' hc2_pos.ne' hγ
  refine changesCToR_of_hasDerivAt_pos hd hβ0 ?_
  rw [hβ0]
  have hα_pos : 0 < gradAlpha m K 3 ρ u (γ tStar, tStar) := h2R
  have hcoeff : 0 < m * (charSpeed2 K 3 ρ u (γ tStar, tStar)) ^ 2 /
      (2 * γ tStar * charSpeed1 K 3 ρ u (γ tStar, tStar)) :=
    div_pos (mul_pos hm (sq_pos_of_pos hc2_pos)) (by positivity)
  nlinarith

/-- Outward supersonic wave-character transition (`0 < c₁ < c₂`, 2-compression driving 1-wave):
if the 2-wave is compressive (`α < 0`) at a zero of `β` along a 1-characteristic, then the
1-wave transitions strictly from rarefaction to compression (`R → C`) and cannot transition
from `C` to `R`. -/
theorem outward_supersonic_oneWave_RToC_of_twoCompression {m K : ℝ} {U : Set (ℝ × ℝ)}
    {ρ u : ℝ × ℝ → ℝ} {γ : ℝ → ℝ} {tStar : ℝ}
    (hU : IsOpen U) (hm : 0 < m) (hK : 0 < K)
    (hsol : IsRadialEulerSolution m K 3 U ρ u)
    (hρ : ContDiffOn ℝ 2 ρ U) (hu : ContDiffOn ℝ 2 u U)
    (hmem : (γ tStar, tStar) ∈ U)
    (hγ : HasDerivAt γ (charSpeed1 K 3 ρ u (γ tStar, tStar)) tStar)
    (hc1_pos : 0 < charSpeed1 K 3 ρ u (γ tStar, tStar))
    (h2C : IsTwoCompression m K 3 ρ u (γ tStar, tStar))
    (hβ0 : gradBeta m K 3 ρ u (γ tStar, tStar) = 0) :
    ChangesRToC (fun t ↦ gradBeta m K 3 ρ u (γ t, t)) tStar ∧
      ¬ ChangesCToR (fun t ↦ gradBeta m K 3 ρ u (γ t, t)) tStar := by
  have hc2_pos : 0 < charSpeed2 K 3 ρ u (γ tStar, tStar) :=
    hc1_pos.trans (charSpeed1_lt_charSpeed2 hK (by norm_num) (hsol _ hmem).2.1)
  have hr_pos : 0 < γ tStar := (hsol _ hmem).1
  have hd := hasDerivAt_gradBeta_along_flow hU hK hsol hρ hu hmem hc1_pos.ne' hc2_pos.ne' hγ
  refine changesRToC_of_hasDerivAt_neg hd hβ0 ?_
  rw [hβ0]
  have hα_neg : gradAlpha m K 3 ρ u (γ tStar, tStar) < 0 := h2C
  have hcoeff : 0 < m * (charSpeed2 K 3 ρ u (γ tStar, tStar)) ^ 2 /
      (2 * γ tStar * charSpeed1 K 3 ρ u (γ tStar, tStar)) :=
    div_pos (mul_pos hm (sq_pos_of_pos hc2_pos)) (by positivity)
  nlinarith

/-- Complete wave-character transition classification for outward supersonic `C²` radially
symmetric `γ = 3` Euler flows (`0 < c₁ < c₂`, `m > 0`). -/
theorem outward_supersonic_wave_character_transitions {m K : ℝ} {U : Set (ℝ × ℝ)}
    {ρ u : ℝ × ℝ → ℝ} (hU : IsOpen U) (hm : 0 < m) (hK : 0 < K)
    (hsol : IsRadialEulerSolution m K 3 U ρ u)
    (hρ : ContDiffOn ℝ 2 ρ U) (hu : ContDiffOn ℝ 2 u U) :
    (∀ (γ : ℝ → ℝ) (tStar : ℝ), (γ tStar, tStar) ∈ U →
      HasDerivAt γ (charSpeed2 K 3 ρ u (γ tStar, tStar)) tStar →
      0 < charSpeed1 K 3 ρ u (γ tStar, tStar) →
      IsOneRarefaction m K 3 ρ u (γ tStar, tStar) →
      gradAlpha m K 3 ρ u (γ tStar, tStar) = 0 →
      ChangesCToR (fun t ↦ gradAlpha m K 3 ρ u (γ t, t)) tStar ∧
        ¬ ChangesRToC (fun t ↦ gradAlpha m K 3 ρ u (γ t, t)) tStar) ∧
    (∀ (γ : ℝ → ℝ) (tStar : ℝ), (γ tStar, tStar) ∈ U →
      HasDerivAt γ (charSpeed2 K 3 ρ u (γ tStar, tStar)) tStar →
      0 < charSpeed1 K 3 ρ u (γ tStar, tStar) →
      IsOneCompression m K 3 ρ u (γ tStar, tStar) →
      gradAlpha m K 3 ρ u (γ tStar, tStar) = 0 →
      ChangesRToC (fun t ↦ gradAlpha m K 3 ρ u (γ t, t)) tStar ∧
        ¬ ChangesCToR (fun t ↦ gradAlpha m K 3 ρ u (γ t, t)) tStar) ∧
    (∀ (γ : ℝ → ℝ) (tStar : ℝ), (γ tStar, tStar) ∈ U →
      HasDerivAt γ (charSpeed1 K 3 ρ u (γ tStar, tStar)) tStar →
      0 < charSpeed1 K 3 ρ u (γ tStar, tStar) →
      IsTwoRarefaction m K 3 ρ u (γ tStar, tStar) →
      gradBeta m K 3 ρ u (γ tStar, tStar) = 0 →
      ChangesCToR (fun t ↦ gradBeta m K 3 ρ u (γ t, t)) tStar ∧
        ¬ ChangesRToC (fun t ↦ gradBeta m K 3 ρ u (γ t, t)) tStar) ∧
    (∀ (γ : ℝ → ℝ) (tStar : ℝ), (γ tStar, tStar) ∈ U →
      HasDerivAt γ (charSpeed1 K 3 ρ u (γ tStar, tStar)) tStar →
      0 < charSpeed1 K 3 ρ u (γ tStar, tStar) →
      IsTwoCompression m K 3 ρ u (γ tStar, tStar) →
      gradBeta m K 3 ρ u (γ tStar, tStar) = 0 →
      ChangesRToC (fun t ↦ gradBeta m K 3 ρ u (γ t, t)) tStar ∧
        ¬ ChangesCToR (fun t ↦ gradBeta m K 3 ρ u (γ t, t)) tStar) :=
  ⟨fun _ _ hmem hγ hc1 h1R hα0 ↦
      outward_supersonic_twoWave_CToR_of_oneRarefaction hU hm hK hsol hρ hu hmem hγ hc1 h1R hα0,
   fun _ _ hmem hγ hc1 h1C hα0 ↦
      outward_supersonic_twoWave_RToC_of_oneCompression hU hm hK hsol hρ hu hmem hγ hc1 h1C hα0,
   fun _ _ hmem hγ hc1 h2R hβ0 ↦
      outward_supersonic_oneWave_CToR_of_twoRarefaction hU hm hK hsol hρ hu hmem hγ hc1 h2R hβ0,
   fun _ _ hmem hγ hc1 h2C hβ0 ↦
      outward_supersonic_oneWave_RToC_of_twoCompression hU hm hK hsol hρ hu hmem hγ hc1 h2C hβ0⟩

end Theorem32

/-! ### 3. Theorem 3.3: Invariant Rarefaction and Compression Domains (Case 1) -/

section Theorem33

/-- Invariant pure-rarefaction domain (`α > 0, β > 0`) on `D([a, b], T)` for `C²` radially
symmetric `γ = 3` Euler solutions (`0 ≤ m`, `0 < K`) with outward supersonic data
(`0 < c₁(r, 0)` on `[a, b]`). -/
theorem outward_supersonic_invariant_rarefaction {m K a b T : ℝ} {U : Set (ℝ × ℝ)}
    {ρ u ξ ψ : ℝ × ℝ → ℝ}
    (hab : a ≤ b) (hT : 0 ≤ T) (hU : IsOpen U) (hm : 0 ≤ m) (hK : 0 < K)
    (hsol : IsRadialEulerSolution m K 3 U ρ u)
    (hρ : ContDiffOn ℝ 2 ρ U) (hu : ContDiffOn ℝ 2 u U)
    (hξ : IsCharFlow (charSpeed1 K 3 ρ u) (Icc a b) T U ξ)
    (hψ : IsCharFlow (charSpeed2 K 3 ρ u) (Icc a b) T U ψ)
    (hsup : ∀ r ∈ Icc a b, 0 < charSpeed1 K 3 ρ u (r, 0))
    (hα_init : ∀ r ∈ Icc a b, 0 < gradAlpha m K 3 ρ u (r, 0))
    (hβ_init : ∀ r ∈ Icc a b, 0 < gradBeta m K 3 ρ u (r, 0)) :
    ∀ p ∈ domainOfInfluence ξ ψ (Icc a b) T,
      0 < gradAlpha m K 3 ρ u p ∧ 0 < gradBeta m K 3 ρ u p := by
  have hvel := outward_supersonic_velocity_invariant_domain hab hT hU hm hK hsol
    (hρ.of_le (by norm_num)) (hu.of_le (by norm_num)) hξ hψ hsup
  have hpos : ∀ p ∈ domainOfInfluence ξ ψ (Icc a b) T,
      0 < charSpeed1 K 3 ρ u p ∧ 0 < charSpeed2 K 3 ρ u p := fun p hp ↦ by
    have h1 : 0 < charSpeed1 K 3 ρ u p := hvel.1.trans_le (hvel.2 p hp).1
    exact ⟨h1, h1.trans (hvel.2 p hp).2.1⟩
  have hres := coupled_riccati_sign_invariance (sα := 1) (sβ := 1) hab hT hU hK hsol hρ hu hξ hψ
    (fun p hp ↦ ⟨(hpos p hp).1.ne', (hpos p hp).2.ne'⟩)
    (fun p hp ↦ by
      have hr : 0 < p.1 := (hsol p (domainOfInfluence_subset_of_isCharFlow hξ hp)).1
      have hc1 := (hpos p hp).1
      have hc2 := (hpos p hp).2
      constructor <;> simp only [one_mul]
      · exact div_nonneg (mul_nonneg hm (sq_nonneg _)) (by positivity)
      · exact div_nonneg (mul_nonneg hm (sq_nonneg _)) (by positivity))
    (by norm_num) (by norm_num)
    (fun r hr ↦ by simpa only [one_mul] using ⟨hα_init r hr, hβ_init r hr⟩)
  simpa only [one_mul] using hres

/-- Invariant pure-compression domain (`α < 0, β < 0`) on `D([a, b], T)` for `C²` radially
symmetric `γ = 3` Euler solutions (`0 ≤ m`, `0 < K`) with outward supersonic data
(`0 < c₁(r, 0)` on `[a, b]`). -/
theorem outward_supersonic_invariant_compression {m K a b T : ℝ} {U : Set (ℝ × ℝ)}
    {ρ u ξ ψ : ℝ × ℝ → ℝ}
    (hab : a ≤ b) (hT : 0 ≤ T) (hU : IsOpen U) (hm : 0 ≤ m) (hK : 0 < K)
    (hsol : IsRadialEulerSolution m K 3 U ρ u)
    (hρ : ContDiffOn ℝ 2 ρ U) (hu : ContDiffOn ℝ 2 u U)
    (hξ : IsCharFlow (charSpeed1 K 3 ρ u) (Icc a b) T U ξ)
    (hψ : IsCharFlow (charSpeed2 K 3 ρ u) (Icc a b) T U ψ)
    (hsup : ∀ r ∈ Icc a b, 0 < charSpeed1 K 3 ρ u (r, 0))
    (hα_init : ∀ r ∈ Icc a b, gradAlpha m K 3 ρ u (r, 0) < 0)
    (hβ_init : ∀ r ∈ Icc a b, gradBeta m K 3 ρ u (r, 0) < 0) :
    ∀ p ∈ domainOfInfluence ξ ψ (Icc a b) T,
      gradAlpha m K 3 ρ u p < 0 ∧ gradBeta m K 3 ρ u p < 0 := by
  have hvel := outward_supersonic_velocity_invariant_domain hab hT hU hm hK hsol
    (hρ.of_le (by norm_num)) (hu.of_le (by norm_num)) hξ hψ hsup
  have hpos : ∀ p ∈ domainOfInfluence ξ ψ (Icc a b) T,
      0 < charSpeed1 K 3 ρ u p ∧ 0 < charSpeed2 K 3 ρ u p := fun p hp ↦ by
    have h1 : 0 < charSpeed1 K 3 ρ u p := hvel.1.trans_le (hvel.2 p hp).1
    exact ⟨h1, h1.trans (hvel.2 p hp).2.1⟩
  have hres := coupled_riccati_sign_invariance (sα := -1) (sβ := -1) hab hT hU hK hsol hρ hu hξ hψ
    (fun p hp ↦ ⟨(hpos p hp).1.ne', (hpos p hp).2.ne'⟩)
    (fun p hp ↦ by
      have hr : 0 < p.1 := (hsol p (domainOfInfluence_subset_of_isCharFlow hξ hp)).1
      have hc1 := (hpos p hp).1
      have hc2 := (hpos p hp).2
      constructor
      · rw [show (-1 : ℝ) * -1 = 1 by norm_num, one_mul]
        exact div_nonneg (mul_nonneg hm (sq_nonneg _)) (by positivity)
      · rw [show (-1 : ℝ) * -1 = 1 by norm_num, one_mul]
        exact div_nonneg (mul_nonneg hm (sq_nonneg _)) (by positivity))
    (by norm_num) (by norm_num)
    (fun r hr ↦ ⟨by linarith [hα_init r hr], by linarith [hβ_init r hr]⟩)
  intro p hp
  have h := hres p hp
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

end Theorem33

end Papers.arxiv_2603_09929
