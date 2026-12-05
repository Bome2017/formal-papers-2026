module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo Li, Mykhailo Potomkin, "Kinetics of an
   Expanding Bacterial Colony: Continuum Modeling and Analysis", arXiv:2608.22640 (v1),
   https://arxiv.org/abs/2608.22640. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_22640.VerticalProfile

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Order.Monotone
import TauCeti.Topology.Order.MonotoneConvergence

/-!
# Asymptotic Limits and Infinite-Height Vertical Profile

Large-agar, thin-agar, and large-height asymptotic limits of the one-dimensional vertical
steady-state nutrient profile (`arXiv:2608.22640v1`). Establishes thick- and thin-agar interface
limits, the limiting interface concentration `verticalLimZero` (`μ(a, c₀)`), its comparative
statics and sharp `μ = 1` characterization (with the compiling counterexample to the paper's
unguarded squared condition), and existence, uniqueness, regularity, first-order ODE reduction,
and uniform convergence to the infinite-height steady profile `verticalInfSol`.

## Main declarations

* **Thick- and thin-agar limits**: `tendsto_verticalSteadySol_zero_agar_atTop`,
  `tendsto_verticalSteadySol_zero_agar_nhdsWithin`.
* **Limiting concentration `μ(a, c₀)`**: `verticalLimZero`, `verticalLimZero_mem_Ioo`,
  `verticalLimZero_sq_eq`, `verticalLimZero_eq_sqrt`, `verticalLimZero_eq_of_sq_eq`,
  `verticalLimZero_eq_of_sqrt_eq`, `tendsto_verticalSteadySol_at_height_atTop`,
  `tendsto_verticalSteadySol_zero_height_atTop`, `strictAntiOn_verticalLimZero_agar`,
  `tendsto_verticalLimZero_agar_{nhdsWithin, atTop}`, `strictMonoOn_verticalLimZero_c₀`,
  `tendsto_verticalLimZero_c₀_{nhdsWithin, atTop}`, `verticalLimZero_eq_one_iff`,
  `exists_verticalLimZero_ne_one_of_sq_eq`.
* **Infinite-height profile `c_{a, ∞}`**: `IsVerticalInfSol`, `isVerticalInfSol_def`,
  `verticalInfSol`, `verticalInfSol_spec`, `isVerticalInfSol_unique`, `verticalInfSol_eq`,
  `existsUnique_isVerticalInfSol`, `contDiffOn_verticalInfSol_colony`,
  `derivWithin_verticalInfSol_colony_eq_neg_sqrt`, `strictAntiOn_verticalInfSol`,
  `verticalInfSol_bounds`, `strictMonoOn_deriv_verticalInfSol`, `tendsto_verticalInfSol_atTop`,
  `tendsto_deriv_verticalInfSol_atTop`, `verticalInfSol_lt_verticalSteadySol`,
  `tendsto_verticalSteadySol_height_atTop`, `tendstoUniformlyOn_verticalSteadySol_height`.

## Source correspondence

* `li2026bacterial.tex` (`arXiv:2608.22640v1`):
  - Section 3.2 (`\label{UpU0}`, lines 1518–1544) & Section 3.3
    (`\label{p:1Dasymp}`, lines 1972–2404).

## Source discrepancies

* Section 3.3 (`\label{p:1Dasymp}` (ii), line 2005 of `arXiv:2608.22640v1`): the paper states
  "$\mu = 1$ when $\kappa^2 (c_0 - 1)^2 = 2 \ln (e/2)$" without requiring $c_0 > 1$; see
  `exists_verticalLimZero_ne_one_of_sq_eq` and `verticalLimZero_eq_one_iff`.
-/

public section

noncomputable section

open Filter Function Metric Set
open scoped ContDiff NNReal Topology

namespace Papers.arxiv_2608_22640

/-! ### Auxiliary convergence and root lemmas -/

private def infClampVec (_ : ℝ) (u : ℝ) : ℝ := -Real.sqrt (2 * monodPotential (max u 0))

private lemma lipschitzWith_infClampVec (z : ℝ) : LipschitzWith 1 (infClampVec z) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simp only [NNReal.coe_one, one_mul, Real.dist_eq, infClampVec, neg_sub_neg, abs_sub_comm]
    exact abs_sqrt_two_mul_monodPotential_clamp_sub_le x y

private lemma tendsto_monodPotential_zero {ι : Type*} {l : Filter ι} {f : ι → ℝ}
    (hf : Tendsto f l (𝓝 0)) : Tendsto (fun i ↦ monodPotential (f i)) l (𝓝 0) := by
  simpa [Function.comp_def, monodPotential_zero] using
    (contDiffOn_monodPotential.continuousOn.continuousAt (Ioi_mem_nhds (by norm_num))).tendsto.comp
      hf

private lemma tendsto_zero_of_tendsto_monodRate {ι : Type*} {l : Filter ι} {f : ι → ℝ}
    (hnn : ∀ᶠ i in l, 0 ≤ f i) (hlim : Tendsto (fun i ↦ monodRate (f i)) l (𝓝 0)) :
    Tendsto f l (𝓝 0) := by
  rw [Metric.tendsto_nhds] at hlim ⊢
  intro ε hε
  filter_upwards [hnn, hlim (ε / (1 + ε)) (div_pos hε (by linarith))] with i hfi hdist
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (monodRate_nonneg hfi), monodRate_def] at hdist
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hfi]
  have := (div_lt_div_iff₀ (show 0 < 1 + f i by linarith) (show 0 < 1 + ε by linarith)).mp hdist
  linarith

private lemma tendsto_zero_of_tendsto_monodPotential {ι : Type*} {l : Filter ι} {f : ι → ℝ}
    (hnn : ∀ᶠ i in l, 0 ≤ f i) (hlim : Tendsto (fun i ↦ monodPotential (f i)) l (𝓝 0)) :
    Tendsto f l (𝓝 0) := by
  rw [Metric.tendsto_nhds] at hlim ⊢
  intro ε hε
  have hPε : 0 < monodPotential ε := (monodPotential_pos_iff (by linarith)).mpr hε.ne'
  filter_upwards [hnn, hlim (monodPotential ε) hPε] with i hfi hdist
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (monodPotential_nonneg (by linarith))] at hdist
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hfi]
  by_contra hge; push Not at hge
  linarith [strictMonoOn_monodPotential_Ici.monotoneOn (mem_Ici.mpr hε.le) (mem_Ici.mpr hfi) hge]

private lemma tendsto_atTop_of_antitoneOn_Ioi {f : ℝ → ℝ} (hanti : AntitoneOn f (Ioi 0))
    (hbdd : BddBelow (f '' Ioi 0)) : ∃ L : ℝ, Tendsto f atTop (𝓝 L) :=
  have hsub : Ici (1 : ℝ) ⊆ Ioi 0 := fun _ hx ↦ mem_Ioi.mpr (by linarith [mem_Ici.mp hx])
  ⟨⨅ t : Ici (1 : ℝ), f t,
    TauCeti.tendsto_atTop_ciInf_of_antitoneOn_Ici (hanti.mono hsub) (hbdd.mono (image_mono hsub))⟩

private lemma h_mul_monodRate_le_integral {a d₀ c₀ h : ℝ} (ha : 0 < a) (hd₀ : 0 < d₀)
    (hc₀ : 0 < c₀) (hh : 0 < h) :
    h * monodRate (verticalSteadySol a d₀ c₀ h h) ≤
      ∫ s in (0 : ℝ)..h, monodRate (verticalSteadySol a d₀ c₀ h s) := by
  have hψ : ContinuousOn (fun s ↦ monodRate (verticalSteadySol a d₀ c₀ h s)) (Icc 0 h) :=
    contDiffOn_monodRate.continuousOn.comp
      (verticalSteadySol_spec ha hd₀ hc₀ hh).contDiffOn_colony.continuousOn fun s hs ↦
        mem_Ioi.mpr (by linarith [verticalSteadySol_pos ha hd₀ hc₀ hh ⟨by linarith [hs.1], hs.2⟩])
  have hle : (∫ _ in (0 : ℝ)..h, monodRate (verticalSteadySol a d₀ c₀ h h)) ≤
      ∫ s in (0 : ℝ)..h, monodRate (verticalSteadySol a d₀ c₀ h s) :=
    intervalIntegral.integral_mono_on hh.le intervalIntegrable_const
      (hψ.mono (by rw [uIcc_of_le hh.le])).intervalIntegrable fun s hs ↦ monotoneOn_monodRate
        (mem_Ici.mpr (verticalSteadySol_bounds ha hd₀ hc₀ hh).1.le)
        (mem_Ici.mpr (verticalSteadySol_pos ha hd₀ hc₀ hh ⟨by linarith [hs.1], hs.2⟩).le)
        ((strictAntiOn_verticalSteadySol_colony ha hd₀ hc₀ hh).antitoneOn hs ⟨hh.le, le_rfl⟩ hs.2)
  simpa [intervalIntegral.integral_const, smul_eq_mul] using hle

/-! ### Part (i): Thick- and thin-agar limits for fixed colony height -/

/-- Thick-agar interface limit: for fixed `d₀, c₀, h > 0`, `c_{a, h}(0) → 0` as `a → ∞`. -/
theorem tendsto_verticalSteadySol_zero_agar_atTop {d₀ c₀ h : ℝ} (hd₀ : 0 < d₀) (hc₀ : 0 < c₀)
    (hh : 0 < h) : Tendsto (fun a ↦ verticalSteadySol a d₀ c₀ h 0) atTop (𝓝 0) := by
  have hflux_tendsto :
      Tendsto (fun a ↦ -derivWithin (verticalSteadySol a d₀ c₀ h) (Icc 0 h) 0) atTop (𝓝 0) := by
    have hupper : Tendsto (fun a : ℝ ↦ d₀ * c₀ / a) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.div_atTop tendsto_id
    refine squeeze_zero' (f := fun a ↦ -derivWithin (verticalSteadySol a d₀ c₀ h) (Icc 0 h) 0)
      (g := fun a ↦ d₀ * c₀ / a) ?_ ?_ hupper
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
      linarith [derivWithin_verticalSteadySol_nonpos ha hd₀ hc₀ hh ⟨le_rfl, hh.le⟩]
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
      rw [derivWithin_verticalSteadySol_colony_zero ha hd₀ hc₀ hh]
      have hb := verticalSteadySol_bounds ha hd₀ hc₀ hh
      have hpos : 0 < verticalSteadySol a d₀ c₀ h 0 := hb.1.trans hb.2.1
      rw [show -((d₀ / a) * (verticalSteadySol a d₀ c₀ h 0 - c₀)) =
        d₀ * (c₀ - verticalSteadySol a d₀ c₀ h 0) / a by ring]
      exact div_le_div_of_nonneg_right (by nlinarith) ha.le
  have hrate_h : Tendsto (fun a ↦ monodRate (verticalSteadySol a d₀ c₀ h h)) atTop (𝓝 0) := by
    refine squeeze_zero' (g := fun a ↦
      (-derivWithin (verticalSteadySol a d₀ c₀ h) (Icc 0 h) 0) / h) ?_ ?_
      (by simpa using hflux_tendsto.div_const h)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
      exact monodRate_nonneg (verticalSteadySol_bounds ha hd₀ hc₀ hh).1.le
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
      have hle := h_mul_monodRate_le_integral ha hd₀ hc₀ hh
      rw [(integral_monodRate_verticalSteadySol ha hd₀ hc₀ hh).1] at hle
      exact (le_div_iff₀ hh).mpr (by linarith)
  have hch_zero : Tendsto (fun a ↦ verticalSteadySol a d₀ c₀ h h) atTop (𝓝 0) :=
    tendsto_zero_of_tendsto_monodRate
      (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
          exact (verticalSteadySol_bounds ha hd₀ hc₀ hh).1.le) hrate_h
  have hP_c0 : Tendsto (fun a ↦ monodPotential (verticalSteadySol a d₀ c₀ h 0)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun a ↦ monodPotential (verticalSteadySol a d₀ c₀ h h) +
        (-derivWithin (verticalSteadySol a d₀ c₀ h) (Icc 0 h) 0) ^ 2 / 2) atTop (𝓝 0) := by
      simpa using (tendsto_monodPotential_zero hch_zero).add ((hflux_tendsto.pow 2).div_const 2)
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
    have hsq := sq_derivWithin_verticalSteadySol ha hd₀ hc₀ hh ⟨le_rfl, hh.le⟩
    linarith [neg_sq (derivWithin (verticalSteadySol a d₀ c₀ h) (Icc 0 h) 0)]
  exact tendsto_zero_of_tendsto_monodPotential
    (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
        have hb := verticalSteadySol_bounds ha hd₀ hc₀ hh; linarith) hP_c0

/-- Thin-agar interface limit: for fixed `d₀, c₀, h > 0`, `c_{a, h}(0) → c₀` as `a → 0⁺`. -/
theorem tendsto_verticalSteadySol_zero_agar_nhdsWithin {d₀ c₀ h : ℝ} (hd₀ : 0 < d₀) (hc₀ : 0 < c₀)
    (hh : 0 < h) : Tendsto (fun a ↦ verticalSteadySol a d₀ c₀ h 0) (𝓝[>] 0) (𝓝 c₀) := by
  let M : ℝ := Real.sqrt (2 * monodPotential c₀)
  have hM_nn : 0 ≤ M := Real.sqrt_nonneg _
  have hupper : Tendsto (fun a : ℝ ↦ c₀ - M * a / d₀) (𝓝[>] 0) (𝓝 c₀) := by
    have h0 : Tendsto (fun a : ℝ ↦ M * a / d₀) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun a : ℝ ↦ M * a / d₀) (𝓝 (0 : ℝ)) (𝓝 (M * 0 / d₀)) :=
        ((continuous_const.mul continuous_id).div_const d₀).continuousAt.tendsto
      simpa using h1.mono_left nhdsWithin_le_nhds
    simpa using tendsto_const_nhds.sub h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hupper tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with a ha
    have ha' : 0 < a := mem_Ioi.mp ha
    have hb := verticalSteadySol_bounds ha' hd₀ hc₀ hh
    have hsq := sq_derivWithin_verticalSteadySol ha' hd₀ hc₀ hh ⟨le_rfl, hh.le⟩
    rw [derivWithin_verticalSteadySol_colony_zero ha' hd₀ hc₀ hh] at hsq
    have hP_le : 2 * (monodPotential (verticalSteadySol a d₀ c₀ h 0) -
        monodPotential (verticalSteadySol a d₀ c₀ h h)) ≤ 2 * monodPotential c₀ := by
      have h1 := strictMonoOn_monodPotential_Ici.monotoneOn
        (mem_Ici.mpr (hb.1.trans hb.2.1).le) (mem_Ici.mpr hc₀.le) hb.2.2.le
      have h2 := monodPotential_nonneg (u := verticalSteadySol a d₀ c₀ h h) (by linarith [hb.1])
      linarith
    have hflux_nn : 0 ≤ (d₀ / a) * (c₀ - verticalSteadySol a d₀ c₀ h 0) :=
      mul_nonneg (div_pos hd₀ ha').le (by linarith [hb.2.2])
    have hsq_le : ((d₀ / a) * (c₀ - verticalSteadySol a d₀ c₀ h 0)) ^ 2 ≤ M ^ 2 := by
      rw [Real.sq_sqrt (by linarith [monodPotential_nonneg (by linarith : (-1 : ℝ) < c₀)])]
      have : ((d₀ / a) * (c₀ - verticalSteadySol a d₀ c₀ h 0)) ^ 2 =
          ((d₀ / a) * (verticalSteadySol a d₀ c₀ h 0 - c₀)) ^ 2 := by ring
      linarith
    have hle : (d₀ / a) * (c₀ - verticalSteadySol a d₀ c₀ h 0) ≤ M := by
      nlinarith [sq_nonneg ((d₀ / a) * (c₀ - verticalSteadySol a d₀ c₀ h 0) - M)]
    have hmul : d₀ * (c₀ - verticalSteadySol a d₀ c₀ h 0) ≤ M * a := by
      rw [div_mul_eq_mul_div] at hle; exact (div_le_iff₀ ha').mp hle
    have hsub : c₀ - verticalSteadySol a d₀ c₀ h 0 ≤ M * a / d₀ :=
      (le_div_iff₀ hd₀).mpr (by linarith)
    linarith
  · filter_upwards [self_mem_nhdsWithin] with a ha
    exact (verticalSteadySol_bounds (mem_Ioi.mp ha) hd₀ hc₀ hh).2.2.le

/-! ### Part (ii): Limiting interface concentration `μ(a, c₀)` and comparative statics -/

private def limZeroTau (a d₀ c₀ x : ℝ) : ℝ :=
  (d₀ / a) ^ 2 * (c₀ - x) ^ 2 - 2 * monodPotential x

private lemma strictAntiOn_limZeroTau {a d₀ c₀ : ℝ} (ha : 0 < a) (hd₀ : 0 < d₀) :
    StrictAntiOn (limZeroTau a d₀ c₀) (Icc 0 c₀) := by
  have hcont : ContinuousOn (limZeroTau a d₀ c₀) (Icc 0 c₀) :=
    (continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).pow 2)).sub
      (continuousOn_const.mul (contDiffOn_monodPotential.continuousOn.mono fun x hx ↦
        mem_Ioi.mpr (by linarith [hx.1])))
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 c₀) hcont fun x hx ↦ ?_
  rw [interior_Icc] at hx
  have hd : HasDerivAt (limZeroTau a d₀ c₀)
      (-2 * (d₀ / a) ^ 2 * (c₀ - x) - 2 * monodRate x) x := by
    have h1 : HasDerivAt (fun s : ℝ ↦ (c₀ - s) ^ 2) (-2 * (c₀ - x)) x := by
      have hsub := (hasDerivAt_const x c₀).sub (hasDerivAt_id' x)
      exact (hsub.pow 2).congr_deriv (by
        change (2 : ℕ) * (c₀ - x) ^ (2 - 1) * (0 - 1) = -2 * (c₀ - x); push_cast; ring)
    have h2 : HasDerivAt (fun s : ℝ ↦ 2 * monodPotential s) (2 * monodRate x) x :=
      (hasDerivAt_monodPotential (u := x) (by linarith [hx.1])).const_mul 2
    exact ((h1.const_mul ((d₀ / a) ^ 2)).sub h2).congr_deriv (by ring)
  rw [hd.deriv]
  have h1 : 0 < 2 * (d₀ / a) ^ 2 * (c₀ - x) := by
    have hκ : 0 < d₀ / a := div_pos hd₀ ha
    have hcx : 0 < c₀ - x := sub_pos.mpr hx.2
    positivity
  have h2 : 0 < 2 * monodRate x := by linarith [monodRate_pos hx.1]
  linarith

private lemma exists_limZeroRoot {a d₀ c₀ : ℝ} (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀) :
    ∃ μ ∈ Ioo 0 c₀, (d₀ / a) ^ 2 * (c₀ - μ) ^ 2 = 2 * monodPotential μ := by
  have hcont : ContinuousOn (limZeroTau a d₀ c₀) (Icc 0 c₀) :=
    (continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).pow 2)).sub
      (continuousOn_const.mul (contDiffOn_monodPotential.continuousOn.mono fun x hx ↦
        mem_Ioi.mpr (by linarith [hx.1])))
  have h0 : 0 < limZeroTau a d₀ c₀ 0 := by
    rw [limZeroTau, sub_zero, monodPotential_zero, mul_zero, sub_zero]
    have hκ : 0 < d₀ / a := div_pos hd₀ ha
    positivity
  have hc : limZeroTau a d₀ c₀ c₀ < 0 := by
    rw [limZeroTau, sub_self, zero_pow two_ne_zero, mul_zero, zero_sub]
    linarith [(monodPotential_pos_iff (by linarith)).mpr hc₀.ne']
  obtain ⟨μ, hμ_mem, hμ_eq⟩ := intermediate_value_Icc' hc₀.le hcont ⟨hc.le, h0.le⟩
  have hμ_pos : 0 < μ := lt_of_le_of_ne hμ_mem.1 fun h ↦ by rw [← h] at hμ_eq; linarith
  have hμ_lt : μ < c₀ := lt_of_le_of_ne hμ_mem.2 fun h ↦ by rw [h] at hμ_eq; linarith
  exact ⟨μ, ⟨hμ_pos, hμ_lt⟩, by dsimp [limZeroTau] at hμ_eq; linarith⟩

/-- Limiting interface nutrient concentration `μ = μ(a, c₀) ∈ (0, c₀)` as colony height `h → ∞`,
uniquely solving `(d₀ / a) ^ 2 * (c₀ - μ) ^ 2 = 2 * monodPotential μ` on `[0, c₀]`. -/
def verticalLimZero (a d₀ c₀ : ℝ) : ℝ :=
  if hpos : 0 < a ∧ 0 < d₀ ∧ 0 < c₀ then
    (exists_limZeroRoot hpos.1 hpos.2.1 hpos.2.2).choose
  else 0

section VerticalLimZeroAPI

variable {a d₀ c₀ : ℝ}

/-- Membership `verticalLimZero a d₀ c₀ ∈ (0, c₀)` for positive `a`, `d₀`, `c₀`. -/
theorem verticalLimZero_mem_Ioo (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀) :
    verticalLimZero a d₀ c₀ ∈ Ioo 0 c₀ := by
  have hpos : 0 < a ∧ 0 < d₀ ∧ 0 < c₀ := ⟨ha, hd₀, hc₀⟩
  rw [verticalLimZero, dite_eq_left hpos]
  exact (exists_limZeroRoot ha hd₀ hc₀).choose_spec.1

/-- Defining squared balance `(d₀ / a) ^ 2 * (c₀ - μ) ^ 2 = 2 * monodPotential μ`. -/
theorem verticalLimZero_sq_eq (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀) :
    (d₀ / a) ^ 2 * (c₀ - verticalLimZero a d₀ c₀) ^ 2 =
      2 * monodPotential (verticalLimZero a d₀ c₀) := by
  have hpos : 0 < a ∧ 0 < d₀ ∧ 0 < c₀ := ⟨ha, hd₀, hc₀⟩
  rw [verticalLimZero, dite_eq_left hpos]
  exact (exists_limZeroRoot ha hd₀ hc₀).choose_spec.2

/-- Signed boundary-layer balance `(d₀ / a) * (c₀ - μ) = Real.sqrt (2 * monodPotential μ)`. -/
theorem verticalLimZero_eq_sqrt (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀) :
    (d₀ / a) * (c₀ - verticalLimZero a d₀ c₀) =
      Real.sqrt (2 * monodPotential (verticalLimZero a d₀ c₀)) := by
  have hmem := verticalLimZero_mem_Ioo ha hd₀ hc₀
  have hsq := verticalLimZero_sq_eq ha hd₀ hc₀
  have hnn : 0 ≤ (d₀ / a) * (c₀ - verticalLimZero a d₀ c₀) :=
    mul_nonneg (div_pos hd₀ ha).le (by linarith [hmem.2])
  rw [← Real.sqrt_sq hnn, mul_pow, hsq]

/-- Uniqueness of `verticalLimZero a d₀ c₀` as the root of
`(d₀ / a) ^ 2 * (c₀ - x) ^ 2 = 2 * monodPotential x` on `[0, c₀]`. -/
theorem verticalLimZero_eq_of_sq_eq (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀)
    {x : ℝ} (hx : x ∈ Icc 0 c₀) (heq : (d₀ / a) ^ 2 * (c₀ - x) ^ 2 = 2 * monodPotential x) :
    x = verticalLimZero a d₀ c₀ := by
  have hanti := strictAntiOn_limZeroTau ha hd₀ (c₀ := c₀)
  have hmem := verticalLimZero_mem_Ioo ha hd₀ hc₀
  have hτx : limZeroTau a d₀ c₀ x = 0 := by rw [limZeroTau, heq, sub_self]
  have hτμ : limZeroTau a d₀ c₀ (verticalLimZero a d₀ c₀) = 0 := by
    rw [limZeroTau, verticalLimZero_sq_eq ha hd₀ hc₀, sub_self]
  exact hanti.injOn hx (Ioo_subset_Icc_self hmem) (hτx.trans hτμ.symm)

/-- Uniqueness of `verticalLimZero a d₀ c₀` as the nonnegative root of
`(d₀ / a) * (c₀ - x) = Real.sqrt (2 * monodPotential x)`. -/
theorem verticalLimZero_eq_of_sqrt_eq (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀)
    {x : ℝ} (hx : 0 ≤ x)
    (heq : (d₀ / a) * (c₀ - x) = Real.sqrt (2 * monodPotential x)) :
    x = verticalLimZero a d₀ c₀ := by
  have hle : x ≤ c₀ := by
    have hnn : 0 ≤ (d₀ / a) * (c₀ - x) := heq ▸ Real.sqrt_nonneg _
    have hcx : 0 ≤ c₀ - x := nonneg_of_mul_nonneg_right hnn (div_pos hd₀ ha)
    linarith
  refine verticalLimZero_eq_of_sq_eq ha hd₀ hc₀ ⟨hx, hle⟩ ?_
  have hsq := congrArg (· ^ 2) heq
  have hPnn : 0 ≤ 2 * monodPotential x := by
    linarith [monodPotential_nonneg (by linarith : (-1 : ℝ) < x)]
  rwa [mul_pow, Real.sq_sqrt hPnn] at hsq

/-- Large-height top-surface limit: `c_{a, h}(h) → 0` as `h → ∞`. -/
theorem tendsto_verticalSteadySol_at_height_atTop (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀) :
    Tendsto (fun h ↦ verticalSteadySol a d₀ c₀ h h) atTop (𝓝 0) := by
  have hrate : Tendsto (fun h ↦ monodRate (verticalSteadySol a d₀ c₀ h h)) atTop (𝓝 0) := by
    refine squeeze_zero' (g := fun h ↦ (d₀ / a) * c₀ / h) ?_ ?_
      (by simpa using tendsto_const_nhds.div_atTop tendsto_id)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with h hh
      exact monodRate_nonneg (verticalSteadySol_bounds ha hd₀ hc₀ hh).1.le
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with h hh
      have hle := h_mul_monodRate_le_integral ha hd₀ hc₀ hh
      rw [(integral_monodRate_verticalSteadySol ha hd₀ hc₀ hh).2] at hle
      have hb := verticalSteadySol_bounds ha hd₀ hc₀ hh
      have hbd : (d₀ / a) * (c₀ - verticalSteadySol a d₀ c₀ h 0) ≤ (d₀ / a) * c₀ :=
        mul_le_mul_of_nonneg_left (by linarith [hb.1, hb.2.1]) (div_pos hd₀ ha).le
      exact (le_div_iff₀ hh).mpr (by linarith)
  exact tendsto_zero_of_tendsto_monodRate
    (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with h hh
        exact (verticalSteadySol_bounds ha hd₀ hc₀ hh).1.le) hrate

/-- Large-height interface limit: `c_{a, h}(0) → verticalLimZero a d₀ c₀` as `h → ∞`. -/
theorem tendsto_verticalSteadySol_zero_height_atTop (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀) :
    Tendsto (fun h ↦ verticalSteadySol a d₀ c₀ h 0) atTop (𝓝 (verticalLimZero a d₀ c₀)) := by
  have hanti : AntitoneOn (fun h ↦ verticalSteadySol a d₀ c₀ h 0) (Ioi 0) :=
    StrictAntiOn.antitoneOn fun h₁ hh₁ h₂ hh₂ h12 ↦
      verticalSteadySol_strictAnti_height ha hd₀ hc₀ hh₁ h12 ⟨by linarith, (mem_Ioi.mp hh₁).le⟩
  have hbdd : BddBelow ((fun h ↦ verticalSteadySol a d₀ c₀ h 0) '' Ioi 0) :=
    ⟨0, by rintro _ ⟨h, hh, rfl⟩; have hb := verticalSteadySol_bounds ha hd₀ hc₀ hh; linarith⟩
  obtain ⟨L, hL⟩ := tendsto_atTop_of_antitoneOn_Ioi hanti hbdd
  have hL_nn : 0 ≤ L := ge_of_tendsto hL <| by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with h hh
    have hb := verticalSteadySol_bounds ha hd₀ hc₀ hh; linarith
  have hL_le : L ≤ c₀ := le_of_tendsto hL <| by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with h hh
    exact (verticalSteadySol_bounds ha hd₀ hc₀ hh).2.2.le
  have hP_ch := tendsto_monodPotential_zero (tendsto_verticalSteadySol_at_height_atTop ha hd₀ hc₀)
  have hP_c0 : Tendsto (fun h ↦ monodPotential (verticalSteadySol a d₀ c₀ h 0)) atTop
      (𝓝 (monodPotential L)) :=
    (contDiffOn_monodPotential.continuousOn.continuousAt
      (Ioi_mem_nhds (by linarith))).tendsto.comp hL
  have hlhs : Tendsto (fun h ↦ ((d₀ / a) * (verticalSteadySol a d₀ c₀ h 0 - c₀)) ^ 2) atTop
      (𝓝 (((d₀ / a) * (L - c₀)) ^ 2)) :=
    ((tendsto_const_nhds.mul (hL.sub tendsto_const_nhds)).pow 2)
  have hrhs : Tendsto (fun h ↦ 2 * (monodPotential (verticalSteadySol a d₀ c₀ h 0) -
      monodPotential (verticalSteadySol a d₀ c₀ h h))) atTop (𝓝 (2 * (monodPotential L - 0))) :=
    tendsto_const_nhds.mul (hP_c0.sub hP_ch)
  have hev : (fun h ↦ ((d₀ / a) * (verticalSteadySol a d₀ c₀ h 0 - c₀)) ^ 2) =ᶠ[atTop]
      fun h ↦ 2 * (monodPotential (verticalSteadySol a d₀ c₀ h 0) -
        monodPotential (verticalSteadySol a d₀ c₀ h h)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with h hh
    rw [← derivWithin_verticalSteadySol_colony_zero ha hd₀ hc₀ hh]
    exact sq_derivWithin_verticalSteadySol ha hd₀ hc₀ hh ⟨le_rfl, hh.le⟩
  have heq := tendsto_nhds_unique (hlhs.congr' hev) hrhs
  have hL_eq : L = verticalLimZero a d₀ c₀ :=
    verticalLimZero_eq_of_sq_eq ha hd₀ hc₀ ⟨hL_nn, hL_le⟩ (by linarith [show
      ((d₀ / a) * (L - c₀)) ^ 2 = (d₀ / a) ^ 2 * (c₀ - L) ^ 2 by ring])
  rwa [← hL_eq]

/-- Strict decrease of `a ↦ verticalLimZero a d₀ c₀` on `(0, ∞)`. -/
theorem strictAntiOn_verticalLimZero_agar (hd₀ : 0 < d₀) (hc₀ : 0 < c₀) :
    StrictAntiOn (fun a ↦ verticalLimZero a d₀ c₀) (Ioi 0) := by
  intro a₁ ha₁ a₂ ha₂ h12
  have ha₁' : 0 < a₁ := mem_Ioi.mp ha₁
  have ha₂' : 0 < a₂ := mem_Ioi.mp ha₂
  set μ₁ := verticalLimZero a₁ d₀ c₀
  set μ₂ := verticalLimZero a₂ d₀ c₀
  have hμ₁ := verticalLimZero_mem_Ioo ha₁' hd₀ hc₀
  have hμ₂ := verticalLimZero_mem_Ioo ha₂' hd₀ hc₀
  have hsq₁ := verticalLimZero_sq_eq ha₁' hd₀ hc₀
  have hsq₂ := verticalLimZero_sq_eq ha₂' hd₀ hc₀
  by_contra hle; push Not at hle
  have hκ : d₀ / a₂ < d₀ / a₁ := div_lt_div_of_pos_left hd₀ ha₁' h12
  have hκ_sq : (d₀ / a₂) ^ 2 < (d₀ / a₁) ^ 2 := by nlinarith [div_pos hd₀ ha₂']
  have hP_le : monodPotential μ₁ ≤ monodPotential μ₂ :=
    strictMonoOn_monodPotential_Ici.monotoneOn (mem_Ici.mpr hμ₁.1.le) (mem_Ici.mpr hμ₂.1.le) hle
  have hsub_le : (c₀ - μ₂) ^ 2 ≤ (c₀ - μ₁) ^ 2 := by nlinarith [hμ₁.2, hμ₂.2]
  have hsub_pos : 0 < (c₀ - μ₁) ^ 2 := sq_pos_of_pos (sub_pos.mpr hμ₁.2)
  have hlt : (d₀ / a₂) ^ 2 * (c₀ - μ₂) ^ 2 < (d₀ / a₁) ^ 2 * (c₀ - μ₁) ^ 2 :=
    (mul_le_mul_of_nonneg_left hsub_le (sq_nonneg _)).trans_lt
      (mul_lt_mul_of_pos_right hκ_sq hsub_pos)
  linarith

/-- Thin-agar limit of `verticalLimZero`: `μ(a, c₀) → c₀` as `a → 0⁺`. -/
theorem tendsto_verticalLimZero_agar_nhdsWithin (hd₀ : 0 < d₀) (hc₀ : 0 < c₀) :
    Tendsto (fun a ↦ verticalLimZero a d₀ c₀) (𝓝[>] 0) (𝓝 c₀) := by
  let M : ℝ := Real.sqrt (2 * monodPotential c₀)
  have hupper : Tendsto (fun a : ℝ ↦ c₀ - M * a / d₀) (𝓝[>] 0) (𝓝 c₀) := by
    have h0 : Tendsto (fun a : ℝ ↦ M * a / d₀) (𝓝[>] 0) (𝓝 0) := by
      simpa using (((continuous_const.mul continuous_id).div_const d₀).continuousAt.tendsto
        (x := (0 : ℝ))).mono_left nhdsWithin_le_nhds
    simpa using tendsto_const_nhds.sub h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hupper tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with a ha
    have ha' : 0 < a := mem_Ioi.mp ha
    have hmem := verticalLimZero_mem_Ioo ha' hd₀ hc₀
    have hP_le := strictMonoOn_monodPotential_Ici.monotoneOn
      (mem_Ici.mpr hmem.1.le) (mem_Ici.mpr hc₀.le) hmem.2.le
    have hsqrt_le : Real.sqrt (2 * monodPotential (verticalLimZero a d₀ c₀)) ≤ M :=
      Real.sqrt_le_sqrt (by linarith)
    have h1 : d₀ * (c₀ - verticalLimZero a d₀ c₀) / a ≤ M := by
      rwa [← div_mul_eq_mul_div, verticalLimZero_eq_sqrt ha' hd₀ hc₀]
    have hmul := (div_le_iff₀ ha').mp h1
    have hsub : c₀ - verticalLimZero a d₀ c₀ ≤ M * a / d₀ :=
      (le_div_iff₀ hd₀).mpr (by linarith)
    linarith
  · filter_upwards [self_mem_nhdsWithin] with a ha
    exact (verticalLimZero_mem_Ioo (mem_Ioi.mp ha) hd₀ hc₀).2.le

/-- Thick-agar limit of `verticalLimZero`: `μ(a, c₀) → 0` as `a → ∞`. -/
theorem tendsto_verticalLimZero_agar_atTop (hd₀ : 0 < d₀) (hc₀ : 0 < c₀) :
    Tendsto (fun a ↦ verticalLimZero a d₀ c₀) atTop (𝓝 0) := by
  have hP : Tendsto (fun a ↦ monodPotential (verticalLimZero a d₀ c₀)) atTop (𝓝 0) := by
    refine squeeze_zero' (g := fun a ↦ (d₀ / a) ^ 2 * c₀ ^ 2 / 2) ?_ ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
      exact monodPotential_nonneg (by linarith [(verticalLimZero_mem_Ioo ha hd₀ hc₀).1])
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
      have hmem := verticalLimZero_mem_Ioo ha hd₀ hc₀
      have hsq := verticalLimZero_sq_eq ha hd₀ hc₀
      have hle : (c₀ - verticalLimZero a d₀ c₀) ^ 2 ≤ c₀ ^ 2 := by nlinarith [hmem.1, hmem.2]
      have hmul : (d₀ / a) ^ 2 * (c₀ - verticalLimZero a d₀ c₀) ^ 2 ≤ (d₀ / a) ^ 2 * c₀ ^ 2 :=
        mul_le_mul_of_nonneg_left hle (sq_nonneg _)
      linarith
    · have hdiv : Tendsto (fun a : ℝ ↦ d₀ / a) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      simpa using ((hdiv.pow 2).mul_const (c₀ ^ 2)).div_const 2
  exact tendsto_zero_of_tendsto_monodPotential
    (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
        exact (verticalLimZero_mem_Ioo ha hd₀ hc₀).1.le) hP

/-- Strict increase of `c₀ ↦ verticalLimZero a d₀ c₀` on `(0, ∞)`. -/
theorem strictMonoOn_verticalLimZero_c₀ (ha : 0 < a) (hd₀ : 0 < d₀) :
    StrictMonoOn (fun c₀ ↦ verticalLimZero a d₀ c₀) (Ioi 0) := by
  intro c₁ hc₁ c₂ hc₂ h12
  have hc₁' : 0 < c₁ := mem_Ioi.mp hc₁
  have hc₂' : 0 < c₂ := mem_Ioi.mp hc₂
  set μ₁ := verticalLimZero a d₀ c₁
  set μ₂ := verticalLimZero a d₀ c₂
  have hμ₁ := verticalLimZero_mem_Ioo ha hd₀ hc₁'
  have hμ₂ := verticalLimZero_mem_Ioo ha hd₀ hc₂'
  have h1 := verticalLimZero_eq_sqrt ha hd₀ hc₁'
  have h2 := verticalLimZero_eq_sqrt ha hd₀ hc₂'
  have hκ : 0 < d₀ / a := div_pos hd₀ ha
  by_contra hge; push Not at hge
  have hP_le : monodPotential μ₂ ≤ monodPotential μ₁ :=
    strictMonoOn_monodPotential_Ici.monotoneOn (mem_Ici.mpr hμ₂.1.le) (mem_Ici.mpr hμ₁.1.le) hge
  have hsqrt_le : Real.sqrt (2 * monodPotential μ₂) ≤ Real.sqrt (2 * monodPotential μ₁) :=
    Real.sqrt_le_sqrt (by linarith)
  have hlt : (d₀ / a) * (c₁ - μ₁) < (d₀ / a) * (c₂ - μ₂) :=
    mul_lt_mul_of_pos_left (by linarith) hκ
  linarith

/-- Small-concentration limit of `verticalLimZero`: `μ(a, c₀) → 0` as `c₀ → 0⁺`. -/
theorem tendsto_verticalLimZero_c₀_nhdsWithin (ha : 0 < a) (hd₀ : 0 < d₀) :
    Tendsto (fun c₀ ↦ verticalLimZero a d₀ c₀) (𝓝[>] 0) (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_id.mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun _ hc₀ ↦ (verticalLimZero_mem_Ioo ha hd₀ hc₀).1.le)
    (eventually_nhdsWithin_of_forall fun _ hc₀ ↦ (verticalLimZero_mem_Ioo ha hd₀ hc₀).2.le)

/-- Large-concentration limit of `verticalLimZero`: `μ(a, c₀) → ∞` as `c₀ → ∞`. -/
theorem tendsto_verticalLimZero_c₀_atTop (ha : 0 < a) (hd₀ : 0 < d₀) :
    Tendsto (fun c₀ ↦ verticalLimZero a d₀ c₀) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro M
  set μ₀ := max M 1
  have hμ₀_pos : 0 < μ₀ := by positivity
  set C := μ₀ + Real.sqrt (2 * monodPotential μ₀) / (d₀ / a)
  have hC_pos : 0 < C := by
    have hκ : 0 < d₀ / a := div_pos hd₀ ha
    have hsq : 0 ≤ Real.sqrt (2 * monodPotential μ₀) / (d₀ / a) :=
      div_nonneg (Real.sqrt_nonneg _) hκ.le
    dsimp [C]; linarith
  have hμ_at_C : verticalLimZero a d₀ C = μ₀ := by
    symm
    refine verticalLimZero_eq_of_sqrt_eq ha hd₀ hC_pos hμ₀_pos.le ?_
    have hκ : 0 < d₀ / a := div_pos hd₀ ha
    dsimp [C]; field_simp [hκ.ne']; ring
  refine ⟨C, fun c₀ hc₀ ↦ ?_⟩
  have hmono := (strictMonoOn_verticalLimZero_c₀ ha hd₀).monotoneOn
    (mem_Ioi.mpr hC_pos) (mem_Ioi.mpr (hC_pos.trans_le hc₀)) hc₀
  have hM_le : M ≤ μ₀ := le_max_left M 1
  linarith [hμ_at_C ▸ hmono]

/-- Sharp characterization of `verticalLimZero a d₀ c₀ = 1`: holds if and only if both `1 < c₀`
and `(d₀ / a) ^ 2 * (c₀ - 1) ^ 2 = 2 * Real.log (Real.exp 1 / 2)`. -/
theorem verticalLimZero_eq_one_iff (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀) :
    verticalLimZero a d₀ c₀ = 1 ↔
      1 < c₀ ∧ (d₀ / a) ^ 2 * (c₀ - 1) ^ 2 = 2 * Real.log (Real.exp 1 / 2) := by
  constructor
  · intro h1
    have hmem := verticalLimZero_mem_Ioo ha hd₀ hc₀
    have hsq := verticalLimZero_sq_eq ha hd₀ hc₀
    rw [h1] at hmem hsq
    exact ⟨hmem.2, hsq.trans two_mul_monodPotential_one⟩
  · rintro ⟨hc1, hsq⟩
    symm
    exact verticalLimZero_eq_of_sq_eq ha hd₀ hc₀ ⟨zero_le_one, hc1.le⟩
      (hsq.trans two_mul_monodPotential_one.symm)

/-- Counterexample showing that `(d₀ / a) ^ 2 * (c₀ - 1) ^ 2 = 2 * Real.log (Real.exp 1 / 2)`
alone does not imply `verticalLimZero a d₀ c₀ = 1` without the hypothesis `1 < c₀`. -/
theorem exists_verticalLimZero_ne_one_of_sq_eq :
    ∃ a d₀ c₀ : ℝ, 0 < a ∧ 0 < d₀ ∧ 0 < c₀ ∧
      (d₀ / a) ^ 2 * (c₀ - 1) ^ 2 = 2 * Real.log (Real.exp 1 / 2) ∧
      verticalLimZero a d₀ c₀ ≠ 1 := by
  have hlog_pos : 0 < 2 * Real.log (Real.exp 1 / 2) := by
    rw [← two_mul_monodPotential_one]
    linarith [(monodPotential_pos_iff (by norm_num : (-1 : ℝ) < 1)).mpr one_ne_zero]
  let a : ℝ := 1 / (2 * Real.sqrt (2 * Real.log (Real.exp 1 / 2)))
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.log (Real.exp 1 / 2)) := Real.sqrt_pos.mpr hlog_pos
  have ha : 0 < a := by dsimp [a]; positivity
  refine ⟨a, 1, 1 / 2, ha, zero_lt_one, by norm_num, ?_, ?_⟩
  · have hda : (1 : ℝ) / a = 2 * Real.sqrt (2 * Real.log (Real.exp 1 / 2)) := by
      dsimp [a]; rw [one_div_one_div]
    rw [hda, mul_pow, Real.sq_sqrt hlog_pos.le]
    ring
  · have hlt := (verticalLimZero_mem_Ioo ha zero_lt_one (by norm_num : (0 : ℝ) < 1 / 2)).2
    linarith

end VerticalLimZeroAPI

/-! ### Part (iii): Infinite-height boundary-value problem and profile `c_{a, ∞}` -/

/-- Predicate expressing that `c` is a classical nonnegative solution of the infinite-height
steady-state nutrient boundary-value problem on `[-a, ∞)` with agar thickness `a`, diffusivity
ratio `d₀`, and bottom concentration `c₀`. -/
def IsVerticalInfSol (a d₀ c₀ : ℝ) (c : ℝ → ℝ) : Prop :=
  ContinuousOn c (Ici (-a)) ∧
    (∀ z ≥ -a, 0 ≤ c z) ∧
    ContDiffOn ℝ 2 c (Icc (-a) 0) ∧
    (∀ z ∈ Ioo (-a) 0, deriv (deriv c) z = 0) ∧
    ContDiffOn ℝ 2 c (Ici 0) ∧
    (∀ z > 0, deriv (deriv c) z = monodRate (c z)) ∧
    derivWithin c (Ici 0) 0 = d₀ * derivWithin c (Icc (-a) 0) 0 ∧
    c (-a) = c₀ ∧
    Tendsto c atTop (𝓝 0)

/-- Unfolds `IsVerticalInfSol` into its regularity, differential equation, interface, and
boundary conditions. -/
theorem isVerticalInfSol_def (a d₀ c₀ : ℝ) (c : ℝ → ℝ) :
    IsVerticalInfSol a d₀ c₀ c ↔
      ContinuousOn c (Ici (-a)) ∧
        (∀ z ≥ -a, 0 ≤ c z) ∧
        ContDiffOn ℝ 2 c (Icc (-a) 0) ∧
        (∀ z ∈ Ioo (-a) 0, deriv (deriv c) z = 0) ∧
        ContDiffOn ℝ 2 c (Ici 0) ∧
        (∀ z > 0, deriv (deriv c) z = monodRate (c z)) ∧
        derivWithin c (Ici 0) 0 = d₀ * derivWithin c (Icc (-a) 0) 0 ∧
        c (-a) = c₀ ∧
        Tendsto c atTop (𝓝 0) := by rfl

section InfSolProps

variable {a d₀ c₀ : ℝ} {c : ℝ → ℝ}

/-- Global continuity on `[-a, ∞)` for an infinite-height solution. -/
theorem IsVerticalInfSol.continuousOn (hc : IsVerticalInfSol a d₀ c₀ c) :
    ContinuousOn c (Ici (-a)) := hc.1

/-- Nonnegativity on `[-a, ∞)` for an infinite-height solution. -/
theorem IsVerticalInfSol.nonneg (hc : IsVerticalInfSol a d₀ c₀ c) {z : ℝ} (hz : -a ≤ z) :
    0 ≤ c z := hc.2.1 z hz

/-- `C^2` regularity on the agar layer `[-a, 0]`. -/
theorem IsVerticalInfSol.contDiffOn_agar (hc : IsVerticalInfSol a d₀ c₀ c) :
    ContDiffOn ℝ 2 c (Icc (-a) 0) := hc.2.2.1

/-- Harmonic equation `c'' = 0` on `(-a, 0)`. -/
theorem IsVerticalInfSol.deriv2_agar (hc : IsVerticalInfSol a d₀ c₀ c) {z : ℝ}
    (hz : z ∈ Ioo (-a) 0) : deriv (deriv c) z = 0 := hc.2.2.2.1 z hz

/-- `C^2` regularity on the semi-infinite colony layer `[0, ∞)`. -/
theorem IsVerticalInfSol.contDiffOn_colony (hc : IsVerticalInfSol a d₀ c₀ c) :
    ContDiffOn ℝ 2 c (Ici 0) := hc.2.2.2.2.1

/-- Reaction-diffusion ODE `c'' = monodRate c` on `(0, ∞)`. -/
theorem IsVerticalInfSol.deriv2_colony (hc : IsVerticalInfSol a d₀ c₀ c) {z : ℝ} (hz : 0 < z) :
    deriv (deriv c) z = monodRate (c z) := hc.2.2.2.2.2.1 z hz

/-- Interface flux transmission condition `c'(0^+) = d₀ * c'(0^-)` at `z = 0`. -/
theorem IsVerticalInfSol.flux_jump (hc : IsVerticalInfSol a d₀ c₀ c) :
    derivWithin c (Ici 0) 0 = d₀ * derivWithin c (Icc (-a) 0) 0 := hc.2.2.2.2.2.2.1

/-- Bottom substrate Dirichlet condition `c (-a) = c₀`. -/
theorem IsVerticalInfSol.at_neg_agar (hc : IsVerticalInfSol a d₀ c₀ c) : c (-a) = c₀ :=
  hc.2.2.2.2.2.2.2.1

/-- Far-field decay `c(z) → 0` as `z → ∞`. -/
theorem IsVerticalInfSol.tendsto_atTop (hc : IsVerticalInfSol a d₀ c₀ c) :
    Tendsto c atTop (𝓝 0) := hc.2.2.2.2.2.2.2.2

/-- `IsVerticalInfSol` depends only on the values of `c` on `[-a, ∞)`. -/
theorem IsVerticalInfSol.congr (ha : 0 ≤ a) {c₁ c₂ : ℝ → ℝ} (hc₁ : IsVerticalInfSol a d₀ c₀ c₁)
    (heq : EqOn c₁ c₂ (Ici (-a))) : IsVerticalInfSol a d₀ c₀ c₂ := by
  have heq_agar : EqOn c₂ c₁ (Icc (-a) 0) :=
    (heq.mono (show Icc (-a) 0 ⊆ Ici (-a) from fun _ hz ↦ hz.1)).symm
  have heq_col : EqOn c₂ c₁ (Ici 0) :=
    (heq.mono (show Ici 0 ⊆ Ici (-a) from fun _ hz ↦ (neg_nonpos.mpr ha).trans hz)).symm
  have hd_eq : ∀ {s : Set ℝ}, IsOpen s → EqOn c₂ c₁ s →
      ∀ z ∈ s, deriv (deriv c₂) z = deriv (deriv c₁) z := fun hs hsub z hz ↦
    Filter.EventuallyEq.deriv_eq <| by
      filter_upwards [hs.mem_nhds hz] with w hw
      exact Filter.EventuallyEq.deriv_eq (eventuallyEq_of_mem (hs.mem_nhds hw) fun _ ht ↦ hsub ht)
  refine ⟨hc₁.continuousOn.congr heq.symm, fun z hz ↦ heq hz ▸ hc₁.nonneg hz,
    hc₁.contDiffOn_agar.congr heq_agar,
    fun z hz ↦ (hd_eq isOpen_Ioo (heq_agar.mono Ioo_subset_Icc_self) z hz).trans
      (hc₁.deriv2_agar hz),
    hc₁.contDiffOn_colony.congr heq_col,
    fun z hz ↦ by
      rw [hd_eq isOpen_Ioi (heq_col.mono Ioi_subset_Ici_self) z hz, hc₁.deriv2_colony hz,
        heq_col (mem_Ioi.mp hz).le],
    ?_, ?_, ?_⟩
  · rw [derivWithin_congr heq_col (heq_col le_rfl),
      derivWithin_congr heq_agar (heq_agar ⟨neg_nonpos.mpr ha, le_rfl⟩), hc₁.flux_jump]
  · rw [heq_agar ⟨le_rfl, neg_nonpos.mpr ha⟩, hc₁.at_neg_agar]
  · exact hc₁.tendsto_atTop.congr' (by
      filter_upwards [eventually_ge_atTop (-a)] with z hz; exact heq hz)

private lemma c2_hasDerivWithinAt_Ici {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Ici 0)) {z : ℝ}
    (hz : 0 ≤ z) : HasDerivWithinAt f (derivWithin f (Ici 0) z) (Ici 0) z :=
  (((contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ici 0)).mp
    (show ContDiffOn ℝ (1 + 1) f (Ici 0) from hf)).1 z hz).hasDerivWithinAt

private lemma c2_hasDerivAt_Ici {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Ici 0)) {z : ℝ} (hz : 0 < z) :
    HasDerivAt f (derivWithin f (Ici 0) z) z :=
  (c2_hasDerivWithinAt_Ici hf hz.le).hasDerivAt (Ici_mem_nhds hz)

private lemma c2_contDiffOn_derivWithin_Ici {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Ici 0)) :
    ContDiffOn ℝ 1 (derivWithin f (Ici 0)) (Ici 0) :=
  hf.derivWithin (uniqueDiffOn_Ici 0) (by norm_num)

private lemma c2_hasDerivAt_derivWithin_Ici {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Ici 0))
    {z : ℝ} (hz : 0 < z) : HasDerivAt (derivWithin f (Ici 0)) (deriv (deriv f) z) z := by
  have hg_diff : DifferentiableOn ℝ (derivWithin f (Ici 0)) (Ici 0) :=
    ((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)).mp
      (c2_contDiffOn_derivWithin_Ici hf)).1
  have hd : HasDerivAt (derivWithin f (Ici 0)) (deriv (derivWithin f (Ici 0)) z) z :=
    ((hg_diff z hz.le).differentiableAt (Ici_mem_nhds hz)).hasDerivAt
  have hev : derivWithin f (Ici 0) =ᶠ[𝓝 z] deriv f := by
    filter_upwards [isOpen_Ioi.mem_nhds hz] with w hw
    exact (c2_hasDerivAt_Ici hf hw).deriv.symm
  rwa [Filter.EventuallyEq.deriv_eq hev] at hd

private lemma c2_integral_derivWithin_Ici {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Ici 0))
    {z₁ z₂ : ℝ} (hz₁ : 0 ≤ z₁) (hz₁₂ : z₁ ≤ z₂) :
    (∫ s in z₁..z₂, derivWithin f (Ici 0) s) = f z₂ - f z₁ := by
  have hsub : Icc z₁ z₂ ⊆ Ici 0 := fun _ hs ↦ hz₁.trans hs.1
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hz₁₂ (hf.continuousOn.mono hsub)
    (fun _ hs ↦ c2_hasDerivAt_Ici hf (hz₁.trans_lt hs.1))
    ((c2_contDiffOn_derivWithin_Ici hf).continuousOn.mono (by rw [uIcc_of_le hz₁₂]; exact hsub)
      |>.intervalIntegrable)

private lemma c2_integral_deriv2_Ici {f ψ : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Ici 0))
    (hψ : ContinuousOn ψ (Ici 0)) (hode : ∀ z > 0, deriv (deriv f) z = ψ z)
    {z₁ z₂ : ℝ} (hz₁ : 0 ≤ z₁) (hz₁₂ : z₁ ≤ z₂) :
    (∫ s in z₁..z₂, ψ s) = derivWithin f (Ici 0) z₂ - derivWithin f (Ici 0) z₁ := by
  have hsub : Icc z₁ z₂ ⊆ Ici 0 := fun _ hs ↦ hz₁.trans hs.1
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hz₁₂
    ((c2_contDiffOn_derivWithin_Ici hf).continuousOn.mono hsub)
    (fun s hs ↦ by
      have hs' : 0 < s := hz₁.trans_lt hs.1
      rw [← hode s hs']; exact c2_hasDerivAt_derivWithin_Ici hf hs')
    ((hψ.mono (by rw [uIcc_of_le hz₁₂]; exact hsub)).intervalIntegrable)

/-- Constant slope across the agar layer `[-a, 0]` for an infinite-height solution. -/
theorem IsVerticalInfSol.derivWithin_agar (ha : 0 < a) (hc : IsVerticalInfSol a d₀ c₀ c)
    {z : ℝ} (hz : z ∈ Icc (-a) 0) : derivWithin c (Icc (-a) 0) z = (c 0 - c₀) / a := by
  have hneg : -a < 0 := neg_lt_zero.mpr ha
  have hd1 : ContDiffOn ℝ 1 (derivWithin c (Icc (-a) 0)) (Icc (-a) 0) :=
    hc.contDiffOn_agar.derivWithin (uniqueDiffOn_Icc hneg) (by norm_num)
  have hhd : ∀ s ∈ Ioo (-a) 0, HasDerivAt c (derivWithin c (Icc (-a) 0) s) s := fun s hs ↦
    ((((contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hneg)).mp
      (show ContDiffOn ℝ (1 + 1) c (Icc (-a) 0) from hc.contDiffOn_agar)).1 s
      (Ioo_subset_Icc_self hs)).hasDerivWithinAt).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  have hconst : ∀ s ∈ Icc (-a) 0, derivWithin c (Icc (-a) 0) s = derivWithin c (Icc (-a) 0) 0 := by
    intro s hs
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.2
      (hd1.continuousOn.mono (Icc_subset_Icc_left hs.1)) (fun t ht ↦ by
        have ht' : t ∈ Ioo (-a) 0 := ⟨hs.1.trans_lt ht.1, ht.2⟩
        have hd := ((((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hneg)).mp hd1).1 t
          (Ioo_subset_Icc_self ht')).differentiableAt (Icc_mem_nhds ht'.1 ht'.2)).hasDerivAt
        have hev : derivWithin c (Icc (-a) 0) =ᶠ[𝓝 t] deriv c := by
          filter_upwards [isOpen_Ioo.mem_nhds ht'] with w hw; exact (hhd w hw).deriv.symm
        rwa [Filter.EventuallyEq.deriv_eq hev, hc.deriv2_agar ht'] at hd) intervalIntegrable_const
    simp only [intervalIntegral.integral_zero] at hint; linarith
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hneg.le
    hc.contDiffOn_agar.continuousOn hhd
    (hd1.continuousOn.mono (by rw [uIcc_of_le hneg.le])).intervalIntegrable
  rw [intervalIntegral.integral_congr (g := fun _ ↦ derivWithin c (Icc (-a) 0) 0) (fun s hs ↦
      hconst s (by rwa [uIcc_of_le hneg.le] at hs)),
    intervalIntegral.integral_const, sub_neg_eq_add, zero_add, smul_eq_mul, hc.at_neg_agar] at hint
  rw [hconst z hz]; exact eq_div_of_mul_eq ha.ne' (by linarith)

/-- Explicit linear profile across the agar layer `[-a, 0]` for an infinite-height solution. -/
theorem IsVerticalInfSol.agar_eq (ha : 0 < a) (hc : IsVerticalInfSol a d₀ c₀ c)
    {z : ℝ} (hz : z ∈ Icc (-a) 0) : c z = ((c 0 - c₀) / a) * z + c 0 := by
  have hneg : -a < 0 := neg_lt_zero.mpr ha
  have hd1 : ContDiffOn ℝ 1 (derivWithin c (Icc (-a) 0)) (Icc (-a) 0) :=
    hc.contDiffOn_agar.derivWithin (uniqueDiffOn_Icc hneg) (by norm_num)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hz.2
    (hc.contDiffOn_agar.continuousOn.mono (Icc_subset_Icc_left hz.1))
    (fun s hs ↦ ((((contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hneg)).mp
      (show ContDiffOn ℝ (1 + 1) c (Icc (-a) 0) from hc.contDiffOn_agar)).1 s
      ⟨hz.1.trans hs.1.le, hs.2.le⟩).hasDerivWithinAt).hasDerivAt
      (Icc_mem_nhds (hz.1.trans_lt hs.1) hs.2))
    (hd1.continuousOn.mono (by rw [uIcc_of_le hz.2]; exact Icc_subset_Icc_left hz.1)
      |>.intervalIntegrable)
  rw [intervalIntegral.integral_congr (g := fun _ ↦ (c 0 - c₀) / a) (fun s hs ↦ by
      rw [uIcc_of_le hz.2] at hs; exact hc.derivWithin_agar ha ⟨hz.1.trans hs.1, hs.2⟩),
    intervalIntegral.integral_const, zero_sub, smul_eq_mul] at hint
  linarith

/-- Robin flux boundary condition `c'(0^+) = (d₀ / a) * (c 0 - c₀)` for an infinite-height
solution. -/
theorem IsVerticalInfSol.derivWithin_colony_zero (ha : 0 < a) (hc : IsVerticalInfSol a d₀ c₀ c) :
    derivWithin c (Ici 0) 0 = (d₀ / a) * (c 0 - c₀) := by
  rw [hc.flux_jump, hc.derivWithin_agar ha ⟨by linarith, le_rfl⟩]; ring

private lemma infSol_derivWithin_nonpos {a d₀ c₀ : ℝ} {c : ℝ → ℝ} (ha : 0 < a)
    (hc : IsVerticalInfSol a d₀ c₀ c) {z : ℝ} (hz : 0 ≤ z) : derivWithin c (Ici 0) z ≤ 0 := by
  by_contra hpos; push Not at hpos
  set θ := derivWithin c (Ici 0) z
  have hψ : ContinuousOn (fun s ↦ monodRate (c s)) (Ici 0) :=
    contDiffOn_monodRate.continuousOn.comp hc.contDiffOn_colony.continuousOn fun s hs ↦ by
      have hnn := hc.nonneg (z := s) (by linarith [mem_Ici.mp hs]); exact mem_Ioi.mpr (by linarith)
  have hge : ∀ s ≥ z, θ ≤ derivWithin c (Ici 0) s := fun s hs ↦ by
    have hint := c2_integral_deriv2_Ici hc.contDiffOn_colony hψ (fun _ ht ↦ hc.deriv2_colony ht)
      hz hs
    have hnn : 0 ≤ ∫ t in z..s, monodRate (c t) :=
      intervalIntegral.integral_nonneg hs fun t ht ↦
        monodRate_nonneg (hc.nonneg (z := t) (by linarith [ht.1]))
    linarith
  have hgrow : ∀ s ≥ z, c z + θ * (s - z) ≤ c s := fun s hs ↦ by
    have hint := c2_integral_derivWithin_Ici hc.contDiffOn_colony hz hs
    have hle : (∫ _ in z..s, θ) ≤ ∫ t in z..s, derivWithin c (Ici 0) t :=
      intervalIntegral.integral_mono_on hs intervalIntegrable_const
        ((c2_contDiffOn_derivWithin_Ici hc.contDiffOn_colony).continuousOn.mono
          (by rw [uIcc_of_le hs]; exact fun _ ht ↦ hz.trans ht.1) |>.intervalIntegrable)
        fun t ht ↦ hge t ht.1
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle; linarith
  have htop : Tendsto (fun s ↦ c z + θ * (s - z)) atTop atTop :=
    tendsto_atTop_add_const_left atTop (c z)
      ((tendsto_id.atTop_add tendsto_const_nhds).const_mul_atTop hpos)
  have hctop : Tendsto c atTop atTop := tendsto_atTop_mono' atTop
    (by filter_upwards [eventually_ge_atTop z] with s hs; exact hgrow s hs) htop
  exact not_tendsto_nhds_of_tendsto_atTop hctop 0 hc.tendsto_atTop

private lemma infSol_derivWithin_eq_neg_sqrt {a d₀ c₀ : ℝ} {c : ℝ → ℝ} (ha : 0 < a)
    (hc : IsVerticalInfSol a d₀ c₀ c) :
    ∀ z ≥ 0, derivWithin c (Ici 0) z = -Real.sqrt (2 * monodPotential (c z)) := by
  let g := derivWithin c (Ici 0)
  let E : ℝ → ℝ := fun s ↦ (g s) ^ 2 - 2 * monodPotential (c s)
  have hc_nn : ∀ s ≥ 0, 0 ≤ c s := fun s hs ↦ hc.nonneg (by linarith)
  have hE_const : ∀ z ≥ 0, E z = E 0 := fun z hz ↦ by
    have hE_cont : ContinuousOn E (Icc 0 z) :=
      (((c2_contDiffOn_derivWithin_Ici hc.contDiffOn_colony).continuousOn.pow 2).sub
        (continuousOn_const.mul (contDiffOn_monodPotential.continuousOn.comp
          hc.contDiffOn_colony.continuousOn fun s hs ↦
            mem_Ioi.mpr (by linarith [hc_nn s hs])))).mono fun _ hs ↦ hs.1
    have hE_deriv : ∀ s ∈ Ioo 0 z, HasDerivAt E 0 s := fun s hs ↦ by
      have hdc := c2_hasDerivAt_Ici hc.contDiffOn_colony hs.1
      have hdg : HasDerivAt g (monodRate (c s)) s := by
        rw [← hc.deriv2_colony hs.1]; exact c2_hasDerivAt_derivWithin_Ici hc.contDiffOn_colony hs.1
      have hdP := (hasDerivAt_monodPotential (by linarith [hc_nn s hs.1.le])).comp s hdc
      exact ((hdg.pow 2).sub (hdP.const_mul 2)).congr_deriv (by
        change (2 : ℕ) * g s ^ (2 - 1) * monodRate (c s) - 2 * (monodRate (c s) * g s) = 0
        push_cast; ring)
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hz hE_cont hE_deriv
      intervalIntegrable_const
    simp only [intervalIntegral.integral_zero] at hint; linarith
  have hE0_zero : E 0 = 0 := by
    have hP0 := tendsto_monodPotential_zero hc.tendsto_atTop
    have hg_sq : Tendsto (fun z ↦ (g z) ^ 2) atTop (𝓝 (E 0)) := by
      have hlim : Tendsto (fun z ↦ E 0 + 2 * monodPotential (c z)) atTop (𝓝 (E 0)) := by
        simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hP0)
      refine hlim.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with z hz
      have := hE_const z hz; dsimp [E] at this; linarith
    have hE0_nn : 0 ≤ E 0 := ge_of_tendsto hg_sq (Eventually.of_forall fun z ↦ sq_nonneg (g z))
    by_contra hne
    have hE0_pos : 0 < E 0 := lt_of_le_of_ne hE0_nn (Ne.symm hne)
    have hlim_neg : Tendsto g atTop (𝓝 (-Real.sqrt (E 0))) := by
      refine (((Real.continuous_sqrt.tendsto (E 0)).comp hg_sq).neg).congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with z hz
      rw [Function.comp_apply, Real.sqrt_sq_eq_abs,
        abs_of_nonpos (infSol_derivWithin_nonpos ha hc hz), neg_neg]
    set η := Real.sqrt (E 0) / 2
    have hη_pos : 0 < η := half_pos (Real.sqrt_pos.mpr hE0_pos)
    have hneg_lt : -Real.sqrt (E 0) < -η := by dsimp [η]; linarith [Real.sqrt_pos.mpr hE0_pos]
    obtain ⟨M, hM⟩ := eventually_atTop.mp (hlim_neg.eventually (Iio_mem_nhds hneg_lt))
    set z₀ := max M 0
    have hz₀_nn : 0 ≤ z₀ := le_max_right M 0
    have hdrop : ∀ s ≥ z₀, c s ≤ c z₀ - η * (s - z₀) := fun s hs ↦ by
      have hint := c2_integral_derivWithin_Ici hc.contDiffOn_colony hz₀_nn hs
      have hle : (∫ t in z₀..s, g t) ≤ ∫ _ in z₀..s, (-η) :=
        intervalIntegral.integral_mono_on hs
          ((c2_contDiffOn_derivWithin_Ici hc.contDiffOn_colony).continuousOn.mono
            (by rw [uIcc_of_le hs]; exact fun _ ht ↦ hz₀_nn.trans ht.1) |>.intervalIntegrable)
          intervalIntegrable_const fun t ht ↦ (hM t ((le_max_left M 0).trans ht.1)).le
      rw [intervalIntegral.integral_const, smul_eq_mul] at hle; linarith
    set s₁ := z₀ + (c z₀ + 1) / η
    have hs₁_ge : z₀ ≤ s₁ := by
      have := div_nonneg (show 0 ≤ c z₀ + 1 by linarith [hc_nn z₀ hz₀_nn]) hη_pos.le; linarith
    have hbad := hdrop s₁ hs₁_ge
    have hcalc : c z₀ - η * (s₁ - z₀) = -1 := by dsimp [s₁]; field_simp [hη_pos.ne']; ring
    linarith [hc_nn s₁ (hz₀_nn.trans hs₁_ge)]
  intro z hz
  have hsq : (g z) ^ 2 = 2 * monodPotential (c z) := by
    have := hE_const z hz; rw [hE0_zero] at this; dsimp [E] at this; linarith
  rw [← hsq, Real.sqrt_sq_eq_abs, abs_of_nonpos (infSol_derivWithin_nonpos ha hc hz), neg_neg]

/-- Any two solutions of `IsVerticalInfSol a d₀ c₀` agree everywhere on `[-a, ∞)`. -/
theorem isVerticalInfSol_unique (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀) {c₁ c₂ : ℝ → ℝ}
    (hc₁ : IsVerticalInfSol a d₀ c₀ c₁) (hc₂ : IsVerticalInfSol a d₀ c₀ c₂) :
    EqOn c₁ c₂ (Ici (-a)) := by
  have hd₁ := infSol_derivWithin_eq_neg_sqrt ha hc₁
  have hd₂ := infSol_derivWithin_eq_neg_sqrt ha hc₂
  have h0₁ : c₁ 0 = verticalLimZero a d₀ c₀ :=
    verticalLimZero_eq_of_sqrt_eq ha hd₀ hc₀ (hc₁.nonneg (by linarith)) <| by
      have h := hd₁ 0 le_rfl; rw [hc₁.derivWithin_colony_zero ha] at h; linarith
  have h0₂ : c₂ 0 = verticalLimZero a d₀ c₀ :=
    verticalLimZero_eq_of_sqrt_eq ha hd₀ hc₀ (hc₂.nonneg (by linarith)) <| by
      have h := hd₂ 0 le_rfl; rw [hc₂.derivWithin_colony_zero ha] at h; linarith
  intro z hz
  rcases le_or_gt z 0 with hz0 | hz0
  · rw [hc₁.agar_eq ha ⟨hz, hz0⟩, hc₂.agar_eq ha ⟨hz, hz0⟩, h0₁, h0₂]
  · refine ODE_solution_unique_of_mem_Icc_right (v := infClampVec) (s := fun _ ↦ univ) (K := 1)
      (a := 0) (b := z) (fun s _ ↦ (lipschitzWith_infClampVec s).lipschitzOnWith)
      (hc₁.contDiffOn_colony.continuousOn.mono fun _ hs ↦ hs.1)
      (fun s hs ↦ by
        have hhd := (c2_hasDerivWithinAt_Ici hc₁.contDiffOn_colony hs.1).mono
          (Ici_subset_Ici.mpr hs.1)
        rwa [hd₁ s hs.1, show -Real.sqrt (2 * monodPotential (c₁ s)) = infClampVec s (c₁ s) by
          rw [infClampVec, max_eq_left (hc₁.nonneg (by linarith [hs.1]))]] at hhd)
      (fun _ _ ↦ trivial)
      (hc₂.contDiffOn_colony.continuousOn.mono fun _ hs ↦ hs.1)
      (fun s hs ↦ by
        have hhd := (c2_hasDerivWithinAt_Ici hc₂.contDiffOn_colony hs.1).mono
          (Ici_subset_Ici.mpr hs.1)
        rwa [hd₂ s hs.1, show -Real.sqrt (2 * monodPotential (c₂ s)) = infClampVec s (c₂ s) by
          rw [infClampVec, max_eq_left (hc₂.nonneg (by linarith [hs.1]))]] at hhd)
      (fun _ _ ↦ trivial) (h0₁.trans h0₂.symm) ⟨hz0.le, le_rfl⟩

end InfSolProps

/-! ### Construction of `verticalInfSol` via the first-order autonomous ODE -/

private def infVec (M u : ℝ) : ℝ := -Real.sqrt (2 * monodPotential (max (min u M) 0))

private lemma abs_infVec_sub_le (M u v : ℝ) : |infVec M u - infVec M v| ≤ |u - v| := by
  dsimp [infVec]; rw [neg_sub_neg, abs_sub_comm]
  refine (abs_sqrt_two_mul_monodPotential_clamp_sub_le (min u M) (min v M)).trans ?_
  rcases le_total u M with hu | hu <;> rcases le_total v M with hv | hv <;>
    simp only [min_eq_left, min_eq_right, hu, hv, sub_self, abs_zero, abs_nonneg] <;>
    rw [abs_le] <;> constructor <;> linarith [le_abs_self (u - v), neg_le_abs (u - v)]

private lemma norm_infVec_le {M : ℝ} (hM : 0 ≤ M) (u : ℝ) :
    ‖infVec M u‖ ≤ Real.sqrt (2 * monodPotential M) := by
  rw [infVec, Real.norm_eq_abs, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt (by
    linarith [strictMonoOn_monodPotential_Ici.monotoneOn
      (mem_Ici.mpr (le_max_right (min u M) 0)) (mem_Ici.mpr hM) (max_le (min_le_right u M) hM)])

private lemma exists_infColony_on_Icc {μ : ℝ} (hμ : 0 < μ) (R : ℝ) (hR : 0 < R) :
    ∃ y : ℝ → ℝ, y 0 = μ ∧
      (∀ z ∈ Icc 0 R, HasDerivWithinAt y (-Real.sqrt (2 * monodPotential (y z))) (Icc 0 R) z) ∧
      (∀ z ∈ Icc 0 R, 0 < y z ∧ y z ≤ μ) := by
  let L : ℝ≥0 := ⟨Real.sqrt (2 * monodPotential μ), Real.sqrt_nonneg _⟩
  let t₀ : Icc (0 : ℝ) R := ⟨0, ⟨le_rfl, hR.le⟩⟩
  have hlip : LipschitzWith 1 (infVec μ) := LipschitzWith.of_dist_le_mul fun u v ↦ by
    simp only [NNReal.coe_one, one_mul, Real.dist_eq]; exact abs_infVec_sub_le μ u v
  have hpl : IsPicardLindelof (fun _ ↦ infVec μ) t₀ μ (L * ⟨R, hR.le⟩) 0 L 1 := by
    refine IsPicardLindelof.of_time_independent (fun u _ ↦ norm_infVec_le hμ.le u)
      hlip.lipschitzOnWith ?_
    rw [show max (R - (t₀ : ℝ)) ((t₀ : ℝ) - 0) = R by simp [t₀, max_eq_left hR.le]]
    change (L : ℝ) * R ≤ (L : ℝ) * R - 0; linarith
  obtain ⟨y, hy0, hyd⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hy_anti : AntitoneOn y (Icc 0 R) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 R) (HasDerivWithinAt.continuousOn hyd)
      (by rw [interior_Icc]; exact fun z hz ↦ ((hyd z (Ioo_subset_Icc_self hz)).hasDerivAt
        (Icc_mem_nhds hz.1 hz.2)).differentiableAt.differentiableWithinAt)
      (by rw [interior_Icc]; intro z hz
          rw [((hyd z (Ioo_subset_Icc_self hz)).hasDerivAt (Icc_mem_nhds hz.1 hz.2)).deriv]
          exact neg_nonpos.mpr (Real.sqrt_nonneg _))
  have hy_le : ∀ z ∈ Icc 0 R, y z ≤ μ := fun z hz ↦ by
    have hle := hy_anti ⟨le_rfl, hR.le⟩ hz hz.1; rwa [hy0] at hle
  have hy_pos : ∀ z ∈ Icc 0 R, 0 < y z := fun z hz ↦ by
    by_contra hle; push Not at hle
    obtain ⟨z₀, hz₀_mem, hz₀_eq⟩ : ∃ z₀ ∈ Icc 0 R, y z₀ = 0 := by
      rcases hle.eq_or_lt with h0 | hlt
      · exact ⟨z, hz, h0⟩
      · obtain ⟨z₀, hm, he⟩ := intermediate_value_Icc' hz.1
          ((HasDerivWithinAt.continuousOn hyd).mono (Icc_subset_Icc_right hz.2))
          ⟨hlt.le, by rw [hy0]; exact hμ.le⟩
        exact ⟨z₀, ⟨hm.1, hm.2.trans hz.2⟩, he⟩
    have hz₀_pos : 0 < z₀ := lt_of_le_of_ne hz₀_mem.1 fun h ↦ by rw [← h, hy0] at hz₀_eq; linarith
    have heq := ODE_solution_unique_of_mem_Icc_left (v := fun _ ↦ infVec μ) (s := fun _ ↦ univ)
      (K := 1) (a := 0) (b := z₀) (fun _ _ ↦ hlip.lipschitzOnWith)
      ((HasDerivWithinAt.continuousOn hyd).mono (Icc_subset_Icc_right hz₀_mem.2))
      (fun s hs ↦ ((hyd s ⟨hs.1.le, hs.2.trans hz₀_mem.2⟩).mono_of_mem_nhdsWithin <|
        mem_nhdsWithin.mpr ⟨Ioi 0, isOpen_Ioi, hs.1, fun _ ht ↦
          ⟨(mem_Ioi.mp ht.1).le, (mem_Iic.mp ht.2).trans (hs.2.trans hz₀_mem.2)⟩⟩))
      (fun _ _ ↦ trivial) continuousOn_const
      (fun s _ ↦ by
        rw [show infVec μ 0 = 0 by simp [infVec, min_eq_left hμ.le, monodPotential_zero]]
        exact hasDerivWithinAt_const s (Iic s) (0 : ℝ))
      (fun _ _ ↦ trivial) hz₀_eq
    linarith [heq ⟨le_rfl, hz₀_pos.le⟩]
  refine ⟨y, hy0, fun z hz ↦ ?_, fun z hz ↦ ⟨hy_pos z hz, hy_le z hz⟩⟩
  have hdz := hyd z hz
  rwa [show infVec μ (y z) = -Real.sqrt (2 * monodPotential (y z)) by
    rw [infVec, min_eq_left (hy_le z hz), max_eq_left (hy_pos z hz).le]] at hdz

private lemma exists_infColony_global {μ : ℝ} (hμ : 0 < μ) :
    ∃ y : ℝ → ℝ, y 0 = μ ∧
      ContDiffOn ℝ ∞ y (Ici 0) ∧
      (∀ z ≥ 0, 0 < y z ∧ y z ≤ μ) ∧
      (∀ z ≥ 0, HasDerivWithinAt y (-Real.sqrt (2 * monodPotential (y z))) (Ici 0) z) ∧
      (∀ z > 0, deriv (deriv y) z = monodRate (y z)) ∧
      Tendsto y atTop (𝓝 0) := by
  let seg : ℕ → ℝ → ℝ := fun n ↦ (exists_infColony_on_Icc hμ (n + 1 : ℝ) (by positivity)).choose
  have hseg : ∀ n : ℕ, seg n 0 = μ ∧
      (∀ z ∈ Icc (0 : ℝ) (n + 1),
        HasDerivWithinAt (seg n) (-Real.sqrt (2 * monodPotential (seg n z))) (Icc 0 (n + 1)) z) ∧
      (∀ z ∈ Icc (0 : ℝ) (n + 1), 0 < seg n z ∧ seg n z ≤ μ) := fun n ↦
    (exists_infColony_on_Icc hμ (n + 1 : ℝ) (by positivity)).choose_spec
  have hcompat : ∀ m n : ℕ, m ≤ n → EqOn (seg m) (seg n) (Icc 0 (m + 1 : ℝ)) := by
    intro m n hmn
    have hsub : Icc (0 : ℝ) (m + 1) ⊆ Icc 0 (n + 1) :=
      Icc_subset_Icc_right (by exact_mod_cast Nat.add_le_add_right hmn 1)
    exact ODE_solution_unique_of_mem_Icc_right (v := infClampVec) (s := fun _ ↦ univ) (K := 1)
      (fun s _ ↦ (lipschitzWith_infClampVec s).lipschitzOnWith)
      (HasDerivWithinAt.continuousOn (hseg m).2.1)
      (fun s hs ↦ by
        have hhd := ((hseg m).2.1 s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin <|
          mem_nhdsWithin.mpr ⟨Iio (m + 1 : ℝ), isOpen_Iio, hs.2, fun _ ht ↦
            ⟨hs.1.trans (mem_Ici.mp ht.2), (mem_Iio.mp ht.1).le⟩⟩
        rwa [show -Real.sqrt (2 * monodPotential (seg m s)) = infClampVec s (seg m s) by
          rw [infClampVec, max_eq_left ((hseg m).2.2 s (Ico_subset_Icc_self hs)).1.le]] at hhd)
      (fun _ _ ↦ trivial)
      ((HasDerivWithinAt.continuousOn (hseg n).2.1).mono hsub)
      (fun s hs ↦ by
        have hhd := ((hseg n).2.1 s (hsub (Ico_subset_Icc_self hs))).mono_of_mem_nhdsWithin <|
          mem_nhdsWithin.mpr ⟨Iio (m + 1 : ℝ), isOpen_Iio, hs.2, fun _ ht ↦
            ⟨hs.1.trans (mem_Ici.mp ht.2),
              (mem_Iio.mp ht.1).le.trans (by exact_mod_cast Nat.add_le_add_right hmn 1)⟩⟩
        rwa [show -Real.sqrt (2 * monodPotential (seg n s)) = infClampVec s (seg n s) by
          rw [infClampVec,
            max_eq_left ((hseg n).2.2 s (hsub (Ico_subset_Icc_self hs))).1.le]] at hhd)
      (fun _ _ ↦ trivial) ((hseg m).1.trans (hseg n).1.symm)
  let y : ℝ → ℝ := fun z ↦ seg ⌊max z 0⌋₊ z
  have hy_eq : ∀ (n : ℕ) {z : ℝ}, z ∈ Icc (0 : ℝ) (n + 1) → y z = seg n z := fun n {z} hz ↦ by
    dsimp [y]
    have hfl_eq : ⌊max z 0⌋₊ = ⌊z⌋₊ := by rw [max_eq_left hz.1]
    rw [hfl_eq]
    rcases le_total ⌊z⌋₊ n with hle | hle
    · exact hcompat ⌊z⌋₊ n hle ⟨hz.1, (Nat.lt_floor_add_one z).le⟩
    · exact (hcompat n ⌊z⌋₊ hle hz).symm
  have hy0 : y 0 = μ := by rw [hy_eq 0 ⟨le_rfl, by norm_num⟩, (hseg 0).1]
  have hy_bds : ∀ z ≥ 0, 0 < y z ∧ y z ≤ μ := fun z hz ↦ by
    have hmem : z ∈ Icc (0 : ℝ) (⌊z⌋₊ + 1 : ℝ) := ⟨hz, (Nat.lt_floor_add_one z).le⟩
    rw [hy_eq ⌊z⌋₊ hmem]; exact (hseg ⌊z⌋₊).2.2 z hmem
  have hy_deriv : ∀ z ≥ 0, HasDerivWithinAt y (-Real.sqrt (2 * monodPotential (y z))) (Ici 0) z :=
    fun z hz ↦ by
    set n := ⌊z⌋₊ + 1
    have hz_lt : z < (n : ℝ) + 1 := by
      have : z < (⌊z⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one z
      push_cast [n]; linarith
    have hmem : z ∈ Icc (0 : ℝ) (n + 1) := ⟨hz, hz_lt.le⟩
    have hdz := (hseg n).2.1 z hmem
    rw [← hy_eq n hmem] at hdz
    refine (hdz.congr_of_eventuallyEq ?_ (hy_eq n hmem)).mono_of_mem_nhdsWithin <|
      mem_nhdsWithin.mpr ⟨Iio ((n : ℝ) + 1), isOpen_Iio, hz_lt, fun _ ht ↦
        ⟨mem_Ici.mp ht.2, (mem_Iio.mp ht.1).le⟩⟩
    exact eventually_nhdsWithin_of_forall fun s hs ↦ hy_eq n hs
  have hy_smooth_Icc : ∀ n : ℕ, ContDiffOn ℝ ∞ y (Icc (0 : ℝ) (n + 1)) := fun n ↦ by
    let f_sm : ℝ → ℝ → ℝ := fun _ u ↦ -Real.sqrt (2 * monodPotential u)
    have hf_sm : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry f_sm) ((Icc (0 : ℝ) (n + 1)) ×ˢ Ioi 0) := by
      have hP : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ 2 * monodPotential p.2)
          ((Icc (0 : ℝ) (n + 1)) ×ˢ Ioi 0) :=
        contDiffOn_const.mul (contDiffOn_monodPotential.comp contDiff_snd.contDiffOn
          fun p hp ↦ mem_Ioi.mpr (by linarith [mem_Ioi.mp hp.2]))
      exact (hP.sqrt fun p hp ↦ by
        have hpos := (monodPotential_pos_iff (by linarith [mem_Ioi.mp hp.2])).mpr
          (mem_Ioi.mp hp.2).ne'
        linarith).neg
    exact ODE.contDiffOn_enat_Icc_of_hasDerivWithinAt hf_sm
      (fun z hz ↦ (hy_deriv z hz.1).mono fun _ hs ↦ hs.1)
      fun z hz ↦ mem_Ioi.mpr (hy_bds z hz.1).1
  have hy_smooth : ContDiffOn ℝ ∞ y (Ici 0) := fun z hz ↦ by
    set n := ⌊z⌋₊ + 1
    have hz_lt : z < (n : ℝ) + 1 := by
      have : z < (⌊z⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one z
      push_cast [n]; linarith
    refine (hy_smooth_Icc n z ⟨hz, hz_lt.le⟩).mono_of_mem_nhdsWithin <|
      mem_nhdsWithin.mpr ⟨Iio ((n : ℝ) + 1), isOpen_Iio, hz_lt, fun _ ht ↦
        ⟨mem_Ici.mp ht.2, (mem_Iio.mp ht.1).le⟩⟩
  have hy_ode : ∀ z > 0, deriv (deriv y) z = monodRate (y z) := fun z hz ↦ by
    have hev : deriv y =ᶠ[𝓝 z] fun s ↦ -Real.sqrt (2 * monodPotential (y s)) := by
      filter_upwards [isOpen_Ioi.mem_nhds hz] with s hs
      exact ((hy_deriv s (mem_Ioi.mp hs).le).hasDerivAt (Ici_mem_nhds hs)).deriv
    have hdy := (hy_deriv z hz.le).hasDerivAt (Ici_mem_nhds hz)
    have hdsqrt := (hasDerivAt_sqrt_two_mul_monodPotential (hy_bds z hz.le).1).comp z hdy
    have hd_neg : HasDerivAt (fun s ↦ -Real.sqrt (2 * monodPotential (y s)))
        (-(monodRate (y z) / Real.sqrt (2 * monodPotential (y z)) *
          -Real.sqrt (2 * monodPotential (y z)))) z := hdsqrt.neg
    have hsq_pos : 0 < Real.sqrt (2 * monodPotential (y z)) := Real.sqrt_pos.mpr (by
      linarith [(monodPotential_pos_iff (by linarith [(hy_bds z hz.le).1])).mpr
        (hy_bds z hz.le).1.ne'])
    rw [Filter.EventuallyEq.deriv_eq hev, hd_neg.deriv]
    field_simp [hsq_pos.ne']
  have hy_anti : AntitoneOn y (Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0) hy_smooth.continuousOn
      (by rw [interior_Ici]; exact fun z hz ↦ ((hy_deriv z (mem_Ioi.mp hz).le).hasDerivAt
        (Ici_mem_nhds hz)).differentiableAt.differentiableWithinAt)
      (by rw [interior_Ici]; intro z hz
          rw [((hy_deriv z (mem_Ioi.mp hz).le).hasDerivAt (Ici_mem_nhds hz)).deriv]
          exact neg_nonpos.mpr (Real.sqrt_nonneg _))
  have hy_tendsto : Tendsto y atTop (𝓝 0) := by
    obtain ⟨L, hL⟩ := tendsto_atTop_of_antitoneOn_Ioi (hy_anti.mono Ioi_subset_Ici_self)
      ⟨0, by rintro _ ⟨z, hz, rfl⟩; exact (hy_bds z (mem_Ioi.mp hz).le).1.le⟩
    have hL_nn : 0 ≤ L := ge_of_tendsto hL <| by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with z hz; exact (hy_bds z hz).1.le
    by_contra hne
    have hL_pos : 0 < L := lt_of_le_of_ne hL_nn (Ne.symm fun h ↦ hne (h ▸ hL))
    have hL_le_y : ∀ z ≥ 0, L ≤ y z := fun z hz ↦
      le_of_tendsto hL <| by
        filter_upwards [eventually_ge_atTop z] with s hs; exact hy_anti hz (hz.trans hs) hs
    set δ := Real.sqrt (2 * monodPotential L)
    have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (by
      linarith [(monodPotential_pos_iff (by linarith)).mpr hL_pos.ne'])
    have hdrop : ∀ z ≥ 0, y z ≤ μ - δ * z := fun z hz ↦ by
      have hint := c2_integral_derivWithin_Ici (hy_smooth.of_le (by simp)) le_rfl hz
      have hdw : ∀ s ≥ 0, derivWithin y (Ici 0) s = -Real.sqrt (2 * monodPotential (y s)) :=
        fun s hs ↦ (hy_deriv s hs).derivWithin (uniqueDiffOn_Ici 0 s hs)
      have hle : (∫ s in (0 : ℝ)..z, derivWithin y (Ici 0) s) ≤ ∫ _ in (0 : ℝ)..z, (-δ) :=
        intervalIntegral.integral_mono_on hz
          ((c2_contDiffOn_derivWithin_Ici (hy_smooth.of_le (by simp))).continuousOn.mono
            (by rw [uIcc_of_le hz]; exact fun _ hs ↦ hs.1) |>.intervalIntegrable)
          intervalIntegrable_const fun s hs ↦ by
          rw [hdw s hs.1]
          have hP_le : monodPotential L ≤ monodPotential (y s) :=
            strictMonoOn_monodPotential_Ici.monotoneOn (mem_Ici.mpr hL_pos.le)
              (mem_Ici.mpr (hy_bds s hs.1).1.le) (hL_le_y s hs.1)
          linarith [Real.sqrt_le_sqrt (show 2 * monodPotential L ≤ 2 * monodPotential (y s) by
            linarith)]
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle
      rw [hy0] at hint; linarith
    set z₁ := (μ + 1) / δ
    have hz₁_nn : 0 ≤ z₁ := div_nonneg (by linarith) hδ_pos.le
    have hbad := hdrop z₁ hz₁_nn
    have hcalc : μ - δ * z₁ = -1 := by dsimp [z₁]; field_simp [hδ_pos.ne']; ring
    linarith [(hy_bds z₁ hz₁_nn).1]
  exact ⟨y, hy0, hy_smooth, hy_bds, hy_deriv, hy_ode, hy_tendsto⟩

private lemma exists_isVerticalInfSol_full {a d₀ c₀ : ℝ} (ha : 0 < a) (hd₀ : 0 < d₀)
    (hc₀ : 0 < c₀) :
    ∃ c : ℝ → ℝ, Continuous c ∧ IsVerticalInfSol a d₀ c₀ c ∧
      ContDiffOn ℝ ∞ c (Ici 0) ∧
      c 0 = verticalLimZero a d₀ c₀ ∧
      (∀ z ≤ 0, c z = ((verticalLimZero a d₀ c₀ - c₀) / a) * z + verticalLimZero a d₀ c₀) ∧
      (∀ z ≥ 0, 0 < c z ∧ c z ≤ verticalLimZero a d₀ c₀) ∧
      (∀ z ≥ 0, HasDerivWithinAt c (-Real.sqrt (2 * monodPotential (c z))) (Ici 0) z) := by
  set μ := verticalLimZero a d₀ c₀
  have hμ := verticalLimZero_mem_Ioo ha hd₀ hc₀
  obtain ⟨y, hy0, hy_smooth, hy_bds, hy_deriv, hy_ode, hy_tendsto⟩ :=
    exists_infColony_global hμ.1
  let c : ℝ → ℝ := fun z ↦ if z ≤ 0 then ((μ - c₀) / a) * z + μ else y z
  have hc0 : c 0 = μ := by simp [c]
  have hc_agar : ∀ z ≤ 0, c z = ((μ - c₀) / a) * z + μ := fun z hz ↦ by simp [c, hz]
  have hc_col : EqOn c y (Ici 0) := fun z hz ↦ by
    rcases (mem_Ici.mp hz).eq_or_lt with rfl | hz_pos
    · exact hc0.trans hy0.symm
    · simp [c, not_le.mpr hz_pos]
  have hc_cont : Continuous c := by
    rw [← continuousOn_univ, ← Iic_union_Ici (a := (0 : ℝ))]
    exact (((continuousOn_const.mul continuousOn_id).add continuousOn_const).congr
      fun z hz ↦ hc_agar z hz).union_of_isClosed (hy_smooth.continuousOn.congr hc_col)
      isClosed_Iic isClosed_Ici
  have hc_smooth_col : ContDiffOn ℝ ∞ c (Ici 0) := hy_smooth.congr hc_col
  have hc_c2_agar : ContDiffOn ℝ 2 c (Icc (-a) 0) :=
    ((contDiffOn_const.mul contDiffOn_id).add contDiffOn_const).congr fun z hz ↦ hc_agar z hz.2
  have hc_deriv_agar : derivWithin c (Icc (-a) 0) 0 = (μ - c₀) / a := by
    have hlin : HasDerivAt (fun s : ℝ ↦ ((μ - c₀) / a) * s + μ) ((μ - c₀) / a) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul ((μ - c₀) / a)).add_const μ
    exact (hlin.hasDerivWithinAt.congr (fun s (hs : s ∈ Icc (-a) 0) ↦ hc_agar s hs.2)
      (hc_agar 0 le_rfl)).derivWithin
      (uniqueDiffOn_Icc (neg_lt_zero.mpr ha) 0 ⟨by linarith, le_rfl⟩)
  have hc_ode_agar : ∀ z ∈ Ioo (-a) 0, deriv (deriv c) z = 0 := fun z hz ↦ by
    have hev : deriv c =ᶠ[𝓝 z] fun _ ↦ (μ - c₀) / a := by
      filter_upwards [isOpen_Ioo.mem_nhds hz] with s hs
      have hlin : HasDerivAt (fun t : ℝ ↦ ((μ - c₀) / a) * t + μ) ((μ - c₀) / a) s := by
        simpa using ((hasDerivAt_id' s).const_mul ((μ - c₀) / a)).add_const μ
      exact (hlin.congr_of_eventuallyEq
        (eventuallyEq_of_mem (isOpen_Iio.mem_nhds hs.2) fun t ht ↦ hc_agar t ht.le)).deriv
    rw [Filter.EventuallyEq.deriv_eq hev, deriv_const]
  have hc_ode_col : ∀ z > 0, deriv (deriv c) z = monodRate (c z) := fun z hz ↦ by
    have hev1 : deriv c =ᶠ[𝓝 z] deriv y := by
      filter_upwards [isOpen_Ioi.mem_nhds hz] with s hs
      exact Filter.EventuallyEq.deriv_eq
        (eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hs) fun _ ht ↦ hc_col (mem_Ioi.mp ht).le)
    rw [Filter.EventuallyEq.deriv_eq hev1, hy_ode z hz, hc_col hz.le]
  have hc_deriv_col :
      ∀ z ≥ 0, HasDerivWithinAt c (-Real.sqrt (2 * monodPotential (c z))) (Ici 0) z :=
    fun z hz ↦ by
    have hdz := (hy_deriv z hz).congr hc_col (hc_col hz)
    rwa [← hc_col hz] at hdz
  have hc_flux : derivWithin c (Ici 0) 0 = d₀ * derivWithin c (Icc (-a) 0) 0 := by
    rw [(hc_deriv_col 0 le_rfl).derivWithin (uniqueDiffOn_Ici 0 0 le_rfl), hc_deriv_agar, hc0]
    have heq := verticalLimZero_eq_sqrt ha hd₀ hc₀
    change -Real.sqrt (2 * monodPotential μ) = d₀ * ((μ - c₀) / a)
    linarith [show d₀ * ((μ - c₀) / a) = -((d₀ / a) * (c₀ - μ)) by ring]
  have hc_neg_a : c (-a) = c₀ := by rw [hc_agar (-a) (by linarith)]; field_simp [ha.ne']; ring
  have hc_nn : ∀ z ≥ -a, 0 ≤ c z := fun z hz ↦ by
    rcases le_or_gt z 0 with hz0 | hz0
    · rw [hc_agar z hz0]
      have hconv : ((μ - c₀) / a) * z + μ = ((-z) / a) * c₀ + ((a + z) / a) * μ := by
        field_simp [ha.ne']; ring
      rw [hconv]
      have h1 : 0 ≤ (-z) / a := div_nonneg (by linarith) ha.le
      have h2 : 0 ≤ (a + z) / a := div_nonneg (by linarith) ha.le
      nlinarith [hμ.1]
    · rw [hc_col hz0.le]; exact (hy_bds z hz0.le).1.le
  have hc_tendsto : Tendsto c atTop (𝓝 0) := hy_tendsto.congr' <| by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with z hz; exact (hc_col hz).symm
  exact ⟨c, hc_cont,
    ⟨hc_cont.continuousOn, hc_nn, hc_c2_agar, hc_ode_agar, hc_smooth_col.of_le (by simp),
      hc_ode_col, hc_flux, hc_neg_a, hc_tendsto⟩,
    hc_smooth_col, hc0, hc_agar, fun z hz ↦ by rw [hc_col hz]; exact hy_bds z hz, hc_deriv_col⟩

/-- Canonical infinite-height steady-state vertical nutrient profile `c_{a, ∞}(z)` for agar
thickness `a`, diffusivity ratio `d₀`, and substrate boundary concentration `c₀`. -/
def verticalInfSol (a d₀ c₀ : ℝ) : ℝ → ℝ :=
  if hpos : 0 < a ∧ 0 < d₀ ∧ 0 < c₀ then
    (exists_isVerticalInfSol_full hpos.1 hpos.2.1 hpos.2.2).choose
  else fun _ ↦ 0

section VerticalInfSolAPI

variable {a d₀ c₀ : ℝ}

private lemma verticalInfSol_choose_spec (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀) :
    Continuous (verticalInfSol a d₀ c₀) ∧
      IsVerticalInfSol a d₀ c₀ (verticalInfSol a d₀ c₀) ∧
      ContDiffOn ℝ ∞ (verticalInfSol a d₀ c₀) (Ici 0) ∧
      verticalInfSol a d₀ c₀ 0 = verticalLimZero a d₀ c₀ ∧
      (∀ z ≤ 0, verticalInfSol a d₀ c₀ z =
        ((verticalLimZero a d₀ c₀ - c₀) / a) * z + verticalLimZero a d₀ c₀) ∧
      (∀ z ≥ 0, 0 < verticalInfSol a d₀ c₀ z ∧
        verticalInfSol a d₀ c₀ z ≤ verticalLimZero a d₀ c₀) ∧
      (∀ z ≥ 0, HasDerivWithinAt (verticalInfSol a d₀ c₀)
        (-Real.sqrt (2 * monodPotential (verticalInfSol a d₀ c₀ z))) (Ici 0) z) := by
  have hpos : 0 < a ∧ 0 < d₀ ∧ 0 < c₀ := ⟨ha, hd₀, hc₀⟩
  rw [verticalInfSol, dite_eq_left hpos]
  exact (exists_isVerticalInfSol_full ha hd₀ hc₀).choose_spec

/-- The canonical infinite-height profile `verticalInfSol a d₀ c₀` satisfies
`IsVerticalInfSol`. -/
theorem verticalInfSol_spec (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀) :
    IsVerticalInfSol a d₀ c₀ (verticalInfSol a d₀ c₀) :=
  (verticalInfSol_choose_spec ha hd₀ hc₀).2.1

/-- Any solution of `IsVerticalInfSol a d₀ c₀` agrees on `[-a, ∞)` with
`verticalInfSol a d₀ c₀`. -/
theorem verticalInfSol_eq (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀) {c : ℝ → ℝ}
    (hc : IsVerticalInfSol a d₀ c₀ c) : EqOn c (verticalInfSol a d₀ c₀) (Ici (-a)) :=
  isVerticalInfSol_unique ha hd₀ hc₀ hc (verticalInfSol_spec ha hd₀ hc₀)

/-- Existence and uniqueness (on `[-a, ∞)`) of the infinite-height steady-state nutrient profile
for positive `a`, `d₀`, and `c₀`. -/
theorem existsUnique_isVerticalInfSol (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀) :
    ∃ c : ℝ → ℝ, IsVerticalInfSol a d₀ c₀ c ∧
      ∀ c' : ℝ → ℝ, IsVerticalInfSol a d₀ c₀ c' → EqOn c' c (Ici (-a)) :=
  ⟨verticalInfSol a d₀ c₀, verticalInfSol_spec ha hd₀ hc₀,
    fun _ hc' ↦ verticalInfSol_eq ha hd₀ hc₀ hc'⟩

/-- Global continuity of the canonical extension `verticalInfSol a d₀ c₀`. -/
theorem continuous_verticalInfSol (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀) :
    Continuous (verticalInfSol a d₀ c₀) :=
  (verticalInfSol_choose_spec ha hd₀ hc₀).1

/-- Interface value `verticalInfSol a d₀ c₀ 0 = verticalLimZero a d₀ c₀`. -/
theorem verticalInfSol_at_zero (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀) :
    verticalInfSol a d₀ c₀ 0 = verticalLimZero a d₀ c₀ :=
  (verticalInfSol_choose_spec ha hd₀ hc₀).2.2.2.1

/-- Bottom substrate Dirichlet value `verticalInfSol a d₀ c₀ (-a) = c₀`. -/
theorem verticalInfSol_at_neg_agar (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀) :
    verticalInfSol a d₀ c₀ (-a) = c₀ :=
  (verticalInfSol_spec ha hd₀ hc₀).at_neg_agar

/-- Linear nutrient profile across the agar layer (and for all `z ≤ 0`). -/
theorem verticalInfSol_agar_eq (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀) {z : ℝ} (hz : z ≤ 0) :
    verticalInfSol a d₀ c₀ z =
      ((verticalLimZero a d₀ c₀ - c₀) / a) * z + verticalLimZero a d₀ c₀ :=
  (verticalInfSol_choose_spec ha hd₀ hc₀).2.2.2.2.1 z hz

/-- Constant slope of `verticalInfSol a d₀ c₀` across the agar layer `[-a, 0]`. -/
theorem derivWithin_verticalInfSol_agar (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀)
    {z : ℝ} (hz : z ∈ Icc (-a) 0) :
    derivWithin (verticalInfSol a d₀ c₀) (Icc (-a) 0) z = (verticalLimZero a d₀ c₀ - c₀) / a := by
  rw [(verticalInfSol_spec ha hd₀ hc₀).derivWithin_agar ha hz, verticalInfSol_at_zero ha hd₀ hc₀]

/-- `C^∞` smoothness of `verticalInfSol a d₀ c₀` on `[0, ∞)`. -/
theorem contDiffOn_verticalInfSol_colony (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀) :
    ContDiffOn ℝ ∞ (verticalInfSol a d₀ c₀) (Ici 0) :=
  (verticalInfSol_choose_spec ha hd₀ hc₀).2.2.1

/-- First-order ODE `HasDerivWithinAt` on `[0, ∞)` for `verticalInfSol a d₀ c₀`. -/
theorem hasDerivWithinAt_verticalInfSol_colony (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀)
    {z : ℝ} (hz : 0 ≤ z) :
    HasDerivWithinAt (verticalInfSol a d₀ c₀)
      (-Real.sqrt (2 * monodPotential (verticalInfSol a d₀ c₀ z))) (Ici 0) z :=
  (verticalInfSol_choose_spec ha hd₀ hc₀).2.2.2.2.2.2 z hz

/-- Interior first-order ODE `HasDerivAt` on `(0, ∞)` for `verticalInfSol a d₀ c₀`. -/
theorem hasDerivAt_verticalInfSol_colony (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀)
    {z : ℝ} (hz : 0 < z) :
    HasDerivAt (verticalInfSol a d₀ c₀)
      (-Real.sqrt (2 * monodPotential (verticalInfSol a d₀ c₀ z))) z :=
  (hasDerivWithinAt_verticalInfSol_colony ha hd₀ hc₀ hz.le).hasDerivAt (Ici_mem_nhds hz)

/-- First-order colony ODE `c'_{a, ∞}(z) = -Real.sqrt (2 * monodPotential (c_{a, ∞}(z)))` for all
`z ≥ 0`. -/
theorem derivWithin_verticalInfSol_colony_eq_neg_sqrt (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀)
    {z : ℝ} (hz : 0 ≤ z) :
    derivWithin (verticalInfSol a d₀ c₀) (Ici 0) z =
      -Real.sqrt (2 * monodPotential (verticalInfSol a d₀ c₀ z)) :=
  (hasDerivWithinAt_verticalInfSol_colony ha hd₀ hc₀ hz).derivWithin (uniqueDiffOn_Ici 0 z hz)

/-- Interior derivative identity `deriv c_{a, ∞} z = -Real.sqrt (2 * monodPotential (c_{a, ∞} z))`
for all `z > 0`. -/
theorem deriv_verticalInfSol_colony_eq_neg_sqrt (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀)
    {z : ℝ} (hz : 0 < z) :
    deriv (verticalInfSol a d₀ c₀) z =
      -Real.sqrt (2 * monodPotential (verticalInfSol a d₀ c₀ z)) :=
  (hasDerivAt_verticalInfSol_colony ha hd₀ hc₀ hz).deriv

/-- Robin flux boundary condition at `z = 0^+` for `verticalInfSol`. -/
theorem derivWithin_verticalInfSol_colony_zero (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀) :
    derivWithin (verticalInfSol a d₀ c₀) (Ici 0) 0 =
      (d₀ / a) * (verticalLimZero a d₀ c₀ - c₀) := by
  rw [(verticalInfSol_spec ha hd₀ hc₀).derivWithin_colony_zero ha,
    verticalInfSol_at_zero ha hd₀ hc₀]

/-- Reaction-diffusion ODE `c''_{a, ∞} = monodRate c_{a, ∞}` on `(0, ∞)`. -/
theorem deriv2_verticalInfSol_colony (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀)
    {z : ℝ} (hz : 0 < z) :
    deriv (deriv (verticalInfSol a d₀ c₀)) z = monodRate (verticalInfSol a d₀ c₀ z) :=
  (verticalInfSol_spec ha hd₀ hc₀).deriv2_colony hz

/-- Strict decrease of `verticalInfSol a d₀ c₀` on `[0, ∞)`. -/
theorem strictAntiOn_verticalInfSol_colony (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀) :
    StrictAntiOn (verticalInfSol a d₀ c₀) (Ici 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 0)
    (contDiffOn_verticalInfSol_colony ha hd₀ hc₀).continuousOn fun z hz ↦ ?_
  rw [interior_Ici] at hz
  rw [deriv_verticalInfSol_colony_eq_neg_sqrt ha hd₀ hc₀ hz]
  have hpos := ((verticalInfSol_choose_spec ha hd₀ hc₀).2.2.2.2.2.1 z (mem_Ioi.mp hz).le).1
  have hPpos := (monodPotential_pos_iff (u := verticalInfSol a d₀ c₀ z) (by linarith)).mpr hpos.ne'
  linarith [Real.sqrt_pos.mpr (show 0 < 2 * monodPotential (verticalInfSol a d₀ c₀ z) by linarith)]

/-- Strict decrease of `verticalInfSol a d₀ c₀` on `[-a, ∞)`. -/
theorem strictAntiOn_verticalInfSol (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀) :
    StrictAntiOn (verticalInfSol a d₀ c₀) (Ici (-a)) := by
  have hμ := verticalLimZero_mem_Ioo ha hd₀ hc₀
  have hslope_neg : (verticalLimZero a d₀ c₀ - c₀) / a < 0 :=
    div_neg_of_neg_of_pos (by linarith [hμ.2]) ha
  have hagar : StrictAntiOn (verticalInfSol a d₀ c₀) (Icc (-a) 0) := fun x hx y hy hxy ↦ by
    rw [verticalInfSol_agar_eq ha hd₀ hc₀ hx.2, verticalInfSol_agar_eq ha hd₀ hc₀ hy.2]; nlinarith
  intro x hx y hy hxy
  rcases le_or_gt y 0 with hy0 | hy0
  · exact hagar ⟨hx, hxy.le.trans hy0⟩ ⟨hy, hy0⟩ hxy
  · rcases le_or_gt x 0 with hx0 | hx0
    · exact (strictAntiOn_verticalInfSol_colony ha hd₀ hc₀ le_rfl hy0.le hy0).trans_le
        (hagar.antitoneOn ⟨hx, hx0⟩ ⟨by linarith, le_rfl⟩ hx0)
    · exact strictAntiOn_verticalInfSol_colony ha hd₀ hc₀ hx0.le hy0.le hxy

/-- Pointwise bounds `0 < verticalInfSol a d₀ c₀ z ≤ c₀` for all `z ≥ -a`. -/
theorem verticalInfSol_bounds (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀) {z : ℝ} (hz : -a ≤ z) :
    0 < verticalInfSol a d₀ c₀ z ∧ verticalInfSol a d₀ c₀ z ≤ c₀ := by
  have hle : verticalInfSol a d₀ c₀ z ≤ c₀ := by
    have := (strictAntiOn_verticalInfSol ha hd₀ hc₀).antitoneOn le_rfl hz hz
    rwa [verticalInfSol_at_neg_agar ha hd₀ hc₀] at this
  refine ⟨?_, hle⟩
  rcases le_or_gt z 0 with hz0 | hz0
  · have hμ := verticalLimZero_mem_Ioo ha hd₀ hc₀
    have hge := (strictAntiOn_verticalInfSol ha hd₀ hc₀).antitoneOn hz (by linarith : -a ≤ 0) hz0
    rw [verticalInfSol_at_zero ha hd₀ hc₀] at hge; linarith [hμ.1]
  · exact ((verticalInfSol_choose_spec ha hd₀ hc₀).2.2.2.2.2.1 z hz0.le).1

/-- Strict increase of `deriv (verticalInfSol a d₀ c₀)` on `(0, ∞)`. -/
theorem strictMonoOn_deriv_verticalInfSol (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀) :
    StrictMonoOn (deriv (verticalInfSol a d₀ c₀)) (Ioi 0) := by
  intro x hx y hy hxy
  rw [deriv_verticalInfSol_colony_eq_neg_sqrt ha hd₀ hc₀ hx,
    deriv_verticalInfSol_colony_eq_neg_sqrt ha hd₀ hc₀ hy]
  have hlt :=
    strictAntiOn_verticalInfSol_colony ha hd₀ hc₀ (mem_Ioi.mp hx).le (mem_Ioi.mp hy).le hxy
  have hpos_y := (verticalInfSol_bounds ha hd₀ hc₀ (z := y) (by linarith [mem_Ioi.mp hy])).1
  have hpos_x := (verticalInfSol_bounds ha hd₀ hc₀ (z := x) (by linarith [mem_Ioi.mp hx])).1
  have hP_lt :=
    strictMonoOn_monodPotential_Ici (mem_Ici.mpr hpos_y.le) (mem_Ici.mpr hpos_x.le) hlt
  have hP_nn : 0 ≤ monodPotential (verticalInfSol a d₀ c₀ y) :=
    monodPotential_nonneg (by linarith)
  linarith [Real.sqrt_lt_sqrt (show 0 ≤ 2 * monodPotential (verticalInfSol a d₀ c₀ y) by linarith)
    (show 2 * monodPotential (verticalInfSol a d₀ c₀ y) <
      2 * monodPotential (verticalInfSol a d₀ c₀ x) by linarith)]

/-- Far-field concentration decay `verticalInfSol a d₀ c₀ z → 0` as `z → ∞`. -/
theorem tendsto_verticalInfSol_atTop (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀) :
    Tendsto (verticalInfSol a d₀ c₀) atTop (𝓝 0) :=
  (verticalInfSol_spec ha hd₀ hc₀).tendsto_atTop

/-- Far-field derivative decay `deriv (verticalInfSol a d₀ c₀) z → 0` as `z → ∞`. -/
theorem tendsto_deriv_verticalInfSol_atTop (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀) :
    Tendsto (deriv (verticalInfSol a d₀ c₀)) atTop (𝓝 0) := by
  have h2P : Tendsto (fun z ↦ 2 * monodPotential (verticalInfSol a d₀ c₀ z)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul
      (tendsto_monodPotential_zero (tendsto_verticalInfSol_atTop ha hd₀ hc₀))
  have hlim : Tendsto (fun z ↦ -Real.sqrt (2 * monodPotential (verticalInfSol a d₀ c₀ z)))
      atTop (𝓝 0) := by
    simpa [Function.comp_def] using ((Real.continuous_sqrt.tendsto 0).comp h2P).neg
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
  exact (deriv_verticalInfSol_colony_eq_neg_sqrt ha hd₀ hc₀ hz).symm

/-- Uniform convergence `verticalSteadySol a d₀ c₀ h → verticalInfSol a d₀ c₀` on every compact
interval `[-a, A]` (`A > 0`) as `h → ∞`. -/
theorem tendstoUniformlyOn_verticalSteadySol_height (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀)
    {A : ℝ} (hA : 0 < A) :
    TendstoUniformlyOn (fun h ↦ verticalSteadySol a d₀ c₀ h)
      (verticalInfSol a d₀ c₀) atTop (Icc (-a) A) := by
  have hsqrt_diff : ∀ {X Y : ℝ}, 0 ≤ Y → Y ≤ X →
      |Real.sqrt (X - Y) - Real.sqrt X| ≤ Real.sqrt Y := fun {X Y} hY hXY ↦ by
    have hle1 : Real.sqrt (X - Y) ≤ Real.sqrt X := Real.sqrt_le_sqrt (by linarith)
    have hle2 : Real.sqrt X ≤ Real.sqrt (X - Y) + Real.sqrt Y := by
      have hsq : X ≤ (Real.sqrt (X - Y) + Real.sqrt Y) ^ 2 := by
        have h1 := Real.sq_sqrt (sub_nonneg.mpr hXY)
        have h2 := Real.sq_sqrt hY
        nlinarith [mul_nonneg (Real.sqrt_nonneg (X - Y)) (Real.sqrt_nonneg Y)]
      rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
      exact Real.sqrt_le_sqrt hsq
    rw [abs_of_nonpos (sub_nonpos.mpr hle1)]; linarith
  have hPch_lim : Tendsto (fun h ↦ Real.sqrt (2 * monodPotential (verticalSteadySol a d₀ c₀ h h)))
      atTop (𝓝 0) := by
    have h2P : Tendsto (fun h ↦ 2 * monodPotential (verticalSteadySol a d₀ c₀ h h))
        atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul
        (tendsto_monodPotential_zero (tendsto_verticalSteadySol_at_height_atTop ha hd₀ hc₀))
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp h2P
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  set Kexp := Real.exp A
  have hKexp_pos : 0 < Kexp := Real.exp_pos A
  set η := ε / (2 * Kexp)
  have hη_pos : 0 < η := div_pos hε (by positivity)
  filter_upwards [eventually_gt_atTop A,
    Metric.tendsto_nhds.mp (tendsto_verticalSteadySol_zero_height_atTop ha hd₀ hc₀) η hη_pos,
    Metric.tendsto_nhds.mp hPch_lim η hη_pos] with h hh h0_dist hch_dist
  have hh_pos : 0 < h := hA.trans hh
  have hδ0 : dist (verticalSteadySol a d₀ c₀ h 0) (verticalInfSol a d₀ c₀ 0) ≤ η := by
    rw [verticalInfSol_at_zero ha hd₀ hc₀]; exact h0_dist.le
  have hch_le : Real.sqrt (2 * monodPotential (verticalSteadySol a d₀ c₀ h h)) ≤ η := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)] at hch_dist; exact hch_dist.le
  have hgron : ∀ z ∈ Icc 0 A,
      dist (verticalSteadySol a d₀ c₀ h z) (verticalInfSol a d₀ c₀ z) ≤
        gronwallBound η 1 (η + 0) (z - 0) :=
    dist_le_of_approx_trajectories_ODE lipschitzWith_infClampVec
      ((verticalSteadySol_spec ha hd₀ hc₀ hh_pos).contDiffOn_colony.continuousOn.mono
        (Icc_subset_Icc_right hh.le))
      (fun z hz ↦ (hasDerivWithinAt_verticalSteadySol_colony ha hd₀ hc₀ hh_pos
        ⟨hz.1, hz.2.le.trans hh.le⟩).mono_of_mem_nhdsWithin <| mem_nhdsWithin.mpr
          ⟨Iio h, isOpen_Iio, hz.2.trans hh, fun _ ht ↦
            ⟨hz.1.trans (mem_Ici.mp ht.2), (mem_Iio.mp ht.1).le⟩⟩)
      (fun z hz ↦ by
        rw [derivWithin_verticalSteadySol_eq_neg_sqrt ha hd₀ hc₀ hh_pos ⟨hz.1, hz.2.le.trans hh.le⟩]
        have hcz_nn :=
          (verticalSteadySol_pos ha hd₀ hc₀ hh_pos ⟨by linarith [hz.1], hz.2.le.trans hh.le⟩).le
        have hch_nn := (verticalSteadySol_bounds ha hd₀ hc₀ hh_pos).1.le
        have hle := (strictAntiOn_verticalSteadySol_colony ha hd₀ hc₀ hh_pos).antitoneOn
          ⟨hz.1, hz.2.le.trans hh.le⟩ ⟨hh_pos.le, le_rfl⟩ (hz.2.le.trans hh.le)
        have hP_le := strictMonoOn_monodPotential_Ici.monotoneOn (mem_Ici.mpr hch_nn)
          (mem_Ici.mpr hcz_nn) hle
        have hY_nn : 0 ≤ 2 * monodPotential (verticalSteadySol a d₀ c₀ h h) := by
          linarith [monodPotential_nonneg (u := verticalSteadySol a d₀ c₀ h h) (by linarith)]
        rw [Real.dist_eq, infClampVec, max_eq_left hcz_nn, neg_sub_neg, abs_sub_comm,
          show 2 * (monodPotential (verticalSteadySol a d₀ c₀ h z) -
            monodPotential (verticalSteadySol a d₀ c₀ h h)) =
            2 * monodPotential (verticalSteadySol a d₀ c₀ h z) -
            2 * monodPotential (verticalSteadySol a d₀ c₀ h h) by ring]
        exact (hsqrt_diff hY_nn (by linarith)).trans hch_le)
      ((contDiffOn_verticalInfSol_colony ha hd₀ hc₀).continuousOn.mono fun _ hs ↦ hs.1)
      (fun z hz ↦ (hasDerivWithinAt_verticalInfSol_colony ha hd₀ hc₀ hz.1).mono
        (Ici_subset_Ici.mpr hz.1))
      (fun z hz ↦ by
        have hnn := (verticalInfSol_bounds ha hd₀ hc₀ (z := z) (by linarith [hz.1])).1.le
        rw [infClampVec, max_eq_left hnn, dist_self])
      hδ0
  intro z hz
  rw [dist_comm]
  rcases le_or_gt z 0 with hz0 | hz0
  · rw [Real.dist_eq, verticalSteadySol_agar_eq ha hd₀ hc₀ hh_pos hz0,
      verticalInfSol_agar_eq ha hd₀ hc₀ hz0]
    have hdiff : ((verticalSteadySol a d₀ c₀ h 0 - c₀) / a * z + verticalSteadySol a d₀ c₀ h 0) -
        ((verticalLimZero a d₀ c₀ - c₀) / a * z + verticalLimZero a d₀ c₀) =
        ((a + z) / a) * (verticalSteadySol a d₀ c₀ h 0 - verticalLimZero a d₀ c₀) := by
      field_simp [ha.ne']; ring
    rw [hdiff, abs_mul, abs_of_nonneg (div_nonneg (by linarith [hz.1]) ha.le)]
    have hfac : (a + z) / a ≤ 1 := (div_le_one ha).mpr (by linarith)
    have hKge1 : 1 ≤ Kexp := Real.one_le_exp hA.le
    have hη_lt : η < ε := by
      dsimp [η]; rw [div_lt_iff₀ (by positivity)]; nlinarith
    rw [Real.dist_eq] at h0_dist
    nlinarith [abs_nonneg (verticalSteadySol a d₀ c₀ h 0 - verticalLimZero a d₀ c₀)]
  · have hgb := hgron z ⟨hz0.le, hz.2⟩
    rw [add_zero, sub_zero, gronwallBound_of_K_ne_0 one_ne_zero] at hgb
    simp only [one_mul, div_one] at hgb
    have hexp_le : Real.exp z ≤ Kexp := Real.exp_le_exp.mpr hz.2
    have hcalc : η * Real.exp z + η * (Real.exp z - 1) < ε := by
      have h1 : η * (2 * Real.exp z - 1) < η * (2 * Kexp) := by nlinarith
      have h2 : η * (2 * Kexp) = ε := div_mul_cancel₀ ε (by positivity)
      linarith
    linarith

/-- Pointwise convergence `verticalSteadySol a d₀ c₀ h z → verticalInfSol a d₀ c₀ z` as `h → ∞`
for every `z ≥ -a`. -/
theorem tendsto_verticalSteadySol_height_atTop (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀)
    {z : ℝ} (hz : -a ≤ z) :
    Tendsto (fun h ↦ verticalSteadySol a d₀ c₀ h z) atTop (𝓝 (verticalInfSol a d₀ c₀ z)) := by
  set A := max z 0 + 1
  have hA : 0 < A := by positivity
  have hunif := tendstoUniformlyOn_verticalSteadySol_height ha hd₀ hc₀ hA
  exact hunif.tendsto_at ⟨hz, by dsimp [A]; linarith [le_max_left z 0]⟩

/-- Strict comparison `verticalInfSol a d₀ c₀ z < verticalSteadySol a d₀ c₀ h z` for every
`z ∈ (-a, h]`. -/
theorem verticalInfSol_lt_verticalSteadySol (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀)
    {h : ℝ} (hh : 0 < h) {z : ℝ} (hz : z ∈ Ioc (-a) h) :
    verticalInfSol a d₀ c₀ z < verticalSteadySol a d₀ c₀ h z := by
  have hlim := tendsto_verticalSteadySol_height_atTop ha hd₀ hc₀ hz.1.le
  have h1 := verticalSteadySol_strictAnti_height ha hd₀ hc₀ hh (by linarith : h < h + 1) hz
  have h2 : verticalInfSol a d₀ c₀ z ≤ verticalSteadySol a d₀ c₀ (h + 1) z :=
    le_of_tendsto hlim <| by
      filter_upwards [eventually_gt_atTop (h + 1)] with h' hh'
      exact (verticalSteadySol_strictAnti_height ha hd₀ hc₀ (by linarith) hh'
        ⟨hz.1, hz.2.trans (by linarith)⟩).le
  linarith

end VerticalInfSolAPI

end Papers.arxiv_2608_22640

end
