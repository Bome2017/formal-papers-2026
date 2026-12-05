module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Berti, Andrea Corli, Luisa Malaguti,
   "Shock wavefronts for parabolic equations with sign-changing diffusivity", arXiv:2604.19595,
   https://arxiv.org/abs/2604.19595. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Singular First-Order Flux Boundary-Value Problem

This module develops in Lean with standard axioms the theory of the singular first-order
boundary-value problem
$$\dot{z}(u) = -c - \frac{K(u)}{z(u)} \quad (u \in (b, 1)), \qquad
  z(u) < 0 \quad (u \in (b, 1)), \qquad z(1) = 0,$$
where $b < 1$, $K \in C([b, 1])$ satisfies $K > 0$ on $(b, 1)$, and $c \in \mathbb{R}$ is a speed
parameter.

## Main declarations

- `Papers.arxiv_2604_19595.IsSingularFluxBVPSol`: solution predicate on $[b, 1]$, together
  with nonpositivity (`IsSingularFluxBVPSol.nonpos`) and the integral representation
  (`IsSingularFluxBVPSol.sub_eq_integral_flux`).
- `Papers.arxiv_2604_19595.le_isSingularFluxBVPSol_of_barrier`: barrier comparison principle
  yielding uniqueness (`IsSingularFluxBVPSol.unique`), strict monotonicity in $c$
  (`IsSingularFluxBVPSol.lt_of_lt`), and global $(1 - u)$-Lipschitz dependence on $c$
  (`IsSingularFluxBVPSol.abs_sub_le`).
- `Papers.arxiv_2604_19595.exists_isSingularFluxBVPSol` and
  `Papers.arxiv_2604_19595.singularFluxSol`: global existence via forward regularization in
  $s = 1 - u$ and monotone passage to the limit, with canonical solution API.
- `Papers.arxiv_2604_19595.fluxBoundSup` and
  `Papers.arxiv_2604_19595.criticalFluxSpeed`: left-endpoint negativity for $c \le 0$, slope
  bound $-c(u - b) \le z(u)$ when $z(b) = 0$, upper and lower square-root estimates, and the
  threshold characterization `singularFluxSol_at_left_eq_zero_iff`.

## Source correspondence

- First-order reduction and continuous extension on $[b, 1]$: `IsSingularFluxBVPSol`,
  `IsSingularFluxBVPSol.sub_eq_integral_flux`.
- Uniqueness, strict speed monotonicity, and global $(1 - u)$-Lipschitz dependence on $c$
  (Proposition 4.1, Theorem 1.1, invoking Lemma 3.3 of
  Berti–Corli–Malaguti 2020 and Proposition 3 of Berti–Corli–Malaguti 2021):
  `IsSingularFluxBVPSol.unique`, `IsSingularFluxBVPSol.lt_of_lt`,
  `IsSingularFluxBVPSol.abs_sub_le`, `singularFluxSol`.
- Left-endpoint sign, critical speed, and explicit square-root bounds (Proposition 4.2,
  Proposition 5.3, invoking Lemma 4.1 and Corollary 4.1 of Berti–Corli–Malaguti 2022):
  `IsSingularFluxBVPSol.left_lt_zero_of_nonpos`, `IsSingularFluxBVPSol.neg_speed_mul_sub_le`,
  `fluxBoundSup`, `criticalFluxSpeed`, `criticalFluxSpeed_pos`,
  `criticalFluxSpeed_le_two_mul_sqrt`, `two_mul_sqrt_le_criticalFluxSpeed`,
  `singularFluxSol_at_left_eq_zero_iff`.

## Formalization Notes

None in the statements and proofs formalized in this module.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped Interval NNReal

namespace Papers.arxiv_2604_19595

noncomputable section

private lemma nonneg_of_div_nonneg_of_pos {a d : ℝ} (h : 0 ≤ a / d) (hd : 0 < d) : 0 ≤ a := by
  by_contra! hlt
  exact (div_neg_of_neg_of_pos hlt hd).not_ge h

private lemma lt_zero_of_div_pos_of_neg {a d : ℝ} (h : 0 < a / d) (hd : d < 0) : a < 0 := by
  by_contra! hge
  exact (div_nonpos_of_nonneg_of_nonpos hge hd.le).not_gt h

private lemma hasDerivAt_fun_const_mul {f : ℝ → ℝ} {f' x : ℝ} (c : ℝ)
    (h : HasDerivAt f f' x) : HasDerivAt (fun u ↦ c * f u) (c * f') x := by
  simpa using (hasDerivAt_const x c).fun_mul h

private lemma hasDerivAt_fun_const_mul_id (c x : ℝ) :
    HasDerivAt (fun u : ℝ ↦ c * u) c x := by
  simpa using hasDerivAt_fun_const_mul c (hasDerivAt_id x)

private lemma tendsto_Ioo_right_nhds {a b : ℝ} {f : ℝ → ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Icc a b)) : Tendsto f (𝓝[Ioo a b] a) (𝓝 (f a)) :=
  (hcont a (left_mem_Icc.2 hab.le)).mono_left (nhdsWithin_mono _ Ioo_subset_Icc_self)

private lemma neBot_nhds_Ioo_left {a b : ℝ} (hab : a < b) : (𝓝[Ioo a b] a).NeBot :=
  mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hab.ne]; exact left_mem_Icc.2 hab.le)

private lemma neBot_nhds_Ioo_right {a b : ℝ} (hab : a < b) : (𝓝[Ioo a b] b).NeBot :=
  mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hab.ne]; exact right_mem_Icc.2 hab.le)

private lemma continuousOn_Icc_nonneg_of_pos_Ioo {b : ℝ} {f : ℝ → ℝ} (hb : b < 1)
    (hfc : ContinuousOn f (Icc b 1)) (hfp : ∀ u ∈ Ioo b 1, 0 < f u) :
    ∀ u ∈ Icc b 1, 0 ≤ f u := by
  intro u hu
  have hcl : u ∈ closure (Ioo b 1) := by rw [closure_Ioo hb.ne]; exact hu
  have : (𝓝[Ioo b 1] u).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
  exact ge_of_tendsto ((hfc u hu).mono_left (nhdsWithin_mono _ Ioo_subset_Icc_self))
    (eventually_nhdsWithin_of_forall fun v hv ↦ (hfp v hv).le)

/-! ### 1. Solution Predicate and Integral Identity -/

/-- A function $z : \mathbb{R} \to \mathbb{R}$ solves the singular first-order flux
boundary-value problem on $[b, 1]$ with speed $c$ and flux kernel $K$ if $z$ is continuous on
$[b, 1]$, vanishes at $1$, is strictly negative on $(b, 1)$, and satisfies
$z'(u) = -c - K(u)/z(u)$ on $(b, 1)$. -/
def IsSingularFluxBVPSol (b : ℝ) (K : ℝ → ℝ) (c : ℝ) (z : ℝ → ℝ) : Prop :=
  ContinuousOn z (Icc b 1) ∧ z 1 = 0 ∧ (∀ u ∈ Ioo b 1, z u < 0) ∧
    (∀ u ∈ Ioo b 1, HasDerivAt z (-c - K u / z u) u)

/-- Definitional unfolding of `IsSingularFluxBVPSol`. -/
theorem isSingularFluxBVPSol_def (b : ℝ) (K : ℝ → ℝ) (c : ℝ) (z : ℝ → ℝ) :
    IsSingularFluxBVPSol b K c z =
      (ContinuousOn z (Icc b 1) ∧ z 1 = 0 ∧ (∀ u ∈ Ioo b 1, z u < 0) ∧
        (∀ u ∈ Ioo b 1, HasDerivAt z (-c - K u / z u) u)) :=
  rfl

@[simp, grind =]
theorem isSingularFluxBVPSol_iff {b : ℝ} {K : ℝ → ℝ} {c : ℝ} {z : ℝ → ℝ} :
    IsSingularFluxBVPSol b K c z ↔
      ContinuousOn z (Icc b 1) ∧ z 1 = 0 ∧ (∀ u ∈ Ioo b 1, z u < 0) ∧
        (∀ u ∈ Ioo b 1, HasDerivAt z (-c - K u / z u) u) :=
  Iff.rfl

namespace IsSingularFluxBVPSol

variable {b : ℝ} {K : ℝ → ℝ} {c : ℝ} {z : ℝ → ℝ}

/-- Continuity on $[b, 1]$ extracted from `IsSingularFluxBVPSol`. -/
theorem continuousOn (hz : IsSingularFluxBVPSol b K c z) : ContinuousOn z (Icc b 1) := hz.1

/-- The terminal condition $z(1) = 0$ extracted from `IsSingularFluxBVPSol`. -/
theorem at_one (hz : IsSingularFluxBVPSol b K c z) : z 1 = 0 := hz.2.1

/-- Strict negativity on $(b, 1)$ extracted from `IsSingularFluxBVPSol`. -/
theorem neg_of_mem_Ioo (hz : IsSingularFluxBVPSol b K c z) {u : ℝ} (hu : u ∈ Ioo b 1) :
    z u < 0 := hz.2.2.1 u hu

/-- The pointwise derivative identity on $(b, 1)$ extracted from `IsSingularFluxBVPSol`. -/
theorem hasDerivAt (hz : IsSingularFluxBVPSol b K c z) {u : ℝ} (hu : u ∈ Ioo b 1) :
    HasDerivAt z (-c - K u / z u) u := hz.2.2.2 u hu

/-- `IsSingularFluxBVPSol` transfers across functions agreeing on $[b, 1]$ when $b \le 1$. -/
theorem congr {z₁ z₂ : ℝ → ℝ} (hb : b ≤ 1) (hz₁ : IsSingularFluxBVPSol b K c z₁)
    (heq : EqOn z₁ z₂ (Icc b 1)) : IsSingularFluxBVPSol b K c z₂ := by
  refine ⟨hz₁.continuousOn.congr heq.symm, ?_, ?_, ?_⟩
  · rw [← heq (right_mem_Icc.2 hb), hz₁.at_one]
  · intro u hu; rw [← heq (Ioo_subset_Icc_self hu)]; exact hz₁.neg_of_mem_Ioo hu
  · intro u hu
    have hev : z₂ =ᶠ[𝓝 u] z₁ :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds hu.1 hu.2) fun v hv ↦
        (heq (Ioo_subset_Icc_self hv)).symm
    have hd := (hz₁.hasDerivAt hu).congr_of_eventuallyEq hev
    rwa [← heq (Ioo_subset_Icc_self hu)]

/-- Any solution of the singular flux BVP is nonpositive on $[b, 1]$. -/
theorem nonpos (hz : IsSingularFluxBVPSol b K c z) : ∀ u ∈ Icc b 1, z u ≤ 0 := by
  intro u hu
  rcases eq_or_lt_of_le hu.2 with rfl | hu1
  · exact hz.at_one.le
  rcases eq_or_lt_of_le hu.1 with hbu | hbu
  · have : (𝓝[Ioo b 1] b).NeBot := neBot_nhds_Ioo_left (hbu ▸ hu1)
    have hten := tendsto_Ioo_right_nhds (hbu ▸ hu1) hz.continuousOn
    rw [← hbu]
    exact le_of_tendsto hten (eventually_nhdsWithin_of_forall fun v hv ↦
      (hz.neg_of_mem_Ioo hv).le)
  · exact (hz.neg_of_mem_Ioo ⟨hbu, hu1⟩).le

/-- The singular flux quotient $K(s)/(-z(s))$ is interval integrable on $[u_1, u_2]$ for all
$u_1, u_2 \in [b, 1]$. -/
theorem intervalIntegrable_flux (hK : ∀ u ∈ Ioo b 1, 0 ≤ K u)
    (hz : IsSingularFluxBVPSol b K c z) {u₁ u₂ : ℝ} (hu₁ : u₁ ∈ Icc b 1) (hu₂ : u₂ ∈ Icc b 1) :
    IntervalIntegrable (fun s ↦ K s / (-z s)) volume u₁ u₂ := by
  refine intervalIntegral.intervalIntegrable_deriv_of_nonneg (g := fun s ↦ z s + c * s)
    ((hz.continuousOn.mono (uIcc_subset_Icc hu₁ hu₂)).add (continuousOn_const.mul continuousOn_id))
    (fun s hs ↦ ?_) (fun s hs ↦ ?_)
  · have hs' : s ∈ Ioo b 1 :=
      ⟨lt_of_le_of_lt (le_min hu₁.1 hu₂.1) hs.1, lt_of_lt_of_le hs.2 (max_le hu₁.2 hu₂.2)⟩
    convert (hz.hasDerivAt hs').fun_add (hasDerivAt_fun_const_mul_id c s) using 1
    rw [div_neg]; ring
  · have hs' : s ∈ Ioo b 1 :=
      ⟨lt_of_le_of_lt (le_min hu₁.1 hu₂.1) hs.1, lt_of_lt_of_le hs.2 (max_le hu₁.2 hu₂.2)⟩
    exact div_nonneg (hK s hs') (neg_pos.mpr (hz.neg_of_mem_Ioo hs')).le

/-- When $u_1 \le u_2$ in $[b, 1]$, the flux quotient $K(s)/(-z(s))$ is integrable on
$[u_1, u_2]$. -/
theorem integrableOn_Icc_flux (hK : ∀ u ∈ Ioo b 1, 0 ≤ K u)
    (hz : IsSingularFluxBVPSol b K c z) {u₁ u₂ : ℝ} (hu₁ : u₁ ∈ Icc b 1) (hu₂ : u₂ ∈ Icc b 1)
    (hle : u₁ ≤ u₂) : IntegrableOn (fun s ↦ K s / (-z s)) (Icc u₁ u₂) :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hle).mp (hz.intervalIntegrable_flux hK hu₁ hu₂)

/-- Integral identity for the flux quotient on $[u_1, u_2] \subseteq [b, 1]$. -/
theorem integral_flux_eq (hK : ∀ u ∈ Ioo b 1, 0 ≤ K u)
    (hz : IsSingularFluxBVPSol b K c z) {u₁ u₂ : ℝ} (hu₁ : u₁ ∈ Icc b 1) (hu₂ : u₂ ∈ Icc b 1) :
    ∫ s in u₁..u₂, K s / (-z s) = z u₂ - z u₁ + c * (u₂ - u₁) := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right (f := fun s ↦ z s + c * s)
    ((hz.continuousOn.mono (uIcc_subset_Icc hu₁ hu₂)).add
      (continuousOn_const.mul continuousOn_id))
    (fun s hs ↦ ?_) (hz.intervalIntegrable_flux hK hu₁ hu₂)
  · rw [hftc]; ring
  · have hs' : s ∈ Ioo b 1 :=
      ⟨lt_of_le_of_lt (le_min hu₁.1 hu₂.1) hs.1, lt_of_lt_of_le hs.2 (max_le hu₁.2 hu₂.2)⟩
    convert ((hz.hasDerivAt hs').fun_add (hasDerivAt_fun_const_mul_id c s)).hasDerivWithinAt
      using 1
    rw [div_neg]; ring

/-- Difference formula $z(u_2) - z(u_1) = -c(u_2 - u_1) + \int_{u_1}^{u_2} K(s)/(-z(s))\,ds$
on $[b, 1]$. -/
theorem sub_eq_integral_flux (hK : ∀ u ∈ Ioo b 1, 0 ≤ K u)
    (hz : IsSingularFluxBVPSol b K c z) {u₁ u₂ : ℝ} (hu₁ : u₁ ∈ Icc b 1) (hu₂ : u₂ ∈ Icc b 1) :
    z u₂ - z u₁ = -c * (u₂ - u₁) + ∫ s in u₁..u₂, K s / (-z s) := by
  rw [hz.integral_flux_eq hK hu₁ hu₂]; ring

end IsSingularFluxBVPSol

/-! ### 2. Barrier Comparison, Monotonicity, Uniqueness, and Global Lipschitz Dependence -/

/-- Barrier comparison principle: any subsolution $w$ continuous on $[b, 1]$ with $w(1) \le 0$,
$w < 0$ on $(b, 1)$, and $w' \ge -c - K / w$ on $(b, 1)$ lies pointwise below every solution $z$
of the singular flux BVP on $[b, 1]$. -/
theorem le_isSingularFluxBVPSol_of_barrier {b : ℝ} {K : ℝ → ℝ} {c : ℝ} {z w w' : ℝ → ℝ}
    (hb : b < 1) (hK : ∀ u ∈ Ioo b 1, 0 ≤ K u) (hz : IsSingularFluxBVPSol b K c z)
    (hw_cont : ContinuousOn w (Icc b 1)) (hw_one : w 1 ≤ 0) (hw_neg : ∀ u ∈ Ioo b 1, w u < 0)
    (hw_deriv : ∀ u ∈ Ioo b 1, HasDerivAt w (w' u) u)
    (hw_ineq : ∀ u ∈ Ioo b 1, -c - K u / w u ≤ w' u) :
    ∀ u ∈ Icc b 1, w u ≤ z u := by
  by_contra! hnot
  obtain ⟨u₀, hu₀, hzu₀⟩ := hnot
  have hdiff_cont : ContinuousOn (fun u ↦ w u - z u) (Icc b 1) := hw_cont.sub hz.continuousOn
  have hu₁ : ∃ u₁ ∈ Ioo b 1, 0 < w u₁ - z u₁ := by
    rcases eq_or_lt_of_le hu₀.2 with rfl | hu₀1
    · linarith [hz.at_one]
    rcases eq_or_lt_of_le hu₀.1 with hbu₀ | hbu₀
    · have : (𝓝[Ioo b 1] u₀).NeBot := hbu₀ ▸ neBot_nhds_Ioo_left hb
      have hten : Tendsto (fun u ↦ w u - z u) (𝓝[Ioo b 1] u₀) (𝓝 (w u₀ - z u₀)) :=
        hbu₀ ▸ tendsto_Ioo_right_nhds hb hdiff_cont
      have hev : ∀ᶠ u in 𝓝[Ioo b 1] u₀, 0 < w u - z u := hten (Ioi_mem_nhds (sub_pos.mpr hzu₀))
      obtain ⟨u₁, hu₁_pos, hu₁_mem⟩ := (hev.and eventually_mem_nhdsWithin).exists
      exact ⟨u₁, hbu₀ ▸ hu₁_mem, hu₁_pos⟩
    · exact ⟨u₀, ⟨hbu₀, hu₀1⟩, sub_pos.mpr hzu₀⟩
  obtain ⟨u₁, hu₁, hpos₁⟩ := hu₁
  let S : Set ℝ := Icc u₁ 1 ∩ (fun u ↦ w u - z u) ⁻¹' Iic 0
  have hS_ne : S.Nonempty := ⟨1, ⟨hu₁.2.le, le_rfl⟩, by simpa [hz.at_one] using hw_one⟩
  have hS_bdd : BddBelow S := ⟨u₁, fun _ hu ↦ hu.1.1⟩
  have hS_closed : IsClosed S :=
    (hdiff_cont.mono (Icc_subset_Icc hu₁.1.le le_rfl)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Iic
  let u₂ := sInf S
  have hu₂ : u₂ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have hu₁u₂ : u₁ < u₂ := lt_of_le_of_ne hu₂.1.1 fun h ↦ by
    have : w u₁ - z u₁ ≤ 0 := by simpa [← h] using hu₂.2
    linarith
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun u ↦ w u - z u)
    (fun u ↦ w' u - (-c - K u / z u)) hu₁u₂
    (hdiff_cont.mono (Icc_subset_Icc hu₁.1.le hu₂.1.2)) fun u hu ↦ by
      have huIoo : u ∈ Ioo b 1 := ⟨hu₁.1.trans hu.1, hu.2.trans_le hu₂.1.2⟩
      exact (hw_deriv u huIoo).fun_sub (hz.hasDerivAt huIoo)
  have hξIoo : ξ ∈ Ioo b 1 := ⟨hu₁.1.trans hξ.1, hξ.2.trans_le hu₂.1.2⟩
  have hξ_pos : 0 < w ξ - z ξ := by
    by_contra! hle
    exact notMem_of_lt_csInf hξ.2 hS_bdd ⟨⟨hξ.1.le, hξ.2.le.trans hu₂.1.2⟩, hle⟩
  have hderiv_nn : 0 ≤ w' ξ - (-c - K ξ / z ξ) := by
    have hineq : (-c - K ξ / w ξ) - (-c - K ξ / z ξ) ≤ w' ξ - (-c - K ξ / z ξ) :=
      sub_le_sub_right (hw_ineq ξ hξIoo) _
    have hid : (-c - K ξ / w ξ) - (-c - K ξ / z ξ) = K ξ * (w ξ - z ξ) / (w ξ * z ξ) := by
      have hw0 : w ξ ≠ 0 := (hw_neg ξ hξIoo).ne
      have hz0 : z ξ ≠ 0 := (hz.neg_of_mem_Ioo hξIoo).ne
      field_simp; ring
    rw [hid] at hineq
    have hq := div_nonneg (mul_nonneg (hK ξ hξIoo) hξ_pos.le)
      (mul_pos_of_neg_of_neg (hw_neg ξ hξIoo) (hz.neg_of_mem_Ioo hξIoo)).le
    exact hq.trans hineq
  have hnum := nonneg_of_div_nonneg_of_pos (hslope ▸ hderiv_nn) (sub_pos.mpr hu₁u₂)
  have hu₂_le : w u₂ - z u₂ ≤ 0 := hu₂.2
  linarith

/-- Barrier comparison principle stated using `DifferentiableOn` and `deriv`. -/
theorem le_isSingularFluxBVPSol_of_barrier_deriv {b : ℝ} {K : ℝ → ℝ} {c : ℝ} {z w : ℝ → ℝ}
    (hb : b < 1) (hK : ∀ u ∈ Ioo b 1, 0 ≤ K u) (hz : IsSingularFluxBVPSol b K c z)
    (hw_cont : ContinuousOn w (Icc b 1)) (hw_one : w 1 ≤ 0) (hw_neg : ∀ u ∈ Ioo b 1, w u < 0)
    (hw_diff : DifferentiableOn ℝ w (Ioo b 1))
    (hw_ineq : ∀ u ∈ Ioo b 1, -c - K u / w u ≤ deriv w u) :
    ∀ u ∈ Icc b 1, w u ≤ z u :=
  le_isSingularFluxBVPSol_of_barrier hb hK hz hw_cont hw_one hw_neg
    (fun u hu ↦ (hw_diff u hu).differentiableAt (Ioo_mem_nhds hu.1 hu.2) |>.hasDerivAt) hw_ineq

namespace IsSingularFluxBVPSol

variable {b : ℝ} {K : ℝ → ℝ} {c c₁ c₂ : ℝ} {z z₁ z₂ : ℝ → ℝ}

/-- Monotonicity with respect to the speed parameter $c$: if $c_1 \le c_2$, then
$z_{c_1} \le z_{c_2}$ on $[b, 1]$. -/
theorem le_of_le (hK : ∀ u ∈ Ioo b 1, 0 ≤ K u)
    (hz₁ : IsSingularFluxBVPSol b K c₁ z₁) (hz₂ : IsSingularFluxBVPSol b K c₂ z₂)
    (hc : c₁ ≤ c₂) : ∀ u ∈ Icc b 1, z₁ u ≤ z₂ u := by
  intro u hu
  rcases eq_or_lt_of_le (hu.1.trans hu.2) with hb1 | hb
  · have hu1 : u = 1 := le_antisymm hu.2 (hb1 ▸ hu.1)
    simp [hu1, hz₁.at_one, hz₂.at_one]
  · refine le_isSingularFluxBVPSol_of_barrier hb hK hz₂ hz₁.continuousOn hz₁.at_one.le
      (fun v hv ↦ hz₁.neg_of_mem_Ioo hv) (fun v hv ↦ hz₁.hasDerivAt hv)
      (fun v _ ↦ by linarith) u hu

/-- Uniqueness of solutions to the singular flux BVP on $[b, 1]$. -/
theorem unique (hK : ∀ u ∈ Ioo b 1, 0 ≤ K u)
    (hz₁ : IsSingularFluxBVPSol b K c z₁) (hz₂ : IsSingularFluxBVPSol b K c z₂) :
    EqOn z₁ z₂ (Icc b 1) := fun u hu ↦
  le_antisymm (hz₁.le_of_le hK hz₂ le_rfl u hu) (hz₂.le_of_le hK hz₁ le_rfl u hu)

/-- Strict monotonicity on $(b, 1)$ with respect to the speed parameter $c$. -/
theorem lt_of_lt (hK : ∀ u ∈ Ioo b 1, 0 ≤ K u)
    (hz₁ : IsSingularFluxBVPSol b K c₁ z₁) (hz₂ : IsSingularFluxBVPSol b K c₂ z₂)
    (hc : c₁ < c₂) : ∀ u ∈ Ioo b 1, z₁ u < z₂ u := by
  intro u hu
  have hle := hz₁.le_of_le hK hz₂ hc.le u (Ioo_subset_Icc_self hu)
  rcases hle.lt_or_eq with hlt | heq
  · exact hlt
  · exfalso
    have hd : HasDerivAt (fun v ↦ z₁ v - z₂ v) (c₂ - c₁) u := by
      convert (hz₁.hasDerivAt hu).fun_sub (hz₂.hasDerivAt hu) using 1
      rw [heq]; ring
    have hten : Tendsto (slope (fun v ↦ z₁ v - z₂ v) u) (𝓝[>] u) (𝓝 (c₂ - c₁)) :=
      hd.tendsto_slope.mono_left (nhdsGT_le_nhdsNE u)
    have h1 : ∀ᶠ v in 𝓝[>] u, v ∈ Ioo u 1 := Ioo_mem_nhdsGT hu.2
    have h2 : ∀ᶠ v in 𝓝[>] u, 0 < slope (fun x ↦ z₁ x - z₂ x) u v :=
      hten (Ioi_mem_nhds (by linarith))
    obtain ⟨v, hvIoo, hvpos⟩ := (h1.and h2).exists
    rw [slope_def_field, heq, sub_self, sub_zero, div_pos_iff_of_pos_right (sub_pos.mpr hvIoo.1)]
      at hvpos
    linarith [hz₁.le_of_le hK hz₂ hc.le v ⟨hu.1.le.trans hvIoo.1.le, hvIoo.2.le⟩]

/-- One-sided $(1 - u)$-Lipschitz estimate: for $c_1 \le c_2$ and $u \in [b, 1]$,
$0 \le z_2(u) - z_1(u) \le (c_2 - c_1)(1 - u)$. -/
theorem sub_le_mul_one_sub (hK : ∀ u ∈ Ioo b 1, 0 ≤ K u)
    (hz₁ : IsSingularFluxBVPSol b K c₁ z₁) (hz₂ : IsSingularFluxBVPSol b K c₂ z₂)
    (hc : c₁ ≤ c₂) {u : ℝ} (hu : u ∈ Icc b 1) :
    0 ≤ z₂ u - z₁ u ∧ z₂ u - z₁ u ≤ (c₂ - c₁) * (1 - u) := by
  refine ⟨sub_nonneg.mpr (hz₁.le_of_le hK hz₂ hc u hu), ?_⟩
  rcases eq_or_lt_of_le hu.2 with rfl | hu1
  · simp [hz₁.at_one, hz₂.at_one]
  let h : ℝ → ℝ := fun v ↦ (z₂ v - z₁ v) + (c₂ - c₁) * (v - 1)
  let h' : ℝ → ℝ := fun v ↦ (-c₂ - K v / z₂ v) - (-c₁ - K v / z₁ v) + (c₂ - c₁)
  have hcont : ContinuousOn h (Icc u 1) :=
    ((hz₂.continuousOn.sub hz₁.continuousOn).mono (Icc_subset_Icc hu.1 le_rfl)).add
      (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope h h' hu1 hcont fun v hv ↦ by
    have hvIoo : v ∈ Ioo b 1 := ⟨hu.1.trans_lt hv.1, hv.2⟩
    have hlin : HasDerivAt (fun x ↦ (c₂ - c₁) * (x - 1)) (c₂ - c₁) v := by
      simpa using hasDerivAt_fun_const_mul (c₂ - c₁) ((hasDerivAt_id v).sub_const 1)
    exact ((hz₂.hasDerivAt hvIoo).fun_sub (hz₁.hasDerivAt hvIoo)).fun_add hlin
  have hξIoo : ξ ∈ Ioo b 1 := ⟨hu.1.trans_lt hξ.1, hξ.2⟩
  have hξ_nn : 0 ≤ h' ξ := by
    have hz10 : z₁ ξ ≠ 0 := (hz₁.neg_of_mem_Ioo hξIoo).ne
    have hz20 : z₂ ξ ≠ 0 := (hz₂.neg_of_mem_Ioo hξIoo).ne
    have hdiff_ξ : 0 ≤ z₂ ξ - z₁ ξ :=
      sub_nonneg.mpr (hz₁.le_of_le hK hz₂ hc ξ (Ioo_subset_Icc_self hξIoo))
    have hid : h' ξ = K ξ * (z₂ ξ - z₁ ξ) / (z₁ ξ * z₂ ξ) := by dsimp [h']; field_simp; ring
    rw [hid]
    exact div_nonneg (mul_nonneg (hK ξ hξIoo) hdiff_ξ)
      (mul_pos_of_neg_of_neg (hz₁.neg_of_mem_Ioo hξIoo) (hz₂.neg_of_mem_Ioo hξIoo)).le
  have hle : h u ≤ h 1 :=
    sub_nonneg.mp (nonneg_of_div_nonneg_of_pos (hslope ▸ hξ_nn) (sub_pos.mpr hu1))
  have hh1 : h 1 = 0 := by simp [h, hz₁.at_one, hz₂.at_one]
  rw [hh1] at hle
  dsimp [h] at hle
  linarith

/-- Global $(1 - u)$-Lipschitz dependence on the speed parameter $c$. -/
theorem abs_sub_le (hK : ∀ u ∈ Ioo b 1, 0 ≤ K u)
    (hz₁ : IsSingularFluxBVPSol b K c₁ z₁) (hz₂ : IsSingularFluxBVPSol b K c₂ z₂)
    {u : ℝ} (hu : u ∈ Icc b 1) :
    |z₁ u - z₂ u| ≤ (1 - u) * |c₁ - c₂| := by
  rcases le_total c₁ c₂ with hc | hc
  · have h := hz₁.sub_le_mul_one_sub hK hz₂ hc hu
    rw [abs_sub_comm (z₁ u) (z₂ u), abs_of_nonneg h.1, abs_sub_comm c₁ c₂,
      abs_of_nonneg (sub_nonneg.mpr hc)]
    nlinarith
  · have h := hz₂.sub_le_mul_one_sub hK hz₁ hc hu
    rw [abs_of_nonneg h.1, abs_of_nonneg (sub_nonneg.mpr hc)]
    nlinarith

/-- Uniform $(1 - b)$-Lipschitz dependence on the speed parameter $c$ across $[b, 1]$. -/
theorem abs_sub_le_left (hK : ∀ u ∈ Ioo b 1, 0 ≤ K u)
    (hz₁ : IsSingularFluxBVPSol b K c₁ z₁) (hz₂ : IsSingularFluxBVPSol b K c₂ z₂)
    {u : ℝ} (hu : u ∈ Icc b 1) :
    |z₁ u - z₂ u| ≤ (1 - b) * |c₁ - c₂| :=
  (hz₁.abs_sub_le hK hz₂ hu).trans (mul_le_mul_of_nonneg_right (by linarith [hu.1]) (abs_nonneg _))

end IsSingularFluxBVPSol

/-! ### 3. Existence via Regularized Forward ODE and Canonical Solution -/

private lemma exists_lt_in_Ioo_of_hasDerivWithinAt_pos {T s₀ d : ℝ} {f : ℝ → ℝ}
    (hs₀0 : 0 < s₀) (hs₀T : s₀ ≤ T) (hf : HasDerivWithinAt f d (Icc 0 T) s₀) (hd : 0 < d)
    (hf0 : f s₀ ≤ 0) : ∃ s ∈ Ioo 0 s₀, f s < 0 := by
  have hten : Tendsto (slope f s₀) (𝓝[Ioo 0 s₀] s₀) (𝓝 d) :=
    (hasDerivWithinAt_iff_tendsto_slope.mp hf).mono_left
      (nhdsWithin_mono _ fun s hs ↦ ⟨⟨hs.1.le, hs.2.le.trans hs₀T⟩, hs.2.ne⟩)
  have : (𝓝[Ioo 0 s₀] s₀).NeBot := neBot_nhds_Ioo_right hs₀0
  have hev : ∀ᶠ s in 𝓝[Ioo 0 s₀] s₀, 0 < slope f s₀ s := hten (Ioi_mem_nhds hd)
  obtain ⟨s, hsl, hsIoo⟩ := (hev.and eventually_mem_nhdsWithin).exists
  rw [slope_def_field] at hsl
  have hfs := lt_zero_of_div_pos_of_neg hsl (sub_neg.mpr hsIoo.2)
  exact ⟨s, hsIoo, by linarith⟩

private lemma exists_regFluxSol {T c : ℝ} {Ktilde : ℝ → ℝ} (hT : 0 < T)
    (hKt_cont : Continuous Ktilde) (hKt_nn : ∀ s, 0 ≤ Ktilde s)
    (hKt_bd : ∃ Kmax : ℝ, ∀ s ∈ Icc 0 T, Ktilde s ≤ Kmax) {ε : ℝ} (hε : 0 < ε) :
    ∃ y : ℝ → ℝ, y 0 = ε ∧ (∀ s ∈ Icc 0 T, 0 < y s) ∧
      ∀ s ∈ Icc 0 T, HasDerivWithinAt y (-c + (Ktilde s + ε) / y s) (Icc 0 T) s := by
  obtain ⟨Kmax_raw, hKmax_raw⟩ := hKt_bd
  let Kmax : ℝ := max Kmax_raw 0
  have hKmax_nn : 0 ≤ Kmax := le_max_right _ _
  have hKmax : ∀ s ∈ Icc 0 T, Ktilde s ≤ Kmax :=
    fun s hs ↦ (hKmax_raw s hs).trans (le_max_left _ _)
  let η : ℝ := ε / (|c| + 2)
  have hη : 0 < η := div_pos hε (by positivity)
  let F : ℝ → ℝ → ℝ := fun s y ↦ -c + (Ktilde s + ε) / max y η
  let M : ℝ≥0 := ⟨|c| + (Kmax + ε) / η, by positivity⟩
  let L : ℝ≥0 := ⟨(Kmax + ε) / η ^ 2, by positivity⟩
  let T_nn : ℝ≥0 := ⟨T, hT.le⟩
  let a : ℝ≥0 := M * T_nn
  let t₀ : Icc (0 : ℝ) T := ⟨0, left_mem_Icc.2 hT.le⟩
  have hPL : IsPicardLindelof F t₀ ε a 0 M L := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro s hs
      refine (LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_).lipschitzOnWith
      rw [Real.dist_eq, Real.dist_eq]
      have hy₁ : η ≤ max y₁ η := le_max_right _ _
      have hy₂ : η ≤ max y₂ η := le_max_right _ _
      have hy₁_pos : 0 < max y₁ η := hη.trans_le hy₁
      have hy₂_pos : 0 < max y₂ η := hη.trans_le hy₂
      have hid : F s y₁ - F s y₂ =
          (Ktilde s + ε) * (max y₂ η - max y₁ η) / (max y₁ η * max y₂ η) := by
        dsimp [F]; field_simp; ring
      have hmax : |max y₂ η - max y₁ η| ≤ |y₁ - y₂| := by
        rcases le_total y₁ η with h1 | h1 <;> rcases le_total y₂ η with h2 | h2
        · simp [max_eq_right h1, max_eq_right h2]
        · rw [max_eq_right h1, max_eq_left h2, abs_of_nonneg (sub_nonneg.2 h2),
            abs_of_nonpos (sub_nonpos.2 (h1.trans h2))]; linarith
        · rw [max_eq_left h1, max_eq_right h2, abs_of_nonpos (sub_nonpos.2 h1),
            abs_of_nonneg (sub_nonneg.2 (h2.trans h1))]; linarith
        · rw [max_eq_left h1, max_eq_left h2, abs_sub_comm]
      rw [hid, abs_div, abs_mul, abs_of_nonneg (add_nonneg (hKt_nn s) hε.le),
        abs_of_pos (mul_pos hy₁_pos hy₂_pos)]
      have hnum : (Ktilde s + ε) * |max y₂ η - max y₁ η| ≤ (Kmax + ε) * |y₁ - y₂| :=
        mul_le_mul (add_le_add (hKmax s hs) le_rfl) hmax (abs_nonneg _)
          (add_nonneg hKmax_nn hε.le)
      have hden : η ^ 2 ≤ max y₁ η * max y₂ η := by
        rw [sq]; exact mul_le_mul hy₁ hy₂ hη.le hy₁_pos.le
      calc (Ktilde s + ε) * |max y₂ η - max y₁ η| / (max y₁ η * max y₂ η)
          ≤ (Kmax + ε) * |y₁ - y₂| / η ^ 2 :=
            div_le_div₀ (by positivity) hnum (sq_pos_of_pos hη) hden
        _ = (L : ℝ) * |y₁ - y₂| := by change _ = ((Kmax + ε) / η ^ 2) * |y₁ - y₂|; ring
    · intro y _
      exact (continuous_const.add ((hKt_cont.add continuous_const).div_const _)).continuousOn
    · intro s hs y _
      rw [Real.norm_eq_abs]
      have hdiv : |(Ktilde s + ε) / max y η| ≤ (Kmax + ε) / η := by
        rw [abs_of_nonneg (div_nonneg (add_nonneg (hKt_nn s) hε.le)
          (hη.trans_le (le_max_right _ _)).le)]
        exact div_le_div₀ (add_nonneg hKmax_nn hε.le) (add_le_add (hKmax s hs) le_rfl) hη
          (le_max_right _ _)
      calc |-c + (Ktilde s + ε) / max y η|
          ≤ |-c| + |(Ktilde s + ε) / max y η| := abs_add_le _ _
        _ ≤ |c| + (Kmax + ε) / η := by rw [abs_neg]; linarith
    · change (M : ℝ) * max (T - (t₀ : ℝ)) ((t₀ : ℝ) - 0) ≤ (a : ℝ) - 0
      have ht₀0 : (t₀ : ℝ) = 0 := rfl
      rw [ht₀0, sub_self, sub_zero, sub_zero, max_eq_left hT.le]
      change (M : ℝ) * T ≤ (M : ℝ) * (T_nn : ℝ)
      rfl
  obtain ⟨y, hy0, hy_deriv⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hy_cont : ContinuousOn y (Icc 0 T) := fun s hs ↦ (hy_deriv s hs).continuousWithinAt
  have hy_gt_eta : ∀ s ∈ Icc 0 T, η < y s := by
    by_contra! hle
    let S : Set ℝ := Icc 0 T ∩ y ⁻¹' Iic η
    have hS_ne : S.Nonempty := let ⟨s, hs, hys⟩ := hle; ⟨s, hs, hys⟩
    have hS_bdd : BddBelow S := ⟨0, fun _ hs ↦ hs.1.1⟩
    have hS_closed : IsClosed S := hy_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    let s₀ := sInf S
    have hs₀ : s₀ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have hη_lt_ε : η < ε := div_lt_self hε (by linarith [abs_nonneg c])
    have hs₀0 : 0 < s₀ := lt_of_le_of_ne hs₀.1.1 fun h ↦ by
      have : y 0 ≤ η := by simpa [← h] using hs₀.2
      change y 0 = ε at hy0; linarith
    have hF_ge : 2 ≤ F s₀ (y s₀) := by
      have h1 : ε / η = |c| + 2 := by dsimp [η]; field_simp [hε.ne']
      have h2 : |c| + 2 ≤ (Ktilde s₀ + ε) / η :=
        h1 ▸ div_le_div_of_nonneg_right (le_add_of_nonneg_left (hKt_nn s₀)) hη.le
      dsimp [F]; rw [max_eq_right hs₀.2]; linarith [le_abs_self c]
    obtain ⟨s, hsIoo, hlt⟩ := exists_lt_in_Ioo_of_hasDerivWithinAt_pos hs₀0 hs₀.1.2
      ((hy_deriv s₀ hs₀.1).fun_sub (hasDerivWithinAt_const s₀ _ η)) (by linarith)
      (sub_nonpos.mpr hs₀.2)
    exact notMem_of_lt_csInf hsIoo.2 hS_bdd
      ⟨⟨hsIoo.1.le, hsIoo.2.le.trans hs₀.1.2⟩, by change y s ≤ η; linarith⟩
  refine ⟨y, hy0, fun s hs ↦ hη.trans (hy_gt_eta s hs), fun s hs ↦ ?_⟩
  have hd := hy_deriv s hs
  dsimp [F] at hd
  rwa [max_eq_left (hy_gt_eta s hs).le] at hd

private lemma regFluxSol_lt_of_lt {T c : ℝ} {Ktilde : ℝ → ℝ} {ε₁ ε₂ : ℝ} {y₁ y₂ : ℝ → ℝ}
    (hε : ε₁ < ε₂) (hy₁0 : y₁ 0 = ε₁) (hy₂0 : y₂ 0 = ε₂)
    (hy₁_pos : ∀ s ∈ Icc 0 T, 0 < y₁ s) (_hy₂_pos : ∀ s ∈ Icc 0 T, 0 < y₂ s)
    (hy₁_d : ∀ s ∈ Icc 0 T, HasDerivWithinAt y₁ (-c + (Ktilde s + ε₁) / y₁ s) (Icc 0 T) s)
    (hy₂_d : ∀ s ∈ Icc 0 T, HasDerivWithinAt y₂ (-c + (Ktilde s + ε₂) / y₂ s) (Icc 0 T) s) :
    ∀ s ∈ Icc 0 T, y₁ s < y₂ s := by
  by_contra! hnot
  have hy₁_cont : ContinuousOn y₁ (Icc 0 T) := fun s hs ↦ (hy₁_d s hs).continuousWithinAt
  have hy₂_cont : ContinuousOn y₂ (Icc 0 T) := fun s hs ↦ (hy₂_d s hs).continuousWithinAt
  have hdiff_cont : ContinuousOn (fun s ↦ y₂ s - y₁ s) (Icc 0 T) := hy₂_cont.sub hy₁_cont
  let S : Set ℝ := Icc 0 T ∩ (fun s ↦ y₂ s - y₁ s) ⁻¹' Iic 0
  have hS_ne : S.Nonempty := let ⟨s, hs, hys⟩ := hnot; ⟨s, hs, sub_nonpos.mpr hys⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ hs ↦ hs.1.1⟩
  have hS_closed : IsClosed S := hdiff_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  let s₀ := sInf S
  have hs₀ : s₀ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have hs₀0 : 0 < s₀ := lt_of_le_of_ne hs₀.1.1 fun h ↦ by
    have : y₂ 0 - y₁ 0 ≤ 0 := by simpa [← h] using hs₀.2
    linarith
  have heq : y₂ s₀ = y₁ s₀ := by
    have : (𝓝[Ioo 0 s₀] s₀).NeBot := neBot_nhds_Ioo_right hs₀0
    have hten : Tendsto (fun s ↦ y₂ s - y₁ s) (𝓝[Ioo 0 s₀] s₀) (𝓝 (y₂ s₀ - y₁ s₀)) :=
      (hdiff_cont s₀ hs₀.1).mono_left
        (nhdsWithin_mono _ fun s hs ↦ ⟨hs.1.le, hs.2.le.trans hs₀.1.2⟩)
    have hnn : 0 ≤ y₂ s₀ - y₁ s₀ :=
      ge_of_tendsto hten (eventually_nhdsWithin_of_forall (s := Ioo 0 s₀) fun s hs ↦ by
        by_contra! hneg
        exact notMem_of_lt_csInf hs.2 hS_bdd
          ⟨⟨hs.1.le, hs.2.le.trans hs₀.1.2⟩, show y₂ s - y₁ s ≤ 0 from hneg.le⟩)
    have hnp : y₂ s₀ - y₁ s₀ ≤ 0 := hs₀.2
    linarith
  have hsub : HasDerivWithinAt (fun s ↦ y₂ s - y₁ s) ((ε₂ - ε₁) / y₁ s₀) (Icc 0 T) s₀ := by
    convert (hy₂_d s₀ hs₀.1).fun_sub (hy₁_d s₀ hs₀.1) using 1
    rw [heq]; ring
  obtain ⟨s, hsIoo, hlt⟩ := exists_lt_in_Ioo_of_hasDerivWithinAt_pos hs₀0 hs₀.1.2 hsub
    (div_pos (sub_pos.mpr hε) (hy₁_pos s₀ hs₀.1)) (by simp [heq])
  exact notMem_of_lt_csInf hsIoo.2 hS_bdd ⟨⟨hsIoo.1.le, hsIoo.2.le.trans hs₀.1.2⟩, hlt.le⟩

private lemma regFluxSol_uniform_lower_bound {T c s₀ s₁ : ℝ} {Ktilde : ℝ → ℝ}
    (hs₀0 : 0 < s₀) (hs₀₁ : s₀ ≤ s₁) (hs₁T : s₁ < T)
    (hKt_cont : Continuous Ktilde) (hKt_pos : ∀ s ∈ Ioo 0 T, 0 < Ktilde s) :
    ∃ δ > 0, ∀ (ε : ℝ) (y : ℝ → ℝ), 0 < ε → (∀ s ∈ Icc 0 T, 0 < y s) →
      (∀ s ∈ Icc 0 T, HasDerivWithinAt y (-c + (Ktilde s + ε) / y s) (Icc 0 T) s) →
      ∀ s ∈ Icc s₀ s₁, δ ≤ y s := by
  have hcomp_sub : Icc (s₀ / 2) s₁ ⊆ Ioo 0 T :=
    fun s hs ↦ ⟨lt_of_lt_of_le (half_pos hs₀0) hs.1, hs.2.trans_lt hs₁T⟩
  obtain ⟨smin, hsmin_mem, hsmin⟩ := (isCompact_Icc (a := s₀ / 2) (b := s₁)).exists_isMinOn
    ⟨s₁, by linarith, le_rfl⟩ hKt_cont.continuousOn
  let m : ℝ := Ktilde smin
  have hm_pos : 0 < m := hKt_pos smin (hcomp_sub hsmin_mem)
  let δ : ℝ := min (m / (|c| + 1)) (s₀ / 4)
  refine ⟨δ, lt_min (div_pos hm_pos (by positivity)) (by linarith),
    fun ε y hε hy_pos hy_deriv s hs ↦ ?_⟩
  have hy_cont : ContinuousOn y (Icc 0 T) := fun t ht ↦ (hy_deriv t ht).continuousWithinAt
  have hy_deriv_ge : ∀ t ∈ Icc (s₀ / 2) s₁, y t ≤ δ → 1 ≤ -c + (Ktilde t + ε) / y t := by
    intro t ht hyt
    have hyt_pos := hy_pos t (Ioo_subset_Icc_self (hcomp_sub ht))
    have hdiv : |c| + 1 ≤ (Ktilde t + ε) / y t := by
      have h1 : |c| + 1 = m / (m / (|c| + 1)) := by field_simp [hm_pos.ne']
      rw [h1]
      exact div_le_div₀ ((hm_pos.le.trans (hsmin ht)).trans (le_add_of_nonneg_right hε.le))
        ((hsmin ht).trans (le_add_of_nonneg_right hε.le)) hyt_pos (hyt.trans (min_le_left _ _))
    have hc1 : (1 : ℝ) ≤ -c + (|c| + 1) := by linarith only [le_abs_self c]
    exact hc1.trans (add_le_add le_rfl hdiv)
  by_contra! hys
  have hsub_Icc : Icc (s₀ / 2) s ⊆ Icc 0 T := Icc_subset_Icc (by linarith) (hs.2.trans hs₁T.le)
  by_cases hhit : ∃ t ∈ Icc (s₀ / 2) s, δ ≤ y t
  · let S : Set ℝ := Icc (s₀ / 2) s ∩ y ⁻¹' Ici δ
    have hS_ne : S.Nonempty := let ⟨t, ht, hyt⟩ := hhit; ⟨t, ht, hyt⟩
    have hS_bdd : BddAbove S := ⟨s, fun _ ht ↦ ht.1.2⟩
    have hS_closed : IsClosed S :=
      (hy_cont.mono hsub_Icc).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    let t₁ := sSup S
    have ht₁ : t₁ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
    have ht₁s : t₁ < s := lt_of_le_of_ne ht₁.1.2 fun h ↦ by
      have : δ ≤ y s := by simpa [← h] using ht₁.2
      linarith
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope y (fun t ↦ -c + (Ktilde t + ε) / y t)
      ht₁s (hy_cont.mono (Icc_subset_Icc (ht₁.1.1.trans' (by linarith)) (hs.2.trans hs₁T.le)))
      fun t ht ↦
        let htIoo := hcomp_sub ⟨ht₁.1.1.trans ht.1.le, ht.2.le.trans hs.2⟩
        (hy_deriv t (Ioo_subset_Icc_self htIoo)).hasDerivAt (Icc_mem_nhds htIoo.1 htIoo.2)
    have hyξ_lt : y ξ < δ := by
      by_contra! hge
      exact notMem_of_csSup_lt hξ.1 hS_bdd ⟨⟨ht₁.1.1.trans hξ.1.le, hξ.2.le⟩, hge⟩
    have h1 := hy_deriv_ge ξ ⟨ht₁.1.1.trans hξ.1.le, hξ.2.le.trans hs.2⟩ hyξ_lt.le
    rw [hslope] at h1
    have hys_ge := sub_nonneg.mp (nonneg_of_div_nonneg_of_pos (zero_le_one.trans h1)
      (sub_pos.mpr ht₁s))
    have hδ_le_t₁ : δ ≤ y t₁ := ht₁.2
    linarith only [hys, hys_ge, hδ_le_t₁]
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope y (fun t ↦ -c + (Ktilde t + ε) / y t)
      (by linarith [hs.1]) (hy_cont.mono hsub_Icc) fun t ht ↦
        let htIoo := hcomp_sub ⟨ht.1.le, ht.2.le.trans hs.2⟩
        (hy_deriv t (Ioo_subset_Icc_self htIoo)).hasDerivAt (Icc_mem_nhds htIoo.1 htIoo.2)
    have hyξ_lt : y ξ < δ := by
      by_contra! hge
      exact hhit ⟨ξ, ⟨hξ.1.le, hξ.2.le⟩, hge⟩
    have h1 := hy_deriv_ge ξ ⟨hξ.1.le, hξ.2.le.trans hs.2⟩ hyξ_lt.le
    rw [hslope] at h1
    have hy_diff : 1 * (s - s₀ / 2) ≤ y s - y (s₀ / 2) :=
      (le_div_iff₀ (by linarith [hs.1])).mp h1
    have hy_half := hy_pos (s₀ / 2)
      (Ioo_subset_Icc_self (hcomp_sub ⟨le_rfl, by linarith [hs.1, hs.2]⟩))
    have hδ_le : δ ≤ s₀ / 4 := min_le_right _ _
    linarith only [hs₀0, hs.1, hys, hy_diff, hy_half, hδ_le]

/-- Existence of a solution to the singular first-order flux boundary-value problem on $[b, 1]$
for every $b < 1$, continuous $K$ on $[b, 1]$ with $K > 0$ on $(b, 1)$, and speed
$c \in \mathbb{R}$. -/
theorem exists_isSingularFluxBVPSol {b : ℝ} {K : ℝ → ℝ} (hb : b < 1)
    (hK_cont : ContinuousOn K (Icc b 1)) (hK_pos : ∀ u ∈ Ioo b 1, 0 < K u) (c : ℝ) :
    ∃ z : ℝ → ℝ, IsSingularFluxBVPSol b K c z := by
  let T : ℝ := 1 - b
  have hT : 0 < T := sub_pos.mpr hb
  let clamp : ℝ → ℝ := fun s ↦ max 0 (min T s)
  have hclamp_mem : ∀ s : ℝ, 1 - clamp s ∈ Icc b 1 := fun s ↦
    ⟨by linarith [max_le hT.le (min_le_left T s)], by linarith [le_max_left 0 (min T s)]⟩
  have hclamp_eq : ∀ s ∈ Icc 0 T, clamp s = s :=
    fun s hs ↦ by dsimp [clamp]; rw [min_eq_right hs.2, max_eq_right hs.1]
  let Ktilde : ℝ → ℝ := fun s ↦ K (1 - clamp s)
  have hKt_cont : Continuous Ktilde := hK_cont.comp_continuous
    (continuous_const.sub (continuous_const.max (continuous_const.min continuous_id))) hclamp_mem
  have hKt_nn : ∀ s, 0 ≤ Ktilde s :=
    fun s ↦ continuousOn_Icc_nonneg_of_pos_Ioo hb hK_cont hK_pos _ (hclamp_mem s)
  have hKt_pos : ∀ s ∈ Ioo 0 T, 0 < Ktilde s := fun s hs ↦ by
    dsimp [Ktilde]; rw [hclamp_eq s (Ioo_subset_Icc_self hs)]
    exact hK_pos (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
  obtain ⟨smax, -, hsmax⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.2 hT.le⟩ hKt_cont.continuousOn
  let Kmax : ℝ := max (Ktilde smax) 0
  have hKmax : ∀ s ∈ Icc 0 T, Ktilde s ≤ Kmax := fun s hs ↦ (hsmax hs).trans (le_max_left _ _)
  have h_ex : ∀ n : ℕ, ∃ y : ℝ → ℝ, y 0 = 1 / ((n : ℝ) + 1) ∧ (∀ s ∈ Icc 0 T, 0 < y s) ∧
      ∀ s ∈ Icc 0 T, HasDerivWithinAt y (-c + (Ktilde s + 1 / ((n : ℝ) + 1)) / y s) (Icc 0 T) s :=
    fun n ↦ exists_regFluxSol hT hKt_cont hKt_nn ⟨Kmax, hKmax⟩ (by positivity)
  choose y hy0 hy_pos hy_deriv using h_ex
  have hy_anti : ∀ s ∈ Icc 0 T, Antitone (fun n ↦ y n s) := by
    intro s hs m n hmn
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · exact le_rfl
    exact (regFluxSol_lt_of_lt (by gcongr : (1 : ℝ) / ((n : ℝ) + 1) < 1 / ((m : ℝ) + 1))
      (hy0 n) (hy0 m) (hy_pos n) (hy_pos m) (hy_deriv n) (hy_deriv m) s hs).le
  let ystar : ℝ → ℝ := fun s ↦ ⨅ n : ℕ, y n s
  have hy_tendsto : ∀ s ∈ Icc 0 T, Tendsto (fun n ↦ y n s) atTop (𝓝 (ystar s)) := fun s hs ↦
    tendsto_atTop_ciInf (hy_anti s hs) ⟨0, by rintro _ ⟨n, rfl⟩; exact (hy_pos n s hs).le⟩
  have hystar_le : ∀ s ∈ Icc 0 T, ∀ n : ℕ, ystar s ≤ y n s := fun s hs n ↦
    ciInf_le ⟨0, by rintro _ ⟨k, rfl⟩; exact (hy_pos k s hs).le⟩ n
  have hystar_nn : ∀ s ∈ Icc 0 T, 0 ≤ ystar s := fun s hs ↦ le_ciInf fun n ↦ (hy_pos n s hs).le
  have hystar_zero : ystar 0 = 0 := tendsto_nhds_unique (hy_tendsto 0 (left_mem_Icc.2 hT.le))
    (by simp_rw [hy0]; exact tendsto_one_div_add_atTop_nhds_zero_nat)
  have hystar_compact : ∀ a' b' : ℝ, 0 < a' → a' ≤ b' → b' < T →
      (∃ δ > 0, ∀ s ∈ Icc a' b', δ ≤ ystar s) ∧
      (∃ M > 0, ∀ s₁ ∈ Icc a' b', ∀ s₂ ∈ Icc a' b', |ystar s₂ - ystar s₁| ≤ M * |s₂ - s₁|) ∧
      ystar b' - ystar a' = ∫ s in a'..b', (-c + Ktilde s / ystar s) := by
    intro a' b' ha' hab' hb'
    obtain ⟨δ, hδ, hlb⟩ := regFluxSol_uniform_lower_bound ha' hab' hb' hKt_cont hKt_pos
    have hδ_star : ∀ s ∈ Icc a' b', δ ≤ ystar s := fun s hs ↦
      le_ciInf fun n ↦ hlb (1 / ((n : ℝ) + 1)) (y n) (by positivity) (hy_pos n) (hy_deriv n) s hs
    let M : ℝ := |c| + (Kmax + 1) / δ + 1
    have hsub_Icc : Icc a' b' ⊆ Icc 0 T := Icc_subset_Icc ha'.le hb'.le
    have hcont_n : ∀ n : ℕ, ContinuousOn (y n) (Icc a' b') :=
      fun n s hs ↦ ((hy_deriv n s (hsub_Icc hs)).continuousWithinAt).mono hsub_Icc
    have hcont_fn : ∀ n : ℕ,
        ContinuousOn (fun s ↦ -c + (Ktilde s + 1 / ((n : ℝ) + 1)) / y n s) (Icc a' b') :=
      fun n ↦ continuousOn_const.add ((hKt_cont.continuousOn.add continuousOn_const).div
        (hcont_n n) fun s hs ↦ (hy_pos n s (hsub_Icc hs)).ne')
    have hF_bound : ∀ n : ℕ, ∀ s ∈ Icc a' b',
        |-c + (Ktilde s + 1 / ((n : ℝ) + 1)) / y n s| ≤ M := by
      intro n s hs
      have hyn_ge := hlb _ _ (by positivity) (hy_pos n) (hy_deriv n) s hs
      have h1n : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      have hdiv : |(Ktilde s + 1 / ((n : ℝ) + 1)) / y n s| ≤ (Kmax + 1) / δ := by
        rw [abs_of_nonneg (div_nonneg (add_nonneg (hKt_nn s) (by positivity))
          (hδ.trans_le hyn_ge).le)]
        exact div_le_div₀ (by positivity) (add_le_add (hKmax s (hsub_Icc hs)) h1n) hδ hyn_ge
      calc |-c + (Ktilde s + 1 / ((n : ℝ) + 1)) / y n s|
          ≤ |-c| + |(Ktilde s + 1 / ((n : ℝ) + 1)) / y n s| := abs_add_le _ _
        _ ≤ M := by rw [abs_neg]; dsimp [M]; linarith
    have hLip_star : ∀ s₁ ∈ Icc a' b', ∀ s₂ ∈ Icc a' b',
        |ystar s₂ - ystar s₁| ≤ M * |s₂ - s₁| := by
      intro s₁ hs₁ s₂ hs₂
      refine le_of_tendsto (((hy_tendsto s₂ (hsub_Icc hs₂)).sub
        (hy_tendsto s₁ (hsub_Icc hs₁))).abs) (Eventually.of_forall fun n ↦ ?_)
      have hm := (convex_Icc a' b').norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := y n) (f' := fun s ↦ -c + (Ktilde s + 1 / ((n : ℝ) + 1)) / y n s)
        (fun s hs ↦ (hy_deriv n s (hsub_Icc hs)).mono hsub_Icc)
        (fun s hs ↦ by simpa only [Real.norm_eq_abs] using hF_bound n s hs) hs₁ hs₂
      simpa only [Real.norm_eq_abs] using hm
    have hint_n : ∀ n : ℕ,
        y n b' - y n a' = ∫ s in a'..b', (-c + (Ktilde s + 1 / ((n : ℝ) + 1)) / y n s) := by
      intro n
      refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab' (hcont_n n) (fun s hs ↦ ?_)
        ((hcont_fn n).intervalIntegrable_of_Icc hab')).symm
      have hs0T : s ∈ Ioo 0 T := ⟨ha'.trans hs.1, hs.2.trans hb'⟩
      exact (hy_deriv n s (Ioo_subset_Icc_self hs0T)).hasDerivAt (Icc_mem_nhds hs0T.1 hs0T.2)
    have hLHS : Tendsto (fun n ↦ y n b' - y n a') atTop (𝓝 (ystar b' - ystar a')) :=
      (hy_tendsto b' ⟨ha'.le.trans hab', hb'.le⟩).sub (hy_tendsto a' ⟨ha'.le, hab'.trans hb'.le⟩)
    have hRHS : Tendsto (fun n : ℕ ↦ ∫ s in a'..b', (-c + (Ktilde s + 1 / ((n : ℝ) + 1)) / y n s))
        atTop (𝓝 (∫ s in a'..b', (-c + Ktilde s / ystar s))) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M)
        (Eventually.of_forall fun n ↦ ?_) (Eventually.of_forall fun n ↦ Eventually.of_forall
          fun s hs ↦ ?_) intervalIntegrable_const (Eventually.of_forall fun s hs ↦ ?_)
      · rw [uIoc_of_le hab']; exact ((hcont_fn n).mono Ioc_subset_Icc_self).aestronglyMeasurable
          measurableSet_Ioc
      · rw [uIoc_of_le hab'] at hs; rw [Real.norm_eq_abs]
        exact hF_bound n s (Ioc_subset_Icc_self hs)
      · rw [uIoc_of_le hab'] at hs
        have hsIcc : s ∈ Icc a' b' := Ioc_subset_Icc_self hs
        have hnum : Tendsto (fun n : ℕ ↦ Ktilde s + 1 / ((n : ℝ) + 1)) atTop (𝓝 (Ktilde s)) := by
          simpa only [add_zero] using
            (tendsto_const_nhds (x := Ktilde s)).add tendsto_one_div_add_atTop_nhds_zero_nat
        exact tendsto_const_nhds.add
          (hnum.div (hy_tendsto s (hsub_Icc hsIcc)) (hδ.trans_le (hδ_star s hsIcc)).ne')
    exact ⟨⟨δ, hδ, hδ_star⟩, ⟨M, by positivity, hLip_star⟩,
      tendsto_nhds_unique hLHS (hRHS.congr fun n ↦ (hint_n n).symm)⟩
  have hystar_pos : ∀ s ∈ Ioo 0 T, 0 < ystar s := fun s hs ↦ by
    obtain ⟨⟨δ, hδ, hlb⟩, -, -⟩ := hystar_compact s s hs.1 le_rfl hs.2
    exact hδ.trans_le (hlb s ⟨le_rfl, le_rfl⟩)
  have hystar_deriv : ∀ s ∈ Ioo 0 T, HasDerivAt ystar (-c + Ktilde s / ystar s) s := by
    intro s hs
    let a' : ℝ := s / 2
    let b' : ℝ := (s + T) / 2
    have ha'0 : 0 < a' := half_pos hs.1
    have ha's : a' < s := half_lt_self hs.1
    have hsb' : s < b' := by dsimp [b']; linarith [hs.2]
    have hb'T : b' < T := by dsimp [b']; linarith [hs.2]
    obtain ⟨⟨δ, hδ, hlb⟩, ⟨M, hM_pos, hLip⟩, _⟩ :=
      hystar_compact a' b' ha'0 (ha's.le.trans hsb'.le) hb'T
    have hystar_cont : ContinuousOn ystar (Icc a' b') := by
      rw [Metric.continuousOn_iff]
      intro t₁ ht₁ ε hε
      refine ⟨ε / M, div_pos hε hM_pos, fun t₂ ht₂ hdist ↦ ?_⟩
      rw [Real.dist_eq] at hdist ⊢
      exact (hLip t₁ ht₁ t₂ ht₂).trans_lt ((lt_div_iff₀' hM_pos).mp hdist)
    let clamp' : ℝ → ℝ := fun r ↦ max a' (min b' r)
    have hclamp'_mem : ∀ r : ℝ, clamp' r ∈ Icc a' b' :=
      fun r ↦ ⟨le_max_left _ _, max_le (ha's.le.trans hsb'.le) (min_le_left _ _)⟩
    have hy_ext_cont : Continuous (fun r ↦ ystar (clamp' r)) :=
      hystar_cont.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
        hclamp'_mem
    let f_ext : ℝ → ℝ := fun r ↦ -c + Ktilde r / ystar (clamp' r)
    have hf_ext_cont : Continuous f_ext := continuous_const.add
      (hKt_cont.div hy_ext_cont fun r ↦ (hδ.trans_le (hlb (clamp' r) (hclamp'_mem r))).ne')
    have hprim : HasDerivAt (fun r ↦ ystar a' + ∫ t in a'..r, f_ext t) (f_ext s) s :=
      (hf_ext_cont.integral_hasStrictDerivAt a' s).hasDerivAt.const_add (ystar a')
    have hev : (fun r ↦ ystar a' + ∫ t in a'..r, f_ext t) =ᶠ[𝓝 s] ystar := by
      filter_upwards [Ioo_mem_nhds ha's hsb'] with r hr
      obtain ⟨-, -, hint_r⟩ := hystar_compact a' r ha'0 hr.1.le (hr.2.trans hb'T)
      have hcongr : ∫ t in a'..r, f_ext t = ∫ t in a'..r, (-c + Ktilde t / ystar t) := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [uIcc_of_le hr.1.le] at ht
        have hct : clamp' t = t := by
          dsimp [clamp']; rw [min_eq_right (ht.2.trans hr.2.le), max_eq_right ht.1]
        dsimp [f_ext]; rw [hct]
      rw [hcongr, ← hint_r]; ring
    have hcs : clamp' s = s := by dsimp [clamp']; rw [min_eq_right hsb'.le, max_eq_right ha's.le]
    simpa [f_ext, hcs] using hprim.congr_of_eventuallyEq hev.symm
  have hystar_cont0 : Tendsto ystar (𝓝[Ico 0 T] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    have hN0 : y N 0 < ε := by rw [hy0]; simpa using hN
    obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousWithinAt_iff.mp
      ((hy_deriv N 0 (left_mem_Icc.2 hT.le)).continuousWithinAt) (ε - y N 0) (sub_pos.mpr hN0)
    refine ⟨δ, hδ, fun s hs hdist ↦ ?_⟩
    have hs0T : s ∈ Icc 0 T := Ico_subset_Icc_self hs
    have hysN : y N s < ε := by
      have := hδ_ball hs0T hdist; rw [Real.dist_eq] at this; linarith [(abs_lt.mp this).2]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hystar_nn s hs0T)]
    exact (hystar_le s hs0T N).trans_lt hysN
  let g : ℝ → ℝ := fun s ↦ ystar s + c * s
  have hg_mono : MonotoneOn g (Ioo 0 T) := by
    intro s₁ hs₁ s₂ hs₂ h12
    rcases eq_or_lt_of_le h12 with rfl | h12'
    · exact le_rfl
    have hcont : ContinuousOn g (Icc s₁ s₂) := fun s hs ↦
      ((hystar_deriv s ⟨hs₁.1.trans_le hs.1, hs.2.trans_lt hs₂.2⟩).fun_add
        (hasDerivAt_fun_const_mul_id c s)).continuousAt.continuousWithinAt
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g (fun s ↦ Ktilde s / ystar s) h12'
      hcont fun s hs ↦ by
        convert (hystar_deriv s ⟨hs₁.1.trans hs.1, hs.2.trans hs₂.2⟩).fun_add
          (hasDerivAt_fun_const_mul_id c s) using 1
        ring
    have hξIoo : ξ ∈ Ioo 0 T := ⟨hs₁.1.trans hξ.1, hξ.2.trans hs₂.2⟩
    exact sub_nonneg.mp (nonneg_of_div_nonneg_of_pos
      (hslope ▸ div_nonneg (hKt_pos ξ hξIoo).le (hystar_pos ξ hξIoo).le) (sub_pos.mpr h12'))
  obtain ⟨s_top, _, hs_top⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.2 hT.le⟩
    fun s hs ↦ (hy_deriv 0 s hs).continuousWithinAt
  have hg_bdd : BddAbove (g '' Ioo 0 T) := by
    refine ⟨y 0 s_top + |c| * T, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    have hy_le := (hystar_le s (Ioo_subset_Icc_self hs) 0).trans (hs_top (Ioo_subset_Icc_self hs))
    have hcs_le : c * s ≤ |c| * T := (le_abs_self (c * s)).trans
      (by rw [abs_mul, abs_of_pos hs.1]; exact mul_le_mul_of_nonneg_left hs.2.le (abs_nonneg c))
    dsimp [g]; linarith
  have hg_ne : (g '' Ioo 0 T).Nonempty := ⟨g (T / 2), T / 2, ⟨half_pos hT, half_lt_self hT⟩, rfl⟩
  let L : ℝ := sSup (g '' Ioo 0 T)
  have hg_tendsto : Tendsto g (𝓝[<] T) (𝓝 L) := by
    rw [tendsto_order]
    refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · obtain ⟨_, ⟨s₁, hs₁, rfl⟩, ha_lt⟩ := exists_lt_of_lt_csSup hg_ne ha
      filter_upwards [Ioo_mem_nhdsLT hs₁.2] with s hs
      exact ha_lt.trans_le (hg_mono hs₁ ⟨hs₁.1.trans hs.1, hs.2⟩ hs.1.le)
    · filter_upwards [Ioo_mem_nhdsLT hT] with s hs
      exact (le_csSup hg_bdd ⟨s, hs, rfl⟩).trans_lt hb
  have hystar_tendsto_T : Tendsto ystar (𝓝[<] T) (𝓝 (L - c * T)) :=
    (hg_tendsto.sub (tendsto_const_nhds.mul (tendsto_id.mono_left nhdsWithin_le_nhds))).congr
      fun s ↦ by dsimp [g]; ring
  let y₀ : ℝ → ℝ := fun s ↦ if s = T then L - c * T else ystar s
  have hy₀_zero : y₀ 0 = 0 := by
    dsimp [y₀]; split_ifs with h
    · exact absurd h.symm hT.ne'
    · exact hystar_zero
  have hy₀_pos : ∀ s ∈ Ioo 0 T, 0 < y₀ s := fun s hs ↦ by
    dsimp [y₀]; split_ifs with h
    · exact absurd h hs.2.ne
    · exact hystar_pos s hs
  have hy₀_deriv : ∀ s ∈ Ioo 0 T, HasDerivAt y₀ (-c + Ktilde s / y₀ s) s := by
    intro s hs
    have hev : y₀ =ᶠ[𝓝 s] ystar := by
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
      dsimp [y₀]; split_ifs with h
      · exact absurd h hr.2.ne
      · rfl
    have hys : y₀ s = ystar s := by
      dsimp [y₀]; split_ifs with h
      · exact absurd h hs.2.ne
      · rfl
    rw [hys]
    exact (hystar_deriv s hs).congr_of_eventuallyEq hev
  have hy₀_cont : ContinuousOn y₀ (Icc 0 T) := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with hs0_eq | hs0
    · rw [← hs0_eq]
      have hev : ∀ᶠ r in 𝓝[Icc 0 T] 0, r ∈ Ico 0 T := by
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hT), eventually_mem_nhdsWithin] with
          r hr1 hr2
        exact ⟨hr2.1, hr1⟩
      have h_le : 𝓝[Icc 0 T] (0 : ℝ) ≤ 𝓝[Ico 0 T] 0 :=
        le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hev)
      have hten : Tendsto y₀ (𝓝[Icc 0 T] 0) (𝓝 0) :=
        (hystar_cont0.mono_left h_le).congr' (hev.mono fun r hr ↦ by
          dsimp [y₀]; split_ifs with h
          · exact absurd h hr.2.ne
          · rfl)
      have h00 : y₀ 0 = 0 := hy₀_zero
      rwa [ContinuousWithinAt, h00]
    · rcases eq_or_lt_of_le hs.2 with hsT_eq | hsT
      · rw [hsT_eq, ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
        intro ε hε
        have hyT : y₀ T = L - c * T := by
          dsimp [y₀]
          split_ifs with h
          · rfl
          · exact absurd rfl h
        rw [hyT]
        obtain ⟨δ, hδ, hδ_ball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hystar_tendsto_T ε hε
        refine ⟨δ, hδ, fun r hr hdist ↦ ?_⟩
        rcases eq_or_lt_of_le hr.2 with rfl | hrT
        · simpa [hyT] using hε
        · dsimp [y₀]; split_ifs with h
          · exact absurd h hrT.ne
          · exact hδ_ball hrT hdist
      · exact (hy₀_deriv s ⟨hs0, hsT⟩).continuousAt.continuousWithinAt
  let z : ℝ → ℝ := fun u ↦ -y₀ (1 - u)
  refine ⟨z, ?_, ?_, ?_, ?_⟩
  · have h1u_cont : ContinuousOn (fun u : ℝ ↦ 1 - u) (Icc b 1) := by fun_prop
    exact (hy₀_cont.comp h1u_cont fun u hu ↦ ⟨by linarith [hu.2], by linarith [hu.1]⟩).neg
  · simp [z, hy₀_zero]
  · intro u hu; exact neg_lt_zero.mpr (hy₀_pos (1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩)
  · intro u hu
    have h1u : 1 - u ∈ Ioo 0 T := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have h1u_sub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) u := by
      simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id u)
    have hcomp := ((hy₀_deriv (1 - u) h1u).comp u h1u_sub).fun_neg
    have hKt_eq : Ktilde (1 - u) = K u := by
      dsimp [Ktilde]; rw [hclamp_eq (1 - u) (Ioo_subset_Icc_self h1u)]; ring_nf
    convert hcomp using 1
    · rfl
    · dsimp [z]; rw [hKt_eq, div_neg]; ring

/-- The canonical unique solution to the singular first-order flux boundary-value problem on
$[b, 1]$, normalized to $0$ outside $[b, 1]$ (and $0$ when the hypotheses fail). -/
noncomputable def singularFluxSol (b : ℝ) (K : ℝ → ℝ) (c u : ℝ) : ℝ := by
  classical
  exact if h : b < 1 ∧ ContinuousOn K (Icc b 1) ∧ ∀ v ∈ Ioo b 1, 0 < K v then
    if u ∈ Icc b 1 then (exists_isSingularFluxBVPSol h.1 h.2.1 h.2.2 c).choose u else 0
  else 0

/-- Definitional vanishing of `singularFluxSol` outside $[b, 1]$. -/
theorem singularFluxSol_eq_zero_of_not_mem (b : ℝ) (K : ℝ → ℝ) (c : ℝ) {u : ℝ}
    (hu : u ∉ Icc b 1) : singularFluxSol b K c u = 0 := by
  classical
  dsimp [singularFluxSol]
  split_ifs <;> rfl

/-- `singularFluxSol` solves the singular first-order flux boundary-value problem. -/
theorem singularFluxSol_spec {b : ℝ} {K : ℝ → ℝ} (hb : b < 1)
    (hK_cont : ContinuousOn K (Icc b 1)) (hK_pos : ∀ u ∈ Ioo b 1, 0 < K u) (c : ℝ) :
    IsSingularFluxBVPSol b K c (singularFluxSol b K c) := by
  classical
  have hcond : b < 1 ∧ ContinuousOn K (Icc b 1) ∧ ∀ u ∈ Ioo b 1, 0 < K u :=
    ⟨hb, hK_cont, hK_pos⟩
  have heq : EqOn (exists_isSingularFluxBVPSol hb hK_cont hK_pos c).choose
      (singularFluxSol b K c) (Icc b 1) := fun u hu ↦ by
    dsimp [singularFluxSol]
    split_ifs
    rfl
  exact (exists_isSingularFluxBVPSol hb hK_cont hK_pos c).choose_spec.congr hb.le heq

/-- Any solution of the singular flux BVP agrees with `singularFluxSol` on $[b, 1]$. -/
theorem eqOn_singularFluxSol {b : ℝ} {K : ℝ → ℝ} {c : ℝ} {z : ℝ → ℝ} (hb : b < 1)
    (hK_cont : ContinuousOn K (Icc b 1)) (hK_pos : ∀ u ∈ Ioo b 1, 0 < K u)
    (hz : IsSingularFluxBVPSol b K c z) : EqOn z (singularFluxSol b K c) (Icc b 1) :=
  hz.unique (fun u hu ↦ (hK_pos u hu).le) (singularFluxSol_spec hb hK_cont hK_pos c)

/-- Nonpositivity of `singularFluxSol` on $[b, 1]$. -/
theorem singularFluxSol_nonpos {b : ℝ} {K : ℝ → ℝ} (hb : b < 1)
    (hK_cont : ContinuousOn K (Icc b 1)) (hK_pos : ∀ u ∈ Ioo b 1, 0 < K u) (c : ℝ) :
    ∀ u ∈ Icc b 1, singularFluxSol b K c u ≤ 0 :=
  (singularFluxSol_spec hb hK_cont hK_pos c).nonpos

/-- Terminal value `singularFluxSol b K c 1 = 0`. -/
theorem singularFluxSol_one (b : ℝ) (K : ℝ → ℝ) (c : ℝ) :
    singularFluxSol b K c 1 = 0 := by
  classical
  dsimp [singularFluxSol]
  split_ifs with h
  · exact (exists_isSingularFluxBVPSol h.1 h.2.1 h.2.2 c).choose_spec.at_one
  · rfl
  · rfl

/-- Monotonicity of `singularFluxSol` with respect to the speed parameter on $[b, 1]$. -/
theorem singularFluxSol_le_of_le {b : ℝ} {K : ℝ → ℝ} (hb : b < 1)
    (hK_cont : ContinuousOn K (Icc b 1)) (hK_pos : ∀ u ∈ Ioo b 1, 0 < K u)
    {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) :
    ∀ u ∈ Icc b 1, singularFluxSol b K c₁ u ≤ singularFluxSol b K c₂ u :=
  (singularFluxSol_spec hb hK_cont hK_pos c₁).le_of_le (fun u hu ↦ (hK_pos u hu).le)
    (singularFluxSol_spec hb hK_cont hK_pos c₂) hc

/-- Strict monotonicity of `singularFluxSol` with respect to the speed parameter on $(b, 1)$. -/
theorem singularFluxSol_lt_of_lt {b : ℝ} {K : ℝ → ℝ} (hb : b < 1)
    (hK_cont : ContinuousOn K (Icc b 1)) (hK_pos : ∀ u ∈ Ioo b 1, 0 < K u)
    {c₁ c₂ : ℝ} (hc : c₁ < c₂) :
    ∀ u ∈ Ioo b 1, singularFluxSol b K c₁ u < singularFluxSol b K c₂ u :=
  (singularFluxSol_spec hb hK_cont hK_pos c₁).lt_of_lt (fun u hu ↦ (hK_pos u hu).le)
    (singularFluxSol_spec hb hK_cont hK_pos c₂) hc

/-- Monotonicity of `c ↦ singularFluxSol b K c u` for each $u \in [b, 1]$. -/
theorem singularFluxSol_mono_at {b : ℝ} {K : ℝ → ℝ} (hb : b < 1)
    (hK_cont : ContinuousOn K (Icc b 1)) (hK_pos : ∀ u ∈ Ioo b 1, 0 < K u)
    {u : ℝ} (hu : u ∈ Icc b 1) : Monotone (fun c ↦ singularFluxSol b K c u) :=
  fun _ _ hc ↦ singularFluxSol_le_of_le hb hK_cont hK_pos hc u hu

/-- Strict monotonicity of `c ↦ singularFluxSol b K c u` for each $u \in (b, 1)$. -/
theorem singularFluxSol_strictMono_at {b : ℝ} {K : ℝ → ℝ} (hb : b < 1)
    (hK_cont : ContinuousOn K (Icc b 1)) (hK_pos : ∀ u ∈ Ioo b 1, 0 < K u)
    {u : ℝ} (hu : u ∈ Ioo b 1) : StrictMono (fun c ↦ singularFluxSol b K c u) :=
  fun _ _ hc ↦ singularFluxSol_lt_of_lt hb hK_cont hK_pos hc u hu

/-- Global $(1 - u)$-Lipschitz dependence of `singularFluxSol` on the speed parameter $c$. -/
theorem abs_singularFluxSol_sub_le {b : ℝ} {K : ℝ → ℝ} (hb : b < 1)
    (hK_cont : ContinuousOn K (Icc b 1)) (hK_pos : ∀ u ∈ Ioo b 1, 0 < K u)
    (c₁ c₂ : ℝ) {u : ℝ} (hu : u ∈ Icc b 1) :
    |singularFluxSol b K c₁ u - singularFluxSol b K c₂ u| ≤ (1 - u) * |c₁ - c₂| :=
  (singularFluxSol_spec hb hK_cont hK_pos c₁).abs_sub_le (fun v hv ↦ (hK_pos v hv).le)
    (singularFluxSol_spec hb hK_cont hK_pos c₂) hu

/-- Uniform $(1 - b)$-Lipschitz dependence of `singularFluxSol` on $c$ across $[b, 1]$. -/
theorem abs_singularFluxSol_sub_le_left {b : ℝ} {K : ℝ → ℝ} (hb : b < 1)
    (hK_cont : ContinuousOn K (Icc b 1)) (hK_pos : ∀ u ∈ Ioo b 1, 0 < K u)
    (c₁ c₂ : ℝ) {u : ℝ} (hu : u ∈ Icc b 1) :
    |singularFluxSol b K c₁ u - singularFluxSol b K c₂ u| ≤ (1 - b) * |c₁ - c₂| :=
  (singularFluxSol_spec hb hK_cont hK_pos c₁).abs_sub_le_left (fun v hv ↦ (hK_pos v hv).le)
    (singularFluxSol_spec hb hK_cont hK_pos c₂) hu

/-- Continuity of `c ↦ singularFluxSol b K c u` for each $u \in [b, 1]$. -/
theorem continuous_singularFluxSol_speed {b : ℝ} {K : ℝ → ℝ} (hb : b < 1)
    (hK_cont : ContinuousOn K (Icc b 1)) (hK_pos : ∀ u ∈ Ioo b 1, 0 < K u)
    {u : ℝ} (hu : u ∈ Icc b 1) : Continuous (fun c ↦ singularFluxSol b K c u) := by
  refine (LipschitzWith.of_dist_le_mul (K := ⟨1 - u, sub_nonneg.mpr hu.2⟩)
    fun c₁ c₂ ↦ ?_).continuous
  rw [Real.dist_eq, Real.dist_eq]
  exact abs_singularFluxSol_sub_le hb hK_cont hK_pos c₁ c₂ hu

/-! ### 4. Left-Endpoint Sign, Slope Bounds, and Critical Speed -/

namespace IsSingularFluxBVPSol

/-- When $c \le 0$, every solution satisfies $z(b) < 0$. -/
theorem left_lt_zero_of_nonpos {b : ℝ} {K : ℝ → ℝ} {c : ℝ} {z : ℝ → ℝ}
    (hb : b < 1) (hK : ∀ u ∈ Ioo b 1, 0 < K u) (hz : IsSingularFluxBVPSol b K c z)
    (hc : c ≤ 0) : z b < 0 := by
  let u₀ : ℝ := (b + 1) / 2
  have hu₀ : u₀ ∈ Ioo b 1 := ⟨by dsimp [u₀]; linarith, by dsimp [u₀]; linarith⟩
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope z (fun u ↦ -c - K u / z u) hu₀.1
    (hz.continuousOn.mono (Icc_subset_Icc le_rfl hu₀.2.le))
    fun u hu ↦ hz.hasDerivAt ⟨hu.1, hu.2.trans hu₀.2⟩
  have hξIoo : ξ ∈ Ioo b 1 := ⟨hξ.1, hξ.2.trans hu₀.2⟩
  have hd_pos : 0 ≤ -c - K ξ / z ξ := by
    have hq := div_pos (hK ξ hξIoo) (neg_pos.mpr (hz.neg_of_mem_Ioo hξIoo))
    have hid : -c - K ξ / z ξ = -c + K ξ / (-z ξ) := by rw [div_neg]; ring
    linarith
  have hmono := sub_nonneg.mp (nonneg_of_div_nonneg_of_pos (hslope ▸ hd_pos) (sub_pos.mpr hu₀.1))
  exact hmono.trans_lt (hz.neg_of_mem_Ioo hu₀)

/-- If a solution vanishes at the left endpoint $z(b) = 0$, then necessarily $c > 0$. -/
theorem speed_pos_of_left_eq_zero {b : ℝ} {K : ℝ → ℝ} {c : ℝ} {z : ℝ → ℝ}
    (hb : b < 1) (hK : ∀ u ∈ Ioo b 1, 0 < K u) (hz : IsSingularFluxBVPSol b K c z)
    (hzb : z b = 0) : 0 < c := by
  by_contra! hc
  linarith [hz.left_lt_zero_of_nonpos hb hK hc]

/-- Lower slope bound: if $z(b) = 0$, then $-c(u - b) \le z(u)$ for all $u \in [b, 1]$. -/
theorem neg_speed_mul_sub_le {b : ℝ} {K : ℝ → ℝ} {c : ℝ} {z : ℝ → ℝ}
    (hK : ∀ u ∈ Ioo b 1, 0 ≤ K u) (hz : IsSingularFluxBVPSol b K c z)
    (hzb : z b = 0) {u : ℝ} (hu : u ∈ Icc b 1) : -c * (u - b) ≤ z u := by
  rcases eq_or_lt_of_le hu.1 with hbu | hbu
  · rw [← hbu, hzb, sub_self, mul_zero]
  have hint := hz.sub_eq_integral_flux hK ⟨le_rfl, hbu.le.trans hu.2⟩ hu
  have hnonneg : 0 ≤ ∫ s in b..u, K s / (-z s) := by
    rw [intervalIntegral.integral_of_le hbu.le, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_nonneg measurableSet_Ioo fun s hs ↦ ?_
    have hsIoo : s ∈ Ioo b 1 := ⟨hs.1, hs.2.trans_le hu.2⟩
    exact div_nonneg (hK s hsIoo) (neg_pos.mpr (hz.neg_of_mem_Ioo hsIoo)).le
  linarith

end IsSingularFluxBVPSol

/-- Asymptotic growth: for any $u \in [b, 1]$ and $\Delta > 0$,
$z_c(u) + c\Delta \to +\infty$ as $c \to +\infty$. -/
theorem tendsto_singularFluxSol_add_mul_atTop {b u Δ : ℝ} {K : ℝ → ℝ} (hb : b < 1)
    (hK_cont : ContinuousOn K (Icc b 1)) (hK_pos : ∀ v ∈ Ioo b 1, 0 < K v)
    (hu : u ∈ Icc b 1) (hΔ : 0 < Δ) :
    Tendsto (fun c ↦ singularFluxSol b K c u + c * Δ) atTop atTop := by
  rw [tendsto_atTop]
  intro B
  rw [eventually_atTop]
  refine ⟨max 0 ((B - singularFluxSol b K 0 u) / Δ), fun c hc ↦ ?_⟩
  have hc0 : 0 ≤ c := (le_max_left _ _).trans hc
  have hcb : (B - singularFluxSol b K 0 u) / Δ ≤ c := (le_max_right _ _).trans hc
  have hmono := singularFluxSol_le_of_le hb hK_cont hK_pos hc0 u hu
  linarith [(div_le_iff₀ hΔ).mp hcb]

/-- Integral-supremum functional controlling the upper bound on the critical speed:
$$\sup_{\varphi \in (b, 1]} \frac{1}{\varphi - b} \int_b^\varphi \frac{K(\sigma)}{\sigma - b}\,
d\sigma.$$ -/
noncomputable def fluxBoundSup (b : ℝ) (K : ℝ → ℝ) : ℝ :=
  sSup ((fun φ ↦ (φ - b)⁻¹ * ∫ σ in b..φ, K σ / (σ - b)) '' Ioc b 1)

/-- Definitional unfolding of `fluxBoundSup`. -/
theorem fluxBoundSup_def (b : ℝ) (K : ℝ → ℝ) :
    fluxBoundSup b K =
      sSup ((fun φ ↦ (φ - b)⁻¹ * ∫ σ in b..φ, K σ / (σ - b)) '' Ioc b 1) :=
  rfl

/-- Under linear growth near $b$, the weighted kernel $K(\sigma)/(\sigma - b)$ is interval
integrable on $b..\varphi$ for every $\varphi \in (b, 1]$. -/
theorem intervalIntegrable_div_sub {b : ℝ} {K : ℝ → ℝ} (hb : b < 1)
    (hK_cont : ContinuousOn K (Icc b 1)) (hK_pos : ∀ u ∈ Ioo b 1, 0 < K u)
    (hK_lip : ∃ L ≥ 0, ∀ u ∈ Ioc b 1, K u ≤ L * (u - b)) {φ : ℝ} (hφ : φ ∈ Ioc b 1) :
    IntervalIntegrable (fun σ ↦ K σ / (σ - b)) volume b φ := by
  obtain ⟨L, _, hL⟩ := hK_lip
  have hK_nn := continuousOn_Icc_nonneg_of_pos_Ioo hb hK_cont hK_pos
  have hcont : ContinuousOn (fun σ ↦ K σ / (σ - b)) (Ioc b φ) :=
    (hK_cont.mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl hφ.2))).div
      (continuousOn_id.sub continuousOn_const) fun σ hσ ↦ (sub_pos.mpr hσ.1).ne'
  refine (intervalIntegrable_const (c := L)).mono_fun' ?_ ?_
  · rw [uIoc_of_le hφ.1.le]; exact hcont.aestronglyMeasurable measurableSet_Ioc
  · refine (ae_restrict_mem measurableSet_uIoc).mono fun σ hσ ↦ ?_
    rw [uIoc_of_le hφ.1.le] at hσ
    have hσ_Ioc : σ ∈ Ioc b 1 := ⟨hσ.1, hσ.2.trans hφ.2⟩
    have hσ_pos : 0 < σ - b := sub_pos.mpr hσ.1
    change ‖K σ / (σ - b)‖ ≤ L
    rw [Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (hK_nn σ (Ioc_subset_Icc_self hσ_Ioc)) hσ_pos.le)]
    exact (div_le_iff₀ hσ_pos).mpr (hL σ hσ_Ioc)

/-- Boundedness above of the weighted integral image defining `fluxBoundSup`. -/
theorem bddAbove_fluxBoundSet {b : ℝ} {K : ℝ → ℝ} (hb : b < 1)
    (hK_cont : ContinuousOn K (Icc b 1)) (hK_pos : ∀ u ∈ Ioo b 1, 0 < K u)
    (hK_lip : ∃ L ≥ 0, ∀ u ∈ Ioc b 1, K u ≤ L * (u - b)) :
    BddAbove ((fun φ ↦ (φ - b)⁻¹ * ∫ σ in b..φ, K σ / (σ - b)) '' Ioc b 1) := by
  obtain ⟨L, hL0, hL⟩ := hK_lip
  refine ⟨L, ?_⟩
  rintro _ ⟨φ, hφ, rfl⟩
  have hint := intervalIntegrable_div_sub hb hK_cont hK_pos ⟨L, hL0, hL⟩ hφ
  have hle : ∫ σ in b..φ, K σ / (σ - b) ≤ ∫ _ in b..φ, L := by
    refine intervalIntegral.integral_mono_on hφ.1.le hint intervalIntegrable_const fun σ hσ ↦ ?_
    rcases eq_or_lt_of_le hσ.1 with rfl | hbσ
    · simpa [sub_self] using hL0
    · exact (div_le_iff₀ (sub_pos.mpr hbσ)).mpr (hL σ ⟨hbσ, hσ.2.trans hφ.2⟩)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle
  rw [inv_mul_le_iff₀ (sub_pos.mpr hφ.1)]
  linarith

/-- Strict positivity of $\int_b^\varphi K(\sigma)/(\sigma - b)\,d\sigma$ on $(b, 1]$. -/
theorem integral_div_sub_pos {b : ℝ} {K : ℝ → ℝ} (hb : b < 1)
    (hK_cont : ContinuousOn K (Icc b 1)) (hK_pos : ∀ u ∈ Ioo b 1, 0 < K u)
    (hK_lip : ∃ L ≥ 0, ∀ u ∈ Ioc b 1, K u ≤ L * (u - b)) {φ : ℝ} (hφ : φ ∈ Ioc b 1) :
    0 < ∫ σ in b..φ, K σ / (σ - b) :=
  intervalIntegral.intervalIntegral_pos_of_pos_on
    (intervalIntegrable_div_sub hb hK_cont hK_pos hK_lip hφ)
    (fun σ hσ ↦ div_pos (hK_pos σ ⟨hσ.1, hσ.2.trans_le hφ.2⟩) (sub_pos.mpr hσ.1)) hφ.1

/-- Strict positivity of `fluxBoundSup`. -/
theorem fluxBoundSup_pos {b : ℝ} {K : ℝ → ℝ} (hb : b < 1)
    (hK_cont : ContinuousOn K (Icc b 1)) (hK_pos : ∀ u ∈ Ioo b 1, 0 < K u)
    (hK_lip : ∃ L ≥ 0, ∀ u ∈ Ioc b 1, K u ≤ L * (u - b)) :
    0 < fluxBoundSup b K := by
  have h1 : (1 : ℝ) ∈ Ioc b 1 := ⟨hb, le_rfl⟩
  have hpos1 := mul_pos (inv_pos.mpr (sub_pos.mpr hb))
    (integral_div_sub_pos hb hK_cont hK_pos hK_lip h1)
  exact hpos1.trans_le (le_csSup (bddAbove_fluxBoundSet hb hK_cont hK_pos hK_lip) ⟨1, h1, rfl⟩)

/-- Upper integral bound $\int_b^\varphi K(\sigma)/(\sigma - b)\,d\sigma \le
\mathrm{fluxBoundSup}\, b\, K \cdot (\varphi - b)$ for every $\varphi \in (b, 1]$. -/
theorem integral_div_sub_le_fluxBoundSup_mul {b : ℝ} {K : ℝ → ℝ} (hb : b < 1)
    (hK_cont : ContinuousOn K (Icc b 1)) (hK_pos : ∀ u ∈ Ioo b 1, 0 < K u)
    (hK_lip : ∃ L ≥ 0, ∀ u ∈ Ioc b 1, K u ≤ L * (u - b)) {φ : ℝ} (hφ : φ ∈ Ioc b 1) :
    ∫ σ in b..φ, K σ / (σ - b) ≤ fluxBoundSup b K * (φ - b) := by
  have hle := le_csSup (bddAbove_fluxBoundSet hb hK_cont hK_pos hK_lip) ⟨φ, hφ, rfl⟩
  exact ((inv_mul_le_iff₀ (sub_pos.mpr hφ.1)).mp hle).trans_eq (mul_comm _ _)

/-- Explicit barrier theorem: whenever $c \ge 2\sqrt{\mathrm{fluxBoundSup}\, b\, K}$, the
canonical solution satisfies $z_c(b) = 0$. -/
theorem singularFluxSol_at_left_eq_zero_of_two_mul_sqrt_le {b c : ℝ} {K : ℝ → ℝ} (hb : b < 1)
    (hK_cont : ContinuousOn K (Icc b 1)) (hK_pos : ∀ u ∈ Ioo b 1, 0 < K u)
    (hK_lip : ∃ L ≥ 0, ∀ u ∈ Ioc b 1, K u ≤ L * (u - b))
    (hc : 2 * Real.sqrt (fluxBoundSup b K) ≤ c) :
    singularFluxSol b K c b = 0 := by
  let M : ℝ := fluxBoundSup b K
  have hM : 0 < M := fluxBoundSup_pos hb hK_cont hK_pos hK_lip
  have hsqrt : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM
  let c₀ : ℝ := 2 * Real.sqrt M
  suffices hzero : singularFluxSol b K c₀ b = 0 by
    have hle := singularFluxSol_le_of_le hb hK_cont hK_pos hc b (left_mem_Icc.2 hb.le)
    have hnonpos := singularFluxSol_nonpos hb hK_cont hK_pos c b (left_mem_Icc.2 hb.le)
    linarith
  let I : ℝ → ℝ := fun φ ↦ ∫ σ in b..φ, K σ / (σ - b)
  let w : ℝ → ℝ := fun φ ↦ -c₀ * (φ - b) + (Real.sqrt M)⁻¹ * I φ
  let w' : ℝ → ℝ := fun φ ↦ -c₀ + (Real.sqrt M)⁻¹ * (K φ / (φ - b))
  have hint_b1 := intervalIntegrable_div_sub hb hK_cont hK_pos hK_lip ⟨hb, le_rfl⟩
  have hI_cont : ContinuousOn I (Icc b 1) := by
    have h := intervalIntegral.continuousOn_primitive_interval' hint_b1
      ((uIcc_of_le hb.le).symm ▸ left_mem_Icc.2 hb.le)
    rwa [uIcc_of_le hb.le] at h
  have hI_deriv : ∀ φ ∈ Ioo b 1, HasDerivAt I (K φ / (φ - b)) φ := by
    intro φ hφ
    let a' : ℝ := (b + φ) / 2
    have hba' : b < a' := by dsimp [a']; linarith [hφ.1]
    have ha'φ : a' < φ := by dsimp [a']; linarith [hφ.1]
    let clamp' : ℝ → ℝ := fun σ ↦ max a' (min 1 σ)
    have hclamp'_mem : ∀ σ : ℝ, clamp' σ ∈ Icc a' 1 :=
      fun σ ↦ ⟨le_max_left _ _, max_le (ha'φ.le.trans hφ.2.le) (min_le_left _ _)⟩
    have hclamp'_cont : Continuous clamp' :=
      continuous_const.max (continuous_const.min continuous_id)
    let f_ext : ℝ → ℝ := fun σ ↦ K (clamp' σ) / (clamp' σ - b)
    have hf_ext_cont : Continuous f_ext :=
      (hK_cont.comp_continuous hclamp'_cont fun σ ↦ ⟨hba'.le.trans (hclamp'_mem σ).1,
        (hclamp'_mem σ).2⟩).div (hclamp'_cont.sub continuous_const)
        fun σ ↦ by linarith [(hclamp'_mem σ).1]
    have hint_ba' := intervalIntegrable_div_sub hb hK_cont hK_pos hK_lip
      ⟨hba', ha'φ.le.trans hφ.2.le⟩
    have hprim := (hf_ext_cont.integral_hasStrictDerivAt a' φ).hasDerivAt.const_add (I a')
    have hev : (fun ψ ↦ I a' + ∫ σ in a'..ψ, f_ext σ) =ᶠ[𝓝 φ] I := by
      filter_upwards [Ioo_mem_nhds ha'φ hφ.2] with ψ hψ
      have hint_a'ψ := hint_ba'.symm.trans
        (intervalIntegrable_div_sub hb hK_cont hK_pos hK_lip ⟨hba'.trans hψ.1, hψ.2.le⟩)
      have hcongr : ∫ σ in a'..ψ, f_ext σ = ∫ σ in a'..ψ, K σ / (σ - b) := by
        refine intervalIntegral.integral_congr fun σ hσ ↦ ?_
        rw [uIcc_of_le hψ.1.le] at hσ
        dsimp [f_ext, clamp']; rw [min_eq_right (hσ.2.trans hψ.2.le), max_eq_right hσ.1]
      dsimp [I]; rw [hcongr, intervalIntegral.integral_add_adjacent_intervals hint_ba' hint_a'ψ]
    have hcφ : clamp' φ = φ := by dsimp [clamp']; rw [min_eq_right hφ.2.le, max_eq_right ha'φ.le]
    simpa [f_ext, hcφ] using hprim.congr_of_eventuallyEq hev.symm
  have hw_cont : ContinuousOn w (Icc b 1) :=
    (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).add
      (continuousOn_const.mul hI_cont)
  have hw_neg_bound : ∀ φ ∈ Ioc b 1, Real.sqrt M * (φ - b) ≤ -w φ := by
    intro φ hφ
    have hI_le := integral_div_sub_le_fluxBoundSup_mul hb hK_cont hK_pos hK_lip hφ
    have hsqrt_sq : (Real.sqrt M)⁻¹ * M = Real.sqrt M := by
      nth_rw 2 [← Real.mul_self_sqrt hM.le]
      field_simp [hsqrt.ne']
    have hmul : (Real.sqrt M)⁻¹ * I φ ≤ Real.sqrt M * (φ - b) := by
      calc (Real.sqrt M)⁻¹ * I φ ≤ (Real.sqrt M)⁻¹ * (M * (φ - b)) :=
            mul_le_mul_of_nonneg_left hI_le (inv_nonneg.mpr hsqrt.le)
        _ = Real.sqrt M * (φ - b) := by rw [← mul_assoc, hsqrt_sq]
    dsimp [w, c₀]; linarith
  have hw_neg : ∀ φ ∈ Ioo b 1, w φ < 0 := fun φ hφ ↦ by
    have := hw_neg_bound φ (Ioo_subset_Ioc_self hφ)
    linarith [mul_pos hsqrt (sub_pos.mpr hφ.1)]
  have hw_one : w 1 ≤ 0 := by
    have := hw_neg_bound 1 ⟨hb, le_rfl⟩
    linarith [mul_pos hsqrt (sub_pos.mpr hb)]
  have hw_deriv : ∀ φ ∈ Ioo b 1, HasDerivAt w (w' φ) φ := fun φ hφ ↦ by
    have hd1 : HasDerivAt (fun x ↦ -c₀ * (x - b)) (-c₀) φ := by
      simpa using hasDerivAt_fun_const_mul (-c₀) ((hasDerivAt_id φ).sub_const b)
    exact hd1.fun_add (hasDerivAt_fun_const_mul (Real.sqrt M)⁻¹ (hI_deriv φ hφ))
  have hw_ineq : ∀ φ ∈ Ioo b 1, -c₀ - K φ / w φ ≤ w' φ := fun φ hφ ↦ by
    have hdiv := div_le_div_of_nonneg_left (hK_pos φ hφ).le
      (mul_pos hsqrt (sub_pos.mpr hφ.1)) (hw_neg_bound φ (Ioo_subset_Ioc_self hφ))
    have hdiv_eq : K φ / (Real.sqrt M * (φ - b)) = (Real.sqrt M)⁻¹ * (K φ / (φ - b)) := by
      field_simp [hsqrt.ne', (sub_pos.mpr hφ.1).ne']
    have hrew : -c₀ - K φ / w φ = -c₀ + K φ / (-w φ) := by rw [div_neg]; ring
    dsimp [w']; linarith
  have hbar := le_isSingularFluxBVPSol_of_barrier hb (fun u hu ↦ (hK_pos u hu).le)
    (singularFluxSol_spec hb hK_cont hK_pos c₀) hw_cont hw_one hw_neg hw_deriv hw_ineq b
    (left_mem_Icc.2 hb.le)
  have hwb : w b = 0 := by simp [w, I]
  have hnonpos := singularFluxSol_nonpos hb hK_cont hK_pos c₀ b (left_mem_Icc.2 hb.le)
  linarith

/-- The critical speed $c^*(b, K) := \inf\{c \in \mathbb{R} \mid z_c(b) = 0\}$ separating
strictly negative left-endpoint values from zero left-endpoint values. -/
noncomputable def criticalFluxSpeed (b : ℝ) (K : ℝ → ℝ) : ℝ :=
  sInf {c : ℝ | singularFluxSol b K c b = 0}

/-- Definitional unfolding of `criticalFluxSpeed`. -/
theorem criticalFluxSpeed_def (b : ℝ) (K : ℝ → ℝ) :
    criticalFluxSpeed b K = sInf {c : ℝ | singularFluxSol b K c b = 0} := rfl

/-- At the critical speed $c^*(b, K)$, the canonical solution vanishes at $b$. -/
theorem singularFluxSol_at_left_criticalFluxSpeed {b : ℝ} {K : ℝ → ℝ} (hb : b < 1)
    (hK_cont : ContinuousOn K (Icc b 1)) (hK_pos : ∀ u ∈ Ioo b 1, 0 < K u)
    (hK_lip : ∃ L ≥ 0, ∀ u ∈ Ioc b 1, K u ≤ L * (u - b)) :
    singularFluxSol b K (criticalFluxSpeed b K) b = 0 := by
  let S : Set ℝ := {c : ℝ | singularFluxSol b K c b = 0}
  have hS_ne : S.Nonempty := ⟨2 * Real.sqrt (fluxBoundSup b K),
    singularFluxSol_at_left_eq_zero_of_two_mul_sqrt_le hb hK_cont hK_pos hK_lip le_rfl⟩
  have hS_bdd : BddBelow S := ⟨0, fun c hc ↦
    ((singularFluxSol_spec hb hK_cont hK_pos c).speed_pos_of_left_eq_zero hb hK_pos hc).le⟩
  have hS_closed : IsClosed S := isClosed_singleton.preimage
    (continuous_singularFluxSol_speed hb hK_cont hK_pos (left_mem_Icc.2 hb.le))
  exact hS_closed.csInf_mem hS_ne hS_bdd

/-- The critical speed is strictly positive. -/
theorem criticalFluxSpeed_pos {b : ℝ} {K : ℝ → ℝ} (hb : b < 1)
    (hK_cont : ContinuousOn K (Icc b 1)) (hK_pos : ∀ u ∈ Ioo b 1, 0 < K u)
    (hK_lip : ∃ L ≥ 0, ∀ u ∈ Ioc b 1, K u ≤ L * (u - b)) :
    0 < criticalFluxSpeed b K :=
  (singularFluxSol_spec hb hK_cont hK_pos (criticalFluxSpeed b K)).speed_pos_of_left_eq_zero
    hb hK_pos (singularFluxSol_at_left_criticalFluxSpeed hb hK_cont hK_pos hK_lip)

/-- Upper square-root estimate for the critical speed. -/
theorem criticalFluxSpeed_le_two_mul_sqrt {b : ℝ} {K : ℝ → ℝ} (hb : b < 1)
    (hK_cont : ContinuousOn K (Icc b 1)) (hK_pos : ∀ u ∈ Ioo b 1, 0 < K u)
    (hK_lip : ∃ L ≥ 0, ∀ u ∈ Ioc b 1, K u ≤ L * (u - b)) :
    criticalFluxSpeed b K ≤ 2 * Real.sqrt (fluxBoundSup b K) :=
  csInf_le ⟨0, fun c hc ↦
    ((singularFluxSol_spec hb hK_cont hK_pos c).speed_pos_of_left_eq_zero hb hK_pos hc).le⟩
    (singularFluxSol_at_left_eq_zero_of_two_mul_sqrt_le hb hK_cont hK_pos hK_lip le_rfl)

/-- Threshold characterization: $z_c(b) = 0$ if and only if $c \ge c^*(b, K)$. -/
theorem singularFluxSol_at_left_eq_zero_iff {b c : ℝ} {K : ℝ → ℝ} (hb : b < 1)
    (hK_cont : ContinuousOn K (Icc b 1)) (hK_pos : ∀ u ∈ Ioo b 1, 0 < K u)
    (hK_lip : ∃ L ≥ 0, ∀ u ∈ Ioc b 1, K u ≤ L * (u - b)) :
    singularFluxSol b K c b = 0 ↔ criticalFluxSpeed b K ≤ c := by
  constructor
  · intro hc
    exact csInf_le ⟨0, fun d (hd : singularFluxSol b K d b = 0) ↦
      ((singularFluxSol_spec hb hK_cont hK_pos d).speed_pos_of_left_eq_zero hb hK_pos hd).le⟩ hc
  · intro hc
    have h0 := singularFluxSol_at_left_criticalFluxSpeed hb hK_cont hK_pos hK_lip
    have hle := singularFluxSol_le_of_le hb hK_cont hK_pos hc b (left_mem_Icc.2 hb.le)
    have hnonpos := singularFluxSol_nonpos hb hK_cont hK_pos c b (left_mem_Icc.2 hb.le)
    linarith

/-- Threshold characterization: $z_c(b) < 0$ if and only if $c < c^*(b, K)$. -/
theorem singularFluxSol_at_left_lt_zero_iff {b c : ℝ} {K : ℝ → ℝ} (hb : b < 1)
    (hK_cont : ContinuousOn K (Icc b 1)) (hK_pos : ∀ u ∈ Ioo b 1, 0 < K u)
    (hK_lip : ∃ L ≥ 0, ∀ u ∈ Ioc b 1, K u ≤ L * (u - b)) :
    singularFluxSol b K c b < 0 ↔ c < criticalFluxSpeed b K := by
  have hnonpos := singularFluxSol_nonpos hb hK_cont hK_pos c b (left_mem_Icc.2 hb.le)
  rw [lt_iff_le_and_ne, and_iff_right hnonpos, ne_eq,
    singularFluxSol_at_left_eq_zero_iff hb hK_cont hK_pos hK_lip, not_le]

private theorem false_of_left_eq_zero_of_sq_div_four_lt {b c L' : ℝ} {K : ℝ → ℝ} (hb : b < 1)
    (hK_cont : ContinuousOn K (Icc b 1)) (hK_pos : ∀ u ∈ Ioo b 1, 0 < K u)
    (hc_pos : 0 < c) (hL' : c ^ 2 / 4 < L')
    (hK_lower : ∀ᶠ u in 𝓝[>] b, L' * (u - b) ≤ K u)
    (hzb : singularFluxSol b K c b = 0) : False := by
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.mp hK_lower
  let b₁ : ℝ := min (b + δ / 2) ((b + 1) / 2)
  have hb₁_gt : b < b₁ := lt_min (by linarith) (by linarith)
  have hb₁_lt : b₁ < 1 := (min_le_right _ _).trans_lt (by linarith)
  have hlower_on : ∀ u ∈ Ioc b b₁, L' * (u - b) ≤ K u := fun u hu ↦ by
    refine hδ_sub ⟨?_, hu.1⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hu.1)]
    linarith [hu.2.trans (min_le_left _ _)]
  let z := singularFluxSol b K c
  have hz := singularFluxSol_spec hb hK_cont hK_pos c
  let q : ℝ → ℝ := fun u ↦ -z u / (u - b)
  let ε : ℝ := L' - c ^ 2 / 4
  have hε : 0 < ε := sub_pos.mpr hL'
  let Φ : ℝ → ℝ := fun u ↦ q u ^ 2 / 2 + ε * Real.log (u - b)
  let t : ℝ := Real.exp (-(c ^ 2 / (2 * ε) + 1))
  have ht_pos : 0 < t := Real.exp_pos _
  have ht_lt1 : t < 1 := by
    rw [Real.exp_lt_one_iff]; have : 0 ≤ c ^ 2 / (2 * ε) := by positivity
    linarith
  let u : ℝ := b + (b₁ - b) * t
  have hu_mem : u ∈ Ioo b b₁ := by
    have hb₁b : 0 < b₁ - b := sub_pos.mpr hb₁_gt
    exact ⟨by dsimp [u]; nlinarith, by dsimp [u]; nlinarith⟩
  have hcont_Φ : ContinuousOn Φ (Icc u b₁) := by
    have hsub : Icc u b₁ ⊆ Icc b 1 := Icc_subset_Icc hu_mem.1.le hb₁_lt.le
    have hcont_q : ContinuousOn q (Icc u b₁) :=
      (hz.continuousOn.mono hsub).neg.div (continuousOn_id.sub continuousOn_const)
        fun x hx ↦ (sub_pos.mpr (hu_mem.1.trans_le hx.1)).ne'
    have hcont_log : ContinuousOn (fun x ↦ Real.log (x - b)) (Icc u b₁) := fun x hx ↦
      ((by fun_prop : ContinuousAt (fun r : ℝ ↦ r - b) x).log
        (sub_pos.mpr (hu_mem.1.trans_le hx.1)).ne').continuousWithinAt
    exact ((hcont_q.pow 2).div_const 2).add (continuousOn_const.mul hcont_log)
  let Φ' : ℝ → ℝ := fun x ↦
    2 * q x * ((c - K x / (x - b) / q x - q x) / (x - b)) / 2 + ε * ((x - b)⁻¹ * 1)
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope Φ Φ' hu_mem.2 hcont_Φ fun x hx ↦ by
    have hxIoc : x ∈ Ioc b b₁ := ⟨hu_mem.1.trans hx.1, hx.2.le⟩
    have hxIoo : x ∈ Ioo b 1 := ⟨hxIoc.1, hxIoc.2.trans_lt hb₁_lt⟩
    have hxb : 0 < x - b := sub_pos.mpr hxIoc.1
    have hd_q : HasDerivAt q (((-(-c - K x / z x)) * (x - b) - (-z x) * 1) / (x - b) ^ 2) x :=
      (hz.hasDerivAt hxIoo).fun_neg.fun_div ((hasDerivAt_id x).sub_const b) hxb.ne'
    have hq_eq : ((-(-c - K x / z x)) * (x - b) - (-z x) * 1) / (x - b) ^ 2 =
        (c - K x / (x - b) / q x - q x) / (x - b) := by
      have hzx : z x ≠ 0 := (hz.neg_of_mem_Ioo hxIoo).ne
      have hqx : q x ≠ 0 := div_ne_zero (neg_ne_zero.mpr hzx) hxb.ne'
      dsimp [q]; field_simp; ring
    rw [hq_eq] at hd_q
    have hd_log : HasDerivAt (fun r ↦ Real.log (r - b)) ((x - b)⁻¹ * 1) x := by
      simpa using ((hasDerivAt_id x).sub_const b).log hxb.ne'
    convert ((hd_q.fun_pow 2).div_const 2).fun_add (hasDerivAt_fun_const_mul ε hd_log) using 1
    norm_num; ring
  have hξ_nonpos : Φ' ξ ≤ 0 := by
    have hξIoc : ξ ∈ Ioc b b₁ := ⟨hu_mem.1.trans hξ.1, hξ.2.le⟩
    have hξIoo : ξ ∈ Ioo b 1 := ⟨hξIoc.1, hξIoc.2.trans_lt hb₁_lt⟩
    have hξb : 0 < ξ - b := sub_pos.mpr hξIoc.1
    have hqξ_pos : 0 < q ξ := div_pos (neg_pos.mpr (hz.neg_of_mem_Ioo hξIoo)) hξb
    have hKξ_ge : L' ≤ K ξ / (ξ - b) := (le_div_iff₀ hξb).mpr (hlower_on ξ hξIoc)
    have hsimp : Φ' ξ = (c * q ξ - q ξ ^ 2 - K ξ / (ξ - b) + ε) / (ξ - b) := by
      dsimp [Φ']; field_simp [hqξ_pos.ne', hξb.ne']; ring
    rw [hsimp]
    refine div_nonpos_of_nonpos_of_nonneg ?_ hξb.le
    have hsq : 0 ≤ (q ξ - c / 2) ^ 2 := sq_nonneg _
    dsimp [ε]; linarith
  have hΦ_ineq : Φ b₁ ≤ Φ u := by
    by_contra! hgt
    exact (div_pos (sub_pos.mpr hgt) (sub_pos.mpr hu_mem.2)).not_ge (hslope ▸ hξ_nonpos)
  have hqu_le : q u ≤ c := by
    have hslope_z := hz.neg_speed_mul_sub_le (fun v hv ↦ (hK_pos v hv).le) hzb
      ⟨hu_mem.1.le, hu_mem.2.le.trans hb₁_lt.le⟩
    rw [div_le_iff₀ (sub_pos.mpr hu_mem.1)]; linarith
  have hqu_pos : 0 < q u :=
    div_pos (neg_pos.mpr (hz.neg_of_mem_Ioo ⟨hu_mem.1, hu_mem.2.trans hb₁_lt⟩))
      (sub_pos.mpr hu_mem.1)
  have hqu_sq : q u ^ 2 / 2 ≤ c ^ 2 / 2 := by nlinarith [sq_nonneg c, sq_nonneg (q u)]
  have hlog_u : Real.log (u - b) = Real.log (b₁ - b) - c ^ 2 / (2 * ε) - 1 := by
    have hsub_u : u - b = (b₁ - b) * t := by dsimp [u]; ring
    rw [hsub_u, Real.log_mul (sub_pos.mpr hb₁_gt).ne' ht_pos.ne', Real.log_exp]; ring
  have hqb₁_nn : 0 ≤ q b₁ ^ 2 / 2 := by positivity
  dsimp [Φ] at hΦ_ineq
  rw [hlog_u] at hΦ_ineq
  have hmul_ε : ε * (Real.log (b₁ - b) - c ^ 2 / (2 * ε) - 1) =
      ε * Real.log (b₁ - b) - c ^ 2 / 2 - ε := by field_simp [hε.ne']
  linarith

/-- Lower square-root bound for the critical speed when $K$ has right derivative $L$ at $b$
with $K(b) = 0$. -/
theorem two_mul_sqrt_le_criticalFluxSpeed {b L : ℝ} {K : ℝ → ℝ} (hb : b < 1)
    (hK_cont : ContinuousOn K (Icc b 1)) (hK_pos : ∀ u ∈ Ioo b 1, 0 < K u)
    (hK_lip : ∃ L₀ ≥ 0, ∀ u ∈ Ioc b 1, K u ≤ L₀ * (u - b))
    (hKb : K b = 0) (hKd : HasDerivWithinAt K L (Ici b) b) :
    2 * Real.sqrt L ≤ criticalFluxSpeed b K := by
  have hc_pos : 0 < criticalFluxSpeed b K := criticalFluxSpeed_pos hb hK_cont hK_pos hK_lip
  by_contra! hlt
  have hL_pos : 0 < L := by
    by_contra! hL0
    rw [Real.sqrt_eq_zero_of_nonpos hL0, mul_zero] at hlt
    linarith
  have hsq : criticalFluxSpeed b K ^ 2 < 4 * L := by
    have h1 : criticalFluxSpeed b K ^ 2 < (2 * Real.sqrt L) ^ 2 :=
      pow_lt_pow_left₀ hlt hc_pos.le (by norm_num)
    rwa [mul_pow, Real.sq_sqrt hL_pos.le, show (2 : ℝ) ^ 2 = 4 by norm_num] at h1
  let L' : ℝ := (criticalFluxSpeed b K ^ 2 / 4 + L) / 2
  have hL'_gt : criticalFluxSpeed b K ^ 2 / 4 < L' := by dsimp [L']; linarith
  have hL'_lt : L' < L := by dsimp [L']; linarith
  have hslope : Tendsto (slope K b) (𝓝[>] b) (𝓝 L) :=
    (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl b)).1 hKd.Ioi_of_Ici
  have hK_lower : ∀ᶠ u in 𝓝[>] b, L' * (u - b) ≤ K u := by
    filter_upwards [hslope (Ioi_mem_nhds hL'_lt), eventually_mem_nhdsWithin] with u hu hbu
    change L' < slope K b u at hu
    rw [slope_def_field, hKb, sub_zero, lt_div_iff₀ (sub_pos.mpr hbu)] at hu
    exact hu.le
  exact false_of_left_eq_zero_of_sq_div_four_lt hb hK_cont hK_pos hc_pos hL'_gt hK_lower
    (singularFluxSol_at_left_criticalFluxSpeed hb hK_cont hK_pos hK_lip)

end

end Papers.arxiv_2604_19595
