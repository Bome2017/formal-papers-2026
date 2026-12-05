/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isabeau Birindelli, Giulio Galise, Hitoshi
   Ishii, "Balance between degenerate elliptic operators and coercive Hamiltonians",
   arXiv:2608.02198, https://arxiv.org/abs/2608.02198. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.EllipticPDE.C2DistanceFunction
public import PaperLib.Analysis.Viscosity.EllipticComparison
public import Papers.arxiv_2608_02198.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Order.LiminfLimsup

/-!
# Blow-Up Rate Function and Boundary Filter (`arXiv:2608.02198`)

This module defines the boundary-approach filter `boundaryFilter` ($d(x) \to 0^+$ inside $\Omega$)
and asymptotic blow-up weight `blowUpWeight`, and analyzes the algebraic blow-up profile function
$h_\gamma(t)$ (`blowUpRateFn`) and its unique rate constant $C_L$ (`blowUpRateConst`) for
$p \in (1, 2]$. These algebraic and filter foundations feed directly into
`Papers.arxiv_2608_02198.BlowUpBehavior` (Proposition 5.8).

## Main declarations

* `boundaryFilter`, `eventually_boundaryFilter_iff`, `boundaryFilter_neBot`,
  `tendsto_boundaryFilter_nhds_iff`, `tendsToInfinityOnBoundary_iff_tendsto_boundaryFilter`:
  the boundary-approach filter $d(x) \to 0^+$ inside $\Omega$.
* `blowUpWeight`, `blowUpWeight_of_lt_two`, `blowUpWeight_two`:
  the asymptotic weight $d^\gamma$ ($p < 2$) or $(-\log d)^{-1}$ ($p = 2$).
* `blowUpExp_pos_iff`, `blowUpExp_add_one`, `blowUpExp_add_two`, `blowUpExp_two`,
  `blowUpRateFn_of_lt_two`, `blowUpRateFn_two`, `blowUpRateMinArg_pos`,
  `blowUpRateFn_minArg_neg`, `blowUpRateFn_strictMonoOn`, `blowUpRateFn_continuous`,
  `blowUpRateFn_tendsto_atTop`, `blowUpRateConst_spec`, `blowUpRateMinArg_lt_blowUpRateConst`,
  `blowUpRateFn_blowUpRateConst`, `blowUpRateConst_pos`:
  monotonicity, coercivity, positivity, and unique inversion of $h_\gamma$ on $(t_{\min}, \infty)$.

## Source correspondence

Corresponds to `BirGalIsh2026v14.tex` (`arXiv:2608.02198`),
Section 5.2, lines 2769–2811 (algebraic rate function $h_\gamma$ and constant $C_L$ preparing
Proposition 5.8).

## Axioms

Standard Lean axioms only.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_02198

open EllipticPDE Filter Metric Set Topology
open scoped ContDiff Gradient InnerProductSpace

/-! ### Section 1: Boundary Approach Filter and Asymptotic Weight -/

section BoundaryFilter

variable {N : ℕ}

/-- The filter of points $x \in \Omega$ approaching $\partial\Omega$, i.e. $d(x) \to 0^+$ in
$\Omega$. -/
def boundaryFilter (Ω : Set (EuclideanSpace ℝ (Fin N))) :
    Filter (EuclideanSpace ℝ (Fin N)) :=
  Filter.comap (fun x ↦ Metric.infDist x (frontier Ω)) (𝓝[>] 0) ⊓ Filter.principal Ω

/-- Unfolding equality for `boundaryFilter`. -/
theorem boundaryFilter_def (Ω : Set (EuclideanSpace ℝ (Fin N))) :
    boundaryFilter Ω =
      Filter.comap (fun x ↦ Metric.infDist x (frontier Ω)) (𝓝[>] 0) ⊓ Filter.principal Ω := by
  rw [boundaryFilter]

/-- A property holds eventually along `boundaryFilter Ω` iff it holds on some uniform boundary
collar `Metric.infDist x (frontier Ω) < δ` inside `Ω`. -/
theorem eventually_boundaryFilter_iff {hN : 0 < N} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) {P : EuclideanSpace ℝ (Fin N) → Prop} :
    (∀ᶠ x in boundaryFilter Ω, P x) ↔
      ∃ δ > 0, ∀ x ∈ Ω, Metric.infDist x (frontier Ω) < δ → P x := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  rw [boundaryFilter_def, Filter.eventually_inf_principal, Filter.eventually_comap,
    eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  constructor
  · rintro ⟨δ, hδ, hP⟩
    refine ⟨δ, hδ, fun x hx hxd ↦ ?_⟩
    have hpos : 0 < Metric.infDist x (frontier Ω) :=
      infDist_frontier_pos_of_mem_isOpen_isBounded hopen hbdd hx
    have hdist : dist (Metric.infDist x (frontier Ω)) 0 < δ := by
      simpa [Real.dist_eq, abs_of_pos hpos] using hxd
    exact hP hdist hpos x rfl hx
  · rintro ⟨δ, hδ, hP⟩
    refine ⟨δ, hδ, fun {t} ht htpos x hxt hx ↦ hP x hx ?_⟩
    rw [hxt]
    simpa [Real.dist_eq, abs_of_pos htpos] using ht

/-- On a nonempty bounded open domain in $\mathbb{R}^N$ ($N \ge 1$), `boundaryFilter Ω` is
nontrivial (`NeBot`). -/
theorem boundaryFilter_neBot {hN : 0 < N} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (hne : Ω.Nonempty) :
    (boundaryFilter Ω).NeBot := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  rw [Filter.neBot_iff]
  intro hbot
  have hev : ∀ᶠ _x in boundaryFilter Ω, False := by rw [hbot]; exact Filter.eventually_bot
  obtain ⟨δ, hδ, hfalse⟩ := (eventually_boundaryFilter_iff (hN := hN) hopen hbdd).mp hev
  obtain ⟨x₀, hx₀⟩ := frontier_nonempty_of_isOpen_isBounded hopen hbdd hne
  have hx₀_cl : x₀ ∈ closure Ω := frontier_subset_closure hx₀
  obtain ⟨x, hxΩ, hxb⟩ := Metric.mem_closure_iff.mp hx₀_cl δ hδ
  refine hfalse x hxΩ ?_
  calc Metric.infDist x (frontier Ω) ≤ dist x x₀ := Metric.infDist_le_dist_of_mem hx₀
    _ = dist x₀ x := dist_comm _ _
    _ < δ := hxb

/-- `ε`-`δ` characterization of `Tendsto f (boundaryFilter Ω) (𝓝 L)`. -/
theorem tendsto_boundaryFilter_nhds_iff {hN : 0 < N} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {f : EuclideanSpace ℝ (Fin N) → ℝ} {L : ℝ} :
    Tendsto f (boundaryFilter Ω) (𝓝 L) ↔
      ∀ ε > 0, ∃ δ > 0, ∀ x ∈ Ω, Metric.infDist x (frontier Ω) < δ → |f x - L| < ε := by
  rw [Metric.tendsto_nhds]
  simp only [Real.dist_eq, eventually_boundaryFilter_iff (hN := hN) hopen hbdd]

/-- `TendsToInfinityOnBoundary Ω u` is equivalent to `Tendsto u (boundaryFilter Ω) atTop`. -/
theorem tendsToInfinityOnBoundary_iff_tendsto_boundaryFilter {hN : 0 < N}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} :
    TendsToInfinityOnBoundary Ω u ↔ Tendsto u (boundaryFilter Ω) atTop := by
  rw [tendsToInfinityOnBoundary_iff, Filter.tendsto_atTop]
  simp only [eventually_boundaryFilter_iff (hN := hN) hopen hbdd]

/-- The asymptotic blow-up weight $t^{\gamma(p)}$ for $p < 2$ and $(-\log t)^{-1}$ for $p = 2$. -/
def blowUpWeight (p t : ℝ) : ℝ :=
  if p < 2 then t ^ blowUpExp p else (-Real.log t)⁻¹

/-- Unfolding equality for `blowUpWeight`. -/
theorem blowUpWeight_def (p t : ℝ) :
    blowUpWeight p t = if p < 2 then t ^ blowUpExp p else (-Real.log t)⁻¹ := by
  rw [blowUpWeight]

/-- Evaluation of `blowUpWeight` for $p < 2$. -/
@[simp, grind =]
theorem blowUpWeight_of_lt_two {p : ℝ} (hp : p < 2) (t : ℝ) :
    blowUpWeight p t = t ^ blowUpExp p := by
  rw [blowUpWeight_def]
  simp [hp]

/-- Evaluation of `blowUpWeight` at $p = 2$. -/
@[simp, grind =]
theorem blowUpWeight_two (t : ℝ) : blowUpWeight 2 t = (-Real.log t)⁻¹ := by
  rw [blowUpWeight_def]
  simp

end BoundaryFilter

/-! ### Section 2: Analysis of the Blow-Up Rate Function $h_\gamma$ and Constant $C_L$ -/

section BlowUpRateFunction

/-- For $p > 1$, $\gamma(p) > 0$ if and only if $p < 2$. -/
theorem blowUpExp_pos_iff {p : ℝ} (hp1 : 1 < p) : 0 < blowUpExp p ↔ p < 2 := by
  rw [blowUpExp_def, div_pos_iff_of_pos_right (by linarith)]
  constructor <;> intro h <;> linarith

/-- For $p > 1$, $\gamma(p) + 1 = 1 / (p - 1)$. -/
theorem blowUpExp_add_one {p : ℝ} (hp1 : 1 < p) : blowUpExp p + 1 = 1 / (p - 1) := by
  rw [blowUpExp_def]
  have hp : p - 1 ≠ 0 := by linarith
  field_simp [hp]
  ring

/-- For $p > 1$, $\gamma(p) + 2 = p / (p - 1)$. -/
theorem blowUpExp_add_two {p : ℝ} (hp1 : 1 < p) : blowUpExp p + 2 = p / (p - 1) := by
  rw [blowUpExp_def]
  have hp : p - 1 ≠ 0 := by linarith
  field_simp [hp]
  ring

/-- At $p = 2$, $\gamma(2) = 0$. -/
@[simp]
theorem blowUpExp_two : blowUpExp 2 = 0 := by
  rw [blowUpExp_def]; norm_num

/-- Simplified formula for `blowUpRateFn` when $p \in (1, 2)$. -/
theorem blowUpRateFn_of_lt_two {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) (t : ℝ) :
    blowUpRateFn p t =
      -blowUpExp p * (blowUpExp p + 1) * t + (blowUpExp p * |t|) ^ p := by
  rw [blowUpRateFn_def]
  simp [(blowUpExp_pos_iff hp1).mpr hp2]

/-- Simplified formula for `blowUpRateFn` at $p = 2$. -/
@[simp]
theorem blowUpRateFn_two (t : ℝ) : blowUpRateFn 2 t = -t + t ^ 2 := by
  rw [blowUpRateFn_def, blowUpExp_two]
  simp

/-- The minimizer $t_{\min}(p)$ is strictly positive for all $p \in (1, 2]$. -/
theorem blowUpRateMinArg_pos {p : ℝ} (hp1 : 1 < p) (_hp2 : p ≤ 2) :
    0 < blowUpRateMinArg p := by
  rw [blowUpRateMinArg_def]
  dsimp only
  split_ifs with hγ
  · have hγ1 : 0 < blowUpExp p + 1 := by linarith
    have hp0 : 0 < p := by linarith
    positivity
  · norm_num

/-- The minimum value $h_\gamma(t_{\min}(p))$ is strictly negative for all $p \in (1, 2]$. -/
theorem blowUpRateFn_minArg_neg {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) :
    blowUpRateFn p (blowUpRateMinArg p) < 0 := by
  rcases eq_or_lt_of_le hp2 with rfl | hp2'
  · rw [blowUpRateFn_two, blowUpRateMinArg_def, blowUpExp_two]
    norm_num
  · have hγ : 0 < blowUpExp p := (blowUpExp_pos_iff hp1).mpr hp2'
    have hγ1 : 0 < blowUpExp p + 1 := by linarith
    have hp0 : 0 < p := by linarith
    have hp1' : 0 < p - 1 := by linarith
    have ht_pos : 0 < blowUpRateMinArg p := blowUpRateMinArg_pos hp1 hp2
    have ht_eq : blowUpRateMinArg p =
        (blowUpExp p)⁻¹ * ((blowUpExp p + 1) / p) ^ (1 / (p - 1)) := by
      rw [blowUpRateMinArg_def]; simp [hγ]
    have hγt : blowUpExp p * blowUpRateMinArg p = ((blowUpExp p + 1) / p) ^ (1 / (p - 1)) := by
      rw [ht_eq, ← mul_assoc, mul_inv_cancel₀ hγ.ne', one_mul]
    have hpow : (blowUpExp p * blowUpRateMinArg p) ^ p =
        (blowUpExp p * blowUpRateMinArg p) * ((blowUpExp p + 1) / p) := by
      have hsplit : p = 1 + (p - 1) := by ring
      conv_lhs => arg 2; rw [hsplit]
      rw [Real.rpow_add (by positivity : 0 < blowUpExp p * blowUpRateMinArg p), Real.rpow_one,
        hγt, ← Real.rpow_mul (by positivity : 0 ≤ (blowUpExp p + 1) / p),
        one_div_mul_cancel hp1'.ne', Real.rpow_one, ← hγt]
    rw [blowUpRateFn_of_lt_two hp1 hp2', abs_of_pos ht_pos, hpow]
    have hfactor :
        -blowUpExp p * (blowUpExp p + 1) * blowUpRateMinArg p +
          blowUpExp p * blowUpRateMinArg p * ((blowUpExp p + 1) / p) =
        -(blowUpExp p * (blowUpExp p + 1) * blowUpRateMinArg p * (p - 1) / p) := by
      field_simp [hp0.ne']
      ring
    rw [hfactor]
    have hpos : 0 < blowUpExp p * (blowUpExp p + 1) * blowUpRateMinArg p * (p - 1) / p := by
      positivity
    linarith

/-- For $p \in (1, 2]$, the profile function $h_\gamma$ is strictly increasing on
$[t_{\min}(p), \infty)$. -/
theorem blowUpRateFn_strictMonoOn {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) :
    StrictMonoOn (blowUpRateFn p) (Set.Ici (blowUpRateMinArg p)) := by
  rcases eq_or_lt_of_le hp2 with rfl | hp2'
  · intro a ha b hb hab
    have ha' : (1 / 2 : ℝ) ≤ a := by
      simpa [blowUpRateMinArg_def, blowUpExp_two] using ha
    rw [blowUpRateFn_two, blowUpRateFn_two]
    nlinarith
  · have hγ : 0 < blowUpExp p := (blowUpExp_pos_iff hp1).mpr hp2'
    have hγ1 : 0 < blowUpExp p + 1 := by linarith
    have hp0 : 0 < p := by linarith
    have hp1' : 0 < p - 1 := by linarith
    have ht_pos : 0 < blowUpRateMinArg p := blowUpRateMinArg_pos hp1 hp2
    have hcont : ContinuousOn (blowUpRateFn p) (Set.Ici (blowUpRateMinArg p)) := by
      have h1 : Continuous fun t : ℝ ↦
          -blowUpExp p * (blowUpExp p + 1) * t + (blowUpExp p * |t|) ^ p :=
        (continuous_const.mul continuous_id).add
          ((continuous_const.mul continuous_abs).rpow_const fun _ ↦ Or.inr hp0.le)
      exact h1.continuousOn.congr fun t _ ↦ blowUpRateFn_of_lt_two hp1 hp2' t
    refine strictMonoOn_of_deriv_pos (convex_Ici _) hcont fun x hx ↦ ?_
    rw [interior_Ici] at hx
    have hx_pos : 0 < x := lt_trans ht_pos hx
    have hγx_pos : 0 < blowUpExp p * x := mul_pos hγ hx_pos
    have hd : HasDerivAt (blowUpRateFn p)
        (-blowUpExp p * (blowUpExp p + 1) + p * (blowUpExp p * x) ^ (p - 1) * blowUpExp p) x := by
      have hev : blowUpRateFn p =ᶠ[𝓝 x]
          fun t ↦ -blowUpExp p * (blowUpExp p + 1) * t + (blowUpExp p * t) ^ p := by
        filter_upwards [Ioi_mem_nhds hx_pos] with t ht
        rw [blowUpRateFn_of_lt_two hp1 hp2', abs_of_pos ht]
      refine HasDerivAt.congr_of_eventuallyEq ?_ hev
      have hlin : HasDerivAt (fun t : ℝ ↦ -blowUpExp p * (blowUpExp p + 1) * t)
          (-blowUpExp p * (blowUpExp p + 1)) x := by
        simpa using (hasDerivAt_id x).const_mul (-blowUpExp p * (blowUpExp p + 1))
      have hpow : HasDerivAt (fun t : ℝ ↦ (blowUpExp p * t) ^ p)
          (p * (blowUpExp p * x) ^ (p - 1) * blowUpExp p) x := by
        have h1 : HasDerivAt (fun t : ℝ ↦ blowUpExp p * t) (blowUpExp p) x := by
          simpa using (hasDerivAt_id x).const_mul (blowUpExp p)
        have h2 := h1.rpow_const (p := p) (Or.inl hγx_pos.ne')
        simpa [mul_assoc, mul_comm, mul_left_comm] using h2
      exact hlin.add hpow
    rw [hd.deriv]
    have hgt : ((blowUpExp p + 1) / p) ^ (1 / (p - 1)) < blowUpExp p * x := by
      have ht_eq : blowUpRateMinArg p =
          (blowUpExp p)⁻¹ * ((blowUpExp p + 1) / p) ^ (1 / (p - 1)) := by
        rw [blowUpRateMinArg_def]; simp [hγ]
      have hmul := mul_lt_mul_of_pos_left hx hγ
      rw [ht_eq, ← mul_assoc, mul_inv_cancel₀ hγ.ne', one_mul] at hmul
      exact hmul
    have hpow_gt : (blowUpExp p + 1) / p < (blowUpExp p * x) ^ (p - 1) := by
      have h1 := Real.rpow_lt_rpow (by positivity) hgt hp1'
      rwa [← Real.rpow_mul (by positivity : 0 ≤ (blowUpExp p + 1) / p),
        one_div_mul_cancel hp1'.ne', Real.rpow_one] at h1
    have hmul_p : blowUpExp p + 1 < p * (blowUpExp p * x) ^ (p - 1) := by
      rwa [div_lt_iff₀' hp0] at hpow_gt
    nlinarith

/-- For $p \in (1, 2]$, the profile function $h_\gamma$ is continuous on $\mathbb{R}$. -/
theorem blowUpRateFn_continuous {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) :
    Continuous (blowUpRateFn p) := by
  rcases eq_or_lt_of_le hp2 with rfl | hp2'
  · have h : blowUpRateFn 2 = fun t : ℝ ↦ -t + t ^ 2 := funext blowUpRateFn_two
    rw [h]
    exact continuous_neg.add (continuous_pow 2)
  · have hp0 : 0 ≤ p := by linarith
    have h : blowUpRateFn p =
        fun t : ℝ ↦ -blowUpExp p * (blowUpExp p + 1) * t + (blowUpExp p * |t|) ^ p :=
      funext (blowUpRateFn_of_lt_two hp1 hp2')
    rw [h]
    exact (continuous_const.mul continuous_id).add
      ((continuous_const.mul continuous_abs).rpow_const fun _ ↦ Or.inr hp0)

/-- For $p \in (1, 2]$, $h_\gamma(t) \to +\infty$ as $t \to +\infty$. -/
theorem blowUpRateFn_tendsto_atTop {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) :
    Tendsto (blowUpRateFn p) atTop atTop := by
  rcases eq_or_lt_of_le hp2 with rfl | hp2'
  · have h : blowUpRateFn 2 = fun t : ℝ ↦ t * (t - 1) := by
      funext t; rw [blowUpRateFn_two]; ring
    rw [h]
    exact tendsto_id.atTop_mul_atTop₀ (tendsto_id.atTop_add tendsto_const_nhds)
  · have hγ : 0 < blowUpExp p := (blowUpExp_pos_iff hp1).mpr hp2'
    have hp1' : 0 < p - 1 := by linarith
    have hev : blowUpRateFn p =ᶠ[atTop]
        fun t : ℝ ↦ t * (blowUpExp p ^ p * t ^ (p - 1) - blowUpExp p * (blowUpExp p + 1)) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      rw [blowUpRateFn_of_lt_two hp1 hp2', abs_of_pos ht, Real.mul_rpow hγ.le ht.le]
      have htp : t ^ p = t * t ^ (p - 1) := by
        conv_lhs => rw [show p = 1 + (p - 1) by ring]
        rw [Real.rpow_add ht, Real.rpow_one]
      rw [htp]
      ring
    refine Filter.Tendsto.congr' hev.symm ?_
    refine tendsto_id.atTop_mul_atTop₀ ?_
    have hrpow : Tendsto (fun t : ℝ ↦ t ^ (p - 1)) atTop atTop := tendsto_rpow_atTop hp1'
    have hmul : Tendsto (fun t : ℝ ↦ blowUpExp p ^ p * t ^ (p - 1)) atTop atTop :=
      Tendsto.const_mul_atTop (Real.rpow_pos_of_pos hγ p) hrpow
    exact hmul.atTop_add tendsto_const_nhds

/-- Existence, characterization, positivity, and uniqueness of the blow-up rate constant
$C_L = \mathrm{blowUpRateConst}\,p\,L$ for $p \in (1, 2]$ and $L > h_\gamma(t_{\min}(p))$. -/
theorem blowUpRateConst_spec {p L : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hL : blowUpRateFn p (blowUpRateMinArg p) < L) :
    blowUpRateMinArg p < blowUpRateConst p L ∧
      blowUpRateFn p (blowUpRateConst p L) = L ∧
      0 < blowUpRateConst p L ∧
      ∀ t > blowUpRateMinArg p, blowUpRateFn p t = L → t = blowUpRateConst p L := by
  have hmono := blowUpRateFn_strictMonoOn hp1 hp2
  have hcont := blowUpRateFn_continuous hp1 hp2
  have htend := blowUpRateFn_tendsto_atTop hp1 hp2
  obtain ⟨M, hM_gt, hM_val⟩ : ∃ M > blowUpRateMinArg p, L ≤ blowUpRateFn p M := by
    have hev : ∀ᶠ t in atTop, blowUpRateMinArg p < t ∧ L ≤ blowUpRateFn p t :=
      (eventually_gt_atTop (blowUpRateMinArg p)).and (htend.eventually_ge_atTop L)
    exact hev.exists
  obtain ⟨c, hc_mem, hc_eq⟩ : ∃ c ∈ Icc (blowUpRateMinArg p) M, blowUpRateFn p c = L :=
    intermediate_value_Icc hM_gt.le hcont.continuousOn ⟨hL.le, hM_val⟩
  have hc_gt : blowUpRateMinArg p < c := by
    rcases eq_or_lt_of_le hc_mem.1 with rfl | hlt
    · exact absurd hc_eq hL.ne
    · exact hlt
  have hgreatest : IsGreatest {t : ℝ | blowUpRateMinArg p < t ∧ blowUpRateFn p t ≤ L} c := by
    refine ⟨⟨hc_gt, hc_eq.le⟩, fun t ht ↦ ?_⟩
    by_contra hnot
    push Not at hnot
    have hlt := hmono (le_of_lt hc_gt) (le_of_lt ht.1) hnot
    linarith [ht.2]
  have hconst_eq : blowUpRateConst p L = c := by
    rw [blowUpRateConst_def]
    exact hgreatest.csSup_eq
  rw [hconst_eq]
  refine ⟨hc_gt, hc_eq, lt_trans (blowUpRateMinArg_pos hp1 hp2) hc_gt, fun t ht hteq ↦ ?_⟩
  rcases lt_trichotomy t c with hlt | rfl | hgt
  · exact absurd (hmono (le_of_lt ht) (le_of_lt hc_gt) hlt) (by linarith)
  · rfl
  · exact absurd (hmono (le_of_lt hc_gt) (le_of_lt ht) hgt) (by linarith)

/-- For $p \in (1, 2]$ and $L \ge 0$, $t_{\min}(p) < C_L$. -/
theorem blowUpRateMinArg_lt_blowUpRateConst {p L : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hL : 0 ≤ L) :
    blowUpRateMinArg p < blowUpRateConst p L :=
  (blowUpRateConst_spec hp1 hp2 ((blowUpRateFn_minArg_neg hp1 hp2).trans_le hL)).1

/-- For $p \in (1, 2]$ and $L \ge 0$, $h_\gamma(C_L) = L$. -/
theorem blowUpRateFn_blowUpRateConst {p L : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hL : 0 ≤ L) :
    blowUpRateFn p (blowUpRateConst p L) = L :=
  (blowUpRateConst_spec hp1 hp2 ((blowUpRateFn_minArg_neg hp1 hp2).trans_le hL)).2.1

/-- For $p \in (1, 2]$ and $L \ge 0$, $0 < C_L$. -/
theorem blowUpRateConst_pos {p L : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hL : 0 ≤ L) :
    0 < blowUpRateConst p L :=
  (blowUpRateConst_spec hp1 hp2 ((blowUpRateFn_minArg_neg hp1 hp2).trans_le hL)).2.2.1

end BlowUpRateFunction

end Papers.arxiv_2608_02198
