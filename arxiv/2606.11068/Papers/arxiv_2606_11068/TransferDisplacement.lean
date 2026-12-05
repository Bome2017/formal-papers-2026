module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramírez-González J. H., Prates Machado
   Fabio, "The Frog Model on $\mathbb Z$ with Random Discrete Weibull Lifetimes and Biased
   Nearest-Neighbour Random Walks", arXiv:2606.11068, https://arxiv.org/abs/2606.11068. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Title: The Frog Model on $\mathbb{Z}$ with Random Discrete Weibull Lifetimes and Biased
Nearest-Neighbour Random Walks.
Authors: J. H. Ramírez-González and Fabio Prates Machado.
Copyright © 2026 J. H. Ramírez-González and Fabio Prates Machado (arXiv:2606.11068,
2026-06-09, https://arxiv.org/abs/2606.11068).
Source license: Creative Commons Attribution 4.0 International (CC BY 4.0),
https://creativecommons.org/licenses/by/4.0/ (legal code:
https://creativecommons.org/licenses/by/4.0/legalcode).
Disclaimer of warranties: The source material is provided "as is" without warranties (see
Section 5 of the CC BY 4.0 license).
Modifications / adaptation notice: These Lean 4 modules and accompanying documentation are an
AI-generated formalization adapted from the source preprint.
Non-endorsement: Neither the authors nor the licensors endorse this formalization.
-/

public import PaperLib.Analysis.Asymptotics.RegularVariation
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Papers.arxiv_2606_11068.BiasedWalkHitting
public import Papers.arxiv_2606_11068.LifetimeTail

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Transfer of Regularly Varying Lifetime Tails and Displacement Tail Asymptotics

This module transfers the almost-sure linear hitting-time asymptotics of biased nearest-neighbour
random walks to expectations of regularly varying lifetime tails (`lem:transfer-drift`) and
derives the sharp tail asymptotics of the two-sided and directional one-particle maximal
displacements (`prop:Dstar-drift`).

## Main declarations

- `Papers.«arxiv-2606.11068».tendsto_integral_tailOfExt_hitTimeStar_div`,
  `Papers.«arxiv-2606.11068».tendsto_integral_tailOfExt_hitTimePos_div`,
  `Papers.«arxiv-2606.11068».tendsto_integral_tailOfExt_hitTimeNeg_div`: transfer of regular
  variation along biased hitting times, $\mathbb{E}[G(\tau_n^*)] / G(n) \to |2r - 1|^\theta$,
  $\mathbb{E}[G(\tau_n^+)] / G(n) \to (2r - 1)^\theta$ ($r > 1/2$), and
  $\mathbb{E}[G(\tau_n^-)] / G(n) \to (1 - 2r)^\theta$ ($r < 1/2$).
- `Papers.«arxiv-2606.11068».integral_tailOfExt_hitTimeStar_isEquivalent`,
  `Papers.«arxiv-2606.11068».integral_tailOfExt_hitTimePos_isEquivalent`,
  `Papers.«arxiv-2606.11068».integral_tailOfExt_hitTimeNeg_isEquivalent`: asymptotic equivalence
  forms $\mathbb{E}[G(\tau_n)] \sim c^\theta G(n)$.
- `Papers.«arxiv-2606.11068».probDispStar_isEquivalent`,
  `Papers.«arxiv-2606.11068».probDispRight_isEquivalent`,
  `Papers.«arxiv-2606.11068».probDispLeft_isEquivalent`: single-particle maximal displacement
  tail asymptotics $\mathbb{P}(D^* \ge n) \sim \Gamma(\beta) |2r - 1|^{\gamma\beta}
  n^{-\gamma\beta} L(n^\gamma)$ and directional drift-side counterparts.

## Source correspondence

Corresponds to Lemma `\ref{lem:transfer-drift}` and Proposition `\ref{prop:Dstar-drift}` in
Section `\ref{sec:drift}` of `drift_frog.tex` (`arXiv:2606.11068`).
-/

@[expose] public section

namespace Papers.arxiv_2606_11068

open Filter MeasureTheory Set
open scoped Asymptotics Topology

/-! ### 1. Transfer of Regularly Varying Tails Along Biased Hitting Times -/

private lemma tailOfExt_div_bound {G : ℕ → ℝ} (hG_pos : ∀ k : ℕ, 0 < G k)
    (hG_anti : Antitone G) {n : ℕ} {t : WithTop ℕ} (hle : (n : WithTop ℕ) ≤ t) :
    ‖tailOfExt G t / G n‖ ≤ 1 := by
  have hGn_pos : 0 < G n := hG_pos n
  have hnn : 0 ≤ tailOfExt G t := by
    cases t with
    | top => simp
    | coe k =>
      change 0 ≤ tailOfExt G (k : WithTop ℕ)
      rw [tailOfExt_coe]
      exact (hG_pos k).le
  have hleG : tailOfExt G t ≤ G n := by
    cases t with
    | top =>
      rw [tailOfExt_top]
      exact hGn_pos.le
    | coe k =>
      change tailOfExt G (k : WithTop ℕ) ≤ G n
      rw [tailOfExt_coe]
      exact hG_anti (WithTop.coe_le_coe.mp hle)
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hnn hGn_pos.le)]
  exact (div_le_one hGn_pos).mpr hleG

private lemma tendsto_integral_tailOfExt_div_of_ae {r θ c : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hc : 0 < c)
    {G : ℕ → ℝ} (hG_pos : ∀ k : ℕ, 0 < G k) (hG_anti : Antitone G)
    (hG_rv : Asymptotics.IsRegularlyVarying (fun x : ℝ ↦ G ⌊x⌋₊) (-θ))
    {τ : (ℕ → ℤ) → ℕ → WithTop ℕ}
    (hτ_meas : ∀ n : ℕ, Measurable (fun X : ℕ → ℤ ↦ τ X n))
    (hτ_ge : ∀ᵐ X ∂(walkLaw r), ∀ n : ℕ, 1 ≤ n → (n : WithTop ℕ) ≤ τ X n)
    (hτ_lim : ∀ᵐ X ∂(walkLaw r),
      (∀ n : ℕ, 1 ≤ n → τ X n < ⊤) ∧
      Tendsto (fun n : ℕ ↦ (((τ X n).untopD 0 : ℕ) : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ ↦ (∫ X : ℕ → ℤ, tailOfExt G (τ X n) ∂(walkLaw r)) / G n)
      atTop (𝓝 (c ^ (-θ))) := by
  have hprob : IsProbabilityMeasure (walkLaw r) := isProbabilityMeasure_walkLaw hr0 hr1
  have htail_m : Measurable (tailOfExt G) :=
    WithTop.measurable_of_measurable_comp_coe measurable_from_top
  let F : ℕ → (ℕ → ℤ) → ℝ := fun n X ↦ tailOfExt G (τ X n) / G n
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) (walkLaw r) := fun n ↦
    ((htail_m.comp (hτ_meas n)).div_const (G n)).aestronglyMeasurable
  have hF_bound : ∀ n : ℕ, ∀ᵐ X ∂(walkLaw r), ‖F n X‖ ≤ 1 := fun n ↦ by
    cases n with
    | zero =>
      exact Eventually.of_forall fun X ↦
        tailOfExt_div_bound hG_pos hG_anti (by cases τ X 0 <;> simp)
    | succ m =>
      filter_upwards [hτ_ge] with X hX
      exact tailOfExt_div_bound hG_pos hG_anti (hX (m + 1) (Nat.succ_pos m))
  let f : ℝ → ℝ := fun x ↦ G ⌊x⌋₊
  have hf_meas : Measurable f := measurable_from_top.comp Nat.measurable_floor
  have h_unif := hG_rv.tendstoUniformlyOn_div hf_meas (half_pos hc) (b := 2 * c)
  have hF_lim : ∀ᵐ X ∂(walkLaw r), Tendsto (fun n : ℕ ↦ F n X) atTop (𝓝 (c ^ (-θ))) := by
    filter_upwards [hτ_lim] with X hX
    obtain ⟨hfin, hratio⟩ := hX
    let s : ℕ → ℝ := fun n ↦ (((τ X n).untopD 0 : ℕ) : ℝ) / n
    have h_rpow : Tendsto (fun n ↦ (s n) ^ (-θ)) atTop (𝓝 (c ^ (-θ))) :=
      (Real.continuousAt_rpow_const c (-θ) (Or.inl hc.ne')).tendsto.comp hratio
    have h_diff : Tendsto (fun n ↦ f (s n * (n : ℝ)) / f (n : ℝ) - (s n) ^ (-θ))
        atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp h_unif ε hε)
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
        (hratio.eventually (Icc_mem_nhds (a := c / 2) (b := 2 * c) (by linarith) (by linarith)))
      obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually_ge_atTop M₁)
      refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
      have h_dist := hM₁ (n : ℝ) (hN₂ n ((le_max_right N₁ N₂).trans hn)) (s n)
        (hN₁ n ((le_max_left N₁ N₂).trans hn))
      simpa only [Real.dist_eq, sub_zero, abs_sub_comm] using h_dist
    have h_sum := h_diff.add h_rpow
    rw [zero_add] at h_sum
    refine h_sum.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp (hfin n hn).ne
    have h_untop : (τ X n).untopD 0 = k := by
      rw [← hk]
      rfl
    have hsn : s n * (n : ℝ) = (k : ℝ) := by
      dsimp only [s]
      rw [h_untop, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn))]
    have hfn1 : f (s n * (n : ℝ)) = tailOfExt G (τ X n) := by
      dsimp only [f]
      rw [hsn, Nat.floor_natCast, ← hk, ENat.some_eq_natCast, tailOfExt_coe]
    have hfn2 : f (n : ℝ) = G n := by
      dsimp only [f]
      rw [Nat.floor_natCast]
    simp only [F, hfn1, hfn2, sub_add_cancel]
  have h_dct := tendsto_integral_of_dominated_convergence (fun _ : ℕ → ℤ ↦ (1 : ℝ))
    hF_meas (integrable_const 1) hF_bound hF_lim
  have h_int_const : ∫ _ : ℕ → ℤ, c ^ (-θ) ∂(walkLaw r) = c ^ (-θ) := by
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  rw [h_int_const] at h_dct
  refine h_dct.congr fun n ↦ ?_
  exact integral_div (G n) (fun X ↦ tailOfExt G (τ X n))

/-- Transfer of regularly varying lifetime tails along the two-sided hitting time $\tau_n^*$:
if $G : \mathbb{N} \to \mathbb{R}$ is positive, nonincreasing, and regularly varying at infinity
with index $-\theta$, then $\mathbb{E}[G(\tau_n^*)] / G(n) \to |2r - 1|^\theta$ as $n \to \infty$
for $0 \le r \le 1$ with $r \ne 1/2$. -/
theorem tendsto_integral_tailOfExt_hitTimeStar_div {G : ℕ → ℝ} {θ r : ℝ}
    (hG_pos : ∀ k : ℕ, 0 < G k) (hG_anti : Antitone G)
    (hG_rv : Asymptotics.IsRegularlyVarying (fun x : ℝ ↦ G ⌊x⌋₊) (-θ))
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hr_ne : r ≠ 1 / 2) :
    Tendsto (fun n : ℕ ↦ (∫ X : ℕ → ℤ, tailOfExt G (hitTimeStar X n) ∂(walkLaw r)) / G n)
      atTop (𝓝 (|2 * r - 1| ^ θ)) := by
  have hv : 0 < |2 * r - 1| := abs_pos.mpr (sub_ne_zero.mpr fun h ↦ hr_ne (by linarith))
  have hge : ∀ᵐ X ∂(walkLaw r), ∀ n : ℕ, 1 ≤ n → (n : WithTop ℕ) ≤ hitTimeStar X n := by
    filter_upwards [ae_step_walkLaw hr0 hr1] with X hstep n _
    exact le_hitTimeStar hstep n
  have h_lim := tendsto_integral_tailOfExt_div_of_ae hr0 hr1 (inv_pos.mpr hv)
    hG_pos hG_anti hG_rv measurable_hitTimeStar hge (ae_hitTimeStar_tendsto hr0 hr1 hr_ne)
  rwa [Real.rpow_neg (inv_nonneg.mpr hv.le), Real.inv_rpow hv.le, inv_inv] at h_lim

/-- Asymptotic equivalence form of `tendsto_integral_tailOfExt_hitTimeStar_div`:
$\mathbb{E}[G(\tau_n^*)] \sim |2r - 1|^\theta G(n)$ as $n \to \infty$. -/
theorem integral_tailOfExt_hitTimeStar_isEquivalent {G : ℕ → ℝ} {θ r : ℝ}
    (hG_pos : ∀ k : ℕ, 0 < G k) (hG_anti : Antitone G)
    (hG_rv : Asymptotics.IsRegularlyVarying (fun x : ℝ ↦ G ⌊x⌋₊) (-θ))
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hr_ne : r ≠ 1 / 2) :
    (fun n : ℕ ↦ ∫ X : ℕ → ℤ, tailOfExt G (hitTimeStar X n) ∂(walkLaw r)) ~[atTop]
      fun n : ℕ ↦ |2 * r - 1| ^ θ * G n := by
  have hv_pos : 0 < |2 * r - 1| := abs_pos.mpr (sub_ne_zero.mpr fun h ↦ hr_ne (by linarith))
  have hpow_pos : 0 < |2 * r - 1| ^ θ := Real.rpow_pos_of_pos hv_pos θ
  have hdiv := (tendsto_integral_tailOfExt_hitTimeStar_div hG_pos hG_anti hG_rv hr0 hr1
    hr_ne).div_const (|2 * r - 1| ^ θ)
  rw [div_self hpow_pos.ne'] at hdiv
  refine Asymptotics.isEquivalent_of_tendsto_one (hdiv.congr fun n ↦ ?_)
  dsimp only [Pi.div_apply]
  ring

/-- Transfer of regularly varying lifetime tails along the rightward hitting time $\tau_n^+$:
for $1/2 < r \le 1$, $\mathbb{E}[G(\tau_n^+)] / G(n) \to (2r - 1)^\theta$ as $n \to \infty$. -/
theorem tendsto_integral_tailOfExt_hitTimePos_div {G : ℕ → ℝ} {θ r : ℝ}
    (hG_pos : ∀ k : ℕ, 0 < G k) (hG_anti : Antitone G)
    (hG_rv : Asymptotics.IsRegularlyVarying (fun x : ℝ ↦ G ⌊x⌋₊) (-θ))
    (hr_gt : 1 / 2 < r) (hr1 : r ≤ 1) :
    Tendsto (fun n : ℕ ↦ (∫ X : ℕ → ℤ, tailOfExt G (hitTimePos X n) ∂(walkLaw r)) / G n)
      atTop (𝓝 ((2 * r - 1) ^ θ)) := by
  have hr0 : 0 ≤ r := by linarith
  have hα : 0 < 2 * r - 1 := by linarith
  have hge : ∀ᵐ X ∂(walkLaw r), ∀ n : ℕ, 1 ≤ n → (n : WithTop ℕ) ≤ hitTimePos X n := by
    filter_upwards [ae_step_walkLaw hr0 hr1] with X hstep n _
    exact le_hitTimePos hstep n
  have h_lim := tendsto_integral_tailOfExt_div_of_ae hr0 hr1 (inv_pos.mpr hα)
    hG_pos hG_anti hG_rv measurable_hitTimePos hge (ae_hitTimePos_tendsto_of_one_half_lt hr_gt hr1)
  rwa [Real.rpow_neg (inv_nonneg.mpr hα.le), Real.inv_rpow hα.le, inv_inv] at h_lim

/-- Asymptotic equivalence form of `tendsto_integral_tailOfExt_hitTimePos_div`:
$\mathbb{E}[G(\tau_n^+)] \sim (2r - 1)^\theta G(n)$ as $n \to \infty$ for $1/2 < r \le 1$. -/
theorem integral_tailOfExt_hitTimePos_isEquivalent {G : ℕ → ℝ} {θ r : ℝ}
    (hG_pos : ∀ k : ℕ, 0 < G k) (hG_anti : Antitone G)
    (hG_rv : Asymptotics.IsRegularlyVarying (fun x : ℝ ↦ G ⌊x⌋₊) (-θ))
    (hr_gt : 1 / 2 < r) (hr1 : r ≤ 1) :
    (fun n : ℕ ↦ ∫ X : ℕ → ℤ, tailOfExt G (hitTimePos X n) ∂(walkLaw r)) ~[atTop]
      fun n : ℕ ↦ (2 * r - 1) ^ θ * G n := by
  have hpow_pos : 0 < (2 * r - 1) ^ θ := Real.rpow_pos_of_pos (by linarith) θ
  have hdiv := (tendsto_integral_tailOfExt_hitTimePos_div hG_pos hG_anti hG_rv hr_gt
    hr1).div_const ((2 * r - 1) ^ θ)
  rw [div_self hpow_pos.ne'] at hdiv
  refine Asymptotics.isEquivalent_of_tendsto_one (hdiv.congr fun n ↦ ?_)
  dsimp only [Pi.div_apply]
  ring

/-- Transfer of regularly varying lifetime tails along the leftward hitting time $\tau_n^-$:
for $0 \le r < 1/2$, $\mathbb{E}[G(\tau_n^-)] / G(n) \to (1 - 2r)^\theta$ as $n \to \infty$. -/
theorem tendsto_integral_tailOfExt_hitTimeNeg_div {G : ℕ → ℝ} {θ r : ℝ}
    (hG_pos : ∀ k : ℕ, 0 < G k) (hG_anti : Antitone G)
    (hG_rv : Asymptotics.IsRegularlyVarying (fun x : ℝ ↦ G ⌊x⌋₊) (-θ))
    (hr0 : 0 ≤ r) (hr_lt : r < 1 / 2) :
    Tendsto (fun n : ℕ ↦ (∫ X : ℕ → ℤ, tailOfExt G (hitTimeNeg X n) ∂(walkLaw r)) / G n)
      atTop (𝓝 ((1 - 2 * r) ^ θ)) := by
  have hr1 : r ≤ 1 := by linarith
  have hα : 0 < 1 - 2 * r := by linarith
  have hge : ∀ᵐ X ∂(walkLaw r), ∀ n : ℕ, 1 ≤ n → (n : WithTop ℕ) ≤ hitTimeNeg X n := by
    filter_upwards [ae_step_walkLaw hr0 hr1] with X hstep n _
    exact le_hitTimeNeg hstep n
  have h_lim := tendsto_integral_tailOfExt_div_of_ae hr0 hr1 (inv_pos.mpr hα)
    hG_pos hG_anti hG_rv measurable_hitTimeNeg hge (ae_hitTimeNeg_tendsto_of_lt_one_half hr0 hr_lt)
  rwa [Real.rpow_neg (inv_nonneg.mpr hα.le), Real.inv_rpow hα.le, inv_inv] at h_lim

/-- Asymptotic equivalence form of `tendsto_integral_tailOfExt_hitTimeNeg_div`:
$\mathbb{E}[G(\tau_n^-)] \sim (1 - 2r)^\theta G(n)$ as $n \to \infty$ for $0 \le r < 1/2$. -/
theorem integral_tailOfExt_hitTimeNeg_isEquivalent {G : ℕ → ℝ} {θ r : ℝ}
    (hG_pos : ∀ k : ℕ, 0 < G k) (hG_anti : Antitone G)
    (hG_rv : Asymptotics.IsRegularlyVarying (fun x : ℝ ↦ G ⌊x⌋₊) (-θ))
    (hr0 : 0 ≤ r) (hr_lt : r < 1 / 2) :
    (fun n : ℕ ↦ ∫ X : ℕ → ℤ, tailOfExt G (hitTimeNeg X n) ∂(walkLaw r)) ~[atTop]
      fun n : ℕ ↦ (1 - 2 * r) ^ θ * G n := by
  have hpow_pos : 0 < (1 - 2 * r) ^ θ := Real.rpow_pos_of_pos (by linarith) θ
  have hdiv := (tendsto_integral_tailOfExt_hitTimeNeg_div hG_pos hG_anti hG_rv hr0
    hr_lt).div_const ((1 - 2 * r) ^ θ)
  rw [div_self hpow_pos.ne'] at hdiv
  refine Asymptotics.isEquivalent_of_tendsto_one (hdiv.congr fun n ↦ ?_)
  dsimp only [Pi.div_apply]
  ring

/-! ### 2. Single-Particle Displacement Tail Asymptotics -/

/-- Two-sided maximal displacement tail asymptotic for biased nearest-neighbour random walks:
under the right-edge density condition,
$\mathbb{P}(D^* \ge n) \sim \Gamma(\beta) |2r - 1|^{\gamma\beta} n^{-\gamma\beta} L(n^\gamma)$
as $n \to \infty$. -/
theorem probDispStar_isEquivalent {f_π L : ℝ → ℝ} {β γ r : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hr_ne : r ≠ 1 / 2)
    (hf_nn : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ f_π u)
    (hf_int : ∫ u in Ioo (0 : ℝ) 1, f_π u = 1)
    (hL : Asymptotics.IsSlowlyVarying L)
    (hf_edge : f_π ~[𝓝[<] 1] fun u ↦ (1 - u) ^ (β - 1) * L (1 - u)⁻¹) :
    (fun n : ℕ ↦ (probDispStar f_π γ r n).toReal) ~[atTop]
      fun n : ℕ ↦ Real.Gamma β * |2 * r - 1| ^ (γ * β) * (n : ℝ) ^ (-γ * β) *
        L ((n : ℝ) ^ γ) := by
  have h_eq : (fun n : ℕ ↦ (probDispStar f_π γ r n).toReal) =ᶠ[atTop]
      fun n : ℕ ↦ ∫ X : ℕ → ℤ, tailOfExt (tailG f_π γ) (hitTimeStar X n) ∂(walkLaw r) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [probDispStar_eq_integral_tailGExt hγ hf_nn hf_int hr0 hr1 hn, tailOfExt_tailG]
  have h_trans := integral_tailOfExt_hitTimeStar_isEquivalent (θ := γ * β)
    (tailG_pos γ hf_nn hf_int) (tailG_antitone hγ hf_nn hf_int)
    (by simpa only [neg_mul] using tailG_isRegularlyVarying hβ hγ hf_nn hf_int hL hf_edge)
    hr0 hr1 hr_ne
  have h_G := tailG_isEquivalent hβ hγ hf_nn hf_int hL hf_edge
  have h_mul := (Asymptotics.IsEquivalent.refl (l := atTop)
    (u := fun _ : ℕ ↦ |2 * r - 1| ^ (γ * β))).mul h_G
  refine ((h_trans.congr_left h_eq.symm).trans h_mul).congr_right (Eventually.of_forall fun n ↦ ?_)
  dsimp only [Pi.mul_apply]
  ring

/-- Rightward maximal displacement tail asymptotic for biased nearest-neighbour random walks with
$1/2 < r \le 1$:
$\mathbb{P}(D^\to \ge n) \sim \Gamma(\beta) (2r - 1)^{\gamma\beta} n^{-\gamma\beta} L(n^\gamma)$
as $n \to \infty$. -/
theorem probDispRight_isEquivalent {f_π L : ℝ → ℝ} {β γ r : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hr_gt : 1 / 2 < r) (hr1 : r ≤ 1)
    (hf_nn : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ f_π u)
    (hf_int : ∫ u in Ioo (0 : ℝ) 1, f_π u = 1)
    (hL : Asymptotics.IsSlowlyVarying L)
    (hf_edge : f_π ~[𝓝[<] 1] fun u ↦ (1 - u) ^ (β - 1) * L (1 - u)⁻¹) :
    (fun n : ℕ ↦ (probDispRight f_π γ r n).toReal) ~[atTop]
      fun n : ℕ ↦ Real.Gamma β * (2 * r - 1) ^ (γ * β) * (n : ℝ) ^ (-γ * β) *
        L ((n : ℝ) ^ γ) := by
  have hr0 : 0 ≤ r := by linarith
  have h_eq : (fun n : ℕ ↦ (probDispRight f_π γ r n).toReal) =ᶠ[atTop]
      fun n : ℕ ↦ ∫ X : ℕ → ℤ, tailOfExt (tailG f_π γ) (hitTimePos X n) ∂(walkLaw r) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [probDispRight_eq_integral_tailGExt hγ hf_nn hf_int hr0 hr1 hn, tailOfExt_tailG]
  have h_trans := integral_tailOfExt_hitTimePos_isEquivalent (θ := γ * β)
    (tailG_pos γ hf_nn hf_int) (tailG_antitone hγ hf_nn hf_int)
    (by simpa only [neg_mul] using tailG_isRegularlyVarying hβ hγ hf_nn hf_int hL hf_edge)
    hr_gt hr1
  have h_G := tailG_isEquivalent hβ hγ hf_nn hf_int hL hf_edge
  have h_mul := (Asymptotics.IsEquivalent.refl (l := atTop)
    (u := fun _ : ℕ ↦ (2 * r - 1) ^ (γ * β))).mul h_G
  refine ((h_trans.congr_left h_eq.symm).trans h_mul).congr_right (Eventually.of_forall fun n ↦ ?_)
  dsimp only [Pi.mul_apply]
  ring

/-- Leftward maximal displacement tail asymptotic for biased nearest-neighbour random walks with
$0 \le r < 1/2$:
$\mathbb{P}(D^\leftarrow \ge n) \sim \Gamma(\beta) (1 - 2r)^{\gamma\beta} n^{-\gamma\beta}
L(n^\gamma)$ as $n \to \infty$. -/
theorem probDispLeft_isEquivalent {f_π L : ℝ → ℝ} {β γ r : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hr0 : 0 ≤ r) (hr_lt : r < 1 / 2)
    (hf_nn : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ f_π u)
    (hf_int : ∫ u in Ioo (0 : ℝ) 1, f_π u = 1)
    (hL : Asymptotics.IsSlowlyVarying L)
    (hf_edge : f_π ~[𝓝[<] 1] fun u ↦ (1 - u) ^ (β - 1) * L (1 - u)⁻¹) :
    (fun n : ℕ ↦ (probDispLeft f_π γ r n).toReal) ~[atTop]
      fun n : ℕ ↦ Real.Gamma β * (1 - 2 * r) ^ (γ * β) * (n : ℝ) ^ (-γ * β) *
        L ((n : ℝ) ^ γ) := by
  have hr1 : r ≤ 1 := by linarith
  have h_eq : (fun n : ℕ ↦ (probDispLeft f_π γ r n).toReal) =ᶠ[atTop]
      fun n : ℕ ↦ ∫ X : ℕ → ℤ, tailOfExt (tailG f_π γ) (hitTimeNeg X n) ∂(walkLaw r) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [probDispLeft_eq_integral_tailGExt hγ hf_nn hf_int hr0 hr1 hn, tailOfExt_tailG]
  have h_trans := integral_tailOfExt_hitTimeNeg_isEquivalent (θ := γ * β)
    (tailG_pos γ hf_nn hf_int) (tailG_antitone hγ hf_nn hf_int)
    (by simpa only [neg_mul] using tailG_isRegularlyVarying hβ hγ hf_nn hf_int hL hf_edge)
    hr0 hr_lt
  have h_G := tailG_isEquivalent hβ hγ hf_nn hf_int hL hf_edge
  have h_mul := (Asymptotics.IsEquivalent.refl (l := atTop)
    (u := fun _ : ℕ ↦ (1 - 2 * r) ^ (γ * β))).mul h_G
  refine ((h_trans.congr_left h_eq.symm).trans h_mul).congr_right (Eventually.of_forall fun n ↦ ?_)
  dsimp only [Pi.mul_apply]
  ring

end Papers.arxiv_2606_11068
