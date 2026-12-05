module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanuel Kammerer, "Depth profile of
   depth-weighted trees with bounded weights", arXiv:2607.05366,
   https://arxiv.org/abs/2607.05366. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Martingale.HolomorphicLimit
public import Papers.arxiv_2607_05366.Normalizer

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# $L^p$ Moment and Increment Estimates for the Profile Martingales

This module formalizes the first part of Section 3.1 of Emmanuel Kammerer (`arXiv:2607.05366v1`),
establishing $L^p$ moment bounds, conditional and unconditional $L^p$ increment estimates for the
normalized profile martingales $M_n(z) = \mathcal{L}_n(z) / C_n(z)$, Biggins' $L^p$ martingale
increment inequality, and Sénizergues' holomorphic martingale growth and convergence lemma, proved
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2607.05366».martingaleDelta`,
  `Papers.«arxiv-2607.05366».martingaleScaledDelta`: exponent
  $\Delta_{p, \varepsilon}(z) = e^{p \mathrm{Re}(z) + (p - 1)\varepsilon} - p \mathrm{Re}(e^z)$
  and sharp two-sided bounded-weight logarithmic rate
  $\max(c \Delta_{p, \varepsilon}(z), \Delta_{p, \varepsilon}(z) / c)$.
* `Papers.«arxiv-2607.05366».norm_profileMartingale_rpow_le`,
  `IsDepthWeightedTreeProcess.integral_profileLaplace_div_normProd_rpow_le`:
  pointwise and repaired $L^1$ bounds of Lemma 3.1 (`\label{lemme moment Lp martingale}`).
* `IsDepthWeightedTreeProcess.condExp_profileMartingale_succ_sub_rpow_le`,
  `IsDepthWeightedTreeProcess.condExp_profileMartingale_add_sub_rpow_le`,
  `IsDepthWeightedTreeProcess.integral_profileMartingale_succ_sub_rpow_le`,
  `IsDepthWeightedTreeProcess.integral_profileMartingale_window_sub_rpow_le`:
  conditional step bound, Biggins' inequality, and repaired Proposition 3.2
  (`\label{prop controle increments martingale}`).
* `Papers.«arxiv-2607.05366».holomorphic_martingale_growth_lemma`,
  `Papers.«arxiv-2607.05366».holomorphic_martingale_limit_lemma`: Lemma 3.3 (`\label{lemme 37}`).

## Source correspondence

* Section 3.1, Lemma 3.1 (`depth_weighted_trees.tex`, `\label{lemme moment Lp martingale}`,
  lines 361–389): `norm_profileMartingale_rpow_le`,
  `IsDepthWeightedTreeProcess.integral_profileLaplace_div_normProd_rpow_le`.
* Section 3.1, Proposition 3.2 (`depth_weighted_trees.tex`,
  `\label{prop controle increments martingale}`,
  `\label{eq majoration moment conditionnel increment}`,
  `\label{eq lemme Biggins}`, lines 391–443):
  `IsDepthWeightedTreeProcess.condExp_profileMartingale_succ_sub_rpow_le`,
  `IsDepthWeightedTreeProcess.condExp_profileMartingale_succ_sub_rpow_le_profileLaplace`,
  `IsDepthWeightedTreeProcess.condExp_profileMartingale_add_sub_rpow_le`,
  `IsDepthWeightedTreeProcess.integral_profileMartingale_succ_sub_rpow_le`,
  `IsDepthWeightedTreeProcess.integral_profileMartingale_window_sub_rpow_le`.
* Section 3.1, Lemma 3.3 (`depth_weighted_trees.tex`, `\label{lemme 37}`, lines 445–461):
  `holomorphic_martingale_growth_lemma`, `holomorphic_martingale_limit_lemma`.

## Formalization notes

* Lemma 3.1 (`depth_weighted_trees.tex:368`) and Proposition 3.2
  (`depth_weighted_trees.tex:394-400`) bound $\exp(\Delta(z) \mathrm{h}_n)$ from above by
  substituting the upper bound $\mathrm{h}_n \le (\log n)/c + O(1)$, which reverses direction when
  $\Delta(z) \coloneqq e^{p \mathrm{Re}(z) + (p - 1)\varepsilon} - p \mathrm{Re}(e^z) < 0$ and
  $0 < c < 1$. The sharp exponent valid for both signs of $\Delta(z)$ is
  `martingaleScaledDelta c p ε z = max (c * Δ(z)) (Δ(z) / c)`, which equals $c \Delta(z) < 0$ when
  $\Delta(z) < 0$ and preserves Proposition 3.4 and all downstream results unchanged. Genuine
  counterexamples to the unedited `/c` bound are formalized in `ErrataCounterexamples.lean` and
  documented in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2607_05366

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

/-! ### Exponent functions and elementary power/convexity helpers -/

/-- Characteristic $L^p$ exponent
$\Delta_{p, \varepsilon}(z) = e^{p \mathrm{Re}(z) + (p - 1)\varepsilon} - p \mathrm{Re}(e^z)$. -/
noncomputable def martingaleDelta (p ε : ℝ) (z : ℂ) : ℝ :=
  Real.exp (p * z.re + (p - 1) * ε) - p * (Complex.exp z).re

theorem martingaleDelta_def (p ε : ℝ) (z : ℂ) :
    martingaleDelta p ε z = Real.exp (p * z.re + (p - 1) * ε) - p * (Complex.exp z).re := by
  rfl

/-- Continuity of `z ↦ martingaleDelta p ε z` on `ℂ`. -/
theorem continuous_martingaleDelta (p ε : ℝ) : Continuous (martingaleDelta p ε) := by
  rw [funext (martingaleDelta_def p ε)]
  fun_prop

/-- Sharp two-sided logarithmic exponent
$\max(c \Delta_{p, \varepsilon}(z), \Delta_{p, \varepsilon}(z) / c)$ accounting for both
$c \log n - B \le \mathrm{h}_n$ (when $\Delta < 0$) and $\mathrm{h}_n \le (\log n) / c + B$
(when $\Delta \ge 0$). -/
noncomputable def martingaleScaledDelta (c p ε : ℝ) (z : ℂ) : ℝ :=
  max (c * martingaleDelta p ε z) (martingaleDelta p ε z / c)

theorem martingaleScaledDelta_def (c p ε : ℝ) (z : ℂ) :
    martingaleScaledDelta c p ε z =
      max (c * martingaleDelta p ε z) (martingaleDelta p ε z / c) := by
  rfl

/-- Continuity of `z ↦ martingaleScaledDelta c p ε z` on `ℂ`. -/
theorem continuous_martingaleScaledDelta (c p ε : ℝ) :
    Continuous (martingaleScaledDelta c p ε) := by
  rw [funext (martingaleScaledDelta_def c p ε)]
  exact ((continuous_const.mul (continuous_martingaleDelta p ε)).max
    ((continuous_martingaleDelta p ε).div_const c))

/-- When `0 < c ≤ 1` and `martingaleDelta p ε z < 0`, `martingaleScaledDelta c p ε z` equals
`c * martingaleDelta p ε z < 0`. -/
theorem martingaleScaledDelta_eq_of_neg {c p ε : ℝ} {z : ℂ} (hc₀ : 0 < c) (hc₁ : c ≤ 1)
    (hneg : martingaleDelta p ε z < 0) :
    martingaleScaledDelta c p ε z = c * martingaleDelta p ε z ∧
      martingaleScaledDelta c p ε z < 0 := by
  have h1 : 1 ≤ 1 / c := one_le_one_div hc₀ hc₁
  have hle : martingaleDelta p ε z / c ≤ c * martingaleDelta p ε z := by
    have : (1 / c) * martingaleDelta p ε z ≤ c * martingaleDelta p ε z :=
      mul_le_mul_of_nonpos_right (hc₁.trans h1) hneg.le
    simpa [div_eq_mul_inv, mul_comm] using this
  rw [martingaleScaledDelta_def, max_eq_left hle]
  exact ⟨rfl, mul_neg_of_pos_of_neg hc₀ hneg⟩

private lemma mul_invWeightSum_le_scaledDelta {f : ℕ → ℝ} {c : ℝ}
    (Δ : ℝ) {Ω : Type*} (T : (k : ℕ) → Ω → RecursiveTree k) {n : ℕ} (hn : baseStep c ≤ n)
    {B : ℝ} {ω : Ω}
    (hb : c * Real.log (n : ℝ) - B ≤ invWeightSum f c T n ω ∧
      invWeightSum f c T n ω ≤ (1 / c) * Real.log (n : ℝ) + B) :
    Δ * invWeightSum f c T n ω ≤
      max (c * Δ) (Δ / c) * Real.log (n : ℝ) + |Δ| * B := by
  have hlog_nn : 0 ≤ Real.log (n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (one_le_baseStep c).trans hn)
  rcases le_or_gt 0 Δ with hΔ | hΔ
  · calc Δ * invWeightSum f c T n ω
        ≤ Δ * ((1 / c) * Real.log (n : ℝ) + B) := mul_le_mul_of_nonneg_left hb.2 hΔ
      _ = (Δ / c) * Real.log (n : ℝ) + |Δ| * B := by rw [abs_of_nonneg hΔ]; ring
      _ ≤ max (c * Δ) (Δ / c) * Real.log (n : ℝ) + |Δ| * B := by
          linarith [mul_le_mul_of_nonneg_right (le_max_right (c * Δ) (Δ / c)) hlog_nn]
  · calc Δ * invWeightSum f c T n ω
        ≤ Δ * (c * Real.log (n : ℝ) - B) := mul_le_mul_of_nonpos_left hb.1 hΔ.le
      _ = (c * Δ) * Real.log (n : ℝ) + |Δ| * B := by rw [abs_of_neg hΔ]; ring
      _ ≤ max (c * Δ) (Δ / c) * Real.log (n : ℝ) + |Δ| * B := by
          linarith [mul_le_mul_of_nonneg_right (le_max_left (c * Δ) (Δ / c)) hlog_nn]

private lemma rpow_add_le_two_rpow_mul {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 < p) :
    (a + b) ^ p ≤ (2 : ℝ) ^ p * (a ^ p + b ^ p) := by
  calc (a + b) ^ p
      ≤ (2 * max a b) ^ p :=
        Real.rpow_le_rpow (add_nonneg ha hb) (by linarith [le_max_left a b, le_max_right a b]) hp.le
    _ = (2 : ℝ) ^ p * (max a b) ^ p := Real.mul_rpow zero_le_two (le_trans ha (le_max_left a b))
    _ ≤ (2 : ℝ) ^ p * (a ^ p + b ^ p) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rcases max_cases a b with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
        · exact le_add_of_nonneg_right (Real.rpow_nonneg hb p)
        · exact le_add_of_nonneg_left (Real.rpow_nonneg ha p)

private lemma rpow_finset_sum_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (g : ι → ℝ)
    (hg : ∀ i ∈ s, 0 ≤ g i) {p : ℝ} (hp : 1 ≤ p) :
    (∑ i ∈ s, g i) ^ p ≤ (s.card : ℝ) ^ (p - 1) * ∑ i ∈ s, (g i) ^ p := by
  have hcard_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  have hconv := (convexOn_rpow hp).map_sum_le
    (t := s) (w := fun _ ↦ (s.card : ℝ)⁻¹) (p := fun i ↦ (s.card : ℝ) * g i)
    (fun _ _ ↦ by positivity)
    (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne'])
    (fun i hi ↦ Set.mem_Ici.mpr (mul_nonneg hcard_pos.le (hg i hi)))
  have hlhs : ∑ i ∈ s, (s.card : ℝ)⁻¹ • ((s.card : ℝ) * g i) = ∑ i ∈ s, g i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hcard_pos.ne', one_mul]
  have hrhs : ∑ i ∈ s, (s.card : ℝ)⁻¹ • ((s.card : ℝ) * g i) ^ p =
      (s.card : ℝ) ^ (p - 1) * ∑ i ∈ s, (g i) ^ p := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [smul_eq_mul, Real.mul_rpow hcard_pos.le (hg i hi), ← mul_assoc,
      ← Real.rpow_neg_one (s.card : ℝ), ← Real.rpow_add hcard_pos,
      show (-1 : ℝ) + p = p - 1 by ring]
  rwa [hlhs, hrhs] at hconv

/-! ### Repaired Lemma 3.1: $L^p$ moment control of $M_n(z)$ -/

/-- First part of Lemma 3.1 (`\label{lemme moment Lp martingale}`): deterministic/samplewise bound
$|M_n(z)|^p \le C_\varepsilon n^{p - 1} \mathcal{L}_n(p \mathrm{Re}(z) + (p - 1)\varepsilon) /
|C_n(z)|^p$ for $n \ge n_0$ and $z \in \mathcal{E}$. -/
theorem norm_profileMartingale_rpow_le {f : ℕ → ℝ} {c : ℝ} (hf : IsBoundedWeight f c)
    (h_erg : HasErgodicLogWeight f 0) {p : ℝ} (hp : p ∈ Set.Ioo (1 : ℝ) 2)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (2 - p)) :
    ∃ C_ε > 0, ∀ {Ω : Type*} (T : (k : ℕ) → Ω → RecursiveTree k) {n : ℕ},
      baseStep c ≤ n → ∀ (ω : Ω) {z : ℂ}, z ∈ halfPlaneE →
        ‖profileMartingale f c T n ω z‖ ^ p ≤
          C_ε * (n : ℝ) ^ (p - 1) *
            ((T n ω).profileLaplace f ((p * z.re + (p - 1) * ε : ℝ) : ℂ)).re /
              ‖normProd f c T n ω z‖ ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp.1
  have hp1 : 0 < p - 1 := sub_pos.mpr hp.1
  obtain ⟨C₁, hC₁_ge1, hC₁⟩ := h_erg.exp_neg_logWeightSum_bounds hε.1
  have hC₁_pos : 0 < C₁ := zero_lt_one.trans_le hC₁_ge1
  refine ⟨(2 : ℝ) ^ (p - 1) * C₁ ^ (p - 1), by positivity, fun {Ω} T {n} hn ω {z} hz ↦ ?_⟩
  have hn1 : 1 ≤ n := (one_le_baseStep c).trans hn
  have hC_pos : 0 < ‖normProd f c T n ω z‖ ^ p :=
    Real.rpow_pos_of_pos (norm_pos_iff.mpr
      (normProd_ne_zero hf T n ω (halfPlaneE_subset_halfPlaneEPrime hz))) p
  rw [profileMartingale_def, norm_div, Real.div_rpow (norm_nonneg _) (norm_nonneg _)]
  refine div_le_div_of_nonneg_right ?_ hC_pos.le
  have hL_le := (T n ω).norm_profileLaplace_le_ofReal_re f z
  rw [RecursiveTree.profileLaplace_ofReal_re] at hL_le
  have hjensen := rpow_finset_sum_le (Finset.univ : Finset (Fin (n + 1)))
    Finset.univ_nonempty
    (fun v : Fin (n + 1) ↦
      Real.exp (z.re * ((T n ω).depth v : ℝ) - logWeightSum f ((T n ω).depth v)))
    (fun _ _ ↦ (Real.exp_pos _).le) hp.1.le
  simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one] at hjensen
  have hcard_le : ((n : ℝ) + 1) ^ (p - 1) ≤ (2 : ℝ) ^ (p - 1) * (n : ℝ) ^ (p - 1) := by
    calc ((n : ℝ) + 1) ^ (p - 1)
        ≤ (2 * (n : ℝ)) ^ (p - 1) :=
          Real.rpow_le_rpow (by positivity) (by linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn1])
            hp1.le
      _ = (2 : ℝ) ^ (p - 1) * (n : ℝ) ^ (p - 1) := Real.mul_rpow zero_le_two (Nat.cast_nonneg n)
  have hsum_le : ∑ v : Fin (n + 1),
      (Real.exp (z.re * ((T n ω).depth v : ℝ) - logWeightSum f ((T n ω).depth v))) ^ p ≤
      C₁ ^ (p - 1) *
        ((T n ω).profileLaplace f ((p * z.re + (p - 1) * ε : ℝ) : ℂ)).re := by
    rw [RecursiveTree.profileLaplace_ofReal_re, Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    set d := (T n ω).depth v
    rw [← Real.exp_mul]
    have hsplit : (z.re * (d : ℝ) - logWeightSum f d) * p =
        (p - 1) * (-logWeightSum f d) + (p * z.re * (d : ℝ) - logWeightSum f d) := by ring
    rw [hsplit, Real.exp_add, mul_comm (p - 1), Real.exp_mul]
    have hb_d : (Real.exp (-logWeightSum f d)) ^ (p - 1) ≤
        C₁ ^ (p - 1) * Real.exp ((p - 1) * ε * (d : ℝ)) := by
      calc (Real.exp (-logWeightSum f d)) ^ (p - 1)
          ≤ (C₁ * Real.exp (ε * (d : ℝ))) ^ (p - 1) :=
            Real.rpow_le_rpow (Real.exp_pos _).le (hC₁ d).2 hp1.le
        _ = C₁ ^ (p - 1) * Real.exp ((p - 1) * ε * (d : ℝ)) := by
            rw [Real.mul_rpow hC₁_pos.le (Real.exp_pos _).le, ← Real.exp_mul]
            congr 2; ring
    calc (Real.exp (-logWeightSum f d)) ^ (p - 1) * Real.exp (p * z.re * (d : ℝ) - logWeightSum f d)
        ≤ (C₁ ^ (p - 1) * Real.exp ((p - 1) * ε * (d : ℝ))) *
            Real.exp (p * z.re * (d : ℝ) - logWeightSum f d) :=
          mul_le_mul_of_nonneg_right hb_d (Real.exp_pos _).le
      _ = C₁ ^ (p - 1) * Real.exp ((p * z.re + (p - 1) * ε) * (d : ℝ) - logWeightSum f d) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  calc ‖(T n ω).profileLaplace f z‖ ^ p
      ≤ (∑ v : Fin (n + 1),
          Real.exp (z.re * ((T n ω).depth v : ℝ) - logWeightSum f ((T n ω).depth v))) ^ p :=
        Real.rpow_le_rpow (norm_nonneg _) hL_le hp0.le
    _ ≤ ((n : ℝ) + 1) ^ (p - 1) * ∑ v : Fin (n + 1),
          (Real.exp (z.re * ((T n ω).depth v : ℝ) - logWeightSum f ((T n ω).depth v))) ^ p :=
        hjensen
    _ ≤ ((2 : ℝ) ^ (p - 1) * (n : ℝ) ^ (p - 1)) *
          (C₁ ^ (p - 1) *
            ((T n ω).profileLaplace f ((p * z.re + (p - 1) * ε : ℝ) : ℂ)).re) :=
        mul_le_mul hcard_le hsum_le (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
    _ = ((2 : ℝ) ^ (p - 1) * C₁ ^ (p - 1)) * (n : ℝ) ^ (p - 1) *
          ((T n ω).profileLaplace f ((p * z.re + (p - 1) * ε : ℝ) : ℂ)).re := by ring

/-- Repaired second part of Lemma 3.1 (`\label{lemme moment Lp martingale}`): uniform expectation
bound $\mathbb{E}[\mathcal{L}_n(p \mathrm{Re}(z) + (p - 1)\varepsilon) / |C_n(z)|^p] \le
\exp(\max(c \Delta(z), \Delta(z)/c) \log n + B)$ on compact $K \subseteq \mathcal{E}$. -/
theorem IsDepthWeightedTreeProcess.integral_profileLaplace_div_normProd_rpow_le
    {f : ℕ → ℝ} {c : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : (k : ℕ) → Ω → RecursiveTree k} (hT : IsDepthWeightedTreeProcess f P T)
    (hf : IsBoundedWeight f c) {K : Set ℂ} (hK : IsCompact K) (hK_sub : K ⊆ halfPlaneE)
    {p : ℝ} (hp : p ∈ Set.Ioo (1 : ℝ) 2) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (2 - p)) :
    ∃ B ≥ (0 : ℝ), ∀ {n : ℕ}, baseStep c ≤ n → ∀ z ∈ K,
      ∫ ω, ((T n ω).profileLaplace f ((p * z.re + (p - 1) * ε : ℝ) : ℂ)).re /
          ‖normProd f c T n ω z‖ ^ p ∂P ≤
        Real.exp (martingaleScaledDelta c p ε z * Real.log (n : ℝ) + B) := by
  rcases K.eq_empty_or_nonempty with rfl | _
  · exact ⟨0, le_rfl, fun _ z hz ↦ (Set.notMem_empty z hz).elim⟩
  have hp1_lt1 : p - 1 < 1 := by linarith [hp.2]
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp.1
  have hε' : (p - 1) * ε ∈ Set.Ico (0 : ℝ) (2 - p) :=
    ⟨mul_nonneg hp1_pos.le hε.1.le, by nlinarith [hε.1, hε.2, hp1_lt1]⟩
  obtain ⟨B₁, hB₁0, hratio⟩ := normProd_ratio_asymptotic hf hK hK_sub hp hε'
  obtain ⟨B₂, hB₂0, hlog_h⟩ := hf.invWeightSum_log_bounds
  obtain ⟨Δ_sup, hΔ_sup⟩ := hK.exists_bound_of_continuousOn
    (continuous_martingaleDelta p ε).continuousOn
  let B₃ : ℝ := max Δ_sup 0
  have hB₃0 : 0 ≤ B₃ := le_max_right _ _
  let n₀ := baseStep c
  let L_max : ℝ := Finset.univ.sup' Finset.univ_nonempty fun t : RecursiveTree n₀ ↦
    ∑ v : Fin (n₀ + 1), Real.exp (2 * (t.depth v : ℝ) - logWeightSum f (t.depth v))
  have hL_pos : 0 < L_max := by
    have h0 := Finset.le_sup' (fun t : RecursiveTree n₀ ↦
      ∑ v : Fin (n₀ + 1), Real.exp (2 * (t.depth v : ℝ) - logWeightSum f (t.depth v)))
      (Finset.mem_univ (default : RecursiveTree n₀))
    exact lt_of_lt_of_le (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty) h0
  refine ⟨B₁ + B₃ * B₂ + Real.log L_max, ?_, fun {n} hn z hzK ↦ ?_⟩
  · have h1le : 1 ≤ L_max := by
      have h0 := Finset.le_sup' (fun t : RecursiveTree n₀ ↦
        ∑ v : Fin (n₀ + 1), Real.exp (2 * (t.depth v : ℝ) - logWeightSum f (t.depth v)))
        (Finset.mem_univ (default : RecursiveTree n₀))
      have hroot : (1 : ℝ) ≤ ∑ v : Fin (n₀ + 1),
          Real.exp (2 * ((default : RecursiveTree n₀).depth v : ℝ) -
            logWeightSum f ((default : RecursiveTree n₀).depth v)) := by
        have hsingle := Finset.single_le_sum
          (f := fun v : Fin (n₀ + 1) ↦ Real.exp (2 * ((default : RecursiveTree n₀).depth v : ℝ) -
            logWeightSum f ((default : RecursiveTree n₀).depth v)))
          (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ (0 : Fin (n₀ + 1)))
        simpa using hsingle
      exact hroot.trans h0
    exact add_nonneg (add_nonneg hB₁0 (mul_nonneg hB₃0 hB₂0)) (Real.log_nonneg h1le)
  · set w_z : ℝ := p * z.re + (p - 1) * ε
    have hw_lt2 : w_z < 2 := by
      have hz1 : z.re < 1 := mem_halfPlaneE.mp (hK_sub hzK)
      dsimp only [w_z]; linarith [mul_lt_mul_of_pos_left hz1 (zero_lt_one.trans hp.1), hε'.2]
    have hw_E' : (w_z : ℂ) ∈ halfPlaneEPrime := by simpa using hw_lt2
    have hz_E' : z ∈ halfPlaneEPrime := halfPlaneE_subset_halfPlaneEPrime (hK_sub hzK)
    have hΔ_le : |martingaleDelta p ε z| ≤ B₃ :=
      (hΔ_sup z hzK).trans (le_max_left _ _)
    let C_fac : ℝ := Real.exp (martingaleScaledDelta c p ε z * Real.log (n : ℝ) + B₁ + B₃ * B₂)
    have hpt : ∀ ω : Ω,
        ((T n ω).profileLaplace f (w_z : ℂ)).re / ‖normProd f c T n ω z‖ ^ p ≤
          C_fac * (profileMartingale f c T n ω (w_z : ℂ)).re := fun ω ↦ by
      obtain ⟨r_ω, hr_ω, hrat_eq⟩ := hratio T ω hn z hzK
      have hfact : ((T n ω).profileLaplace f (w_z : ℂ)).re / ‖normProd f c T n ω z‖ ^ p =
          ((normProd f c T n ω (w_z : ℂ)).re / ‖normProd f c T n ω z‖ ^ p) *
            (profileMartingale f c T n ω (w_z : ℂ)).re := by
        rw [profileMartingale_ofReal_re]
        have hne := (normProd_real_pos hf.pos c T n ω w_z).ne'
        field_simp [hne]
      rw [hfact, hrat_eq]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
        (profileMartingale_real_pos hf.pos c T n ω w_z).le
      have hmul_h := mul_invWeightSum_le_scaledDelta (martingaleDelta p ε z) T hn (hlog_h T hn ω)
      have hr_le : r_ω ≤ B₁ := (le_abs_self r_ω).trans hr_ω
      have hB_prod : |martingaleDelta p ε z| * B₂ ≤ B₃ * B₂ :=
        mul_le_mul_of_nonneg_right hΔ_le hB₂0
      dsimp only [C_fac, w_z, martingaleDelta, martingaleScaledDelta] at hB_prod hmul_h ⊢
      linarith
    have hint_lhs : Integrable (fun ω ↦
        ((T n ω).profileLaplace f (w_z : ℂ)).re / ‖normProd f c T n ω z‖ ^ p) P := by
      have hsm : StronglyMeasurable (fun ω ↦
          ((T n ω).profileLaplace f (w_z : ℂ)).re / ‖normProd f c T n ω z‖ ^ p) :=
        (Complex.continuous_re.comp_stronglyMeasurable
          ((hT.stronglyMeasurable_profileLaplace_filtration n (w_z : ℂ)).mono
            ((treeFiltration T).le n))).div
          (((hT.measurable_normProd_filtration c n z).mono
            ((treeFiltration T).le n) le_rfl).norm.pow_const p).stronglyMeasurable
      let Lsup : ℝ := Finset.univ.sup' Finset.univ_nonempty fun t : RecursiveTree n ↦
        ‖(t.profileLaplace f (w_z : ℂ)).re‖
      refine (MemLp.of_bound hsm.aestronglyMeasurable
        (Lsup / ((1 - Real.exp (z.re - 2)) ^ (n - baseStep c)) ^ p)
        (Filter.Eventually.of_forall fun ω ↦ ?_)).integrable le_rfl
      obtain ⟨hCp, hCle, _⟩ := normProd_norm_bounds hf T n ω hz_E'
      have hnum : ‖(T n ω).profileLaplace f (w_z : ℂ) |>.re‖ ≤ Lsup :=
        Finset.le_sup' (fun t : RecursiveTree n ↦ ‖(t.profileLaplace f (w_z : ℂ)).re‖)
          (Finset.mem_univ (T n ω))
      rw [norm_div, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
      exact div_le_div₀ ((norm_nonneg _).trans hnum) hnum
        (Real.rpow_pos_of_pos hCp p)
        (Real.rpow_le_rpow hCp.le hCle (zero_lt_one.trans hp.1).le)
    have hint_M : Integrable (fun ω ↦ (profileMartingale f c T n ω (w_z : ℂ)).re) P :=
      Complex.reCLM.integrable_comp (hT.integrable_profileMartingale hf n hw_E')
    have hint_M0 : Integrable (fun ω ↦ (profileMartingale f c T n₀ ω (w_z : ℂ)).re) P :=
      Complex.reCLM.integrable_comp (hT.integrable_profileMartingale hf n₀ hw_E')
    have hE_eq : ∫ ω, (profileMartingale f c T n ω (w_z : ℂ)).re ∂P =
        ∫ ω, (profileMartingale f c T n₀ ω (w_z : ℂ)).re ∂P := by
      have h := congrArg Complex.re (hT.integral_profileMartingale hf hw_E' hn)
      rwa [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm
          (hT.integrable_profileMartingale hf n hw_E'),
        ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm
          (hT.integrable_profileMartingale hf n₀ hw_E')] at h
    have hE0_le : ∫ ω, (profileMartingale f c T n₀ ω (w_z : ℂ)).re ∂P ≤ L_max := by
      calc ∫ ω, (profileMartingale f c T n₀ ω (w_z : ℂ)).re ∂P
          ≤ ∫ _ω, L_max ∂P := by
            refine integral_mono hint_M0 (integrable_const L_max) fun ω ↦ ?_
            rw [profileMartingale_baseStep, RecursiveTree.profileLaplace_ofReal_re]
            refine (Finset.sum_le_sum fun v _ ↦ Real.exp_le_exp.mpr ?_).trans
              (Finset.le_sup' (fun t : RecursiveTree n₀ ↦
                ∑ v : Fin (n₀ + 1), Real.exp (2 * (t.depth v : ℝ) - logWeightSum f (t.depth v)))
                (Finset.mem_univ (T n₀ ω)))
            nlinarith [hw_lt2, show (0 : ℝ) ≤ (T n₀ ω).depth v from Nat.cast_nonneg _]
        _ = L_max := by simp
    calc ∫ ω, ((T n ω).profileLaplace f (w_z : ℂ)).re / ‖normProd f c T n ω z‖ ^ p ∂P
        ≤ ∫ ω, C_fac * (profileMartingale f c T n ω (w_z : ℂ)).re ∂P :=
          integral_mono hint_lhs (hint_M.const_mul C_fac) hpt
      _ = C_fac * ∫ ω, (profileMartingale f c T n₀ ω (w_z : ℂ)).re ∂P := by
          rw [integral_const_mul, hE_eq]
      _ ≤ C_fac * L_max := mul_le_mul_of_nonneg_left hE0_le (by dsimp only [C_fac]; positivity)
      _ = Real.exp (martingaleScaledDelta c p ε z * Real.log (n : ℝ) +
            (B₁ + B₃ * B₂ + Real.log L_max)) := by
          dsimp only [C_fac]
          conv_lhs => rw [← Real.exp_log hL_pos]
          rw [← Real.exp_add]
          congr 1; ring

/-! ### Conditional increment estimates, Biggins' inequality, and repaired Proposition 3.2 -/

section MartingaleIncrements

private lemma half_le_norm_one_add_cexp_div_totalWeight {f : ℕ → ℝ} {c : ℝ}
    (hf : IsBoundedWeight f c) {z : ℂ} (hz : z ∈ halfPlaneE) {n : ℕ} (hn : baseStep c ≤ n)
    (t : RecursiveTree n) :
    (1 / 2 : ℝ) ≤ ‖1 + Complex.exp z / (t.totalWeight f : ℂ)‖ := by
  have hZ : Real.exp 2 < t.totalWeight f := hf.exp_two_lt_totalWeight hn t
  have hZpos : 0 < t.totalWeight f := (Real.exp_pos 2).trans hZ
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); norm_num at this; exact this
  have hw_le : ‖Complex.exp z / (t.totalWeight f : ℂ)‖ ≤ 1 / 2 := by
    rw [norm_div, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg hZpos.le]
    have h1 : Real.exp z.re ≤ Real.exp 1 := Real.exp_le_exp.mpr (mem_halfPlaneE.mp hz).le
    have h2 : 2 * Real.exp 1 ≤ Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by ring, Real.exp_add]; nlinarith [Real.exp_pos 1]
    rw [div_le_iff₀ hZpos]; linarith
  have hsub := norm_sub_norm_le (1 : ℂ) (-Complex.exp z / (t.totalWeight f : ℂ))
  simp only [sub_neg_eq_add, norm_one, neg_div, norm_neg] at hsub
  linarith

/-- Conditional one-step $L^p$ martingale increment inequality (Eq. (3.5),
`\label{eq majoration moment conditionnel increment}`): for $p \in (1, 2)$ and
$\varepsilon \in (0, 2 - p)$, there exist deterministic constants $C_1, C_2 > 0$ such that for all
$n \ge n_0$ and $z \in \mathcal{E}$,
$\mathbb{E}[|M_{n+1}(z) - M_n(z)|^p \mid \mathcal{F}_n] \le C_1 n^{-p} |M_n(z)|^p +
C_2 n^{-1} \mathcal{L}_n(p \mathrm{Re}(z) + (p - 1)\varepsilon) / |C_n(z)|^p$ a.s. -/
theorem IsDepthWeightedTreeProcess.condExp_profileMartingale_succ_sub_rpow_le
    {f : ℕ → ℝ} {c : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : (k : ℕ) → Ω → RecursiveTree k} (hT : IsDepthWeightedTreeProcess f P T)
    (hf : IsBoundedWeight f c) (h_erg : HasErgodicLogWeight f 0)
    {p : ℝ} (hp : p ∈ Set.Ioo (1 : ℝ) 2) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (2 - p)) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ {n : ℕ}, baseStep c ≤ n → ∀ {z : ℂ}, z ∈ halfPlaneE →
      P[fun ω ↦ ‖profileMartingale f c T (n + 1) ω z - profileMartingale f c T n ω z‖ ^ p |
          treeFiltration T n] ≤ᵐ[P]
        fun ω ↦ C₁ * (1 / (n : ℝ) ^ p) * ‖profileMartingale f c T n ω z‖ ^ p +
          C₂ * (1 / (n : ℝ)) *
            (((T n ω).profileLaplace f ((p * z.re + (p - 1) * ε : ℝ) : ℂ)).re /
              ‖normProd f c T n ω z‖ ^ p) := by
  have hc : 0 < c := (isBoundedWeight_iff.mp hf).1
  have hp0 : 0 < p := zero_lt_one.trans hp.1
  have hp1 : 0 < p - 1 := sub_pos.mpr hp.1
  obtain ⟨C_e, hCe_ge1, hCe⟩ := h_erg.exp_neg_logWeightSum_bounds hε.1
  have hCe_pos : 0 < C_e := zero_lt_one.trans_le hCe_ge1
  let C₁ : ℝ := (2 : ℝ) ^ p * (2 * Real.exp 1 / c) ^ p
  let C₂ : ℝ := (4 : ℝ) ^ p * (Real.exp 2 / c) * C_e ^ (p - 1) * Real.exp ((p - 1) * ε)
  refine ⟨C₁, by positivity, C₂, by positivity, fun {n} hn {z} hz ↦ ?_⟩
  have hz' : z ∈ halfPlaneEPrime := halfPlaneE_subset_halfPlaneEPrime hz
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le (by omega)
    ((hf.eight_le_baseStep).trans hn))
  let U : Ω → ℝ := fun ω ↦ (2 : ℝ) ^ p *
    ‖normProd f c T n ω z / normProd f c T (n + 1) ω z - 1‖ ^ p *
      ‖profileMartingale f c T n ω z‖ ^ p
  let Φ : RecursiveTree (n + 1) → ℝ := fun t' ↦
    Real.exp (p * z.re * (t'.depth (Fin.last (n + 1)) : ℝ) -
      p * logWeightSum f (t'.depth (Fin.last (n + 1))))
  let W_inv : Ω → ℝ := fun ω ↦ (2 : ℝ) ^ p / ‖normProd f c T (n + 1) ω z‖ ^ p
  have hpt_decomp : ∀ ω : Ω,
      ‖profileMartingale f c T (n + 1) ω z - profileMartingale f c T n ω z‖ ^ p ≤
        U ω + W_inv ω * Φ (T (n + 1) ω) := fun ω ↦ by
    have ht_eq : T (n + 1) ω = (T n ω).attach (T (n + 1) ω).attachedParent := by
      conv_lhs => rw [← (T (n + 1) ω).attach_init_attachedParent, hT.init_succ n ω]
    have hd_eq : (T (n + 1) ω).depth (Fin.last (n + 1)) =
        (T n ω).depth (T (n + 1) ω).attachedParent + 1 := by
      conv_lhs => rw [ht_eq, RecursiveTree.depth_attach_last]
    have hL_succ : (T (n + 1) ω).profileLaplace f z = (T n ω).profileLaplace f z +
        Complex.exp (z * (((T (n + 1) ω).depth (Fin.last (n + 1)) : ℕ) : ℂ) -
          (logWeightSum f ((T (n + 1) ω).depth (Fin.last (n + 1))) : ℂ)) := by
      conv_lhs => rw [ht_eq, RecursiveTree.profileLaplace_attach]
      rw [hd_eq]
    have hC_ne := normProd_ne_zero hf T n ω hz'
    have hC1_ne := normProd_ne_zero hf T (n + 1) ω hz'
    let A_step : ℂ := (normProd f c T n ω z / normProd f c T (n + 1) ω z - 1) *
      profileMartingale f c T n ω z
    let B_step : ℂ := (normProd f c T (n + 1) ω z)⁻¹ *
      Complex.exp (z * (((T (n + 1) ω).depth (Fin.last (n + 1)) : ℕ) : ℂ) -
        (logWeightSum f ((T (n + 1) ω).depth (Fin.last (n + 1))) : ℂ))
    have hsub_eq : profileMartingale f c T (n + 1) ω z - profileMartingale f c T n ω z =
        A_step + B_step := by
      dsimp only [A_step, B_step]
      rw [profileMartingale_def, profileMartingale_def, hL_succ]
      field_simp [hC_ne, hC1_ne]; ring
    rw [hsub_eq]
    have htri := (Real.rpow_le_rpow (norm_nonneg (A_step + B_step))
      (norm_add_le A_step B_step) hp0.le).trans
      (rpow_add_le_two_rpow_mul (norm_nonneg A_step) (norm_nonneg B_step) hp0)
    refine htri.trans_eq ?_
    dsimp only [A_step, B_step]
    rw [mul_add, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _), ← mul_assoc,
      norm_mul, norm_inv, Real.mul_rpow (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _),
      Real.inv_rpow (norm_nonneg _), Complex.norm_exp, ← Real.exp_mul, ← mul_assoc]
    refine congrArg (U ω + ·) (congrArg₂ (· * ·) ?_ ?_)
    · dsimp only [W_inv]; ring
    · dsimp only [Φ]; refine congrArg Real.exp ?_
      simp [Complex.sub_re, Complex.mul_re]
      ring
  have hU_meas : Measurable[treeFiltration T n] U := by
    dsimp only [U]
    have hm1 : Measurable[treeFiltration T n]
        (fun ω ↦ ‖normProd f c T n ω z / normProd f c T (n + 1) ω z - 1‖) :=
      continuous_norm.measurable.comp
        (((hT.measurable_normProd_filtration c n z).div
          (hT.measurable_normProd_succ_filtration c n z)).sub measurable_const)
    have hm2 : Measurable[treeFiltration T n] (fun ω ↦ ‖profileMartingale f c T n ω z‖) :=
      continuous_norm.measurable.comp (hT.measurable_profileMartingale_filtration c n z)
    exact (measurable_const.mul (hm1.pow_const p)).mul (hm2.pow_const p)
  have hU_sm : StronglyMeasurable[treeFiltration T n] U := hU_meas.stronglyMeasurable
  have hWinv_meas : Measurable[treeFiltration T n] W_inv := by
    dsimp only [W_inv]
    exact measurable_const.div
      ((continuous_norm.measurable.comp
        (hT.measurable_normProd_succ_filtration c n z)).pow_const p)
  have hWinv_sm : StronglyMeasurable[treeFiltration T n] W_inv := hWinv_meas.stronglyMeasurable
  have hint_lhs : Integrable
      (fun ω ↦ ‖profileMartingale f c T (n + 1) ω z - profileMartingale f c T n ω z‖ ^ p) P := by
    have hlp := (hT.memLp_profileMartingale hf (n + 1) hz' (ENNReal.ofReal p)).sub
      (hT.memLp_profileMartingale hf n hz' (ENNReal.ofReal p))
    refine ⟨(hlp.aestronglyMeasurable.norm.aemeasurable.pow_const p).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have hlt := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_pos.mpr hp0).ne'
      ENNReal.ofReal_ne_top hlp.aestronglyMeasurable).mp hlp.eLpNorm_lt_top
    rw [ENNReal.toReal_ofReal hp0.le] at hlt
    refine hlt.trans_eq' (lintegral_congr fun ω ↦ ?_)
    simp only [Pi.sub_apply]
    rw [Real.eNorm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le, ofReal_norm]
  have hint_U : Integrable U P := by
    refine (MemLp.of_bound (hU_sm.mono ((treeFiltration T).le n)).aestronglyMeasurable
      (Finset.univ.sup' Finset.univ_nonempty fun t' : RecursiveTree (n + 1) ↦
        (2 : ℝ) ^ p * (2 * Real.exp 1 / c) ^ p *
          (‖t'.init.profileLaplace f z‖ / (1 - Real.exp (z.re - 2)) ^ (n - baseStep c)) ^ p)
      (Filter.Eventually.of_forall fun ω ↦ ?_)).integrable le_rfl
    have hquot : ‖normProd f c T n ω z / normProd f c T (n + 1) ω z - 1‖ ≤
        2 * Real.exp 1 / c := by
      rw [normProd_succ f c T hn ω z]
      have hC_ne := normProd_ne_zero hf T n ω hz'
      have hfac_ne := one_add_cexp_div_totalWeight_ne_zero hf hz' hn (T n ω)
      have hrew : normProd f c T n ω z /
          (normProd f c T n ω z * (1 + Complex.exp z / ((T n ω).totalWeight f : ℂ))) - 1 =
          -(Complex.exp z / ((T n ω).totalWeight f : ℂ)) /
            (1 + Complex.exp z / ((T n ω).totalWeight f : ℂ)) := by
        field_simp [hC_ne, hfac_ne]; ring
      rw [hrew, norm_div, norm_neg, norm_div, Complex.norm_exp, Complex.norm_real,
        Real.norm_of_nonneg ((T n ω).totalWeight_pos hf.pos).le]
      have hhalf := half_le_norm_one_add_cexp_div_totalWeight hf hz hn (T n ω)
      have hZ_lb : c * 1 ≤ (T n ω).totalWeight f := by
        linarith [(hf.totalWeight_bounds (T n ω)).1, show (0 : ℝ) ≤ n * c by positivity]
      calc (Real.exp z.re / (T n ω).totalWeight f) /
              ‖1 + Complex.exp z / ((T n ω).totalWeight f : ℂ)‖
          ≤ (Real.exp 1 / c) / (1 / 2) :=
            div_le_div₀ (by positivity)
              (div_le_div₀ (Real.exp_pos 1).le
                (Real.exp_le_exp.mpr (mem_halfPlaneE.mp hz).le) hc (by linarith))
              (by norm_num) hhalf
        _ = 2 * Real.exp 1 / c := by ring
    obtain ⟨hCp, hCle, _⟩ := normProd_norm_bounds hf T n ω hz'
    rw [Real.norm_of_nonneg (by dsimp only [U]; positivity)]
    have hM_le : ‖profileMartingale f c T n ω z‖ ≤
        ‖(T (n + 1) ω).init.profileLaplace f z‖ / (1 - Real.exp (z.re - 2)) ^ (n - baseStep c) := by
      rw [hT.init_succ n ω, profileMartingale_def, norm_div]
      exact div_le_div_of_nonneg_left (norm_nonneg _) hCp hCle
    calc U ω ≤ (2 : ℝ) ^ p * (2 * Real.exp 1 / c) ^ p *
          (‖(T (n + 1) ω).init.profileLaplace f z‖ /
            (1 - Real.exp (z.re - 2)) ^ (n - baseStep c)) ^ p := by
          dsimp only [U]
          exact mul_le_mul (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (norm_nonneg _) hquot hp0.le) (by positivity))
            (Real.rpow_le_rpow (norm_nonneg _) hM_le hp0.le) (by positivity) (by positivity)
      _ ≤ _ := Finset.le_sup' (fun t' : RecursiveTree (n + 1) ↦
          (2 : ℝ) ^ p * (2 * Real.exp 1 / c) ^ p *
            (‖t'.init.profileLaplace f z‖ / (1 - Real.exp (z.re - 2)) ^ (n - baseStep c)) ^ p)
          (Finset.mem_univ (T (n + 1) ω))
  have hint_Phi : Integrable (fun ω ↦ Φ (T (n + 1) ω)) P :=
    (MemLp.of_bound ((StronglyMeasurable.of_discrete (f := Φ)).comp_measurable
      (hT.measurable_tree (n + 1))).aestronglyMeasurable
      (Finset.univ.sup' Finset.univ_nonempty fun t' : RecursiveTree (n + 1) ↦ ‖Φ t'‖)
      (Filter.Eventually.of_forall fun ω ↦
        Finset.le_sup' (fun t' : RecursiveTree (n + 1) ↦ ‖Φ t'‖)
          (Finset.mem_univ (T (n + 1) ω)))).integrable le_rfl
  have hint_WPhi : Integrable (fun ω ↦ W_inv ω * Φ (T (n + 1) ω)) P := by
    let Cinf1 : ℝ := (1 - Real.exp (z.re - 2)) ^ (n + 1 - baseStep c)
    let Φ_sup : ℝ := Finset.univ.sup' Finset.univ_nonempty fun t' : RecursiveTree (n + 1) ↦ ‖Φ t'‖
    refine (MemLp.of_bound
      ((hWinv_sm.mono ((treeFiltration T).le n)).aestronglyMeasurable.mul
        hint_Phi.aestronglyMeasurable)
      (((2 : ℝ) ^ p / Cinf1 ^ p) * Φ_sup)
      (Filter.Eventually.of_forall fun ω ↦ ?_)).integrable le_rfl
    obtain ⟨hCp1, hCle1, _⟩ := normProd_norm_bounds hf T (n + 1) ω hz'
    simp only [Pi.mul_apply]
    rw [norm_mul, Real.norm_of_nonneg (by dsimp only [W_inv]; positivity)]
    exact mul_le_mul
      (div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hCp1 p)
        (Real.rpow_le_rpow hCp1.le hCle1 hp0.le))
      (Finset.le_sup' (fun t' : RecursiveTree (n + 1) ↦ ‖Φ t'‖) (Finset.mem_univ (T (n + 1) ω)))
      (norm_nonneg _) (by positivity)
  have hmono := condExp_mono (m := treeFiltration T n) hint_lhs (hint_U.add hint_WPhi)
    (Filter.Eventually.of_forall hpt_decomp)
  have hU_ce : P[U | treeFiltration T n] = U :=
    condExp_of_stronglyMeasurable ((treeFiltration T).le n) hU_sm hint_U
  have hpull_W := condExp_bilin_of_stronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℝ)
    hWinv_sm hint_WPhi hint_Phi
  simp only [ContinuousLinearMap.mul_apply'] at hpull_W
  filter_upwards [hmono, condExp_add hint_U hint_WPhi (treeFiltration T n), hpull_W,
    hT.condExp_step_real Φ] with ω hm ha hpW hstep
  rw [ha, Pi.add_apply, hU_ce, hpW, hstep] at hm
  refine hm.trans (add_le_add ?_ ?_)
  · dsimp only [U, C₁]
    have hquot : ‖normProd f c T n ω z / normProd f c T (n + 1) ω z - 1‖ ≤
        (2 * Real.exp 1 / c) * (1 / (n : ℝ)) := by
      rw [normProd_succ f c T hn ω z]
      have hC_ne := normProd_ne_zero hf T n ω hz'
      have hfac_ne := one_add_cexp_div_totalWeight_ne_zero hf hz' hn (T n ω)
      have hrew : normProd f c T n ω z /
          (normProd f c T n ω z * (1 + Complex.exp z / ((T n ω).totalWeight f : ℂ))) - 1 =
          -(Complex.exp z / ((T n ω).totalWeight f : ℂ)) /
            (1 + Complex.exp z / ((T n ω).totalWeight f : ℂ)) := by
        field_simp [hC_ne, hfac_ne]; ring
      rw [hrew, norm_div, norm_neg, norm_div, Complex.norm_exp, Complex.norm_real,
        Real.norm_of_nonneg ((T n ω).totalWeight_pos hf.pos).le]
      have hhalf := half_le_norm_one_add_cexp_div_totalWeight hf hz hn (T n ω)
      have hZ_lb : c * (n : ℝ) ≤ (T n ω).totalWeight f := by
        linarith [(hf.totalWeight_bounds (T n ω)).1]
      calc (Real.exp z.re / (T n ω).totalWeight f) /
              ‖1 + Complex.exp z / ((T n ω).totalWeight f : ℂ)‖
          ≤ (Real.exp 1 / (c * (n : ℝ))) / (1 / 2) :=
            div_le_div₀ (by positivity)
              (div_le_div₀ (Real.exp_pos 1).le
                (Real.exp_le_exp.mpr (mem_halfPlaneE.mp hz).le) (by positivity) hZ_lb)
              (by norm_num) hhalf
        _ = (2 * Real.exp 1 / c) * (1 / (n : ℝ)) := by field_simp [hc.ne', hn_pos.ne']
    have hrpow_q : ‖normProd f c T n ω z / normProd f c T (n + 1) ω z - 1‖ ^ p ≤
        (2 * Real.exp 1 / c) ^ p * (1 / (n : ℝ) ^ p) := by
      calc ‖normProd f c T n ω z / normProd f c T (n + 1) ω z - 1‖ ^ p
          ≤ ((2 * Real.exp 1 / c) * (1 / (n : ℝ))) ^ p :=
            Real.rpow_le_rpow (norm_nonneg _) hquot hp0.le
        _ = (2 * Real.exp 1 / c) ^ p * (1 / (n : ℝ) ^ p) := by
            rw [Real.mul_rpow (by positivity) (by positivity),
              Real.div_rpow zero_le_one hn_pos.le, Real.one_rpow]
    calc (2 : ℝ) ^ p * ‖normProd f c T n ω z / normProd f c T (n + 1) ω z - 1‖ ^ p *
            ‖profileMartingale f c T n ω z‖ ^ p
        ≤ (2 : ℝ) ^ p * ((2 * Real.exp 1 / c) ^ p * (1 / (n : ℝ) ^ p)) *
            ‖profileMartingale f c T n ω z‖ ^ p :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow_q (by positivity))
            (by positivity)
      _ = (2 : ℝ) ^ p * (2 * Real.exp 1 / c) ^ p * (1 / (n : ℝ) ^ p) *
            ‖profileMartingale f c T n ω z‖ ^ p := by ring
  · dsimp only [W_inv, Φ, C₂]
    have hC1_lb : (1 / 2) * ‖normProd f c T n ω z‖ ≤ ‖normProd f c T (n + 1) ω z‖ := by
      rw [normProd_succ f c T hn ω z, norm_mul, mul_comm ‖normProd f c T n ω z‖]
      exact mul_le_mul_of_nonneg_right
        (half_le_norm_one_add_cexp_div_totalWeight hf hz hn (T n ω)) (norm_nonneg _)
    have hC_pos : 0 < ‖normProd f c T n ω z‖ :=
      norm_pos_iff.mpr (normProd_ne_zero hf T n ω hz')
    have hWinv_le : (2 : ℝ) ^ p / ‖normProd f c T (n + 1) ω z‖ ^ p ≤
        (4 : ℝ) ^ p / ‖normProd f c T n ω z‖ ^ p := by
      have h1 : ((1 / 2 : ℝ) * ‖normProd f c T n ω z‖) ^ p ≤ ‖normProd f c T (n + 1) ω z‖ ^ p :=
        Real.rpow_le_rpow (by positivity) hC1_lb hp0.le
      calc (2 : ℝ) ^ p / ‖normProd f c T (n + 1) ω z‖ ^ p
          ≤ (2 : ℝ) ^ p / ((1 / 2 : ℝ) * ‖normProd f c T n ω z‖) ^ p :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) h1
        _ = (4 : ℝ) ^ p / ‖normProd f c T n ω z‖ ^ p := by
            rw [Real.mul_rpow (by norm_num) hC_pos.le, div_mul_eq_div_div,
              Real.div_rpow zero_le_one zero_le_two, Real.one_rpow, div_div_eq_mul_div,
              ← Real.mul_rpow zero_le_two zero_le_two]
            norm_num
    have hsum_le : ∑ v : Fin (n + 1),
        (f ((T n ω).depth v) / (T n ω).totalWeight f) *
          Real.exp (p * z.re * (((T n ω).attach v).depth (Fin.last (n + 1)) : ℝ) -
            p * logWeightSum f (((T n ω).attach v).depth (Fin.last (n + 1)))) ≤
        ((Real.exp 2 / c) * C_e ^ (p - 1) * Real.exp ((p - 1) * ε) * (1 / (n : ℝ))) *
          ((T n ω).profileLaplace f ((p * z.re + (p - 1) * ε : ℝ) : ℂ)).re := by
      rw [RecursiveTree.profileLaplace_ofReal_re, Finset.mul_sum]
      refine Finset.sum_le_sum fun v _ ↦ ?_
      rw [RecursiveTree.depth_attach_last]
      set d := (T n ω).depth v
      have hfd : 0 < f d := hf.pos d
      have hZ_lb : c * (n : ℝ) ≤ (T n ω).totalWeight f := by
        linarith [(hf.totalWeight_bounds (T n ω)).1]
      have hinvZ : 1 / (T n ω).totalWeight f ≤ (1 / c) * (1 / (n : ℝ)) := by
        have := one_div_le_one_div_of_le (mul_pos hc hn_pos) hZ_lb
        rwa [← one_div_mul_one_div] at this
      have hexp_pz : Real.exp (p * z.re) ≤ Real.exp 2 :=
        Real.exp_le_exp.mpr (by nlinarith [mem_halfPlaneE.mp hz, hp.1, hp.2])
      have hexp_S : f d * Real.exp (p * z.re * ((d + 1 : ℕ) : ℝ) - p * logWeightSum f (d + 1)) =
          Real.exp (p * z.re) * (Real.exp (-logWeightSum f (d + 1))) ^ (p - 1) *
            Real.exp (p * z.re * (d : ℝ) - logWeightSum f d) := by
        rw [← Real.exp_log hfd, ← Real.exp_add, ← Real.exp_mul, ← Real.exp_add, ← Real.exp_add,
          logWeightSum_succ, Nat.cast_add, Nat.cast_one]
        congr 1; ring
      have hb_S : (Real.exp (-logWeightSum f (d + 1))) ^ (p - 1) ≤
          C_e ^ (p - 1) * Real.exp ((p - 1) * ε) * Real.exp ((p - 1) * ε * (d : ℝ)) := by
        calc (Real.exp (-logWeightSum f (d + 1))) ^ (p - 1)
            ≤ (C_e * Real.exp (ε * ((d + 1 : ℕ) : ℝ))) ^ (p - 1) :=
              Real.rpow_le_rpow (Real.exp_pos _).le (hCe (d + 1)).2 hp1.le
          _ = C_e ^ (p - 1) * Real.exp ((p - 1) * ε) * Real.exp ((p - 1) * ε * (d : ℝ)) := by
              rw [Real.mul_rpow hCe_pos.le (Real.exp_pos _).le, ← Real.exp_mul,
                Nat.cast_add, Nat.cast_one,
                show ε * ((d : ℝ) + 1) * (p - 1) = (p - 1) * ε + (p - 1) * ε * (d : ℝ) by ring,
                Real.exp_add, ← mul_assoc]
      rw [div_eq_mul_one_div, mul_right_comm, hexp_S]
      have hnn_inv : 0 ≤ 1 / (T n ω).totalWeight f :=
        one_div_nonneg.mpr ((T n ω).totalWeight_pos hf.pos).le
      calc (Real.exp (p * z.re) * (Real.exp (-logWeightSum f (d + 1))) ^ (p - 1) *
              Real.exp (p * z.re * (d : ℝ) - logWeightSum f d)) * (1 / (T n ω).totalWeight f)
          ≤ (Real.exp 2 * (C_e ^ (p - 1) * Real.exp ((p - 1) * ε) *
                Real.exp ((p - 1) * ε * (d : ℝ))) *
              Real.exp (p * z.re * (d : ℝ) - logWeightSum f d)) * ((1 / c) * (1 / (n : ℝ))) :=
            mul_le_mul
              (mul_le_mul_of_nonneg_right
                (mul_le_mul hexp_pz hb_S (by positivity) (Real.exp_pos 2).le)
                (Real.exp_pos _).le)
              hinvZ hnn_inv (by positivity)
        _ = (Real.exp 2 / c * C_e ^ (p - 1) * Real.exp ((p - 1) * ε) * (1 / (n : ℝ))) *
              Real.exp ((p * z.re + (p - 1) * ε) * (d : ℝ) - logWeightSum f d) := by
            have hmerge : Real.exp ((p - 1) * ε * (d : ℝ)) *
                Real.exp (p * z.re * (d : ℝ) - logWeightSum f d) =
                Real.exp ((p * z.re + (p - 1) * ε) * (d : ℝ) - logWeightSum f d) := by
              rw [← Real.exp_add]; congr 1; ring
            calc _ = (Real.exp 2 * (1 / c) * C_e ^ (p - 1) * Real.exp ((p - 1) * ε) *
                  (1 / (n : ℝ))) * (Real.exp ((p - 1) * ε * (d : ℝ)) *
                    Real.exp (p * z.re * (d : ℝ) - logWeightSum f d)) := by ring
              _ = _ := by rw [hmerge]; ring
    calc ((2 : ℝ) ^ p / ‖normProd f c T (n + 1) ω z‖ ^ p) * _
        ≤ ((4 : ℝ) ^ p / ‖normProd f c T n ω z‖ ^ p) *
            (((Real.exp 2 / c) * C_e ^ (p - 1) * Real.exp ((p - 1) * ε) * (1 / (n : ℝ))) *
              ((T n ω).profileLaplace f ((p * z.re + (p - 1) * ε : ℝ) : ℂ)).re) :=
          mul_le_mul hWinv_le hsum_le
            (Finset.sum_nonneg fun v _ ↦ mul_nonneg (div_nonneg (hf.pos _).le
              ((T n ω).totalWeight_pos hf.pos).le) (Real.exp_pos _).le)
            (by positivity)
      _ = _ := by ring

/-- Single-term conditional one-step $L^p$ increment bound combining Eq. (3.5) with Lemma 3.1:
$\mathbb{E}[|M_{n+1}(z) - M_n(z)|^p \mid \mathcal{F}_n] \le
(C / n) \mathcal{L}_n(p \mathrm{Re}(z) + (p - 1)\varepsilon) / |C_n(z)|^p$ a.s. -/
theorem IsDepthWeightedTreeProcess.condExp_profileMartingale_succ_sub_rpow_le_profileLaplace
    {f : ℕ → ℝ} {c : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : (k : ℕ) → Ω → RecursiveTree k} (hT : IsDepthWeightedTreeProcess f P T)
    (hf : IsBoundedWeight f c) (h_erg : HasErgodicLogWeight f 0)
    {p : ℝ} (hp : p ∈ Set.Ioo (1 : ℝ) 2) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (2 - p)) :
    ∃ C > 0, ∀ {n : ℕ}, baseStep c ≤ n → ∀ {z : ℂ}, z ∈ halfPlaneE →
      P[fun ω ↦ ‖profileMartingale f c T (n + 1) ω z - profileMartingale f c T n ω z‖ ^ p |
          treeFiltration T n] ≤ᵐ[P]
        fun ω ↦ (C / (n : ℝ)) *
          (((T n ω).profileLaplace f ((p * z.re + (p - 1) * ε : ℝ) : ℂ)).re /
            ‖normProd f c T n ω z‖ ^ p) := by
  obtain ⟨C₁, hC₁, C₂, hC₂, hcond⟩ :=
    hT.condExp_profileMartingale_succ_sub_rpow_le hf h_erg hp hε
  obtain ⟨C_ε, hCε, hM_bd⟩ := norm_profileMartingale_rpow_le hf h_erg hp hε
  refine ⟨C₁ * C_ε + C₂, by positivity, fun {n} hn {z} hz ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le (by omega)
    ((hf.eight_le_baseStep).trans hn))
  filter_upwards [hcond hn hz] with ω hω
  have h1 := hM_bd T hn ω hz
  have hnp : (1 / (n : ℝ) ^ p) * (n : ℝ) ^ (p - 1) = 1 / (n : ℝ) := by
    rw [one_div, ← Real.rpow_neg hn_pos.le, ← Real.rpow_add hn_pos,
      show -p + (p - 1) = -1 by ring, Real.rpow_neg_one, one_div]
  calc P[fun ω' ↦ ‖profileMartingale f c T (n + 1) ω' z - profileMartingale f c T n ω' z‖ ^ p |
          treeFiltration T n] ω
      ≤ C₁ * (1 / (n : ℝ) ^ p) *
          (C_ε * (n : ℝ) ^ (p - 1) *
            ((T n ω).profileLaplace f ((p * z.re + (p - 1) * ε : ℝ) : ℂ)).re /
              ‖normProd f c T n ω z‖ ^ p) +
        C₂ * (1 / (n : ℝ)) *
          (((T n ω).profileLaplace f ((p * z.re + (p - 1) * ε : ℝ) : ℂ)).re /
            ‖normProd f c T n ω z‖ ^ p) :=
        hω.trans (add_le_add_left (mul_le_mul_of_nonneg_left h1 (by positivity)) _)
    _ = (C₁ * C_ε * ((1 / (n : ℝ) ^ p) * (n : ℝ) ^ (p - 1)) + C₂ * (1 / (n : ℝ))) *
          (((T n ω).profileLaplace f ((p * z.re + (p - 1) * ε : ℝ) : ℂ)).re /
            ‖normProd f c T n ω z‖ ^ p) := by ring
    _ = ((C₁ * C_ε + C₂) / (n : ℝ)) *
          (((T n ω).profileLaplace f ((p * z.re + (p - 1) * ε : ℝ) : ℂ)).re /
            ‖normProd f c T n ω z‖ ^ p) := by rw [hnp]; ring

/-- Conditional Biggins $L^p$ inequality for `profileMartingale` (Eq. (3.6),
`\label{eq lemme Biggins}`): for $p \in (1, 2]$, $z \in \mathcal{E}'$, $n \ge n_0$, and
$j \in \mathbb{N}$,
$\mathbb{E}[|M_{n+j}(z) - M_n(z)|^p \mid \mathcal{F}_n] \le
2^p \sum_{k=0}^{j-1} \mathbb{E}[|M_{n+k+1}(z) - M_{n+k}(z)|^p \mid \mathcal{F}_n]$ a.s. -/
theorem IsDepthWeightedTreeProcess.condExp_profileMartingale_add_sub_rpow_le
    {f : ℕ → ℝ} {c : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : (k : ℕ) → Ω → RecursiveTree k} (hT : IsDepthWeightedTreeProcess f P T)
    (hf : IsBoundedWeight f c) {p : ℝ} (hp₁ : 1 < p) (hp₂ : p ≤ 2)
    {z : ℂ} (hz : z ∈ halfPlaneEPrime) {n : ℕ} (hn : baseStep c ≤ n) (j : ℕ) :
    P[fun ω ↦ ‖profileMartingale f c T (n + j) ω z - profileMartingale f c T n ω z‖ ^ p |
        treeFiltration T n] ≤ᵐ[P]
      fun ω ↦ (2 : ℝ) ^ p * ∑ k ∈ Finset.range j,
        P[fun ω' ↦ ‖profileMartingale f c T (n + k + 1) ω' z -
            profileMartingale f c T (n + k) ω' z‖ ^ p | treeFiltration T n] ω := by
  refine ProbabilityTheory.condExp_complex_martingale_sub_rpow_le
    (𝒢 := treeFiltration T) (M := fun k ω ↦ profileMartingale f c T k ω z) hp₁ hp₂ n j
    (fun k _ ↦ ⟨hT.stronglyMeasurable_profileMartingale_filtration c k z,
      hT.memLp_profileMartingale hf k hz (ENNReal.ofReal p)⟩)
    fun k hk ↦ ?_
  have hsub := condExp_sub (hT.integrable_profileMartingale hf (k + 1) hz)
    (hT.integrable_profileMartingale hf k hz) (treeFiltration T k)
  have hself := condExp_of_stronglyMeasurable ((treeFiltration T).le k)
    (hT.stronglyMeasurable_profileMartingale_filtration c k z)
    (hT.integrable_profileMartingale hf k hz)
  filter_upwards [hsub, hT.condExp_profileMartingale_succ hf hz
    (hn.trans (Finset.mem_Ico.mp hk).1)] with ω h1 h2
  change (P[(fun ω ↦ profileMartingale f c T (k + 1) ω z) -
      (fun ω ↦ profileMartingale f c T k ω z) | treeFiltration T k]) ω = 0
  rw [h1, Pi.sub_apply, h2, hself]
  exact sub_self _

/-- Unconditional Biggins $L^p$ inequality for `profileMartingale` ($1 < p \le 2$). -/
theorem IsDepthWeightedTreeProcess.integral_profileMartingale_add_sub_rpow_le
    {f : ℕ → ℝ} {c : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : (k : ℕ) → Ω → RecursiveTree k} (hT : IsDepthWeightedTreeProcess f P T)
    (hf : IsBoundedWeight f c) {p : ℝ} (hp₁ : 1 < p) (hp₂ : p ≤ 2)
    {z : ℂ} (hz : z ∈ halfPlaneEPrime) {n : ℕ} (hn : baseStep c ≤ n) (j : ℕ) :
    ∫ ω, ‖profileMartingale f c T (n + j) ω z - profileMartingale f c T n ω z‖ ^ p ∂P ≤
      (2 : ℝ) ^ p * ∑ k ∈ Finset.range j,
        ∫ ω, ‖profileMartingale f c T (n + k + 1) ω z -
            profileMartingale f c T (n + k) ω z‖ ^ p ∂P := by
  refine ProbabilityTheory.integral_complex_martingale_sub_rpow_le
    (𝒢 := treeFiltration T) (M := fun k ω ↦ profileMartingale f c T k ω z) hp₁ hp₂ n j
    (fun k _ ↦ ⟨hT.stronglyMeasurable_profileMartingale_filtration c k z,
      hT.memLp_profileMartingale hf k hz (ENNReal.ofReal p)⟩)
    fun k hk ↦ ?_
  have hsub := condExp_sub (hT.integrable_profileMartingale hf (k + 1) hz)
    (hT.integrable_profileMartingale hf k hz) (treeFiltration T k)
  have hself := condExp_of_stronglyMeasurable ((treeFiltration T).le k)
    (hT.stronglyMeasurable_profileMartingale_filtration c k z)
    (hT.integrable_profileMartingale hf k hz)
  filter_upwards [hsub, hT.condExp_profileMartingale_succ hf hz
    (hn.trans (Finset.mem_Ico.mp hk).1)] with ω h1 h2
  change (P[(fun ω ↦ profileMartingale f c T (k + 1) ω z) -
      (fun ω ↦ profileMartingale f c T k ω z) | treeFiltration T k]) ω = 0
  rw [h1, Pi.sub_apply, h2, hself]
  exact sub_self _

/-- Repaired first part of Proposition 3.2 (`\label{prop controle increments martingale}`):
one-step $L^p$ increment bound
$\mathbb{E}[|M_{n+1}(z) - M_n(z)|^p] \le n^{-1} \exp(\max(c \Delta(z), \Delta(z)/c) \log n + B)$
uniformly on compact $K \subseteq \mathcal{E}$. -/
theorem IsDepthWeightedTreeProcess.integral_profileMartingale_succ_sub_rpow_le
    {f : ℕ → ℝ} {c : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : (k : ℕ) → Ω → RecursiveTree k} (hT : IsDepthWeightedTreeProcess f P T)
    (hf : IsBoundedWeight f c) (h_erg : HasErgodicLogWeight f 0)
    {K : Set ℂ} (hK : IsCompact K) (hK_sub : K ⊆ halfPlaneE)
    {p : ℝ} (hp : p ∈ Set.Ioo (1 : ℝ) 2) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (2 - p)) :
    ∃ B ≥ (0 : ℝ), ∀ {n : ℕ}, baseStep c ≤ n → ∀ z ∈ K,
      ∫ ω, ‖profileMartingale f c T (n + 1) ω z - profileMartingale f c T n ω z‖ ^ p ∂P ≤
        (1 / (n : ℝ)) * Real.exp (martingaleScaledDelta c p ε z * Real.log (n : ℝ) + B) := by
  obtain ⟨C, _, hcond⟩ :=
    hT.condExp_profileMartingale_succ_sub_rpow_le_profileLaplace hf h_erg hp hε
  obtain ⟨B₁, hB₁0, hL_int⟩ :=
    hT.integral_profileLaplace_div_normProd_rpow_le hf hK hK_sub hp hε
  let C' : ℝ := max C 1
  have hC'_ge1 : 1 ≤ C' := le_max_right _ _
  have hC'_pos : 0 < C' := zero_lt_one.trans_le hC'_ge1
  refine ⟨B₁ + Real.log C', add_nonneg hB₁0 (Real.log_nonneg hC'_ge1), fun {n} hn z hzK ↦ ?_⟩
  have hz : z ∈ halfPlaneE := hK_sub hzK
  have hz' : z ∈ halfPlaneEPrime := halfPlaneE_subset_halfPlaneEPrime hz
  set w_z : ℝ := p * z.re + (p - 1) * ε
  have hint_rhs : Integrable (fun ω ↦
      (C / (n : ℝ)) *
        (((T n ω).profileLaplace f (w_z : ℂ)).re / ‖normProd f c T n ω z‖ ^ p)) P := by
    refine Integrable.const_mul ?_ _
    have hsm : StronglyMeasurable (fun ω ↦
        ((T n ω).profileLaplace f (w_z : ℂ)).re / ‖normProd f c T n ω z‖ ^ p) :=
      (Complex.continuous_re.comp_stronglyMeasurable
        ((hT.stronglyMeasurable_profileLaplace_filtration n (w_z : ℂ)).mono
          ((treeFiltration T).le n))).div
        (((hT.measurable_normProd_filtration c n z).mono
          ((treeFiltration T).le n) le_rfl).norm.pow_const p).stronglyMeasurable
    let Lsup : ℝ := Finset.univ.sup' Finset.univ_nonempty fun t : RecursiveTree n ↦
      ‖(t.profileLaplace f (w_z : ℂ)).re‖
    refine (MemLp.of_bound hsm.aestronglyMeasurable
      (Lsup / ((1 - Real.exp (z.re - 2)) ^ (n - baseStep c)) ^ p)
      (Filter.Eventually.of_forall fun ω ↦ ?_)).integrable le_rfl
    obtain ⟨hCp, hCle, _⟩ := normProd_norm_bounds hf T n ω hz'
    have hnum : ‖(T n ω).profileLaplace f (w_z : ℂ) |>.re‖ ≤ Lsup :=
      Finset.le_sup' (fun t : RecursiveTree n ↦ ‖(t.profileLaplace f (w_z : ℂ)).re‖)
        (Finset.mem_univ (T n ω))
    rw [norm_div, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
    exact div_le_div₀ ((norm_nonneg _).trans hnum) hnum
      (Real.rpow_pos_of_pos hCp p)
      (Real.rpow_le_rpow hCp.le hCle (zero_lt_one.trans hp.1).le)
  have hmono := integral_mono_ae integrable_condExp hint_rhs (hcond hn hz)
  rw [integral_condExp ((treeFiltration T).le n), integral_const_mul] at hmono
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le (by omega)
    ((hf.eight_le_baseStep).trans hn))
  calc ∫ ω, ‖profileMartingale f c T (n + 1) ω z - profileMartingale f c T n ω z‖ ^ p ∂P
      ≤ (C / (n : ℝ)) *
          ∫ ω, ((T n ω).profileLaplace f (w_z : ℂ)).re / ‖normProd f c T n ω z‖ ^ p ∂P := hmono
    _ ≤ (C' / (n : ℝ)) * Real.exp (martingaleScaledDelta c p ε z * Real.log (n : ℝ) + B₁) :=
        mul_le_mul (div_le_div_of_nonneg_right (le_max_left _ _) hn_pos.le) (hL_int hn z hzK)
          (integral_nonneg fun ω ↦ div_nonneg ((T n ω).profileLaplace_real_pos f w_z).le
            (by positivity))
          (by positivity)
    _ = (1 / (n : ℝ)) *
          Real.exp (martingaleScaledDelta c p ε z * Real.log (n : ℝ) + (B₁ + Real.log C')) := by
        conv_lhs => rw [div_eq_mul_one_div, mul_comm C', mul_assoc, ← Real.exp_log hC'_pos]
        rw [← Real.exp_add]
        congr 2; ring

/-- Repaired second part of Proposition 3.2 (`\label{prop controle increments martingale}`):
window $L^p$ increment bound
$\max_{0 \le k \le n} \mathbb{E}[|M_{n+k}(z) - M_n(z)|^p] \le
\exp(\max(c \Delta(z), \Delta(z)/c) \log n + B)$ uniformly on compact $K \subseteq \mathcal{E}$. -/
theorem IsDepthWeightedTreeProcess.integral_profileMartingale_window_sub_rpow_le
    {f : ℕ → ℝ} {c : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : (k : ℕ) → Ω → RecursiveTree k} (hT : IsDepthWeightedTreeProcess f P T)
    (hf : IsBoundedWeight f c) (h_erg : HasErgodicLogWeight f 0)
    {K : Set ℂ} (hK : IsCompact K) (hK_sub : K ⊆ halfPlaneE)
    {p : ℝ} (hp : p ∈ Set.Ioo (1 : ℝ) 2) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (2 - p)) :
    ∃ B ≥ (0 : ℝ), ∀ {n : ℕ}, baseStep c ≤ n → ∀ k ≤ n, ∀ z ∈ K,
      ∫ ω, ‖profileMartingale f c T (n + k) ω z - profileMartingale f c T n ω z‖ ^ p ∂P ≤
        Real.exp (martingaleScaledDelta c p ε z * Real.log (n : ℝ) + B) := by
  rcases K.eq_empty_or_nonempty with rfl | _
  · exact ⟨0, le_rfl, fun _ _ _ z hz ↦ (Set.notMem_empty z hz).elim⟩
  obtain ⟨B₁, hB₁0, hstep⟩ :=
    hT.integral_profileMartingale_succ_sub_rpow_le hf h_erg hK hK_sub hp hε
  obtain ⟨S_raw, hS_raw⟩ := hK.exists_bound_of_continuousOn
    (continuous_martingaleScaledDelta c p ε).continuousOn
  let S_sup : ℝ := max S_raw 0
  have hS_nn : 0 ≤ S_sup := le_max_right _ _
  have hp0 : 0 < p := zero_lt_one.trans hp.1
  refine ⟨B₁ + S_sup * Real.log 2 + p * Real.log 2,
    add_nonneg (add_nonneg hB₁0 (mul_nonneg hS_nn (Real.log_nonneg one_le_two)))
      (mul_nonneg hp0.le (Real.log_nonneg one_le_two)),
    fun {n} hn k hkn z hzK ↦ ?_⟩
  have hz' : z ∈ halfPlaneEPrime := halfPlaneE_subset_halfPlaneEPrime (hK_sub hzK)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le (by omega)
    ((hf.eight_le_baseStep).trans hn))
  have hbig := hT.integral_profileMartingale_add_sub_rpow_le hf hp.1 hp.2.le hz' hn k
  have hterm : ∀ j ∈ Finset.range k,
      ∫ ω, ‖profileMartingale f c T (n + j + 1) ω z -
          profileMartingale f c T (n + j) ω z‖ ^ p ∂P ≤
        (1 / (n : ℝ)) * Real.exp (martingaleScaledDelta c p ε z * Real.log (n : ℝ) +
          B₁ + S_sup * Real.log 2) := fun j hj ↦ by
    have hjk : j < k := Finset.mem_range.mp hj
    have hnj_ge : baseStep c ≤ n + j := hn.trans (Nat.le_add_right n j)
    have h1 := hstep hnj_ge z hzK
    have hlog_diff : |Real.log ((n + j : ℝ)) - Real.log (n : ℝ)| ≤ Real.log 2 := by
      have hge : Real.log (n : ℝ) ≤ Real.log ((n + j : ℝ)) :=
        Real.log_le_log hn_pos (by linarith [show (0 : ℝ) ≤ j by positivity])
      have hle : Real.log ((n + j : ℝ)) ≤ Real.log (n : ℝ) + Real.log 2 := by
        rw [← Real.log_mul hn_pos.ne' two_ne_zero]
        exact Real.log_le_log (by positivity)
          (by linarith [show (j : ℝ) ≤ n from Nat.cast_le.mpr (hjk.le.trans hkn)])
      exact abs_le.mpr ⟨by linarith [Real.log_nonneg one_le_two], by linarith⟩
    have hexp_shift : martingaleScaledDelta c p ε z * Real.log (((n + j : ℕ) : ℝ)) ≤
        martingaleScaledDelta c p ε z * Real.log (n : ℝ) + S_sup * Real.log 2 := by
      rw [Nat.cast_add]
      have hprod : martingaleScaledDelta c p ε z * (Real.log ((n : ℝ) + j) - Real.log (n : ℝ)) ≤
          |martingaleScaledDelta c p ε z| * |Real.log ((n : ℝ) + j) - Real.log (n : ℝ)| := by
        rw [← abs_mul]; exact le_abs_self _
      have hS_le : |martingaleScaledDelta c p ε z| ≤ S_sup :=
        (hS_raw z hzK).trans (le_max_left _ _)
      have hmul := mul_le_mul hS_le hlog_diff (abs_nonneg _) hS_nn
      linarith
    calc ∫ ω, ‖profileMartingale f c T (n + j + 1) ω z -
            profileMartingale f c T (n + j) ω z‖ ^ p ∂P
        ≤ (1 / ((n + j : ℕ) : ℝ)) *
            Real.exp (martingaleScaledDelta c p ε z * Real.log (((n + j : ℕ) : ℝ)) + B₁) := h1
      _ ≤ (1 / (n : ℝ)) *
            Real.exp (martingaleScaledDelta c p ε z * Real.log (n : ℝ) +
              B₁ + S_sup * Real.log 2) :=
          mul_le_mul (one_div_le_one_div_of_le hn_pos (by exact_mod_cast Nat.le_add_right n j))
            (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (by positivity)
  calc ∫ ω, ‖profileMartingale f c T (n + k) ω z - profileMartingale f c T n ω z‖ ^ p ∂P
      ≤ (2 : ℝ) ^ p * ∑ j ∈ Finset.range k,
          (1 / (n : ℝ)) * Real.exp (martingaleScaledDelta c p ε z * Real.log (n : ℝ) +
            B₁ + S_sup * Real.log 2) :=
        hbig.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity))
    _ = (2 : ℝ) ^ p * ((k : ℝ) / (n : ℝ)) *
          Real.exp (martingaleScaledDelta c p ε z * Real.log (n : ℝ) +
            B₁ + S_sup * Real.log 2) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    _ ≤ (2 : ℝ) ^ p * 1 *
          Real.exp (martingaleScaledDelta c p ε z * Real.log (n : ℝ) +
            B₁ + S_sup * Real.log 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          ((div_le_one hn_pos).mpr (Nat.cast_le.mpr hkn)) (by positivity)) (Real.exp_pos _).le
    _ = Real.exp (martingaleScaledDelta c p ε z * Real.log (n : ℝ) +
          (B₁ + S_sup * Real.log 2 + p * Real.log 2)) := by
        rw [mul_one, Real.rpow_def_of_pos zero_lt_two, mul_comm (Real.log 2) p, ← Real.exp_add]
        congr 1; ring

end MartingaleIncrements

/-! ### Lemma 3.3: Sénizergues' holomorphic martingale growth and convergence lemma -/

/-- Lemma 3.3(i) (`\label{lemme 37}`, `\label{item i lemme 37}`): locally uniform almost-sure and
$L^1$ polynomial growth rate for holomorphic martingales when $\alpha > 0$ on $\mathcal{O}$. -/
theorem holomorphic_martingale_growth_lemma {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝒢 : Filtration ℕ mΩ} {𝒪 : Set ℂ}
    {M : ℕ → Ω → ℂ → ℂ} {n₀ : ℕ} {q : ℝ} {α δ : ℂ → ℝ} (hn₀ : 1 ≤ n₀) (h𝒪 : IsOpen 𝒪)
    (hHol : ∀ n ≥ n₀, ∀ ω, DifferentiableOn ℂ (M n ω) 𝒪)
    (hMeas : ∀ z ∈ 𝒪, ∀ n ≥ n₀, StronglyMeasurable[𝒢 n] (fun ω ↦ M n ω z))
    (hLp : ∀ z ∈ 𝒪, ∀ n ≥ n₀, MemLp (fun ω ↦ M n ω z) (ENNReal.ofReal q) P)
    (hMart : ∀ z ∈ 𝒪, ∀ n ≥ n₀, P[fun ω ↦ M (n + 1) ω z | 𝒢 n] =ᵐ[P] fun ω ↦ M n ω z)
    (hq : 1 < q) (hα : ContinuousOn α 𝒪) (hδ : ContinuousOn δ 𝒪) (hδ_pos : ∀ z ∈ 𝒪, 0 < δ z)
    (hDyadic : ∀ K ⊆ 𝒪, IsCompact K → ∃ C ≥ 0, ∀ n ≥ n₀, ∀ z ∈ K,
      ∫ ω, ‖M (2 * n) ω z - M n ω z‖ ^ q ∂P ≤ C * (n : ℝ) ^ (α z * q - δ z))
    (hα_pos : ∀ z ∈ 𝒪, 0 < α z) {K : Set ℂ} (hK_sub : K ⊆ 𝒪) (hK : IsCompact K) :
    ∃ ε > 0,
      (∀ᵐ ω ∂P, ∃ C ≥ 0, ∀ n ≥ n₀, ∀ z ∈ K,
        (n : ℝ) ^ (ε - α z) * ‖M n ω z - M n₀ ω z‖ ≤ C) ∧
      (∃ C ≥ 0, ∀ n ≥ n₀, ∀ z ∈ K,
        (n : ℝ) ^ (ε - α z) * (∫ ω, ‖M n ω z - M n₀ ω z‖ ∂P) ≤ C) :=
  ProbabilityTheory.holomorphic_martingale_growth_of_pos_of_dyadic_ge hn₀ h𝒪 hHol hMeas hLp
    hMart hq hα hδ hδ_pos hDyadic hα_pos hK_sub hK

/-- Lemma 3.3(ii) (`\label{lemme 37}`, `\label{item ii lemma 37}`): locally uniform almost-sure
and $L^1$ convergence with polynomial rate to a random holomorphic limit when $\alpha \le 0$ on
$\mathcal{O}$. -/
theorem holomorphic_martingale_limit_lemma {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝒢 : Filtration ℕ mΩ} {𝒪 : Set ℂ}
    {M : ℕ → Ω → ℂ → ℂ} {n₀ : ℕ} {q : ℝ} {α δ : ℂ → ℝ} (hn₀ : 1 ≤ n₀) (h𝒪 : IsOpen 𝒪)
    (hHol : ∀ n ≥ n₀, ∀ ω, DifferentiableOn ℂ (M n ω) 𝒪)
    (hMeas : ∀ z ∈ 𝒪, ∀ n ≥ n₀, StronglyMeasurable[𝒢 n] (fun ω ↦ M n ω z))
    (hLp : ∀ z ∈ 𝒪, ∀ n ≥ n₀, MemLp (fun ω ↦ M n ω z) (ENNReal.ofReal q) P)
    (hMart : ∀ z ∈ 𝒪, ∀ n ≥ n₀, P[fun ω ↦ M (n + 1) ω z | 𝒢 n] =ᵐ[P] fun ω ↦ M n ω z)
    (hq : 1 < q) (hα : ContinuousOn α 𝒪) (hδ : ContinuousOn δ 𝒪) (hδ_pos : ∀ z ∈ 𝒪, 0 < δ z)
    (hDyadic : ∀ K ⊆ 𝒪, IsCompact K → ∃ C ≥ 0, ∀ n ≥ n₀, ∀ z ∈ K,
      ∫ ω, ‖M (2 * n) ω z - M n ω z‖ ^ q ∂P ≤ C * (n : ℝ) ^ (α z * q - δ z))
    (hα_nonpos : ∀ z ∈ 𝒪, α z ≤ 0) :
    ∃ M_inf : Ω → ℂ → ℂ,
      (∀ ω, DifferentiableOn ℂ (M_inf ω) 𝒪) ∧
      (∀ z ∈ 𝒪, Measurable (fun ω ↦ M_inf ω z) ∧ Integrable (fun ω ↦ M_inf ω z) P) ∧
      (∀ᵐ ω ∂P, ∀ K ⊆ 𝒪, IsCompact K →
        TendstoUniformlyOn (fun n z ↦ M n ω z) (M_inf ω) atTop K) ∧
      (∀ K ⊆ 𝒪, IsCompact K →
        TendstoUniformlyOn (fun n z ↦ ∫ ω, ‖M n ω z - M_inf ω z‖ ∂P) 0 atTop K ∧
        ∃ ε > 0,
          (∀ᵐ ω ∂P, ∃ C ≥ 0, ∀ n ≥ n₀, ∀ z ∈ K,
            (n : ℝ) ^ (ε - α z) * ‖M n ω z - M_inf ω z‖ ≤ C) ∧
          (∃ C ≥ 0, ∀ n ≥ n₀, ∀ z ∈ K,
            (n : ℝ) ^ (ε - α z) * (∫ ω, ‖M n ω z - M_inf ω z‖ ∂P) ≤ C)) :=
  ProbabilityTheory.exists_holomorphic_martingale_limit_of_nonpos_of_dyadic_ge hn₀ h𝒪 hHol hMeas
    hLp hMart hq hα hδ hδ_pos hDyadic hα_nonpos

end Papers.arxiv_2607_05366
