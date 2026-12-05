module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuyang Wang, "Morrey's Derivation of
   Hydrodynamics from Statistical Mechanics: A Modern Exposition", arXiv:2608.10612,
   https://arxiv.org/abs/2608.10612. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_10612.GibbsLimitTheorem

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Shifted-Temperature `D_{Nkl}` Ratios `(6.30)` and Gibbs Prefactor `(6.31)`

Second part of the proof of Theorem 6.1 (`\label{Thm:limit}`, Section 6.2, lines 2354–2398) of
*Morrey's Derivation of Hydrodynamics from Statistical Mechanics: A Modern Exposition*
(`arXiv:2608.10612v1`) under standard Lean axioms. The global exponential bound `(6.4)` follows in
`OneCellExpBound.lean`, and the relative-coordinate derivative bounds `(6.32)`–`(6.37)`,
Arzelà–Ascoli subsequence extraction, and Theorem 6.1 follow in `OneCellGibbsLimit.lean`.

## Main declarations

* `Papers.«arxiv-2608.10612».oneCellV_Nl`, `Papers.«arxiv-2608.10612».oneCellB_shifted`:
  finite-`N` one-cell fluctuation energy `V_{Nl}` and shifted parameter `B'` in `(5.22)`.
* `Papers.«arxiv-2608.10612».tendstoUniformlyOn_D_Nkl_ratio_pow_of_n_sub`,
  `Papers.«arxiv-2608.10612».tendstoUniformlyOn_shifted_D_Nkl_ratio`: parameter-uniform
  shifted-temperature limit `(6.23)` and `(6.30)` for `D_{Nkl}`.
* `Papers.«arxiv-2608.10612».tendstoUniformlyOn_g_Nkl_shifted_div_unshifted`: uniform convergence
  `g_{N, k₁, l}(B') / g_{N, k₁, l}(B₀) → 1` (`φ_{Nl} / φ̃_{Nl} → 1`, line 2383).
* `Papers.«arxiv-2608.10612».tendstoUniformlyOn_phiNl_repaired_of_g_Nkl`: exact `(6.31)` Gibbs
  limit assembly from `g_{N, k₁, l}(x, ξ; B₀)` convergence, identifying both the repaired density
  limit with `(A₀ / π)^{3l/2}` and the `D_{N, 0, l}^n / C_{N, 0, l}^n` physical correlation limit.

## Source correspondence

* `main.tex` (`arXiv:2608.10612v1`, Section 6, lines 2360–2398):
  - `(6.30)`: `tendstoUniformlyOn_D_Nkl_ratio_pow_of_n_sub`,
    `tendstoUniformlyOn_shifted_D_Nkl_ratio`, `tendstoUniformlyOn_g_Nkl_shifted_div_unshifted`.
  - `(6.31)`: `tendstoUniformlyOn_phiNl_repaired_of_g_Nkl`.
-/

public section

noncomputable section

open Bornology Filter Finset MeasureTheory Metric Real Set
open scoped Topology

namespace Papers.arxiv_2608_10612

/-! ### 1. Shifted-Temperature Ratio `(6.23)` and `(6.30)` for `D_{Nkl}` -/

/-- Parameter-uniform convex secant increment estimate around an interior differentiability point
of the limit function. -/
theorem convex_increment_bound_unif {α : Type*} {Z : Set α}
    {a d b₀ g' : ℝ} {f : ℕ → α → ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ∀ᶠ m in atTop, ∀ z ∈ Z, ConvexOn ℝ (Icc a d) (f m z))
    (hfg : TendstoUniformlyOn (fun m (q : α × ℝ) ↦ f m q.1 q.2) (fun q ↦ g q.2) atTop
      (Z ×ˢ Icc a d))
    (hb₀ : b₀ ∈ Ioo a d) (hg' : HasDerivAt g g' b₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ m in atTop, ∀ z ∈ Z, ∀ t : ℝ, |t| < δ →
      b₀ + t ∈ Icc a d ∧ |f m z (b₀ + t) - f m z b₀ - g' * t| ≤ ε * |t| := by
  have hslope_lim : Tendsto (slope g b₀) (𝓝[≠] b₀) (𝓝 g') := hasDerivAt_iff_tendsto_slope.mp hg'
  obtain ⟨r₁, hr₁, hr₁_bd⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (Metric.tendsto_nhds.mp hslope_lim (ε / 2) (half_pos hε)))
  let δ : ℝ := min (min (b₀ - a) (d - b₀)) (r₁ / 2)
  have hδ : 0 < δ := lt_min (lt_min (sub_pos.mpr hb₀.1) (sub_pos.mpr hb₀.2)) (half_pos hr₁)
  have hδ_le_l : δ ≤ b₀ - a := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_le_r : δ ≤ d - b₀ := (min_le_left _ _).trans (min_le_right _ _)
  have hxl : b₀ - δ ∈ Icc a d := ⟨by linarith, by linarith⟩
  have hxr : b₀ + δ ∈ Icc a d := ⟨by linarith, by linarith⟩
  have hgR_lt : (g (b₀ + δ) - g b₀) / δ < g' + ε / 2 := by
    have hd : dist (b₀ + δ) b₀ < r₁ := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ]
      exact (min_le_right _ _).trans_lt (by linarith : r₁ / 2 < r₁)
    have h1 := hr₁_bd hd (fun h : b₀ + δ = b₀ ↦ hδ.ne' (by linarith))
    rw [Real.dist_eq, slope_def_field, add_sub_cancel_left] at h1
    linarith [(abs_lt.mp h1).2]
  have hgL_gt : g' - ε / 2 < (g b₀ - g (b₀ - δ)) / δ := by
    have hd : dist (b₀ - δ) b₀ < r₁ := by
      rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hδ]
      exact (min_le_right _ _).trans_lt (by linarith : r₁ / 2 < r₁)
    have h1 := hr₁_bd hd (fun h : b₀ - δ = b₀ ↦ hδ.ne' (by linarith))
    rw [Real.dist_eq, slope_comm, slope_def_field, sub_sub_cancel] at h1
    linarith [(abs_lt.mp h1).1]
  rw [Metric.tendstoUniformlyOn_iff] at hfg
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hf, hfg (ε * δ / 4) (by positivity)] with m hconv hm_unif z hz t ht
  have hm0 : |g b₀ - f m z b₀| < ε * δ / 4 := by
    simpa [Real.dist_eq] using hm_unif (z, b₀) ⟨hz, Ioo_subset_Icc_self hb₀⟩
  have hmR : |g (b₀ + δ) - f m z (b₀ + δ)| < ε * δ / 4 := by
    simpa [Real.dist_eq] using hm_unif (z, b₀ + δ) ⟨hz, hxr⟩
  have hmL : |g (b₀ - δ) - f m z (b₀ - δ)| < ε * δ / 4 := by
    simpa [Real.dist_eq] using hm_unif (z, b₀ - δ) ⟨hz, hxl⟩
  have hR : (f m z (b₀ + δ) - f m z b₀) / δ < g' + ε := by
    have hdiff : |(f m z (b₀ + δ) - f m z b₀) / δ - (g (b₀ + δ) - g b₀) / δ| < ε / 2 := by
      rw [← sub_div, abs_div, abs_of_pos hδ, div_lt_iff₀ hδ]
      calc |(f m z (b₀ + δ) - f m z b₀) - (g (b₀ + δ) - g b₀)|
          = |(g b₀ - f m z b₀) - (g (b₀ + δ) - f m z (b₀ + δ))| := by ring_nf
        _ ≤ |g b₀ - f m z b₀| + |g (b₀ + δ) - f m z (b₀ + δ)| := abs_sub _ _
        _ < ε * δ / 4 + ε * δ / 4 := add_lt_add hm0 hmR
        _ = (ε / 2) * δ := by ring
    linarith [(abs_lt.mp hdiff).2, hgR_lt]
  have hL : g' - ε < (f m z b₀ - f m z (b₀ - δ)) / δ := by
    have hdiff : |(f m z b₀ - f m z (b₀ - δ)) / δ - (g b₀ - g (b₀ - δ)) / δ| < ε / 2 := by
      rw [← sub_div, abs_div, abs_of_pos hδ, div_lt_iff₀ hδ]
      calc |(f m z b₀ - f m z (b₀ - δ)) - (g b₀ - g (b₀ - δ))|
          = |(g (b₀ - δ) - f m z (b₀ - δ)) - (g b₀ - f m z b₀)| := by ring_nf
        _ ≤ |g (b₀ - δ) - f m z (b₀ - δ)| + |g b₀ - f m z b₀| := abs_sub _ _
        _ < ε * δ / 4 + ε * δ / 4 := add_lt_add hmL hm0
        _ = (ε / 2) * δ := by ring
    linarith [(abs_lt.mp hdiff).1, hgL_gt]
  have hxt : b₀ + t ∈ Icc a d :=
    ⟨by linarith [(abs_lt.mp ht).1, hxl.1], by linarith [(abs_lt.mp ht).2, hxr.2]⟩
  refine ⟨hxt, ?_⟩
  have hc := hconv z hz
  rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
  · have h1 := hc.secant_mono (Ioo_subset_Icc_self hb₀) hxl hxt (by linarith) (by linarith)
      (by linarith [(abs_lt.mp ht).1])
    have h2 := hc.slope_mono_adjacent hxt hxr (by linarith : b₀ + t < b₀) (by linarith)
    rw [show b₀ - δ - b₀ = -δ by ring, add_sub_cancel_left, ← neg_sub (f m z b₀),
      neg_div_neg_eq] at h1
    rw [show b₀ - (b₀ + t) = -t by ring, ← neg_sub (f m z (b₀ + t)), neg_div_neg_eq,
      add_sub_cancel_left] at h2
    have h5 : |(f m z (b₀ + t) - f m z b₀) / t - g'| ≤ ε :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    calc |f m z (b₀ + t) - f m z b₀ - g' * t|
        = |((f m z (b₀ + t) - f m z b₀) / t - g') * t| := by congr 1; field_simp [ht_neg.ne]
      _ = |(f m z (b₀ + t) - f m z b₀) / t - g'| * |t| := abs_mul _ _
      _ ≤ ε * |t| := mul_le_mul_of_nonneg_right h5 (abs_nonneg t)
  · simp
  · have h1 := hc.slope_mono_adjacent hxl hxt (by linarith) (by linarith : b₀ < b₀ + t)
    have h2 := hc.secant_mono (Ioo_subset_Icc_self hb₀) hxt hxr (by linarith) (by linarith)
      (by linarith [(abs_lt.mp ht).2])
    have h1' : (f m z b₀ - f m z (b₀ - δ)) / δ ≤ (f m z (b₀ + t) - f m z b₀) / t := by
      simpa [sub_sub_cancel, add_sub_cancel_left] using h1
    have h2' : (f m z (b₀ + t) - f m z b₀) / t ≤ (f m z (b₀ + δ) - f m z b₀) / δ := by
      simpa [add_sub_cancel_left] using h2
    have h5 : |(f m z (b₀ + t) - f m z b₀) / t - g'| ≤ ε :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    calc |f m z (b₀ + t) - f m z b₀ - g' * t|
        = |((f m z (b₀ + t) - f m z b₀) / t - g') * t| := by congr 1; field_simp [ht_pos.ne']
      _ = |(f m z (b₀ + t) - f m z b₀) / t - g'| * |t| := abs_mul _ _
      _ ≤ ε * |t| := mul_le_mul_of_nonneg_right h5 (abs_nonneg t)

private lemma abs_log_one_add_sub_self_le_spl {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.log (1 + u) - u| ≤ u ^ 2 := by
  have hu' : ‖(u : ℂ)‖ < 1 := by simpa [Real.norm_eq_abs] using hu.trans_lt (by norm_num)
  have h := Complex.norm_log_one_add_sub_self_le hu'
  have h1 : (Complex.log (1 + (u : ℂ)) - u).re = Real.log (1 + u) - u := by
    rw [Complex.sub_re, ← Complex.ofReal_one, ← Complex.ofReal_add,
      ← Complex.ofReal_log (by linarith [(abs_le.mp hu).1]), Complex.ofReal_re, Complex.ofReal_re]
  have hle : |Real.log (1 + u) - u| ≤ ‖Complex.log (1 + (u : ℂ)) - u‖ := by
    rw [← h1]; exact Complex.abs_re_le_norm _
  calc |Real.log (1 + u) - u|
      ≤ ‖(u : ℂ)‖ ^ 2 * (1 - ‖(u : ℂ)‖)⁻¹ / 2 := hle.trans h
    _ = u ^ 2 * (1 - |u|)⁻¹ / 2 := by simp [Complex.norm_real, Real.norm_eq_abs]
    _ ≤ u ^ 2 * 2 / 2 := by gcongr; rw [inv_le_iff_one_le_mul₀ (by linarith [hu])]; linarith [hu]
    _ = u ^ 2 := by ring

private lemma eps_rho_pos_spl {N : ℕ} (hN : 1 ≤ N) {D ρ : ℝ} (hD : 0 < D) (hρ : 0 < ρ)
    {R : Set Space3} (hR_pos : 0 < volume.real R) :
    0 < (ρ * volume.real R / ((N : ℝ) * D)) ^ (1 / 3 : ℝ) :=
  Real.rpow_pos_of_pos (div_pos (mul_pos hρ hR_pos)
    (mul_pos (Nat.cast_pos.mpr (by omega)) hD)) _

/-- Parameter-uniform shifted-temperature ratio limit `(6.23)` for `D_{Nkl}` along `n = 3 N / 2`:
if `D_{φ m, k_ref, l}(x₀ m z; b) → C ρ₀ b` uniformly on `Z ×ˢ Icc a d` (`0 ≤ a`, `B₀ ∈ Ioo a d`)
and `n_m (b'_m(z) - B₀) → β_fn(z)` uniformly on `Z` with `β_fn` bounded on `Z`, then
`(D_{Nkl}(x₀ m z; b'_m(z)) / D_{Nkl}(x₀ m z; B₀))^(n_m - k) → exp (β_fn(z) / C(ρ₀, B₀) * C_b)`
uniformly on `Z`. -/
theorem tendstoUniformlyOn_D_Nkl_ratio_pow_of_n_sub {α : Type*} {Z : Set α}
    {Φ Φ' : ℝ → ℝ} {s δ : ℝ} (hΦ : HasMorreyPairPotential Φ Φ' s δ) (k k_ref : ℝ) (l : ℕ)
    {K D ρ₀ a d B₀ C_b : ℝ} (hK : 0 ≤ K) (hD : 0 < D) (hρ₀ : 0 < ρ₀) (ha : 0 ≤ a)
    (hB₀_mem : B₀ ∈ Ioo a d) {R : Set Space3} (hR_pos : 0 < volume.real R)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {C : ℝ → ℝ → ℝ}
    (x₀ : ℕ → α → Config3 l)
    (hD_lim : let εm : ℕ → ℝ := fun m ↦ (ρ₀ * volume.real R / ((φ m : ℝ) * D)) ^ (1 / 3 : ℝ)
      TendstoUniformlyOn
        (fun m (q : α × ℝ) ↦ D_Nkl (φ m) k_ref l K (εm m) Φ R (x₀ m q.1) q.2)
        (fun q ↦ C ρ₀ q.2) atTop (Z ×ˢ Icc a d))
    (hC_pos : 0 < C ρ₀ B₀) (hCb : HasDerivAt (C ρ₀) C_b B₀)
    {b' : ℕ → α → ℝ} {β_fn : α → ℝ} {M_β : ℝ} (hM_β : ∀ z ∈ Z, |β_fn z| ≤ M_β)
    (hb'_lim : TendstoUniformlyOn (fun m z ↦ (3 * (φ m : ℝ) / 2) * (b' m z - B₀))
      β_fn atTop Z) :
    let εm : ℕ → ℝ := fun m ↦ (ρ₀ * volume.real R / ((φ m : ℝ) * D)) ^ (1 / 3 : ℝ)
    let n : ℕ → ℝ := fun m ↦ 3 * (φ m : ℝ) / 2
    TendstoUniformlyOn
      (fun m z ↦ (D_Nkl (φ m) k l K (εm m) Φ R (x₀ m z) (b' m z) /
        D_Nkl (φ m) k l K (εm m) Φ R (x₀ m z) B₀) ^ (n m - k))
      (fun z ↦ Real.exp (β_fn z / C ρ₀ B₀ * C_b)) atTop Z := by
  intro εm n
  rcases eq_empty_or_nonempty Z with rfl | hZ_ne
  · exact tendstoUniformlyOn_empty
  have hM_nn : 0 ≤ M_β := by
    obtain ⟨z₀, hz₀⟩ := hZ_ne; exact (abs_nonneg _).trans (hM_β z₀ hz₀)
  have hDk_unif := tendstoUniformlyOn_D_Nkl_of_shift hΦ k_ref k l hK hD hρ₀ ha hR_pos hφ x₀ hD_lim
  have hD_B0_unif : TendstoUniformlyOn
      (fun m z ↦ D_Nkl (φ m) k l K (εm m) Φ R (x₀ m z) B₀)
      (fun _ ↦ C ρ₀ B₀) atTop Z := by
    rw [Metric.tendstoUniformlyOn_iff] at hDk_unif ⊢; intro ε hε
    filter_upwards [hDk_unif ε hε] with m hm z hz using hm (z, B₀) ⟨hz, Ioo_subset_Icc_self hB₀_mem⟩
  have hn_lim : Tendsto n atTop atTop :=
    ((tendsto_natCast_atTop_atTop.comp hφ).const_mul_atTop (by norm_num)).atTop_div_const
      (by norm_num)
  have hh_unif : TendstoUniformlyOn (fun m z ↦ b' m z - B₀) 0 atTop Z := by
    rw [Metric.tendstoUniformlyOn_iff] at hb'_lim ⊢
    intro ε hε
    filter_upwards [hb'_lim 1 zero_lt_one, hn_lim.eventually_gt_atTop
      (max 1 ((M_β + 1) / ε))] with m hm hn z hz
    have hnb : |n m * (b' m z - B₀)| ≤ M_β + 1 := by
      have h1 : |n m * (b' m z - B₀) - β_fn z| < 1 := by
        simpa [Real.dist_eq, abs_sub_comm] using hm z hz
      have h2 := abs_sub_le (n m * (b' m z - B₀)) (β_fn z) 0
      simp only [sub_zero] at h2
      linarith [abs_lt.mp h1, hM_β z hz]
    have hn_pos : 0 < n m := lt_of_lt_of_le zero_lt_one ((le_max_left 1 _).trans hn.le)
    have hgt : (M_β + 1) / ε < n m := lt_of_le_of_lt (le_max_right _ _) hn
    rw [abs_mul, abs_of_pos hn_pos] at hnb
    rw [Pi.zero_apply, dist_zero_left, Real.norm_eq_abs]
    calc |b' m z - B₀| ≤ (M_β + 1) / n m := (le_div_iff₀' hn_pos).mpr hnb
      _ < (M_β + 1) / ((M_β + 1) / ε) := by gcongr
      _ = ε := by field_simp [(by positivity : M_β + 1 ≠ 0)]
  have hconv_ev : ∀ᶠ m in atTop, ∀ z ∈ Z,
      ConvexOn ℝ (Icc a d) (D_Nkl (φ m) k l K (εm m) Φ R (x₀ m z)) := by
    filter_upwards [hφ.eventually_ge_atTop 1, hn_lim.eventually_gt_atTop (k + 1)]
      with m hm1 hm2 z _
    have hkn : 1 ≤ 3 * (φ m : ℝ) / 2 - k := by dsimp only [n] at hm2; linarith
    exact (convexOn_D_Nkl hΦ hkn hK (eps_rho_pos_spl hm1 hD hρ₀ hR_pos) hR_pos
      (x₀ m z)).subset (fun b hb ↦ Set.mem_Ici.mpr (ha.trans hb.1)) (convex_Icc a d)
  have hu_bound : ∀ c : ℝ, 0 < c → ∀ᶠ m in atTop, ∀ z ∈ Z,
      |(D_Nkl (φ m) k l K (εm m) Φ R (x₀ m z) (b' m z) -
        D_Nkl (φ m) k l K (εm m) Φ R (x₀ m z) B₀) /
        D_Nkl (φ m) k l K (εm m) Φ R (x₀ m z) B₀| ≤ c := by
    intro c hc
    obtain ⟨δ₁, hδ₁, hinc_ev⟩ := convex_increment_bound_unif hconv_ev hDk_unif hB₀_mem hCb
      zero_lt_one
    filter_upwards [hinc_ev, Metric.tendstoUniformlyOn_iff.mp hh_unif
        (min δ₁ (c * (C ρ₀ B₀ / 2) / (|C_b| + 1))) (by positivity),
      Metric.tendstoUniformlyOn_iff.mp hD_B0_unif (C ρ₀ B₀ / 2) (half_pos hC_pos)]
      with m hm_inc hm_h hmD z hz
    have hh_bd : |b' m z - B₀| < min δ₁ (c * (C ρ₀ B₀ / 2) / (|C_b| + 1)) := by
      have hm_z := hm_h z hz
      rwa [Pi.zero_apply, dist_zero_left, Real.norm_eq_abs] at hm_z
    have h_inc := (hm_inc z hz (b' m z - B₀) (hh_bd.trans_le (min_le_left _ _))).2
    have hD_m_pos : C ρ₀ B₀ / 2 < D_Nkl (φ m) k l K (εm m) Φ R (x₀ m z) B₀ := by
      have h1 := abs_lt.mp (by simpa [Real.dist_eq] using hmD z hz)
      linarith
    have hDm0 : 0 < D_Nkl (φ m) k l K (εm m) Φ R (x₀ m z) B₀ := by linarith
    have hdiff_bd : |D_Nkl (φ m) k l K (εm m) Φ R (x₀ m z) (b' m z) -
          D_Nkl (φ m) k l K (εm m) Φ R (x₀ m z) B₀| ≤ (|C_b| + 1) * |b' m z - B₀| := by
      rw [show B₀ + (b' m z - B₀) = b' m z by ring, one_mul] at h_inc
      have h1 : |D_Nkl (φ m) k l K (εm m) Φ R (x₀ m z) (b' m z) -
            D_Nkl (φ m) k l K (εm m) Φ R (x₀ m z) B₀| ≤
          |D_Nkl (φ m) k l K (εm m) Φ R (x₀ m z) (b' m z) -
            D_Nkl (φ m) k l K (εm m) Φ R (x₀ m z) B₀ - C_b * (b' m z - B₀)| +
          |C_b * (b' m z - B₀)| := by
        calc |D_Nkl (φ m) k l K (εm m) Φ R (x₀ m z) (b' m z) -
              D_Nkl (φ m) k l K (εm m) Φ R (x₀ m z) B₀|
            = |(D_Nkl (φ m) k l K (εm m) Φ R (x₀ m z) (b' m z) -
                D_Nkl (φ m) k l K (εm m) Φ R (x₀ m z) B₀ - C_b * (b' m z - B₀)) +
                C_b * (b' m z - B₀)| := by ring_nf
          _ ≤ _ := abs_add_le _ _
      rw [abs_mul] at h1
      linarith
    rw [abs_div, abs_of_pos hDm0]
    calc |D_Nkl (φ m) k l K (εm m) Φ R (x₀ m z) (b' m z) -
          D_Nkl (φ m) k l K (εm m) Φ R (x₀ m z) B₀| /
          D_Nkl (φ m) k l K (εm m) Φ R (x₀ m z) B₀
        ≤ ((|C_b| + 1) * |b' m z - B₀|) / D_Nkl (φ m) k l K (εm m) Φ R (x₀ m z) B₀ :=
          div_le_div_of_nonneg_right hdiff_bd hDm0.le
      _ ≤ ((|C_b| + 1) * |b' m z - B₀|) / (C ρ₀ B₀ / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hD_m_pos.le
      _ ≤ ((|C_b| + 1) * (c * (C ρ₀ B₀ / 2) / (|C_b| + 1))) / (C ρ₀ B₀ / 2) := by
          gcongr; exact (hh_bd.trans_le (min_le_right _ _)).le
      _ = c := by field_simp [hC_pos.ne']
  have hinvD_unif : TendstoUniformlyOn
      (fun m z ↦ C_b / D_Nkl (φ m) k l K (εm m) Φ R (x₀ m z) B₀)
      (fun _ ↦ C_b / C ρ₀ B₀) atTop Z := by
    rw [Metric.tendstoUniformlyOn_iff] at hD_B0_unif ⊢; intro ε hε
    let K_d : ℝ := (|C_b| + 1) * (2 / C ρ₀ B₀ ^ 2) + 1
    filter_upwards [hD_B0_unif (min (C ρ₀ B₀ / 2) (ε / K_d)) (by positivity)] with m hm z hz
    have h1 := hm z hz; rw [Real.dist_eq] at h1 ⊢
    have hDm_pos : C ρ₀ B₀ / 2 < D_Nkl (φ m) k l K (εm m) Φ R (x₀ m z) B₀ := by
      linarith [(abs_lt.mp (h1.trans_le (min_le_left _ _))).2]
    have hDm0 : 0 < D_Nkl (φ m) k l K (εm m) Φ R (x₀ m z) B₀ := by linarith
    have hdiff : C_b / C ρ₀ B₀ - C_b / D_Nkl (φ m) k l K (εm m) Φ R (x₀ m z) B₀ =
        C_b * (D_Nkl (φ m) k l K (εm m) Φ R (x₀ m z) B₀ - C ρ₀ B₀) /
          (C ρ₀ B₀ * D_Nkl (φ m) k l K (εm m) Φ R (x₀ m z) B₀) := by
      field_simp [hC_pos.ne', hDm0.ne']
    rw [hdiff, abs_div, abs_mul, abs_of_pos (mul_pos hC_pos hDm0), abs_sub_comm]
    have hden : C ρ₀ B₀ ^ 2 / 2 ≤ C ρ₀ B₀ * D_Nkl (φ m) k l K (εm m) Φ R (x₀ m z) B₀ := by
      nlinarith [hDm_pos, hC_pos]
    have hlt : |C ρ₀ B₀ - D_Nkl (φ m) k l K (εm m) Φ R (x₀ m z) B₀| < ε / K_d :=
      h1.trans_le (min_le_right _ _)
    calc |C_b| * |C ρ₀ B₀ - D_Nkl (φ m) k l K (εm m) Φ R (x₀ m z) B₀| /
          (C ρ₀ B₀ * D_Nkl (φ m) k l K (εm m) Φ R (x₀ m z) B₀)
        ≤ (|C_b| + 1) * |C ρ₀ B₀ - D_Nkl (φ m) k l K (εm m) Φ R (x₀ m z) B₀| /
            (C ρ₀ B₀ ^ 2 / 2) := by gcongr; linarith
      _ ≤ K_d * |C ρ₀ B₀ - D_Nkl (φ m) k l K (εm m) Φ R (x₀ m z) B₀| := by
          have : (|C_b| + 1) * |C ρ₀ B₀ - D_Nkl (φ m) k l K (εm m) Φ R (x₀ m z) B₀| /
              (C ρ₀ B₀ ^ 2 / 2) =
              ((|C_b| + 1) * (2 / C ρ₀ B₀ ^ 2)) *
                |C ρ₀ B₀ - D_Nkl (φ m) k l K (εm m) Φ R (x₀ m z) B₀| := by ring
          rw [this]; gcongr; dsimp only [K_d]; linarith
      _ < K_d * (ε / K_d) := mul_lt_mul_of_pos_left hlt (by positivity)
      _ = ε := by field_simp [(by positivity : K_d ≠ 0)]
  have hlog_unif : TendstoUniformlyOn
      (fun m z ↦ (n m - k) * Real.log (D_Nkl (φ m) k l K (εm m) Φ R (x₀ m z) (b' m z) /
        D_Nkl (φ m) k l K (εm m) Φ R (x₀ m z) B₀))
      (fun z ↦ β_fn z / C ρ₀ B₀ * C_b) atTop Z := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    let L₀ : ℝ := M_β + 1
    have hL0 : 0 < L₀ := by positivity
    let η : ℝ := min 1 ((ε * C ρ₀ B₀) / (8 * L₀))
    have hη : 0 < η := lt_min zero_lt_one (by positivity)
    obtain ⟨δ₁, hδ₁, hinc_ev⟩ := convex_increment_bound_unif hconv_ev hDk_unif hB₀_mem hCb hη
    let c_u : ℝ := (ε / (8 * L₀ * (|C_b| + 1))) * (C ρ₀ B₀ / 2)
    have hcu : 0 < min (1 / 2) c_u := lt_min (by norm_num) (by positivity)
    have hu_small := hu_bound (min (1 / 2) c_u) hcu
    have hnk_unif : TendstoUniformlyOn (fun m z ↦ (n m - k) * (b' m z - B₀)) β_fn atTop Z := by
      have h0 : TendstoUniformlyOn (fun m z ↦ (-k) * (b' m z - B₀)) 0 atTop Z := by
        rw [Metric.tendstoUniformlyOn_iff] at hh_unif ⊢; intro ε' hε'
        filter_upwards [hh_unif (ε' / (|k| + 1)) (by positivity)] with m hm z hz
        rw [Pi.zero_apply, dist_zero_left, Real.norm_eq_abs, abs_mul, abs_neg]
        have hm_z := hm z hz; rw [Pi.zero_apply, dist_zero_left, Real.norm_eq_abs] at hm_z
        calc |k| * |b' m z - B₀| ≤ (|k| + 1) * |b' m z - B₀| := by gcongr; linarith
          _ < (|k| + 1) * (ε' / (|k| + 1)) := by gcongr
          _ = ε' := by field_simp
      rw [Metric.tendstoUniformlyOn_iff] at hb'_lim h0 ⊢; intro ε' hε'
      filter_upwards [hb'_lim (ε' / 2) (half_pos hε'), h0 (ε' / 2) (half_pos hε')]
        with m hm1 hm2 z hz
      have hd1 := hm1 z hz; have hd2 := hm2 z hz
      rw [Real.dist_eq] at hd1; rw [Pi.zero_apply, dist_zero_left, Real.norm_eq_abs] at hd2
      rw [Real.dist_eq, show β_fn z - (n m - k) * (b' m z - B₀) =
          (β_fn z - n m * (b' m z - B₀)) - (-k) * (b' m z - B₀) by dsimp only [n]; ring]
      exact (abs_sub _ _).trans_lt (by simpa [n] using add_lt_add hd1 hd2)
    filter_upwards [hinc_ev, Metric.tendstoUniformlyOn_iff.mp hh_unif δ₁ hδ₁, hu_small,
      Metric.tendstoUniformlyOn_iff.mp hnk_unif (min 1 (ε / (4 * (|C_b / C ρ₀ B₀| + 1))))
        (by positivity),
      Metric.tendstoUniformlyOn_iff.mp hD_B0_unif (C ρ₀ B₀ / 2) (half_pos hC_pos),
      Metric.tendstoUniformlyOn_iff.mp hinvD_unif (ε / (4 * L₀)) (by positivity)]
      with m hm_inc hm_h hm_u hm_nk hmD hm_inv z hz
    have hh_lt : |b' m z - B₀| < δ₁ := by
      have hm_z := hm_h z hz; rwa [Pi.zero_apply, dist_zero_left, Real.norm_eq_abs] at hm_z
    have hinc := hm_inc z hz (b' m z - B₀) hh_lt
    have hDm_pos : C ρ₀ B₀ / 2 < D_Nkl (φ m) k l K (εm m) Φ R (x₀ m z) B₀ := by
      linarith [(abs_lt.mp (by simpa [Real.dist_eq] using hmD z hz)).2]
    have hDm_pos0 : 0 < D_Nkl (φ m) k l K (εm m) Φ R (x₀ m z) B₀ := by linarith
    let u : ℝ := (D_Nkl (φ m) k l K (εm m) Φ R (x₀ m z) (b' m z) -
      D_Nkl (φ m) k l K (εm m) Φ R (x₀ m z) B₀) / D_Nkl (φ m) k l K (εm m) Φ R (x₀ m z) B₀
    have hu_bd : |u| ≤ min (1 / 2) c_u := hm_u z hz
    have hlog_eq : Real.log (D_Nkl (φ m) k l K (εm m) Φ R (x₀ m z) (b' m z) /
        D_Nkl (φ m) k l K (εm m) Φ R (x₀ m z) B₀) = Real.log (1 + u) := by
      congr 1; dsimp only [u]; field_simp [hDm_pos0.ne']; ring
    have hnk_bd : |(n m - k) * (b' m z - B₀)| ≤ L₀ := by
      have h1 : |β_fn z - (n m - k) * (b' m z - B₀)| < 1 := by
        simpa [Real.dist_eq] using (hm_nk z hz).trans_le (min_le_left _ _)
      calc |(n m - k) * (b' m z - B₀)|
          = |β_fn z - (β_fn z - (n m - k) * (b' m z - B₀))| := by ring_nf
        _ ≤ |β_fn z| + |β_fn z - (n m - k) * (b' m z - B₀)| := abs_sub _ _
        _ ≤ M_β + 1 := add_le_add (hM_β z hz) h1.le
    have ht1 : |(n m - k) * Real.log (1 + u) - (n m - k) * u| ≤ ε / 4 := by
      rw [← mul_sub, abs_mul]
      have hlog_le := abs_log_one_add_sub_self_le_spl (hu_bd.trans (min_le_left _ _))
      have hinc2 : |u| ≤ (|C_b| + 1) * |b' m z - B₀| /
          D_Nkl (φ m) k l K (εm m) Φ R (x₀ m z) B₀ := by
        dsimp only [u]; rw [abs_div, abs_of_pos hDm_pos0]
        refine div_le_div_of_nonneg_right ?_ hDm_pos0.le
        have h' := hinc.2; rw [show B₀ + (b' m z - B₀) = b' m z by ring] at h'
        have hη1 : η ≤ 1 := min_le_left _ _
        have htri : |D_Nkl (φ m) k l K (εm m) Φ R (x₀ m z) (b' m z) -
              D_Nkl (φ m) k l K (εm m) Φ R (x₀ m z) B₀| ≤
            |D_Nkl (φ m) k l K (εm m) Φ R (x₀ m z) (b' m z) -
              D_Nkl (φ m) k l K (εm m) Φ R (x₀ m z) B₀ - C_b * (b' m z - B₀)| +
            |C_b * (b' m z - B₀)| := by
          calc |D_Nkl (φ m) k l K (εm m) Φ R (x₀ m z) (b' m z) -
                D_Nkl (φ m) k l K (εm m) Φ R (x₀ m z) B₀|
              = |(D_Nkl (φ m) k l K (εm m) Φ R (x₀ m z) (b' m z) -
                  D_Nkl (φ m) k l K (εm m) Φ R (x₀ m z) B₀ - C_b * (b' m z - B₀)) +
                  C_b * (b' m z - B₀)| := by ring_nf
            _ ≤ _ := abs_add_le _ _
        rw [abs_mul] at htri
        nlinarith [abs_nonneg (b' m z - B₀)]
      have hnu_bd : |n m - k| * |u| ≤ (|C_b| + 1) * L₀ / (C ρ₀ B₀ / 2) := by
        have hmul : |n m - k| * ((|C_b| + 1) * |b' m z - B₀| /
              D_Nkl (φ m) k l K (εm m) Φ R (x₀ m z) B₀) =
            (|C_b| + 1) * |(n m - k) * (b' m z - B₀)| /
              D_Nkl (φ m) k l K (εm m) Φ R (x₀ m z) B₀ := by
          rw [abs_mul]; ring
        calc |n m - k| * |u|
            ≤ |n m - k| * ((|C_b| + 1) * |b' m z - B₀| /
                D_Nkl (φ m) k l K (εm m) Φ R (x₀ m z) B₀) :=
              mul_le_mul_of_nonneg_left hinc2 (abs_nonneg _)
          _ = (|C_b| + 1) * |(n m - k) * (b' m z - B₀)| /
                D_Nkl (φ m) k l K (εm m) Φ R (x₀ m z) B₀ := hmul
          _ ≤ (|C_b| + 1) * L₀ / D_Nkl (φ m) k l K (εm m) Φ R (x₀ m z) B₀ := by gcongr
          _ ≤ (|C_b| + 1) * L₀ / (C ρ₀ B₀ / 2) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hDm_pos.le
      calc |n m - k| * |Real.log (1 + u) - u|
          ≤ |n m - k| * (u ^ 2) := mul_le_mul_of_nonneg_left hlog_le (abs_nonneg _)
        _ = (|n m - k| * |u|) * |u| := by rw [← sq_abs u, sq]; ring
        _ ≤ ((|C_b| + 1) * L₀ / (C ρ₀ B₀ / 2)) * c_u :=
            mul_le_mul hnu_bd (hu_bd.trans (min_le_right _ _)) (abs_nonneg _) (by positivity)
        _ = ε / 8 := by dsimp only [c_u]; field_simp [hC_pos.ne', hL0.ne']
        _ ≤ ε / 4 := by linarith
    have ht2 : |(n m - k) * u - (n m - k) * (b' m z - B₀) *
          (C_b / D_Nkl (φ m) k l K (εm m) Φ R (x₀ m z) B₀)| ≤ ε / 4 := by
      have hinc' : |D_Nkl (φ m) k l K (εm m) Φ R (x₀ m z) (b' m z) -
          D_Nkl (φ m) k l K (εm m) Φ R (x₀ m z) B₀ - C_b * (b' m z - B₀)| ≤
          η * |b' m z - B₀| := by
        have h' := hinc.2; rwa [show B₀ + (b' m z - B₀) = b' m z by ring] at h'
      have heq3 : (n m - k) * u - (n m - k) * (b' m z - B₀) *
            (C_b / D_Nkl (φ m) k l K (εm m) Φ R (x₀ m z) B₀) =
          (D_Nkl (φ m) k l K (εm m) Φ R (x₀ m z) B₀)⁻¹ *
            ((n m - k) * (D_Nkl (φ m) k l K (εm m) Φ R (x₀ m z) (b' m z) -
              D_Nkl (φ m) k l K (εm m) Φ R (x₀ m z) B₀ - C_b * (b' m z - B₀))) := by
        dsimp only [u]; field_simp [hDm_pos0.ne']
      rw [heq3, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hDm_pos0)]
      calc (D_Nkl (φ m) k l K (εm m) Φ R (x₀ m z) B₀)⁻¹ *
            (|n m - k| * |D_Nkl (φ m) k l K (εm m) Φ R (x₀ m z) (b' m z) -
              D_Nkl (φ m) k l K (εm m) Φ R (x₀ m z) B₀ - C_b * (b' m z - B₀)|)
          ≤ (C ρ₀ B₀ / 2)⁻¹ * (|n m - k| * (η * |b' m z - B₀|)) := by gcongr
        _ = (C ρ₀ B₀ / 2)⁻¹ * η * |(n m - k) * (b' m z - B₀)| := by rw [abs_mul]; ring
        _ ≤ (C ρ₀ B₀ / 2)⁻¹ * ((ε * C ρ₀ B₀) / (8 * L₀)) * L₀ := by
            gcongr; exact min_le_right _ _
        _ = ε / 4 := by field_simp [hC_pos.ne', hL0.ne']; norm_num
    have ht3 : |(n m - k) * (b' m z - B₀) * (C_b / D_Nkl (φ m) k l K (εm m) Φ R (x₀ m z) B₀) -
          β_fn z * (C_b / C ρ₀ B₀)| < ε / 2 := by
      have heq : (n m - k) * (b' m z - B₀) *
            (C_b / D_Nkl (φ m) k l K (εm m) Φ R (x₀ m z) B₀) - β_fn z * (C_b / C ρ₀ B₀) =
          ((n m - k) * (b' m z - B₀)) *
            (C_b / D_Nkl (φ m) k l K (εm m) Φ R (x₀ m z) B₀ - C_b / C ρ₀ B₀) +
          ((n m - k) * (b' m z - B₀) - β_fn z) * (C_b / C ρ₀ B₀) := by ring
      rw [heq]
      have ha1 : |((n m - k) * (b' m z - B₀)) *
          (C_b / D_Nkl (φ m) k l K (εm m) Φ R (x₀ m z) B₀ - C_b / C ρ₀ B₀)| < ε / 4 := by
        rw [abs_mul]
        have hinv' : |C_b / D_Nkl (φ m) k l K (εm m) Φ R (x₀ m z) B₀ - C_b / C ρ₀ B₀| <
            ε / (4 * L₀) := by
          simpa [Real.dist_eq, abs_sub_comm] using hm_inv z hz
        calc |(n m - k) * (b' m z - B₀)| *
              |C_b / D_Nkl (φ m) k l K (εm m) Φ R (x₀ m z) B₀ - C_b / C ρ₀ B₀|
            ≤ L₀ * |C_b / D_Nkl (φ m) k l K (εm m) Φ R (x₀ m z) B₀ - C_b / C ρ₀ B₀| := by gcongr
          _ < L₀ * (ε / (4 * L₀)) := mul_lt_mul_of_pos_left hinv' hL0
          _ = ε / 4 := by field_simp [hL0.ne']
      have ha2 : |((n m - k) * (b' m z - B₀) - β_fn z) * (C_b / C ρ₀ B₀)| < ε / 4 := by
        rw [abs_mul]
        have hnk' : |(n m - k) * (b' m z - B₀) - β_fn z| <
            ε / (4 * (|C_b / C ρ₀ B₀| + 1)) := by
          simpa [Real.dist_eq, abs_sub_comm] using (hm_nk z hz).trans_le (min_le_right _ _)
        calc |(n m - k) * (b' m z - B₀) - β_fn z| * |C_b / C ρ₀ B₀|
            ≤ |(n m - k) * (b' m z - B₀) - β_fn z| * (|C_b / C ρ₀ B₀| + 1) := by
              gcongr; linarith
          _ < (ε / (4 * (|C_b / C ρ₀ B₀| + 1))) * (|C_b / C ρ₀ B₀| + 1) :=
              mul_lt_mul_of_pos_right hnk' (by positivity)
          _ = ε / 4 := by field_simp
      exact (abs_add_le _ _).trans_lt (by linarith)
    rw [Real.dist_eq, hlog_eq]
    have hsplit : (n m - k) * Real.log (1 + u) - β_fn z / C ρ₀ B₀ * C_b =
        ((n m - k) * Real.log (1 + u) - (n m - k) * u) +
        ((n m - k) * u - (n m - k) * (b' m z - B₀) *
          (C_b / D_Nkl (φ m) k l K (εm m) Φ R (x₀ m z) B₀)) +
        ((n m - k) * (b' m z - B₀) *
          (C_b / D_Nkl (φ m) k l K (εm m) Φ R (x₀ m z) B₀) - β_fn z * (C_b / C ρ₀ B₀)) := by
      ring
    rw [abs_sub_comm, hsplit]
    have hbd12 : |((n m - k) * Real.log (1 + u) - (n m - k) * u) +
        ((n m - k) * u - (n m - k) * (b' m z - B₀) *
          (C_b / D_Nkl (φ m) k l K (εm m) Φ R (x₀ m z) B₀))| ≤ ε / 4 + ε / 4 :=
      (abs_add_le _ _).trans (add_le_add ht1 ht2)
    have hbd123 := (abs_add_le _ _).trans_lt (add_lt_add_of_le_of_lt hbd12 ht3)
    linarith
  let B_lim : ℝ := M_β * |C_b / C ρ₀ B₀|
  have hB_lim : ∀ z ∈ Z, |β_fn z / C ρ₀ B₀ * C_b| ≤ B_lim := fun z hz ↦ by
    rw [show β_fn z / C ρ₀ B₀ * C_b = β_fn z * (C_b / C ρ₀ B₀) by ring, abs_mul]
    exact mul_le_mul_of_nonneg_right (hM_β z hz) (abs_nonneg _)
  have hexp_unif : TendstoUniformlyOn
      (fun m z ↦ Real.exp ((n m - k) * Real.log (D_Nkl (φ m) k l K (εm m) Φ R (x₀ m z) (b' m z) /
        D_Nkl (φ m) k l K (εm m) Φ R (x₀ m z) B₀)))
      (fun z ↦ Real.exp (β_fn z / C ρ₀ B₀ * C_b)) atTop Z := by
    let R_u : ℝ := |B_lim| + 1
    have hunif_exp := (isCompact_Icc (a := -R_u) (b := R_u)).uniformContinuousOn_of_continuous
      Real.continuous_exp.continuousOn
    rw [Metric.tendstoUniformlyOn_iff] at hlog_unif ⊢; intro ε hε
    obtain ⟨δ_e, hδ_e, hδ_eb⟩ := Metric.uniformContinuousOn_iff.mp hunif_exp ε hε
    filter_upwards [hlog_unif (min 1 δ_e) (lt_min zero_lt_one hδ_e)] with m hm z hz
    have h1 := hm z hz; rw [Real.dist_eq] at h1 ⊢
    have h_le : |β_fn z / C ρ₀ B₀ * C_b| ≤ |B_lim| := (hB_lim z hz).trans (le_abs_self _)
    have hm1 : ((n m - k) * Real.log (D_Nkl (φ m) k l K (εm m) Φ R (x₀ m z) (b' m z) /
          D_Nkl (φ m) k l K (εm m) Φ R (x₀ m z) B₀)) ∈ Icc (-R_u) R_u := by
      have hlt := abs_lt.mp (h1.trans_le (min_le_left _ _))
      exact ⟨by linarith [(abs_le.mp h_le).1], by linarith [(abs_le.mp h_le).2]⟩
    have hm2 : β_fn z / C ρ₀ B₀ * C_b ∈ Icc (-R_u) R_u :=
      ⟨by linarith [(abs_le.mp h_le).1], by linarith [(abs_le.mp h_le).2]⟩
    exact hδ_eb _ hm2 _ hm1 (h1.trans_le (min_le_right _ _))
  rw [Metric.tendstoUniformlyOn_iff] at hexp_unif ⊢; intro ε hε
  filter_upwards [hexp_unif ε hε, hu_bound (1 / 2) (by norm_num),
    Metric.tendstoUniformlyOn_iff.mp hD_B0_unif (C ρ₀ B₀ / 2) (half_pos hC_pos)]
    with m hm hm_u hmD z hz
  have hD0_pos : 0 < D_Nkl (φ m) k l K (εm m) Φ R (x₀ m z) B₀ := by
    linarith [(abs_lt.mp (by simpa [Real.dist_eq] using hmD z hz)).2]
  have hu_le := hm_u z hz
  have hratio_pos : 0 < D_Nkl (φ m) k l K (εm m) Φ R (x₀ m z) (b' m z) /
      D_Nkl (φ m) k l K (εm m) Φ R (x₀ m z) B₀ := by
    have h1 := (abs_le.mp hu_le).1
    have h2 : (D_Nkl (φ m) k l K (εm m) Φ R (x₀ m z) (b' m z) -
        D_Nkl (φ m) k l K (εm m) Φ R (x₀ m z) B₀) /
        D_Nkl (φ m) k l K (εm m) Φ R (x₀ m z) B₀ =
        D_Nkl (φ m) k l K (εm m) Φ R (x₀ m z) (b' m z) /
          D_Nkl (φ m) k l K (εm m) Φ R (x₀ m z) B₀ - 1 := by
      field_simp [hD0_pos.ne']
    linarith
  have heq : (D_Nkl (φ m) k l K (εm m) Φ R (x₀ m z) (b' m z) /
        D_Nkl (φ m) k l K (εm m) Φ R (x₀ m z) B₀) ^ (n m - k) =
      Real.exp ((n m - k) * Real.log (D_Nkl (φ m) k l K (εm m) Φ R (x₀ m z) (b' m z) /
        D_Nkl (φ m) k l K (εm m) Φ R (x₀ m z) B₀)) := by
    rw [Real.rpow_def_of_pos hratio_pos, mul_comm]
  simpa [n, ← heq] using hm z hz

/-- Finite-`N` one-cell velocity fluctuation energy `V_{Nl}` in `(5.22)`. -/
def oneCellV_Nl (N l : ℕ) (ubar u : Space3) (v : Fin l → Space3) : ℝ :=
  (∑ j : Fin l, ‖u - ubar + v j‖ ^ 2) +
    ((N - l : ℕ) : ℝ)⁻¹ * ‖∑ j : Fin l, (u - ubar + v j)‖ ^ 2

theorem oneCellV_Nl_def (N l : ℕ) (ubar u : Space3) (v : Fin l → Space3) :
    oneCellV_Nl N l ubar u v =
      (∑ j : Fin l, ‖u - ubar + v j‖ ^ 2) +
        ((N - l : ℕ) : ℝ)⁻¹ * ‖∑ j : Fin l, (u - ubar + v j)‖ ^ 2 := by
  unfold oneCellV_Nl; rfl

/-- Shifted inverse-temperature `B'` in `(5.22)` evaluated on relative coordinates `(u, ξ, v)`. -/
def oneCellB_shifted (N l : ℕ) (K B₀ : ℝ) (Φ : ℝ → ℝ) (ubar u : Space3)
    (ξ v : Fin l → Space3) : ℝ :=
  let n : ℝ := 3 * (N : ℝ) / 2
  B₀ / (1 - (B₀ / n) * configEnergyW l K Φ ξ - (B₀ / n) * oneCellV_Nl N l ubar u v)

theorem oneCellB_shifted_def (N l : ℕ) (K B₀ : ℝ) (Φ : ℝ → ℝ) (ubar u : Space3)
    (ξ v : Fin l → Space3) :
    oneCellB_shifted N l K B₀ Φ ubar u ξ v =
      B₀ / (1 - (B₀ / (3 * (N : ℝ) / 2)) * configEnergyW l K Φ ξ -
        (B₀ / (3 * (N : ℝ) / 2)) * oneCellV_Nl N l ubar u v) := by
  unfold oneCellB_shifted; rfl

private lemma shifted_B_asymptotics {l : ℕ} (K B₀ : ℝ) (hB₀ : 0 < B₀) (Φ : ℝ → ℝ) (ubar : Space3)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {Z : Set (Space3 × Space3 × (Fin l → Space3) × (Fin l → Space3))}
    (hZ_ne : Z.Nonempty)
    (hZ_uv : IsBounded ((fun p : Space3 × Space3 × (Fin l → Space3) × (Fin l → Space3) ↦
      (p.2.1, p.2.2.1, p.2.2.2)) '' Z))
    {M_W : ℝ} (hMW : ∀ p ∈ Z, |configEnergyW l K Φ p.2.2.1| ≤ M_W) :
    let n : ℕ → ℝ := fun m ↦ 3 * (φ m : ℝ) / 2
    let B' (m : ℕ) (p : Space3 × Space3 × (Fin l → Space3) × (Fin l → Space3)) : ℝ :=
      oneCellB_shifted (φ m) l K B₀ Φ ubar p.2.1 p.2.2.1 p.2.2.2
    (∃ M_β ≥ 0, ∀ p ∈ Z,
      |B₀ ^ 2 * (configEnergyW l K Φ p.2.2.1 + kineticFluctV l ubar p.2.1 p.2.2.2)| ≤ M_β) ∧
    TendstoUniformlyOn (fun m p ↦ n m * (B' m p - B₀))
      (fun p ↦ B₀ ^ 2 * (configEnergyW l K Φ p.2.2.1 + kineticFluctV l ubar p.2.1 p.2.2.2))
      atTop Z ∧
    TendstoUniformlyOn B' (fun _ ↦ B₀) atTop Z := by
  intro n B'
  let V_Nl (m : ℕ) (p : Space3 × Space3 × (Fin l → Space3) × (Fin l → Space3)) : ℝ :=
    oneCellV_Nl (φ m) l ubar p.2.1 p.2.2.2
  obtain ⟨p₀, hp₀⟩ := hZ_ne
  obtain ⟨R₀, hR₀⟩ := hZ_uv.subset_closedBall
    (0 : Space3 × (Fin l → Space3) × (Fin l → Space3))
  let R₁ : ℝ := max R₀ 0
  let M_V : ℝ := (l : ℝ) * (2 * R₁ + ‖ubar‖) ^ 2
  have hMV_nn : 0 ≤ M_V := by positivity
  have hMV : ∀ p ∈ Z, kineticFluctV l ubar p.2.1 p.2.2.2 ≤ M_V ∧
      ‖∑ j : Fin l, (p.2.1 - ubar + p.2.2.2 j)‖ ^ 2 ≤ (l : ℝ) * M_V := fun p hp ↦ by
    have hnorm : ‖(p.2.1, p.2.2.1, p.2.2.2)‖ ≤ R₁ :=
      (mem_closedBall_zero_iff.mp (hR₀ ⟨p, hp, rfl⟩)).trans (le_max_left _ _)
    have hu : ‖p.2.1‖ ≤ R₁ := (norm_fst_le (p.2.1, p.2.2.1, p.2.2.2)).trans hnorm
    have hv : ∀ j : Fin l, ‖p.2.2.2 j‖ ≤ R₁ := fun j ↦
      (norm_le_pi_norm p.2.2.2 j).trans
        ((norm_snd_le (p.2.2.1, p.2.2.2)).trans ((norm_snd_le _).trans hnorm))
    have hterm : ∀ j : Fin l, ‖p.2.1 - ubar + p.2.2.2 j‖ ≤ 2 * R₁ + ‖ubar‖ := fun j ↦
      calc ‖p.2.1 - ubar + p.2.2.2 j‖
          ≤ ‖p.2.1 - ubar‖ + ‖p.2.2.2 j‖ := norm_add_le _ _
        _ ≤ (‖p.2.1‖ + ‖ubar‖) + R₁ := add_le_add (norm_sub_le _ _) (hv j)
        _ ≤ (R₁ + ‖ubar‖) + R₁ := by gcongr
        _ = 2 * R₁ + ‖ubar‖ := by ring
    have hV : kineticFluctV l ubar p.2.1 p.2.2.2 ≤ M_V := by
      rw [kineticFluctV_def]
      calc ∑ j : Fin l, ‖p.2.1 - ubar + p.2.2.2 j‖ ^ 2
          ≤ ∑ _j : Fin l, (2 * R₁ + ‖ubar‖) ^ 2 := Finset.sum_le_sum fun j _ ↦
            pow_le_pow_left₀ (norm_nonneg _) (hterm j) 2
        _ = M_V := by simp [M_V]
    have htri : ‖∑ j : Fin l, (p.2.1 - ubar + p.2.2.2 j)‖ ≤ (l : ℝ) * (2 * R₁ + ‖ubar‖) :=
      (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦ hterm j).trans_eq (by simp; ring))
    exact ⟨hV, (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans_eq (by dsimp only [M_V]; ring)⟩
  have hMW_nn : 0 ≤ M_W := (abs_nonneg _).trans (hMW p₀ hp₀)
  let M_tot : ℝ := M_W + M_V + (l : ℝ) * M_V
  have hM_tot : ∀ m, ∀ p ∈ Z, |configEnergyW l K Φ p.2.2.1 + V_Nl m p| ≤ M_tot :=
    fun m p hp ↦ by
      have hV1 : 0 ≤ kineticFluctV l ubar p.2.1 p.2.2.2 := by
        rw [kineticFluctV_def]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hV2 : 0 ≤ ((φ m - l : ℕ) : ℝ)⁻¹ * ‖∑ j : Fin l, (p.2.1 - ubar + p.2.2.2 j)‖ ^ 2 := by
        positivity
      have hV_le : |V_Nl m p| ≤ M_V + (l : ℝ) * M_V := by
        dsimp only [V_Nl]; rw [oneCellV_Nl_def, ← kineticFluctV_def,
          abs_of_nonneg (add_nonneg hV1 hV2)]
        rcases eq_or_lt_of_le (Nat.zero_le (φ m - l)) with h0 | hpos
        · have : ((φ m - l : ℕ) : ℝ) = 0 := by rw [← h0, Nat.cast_zero]
          rw [this, inv_zero, zero_mul, add_zero]
          linarith [(hMV p hp).1, mul_nonneg (Nat.cast_nonneg (α := ℝ) l) hMV_nn]
        · have hge1 : (1 : ℝ) ≤ ((φ m - l : ℕ) : ℝ) := by exact_mod_cast hpos
          have hinv : ((φ m - l : ℕ) : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hge1
          have h1 : ((φ m - l : ℕ) : ℝ)⁻¹ * ‖∑ j : Fin l, (p.2.1 - ubar + p.2.2.2 j)‖ ^ 2 ≤
              1 * ((l : ℝ) * M_V) := mul_le_mul hinv (hMV p hp).2 (sq_nonneg _) zero_le_one
          linarith [(hMV p hp).1]
      exact (abs_add_le _ _).trans (add_le_add (hMW p hp) hV_le)
        |>.trans_eq (by dsimp only [M_tot]; ring)
  have hV_unif : TendstoUniformlyOn V_Nl
      (fun p ↦ kineticFluctV l ubar p.2.1 p.2.2.2) atTop Z := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    have hnl : Tendsto (fun m ↦ ((φ m - l : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp ((tendsto_sub_atTop_nat l).comp hφ)
    filter_upwards [hnl.eventually_gt_atTop ((l : ℝ) * M_V / ε)] with m hm p hp
    have hpos : 0 < ((φ m - l : ℕ) : ℝ) := lt_of_le_of_lt (by positivity) hm
    dsimp only [V_Nl]; rw [oneCellV_Nl_def, ← kineticFluctV_def, Real.dist_eq,
      sub_add_cancel_left, abs_neg,
      abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hpos.le) (sq_nonneg _)), inv_mul_eq_div,
      div_lt_iff₀ hpos]
    calc ‖∑ j : Fin l, (p.2.1 - ubar + p.2.2.2 j)‖ ^ 2
        ≤ (l : ℝ) * M_V := (hMV p hp).2
      _ < ε * ((φ m - l : ℕ) : ℝ) := (div_lt_iff₀' hε).mp hm
  have hS_unif : TendstoUniformlyOn (fun m p ↦ configEnergyW l K Φ p.2.2.1 + V_Nl m p)
      (fun p ↦ configEnergyW l K Φ p.2.2.1 + kineticFluctV l ubar p.2.1 p.2.2.2) atTop Z :=
    (Metric.tendstoUniformlyOn_iff.mpr fun _ hε ↦
      Eventually.of_forall fun _ _ _ ↦ by simpa using hε).add hV_unif
  have hn_lim : Tendsto n atTop atTop :=
    ((tendsto_natCast_atTop_atTop.comp hφ).const_mul_atTop (by norm_num)).atTop_div_const
      (by norm_num)
  have hb'_lim : TendstoUniformlyOn (fun m p ↦ n m * (B' m p - B₀))
      (fun p ↦ B₀ ^ 2 * (configEnergyW l K Φ p.2.2.1 + kineticFluctV l ubar p.2.1 p.2.2.2))
      atTop Z := by
    rw [Metric.tendstoUniformlyOn_iff] at hS_unif ⊢; intro ε hε
    let L_b : ℝ := 2 * B₀ ^ 3 * M_tot ^ 2 + 1
    filter_upwards [hS_unif (ε / (2 * B₀ ^ 2)) (by positivity),
      hn_lim.eventually_gt_atTop (max (2 * B₀ * M_tot + 1) (2 * L_b / ε))] with m hm hn p hp
    have hn_pos : 0 < n m := by
      have : 2 * B₀ * M_tot + 1 ≤ max (2 * B₀ * M_tot + 1) (2 * L_b / ε) := le_max_left _ _
      linarith [mul_nonneg hB₀.le (by positivity : 0 ≤ M_tot)]
    have hS_bd := hM_tot m p hp
    have hden_pos : 1 / 2 < 1 - (B₀ / n m) * (configEnergyW l K Φ p.2.2.1 + V_Nl m p) := by
      have hgt : 2 * B₀ * M_tot + 1 < n m := lt_of_le_of_lt (le_max_left _ _) hn
      have hdiv : (B₀ / n m) * |configEnergyW l K Φ p.2.2.1 + V_Nl m p| ≤ B₀ * M_tot / n m := by
        rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hS_bd hB₀.le) hn_pos.le
      have hlt2 : B₀ * M_tot / n m < 1 / 2 := (div_lt_iff₀ hn_pos).mpr (by linarith)
      linarith [le_abs_self (configEnergyW l K Φ p.2.2.1 + V_Nl m p),
        mul_le_mul_of_nonneg_left (le_abs_self (configEnergyW l K Φ p.2.2.1 + V_Nl m p))
          (div_nonneg hB₀.le hn_pos.le)]
    let u : ℝ := (B₀ / n m) * (configEnergyW l K Φ p.2.2.1 + V_Nl m p)
    have hdu : 1 - u ≠ 0 := by dsimp only [u]; linarith
    have hB'_eq : n m * (B' m p - B₀) =
        B₀ ^ 2 * (configEnergyW l K Φ p.2.2.1 + V_Nl m p) / (1 - u) := by
      have hden_eq : 1 - (B₀ / n m) * configEnergyW l K Φ p.2.2.1 - (B₀ / n m) * V_Nl m p =
          1 - u := by dsimp only [u]; ring
      have hfrac : B₀ / (1 - u) - B₀ = B₀ * u / (1 - u) := by field_simp [hdu]; ring
      dsimp only [B']; rw [oneCellB_shifted_def]
      change n m * (B₀ / (1 - (B₀ / n m) * configEnergyW l K Φ p.2.2.1 -
        (B₀ / n m) * V_Nl m p) - B₀) = _
      rw [hden_eq, hfrac]; dsimp only [u]; field_simp [hn_pos.ne']
    have herr_inv : |B₀ ^ 2 * (configEnergyW l K Φ p.2.2.1 + V_Nl m p) / (1 - u) -
        B₀ ^ 2 * (configEnergyW l K Φ p.2.2.1 + V_Nl m p)| ≤ L_b / n m := by
      have hfrac : B₀ ^ 2 * (configEnergyW l K Φ p.2.2.1 + V_Nl m p) / (1 - u) -
          B₀ ^ 2 * (configEnergyW l K Φ p.2.2.1 + V_Nl m p) =
          B₀ ^ 2 * (configEnergyW l K Φ p.2.2.1 + V_Nl m p) * u / (1 - u) := by
        field_simp [hdu]; ring
      have hid : B₀ ^ 2 * (configEnergyW l K Φ p.2.2.1 + V_Nl m p) / (1 - u) -
          B₀ ^ 2 * (configEnergyW l K Φ p.2.2.1 + V_Nl m p) =
          B₀ ^ 3 * (configEnergyW l K Φ p.2.2.1 + V_Nl m p) ^ 2 / (n m * (1 - u)) := by
        rw [hfrac]; dsimp only [u]; field_simp [hn_pos.ne']
      rw [hid, abs_div, abs_of_pos (mul_pos hn_pos (by linarith))]
      have hnum : |B₀ ^ 3 * (configEnergyW l K Φ p.2.2.1 + V_Nl m p) ^ 2| ≤ B₀ ^ 3 * M_tot ^ 2 := by
        rw [abs_mul, abs_of_pos (pow_pos hB₀ 3), abs_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hS_bd 2)
          (pow_pos hB₀ 3).le
      calc |B₀ ^ 3 * (configEnergyW l K Φ p.2.2.1 + V_Nl m p) ^ 2| / (n m * (1 - u))
          ≤ (B₀ ^ 3 * M_tot ^ 2) / (n m * (1 / 2)) :=
            div_le_div₀ (by positivity) hnum (by positivity)
              (mul_le_mul_of_nonneg_left hden_pos.le hn_pos.le)
        _ = 2 * B₀ ^ 3 * M_tot ^ 2 / n m := by ring
        _ ≤ L_b / n m := div_le_div_of_nonneg_right (by dsimp only [L_b]; linarith) hn_pos.le
    have hL_lt : L_b / n m < ε / 2 := by
      have : 2 * L_b / ε < n m := lt_of_le_of_lt (le_max_right _ _) hn
      rw [div_lt_iff₀ hn_pos]; rw [div_lt_iff₀ hε] at this; linarith
    have hm_diff : |B₀ ^ 2 * (configEnergyW l K Φ p.2.2.1 + kineticFluctV l ubar p.2.1 p.2.2.2) -
        B₀ ^ 2 * (configEnergyW l K Φ p.2.2.1 + V_Nl m p)| < ε / 2 := by
      have hm1 : |(configEnergyW l K Φ p.2.2.1 + kineticFluctV l ubar p.2.1 p.2.2.2) -
          (configEnergyW l K Φ p.2.2.1 + V_Nl m p)| < ε / (2 * B₀ ^ 2) := by
        simpa [Real.dist_eq] using hm p hp
      rw [← mul_sub, abs_mul, abs_of_pos (sq_pos_of_pos hB₀)]
      exact (mul_lt_mul_of_pos_left hm1 (sq_pos_of_pos hB₀)).trans_eq (by field_simp [hB₀.ne'])
    rw [Real.dist_eq, hB'_eq, abs_sub_comm]
    have htri := abs_sub_le (B₀ ^ 2 * (configEnergyW l K Φ p.2.2.1 + V_Nl m p) / (1 - u))
      (B₀ ^ 2 * (configEnergyW l K Φ p.2.2.1 + V_Nl m p))
      (B₀ ^ 2 * (configEnergyW l K Φ p.2.2.1 + kineticFluctV l ubar p.2.1 p.2.2.2))
    rw [abs_sub_comm (B₀ ^ 2 * (configEnergyW l K Φ p.2.2.1 + V_Nl m p)) _] at htri
    linarith
  let M_β : ℝ := B₀ ^ 2 * (M_W + M_V)
  have hM_β_bd : ∀ p ∈ Z,
      |B₀ ^ 2 * (configEnergyW l K Φ p.2.2.1 + kineticFluctV l ubar p.2.1 p.2.2.2)| ≤ M_β :=
    fun p hp ↦ by
      rw [abs_mul, abs_of_pos (sq_pos_of_pos hB₀)]
      have hV0 : 0 ≤ kineticFluctV l ubar p.2.1 p.2.2.2 := by
        rw [kineticFluctV_def]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
        (add_le_add (hMW p hp) (by rw [abs_of_nonneg hV0]; exact (hMV p hp).1)))
        (sq_pos_of_pos hB₀).le
  have hB'_to_B0 : TendstoUniformlyOn B' (fun _ ↦ B₀) atTop Z := by
    rw [Metric.tendstoUniformlyOn_iff] at hb'_lim ⊢; intro ε hε
    filter_upwards [hb'_lim 1 zero_lt_one,
      hn_lim.eventually_gt_atTop (max 1 ((M_β + 1) / ε))] with m hm hn p hp
    have h1 : |n m * (B' m p - B₀) -
        B₀ ^ 2 * (configEnergyW l K Φ p.2.2.1 + kineticFluctV l ubar p.2.1 p.2.2.2)| < 1 := by
      simpa [Real.dist_eq, abs_sub_comm] using hm p hp
    have hn_pos : 0 < n m := lt_of_lt_of_le zero_lt_one ((le_max_left 1 _).trans hn.le)
    have hgt : (M_β + 1) / ε < n m := lt_of_le_of_lt (le_max_right _ _) hn
    have hnb : |n m * (B' m p - B₀)| ≤ M_β + 1 := by
      have h2 := abs_sub_le (n m * (B' m p - B₀))
        (B₀ ^ 2 * (configEnergyW l K Φ p.2.2.1 + kineticFluctV l ubar p.2.1 p.2.2.2)) 0
      simp only [sub_zero] at h2
      linarith [abs_lt.mp h1, hM_β_bd p hp]
    rw [abs_mul, abs_of_pos hn_pos] at hnb
    rw [Real.dist_eq, abs_sub_comm]
    calc |B' m p - B₀| ≤ (M_β + 1) / n m := (le_div_iff₀' hn_pos).mpr hnb
      _ < (M_β + 1) / ((M_β + 1) / ε) := by gcongr
      _ = ε := by field_simp [(by positivity : M_β + 1 ≠ 0)]
  exact ⟨⟨M_β, by positivity, hM_β_bd⟩, hb'_lim, hB'_to_B0⟩

/-- Uniform convergence `(6.30)` for the shifted-temperature `D_{Nkl}` power ratio
`(D_{Nkl}(x, ξ; ρ₀, B') / D_{Nkl}(x, ξ; ρ₀, B₀))^(n - k)` to
`exp (B₀² (W_l + V_l) / C(ρ₀, B₀) * ∂_b C(ρ₀, B₀))` on restricted sets. -/
theorem tendstoUniformlyOn_shifted_D_Nkl_ratio {Φ Φ' : ℝ → ℝ} {s δ : ℝ}
    (hΦ : HasMorreyPairPotential Φ Φ' s δ) (k k_ref : ℝ) (l : ℕ)
    {K D ρ₀ a d B₀ C_b : ℝ} (hK : 0 ≤ K) (hD : 0 < D) (hρ₀ : 0 < ρ₀) (ha : 0 ≤ a)
    (hB₀_mem : B₀ ∈ Ioo a d) {R : Set Space3} (hR_pos : 0 < volume.real R)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {C : ℝ → ℝ → ℝ}
    {Z : Set (Space3 × Space3 × (Fin l → Space3) × (Fin l → Space3))}
    (hZ_uv : IsBounded ((fun p : Space3 × Space3 × (Fin l → Space3) × (Fin l → Space3) ↦
      (p.2.1, p.2.2.1, p.2.2.2)) '' Z))
    {M_W : ℝ} (hMW : ∀ p ∈ Z, |configEnergyW l K Φ p.2.2.1| ≤ M_W)
    (hD_lim : let εm : ℕ → ℝ := fun m ↦ (ρ₀ * volume.real R / ((φ m : ℝ) * D)) ^ (1 / 3 : ℝ)
      TendstoUniformlyOn
        (fun m (q : (Space3 × Space3 × (Fin l → Space3) × (Fin l → Space3)) × ℝ) ↦
          D_Nkl (φ m) k_ref l K (εm m) Φ R (fun j ↦ q.1.1 + εm m • q.1.2.2.1 j) q.2)
        (fun q ↦ C ρ₀ q.2) atTop (Z ×ˢ Icc a d))
    (hC_pos : 0 < C ρ₀ B₀) (hCb : HasDerivAt (C ρ₀) C_b B₀) (ubar : Space3) :
    let n : ℕ → ℝ := fun m ↦ 3 * (φ m : ℝ) / 2
    let εm : ℕ → ℝ := fun m ↦ (ρ₀ * volume.real R / ((φ m : ℝ) * D)) ^ (1 / 3 : ℝ)
    let B' (m : ℕ) (p : Space3 × Space3 × (Fin l → Space3) × (Fin l → Space3)) : ℝ :=
      oneCellB_shifted (φ m) l K B₀ Φ ubar p.2.1 p.2.2.1 p.2.2.2
    TendstoUniformlyOn
      (fun m p ↦
        (D_Nkl (φ m) k l K (εm m) Φ R (fun j ↦ p.1 + εm m • p.2.2.1 j) (B' m p) /
          D_Nkl (φ m) k l K (εm m) Φ R (fun j ↦ p.1 + εm m • p.2.2.1 j) B₀) ^ (n m - k))
      (fun p ↦ Real.exp (B₀ ^ 2 *
        (configEnergyW l K Φ p.2.2.1 + kineticFluctV l ubar p.2.1 p.2.2.2) / C ρ₀ B₀ * C_b))
      atTop Z := by
  intro n εm B'
  rcases Z.eq_empty_or_nonempty with rfl | hZ_ne
  · exact tendstoUniformlyOn_empty
  have hB₀ : 0 < B₀ := ha.trans_lt hB₀_mem.1
  obtain ⟨⟨M_β, _, hM_β⟩, hb'_lim, _⟩ :=
    shifted_B_asymptotics K B₀ hB₀ Φ ubar hφ hZ_ne hZ_uv hMW
  exact tendstoUniformlyOn_D_Nkl_ratio_pow_of_n_sub hΦ k k_ref l hK hD hρ₀ ha hB₀_mem hR_pos
    hφ (fun m (p : Space3 × Space3 × (Fin l → Space3) × (Fin l → Space3)) (j : Fin l) ↦
      p.1 + εm m • p.2.2.1 j) hD_lim hC_pos hCb (b' := B') hM_β hb'_lim

/-! ### 2. `g_{N, k₁, l}(B') / g_{N, k₁, l}(B₀) → 1` (`φ_{Nl} / φ̃_{Nl} → 1`) and Exact `(6.31)` -/

private lemma tendstoUniformlyOn_mul_spl {α : Type*} {Z : Set α} {f₁ f₂ : ℕ → α → ℝ}
    {g₁ g₂ : α → ℝ} {M₁ M₂ : ℝ} (hM₁ : ∀ z ∈ Z, |g₁ z| ≤ M₁)
    (hM₂ : ∀ z ∈ Z, |g₂ z| ≤ M₂)
    (hf₁ : TendstoUniformlyOn f₁ g₁ atTop Z) (hf₂ : TendstoUniformlyOn f₂ g₂ atTop Z) :
    TendstoUniformlyOn (fun m z ↦ f₁ m z * f₂ m z) (fun z ↦ g₁ z * g₂ z) atTop Z := by
  rcases Z.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · exact tendstoUniformlyOn_empty
  have hM1_nn : 0 ≤ M₁ := (abs_nonneg _).trans (hM₁ z₀ hz₀)
  have hM2_nn : 0 ≤ M₂ := (abs_nonneg _).trans (hM₂ z₀ hz₀)
  rw [Metric.tendstoUniformlyOn_iff] at hf₁ hf₂ ⊢; intro ε hε
  let B₁ : ℝ := M₁ + 1; let B₂ : ℝ := M₂ + 2
  filter_upwards [hf₁ (ε / (2 * B₂)) (by positivity),
    hf₂ (min 1 (ε / (2 * B₁))) (by positivity)] with m hm1 hm2 z hz
  have h1 : |g₁ z - f₁ m z| < ε / (2 * B₂) := by simpa [Real.dist_eq] using hm1 z hz
  have h2_min : |g₂ z - f₂ m z| < min 1 (ε / (2 * B₁)) := by
    simpa [Real.dist_eq] using hm2 z hz
  have h2a : |g₂ z - f₂ m z| < 1 := h2_min.trans_le (min_le_left _ _)
  have h2 : |g₂ z - f₂ m z| < ε / (2 * B₁) := h2_min.trans_le (min_le_right _ _)
  have hf2_bd : |f₂ m z| ≤ M₂ + 1 := by
    have htri := abs_sub_le (f₂ m z) (g₂ z) 0; simp only [sub_zero] at htri
    rw [abs_sub_comm] at htri; linarith [hM₂ z hz]
  rw [Real.dist_eq, show g₁ z * g₂ z - f₁ m z * f₂ m z =
      g₁ z * (g₂ z - f₂ m z) + (g₁ z - f₁ m z) * f₂ m z by ring]
  have ha1 : |g₁ z * (g₂ z - f₂ m z)| < ε / 2 := by
    rw [abs_mul]
    calc |g₁ z| * |g₂ z - f₂ m z| ≤ B₁ * |g₂ z - f₂ m z| :=
          mul_le_mul_of_nonneg_right ((hM₁ z hz).trans (by dsimp only [B₁]; linarith))
            (abs_nonneg _)
      _ < B₁ * (ε / (2 * B₁)) := mul_lt_mul_of_pos_left h2 (by positivity)
      _ = ε / 2 := by field_simp [(by positivity : B₁ ≠ 0)]
  have ha2 : |(g₁ z - f₁ m z) * f₂ m z| < ε / 2 := by
    rw [abs_mul]
    calc |g₁ z - f₁ m z| * |f₂ m z| ≤ |g₁ z - f₁ m z| * B₂ :=
          mul_le_mul_of_nonneg_left (hf2_bd.trans (by dsimp only [B₂]; linarith)) (abs_nonneg _)
      _ < (ε / (2 * B₂)) * B₂ := mul_lt_mul_of_pos_right h1 (by positivity)
      _ = ε / 2 := by field_simp [(by positivity : B₂ ≠ 0)]
  exact (abs_add_le _ _).trans_lt (add_lt_add ha1 ha2) |>.trans_eq (add_halves ε)

private lemma tendstoUniformlyOn_C_Nkl_at_B_shifted {Φ Φ' : ℝ → ℝ} {s δ : ℝ}
    (hΦ : HasMorreyPairPotential Φ Φ' s δ) (k : ℝ) (l : ℕ)
    {K D ρ₀ B₀ : ℝ} (hK : 0 ≤ K) (hD : 0 < D) (hρ₀ : 0 < ρ₀) (hB₀ : 0 < B₀)
    {R : Set Space3} (hR_pos : 0 < volume.real R) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {C : ℝ → ℝ → ℝ}
    (hlim : ∀ Kset : Set (ℝ × ℝ), Kset ⊆ Set.Ioi 0 ×ˢ Set.Ici 0 → IsCompact Kset →
      TendstoUniformlyOn (fun m (p : ℝ × ℝ) ↦ C_Nkl_rho (φ m) 0 l K D Φ R p.1 p.2)
        (fun p ↦ C p.1 p.2) atTop Kset)
    {α : Type*} {Z : Set α} {b' : ℕ → α → ℝ}
    (hb' : TendstoUniformlyOn b' (fun _ ↦ B₀) atTop Z) :
    let εm : ℕ → ℝ := fun m ↦ (ρ₀ * volume.real R / ((φ m : ℝ) * D)) ^ (1 / 3 : ℝ)
    TendstoUniformlyOn (fun m z ↦ C_Nkl (φ m) k l K (εm m) Φ R (b' m z))
      (fun _ ↦ C ρ₀ B₀) atTop Z := by
  intro εm
  let a₁ : ℝ := B₀ / 2; let d₁ : ℝ := B₀ + 1
  have hKsub : ({ρ₀} : Set ℝ) ×ˢ Icc a₁ d₁ ⊆ Set.Ioi 0 ×ˢ Set.Ici 0 := fun p hp ↦
    ⟨by rw [mem_singleton_iff.mp hp.1]; exact hρ₀, (half_pos hB₀).le.trans hp.2.1⟩
  have hCk_unif := tendstoUniformlyOn_C_Nkl_rho_of_zero hΦ k l hK hD hR_pos hφ hlim
    ({ρ₀} ×ˢ Icc a₁ d₁) hKsub (isCompact_singleton.prod isCompact_Icc)
  have hC_cont := C_limit_continuousOn hΦ hK hD hR_pos hφ hlim
  have hb_cont : ContinuousAt (C ρ₀) B₀ := by
    have hmem : Set.Ioi (0 : ℝ) ×ˢ Set.Ici (0 : ℝ) ∈ 𝓝 (ρ₀, B₀) := by
      rw [nhds_prod_eq]; exact Filter.prod_mem_prod (Ioi_mem_nhds hρ₀) (Ici_mem_nhds hB₀)
    exact ((hC_cont.continuousWithinAt
      (Set.mk_mem_prod (Set.mem_Ioi.mpr hρ₀) (Set.mem_Ici.mpr hB₀.le))).continuousAt hmem).comp
      (continuous_const.prodMk continuous_id).continuousAt
  rw [Metric.tendstoUniformlyOn_iff] at hCk_unif hb' ⊢; intro ε hε
  obtain ⟨δ_c, hδ_c, hδ_cb⟩ := Metric.continuousAt_iff.mp hb_cont (ε / 2) (half_pos hε)
  let r_b : ℝ := min (min (B₀ / 2) 1) δ_c
  filter_upwards [hCk_unif (ε / 2) (half_pos hε),
    hb' r_b (lt_min (lt_min (half_pos hB₀) zero_lt_one) hδ_c)] with m hmC hmb z hz
  have hb_dist := hmb z hz; rw [Real.dist_eq] at hb_dist
  have hb_in : b' m z ∈ Icc a₁ d₁ := by
    have hlt1 := abs_lt.mp (hb_dist.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    have hlt2 := abs_lt.mp (hb_dist.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
    exact ⟨by dsimp only [a₁]; linarith, by dsimp only [d₁]; linarith⟩
  have h1 : |C ρ₀ (b' m z) - C_Nkl (φ m) k l K (εm m) Φ R (b' m z)| < ε / 2 := by
    simpa only [Real.dist_eq, C_Nkl_rho_def, εm] using hmC (ρ₀, b' m z) ⟨mem_singleton ρ₀, hb_in⟩
  have h2 : |C ρ₀ (b' m z) - C ρ₀ B₀| < ε / 2 := by
    simpa [Real.dist_eq] using hδ_cb (by
      rw [Real.dist_eq, abs_sub_comm]; exact hb_dist.trans_le (min_le_right _ _))
  rw [Real.dist_eq]
  have htri := abs_sub_le (C ρ₀ B₀) (C ρ₀ (b' m z)) (C_Nkl (φ m) k l K (εm m) Φ R (b' m z))
  rw [abs_sub_comm (C ρ₀ B₀) (C ρ₀ (b' m z))] at htri
  linarith

/-- Uniform convergence `(6.30)` -> `g_{N, k₁, l}(x, ξ; ρ₀, B') / g_{N, k₁, l}(x, ξ; ρ₀, B₀) → 1`
(hence `φ_{Nl} / φ̃_{Nl} → 1`, line 2383 of `arXiv:2608.10612v1`) and uniform difference vanishing
`g_{N, k₁, l}(x, ξ; ρ₀, B') - g_{N, k₁, l}(x, ξ; ρ₀, B₀) → 0` under `(6.3)`. -/
theorem tendstoUniformlyOn_g_Nkl_shifted_div_unshifted {Φ Φ' : ℝ → ℝ} {s δ : ℝ}
    (hΦ : HasMorreyPairPotential Φ Φ' s δ) (l : ℕ)
    {K D ρ₀ a d B₀ C_b m_corr M_corr : ℝ} (hK : 0 ≤ K) (hD : 0 < D) (hρ₀ : 0 < ρ₀)
    (ha : 0 ≤ a) (hB₀_mem : B₀ ∈ Ioo a d) (hm_pos : 0 < m_corr)
    {R : Set Space3} (hR_pos : 0 < volume.real R) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {C : ℝ → ℝ → ℝ}
    (hlim : ∀ Kset : Set (ℝ × ℝ), Kset ⊆ Set.Ioi 0 ×ˢ Set.Ici 0 → IsCompact Kset →
      TendstoUniformlyOn (fun m (p : ℝ × ℝ) ↦ C_Nkl_rho (φ m) 0 l K D Φ R p.1 p.2)
        (fun p ↦ C p.1 p.2) atTop Kset)
    (hC_pos : 0 < C ρ₀ B₀) (hCb : HasDerivAt (C ρ₀) C_b B₀) (ubar : Space3)
    {Z : Set (Space3 × Space3 × (Fin l → Space3) × (Fin l → Space3))}
    (hZ_uv : IsBounded ((fun p : Space3 × Space3 × (Fin l → Space3) × (Fin l → Space3) ↦
      (p.2.1, p.2.2.1, p.2.2.2)) '' Z))
    {M_W : ℝ} (hMW : ∀ p ∈ Z, |configEnergyW l K Φ p.2.2.1| ≤ M_W)
    (hg_bd : ∀ᶠ m in atTop, ∀ p ∈ Z, ∀ b ∈ Icc a d,
      let εm := (ρ₀ * volume.real R / ((φ m : ℝ) * D)) ^ (1 / 3 : ℝ)
      let k₁ := (3 * (l : ℝ) + 5) / 2
      m_corr ≤ g_Nkl (φ m) k₁ l K εm Φ R p.1 p.2.2.1 b ∧
        g_Nkl (φ m) k₁ l K εm Φ R p.1 p.2.2.1 b ≤ M_corr) :
    let k₁ : ℝ := (3 * (l : ℝ) + 5) / 2
    let εm : ℕ → ℝ := fun m ↦ (ρ₀ * volume.real R / ((φ m : ℝ) * D)) ^ (1 / 3 : ℝ)
    let B' (m : ℕ) (p : Space3 × Space3 × (Fin l → Space3) × (Fin l → Space3)) : ℝ :=
      oneCellB_shifted (φ m) l K B₀ Φ ubar p.2.1 p.2.2.1 p.2.2.2
    TendstoUniformlyOn
      (fun m p ↦ g_Nkl (φ m) k₁ l K (εm m) Φ R p.1 p.2.2.1 (B' m p) /
        g_Nkl (φ m) k₁ l K (εm m) Φ R p.1 p.2.2.1 B₀)
      (fun _ ↦ (1 : ℝ)) atTop Z ∧
    TendstoUniformlyOn
      (fun m p ↦ g_Nkl (φ m) k₁ l K (εm m) Φ R p.1 p.2.2.1 (B' m p) -
        g_Nkl (φ m) k₁ l K (εm m) Φ R p.1 p.2.2.1 B₀)
      (fun _ ↦ (0 : ℝ)) atTop Z := by
  intro k₁ εm B'
  let n : ℕ → ℝ := fun m ↦ 3 * (φ m : ℝ) / 2
  rcases Z.eq_empty_or_nonempty with rfl | hZ_ne
  · exact ⟨tendstoUniformlyOn_empty, tendstoUniformlyOn_empty⟩
  have hB₀ : 0 < B₀ := ha.trans_lt hB₀_mem.1
  let k₀ : ℝ := 5 / 2
  have hD_lim := tendstoUniformlyOn_D_Nkl_of_g_bounds hΦ l hK hD hρ₀ ha hm_pos hR_pos hφ hlim
    (fun m (p : Space3 × Space3 × (Fin l → Space3) × (Fin l → Space3)) (j : Fin l) ↦
      p.1 + εm m • p.2.2.1 j) (by simpa only [g_Nkl_def] using hg_bd)
  have hD_rat := tendstoUniformlyOn_shifted_D_Nkl_ratio hΦ k₁ k₁ l hK hD hρ₀ ha hB₀_mem hR_pos
    hφ hZ_uv hMW hD_lim hC_pos hCb ubar
  obtain ⟨⟨M_β, _, hM_β⟩, hb'_lim, hB'_to_B0⟩ :=
    shifted_B_asymptotics K B₀ hB₀ Φ ubar hφ hZ_ne hZ_uv hMW
  have hC_rat0 : TendstoUniformlyOn
      (fun m p ↦ (C_Nkl (φ m) k₀ l K (εm m) Φ R (B' m p) /
        C_Nkl (φ m) k₀ l K (εm m) Φ R B₀) ^ (n m - k₀))
      (fun p ↦ Real.exp (B₀ ^ 2 *
        (configEnergyW l K Φ p.2.2.1 + kineticFluctV l ubar p.2.1 p.2.2.2) / C ρ₀ B₀ * C_b))
      atTop Z := by
    have h1 := tendstoUniformlyOn_C_Nkl_ratio_pow_of_n_sub hΦ k₀ l hK hD hρ₀ hB₀ hR_pos hφ hlim
      hC_pos hCb (b' := B') hM_β hb'_lim
    simpa only [C_Nkl_rho_def, εm, n] using h1
  have hCB'_lim := tendstoUniformlyOn_C_Nkl_at_B_shifted hΦ k₀ l hK hD hρ₀ hB₀ hR_pos hφ hlim
    hB'_to_B0
  have hCB0_lim := tendstoUniformlyOn_C_Nkl_at_B_shifted hΦ k₀ l hK hD hρ₀ hB₀ hR_pos hφ hlim
    (Z := Z) (b' := fun _ _ ↦ B₀)
    (Metric.tendstoUniformlyOn_iff.mpr fun _ hε ↦ Eventually.of_forall fun _ _ _ ↦ by simpa)
  have hC_pow_diff : TendstoUniformlyOn
      (fun m p ↦ (C_Nkl (φ m) k₀ l K (εm m) Φ R (B' m p) /
        C_Nkl (φ m) k₀ l K (εm m) Φ R B₀) ^ (k₀ - k₁))
      (fun _ ↦ (1 : ℝ)) atTop Z := by
    have hquot : TendstoUniformlyOn
        (fun m p ↦ C_Nkl (φ m) k₀ l K (εm m) Φ R (B' m p) /
          C_Nkl (φ m) k₀ l K (εm m) Φ R B₀)
        (fun _ ↦ (1 : ℝ)) atTop Z := by
      rw [Metric.tendstoUniformlyOn_iff] at hCB'_lim hCB0_lim ⊢; intro ε hε
      filter_upwards [hCB'_lim (min (C ρ₀ B₀ / 4) (ε * (C ρ₀ B₀ / 2) / 2)) (by positivity),
        hCB0_lim (min (C ρ₀ B₀ / 2) (ε * (C ρ₀ B₀ / 2) / 2)) (by positivity)] with m hm1 hm2 p hp
      have h1 := hm1 p hp; have h2 := hm2 p hp
      dsimp only [εm, B'] at h1 h2 ⊢
      rw [Real.dist_eq] at h1 h2 ⊢
      have hC0_gt : C ρ₀ B₀ / 2 < C_Nkl (φ m) k₀ l K (εm m) Φ R B₀ := by
        linarith [(abs_lt.mp (h2.trans_le (min_le_left _ _))).2]
      have hC0_pos : 0 < C_Nkl (φ m) k₀ l K (εm m) Φ R B₀ := by linarith
      rw [show (1 : ℝ) - C_Nkl (φ m) k₀ l K (εm m) Φ R (B' m p) /
          C_Nkl (φ m) k₀ l K (εm m) Φ R B₀ =
          ((C_Nkl (φ m) k₀ l K (εm m) Φ R B₀ - C ρ₀ B₀) +
            (C ρ₀ B₀ - C_Nkl (φ m) k₀ l K (εm m) Φ R (B' m p))) /
            C_Nkl (φ m) k₀ l K (εm m) Φ R B₀ by field_simp [hC0_pos.ne']; ring,
        abs_div, abs_of_pos hC0_pos, div_lt_iff₀ hC0_pos]
      have hd1 := h1.trans_le (min_le_right _ _)
      have hd2 := h2.trans_le (min_le_right _ _)
      rw [abs_sub_comm] at hd2
      calc |(C_Nkl (φ m) k₀ l K (εm m) Φ R B₀ - C ρ₀ B₀) +
            (C ρ₀ B₀ - C_Nkl (φ m) k₀ l K (εm m) Φ R (B' m p))|
          < ε * (C ρ₀ B₀ / 2) / 2 + ε * (C ρ₀ B₀ / 2) / 2 :=
            (abs_add_le _ _).trans_lt (add_lt_add hd2 hd1)
        _ = ε * (C ρ₀ B₀ / 2) := add_halves _
        _ < ε * C_Nkl (φ m) k₀ l K (εm m) Φ R B₀ := mul_lt_mul_of_pos_left hC0_gt hε
    have hrpow_cont : ContinuousAt (fun x : ℝ ↦ x ^ (k₀ - k₁)) 1 :=
      Real.continuousAt_rpow_const 1 (k₀ - k₁) (Or.inl one_ne_zero)
    rw [Metric.tendstoUniformlyOn_iff] at hquot ⊢; intro ε hε
    obtain ⟨δ_r, hδ_r, hδ_rb⟩ := Metric.continuousAt_iff.mp hrpow_cont ε hε
    filter_upwards [hquot δ_r hδ_r] with m hm p hp
    have hd := hm p hp; rw [Real.dist_eq, abs_sub_comm] at hd
    simpa [Real.dist_eq, abs_sub_comm, Real.one_rpow] using hδ_rb (by rwa [Real.dist_eq])
  let E_lim := fun p : Space3 × Space3 × (Fin l → Space3) × (Fin l → Space3) ↦
    Real.exp (B₀ ^ 2 *
      (configEnergyW l K Φ p.2.2.1 + kineticFluctV l ubar p.2.1 p.2.2.2) / C ρ₀ B₀ * C_b)
  let M_E : ℝ := Real.exp (M_β * |C_b| / C ρ₀ B₀)
  have hE_bd : ∀ p ∈ Z, |E_lim p| ≤ M_E ∧ M_E⁻¹ ≤ E_lim p := fun p hp ↦ by
    dsimp only [E_lim, M_E]
    have hexp_abs : |B₀ ^ 2 * (configEnergyW l K Φ p.2.2.1 +
        kineticFluctV l ubar p.2.1 p.2.2.2) / C ρ₀ B₀ * C_b| ≤ M_β * |C_b| / C ρ₀ B₀ := by
      rw [abs_mul, abs_div, abs_of_pos hC_pos, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hM_β p hp) (abs_nonneg _)) hC_pos.le
    rw [abs_of_pos (Real.exp_pos _), ← Real.exp_neg]
    exact ⟨Real.exp_le_exp.mpr (abs_le.mp hexp_abs).2,
      Real.exp_le_exp.mpr (by linarith [(abs_le.mp hexp_abs).1])⟩
  have hC_rat_k1 : TendstoUniformlyOn
      (fun m p ↦ (C_Nkl (φ m) k₀ l K (εm m) Φ R (B' m p) /
        C_Nkl (φ m) k₀ l K (εm m) Φ R B₀) ^ (n m - k₁))
      E_lim atTop Z := by
    have hmul := (tendstoUniformlyOn_mul_spl (fun p hp ↦ (hE_bd p hp).1)
      (fun _ _ ↦ by norm_num : ∀ p ∈ Z, |(1 : ℝ)| ≤ 1) hC_rat0 hC_pow_diff).congr_right
      fun _ _ ↦ mul_one _
    refine hmul.congr ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hCB'_lim (C ρ₀ B₀ / 2) (half_pos hC_pos),
      Metric.tendstoUniformlyOn_iff.mp hCB0_lim (C ρ₀ B₀ / 2) (half_pos hC_pos)]
      with m hm1 hm2 p hp
    have h1 : 0 < C_Nkl (φ m) k₀ l K (εm m) Φ R (B' m p) := by
      linarith [(abs_lt.mp (by simpa [Real.dist_eq] using hm1 p hp)).2]
    have h2 : 0 < C_Nkl (φ m) k₀ l K (εm m) Φ R B₀ := by
      linarith [(abs_lt.mp (by simpa [Real.dist_eq] using hm2 p hp)).2]
    dsimp only
    rw [← Real.rpow_add (div_pos h1 h2), show n m - k₀ + (k₀ - k₁) = n m - k₁ by ring]
  have hinv_C : TendstoUniformlyOn
      (fun m p ↦ ((C_Nkl (φ m) k₀ l K (εm m) Φ R (B' m p) /
        C_Nkl (φ m) k₀ l K (εm m) Φ R B₀) ^ (n m - k₁))⁻¹)
      (fun p ↦ (E_lim p)⁻¹) atTop Z := by
    rw [Metric.tendstoUniformlyOn_iff] at hC_rat_k1 ⊢; intro ε hε
    have hME_pos : 0 < M_E := Real.exp_pos _
    filter_upwards [hC_rat_k1 (min (M_E⁻¹ / 2) (ε * (M_E⁻¹ ^ 2 / 2))) (by positivity)]
      with m hm p hp
    have hd := hm p hp; rw [Real.dist_eq] at hd ⊢
    have hElb := (hE_bd p hp).2
    have hC_gt : M_E⁻¹ / 2 < (C_Nkl (φ m) k₀ l K (εm m) Φ R (B' m p) /
        C_Nkl (φ m) k₀ l K (εm m) Φ R B₀) ^ (n m - k₁) := by
      linarith [(abs_lt.mp (hd.trans_le (min_le_left _ _))).2]
    have hC_pos' : 0 < (C_Nkl (φ m) k₀ l K (εm m) Φ R (B' m p) /
        C_Nkl (φ m) k₀ l K (εm m) Φ R B₀) ^ (n m - k₁) :=
      lt_trans (half_pos (inv_pos.mpr hME_pos)) hC_gt
    have hE_pos : 0 < E_lim p := lt_of_lt_of_le (inv_pos.mpr hME_pos) hElb
    rw [inv_sub_inv hE_pos.ne' hC_pos'.ne', abs_div, abs_sub_comm,
      abs_of_pos (mul_pos hE_pos hC_pos'), div_lt_iff₀ (mul_pos hE_pos hC_pos')]
    have hden : M_E⁻¹ ^ 2 / 2 ≤ E_lim p * (C_Nkl (φ m) k₀ l K (εm m) Φ R (B' m p) /
        C_Nkl (φ m) k₀ l K (εm m) Φ R B₀) ^ (n m - k₁) := by
      calc M_E⁻¹ ^ 2 / 2 = M_E⁻¹ * (M_E⁻¹ / 2) := by ring
        _ ≤ E_lim p * (C_Nkl (φ m) k₀ l K (εm m) Φ R (B' m p) /
              C_Nkl (φ m) k₀ l K (εm m) Φ R B₀) ^ (n m - k₁) :=
            mul_le_mul hElb hC_gt.le (half_pos (inv_pos.mpr hME_pos)).le hE_pos.le
    exact (hd.trans_le (min_le_right _ _)).trans_le (mul_le_mul_of_nonneg_left hden hε.le)
  have hprod_one : TendstoUniformlyOn
      (fun m p ↦ (D_Nkl (φ m) k₁ l K (εm m) Φ R (fun j ↦ p.1 + εm m • p.2.2.1 j) (B' m p) /
          D_Nkl (φ m) k₁ l K (εm m) Φ R (fun j ↦ p.1 + εm m • p.2.2.1 j) B₀) ^ (n m - k₁) *
        ((C_Nkl (φ m) k₀ l K (εm m) Φ R (B' m p) /
          C_Nkl (φ m) k₀ l K (εm m) Φ R B₀) ^ (n m - k₁))⁻¹)
      (fun _ ↦ (1 : ℝ)) atTop Z := by
    refine (tendstoUniformlyOn_mul_spl (fun p hp ↦ (hE_bd p hp).1)
      (fun p hp ↦ by
        rw [abs_of_pos (inv_pos.mpr (lt_of_lt_of_le (inv_pos.mpr (Real.exp_pos _)) (hE_bd p hp).2))]
        exact inv_le_of_inv_le₀ (Real.exp_pos _) (hE_bd p hp).2)
      hD_rat hinv_C).congr_right fun p _ ↦ mul_inv_cancel₀ (Real.exp_pos _).ne'
  have hn_lim : Tendsto n atTop atTop :=
    ((tendsto_natCast_atTop_atTop.comp hφ).const_mul_atTop (by norm_num)).atTop_div_const
      (by norm_num)
  have hD_B0_pos : ∀ᶠ m in atTop, ∀ p ∈ Z,
      0 < D_Nkl (φ m) k₁ l K (εm m) Φ R (fun j ↦ p.1 + εm m • p.2.2.1 j) B₀ := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hD_lim (C ρ₀ B₀ / 2) (half_pos hC_pos)]
      with m hm p hp
    have h1 := hm (p, B₀) ⟨hp, Ioo_subset_Icc_self hB₀_mem⟩; rw [Real.dist_eq] at h1
    linarith [(abs_lt.mp h1).2]
  have hquot_g : TendstoUniformlyOn
      (fun m p ↦ g_Nkl (φ m) k₁ l K (εm m) Φ R p.1 p.2.2.1 (B' m p) /
        g_Nkl (φ m) k₁ l K (εm m) Φ R p.1 p.2.2.1 B₀)
      (fun _ ↦ (1 : ℝ)) atTop Z := by
    refine hprod_one.congr ?_
    filter_upwards [hn_lim.eventually_gt_atTop k₁, hD_B0_pos,
      Metric.tendstoUniformlyOn_iff.mp hCB'_lim (C ρ₀ B₀ / 2) (half_pos hC_pos),
      Metric.tendstoUniformlyOn_iff.mp hCB0_lim (C ρ₀ B₀ / 2) (half_pos hC_pos)]
      with m hnk hD0 hmCB' hmCB0 p hp
    have hp_pos : 0 < n m - k₁ := sub_pos.mpr hnk
    have hCB'p : 0 < C_Nkl (φ m) k₀ l K (εm m) Φ R (B' m p) := by
      linarith [(abs_lt.mp (by simpa [Real.dist_eq] using hmCB' p hp)).2]
    have hCB0p : 0 < C_Nkl (φ m) k₀ l K (εm m) Φ R B₀ := by
      linarith [(abs_lt.mp (by simpa [Real.dist_eq] using hmCB0 p hp)).2]
    have hD0p := hD0 p hp
    have hrpow_D : ∀ b : ℝ,
        D_Nkl (φ m) k₁ l K (εm m) Φ R (fun j ↦ p.1 + εm m • p.2.2.1 j) b ^ (n m - k₁) =
          D_Nkl_pow (φ m) k₁ l K (εm m) Φ R (fun j ↦ p.1 + εm m • p.2.2.1 j) b := fun b ↦ by
      rw [D_Nkl_def, ← Real.rpow_mul (D_Nkl_pow_nonneg ..), inv_mul_cancel₀ hp_pos.ne',
        Real.rpow_one]
    dsimp only
    rw [g_Nkl_def, g_Nkl_def, gamma_Nkl_def, gamma_Nkl_def,
      Real.div_rpow (D_Nkl_nonneg ..) hD0p.le, Real.div_rpow hCB'p.le hCB0p.le,
      hrpow_D (B' m p), hrpow_D B₀]
    have hne1 : D_Nkl_pow (φ m) k₁ l K (εm m) Φ R (fun j ↦ p.1 + εm m • p.2.2.1 j) B₀ ≠ 0 := by
      rw [← hrpow_D B₀]; exact (Real.rpow_pos_of_pos hD0p _).ne'
    have hne2 : C_Nkl (φ m) k₀ l K (εm m) Φ R (B' m p) ^ (n m - k₁) ≠ 0 :=
      (Real.rpow_pos_of_pos hCB'p _).ne'
    have hne3 : C_Nkl (φ m) k₀ l K (εm m) Φ R B₀ ^ (n m - k₁) ≠ 0 :=
      (Real.rpow_pos_of_pos hCB0p _).ne'
    dsimp only [k₀, n] at hne2 hne3 ⊢
    field_simp [hne1, hne2, hne3]
  refine ⟨hquot_g, ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  have hM_pos : 0 < max M_corr 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hquot_g (ε / max M_corr 1)
    (div_pos hε hM_pos), hg_bd] with m hq hgb p hp
  have hgb0 := hgb p hp B₀ (Ioo_subset_Icc_self hB₀_mem)
  have hg0_pos : 0 < g_Nkl (φ m) k₁ l K (εm m) Φ R p.1 p.2.2.1 B₀ := hm_pos.trans_le hgb0.1
  have hq_lt : |g_Nkl (φ m) k₁ l K (εm m) Φ R p.1 p.2.2.1 (B' m p) /
      g_Nkl (φ m) k₁ l K (εm m) Φ R p.1 p.2.2.1 B₀ - 1| < ε / max M_corr 1 := by
    simpa [Real.dist_eq, abs_sub_comm] using hq p hp
  rw [Real.dist_eq, zero_sub, abs_neg,
    show g_Nkl (φ m) k₁ l K (εm m) Φ R p.1 p.2.2.1 (B' m p) -
        g_Nkl (φ m) k₁ l K (εm m) Φ R p.1 p.2.2.1 B₀ =
      (g_Nkl (φ m) k₁ l K (εm m) Φ R p.1 p.2.2.1 (B' m p) /
        g_Nkl (φ m) k₁ l K (εm m) Φ R p.1 p.2.2.1 B₀ - 1) *
        g_Nkl (φ m) k₁ l K (εm m) Φ R p.1 p.2.2.1 B₀ by field_simp [hg0_pos.ne'],
    abs_mul, abs_of_pos hg0_pos]
  calc |g_Nkl (φ m) k₁ l K (εm m) Φ R p.1 p.2.2.1 (B' m p) /
        g_Nkl (φ m) k₁ l K (εm m) Φ R p.1 p.2.2.1 B₀ - 1| *
        g_Nkl (φ m) k₁ l K (εm m) Φ R p.1 p.2.2.1 B₀
      ≤ |g_Nkl (φ m) k₁ l K (εm m) Φ R p.1 p.2.2.1 (B' m p) /
          g_Nkl (φ m) k₁ l K (εm m) Φ R p.1 p.2.2.1 B₀ - 1| * max M_corr 1 :=
        mul_le_mul_of_nonneg_left (hgb0.2.trans (le_max_left _ _)) (abs_nonneg _)
    _ < (ε / max M_corr 1) * max M_corr 1 := mul_lt_mul_of_pos_right hq_lt hM_pos
    _ = ε := div_mul_cancel₀ ε hM_pos.ne'

/-- Assembly of `(6.30)` and `(6.31)`: whenever `g_{N, k₁, l}(x, ξ; ρ₀, B₀) → g_raw(x, u, ξ, v)`
uniformly on `Z` under `(6.3)`, defining the physical correlation limit
`g_phys := (1 - (B₀ / C₀) * C_b)^{-3l/2} * C₀^{-3l/2} * g_raw` simultaneously yields:
1. `D_{N, 0, l}(x, ξ; B₀)^n / C_{N, 0, l}(B₀)^n → g_phys` uniformly on `Z`;
2. `phiNl_oneCell_repaired → (A₀ / π)^{3l/2} exp (-A₀ (V_l + W_l)) ρ₀^l g_phys` uniformly on `Z`
   (matching `gibbsLocalPhi` `(6.1)` with dressed inverse temperature `A₀` `(6.5)`);
3. `phiNl_oneCell → C₀^{3l/2} * (A₀ / π)^{3l/2} exp (-A₀ (V_l + W_l)) ρ₀^l g_phys` uniformly on
   `Z`. -/
theorem tendstoUniformlyOn_phiNl_repaired_of_g_Nkl {Φ Φ' : ℝ → ℝ} {s δ : ℝ}
    (hΦ : HasMorreyPairPotential Φ Φ' s δ) (l : ℕ)
    {K D ρ₀ a d B₀ C_b m_corr M_corr : ℝ} (hK : 0 ≤ K) (hD : 0 < D) (hρ₀ : 0 < ρ₀)
    (ha : 0 < a) (hB₀_mem : B₀ ∈ Ioo a d) (hm_pos : 0 < m_corr)
    {R : Set Space3} (hR_pos : 0 < volume.real R) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {C : ℝ → ℝ → ℝ}
    (hlim : ∀ Kset : Set (ℝ × ℝ), Kset ⊆ Set.Ioi 0 ×ˢ Set.Ici 0 → IsCompact Kset →
      TendstoUniformlyOn (fun m (p : ℝ × ℝ) ↦ C_Nkl_rho (φ m) 0 l K D Φ R p.1 p.2)
        (fun p ↦ C p.1 p.2) atTop Kset)
    (hC_pos : 0 < C ρ₀ B₀) (hCb : HasDerivAt (C ρ₀) C_b B₀) (ubar : Space3)
    {Z : Set (Space3 × Space3 × (Fin l → Space3) × (Fin l → Space3))}
    (hZ_uv : IsBounded ((fun p : Space3 × Space3 × (Fin l → Space3) × (Fin l → Space3) ↦
      (p.2.1, p.2.2.1, p.2.2.2)) '' Z))
    {M_W : ℝ} (hMW : ∀ p ∈ Z, |configEnergyW l K Φ p.2.2.1| ≤ M_W)
    (hg_bd : ∀ᶠ m in atTop, ∀ p ∈ Z, ∀ b ∈ Icc a d,
      let εm := (ρ₀ * volume.real R / ((φ m : ℝ) * D)) ^ (1 / 3 : ℝ)
      let k₁ := (3 * (l : ℝ) + 5) / 2
      m_corr ≤ g_Nkl (φ m) k₁ l K εm Φ R p.1 p.2.2.1 b ∧
        g_Nkl (φ m) k₁ l K εm Φ R p.1 p.2.2.1 b ≤ M_corr)
    {g_raw : Space3 × Space3 × (Fin l → Space3) × (Fin l → Space3) → ℝ}
    (hg_unif : let εm := fun m ↦ (ρ₀ * volume.real R / ((φ m : ℝ) * D)) ^ (1 / 3 : ℝ)
      let k₁ := (3 * (l : ℝ) + 5) / 2
      TendstoUniformlyOn (fun m p ↦ g_Nkl (φ m) k₁ l K (εm m) Φ R p.1 p.2.2.1 B₀)
        g_raw atTop Z) :
    let εm : ℕ → ℝ := fun m ↦ (ρ₀ * volume.real R / ((φ m : ℝ) * D)) ^ (1 / 3 : ℝ)
    let A₀ : ℝ := dressedTempInv B₀ (C ρ₀ B₀) C_b
    let r_dress : ℝ := 1 - (B₀ / C ρ₀ B₀) * C_b
    let g_phys := fun p ↦
      r_dress ^ (-(3 * (l : ℝ) / 2)) * (C ρ₀ B₀) ^ (-(3 * (l : ℝ) / 2)) * g_raw p
    let phi_lim := fun p : Space3 × Space3 × (Fin l → Space3) × (Fin l → Space3) ↦
      (A₀ / Real.pi) ^ (3 * (l : ℝ) / 2) *
        Real.exp (-A₀ * (kineticFluctV l ubar p.2.1 p.2.2.2 + configEnergyW l K Φ p.2.2.1)) *
        ρ₀ ^ l * g_phys p
    TendstoUniformlyOn
      (fun m p ↦ D_Nkl_pow (φ m) 0 l K (εm m) Φ R (fun j ↦ p.1 + εm m • p.2.2.1 j) B₀ /
        C_Nkl_pow (φ m) 0 l K (εm m) Φ R B₀)
      g_phys atTop Z ∧
    TendstoUniformlyOn
      (fun m p ↦ phiNl_oneCell_repaired (φ m) l K (εm m) Φ R ρ₀ B₀ ubar p.1 p.2.1 p.2.2.1 p.2.2.2)
      phi_lim atTop Z ∧
    TendstoUniformlyOn
      (fun m p ↦ phiNl_oneCell (φ m) l K (εm m) Φ R ρ₀ B₀ ubar p.1 p.2.1 p.2.2.1 p.2.2.2)
      (fun p ↦ (C ρ₀ B₀) ^ (3 * (l : ℝ) / 2) * phi_lim p) atTop Z := by
  intro εm A₀ r_dress g_phys phi_lim
  rcases Z.eq_empty_or_nonempty with rfl | hZ_ne
  · exact ⟨tendstoUniformlyOn_empty, tendstoUniformlyOn_empty, tendstoUniformlyOn_empty⟩
  have hB₀ : 0 < B₀ := ha.trans hB₀_mem.1
  have hr_pos : 0 < r_dress :=
    one_sub_b_div_C_mul_deriv_pos hΦ l hK hD hρ₀ hB₀ hR_pos hφ hlim hC_pos hCb
  have hA₀_pos : 0 < A₀ := by dsimp only [A₀]; rw [dressedTempInv_def]; exact mul_pos hB₀ hr_pos
  let n : ℕ → ℝ := fun m ↦ 3 * (φ m : ℝ) / 2
  let k₀ : ℝ := 5 / 2
  let k₁ : ℝ := (3 * (l : ℝ) + 5) / 2
  let B' (m : ℕ) (p : Space3 × Space3 × (Fin l → Space3) × (Fin l → Space3)) : ℝ :=
    oneCellB_shifted (φ m) l K B₀ Φ ubar p.2.1 p.2.2.1 p.2.2.2
  have hg_raw_bd : ∀ p ∈ Z, 0 ≤ g_raw p ∧ g_raw p ≤ max M_corr 1 := fun p hp ↦ by
    have hpt := hg_unif.tendsto_at hp
    refine ⟨ge_of_tendsto hpt ?_, le_of_tendsto hpt ?_⟩
    · filter_upwards [hg_bd] with m hm
      exact hm_pos.le.trans (hm p hp B₀ (Ioo_subset_Icc_self hB₀_mem)).1
    · filter_upwards [hg_bd] with m hm
      exact (hm p hp B₀ (Ioo_subset_Icc_self hB₀_mem)).2.trans (le_max_left _ _)
  obtain ⟨_, hdiff_g⟩ := tendstoUniformlyOn_g_Nkl_shifted_div_unshifted hΦ l hK hD hρ₀ ha.le
    hB₀_mem hm_pos hR_pos hφ hlim hC_pos hCb ubar hZ_uv hMW hg_bd
  have hg_B'_unif : TendstoUniformlyOn
      (fun m p ↦ g_Nkl (φ m) k₁ l K (εm m) Φ R p.1 p.2.2.1 (B' m p)) g_raw atTop Z :=
    ((hg_unif.add hdiff_g).congr_right fun p _ ↦ add_zero (g_raw p)).congr
      (Eventually.of_forall fun _ _ _ ↦ add_sub_cancel _ _)
  let proj := fun p : Space3 × Space3 × (Fin l → Space3) × (Fin l → Space3) ↦
    (p.2.1, p.2.2.1, p.2.2.2)
  have hMW_img : ∀ q ∈ proj '' Z, |configEnergyW l K Φ q.2.1| ≤ M_W := by
    rintro _ ⟨p, hp, rfl⟩; exact hMW p hp
  have hpref_img := tendstoUniformlyOn_phiNl_prefactor hΦ l hK hD hρ₀ hB₀ hR_pos hφ hlim
    hC_pos hCb ubar hZ_uv hMW_img
  have hpref : TendstoUniformlyOn
      (fun m p ↦ hatK (φ m) l * (B₀ / Real.pi) ^ (3 * (l : ℝ) / 2) *
        (posPart (1 - (B₀ / n m) * configEnergyW l K Φ p.2.2.1 -
          (B₀ / n m) * oneCellV_Nl (φ m) l ubar p.2.1 p.2.2.2)) ^ (n m - k₁) * ρ₀ ^ l *
        (C_Nkl (φ m) k₀ l K (εm m) Φ R (B' m p) /
          C_Nkl (φ m) k₀ l K (εm m) Φ R B₀) ^ (n m - k₀))
      (fun p ↦ (B₀ / Real.pi) ^ (3 * (l : ℝ) / 2) *
        Real.exp (-A₀ * (kineticFluctV l ubar p.2.1 p.2.2.2 + configEnergyW l K Φ p.2.2.1)) *
        ρ₀ ^ l)
      atTop Z := by
    rw [Metric.tendstoUniformlyOn_iff] at hpref_img ⊢; intro ε hε
    filter_upwards [hpref_img ε hε] with m hm p hp
    dsimp only [A₀, n, k₀, k₁, εm, B']
    simpa only [oneCellB_shifted_def, oneCellV_Nl_def, proj] using hm (proj p) ⟨p, hp, rfl⟩
  let P_lim : ℝ := (B₀ / Real.pi) ^ (3 * (l : ℝ) / 2) * Real.exp (A₀ * |M_W|) * ρ₀ ^ l
  have hpref_bd : ∀ p ∈ Z,
      |(B₀ / Real.pi) ^ (3 * (l : ℝ) / 2) *
        Real.exp (-A₀ * (kineticFluctV l ubar p.2.1 p.2.2.2 + configEnergyW l K Φ p.2.2.1)) *
        ρ₀ ^ l| ≤ P_lim := fun p hp ↦ by
    have hV0 : 0 ≤ kineticFluctV l ubar p.2.1 p.2.2.2 := by
      rw [kineticFluctV_def]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hW_lb : -|M_W| ≤ configEnergyW l K Φ p.2.2.1 :=
      (neg_le_neg ((hMW p hp).trans (le_abs_self _))).trans (neg_abs_le _)
    have hexp_le : -A₀ * (kineticFluctV l ubar p.2.1 p.2.2.2 + configEnergyW l K Φ p.2.2.1) ≤
        A₀ * |M_W| := by nlinarith
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by positivity)) (by positivity)
  have hphi_printed : TendstoUniformlyOn
      (fun m p ↦ phiNl_oneCell (φ m) l K (εm m) Φ R ρ₀ B₀ ubar p.1 p.2.1 p.2.2.1 p.2.2.2)
      (fun p ↦ (C ρ₀ B₀) ^ (3 * (l : ℝ) / 2) * phi_lim p) atTop Z := by
    have hmul := tendstoUniformlyOn_mul_spl hpref_bd
      (fun p hp ↦ by rw [abs_of_nonneg (hg_raw_bd p hp).1]; exact (hg_raw_bd p hp).2)
      hpref hg_B'_unif
    refine (hmul.congr_right fun p _ ↦ ?_).congr
      (Eventually.of_forall fun m p _ ↦ by
        dsimp only [n, k₀, k₁, B']
        rw [phiNl_oneCell_def, g_Nkl_def, oneCellB_shifted_def, oneCellV_Nl_def,
          configEnergyW_def])
    dsimp only [phi_lim, g_phys, A₀]
    rw [dressedTempInv_def]
    have hB_split : (B₀ * r_dress / Real.pi) ^ (3 * (l : ℝ) / 2) *
        r_dress ^ (-(3 * (l : ℝ) / 2)) = (B₀ / Real.pi) ^ (3 * (l : ℝ) / 2) := by
      rw [mul_div_right_comm, Real.mul_rpow (div_nonneg hB₀.le Real.pi_pos.le) hr_pos.le,
        mul_assoc, ← Real.rpow_add hr_pos, add_neg_cancel, Real.rpow_zero, mul_one]
    have hC_cancel : (C ρ₀ B₀) ^ (3 * (l : ℝ) / 2) * (C ρ₀ B₀) ^ (-(3 * (l : ℝ) / 2)) = 1 := by
      rw [← Real.rpow_add hC_pos, add_neg_cancel, Real.rpow_zero]
    calc ((B₀ / Real.pi) ^ (3 * (l : ℝ) / 2) *
          Real.exp (-(B₀ * (1 - B₀ / C ρ₀ B₀ * C_b)) *
            (kineticFluctV l ubar p.2.1 p.2.2.2 + configEnergyW l K Φ p.2.2.1)) *
          ρ₀ ^ l) * g_raw p
        = ((C ρ₀ B₀) ^ (3 * (l : ℝ) / 2) * (C ρ₀ B₀) ^ (-(3 * (l : ℝ) / 2))) *
            (((B₀ * r_dress / Real.pi) ^ (3 * (l : ℝ) / 2) * r_dress ^ (-(3 * (l : ℝ) / 2))) *
              Real.exp (-(B₀ * r_dress) *
                (kineticFluctV l ubar p.2.1 p.2.2.2 + configEnergyW l K Φ p.2.2.1)) *
              ρ₀ ^ l * g_raw p) := by
          rw [hC_cancel, hB_split, one_mul]
      _ = _ := by dsimp only [r_dress]; ring
  obtain ⟨_, _, hB'_to_B0⟩ := shifted_B_asymptotics K B₀ hB₀ Φ ubar hφ hZ_ne hZ_uv hMW
  have hCB'_lim := tendstoUniformlyOn_C_Nkl_at_B_shifted hΦ k₀ l hK hD hρ₀ hB₀ hR_pos hφ hlim
    hB'_to_B0
  have hCB'_pow : TendstoUniformlyOn
      (fun m p ↦ (C_Nkl (φ m) k₀ l K (εm m) Φ R (B' m p)) ^ (k₀ - k₁))
      (fun _ ↦ (C ρ₀ B₀) ^ (-(3 * (l : ℝ) / 2))) atTop Z := by
    have hexp_eq : k₀ - k₁ = -(3 * (l : ℝ) / 2) := by dsimp only [k₀, k₁]; ring
    rw [hexp_eq]
    have hrpow_c : ContinuousAt (fun x : ℝ ↦ x ^ (-(3 * (l : ℝ) / 2))) (C ρ₀ B₀) :=
      Real.continuousAt_rpow_const (C ρ₀ B₀) _ (Or.inl hC_pos.ne')
    rw [Metric.tendstoUniformlyOn_iff] at hCB'_lim ⊢; intro ε hε
    obtain ⟨δ_r, hδ_r, hδ_rb⟩ := Metric.continuousAt_iff.mp hrpow_c ε hε
    filter_upwards [hCB'_lim δ_r hδ_r] with m hm p hp
    have hd : dist (C_Nkl (φ m) k₀ l K (εm m) Φ R (B' m p)) (C ρ₀ B₀) < δ_r := by
      rw [dist_comm]; exact hm p hp
    have hr := hδ_rb hd
    rwa [dist_comm] at hr
  have hphi_rep : TendstoUniformlyOn
      (fun m p ↦ phiNl_oneCell_repaired (φ m) l K (εm m) Φ R ρ₀ B₀ ubar p.1 p.2.1 p.2.2.1 p.2.2.2)
      phi_lim atTop Z := by
    let M_pr : ℝ := P_lim * max M_corr 1
    have hpr_bd : ∀ p ∈ Z, |(C ρ₀ B₀) ^ (3 * (l : ℝ) / 2) * phi_lim p| ≤ M_pr := fun p hp ↦ by
      have hid : (C ρ₀ B₀) ^ (3 * (l : ℝ) / 2) * phi_lim p =
          ((B₀ / Real.pi) ^ (3 * (l : ℝ) / 2) *
            Real.exp (-A₀ * (kineticFluctV l ubar p.2.1 p.2.2.2 + configEnergyW l K Φ p.2.2.1)) *
            ρ₀ ^ l) * g_raw p := by
        dsimp only [phi_lim, g_phys, A₀]; rw [dressedTempInv_def]
        have h1 : (C ρ₀ B₀) ^ (3 * (l : ℝ) / 2) * (C ρ₀ B₀) ^ (-(3 * (l : ℝ) / 2)) = 1 := by
          rw [← Real.rpow_add hC_pos, add_neg_cancel, Real.rpow_zero]
        have h2 : (B₀ * r_dress / Real.pi) ^ (3 * (l : ℝ) / 2) *
            r_dress ^ (-(3 * (l : ℝ) / 2)) = (B₀ / Real.pi) ^ (3 * (l : ℝ) / 2) := by
          rw [mul_div_right_comm, Real.mul_rpow (div_nonneg hB₀.le Real.pi_pos.le) hr_pos.le,
            mul_assoc, ← Real.rpow_add hr_pos, add_neg_cancel, Real.rpow_zero, mul_one]
        calc (C ρ₀ B₀) ^ (3 * (l : ℝ) / 2) * ((B₀ * (1 - B₀ / C ρ₀ B₀ * C_b) / Real.pi) ^
              (3 * (l : ℝ) / 2) * Real.exp (-(B₀ * (1 - B₀ / C ρ₀ B₀ * C_b)) *
                (kineticFluctV l ubar p.2.1 p.2.2.2 + configEnergyW l K Φ p.2.2.1)) * ρ₀ ^ l *
              (r_dress ^ (-(3 * (l : ℝ) / 2)) * (C ρ₀ B₀) ^ (-(3 * (l : ℝ) / 2)) * g_raw p))
            = ((C ρ₀ B₀) ^ (3 * (l : ℝ) / 2) * (C ρ₀ B₀) ^ (-(3 * (l : ℝ) / 2))) *
                (((B₀ * r_dress / Real.pi) ^ (3 * (l : ℝ) / 2) * r_dress ^ (-(3 * (l : ℝ) / 2))) *
                  Real.exp (-(B₀ * r_dress) *
                    (kineticFluctV l ubar p.2.1 p.2.2.2 + configEnergyW l K Φ p.2.2.1)) *
                  ρ₀ ^ l * g_raw p) := by dsimp only [r_dress]; ring
          _ = _ := by rw [h1, h2, one_mul]
      rw [hid, abs_mul]
      exact mul_le_mul (hpref_bd p hp)
        (by rw [abs_of_nonneg (hg_raw_bd p hp).1]; exact (hg_raw_bd p hp).2)
        (abs_nonneg _) (by positivity)
    have hmul := tendstoUniformlyOn_mul_spl hpr_bd
      (fun _ _ ↦ by rw [abs_of_pos (Real.rpow_pos_of_pos hC_pos _)] :
        ∀ p ∈ Z, |(C ρ₀ B₀) ^ (-(3 * (l : ℝ) / 2))| ≤ (C ρ₀ B₀) ^ (-(3 * (l : ℝ) / 2)))
      hphi_printed hCB'_pow
    refine (hmul.congr_right fun p _ ↦ ?_).congr
      (Eventually.of_forall fun m p _ ↦ by
        dsimp only [n, k₀, k₁, B']
        rw [phiNl_oneCell_repaired_def, oneCellB_shifted_def, oneCellV_Nl_def, configEnergyW_def])
    have h1 : (C ρ₀ B₀) ^ (3 * (l : ℝ) / 2) * (C ρ₀ B₀) ^ (-(3 * (l : ℝ) / 2)) = 1 := by
      rw [← Real.rpow_add hC_pos, add_neg_cancel, Real.rpow_zero]
    calc (C ρ₀ B₀) ^ (3 * (l : ℝ) / 2) * phi_lim p * (C ρ₀ B₀) ^ (-(3 * (l : ℝ) / 2))
        = ((C ρ₀ B₀) ^ (3 * (l : ℝ) / 2) * (C ρ₀ B₀) ^ (-(3 * (l : ℝ) / 2))) * phi_lim p := by
          ring
      _ = phi_lim p := by rw [h1, one_mul]
  refine ⟨?_, hphi_rep, hphi_printed⟩
  have hD_lim := tendstoUniformlyOn_D_Nkl_of_g_bounds hΦ l hK hD hρ₀ ha.le hm_pos hR_pos hφ hlim
    (fun m (p : Space3 × Space3 × (Fin l → Space3) × (Fin l → Space3)) (j : Fin l) ↦
      p.1 + εm m • p.2.2.1 j) (by simpa only [g_Nkl_def] using hg_bd)
  have hD0_div_Dk1 : TendstoUniformlyOn
      (fun m p ↦ D_Nkl (φ m) 0 l K (εm m) Φ R (fun j ↦ p.1 + εm m • p.2.2.1 j) B₀ ^ (n m) /
        D_Nkl (φ m) k₁ l K (εm m) Φ R (fun j ↦ p.1 + εm m • p.2.2.1 j) B₀ ^ (n m - k₁))
      (fun _ ↦ r_dress ^ (-k₁)) atTop Z := by
    have hpos_shift := tendstoUniformlyOn_D_Nkl_pow_div_D_N0l_pow hΦ k₁ k₁ l hK hD hρ₀ ha hB₀_mem
      hR_pos hφ (fun m (p : Space3 × Space3 × (Fin l → Space3) × (Fin l → Space3)) (j : Fin l) ↦
        p.1 + εm m • p.2.2.1 j) hD_lim hC_pos hCb hr_pos
    rw [Metric.tendstoUniformlyOn_iff] at hpos_shift ⊢; intro ε hε
    let L_r : ℝ := r_dress ^ k₁
    have hLr_pos : 0 < L_r := Real.rpow_pos_of_pos hr_pos k₁
    filter_upwards [hpos_shift (min (L_r / 2) (ε * (L_r ^ 2 / 2))) (by positivity)]
      with m hm p hp
    have hd := hm p hp; rw [Real.dist_eq] at hd ⊢
    have hq_gt : L_r / 2 < D_Nkl (φ m) k₁ l K (εm m) Φ R (fun j ↦ p.1 + εm m • p.2.2.1 j) B₀ ^
          (n m - k₁) /
        D_Nkl (φ m) 0 l K (εm m) Φ R (fun j ↦ p.1 + εm m • p.2.2.1 j) B₀ ^ (n m) := by
      linarith [(abs_lt.mp (hd.trans_le (min_le_left _ _))).2]
    have hq_pos : 0 < D_Nkl (φ m) k₁ l K (εm m) Φ R (fun j ↦ p.1 + εm m • p.2.2.1 j) B₀ ^
          (n m - k₁) /
        D_Nkl (φ m) 0 l K (εm m) Φ R (fun j ↦ p.1 + εm m • p.2.2.1 j) B₀ ^ (n m) :=
      lt_trans (half_pos hLr_pos) hq_gt
    rw [Real.rpow_neg hr_pos.le,
      show D_Nkl (φ m) 0 l K (εm m) Φ R (fun j ↦ p.1 + εm m • p.2.2.1 j) B₀ ^ (n m) /
          D_Nkl (φ m) k₁ l K (εm m) Φ R (fun j ↦ p.1 + εm m • p.2.2.1 j) B₀ ^ (n m - k₁) =
        (D_Nkl (φ m) k₁ l K (εm m) Φ R (fun j ↦ p.1 + εm m • p.2.2.1 j) B₀ ^ (n m - k₁) /
          D_Nkl (φ m) 0 l K (εm m) Φ R (fun j ↦ p.1 + εm m • p.2.2.1 j) B₀ ^ (n m))⁻¹ from
        (inv_div _ _).symm,
      inv_sub_inv hLr_pos.ne' hq_pos.ne', abs_div, abs_sub_comm,
      abs_of_pos (mul_pos hLr_pos hq_pos), div_lt_iff₀ (mul_pos hLr_pos hq_pos)]
    have hden : L_r ^ 2 / 2 ≤ L_r * (D_Nkl (φ m) k₁ l K (εm m) Φ R
        (fun j ↦ p.1 + εm m • p.2.2.1 j) B₀ ^ (n m - k₁) /
      D_Nkl (φ m) 0 l K (εm m) Φ R (fun j ↦ p.1 + εm m • p.2.2.1 j) B₀ ^ (n m)) := by
      calc L_r ^ 2 / 2 = L_r * (L_r / 2) := by ring
        _ ≤ L_r * _ := mul_le_mul_of_nonneg_left hq_gt.le hLr_pos.le
    exact (hd.trans_le (min_le_right _ _)).trans_le (mul_le_mul_of_nonneg_left hden hε.le)
  have hC_kshift_pt := tendsto_C_Nkl_pow_div_C_N0l_pow hΦ k₀ hK hD hρ₀ hB₀ hR_pos hφ hlim
    hC_pos hCb hr_pos
  have hCB0_lim := tendstoUniformlyOn_C_Nkl_at_B_shifted hΦ k₀ l hK hD hρ₀ hB₀ hR_pos hφ hlim
    (Z := Z) (b' := fun _ _ ↦ B₀)
    (Metric.tendstoUniformlyOn_iff.mpr fun _ hε ↦ Eventually.of_forall fun _ _ _ ↦ by simpa)
  have hC_scalar_lim : Tendsto
      (fun m ↦ (C_Nkl_rho (φ m) k₀ l K D Φ R ρ₀ B₀ ^ (n m - k₀) /
          C_Nkl_rho (φ m) 0 l K D Φ R ρ₀ B₀ ^ (n m)) *
        (C_Nkl (φ m) k₀ l K (εm m) Φ R B₀) ^ (k₀ - k₁))
      atTop (𝓝 (r_dress ^ k₀ * (C ρ₀ B₀) ^ (-(3 * (l : ℝ) / 2)))) := by
    have hCB0_pt : Tendsto (fun m ↦ C_Nkl (φ m) k₀ l K (εm m) Φ R B₀) atTop (𝓝 (C ρ₀ B₀)) :=
      hCB0_lim.tendsto_at hZ_ne.some_mem
    have hpow_pt : Tendsto (fun m ↦ (C_Nkl (φ m) k₀ l K (εm m) Φ R B₀) ^ (k₀ - k₁)) atTop
        (𝓝 ((C ρ₀ B₀) ^ (-(3 * (l : ℝ) / 2)))) := by
      rw [show k₀ - k₁ = -(3 * (l : ℝ) / 2) by dsimp only [k₀, k₁]; ring]
      exact (Real.continuousAt_rpow_const (C ρ₀ B₀) _ (Or.inl hC_pos.ne')).tendsto.comp hCB0_pt
    exact hC_kshift_pt.mul hpow_pt
  have hC_scalar_unif : TendstoUniformlyOn
      (fun m (_ : Space3 × Space3 × (Fin l → Space3) × (Fin l → Space3)) ↦
        (C_Nkl_rho (φ m) k₀ l K D Φ R ρ₀ B₀ ^ (n m - k₀) /
          C_Nkl_rho (φ m) 0 l K D Φ R ρ₀ B₀ ^ (n m)) *
        (C_Nkl (φ m) k₀ l K (εm m) Φ R B₀) ^ (k₀ - k₁))
      (fun _ ↦ r_dress ^ k₀ * (C ρ₀ B₀) ^ (-(3 * (l : ℝ) / 2))) atTop Z := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hC_scalar_lim ε hε] with m hm _ _
    simpa [dist_comm] using hm
  have hfactor12 := tendstoUniformlyOn_mul_spl
    (fun _ _ ↦ by rw [abs_of_pos (Real.rpow_pos_of_pos hr_pos _)])
    (fun _ _ ↦ by rw [abs_of_pos (mul_pos (Real.rpow_pos_of_pos hr_pos _)
      (Real.rpow_pos_of_pos hC_pos _))])
    hD0_div_Dk1 hC_scalar_unif
  have hfactor123 := tendstoUniformlyOn_mul_spl
    (fun _ _ ↦ by
      rw [abs_of_pos (mul_pos (Real.rpow_pos_of_pos hr_pos _)
        (mul_pos (Real.rpow_pos_of_pos hr_pos _) (Real.rpow_pos_of_pos hC_pos _)))])
    (fun p hp ↦ by rw [abs_of_nonneg (hg_raw_bd p hp).1]; exact (hg_raw_bd p hp).2)
    hfactor12 hg_unif
  have hn_lim : Tendsto n atTop atTop :=
    ((tendsto_natCast_atTop_atTop.comp hφ).const_mul_atTop (by norm_num)).atTop_div_const
      (by norm_num)
  have hD0_unif := tendstoUniformlyOn_D_Nkl_of_shift hΦ k₁ 0 l hK hD hρ₀ ha.le hR_pos hφ
    (fun m (p : Space3 × Space3 × (Fin l → Space3) × (Fin l → Space3)) (j : Fin l) ↦
      p.1 + εm m • p.2.2.1 j) hD_lim
  refine (hfactor123.congr_right fun p _ ↦ ?_).congr ?_
  · dsimp only [g_phys]
    have hr_comb : r_dress ^ (-k₁) * r_dress ^ k₀ = r_dress ^ (-(3 * (l : ℝ) / 2)) := by
      rw [← Real.rpow_add hr_pos]; congr 1; dsimp only [k₀, k₁]; ring
    calc r_dress ^ (-k₁) * (r_dress ^ k₀ * (C ρ₀ B₀) ^ (-(3 * (l : ℝ) / 2))) * g_raw p
        = (r_dress ^ (-k₁) * r_dress ^ k₀) * (C ρ₀ B₀) ^ (-(3 * (l : ℝ) / 2)) * g_raw p := by ring
      _ = _ := by rw [hr_comb]
  · filter_upwards [hn_lim.eventually_gt_atTop (max k₀ k₁),
      Metric.tendstoUniformlyOn_iff.mp hD_lim (C ρ₀ B₀ / 2) (half_pos hC_pos),
      Metric.tendstoUniformlyOn_iff.mp hD0_unif (C ρ₀ B₀ / 2) (half_pos hC_pos),
      Metric.tendstoUniformlyOn_iff.mp hCB0_lim (C ρ₀ B₀ / 2) (half_pos hC_pos)]
      with m hnk hmDk hmD0 hmCk p hp
    have hnk0 : 0 < n m - k₀ := sub_pos.mpr ((le_max_left k₀ k₁).trans_lt hnk)
    have hnk1 : 0 < n m - k₁ := sub_pos.mpr ((le_max_right k₀ k₁).trans_lt hnk)
    have hn_pos : 0 < n m := by dsimp only [k₀] at hnk0; linarith
    have hDk_pos : 0 < D_Nkl (φ m) k₁ l K (εm m) Φ R (fun j ↦ p.1 + εm m • p.2.2.1 j) B₀ := by
      linarith [(abs_lt.mp (by
        simpa [Real.dist_eq] using hmDk (p, B₀) ⟨hp, Ioo_subset_Icc_self hB₀_mem⟩)).2]
    have hD0_pos : 0 < D_Nkl (φ m) 0 l K (εm m) Φ R (fun j ↦ p.1 + εm m • p.2.2.1 j) B₀ := by
      linarith [(abs_lt.mp (by
        simpa [Real.dist_eq] using hmD0 (p, B₀) ⟨hp, Ioo_subset_Icc_self hB₀_mem⟩)).2]
    have hCk_pos : 0 < C_Nkl (φ m) k₀ l K (εm m) Φ R B₀ := by
      linarith [(abs_lt.mp (by simpa [Real.dist_eq] using hmCk p hp)).2]
    have hD0_pow : D_Nkl (φ m) 0 l K (εm m) Φ R (fun j ↦ p.1 + εm m • p.2.2.1 j) B₀ ^ (n m) =
        D_Nkl_pow (φ m) 0 l K (εm m) Φ R (fun j ↦ p.1 + εm m • p.2.2.1 j) B₀ := by
      rw [D_Nkl_def, sub_zero, ← Real.rpow_mul (D_Nkl_pow_nonneg ..),
        inv_mul_cancel₀ hn_pos.ne', Real.rpow_one]
    have hDk_pow : D_Nkl (φ m) k₁ l K (εm m) Φ R (fun j ↦ p.1 + εm m • p.2.2.1 j) B₀ ^
        (n m - k₁) = D_Nkl_pow (φ m) k₁ l K (εm m) Φ R (fun j ↦ p.1 + εm m • p.2.2.1 j) B₀ := by
      rw [D_Nkl_def, ← Real.rpow_mul (D_Nkl_pow_nonneg ..), inv_mul_cancel₀ hnk1.ne',
        Real.rpow_one]
    have hC0_pow : C_Nkl_rho (φ m) 0 l K D Φ R ρ₀ B₀ ^ (n m) =
        C_Nkl_pow (φ m) 0 l K (εm m) Φ R B₀ := by
      rw [C_Nkl_rho_def, show (ρ₀ * volume.real R / ((φ m : ℝ) * D)) ^ (1 / 3 : ℝ) = εm m from rfl,
        C_Nkl_def, sub_zero, ← Real.rpow_mul (C_Nkl_pow_nonneg ..), inv_mul_cancel₀ hn_pos.ne',
        Real.rpow_one]
    have hCk_comb : C_Nkl_rho (φ m) k₀ l K D Φ R ρ₀ B₀ ^ (n m - k₀) *
          (C_Nkl (φ m) k₀ l K (εm m) Φ R B₀) ^ (k₀ - k₁) =
        (C_Nkl (φ m) k₀ l K (εm m) Φ R B₀) ^ (n m - k₁) := by
      rw [C_Nkl_rho_def, show (ρ₀ * volume.real R / ((φ m : ℝ) * D)) ^ (1 / 3 : ℝ) = εm m from rfl,
        ← Real.rpow_add hCk_pos, show n m - k₀ + (k₀ - k₁) = n m - k₁ by ring]
    dsimp only
    rw [g_Nkl_def, gamma_Nkl_def, hD0_pow, hDk_pow, hC0_pow]
    have hneD : D_Nkl_pow (φ m) k₁ l K (εm m) Φ R (fun j ↦ p.1 + εm m • p.2.2.1 j) B₀ ≠ 0 := by
      rw [← hDk_pow]; exact (Real.rpow_pos_of_pos hDk_pos _).ne'
    have hneCk : C_Nkl (φ m) k₀ l K (εm m) Φ R B₀ ^ (n m - k₁) ≠ 0 :=
      (Real.rpow_pos_of_pos hCk_pos _).ne'
    calc D_Nkl_pow (φ m) 0 l K (εm m) Φ R (fun j ↦ p.1 + εm m • p.2.2.1 j) B₀ /
          D_Nkl_pow (φ m) k₁ l K (εm m) Φ R (fun j ↦ p.1 + εm m • p.2.2.1 j) B₀ *
          (C_Nkl_rho (φ m) k₀ l K D Φ R ρ₀ B₀ ^ (n m - k₀) /
            C_Nkl_pow (φ m) 0 l K (εm m) Φ R B₀ *
            C_Nkl (φ m) k₀ l K (εm m) Φ R B₀ ^ (k₀ - k₁)) *
          (D_Nkl_pow (φ m) k₁ l K (εm m) Φ R (fun j ↦ p.1 + εm m • p.2.2.1 j) B₀ /
            C_Nkl (φ m) (5 / 2) l K (εm m) Φ R B₀ ^ (3 * (φ m : ℝ) / 2 - k₁))
        = (D_Nkl_pow (φ m) 0 l K (εm m) Φ R (fun j ↦ p.1 + εm m • p.2.2.1 j) B₀ /
            C_Nkl_pow (φ m) 0 l K (εm m) Φ R B₀) *
          (D_Nkl_pow (φ m) k₁ l K (εm m) Φ R (fun j ↦ p.1 + εm m • p.2.2.1 j) B₀ /
            D_Nkl_pow (φ m) k₁ l K (εm m) Φ R (fun j ↦ p.1 + εm m • p.2.2.1 j) B₀) *
          ((C_Nkl_rho (φ m) k₀ l K D Φ R ρ₀ B₀ ^ (n m - k₀) *
              C_Nkl (φ m) k₀ l K (εm m) Φ R B₀ ^ (k₀ - k₁)) /
            C_Nkl (φ m) k₀ l K (εm m) Φ R B₀ ^ (n m - k₁)) := by
          dsimp only [n, k₀]; ring
      _ = D_Nkl_pow (φ m) 0 l K (εm m) Φ R (fun j ↦ p.1 + εm m • p.2.2.1 j) B₀ /
            C_Nkl_pow (φ m) 0 l K (εm m) Φ R B₀ := by
          rw [hCk_comb, div_self hneD, div_self hneCk, mul_one, mul_one]

end Papers.arxiv_2608_10612
