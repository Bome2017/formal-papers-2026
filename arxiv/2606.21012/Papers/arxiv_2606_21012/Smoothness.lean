module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruiming Guo, Ayush Bhandari, "Asynchronous
   Multi-Channel USF: Modified CRT for Modulo Unfolding", arXiv:2606.21012 (v1),
   https://arxiv.org/abs/2606.21012. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.BernsteinInequality
public import Papers.arxiv_2606_21012.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Asynchronous Multi-Channel Unlimited Sensing: Constrained Graph Smoothness

Formalization of the complete-graph incidence matrix norm and the band-limited constrained graph
smoothness estimates from Section 2 (`Constrained Graph Smoothness`) of `arXiv:2606.21012v1`:

1. **Incidence matrix $\ell_\infty$ operator norm (`completeGraphIncidence_row_abs_sum_eq_two`,
   `completeGraphIncidence_inf_norm_eq_two`)**:
   Every row of $\mathbf{B} \in \mathbb{Z}^{\binom{L}{2} \times L}$ has $\ell_1$ sum $2$, so
   $\|\mathbf{B}\|_\infty = 2$ whenever $L \ge 2$.
2. **Center offset geometry (`maxChannelOffset_sub_minChannelOffset_le`,
   `abs_centerOffset_sub_le`)**:
   For $T_c^n = (\max_l T_l^n + \min_l T_l^n)/2$ and
   $t_c^n = \max_{l_1, l_2} |T_{l_1}^n - T_{l_2}^n|$, every channel offset satisfies
   $|T_c^n - T_l^n| \le \frac{1}{2} t_c^n$.
3. **Frame center decomposition and integral perturbation bound (`centerSample`,
   `centerSample_eq_reconstructSample_add_offsetPerturbation`,
   `abs_offsetPerturbation_eq_abs_integral_deriv`, `abs_offsetPerturbation_le_of_norm_deriv_le`)**:
   $g_c[n] = (y_l + 2\lambda_l \gamma_l + \eta_l)[n]$ and
   $|\eta_l[n]| = |\int_{nT + T_c^n}^{nT + T_l^n} \partial_t g(t)\,dt| \le |T_c^n - T_l^n|
   \|\partial_t g\|_{L_\infty}$.
4. **Band-limited graph smoothness bound (`abs_offsetPerturbation_le_of_bandLimited`,
   `finLinftyNorm_offsetPerturbation_le`,
   `finLinftyNorm_completeGraphIncidence_mulVec_channelSample_le`)**:
   Combining Bernstein's derivative inequality $\|\partial_t g\|_{L_\infty} \le \Omega
   \|g\|_{L_\infty}$ (`MeasureTheory.IsRealBandLimited.norm_deriv_le`) with the center offset
   bound yields $\|\eta_l\|_{\ell_\infty} \le \frac{1}{2} \Omega t_c^n \|g\|_{L_\infty}$ and
   $\|\mathbf{B}\mathbf{g}_n\|_{\ell_\infty} \le 2 \max_l |\eta_l[n]| \le \Omega t_c^n
   \|g\|_{L_\infty} = \tau_n$.

## Main declarations

* `completeGraphIncidence_row_abs_sum_eq_two`, `completeGraphIncidence_inf_norm_eq_two`
* `maxChannelOffset_sub_minChannelOffset_le`, `abs_centerOffset_sub_le`
* `centerSample`, `centerSample_def`,
  `centerSample_eq_reconstructSample_add_offsetPerturbation`,
  `abs_offsetPerturbation_eq_abs_integral_deriv`, `abs_offsetPerturbation_le_of_norm_deriv_le`
* `abs_offsetPerturbation_le_of_bandLimited`, `finLinftyNorm_offsetPerturbation_le`,
  `finLinftyNorm_completeGraphIncidence_mulVec_channelSample_le`

## Source correspondence

From `main.tex` (`arXiv:2606.21012v1`, Section 2):
* Equation `(4)` text: `completeGraphIncidence_row_abs_sum_eq_two`,
  `completeGraphIncidence_inf_norm_eq_two`
* Equation `(6)`: `centerSample`,
  `centerSample_eq_reconstructSample_add_offsetPerturbation`
* Equation `(7)`: `abs_offsetPerturbation_eq_abs_integral_deriv`,
  `abs_offsetPerturbation_le_of_norm_deriv_le`
* Equation `(8)`: `abs_offsetPerturbation_le_of_bandLimited`,
  `finLinftyNorm_offsetPerturbation_le`
* Equation `(9)`:
  `finLinftyNorm_completeGraphIncidence_mulVec_channelSample_le`

## Formalization Notes

None.
-/

namespace Papers.arxiv_2606_21012

open MeasureTheory intervalIntegral
open scoped Interval Matrix

public section

/-! ### 1. Complete-Graph Incidence Matrix Row-Sum Norm -/

/-- Each row of the complete-graph incidence matrix $\mathbf{B}$ has $\ell_1$ norm
$\sum_{l} |\mathbf{B}_{e, l}| = 2$. -/
theorem completeGraphIncidence_row_abs_sum_eq_two (L : ℕ) (e : CompleteEdge L) :
    ∑ l : Fin L, |(completeGraphIncidence L e l : ℝ)| = 2 := by
  have hne : e.1.1 ≠ e.1.2 := ne_of_lt e.2
  rw [Finset.sum_eq_add e.1.1 e.1.2 hne]
  · simp [hne.symm]
    norm_num
  · intro l _ hl
    simp [hl.1, hl.2]
  · intro hl
    exact absurd (Finset.mem_univ _) hl
  · intro hl
    exact absurd (Finset.mem_univ _) hl

/-- The matrix $\ell_\infty$ operator norm
$\|\mathbf{B}\|_\infty = \max_e \sum_l |\mathbf{B}_{e, l}|$ equals $2$ whenever $L \ge 2$. -/
theorem completeGraphIncidence_inf_norm_eq_two {L : ℕ} (hL : 2 ≤ L) :
    finLinftyNorm (fun e : CompleteEdge L ↦ ∑ l : Fin L, |(completeGraphIncidence L e l : ℝ)|) =
      2 := by
  have hne : Nonempty (CompleteEdge L) :=
    ⟨⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.lt_def]⟩⟩
  rw [finLinftyNorm_def]
  have hrange : (Set.range fun e : CompleteEdge L ↦
      abs (∑ l : Fin L, |(completeGraphIncidence L e l : ℝ)|)) = {2} := by
    ext x
    simp only [Set.mem_range, Set.mem_singleton_iff]
    constructor
    · rintro ⟨e, rfl⟩
      rw [completeGraphIncidence_row_abs_sum_eq_two]
      norm_num
    · rintro rfl
      obtain ⟨e₀⟩ := hne
      refine ⟨e₀, ?_⟩
      rw [completeGraphIncidence_row_abs_sum_eq_two]
      norm_num
  rw [hrange, csSup_singleton]

/-! ### 2. Center Offset Midpoint and Spread Bound -/

private lemma minChannelOffset_le {N L : ℕ} (offset : Fin N → Fin L → ℝ) (n : Fin N) (l : Fin L) :
    minChannelOffset offset n ≤ offset n l := by
  rw [minChannelOffset_def]
  exact csInf_le (Set.finite_range _).bddBelow ⟨l, rfl⟩

private lemma le_maxChannelOffset {N L : ℕ} (offset : Fin N → Fin L → ℝ) (n : Fin N) (l : Fin L) :
    offset n l ≤ maxChannelOffset offset n := by
  rw [maxChannelOffset_def]
  exact le_csSup (Set.finite_range _).bddAbove ⟨l, rfl⟩

/-- The span $\max_l T_l^n - \min_l T_l^n$ at frame $n$ is bounded by the pairwise offset spread
$t_c^n = \max_{l_1, l_2} |T_{l_1}^n - T_{l_2}^n|$. -/
theorem maxChannelOffset_sub_minChannelOffset_le {N L : ℕ} (hL : 0 < L)
    (offset : Fin N → Fin L → ℝ) (n : Fin N) :
    maxChannelOffset offset n - minChannelOffset offset n ≤ offsetSpread offset n := by
  have hne : Finset.univ.Nonempty (α := Fin L) := @Finset.univ_nonempty (Fin L) _ ⟨⟨0, hL⟩⟩
  have hrne : (Set.range (offset n)).Nonempty := ⟨offset n ⟨0, hL⟩, ⟨⟨0, hL⟩, rfl⟩⟩
  obtain ⟨lmax, _, hmax⟩ := Finset.exists_max_image Finset.univ (offset n) hne
  obtain ⟨lmin, _, hmin⟩ := Finset.exists_min_image Finset.univ (offset n) hne
  have hsup : maxChannelOffset offset n ≤ offset n lmax := by
    rw [maxChannelOffset_def]
    exact csSup_le hrne (by rintro _ ⟨l, rfl⟩; exact hmax l (Finset.mem_univ l))
  have hinf : offset n lmin ≤ minChannelOffset offset n := by
    rw [minChannelOffset_def]
    exact le_csInf hrne (by rintro _ ⟨l, rfl⟩; exact hmin l (Finset.mem_univ l))
  have hdiff : maxChannelOffset offset n - minChannelOffset offset n ≤
      |offset n lmax - offset n lmin| :=
    (by linarith : maxChannelOffset offset n - minChannelOffset offset n ≤
      offset n lmax - offset n lmin).trans (le_abs_self _)
  rw [offsetSpread_def]
  exact hdiff.trans (abs_apply_le_finLinftyNorm
    (fun p : Fin L × Fin L ↦ offset n p.1 - offset n p.2) (lmax, lmin))

/-- Every channel offset lies within $\frac{1}{2} t_c^n$ of the frame center offset
$T_c^n = (\max_l T_l^n + \min_l T_l^n)/2$. -/
theorem abs_centerOffset_sub_le {N L : ℕ} (hL : 0 < L)
    (offset : Fin N → Fin L → ℝ) (n : Fin N) (l : Fin L) :
    |centerOffset offset n - offset n l| ≤ (1 / 2 : ℝ) * offsetSpread offset n := by
  have hmin : minChannelOffset offset n ≤ offset n l := minChannelOffset_le offset n l
  have hmax : offset n l ≤ maxChannelOffset offset n := le_maxChannelOffset offset n l
  have hspan : maxChannelOffset offset n - minChannelOffset offset n ≤ offsetSpread offset n :=
    maxChannelOffset_sub_minChannelOffset_le hL offset n
  rw [centerOffset_def, abs_le]
  constructor <;> linarith

/-! ### 3. Frame Center Decomposition and Integral Perturbation Bound -/

/-- Center-offset signal sample $g_c[n] = g(nT + T_c^n)$ at frame $n$. -/
noncomputable def centerSample {N L : ℕ} (g : ℝ → ℝ) (T : ℝ)
    (offset : Fin N → Fin L → ℝ) (n : Fin N) : ℝ :=
  g ((n.val : ℝ) * T + centerOffset offset n)

theorem centerSample_def {N L : ℕ} (g : ℝ → ℝ) (T : ℝ)
    (offset : Fin N → Fin L → ℝ) (n : Fin N) :
    centerSample g T offset n = g ((n.val : ℝ) * T + centerOffset offset n) := by
  unfold centerSample; rfl

/-- Frame center decomposition $g_c[n] = (y_l + 2\lambda_l \gamma_l + \eta_l)[n]$. -/
theorem centerSample_eq_reconstructSample_add_offsetPerturbation {N L : ℕ} (g : ℝ → ℝ) (T : ℝ)
    {lam : ℝ} (hlam : 0 < lam) {κ : Fin L → ℕ} (hκ : ∀ l : Fin L, 0 < κ l)
    (offset : Fin N → Fin L → ℝ) (n : Fin N) (l : Fin L) :
    centerSample g T offset n =
      reconstructSample lam κ (foldedMeasurement g T lam κ offset n)
        (groundTruthResidue g T lam κ offset n) l +
      offsetPerturbation g T offset n l := by
  rw [centerSample_def, offsetPerturbation_def,
    channelSample_eq_reconstructSample g T hlam hκ offset n l]
  ring

/-- Integral representation of the offset perturbation magnitude:
$|\eta_l[n]| = \left|\int_{nT + T_c^n}^{nT + T_l^n} \partial_t g(t)\,dt\right|$. -/
theorem abs_offsetPerturbation_eq_abs_integral_deriv {N L : ℕ} {g : ℝ → ℝ}
    (hg_diff : Differentiable ℝ g) (hg_cont : Continuous (deriv g)) (T : ℝ)
    (offset : Fin N → Fin L → ℝ) (n : Fin N) (l : Fin L) :
    |offsetPerturbation g T offset n l| =
      |∫ t in ((n.val : ℝ) * T + centerOffset offset n)..((n.val : ℝ) * T + offset n l),
        deriv g t| := by
  rw [offsetPerturbation_def, channelSample_def,
    integral_eq_sub_of_hasDerivAt (fun t _ ↦ (hg_diff t).hasDerivAt)
      (hg_cont.intervalIntegrable _ _)]
  exact abs_sub_comm _ _

/-- Uniform derivative bound on the offset perturbation:
$|\eta_l[n]| \le |T_c^n - T_l^n| \cdot M_1$ whenever $|\partial_t g(t)| \le M_1$ on $\mathbb{R}$. -/
theorem abs_offsetPerturbation_le_of_norm_deriv_le {N L : ℕ} {g : ℝ → ℝ}
    (hg_diff : Differentiable ℝ g) {dBound : ℝ} (hdBound : ∀ t : ℝ, |deriv g t| ≤ dBound)
    (T : ℝ) (offset : Fin N → Fin L → ℝ) (n : Fin N) (l : Fin L) :
    |offsetPerturbation g T offset n l| ≤ |centerOffset offset n - offset n l| * dBound := by
  rw [offsetPerturbation_def, channelSample_def]
  let a : ℝ := (n.val : ℝ) * T + centerOffset offset n
  let b : ℝ := (n.val : ℝ) * T + offset n l
  have hd : ∀ t ∈ convexHull ℝ ({a, b} : Set ℝ), ‖deriv g t‖ ≤ dBound := fun t _ ↦ by
    simpa [Real.norm_eq_abs] using hdBound t
  have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (x := a) (y := b)
    (fun t _ ↦ hg_diff t) hd (convex_convexHull ℝ ({a, b} : Set ℝ))
    (subset_convexHull ℝ ({a, b} : Set ℝ) (by simp))
    (subset_convexHull ℝ ({a, b} : Set ℝ) (by simp))
  have hsub : b - a = offset n l - centerOffset offset n := by
    dsimp only [a, b]
    ring
  have hmv' : |g a - g b| ≤ |centerOffset offset n - offset n l| * dBound := by
    rw [abs_sub_comm, abs_sub_comm (centerOffset offset n), mul_comm]
    simpa [a, b, Real.norm_eq_abs, hsub] using hmv
  exact hmv'

/-! ### 4. Band-Limited Offset Perturbation and Constrained Graph Smoothness -/

/-- For a continuous $\Omega$-band-limited signal $g$ with $|g(t)| \le \|g\|_{L_\infty}$, the offset
perturbation satisfies $|\eta_l[n]| \le \frac{1}{2} \Omega t_c^n \|g\|_{L_\infty}$. -/
theorem abs_offsetPerturbation_le_of_bandLimited {N L : ℕ} (hL : 0 < L)
    {g : ℝ → ℝ} {Ω gNorm : ℝ} (hΩ : 0 ≤ Ω)
    (hbl : IsRealBandLimited Ω g) (hcont : Continuous g) (hBound : ∀ t : ℝ, |g t| ≤ gNorm)
    (T : ℝ) (offset : Fin N → Fin L → ℝ) (n : Fin N) (l : Fin L) :
    |offsetPerturbation g T offset n l| ≤
      (1 / 2 : ℝ) * Ω * offsetSpread offset n * gNorm := by
  have hgNorm : 0 ≤ gNorm := (abs_nonneg (g 0)).trans (hBound 0)
  have hdiff : Differentiable ℝ g :=
    (hbl.contDiff_of_continuous hcont 1).differentiable one_ne_zero
  have hdBound : ∀ t : ℝ, |deriv g t| ≤ Ω * gNorm :=
    hbl.norm_deriv_le hΩ hcont hBound
  have h1 := abs_offsetPerturbation_le_of_norm_deriv_le hdiff hdBound T offset n l
  have h2 := abs_centerOffset_sub_le hL offset n l
  have hd_nonneg : 0 ≤ Ω * gNorm := mul_nonneg hΩ hgNorm
  calc
    |offsetPerturbation g T offset n l|
      ≤ |centerOffset offset n - offset n l| * (Ω * gNorm) := h1
    _ ≤ ((1 / 2 : ℝ) * offsetSpread offset n) * (Ω * gNorm) :=
        mul_le_mul_of_nonneg_right h2 hd_nonneg
    _ = (1 / 2 : ℝ) * Ω * offsetSpread offset n * gNorm := by ring

/-- Framewise $\ell_\infty$ norm of the offset perturbation across all $N$ time frames:
$\|\eta_l\|_{\ell_\infty} \le \frac{1}{2} \Omega (\max_n t_c^n) \|g\|_{L_\infty}$. -/
theorem finLinftyNorm_offsetPerturbation_le {N L : ℕ} (hL : 0 < L)
    {g : ℝ → ℝ} {Ω gNorm : ℝ} (hΩ : 0 ≤ Ω)
    (hbl : IsRealBandLimited Ω g) (hcont : Continuous g) (hBound : ∀ t : ℝ, |g t| ≤ gNorm)
    (T : ℝ) (offset : Fin N → Fin L → ℝ) (l : Fin L) :
    finLinftyNorm (fun n : Fin N ↦ offsetPerturbation g T offset n l) ≤
      (1 / 2 : ℝ) * Ω * maxOffsetSpread offset * gNorm := by
  have hgNorm : 0 ≤ gNorm := (abs_nonneg (g 0)).trans (hBound 0)
  have hnonneg : 0 ≤ (1 / 2 : ℝ) * Ω * maxOffsetSpread offset * gNorm := by
    have hs := finLinftyNorm_nonneg (offsetSpread offset)
    rw [← maxOffsetSpread_def] at hs
    positivity
  rw [finLinftyNorm_le_iff _ hnonneg]
  intro n
  have h1 := abs_offsetPerturbation_le_of_bandLimited hL hΩ hbl hcont hBound T offset n l
  have hsp : offsetSpread offset n ≤ maxOffsetSpread offset := by
    rw [maxOffsetSpread_def]
    exact (le_abs_self _).trans (abs_apply_le_finLinftyNorm (offsetSpread offset) n)
  have hcoef : 0 ≤ (1 / 2 : ℝ) * Ω := by positivity
  calc
    |offsetPerturbation g T offset n l|
      ≤ (1 / 2 : ℝ) * Ω * offsetSpread offset n * gNorm := h1
    _ ≤ (1 / 2 : ℝ) * Ω * maxOffsetSpread offset * gNorm := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsp hcoef) hgNorm

/-- Pairwise variation between any two channels at frame $n$ is bounded by $\tau_n$:
$|g_{l_1}^n - g_{l_2}^n| \le \Omega t_c^n \|g\|_{L_\infty}$. -/
theorem abs_channelSample_sub_le_of_bandLimited {N L : ℕ} (hL : 0 < L)
    {g : ℝ → ℝ} {Ω gNorm : ℝ} (hΩ : 0 ≤ Ω)
    (hbl : IsRealBandLimited Ω g) (hcont : Continuous g) (hBound : ∀ t : ℝ, |g t| ≤ gNorm)
    (T : ℝ) (offset : Fin N → Fin L → ℝ) (n : Fin N) (l₁ l₂ : Fin L) :
    |channelSample g T offset n l₁ - channelSample g T offset n l₂| ≤
      graphSmoothnessBound Ω gNorm offset n := by
  have hdiff_eq : channelSample g T offset n l₁ - channelSample g T offset n l₂ =
      offsetPerturbation g T offset n l₂ - offsetPerturbation g T offset n l₁ := by
    rw [offsetPerturbation_def, offsetPerturbation_def]
    ring
  have h1 := abs_offsetPerturbation_le_of_bandLimited hL hΩ hbl hcont hBound T offset n l₂
  have h2 := abs_offsetPerturbation_le_of_bandLimited hL hΩ hbl hcont hBound T offset n l₁
  rw [hdiff_eq, graphSmoothnessBound_def]
  calc
    |offsetPerturbation g T offset n l₂ - offsetPerturbation g T offset n l₁|
      ≤ |offsetPerturbation g T offset n l₂| + |offsetPerturbation g T offset n l₁| :=
        abs_sub _ _
    _ ≤ (1 / 2 : ℝ) * Ω * offsetSpread offset n * gNorm +
          (1 / 2 : ℝ) * Ω * offsetSpread offset n * gNorm :=
        add_le_add h1 h2
    _ = Ω * offsetSpread offset n * gNorm := by ring

/-- Constrained graph smoothness bound (Equation 9): for any continuous $\Omega$-band-limited
signal $g$ with $|g(t)| \le \|g\|_{L_\infty}$, the graph variation vector satisfies
$\|\mathbf{B}\mathbf{g}_n\|_{\ell_\infty} \le \Omega t_c^n \|g\|_{L_\infty} = \tau_n$. -/
theorem finLinftyNorm_completeGraphIncidence_mulVec_channelSample_le {N L : ℕ} (hL : 0 < L)
    {g : ℝ → ℝ} {Ω gNorm : ℝ} (hΩ : 0 ≤ Ω)
    (hbl : IsRealBandLimited Ω g) (hcont : Continuous g) (hBound : ∀ t : ℝ, |g t| ≤ gNorm)
    (T : ℝ) (offset : Fin N → Fin L → ℝ) (n : Fin N) :
    finLinftyNorm ((completeGraphIncidence L).map (Int.cast : ℤ → ℝ) *ᵥ
      channelSample g T offset n) ≤ graphSmoothnessBound Ω gNorm offset n := by
  have hgNorm : 0 ≤ gNorm := (abs_nonneg (g 0)).trans (hBound 0)
  have hτ_nonneg : 0 ≤ graphSmoothnessBound Ω gNorm offset n := by
    rw [graphSmoothnessBound_def, offsetSpread_def]
    have hs := finLinftyNorm_nonneg (fun p : Fin L × Fin L ↦ offset n p.1 - offset n p.2)
    positivity
  rw [finLinftyNorm_completeGraphIncidence_mulVec_le_iff L _ hτ_nonneg]
  intro l₁ l₂
  exact abs_channelSample_sub_le_of_bandLimited hL hΩ hbl hcont hBound T offset n l₁ l₂

end

end Papers.arxiv_2606_21012
