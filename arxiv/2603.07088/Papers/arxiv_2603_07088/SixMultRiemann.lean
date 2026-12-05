module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, Arne Decadt, Yanni Dong, Tao
   Hu, Quanyu Tang, "On the maximum product of distances of diameter $2$ point sets",
   arXiv:2603.07088, https://arxiv.org/abs/2603.07088. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_07088.SixMultPolygon
public import Papers.arxiv_2603_07088.SixMultIntegrals
public import PaperLib.Probability.ParabolicSPDE.RatioEstimator

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2603_07088.PerturbedPolygon

/-!
# Taylor Product Estimates and Modular-Subgrid 2D Riemann Sums

This module builds the analytic bridge for Section 4 of
`arXiv:2603.07088` under standard Lean axioms:

1. Fourth-order cosine/sine and first/second-order logarithmic Taylor remainder estimates, plus
   generic convergence criteria `tendsto_prod_one_sub_of_order1` and
   `tendsto_prod_one_sub_of_order2` for products $\prod_{p \in S_k} (1 - X_{k, p})$.
2. Uniform 2D Riemann-sum convergence on step-$s$ modular subgrids `modGrid k s (c k)` of
   $[0, \pi/6]^2$ for jointly continuous functions and for the Regime 1 integrand `sixMultH1`
   (which has a removable singularity at $(0, 0)$ handled via a smooth diagonal cutoff).

## Main declarations

- `Papers.arxiv_2603_07088.abs_one_sub_cos_sub_sq_div_two_le`,
  `Papers.arxiv_2603_07088.abs_sin_sub_le`,
  `Papers.arxiv_2603_07088.abs_log_one_sub_order2_le`,
  `Papers.arxiv_2603_07088.abs_log_one_sub_add_le`: trigonometric and log Taylor bounds
- `Papers.arxiv_2603_07088.tendsto_prod_one_sub_of_order1`,
  `Papers.arxiv_2603_07088.tendsto_prod_one_sub_of_order2`: product-from-sum limits
- `Papers.arxiv_2603_07088.modGrid`, `Papers.arxiv_2603_07088.modGridLt`: step-$s$ modular
  subgrids in `Icc 1 k` and `Icc 1 (k - 1)`
- `Papers.arxiv_2603_07088.tendsto_riemannSum_modGrid_continuous`,
  `Papers.arxiv_2603_07088.tendsto_riemannSum_modGrid_lt_of_tendsto`,
  `Papers.arxiv_2603_07088.tendsto_riemannSum_sixMultH1_modGrid`: modular-subgrid Riemann-sum
  convergence on $[0, \pi/6]^2$

## Source correspondence

- `paper.tex`, `arXiv:2603.07088`:
  - Section 4 (`\label{lem:2ndregime}`--`\label{lem:4thregime}`): Taylor
    reduction from products to 2D Riemann sums and singular-corner cutoff at $(0, 0)$

## Formalization Notes

None.
-/

public section

open Filter Set Finset MeasureTheory Real
open scoped Topology BigOperators

namespace Papers.arxiv_2603_07088

/-! ### 1. Trigonometric and Logarithmic Taylor Remainder Bounds -/

/-- For $|x| \le 1$, $|1 - \cos x - x^2 / 2| \le x^4$. -/
theorem abs_one_sub_cos_sub_sq_div_two_le {x : ℝ} (hx : |x| ≤ 1) :
    |1 - Real.cos x - x ^ 2 / 2| ≤ x ^ 4 := by
  have hb := Real.cos_bound hx
  have hpow : |x| ^ 4 = x ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
  rw [hpow] at hb
  calc |1 - Real.cos x - x ^ 2 / 2|
      = |-(Real.cos x - (1 - x ^ 2 / 2))| := by ring_nf
    _ = |Real.cos x - (1 - x ^ 2 / 2)| := abs_neg _
    _ ≤ x ^ 4 * (5 / 96) := hb
    _ ≤ x ^ 4 * 1 := mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
    _ = x ^ 4 := mul_one _

/-- For all $x \in \mathbb{R}$, $|\sin x - x| \le |x|^3$. -/
theorem abs_sin_sub_le (x : ℝ) : |Real.sin x - x| ≤ |x| ^ 3 := by
  have hnonneg : ∀ t : ℝ, 0 ≤ t → |Real.sin t - t| ≤ t ^ 3 := by
    intro t ht
    let f : ℝ → ℝ := fun u ↦ Real.sin u - (u - u ^ 3 / 6)
    have hf_hasDeriv : ∀ u : ℝ, HasDerivAt f (Real.cos u - (1 - u ^ 2 / 2)) u := by
      intro u
      have d1 := Real.hasDerivAt_sin u
      have d2 := (hasDerivAt_id u).sub ((hasDerivAt_pow 3 u).div_const 6)
      exact (d1.sub d2).congr_deriv (by ring)
    have hmono : MonotoneOn f (Set.Ici (0 : ℝ)) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop : Continuous f).continuousOn
        (fun u _ ↦ (hf_hasDeriv u).differentiableAt.differentiableWithinAt)
        (fun u _ ↦ by
          rw [(hf_hasDeriv u).deriv]
          linarith [Real.one_sub_sq_div_two_le_cos (x := u)])
    have hlo : t - t ^ 3 / 6 ≤ Real.sin t := by
      have h0 : f 0 ≤ f t := hmono (Set.mem_Ici.mpr le_rfl) ht ht
      simp only [f, Real.sin_zero, zero_pow (by norm_num : 3 ≠ 0), zero_div, sub_zero] at h0
      linarith
    have hhi : Real.sin t ≤ t := Real.sin_le ht
    rw [abs_le]
    constructor <;> nlinarith [pow_nonneg ht 3]
  rcases le_total 0 x with hx | hx
  · simpa [abs_of_nonneg hx] using hnonneg x hx
  · have h := hnonneg (-x) (neg_nonneg.mpr hx)
    rw [Real.sin_neg, show -Real.sin x - -x = -(Real.sin x - x) by ring, abs_neg] at h
    simpa [abs_of_nonpos hx] using h

/-- For $|u| \le 1 / 2$, $|\log(1 - u) + u + u^2 / 2| \le \frac{2}{3}|u|^3$. -/
theorem abs_log_one_sub_order2_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.log (1 - u) + u + u ^ 2 / 2| ≤ 2 / 3 * |u| ^ 3 := by
  set z : ℂ := ((-u : ℝ) : ℂ)
  have hz : ‖z‖ ≤ 1 / 2 := by simpa [z, Complex.norm_real] using hu
  have h1z : ‖1 + z‖ = 1 - u := by
    have hpos : 0 ≤ 1 - u := by linarith [(abs_le.mp hu).2]
    rw [show (1 : ℂ) + z = ((1 - u : ℝ) : ℂ) by dsimp [z]; push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg hpos]
  have hz_eq : z - z ^ 2 / 2 = ((-u - u ^ 2 / 2 : ℝ) : ℂ) := by
    dsimp [z]; push_cast; ring
  have hre : (z - z ^ 2 / 2).re = -u - u ^ 2 / 2 := by
    rw [hz_eq, Complex.ofReal_re]
  have hnorm : ‖z‖ = |u| := by simp [z, Complex.norm_real]
  have hbd := abs_log_norm_one_add_sub_le hz
  rw [h1z, hre, hnorm] at hbd
  convert hbd using 2; ring

/-- For $|u| \le 1 / 2$, $|\log(1 - u) + u| \le u^2$. -/
theorem abs_log_one_sub_add_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.log (1 - u) + u| ≤ u ^ 2 := by
  have h2 := abs_log_one_sub_order2_le hu
  have hhalf : |u ^ 2 / 2| = u ^ 2 / 2 := abs_of_nonneg (by positivity)
  calc |Real.log (1 - u) + u|
      = |(Real.log (1 - u) + u + u ^ 2 / 2) - u ^ 2 / 2| := by ring_nf
    _ ≤ |Real.log (1 - u) + u + u ^ 2 / 2| + |u ^ 2 / 2| := abs_sub _ _
    _ ≤ 2 / 3 * |u| ^ 3 + u ^ 2 / 2 := by rw [hhalf]; linarith
    _ = 2 / 3 * (|u| * |u| ^ 2) + u ^ 2 / 2 := by ring
    _ ≤ 2 / 3 * ((1 / 2) * |u| ^ 2) + u ^ 2 / 2 := by gcongr
    _ = 5 / 6 * u ^ 2 := by rw [sq_abs]; ring
    _ ≤ u ^ 2 := by nlinarith [sq_nonneg u]

/-! ### 2. Product-from-Sum Convergence Criteria -/

/-- First-order product-from-sum criterion: if $\max_{p \in S_k} |X_{k,p}| \to 0$,
$\sum_{p \in S_k} X_{k,p}^2 \to 0$, and $\sum_{p \in S_k} X_{k,p} \to L$, then
$\prod_{p \in S_k} (1 - X_{k,p}) \to e^{-L}$. -/
theorem tendsto_prod_one_sub_of_order1 {α : Type*} (S : ℕ → Finset α) (X : ℕ → α → ℝ)
    (M : ℕ → ℝ) (L : ℝ)
    (hX_le : ∀ k, ∀ p ∈ S k, |X k p| ≤ M k)
    (hM : Tendsto M atTop (𝓝 0))
    (hsq : Tendsto (fun k ↦ ∑ p ∈ S k, X k p ^ 2) atTop (𝓝 0))
    (hsum : Tendsto (fun k ↦ ∑ p ∈ S k, X k p) atTop (𝓝 L)) :
    Tendsto (fun k ↦ ∏ p ∈ S k, (1 - X k p)) atTop (𝓝 (Real.exp (-L))) := by
  have hM_half : ∀ᶠ k in atTop, M k ≤ 1 / 2 := by
    rw [Metric.tendsto_atTop] at hM
    obtain ⟨N, hN⟩ := hM (1 / 2) (by norm_num)
    filter_upwards [eventually_ge_atTop N] with k hk
    have := hN k hk; rw [Real.dist_eq, sub_zero] at this
    exact (le_abs_self _).trans this.le
  have hlog : Tendsto (fun k ↦ Real.log (∏ p ∈ S k, (1 - X k p))) atTop (𝓝 (-L)) := by
    have hdiff : Tendsto (fun k ↦ ∑ p ∈ S k, (Real.log (1 - X k p) + X k p)) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
        tendsto_const_nhds hsq (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
      filter_upwards [hM_half] with k hk
      rw [Real.norm_eq_abs]
      calc |∑ p ∈ S k, (Real.log (1 - X k p) + X k p)|
          ≤ ∑ p ∈ S k, |Real.log (1 - X k p) + X k p| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ p ∈ S k, X k p ^ 2 := Finset.sum_le_sum fun p hp ↦
            abs_log_one_sub_add_le ((hX_le k p hp).trans hk)
    have hlim := hdiff.sub hsum
    rw [zero_sub] at hlim
    refine hlim.congr' ?_
    filter_upwards [hM_half] with k hk
    have hne : ∀ p ∈ S k, 1 - X k p ≠ 0 := fun p hp ↦ by
      have hp_abs := (hX_le k p hp).trans hk
      linarith [(abs_le.mp hp_abs).2]
    rw [Real.log_prod hne, Finset.sum_add_distrib]; ring
  have hexp := (Real.continuous_exp.tendsto _).comp hlog
  refine hexp.congr' ?_
  filter_upwards [hM_half] with k hk
  have hpos : 0 < ∏ p ∈ S k, (1 - X k p) := Finset.prod_pos fun p hp ↦ by
    have hp_abs := (hX_le k p hp).trans hk
    linarith [(abs_le.mp hp_abs).2]
  exact Real.exp_log hpos

/-- Second-order product-from-sum criterion (for Regime 3): if $\max_{p \in S_k} |X_{k,p}| \to 0$,
$\sum_{p \in S_k} |X_{k,p}|^3 \to 0$, and $\sum_{p \in S_k} (X_{k,p} + X_{k,p}^2 / 2) \to L$, then
$\prod_{p \in S_k} (1 - X_{k,p}) \to e^{-L}$. -/
theorem tendsto_prod_one_sub_of_order2 {α : Type*} (S : ℕ → Finset α) (X : ℕ → α → ℝ)
    (M : ℕ → ℝ) (L : ℝ)
    (hX_le : ∀ k, ∀ p ∈ S k, |X k p| ≤ M k)
    (hM : Tendsto M atTop (𝓝 0))
    (hcube : Tendsto (fun k ↦ ∑ p ∈ S k, |X k p| ^ 3) atTop (𝓝 0))
    (hsum : Tendsto (fun k ↦ ∑ p ∈ S k, (X k p + X k p ^ 2 / 2)) atTop (𝓝 L)) :
    Tendsto (fun k ↦ ∏ p ∈ S k, (1 - X k p)) atTop (𝓝 (Real.exp (-L))) := by
  have hM_half : ∀ᶠ k in atTop, M k ≤ 1 / 2 := by
    rw [Metric.tendsto_atTop] at hM
    obtain ⟨N, hN⟩ := hM (1 / 2) (by norm_num)
    filter_upwards [eventually_ge_atTop N] with k hk
    have := hN k hk; rw [Real.dist_eq, sub_zero] at this
    exact (le_abs_self _).trans this.le
  have hlog : Tendsto (fun k ↦ Real.log (∏ p ∈ S k, (1 - X k p))) atTop (𝓝 (-L)) := by
    have hdiff : Tendsto (fun k ↦
        ∑ p ∈ S k, (Real.log (1 - X k p) + X k p + X k p ^ 2 / 2)) atTop (𝓝 0) := by
      have hcube' : Tendsto (fun k ↦ 2 / 3 * ∑ p ∈ S k, |X k p| ^ 3) atTop (𝓝 0) := by
        simpa using hcube.const_mul (2 / 3 : ℝ)
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
        tendsto_const_nhds hcube' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
      filter_upwards [hM_half] with k hk
      rw [Real.norm_eq_abs, Finset.mul_sum]
      calc |∑ p ∈ S k, (Real.log (1 - X k p) + X k p + X k p ^ 2 / 2)|
          ≤ ∑ p ∈ S k, |Real.log (1 - X k p) + X k p + X k p ^ 2 / 2| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ p ∈ S k, 2 / 3 * |X k p| ^ 3 :=
            Finset.sum_le_sum fun p hp ↦ abs_log_one_sub_order2_le ((hX_le k p hp).trans hk)
    have hlim := hdiff.sub hsum
    rw [zero_sub] at hlim
    refine hlim.congr' ?_
    filter_upwards [hM_half] with k hk
    have hne : ∀ p ∈ S k, 1 - X k p ≠ 0 := fun p hp ↦ by
      have hp_abs := (hX_le k p hp).trans hk
      linarith [(abs_le.mp hp_abs).2]
    rw [Real.log_prod hne, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  have hexp := (Real.continuous_exp.tendsto _).comp hlog
  refine hexp.congr' ?_
  filter_upwards [hM_half] with k hk
  have hpos : 0 < ∏ p ∈ S k, (1 - X k p) := Finset.prod_pos fun p hp ↦ by
    have hp_abs := (hX_le k p hp).trans hk
    linarith [(abs_le.mp hp_abs).2]
  exact Real.exp_log hpos

/-! ### 3. Modular-Subgrid 2D Riemann Sums on `[0, π/6]^2` -/

/-- Step-$s$ modular subgrid $\{i \in [1, k] : i \equiv c \pmod s\}$. -/
def modGrid (k s c : ℕ) : Finset ℕ :=
  (Finset.Icc 1 k).filter (fun i ↦ i % s = c % s)

/-- Strict upper-truncated step-$s$ modular subgrid $\{i \in [1, k - 1] : i \equiv c \pmod s\}$. -/
def modGridLt (k s c : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (k - 1)).filter (fun i ↦ i % s = c % s)

theorem modGrid_def (k s c : ℕ) :
    modGrid k s c = (Finset.Icc 1 k).filter (fun i ↦ i % s = c % s) := by rfl

theorem modGridLt_def (k s c : ℕ) :
    modGridLt k s c = (Finset.Icc 1 (k - 1)).filter (fun i ↦ i % s = c % s) := by rfl

theorem modGridLt_subset_modGrid (k s c : ℕ) : modGridLt k s c ⊆ modGrid k s c := by
  intro i hi
  simp only [modGridLt_def, modGrid_def, Finset.mem_filter, Finset.mem_Icc] at hi ⊢
  exact ⟨⟨hi.1.1, hi.1.2.trans (Nat.sub_le k 1)⟩, hi.2⟩

theorem modGrid_sdiff_modGridLt_subset (k s c : ℕ) :
    modGrid k s c \ modGridLt k s c ⊆ {k} := by
  intro i hi
  simp only [Finset.mem_sdiff, modGrid_def, modGridLt_def, Finset.mem_filter, Finset.mem_Icc,
    Finset.mem_singleton] at hi ⊢
  omega

private def modShift (s c q : ℕ) : ℕ := q * s + if c % s = 0 then s else c % s

private lemma modShift_injective {s : ℕ} (hs : 1 ≤ s) (c : ℕ) :
    Function.Injective (modShift s c) := fun q₁ q₂ h ↦ by
  dsimp [modShift] at h
  exact Nat.mul_right_cancel (by omega) (Nat.add_right_cancel h)

private lemma modGrid_main_bij {k s c : ℕ} (hs : 1 ≤ s) :
    (Finset.Icc 1 ((k / s) * s)).filter (fun i ↦ i % s = c % s) =
      (Finset.range (k / s)).image (modShift s c) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨⟨hi1, hik⟩, himod⟩
    by_cases hc0 : c % s = 0
    · have hidvd : s ∣ i := Nat.dvd_of_mod_eq_zero (by omega)
      have hsle : s ≤ i := Nat.le_of_dvd (by omega) hidvd
      have hi_div : 1 ≤ i / s := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      refine ⟨i / s - 1, ?_, ?_⟩
      · have hmul : (i / s) * s ≤ (k / s) * s := by
          rwa [Nat.div_mul_cancel hidvd]
        have := Nat.le_of_mul_le_mul_right hmul (by omega)
        omega
      · dsimp [modShift]; simp only [hc0, ↓reduceIte]
        rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (by
          calc s = 1 * s := by ring
            _ ≤ (i / s) * s := Nat.mul_le_mul_right s hi_div), Nat.div_mul_cancel hidvd]
    · refine ⟨i / s, ?_, ?_⟩
      · have hlt_mul : (i / s) * s < (k / s) * s := by
          have hdiv := Nat.div_add_mod i s
          have hmod_pos : 0 < i % s := by omega
          nlinarith
        exact Nat.lt_of_mul_lt_mul_right hlt_mul
      · dsimp [modShift]; simp only [hc0, ↓reduceIte]
        have := Nat.div_add_mod i s; rw [mul_comm s (i / s), himod] at this; exact this
  · rintro ⟨q, hq, rfl⟩
    dsimp [modShift]
    have hcs : c % s < s := Nat.mod_lt c (by omega)
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · split_ifs with h <;> omega
    · have hq1 : q + 1 ≤ k / s := hq
      have hmul : (q + 1) * s ≤ (k / s) * s := Nat.mul_le_mul_right s hq1
      split_ifs with h <;> nlinarith
    · rw [mul_comm q s, Nat.mul_add_mod]
      split_ifs with h
      · rw [Nat.mod_self, h]
      · exact Nat.mod_eq_of_lt hcs

private lemma modGrid_split (k s c : ℕ) (hs : 1 ≤ s) :
    modGrid k s c =
      (Finset.range (k / s)).image (modShift s c) ∪
        ((Finset.Icc ((k / s) * s + 1) k).filter (fun i ↦ i % s = c % s)) := by
  have hms : (k / s) * s ≤ k := Nat.div_mul_le_self k s
  rw [← modGrid_main_bij hs, modGrid_def, ← Finset.filter_union]
  congr 1
  ext i; simp only [Finset.mem_Icc, Finset.mem_union]; omega

private lemma modGrid_disjoint (k s c : ℕ) (hs : 1 ≤ s) :
    Disjoint ((Finset.range (k / s)).image (modShift s c))
      ((Finset.Icc ((k / s) * s + 1) k).filter (fun i ↦ i % s = c % s)) := by
  rw [← modGrid_main_bij hs, Finset.disjoint_left]
  intro i h1 h2
  simp only [Finset.mem_filter, Finset.mem_Icc] at h1 h2
  omega

private lemma modGrid_rem_card_le (k s c : ℕ) (hs : 1 ≤ s) :
    ((Finset.Icc ((k / s) * s + 1) k).filter (fun i ↦ i % s = c % s)).card ≤ s := by
  let q := k / s
  let r := k % s
  have hdiv : q * s + r = k := by
    have := Nat.div_add_mod k s; dsimp [q, r]; linarith
  have hr : r < s := Nat.mod_lt k (by omega)
  calc ((Finset.Icc (q * s + 1) k).filter (fun i ↦ i % s = c % s)).card
      ≤ (Finset.Icc (q * s + 1) k).card := Finset.card_filter_le _ _
    _ = k + 1 - (q * s + 1) := by rw [Nat.card_Icc]
    _ = r := by omega
    _ ≤ s := hr.le

/-- Upper bound on the cardinality of `modGrid k s c`. -/
theorem modGrid_card_le {k s : ℕ} (hs : 1 ≤ s) (c : ℕ) :
    (modGrid k s c).card ≤ k / s + s := by
  rw [modGrid_split k s c hs, Finset.card_union_of_disjoint (modGrid_disjoint k s c hs),
    Finset.card_image_of_injective _ (modShift_injective hs c), Finset.card_range]
  exact Nat.add_le_add_left (modGrid_rem_card_le k s c hs) _

private lemma abs_riemannSum_modGrid_sub_le (k s : ℕ) (hs : 1 ≤ s) (c₁ c₂ : ℕ)
    (g : ℝ × ℝ → ℝ) {B : ℝ}
    (hg_bd : ∀ x ∈ Icc 0 (Real.pi / 6), ∀ y ∈ Icc 0 (Real.pi / 6), |g (x, y)| ≤ B)
    (hsk : s ≤ k) :
    |((s : ℝ) * sixMultDelta k) ^ 2 *
        (∑ i ∈ modGrid k s c₁, ∑ j ∈ modGrid k s c₂,
          g ((i : ℝ) * sixMultDelta k, (j : ℝ) * sixMultDelta k)) -
      ((s : ℝ) * sixMultDelta k) ^ 2 *
        (∑ q₁ ∈ Finset.range (k / s), ∑ q₂ ∈ Finset.range (k / s),
          g ((modShift s c₁ q₁ : ℝ) * sixMultDelta k,
            (modShift s c₂ q₂ : ℝ) * sixMultDelta k))| ≤
      3 * (s : ℝ) ^ 3 * (Real.pi / 6) ^ 2 * |B| / (k : ℝ) := by
  have hk : 1 ≤ k := hs.trans hsk
  have hkδ := k_mul_sixMultDelta hk
  have hδpos := sixMultDelta_pos hk
  have hB_nn : 0 ≤ |B| := abs_nonneg B
  let M₁ := (Finset.range (k / s)).image (modShift s c₁)
  let R₁ := (Finset.Icc ((k / s) * s + 1) k).filter (fun i ↦ i % s = c₁ % s)
  let M₂ := (Finset.range (k / s)).image (modShift s c₂)
  let R₂ := (Finset.Icc ((k / s) * s + 1) k).filter (fun i ↦ i % s = c₂ % s)
  have hmem_Icc : ∀ i ∈ modGrid k s c₁, (i : ℝ) * sixMultDelta k ∈ Icc 0 (Real.pi / 6) := by
    intro i hi
    simp only [modGrid_def, Finset.mem_filter, Finset.mem_Icc] at hi
    refine ⟨mul_nonneg (Nat.cast_nonneg _) hδpos.le, ?_⟩
    have : (i : ℝ) ≤ k := by exact_mod_cast hi.1.2
    linarith [mul_le_mul_of_nonneg_right this hδpos.le]
  have hmem_Icc₂ : ∀ j ∈ modGrid k s c₂, (j : ℝ) * sixMultDelta k ∈ Icc 0 (Real.pi / 6) := by
    intro j hj
    simp only [modGrid_def, Finset.mem_filter, Finset.mem_Icc] at hj
    refine ⟨mul_nonneg (Nat.cast_nonneg _) hδpos.le, ?_⟩
    have : (j : ℝ) ≤ k := by exact_mod_cast hj.1.2
    linarith [mul_le_mul_of_nonneg_right this hδpos.le]
  have hmain_eq : ∑ q₁ ∈ Finset.range (k / s), ∑ q₂ ∈ Finset.range (k / s),
        g ((modShift s c₁ q₁ : ℝ) * sixMultDelta k, (modShift s c₂ q₂ : ℝ) * sixMultDelta k) =
      ∑ i ∈ M₁, ∑ j ∈ M₂, g ((i : ℝ) * sixMultDelta k, (j : ℝ) * sixMultDelta k) := by
    rw [Finset.sum_image (fun a _ b _ h ↦ modShift_injective hs c₁ h)]
    refine Finset.sum_congr rfl fun q₁ _ ↦ ?_
    rw [Finset.sum_image (fun a _ b _ h ↦ modShift_injective hs c₂ h)]
  have hsplit_sum : (∑ i ∈ modGrid k s c₁, ∑ j ∈ modGrid k s c₂,
        g ((i : ℝ) * sixMultDelta k, (j : ℝ) * sixMultDelta k)) -
      ∑ i ∈ M₁, ∑ j ∈ M₂, g ((i : ℝ) * sixMultDelta k, (j : ℝ) * sixMultDelta k) =
      (∑ i ∈ M₁, ∑ j ∈ R₂, g ((i : ℝ) * sixMultDelta k, (j : ℝ) * sixMultDelta k)) +
        (∑ i ∈ R₁, ∑ j ∈ modGrid k s c₂,
          g ((i : ℝ) * sixMultDelta k, (j : ℝ) * sixMultDelta k)) := by
    rw [modGrid_split k s c₁ hs, Finset.sum_union (modGrid_disjoint k s c₁ hs)]
    have hM₁ : ∑ i ∈ M₁, ∑ j ∈ modGrid k s c₂,
          g ((i : ℝ) * sixMultDelta k, (j : ℝ) * sixMultDelta k) =
        (∑ i ∈ M₁, ∑ j ∈ M₂, g ((i : ℝ) * sixMultDelta k, (j : ℝ) * sixMultDelta k)) +
          ∑ i ∈ M₁, ∑ j ∈ R₂, g ((i : ℝ) * sixMultDelta k, (j : ℝ) * sixMultDelta k) := by
      simp_rw [modGrid_split k s c₂ hs, Finset.sum_union (modGrid_disjoint k s c₂ hs),
        Finset.sum_add_distrib]
      rfl
    rw [hM₁]; ring
  have hM₁_sub : M₁ ⊆ modGrid k s c₁ := by
    rw [modGrid_split k s c₁ hs]; exact Finset.subset_union_left
  have hR₁_sub : R₁ ⊆ modGrid k s c₁ := by
    rw [modGrid_split k s c₁ hs]; exact Finset.subset_union_right
  have hR₂_sub : R₂ ⊆ modGrid k s c₂ := by
    rw [modGrid_split k s c₂ hs]; exact Finset.subset_union_right
  have hbd1 : |∑ i ∈ M₁, ∑ j ∈ R₂, g ((i : ℝ) * sixMultDelta k, (j : ℝ) * sixMultDelta k)| ≤
      (M₁.card : ℝ) * (R₂.card : ℝ) * |B| := by
    calc |∑ i ∈ M₁, ∑ j ∈ R₂, g ((i : ℝ) * sixMultDelta k, (j : ℝ) * sixMultDelta k)|
        ≤ ∑ i ∈ M₁, ∑ j ∈ R₂, |g ((i : ℝ) * sixMultDelta k, (j : ℝ) * sixMultDelta k)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦
            Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _i ∈ M₁, ∑ _j ∈ R₂, |B| :=
          Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦
            (hg_bd _ (hmem_Icc i (hM₁_sub hi)) _ (hmem_Icc₂ j (hR₂_sub hj))).trans (le_abs_self B)
      _ = (M₁.card : ℝ) * (R₂.card : ℝ) * |B| := by
          simp only [Finset.sum_const, nsmul_eq_mul]; ring
  have hbd2 : |∑ i ∈ R₁, ∑ j ∈ modGrid k s c₂,
        g ((i : ℝ) * sixMultDelta k, (j : ℝ) * sixMultDelta k)| ≤
      (R₁.card : ℝ) * ((modGrid k s c₂).card : ℝ) * |B| := by
    calc |∑ i ∈ R₁, ∑ j ∈ modGrid k s c₂, g ((i : ℝ) * sixMultDelta k, (j : ℝ) * sixMultDelta k)|
        ≤ ∑ i ∈ R₁, ∑ j ∈ modGrid k s c₂,
            |g ((i : ℝ) * sixMultDelta k, (j : ℝ) * sixMultDelta k)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦
            Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _i ∈ R₁, ∑ _j ∈ modGrid k s c₂, |B| :=
          Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦
            (hg_bd _ (hmem_Icc i (hR₁_sub hi)) _ (hmem_Icc₂ j hj)).trans (le_abs_self B)
      _ = (R₁.card : ℝ) * ((modGrid k s c₂).card : ℝ) * |B| := by
          simp only [Finset.sum_const, nsmul_eq_mul]; ring
  have hM₁_card : (M₁.card : ℝ) ≤ (k / s : ℕ) := by
    rw [Finset.card_image_of_injective _ (modShift_injective hs c₁), Finset.card_range]
  have hR₁_card : (R₁.card : ℝ) ≤ s := Nat.cast_le.mpr (modGrid_rem_card_le k s c₁ hs)
  have hR₂_card : (R₂.card : ℝ) ≤ s := Nat.cast_le.mpr (modGrid_rem_card_le k s c₂ hs)
  have hG₂_card : ((modGrid k s c₂).card : ℝ) ≤ (k / s : ℕ) + s := by
    have hcard : (modGrid k s c₂).card ≤ k / s + s := modGrid_card_le hs c₂
    exact_mod_cast hcard
  have hdiv_le : ((k / s : ℕ) : ℝ) * (s : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self k s
  have hterms_le : (M₁.card : ℝ) * (R₂.card : ℝ) + (R₁.card : ℝ) * ((modGrid k s c₂).card : ℝ) ≤
      3 * (s : ℝ) * (k : ℝ) := by
    have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
    have hsk' : (s : ℝ) ≤ k := by exact_mod_cast hsk
    have hmul1 : (M₁.card : ℝ) * (R₂.card : ℝ) ≤ (k : ℝ) := by
      calc (M₁.card : ℝ) * (R₂.card : ℝ) ≤ ((k / s : ℕ) : ℝ) * (s : ℝ) := by gcongr
        _ ≤ k := hdiv_le
    have hmul2 : (R₁.card : ℝ) * ((modGrid k s c₂).card : ℝ) ≤ (k : ℝ) + (s : ℝ) ^ 2 := by
      calc (R₁.card : ℝ) * ((modGrid k s c₂).card : ℝ)
          ≤ (s : ℝ) * (((k / s : ℕ) : ℝ) + s) := by gcongr
        _ = ((k / s : ℕ) : ℝ) * s + (s : ℝ) ^ 2 := by ring
        _ ≤ (k : ℝ) + (s : ℝ) ^ 2 := by linarith [hdiv_le]
    calc (M₁.card : ℝ) * (R₂.card : ℝ) + (R₁.card : ℝ) * ((modGrid k s c₂).card : ℝ)
        ≤ (k : ℝ) + ((k : ℝ) + (s : ℝ) ^ 2) := add_le_add hmul1 hmul2
      _ ≤ 3 * (s : ℝ) * (k : ℝ) := by nlinarith [hs1, hsk']
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hmain_eq, ← mul_sub, hsplit_sum, abs_mul, abs_of_nonneg (sq_nonneg _)]
  calc ((s : ℝ) * sixMultDelta k) ^ 2 * |∑ i ∈ M₁, _ + ∑ i ∈ R₁, _|
      ≤ ((s : ℝ) * sixMultDelta k) ^ 2 *
          ((M₁.card : ℝ) * (R₂.card : ℝ) * |B| +
            (R₁.card : ℝ) * ((modGrid k s c₂).card : ℝ) * |B|) := by
        gcongr; exact (abs_add_le _ _).trans (add_le_add hbd1 hbd2)
    _ = ((s : ℝ) * sixMultDelta k) ^ 2 *
          ((M₁.card : ℝ) * (R₂.card : ℝ) + (R₁.card : ℝ) * ((modGrid k s c₂).card : ℝ)) * |B| := by
        ring
    _ ≤ ((s : ℝ) * sixMultDelta k) ^ 2 * (3 * (s : ℝ) * (k : ℝ)) * |B| := by gcongr
    _ = 3 * (s : ℝ) ^ 3 * (Real.pi / 6) ^ 2 * |B| / (k : ℝ) := by
        rw [sixMultDelta_def]; field_simp [hk0]

/-- Modular-subgrid 2D Riemann-sum convergence for any function continuous on `[0, π/6]^2`. -/
theorem tendsto_riemannSum_modGrid_continuous {s : ℕ} (hs : 1 ≤ s) (c₁ c₂ : ℕ → ℕ)
    {g : ℝ × ℝ → ℝ} (hg : ContinuousOn g (Set.Icc 0 (Real.pi / 6) ×ˢ Set.Icc 0 (Real.pi / 6))) :
    Tendsto (fun k : ℕ ↦ ((s : ℝ) * sixMultDelta k) ^ 2 *
        ∑ i ∈ modGrid k s (c₁ k), ∑ j ∈ modGrid k s (c₂ k),
          g ((i : ℝ) * sixMultDelta k, (j : ℝ) * sixMultDelta k))
      atTop (𝓝 (∫ y in (0 : ℝ)..(Real.pi / 6), ∫ x in (0 : ℝ)..(Real.pi / 6), g (x, y))) := by
  let rect : Set (ℝ × ℝ) := Set.Icc 0 (Real.pi / 6) ×ˢ Set.Icc 0 (Real.pi / 6)
  have hcomp : IsCompact rect := isCompact_Icc.prod isCompact_Icc
  have hne : rect.Nonempty := ⟨(0, 0), ⟨le_rfl, by positivity [Real.pi_pos]⟩,
    ⟨le_rfl, by positivity [Real.pi_pos]⟩⟩
  obtain ⟨pmax, _, hpmax⟩ := hcomp.exists_isMaxOn hne (continuous_abs.comp_continuousOn hg)
  set B : ℝ := |g pmax| + 1
  have hg_bd : ∀ x ∈ Set.Icc 0 (Real.pi / 6), ∀ y ∈ Set.Icc 0 (Real.pi / 6), |g (x, y)| ≤ B := by
    intro x hx y hy
    have := hpmax (Set.mk_mem_prod hx hy)
    dsimp [Function.comp] at this
    linarith
  have huc : UniformContinuousOn g rect := hcomp.uniformContinuousOn_of_continuous hg
  have hm_atTop : Tendsto (fun k : ℕ ↦ k / s) atTop atTop :=
    tendsto_atTop_atTop.mpr fun N ↦ ⟨N * s, fun k hk ↦ (Nat.le_div_iff_mul_le (by omega)).mpr hk⟩
  have hriem := (ProbabilityTheory.tendsto_riemannSum_rect_of_shift
    (a := 0) (b := Real.pi / 6) (c := 0) (d := Real.pi / 6) (θ₁ := 1) (θ₂ := 1)
    (by positivity [Real.pi_pos]) (by positivity [Real.pi_pos])
    ⟨zero_le_one, le_rfl⟩ ⟨zero_le_one, le_rfl⟩ hg).comp
    (hm_atTop.prodMk hm_atTop)
  rw [Metric.tendsto_atTop] at hriem ⊢
  intro ε hε
  obtain ⟨η, hη, hη_spec⟩ := Metric.uniformContinuousOn_iff.mp huc
    (ε / (4 * (Real.pi / 6) ^ 2)) (by positivity)
  obtain ⟨N₁, hN₁⟩ := hriem (ε / 4) (by positivity)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (Real.pi * (s : ℝ) / η)
  obtain ⟨N₃, hN₃⟩ := exists_nat_gt (12 * (s : ℝ) ^ 3 * (Real.pi / 6) ^ 2 * |B| / ε)
  obtain ⟨N₄, hN₄⟩ := exists_nat_gt (8 * (s : ℝ) * ((Real.pi / 6) ^ 2 * B) / ε)
  refine ⟨max (max (max N₁ N₂) (max N₃ N₄)) (2 * s), fun k hk ↦ ?_⟩
  have hkN1 : N₁ ≤ k := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_max_left _ _)) hk
  have hkN2 : N₂ ≤ k := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_max_left _ _)) hk
  have hkN3 : N₃ ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_trans (le_max_left _ _) hk)
  have hkN4 : N₄ ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_trans (le_max_left _ _) hk)
  have hk2s : 2 * s ≤ k := le_trans (le_max_right _ _) hk
  have hm1 : 1 ≤ k / s := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hk1 : 1 ≤ k := by omega
  have hnpos : (0 : ℝ) < k := by positivity
  have hmpos : (0 : ℝ) < (k / s : ℕ) := by positivity
  set m : ℕ := k / s
  set hm : ℝ := (Real.pi / 6) / (m : ℝ)
  set δ : ℝ := sixMultDelta k
  have hriem_k := hN₁ k hkN1
  have hkm_diff_nat : k - m * s < s := by
    let r := k % s
    have hdiv : m * s + r = k := by
      have := Nat.div_add_mod k s; dsimp [m, r]; linarith
    have hr : r < s := Nat.mod_lt k (by omega)
    omega
  have hms_k : (m : ℝ) * (s : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.div_mul_le_self k s
  have hkm_diff : (k : ℝ) - (m : ℝ) * (s : ℝ) < (s : ℝ) := by
    have h1 : ((k - m * s : ℕ) : ℝ) < (s : ℝ) := by exact_mod_cast hkm_diff_nat
    rwa [Nat.cast_sub (Nat.div_mul_le_self k s), Nat.cast_mul] at h1
  have hshift_pt : ∀ c q, q ∈ Finset.range m →
      (modShift s c q : ℝ) * δ ∈ Set.Icc 0 (Real.pi / 6) ∧
      ((q : ℝ) + 1) * hm ∈ Set.Icc 0 (Real.pi / 6) ∧
      |((q : ℝ) + 1) * hm - (modShift s c q : ℝ) * δ| < η := by
    intro c q hq
    have hq_lt : q < m := Finset.mem_range.mp hq
    have hms : (modShift s c q) ≤ m * s := by
      dsimp [modShift]
      have hcs : c % s < s := Nat.mod_lt c (by omega)
      split_ifs <;> nlinarith
    have hq1_le : ((q : ℝ) + 1) ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hq_lt
    have h1 : (modShift s c q : ℝ) * δ ∈ Set.Icc 0 (Real.pi / 6) := by
      refine ⟨mul_nonneg (Nat.cast_nonneg _) (sixMultDelta_pos hk1).le, ?_⟩
      have hle_k : (modShift s c q : ℝ) ≤ k := by exact_mod_cast hms.trans (Nat.div_mul_le_self k s)
      have hk_eq := k_mul_sixMultDelta hk1
      calc (modShift s c q : ℝ) * δ ≤ (k : ℝ) * δ :=
            mul_le_mul_of_nonneg_right hle_k (sixMultDelta_pos hk1).le
        _ = Real.pi / 6 := hk_eq
    have h2 : ((q : ℝ) + 1) * hm ∈ Set.Icc 0 (Real.pi / 6) := by
      refine ⟨by positivity, ?_⟩
      dsimp [hm]
      calc ((q : ℝ) + 1) * ((Real.pi / 6) / (m : ℝ))
          ≤ (m : ℝ) * ((Real.pi / 6) / (m : ℝ)) := mul_le_mul_of_nonneg_right hq1_le (by positivity)
        _ = Real.pi / 6 := mul_div_cancel₀ _ hmpos.ne'
    have h3 : |((q : ℝ) + 1) * hm - (modShift s c q : ℝ) * δ| < η := by
      have h_upper : ((q : ℝ) + 1) * (s : ℝ) * δ ≤ ((q : ℝ) + 1) * hm := by
        dsimp [hm, δ]; rw [sixMultDelta_def]
        rw [show ((q : ℝ) + 1) * (s : ℝ) * (Real.pi / (6 * (k : ℝ))) =
            ((q : ℝ) + 1) * ((Real.pi / 6) / (m : ℝ)) * ((m : ℝ) * (s : ℝ) / (k : ℝ)) by
          field_simp [hmpos.ne', hnpos.ne']]
        exact mul_le_of_le_one_right (by positivity) ((div_le_one hnpos).mpr hms_k)
      have h_diff1 : ((q : ℝ) + 1) * hm - ((q : ℝ) + 1) * (s : ℝ) * δ ≤
          (Real.pi / 6) * (s : ℝ) / (k : ℝ) := by
        dsimp [hm, δ]; rw [sixMultDelta_def]
        have heq : ((q : ℝ) + 1) * ((Real.pi / 6) / (m : ℝ)) -
              ((q : ℝ) + 1) * (s : ℝ) * (Real.pi / (6 * (k : ℝ))) =
            (((q : ℝ) + 1) / (m : ℝ)) * (Real.pi / 6) *
              (((k : ℝ) - (m : ℝ) * (s : ℝ)) / (k : ℝ)) := by
          field_simp [hmpos.ne', hnpos.ne']
        rw [heq]
        calc (((q : ℝ) + 1) / (m : ℝ)) * (Real.pi / 6) *
              (((k : ℝ) - (m : ℝ) * (s : ℝ)) / (k : ℝ))
            ≤ 1 * (Real.pi / 6) * ((s : ℝ) / (k : ℝ)) :=
              mul_le_mul (mul_le_mul_of_nonneg_right ((div_le_one hmpos).mpr hq1_le)
                (by positivity [Real.pi_pos]))
                (div_le_div_of_nonneg_right hkm_diff.le hnpos.le)
                (div_nonneg (sub_nonneg.mpr hms_k) hnpos.le) (by positivity [Real.pi_pos])
          _ = (Real.pi / 6) * (s : ℝ) / (k : ℝ) := by ring
      have h_lo : ((q : ℝ) : ℝ) * (s : ℝ) * δ ≤ (modShift s c q : ℝ) * δ := by
        have hle : q * s ≤ modShift s c q := by dsimp [modShift]; omega
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (sixMultDelta_pos hk1).le
      have h_hi : (modShift s c q : ℝ) * δ ≤ ((q : ℝ) + 1) * (s : ℝ) * δ := by
        have hle : modShift s c q ≤ (q + 1) * s := by
          dsimp [modShift]; have := Nat.mod_lt c (by omega : 0 < s); split_ifs <;> nlinarith
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (sixMultDelta_pos hk1).le
      have h_diff2 : ((q : ℝ) + 1) * (s : ℝ) * δ - (modShift s c q : ℝ) * δ ≤
          (Real.pi / 6) * (s : ℝ) / (k : ℝ) := by
        have h1' : ((q : ℝ) + 1) * (s : ℝ) * δ - (modShift s c q : ℝ) * δ ≤ (s : ℝ) * δ := by
          linarith
        have h2' : (s : ℝ) * δ = (Real.pi / 6) * (s : ℝ) / (k : ℝ) := by
          dsimp [δ]; rw [sixMultDelta_def]; ring
        linarith
      have hk_eta : (Real.pi / 3) * (s : ℝ) / (k : ℝ) < η := by
        have hN2' : Real.pi * (s : ℝ) / η < (k : ℝ) :=
          hN₂.trans_le (Nat.cast_le.mpr hkN2)
        rw [div_lt_iff₀ hη] at hN2'
        rw [div_lt_iff₀ hnpos]
        have hpos : 0 ≤ Real.pi * (s : ℝ) := by positivity [Real.pi_pos]
        linarith
      have hsum_le : ((q : ℝ) + 1) * hm - (modShift s c q : ℝ) * δ ≤
          (Real.pi / 3) * (s : ℝ) / (k : ℝ) := by
        calc ((q : ℝ) + 1) * hm - (modShift s c q : ℝ) * δ
            = (((q : ℝ) + 1) * hm - ((q : ℝ) + 1) * (s : ℝ) * δ) +
                (((q : ℝ) + 1) * (s : ℝ) * δ - (modShift s c q : ℝ) * δ) := by ring
          _ ≤ (Real.pi / 6) * (s : ℝ) / (k : ℝ) + (Real.pi / 6) * (s : ℝ) / (k : ℝ) :=
              add_le_add h_diff1 h_diff2
          _ = (Real.pi / 3) * (s : ℝ) / (k : ℝ) := by ring
      rw [abs_of_nonneg (by linarith)]
      linarith
    exact ⟨h1, h2, h3⟩
  have h1 : |((s : ℝ) * δ) ^ 2 *
        (∑ i ∈ modGrid k s (c₁ k), ∑ j ∈ modGrid k s (c₂ k), g ((i : ℝ) * δ, (j : ℝ) * δ)) -
      ((s : ℝ) * δ) ^ 2 *
        (∑ q₁ ∈ Finset.range m, ∑ q₂ ∈ Finset.range m,
          g ((modShift s (c₁ k) q₁ : ℝ) * δ, (modShift s (c₂ k) q₂ : ℝ) * δ))| < ε / 4 := by
    have hbd := abs_riemannSum_modGrid_sub_le k s hs (c₁ k) (c₂ k) g hg_bd (by omega)
    have hN3' : 12 * (s : ℝ) ^ 3 * (Real.pi / 6) ^ 2 * |B| / ε < (k : ℝ) :=
      hN₃.trans_le (Nat.cast_le.mpr hkN3)
    rw [div_lt_iff₀ hε] at hN3'
    have hlt : 3 * (s : ℝ) ^ 3 * (Real.pi / 6) ^ 2 * |B| / (k : ℝ) < ε / 4 := by
      rw [div_lt_div_iff₀ hnpos (by norm_num)]; linarith
    exact hbd.trans_lt hlt
  have h2 : |((s : ℝ) * δ) ^ 2 *
        (∑ q₁ ∈ Finset.range m, ∑ q₂ ∈ Finset.range m,
          g ((modShift s (c₁ k) q₁ : ℝ) * δ, (modShift s (c₂ k) q₂ : ℝ) * δ)) -
      ((s : ℝ) * δ) ^ 2 *
        (∑ q₁ ∈ Finset.range m, ∑ q₂ ∈ Finset.range m,
          g (((q₁ : ℝ) + 1) * hm, ((q₂ : ℝ) + 1) * hm))| ≤ ε / 4 := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (sq_nonneg _)]
    have hterm_lt : ∀ q₁ ∈ Finset.range m, ∀ q₂ ∈ Finset.range m,
        |g ((modShift s (c₁ k) q₁ : ℝ) * δ, (modShift s (c₂ k) q₂ : ℝ) * δ) -
          g (((q₁ : ℝ) + 1) * hm, ((q₂ : ℝ) + 1) * hm)| < ε / (4 * (Real.pi / 6) ^ 2) := by
      intro q₁ hq₁ q₂ hq₂
      obtain ⟨hx1, hx2, hdx⟩ := hshift_pt (c₁ k) q₁ hq₁
      obtain ⟨hy1, hy2, hdy⟩ := hshift_pt (c₂ k) q₂ hq₂
      have hdist : dist ((modShift s (c₁ k) q₁ : ℝ) * δ, (modShift s (c₂ k) q₂ : ℝ) * δ)
          (((q₁ : ℝ) + 1) * hm, ((q₂ : ℝ) + 1) * hm) < η := by
        rw [Prod.dist_eq, max_lt_iff]
        exact ⟨by rwa [Real.dist_eq, abs_sub_comm], by rwa [Real.dist_eq, abs_sub_comm]⟩
      simpa [Real.dist_eq] using hη_spec _ ⟨hx1, hy1⟩ _ ⟨hx2, hy2⟩ hdist
    have hms_le : ((m : ℝ) * (s : ℝ) * δ) ^ 2 ≤ (Real.pi / 6) ^ 2 := by
      have h1' : (m : ℝ) * (s : ℝ) ≤ k := by exact_mod_cast Nat.div_mul_le_self k s
      have h2' : (m : ℝ) * (s : ℝ) * δ ≤ Real.pi / 6 := by
        calc (m : ℝ) * (s : ℝ) * δ ≤ (k : ℝ) * δ :=
              mul_le_mul_of_nonneg_right h1' (sixMultDelta_pos hk1).le
          _ = Real.pi / 6 := k_mul_sixMultDelta hk1
      exact pow_le_pow_left₀ (mul_nonneg (by positivity) (sixMultDelta_pos hk1).le) h2' 2
    calc ((s : ℝ) * δ) ^ 2 *
          |∑ q₁ ∈ Finset.range m,
            ((∑ q₂ ∈ Finset.range m,
                g ((modShift s (c₁ k) q₁ : ℝ) * δ, (modShift s (c₂ k) q₂ : ℝ) * δ)) -
              ∑ q₂ ∈ Finset.range m, g (((q₁ : ℝ) + 1) * hm, ((q₂ : ℝ) + 1) * hm))|
        ≤ ((s : ℝ) * δ) ^ 2 *
            ∑ q₁ ∈ Finset.range m, ∑ q₂ ∈ Finset.range m,
              |g ((modShift s (c₁ k) q₁ : ℝ) * δ, (modShift s (c₂ k) q₂ : ℝ) * δ) -
                g (((q₁ : ℝ) + 1) * hm, ((q₂ : ℝ) + 1) * hm)| := by
          gcongr
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q₁ _ ↦ ?_)
          rw [← Finset.sum_sub_distrib]
          exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ((s : ℝ) * δ) ^ 2 *
            ∑ _q₁ ∈ Finset.range m, ∑ _q₂ ∈ Finset.range m, (ε / (4 * (Real.pi / 6) ^ 2)) := by
          gcongr with q₁ hq₁ q₂ hq₂
          exact (hterm_lt q₁ hq₁ q₂ hq₂).le
      _ = ((m : ℝ) * (s : ℝ) * δ) ^ 2 * (ε / (4 * (Real.pi / 6) ^ 2)) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ (Real.pi / 6) ^ 2 * (ε / (4 * (Real.pi / 6) ^ 2)) := by gcongr
      _ = ε / 4 := by field_simp [Real.pi_ne_zero]
  have h3 : |((s : ℝ) * δ) ^ 2 *
        (∑ q₁ ∈ Finset.range m, ∑ q₂ ∈ Finset.range m,
          g (((q₁ : ℝ) + 1) * hm, ((q₂ : ℝ) + 1) * hm)) -
      hm ^ 2 *
        (∑ q₁ ∈ Finset.range m, ∑ q₂ ∈ Finset.range m,
          g (((q₁ : ℝ) + 1) * hm, ((q₂ : ℝ) + 1) * hm))| < ε / 4 := by
    rw [← sub_mul, abs_mul]
    have hsum_bd : |∑ q₁ ∈ Finset.range m, ∑ q₂ ∈ Finset.range m,
          g (((q₁ : ℝ) + 1) * hm, ((q₂ : ℝ) + 1) * hm)| ≤ (m : ℝ) ^ 2 * B := by
      calc |∑ q₁ ∈ Finset.range m, ∑ q₂ ∈ Finset.range m, _|
          ≤ ∑ q₁ ∈ Finset.range m, ∑ q₂ ∈ Finset.range m,
              |g (((q₁ : ℝ) + 1) * hm, ((q₂ : ℝ) + 1) * hm)| :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦
              Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ _q₁ ∈ Finset.range m, ∑ _q₂ ∈ Finset.range m, B := by
            refine Finset.sum_le_sum fun q₁ hq₁ ↦ Finset.sum_le_sum fun q₂ hq₂ ↦ ?_
            exact hg_bd _ (hshift_pt (c₁ k) q₁ hq₁).2.1 _ (hshift_pt (c₂ k) q₂ hq₂).2.1
        _ = (m : ℝ) ^ 2 * B := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    have hcoef_le : |((s : ℝ) * δ) ^ 2 - hm ^ 2| ≤ 2 * (s : ℝ) / (k : ℝ) * hm ^ 2 := by
      have heq : ((s : ℝ) * δ) ^ 2 - hm ^ 2 =
          -(hm ^ 2 * ((1 - (m : ℝ) * (s : ℝ) / (k : ℝ)) * (1 + (m : ℝ) * (s : ℝ) / (k : ℝ)))) := by
        dsimp [hm, δ]; rw [sixMultDelta_def]; field_simp [hmpos.ne', hnpos.ne']; ring
      have hratio_le : (m : ℝ) * (s : ℝ) / (k : ℝ) ≤ 1 := (div_le_one hnpos).mpr hms_k
      have h1m : 1 - (m : ℝ) * (s : ℝ) / (k : ℝ) ≤ (s : ℝ) / (k : ℝ) := by
        rw [show 1 - (m : ℝ) * (s : ℝ) / (k : ℝ) = ((k : ℝ) - (m : ℝ) * (s : ℝ)) / (k : ℝ) by
          field_simp [hnpos.ne']]
        exact div_le_div_of_nonneg_right hkm_diff.le hnpos.le
      rw [heq, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg _), abs_mul,
        abs_of_nonneg (sub_nonneg.mpr hratio_le), abs_of_nonneg (by positivity)]
      calc hm ^ 2 * ((1 - (m : ℝ) * (s : ℝ) / (k : ℝ)) * (1 + (m : ℝ) * (s : ℝ) / (k : ℝ)))
          ≤ hm ^ 2 * (((s : ℝ) / (k : ℝ)) * (1 + 1)) := by gcongr
        _ = 2 * (s : ℝ) / (k : ℝ) * hm ^ 2 := by ring
    have hN4' : 8 * (s : ℝ) * ((Real.pi / 6) ^ 2 * B) / ε < (k : ℝ) :=
      hN₄.trans_le (Nat.cast_le.mpr hkN4)
    rw [div_lt_iff₀ hε] at hN4'
    have hlt_eps : 2 * (s : ℝ) / (k : ℝ) * ((Real.pi / 6) ^ 2 * B) < ε / 4 := by
      have heq : 2 * (s : ℝ) / (k : ℝ) * ((Real.pi / 6) ^ 2 * B) =
          (2 * (s : ℝ) * ((Real.pi / 6) ^ 2 * B)) / (k : ℝ) := by ring
      rw [heq, div_lt_div_iff₀ hnpos (by norm_num)]; linarith
    have hB0 : 0 ≤ B := by
      have := abs_nonneg (g (0, 0))
      exact this.trans (hg_bd 0 ⟨le_rfl, by positivity [Real.pi_pos]⟩
        0 ⟨le_rfl, by positivity [Real.pi_pos]⟩)
    calc |((s : ℝ) * δ) ^ 2 - hm ^ 2| *
          |∑ q₁ ∈ Finset.range m, ∑ q₂ ∈ Finset.range m,
            g (((q₁ : ℝ) + 1) * hm, ((q₂ : ℝ) + 1) * hm)|
        ≤ (2 * (s : ℝ) / (k : ℝ) * hm ^ 2) * ((m : ℝ) ^ 2 * B) :=
          mul_le_mul hcoef_le hsum_bd (abs_nonneg _) (by positivity)
      _ = 2 * (s : ℝ) / (k : ℝ) * ((Real.pi / 6) ^ 2 * B) := by
          dsimp [hm]; field_simp [hmpos.ne']
      _ < ε / 4 := hlt_eps
  have h4 : |hm ^ 2 *
        (∑ q₁ ∈ Finset.range m, ∑ q₂ ∈ Finset.range m,
          g (((q₁ : ℝ) + 1) * hm, ((q₂ : ℝ) + 1) * hm)) -
      ∫ y in (0 : ℝ)..(Real.pi / 6), ∫ x in (0 : ℝ)..(Real.pi / 6), g (x, y)| < ε / 4 := by
    have hsum_swap :
        hm ^ 2 * (∑ q₁ ∈ Finset.range m, ∑ q₂ ∈ Finset.range m,
          g (((q₁ : ℝ) + 1) * hm, ((q₂ : ℝ) + 1) * hm)) =
        ((Real.pi / 6 - 0) / ((k / s : ℕ) : ℝ)) * ((Real.pi / 6 - 0) / ((k / s : ℕ) : ℝ)) *
          ∑ j ∈ Finset.range (k / s), ∑ i ∈ Finset.range (k / s),
            g (0 + ((i : ℝ) + 1) * ((Real.pi / 6 - 0) / ((k / s : ℕ) : ℝ)),
              0 + ((j : ℝ) + 1) * ((Real.pi / 6 - 0) / ((k / s : ℕ) : ℝ))) := by
      dsimp [m, hm]; rw [Finset.sum_comm]; simp only [sub_zero, zero_add, sq]
    rw [hsum_swap]
    simpa only [Function.comp_apply, Real.dist_eq] using hriem_k
  rw [Real.dist_eq]
  have tri1 := abs_sub_le
    (((s : ℝ) * δ) ^ 2 * ∑ i ∈ modGrid k s (c₁ k), ∑ j ∈ modGrid k s (c₂ k),
      g ((i : ℝ) * δ, (j : ℝ) * δ))
    (((s : ℝ) * δ) ^ 2 * ∑ q₁ ∈ Finset.range m, ∑ q₂ ∈ Finset.range m,
      g ((modShift s (c₁ k) q₁ : ℝ) * δ, (modShift s (c₂ k) q₂ : ℝ) * δ))
    (∫ y in (0 : ℝ)..(Real.pi / 6), ∫ x in (0 : ℝ)..(Real.pi / 6), g (x, y))
  have tri2 := abs_sub_le
    (((s : ℝ) * δ) ^ 2 * ∑ q₁ ∈ Finset.range m, ∑ q₂ ∈ Finset.range m,
      g ((modShift s (c₁ k) q₁ : ℝ) * δ, (modShift s (c₂ k) q₂ : ℝ) * δ))
    (((s : ℝ) * δ) ^ 2 * ∑ q₁ ∈ Finset.range m, ∑ q₂ ∈ Finset.range m,
      g (((q₁ : ℝ) + 1) * hm, ((q₂ : ℝ) + 1) * hm))
    (∫ y in (0 : ℝ)..(Real.pi / 6), ∫ x in (0 : ℝ)..(Real.pi / 6), g (x, y))
  have tri3 := abs_sub_le
    (((s : ℝ) * δ) ^ 2 * ∑ q₁ ∈ Finset.range m, ∑ q₂ ∈ Finset.range m,
      g (((q₁ : ℝ) + 1) * hm, ((q₂ : ℝ) + 1) * hm))
    (hm ^ 2 * ∑ q₁ ∈ Finset.range m, ∑ q₂ ∈ Finset.range m,
      g (((q₁ : ℝ) + 1) * hm, ((q₂ : ℝ) + 1) * hm))
    (∫ y in (0 : ℝ)..(Real.pi / 6), ∫ x in (0 : ℝ)..(Real.pi / 6), g (x, y))
  linarith

/-- Modular-subgrid 2D Riemann-sum convergence with `modGridLt k s (c₂ k)` in the second
coordinate for bounded functions converging on `modGrid`. -/
theorem tendsto_riemannSum_modGrid_lt_of_tendsto {s : ℕ} (hs : 1 ≤ s) (c₁ c₂ : ℕ → ℕ)
    {g : ℝ × ℝ → ℝ} {I B : ℝ}
    (hg_bd : ∀ x ∈ Set.Icc 0 (Real.pi / 6), ∀ y ∈ Set.Icc 0 (Real.pi / 6), |g (x, y)| ≤ B)
    (htend : Tendsto (fun k : ℕ ↦ ((s : ℝ) * sixMultDelta k) ^ 2 *
        ∑ i ∈ modGrid k s (c₁ k), ∑ j ∈ modGrid k s (c₂ k),
          g ((i : ℝ) * sixMultDelta k, (j : ℝ) * sixMultDelta k))
      atTop (𝓝 I)) :
    Tendsto (fun k : ℕ ↦ ((s : ℝ) * sixMultDelta k) ^ 2 *
        ∑ i ∈ modGrid k s (c₁ k), ∑ j ∈ modGridLt k s (c₂ k),
          g ((i : ℝ) * sixMultDelta k, (j : ℝ) * sixMultDelta k))
      atTop (𝓝 I) := by
  have hdiff_zero : Tendsto (fun k : ℕ ↦
      ((s : ℝ) * sixMultDelta k) ^ 2 *
        ((∑ i ∈ modGrid k s (c₁ k), ∑ j ∈ modGrid k s (c₂ k),
            g ((i : ℝ) * sixMultDelta k, (j : ℝ) * sixMultDelta k)) -
          (∑ i ∈ modGrid k s (c₁ k), ∑ j ∈ modGridLt k s (c₂ k),
            g ((i : ℝ) * sixMultDelta k, (j : ℝ) * sixMultDelta k)))) atTop (𝓝 0) := by
    have hupper : Tendsto (fun k : ℕ ↦
        ((s : ℝ) * sixMultDelta k) ^ 2 * (((k / s : ℕ) : ℝ) + (s : ℝ)) * |B|) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ ↦
          (s : ℝ) ^ 2 * (Real.pi / 6) ^ 2 * (1 / (s : ℝ) + (s : ℝ) / (k : ℝ)) * |B| / (k : ℝ))
          atTop (𝓝 0) := by
        have hlim : Tendsto (fun k : ℕ ↦
            (s : ℝ) ^ 2 * (Real.pi / 6) ^ 2 * (1 / (s : ℝ) + (s : ℝ) / (k : ℝ)) * |B| *
              (1 / (k : ℝ)))
            atTop (𝓝 ((s : ℝ) ^ 2 * (Real.pi / 6) ^ 2 * (1 / (s : ℝ) + 0) * |B| * 0)) :=
          (((tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
            tendsto_natCast_atTop_atTop)).const_mul _).mul_const _).mul
            (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
        simpa [div_eq_mul_inv] using hlim
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
        (Eventually.of_forall fun k ↦ by positivity) ?_
      filter_upwards [eventually_ge_atTop 1] with k hk
      have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hs0 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hdiv_le : ((k / s : ℕ) : ℝ) * (s : ℝ) ≤ (k : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self k s
      have hdiv' : ((k / s : ℕ) : ℝ) ≤ (k : ℝ) / (s : ℝ) :=
        (le_div_iff₀ (by positivity)).mpr hdiv_le
      rw [sixMultDelta_def]
      calc ((s : ℝ) * (Real.pi / (6 * (k : ℝ)))) ^ 2 * (((k / s : ℕ) : ℝ) + (s : ℝ)) * |B|
          ≤ ((s : ℝ) * (Real.pi / (6 * (k : ℝ)))) ^ 2 * ((k : ℝ) / (s : ℝ) + (s : ℝ)) * |B| := by
            gcongr
        _ = (s : ℝ) ^ 2 * (Real.pi / 6) ^ 2 * (1 / (s : ℝ) + (s : ℝ) / (k : ℝ)) * |B| /
              (k : ℝ) := by
            field_simp [hk0, hs0]
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hupper (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
    filter_upwards [eventually_ge_atTop 1] with k hk
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), ← Finset.sum_sub_distrib]
    have hsplit : ∀ i ∈ modGrid k s (c₁ k),
        (∑ j ∈ modGrid k s (c₂ k), g ((i : ℝ) * sixMultDelta k, (j : ℝ) * sixMultDelta k)) -
          (∑ j ∈ modGridLt k s (c₂ k), g ((i : ℝ) * sixMultDelta k, (j : ℝ) * sixMultDelta k)) =
        ∑ j ∈ modGrid k s (c₂ k) \ modGridLt k s (c₂ k),
          g ((i : ℝ) * sixMultDelta k, (j : ℝ) * sixMultDelta k) := fun i _ ↦ by
      rw [← Finset.sum_sdiff (modGridLt_subset_modGrid k s (c₂ k))]; ring
    rw [Finset.sum_congr rfl hsplit]
    have hmem1 : ∀ i ∈ modGrid k s (c₁ k), (i : ℝ) * sixMultDelta k ∈ Icc 0 (Real.pi / 6) := by
      intro i hi
      simp only [modGrid_def, Finset.mem_filter, Finset.mem_Icc] at hi
      refine ⟨mul_nonneg (Nat.cast_nonneg _) (sixMultDelta_pos hk).le, ?_⟩
      have : (i : ℝ) ≤ k := by exact_mod_cast hi.1.2
      calc (i : ℝ) * sixMultDelta k ≤ (k : ℝ) * sixMultDelta k :=
            mul_le_mul_of_nonneg_right this (sixMultDelta_pos hk).le
        _ = Real.pi / 6 := k_mul_sixMultDelta hk
    have hmem2 : ∀ j ∈ modGrid k s (c₂ k) \ modGridLt k s (c₂ k),
        (j : ℝ) * sixMultDelta k ∈ Icc 0 (Real.pi / 6) := by
      intro j hj
      have hj' := (Finset.mem_sdiff.mp hj).1
      simp only [modGrid_def, Finset.mem_filter, Finset.mem_Icc] at hj'
      refine ⟨mul_nonneg (Nat.cast_nonneg _) (sixMultDelta_pos hk).le, ?_⟩
      have : (j : ℝ) ≤ k := by exact_mod_cast hj'.1.2
      calc (j : ℝ) * sixMultDelta k ≤ (k : ℝ) * sixMultDelta k :=
            mul_le_mul_of_nonneg_right this (sixMultDelta_pos hk).le
        _ = Real.pi / 6 := k_mul_sixMultDelta hk
    have hcard1 : ((modGrid k s (c₁ k)).card : ℝ) ≤ (k / s : ℕ) + (s : ℝ) := by
      have hcard : (modGrid k s (c₁ k)).card ≤ k / s + s := modGrid_card_le hs (c₁ k)
      exact_mod_cast hcard
    have hcard2 : ((modGrid k s (c₂ k) \ modGridLt k s (c₂ k)).card : ℝ) ≤ 1 := by
      exact_mod_cast (Finset.card_le_card (modGrid_sdiff_modGridLt_subset k s (c₂ k))).trans_eq
        (Finset.card_singleton k)
    have hsum_bd : |∑ i ∈ modGrid k s (c₁ k),
          ∑ j ∈ modGrid k s (c₂ k) \ modGridLt k s (c₂ k),
            g ((i : ℝ) * sixMultDelta k, (j : ℝ) * sixMultDelta k)| ≤
        ((k / s : ℕ) + (s : ℝ)) * |B| := by
      calc |∑ i ∈ modGrid k s (c₁ k), ∑ j ∈ modGrid k s (c₂ k) \ modGridLt k s (c₂ k), _|
          ≤ ∑ i ∈ modGrid k s (c₁ k), ∑ j ∈ modGrid k s (c₂ k) \ modGridLt k s (c₂ k),
              |g ((i : ℝ) * sixMultDelta k, (j : ℝ) * sixMultDelta k)| :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦
              Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ _i ∈ modGrid k s (c₁ k), ∑ _j ∈ modGrid k s (c₂ k) \ modGridLt k s (c₂ k), |B| :=
            Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦
              (hg_bd _ (hmem1 i hi) _ (hmem2 j hj)).trans (le_abs_self B)
        _ = ((modGrid k s (c₁ k)).card : ℝ) *
              ((modGrid k s (c₂ k) \ modGridLt k s (c₂ k)).card : ℝ) * |B| := by
            simp only [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ((k / s : ℕ) + (s : ℝ)) * 1 * |B| := by gcongr
        _ = ((k / s : ℕ) + (s : ℝ)) * |B| := by ring
    calc ((s : ℝ) * sixMultDelta k) ^ 2 * |∑ i ∈ modGrid k s (c₁ k), _|
        ≤ ((s : ℝ) * sixMultDelta k) ^ 2 * (((k / s : ℕ) + (s : ℝ)) * |B|) := by gcongr
      _ = ((s : ℝ) * sixMultDelta k) ^ 2 * (((k / s : ℕ) : ℝ) + (s : ℝ)) * |B| := by ring
  have hlim := htend.sub hdiff_zero
  rw [sub_zero] at hlim
  exact hlim.congr fun k ↦ by ring

/-! ### 4. Cutoff Convergence for `sixMultH1` on Modular Subgrids -/

private noncomputable def cutoffH1 (ε : ℝ) (p : ℝ × ℝ) : ℝ :=
  min 1 ((p.1 + p.2) / ε) * sixMultH1 p.1 p.2

private lemma continuousOn_cutoffH1 {ε : ℝ} (hε : 0 < ε) :
    ContinuousOn (cutoffH1 ε) (Set.Icc 0 (Real.pi / 6) ×ˢ Set.Icc 0 (Real.pi / 6)) := by
  intro p hp
  rcases hp with ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
  by_cases hp0 : p = (0, 0)
  · subst hp0
    rw [ContinuousWithinAt, show cutoffH1 ε (0, 0) = 0 by simp [cutoffH1, sixMultH1_def]]
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro δ hδ
    refine ⟨min (δ * ε / 26) (Real.pi / 6), by positivity [Real.pi_pos], fun {q} hq hdist ↦ ?_⟩
    rcases hq with ⟨⟨qx0, qx1⟩, ⟨qy0, qy1⟩⟩
    rw [Real.dist_eq, sub_zero]
    have hq_dist : max |q.1| |q.2| < δ * ε / 26 := by
      have h1 : dist q (0, 0) < δ * ε / 26 := hdist.trans_le (min_le_left _ _)
      simpa [Prod.dist_eq, Real.dist_eq] using h1
    have hq1_lt : q.1 < δ * ε / 26 := by
      have := (max_lt_iff.mp hq_dist).1; rwa [abs_of_nonneg qx0] at this
    have hq2_lt : q.2 < δ * ε / 26 := by
      have := (max_lt_iff.mp hq_dist).2; rwa [abs_of_nonneg qy0] at this
    have hmin_nn : 0 ≤ min (1 : ℝ) ((q.1 + q.2) / ε) :=
      le_min zero_le_one (div_nonneg (add_nonneg qx0 qy0) hε.le)
    have hH1_nn : 0 ≤ sixMultH1 q.1 q.2 := sixMultH1_nonneg qx0 qx1 qy0 qy1
    have hH1_le : sixMultH1 q.1 q.2 ≤ 13 := sixMultH1_le qx0 qx1 qy0 qy1
    rw [cutoffH1, abs_mul, abs_of_nonneg hmin_nn, abs_of_nonneg hH1_nn]
    calc min 1 ((q.1 + q.2) / ε) * sixMultH1 q.1 q.2
        ≤ ((q.1 + q.2) / ε) * 13 :=
          mul_le_mul (min_le_right _ _) hH1_le hH1_nn (div_nonneg (add_nonneg qx0 qy0) hε.le)
      _ < ((δ * ε / 26 + δ * ε / 26) / ε) * 13 := by gcongr
      _ = δ := by field_simp [hε.ne']; ring
  · have hxy_pos : 0 < p.1 + p.2 := by
      by_contra hle
      exact hp0 (Prod.ext (by linarith) (by linarith))
    have hsin_ne : Real.sin (p.1 + p.2) ^ 4 ≠ 0 :=
      pow_ne_zero 4 (Real.sin_pos_of_pos_of_lt_pi hxy_pos (by linarith [Real.pi_pos])).ne'
    have hc1 : ContinuousAt (fun q : ℝ × ℝ ↦ min (1 : ℝ) ((q.1 + q.2) / ε)) p := by
      fun_prop
    have hc2 : ContinuousAt (fun q : ℝ × ℝ ↦ sixMultH1 q.1 q.2) p := by
      simp_rw [sixMultH1_def]; fun_prop (disch := exact hsin_ne)
    exact (hc1.mul hc2).continuousWithinAt

private lemma abs_sixMultH1_sub_cutoffH1_le {ε : ℝ} (hε : 0 < ε)
    {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ Real.pi / 6) (hy0 : 0 ≤ y) (hy1 : y ≤ Real.pi / 6) :
    |sixMultH1 x y - cutoffH1 ε (x, y)| ≤ if x + y < ε then 13 else 0 := by
  have hH0 := sixMultH1_nonneg hx0 hx1 hy0 hy1
  have hH1 := sixMultH1_le hx0 hx1 hy0 hy1
  split_ifs with hlt
  · have hmin0 : 0 ≤ min (1 : ℝ) ((x + y) / ε) :=
      le_min zero_le_one (div_nonneg (add_nonneg hx0 hy0) hε.le)
    have hmin1 : min (1 : ℝ) ((x + y) / ε) ≤ 1 := min_le_left _ _
    rw [show sixMultH1 x y - cutoffH1 ε (x, y) = (1 - min 1 ((x + y) / ε)) * sixMultH1 x y by
        dsimp [cutoffH1]; ring,
      abs_mul, abs_of_nonneg (sub_nonneg.mpr hmin1), abs_of_nonneg hH0]
    exact (mul_le_mul (by linarith) hH1 hH0 zero_le_one).trans_eq (one_mul 13)
  · rw [cutoffH1, min_eq_left ((one_le_div hε).mpr (le_of_not_gt hlt)), one_mul, sub_self,
      abs_zero]

private lemma integrableOn_sixMultH1 :
    IntegrableOn (fun p : ℝ × ℝ ↦ sixMultH1 p.1 p.2)
      (Set.Icc 0 (Real.pi / 6) ×ˢ Set.Icc 0 (Real.pi / 6)) := by
  have hmeas : Measurable (fun p : ℝ × ℝ ↦ sixMultH1 p.1 p.2) := by
    simp_rw [sixMultH1_def]; fun_prop
  refine IntegrableOn.of_bound ?_ hmeas.aestronglyMeasurable 13 ?_
  · rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod]
    exact ENNReal.mul_lt_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
  · rw [MeasureTheory.ae_restrict_iff' (measurableSet_Icc.prod measurableSet_Icc)]
    filter_upwards with p ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (sixMultH1_nonneg hx0 hx1 hy0 hy1)]
    exact sixMultH1_le hx0 hx1 hy0 hy1

private lemma intervalIntegrable_sixMultH1_slice {y : ℝ} (hy : y ∈ Set.Icc 0 (Real.pi / 6)) :
    IntervalIntegrable (fun x ↦ sixMultH1 x y) MeasureTheory.volume 0 (Real.pi / 6) := by
  refine IntegrableOn.intervalIntegrable ?_
  rw [Set.uIcc_of_le (by positivity [Real.pi_pos])]
  refine IntegrableOn.of_bound (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top) ?_ 13 ?_
  · have hm : Measurable (fun x : ℝ ↦ sixMultH1 x y) := by simp_rw [sixMultH1_def]; fun_prop
    exact hm.aestronglyMeasurable
  · rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
    filter_upwards with x ⟨hx0, hx1⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (sixMultH1_nonneg hx0 hx1 hy.1 hy.2)]
    exact sixMultH1_le hx0 hx1 hy.1 hy.2

private lemma intervalIntegrable_cutoffH1_slice {ε : ℝ} (hε : 0 < ε) {y : ℝ}
    (hy : y ∈ Set.Icc 0 (Real.pi / 6)) :
    IntervalIntegrable (fun x ↦ cutoffH1 ε (x, y)) MeasureTheory.volume 0 (Real.pi / 6) := by
  refine ContinuousOn.intervalIntegrable_of_Icc (by positivity [Real.pi_pos]) ?_
  exact (continuousOn_cutoffH1 hε).comp (continuousOn_id.prodMk continuousOn_const)
    fun x hx ↦ Set.mk_mem_prod hx hy

private lemma intervalIntegrable_sixMultH1_outer :
    IntervalIntegrable (fun y ↦ ∫ x in (0 : ℝ)..(Real.pi / 6), sixMultH1 x y)
      MeasureTheory.volume 0 (Real.pi / 6) := by
  have hprod : Integrable (fun p : ℝ × ℝ ↦ sixMultH1 p.1 p.2)
      ((volume.restrict (Set.Icc 0 (Real.pi / 6))).prod
        (volume.restrict (Set.Icc 0 (Real.pi / 6)))) := by
    rw [MeasureTheory.Measure.prod_restrict]
    exact integrableOn_sixMultH1
  have hint := hprod.integral_prod_right
  have hfun_eq : (fun y ↦ ∫ x in (0 : ℝ)..(Real.pi / 6), sixMultH1 x y) =
      fun y ↦ ∫ x in Set.Icc 0 (Real.pi / 6), sixMultH1 x y := funext fun y ↦ by
    rw [intervalIntegral.integral_of_le (by positivity [Real.pi_pos]),
      MeasureTheory.integral_Icc_eq_integral_Ioc]
  refine IntegrableOn.intervalIntegrable ?_
  rw [Set.uIcc_of_le (by positivity [Real.pi_pos]), hfun_eq]
  exact hint

private lemma intervalIntegrable_cutoffH1_outer {ε : ℝ} (hε : 0 < ε) :
    IntervalIntegrable (fun y ↦ ∫ x in (0 : ℝ)..(Real.pi / 6), cutoffH1 ε (x, y))
      MeasureTheory.volume 0 (Real.pi / 6) := by
  have hint_on : IntegrableOn (fun p : ℝ × ℝ ↦ cutoffH1 ε p)
      (Set.Icc 0 (Real.pi / 6) ×ˢ Set.Icc 0 (Real.pi / 6)) :=
    (continuousOn_cutoffH1 hε).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hprod : Integrable (fun p : ℝ × ℝ ↦ cutoffH1 ε p)
      ((volume.restrict (Set.Icc 0 (Real.pi / 6))).prod
        (volume.restrict (Set.Icc 0 (Real.pi / 6)))) := by
    rw [MeasureTheory.Measure.prod_restrict]
    exact hint_on
  have hint := hprod.integral_prod_right
  have hfun_eq : (fun y ↦ ∫ x in (0 : ℝ)..(Real.pi / 6), cutoffH1 ε (x, y)) =
      fun y ↦ ∫ x in Set.Icc 0 (Real.pi / 6), cutoffH1 ε (x, y) := funext fun y ↦ by
    rw [intervalIntegral.integral_of_le (by positivity [Real.pi_pos]),
      MeasureTheory.integral_Icc_eq_integral_Ioc]
  refine IntegrableOn.intervalIntegrable ?_
  rw [Set.uIcc_of_le (by positivity [Real.pi_pos]), hfun_eq]
  exact hint

private lemma abs_integral_sixMultH1_sub_cutoffH1_le {ε : ℝ} (hε : 0 < ε) :
    |(∫ y in (0 : ℝ)..(Real.pi / 6), ∫ x in (0 : ℝ)..(Real.pi / 6), sixMultH1 x y) -
      (∫ y in (0 : ℝ)..(Real.pi / 6), ∫ x in (0 : ℝ)..(Real.pi / 6), cutoffH1 ε (x, y))| ≤
      (Real.pi / 6) * 13 * ε := by
  rw [← intervalIntegral.integral_sub intervalIntegrable_sixMultH1_outer
    (intervalIntegrable_cutoffH1_outer hε)]
  have hslice : ∀ y ∈ Set.Icc 0 (Real.pi / 6),
      |(∫ x in (0 : ℝ)..(Real.pi / 6), sixMultH1 x y) -
        (∫ x in (0 : ℝ)..(Real.pi / 6), cutoffH1 ε (x, y))| ≤ 13 * ε := by
    intro y hy
    have hsub := (intervalIntegrable_sixMultH1_slice hy).sub
      (intervalIntegrable_cutoffH1_slice hε hy)
    rw [← intervalIntegral.integral_sub (intervalIntegrable_sixMultH1_slice hy)
      (intervalIntegrable_cutoffH1_slice hε hy)]
    set m : ℝ := min ε (Real.pi / 6)
    have hm0 : 0 ≤ m := le_min hε.le (by positivity [Real.pi_pos])
    have hm_pi : m ≤ Real.pi / 6 := min_le_right _ _
    have hm_eps : m ≤ ε := min_le_left _ _
    have hm_uIcc : m ∈ Set.uIcc 0 (Real.pi / 6) :=
      Set.mem_uIcc.mpr (Or.inl ⟨hm0, hm_pi⟩)
    have h1 : IntervalIntegrable (fun x ↦ sixMultH1 x y - cutoffH1 ε (x, y)) volume 0 m :=
      hsub.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc hm_uIcc)
    have h2 : IntervalIntegrable (fun x ↦ sixMultH1 x y - cutoffH1 ε (x, y))
        volume m (Real.pi / 6) :=
      hsub.mono_set (Set.uIcc_subset_uIcc hm_uIcc Set.right_mem_uIcc)
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
    have htail : ∫ x in m..(Real.pi / 6), (sixMultH1 x y - cutoffH1 ε (x, y)) = 0 := by
      rcases le_or_gt (Real.pi / 6) ε with hle | hlt
      · rw [show m = Real.pi / 6 from min_eq_right hle, intervalIntegral.integral_same]
      · have hme : m = ε := min_eq_left hlt.le
        rw [hme, intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) (fun x hx ↦ ?_),
          intervalIntegral.integral_zero]
        rw [Set.uIcc_of_le hlt.le] at hx
        have h1le : 1 ≤ (x + y) / ε := (one_le_div hε).mpr (by linarith [hx.1, hy.1])
        simp [cutoffH1, min_eq_left h1le]
    rw [htail, add_zero]
    have hbd : ∀ x ∈ Set.uIoc 0 m, ‖sixMultH1 x y - cutoffH1 ε (x, y)‖ ≤ 13 := by
      intro x hx
      rw [Set.uIoc_of_le hm0] at hx
      rw [Real.norm_eq_abs]
      refine (abs_sixMultH1_sub_cutoffH1_le hε hx.1.le (hx.2.trans hm_pi) hy.1 hy.2).trans ?_
      split_ifs <;> norm_num
    calc |∫ x in (0 : ℝ)..m, (sixMultH1 x y - cutoffH1 ε (x, y))|
        ≤ 13 * |m - 0| := intervalIntegral.norm_integral_le_of_norm_le_const hbd
      _ = 13 * m := by rw [sub_zero, abs_of_nonneg hm0]
      _ ≤ 13 * ε := by gcongr
  calc |∫ y in (0 : ℝ)..(Real.pi / 6),
          ((∫ x in (0 : ℝ)..(Real.pi / 6), sixMultH1 x y) -
            (∫ x in (0 : ℝ)..(Real.pi / 6), cutoffH1 ε (x, y)))|
      ≤ (13 * ε) * |(Real.pi / 6) - 0| := by
        rw [← Real.norm_eq_abs]
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦ ?_
        rw [Set.uIoc_of_le (by positivity [Real.pi_pos])] at hy
        rw [Real.norm_eq_abs]
        exact hslice y ⟨hy.1.le, hy.2⟩
    _ = (Real.pi / 6) * 13 * ε := by
        rw [sub_zero, abs_of_pos (by positivity [Real.pi_pos])]; ring

/-- Modular-subgrid 2D Riemann-sum convergence for `sixMultH1` on `[0, π/6]^2`. -/
theorem tendsto_riemannSum_sixMultH1_modGrid {s : ℕ} (hs : 1 ≤ s) (c₁ c₂ : ℕ → ℕ) :
    Tendsto (fun k : ℕ ↦ ((s : ℝ) * sixMultDelta k) ^ 2 *
        ∑ i ∈ modGrid k s (c₁ k), ∑ j ∈ modGrid k s (c₂ k),
          sixMultH1 ((i : ℝ) * sixMultDelta k) ((j : ℝ) * sixMultDelta k))
      atTop (𝓝 (∫ y in (0 : ℝ)..(Real.pi / 6), ∫ x in (0 : ℝ)..(Real.pi / 6), sixMultH1 x y)) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  set C₀ : ℝ := Real.pi / 6 * 13 + 1
  set ε : ℝ := min (η / (3 * C₀)) (Real.sqrt (η / (3 * 52)))
  have hε : 0 < ε := by positivity
  have hcut_int : |(∫ y in (0 : ℝ)..(Real.pi / 6), ∫ x in (0 : ℝ)..(Real.pi / 6), sixMultH1 x y) -
      (∫ y in (0 : ℝ)..(Real.pi / 6), ∫ x in (0 : ℝ)..(Real.pi / 6), cutoffH1 ε (x, y))| <
      η / 3 := by
    refine (abs_integral_sixMultH1_sub_cutoffH1_le hε).trans_lt ?_
    have hε1 : ε ≤ η / (3 * C₀) := min_le_left _ _
    have hle : (Real.pi / 6) * 13 * ε ≤ (Real.pi / 6) * 13 * (η / (3 * C₀)) := by gcongr
    have hlt : (Real.pi / 6) * 13 * (η / (3 * C₀)) < η / 3 := by
      have hC0 : 0 < C₀ := by positivity [Real.pi_pos]
      rw [show (Real.pi / 6) * 13 * (η / (3 * C₀)) =
          ((Real.pi / 6 * 13) / C₀) * (η / 3) by ring]
      have hfrac : Real.pi / 6 * 13 / C₀ < 1 := by
        rw [div_lt_one hC0]; dsimp [C₀]; linarith
      nlinarith
    exact hle.trans_lt hlt
  have hε_sq : 52 * ε ^ 2 ≤ η / 3 := by
    have hε2 : ε ≤ Real.sqrt (η / (3 * 52)) := min_le_right _ _
    have hsq := pow_le_pow_left₀ hε.le hε2 2
    rw [Real.sq_sqrt (by positivity)] at hsq
    linarith
  have hriem := Metric.tendsto_atTop.mp
    (tendsto_riemannSum_modGrid_continuous hs c₁ c₂ (continuousOn_cutoffH1 hε))
    (η / 3) (by positivity)
  obtain ⟨N₁, hN₁⟩ := hriem
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt ((s : ℝ) ^ 2 * (Real.pi / 6) / ε)
  refine ⟨max N₁ (max N₂ 1), fun k hk ↦ ?_⟩
  have hkN1 : N₁ ≤ k := le_trans (le_max_left _ _) hk
  have hkN2 : N₂ ≤ k := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hk)
  have hk1 : 1 ≤ k := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hk)
  set δ : ℝ := sixMultDelta k
  have hδ_pos : 0 < δ := sixMultDelta_pos hk1
  have hs2δ : (s : ℝ) ^ 2 * δ ≤ ε := by
    have hN2' : (s : ℝ) ^ 2 * (Real.pi / 6) / ε < (k : ℝ) :=
      hN₂.trans_le (Nat.cast_le.mpr hkN2)
    rw [div_lt_iff₀ hε] at hN2'
    have hk_pos : (0 : ℝ) < k := by positivity
    rw [show δ = (Real.pi / 6) / (k : ℝ) by dsimp [δ]; rw [sixMultDelta_def]; ring,
      show (s : ℝ) ^ 2 * ((Real.pi / 6) / (k : ℝ)) = ((s : ℝ) ^ 2 * (Real.pi / 6)) / (k : ℝ) by
        ring,
      div_le_iff₀ hk_pos]
    linarith
  have hdisc : |((s : ℝ) * δ) ^ 2 *
        (∑ i ∈ modGrid k s (c₁ k), ∑ j ∈ modGrid k s (c₂ k),
          sixMultH1 ((i : ℝ) * δ) ((j : ℝ) * δ)) -
      ((s : ℝ) * δ) ^ 2 *
        (∑ i ∈ modGrid k s (c₁ k), ∑ j ∈ modGrid k s (c₂ k),
          cutoffH1 ε ((i : ℝ) * δ, (j : ℝ) * δ))| ≤ η / 3 := by
    set K : ℕ := Nat.floor (ε / δ)
    have hK_le : (K : ℝ) ≤ ε / δ := Nat.floor_le (div_nonneg hε.le hδ_pos.le)
    have hterm_le : ∀ i ∈ modGrid k s (c₁ k), ∀ j ∈ modGrid k s (c₂ k),
        |sixMultH1 ((i : ℝ) * δ) ((j : ℝ) * δ) - cutoffH1 ε ((i : ℝ) * δ, (j : ℝ) * δ)| ≤
          (if i ∈ modGrid K s (c₁ k) then (1 : ℝ) else 0) *
            (if j ∈ modGrid K s (c₂ k) then (1 : ℝ) else 0) * 13 := by
      intro i hi j hj
      simp only [modGrid_def, Finset.mem_filter, Finset.mem_Icc] at hi hj
      have hi0 : 0 ≤ (i : ℝ) * δ := mul_nonneg (Nat.cast_nonneg _) hδ_pos.le
      have hj0 : 0 ≤ (j : ℝ) * δ := mul_nonneg (Nat.cast_nonneg _) hδ_pos.le
      have hi1 : (i : ℝ) * δ ≤ Real.pi / 6 := k_mul_sixMultDelta hk1 ▸
        mul_le_mul_of_nonneg_right (by exact_mod_cast hi.1.2) hδ_pos.le
      have hj1 : (j : ℝ) * δ ≤ Real.pi / 6 := k_mul_sixMultDelta hk1 ▸
        mul_le_mul_of_nonneg_right (by exact_mod_cast hj.1.2) hδ_pos.le
      refine (abs_sixMultH1_sub_cutoffH1_le hε hi0 hi1 hj0 hj1).trans ?_
      by_cases hlt : (i : ℝ) * δ + (j : ℝ) * δ < ε
      · simp only [hlt, ↓reduceIte]
        have hiK : i ≤ K := by
          have h1 : (i : ℝ) < ε / δ := (lt_div_iff₀ hδ_pos).mpr (by linarith)
          have h2 : (i : ℝ) < (K : ℝ) + 1 := h1.trans (Nat.lt_floor_add_one _)
          exact Nat.lt_succ_iff.mp (by exact_mod_cast h2)
        have hjK : j ≤ K := by
          have h1 : (j : ℝ) < ε / δ := (lt_div_iff₀ hδ_pos).mpr (by linarith)
          have h2 : (j : ℝ) < (K : ℝ) + 1 := h1.trans (Nat.lt_floor_add_one _)
          exact Nat.lt_succ_iff.mp (by exact_mod_cast h2)
        have hiM : i ∈ modGrid K s (c₁ k) := by
          simp only [modGrid_def, Finset.mem_filter, Finset.mem_Icc]; exact ⟨⟨hi.1.1, hiK⟩, hi.2⟩
        have hjM : j ∈ modGrid K s (c₂ k) := by
          simp only [modGrid_def, Finset.mem_filter, Finset.mem_Icc]; exact ⟨⟨hj.1.1, hjK⟩, hj.2⟩
        simp only [hiM, hjM, ↓reduceIte, one_mul, le_refl]
      · simp only [hlt, ↓reduceIte]
        split_ifs <;> norm_num
    have hsum_prod :
        ∑ i ∈ modGrid k s (c₁ k), ∑ j ∈ modGrid k s (c₂ k),
          (if i ∈ modGrid K s (c₁ k) then (1 : ℝ) else 0) *
            (if j ∈ modGrid K s (c₂ k) then (1 : ℝ) else 0) * 13 =
        (∑ i ∈ modGrid k s (c₁ k), (if i ∈ modGrid K s (c₁ k) then (1 : ℝ) else 0)) *
          (∑ j ∈ modGrid k s (c₂ k), (if j ∈ modGrid K s (c₂ k) then (1 : ℝ) else 0)) * 13 := by
      calc ∑ i ∈ modGrid k s (c₁ k), ∑ j ∈ modGrid k s (c₂ k),
              (if i ∈ modGrid K s (c₁ k) then (1 : ℝ) else 0) *
                (if j ∈ modGrid K s (c₂ k) then (1 : ℝ) else 0) * 13
          = (∑ i ∈ modGrid k s (c₁ k), ∑ j ∈ modGrid k s (c₂ k),
              (if i ∈ modGrid K s (c₁ k) then (1 : ℝ) else 0) *
                (if j ∈ modGrid K s (c₂ k) then (1 : ℝ) else 0)) * 13 := by
            simp_rw [← Finset.sum_mul]
        _ = (∑ i ∈ modGrid k s (c₁ k), (if i ∈ modGrid K s (c₁ k) then (1 : ℝ) else 0)) *
              (∑ j ∈ modGrid k s (c₂ k), (if j ∈ modGrid K s (c₂ k) then (1 : ℝ) else 0)) * 13 := by
            rw [Finset.sum_mul_sum]
    have hcard_bd : ∀ c : ℕ,
        ((s : ℝ) * δ) *
          (∑ i ∈ modGrid k s c, (if i ∈ modGrid K s c then (1 : ℝ) else 0)) ≤ 2 * ε := by
      intro c
      have hdiv_le : ((K / s : ℕ) : ℝ) * (s : ℝ) ≤ (K : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self K s
      have hsum_le : (∑ i ∈ modGrid k s c, (if i ∈ modGrid K s c then (1 : ℝ) else 0)) ≤
          (K / s : ℕ) + (s : ℝ) := by
        calc ∑ i ∈ modGrid k s c, (if i ∈ modGrid K s c then (1 : ℝ) else 0)
            = (((modGrid k s c).filter (· ∈ modGrid K s c)).card : ℝ) := by
              rw [Finset.sum_boole]
          _ ≤ ((modGrid K s c).card : ℝ) :=
              Nat.cast_le.mpr (Finset.card_le_card fun x hx ↦ (Finset.mem_filter.mp hx).2)
          _ ≤ (K / s : ℕ) + (s : ℝ) := by
              have hcard : (modGrid K s c).card ≤ K / s + s := modGrid_card_le hs c
              exact_mod_cast hcard
      calc ((s : ℝ) * δ) * (∑ i ∈ modGrid k s c, (if i ∈ modGrid K s c then (1 : ℝ) else 0))
          ≤ ((s : ℝ) * δ) * ((K / s : ℕ) + (s : ℝ)) :=
            mul_le_mul_of_nonneg_left hsum_le (mul_nonneg (Nat.cast_nonneg _) hδ_pos.le)
        _ = ((K / s : ℕ) : ℝ) * (s : ℝ) * δ + (s : ℝ) ^ 2 * δ := by ring
        _ ≤ (K : ℝ) * δ + (s : ℝ) ^ 2 * δ := by gcongr
        _ ≤ (ε / δ) * δ + ε := by gcongr
        _ = 2 * ε := by rw [div_mul_cancel₀ _ hδ_pos.ne']; ring
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (sq_nonneg _)]
    calc ((s : ℝ) * δ) ^ 2 *
          |∑ i ∈ modGrid k s (c₁ k),
            ((∑ j ∈ modGrid k s (c₂ k), sixMultH1 ((i : ℝ) * δ) ((j : ℝ) * δ)) -
              ∑ j ∈ modGrid k s (c₂ k), cutoffH1 ε ((i : ℝ) * δ, (j : ℝ) * δ))|
        ≤ ((s : ℝ) * δ) ^ 2 *
            ∑ i ∈ modGrid k s (c₁ k), ∑ j ∈ modGrid k s (c₂ k),
              |sixMultH1 ((i : ℝ) * δ) ((j : ℝ) * δ) -
                cutoffH1 ε ((i : ℝ) * δ, (j : ℝ) * δ)| := by
          gcongr
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦ ?_)
          rw [← Finset.sum_sub_distrib]
          exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ((s : ℝ) * δ) ^ 2 *
            ∑ i ∈ modGrid k s (c₁ k), ∑ j ∈ modGrid k s (c₂ k),
              (if i ∈ modGrid K s (c₁ k) then (1 : ℝ) else 0) *
                (if j ∈ modGrid K s (c₂ k) then (1 : ℝ) else 0) * 13 := by
          gcongr with i hi j hj; exact hterm_le i hi j hj
      _ = (((s : ℝ) * δ) *
              (∑ i ∈ modGrid k s (c₁ k), (if i ∈ modGrid K s (c₁ k) then (1 : ℝ) else 0))) *
            (((s : ℝ) * δ) *
              (∑ j ∈ modGrid k s (c₂ k),
                (if j ∈ modGrid K s (c₂ k) then (1 : ℝ) else 0))) * 13 := by
          rw [hsum_prod]; ring
      _ ≤ (2 * ε) * (2 * ε) * 13 := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul (hcard_bd (c₁ k)) (hcard_bd (c₂ k))
            (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hδ_pos.le)
              (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num))
            (by positivity)) (by norm_num)
      _ = 52 * ε ^ 2 := by ring
      _ ≤ η / 3 := hε_sq
  have hriem_k := hN₁ k hkN1
  rw [Real.dist_eq] at hriem_k ⊢
  have tri1 := abs_sub_le
    (((s : ℝ) * δ) ^ 2 * ∑ i ∈ modGrid k s (c₁ k), ∑ j ∈ modGrid k s (c₂ k),
      sixMultH1 ((i : ℝ) * δ) ((j : ℝ) * δ))
    (((s : ℝ) * δ) ^ 2 * ∑ i ∈ modGrid k s (c₁ k), ∑ j ∈ modGrid k s (c₂ k),
      cutoffH1 ε ((i : ℝ) * δ, (j : ℝ) * δ))
    (∫ y in (0 : ℝ)..(Real.pi / 6), ∫ x in (0 : ℝ)..(Real.pi / 6), sixMultH1 x y)
  have tri2 := abs_sub_le
    (((s : ℝ) * δ) ^ 2 * ∑ i ∈ modGrid k s (c₁ k), ∑ j ∈ modGrid k s (c₂ k),
      cutoffH1 ε ((i : ℝ) * δ, (j : ℝ) * δ))
    (∫ y in (0 : ℝ)..(Real.pi / 6), ∫ x in (0 : ℝ)..(Real.pi / 6), cutoffH1 ε (x, y))
    (∫ y in (0 : ℝ)..(Real.pi / 6), ∫ x in (0 : ℝ)..(Real.pi / 6), sixMultH1 x y)
  rw [abs_sub_comm] at hcut_int
  calc |((s : ℝ) * δ) ^ 2 *
          ∑ i ∈ modGrid k s (c₁ k), ∑ j ∈ modGrid k s (c₂ k),
            sixMultH1 ((i : ℝ) * δ) ((j : ℝ) * δ) -
        ∫ y in (0 : ℝ)..(Real.pi / 6), ∫ x in (0 : ℝ)..(Real.pi / 6), sixMultH1 x y|
      ≤ η / 3 +
          (|((s : ℝ) * δ) ^ 2 *
              ∑ i ∈ modGrid k s (c₁ k), ∑ j ∈ modGrid k s (c₂ k),
                cutoffH1 ε ((i : ℝ) * δ, (j : ℝ) * δ) -
            ∫ y in (0 : ℝ)..(Real.pi / 6), ∫ x in (0 : ℝ)..(Real.pi / 6), cutoffH1 ε (x, y)| +
          |(∫ y in (0 : ℝ)..(Real.pi / 6), ∫ x in (0 : ℝ)..(Real.pi / 6), cutoffH1 ε (x, y)) -
            ∫ y in (0 : ℝ)..(Real.pi / 6), ∫ x in (0 : ℝ)..(Real.pi / 6), sixMultH1 x y|) :=
        tri1.trans (add_le_add hdisc tri2)
    _ < η / 3 + (η / 3 + η / 3) :=
        add_lt_add_of_le_of_lt le_rfl (add_lt_add hriem_k hcut_int)
    _ = η := by ring

/-- Modular-subgrid 2D Riemann-sum convergence for `sixMultH1` with `modGridLt k s (c₂ k)`. -/
theorem tendsto_riemannSum_sixMultH1_modGridLt {s : ℕ} (hs : 1 ≤ s) (c₁ c₂ : ℕ → ℕ) :
    Tendsto (fun k : ℕ ↦ ((s : ℝ) * sixMultDelta k) ^ 2 *
        ∑ i ∈ modGrid k s (c₁ k), ∑ j ∈ modGridLt k s (c₂ k),
          sixMultH1 ((i : ℝ) * sixMultDelta k) ((j : ℝ) * sixMultDelta k))
      atTop (𝓝 (∫ y in (0 : ℝ)..(Real.pi / 6), ∫ x in (0 : ℝ)..(Real.pi / 6), sixMultH1 x y)) :=
  tendsto_riemannSum_modGrid_lt_of_tendsto (g := fun p : ℝ × ℝ ↦ sixMultH1 p.1 p.2) hs c₁ c₂
    (fun _ hx _ hy ↦ by
      rw [abs_of_nonneg (sixMultH1_nonneg hx.1 hx.2 hy.1 hy.2)]
      exact sixMultH1_le hx.1 hx.2 hy.1 hy.2)
    (tendsto_riemannSum_sixMultH1_modGrid hs c₁ c₂)

end Papers.arxiv_2603_07088
