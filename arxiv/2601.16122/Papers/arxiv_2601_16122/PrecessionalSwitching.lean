module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jörg Schröder, Maximilian Vorwerk,
   "Canonical structure of the LLG equation for exponential updates in micromagnetism",
   arXiv:2601.16122v1, https://arxiv.org/abs/2601.16122. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2601_16122.CanonicalLLG

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Precessional Switching and Continuous Lyapunov Alignment

Continuous Lyapunov field-alignment monotonicity and exact analytical precessional-switching
dynamics for the canonical skew-symmetric LLG equation (`arXiv:2601.16122v1`, §§2, 5.1), proved in
Lean 4 under standard axioms.

## Main declarations

* Shared planar, trigonometric, and asymptotic helpers: `tendsto_planar_two_pi`,
  `norm_planar_unit`, `vec3_cos_sin_ne_anisoAxis_zero`, `arctan_lt_self_of_pos`,
  `arctan_lt_two_mul_arctan_half_of_pos`, `tendsto_nat_mul_arctan_div`,
  `tendsto_inv_sqrt_one_add_div_sq_pow`, `period_step_angle`.
* Continuous Lyapunov alignment: `hasDerivAt_inner_field_of_canonicalLLG`,
  `monotone_inner_field_of_canonicalLLG`, `inner_field_le_of_canonicalLLG`.
* Analytical precessional switching and Galfenol constants: `precessionFreq`,
  `dampedPrecessionSol`, `dampedPrecessionSol_zero`, `norm_dampedPrecessionSol`,
  `hasDerivAt_dampedPrecessionSol`, `deriv_dampedPrecessionSol`,
  `isSemiImplicitLLG_dampedPrecessionSol`, `dampedPrecessionSol_zero_damping`,
  `precessionPeriod`, `dampedPrecessionSol_precessionPeriod`, `precessionPeriod_galfenol_eq`,
  `precessionPeriod_galfenol_bounds`, `gyromagneticRatio_galfenol_gt_printed`,
  `precessionPeriod_galfenol_lt_printed`, `strictMono_dampedPrecessionSol_two`,
  `hasDerivAt_inner_field_dampedPrecessionSol`, `monotone_inner_field_dampedPrecessionSol`,
  `strictMono_inner_field_dampedPrecessionSol`, `tendsto_dampedPrecessionSol_atTop`,
  `tendsto_crossVec_dampedPrecessionSol_atTop`.
* Global ODE uniqueness under a constant effective field: `eq_of_hasDerivAt_canonicalLLG`,
  `eq_dampedPrecessionSol_of_hasDerivAt`.

## Source correspondence

* `sec_magnetic_field_equations.tex` (lines 25–28):
  `gyromagneticRatio_galfenol_gt_printed`.
* `sec_examples.tex` (lines 104–185, 404):
  , `precessionPeriod*`, `precessionPeriod_galfenol_lt_printed`,
   (`dampedPrecessionSol*`, Lyapunov alignment, Brown equilibrium), and
  global ODE uniqueness (`eq_of_hasDerivAt_canonicalLLG`, `eq_dampedPrecessionSol_of_hasDerivAt`).

## Formalization Notes

* In `sec_magnetic_field_equations.tex` (line 27, `arXiv:2601.16122v1`), $\gamma = \mu_0 \gamma_0$
  is printed as $2.2128 \cdot 10^{-5}$, whereas Table 1 (`sec_examples.tex`, lines 127–128) gives
  $\mu_0 = 4\pi \times 10^{-7}\,\mathrm{H/m}$ and $\gamma_0 = 1.76 \times 10^{11}\,
  \mathrm{(T\cdot s)^{-1}}$, so $\gamma \approx 2.2117 \times 10^5\,\mathrm{m/(A\cdot s)}$
  (`gyromagneticRatio_galfenol_gt_printed`).
* In `sec_examples.tex` (lines 180 and 404, `arXiv:2601.16122v1`), the undamped period under
  $H^{\mathrm{ext}} = 10^6\,\mathrm{A/m}$ is printed as $t_{\max} = 2.84 \times
  10^{-10}\,\mathrm{s}$,
  whereas $2\pi / (\mu_0 \gamma_0 H^{\mathrm{ext}}) = \frac{25}{88} \times 10^{-10}\,\mathrm{s}
  \approx 2.8409 \times 10^{-11}\,\mathrm{s}$ (`precessionPeriod_galfenol_eq`,
  `precessionPeriod_galfenol_lt_printed`).
-/

public section

noncomputable section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2601_16122

/-! ### Shared Planar, Trigonometric, and Asymptotic Helpers -/

private lemma anisoAxis_zero_eq : anisoAxis 0 = vec3 1 0 0 :=
  ext_fin_three (by simp) (by simp) (by simp)
private lemma anisoAxis_two_eq : anisoAxis 2 = vec3 0 0 1 :=
  ext_fin_three (by simp) (by simp) (by simp)
private lemma vec3_eq_sum_anisoAxis (x y z : ℝ) :
    vec3 x y z = x • anisoAxis 0 + y • anisoAxis 1 + z • anisoAxis 2 := by
  refine ext_fin_three ?_ ?_ ?_ <;> simp

private lemma hasDerivAt_vec3 {f g h : ℝ → ℝ} {f' g' h' t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) (hh : HasDerivAt h h' t) :
    HasDerivAt (fun s ↦ vec3 (f s) (g s) (h s)) (vec3 f' g' h') t := by
  have hfn : (fun s ↦ vec3 (f s) (g s) (h s)) =
      fun s ↦ f s • anisoAxis 0 + g s • anisoAxis 1 + h s • anisoAxis 2 := by
    ext s i; rw [vec3_eq_sum_anisoAxis]
  rw [hfn, vec3_eq_sum_anisoAxis]
  exact ((hf.smul_const (anisoAxis 0)).add (hg.smul_const (anisoAxis 1))).add
    (hh.smul_const (anisoAxis 2))

private lemma tendsto_vec3 {ι : Type*} {l : Filter ι} {f g h : ι → ℝ} {a b c : ℝ}
    (hf : Filter.Tendsto f l (nhds a)) (hg : Filter.Tendsto g l (nhds b))
    (hh : Filter.Tendsto h l (nhds c)) :
    Filter.Tendsto (fun k ↦ vec3 (f k) (g k) (h k)) l (nhds (vec3 a b c)) := by
  have hfn : (fun k ↦ vec3 (f k) (g k) (h k)) =
      fun k ↦ f k • anisoAxis 0 + g k • anisoAxis 1 + h k • anisoAxis 2 := by
    ext k i; rw [vec3_eq_sum_anisoAxis]
  rw [hfn, vec3_eq_sum_anisoAxis]
  exact ((hf.smul_const (anisoAxis 0)).add (hg.smul_const (anisoAxis 1))).add
    (hh.smul_const (anisoAxis 2))

/-- If $\varphi(k) \to 2\pi$ as $k \to \infty$, then the planar unit vector
$[\cos \varphi(k), \sin \varphi(k), 0]^T$ converges to $\bm{a}_1 = [1, 0, 0]^T$. -/
theorem tendsto_planar_two_pi {φ : ℕ → ℝ}
    (hφ : Filter.Tendsto φ Filter.atTop (nhds (2 * Real.pi))) :
    Filter.Tendsto (fun k ↦ vec3 (Real.cos (φ k)) (Real.sin (φ k)) 0)
      Filter.atTop (nhds (anisoAxis 0)) := by
  have hcos : Filter.Tendsto (fun k ↦ Real.cos (φ k)) Filter.atTop (nhds 1) := by
    simpa only [Function.comp_def, Real.cos_two_pi] using
      (Real.continuous_cos.tendsto (2 * Real.pi)).comp hφ
  have hsin : Filter.Tendsto (fun k ↦ Real.sin (φ k)) Filter.atTop (nhds 0) := by
    simpa only [Function.comp_def, Real.sin_two_pi] using
      (Real.continuous_sin.tendsto (2 * Real.pi)).comp hφ
  rw [anisoAxis_zero_eq]
  exact tendsto_vec3 hcos hsin tendsto_const_nhds

/-- Every equatorial circle vector $[\cos \varphi, \sin \varphi, 0]^T$ has Euclidean norm $1$. -/
theorem norm_planar_unit (φ : ℝ) : ‖vec3 (Real.cos φ) (Real.sin φ) 0‖ = 1 := by
  rw [norm_vec3]; simp [Real.cos_sq_add_sin_sq]

private lemma cos_lt_one_of_pos_of_lt_two_pi {φ : ℝ} (h0 : 0 < φ) (h2pi : φ < 2 * Real.pi) :
    Real.cos φ < 1 := by
  have hsin : 0 < Real.sin (φ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsq : 0 < Real.sin (φ / 2) ^ 2 := sq_pos_of_pos hsin
  have hcos : Real.cos φ = 1 - 2 * Real.sin (φ / 2) ^ 2 := by
    conv_lhs => rw [show φ = 2 * (φ / 2) by ring]
    rw [Real.cos_two_mul, Real.cos_sq']; ring
  linarith

/-- For $0 < \varphi < 2\pi$, the planar unit vector $[\cos \varphi, \sin \varphi, 0]^T$ is never
equal to $\bm{a}_1 = [1, 0, 0]^T$. -/
theorem vec3_cos_sin_ne_anisoAxis_zero {φ : ℝ} (h0 : 0 < φ) (h2pi : φ < 2 * Real.pi) :
    vec3 (Real.cos φ) (Real.sin φ) 0 ≠ anisoAxis 0 := by
  intro hEq
  have hcoord := congrArg (· 0) hEq
  simp only [vec3_zero_apply, anisoAxis_apply, ↓reduceIte] at hcoord
  linarith [cos_lt_one_of_pos_of_lt_two_pi h0 h2pi]

private lemma tanh_eq_one_sub (x : ℝ) :
    Real.tanh x = 1 - 2 / (Real.exp (2 * x) + 1) := by
  have hE : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
  have hden1 : Real.exp x + (Real.exp x)⁻¹ ≠ 0 := by positivity
  have hden2 : Real.exp x * Real.exp x + 1 ≠ 0 := by positivity
  rw [Real.tanh_eq, two_mul, Real.exp_add, Real.exp_neg]
  field_simp [hE, hden1, hden2]; ring

private lemma strictMono_tanh : StrictMono Real.tanh := by
  intro x y hxy
  rw [tanh_eq_one_sub x, tanh_eq_one_sub y]
  have hexp : Real.exp (2 * x) + 1 < Real.exp (2 * y) + 1 :=
    add_lt_add_left (Real.exp_lt_exp.mpr (by linarith)) 1
  have hdiv : 2 / (Real.exp (2 * y) + 1) < 2 / (Real.exp (2 * x) + 1) :=
    div_lt_div_of_pos_left two_pos (by positivity) hexp
  linarith

private lemma hasDerivAt_tanh (x : ℝ) : HasDerivAt Real.tanh (1 / Real.cosh x ^ 2) x := by
  have hfn : Real.tanh = fun s ↦ Real.sinh s / Real.cosh s :=
    funext fun s ↦ Real.tanh_eq_sinh_div_cosh s
  rw [hfn]
  refine ((Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x)
    (Real.cosh_pos x).ne').congr_deriv ?_
  rw [← sq, ← sq, Real.cosh_sq_sub_sinh_sq]

private lemma tendsto_tanh_atTop : Filter.Tendsto Real.tanh Filter.atTop (nhds 1) := by
  have hfn : Real.tanh = fun x : ℝ ↦ 1 - 2 * (Real.exp (2 * x) + 1)⁻¹ := by
    ext x; rw [tanh_eq_one_sub, div_eq_mul_inv]
  rw [hfn]
  have h2x : Filter.Tendsto (fun x : ℝ ↦ 2 * x) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop two_pos Filter.tendsto_id
  have hexp : Filter.Tendsto (fun x : ℝ ↦ Real.exp (2 * x) + 1) Filter.atTop Filter.atTop :=
    (Real.tendsto_exp_atTop.comp h2x).atTop_add tendsto_const_nhds
  have hinv : Filter.Tendsto (fun x : ℝ ↦ (Real.exp (2 * x) + 1)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hexp
  simpa using tendsto_const_nhds.sub (hinv.const_mul 2)

private lemma tendsto_inv_cosh_atTop :
    Filter.Tendsto (fun x : ℝ ↦ (Real.cosh x)⁻¹) Filter.atTop (nhds 0) := by
  have hupp : Filter.Tendsto (fun x : ℝ ↦ 2 * Real.exp (-x)) Filter.atTop (nhds 0) := by
    simpa using (Real.tendsto_exp_atBot.comp Filter.tendsto_neg_atTop_atBot).const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupp
    (fun x ↦ inv_nonneg.mpr (Real.cosh_pos x).le) fun x ↦ ?_
  have hcosh : Real.exp x / 2 ≤ Real.cosh x := by
    rw [Real.cosh_eq]; linarith [Real.exp_pos (-x)]
  calc
    (Real.cosh x)⁻¹ ≤ (Real.exp x / 2)⁻¹ := inv_anti₀ (half_pos (Real.exp_pos x)) hcosh
    _ = 2 * Real.exp (-x) := by rw [inv_div, Real.exp_neg, div_eq_mul_inv]

/-- Strict sublinearity $\arctan x < x$ for all positive reals $x > 0$. -/
theorem arctan_lt_self_of_pos {x : ℝ} (hx : 0 < x) : Real.arctan x < x := by
  let f : ℝ → ℝ := fun t ↦ t - Real.arctan t
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (1 - 1 / (1 + t ^ 2)) t := fun t ↦
    (hasDerivAt_id t).sub (Real.hasDerivAt_arctan t)
  have hmono : StrictMonoOn f (Set.Ici 0) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0)
      (fun t _ ↦ (hf_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hf_deriv t).hasDerivWithinAt) fun t ht ↦ ?_
    have ht_pos : 0 < t := by simpa [interior_Ici] using ht
    have hdiv : 1 / (1 + t ^ 2) < 1 :=
      (div_lt_one (by positivity)).mpr (by linarith [sq_pos_of_pos ht_pos])
    linarith
  have hlt : f 0 < f x := hmono (le_rfl : (0 : ℝ) ≤ 0) hx.le hx
  simp only [f, Real.arctan_zero, sub_zero] at hlt
  linarith

/-- Strict half-angle inequality $\arctan x < 2 \arctan(x / 2)$ for all $x > 0$. -/
theorem arctan_lt_two_mul_arctan_half_of_pos {x : ℝ} (hx : 0 < x) :
    Real.arctan x < 2 * Real.arctan (x / 2) := by
  let f : ℝ → ℝ := fun t ↦ 2 * Real.arctan (t / 2) - Real.arctan t
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (1 / (1 + (t / 2) ^ 2) - 1 / (1 + t ^ 2)) t := fun t ↦ by
    have hhalf : HasDerivAt (fun s : ℝ ↦ s / 2) (1 / 2) t := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id t).div_const (2 : ℝ)
    have h1 : HasDerivAt (fun s : ℝ ↦ 2 * Real.arctan (s / 2)) (1 / (1 + (t / 2) ^ 2)) t :=
      (hhalf.arctan.const_mul 2).congr_deriv (by ring)
    exact h1.sub (Real.hasDerivAt_arctan t)
  have hmono : StrictMonoOn f (Set.Ici 0) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0)
      (fun t _ ↦ (hf_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hf_deriv t).hasDerivWithinAt) fun t ht ↦ ?_
    have ht_pos : 0 < t := by simpa [interior_Ici] using ht
    have hden : 1 + (t / 2) ^ 2 < 1 + t ^ 2 := by linarith [sq_pos_of_pos ht_pos]
    linarith [one_div_lt_one_div_of_lt (by positivity : 0 < 1 + (t / 2) ^ 2) hden]
  have hlt : f 0 < f x := hmono (le_rfl : (0 : ℝ) ≤ 0) hx.le hx
  simp only [f, zero_div, Real.arctan_zero, mul_zero, sub_zero] at hlt
  linarith

private lemma arctan_cubic_lower_bound {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 3 ≤ Real.arctan x := by
  let g : ℝ → ℝ := fun t ↦ Real.arctan t - (t - t ^ 3 / 3)
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (1 / (1 + t ^ 2) - (1 - t ^ 2)) t := fun t ↦ by
    have hpoly : HasDerivAt (fun s : ℝ ↦ s - s ^ 3 / 3) (1 - t ^ 2) t :=
      (((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 3))).congr_deriv (by ring)
    exact (Real.hasDerivAt_arctan t).sub hpoly
  have hmono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hg_deriv t).hasDerivWithinAt) fun t _ ↦ ?_
    have hle : 1 - t ^ 2 ≤ 1 / (1 + t ^ 2) :=
      (le_div_iff₀ (one_add_sq_pos t)).mpr (by nlinarith [sq_nonneg (t ^ 2)])
    linarith
  have h0 : g 0 ≤ g x := hmono (le_rfl : (0 : ℝ) ≤ 0) hx hx
  simp only [g, Real.arctan_zero] at h0
  norm_num at h0
  linarith

/-- Small-angle limit $\lim_{k \to \infty} k \arctan(c / k) = c$ for every $c \ge 0$. -/
theorem tendsto_nat_mul_arctan_div {c : ℝ} (hc : 0 ≤ c) :
    Filter.Tendsto (fun k : ℕ ↦ (k : ℝ) * Real.arctan (c / k)) Filter.atTop (nhds c) := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp
  · have hlow_lim : Filter.Tendsto (fun k : ℕ ↦ c - c ^ 3 / 3 * ((k : ℝ) ^ 2)⁻¹)
        Filter.atTop (nhds c) := by
      have hk2 : Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ) ^ 2)⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp
          ((Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)
      simpa using tendsto_const_nhds.sub (hk2.const_mul (c ^ 3 / 3))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with k hk
      have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
      have h1 := mul_le_mul_of_nonneg_left
        (arctan_cubic_lower_bound (div_nonneg hc_pos.le hk_pos.le)) hk_pos.le
      have h2 : (k : ℝ) * (c / k - (c / k) ^ 3 / 3) = c - c ^ 3 / 3 * ((k : ℝ) ^ 2)⁻¹ := by
        field_simp [hk_pos.ne']
      linarith
    · filter_upwards [Filter.eventually_ge_atTop 1] with k hk
      have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
      have h1 := mul_le_mul_of_nonneg_left
        (arctan_lt_self_of_pos (div_pos hc_pos hk_pos)).le hk_pos.le
      rwa [mul_div_cancel₀ c hk_pos.ne'] at h1

/-- Small-step norm-recovery limit $\lim_{k \to \infty} (\sqrt{1 + (c / k)^2})^{-k} = 1$ for
every $c \in \mathbb{R}$. -/
theorem tendsto_inv_sqrt_one_add_div_sq_pow (c : ℝ) :
    Filter.Tendsto (fun k : ℕ ↦ (Real.sqrt (1 + (c / k) ^ 2))⁻¹ ^ k) Filter.atTop (nhds 1) := by
  have hk0 : Filter.Tendsto (fun k : ℕ ↦ -(c ^ 2 * (k : ℝ)⁻¹)) Filter.atTop (nhds 0) := by
    simpa using ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (c ^ 2)).neg
  have hlow_lim : Filter.Tendsto (fun k : ℕ ↦ Real.exp (-(c ^ 2 * (k : ℝ)⁻¹)))
      Filter.atTop (nhds 1) := by
    simpa only [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp hk0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hk_ne : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk).ne'
    set x := (c / (k : ℝ)) ^ 2
    have hx : 0 ≤ x := sq_nonneg _
    have hsqrt_le : Real.sqrt (1 + x) ≤ Real.exp x := by
      have h1 : Real.sqrt (1 + x) ≤ 1 + x := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
      exact h1.trans (by linarith [Real.add_one_le_exp x])
    have hpow_le : Real.sqrt (1 + x) ^ k ≤ Real.exp (k * x) :=
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le k).trans_eq (Real.exp_nat_mul x k).symm
    have hsqrt_pos : 0 < Real.sqrt (1 + x) ^ k := pow_pos (Real.sqrt_pos.mpr (by positivity)) k
    have hkx : (k : ℝ) * x = c ^ 2 * (k : ℝ)⁻¹ := by simp only [x]; field_simp [hk_ne]
    calc
      Real.exp (-(c ^ 2 * (k : ℝ)⁻¹)) = (Real.exp (k * x))⁻¹ := by rw [hkx, Real.exp_neg]
      _ ≤ (Real.sqrt (1 + x) ^ k)⁻¹ := inv_anti₀ hsqrt_pos hpow_le
      _ = (Real.sqrt (1 + x))⁻¹ ^ k := (inv_pow _ k).symm
  · filter_upwards with k
    have hge1 : 1 ≤ Real.sqrt (1 + (c / (k : ℝ)) ^ 2) :=
      Real.le_sqrt_of_sq_le (by linarith [sq_nonneg (c / (k : ℝ))])
    exact pow_le_one₀ (inv_nonneg.mpr (Real.sqrt_nonneg _)) (inv_le_one_of_one_le₀ hge1)

/-! ### Continuous Lyapunov Alignment and Analytical Precessional Switching -/

/-- Instantaneous alignment rate of the magnetization director $\bm{m}(t)$ with a constant effective
field $\bm{H}$ along any differentiable trajectory of the canonical LLG equation:
$\frac{d}{dt}\langle \bm{m}(t), \bm{H} \rangle = \alpha \beta \, \|\bm{m}(t) \times \bm{H}\|^2$. -/
theorem hasDerivAt_inner_field_of_canonicalLLG {γ α t : ℝ} {H : EuclideanSpace ℝ (Fin 3)}
    {m : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hd : HasDerivAt m ((canonicalLLGMatrix γ α H (m t)).toEuclideanLin (m t)) t) :
    HasDerivAt (fun s ↦ ⟪m s, H⟫_ℝ) (α * llgBeta γ α * ‖crossVec (m t) H‖ ^ 2) t := by
  refine (hd.inner ℝ (hasDerivAt_const t H)).congr_deriv ?_
  rw [inner_zero_right, zero_add, inner_toEuclideanLin_canonicalLLGMatrix_field]

/-- Lyapunov field-alignment monotonicity: for $\gamma \ge 0$ and $\alpha \ge 0$, the inner product
$t \mapsto \langle \bm{m}(t), \bm{H} \rangle$ is monotonically non-decreasing along any
differentiable trajectory of the canonical LLG equation under constant field $\bm{H}$. -/
theorem monotone_inner_field_of_canonicalLLG {γ α : ℝ} (hγ : 0 ≤ γ) (hα : 0 ≤ α)
    {H : EuclideanSpace ℝ (Fin 3)} {m : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hd : ∀ t, HasDerivAt m ((canonicalLLGMatrix γ α H (m t)).toEuclideanLin (m t)) t) :
    Monotone (fun t ↦ ⟪m t, H⟫_ℝ) := by
  have hbeta : 0 ≤ llgBeta γ α := by rw [llgBeta_def]; exact div_nonneg hγ (one_add_sq_pos α).le
  refine monotone_of_deriv_nonneg
    (fun t ↦ (hasDerivAt_inner_field_of_canonicalLLG (hd t)).differentiableAt) fun t ↦ ?_
  rw [(hasDerivAt_inner_field_of_canonicalLLG (hd t)).deriv]
  exact mul_nonneg (mul_nonneg hα hbeta) (sq_nonneg _)

/-- Explicit two-time inequality $\langle \bm{m}(t_1), \bm{H} \rangle \le
\langle \bm{m}(t_2), \bm{H} \rangle$ for $t_1 \le t_2$ when $\gamma \ge 0$ and $\alpha \ge 0$. -/
theorem inner_field_le_of_canonicalLLG {γ α t₁ t₂ : ℝ} (hγ : 0 ≤ γ) (hα : 0 ≤ α)
    {H : EuclideanSpace ℝ (Fin 3)} {m : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hd : ∀ t, HasDerivAt m ((canonicalLLGMatrix γ α H (m t)).toEuclideanLin (m t)) t)
    (ht : t₁ ≤ t₂) :
    ⟪m t₁, H⟫_ℝ ≤ ⟪m t₂, H⟫_ℝ :=
  monotone_inner_field_of_canonicalLLG hγ hα hd ht

/-- Effective angular precession frequency $\omega = \beta H_3 = \frac{\gamma H_3}{1 + \alpha^2}$
under a uniform effective field $H_3 \bm{a}_3$ parallel to the $x_3$-axis. -/
def precessionFreq (γ α H₃ : ℝ) : ℝ := llgBeta γ α * H₃
/-- Definitional unfolding of `precessionFreq`. -/
theorem precessionFreq_def (γ α H₃ : ℝ) : precessionFreq γ α H₃ = llgBeta γ α * H₃ := by rfl
/-- Evaluation of `precessionFreq` in terms of `llgBeta`. -/
@[simp, grind =] theorem precessionFreq_apply (γ α H₃ : ℝ) :
    precessionFreq γ α H₃ = llgBeta γ α * H₃ := by rfl
/-- In the undamped limit $\alpha = 0$, `precessionFreq γ 0 H₃ = γ * H₃`. -/
theorem precessionFreq_zero_damping (γ H₃ : ℝ) : precessionFreq γ 0 H₃ = γ * H₃ := by
  rw [precessionFreq_def, llgBeta_zero_damping]
/-- Strict positivity of `precessionFreq` when $\gamma > 0$ and $H_3 > 0$. -/
theorem precessionFreq_pos {γ H₃ : ℝ} (hγ : 0 < γ) (α : ℝ) (hH : 0 < H₃) :
    0 < precessionFreq γ α H₃ := by rw [precessionFreq_def]; exact mul_pos (llgBeta_pos hγ α) hH
/-- Non-vanishing of `precessionFreq` when $\gamma \ne 0$ and $H_3 \ne 0$. -/
theorem precessionFreq_ne_zero {γ H₃ : ℝ} (hγ : γ ≠ 0) (α : ℝ) (hH : H₃ ≠ 0) :
    precessionFreq γ α H₃ ≠ 0 := by
  rw [precessionFreq_def]; exact mul_ne_zero (llgBeta_ne_zero hγ α) hH

/-- Exact analytical spherical-spiral solution $\bm{m}(t)$ of the single-spin precessional-switching
initial-value problem starting at $\bm{m}(0) = [1, 0, 0]^T$ under uniform effective field
$\bm{H}^{\mathrm{eff}} = [0, 0, H_3]^T$, with components
$[\cos(\omega t)/\cosh(\alpha \omega t), \sin(\omega t)/\cosh(\alpha \omega t),
\tanh(\alpha \omega t)]^T$ for $\omega = \gamma H_3 / (1 + \alpha^2)$. -/
def dampedPrecessionSol (γ α H₃ t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  vec3
    (Real.cos (precessionFreq γ α H₃ * t) / Real.cosh (α * precessionFreq γ α H₃ * t))
    (Real.sin (precessionFreq γ α H₃ * t) / Real.cosh (α * precessionFreq γ α H₃ * t))
    (Real.tanh (α * precessionFreq γ α H₃ * t))
/-- Definitional unfolding of `dampedPrecessionSol`. -/
theorem dampedPrecessionSol_def (γ α H₃ t : ℝ) : dampedPrecessionSol γ α H₃ t =
    vec3 (Real.cos (precessionFreq γ α H₃ * t) / Real.cosh (α * precessionFreq γ α H₃ * t))
      (Real.sin (precessionFreq γ α H₃ * t) / Real.cosh (α * precessionFreq γ α H₃ * t))
      (Real.tanh (α * precessionFreq γ α H₃ * t)) := by rfl
/-- Zeroth Cartesian coordinate ($m_1$) of `dampedPrecessionSol`. -/
@[simp, grind =] theorem dampedPrecessionSol_zero_apply (γ α H₃ t : ℝ) :
    dampedPrecessionSol γ α H₃ t 0 =
      Real.cos (precessionFreq γ α H₃ * t) / Real.cosh (α * precessionFreq γ α H₃ * t) := by
  rw [dampedPrecessionSol_def, vec3_zero_apply]
/-- First Cartesian coordinate ($m_2$) of `dampedPrecessionSol`. -/
@[simp, grind =] theorem dampedPrecessionSol_one_apply (γ α H₃ t : ℝ) :
    dampedPrecessionSol γ α H₃ t 1 =
      Real.sin (precessionFreq γ α H₃ * t) / Real.cosh (α * precessionFreq γ α H₃ * t) := by
  rw [dampedPrecessionSol_def, vec3_one_apply]
/-- Second Cartesian coordinate ($m_3$) of `dampedPrecessionSol`. -/
@[simp, grind =] theorem dampedPrecessionSol_two_apply (γ α H₃ t : ℝ) :
    dampedPrecessionSol γ α H₃ t 2 = Real.tanh (α * precessionFreq γ α H₃ * t) := by
  rw [dampedPrecessionSol_def, vec3_two_apply]

/-- Initial condition at $t = 0$: `dampedPrecessionSol γ α H₃ 0 = anisoAxis 0` ($[1, 0, 0]^T$). -/
theorem dampedPrecessionSol_zero (γ α H₃ : ℝ) : dampedPrecessionSol γ α H₃ 0 = anisoAxis 0 := by
  rw [dampedPrecessionSol_def, anisoAxis_zero_eq]; simp

/-- Exact unit-sphere invariance: for all $\gamma, \alpha, H_3, t \in \mathbb{R}$,
$\|\mathrm{dampedPrecessionSol}(\gamma, \alpha, H_3, t)\| = 1$. -/
theorem norm_dampedPrecessionSol (γ α H₃ t : ℝ) :
    ‖dampedPrecessionSol γ α H₃ t‖ = 1 := by
  set φ := precessionFreq γ α H₃ * t
  set τ := α * precessionFreq γ α H₃ * t
  have hcosh_ne : Real.cosh τ ≠ 0 := (Real.cosh_pos τ).ne'
  have hsq : ‖dampedPrecessionSol γ α H₃ t‖ ^ 2 = 1 ^ 2 := by
    rw [dampedPrecessionSol_def, norm_vec3_sq, Real.tanh_eq_sinh_div_cosh]
    calc
      (Real.cos φ / Real.cosh τ) ^ 2 + (Real.sin φ / Real.cosh τ) ^ 2 +
          (Real.sinh τ / Real.cosh τ) ^ 2
          = ((Real.cos φ ^ 2 + Real.sin φ ^ 2) + Real.sinh τ ^ 2) / Real.cosh τ ^ 2 := by ring
      _ = 1 ^ 2 := by
            rw [Real.cos_sq_add_sin_sq, ← Real.cosh_sq', div_self (pow_ne_zero 2 hcosh_ne), one_pow]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

/-- `dampedPrecessionSol` is an exact differentiable trajectory of the canonical skew-symmetric LLG
equation $\partial_t \bm{m}(t) = \bm{W}(\bm{m}(t), H_3 \bm{a}_3) \bm{m}(t)$ for all real parameters
$\gamma, \alpha, H_3, t \in \mathbb{R}$. -/
theorem hasDerivAt_dampedPrecessionSol (γ α H₃ t : ℝ) :
    HasDerivAt (dampedPrecessionSol γ α H₃)
      ((canonicalLLGMatrix γ α (H₃ • anisoAxis 2)
        (dampedPrecessionSol γ α H₃ t)).toEuclideanLin (dampedPrecessionSol γ α H₃ t)) t := by
  let ω := llgBeta γ α * H₃
  let κ := α * ω
  have hω_lin : HasDerivAt (fun r ↦ ω * r) ω t := by simpa using (hasDerivAt_id t).const_mul ω
  have hκ_lin : HasDerivAt (fun r ↦ κ * r) κ t := by simpa using (hasDerivAt_id t).const_mul κ
  have hcosh_ne : Real.cosh (κ * t) ≠ 0 := (Real.cosh_pos (κ * t)).ne'
  have hd0 := hω_lin.cos.div hκ_lin.cosh hcosh_ne
  have hd1 := hω_lin.sin.div hκ_lin.cosh hcosh_ne
  have hd2 := (hasDerivAt_tanh (κ * t)).comp t hκ_lin
  have hsol_eq : dampedPrecessionSol γ α H₃ = fun s ↦
      vec3 (Real.cos (ω * s) / Real.cosh (κ * s))
        (Real.sin (ω * s) / Real.cosh (κ * s)) (Real.tanh (κ * s)) := by
    ext s i; simp only [dampedPrecessionSol_def, precessionFreq_apply, ω, κ]
  rw [hsol_eq]
  refine (hasDerivAt_vec3 hd0 hd1 hd2).congr_deriv ?_
  rw [toEuclideanLin_canonicalLLGMatrix_eq_explicitLLGRHS, explicitLLGRHS_eq_reordered]
  refine ext_fin_three ?_ ?_ ?_ <;>
    simp only [vec3_zero_apply, vec3_one_apply, vec3_two_apply, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul, crossVec_zero_apply, crossVec_one_apply, crossVec_two_apply, anisoAxis_apply,
      Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, mul_one, Real.tanh_eq_sinh_div_cosh, ω, κ]
  · field_simp [hcosh_ne]; ring
  · field_simp [hcosh_ne]; ring
  · field_simp [hcosh_ne]
    linear_combination -α * llgBeta γ α * H₃ * Real.sin_sq_add_cos_sq (llgBeta γ α * H₃ * t)

/-- Explicit time derivative `deriv (dampedPrecessionSol γ α H₃) t` in canonical LLG matrix form. -/
theorem deriv_dampedPrecessionSol (γ α H₃ t : ℝ) :
    deriv (dampedPrecessionSol γ α H₃) t =
      (canonicalLLGMatrix γ α (H₃ • anisoAxis 2)
        (dampedPrecessionSol γ α H₃ t)).toEuclideanLin (dampedPrecessionSol γ α H₃ t) :=
  (hasDerivAt_dampedPrecessionSol γ α H₃ t).deriv

/-- `dampedPrecessionSol` satisfies the semi-implicit Gilbert form `IsSemiImplicitLLG` at every time
$t \in \mathbb{R}$ and for all parameters $\gamma, \alpha, H_3 \in \mathbb{R}$. -/
theorem isSemiImplicitLLG_dampedPrecessionSol (γ α H₃ t : ℝ) :
    IsSemiImplicitLLG γ α (dampedPrecessionSol γ α H₃ t) (H₃ • anisoAxis 2)
      (deriv (dampedPrecessionSol γ α H₃) t) := by
  rw [isSemiImplicitLLG_iff_canonical (norm_dampedPrecessionSol γ α H₃ t)]
  exact deriv_dampedPrecessionSol γ α H₃ t

/-- Undamped limit $\alpha = 0$: `dampedPrecessionSol γ 0 H₃ t` reduces to pure equatorial
precession $[\cos(\gamma H_3 t), \sin(\gamma H_3 t), 0]^T$ in the $x_1$-$x_2$-plane. -/
theorem dampedPrecessionSol_zero_damping (γ H₃ t : ℝ) :
    dampedPrecessionSol γ 0 H₃ t =
      vec3 (Real.cos (γ * H₃ * t)) (Real.sin (γ * H₃ * t)) 0 := by
  rw [dampedPrecessionSol_def, precessionFreq_zero_damping]; simp

/-- Full $360^\circ$ undamped precession period $t_{\max} = \frac{2\pi}{\gamma H_3}$ around the
$x_3$-axis. -/
def precessionPeriod (γ H₃ : ℝ) : ℝ := 2 * Real.pi / (γ * H₃)
/-- Definitional unfolding of `precessionPeriod`. -/
theorem precessionPeriod_def (γ H₃ : ℝ) : precessionPeriod γ H₃ = 2 * Real.pi / (γ * H₃) := by rfl
/-- Evaluation of `precessionPeriod`. -/
@[simp, grind =] theorem precessionPeriod_apply (γ H₃ : ℝ) :
    precessionPeriod γ H₃ = 2 * Real.pi / (γ * H₃) := by rfl
/-- Strict positivity of `precessionPeriod` when $\gamma > 0$ and $H_3 > 0$. -/
theorem precessionPeriod_pos {γ H₃ : ℝ} (hγ : 0 < γ) (hH : 0 < H₃) :
    0 < precessionPeriod γ H₃ := by
  rw [precessionPeriod_def]; exact div_pos (mul_pos two_pos Real.pi_pos) (mul_pos hγ hH)
/-- Non-vanishing of `precessionPeriod` when $\gamma \ne 0$ and $H_3 \ne 0$. -/
theorem precessionPeriod_ne_zero {γ H₃ : ℝ} (hγ : γ ≠ 0) (hH : H₃ ≠ 0) :
    precessionPeriod γ H₃ ≠ 0 := by
  rw [precessionPeriod_def]
  exact div_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (mul_ne_zero hγ hH)
/-- Dimensionless per-step rotation angle $\gamma H_3 (t_{\max} / d) = 2\pi / d$ for
$\gamma H_3 \ne 0$. -/
theorem period_step_angle {γ H₃ : ℝ} (h0 : γ * H₃ ≠ 0) (d : ℝ) :
    γ * H₃ * (precessionPeriod γ H₃ / d) = 2 * Real.pi / d := by
  obtain ⟨hγ, hH⟩ := mul_ne_zero_iff.mp h0
  rcases eq_or_ne d 0 with rfl | hd
  · simp
  · rw [precessionPeriod_def]; field_simp [hγ, hH, hd]

/-- After one full undamped rotation period $t_{\max} = \mathrm{precessionPeriod}(\gamma, H_3)$
($\gamma \ne 0$, $H_3 \ne 0$), the continuous trajectory returns to $\bm{a}_1 = [1, 0, 0]^T$. -/
theorem dampedPrecessionSol_precessionPeriod {γ H₃ : ℝ} (hγ : γ ≠ 0) (hH : H₃ ≠ 0) :
    dampedPrecessionSol γ 0 H₃ (precessionPeriod γ H₃) = anisoAxis 0 := by
  rw [dampedPrecessionSol_zero_damping, precessionPeriod_def,
    mul_div_cancel₀ _ (mul_ne_zero hγ hH), Real.cos_two_pi, Real.sin_two_pi, anisoAxis_zero_eq]

/-- Exact rational rotation period of Fe$_{81.3}$Ga$_{18.7}$ (`galfenolParams`) under external field
$H_3 = 10^6\,\mathrm{A/m}$: $\pi$ cancels between $\mu_0 = 4\pi \times 10^{-7}$ and $2\pi$, giving
$\frac{25}{88} \times 10^{-10}\,\mathrm{s}$. -/
theorem precessionPeriod_galfenol_eq :
    precessionPeriod galfenolParams.gyromagneticRatio 1e6 = (25 / 88 : ℝ) * 1e-10 := by
  rw [precessionPeriod_def, MicromagneticParams.gyromagneticRatio_apply, galfenolParams_μ₀,
    galfenolParams_γ₀]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  ring

/-- Numerical enclosure $2.84 \times 10^{-11} < t_{\max} < 2.85 \times 10^{-11}$ (in seconds) for
`precessionPeriod galfenolParams.gyromagneticRatio 1e6`. -/
theorem precessionPeriod_galfenol_bounds :
    2.84e-11 < precessionPeriod galfenolParams.gyromagneticRatio 1e6 ∧
      precessionPeriod galfenolParams.gyromagneticRatio 1e6 < 2.85e-11 := by
  rw [precessionPeriod_galfenol_eq]; norm_num

/-- Strict lower bound `2.2128e-5 < galfenolParams.gyromagneticRatio` and inequality
`galfenolParams.gyromagneticRatio ≠ 2.2128e-5`, witnessing that $\gamma = \mu_0 \gamma_0 \approx
2.2117 \times 10^5\,\mathrm{m/(A\cdot s)}$ exceeds the printed $2.2128 \times 10^{-5}$ value by ten
orders of magnitude. -/
theorem gyromagneticRatio_galfenol_gt_printed :
    2.2128e-5 < galfenolParams.gyromagneticRatio ∧
      galfenolParams.gyromagneticRatio ≠ 2.2128e-5 := by
  have hgt : 2.2128e-5 < galfenolParams.gyromagneticRatio := by
    rw [MicromagneticParams.gyromagneticRatio_apply, galfenolParams_μ₀, galfenolParams_γ₀]
    linarith [Real.pi_gt_three]
  exact ⟨hgt, hgt.ne'⟩

/-- Strict upper bound `precessionPeriod galfenolParams.gyromagneticRatio 1e6 < 2.84e-10` and
inequality `precessionPeriod galfenolParams.gyromagneticRatio 1e6 ≠ 2.84e-10`, witnessing that the
exact rotation period $\frac{25}{88} \times 10^{-10}\,\mathrm{s} \approx 2.8409 \times
10^{-11}\,\mathrm{s}$ under external field $10^6\,\mathrm{A/m}$ is nearly ten times shorter than
the printed $2.84 \times 10^{-10}\,\mathrm{s}$ figure. -/
theorem precessionPeriod_galfenol_lt_printed :
    precessionPeriod galfenolParams.gyromagneticRatio 1e6 < 2.84e-10 ∧
      precessionPeriod galfenolParams.gyromagneticRatio 1e6 ≠ 2.84e-10 := by
  have hlt : precessionPeriod galfenolParams.gyromagneticRatio 1e6 < 2.84e-10 := by
    rw [precessionPeriod_galfenol_eq]; norm_num
  exact ⟨hlt, hlt.ne⟩

/-- Strict monotonic growth of the $x_3$-alignment component $m_3(t)$ of `dampedPrecessionSol` for
positive gyromagnetic ratio $\gamma > 0$, positive damping $\alpha > 0$, and $H_3 > 0$. -/
theorem strictMono_dampedPrecessionSol_two {γ α H₃ : ℝ} (hγ : 0 < γ) (hα : 0 < α) (hH : 0 < H₃) :
    StrictMono fun t : ℝ ↦ dampedPrecessionSol γ α H₃ t 2 := by
  intro t₁ t₂ ht
  simp only [dampedPrecessionSol_two_apply]
  exact strictMono_tanh (mul_lt_mul_of_pos_left ht (mul_pos hα (precessionFreq_pos hγ α hH)))

/-- Instantaneous field-alignment rate along `dampedPrecessionSol γ α H₃` under uniform field
$H_3 \bm{a}_3$. -/
theorem hasDerivAt_inner_field_dampedPrecessionSol (γ α H₃ t : ℝ) :
    HasDerivAt (fun s ↦ ⟪dampedPrecessionSol γ α H₃ s, H₃ • anisoAxis 2⟫_ℝ)
      (α * llgBeta γ α * ‖crossVec (dampedPrecessionSol γ α H₃ t) (H₃ • anisoAxis 2)‖ ^ 2) t :=
  hasDerivAt_inner_field_of_canonicalLLG (hasDerivAt_dampedPrecessionSol γ α H₃ t)

/-- Monotonic field alignment along `dampedPrecessionSol γ α H₃` under uniform field
$H_3 \bm{a}_3$ for $\gamma \ge 0$ and $\alpha \ge 0$. -/
theorem monotone_inner_field_dampedPrecessionSol {γ α : ℝ} (hγ : 0 ≤ γ) (hα : 0 ≤ α) (H₃ : ℝ) :
    Monotone (fun t ↦ ⟪dampedPrecessionSol γ α H₃ t, H₃ • anisoAxis 2⟫_ℝ) :=
  monotone_inner_field_of_canonicalLLG hγ hα (hasDerivAt_dampedPrecessionSol γ α H₃)

/-- Strict monotonic field alignment along `dampedPrecessionSol γ α H₃` under uniform field
$H_3 \bm{a}_3$ when $\gamma > 0$, $\alpha > 0$, and $H_3 > 0$. -/
theorem strictMono_inner_field_dampedPrecessionSol {γ α H₃ : ℝ} (hγ : 0 < γ) (hα : 0 < α)
    (hH : 0 < H₃) :
    StrictMono (fun t ↦ ⟪dampedPrecessionSol γ α H₃ t, H₃ • anisoAxis 2⟫_ℝ) := by
  have hfn : (fun t ↦ ⟪dampedPrecessionSol γ α H₃ t, H₃ • anisoAxis 2⟫_ℝ) =
      fun t ↦ H₃ * dampedPrecessionSol γ α H₃ t 2 := funext fun t ↦ by
    simp only [inner_smul_right, anisoAxis_def, EuclideanSpace.inner_single_right, one_mul,
      conj_trivial]
  rw [hfn]
  exact (strictMono_dampedPrecessionSol_two hγ hα hH).const_mul hH

/-- Asymptotic north-pole switching: for $\gamma > 0$, $\alpha > 0$, and $H_3 > 0$,
$\lim_{t \to +\infty} \mathrm{dampedPrecessionSol}(\gamma, \alpha, H_3, t) = \bm{a}_3 =
[0, 0, 1]^T$. -/
theorem tendsto_dampedPrecessionSol_atTop {γ α H₃ : ℝ} (hγ : 0 < γ) (hα : 0 < α) (hH : 0 < H₃) :
    Filter.Tendsto (dampedPrecessionSol γ α H₃) Filter.atTop (nhds (anisoAxis 2)) := by
  set ω := precessionFreq γ α H₃
  set κ := α * ω
  have hκ_atTop : Filter.Tendsto (fun t : ℝ ↦ κ * t) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop (mul_pos hα (precessionFreq_pos hγ α hH)) Filter.tendsto_id
  have hsech : Filter.Tendsto (fun t : ℝ ↦ (Real.cosh (κ * t))⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_cosh_atTop.comp hκ_atTop
  have h0 : Filter.Tendsto (fun t : ℝ ↦ Real.cos (ω * t) / Real.cosh (κ * t))
      Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm (fun t ↦ ?_) hsech
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.cosh_pos (κ * t)), div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr (Real.cosh_pos (κ * t)).le)
      (Real.abs_cos_le_one (ω * t))
  have h1 : Filter.Tendsto (fun t : ℝ ↦ Real.sin (ω * t) / Real.cosh (κ * t))
      Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm (fun t ↦ ?_) hsech
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.cosh_pos (κ * t)), div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr (Real.cosh_pos (κ * t)).le)
      (Real.abs_sin_le_one (ω * t))
  have h2 : Filter.Tendsto (fun t : ℝ ↦ Real.tanh (κ * t)) Filter.atTop (nhds 1) :=
    tendsto_tanh_atTop.comp hκ_atTop
  have hfn : dampedPrecessionSol γ α H₃ = fun t ↦
      vec3 (Real.cos (ω * t) / Real.cosh (κ * t))
        (Real.sin (ω * t) / Real.cosh (κ * t)) (Real.tanh (κ * t)) := by
    ext t i; simp only [dampedPrecessionSol_def, ω, κ, mul_assoc]
  rw [hfn, anisoAxis_two_eq]
  exact tendsto_vec3 h0 h1 h2

/-- Asymptotic satisfaction of Brown's equilibrium equation along damped precessional switching:
for $\gamma > 0$, $\alpha > 0$, and $H_3 > 0$,
$\lim_{t \to +\infty} \bm{m}(t) \times (H_3 \bm{a}_3) = \bm{0}$. -/
theorem tendsto_crossVec_dampedPrecessionSol_atTop {γ α H₃ : ℝ} (hγ : 0 < γ) (hα : 0 < α)
    (hH : 0 < H₃) :
    Filter.Tendsto (fun t ↦ crossVec (dampedPrecessionSol γ α H₃ t) (H₃ • anisoAxis 2))
      Filter.atTop (nhds 0) := by
  have hlim := tendsto_dampedPrecessionSol_atTop hγ hα hH
  have h0 : Filter.Tendsto (fun t ↦ dampedPrecessionSol γ α H₃ t 0) Filter.atTop (nhds 0) := by
    simpa only [Function.comp_def, EuclideanSpace.coe_proj, anisoAxis_apply, Fin.isValue,
      Fin.reduceEq, ↓reduceIte] using
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.tendsto (anisoAxis 2)).comp hlim
  have h1 : Filter.Tendsto (fun t ↦ dampedPrecessionSol γ α H₃ t 1) Filter.atTop (nhds 0) := by
    simpa only [Function.comp_def, EuclideanSpace.coe_proj, anisoAxis_apply, Fin.isValue,
      Fin.reduceEq, ↓reduceIte] using
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.tendsto (anisoAxis 2)).comp hlim
  have hfn : (fun t ↦ crossVec (dampedPrecessionSol γ α H₃ t) (H₃ • anisoAxis 2)) =
      fun t ↦ vec3 (dampedPrecessionSol γ α H₃ t 1 * H₃)
        (-(dampedPrecessionSol γ α H₃ t 0 * H₃)) 0 := funext fun t ↦ by
    refine ext_fin_three ?_ ?_ ?_ <;>
      (simp only [crossVec_zero_apply, crossVec_one_apply, crossVec_two_apply, PiLp.smul_apply,
        anisoAxis_apply, vec3_zero_apply, vec3_one_apply, vec3_two_apply, Fin.isValue,
        Fin.reduceEq, ↓reduceIte, smul_eq_mul]; ring)
  rw [hfn, ← vec3_zero]
  exact tendsto_vec3 (by simpa using h1.mul_const H₃) (by simpa using (h0.mul_const H₃).neg)
    tendsto_const_nhds

private lemma norm_crossVec_le (u v : EuclideanSpace ℝ (Fin 3)) :
    ‖crossVec u v‖ ≤ ‖u‖ * ‖v‖ := by
  have hsq : ‖crossVec u v‖ ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 := by
    rw [norm_crossVec_sq, mul_pow]
    linarith [sq_nonneg ⟪u, v⟫_ℝ]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq

private lemma canonicalLLG_rhs_sub (γ α : ℝ) (H x y : EuclideanSpace ℝ (Fin 3)) :
    (canonicalLLGMatrix γ α H x).toEuclideanLin x -
        (canonicalLLGMatrix γ α H y).toEuclideanLin y =
      llgBeta γ α • crossVec H (x - y) -
        (α * llgBeta γ α) •
          (crossVec (crossVec H (x - y)) x + crossVec (crossVec H y) (x - y)) := by
  rw [toEuclideanLin_canonicalLLGMatrix_eq_explicitLLGRHS, explicitLLGRHS_eq_reordered,
    toEuclideanLin_canonicalLLGMatrix_eq_explicitLLGRHS, explicitLLGRHS_eq_reordered]
  have h1 : crossVec H x - crossVec H y = crossVec H (x - y) := (map_sub (crossVec H) x y).symm
  have h2 : crossVec (crossVec H x) x - crossVec (crossVec H y) y =
      crossVec (crossVec H (x - y)) x + crossVec (crossVec H y) (x - y) := by
    have ha : crossVec (crossVec H x) x - crossVec (crossVec H y) x =
        crossVec (crossVec H (x - y)) x := by
      rw [← LinearMap.sub_apply, ← map_sub crossVec, h1]
    have hb : crossVec (crossVec H y) x - crossVec (crossVec H y) y =
        crossVec (crossVec H y) (x - y) := (map_sub (crossVec (crossVec H y)) x y).symm
    rw [← ha, ← hb, sub_add_sub_cancel]
  rw [← h2, ← h1]
  module

private lemma lipschitzOnWith_canonicalLLG_closedBall (γ α : ℝ)
    (H : EuclideanSpace ℝ (Fin 3)) {R : ℝ} (hR : 0 ≤ R) :
    LipschitzOnWith
      (Real.toNNReal (|llgBeta γ α| * ‖H‖ + |α * llgBeta γ α| * (2 * ‖H‖ * R)))
      (fun m ↦ (canonicalLLGMatrix γ α H m).toEuclideanLin m)
      (Metric.closedBall 0 R) := by
  rw [lipschitzOnWith_iff_norm_sub_le]
  intro x hx y hy
  have hxR : ‖x‖ ≤ R := mem_closedBall_zero_iff.mp hx
  have hyR : ‖y‖ ≤ R := mem_closedBall_zero_iff.mp hy
  set β := llgBeta γ α
  set κ := α * β
  have hK_nonneg : 0 ≤ |β| * ‖H‖ + |κ| * (2 * ‖H‖ * R) := by positivity
  rw [Real.coe_toNNReal _ hK_nonneg, canonicalLLG_rhs_sub]
  have hterm1 : ‖crossVec H (x - y)‖ ≤ ‖H‖ * ‖x - y‖ := norm_crossVec_le H (x - y)
  have hterm2a : ‖crossVec (crossVec H (x - y)) x‖ ≤ ‖H‖ * R * ‖x - y‖ := by
    calc ‖crossVec (crossVec H (x - y)) x‖
        ≤ ‖crossVec H (x - y)‖ * ‖x‖ := norm_crossVec_le _ x
      _ ≤ (‖H‖ * ‖x - y‖) * R :=
          mul_le_mul hterm1 hxR (norm_nonneg x) (by positivity)
      _ = ‖H‖ * R * ‖x - y‖ := by ring
  have hterm2b : ‖crossVec (crossVec H y) (x - y)‖ ≤ ‖H‖ * R * ‖x - y‖ := by
    calc ‖crossVec (crossVec H y) (x - y)‖
        ≤ ‖crossVec H y‖ * ‖x - y‖ := norm_crossVec_le _ (x - y)
      _ ≤ (‖H‖ * ‖y‖) * ‖x - y‖ :=
          mul_le_mul_of_nonneg_right (norm_crossVec_le H y) (norm_nonneg _)
      _ ≤ (‖H‖ * R) * ‖x - y‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hyR (norm_nonneg H)) (norm_nonneg _)
      _ = ‖H‖ * R * ‖x - y‖ := by ring
  have hterm2 :
      ‖crossVec (crossVec H (x - y)) x + crossVec (crossVec H y) (x - y)‖ ≤
        ‖H‖ * R * ‖x - y‖ + ‖H‖ * R * ‖x - y‖ :=
    (norm_add_le _ _).trans (add_le_add hterm2a hterm2b)
  calc ‖β • crossVec H (x - y) -
          κ • (crossVec (crossVec H (x - y)) x + crossVec (crossVec H y) (x - y))‖
      ≤ ‖β • crossVec H (x - y)‖ +
          ‖κ • (crossVec (crossVec H (x - y)) x + crossVec (crossVec H y) (x - y))‖ :=
        norm_sub_le _ _
    _ = |β| * ‖crossVec H (x - y)‖ +
          |κ| * ‖crossVec (crossVec H (x - y)) x + crossVec (crossVec H y) (x - y)‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ |β| * (‖H‖ * ‖x - y‖) + |κ| * (‖H‖ * R * ‖x - y‖ + ‖H‖ * R * ‖x - y‖) := by
        gcongr
    _ = (|β| * ‖H‖ + |κ| * (2 * ‖H‖ * R)) * ‖x - y‖ := by ring

/-- Global ODE uniqueness for differentiable trajectories of the canonical LLG equation
$\partial_t \bm{m}(t) = \bm{W}(\bm{m}(t), \bm{H}) \bm{m}(t)$ under a constant effective field
$\bm{H}$: any two solutions agreeing at $t_0 \in \mathbb{R}$ coincide everywhere on $\mathbb{R}$. -/
theorem eq_of_hasDerivAt_canonicalLLG {γ α : ℝ} {H : EuclideanSpace ℝ (Fin 3)}
    {m₁ m₂ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h₁ : ∀ t, HasDerivAt m₁ ((canonicalLLGMatrix γ α H (m₁ t)).toEuclideanLin (m₁ t)) t)
    (h₂ : ∀ t, HasDerivAt m₂ ((canonicalLLGMatrix γ α H (m₂ t)).toEuclideanLin (m₂ t)) t)
    {t₀ : ℝ} (ht₀ : m₁ t₀ = m₂ t₀) (t : ℝ) : m₁ t = m₂ t := by
  let v : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun _ m ↦ (canonicalLLGMatrix γ α H m).toEuclideanLin m
  let R : ℝ := ‖m₁ t₀‖ + 1
  let s : ℝ → Set (EuclideanSpace ℝ (Fin 3)) := fun _ ↦ Metric.closedBall 0 R
  have hR : 0 ≤ R := by positivity
  have hv : ∀ t', LipschitzOnWith
      (Real.toNNReal (|llgBeta γ α| * ‖H‖ + |α * llgBeta γ α| * (2 * ‖H‖ * R)))
      (v t') (s t') :=
    fun _ ↦ lipschitzOnWith_canonicalLLG_closedBall γ α H hR
  have hm₁_mem : ∀ s', m₁ s' ∈ s s' := fun s' ↦ by
    rw [mem_closedBall_zero_iff,
      norm_eq_norm_zero_of_hasDerivAt_canonicalLLG γ α h₁ s',
      ← norm_eq_norm_zero_of_hasDerivAt_canonicalLLG γ α h₁ t₀]
    linarith
  have hm₂_mem : ∀ s', m₂ s' ∈ s s' := fun s' ↦ by
    rw [mem_closedBall_zero_iff,
      norm_eq_norm_zero_of_hasDerivAt_canonicalLLG γ α h₂ s',
      ← norm_eq_norm_zero_of_hasDerivAt_canonicalLLG γ α h₂ t₀, ← ht₀]
    linarith
  exact congrFun
    (ODE_solution_unique_univ hv (fun s' ↦ ⟨h₁ s', hm₁_mem s'⟩)
      (fun s' ↦ ⟨h₂ s', hm₂_mem s'⟩) ht₀) t

/-- Global uniqueness of the analytical damped-precession trajectory `dampedPrecessionSol`: any
differentiable trajectory $\bm{m} : \mathbb{R} \to \mathbb{R}^3$ of the canonical LLG equation under
uniform field $H_3 \bm{a}_3$ with $\bm{m}(0) = \bm{a}_1 = [1, 0, 0]^T$ coincides with
`dampedPrecessionSol γ α H₃` for all $t \in \mathbb{R}$. -/
theorem eq_dampedPrecessionSol_of_hasDerivAt {γ α H₃ : ℝ}
    {m : ℝ → EuclideanSpace ℝ (Fin 3)} (hm0 : m 0 = anisoAxis 0)
    (hd : ∀ t, HasDerivAt m
      ((canonicalLLGMatrix γ α (H₃ • anisoAxis 2) (m t)).toEuclideanLin (m t)) t)
    (t : ℝ) : m t = dampedPrecessionSol γ α H₃ t :=
  eq_of_hasDerivAt_canonicalLLG hd (hasDerivAt_dampedPrecessionSol γ α H₃)
    (hm0.trans (dampedPrecessionSol_zero γ α H₃).symm) t

end Papers.arxiv_2601_16122
