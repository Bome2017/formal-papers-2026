module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Castillo, P. -C. Hang, "Equal-Phase
   Monotonicity for Weighted Jacobi-Radau Functions and Jacobi Lebesgue Constants",
   arXiv:2609.13030, https://arxiv.org/abs/2609.13030. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_13030/README.md.
-/

public import Papers.arxiv_2609_13030.Defs

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Analysis.Calculus.Taylor.Basic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.HalfAngle

/-!
# Angular Jacobi–Radau Functions and Endpoint Asymptotic Expansions

Formalizes the angular transformation and endpoint asymptotic expansions in Section 2 of
K. Castillo and P.-C. Hang, *Equal-Phase Monotonicity for Weighted Jacobi--Radau Functions and
Jacobi Lebesgue Constants* (`arXiv:2609.13030`).

## Main declarations

* Angular transformation and ODE: `Papers.arxiv_2609_13030.radauAngular_even`,
  `Papers.arxiv_2609_13030.contDiffOn_radauAngular`,
  `Papers.arxiv_2609_13030.hasDerivAt_radauAngular`,
  `Papers.arxiv_2609_13030.hasDerivAt_deriv_radauAngular`,
  `Papers.arxiv_2609_13030.radauDamping_mul_deriv_radauAngular`,
  `Papers.arxiv_2609_13030.radauAngular_ode`.
* Left- and right-endpoint Taylor/asymptotic expansions:
  `Papers.arxiv_2609_13030.radauAngular_zero`,
  `Papers.arxiv_2609_13030.deriv_radauAngular_zero`,
  `Papers.arxiv_2609_13030.iteratedDeriv_two_radauAngular_zero`,
  `Papers.arxiv_2609_13030.iteratedDeriv_three_radauAngular_zero`,
  `Papers.arxiv_2609_13030.isBigO_radauAngular_zero`,
  `Papers.arxiv_2609_13030.isBigO_deriv_radauAngular_zero`,
  `Papers.arxiv_2609_13030.isBigO_radauAngular_pi_sub`,
  `Papers.arxiv_2609_13030.isBigO_deriv_radauAngular_pi_sub`.

## Source correspondence

* `JacobiLebesgue.tex` (Section 2):
  - `\eqref{eq:angular-derivatives}`, `\eqref{eq:angular-equation}`, `\eqref{eq:H-definition}`:
    `radauAngular_even`, `contDiffOn_radauAngular`, `hasDerivAt_radauAngular`,
    `hasDerivAt_deriv_radauAngular`, `radauDamping_mul_deriv_radauAngular`, `radauAngular_ode`.
  - `\eqref{eq:left-expansion}`: `radauAngular_zero`, `deriv_radauAngular_zero`,
    `iteratedDeriv_two_radauAngular_zero`, `iteratedDeriv_three_radauAngular_zero`,
    `isBigO_radauAngular_zero`, `isBigO_deriv_radauAngular_zero`.
  - `\eqref{eq:right-constants}`, `\eqref{eq:right-expansion}`: `isBigO_radauAngular_pi_sub`,
    `isBigO_deriv_radauAngular_pi_sub`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_13030

open Asymptotics Filter Finset MeasureTheory Polynomial Real Set
open scoped ContDiff Nat Topology

section AngularAndExpansions

/-- Even symmetry `radauAngular β m (-θ) = radauAngular β m θ`. -/
theorem radauAngular_even (β : ℝ) (m : ℕ) (θ : ℝ) :
    radauAngular β m (-θ) = radauAngular β m θ := by
  simp [radauAngular_def, Real.cos_neg]

/-- Smoothness (`C^ω`, hence `C^∞`) of `radauAngular β m` on `(-π, π)`. -/
theorem contDiffOn_radauAngular (β : ℝ) (m : ℕ) :
    ContDiffOn ℝ ⊤ (radauAngular β m) (Set.Ioo (-Real.pi) Real.pi) := by
  refine (contDiffOn_jacobiRadau β m).comp Real.contDiff_cos.contDiffOn fun θ hθ ↦ ?_
  have hpos := TauCeti.one_add_cos_pos hθ.1 hθ.2
  exact Set.mem_Ioi.mpr (by linarith)

/-- First derivative of `radauAngular β m` on `(-π, π)`:
`HasDerivAt (radauAngular β m) (-deriv (jacobiRadau β m) (cos θ) * sin θ) θ`. -/
theorem hasDerivAt_radauAngular (β : ℝ) (m : ℕ) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi) :
    HasDerivAt (radauAngular β m) (-deriv (jacobiRadau β m) (Real.cos θ) * Real.sin θ) θ := by
  have hcos : Real.cos θ ∈ Set.Ioi (-1 : ℝ) := by
    have hpos := TauCeti.one_add_cos_pos hθ.1 hθ.2
    exact Set.mem_Ioi.mpr (by linarith)
  have hdiff : DifferentiableAt ℝ (jacobiRadau β m) (Real.cos θ) :=
    ((contDiffOn_jacobiRadau β m _ hcos).contDiffAt (isOpen_Ioi.mem_nhds hcos)).differentiableAt
      (by simp)
  refine (hdiff.hasDerivAt.comp θ (Real.hasDerivAt_cos θ)).congr_deriv ?_
  ring

/-- Second derivative of `radauAngular β m` on `(-π, π)`:
`HasDerivAt (deriv (radauAngular β m)) (-deriv Q (cos θ) * cos θ + Q''(cos θ) * sin^2 θ) θ`. -/
theorem hasDerivAt_deriv_radauAngular (β : ℝ) (m : ℕ) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi) :
    HasDerivAt (deriv (radauAngular β m))
      (-deriv (jacobiRadau β m) (Real.cos θ) * Real.cos θ +
        iteratedDeriv 2 (jacobiRadau β m) (Real.cos θ) * Real.sin θ ^ 2) θ := by
  have hev : deriv (radauAngular β m) =ᶠ[𝓝 θ]
      fun t ↦ -deriv (jacobiRadau β m) (Real.cos t) * Real.sin t := by
    filter_upwards [isOpen_Ioo.mem_nhds hθ] with t ht
    exact (hasDerivAt_radauAngular β m ht).deriv
  have hcos : Real.cos θ ∈ Set.Ioi (-1 : ℝ) := by
    have hpos := TauCeti.one_add_cos_pos hθ.1 hθ.2
    exact Set.mem_Ioi.mpr (by linarith)
  have hd_cont : ContDiffOn ℝ ⊤ (deriv (jacobiRadau β m)) (Set.Ioi (-1 : ℝ)) :=
    (contDiffOn_jacobiRadau β m).deriv_of_isOpen isOpen_Ioi le_top
  have hd_diff : DifferentiableAt ℝ (deriv (jacobiRadau β m)) (Real.cos θ) :=
    ((hd_cont _ hcos).contDiffAt (isOpen_Ioi.mem_nhds hcos)).differentiableAt (by simp)
  have hd_comp : HasDerivAt (fun t ↦ deriv (jacobiRadau β m) (Real.cos t))
      (iteratedDeriv 2 (jacobiRadau β m) (Real.cos θ) * (-Real.sin θ)) θ := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact hd_diff.hasDerivAt.comp θ (Real.hasDerivAt_cos θ)
  refine ((hd_comp.neg.mul (Real.hasDerivAt_sin θ)).congr_deriv ?_).congr_of_eventuallyEq hev
  simp only [Pi.neg_apply]
  ring

/-- Smooth representation of the damping-velocity product on `(0, π)`:
`radauDamping β θ * deriv (radauAngular β m) θ =`
`-(β + 1 - β * cos θ) * deriv (jacobiRadau β m) (cos θ)`. -/
theorem radauDamping_mul_deriv_radauAngular (β : ℝ) (m : ℕ) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    radauDamping β θ * deriv (radauAngular β m) θ =
      -(β + 1 - β * Real.cos θ) * deriv (jacobiRadau β m) (Real.cos θ) := by
  have hθ' : θ ∈ Set.Ioo (-Real.pi) Real.pi := ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  have hsin : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
  rw [radauDamping_def, (hasDerivAt_radauAngular β m hθ').deriv]
  field_simp [hsin]

/-- **Angular Jacobi–Radau differential equation** on `(0, π)`:
`Y_m''(θ) + H_β(θ) Y_m'(θ) + ω_m^2 Y_m(θ) = 0`. -/
theorem radauAngular_ode {β : ℝ} (hβ : -1 < β) {m : ℕ} (hm : 1 ≤ m) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    iteratedDeriv 2 (radauAngular β m) θ +
      radauDamping β θ * deriv (radauAngular β m) θ +
      radauFreq β m ^ 2 * radauAngular β m θ = 0 := by
  have hθ' : θ ∈ Set.Ioo (-Real.pi) Real.pi := ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  have hcos : -1 < Real.cos θ := by
    have hpos := TauCeti.one_add_cos_pos hθ'.1 hθ'.2
    linarith
  have hY'' : iteratedDeriv 2 (radauAngular β m) θ =
      -deriv (jacobiRadau β m) (Real.cos θ) * Real.cos θ +
        iteratedDeriv 2 (jacobiRadau β m) (Real.cos θ) * Real.sin θ ^ 2 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (hasDerivAt_deriv_radauAngular β m hθ').deriv
  have hsin2 : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := Real.sin_sq θ
  have hode := jacobiRadau_ode hβ hm hcos
  rw [hY'', radauDamping_mul_deriv_radauAngular β m hθ, radauAngular_def, hsin2]
  linear_combination hode

/-- Left-endpoint value `radauAngular β m 0 = 1`. -/
@[simp]
theorem radauAngular_zero (β : ℝ) (m : ℕ) : radauAngular β m 0 = 1 := by
  simp [radauAngular_def]

/-- Left-endpoint first derivative `deriv (radauAngular β m) 0 = 0`. -/
@[simp]
theorem deriv_radauAngular_zero (β : ℝ) (m : ℕ) : deriv (radauAngular β m) 0 = 0 := by
  have h0 : (0 : ℝ) ∈ Set.Ioo (-Real.pi) Real.pi := ⟨neg_lt_zero.mpr Real.pi_pos, Real.pi_pos⟩
  rw [(hasDerivAt_radauAngular β m h0).deriv, Real.sin_zero, mul_zero]

/-- Left-endpoint second derivative `iteratedDeriv 2 (radauAngular β m) 0 = -radauFreq β m ^ 2 / 2`
for `-1 < β` and `1 ≤ m`. -/
theorem iteratedDeriv_two_radauAngular_zero {β : ℝ} (hβ : -1 < β) {m : ℕ} (hm : 1 ≤ m) :
    iteratedDeriv 2 (radauAngular β m) 0 = -(radauFreq β m) ^ 2 / 2 := by
  have h0 : (0 : ℝ) ∈ Set.Ioo (-Real.pi) Real.pi := ⟨neg_lt_zero.mpr Real.pi_pos, Real.pi_pos⟩
  rw [iteratedDeriv_succ, iteratedDeriv_one, (hasDerivAt_deriv_radauAngular β m h0).deriv,
    Real.cos_zero, Real.sin_zero, zero_pow two_ne_zero, mul_zero, add_zero, mul_one,
    deriv_jacobiRadau_one hβ hm]
  ring

/-- Left-endpoint third derivative `iteratedDeriv 3 (radauAngular β m) 0 = 0` by evenness. -/
@[simp]
theorem iteratedDeriv_three_radauAngular_zero (β : ℝ) (m : ℕ) :
    iteratedDeriv 3 (radauAngular β m) 0 = 0 := by
  have hcomp := iteratedDeriv_comp_neg 3 (radauAngular β m) 0
  have heven : (fun θ ↦ radauAngular β m (-θ)) = radauAngular β m :=
    funext (radauAngular_even β m)
  rw [heven, neg_zero, smul_eq_mul] at hcomp
  linarith

private lemma taylorWithinEval_three_radauAngular {β : ℝ} (hβ : -1 < β) {m : ℕ} (hm : 1 ≤ m)
    (θ : ℝ) :
    taylorWithinEval (radauAngular β m) 3 Set.univ 0 θ = 1 - radauFreq β m ^ 2 / 4 * θ ^ 2 := by
  rw [taylorWithinEval_succ, taylorWithinEval_succ, taylorWithinEval_succ,
    taylor_within_zero_eval]
  simp only [iteratedDerivWithin_univ, sub_zero, iteratedDeriv_two_radauAngular_zero hβ hm,
    smul_eq_mul]
  rw [radauAngular_zero, show (0 : ℕ) + 1 = 1 by rfl, iteratedDeriv_one,
    deriv_radauAngular_zero, show (2 : ℕ) + 1 = 3 by rfl, iteratedDeriv_three_radauAngular_zero]
  norm_num [Nat.factorial]
  ring

private lemma taylorWithinEval_two_deriv_radauAngular {β : ℝ} (hβ : -1 < β) {m : ℕ} (hm : 1 ≤ m)
    (θ : ℝ) :
    taylorWithinEval (deriv (radauAngular β m)) 2 Set.univ 0 θ = -radauFreq β m ^ 2 / 2 * θ := by
  rw [taylorWithinEval_succ, taylorWithinEval_succ, taylor_within_zero_eval]
  simp only [iteratedDerivWithin_univ, deriv_radauAngular_zero, sub_zero, ← iteratedDeriv_succ',
    iteratedDeriv_two_radauAngular_zero hβ hm, smul_eq_mul]
  rw [show (1 : ℕ) + 1 + 1 = 3 by rfl, iteratedDeriv_three_radauAngular_zero]
  norm_num [Nat.factorial]
  ring

private lemma isBigO_sub_taylorWithinEval_nhdsGT_zero {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ⊤ f (Set.Ioo (-Real.pi) Real.pi)) (n : ℕ) :
    (fun θ ↦ f θ - taylorWithinEval f n Set.univ 0 θ) =O[𝓝[>] 0] (fun θ ↦ θ ^ (n + 1)) := by
  have hsub : Set.Icc (-1 : ℝ) 1 ⊆ Set.Ioo (-Real.pi) Real.pi := by
    intro t ht
    exact ⟨by linarith [ht.1, Real.two_le_pi], by linarith [ht.2, Real.two_le_pi]⟩
  have hf_n : ContDiffOn ℝ (n + 1) f (Set.Ioo (-Real.pi) Real.pi) := hf.of_le le_top
  have hcont : ContinuousOn (iteratedDeriv (n + 1) f) (Set.Icc (-1 : ℝ) 1) := by
    have h' : ContinuousOn (iteratedDerivWithin (n + 1) f (Set.Ioo (-Real.pi) Real.pi))
        (Set.Ioo (-Real.pi) Real.pi) :=
      hf_n.continuousOn_iteratedDerivWithin (by rfl) isOpen_Ioo.uniqueDiffOn
    refine (h'.mono hsub).congr fun t ht ↦ ?_
    exact (iteratedDerivWithin_eq_iteratedDeriv isOpen_Ioo.uniqueDiffOn
      ((hf _ (hsub ht)).contDiffAt (isOpen_Ioo.mem_nhds (hsub ht)) |>.of_le le_top)
      (hsub ht)).symm
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine isBigO_iff.mpr ⟨max M 0 / ((n + 1)! : ℝ), ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with θ hθ
  have h01 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hθ1 : θ ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hθ.1], hθ.2.le⟩
  have hrem := TauCeti.abs_sub_taylorWithinEval_le (f := f) (n := n) (M := max M 0)
    (x₀ := 0) (x := θ)
    (fun t ht ↦ ((hf _ (hsub (Set.uIcc_subset_Icc h01 hθ1 ht))).contDiffAt
      (isOpen_Ioo.mem_nhds (hsub (Set.uIcc_subset_Icc h01 hθ1 ht)))).of_le le_top)
    (fun t ht ↦ by
      have htIcc : t ∈ Set.Icc (-1 : ℝ) 1 :=
        Set.uIcc_subset_Icc h01 hθ1 (Set.uIoo_subset_uIcc_self ht)
      have hMt : |iteratedDeriv (n + 1) f t| ≤ M := by
        simpa [Real.norm_eq_abs] using hM t htIcc
      exact hMt.trans (le_max_left M 0))
  rw [sub_zero, abs_of_pos hθ.1] at hrem
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hθ.1 (n + 1))]
  calc |f θ - taylorWithinEval f n Set.univ 0 θ|
      ≤ max M 0 * θ ^ (n + 1) / ((n + 1)! : ℝ) := hrem
    _ = max M 0 / ((n + 1)! : ℝ) * θ ^ (n + 1) := by ring

/-- Left-endpoint Taylor expansion of `radauAngular β m`:
`Y_m(θ) = 1 - (ω_m^2 / 4) θ^2 + O(θ^4)` as `θ → 0⁺`. -/
theorem isBigO_radauAngular_zero {β : ℝ} (hβ : -1 < β) {m : ℕ} (hm : 1 ≤ m) :
    (fun θ ↦ radauAngular β m θ - (1 - radauFreq β m ^ 2 / 4 * θ ^ 2)) =O[𝓝[>] 0]
      (fun θ ↦ θ ^ 4) := by
  simpa only [taylorWithinEval_three_radauAngular hβ hm] using
    isBigO_sub_taylorWithinEval_nhdsGT_zero (contDiffOn_radauAngular β m) 3

/-- Left-endpoint Taylor expansion of `deriv (radauAngular β m)`:
`Y_m'(θ) = -(ω_m^2 / 2) θ + O(θ^3)` as `θ → 0⁺`. -/
theorem isBigO_deriv_radauAngular_zero {β : ℝ} (hβ : -1 < β) {m : ℕ} (hm : 1 ≤ m) :
    (fun θ ↦ deriv (radauAngular β m) θ - (-radauFreq β m ^ 2 / 2 * θ)) =O[𝓝[>] 0]
      (fun θ ↦ θ ^ 3) := by
  have hd_smooth : ContDiffOn ℝ ⊤ (deriv (radauAngular β m)) (Set.Ioo (-Real.pi) Real.pi) :=
    (contDiffOn_radauAngular β m).deriv_of_isOpen isOpen_Ioo le_top
  simpa only [taylorWithinEval_two_deriv_radauAngular hβ hm] using
    isBigO_sub_taylorWithinEval_nhdsGT_zero hd_smooth 2

private lemma one_sub_cos_eq_two_mul_sin_half_sq (ε : ℝ) :
    1 - Real.cos ε = 2 * Real.sin (ε / 2) ^ 2 := by
  have hcos : Real.cos ε = 1 - 2 * Real.sin (ε / 2) ^ 2 := by
    have h2 := Real.cos_two_mul (ε / 2)
    rw [show 2 * (ε / 2) = ε by ring] at h2
    linarith [Real.sin_sq_add_cos_sq (ε / 2)]
  linarith

private lemma isBigO_sin_half_div_rpow_sub_one (r : ℝ) :
    (fun ε : ℝ ↦ (Real.sin (ε / 2) / (ε / 2)) ^ r - 1) =O[𝓝[>] 0] (fun ε ↦ ε ^ 2) := by
  have hsin_tay : (fun x : ℝ ↦ Real.sin x - x) =O[𝓝[>] 0] (fun x ↦ x ^ 3) := by
    have h0 := isBigO_sub_taylorWithinEval_nhdsGT_zero Real.contDiff_sin.contDiffOn 2
    have htay : ∀ x : ℝ, taylorWithinEval Real.sin 2 Set.univ 0 x = x := by
      intro x
      rw [taylorWithinEval_succ, taylorWithinEval_succ, taylor_within_zero_eval]
      simp only [iteratedDerivWithin_univ, iteratedDeriv_zero, Real.sin_zero, sub_zero,
        Real.deriv_sin, Real.cos_zero, iteratedDeriv_succ, Real.deriv_cos, neg_zero, smul_eq_mul]
      ring
    simpa only [htay] using h0
  have hhalf_tend : Tendsto (fun ε : ℝ ↦ ε / 2) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using (continuous_id.div_const 2).tendsto (0 : ℝ) |>.mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun _ hε ↦ half_pos hε)⟩
  have hsin_half : (fun ε : ℝ ↦ Real.sin (ε / 2) - ε / 2) =O[𝓝[>] 0] (fun ε ↦ ε ^ 3) := by
    refine (hsin_tay.comp_tendsto hhalf_tend).trans ?_
    refine isBigO_iff.mpr ⟨(1 / 8 : ℝ), ?_⟩
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε' : 0 < ε := Set.mem_Ioi.mp hε
    dsimp only [Function.comp_def]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, div_pow,
      abs_of_pos (by positivity : 0 < ε ^ 3 / 2 ^ 3), abs_of_pos (pow_pos hε' 3)]
    linarith
  have hdiv : (fun ε : ℝ ↦ Real.sin (ε / 2) / (ε / 2) - 1) =O[𝓝[>] 0] (fun ε ↦ ε ^ 2) := by
    have hinv : (fun ε : ℝ ↦ (ε / 2)⁻¹) =O[𝓝[>] 0] (fun ε ↦ ε⁻¹) := by
      refine isBigO_iff.mpr ⟨2, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε' : 0 < ε := Set.mem_Ioi.mp hε
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_inv, abs_of_pos (half_pos hε'),
        abs_of_pos hε']
      field_simp [hε'.ne']
      norm_num
    have hprod := hsin_half.mul hinv
    refine hprod.congr' ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε2 : ε / 2 ≠ 0 := (half_pos (Set.mem_Ioi.mp hε)).ne'
      rw [sub_mul, mul_inv_cancel₀ hε2, ← div_eq_mul_inv]
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε' : ε ≠ 0 := (Set.mem_Ioi.mp hε).ne'
      field_simp [hε']
  have hrpow : (fun u : ℝ ↦ u ^ r - 1) =O[𝓝 1] (fun u ↦ u - 1) := by
    simpa using (Real.hasDerivAt_rpow_const (p := r) (Or.inl one_ne_zero)).isBigO_sub
  have hu_tend : Tendsto (fun ε : ℝ ↦ Real.sin (ε / 2) / (ε / 2)) (𝓝[>] 0) (𝓝 1) := by
    have h0 : Tendsto (fun ε : ℝ ↦ Real.sin (ε / 2) / (ε / 2) - 1) (𝓝[>] 0) (𝓝 0) :=
      hdiv.trans_tendsto (by
        simpa using ((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
    simpa using (h0.add_const 1)
  exact (hrpow.comp_tendsto hu_tend).trans hdiv

private lemma isBigO_eval_neg_cos_sub (P : ℝ[X]) :
    (fun ε : ℝ ↦ P.eval (-Real.cos ε) - P.eval (-1)) =O[𝓝[>] 0] (fun ε ↦ ε ^ 2) := by
  have hcos : (fun ε : ℝ ↦ -Real.cos ε - (-1)) =O[𝓝 0] (fun ε ↦ ε ^ 2) := by
    refine isBigO_iff.mpr ⟨1 / 2, ?_⟩
    refine Eventually.of_forall fun ε ↦ ?_
    rw [show -Real.cos ε - (-1 : ℝ) = 1 - Real.cos ε by ring, one_sub_cos_eq_two_mul_sin_half_sq,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      abs_of_nonneg (sq_nonneg ε)]
    have hsin : |Real.sin (ε / 2)| ≤ |ε / 2| := Real.abs_sin_le_abs
    have hsq : Real.sin (ε / 2) ^ 2 ≤ (ε / 2) ^ 2 := by
      have hp := pow_le_pow_left₀ (abs_nonneg _) hsin 2
      simpa only [sq_abs] using hp
    linarith
  have hP : (fun x : ℝ ↦ P.eval x - P.eval (-1)) =O[𝓝 (-1)] (fun x ↦ x - (-1)) :=
    (P.hasDerivAt (-1)).isBigO_sub
  have htend : Tendsto (fun ε : ℝ ↦ -Real.cos ε) (𝓝 0) (𝓝 (-1)) := by
    simpa using (Real.continuous_cos.tendsto (0 : ℝ)).neg
  exact ((hP.comp_tendsto htend).trans hcos).mono nhdsWithin_le_nhds

private lemma isBigO_cos_half_sub_one :
    (fun ε : ℝ ↦ Real.cos (ε / 2) - 1) =O[𝓝[>] 0] (fun ε ↦ ε ^ 2) := by
  refine (isBigO_iff.mpr ⟨1 / 8, Eventually.of_forall fun ε ↦ ?_⟩).mono nhdsWithin_le_nhds
  rw [show Real.cos (ε / 2) - 1 = -(1 - Real.cos (ε / 2)) by ring,
    one_sub_cos_eq_two_mul_sin_half_sq, Real.norm_eq_abs, abs_neg,
    abs_of_nonneg (by positivity), Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ε)]
  have hsin : |Real.sin (ε / 2 / 2)| ≤ |ε / 2 / 2| := Real.abs_sin_le_abs
  have hsq : Real.sin (ε / 2 / 2) ^ 2 ≤ (ε / 2 / 2) ^ 2 := by
    have hp := pow_le_pow_left₀ (abs_nonneg _) hsin 2
    simpa only [sq_abs] using hp
  linarith

private lemma isBigO_mul_sub_const {l : Filter ℝ} {A B : ℝ → ℝ} {A₀ B₀ : ℝ} {g : ℝ → ℝ}
    (hA : (fun ε ↦ A ε - A₀) =O[l] g) (hB : (fun ε ↦ B ε - B₀) =O[l] g)
    (hg1 : g =O[l] fun _ ↦ (1 : ℝ)) :
    (fun ε ↦ A ε * B ε - A₀ * B₀) =O[l] g := by
  have hB1 : B =O[l] fun _ ↦ (1 : ℝ) := by
    have hconst : (fun _ : ℝ ↦ B₀) =O[l] fun _ ↦ (1 : ℝ) := by
      simpa using (isBigO_refl (fun _ : ℝ ↦ (1 : ℝ)) l).const_mul_left B₀
    have hsum := (hB.trans hg1).add hconst
    simpa [sub_add_cancel] using hsum
  have h1 : (fun ε ↦ (A ε - A₀) * B ε) =O[l] g := by simpa using hA.mul hB1
  have h2 : (fun ε ↦ A₀ * (B ε - B₀)) =O[l] g := hB.const_mul_left A₀
  have hsum := h1.add h2
  refine hsum.congr_left fun ε ↦ ?_
  ring

private lemma isBigO_sq_one_nhdsGT_zero :
    (fun ε : ℝ ↦ ε ^ 2) =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ)) := by
  refine isBigO_iff.mpr ⟨1, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with ε hθ
  rw [Real.norm_eq_abs, norm_one, mul_one, abs_of_pos (pow_pos hθ.1 2)]
  nlinarith [hθ.1, hθ.2]

private lemma isBigO_rpow_mul_sub_of_sub {r c : ℝ} {f : ℝ → ℝ}
    (hf : (fun ε ↦ f ε - c) =O[𝓝[>] 0] (fun ε ↦ ε ^ 2)) :
    (fun ε ↦ ε ^ r * f ε - c * ε ^ r) =O[𝓝[>] 0] (fun ε ↦ ε ^ (r + 2)) := by
  have h := (isBigO_refl (fun ε : ℝ ↦ ε ^ r) (𝓝[>] 0)).mul hf
  refine h.congr' (Eventually.of_forall fun ε ↦ by ring) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [show r + 2 = r + ((2 : ℕ) : ℝ) by norm_num, Real.rpow_add hε, Real.rpow_natCast]

private lemma sin_half_rpow_eq {ε : ℝ} (hε : ε ∈ Set.Ioo 0 Real.pi) (r : ℝ) :
    Real.sin (ε / 2) ^ r = ε ^ r * (2 ^ (-r) * (Real.sin (ε / 2) / (ε / 2)) ^ r) := by
  have hsin_pos : 0 < Real.sin (ε / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (half_pos hε.1) (by linarith [hε.2, Real.pi_pos])
  have hε2_pos : 0 < ε / 2 := half_pos hε.1
  have hdiv_pos : 0 ≤ Real.sin (ε / 2) / (ε / 2) := (div_pos hsin_pos hε2_pos).le
  have hsin_eq : Real.sin (ε / 2) = (ε / 2) * (Real.sin (ε / 2) / (ε / 2)) := by
    rw [mul_div_cancel₀ _ hε2_pos.ne']
  have hhalf : (ε / 2) ^ r = ε ^ r * (2 : ℝ)⁻¹ ^ r := by
    rw [div_eq_mul_inv, Real.mul_rpow hε.1.le (by positivity : (0 : ℝ) ≤ 2⁻¹)]
  have h2inv : (2 : ℝ)⁻¹ ^ r = 2 ^ (-r) := by
    rw [Real.inv_rpow two_pos.le, ← Real.rpow_neg two_pos.le]
  conv_lhs => rw [hsin_eq]
  rw [Real.mul_rpow hε2_pos.le hdiv_pos, hhalf, h2inv]
  ring

/-- Right-endpoint asymptotic expansion of `radauAngular β m`:
`Y_m(π - ε) = C_{m, β} ε^ρ + O(ε^{ρ + 2})` as `ε → 0⁺`. -/
theorem isBigO_radauAngular_pi_sub (β : ℝ) (m : ℕ) :
    (fun ε ↦ radauAngular β m (Real.pi - ε) - radauRightConst β m * ε ^ radauRho β)
      =O[𝓝[>] 0] (fun ε ↦ ε ^ (radauRho β + 2)) := by
  let P := Polynomial.jacobiPoly ℝ 0 (β + 1) (m - 1)
  let A : ℝ → ℝ := fun ε ↦ (Real.sin (ε / 2) / (ε / 2)) ^ radauRho β
  let B : ℝ → ℝ := fun ε ↦ P.eval (-Real.cos ε)
  have hA : (fun ε ↦ A ε - 1) =O[𝓝[>] 0] (fun ε ↦ ε ^ 2) :=
    isBigO_sin_half_div_rpow_sub_one (radauRho β)
  have hB : (fun ε ↦ B ε - P.eval (-1)) =O[𝓝[>] 0] (fun ε ↦ ε ^ 2) :=
    isBigO_eval_neg_cos_sub P
  have hAB : (fun ε ↦ 2 ^ (-radauRho β) * (A ε * B ε) - 2 ^ (-radauRho β) * (1 * P.eval (-1)))
      =O[𝓝[>] 0] (fun ε ↦ ε ^ 2) := by
    have hmul := (isBigO_mul_sub_const hA hB isBigO_sq_one_nhdsGT_zero).const_mul_left
      (2 ^ (-radauRho β))
    refine hmul.congr_left fun ε ↦ ?_
    ring
  have hconst : 2 ^ (-radauRho β) * (1 * P.eval (-1)) = radauRightConst β m := by
    rw [one_mul, radauRightConst_def, Real.rpow_neg two_pos.le,
      show P.eval (-1) = (-1 : ℝ) ^ (m - 1) * Ring.choose (β + 1 + ((m - 1 : ℕ) : ℝ)) (m - 1) from
        Polynomial.eval_neg_one_jacobiPoly ℝ 0 (β + 1) (m - 1)]
    ring
  rw [hconst] at hAB
  refine (isBigO_rpow_mul_sub_of_sub hAB).congr' ?_ EventuallyEq.rfl
  filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with ε hε
  have hsin_pos : 0 < Real.sin (ε / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (half_pos hε.1) (by linarith [hε.2, Real.pi_pos])
  have hpow2 : 2 ^ (-β - 1) * (1 + Real.cos (Real.pi - ε)) ^ (β + 1) =
      (Real.sin (ε / 2)) ^ radauRho β := by
    rw [Real.cos_pi_sub, ← sub_eq_add_neg, one_sub_cos_eq_two_mul_sin_half_sq,
      Real.mul_rpow two_pos.le (sq_nonneg _), ← mul_assoc, ← Real.rpow_add two_pos,
      show (-β - 1) + (β + 1) = 0 by ring, Real.rpow_zero, one_mul,
      show Real.sin (ε / 2) ^ 2 = Real.sin (ε / 2) ^ (2 : ℝ) from (Real.rpow_two _).symm,
      ← Real.rpow_mul hsin_pos.le, show 2 * (β + 1) = radauRho β from (radauRho_def β).symm]
  have heq : radauAngular β m (Real.pi - ε) =
      ε ^ radauRho β * (2 ^ (-radauRho β) * (A ε * B ε)) := by
    rw [radauAngular_def, jacobiRadau_def, hpow2, Real.cos_pi_sub, sin_half_rpow_eq hε (radauRho β)]
    dsimp only [A, B, P]
    ring
  rw [heq]

/-- Right-endpoint asymptotic expansion of `deriv (radauAngular β m)` for `β : ℝ` and `1 ≤ m`:
`Y_m'(π - ε) = -ρ C_{m, β} ε^{ρ - 1} + O(ε^{ρ + 1})` as `ε → 0⁺`. -/
theorem isBigO_deriv_radauAngular_pi_sub (β : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    (fun ε ↦ deriv (radauAngular β m) (Real.pi - ε) -
        (-radauRho β * radauRightConst β m * ε ^ (radauRho β - 1)))
      =O[𝓝[>] 0] (fun ε ↦ ε ^ (radauRho β + 1)) := by
  let P1 := Polynomial.jacobiPoly ℝ 1 β (m - 1)
  let A : ℝ → ℝ := fun ε ↦ (Real.sin (ε / 2) / (ε / 2)) ^ (radauRho β - 1)
  let B : ℝ → ℝ := fun ε ↦ Real.cos (ε / 2) * P1.eval (-Real.cos ε)
  let K : ℝ := -((m : ℝ) + β) * 2 ^ (1 - radauRho β)
  have hA : (fun ε ↦ A ε - 1) =O[𝓝[>] 0] (fun ε ↦ ε ^ 2) :=
    isBigO_sin_half_div_rpow_sub_one (radauRho β - 1)
  have hB : (fun ε ↦ B ε - 1 * P1.eval (-1)) =O[𝓝[>] 0] (fun ε ↦ ε ^ 2) :=
    isBigO_mul_sub_const isBigO_cos_half_sub_one (isBigO_eval_neg_cos_sub P1)
      isBigO_sq_one_nhdsGT_zero
  have hAB : (fun ε ↦ K * (A ε * B ε) - K * (1 * (1 * P1.eval (-1))))
      =O[𝓝[>] 0] (fun ε ↦ ε ^ 2) := by
    have hmul := (isBigO_mul_sub_const hA hB isBigO_sq_one_nhdsGT_zero).const_mul_left K
    refine hmul.congr_left fun ε ↦ ?_
    ring
  have hconst : K * (1 * (1 * P1.eval (-1))) = -radauRho β * radauRightConst β m := by
    have hch_rel : (β + 1) * Ring.choose (β + 1 + ((m - 1 : ℕ) : ℝ)) (m - 1) =
        ((m : ℝ) + β) * Ring.choose (β + ((m - 1 : ℕ) : ℝ)) (m - 1) := by
      have hm1 : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
        rw [Nat.cast_sub hm, Nat.cast_one]; ring
      have h1 : β + 1 + ((m - 1 : ℕ) : ℝ) = β + (m : ℝ) := by rw [← hm1]; ring
      have h2 : β + (m : ℝ) - ((m - 1 : ℕ) : ℝ) = β + 1 := by rw [← hm1]; ring
      have hch' : Ring.choose (β + (m : ℝ)) (m - 1) * (β + 1) =
          (β + (m : ℝ)) * Ring.choose (β + (m : ℝ) - 1) (m - 1) := by
        have hstep := Ring.choose_smul_choose (β + (m : ℝ)) (show m - 1 ≤ m - 1 + 1 by omega)
        have hsm2 := Ring.choose_smul_choose (β + (m : ℝ)) (show 1 ≤ m - 1 + 1 by omega)
        rw [Nat.choose_succ_self_right, nsmul_eq_mul, Nat.add_sub_cancel_left,
          Ring.choose_one_right, h2] at hstep
        rw [Nat.choose_one_right, nsmul_eq_mul, Ring.choose_one_right, Nat.add_sub_cancel] at hsm2
        have hstep' : (((m - 1 : ℕ) + 1 : ℕ) : ℝ) * Ring.choose (β + (m : ℝ)) (m - 1 + 1) =
            Ring.choose (β + (m : ℝ)) (m - 1) * (β + 1) := by exact_mod_cast hstep
        have hsm2' : (((m - 1 : ℕ) + 1 : ℕ) : ℝ) * Ring.choose (β + (m : ℝ)) (m - 1 + 1) =
            (β + (m : ℝ)) * Ring.choose (β + (m : ℝ) - 1) (m - 1) := by exact_mod_cast hsm2
        linarith
      rw [h1, show (m : ℝ) + β = β + (m : ℝ) by ring,
        show β + ((m - 1 : ℕ) : ℝ) = β + (m : ℝ) - 1 by rw [← hm1]; ring]
      linarith
    have hP1 : P1.eval (-1) = (-1 : ℝ) ^ (m - 1) * Ring.choose (β + ((m - 1 : ℕ) : ℝ)) (m - 1) :=
      Polynomial.eval_neg_one_jacobiPoly ℝ 1 β (m - 1)
    have h2pow : (2 : ℝ) ^ (1 - radauRho β) = 2 / (2 : ℝ) ^ (radauRho β) := by
      rw [Real.rpow_sub two_pos, Real.rpow_one]
    dsimp only [K]
    rw [hP1, h2pow, radauRho_def, radauRightConst_def, radauRho_def]
    calc -((m : ℝ) + β) * (2 / (2 : ℝ) ^ (2 * (β + 1))) *
          (1 * (1 * ((-1 : ℝ) ^ (m - 1) * Ring.choose (β + ((m - 1 : ℕ) : ℝ)) (m - 1))))
        = -(2 * (-1 : ℝ) ^ (m - 1) * (((m : ℝ) + β) *
            Ring.choose (β + ((m - 1 : ℕ) : ℝ)) (m - 1))) / (2 : ℝ) ^ (2 * (β + 1)) := by ring
      _ = -(2 * (-1 : ℝ) ^ (m - 1) * ((β + 1) *
            Ring.choose (β + 1 + ((m - 1 : ℕ) : ℝ)) (m - 1))) / (2 : ℝ) ^ (2 * (β + 1)) := by
          rw [hch_rel]
      _ = _ := by ring
  rw [hconst] at hAB
  have hmul := isBigO_rpow_mul_sub_of_sub (r := radauRho β - 1) hAB
  rw [show radauRho β - 1 + 2 = radauRho β + 1 by ring] at hmul
  refine hmul.congr' ?_ EventuallyEq.rfl
  filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with ε hε
  have hpi_sub : Real.pi - ε ∈ Set.Ioo (-Real.pi) Real.pi :=
    ⟨by linarith [hε.2, Real.pi_pos], by linarith [hε.1]⟩
  have hcos_gt : -1 < Real.cos (Real.pi - ε) := by
    have hpos := TauCeti.one_add_cos_pos hpi_sub.1 hpi_sub.2
    linarith
  have hsin_pos : 0 < Real.sin (ε / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (half_pos hε.1) (by linarith [hε.2, Real.pi_pos])
  have hsin_dbl : Real.sin ε = 2 * Real.sin (ε / 2) * Real.cos (ε / 2) := by
    simpa [show 2 * (ε / 2) = ε by ring] using Real.sin_two_mul (ε / 2)
  have hpow : (1 - Real.cos ε) ^ β * Real.sin ε =
      2 ^ (β + 1) * Real.sin (ε / 2) ^ (radauRho β - 1) * Real.cos (ε / 2) := by
    rw [one_sub_cos_eq_two_mul_sin_half_sq, hsin_dbl, Real.mul_rpow two_pos.le (sq_nonneg _),
      show Real.sin (ε / 2) ^ 2 = Real.sin (ε / 2) ^ (2 : ℝ) from (Real.rpow_two _).symm,
      ← Real.rpow_mul hsin_pos.le]
    have h2 : (2 : ℝ) ^ β * 2 = 2 ^ (β + 1) := by
      rw [Real.rpow_add two_pos, Real.rpow_one]
    have hs : Real.sin (ε / 2) ^ (2 * β) * Real.sin (ε / 2) =
        Real.sin (ε / 2) ^ (radauRho β - 1) := by
      nth_rw 2 [← Real.rpow_one (Real.sin (ε / 2))]
      rw [← Real.rpow_add hsin_pos, show 2 * β + 1 = radauRho β - 1 by rw [radauRho_def]; ring]
    calc 2 ^ β * Real.sin (ε / 2) ^ (2 * β) * (2 * Real.sin (ε / 2) * Real.cos (ε / 2))
        = (2 ^ β * 2) * (Real.sin (ε / 2) ^ (2 * β) * Real.sin (ε / 2)) * Real.cos (ε / 2) := by
          ring
      _ = 2 ^ (β + 1) * Real.sin (ε / 2) ^ (radauRho β - 1) * Real.cos (ε / 2) := by
          rw [h2, hs]
  have hsin_fac : Real.sin (ε / 2) ^ (radauRho β - 1) =
      ε ^ (radauRho β - 1) * (2 ^ (1 - radauRho β) * A ε) := by
    simpa only [neg_sub] using sin_half_rpow_eq hε (radauRho β - 1)
  have h2ne : (2 : ℝ) ^ (β + 1) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  have heq : deriv (radauAngular β m) (Real.pi - ε) =
      ε ^ (radauRho β - 1) * (K * (A ε * B ε)) := by
    rw [(hasDerivAt_radauAngular β m hpi_sub).deriv,
      (hasDerivAt_jacobiRadau β hm hcos_gt).deriv, Real.cos_pi_sub, Real.sin_pi_sub,
      show 1 + -Real.cos ε = 1 - Real.cos ε by ring]
    calc -(((m : ℝ) + β) / 2 ^ (β + 1) * (1 - Real.cos ε) ^ β * P1.eval (-Real.cos ε)) *
          Real.sin ε
        = -((m : ℝ) + β) / 2 ^ (β + 1) * ((1 - Real.cos ε) ^ β * Real.sin ε) *
            P1.eval (-Real.cos ε) := by ring
      _ = -((m : ℝ) + β) / 2 ^ (β + 1) *
            (2 ^ (β + 1) * Real.sin (ε / 2) ^ (radauRho β - 1) * Real.cos (ε / 2)) *
            P1.eval (-Real.cos ε) := by rw [hpow]
      _ = -((m : ℝ) + β) * Real.sin (ε / 2) ^ (radauRho β - 1) *
            (Real.cos (ε / 2) * P1.eval (-Real.cos ε)) := by field_simp [h2ne]
      _ = ε ^ (radauRho β - 1) * (K * (A ε * B ε)) := by
            rw [hsin_fac]
            dsimp only [K, B]
            ring
  rw [heq]

end AngularAndExpansions

end Papers.arxiv_2609_13030
