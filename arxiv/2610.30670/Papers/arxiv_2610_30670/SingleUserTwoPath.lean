module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingze Ding, Zijian Zhou, Bingli Jiao, Rui
   Zhang, "Two-Timescale Antenna Positioning for Pinching-Antenna System Based on Statistical
   Channel Information", arXiv:2610.30670 (v1), https://arxiv.org/abs/2610.30670, DOI:
   https://doi.org/10.1109/TCOMM.2026.3745140. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2610_30670.SingleUser

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Path Single-User PASS Channel Gain Analysis (Eqs. 19--28)

Formalizes the two-path (`L_n = 2`) single-user PASS performance analysis under standard Lean
axioms:

1. Centered two-path channel gain `twoPathGain` and equivalence with `channelGain` (Eq. 19).
2. First-order derivative `hasDerivAt_twoPathGain` / `deriv_twoPathGain_eq` (Eq. 20) and sign
   conditions for decreasing/increasing intervals (Eqs. 21, 24).
3. Unimodality on `[-D_n / 2, D_n / 2]` under Eqs. (22) and (25), bounds on the maximizer
   `x_n^e` (Eqs. 23 and repaired Eq. 26), and single-period condition `D_n ≤ λ / |ϑ_n^{0,1}|`
   (Eq. 27).
4. Multiple-peak characterization `x_★` when `D_n > λ / |ϑ_n^{0,1}|` (Eq. 28).

## Source correspondence

Corresponds to `PASS_two_timescale.tex` (`arXiv:2610.30670v1`),
Section III-A-2 (`Two-Path Case`), Eqs. (19)--(28).

## Formalization notes

In Section III-A-2, Eq. (26) writes `0 ≤ x_n^e ≤ min (-D_n / 2 + λ / (2 |ϑ_n^{1,2}|), D_n / 2)`
for a two-path maximizer `x_n^e ∈ [-D_n / 2, D_n / 2]` satisfying Eqs. (22) and (25). Because the
phase offset `∠b_n^{1,2}` shifts the cosine peak, `x_n^e` can be strictly negative (witnessed by
`exists_twoPath_neg_maximizer_violating_nonneg`). Replacing `0 ≤ x_n^e` by `-(D_n / 2) ≤ x_n^e`
gives the sharp bound `twoPath_xe_bounds_of_leftInc`, from which Eq. (27)
(`D_n ≤ λ / |ϑ_n^{1,2}|`) still follows.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_30670

open Real Complex

/-! ### Two-Path Case (Eqs. 19--28) and Eq. (26) Counterexample -/

/-- Two-path channel gain `G_n^{L_n = 2}(x̃_n)` in centered coordinate `x̃_n = x_n - x_n^∘`
(Eq. 19). -/
def twoPathGain {N K : ℕ} [NeZero K] (p : ChannelParams N K) (r : PathRealization N K p.numPaths)
    (n : Fin N) (hL : p.numPaths 0 n = 2) (xtilde : ℝ) : ℝ :=
  let i₀ : Fin (p.numPaths 0 n) := ⟨0, hL ▸ Nat.zero_lt_two⟩
  let i₁ : Fin (p.numPaths 0 n) := ⟨1, hL ▸ Nat.one_lt_two⟩
  gainConstA p r n +
    2 * p.powerScale n ^ 2 * ‖pathCross r n i₀ i₁‖ *
      Real.cos (2 * Real.pi / p.wavelength * xtilde * virtAoDDiff r n i₀ i₁ +
        Complex.arg (pathCross r n i₀ i₁))

theorem twoPathGain_def {N K : ℕ} [NeZero K] (p : ChannelParams N K)
    (r : PathRealization N K p.numPaths) (n : Fin N) (hL : p.numPaths 0 n = 2) (xtilde : ℝ) :
    twoPathGain p r n hL xtilde =
      gainConstA p r n +
        2 * p.powerScale n ^ 2 * ‖pathCross r n ⟨0, hL ▸ Nat.zero_lt_two⟩
            ⟨1, hL ▸ Nat.one_lt_two⟩‖ *
          Real.cos (2 * Real.pi / p.wavelength * xtilde *
              virtAoDDiff r n ⟨0, hL ▸ Nat.zero_lt_two⟩ ⟨1, hL ▸ Nat.one_lt_two⟩ +
            Complex.arg (pathCross r n ⟨0, hL ▸ Nat.zero_lt_two⟩ ⟨1, hL ▸ Nat.one_lt_two⟩)) := by
  rw [twoPathGain]

private theorem sum_fin_two_lt {m : ℕ} (hm : m = 2) (f : Fin m → Fin m → ℝ) :
    (∑ i : Fin m, ∑ j : Fin m with i < j, f i j) =
      f ⟨0, hm ▸ Nat.zero_lt_two⟩ ⟨1, hm ▸ Nat.one_lt_two⟩ := by
  subst hm; rw [Fin.sum_univ_two]
  have h0 : Finset.univ.filter (fun j : Fin 2 ↦ (0 : Fin 2) < j) = {1} := by
    ext j; fin_cases j <;> simp
  have h1 : Finset.univ.filter (fun j : Fin 2 ↦ (1 : Fin 2) < j) = ∅ := by
    ext j; fin_cases j <;> simp
  simp [h0, h1]

/-- `twoPathGain` agrees with `channelGain` under `x̃_n = x_n - x_n^∘` (Eq. 19). -/
theorem twoPathGain_eq_channelGain {N K : ℕ} [NeZero K] (p : ChannelParams N K)
    (r : PathRealization N K p.numPaths) (x₀ : Fin N → ℝ) (n : Fin N)
    (hL : p.numPaths 0 n = 2) (xn : ℝ) :
    twoPathGain p r n hL (xn - x₀ n) = channelGain p r x₀ 0 n xn := by
  rw [twoPathGain_def, channelGain_eq_cos_sum, sum_fin_two_lt hL]; ring

/-- Derivative of `twoPathGain` with respect to `x̃_n` (Eq. 20). -/
theorem hasDerivAt_twoPathGain {N K : ℕ} [NeZero K] (p : ChannelParams N K)
    (r : PathRealization N K p.numPaths) (n : Fin N) (hL : p.numPaths 0 n = 2) (xtilde : ℝ) :
    HasDerivAt (twoPathGain p r n hL)
      (-(4 * Real.pi * p.powerScale n ^ 2 *
          ‖pathCross r n ⟨0, hL ▸ Nat.zero_lt_two⟩ ⟨1, hL ▸ Nat.one_lt_two⟩‖ *
          virtAoDDiff r n ⟨0, hL ▸ Nat.zero_lt_two⟩ ⟨1, hL ▸ Nat.one_lt_two⟩ / p.wavelength) *
        Real.sin (2 * Real.pi / p.wavelength * xtilde *
            virtAoDDiff r n ⟨0, hL ▸ Nat.zero_lt_two⟩ ⟨1, hL ▸ Nat.one_lt_two⟩ +
          Complex.arg (pathCross r n ⟨0, hL ▸ Nat.zero_lt_two⟩ ⟨1, hL ▸ Nat.one_lt_two⟩)))
      xtilde := by
  set i₀ : Fin (p.numPaths 0 n) := ⟨0, hL ▸ Nat.zero_lt_two⟩
  set i₁ : Fin (p.numPaths 0 n) := ⟨1, hL ▸ Nat.one_lt_two⟩
  set c : ℝ := 2 * Real.pi / p.wavelength * virtAoDDiff r n i₀ i₁
  set φ : ℝ := Complex.arg (pathCross r n i₀ i₁)
  set Kamp : ℝ := 2 * p.powerScale n ^ 2 * ‖pathCross r n i₀ i₁‖
  have hfn :
      twoPathGain p r n hL = fun t ↦ gainConstA p r n + Kamp * Real.cos (c * t + φ) := by
    funext t; rw [twoPathGain_def]
    have hc : 2 * Real.pi / p.wavelength * t * virtAoDDiff r n i₀ i₁ + φ = c * t + φ := by
      dsimp only [c]; ring
    rw [hc]
  rw [hfn]
  have hlin : HasDerivAt (fun t ↦ c * t + φ) c xtilde := by
    simpa using ((hasDerivAt_id xtilde).const_mul c).add_const φ
  have hfull := (hasDerivAt_const xtilde (gainConstA p r n)).add (hlin.cos.const_mul Kamp)
  refine hfull.congr_deriv ?_
  have harg : c * xtilde + φ =
      2 * Real.pi / p.wavelength * xtilde * virtAoDDiff r n i₀ i₁ +
        Complex.arg (pathCross r n i₀ i₁) := by
    dsimp only [c, φ]; ring
  rw [harg]; dsimp only [c, Kamp]; ring

theorem deriv_twoPathGain_eq {N K : ℕ} [NeZero K] (p : ChannelParams N K)
    (r : PathRealization N K p.numPaths) (n : Fin N) (hL : p.numPaths 0 n = 2) (xtilde : ℝ) :
    deriv (twoPathGain p r n hL) xtilde =
      -(4 * Real.pi * p.powerScale n ^ 2 *
          ‖pathCross r n ⟨0, hL ▸ Nat.zero_lt_two⟩ ⟨1, hL ▸ Nat.one_lt_two⟩‖ *
          virtAoDDiff r n ⟨0, hL ▸ Nat.zero_lt_two⟩ ⟨1, hL ▸ Nat.one_lt_two⟩ / p.wavelength) *
        Real.sin (2 * Real.pi / p.wavelength * xtilde *
            virtAoDDiff r n ⟨0, hL ▸ Nat.zero_lt_two⟩ ⟨1, hL ▸ Nat.one_lt_two⟩ +
          Complex.arg (pathCross r n ⟨0, hL ▸ Nat.zero_lt_two⟩ ⟨1, hL ▸ Nat.one_lt_two⟩)) :=
  (hasDerivAt_twoPathGain p r n hL xtilde).deriv

private theorem sin_nonneg_of_mem_shift {z : ℤ} {u : ℝ}
    (hlo : 2 * Real.pi * (z : ℝ) ≤ u) (hhi : u ≤ 2 * Real.pi * (z : ℝ) + Real.pi) :
    0 ≤ Real.sin u := by
  have hshift : u = (u - 2 * Real.pi * (z : ℝ)) + (z : ℤ) * (2 * Real.pi) := by ring
  rw [hshift, Real.sin_add_int_mul_two_pi]
  exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)

private theorem sin_nonpos_of_mem_shift {z : ℤ} {u : ℝ}
    (hlo : 2 * Real.pi * (z : ℝ) - Real.pi ≤ u) (hhi : u ≤ 2 * Real.pi * (z : ℝ)) :
    Real.sin u ≤ 0 := by
  have hshift : u = (u - 2 * Real.pi * (z : ℝ)) + (z : ℤ) * (2 * Real.pi) := by ring
  rw [hshift, Real.sin_add_int_mul_two_pi]
  have hneg := Real.sin_nonneg_of_nonneg_of_le_pi (x := -(u - 2 * Real.pi * (z : ℝ)))
    (by linarith) (by linarith)
  rw [Real.sin_neg] at hneg
  linarith

private theorem twoPath_arg_bounds_of_pos {lam d φ xtilde a b : ℝ}
    (hlam : 0 < lam) (hd : 0 < d)
    (hlo : lam / d * (a - φ / (2 * Real.pi)) ≤ xtilde)
    (hhi : xtilde ≤ lam / d * (b - φ / (2 * Real.pi))) :
    2 * Real.pi * a ≤ 2 * Real.pi / lam * xtilde * d + φ ∧
      2 * Real.pi / lam * xtilde * d + φ ≤ 2 * Real.pi * b := by
  have hs : 0 < 2 * Real.pi / lam * d := by positivity
  have h1 := mul_le_mul_of_nonneg_left hlo (le_of_lt hs)
  have h2 := mul_le_mul_of_nonneg_left hhi (le_of_lt hs)
  have he1 : 2 * Real.pi / lam * d * (lam / d * (a - φ / (2 * Real.pi))) =
      2 * Real.pi * a - φ := by field_simp [ne_of_gt hlam, ne_of_gt hd, Real.pi_ne_zero]
  have he2 : 2 * Real.pi / lam * d * (lam / d * (b - φ / (2 * Real.pi))) =
      2 * Real.pi * b - φ := by field_simp [ne_of_gt hlam, ne_of_gt hd, Real.pi_ne_zero]
  exact ⟨by linarith, by linarith⟩

private theorem twoPath_arg_bounds_of_neg {lam d φ xtilde a b : ℝ}
    (hlam : 0 < lam) (hd : d < 0)
    (hlo : lam / d * (a - φ / (2 * Real.pi)) ≤ xtilde)
    (hhi : xtilde ≤ lam / d * (b - φ / (2 * Real.pi))) :
    2 * Real.pi * b ≤ 2 * Real.pi / lam * xtilde * d + φ ∧
      2 * Real.pi / lam * xtilde * d + φ ≤ 2 * Real.pi * a := by
  have hs : 2 * Real.pi / lam * d < 0 := mul_neg_of_pos_of_neg (by positivity) hd
  have h1 := mul_le_mul_of_nonpos_left hlo (le_of_lt hs)
  have h2 := mul_le_mul_of_nonpos_left hhi (le_of_lt hs)
  have he1 : 2 * Real.pi / lam * d * (lam / d * (a - φ / (2 * Real.pi))) =
      2 * Real.pi * a - φ := by field_simp [ne_of_gt hlam, ne_of_lt hd, Real.pi_ne_zero]
  have he2 : 2 * Real.pi / lam * d * (lam / d * (b - φ / (2 * Real.pi))) =
      2 * Real.pi * b - φ := by field_simp [ne_of_gt hlam, ne_of_lt hd, Real.pi_ne_zero]
  exact ⟨by linarith, by linarith⟩

/-- Sufficient condition for `dG/dx̃ ≤ 0` when `ϑ₀ < ϑ₁` (Eq. 21, first branch). -/
theorem twoPathGain_deriv_nonpos_of_lt {N K : ℕ} [NeZero K] (p : ChannelParams N K)
    (r : PathRealization N K p.numPaths) (n : Fin N) (hL : p.numPaths 0 n = 2)
    (hlam : 0 < p.wavelength)
    (hϑ : virtAoD r n ⟨0, hL ▸ Nat.zero_lt_two⟩ < virtAoD r n ⟨1, hL ▸ Nat.one_lt_two⟩)
    {xtilde : ℝ}
    (hz : ∃ z₁ : ℤ,
      p.wavelength / virtAoDDiff r n ⟨0, hL ▸ Nat.zero_lt_two⟩ ⟨1, hL ▸ Nat.one_lt_two⟩ *
          ((z₁ : ℝ) -
            Complex.arg (pathCross r n ⟨0, hL ▸ Nat.zero_lt_two⟩ ⟨1, hL ▸ Nat.one_lt_two⟩) /
              (2 * Real.pi)) ≤ xtilde ∧
        xtilde ≤ p.wavelength /
            virtAoDDiff r n ⟨0, hL ▸ Nat.zero_lt_two⟩ ⟨1, hL ▸ Nat.one_lt_two⟩ *
          ((z₁ : ℝ) -
            Complex.arg (pathCross r n ⟨0, hL ▸ Nat.zero_lt_two⟩ ⟨1, hL ▸ Nat.one_lt_two⟩) /
              (2 * Real.pi) + 1 / 2)) :
    deriv (twoPathGain p r n hL) xtilde ≤ 0 := by
  set i₀ : Fin (p.numPaths 0 n) := ⟨0, hL ▸ Nat.zero_lt_two⟩
  set i₁ : Fin (p.numPaths 0 n) := ⟨1, hL ▸ Nat.one_lt_two⟩
  have hdiff_pos : 0 < virtAoDDiff r n i₀ i₁ := by rw [virtAoDDiff_def]; linarith
  rcases hz with ⟨z₁, hlo, hhi⟩
  have hhi' : xtilde ≤ p.wavelength / virtAoDDiff r n i₀ i₁ *
      (((z₁ : ℝ) + 1 / 2) - Complex.arg (pathCross r n i₀ i₁) / (2 * Real.pi)) := by
    convert hhi using 2; ring
  have hb := twoPath_arg_bounds_of_pos hlam hdiff_pos hlo hhi'
  have hsin := sin_nonneg_of_mem_shift (z := z₁) hb.1 (by linarith [hb.2])
  have hpre :
      0 ≤ 4 * Real.pi * p.powerScale n ^ 2 * ‖pathCross r n i₀ i₁‖ * virtAoDDiff r n i₀ i₁ /
        p.wavelength := by positivity
  rw [deriv_twoPathGain_eq]; nlinarith

/-- Sufficient condition for `dG/dx̃ ≤ 0` when `ϑ₀ > ϑ₁` (Eq. 21, second branch). -/
theorem twoPathGain_deriv_nonpos_of_gt {N K : ℕ} [NeZero K] (p : ChannelParams N K)
    (r : PathRealization N K p.numPaths) (n : Fin N) (hL : p.numPaths 0 n = 2)
    (hlam : 0 < p.wavelength)
    (hϑ : virtAoD r n ⟨1, hL ▸ Nat.one_lt_two⟩ < virtAoD r n ⟨0, hL ▸ Nat.zero_lt_two⟩)
    {xtilde : ℝ}
    (hz : ∃ z₁ : ℤ,
      p.wavelength / virtAoDDiff r n ⟨0, hL ▸ Nat.zero_lt_two⟩ ⟨1, hL ▸ Nat.one_lt_two⟩ *
          ((z₁ : ℝ) -
            Complex.arg (pathCross r n ⟨0, hL ▸ Nat.zero_lt_two⟩ ⟨1, hL ▸ Nat.one_lt_two⟩) /
              (2 * Real.pi)) ≤ xtilde ∧
        xtilde ≤ p.wavelength /
            virtAoDDiff r n ⟨0, hL ▸ Nat.zero_lt_two⟩ ⟨1, hL ▸ Nat.one_lt_two⟩ *
          ((z₁ : ℝ) -
            Complex.arg (pathCross r n ⟨0, hL ▸ Nat.zero_lt_two⟩ ⟨1, hL ▸ Nat.one_lt_two⟩) /
              (2 * Real.pi) - 1 / 2)) :
    deriv (twoPathGain p r n hL) xtilde ≤ 0 := by
  set i₀ : Fin (p.numPaths 0 n) := ⟨0, hL ▸ Nat.zero_lt_two⟩
  set i₁ : Fin (p.numPaths 0 n) := ⟨1, hL ▸ Nat.one_lt_two⟩
  have hdiff_neg : virtAoDDiff r n i₀ i₁ < 0 := by rw [virtAoDDiff_def]; linarith
  rcases hz with ⟨z₁, hlo, hhi⟩
  have hhi' : xtilde ≤ p.wavelength / virtAoDDiff r n i₀ i₁ *
      (((z₁ : ℝ) - 1 / 2) - Complex.arg (pathCross r n i₀ i₁) / (2 * Real.pi)) := by
    convert hhi using 2; ring
  have hb := twoPath_arg_bounds_of_neg hlam hdiff_neg hlo hhi'
  have hsin := sin_nonpos_of_mem_shift (z := z₁) (by linarith [hb.1]) hb.2
  have hpre_neg :
      0 ≤ -(4 * Real.pi * p.powerScale n ^ 2 * ‖pathCross r n i₀ i₁‖ *
        virtAoDDiff r n i₀ i₁ / p.wavelength) := by
    rw [show -(4 * Real.pi * p.powerScale n ^ 2 * ‖pathCross r n i₀ i₁‖ *
        virtAoDDiff r n i₀ i₁ / p.wavelength) =
        4 * Real.pi * p.powerScale n ^ 2 * ‖pathCross r n i₀ i₁‖ *
          (-virtAoDDiff r n i₀ i₁) / p.wavelength by ring]
    have : 0 < -virtAoDDiff r n i₀ i₁ := neg_pos.mpr hdiff_neg
    positivity
  rw [deriv_twoPathGain_eq]
  exact mul_nonpos_of_nonneg_of_nonpos hpre_neg hsin

/-- Sufficient condition for `dG/dx̃ ≥ 0` when `ϑ₀ < ϑ₁` (Eq. 24, first branch). -/
theorem twoPathGain_deriv_nonneg_of_lt {N K : ℕ} [NeZero K] (p : ChannelParams N K)
    (r : PathRealization N K p.numPaths) (n : Fin N) (hL : p.numPaths 0 n = 2)
    (hlam : 0 < p.wavelength)
    (hϑ : virtAoD r n ⟨0, hL ▸ Nat.zero_lt_two⟩ < virtAoD r n ⟨1, hL ▸ Nat.one_lt_two⟩)
    {xtilde : ℝ}
    (hz : ∃ z₂ : ℤ,
      p.wavelength / virtAoDDiff r n ⟨0, hL ▸ Nat.zero_lt_two⟩ ⟨1, hL ▸ Nat.one_lt_two⟩ *
          ((z₂ : ℝ) -
            Complex.arg (pathCross r n ⟨0, hL ▸ Nat.zero_lt_two⟩ ⟨1, hL ▸ Nat.one_lt_two⟩) /
              (2 * Real.pi) - 1 / 2) ≤ xtilde ∧
        xtilde ≤ p.wavelength /
            virtAoDDiff r n ⟨0, hL ▸ Nat.zero_lt_two⟩ ⟨1, hL ▸ Nat.one_lt_two⟩ *
          ((z₂ : ℝ) -
            Complex.arg (pathCross r n ⟨0, hL ▸ Nat.zero_lt_two⟩ ⟨1, hL ▸ Nat.one_lt_two⟩) /
              (2 * Real.pi))) :
    0 ≤ deriv (twoPathGain p r n hL) xtilde := by
  set i₀ : Fin (p.numPaths 0 n) := ⟨0, hL ▸ Nat.zero_lt_two⟩
  set i₁ : Fin (p.numPaths 0 n) := ⟨1, hL ▸ Nat.one_lt_two⟩
  have hdiff_pos : 0 < virtAoDDiff r n i₀ i₁ := by rw [virtAoDDiff_def]; linarith
  rcases hz with ⟨z₂, hlo, hhi⟩
  have hlo' : p.wavelength / virtAoDDiff r n i₀ i₁ *
      (((z₂ : ℝ) - 1 / 2) - Complex.arg (pathCross r n i₀ i₁) / (2 * Real.pi)) ≤ xtilde := by
    convert hlo using 2; ring
  have hb := twoPath_arg_bounds_of_pos hlam hdiff_pos hlo' hhi
  have hsin := sin_nonpos_of_mem_shift (z := z₂) (by linarith [hb.1]) hb.2
  have hpre :
      0 ≤ 4 * Real.pi * p.powerScale n ^ 2 * ‖pathCross r n i₀ i₁‖ * virtAoDDiff r n i₀ i₁ /
        p.wavelength := by positivity
  rw [deriv_twoPathGain_eq]; nlinarith

/-- Sufficient condition for `dG/dx̃ ≥ 0` when `ϑ₀ > ϑ₁` (Eq. 24, second branch). -/
theorem twoPathGain_deriv_nonneg_of_gt {N K : ℕ} [NeZero K] (p : ChannelParams N K)
    (r : PathRealization N K p.numPaths) (n : Fin N) (hL : p.numPaths 0 n = 2)
    (hlam : 0 < p.wavelength)
    (hϑ : virtAoD r n ⟨1, hL ▸ Nat.one_lt_two⟩ < virtAoD r n ⟨0, hL ▸ Nat.zero_lt_two⟩)
    {xtilde : ℝ}
    (hz : ∃ z₂ : ℤ,
      p.wavelength / virtAoDDiff r n ⟨0, hL ▸ Nat.zero_lt_two⟩ ⟨1, hL ▸ Nat.one_lt_two⟩ *
          ((z₂ : ℝ) -
            Complex.arg (pathCross r n ⟨0, hL ▸ Nat.zero_lt_two⟩ ⟨1, hL ▸ Nat.one_lt_two⟩) /
              (2 * Real.pi) + 1 / 2) ≤ xtilde ∧
        xtilde ≤ p.wavelength /
            virtAoDDiff r n ⟨0, hL ▸ Nat.zero_lt_two⟩ ⟨1, hL ▸ Nat.one_lt_two⟩ *
          ((z₂ : ℝ) -
            Complex.arg (pathCross r n ⟨0, hL ▸ Nat.zero_lt_two⟩ ⟨1, hL ▸ Nat.one_lt_two⟩) /
              (2 * Real.pi))) :
    0 ≤ deriv (twoPathGain p r n hL) xtilde := by
  set i₀ : Fin (p.numPaths 0 n) := ⟨0, hL ▸ Nat.zero_lt_two⟩
  set i₁ : Fin (p.numPaths 0 n) := ⟨1, hL ▸ Nat.one_lt_two⟩
  have hdiff_neg : virtAoDDiff r n i₀ i₁ < 0 := by rw [virtAoDDiff_def]; linarith
  rcases hz with ⟨z₂, hlo, hhi⟩
  have hlo' : p.wavelength / virtAoDDiff r n i₀ i₁ *
      (((z₂ : ℝ) + 1 / 2) - Complex.arg (pathCross r n i₀ i₁) / (2 * Real.pi)) ≤ xtilde := by
    convert hlo using 2; ring
  have hb := twoPath_arg_bounds_of_neg hlam hdiff_neg hlo' hhi
  have hsin := sin_nonneg_of_mem_shift (z := z₂) hb.1 (by linarith [hb.2])
  have hpre_neg :
      0 ≤ -(4 * Real.pi * p.powerScale n ^ 2 * ‖pathCross r n i₀ i₁‖ *
        virtAoDDiff r n i₀ i₁ / p.wavelength) := by
    rw [show -(4 * Real.pi * p.powerScale n ^ 2 * ‖pathCross r n i₀ i₁‖ *
        virtAoDDiff r n i₀ i₁ / p.wavelength) =
        4 * Real.pi * p.powerScale n ^ 2 * ‖pathCross r n i₀ i₁‖ *
          (-virtAoDDiff r n i₀ i₁) / p.wavelength by ring]
    have : 0 < -virtAoDDiff r n i₀ i₁ := neg_pos.mpr hdiff_neg
    positivity
  rw [deriv_twoPathGain_eq]
  exact mul_nonneg hpre_neg hsin

/-- Integer-interval condition (Eq. 22) ensuring `twoPathGain` decreases on `[x_e, D_n / 2]`. -/
def TwoPathRightDecCond {N K : ℕ} [NeZero K] (g : PassGeometry N K) (p : ChannelParams N K)
    (r : PathRealization N K p.numPaths) (n : Fin N) (hL : p.numPaths 0 n = 2) (xe : ℝ) : Prop :=
  let i₀ : Fin (p.numPaths 0 n) := ⟨0, hL ▸ Nat.zero_lt_two⟩
  let i₁ : Fin (p.numPaths 0 n) := ⟨1, hL ▸ Nat.one_lt_two⟩
  ∃ z₁ : ℤ,
    if virtAoD r n i₀ < virtAoD r n i₁ then
      g.smallLength n * virtAoDDiff r n i₀ i₁ / (2 * p.wavelength) +
          Complex.arg (pathCross r n i₀ i₁) / (2 * Real.pi) - 1 / 2 ≤ (z₁ : ℝ) ∧
        (z₁ : ℝ) ≤ xe * virtAoDDiff r n i₀ i₁ / p.wavelength +
          Complex.arg (pathCross r n i₀ i₁) / (2 * Real.pi)
    else
      xe * virtAoDDiff r n i₀ i₁ / p.wavelength +
          Complex.arg (pathCross r n i₀ i₁) / (2 * Real.pi) ≤ (z₁ : ℝ) ∧
        (z₁ : ℝ) ≤ g.smallLength n * virtAoDDiff r n i₀ i₁ / (2 * p.wavelength) +
          Complex.arg (pathCross r n i₀ i₁) / (2 * Real.pi) + 1 / 2

/-- Integer-interval condition (Eq. 25) ensuring `twoPathGain` increases on `[-D_n / 2, x_e]`. -/
def TwoPathLeftIncCond {N K : ℕ} [NeZero K] (g : PassGeometry N K) (p : ChannelParams N K)
    (r : PathRealization N K p.numPaths) (n : Fin N) (hL : p.numPaths 0 n = 2) (xe : ℝ) : Prop :=
  let i₀ : Fin (p.numPaths 0 n) := ⟨0, hL ▸ Nat.zero_lt_two⟩
  let i₁ : Fin (p.numPaths 0 n) := ⟨1, hL ▸ Nat.one_lt_two⟩
  ∃ z₂ : ℤ,
    if virtAoD r n i₀ < virtAoD r n i₁ then
      xe * virtAoDDiff r n i₀ i₁ / p.wavelength +
          Complex.arg (pathCross r n i₀ i₁) / (2 * Real.pi) ≤ (z₂ : ℝ) ∧
        (z₂ : ℝ) ≤ -(g.smallLength n * virtAoDDiff r n i₀ i₁ / (2 * p.wavelength)) +
          Complex.arg (pathCross r n i₀ i₁) / (2 * Real.pi) + 1 / 2
    else
      -(g.smallLength n * virtAoDDiff r n i₀ i₁ / (2 * p.wavelength)) +
          Complex.arg (pathCross r n i₀ i₁) / (2 * Real.pi) - 1 / 2 ≤ (z₂ : ℝ) ∧
        (z₂ : ℝ) ≤ xe * virtAoDDiff r n i₀ i₁ / p.wavelength +
          Complex.arg (pathCross r n i₀ i₁) / (2 * Real.pi)

theorem twoPathRightDecCond_def {N K : ℕ} [NeZero K] (g : PassGeometry N K)
    (p : ChannelParams N K) (r : PathRealization N K p.numPaths) (n : Fin N)
    (hL : p.numPaths 0 n = 2) (xe : ℝ) :
    TwoPathRightDecCond g p r n hL xe =
      let i₀ : Fin (p.numPaths 0 n) := ⟨0, hL ▸ Nat.zero_lt_two⟩
      let i₁ : Fin (p.numPaths 0 n) := ⟨1, hL ▸ Nat.one_lt_two⟩
      ∃ z₁ : ℤ,
        if virtAoD r n i₀ < virtAoD r n i₁ then
          g.smallLength n * virtAoDDiff r n i₀ i₁ / (2 * p.wavelength) +
              Complex.arg (pathCross r n i₀ i₁) / (2 * Real.pi) - 1 / 2 ≤ (z₁ : ℝ) ∧
            (z₁ : ℝ) ≤ xe * virtAoDDiff r n i₀ i₁ / p.wavelength +
              Complex.arg (pathCross r n i₀ i₁) / (2 * Real.pi)
        else
          xe * virtAoDDiff r n i₀ i₁ / p.wavelength +
              Complex.arg (pathCross r n i₀ i₁) / (2 * Real.pi) ≤ (z₁ : ℝ) ∧
            (z₁ : ℝ) ≤ g.smallLength n * virtAoDDiff r n i₀ i₁ / (2 * p.wavelength) +
              Complex.arg (pathCross r n i₀ i₁) / (2 * Real.pi) + 1 / 2 := by
  rw [TwoPathRightDecCond]

theorem twoPathLeftIncCond_def {N K : ℕ} [NeZero K] (g : PassGeometry N K)
    (p : ChannelParams N K) (r : PathRealization N K p.numPaths) (n : Fin N)
    (hL : p.numPaths 0 n = 2) (xe : ℝ) :
    TwoPathLeftIncCond g p r n hL xe =
      let i₀ : Fin (p.numPaths 0 n) := ⟨0, hL ▸ Nat.zero_lt_two⟩
      let i₁ : Fin (p.numPaths 0 n) := ⟨1, hL ▸ Nat.one_lt_two⟩
      ∃ z₂ : ℤ,
        if virtAoD r n i₀ < virtAoD r n i₁ then
          xe * virtAoDDiff r n i₀ i₁ / p.wavelength +
              Complex.arg (pathCross r n i₀ i₁) / (2 * Real.pi) ≤ (z₂ : ℝ) ∧
            (z₂ : ℝ) ≤ -(g.smallLength n * virtAoDDiff r n i₀ i₁ / (2 * p.wavelength)) +
              Complex.arg (pathCross r n i₀ i₁) / (2 * Real.pi) + 1 / 2
        else
          -(g.smallLength n * virtAoDDiff r n i₀ i₁ / (2 * p.wavelength)) +
              Complex.arg (pathCross r n i₀ i₁) / (2 * Real.pi) - 1 / 2 ≤ (z₂ : ℝ) ∧
            (z₂ : ℝ) ≤ xe * virtAoDDiff r n i₀ i₁ / p.wavelength +
              Complex.arg (pathCross r n i₀ i₁) / (2 * Real.pi) := by
  rw [TwoPathLeftIncCond]

private theorem rescale_le_of_pos {lam d x c : ℝ} (hlam : 0 < lam) (hd : 0 < d) :
    (c ≤ x * d / lam → lam / d * c ≤ x) ∧ (x * d / lam ≤ c → x ≤ lam / d * c) := by
  have heq : lam / d * (x * d / lam) = x := by field_simp [ne_of_gt hlam, ne_of_gt hd]
  have hpos := le_of_lt (div_pos hlam hd)
  exact ⟨fun h ↦ by linarith [mul_le_mul_of_nonneg_left h hpos],
    fun h ↦ by linarith [mul_le_mul_of_nonneg_left h hpos]⟩

private theorem rescale_le_of_neg {lam d x c : ℝ} (hlam : 0 < lam) (hd : d < 0) :
    (c ≤ x * d / lam → x ≤ lam / d * c) ∧ (x * d / lam ≤ c → lam / d * c ≤ x) := by
  have heq : lam / d * (x * d / lam) = x := by field_simp [ne_of_gt hlam, ne_of_lt hd]
  have hneg := le_of_lt (div_neg_of_pos_of_neg hlam hd)
  exact ⟨fun h ↦ by linarith [mul_le_mul_of_nonpos_left h hneg],
    fun h ↦ by linarith [mul_le_mul_of_nonpos_left h hneg]⟩

private theorem virtAoDDiff_lt_neg {N K : ℕ} [NeZero K] {L : Fin K → Fin N → ℕ}
    {r : PathRealization N K L} {n : Fin N} {i₀ i₁ : Fin (L 0 n)}
    (hϑ : virtAoDDiff r n i₀ i₁ ≠ 0) (hnlt : ¬virtAoD r n i₀ < virtAoD r n i₁) :
    virtAoD r n i₁ < virtAoD r n i₀ ∧ virtAoDDiff r n i₀ i₁ < 0 := by
  have hgt : virtAoD r n i₁ < virtAoD r n i₀ :=
    lt_of_le_of_ne (not_lt.mp hnlt) fun h ↦ hϑ (by rw [virtAoDDiff_def, h, sub_self])
  exact ⟨hgt, by rw [virtAoDDiff_def]; linarith⟩

/-- Under Eq. (22), `twoPathGain` is antitone on `[x_e, D_n / 2]`. -/
theorem twoPathGain_antitoneOn_Icc {N K : ℕ} [NeZero K] (g : PassGeometry N K)
    (p : ChannelParams N K) (r : PathRealization N K p.numPaths) (n : Fin N)
    (hL : p.numPaths 0 n = 2) (hlam : 0 < p.wavelength)
    (hϑ : virtAoDDiff r n ⟨0, hL ▸ Nat.zero_lt_two⟩ ⟨1, hL ▸ Nat.one_lt_two⟩ ≠ 0)
    {xe : ℝ} (hcond : TwoPathRightDecCond g p r n hL xe) :
    AntitoneOn (twoPathGain p r n hL) (Set.Icc xe (g.smallLength n / 2)) := by
  set i₀ : Fin (p.numPaths 0 n) := ⟨0, hL ▸ Nat.zero_lt_two⟩
  set i₁ : Fin (p.numPaths 0 n) := ⟨1, hL ▸ Nat.one_lt_two⟩
  have hcont : Continuous (twoPathGain p r n hL) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_twoPathGain p r n hL x).continuousAt
  have hdiff : Differentiable ℝ (twoPathGain p r n hL) := fun x ↦
    (hasDerivAt_twoPathGain p r n hL x).differentiableAt
  refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) hcont.continuousOn hdiff.differentiableOn ?_
  intro t ht; have htIcc := interior_subset ht; rcases hcond with ⟨z₁, hz₁⟩
  have hhalf : g.smallLength n / 2 * virtAoDDiff r n i₀ i₁ / p.wavelength =
      g.smallLength n * virtAoDDiff r n i₀ i₁ / (2 * p.wavelength) := by ring
  by_cases hlt : virtAoD r n i₀ < virtAoD r n i₁
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h] at hz₁
    have hd : 0 < virtAoDDiff r n i₀ i₁ := by rw [virtAoDDiff_def]; linarith
    refine twoPathGain_deriv_nonpos_of_lt p r n hL hlam hlt ⟨z₁, ?_, ?_⟩
    · exact ((rescale_le_of_pos hlam hd (x := xe)
        (c := (z₁ : ℝ) - Complex.arg (pathCross r n i₀ i₁) / (2 * Real.pi))).1
        (by linarith [hz₁.2])).trans htIcc.1
    · exact htIcc.2.trans ((rescale_le_of_pos hlam hd (x := g.smallLength n / 2)
        (c := (z₁ : ℝ) - Complex.arg (pathCross r n i₀ i₁) / (2 * Real.pi) + 1 / 2)).2
        (by linarith [hz₁.1, hhalf]))
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt] at hz₁
    obtain ⟨hgt, hd⟩ := virtAoDDiff_lt_neg hϑ hlt
    refine twoPathGain_deriv_nonpos_of_gt p r n hL hlam hgt ⟨z₁, ?_, ?_⟩
    · exact ((rescale_le_of_neg hlam hd (x := xe)
        (c := (z₁ : ℝ) - Complex.arg (pathCross r n i₀ i₁) / (2 * Real.pi))).2
        (by linarith [hz₁.1])).trans htIcc.1
    · exact htIcc.2.trans ((rescale_le_of_neg hlam hd (x := g.smallLength n / 2)
        (c := (z₁ : ℝ) - Complex.arg (pathCross r n i₀ i₁) / (2 * Real.pi) - 1 / 2)).1
        (by linarith [hz₁.2, hhalf]))

/-- Under Eq. (25), `twoPathGain` is monotone on `[-D_n / 2, x_e]`. -/
theorem twoPathGain_monotoneOn_Icc {N K : ℕ} [NeZero K] (g : PassGeometry N K)
    (p : ChannelParams N K) (r : PathRealization N K p.numPaths) (n : Fin N)
    (hL : p.numPaths 0 n = 2) (hlam : 0 < p.wavelength)
    (hϑ : virtAoDDiff r n ⟨0, hL ▸ Nat.zero_lt_two⟩ ⟨1, hL ▸ Nat.one_lt_two⟩ ≠ 0)
    {xe : ℝ} (hcond : TwoPathLeftIncCond g p r n hL xe) :
    MonotoneOn (twoPathGain p r n hL) (Set.Icc (-(g.smallLength n / 2)) xe) := by
  set i₀ : Fin (p.numPaths 0 n) := ⟨0, hL ▸ Nat.zero_lt_two⟩
  set i₁ : Fin (p.numPaths 0 n) := ⟨1, hL ▸ Nat.one_lt_two⟩
  have hcont : Continuous (twoPathGain p r n hL) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_twoPathGain p r n hL x).continuousAt
  have hdiff : Differentiable ℝ (twoPathGain p r n hL) := fun x ↦
    (hasDerivAt_twoPathGain p r n hL x).differentiableAt
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hcont.continuousOn hdiff.differentiableOn ?_
  intro t ht; have htIcc := interior_subset ht; rcases hcond with ⟨z₂, hz₂⟩
  have hhalf : -(g.smallLength n / 2) * virtAoDDiff r n i₀ i₁ / p.wavelength =
      -(g.smallLength n * virtAoDDiff r n i₀ i₁ / (2 * p.wavelength)) := by ring
  by_cases hlt : virtAoD r n i₀ < virtAoD r n i₁
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h] at hz₂
    have hd : 0 < virtAoDDiff r n i₀ i₁ := by rw [virtAoDDiff_def]; linarith
    refine twoPathGain_deriv_nonneg_of_lt p r n hL hlam hlt ⟨z₂, ?_, ?_⟩
    · exact ((rescale_le_of_pos hlam hd (x := -(g.smallLength n / 2))
        (c := (z₂ : ℝ) - Complex.arg (pathCross r n i₀ i₁) / (2 * Real.pi) - 1 / 2)).1
        (by linarith [hz₂.2, hhalf])).trans htIcc.1
    · exact htIcc.2.trans ((rescale_le_of_pos hlam hd (x := xe)
        (c := (z₂ : ℝ) - Complex.arg (pathCross r n i₀ i₁) / (2 * Real.pi))).2
        (by linarith [hz₂.1]))
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt] at hz₂
    obtain ⟨hgt, hd⟩ := virtAoDDiff_lt_neg hϑ hlt
    refine twoPathGain_deriv_nonneg_of_gt p r n hL hlam hgt ⟨z₂, ?_, ?_⟩
    · exact ((rescale_le_of_neg hlam hd (x := -(g.smallLength n / 2))
        (c := (z₂ : ℝ) - Complex.arg (pathCross r n i₀ i₁) / (2 * Real.pi) + 1 / 2)).2
        (by linarith [hz₂.1, hhalf])).trans htIcc.1
    · exact htIcc.2.trans ((rescale_le_of_neg hlam hd (x := xe)
        (c := (z₂ : ℝ) - Complex.arg (pathCross r n i₀ i₁) / (2 * Real.pi))).1
        (by linarith [hz₂.2]))

/-- Lower and upper bounds on `x_n^e` implied by Eq. (22) (Eq. 23). -/
theorem twoPath_xe_bounds_of_rightDec {N K : ℕ} [NeZero K] (g : PassGeometry N K)
    (p : ChannelParams N K) (r : PathRealization N K p.numPaths) (n : Fin N)
    (hL : p.numPaths 0 n = 2) (hlam : 0 < p.wavelength)
    (hϑ : virtAoDDiff r n ⟨0, hL ▸ Nat.zero_lt_two⟩ ⟨1, hL ▸ Nat.one_lt_two⟩ ≠ 0)
    {xe : ℝ} (hxe : xe ∈ centeredRegion g n) (hcond : TwoPathRightDecCond g p r n hL xe) :
    max (g.smallLength n / 2 - p.wavelength /
        (2 * |virtAoDDiff r n ⟨0, hL ▸ Nat.zero_lt_two⟩ ⟨1, hL ▸ Nat.one_lt_two⟩|))
      (-(g.smallLength n / 2)) ≤ xe ∧ xe ≤ g.smallLength n / 2 := by
  set i₀ : Fin (p.numPaths 0 n) := ⟨0, hL ▸ Nat.zero_lt_two⟩
  set i₁ : Fin (p.numPaths 0 n) := ⟨1, hL ▸ Nat.one_lt_two⟩
  rw [mem_centeredRegion_iff] at hxe
  refine ⟨max_le ?_ hxe.1, hxe.2⟩
  rcases hcond with ⟨z₁, hz₁⟩
  by_cases hlt : virtAoD r n i₀ < virtAoD r n i₁
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h] at hz₁
    have hd : 0 < virtAoDDiff r n i₀ i₁ := by rw [virtAoDDiff_def]; linarith
    rw [abs_of_pos hd]
    have h := (rescale_le_of_pos hlam hd (x := xe)
      (c := g.smallLength n * virtAoDDiff r n i₀ i₁ / (2 * p.wavelength) - 1 / 2)).1
      (by linarith [hz₁.1, hz₁.2])
    have hlhs : p.wavelength / virtAoDDiff r n i₀ i₁ *
        (g.smallLength n * virtAoDDiff r n i₀ i₁ / (2 * p.wavelength) - 1 / 2) =
        g.smallLength n / 2 - p.wavelength / (2 * virtAoDDiff r n i₀ i₁) := by
      field_simp [ne_of_gt hlam, ne_of_gt hd]
    linarith
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt] at hz₁
    obtain ⟨_, hd⟩ := virtAoDDiff_lt_neg hϑ hlt
    rw [abs_of_neg hd]
    have h := (rescale_le_of_neg hlam hd (x := xe)
      (c := g.smallLength n * virtAoDDiff r n i₀ i₁ / (2 * p.wavelength) + 1 / 2)).2
      (by linarith [hz₁.1, hz₁.2])
    have hlhs : p.wavelength / virtAoDDiff r n i₀ i₁ *
        (g.smallLength n * virtAoDDiff r n i₀ i₁ / (2 * p.wavelength) + 1 / 2) =
        g.smallLength n / 2 - p.wavelength / (2 * (-virtAoDDiff r n i₀ i₁)) := by
      field_simp [ne_of_gt hlam, ne_of_lt hd]; ring
    linarith

/-- Repaired Eq. (26): `-(D_n / 2) ≤ x_n^e ≤ min (-D_n / 2 + λ / (2 |ϑ_n^{0,1}|), D_n / 2)`
implied by Eq. (25). -/
theorem twoPath_xe_bounds_of_leftInc {N K : ℕ} [NeZero K] (g : PassGeometry N K)
    (p : ChannelParams N K) (r : PathRealization N K p.numPaths) (n : Fin N)
    (hL : p.numPaths 0 n = 2) (hlam : 0 < p.wavelength)
    (hϑ : virtAoDDiff r n ⟨0, hL ▸ Nat.zero_lt_two⟩ ⟨1, hL ▸ Nat.one_lt_two⟩ ≠ 0)
    {xe : ℝ} (hxe : xe ∈ centeredRegion g n) (hcond : TwoPathLeftIncCond g p r n hL xe) :
    -(g.smallLength n / 2) ≤ xe ∧
      xe ≤ min (-(g.smallLength n / 2) + p.wavelength /
          (2 * |virtAoDDiff r n ⟨0, hL ▸ Nat.zero_lt_two⟩ ⟨1, hL ▸ Nat.one_lt_two⟩|))
        (g.smallLength n / 2) := by
  set i₀ : Fin (p.numPaths 0 n) := ⟨0, hL ▸ Nat.zero_lt_two⟩
  set i₁ : Fin (p.numPaths 0 n) := ⟨1, hL ▸ Nat.one_lt_two⟩
  rw [mem_centeredRegion_iff] at hxe
  refine ⟨hxe.1, le_min ?_ hxe.2⟩
  rcases hcond with ⟨z₂, hz₂⟩
  by_cases hlt : virtAoD r n i₀ < virtAoD r n i₁
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h] at hz₂
    have hd : 0 < virtAoDDiff r n i₀ i₁ := by rw [virtAoDDiff_def]; linarith
    rw [abs_of_pos hd]
    have h := (rescale_le_of_pos hlam hd (x := xe)
      (c := -(g.smallLength n * virtAoDDiff r n i₀ i₁ / (2 * p.wavelength)) + 1 / 2)).2
      (by linarith [hz₂.1, hz₂.2])
    have hrhs : p.wavelength / virtAoDDiff r n i₀ i₁ *
        (-(g.smallLength n * virtAoDDiff r n i₀ i₁ / (2 * p.wavelength)) + 1 / 2) =
        -(g.smallLength n / 2) + p.wavelength / (2 * virtAoDDiff r n i₀ i₁) := by
      field_simp [ne_of_gt hlam, ne_of_gt hd]
    linarith
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt] at hz₂
    obtain ⟨_, hd⟩ := virtAoDDiff_lt_neg hϑ hlt
    rw [abs_of_neg hd]
    have h := (rescale_le_of_neg hlam hd (x := xe)
      (c := -(g.smallLength n * virtAoDDiff r n i₀ i₁ / (2 * p.wavelength)) - 1 / 2)).1
      (by linarith [hz₂.1, hz₂.2])
    have hrhs : p.wavelength / virtAoDDiff r n i₀ i₁ *
        (-(g.smallLength n * virtAoDDiff r n i₀ i₁ / (2 * p.wavelength)) - 1 / 2) =
        -(g.smallLength n / 2) + p.wavelength / (2 * (-virtAoDDiff r n i₀ i₁)) := by
      field_simp [ne_of_gt hlam, ne_of_lt hd]; ring
    linarith

/-- Eq. (27): combining Eq. (23) and repaired Eq. (26) implies `D_n ≤ λ / |ϑ_n^{0,1}|`. -/
theorem twoPath_smallLength_le_period {N K : ℕ} [NeZero K] (g : PassGeometry N K)
    (p : ChannelParams N K) (r : PathRealization N K p.numPaths) (n : Fin N)
    (hL : p.numPaths 0 n = 2) (hlam : 0 < p.wavelength)
    (hϑ : virtAoDDiff r n ⟨0, hL ▸ Nat.zero_lt_two⟩ ⟨1, hL ▸ Nat.one_lt_two⟩ ≠ 0)
    {xe : ℝ} (hxe : xe ∈ centeredRegion g n) (hright : TwoPathRightDecCond g p r n hL xe)
    (hleft : TwoPathLeftIncCond g p r n hL xe) :
    g.smallLength n ≤
      p.wavelength / |virtAoDDiff r n ⟨0, hL ▸ Nat.zero_lt_two⟩ ⟨1, hL ▸ Nat.one_lt_two⟩| := by
  have hb1 := twoPath_xe_bounds_of_rightDec g p r n hL hlam hϑ hxe hright
  have hb2 := twoPath_xe_bounds_of_leftInc g p r n hL hlam hϑ hxe hleft
  have h1 := le_trans (le_max_left _ _) hb1.1
  have h2 := le_trans hb2.2 (min_le_left _ _)
  have h3 := le_trans h1 h2
  have h4 :
      p.wavelength /
            (2 * |virtAoDDiff r n ⟨0, hL ▸ Nat.zero_lt_two⟩ ⟨1, hL ▸ Nat.one_lt_two⟩|) +
          p.wavelength /
            (2 * |virtAoDDiff r n ⟨0, hL ▸ Nat.zero_lt_two⟩ ⟨1, hL ▸ Nat.one_lt_two⟩|) =
        p.wavelength /
          |virtAoDDiff r n ⟨0, hL ▸ Nat.zero_lt_two⟩ ⟨1, hL ▸ Nat.one_lt_two⟩| := by ring
  linarith

/-- Global maximality of `x_n^e` on `centeredRegion g n` (and `x_n^e + x_n^∘` on `smallRegion`)
under Eqs. (22) and (25). -/
theorem twoPath_maximizer_of_conds {N K : ℕ} [NeZero K] (g : PassGeometry N K)
    (p : ChannelParams N K) (r : PathRealization N K p.numPaths) (x₀ : Fin N → ℝ) (n : Fin N)
    (hL : p.numPaths 0 n = 2) (hlam : 0 < p.wavelength)
    (hϑ : virtAoDDiff r n ⟨0, hL ▸ Nat.zero_lt_two⟩ ⟨1, hL ▸ Nat.one_lt_two⟩ ≠ 0)
    {xe : ℝ} (hxe : xe ∈ centeredRegion g n) (hright : TwoPathRightDecCond g p r n hL xe)
    (hleft : TwoPathLeftIncCond g p r n hL xe) :
    (∀ xtilde ∈ centeredRegion g n, twoPathGain p r n hL xtilde ≤ twoPathGain p r n hL xe) ∧
      (xe + x₀ n ∈ smallRegion g x₀ n ∧
        ∀ xn ∈ smallRegion g x₀ n,
          channelGain p r x₀ 0 n xn ≤ channelGain p r x₀ 0 n (xe + x₀ n)) := by
  have hmono := twoPathGain_monotoneOn_Icc g p r n hL hlam hϑ hleft
  have hanti := twoPathGain_antitoneOn_Icc g p r n hL hlam hϑ hright
  have hmax :
      ∀ xtilde ∈ centeredRegion g n, twoPathGain p r n hL xtilde ≤ twoPathGain p r n hL xe := by
    intro xtilde hxt; rw [mem_centeredRegion_iff] at hxe hxt
    rcases le_total xtilde xe with hxle | hxge
    · exact hmono ⟨hxt.1, hxle⟩ ⟨hxe.1, le_rfl⟩ hxle
    · exact hanti ⟨le_rfl, hxe.2⟩ ⟨hxge, hxt.2⟩ hxge
  refine ⟨hmax, ?_, ?_⟩
  · rw [← sub_mem_centeredRegion_iff]; simpa [add_sub_cancel_right] using hxe
  · intro xn hxn; rw [← sub_mem_centeredRegion_iff] at hxn
    have hle := hmax (xn - x₀ n) hxn
    rw [twoPathGain_eq_channelGain] at hle
    have hpt : twoPathGain p r n hL xe = channelGain p r x₀ 0 n (xe + x₀ n) := by
      simpa [add_sub_cancel_right] using twoPathGain_eq_channelGain p r x₀ n hL (xe + x₀ n)
    rwa [hpt] at hle

/-- Explicit counterexample showing the literal `0 ≤ x_n^e` lower bound in Eq. (26) fails even
when all geometry, channel, LoS-consistency, unimodality (Eqs. 22 & 25), and strict-maximality
hypotheses hold. -/
theorem exists_twoPath_neg_maximizer_violating_nonneg :
    ∃ (g : PassGeometry 1 1) (p : ChannelParams 1 1) (r : PathRealization 1 1 p.numPaths)
      (x₀ : Fin 1 → ℝ) (hL : p.numPaths 0 0 = 2) (xe : ℝ),
      g.IsValid ∧ p.IsValid ∧
      (r.aod 0 0 ⟨0, hL ▸ Nat.zero_lt_two⟩ = losAoD g x₀ 0 0 ∧
        r.pathResp 0 0 ⟨0, hL ▸ Nat.zero_lt_two⟩ = losPathResp g p x₀ 0 0 ∧
        ∀ l, r.aod 0 0 l ∈ Set.Icc 0 Real.pi) ∧
      x₀ 0 ∈ largeRegion g 0 ∧
      xe ∈ centeredRegion g 0 ∧
      virtAoDDiff r 0 ⟨0, hL ▸ Nat.zero_lt_two⟩ ⟨1, hL ▸ Nat.one_lt_two⟩ ≠ 0 ∧
      (∀ xtilde ∈ centeredRegion g 0,
        twoPathGain p r 0 hL xtilde ≤ twoPathGain p r 0 hL xe) ∧
      (∀ xtilde ∈ centeredRegion g 0, xtilde ≠ xe →
        twoPathGain p r 0 hL xtilde < twoPathGain p r 0 hL xe) ∧
      TwoPathRightDecCond g p r 0 hL xe ∧
      TwoPathLeftIncCond g p r 0 hL xe ∧
      xe < 0 := by
  let g : PassGeometry 1 1 :=
    { sx := 10, sy := 10, height := 1, yCoord := ![1], smallLength := ![1 / 2],
      userPos := ![WithLp.toLp 2 ![5, 0, 0]] }
  let p : ChannelParams 1 1 :=
    { wavelength := 1, waveIndex := 3 / 2, refGain := 1, pathLossExp := 2, powerScale := ![1],
      ricianFactor := fun _ _ ↦ 1, numPaths := fun _ _ ↦ 2 }
  let x₀ : Fin 1 → ℝ := ![5]
  let b0 : ℂ := losPathResp g p x₀ 0 0
  let targetPhase : ℂ := Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I)
  let r : PathRealization 1 1 p.numPaths :=
    { pathResp := fun _ _ l ↦ if l.1 = 0 then b0 else star (targetPhase / b0)
      aod := fun _ _ l ↦ if l.1 = 0 then losAoD g x₀ 0 0 else 0 }
  have hg : g.IsValid := by
    rw [PassGeometry.isValid_def]
    refine ⟨by norm_num, by norm_num, fun n ↦ ?_, fun n ↦ ?_, fun k ↦ ?_⟩
    · fin_cases n; simp [g]
    · fin_cases n; simp [g]; norm_num
    · fin_cases k; simp [g]; norm_num
  have hp : p.IsValid := by
    rw [ChannelParams.isValid_def]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, fun n ↦ ?_, fun _ _ ↦ by simp [p],
      fun _ _ ↦ by simp [p]⟩
    fin_cases n; simp [p]
  have haod0 : losAoD g x₀ 0 0 = Real.pi / 2 := by
    have hzero : (g.userPos 0 0 - x₀ 0) / distToUser g x₀ 0 0 = 0 := by simp [g, x₀]
    rw [losAoD_def, hzero, Real.arccos_zero]
  have hLoS :
      r.aod 0 0 ⟨0, Nat.zero_lt_two⟩ = losAoD g x₀ 0 0 ∧
        r.pathResp 0 0 ⟨0, Nat.zero_lt_two⟩ = losPathResp g p x₀ 0 0 ∧
        ∀ l, r.aod 0 0 l ∈ Set.Icc 0 Real.pi := by
    refine ⟨by simp [r], by simp [r, b0], fun l ↦ ?_⟩
    fin_cases l
    · simp only [r, ite_true, haod0, Set.mem_Icc]
      exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    · simp only [r, Nat.one_ne_zero, ite_false, Set.mem_Icc]
      exact ⟨le_rfl, le_of_lt Real.pi_pos⟩
  have hb0_ne : b0 ≠ 0 := by
    have hdist_sq : distToUser g x₀ 0 0 ^ 2 = 2 := by
      rw [distToUser_sq]; simp [g, x₀]; norm_num
    have hdist_pos : 0 < distToUser g x₀ 0 0 :=
      lt_of_pow_lt_pow_left₀ 2 (distToUser_nonneg g x₀ 0 0) (by linarith)
    have hamp :
        0 < p.refGain * distToUser g x₀ 0 0 ^ (-p.pathLossExp) *
          p.ricianFactor 0 0 / (p.ricianFactor 0 0 + 1) := by
      have : p.refGain = 1 := rfl
      have hκ : p.ricianFactor 0 0 = 1 := rfl
      have hpow : 0 < distToUser g x₀ 0 0 ^ (-p.pathLossExp) := Real.rpow_pos_of_pos hdist_pos _
      positivity
    rw [show b0 = losPathResp g p x₀ 0 0 from rfl, losPathResp_def]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hamp)))
      (Complex.exp_ne_zero _)
  let hL : p.numPaths 0 0 = 2 := rfl
  let i₀ : Fin (p.numPaths 0 0) := ⟨0, hL ▸ Nat.zero_lt_two⟩
  let i₁ : Fin (p.numPaths 0 0) := ⟨1, hL ▸ Nat.one_lt_two⟩
  have hcross : pathCross r 0 i₀ i₁ = targetPhase := by
    rw [pathCross_def]
    have hr0 : r.pathResp 0 0 i₀ = b0 := by simp [r, i₀]
    have hr1 : r.pathResp 0 0 i₁ = star (targetPhase / b0) := by
      have hne : (i₁ : ℕ) ≠ 0 := by decide
      simp [r, hne]
    rw [hr0, hr1, star_star]
    exact mul_div_cancel₀ targetPhase hb0_ne
  have harg : Complex.arg (pathCross r 0 i₀ i₁) = Real.pi / 4 := by
    rw [hcross, show targetPhase = Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) from rfl,
      Complex.arg_exp_mul_I, toIocMod_eq_self Real.two_pi_pos]
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hnorm_cross : ‖pathCross r 0 i₀ i₁‖ = 1 := by
    rw [hcross]; exact Complex.norm_exp_ofReal_mul_I _
  have hv0 : virtAoD r 0 i₀ = 0 := by
    rw [virtAoD_def, show r.aod 0 0 i₀ = Real.pi / 2 by simp [r, i₀, haod0], Real.cos_pi_div_two]
  have hv1 : virtAoD r 0 i₁ = 1 := by
    rw [virtAoD_def, show r.aod 0 0 i₁ = 0 by simp [r, show (i₁ : ℕ) ≠ 0 by decide],
      Real.cos_zero]
  have hdiff : virtAoDDiff r 0 i₀ i₁ = 1 := by rw [virtAoDDiff_def, hv0, hv1]; norm_num
  have hgain_eq : ∀ xtilde : ℝ,
      twoPathGain p r 0 hL xtilde =
        gainConstA p r 0 + 2 * Real.cos (2 * Real.pi * xtilde + Real.pi / 4) := by
    intro xtilde; rw [twoPathGain_def]
    have hlam : p.wavelength = 1 := rfl
    have hrho : p.powerScale 0 = 1 := rfl
    rw [show (⟨0, hL ▸ Nat.zero_lt_two⟩ : Fin (p.numPaths 0 0)) = i₀ from rfl,
      show (⟨1, hL ▸ Nat.one_lt_two⟩ : Fin (p.numPaths 0 0)) = i₁ from rfl,
      hnorm_cross, hdiff, harg, hlam, hrho]
    simp only [div_one, mul_one, one_pow]
  have hlt : virtAoD r 0 i₀ < virtAoD r 0 i₁ := by rw [hv0, hv1]; norm_num
  have hpi : Real.pi / 4 / (2 * Real.pi) = 1 / 8 := by field_simp [Real.pi_ne_zero]; ring
  refine ⟨g, p, r, x₀, hL, -1 / 8, hg, hp, hLoS, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by norm_num⟩
  · rw [mem_largeRegion_iff]; simp [g, x₀]; norm_num
  · rw [mem_centeredRegion_iff]; simp [g]; norm_num
  · rw [hdiff]; norm_num
  · intro xtilde _; rw [hgain_eq, hgain_eq]
    rw [show 2 * Real.pi * (-1 / 8 : ℝ) + Real.pi / 4 = 0 by ring, Real.cos_zero]
    linarith [Real.cos_le_one (2 * Real.pi * xtilde + Real.pi / 4)]
  · intro xtilde hxt hne
    rw [mem_centeredRegion_iff, show g.smallLength 0 = 1 / 2 from rfl] at hxt
    rw [hgain_eq, hgain_eq,
      show 2 * Real.pi * (-1 / 8 : ℝ) + Real.pi / 4 = 0 by ring, Real.cos_zero]
    have hlt1 : Real.cos (2 * Real.pi * xtilde + Real.pi / 4) < 1 := by
      refine lt_of_le_of_ne (Real.cos_le_one _) fun hcos1 ↦ ?_
      rcases (Real.cos_eq_one_iff (2 * Real.pi * xtilde + Real.pi / 4)).mp hcos1 with ⟨k, hk⟩
      have hlo : -(Real.pi / 4) ≤ 2 * Real.pi * xtilde + Real.pi / 4 := by
        nlinarith [Real.pi_pos, hxt.1]
      have hhi : 2 * Real.pi * xtilde + Real.pi / 4 ≤ 3 * Real.pi / 4 := by
        nlinarith [Real.pi_pos, hxt.2]
      rw [← hk] at hlo hhi
      have hk1 : (-1 : ℝ) < (k : ℝ) := by nlinarith [Real.pi_pos]
      have hk2 : (k : ℝ) < (1 : ℝ) := by nlinarith [Real.pi_pos]
      have hk0 : k = 0 := by
        have hk1z : (-1 : ℤ) < k := by exact_mod_cast hk1
        have hk2z : k < (1 : ℤ) := by exact_mod_cast hk2
        omega
      rw [hk0, Int.cast_zero, zero_mul] at hk
      exact hne (by nlinarith [Real.pi_pos])
    linarith
  · rw [twoPathRightDecCond_def]; refine ⟨0, ?_⟩
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h),
      show (⟨0, hL ▸ Nat.zero_lt_two⟩ : Fin (p.numPaths 0 0)) = i₀ from rfl,
      show (⟨1, hL ▸ Nat.one_lt_two⟩ : Fin (p.numPaths 0 0)) = i₁ from rfl,
      hdiff, harg, show g.smallLength 0 = 1 / 2 from rfl, show p.wavelength = 1 from rfl, hpi]
    norm_num
  · rw [twoPathLeftIncCond_def]; refine ⟨0, ?_⟩
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h),
      show (⟨0, hL ▸ Nat.zero_lt_two⟩ : Fin (p.numPaths 0 0)) = i₀ from rfl,
      show (⟨1, hL ▸ Nat.one_lt_two⟩ : Fin (p.numPaths 0 0)) = i₁ from rfl,
      hdiff, harg, show g.smallLength 0 = 1 / 2 from rfl, show p.wavelength = 1 from rfl, hpi]
    norm_num

/-- Global peak value attained by every integer-shifted peak `x_★` in Eq. (28). -/
theorem twoPath_peak_eq_upperBound {N K : ℕ} [NeZero K] (p : ChannelParams N K)
    (r : PathRealization N K p.numPaths) (x₀ : Fin N → ℝ) (n : Fin N)
    (hL : p.numPaths 0 n = 2) (hlam : 0 < p.wavelength)
    (hϑ : virtAoDDiff r n ⟨0, hL ▸ Nat.zero_lt_two⟩ ⟨1, hL ▸ Nat.one_lt_two⟩ ≠ 0)
    (z₃ : ℤ) :
    let i₀ : Fin (p.numPaths 0 n) := ⟨0, hL ▸ Nat.zero_lt_two⟩
    let i₁ : Fin (p.numPaths 0 n) := ⟨1, hL ▸ Nat.one_lt_two⟩
    let xstar := p.wavelength / virtAoDDiff r n i₀ i₁ *
      ((z₃ : ℝ) - Complex.arg (pathCross r n i₀ i₁) / (2 * Real.pi)) + x₀ n
    channelGain p r x₀ 0 n xstar =
      gainConstA p r n + 2 * p.powerScale n ^ 2 * ‖pathCross r n i₀ i₁‖ ∧
      ∀ xn : ℝ, channelGain p r x₀ 0 n xn ≤ channelGain p r x₀ 0 n xstar := by
  intro i₀ i₁ xstar
  have hstar_val :
      channelGain p r x₀ 0 n xstar =
        gainConstA p r n + 2 * p.powerScale n ^ 2 * ‖pathCross r n i₀ i₁‖ := by
    rw [← twoPathGain_eq_channelGain p r x₀ n hL xstar, twoPathGain_def]
    have harg :
        2 * Real.pi / p.wavelength * (xstar - x₀ n) * virtAoDDiff r n i₀ i₁ +
            Complex.arg (pathCross r n i₀ i₁) = (z₃ : ℝ) * (2 * Real.pi) := by
      dsimp only [xstar]
      have hlam_ne : p.wavelength ≠ 0 := ne_of_gt hlam
      have hne : virtAoDDiff r n i₀ i₁ ≠ 0 := hϑ
      have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp [hlam_ne, hne, hpi_ne]
      ring
    rw [harg, Real.cos_int_mul_two_pi, mul_one]
  refine ⟨hstar_val, fun xn ↦ ?_⟩
  rw [hstar_val, ← twoPathGain_eq_channelGain p r x₀ n hL xn, twoPathGain_def]
  have hamp : 0 ≤ 2 * p.powerScale n ^ 2 * ‖pathCross r n i₀ i₁‖ := by positivity
  linarith [mul_le_of_le_one_right hamp (Real.cos_le_one
    (2 * Real.pi / p.wavelength * (xn - x₀ n) * virtAoDDiff r n i₀ i₁ +
      Complex.arg (pathCross r n i₀ i₁)))]

/-- When `D_n > λ / |ϑ_n^{0,1}|` (in fact `≥`), there exists `z₃ : ℤ` placing the global peak
`x_★` of Eq. (28) inside `smallRegion g x₀ n`. -/
theorem exists_twoPath_peak_mem_smallRegion {N K : ℕ} [NeZero K] (g : PassGeometry N K)
    (p : ChannelParams N K) (r : PathRealization N K p.numPaths) (x₀ : Fin N → ℝ) (n : Fin N)
    (hL : p.numPaths 0 n = 2) (hlam : 0 < p.wavelength)
    (hϑ : virtAoDDiff r n ⟨0, hL ▸ Nat.zero_lt_two⟩ ⟨1, hL ▸ Nat.one_lt_two⟩ ≠ 0)
    (hD : p.wavelength /
        |virtAoDDiff r n ⟨0, hL ▸ Nat.zero_lt_two⟩ ⟨1, hL ▸ Nat.one_lt_two⟩| <
      g.smallLength n) :
    ∃ z₃ : ℤ,
      let i₀ : Fin (p.numPaths 0 n) := ⟨0, hL ▸ Nat.zero_lt_two⟩
      let i₁ : Fin (p.numPaths 0 n) := ⟨1, hL ▸ Nat.one_lt_two⟩
      let xstar := p.wavelength / virtAoDDiff r n i₀ i₁ *
        ((z₃ : ℝ) - Complex.arg (pathCross r n i₀ i₁) / (2 * Real.pi)) + x₀ n
      xstar ∈ smallRegion g x₀ n ∧
        ∀ xn : ℝ, channelGain p r x₀ 0 n xn ≤ channelGain p r x₀ 0 n xstar := by
  set i₀ : Fin (p.numPaths 0 n) := ⟨0, hL ▸ Nat.zero_lt_two⟩
  set i₁ : Fin (p.numPaths 0 n) := ⟨1, hL ▸ Nat.one_lt_two⟩
  have hlam_ne : p.wavelength ≠ 0 := ne_of_gt hlam
  have hlen : 1 ≤ g.smallLength n * |virtAoDDiff r n i₀ i₁| / p.wavelength := by
    have h1 := mul_le_mul_of_nonneg_right (le_of_lt hD) (abs_nonneg (virtAoDDiff r n i₀ i₁))
    rw [div_mul_cancel₀ _ (abs_ne_zero.mpr hϑ)] at h1
    exact (one_le_div hlam).mpr h1
  rcases lt_or_gt_of_ne hϑ with hneg | hpos
  · set a : ℝ := g.smallLength n * virtAoDDiff r n i₀ i₁ / (2 * p.wavelength) +
      Complex.arg (pathCross r n i₀ i₁) / (2 * Real.pi)
    set b : ℝ := -(g.smallLength n * virtAoDDiff r n i₀ i₁ / (2 * p.wavelength)) +
      Complex.arg (pathCross r n i₀ i₁) / (2 * Real.pi)
    have hba : 1 ≤ b - a := by
      have : b - a = g.smallLength n * (-virtAoDDiff r n i₀ i₁) / p.wavelength := by
        dsimp only [a, b]; ring
      rwa [this, ← abs_of_neg hneg]
    refine ⟨⌈a⌉, ?_, (twoPath_peak_eq_upperBound p r x₀ n hL hlam hϑ ⌈a⌉).2⟩
    rw [← sub_mem_centeredRegion_iff, mem_centeredRegion_iff, add_sub_cancel_right]
    have hdiv_neg : p.wavelength / virtAoDDiff r n i₀ i₁ < 0 := div_neg_of_pos_of_neg hlam hneg
    have h1 := mul_le_mul_of_nonpos_left (by linarith [Int.ceil_lt_add_one a] : (⌈a⌉ : ℝ) ≤ b)
      (le_of_lt hdiv_neg)
    have h2 := mul_le_mul_of_nonpos_left (Int.le_ceil a) (le_of_lt hdiv_neg)
    have hlo_eq : p.wavelength / virtAoDDiff r n i₀ i₁ *
        (b - Complex.arg (pathCross r n i₀ i₁) / (2 * Real.pi)) = -(g.smallLength n / 2) := by
      dsimp only [b]; field_simp [hlam_ne, hϑ]; ring
    have hhi_eq : p.wavelength / virtAoDDiff r n i₀ i₁ *
        (a - Complex.arg (pathCross r n i₀ i₁) / (2 * Real.pi)) = g.smallLength n / 2 := by
      dsimp only [a]; field_simp [hlam_ne, hϑ]; ring
    exact ⟨by linarith, by linarith⟩
  · set a : ℝ := -(g.smallLength n * virtAoDDiff r n i₀ i₁ / (2 * p.wavelength)) +
      Complex.arg (pathCross r n i₀ i₁) / (2 * Real.pi)
    set b : ℝ := g.smallLength n * virtAoDDiff r n i₀ i₁ / (2 * p.wavelength) +
      Complex.arg (pathCross r n i₀ i₁) / (2 * Real.pi)
    have hba : 1 ≤ b - a := by
      have : b - a = g.smallLength n * virtAoDDiff r n i₀ i₁ / p.wavelength := by
        dsimp only [a, b]; ring
      rwa [this, ← abs_of_pos hpos]
    refine ⟨⌈a⌉, ?_, (twoPath_peak_eq_upperBound p r x₀ n hL hlam hϑ ⌈a⌉).2⟩
    rw [← sub_mem_centeredRegion_iff, mem_centeredRegion_iff, add_sub_cancel_right]
    have hdiv_pos : 0 < p.wavelength / virtAoDDiff r n i₀ i₁ := div_pos hlam hpos
    have h1 := mul_le_mul_of_nonneg_left (Int.le_ceil a) (le_of_lt hdiv_pos)
    have h2 := mul_le_mul_of_nonneg_left (by linarith [Int.ceil_lt_add_one a] : (⌈a⌉ : ℝ) ≤ b)
      (le_of_lt hdiv_pos)
    have hlo_eq : p.wavelength / virtAoDDiff r n i₀ i₁ *
        (a - Complex.arg (pathCross r n i₀ i₁) / (2 * Real.pi)) = -(g.smallLength n / 2) := by
      dsimp only [a]; field_simp [hlam_ne, hϑ]; ring
    have hhi_eq : p.wavelength / virtAoDDiff r n i₀ i₁ *
        (b - Complex.arg (pathCross r n i₀ i₁) / (2 * Real.pi)) = g.smallLength n / 2 := by
      dsimp only [b]; field_simp [hlam_ne, hϑ]; ring
    exact ⟨by linarith, by linarith⟩

end Papers.arxiv_2610_30670

end
