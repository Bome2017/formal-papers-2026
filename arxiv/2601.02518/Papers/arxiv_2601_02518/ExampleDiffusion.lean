module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Carlos A. Cadavid, Paulina Hoyos, Jay Jorgenson, Lejla Smajlović, and J. D. Vélez,
"Diffusion Computation versus Quantum Computation: A Comparative Model for Order Finding and
Factoring", arXiv:2601.02518 (v1), https://arxiv.org/abs/2601.02518. Original paper copyright
(c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2601_02518.ExampleCore
public import Papers.arxiv_2601_02518.OrderFinding

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.Prime

/-!
# Example 1: Diffusion Order Finding and Exact Stabilization Threshold for `N = 299`

Formalization of Subsection 8.1 of Cadavid, Hoyos, Jorgenson, Smajlović, and
Vélez (`arXiv:2601.02518v1`): for $N = 299 = 13 \cdot 23$ and
$b = 3 \in (\mathbb{Z}/299\mathbb{Z})^\ast$ of multiplicative order $r = 33$, proves both recovery
under the theoretical bound $n \ge 4 (M + 1)(\log_2 N + 2)$ and the sharp numerical stabilization
threshold `round (1 / dyadicHeatKernel 299 b n 1) = 33 ↔ 17 ≤ n` via explicit Taylor enclosures on
the eigenvalues of the half-lazy dyadic walk on $\mathbb{Z}/33\mathbb{Z}$.

## Main declarations

- `Papers.arxiv_2601_02518.example1Unit`,
  `Papers.arxiv_2601_02518.example1_params`,
  `Papers.arxiv_2601_02518.orderOf_example1Unit`,
  `Papers.arxiv_2601_02518.odd_orderOf_example1Unit`: unit
  $b = 3 \in (\mathbb{Z}/299\mathbb{Z})^\ast$ and exact odd order $r = 33$.
- `Papers.arxiv_2601_02518.round_inv_dyadicHeatKernel_example1Unit_of_step_bound`: diffusion
  order-finding recovery above the theoretical step bound.
- `Papers.arxiv_2601_02518.round_inv_dyadicHeatKernel_example1Unit_iff`: exact stabilization
  threshold `round (1 / dyadicHeatKernel 299 example1Unit n 1) = 33 ↔ 17 ≤ n`.

## Source correspondence

Corresponds to Subsection 8.1 of
`main_Jan1_PH_final.tex` (`arXiv:2601.02518v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_02518

open scoped BigOperators

/-! ### Example 1 (`N = 299 = 13 * 23`, `b = 3`): basic parameters and theoretical bound -/

/-- The unit `b = 3 ∈ (ZMod 299)ˣ` from Example 1, with inverse `100` (`3 * 100 = 300 ≡ 1`). -/
def example1Unit : (ZMod 299)ˣ :=
  Units.mkOfMulEqOne (3 : ZMod 299) (100 : ZMod 299)
    (by exact zmod_mul_eq_one_of_mod (by norm_num) (by norm_num))

/-- Residue and inverse characterization for `example1Unit`. -/
theorem example1Unit_def :
    (example1Unit : ZMod 299) = 3 ∧ ((example1Unit⁻¹ : (ZMod 299)ˣ) : ZMod 299) = 100 := by
  unfold example1Unit
  exact ⟨rfl, rfl⟩

@[simp]
theorem val_example1Unit : (example1Unit : ZMod 299) = 3 :=
  example1Unit_def.1

/-- Arithmetic parameters for Example 1 (`N = 299 = 13 * 23`, `b = 3`, `M = 9`). -/
theorem example1_params :
    299 = 13 * 23 ∧ Nat.Prime 13 ∧ Nat.Prime 23 ∧ Odd 299 ∧
      (Nat.primeFactors 299).card = 2 ∧ Nat.Coprime 3 299 ∧ dyadicBound 299 = 9 := by
  have hp13 : Nat.Prime 13 := by norm_num
  have hp23 : Nat.Prime 23 := by norm_num
  have hcard :=
    (card_primeFactors_mul_of_primes (N := 299) (by norm_num) hp13 hp23 (by norm_num)).2
  refine ⟨by norm_num, hp13, hp23, ⟨149, by norm_num⟩, hcard, by norm_num, ?_⟩
  rw [dyadicBound_def]
  norm_num

/-- The multiplicative order of `3` modulo `299` equals `33`. -/
theorem orderOf_example1Unit : orderOf example1Unit = 33 := by
  unfold example1Unit
  have hpow33 :
      (Units.mkOfMulEqOne (3 : ZMod 299) (100 : ZMod 299)
        (by exact zmod_mul_eq_one_of_mod (by norm_num) (by norm_num))) ^ 33 = 1 :=
    unit_pow_eq_one (by norm_num) (by norm_num) (by decide : powMod64 3 33 299 = 1)
  have hpf : (33 : ℕ).primeFactors = {3, 11} :=
    (card_primeFactors_mul_of_primes (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  refine orderOf_eq_of_pow_eq_one (by norm_num) hpow33 fun p hp ↦ ?_
  rw [hpf] at hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl
  · exact unit_pow_ne_one (r := 139) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide)
  · exact unit_pow_ne_one (r := 27) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide)

/-- The multiplicative order of `example1Unit` is odd (`33 = 2 * 16 + 1`). -/
theorem odd_orderOf_example1Unit : Odd (orderOf example1Unit) := by
  rw [orderOf_example1Unit]
  exact ⟨16, by norm_num⟩

/-- For every step count `n` above the theoretical diffusion bound
`4 * (dyadicBound 299 + 1) * (log_2 299 + 2)`, rounding `1 / p_n(1)` recovers `33`. -/
theorem round_inv_dyadicHeatKernel_example1Unit_of_step_bound {n : ℕ}
    (hn : 4 * ((dyadicBound 299 : ℝ) + 1) * (Real.logb 2 (299 : ℝ) + 2) ≤ (n : ℝ)) :
    round (1 / dyadicHeatKernel 299 example1Unit n 1) = 33 := by
  have hn' :
      4 * (((Nat.log 2 299 + 1 : ℕ) : ℝ) + 1) * (Real.logb 2 (299 : ℝ) + 2) ≤ (n : ℝ) := by
    rwa [← dyadicBound_def]
  simpa [orderOf_example1Unit] using
    round_inv_dyadicHeatKernel_one_eq_orderOf_of_step_bound (N := 299) (by norm_num)
      example1Unit hn'

/-! ### Exact numerical stabilization threshold `n ≥ 17` for Example 1 -/

private lemma cos_lt_taylor4 {x : ℝ} (hx0 : 0 < x) :
    Real.cos x < 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  let f : ℝ → ℝ := fun t ↦ 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t
  have hderiv : ∀ t : ℝ, deriv f t = -(t - t ^ 3 / 6) + Real.sin t := fun t ↦ by
    have hd1 : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2 / 2) (0 - (2 : ℕ) * t ^ (2 - 1) / 2) t :=
      HasDerivAt.sub (hasDerivAt_const t (1 : ℝ)) ((hasDerivAt_pow 2 t).div_const 2)
    have hd2 :
        HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2 / 2 + s ^ 4 / 24)
          ((0 - (2 : ℕ) * t ^ (2 - 1) / 2) + (4 : ℕ) * t ^ (4 - 1) / 24) t :=
      HasDerivAt.add hd1 ((hasDerivAt_pow 4 t).div_const 24)
    have hd :
        HasDerivAt f
          (((0 - (2 : ℕ) * t ^ (2 - 1) / 2) + (4 : ℕ) * t ^ (4 - 1) / 24) - (-Real.sin t)) t :=
      HasDerivAt.sub hd2 (Real.hasDerivAt_cos t)
    rw [hd.deriv]; push_cast; ring
  have hmono : StrictMonoOn f (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) (by fun_prop) fun t ht ↦ ?_
    rw [interior_Ici, Set.mem_Ioi] at ht
    rw [hderiv t]
    linarith [Real.sin_gt_sub_cube ht]
  have h0 : f 0 < f x := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx0.le) hx0
  simp only [f, Real.cos_zero] at h0
  linarith

private lemma cos_gt_taylor6 {x : ℝ} (hx0 : 0 < x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 < Real.cos x := by
  let g : ℝ → ℝ := fun t ↦ Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120)
  have hg_deriv : ∀ t : ℝ, deriv g t = Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24) := fun t ↦ by
    have hd1 : HasDerivAt (fun s : ℝ ↦ s - s ^ 3 / 6) (1 - (3 : ℕ) * t ^ (3 - 1) / 6) t :=
      HasDerivAt.sub (hasDerivAt_id t) ((hasDerivAt_pow 3 t).div_const 6)
    have hd2 :
        HasDerivAt (fun s : ℝ ↦ s - s ^ 3 / 6 + s ^ 5 / 120)
          ((1 - (3 : ℕ) * t ^ (3 - 1) / 6) + (5 : ℕ) * t ^ (5 - 1) / 120) t :=
      HasDerivAt.add hd1 ((hasDerivAt_pow 5 t).div_const 120)
    have hd :
        HasDerivAt g
          (Real.cos t - ((1 - (3 : ℕ) * t ^ (3 - 1) / 6) + (5 : ℕ) * t ^ (5 - 1) / 120)) t :=
      HasDerivAt.sub (Real.hasDerivAt_sin t) hd2
    rw [hd.deriv]; push_cast; ring
  have hg_anti : StrictAntiOn g (Set.Ici 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici 0) (by fun_prop) fun t ht ↦ ?_
    rw [interior_Ici, Set.mem_Ioi] at ht
    rw [hg_deriv t]
    linarith [cos_lt_taylor4 ht]
  let h : ℝ → ℝ := fun t ↦ Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720)
  have hh_deriv : ∀ t : ℝ, deriv h t = -g t := fun t ↦ by
    have hp1 : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2 / 2) (0 - (2 : ℕ) * t ^ (2 - 1) / 2) t :=
      HasDerivAt.sub (hasDerivAt_const t (1 : ℝ)) ((hasDerivAt_pow 2 t).div_const 2)
    have hp2 :
        HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2 / 2 + s ^ 4 / 24)
          ((0 - (2 : ℕ) * t ^ (2 - 1) / 2) + (4 : ℕ) * t ^ (4 - 1) / 24) t :=
      HasDerivAt.add hp1 ((hasDerivAt_pow 4 t).div_const 24)
    have hp3 :
        HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720)
          (((0 - (2 : ℕ) * t ^ (2 - 1) / 2) + (4 : ℕ) * t ^ (4 - 1) / 24) -
            (6 : ℕ) * t ^ (6 - 1) / 720) t :=
      HasDerivAt.sub hp2 ((hasDerivAt_pow 6 t).div_const 720)
    have hd :
        HasDerivAt h
          (-Real.sin t - (((0 - (2 : ℕ) * t ^ (2 - 1) / 2) + (4 : ℕ) * t ^ (4 - 1) / 24) -
            (6 : ℕ) * t ^ (6 - 1) / 720)) t :=
      HasDerivAt.sub (Real.hasDerivAt_cos t) hp3
    rw [hd.deriv]; simp only [g]; push_cast; ring
  have hh_mono : StrictMonoOn h (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) (by fun_prop) fun t ht ↦ ?_
    rw [interior_Ici, Set.mem_Ioi] at ht
    have hg0 : g t < g 0 := hg_anti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht.le) ht
    have hg0_val : g 0 = 0 := by simp [g]
    rw [hg0_val] at hg0
    rw [hh_deriv t]; linarith
  have hh0 : h 0 < h x := hh_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx0.le) hx0
  have hh0_val : h 0 = 0 := by simp [h]
  rw [hh0_val] at hh0
  dsimp [h] at hh0
  linarith

private def cos33UpperD (d : ℕ) : ℚ :=
  if d ≤ 8 then
    1 - (2 * (d : ℚ) * (314 / 100) / 33) ^ 2 / 2 +
      (2 * (d : ℚ) * (314 / 100) / 33) ^ 4 / 24
  else
    -1 + (((33 - 2 * d : ℕ) : ℚ) * (315 / 100) / 33) ^ 2 / 2

private def cos33Upper (m : ℕ) : ℚ :=
  cos33UpperD (min m (33 - m))

private lemma cos_two_pi_div_33_le (k t : ℕ) (hk1 : 1 ≤ k) (hkr : k < 33) :
    Real.cos (2 * Real.pi * (k : ℝ) * (2 ^ t : ℝ) / 33) ≤
      (cos33Upper ((k * 2 ^ t) % 33) : ℝ) := by
  set m := (k * 2 ^ t) % 33
  have hm_lt : m < 33 := Nat.mod_lt _ (by norm_num)
  have hm_pos : 0 < m := by
    refine Nat.pos_of_ne_zero fun h0 ↦ ?_
    have hdvd : 33 ∣ k * 2 ^ t := Nat.dvd_of_mod_eq_zero h0
    have hcop : Nat.Coprime 33 (2 ^ t) := (by norm_num : Nat.Coprime 33 2).pow_right t
    have hk_dvd : 33 ∣ k := hcop.dvd_of_dvd_mul_right hdvd
    have := Nat.le_of_dvd hk1 hk_dvd
    omega
  have hperiod :
      Real.cos (2 * Real.pi * (k : ℝ) * (2 ^ t : ℝ) / 33) =
        Real.cos (2 * Real.pi * (m : ℝ) / 33) := by
    have hdiv : (k * 2 ^ t : ℕ) = m + 33 * ((k * 2 ^ t) / 33) := (Nat.mod_add_div _ 33).symm
    have harg :
        2 * Real.pi * (k : ℝ) * (2 ^ t : ℝ) / 33 =
          2 * Real.pi * (m : ℝ) / 33 + (((k * 2 ^ t) / 33 : ℕ) : ℝ) * (2 * Real.pi) := by
      have hcast : (k : ℝ) * (2 ^ t : ℝ) = (m : ℝ) + 33 * (((k * 2 ^ t) / 33 : ℕ) : ℝ) := by
        exact_mod_cast hdiv
      rw [mul_assoc (2 * Real.pi), hcast]
      ring
    rw [harg, Real.cos_add_nat_mul_two_pi]
  rw [hperiod, cos33Upper]
  set d := min m (33 - m)
  have hd_pos : 0 < d := by simp [d]; omega
  have hcos_d : Real.cos (2 * Real.pi * (m : ℝ) / 33) = Real.cos (2 * Real.pi * (d : ℝ) / 33) := by
    by_cases hm16 : m ≤ 16
    · rw [show d = m from min_eq_left (by omega)]
    · rw [show d = 33 - m from min_eq_right (by omega), Nat.cast_sub (by omega : m ≤ 33)]
      have harg :
          (2 * Real.pi * (((33 : ℕ) : ℝ) - (m : ℝ)) / 33 : ℝ) =
            2 * Real.pi - 2 * Real.pi * (m : ℝ) / 33 := by
        push_cast; ring
      rw [harg, Real.cos_two_pi_sub]
  rw [hcos_d, cos33UpperD]
  split_ifs with hd8
  · set θ := 2 * Real.pi * (d : ℝ) / 33
    set x0 : ℝ := 2 * (d : ℝ) * (314 / 100) / 33
    have hx0_pos : 0 < x0 := by positivity
    have hθ_gt : x0 < θ := by
      dsimp [x0, θ]
      have hpi := Real.pi_gt_d2
      have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
      nlinarith
    have hθ_lt : θ < 2 := by
      dsimp [θ]
      have hpi := Real.pi_lt_d2
      have hdR : (d : ℝ) ≤ 8 := by exact_mod_cast hd8
      nlinarith
    have hpoly_anti : 1 - θ ^ 2 / 2 + θ ^ 4 / 24 ≤ 1 - x0 ^ 2 / 2 + x0 ^ 4 / 24 := by
      have hdiff :
          (1 - x0 ^ 2 / 2 + x0 ^ 4 / 24) - (1 - θ ^ 2 / 2 + θ ^ 4 / 24) =
            (θ ^ 2 - x0 ^ 2) * (12 - (θ ^ 2 + x0 ^ 2)) / 24 := by ring
      have hsq : x0 ^ 2 < θ ^ 2 :=
        pow_lt_pow_left₀ hθ_gt hx0_pos.le (by norm_num)
      have hsum_sq : θ ^ 2 + x0 ^ 2 < 12 := by nlinarith
      linarith [div_pos (mul_pos (sub_pos.mpr hsq) (sub_pos.mpr hsum_sq))
        (by norm_num : (0 : ℝ) < 24)]
    have hcos_lt := (cos_lt_taylor4 (lt_trans hx0_pos hθ_gt)).le
    push_cast
    exact hcos_lt.trans hpoly_anti
  · set c : ℕ := 33 - 2 * d
    have hc_pos : 0 < c := by simp [d] at hd8 ⊢; omega
    set φ : ℝ := (c : ℝ) * Real.pi / 33
    set y0 : ℝ := (c : ℝ) * (315 / 100) / 33
    have hcos_neg : Real.cos (2 * Real.pi * (d : ℝ) / 33) = -Real.cos φ := by
      have h2d : 2 * d ≤ 33 := by simp [d]; omega
      have harg : 2 * Real.pi * (d : ℝ) / 33 = Real.pi - φ := by
        dsimp [φ, c]
        rw [Nat.cast_sub h2d]
        push_cast; ring
      rw [harg, Real.cos_pi_sub]
    rw [hcos_neg]
    have hφ_pos : 0 < φ := by dsimp [φ]; positivity
    have hφ_lt : φ < y0 := by
      dsimp [φ, y0]
      have hpi := Real.pi_lt_d2
      have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc_pos
      nlinarith
    have hsq : φ ^ 2 ≤ y0 ^ 2 :=
      (pow_lt_pow_left₀ hφ_lt hφ_pos.le (by norm_num)).le
    have hcos_lb := Real.one_sub_sq_div_two_le_cos (x := φ)
    have hgoal : -Real.cos φ ≤ -1 + y0 ^ 2 / 2 := by linarith
    push_cast
    exact hgoal

private lemma dyadicHalfLazyEig_33_9_shift (k k₀ s : ℕ)
    (hs : ∀ t ∈ Finset.range 10, (k * 2 ^ t) % 33 = (k₀ * 2 ^ ((t + s) % 10)) % 33) :
    dyadicHalfLazyEig 33 9 k = dyadicHalfLazyEig 33 9 k₀ := by
  have hcos_mod : ∀ a b : ℕ, a % 33 = b % 33 →
      Real.cos (2 * Real.pi * (a : ℝ) / 33) = Real.cos (2 * Real.pi * (b : ℝ) / 33) := by
    intro a b hab
    have ha : (a : ℝ) = ((a % 33 : ℕ) : ℝ) + 33 * ((a / 33 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mod_add_div a 33).symm
    have hb : (b : ℝ) = ((b % 33 : ℕ) : ℝ) + 33 * ((b / 33 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mod_add_div b 33).symm
    have h1 : 2 * Real.pi * (a : ℝ) / 33 =
        2 * Real.pi * ((a % 33 : ℕ) : ℝ) / 33 + ((a / 33 : ℕ) : ℝ) * (2 * Real.pi) := by
      rw [ha]; ring
    have h2 : 2 * Real.pi * (b : ℝ) / 33 =
        2 * Real.pi * ((b % 33 : ℕ) : ℝ) / 33 + ((b / 33 : ℕ) : ℝ) * (2 * Real.pi) := by
      rw [hb]; ring
    rw [h1, h2, Real.cos_add_nat_mul_two_pi, Real.cos_add_nat_mul_two_pi, hab]
  have hsum_eq :
      ∑ t ∈ Finset.range 10, Real.cos (2 * Real.pi * (k : ℝ) * (2 ^ t : ℝ) / 33) =
        ∑ t ∈ Finset.range 10, Real.cos (2 * Real.pi * (k₀ : ℝ) * (2 ^ t : ℝ) / 33) := by
    refine Finset.sum_bij (fun t _ ↦ (t + s) % 10)
      (fun t _ ↦ Finset.mem_range.mpr (Nat.mod_lt _ (by norm_num)))
      (fun t₁ ht₁ t₂ ht₂ heq ↦ ?_)
      (fun u hu ↦ ⟨(u + (10 - s % 10)) % 10, Finset.mem_range.mpr (Nat.mod_lt _ (by norm_num)), ?_⟩)
      (fun t ht ↦ ?_)
    · rw [Finset.mem_range] at ht₁ ht₂; omega
    · rw [Finset.mem_range] at hu; omega
    · have hmod := hs t ht
      have hrew1 : 2 * Real.pi * (k : ℝ) * (2 ^ t : ℝ) / 33 =
          2 * Real.pi * ((k * 2 ^ t : ℕ) : ℝ) / 33 := by push_cast; ring
      have hrew2 : 2 * Real.pi * (k₀ : ℝ) * (2 ^ ((t + s) % 10) : ℝ) / 33 =
          2 * Real.pi * ((k₀ * 2 ^ ((t + s) % 10) : ℕ) : ℝ) / 33 := by push_cast; ring
      rw [hrew1, hrew2]
      exact hcos_mod _ _ hmod
  rw [dyadicHalfLazyEig_def, dyadicHalfLazyEig_def, dyadicWalkEig_def, dyadicWalkEig_def]
  have h9 : (9 + 1 : ℕ) = 10 := rfl
  have h33 : ((33 : ℕ) : ℝ) = 33 := by norm_num
  rw [h9, h33, hsum_eq]

private lemma dyadicHalfLazyEig_33_9_rep_le (k : ℕ) (hk1 : 1 ≤ k) (hkr : k < 33) (q : ℚ)
    (hq : (1 + (1 / 10 : ℚ) *
      (cos33Upper ((k * 1) % 33) + cos33Upper ((k * 2) % 33) + cos33Upper ((k * 4) % 33) +
       cos33Upper ((k * 8) % 33) + cos33Upper ((k * 16) % 33) + cos33Upper ((k * 32) % 33) +
       cos33Upper ((k * 64) % 33) + cos33Upper ((k * 128) % 33) + cos33Upper ((k * 256) % 33) +
       cos33Upper ((k * 512) % 33))) / 2 ≤ q) :
    dyadicHalfLazyEig 33 9 k ≤ (q : ℝ) := by
  rw [dyadicHalfLazyEig_def, dyadicWalkEig_def]
  have hsum :
      ∑ t ∈ Finset.range (9 + 1), Real.cos (2 * Real.pi * (k : ℝ) * (2 ^ t : ℝ) / 33) ≤
        ∑ t ∈ Finset.range 10, (cos33Upper ((k * 2 ^ t) % 33) : ℝ) :=
    Finset.sum_le_sum fun t _ ↦ cos_two_pi_div_33_le k t hk1 hkr
  have hexp :
      ∑ t ∈ Finset.range 10, (cos33Upper ((k * 2 ^ t) % 33) : ℝ) =
        (((cos33Upper ((k * 1) % 33) + cos33Upper ((k * 2) % 33) + cos33Upper ((k * 4) % 33) +
           cos33Upper ((k * 8) % 33) + cos33Upper ((k * 16) % 33) + cos33Upper ((k * 32) % 33) +
           cos33Upper ((k * 64) % 33) + cos33Upper ((k * 128) % 33) + cos33Upper ((k * 256) % 33) +
           cos33Upper ((k * 512) % 33)) : ℚ) : ℝ) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num
  have hcast := Rat.cast_mono (K := ℝ) hq
  push_cast at hcast
  rw [hexp] at hsum
  push_cast at hsum
  linarith

private lemma dyadicHalfLazyEig_33_9_upper :
    (∑ k ∈ Finset.Ico 1 33, (dyadicHalfLazyEig 33 9 k) ^ 17) < 1 / 65 := by
  have hb1 : dyadicHalfLazyEig 33 9 1 ≤ 17 / 25 := by
    simpa using dyadicHalfLazyEig_33_9_rep_le 1 (by norm_num) (by norm_num) (17 / 25)
      (by norm_num [cos33Upper, cos33UpperD])
  have hb3 : dyadicHalfLazyEig 33 9 3 ≤ 47 / 100 := by
    simpa using dyadicHalfLazyEig_33_9_rep_le 3 (by norm_num) (by norm_num) (47 / 100)
      (by norm_num [cos33Upper, cos33UpperD])
  have hb5 : dyadicHalfLazyEig 33 9 5 ≤ 47 / 100 := by
    simpa using dyadicHalfLazyEig_33_9_rep_le 5 (by norm_num) (by norm_num) (47 / 100)
      (by norm_num [cos33Upper, cos33UpperD])
  have hb11 : dyadicHalfLazyEig 33 9 11 ≤ 47 / 100 := by
    simpa using dyadicHalfLazyEig_33_9_rep_le 11 (by norm_num) (by norm_num) (47 / 100)
      (by norm_num [cos33Upper, cos33UpperD])
  let S : Finset ℕ := {1, 2, 4, 8, 16, 17, 25, 29, 31, 32}
  have hbound : ∀ k ∈ Finset.Ico 1 33,
      dyadicHalfLazyEig 33 9 k ≤ if k ∈ S then (17 / 25 : ℝ) else (47 / 100 : ℝ) := by
    intro k hk
    have horb :
        (∃ s ∈ Finset.range 10, ∀ t ∈ Finset.range 10,
          (k * 2 ^ t) % 33 = (1 * 2 ^ ((t + s) % 10)) % 33) ∨
        (k ∉ S ∧ (
          (∃ s ∈ Finset.range 10, ∀ t ∈ Finset.range 10,
            (k * 2 ^ t) % 33 = (3 * 2 ^ ((t + s) % 10)) % 33) ∨
          (∃ s ∈ Finset.range 10, ∀ t ∈ Finset.range 10,
            (k * 2 ^ t) % 33 = (5 * 2 ^ ((t + s) % 10)) % 33) ∨
          (∃ s ∈ Finset.range 10, ∀ t ∈ Finset.range 10,
            (k * 2 ^ t) % 33 = (11 * 2 ^ ((t + s) % 10)) % 33))) := by
      revert k hk; decide
    rcases horb with ⟨s, hs10, hs⟩ | ⟨hkS, hrest⟩
    · have hkS : k ∈ S := by
        have h1 : ∀ m ∈ Finset.Ico 1 33,
            (∃ s ∈ Finset.range 10, ∀ t ∈ Finset.range 10,
              (m * 2 ^ t) % 33 = (1 * 2 ^ ((t + s) % 10)) % 33) → m ∈ S := by decide
        exact h1 k hk ⟨s, hs10, hs⟩
      simp only [hkS, ↓reduceIte]
      rw [dyadicHalfLazyEig_33_9_shift k 1 s hs]
      exact hb1
    · simp only [hkS, ↓reduceIte]
      rcases hrest with ⟨s, _, hs⟩ | ⟨s, _, hs⟩ | ⟨s, _, hs⟩
      · rw [dyadicHalfLazyEig_33_9_shift k 3 s hs]; exact hb3
      · rw [dyadicHalfLazyEig_33_9_shift k 5 s hs]; exact hb5
      · rw [dyadicHalfLazyEig_33_9_shift k 11 s hs]; exact hb11
  have hsum17 :
      ∑ k ∈ Finset.Ico 1 33, (dyadicHalfLazyEig 33 9 k) ^ 17 ≤
        ∑ k ∈ Finset.Ico 1 33, (if k ∈ S then (17 / 25 : ℝ) else (47 / 100 : ℝ)) ^ 17 :=
    Finset.sum_le_sum fun k hk ↦
      pow_le_pow_left₀ (dyadicHalfLazyEig_mem_Icc 33 9 k).1 (hbound k hk) 17
  have hsplit :
      (∑ k ∈ Finset.Ico 1 33, (if k ∈ S then (17 / 25 : ℝ) else (47 / 100 : ℝ)) ^ 17) =
        10 * (17 / 25 : ℝ) ^ 17 + 22 * (47 / 100 : ℝ) ^ 17 := by
    have hfn : ∀ k : ℕ,
        (if k ∈ S then (17 / 25 : ℝ) else (47 / 100 : ℝ)) ^ 17 =
          if k ∈ S then (17 / 25 : ℝ) ^ 17 else (47 / 100 : ℝ) ^ 17 := fun k ↦ by
      split_ifs <;> rfl
    simp_rw [hfn, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
    have hc1 : ((Finset.Ico 1 33).filter (· ∈ S)).card = 10 := by decide
    have hc2 : ((Finset.Ico 1 33).filter (· ∉ S)).card = 22 := by decide
    rw [hc1, hc2]
    norm_num
  have heval : 10 * (17 / 25 : ℝ) ^ 17 + 22 * (47 / 100 : ℝ) ^ 17 < 1 / 65 := by norm_num
  exact lt_of_le_of_lt hsum17 (hsplit.trans_lt heval)

private def cos33LowerD (d : ℕ) : ℚ :=
  if d ≤ 8 then
    1 - (2 * (d : ℚ) * (31416 / 10000) / 33) ^ 2 / 2 +
      (2 * (d : ℚ) * (31416 / 10000) / 33) ^ 4 / 24 -
      (2 * (d : ℚ) * (31416 / 10000) / 33) ^ 6 / 720
  else
    -1 + (((33 - 2 * d : ℕ) : ℚ) * (31415 / 10000) / 33) ^ 2 / 2 -
      (((33 - 2 * d : ℕ) : ℚ) * (31415 / 10000) / 33) ^ 4 / 24

private def cos33Lower (m : ℕ) : ℚ :=
  cos33LowerD (min m (33 - m))

private lemma cos_two_pi_div_33_ge_one (t : ℕ) :
    (cos33Lower ((2 ^ t) % 33) : ℝ) ≤ Real.cos (2 * Real.pi * (1 : ℝ) * (2 ^ t : ℝ) / 33) := by
  set m := (2 ^ t) % 33
  have hm_lt : m < 33 := Nat.mod_lt _ (by norm_num)
  have hm_pos : 0 < m := by
    refine Nat.pos_of_ne_zero fun h0 ↦ ?_
    have hdvd : 33 ∣ 2 ^ t := Nat.dvd_of_mod_eq_zero h0
    have hcop : Nat.Coprime 33 (2 ^ t) := (by norm_num : Nat.Coprime 33 2).pow_right t
    have : 33 = 1 := Nat.eq_one_of_dvd_coprimes hcop dvd_rfl hdvd
    omega
  have hperiod :
      Real.cos (2 * Real.pi * (1 : ℝ) * (2 ^ t : ℝ) / 33) =
        Real.cos (2 * Real.pi * (m : ℝ) / 33) := by
    have hdiv : (2 ^ t : ℕ) = m + 33 * ((2 ^ t) / 33) := (Nat.mod_add_div _ 33).symm
    have harg :
        2 * Real.pi * (1 : ℝ) * (2 ^ t : ℝ) / 33 =
          2 * Real.pi * (m : ℝ) / 33 + (((2 ^ t) / 33 : ℕ) : ℝ) * (2 * Real.pi) := by
      have hcast : (2 ^ t : ℝ) = (m : ℝ) + 33 * (((2 ^ t) / 33 : ℕ) : ℝ) := by
        exact_mod_cast hdiv
      rw [mul_one, hcast]
      ring
    rw [harg, Real.cos_add_nat_mul_two_pi]
  rw [hperiod, cos33Lower]
  set d := min m (33 - m)
  have hd_pos : 0 < d := by simp [d]; omega
  have hcos_d : Real.cos (2 * Real.pi * (m : ℝ) / 33) = Real.cos (2 * Real.pi * (d : ℝ) / 33) := by
    by_cases hm16 : m ≤ 16
    · rw [show d = m from min_eq_left (by omega)]
    · rw [show d = 33 - m from min_eq_right (by omega), Nat.cast_sub (by omega : m ≤ 33)]
      have harg :
          (2 * Real.pi * (((33 : ℕ) : ℝ) - (m : ℝ)) / 33 : ℝ) =
            2 * Real.pi - 2 * Real.pi * (m : ℝ) / 33 := by
        push_cast; ring
      rw [harg, Real.cos_two_pi_sub]
  rw [hcos_d, cos33LowerD]
  split_ifs with hd8
  · set θ := 2 * Real.pi * (d : ℝ) / 33
    set x0 : ℝ := 2 * (d : ℝ) * (31416 / 10000) / 33
    have hθ_pos : 0 < θ := by dsimp [θ]; positivity
    have hθ_lt : θ < x0 := by
      dsimp [x0, θ]
      have hpi := Real.pi_lt_d4
      have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
      nlinarith
    have hx0_lt2 : x0 < 2 := by
      dsimp [x0]
      have hdR : (d : ℝ) ≤ 8 := by exact_mod_cast hd8
      nlinarith
    have hpoly_anti :
        1 - x0 ^ 2 / 2 + x0 ^ 4 / 24 - x0 ^ 6 / 720 ≤
          1 - θ ^ 2 / 2 + θ ^ 4 / 24 - θ ^ 6 / 720 := by
      have hdiff :
          (1 - θ ^ 2 / 2 + θ ^ 4 / 24 - θ ^ 6 / 720) -
            (1 - x0 ^ 2 / 2 + x0 ^ 4 / 24 - x0 ^ 6 / 720) =
            (x0 ^ 2 - θ ^ 2) *
              (360 - 30 * (x0 ^ 2 + θ ^ 2) + (x0 ^ 4 + x0 ^ 2 * θ ^ 2 + θ ^ 4)) / 720 := by ring
      have hsq : θ ^ 2 < x0 ^ 2 :=
        pow_lt_pow_left₀ hθ_lt hθ_pos.le (by norm_num)
      have hquad : 0 < 360 - 30 * (x0 ^ 2 + θ ^ 2) + (x0 ^ 4 + x0 ^ 2 * θ ^ 2 + θ ^ 4) := by
        have hx2 : x0 ^ 2 < 4 := by nlinarith
        have hθ2 : θ ^ 2 < 4 := by nlinarith
        have hpos4 : 0 ≤ x0 ^ 4 + x0 ^ 2 * θ ^ 2 + θ ^ 4 := by positivity
        linarith
      linarith [div_pos (mul_pos (sub_pos.mpr hsq) hquad) (by norm_num : (0 : ℝ) < 720)]
    have hcos_gt := (cos_gt_taylor6 hθ_pos).le
    push_cast
    exact hpoly_anti.trans hcos_gt
  · set c : ℕ := 33 - 2 * d
    have hc_pos : 0 < c := by simp [d] at hd8 ⊢; omega
    have hc_le15 : c ≤ 15 := by simp [d] at hd8 ⊢; omega
    set φ : ℝ := (c : ℝ) * Real.pi / 33
    set y0 : ℝ := (c : ℝ) * (31415 / 10000) / 33
    have hcos_neg : Real.cos (2 * Real.pi * (d : ℝ) / 33) = -Real.cos φ := by
      have h2d : 2 * d ≤ 33 := by simp [d]; omega
      have harg : 2 * Real.pi * (d : ℝ) / 33 = Real.pi - φ := by
        dsimp [φ, c]
        rw [Nat.cast_sub h2d]
        push_cast; ring
      rw [harg, Real.cos_pi_sub]
    rw [hcos_neg]
    have hy0_pos : 0 < y0 := by dsimp [y0]; positivity
    have hy0_lt : y0 < φ := by
      dsimp [φ, y0]
      have hpi := Real.pi_gt_d4
      have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc_pos
      nlinarith
    have hφ_lt2 : φ < 2 := by
      dsimp [φ]
      have hpi := Real.pi_lt_d4
      have hcR : (c : ℝ) ≤ 15 := by exact_mod_cast hc_le15
      nlinarith
    have hpoly_anti : 1 - φ ^ 2 / 2 + φ ^ 4 / 24 ≤ 1 - y0 ^ 2 / 2 + y0 ^ 4 / 24 := by
      have hdiff :
          (1 - y0 ^ 2 / 2 + y0 ^ 4 / 24) - (1 - φ ^ 2 / 2 + φ ^ 4 / 24) =
            (φ ^ 2 - y0 ^ 2) * (12 - (φ ^ 2 + y0 ^ 2)) / 24 := by ring
      have hsq : y0 ^ 2 < φ ^ 2 := pow_lt_pow_left₀ hy0_lt hy0_pos.le (by norm_num)
      have hsum_sq : φ ^ 2 + y0 ^ 2 < 12 := by nlinarith
      linarith [div_pos (mul_pos (sub_pos.mpr hsq) (sub_pos.mpr hsum_sq))
        (by norm_num : (0 : ℝ) < 24)]
    have hcos_ub := (cos_lt_taylor4 (lt_trans hy0_pos hy0_lt)).le
    have hgoal : -1 + y0 ^ 2 / 2 - y0 ^ 4 / 24 ≤ -Real.cos φ := by linarith
    push_cast
    exact hgoal

private lemma dyadicHalfLazyEig_33_9_lower_16 :
    1 / 65 < ∑ k ∈ Finset.Ico 1 33, (dyadicHalfLazyEig 33 9 k) ^ 16 := by
  have h1_lb : (167 / 250 : ℝ) ≤ dyadicHalfLazyEig 33 9 1 := by
    rw [dyadicHalfLazyEig_def, dyadicWalkEig_def]
    have hsum :
        ∑ t ∈ Finset.range 10, (cos33Lower ((2 ^ t) % 33) : ℝ) ≤
          ∑ t ∈ Finset.range (9 + 1), Real.cos (2 * Real.pi * (1 : ℝ) * (2 ^ t : ℝ) / 33) :=
      Finset.sum_le_sum fun t _ ↦ cos_two_pi_div_33_ge_one t
    have hrat :
        (167 / 250 : ℚ) ≤
          (1 + (1 / 10 : ℚ) * (cos33Lower 1 + cos33Lower 2 + cos33Lower 4 + cos33Lower 8 +
            cos33Lower 16 + cos33Lower 32 + cos33Lower 31 + cos33Lower 29 +
            cos33Lower 25 + cos33Lower 17)) / 2 := by
      norm_num [cos33Lower, cos33LowerD]
    have hsum_expand :
        ∑ t ∈ Finset.range 10, (cos33Lower ((2 ^ t) % 33) : ℝ) =
          (((cos33Lower 1 + cos33Lower 2 + cos33Lower 4 + cos33Lower 8 +
            cos33Lower 16 + cos33Lower 32 + cos33Lower 31 + cos33Lower 29 +
            cos33Lower 25 + cos33Lower 17) : ℚ) : ℝ) := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      norm_num
    have hcast := Rat.cast_mono (K := ℝ) hrat
    push_cast at hcast
    rw [hsum_expand] at hsum
    push_cast at hsum
    linarith
  let S : Finset ℕ := {1, 2, 4, 8, 16, 17, 25, 29, 31, 32}
  have horbit : ∀ k ∈ S, dyadicHalfLazyEig 33 9 k = dyadicHalfLazyEig 33 9 1 := by
    intro k hk
    have hbij : ∃ s ∈ Finset.range 10, ∀ t ∈ Finset.range 10,
        (k * 2 ^ t) % 33 = (1 * 2 ^ ((t + s) % 10)) % 33 := by
      revert k hk; decide
    obtain ⟨s, _, hs⟩ := hbij
    exact dyadicHalfLazyEig_33_9_shift k 1 s hs
  have hS_sub : S ⊆ Finset.Ico 1 33 := by decide
  have hS_card : S.card = 10 := by decide
  have hsub_le :
      ∑ k ∈ S, (dyadicHalfLazyEig 33 9 k) ^ 16 ≤
        ∑ k ∈ Finset.Ico 1 33, (dyadicHalfLazyEig 33 9 k) ^ 16 :=
    Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun k _ _ ↦
      pow_nonneg (dyadicHalfLazyEig_mem_Icc 33 9 k).1 16
  have hS_eq :
      ∑ k ∈ S, (dyadicHalfLazyEig 33 9 k) ^ 16 = 10 * (dyadicHalfLazyEig 33 9 1) ^ 16 := by
    rw [Finset.sum_congr rfl fun k hk ↦ by rw [horbit k hk], Finset.sum_const, hS_card,
      nsmul_eq_mul]
    norm_num
  have hpow_lb : (167 / 250 : ℝ) ^ 16 ≤ (dyadicHalfLazyEig 33 9 1) ^ 16 :=
    pow_le_pow_left₀ (by positivity) h1_lb 16
  have hnum : (1 / 65 : ℝ) < 10 * (167 / 250 : ℝ) ^ 16 := by norm_num
  linarith

/-- Exact stabilization threshold for Example 1 (`N = 299`, `b = 3`):
`round (1 / dyadicHeatKernel 299 example1Unit n 1) = 33` holds if and only if `17 ≤ n`. -/
theorem round_inv_dyadicHeatKernel_example1Unit_iff (n : ℕ) :
    round (1 / dyadicHeatKernel 299 example1Unit n 1) = 33 ↔ 17 ≤ n := by
  have hlog : Nat.log 2 299 + 1 = 9 := by norm_num
  have hp_eq : ∀ m : ℕ,
      dyadicHeatKernel 299 example1Unit m 1 =
        (1 / 33 : ℝ) * (1 + ∑ k ∈ Finset.Ico 1 33, (dyadicHalfLazyEig 33 9 k) ^ m) := fun m ↦ by
    rw [dyadicHeatKernel_one_eq, orderOf_example1Unit, hlog, Finset.range_eq_Ico,
      Finset.sum_eq_sum_Ico_succ_bot (by norm_num : 0 < 33), dyadicHalfLazyEig_zero, one_pow]
    norm_num
  have hp_anti : ∀ m₁ m₂ : ℕ, m₁ ≤ m₂ →
      dyadicHeatKernel 299 example1Unit m₂ 1 ≤ dyadicHeatKernel 299 example1Unit m₁ 1 := by
    intro m₁ m₂ hm
    rw [hp_eq m₁, hp_eq m₂]
    refine mul_le_mul_of_nonneg_left (add_le_add_right ?_ 1) (by positivity)
    exact Finset.sum_le_sum fun k _ ↦
      pow_le_pow_of_le_one (dyadicHalfLazyEig_mem_Icc 33 9 k).1
        (dyadicHalfLazyEig_mem_Icc 33 9 k).2 hm
  have hp_lo : ∀ m : ℕ, (1 / 33 : ℝ) ≤ dyadicHeatKernel 299 example1Unit m 1 := fun m ↦ by
    rw [hp_eq m]
    have hnn : 0 ≤ ∑ k ∈ Finset.Ico 1 33, (dyadicHalfLazyEig 33 9 k) ^ m :=
      Finset.sum_nonneg fun k _ ↦ pow_nonneg (dyadicHalfLazyEig_mem_Icc 33 9 k).1 m
    linarith
  constructor
  · intro hround
    by_contra hlt
    have hm16 : n ≤ 16 := by omega
    have hp16_gt : (2 / 65 : ℝ) < dyadicHeatKernel 299 example1Unit 16 1 := by
      rw [hp_eq 16]
      linarith [dyadicHalfLazyEig_33_9_lower_16]
    have hpn_gt : (2 / 65 : ℝ) < dyadicHeatKernel 299 example1Unit n 1 :=
      lt_of_lt_of_le hp16_gt (hp_anti n 16 hm16)
    have hinv_lt : 1 / dyadicHeatKernel 299 example1Unit n 1 < 65 / 2 := by
      have h := one_div_lt_one_div_of_lt (by positivity : (0 : ℝ) < 2 / 65) hpn_gt
      have h65 : (1 : ℝ) / (2 / 65 : ℝ) = 65 / 2 := by norm_num
      linarith
    have hmem := (round_eq_iff.mp hround).1
    have h33 : ((33 : ℤ) : ℝ) - 1 / 2 = 65 / 2 := by norm_num
    linarith
  · intro hn17
    have hp17_lt : dyadicHeatKernel 299 example1Unit 17 1 < 2 / 65 := by
      rw [hp_eq 17]
      linarith [dyadicHalfLazyEig_33_9_upper]
    have hpn_lt : dyadicHeatKernel 299 example1Unit n 1 < 2 / 65 :=
      lt_of_le_of_lt (hp_anti 17 n hn17) hp17_lt
    have hpn_pos : 0 < dyadicHeatKernel 299 example1Unit n 1 :=
      lt_of_lt_of_le (by positivity) (hp_lo n)
    have hinv_gt : (65 / 2 : ℝ) < 1 / dyadicHeatKernel 299 example1Unit n 1 := by
      have h := one_div_lt_one_div_of_lt hpn_pos hpn_lt
      have h65 : (1 : ℝ) / (2 / 65 : ℝ) = 65 / 2 := by norm_num
      linarith
    have hinv_le : 1 / dyadicHeatKernel 299 example1Unit n 1 ≤ 33 := by
      have h := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < 1 / 33) (hp_lo n)
      have h33 : (1 : ℝ) / (1 / 33 : ℝ) = 33 := by norm_num
      linarith
    rw [round_eq_iff]
    refine ⟨?_, ?_⟩
    · have hlo : ((33 : ℤ) : ℝ) - 1 / 2 = 65 / 2 := by norm_num
      linarith
    · have hhi : ((33 : ℤ) : ℝ) + 1 / 2 = 67 / 2 := by norm_num
      linarith

end Papers.arxiv_2601_02518
