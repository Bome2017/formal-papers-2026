module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Yaqubi, Madjid Mirzavaziri, "Prime
   and Touchard Congruences of Mixed-Type Bell Numbers", arXiv:2608.30097,
   https://arxiv.org/abs/2608.30097. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.LambertW
public import PaperLib.Combinatorics.Enumerative.Stirling
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Combinatorics.Enumerative.Bell
public import Papers.arxiv_2608_30097.Defs

import PaperLib.Combinatorics.Analytic.Hayman
import PaperLib.Combinatorics.Analytic.SingularityTransfer
import PaperLib.Combinatorics.Enumerative.RBell
import PaperLib.Combinatorics.Enumerative.StirlingAsymptotics
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2608_30097.GeneratingFunctions
import TauCeti.RingTheory.PowerSeries.OpenDisc.Basic

/-!
# Asymptotic Analysis of Mixed-Type Bell and Fubini Sequences

This module formalizes Theorem `thm:asymptotics-mixed-bell` (lines 350–368) of Daniel Yaqubi
and Madjid Mirzavaziri, *Prime and Touchard Congruences of Mixed-Type Bell Numbers*
(`arXiv:2608.30097v1`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
together with a Case-1 disproof and sharp repair for Part (2):

1. **Part (1) — General mixed Bell asymptotics (`generalMixedBell_isEquivalent`)**:
   Hayman's exponential-analytic saddle-point theorem and Stirling's formula establish
   $$\mathcal{GB}_n^{(k)} \sim \frac{1}{\sqrt{1 + r_n}} \left(\frac{n}{e\, r_n}\right)^n
     \exp\bigl(k (e^{r_n} - 1)\bigr), \qquad r_n = W_0(n / k),$$
   for every fixed $k \ge 1$.
2. **Bell-shift ratio lemma (`bell_add_isEquivalent`, `pow_isLittleO_bell`)**:
   Specializing to $k = 1$ and differentiating `bellSaddleExponent` yields
   $B_{n+i} \sim (n / W_0(n))^i B_n$ and $c^n = o(B_n)$ for all $c \in \mathbb{R}$.
3. **Part (2) — Order-$k$ mixed Bell asymptotics, Case-1 disproof, and sharp repairs**:
   Exact expansion of $\widehat{\mathcal{MB}}_{n,k}$ as a $\mathbb{Z}$-linear combination of
   $B_{n+i}$ ($0 \le i \le k$) with leading coefficient $1$ yields
   `extMixedBellOrder_isEquivalent`, `mixedBellOrder_isEquivalent` (without $1 / k!$),
   `distinguishedPartitionCount_isEquivalent`, and the disproofs
   `mixedBellOrder_asymptotic_literal_false` ($k \ge 2$) and
   `mixedBellOrder_asymptotic_literal_false_two`.
4. **Parts (3)–(4) — Dominant pole transfer at $\rho = \log 2$**:
   A universal double-`dslope` pole-subtraction lemma for $A(z) / (2 - e^z)$ proves
   `orderedBell_isEquivalent`, `totalMixedBell_isEquivalent_orderedBell`,
   `totalMixedBell_isEquivalent`, `mixedFubini_isEquivalent`, and
   `tendsto_mixedFubini_div_orderedBell`.

## Source correspondence

Source: `Mixed_bellModularv1.tex` (`arXiv:2608.30097v1`):
- `thm:asymptotics-mixed-bell`(1) (`L356–L359`): `generalMixedBell_isEquivalent`.
- `thm:asymptotics-mixed-bell`(2) (`L360`): `bell_add_isEquivalent`,
  `extMixedBellOrder_isEquivalent`, `distinguishedPartitionCount_isEquivalent`,
  `mixedBellOrder_isEquivalent` (sharp repair), `mixedBellOrder_asymptotic_literal_false` (Case-1
  disproof).
- `thm:asymptotics-mixed-bell`(3)–(4) (`L361–L363`): `orderedBell_isEquivalent`,
  `totalMixedBell_isEquivalent_orderedBell`, `totalMixedBell_isEquivalent`,
  `mixedFubini_isEquivalent`, `tendsto_mixedFubini_div_orderedBell`.

## Formalization Notes

- In `thm:asymptotics-mixed-bell`(2) (`Mixed_bellModularv1.tex:360`), the preprint writes
  $\mathcal{MB}_{n,k} \sim \frac{1}{k!} (n / W(n))^k B_n$. Since
  $\mathcal{MB}_{n,k} = k! (D(n, k) - \{n \atop k\})$ while
  $D(n, k) \sim \frac{1}{k!} (n / W(n))^k B_n$ and $k! \{n \atop k\} \le k^n = o(B_n)$,
  the true asymptotic has leading constant $1$ (`mixedBellOrder_isEquivalent`), and the literal
  $1 / k!$ formula fails for every $k \ge 2$ (`mixedBellOrder_asymptotic_literal_false`).
-/

public section

namespace Papers.arxiv_2608_30097

open Asymptotics Filter
open scoped ENNReal NNReal PowerSeries Topology

/-! ### 1. General mixed Bell asymptotics (Part 1) -/

private lemma nat_bell_pos (n : ℕ) : 0 < n.bell := by
  rw [Nat.bell_eq_sum_stirlingSecond]
  exact (Nat.stirlingSecond_self n ▸ zero_lt_one).trans_le
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self n)))

private lemma one_sub_cos_ge_mul_sq {θ : ℝ} (hθ : |θ| ≤ Real.pi) :
    (2 / Real.pi ^ 2) * θ ^ 2 ≤ 1 - Real.cos θ := by
  have hsin_sq : (2 / Real.pi * (|θ| / 2)) ^ 2 ≤ Real.sin (|θ| / 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity)
      (Real.mul_le_sin (by positivity : 0 ≤ |θ| / 2) (by linarith)) 2
  have hcos_eq : 1 - Real.cos θ = 2 * Real.sin (|θ| / 2) ^ 2 := by
    rw [← Real.cos_abs θ]
    have h2 := Real.cos_two_mul' (|θ| / 2)
    rw [show 2 * (|θ| / 2) = |θ| by ring] at h2
    linarith [Real.sin_sq_add_cos_sq (|θ| / 2)]
  have heq : (2 / Real.pi ^ 2) * θ ^ 2 = 2 * (2 / Real.pi * (|θ| / 2)) ^ 2 := by
    rw [mul_pow, div_pow, div_pow, sq_abs]; field_simp [Real.pi_ne_zero]
  linarith

private lemma exp_neg_sub_one_le_neg_min {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (-u) - 1 ≤ -min (u / 2) (1 / 2) := by
  by_cases hu1 : u ≤ 1
  · rw [min_eq_left (by linarith)]
    have h1u : 0 < 1 + u := by linarith
    have hinv : Real.exp (-u) ≤ (1 + u)⁻¹ :=
      Real.exp_neg u ▸ inv_anti₀ h1u (by linarith [Real.add_one_le_exp u])
    have hquad : (1 + u)⁻¹ ≤ 1 - u / 2 := by
      rw [inv_le_iff_one_le_mul₀ h1u]; nlinarith [sq_nonneg u]
    linarith
  · push Not at hu1
    rw [min_eq_right (by linarith)]
    have hinv : Real.exp (-u) ≤ 1 / 2 := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp u])
    linarith

private lemma log_lt_two_mul_sqrt {x : ℝ} (hx : 0 < x) : Real.log x < 2 * Real.sqrt x := by
  have hlog : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 :=
    Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)
  have hsq : Real.log x = 2 * Real.log (Real.sqrt x) := by
    rw [Real.sqrt_eq_rpow, Real.log_rpow hx]; ring
  linarith

private lemma rBellSeries_zero_isEntire (k : ℕ) :
    (PowerSeries.rBellSeries 0 (k : ℝ)).IsEntire := by
  refine PowerSeries.isEntire_iff_forall_pos.mpr fun r _ ↦ ?_
  rw [PowerSeries.isRestricted_iff']
  refine (real_hasSum_generalMixedBell_div_factorial k r).summable.tendsto_atTop_zero.congr
    fun n ↦ ?_
  rw [PowerSeries.coeff_rBellSeries, Combinatorics.rBellPoly_zero_left,
    ← generalMixedBell_eq_touchardBellPoly, eq_ratCast, Rat.cast_inv, Rat.cast_natCast,
    norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)),
    Real.norm_of_nonneg (Nat.cast_nonneg _)]
  ring

private lemma rBellSeries_zero_evalAt (k : ℕ) (z : ℂ) :
    (PowerSeries.rBellSeries 0 (k : ℝ)).evalAt z =
      Complex.exp ((k : ℂ) * (Complex.exp z - 1)) := by
  rw [PowerSeries.evalAt_def]
  exact ((complex_hasSum_generalMixedBell_div_factorial k z).congr_fun fun n ↦ by
    rw [PowerSeries.coeff_rBellSeries, Combinatorics.rBellPoly_zero_left,
      ← generalMixedBell_eq_touchardBellPoly, eq_ratCast, Rat.cast_inv, Rat.cast_natCast,
      Algebra.smul_def, Complex.coe_algebraMap]
    push_cast; ring).tsum_eq

private lemma coeff_rBellSeries_zero_eq (k n : ℕ) :
    PowerSeries.coeff n (PowerSeries.rBellSeries 0 (k : ℝ)) =
      (generalMixedBell n k : ℝ) / (n.factorial : ℝ) := by
  rw [PowerSeries.coeff_rBellSeries, Combinatorics.rBellPoly_zero_left,
    ← generalMixedBell_eq_touchardBellPoly, eq_ratCast, Rat.cast_inv, Rat.cast_natCast,
    div_eq_inv_mul]

/-- **General mixed Bell asymptotics**: general mixed Bell numbers satisfy
$$\mathcal{GB}_n^{(k)} \sim \frac{1}{\sqrt{1 + r_n}} \left(\frac{n}{e\, r_n}\right)^n
  \exp\bigl(k (e^{r_n} - 1)\bigr), \qquad r_n = W_0(n / k),$$
for every fixed integer $k \ge 1$. -/
theorem generalMixedBell_isEquivalent {k : ℕ} (hk : 1 ≤ k) :
    (fun n : ℕ ↦ (generalMixedBell n k : ℝ)) ~[Filter.atTop] fun n : ℕ ↦
      (1 / Real.sqrt (1 + Real.lambertW ((n : ℝ) / k))) *
        ((n : ℝ) / (Real.exp 1 * Real.lambertW ((n : ℝ) / k))) ^ n *
        Real.exp ((k : ℝ) * (Real.exp (Real.lambertW ((n : ℝ) / k)) - 1)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  let f : ℕ → ℝ⟦X⟧ := fun _ ↦ PowerSeries.rBellSeries 0 (k : ℝ)
  let φ : ℕ → ℂ → ℂ := fun _ z ↦ (k : ℂ) * (Complex.exp z - 1)
  let r : ℕ → ℝ := fun n ↦ Real.lambertW ((n : ℝ) / k)
  let R₀ : ℕ → ℝ := fun n ↦ r n + 1
  let θ₀ : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) ^ (-(2 / 5 : ℝ))
  let M₃ : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) * (1 + 3 * r n + r n ^ 2)
  have hφ_entire : AnalyticOnNhd ℂ (fun z : ℂ ↦ (k : ℂ) * (Complex.exp z - 1)) Set.univ :=
    Complex.analyticOnNhd_univ_iff_differentiable.mpr
      ((Complex.differentiable_exp.sub_const 1).const_mul (k : ℂ))
  have hd1 : ∀ z : ℂ, deriv (fun w : ℂ ↦ (k : ℂ) * (Complex.exp w - 1)) z =
      (k : ℂ) * Complex.exp z := fun z ↦ by simp
  have hd1_fun : deriv (fun w : ℂ ↦ (k : ℂ) * (Complex.exp w - 1)) =
      fun w : ℂ ↦ (k : ℂ) * Complex.exp w := funext hd1
  have hd2 : ∀ z : ℂ, deriv (deriv (fun w : ℂ ↦ (k : ℂ) * (Complex.exp w - 1))) z =
      (k : ℂ) * Complex.exp z := fun z ↦ by rw [hd1_fun]; simp
  have hd2_fun : deriv (deriv (fun w : ℂ ↦ (k : ℂ) * (Complex.exp w - 1))) =
      fun w : ℂ ↦ (k : ℂ) * Complex.exp w := funext hd2
  have hd3 : ∀ z : ℂ, iteratedDeriv 3 (fun w : ℂ ↦ (k : ℂ) * (Complex.exp w - 1)) z =
      (k : ℂ) * Complex.exp z := fun z ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hd2_fun]; simp
  have hr_pos : ∀ n : ℕ, 1 ≤ n → 0 < r n := fun n hn ↦
    Real.lambertW_pos (div_pos (Nat.cast_pos.mpr hn) hk_pos)
  have hsaddle : ∀ n : ℕ, 1 ≤ n → r n * (k : ℝ) * Real.exp (r n) = (n : ℝ) := fun n hn ↦ by
    have hW := Real.lambertW_mul_exp (show -Real.exp (-1) ≤ (n : ℝ) / k by
      linarith [Real.exp_pos (-1), div_nonneg (Nat.cast_nonneg (α := ℝ) n) hk_pos.le])
    dsimp only [r]
    rw [mul_right_comm, hW, div_mul_cancel₀ _ hk_pos.ne']
  have hmean : ∀ n : ℕ, 1 ≤ n → r n * (deriv (φ n) (r n)).re = (n : ℝ) := fun n hn ↦ by
    dsimp only [φ]
    rw [hd1, ← Complex.ofReal_exp, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
      Complex.ofReal_re]
    linarith [hsaddle n hn]
  have hvar : ∀ n : ℕ, 1 ≤ n →
      r n * (deriv (φ n) (r n)).re + r n ^ 2 * (deriv (deriv (φ n)) (r n)).re =
        (n : ℝ) * (1 + r n) := fun n hn ↦ by
    dsimp only [φ]
    rw [hd1, hd2, ← Complex.ofReal_exp, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
      Complex.ofReal_re]
    have hs := hsaddle n hn; linear_combination (1 + r n) * hs
  have hrad_ge1 : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) / k) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const hk_pos
  have hhayman :
      (fun n : ℕ ↦ PowerSeries.coeff n (f n)) ~[Filter.atTop] fun n : ℕ ↦
        Real.exp (φ n (r n)).re / Real.sqrt (2 * Real.pi * (r n * (deriv (φ n) (r n)).re +
          r n ^ 2 * (deriv (deriv (φ n)) (r n)).re)) * (r n ^ n)⁻¹ := by
    refine PowerSeries.isEquivalent_coeff_seq_of_exp_analytic
      (R₀ := R₀) (r := r) (θ₀ := θ₀) (M₃ := M₃)
      (Eventually.of_forall fun n ↦ (rBellSeries_zero_isEntire k).onOpenDisc (R₀ n))
      (Filter.eventually_ge_atTop 1 |>.mono hr_pos)
      (Eventually.of_forall fun n ↦ lt_add_one (r n))
      (Eventually.of_forall fun n ↦ Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1) _)
      (Eventually.of_forall fun n ↦
        (Real.rpow_le_one_of_one_le_of_nonpos
          (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by norm_num)).trans_lt
          (by linarith [Real.two_le_pi]))
      (Eventually.of_forall fun n ↦ hφ_entire.mono (Set.subset_univ _))
      (Eventually.of_forall fun n z _ ↦ rBellSeries_zero_evalAt k z)
      (Eventually.of_forall fun n x _ ↦ by
        dsimp only [φ]
        rw [← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub,
          ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_im])
      (Filter.eventually_ge_atTop 1 |>.mono fun n hn ↦ by
        rw [hvar n hn]; exact mul_pos (Nat.cast_pos.mpr hn) (by linarith [hr_pos n hn]))
      (tendsto_const_nhds.congr' (Filter.eventually_ge_atTop 1 |>.mono fun n hn ↦ by
        dsimp only; rw [hmean n hn, sub_self, zero_pow two_ne_zero, zero_div]))
      ?_ ?_ ?_ ?_
    · have hbase : Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (-(1 / 2 : ℝ)) *
          ((n : ℝ) + 1) ^ (1 / 10 : ℝ)) Filter.atTop Filter.atTop :=
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).const_mul_atTop
            (by positivity)
      refine tendsto_atTop_mono' _ ?_ hbase
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      rw [hvar n hn]
      have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hsq_le : ((n : ℝ) + 1) / 2 ≤ (n : ℝ) * (1 + r n) := by
        have h2n : ((n : ℝ) + 1) / 2 ≤ (n : ℝ) := by
          have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith
        exact h2n.trans (le_mul_of_one_le_right hn_pos.le (by linarith [hr_pos n hn]))
      have hsqrt_ge : (2 : ℝ) ^ (-(1 / 2 : ℝ)) * ((n : ℝ) + 1) ^ (1 / 2 : ℝ) ≤
          Real.sqrt ((n : ℝ) * (1 + r n)) := by
        calc
          (2 : ℝ) ^ (-(1 / 2 : ℝ)) * ((n : ℝ) + 1) ^ (1 / 2 : ℝ)
            = Real.sqrt (((n : ℝ) + 1) / 2) := by
                rw [Real.sqrt_div hn1.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
                  Real.rpow_neg zero_le_two]; ring
          _ ≤ Real.sqrt ((n : ℝ) * (1 + r n)) := Real.sqrt_le_sqrt hsq_le
      have hrpow_id : θ₀ n * ((n : ℝ) + 1) ^ (1 / 2 : ℝ) = ((n : ℝ) + 1) ^ (1 / 10 : ℝ) := by
        dsimp only [θ₀]; rw [← Real.rpow_add hn1]; norm_num
      calc
        (2 : ℝ) ^ (-(1 / 2 : ℝ)) * ((n : ℝ) + 1) ^ (1 / 10 : ℝ)
          = θ₀ n * ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * ((n : ℝ) + 1) ^ (1 / 2 : ℝ)) := by
              rw [← hrpow_id]; ring
        _ ≤ θ₀ n * Real.sqrt ((n : ℝ) * (1 + r n)) :=
              mul_le_mul_of_nonneg_left hsqrt_ge (Real.rpow_nonneg hn1.le _)
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn θ _
      have hrn : 0 ≤ r n := (hr_pos n hn).le
      refine (PowerSeries.norm_iteratedDeriv_three_comp_circle_le
        (hφ_entire.mono (Set.subset_univ _)) hrn (lt_add_one (r n)) θ).trans ?_
      let zθ : ℂ := (r n : ℂ) * Complex.exp (Complex.I * θ)
      have hre_le : zθ.re ≤ r n := by
        have hre_eq : zθ.re = r n * Real.cos θ := by
          dsimp only [zθ]; rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I]
          simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
        exact hre_eq ▸ mul_le_of_le_one_right hrn (Real.cos_le_one θ)
      have hnorm_d : ∀ g : ℂ → ℂ, (∀ w, g w = (k : ℂ) * Complex.exp w) →
          ‖g zθ‖ ≤ (k : ℝ) * Real.exp (r n) := fun g hg ↦ by
        rw [hg zθ, norm_mul, Complex.norm_natCast, Complex.norm_exp]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hre_le) hk_pos.le
      have h1 := hnorm_d (deriv (φ n)) hd1
      have h2 := hnorm_d (deriv (deriv (φ n))) hd2
      have h3 := hnorm_d (iteratedDeriv 3 (φ n)) hd3
      calc
        r n * ‖deriv (φ n) zθ‖ + 3 * r n ^ 2 * ‖deriv (deriv (φ n)) zθ‖ +
            r n ^ 3 * ‖iteratedDeriv 3 (φ n) zθ‖
          ≤ r n * ((k : ℝ) * Real.exp (r n)) + 3 * r n ^ 2 * ((k : ℝ) * Real.exp (r n)) +
              r n ^ 3 * ((k : ℝ) * Real.exp (r n)) := by gcongr
        _ = (r n * (k : ℝ) * Real.exp (r n)) * (1 + 3 * r n + r n ^ 2) := by ring
        _ = (n : ℝ) * (1 + 3 * r n + r n ^ 2) := by rw [hsaddle n hn]
        _ ≤ M₃ n := by
              have hnonneg : 0 ≤ 1 + 3 * r n + r n ^ 2 := by positivity
              dsimp only [M₃]; nlinarith
    · have hlog_o : (fun n : ℕ ↦ Real.log ((n : ℝ) + 1)) =o[Filter.atTop]
          fun n : ℕ ↦ ((n : ℝ) + 1) ^ (1 / 12 : ℝ) :=
        (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 12)).comp_tendsto
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hlog_ev : ∀ᶠ n : ℕ in Filter.atTop,
          Real.log ((n : ℝ) + 1) ≤ ((n : ℝ) + 1) ^ (1 / 12 : ℝ) := by
        filter_upwards [hlog_o.bound zero_lt_one, Filter.eventually_ge_atTop 1] with n hbd _
        rwa [one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])),
          abs_of_nonneg (Real.rpow_nonneg (by positivity) _)] at hbd
      have hpow_tend : Filter.Tendsto (fun n : ℕ ↦ (5 : ℝ) * ((n : ℝ) + 1) ^ (-(1 / 30 : ℝ)))
          Filter.atTop (𝓝 0) := by
        simpa only [mul_zero, Function.comp_apply] using ((tendsto_rpow_neg_atTop
          (by norm_num : (0 : ℝ) < 1 / 30)).comp
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).const_mul 5
      refine squeeze_zero' (Eventually.of_forall fun n ↦ ?_) ?_ hpow_tend
      · by_cases hn0 : n = 0
        · subst hn0; norm_num [θ₀, M₃, r]
        · have hrn : 0 ≤ r n := (hr_pos n (Nat.pos_of_ne_zero hn0)).le
          exact mul_nonneg (pow_nonneg (Real.rpow_nonneg (by positivity) _) 3) (by positivity)
      · filter_upwards [Filter.eventually_ge_atTop 1,
          hrad_ge1.eventually (Filter.eventually_ge_atTop (Real.exp 1)), hlog_ev] with n hn hexp hl
        have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hn1_ge : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have hr_log : r n ≤ ((n : ℝ) + 1) ^ (1 / 12 : ℝ) :=
          ((Real.lambertW_le_log hexp).trans (Real.log_le_log
            (div_pos (Nat.cast_pos.mpr hn) hk_pos)
            ((div_le_self (Nat.cast_nonneg _)
              (by exact_mod_cast hk)).trans (by linarith)))).trans hl
        have hrn_pos : 0 ≤ r n := (hr_pos n hn).le
        have hpoly : 1 + 3 * r n + r n ^ 2 ≤ 5 * ((n : ℝ) + 1) ^ (1 / 6 : ℝ) := by
          have h1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ (1 / 6 : ℝ) := Real.one_le_rpow hn1_ge (by norm_num)
          have h2 : r n ≤ ((n : ℝ) + 1) ^ (1 / 6 : ℝ) :=
            hr_log.trans (Real.rpow_le_rpow_of_exponent_le hn1_ge (by norm_num))
          have h3 : r n ^ 2 ≤ ((n : ℝ) + 1) ^ (1 / 6 : ℝ) :=
            (pow_le_pow_left₀ hrn_pos hr_log 2).trans_eq
              (by rw [← Real.rpow_natCast, ← Real.rpow_mul hn1.le]; norm_num)
          linarith
        have hθ3 : θ₀ n ^ 3 = ((n : ℝ) + 1) ^ (-(6 / 5 : ℝ)) := by
          dsimp only [θ₀]; rw [← Real.rpow_natCast, ← Real.rpow_mul hn1.le]; norm_num
        have hid : ((n : ℝ) + 1) ^ (-(6 / 5 : ℝ)) * ((n : ℝ) + 1) *
            ((n : ℝ) + 1) ^ (1 / 6 : ℝ) = ((n : ℝ) + 1) ^ (-(1 / 30 : ℝ)) := by
          nth_rw 2 [← Real.rpow_one ((n : ℝ) + 1)]
          rw [← Real.rpow_add hn1, ← Real.rpow_add hn1]; norm_num
        calc
          θ₀ n ^ 3 * M₃ n = ((n : ℝ) + 1) ^ (-(6 / 5 : ℝ)) *
              (((n : ℝ) + 1) * (1 + 3 * r n + r n ^ 2)) := by rw [hθ3]
          _ ≤ ((n : ℝ) + 1) ^ (-(6 / 5 : ℝ)) *
              (((n : ℝ) + 1) * (5 * ((n : ℝ) + 1) ^ (1 / 6 : ℝ))) := by gcongr
          _ = 5 * ((n : ℝ) + 1) ^ (-(1 / 30 : ℝ)) := by linear_combination 5 * hid
    · intro ε hε
      let c : ℝ := min (1 / (2 * Real.pi ^ 2)) (1 / 8)
      have hc : 0 < c := lt_min (by positivity) (by norm_num)
      have htend_u : Filter.Tendsto
          (fun u : ℝ ↦ u ^ 5 * Real.exp (-c * u)) Filter.atTop (𝓝 0) := by
        have h2 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 5).comp
          (Filter.tendsto_id.const_mul_atTop hc)).const_mul (c⁻¹ ^ 5)
        rw [mul_zero] at h2
        refine h2.congr fun u ↦ ?_
        dsimp only [Function.comp_apply, id_eq]
        rw [mul_pow, neg_mul]; field_simp [hc.ne']
      have htend_n : Filter.Tendsto
          (fun n : ℕ ↦ ((n : ℝ) + 1) * Real.exp (-c * ((n : ℝ) + 1) ^ (1 / 5 : ℝ)))
          Filter.atTop (𝓝 0) := by
        refine (htend_u.comp ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 5)).comp
          (tendsto_natCast_atTop_atTop.atTop_add
            (tendsto_const_nhds (x := (1 : ℝ)))))).congr' ?_
        filter_upwards [Filter.eventually_ge_atTop 1] with n _
        have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        simp only [Function.comp_apply]
        congr 1; rw [← Real.rpow_natCast, ← Real.rpow_mul hn1.le]; norm_num
      filter_upwards [Filter.eventually_ge_atTop 1,
        hrad_ge1.eventually (Filter.eventually_ge_atTop (Real.exp 1)),
        htend_n.eventually (Metric.ball_mem_nhds 0 hε)] with n hn hexp hball θ hθ₀ hθpi
      rw [hvar n hn]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hrn : 0 < r n := hr_pos n hn
      have hrn_lt : r n < (n : ℝ) :=
        (Real.lambertW_lt_self (div_pos hn_pos hk_pos)).trans_le
          (div_le_self hn_pos.le (by exact_mod_cast hk))
      have hsqrt_le : Real.sqrt ((n : ℝ) * (1 + r n)) ≤ (n : ℝ) + 1 :=
        (Real.sqrt_le_sqrt (show (n : ℝ) * (1 + r n) ≤ ((n : ℝ) + 1) ^ 2 by nlinarith)).trans
          (Real.sqrt_sq hn1.le).le
      have hre_eq : (φ n ((r n : ℂ) * Complex.exp (Complex.I * θ))).re - (φ n (r n)).re =
          (k : ℝ) * (Real.exp (r n * Real.cos θ) * Real.cos (r n * Real.sin θ) -
            Real.exp (r n)) := by
        dsimp only [φ]
        have harg : (r n : ℂ) * Complex.exp (Complex.I * θ) =
            ((r n * Real.cos θ : ℝ) : ℂ) + Complex.I * ((r n * Real.sin θ : ℝ) : ℂ) := by
          rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I]; push_cast; ring
        have hre_arg : ((r n : ℂ) * Complex.exp (Complex.I * θ)).re = r n * Real.cos θ := by
          rw [harg, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
            Complex.ofReal_re, Complex.ofReal_im]; ring
        have him_arg : ((r n : ℂ) * Complex.exp (Complex.I * θ)).im = r n * Real.sin θ := by
          rw [harg, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
            Complex.ofReal_re, Complex.ofReal_im]; ring
        rw [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero,
          Complex.sub_re, Complex.one_re, Complex.exp_re, hre_arg, him_arg,
          Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero,
          Complex.sub_re, Complex.one_re, Complex.exp_re, Complex.ofReal_re, Complex.ofReal_im,
          Real.cos_zero, mul_one]
        ring
      have hkr : (k : ℝ) * Real.exp (r n) = (n : ℝ) / r n := by
        rw [← hsaddle n hn]; field_simp [hrn.ne']
      have hre_le1 : (φ n ((r n : ℂ) * Complex.exp (Complex.I * θ))).re - (φ n (r n)).re ≤
          ((n : ℝ) / r n) * (Real.exp (-(r n * (1 - Real.cos θ))) - 1) := by
        rw [hre_eq]
        have hcos1 : Real.exp (r n * Real.cos θ) * Real.cos (r n * Real.sin θ) ≤
            Real.exp (r n * Real.cos θ) :=
          mul_le_of_le_one_right (Real.exp_pos _).le (Real.cos_le_one _)
        calc
          (k : ℝ) * (Real.exp (r n * Real.cos θ) * Real.cos (r n * Real.sin θ) -
              Real.exp (r n))
            ≤ (k : ℝ) * (Real.exp (r n * Real.cos θ) - Real.exp (r n)) := by gcongr
          _ = ((k : ℝ) * Real.exp (r n)) * (Real.exp (r n * Real.cos θ - r n) - 1) := by
              rw [Real.exp_sub]; field_simp [(Real.exp_pos (r n)).ne']
          _ = ((n : ℝ) / r n) * (Real.exp (-(r n * (1 - Real.cos θ))) - 1) := by
              rw [hkr]; ring_nf
      have hre_le2 := mul_le_mul_of_nonneg_left (exp_neg_sub_one_le_neg_min
        (mul_nonneg hrn.le (sub_nonneg.mpr (Real.cos_le_one θ)))) (div_nonneg hn_pos.le hrn.le)
      have hn_half : ((n : ℝ) + 1) / 2 ≤ (n : ℝ) := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      have hmin_ge : c * ((n : ℝ) + 1) ^ (1 / 5 : ℝ) ≤
          (n : ℝ) / r n * min (r n * (1 - Real.cos θ) / 2) (1 / 2) := by
        rw [mul_min_of_nonneg _ _ (div_nonneg hn_pos.le hrn.le)]
        refine le_min ?_ ?_
        · have hcos_lb : (2 / Real.pi ^ 2) * ((n : ℝ) + 1) ^ (-(4 / 5 : ℝ)) ≤
              1 - Real.cos θ := by
            have hsq : ((n : ℝ) + 1) ^ (-(4 / 5 : ℝ)) ≤ θ ^ 2 := by
              have hle : θ₀ n ^ 2 ≤ |θ| ^ 2 := pow_le_pow_left₀ (Real.rpow_nonneg hn1.le _) hθ₀ 2
              rw [sq_abs] at hle
              have hθ2 : ((n : ℝ) + 1) ^ (-(4 / 5 : ℝ)) = θ₀ n ^ 2 := by
                dsimp only [θ₀]; rw [← Real.rpow_natCast, ← Real.rpow_mul hn1.le]; norm_num
              exact hθ2 ▸ hle
            exact (mul_le_mul_of_nonneg_left hsq (by positivity)).trans (one_sub_cos_ge_mul_sq hθpi)
          have hcancel : (n : ℝ) / r n * (r n * (1 - Real.cos θ) / 2) =
              (n : ℝ) * (1 - Real.cos θ) / 2 := by field_simp [hrn.ne']
          rw [hcancel]
          calc
            c * ((n : ℝ) + 1) ^ (1 / 5 : ℝ)
              ≤ (1 / (2 * Real.pi ^ 2)) * ((n : ℝ) + 1) ^ (1 / 5 : ℝ) :=
                  mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hn1.le _)
            _ = (((n : ℝ) + 1) / 2) * ((2 / Real.pi ^ 2) * ((n : ℝ) + 1) ^ (-(4 / 5 : ℝ))) /
                  2 := by
                have hid : ((n : ℝ) + 1) ^ (1 / 5 : ℝ) =
                    ((n : ℝ) + 1) * ((n : ℝ) + 1) ^ (-(4 / 5 : ℝ)) := by
                  nth_rw 2 [← Real.rpow_one ((n : ℝ) + 1)]; rw [← Real.rpow_add hn1]; norm_num
                rw [hid]; field_simp [Real.pi_ne_zero]
            _ ≤ (n : ℝ) * (1 - Real.cos θ) / 2 := by gcongr
        · have hr_bd : r n ≤ 2 * Real.sqrt ((n : ℝ) + 1) :=
            ((Real.lambertW_le_log hexp).trans (Real.log_le_log (div_pos hn_pos hk_pos)
              ((div_le_self hn_pos.le (by exact_mod_cast hk)).trans (by linarith)))).trans
              (log_lt_two_mul_sqrt hn1).le
          have hinv_bd : (2 * Real.sqrt ((n : ℝ) + 1))⁻¹ ≤ (r n)⁻¹ := inv_anti₀ hrn hr_bd
          have hrpow_cmp : ((n : ℝ) + 1) ^ (1 / 5 : ℝ) ≤ ((n : ℝ) + 1) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          calc
            c * ((n : ℝ) + 1) ^ (1 / 5 : ℝ)
              ≤ (1 / 8 : ℝ) * ((n : ℝ) + 1) ^ (1 / 2 : ℝ) :=
                  mul_le_mul (min_le_right _ _) hrpow_cmp (Real.rpow_nonneg hn1.le _) (by norm_num)
            _ = (((n : ℝ) + 1) / 2) * (2 * Real.sqrt ((n : ℝ) + 1))⁻¹ * (1 / 2) := by
                rw [Real.sqrt_eq_rpow]
                have hs : ((n : ℝ) + 1) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hn1 _).ne'
                have hsq2 : ((n : ℝ) + 1) ^ (1 / 2 : ℝ) * ((n : ℝ) + 1) ^ (1 / 2 : ℝ) =
                    (n : ℝ) + 1 := by rw [← Real.rpow_add hn1]; norm_num
                field_simp; linarith [hsq2]
            _ ≤ (n : ℝ) * (r n)⁻¹ * (1 / 2) := by gcongr
            _ = (n : ℝ) / r n * (1 / 2) := by ring
      have hexp_le : Real.exp ((φ n ((r n : ℂ) * Complex.exp (Complex.I * θ))).re -
          (φ n (r n)).re) ≤ Real.exp (-c * ((n : ℝ) + 1) ^ (1 / 5 : ℝ)) :=
        Real.exp_le_exp.mpr ((hre_le1.trans hre_le2).trans (by linarith))
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hball
      exact (mul_le_mul hsqrt_le hexp_le (Real.exp_pos _).le hn1.le).trans hball.le
  refine ((hhayman.mul Stirling.factorial_isEquivalent_stirling).congr_left ?_).congr_right ?_
  · refine Eventually.of_forall fun n ↦ ?_
    simp only [Pi.mul_apply, f, coeff_rBellSeries_zero_eq]
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hrn : 0 < r n := hr_pos n hn
    simp only [Pi.mul_apply, φ]
    rw [show Real.lambertW ((n : ℝ) / k) = r n from rfl, hvar n hn,
      ← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hsqrt_split : Real.sqrt (2 * Real.pi * ((n : ℝ) * (1 + r n))) =
        Real.sqrt (2 * (n : ℝ) * Real.pi) * Real.sqrt (1 + r n) := by
      rw [show 2 * Real.pi * ((n : ℝ) * (1 + r n)) =
          (2 * (n : ℝ) * Real.pi) * (1 + r n) by ring]
      exact Real.sqrt_mul (by positivity) _
    rw [hsqrt_split]
    simp_rw [div_pow, mul_pow]
    have hsqrt_ne : Real.sqrt (2 * (n : ℝ) * Real.pi) ≠ 0 := by positivity
    have h1r_ne : Real.sqrt (1 + r n) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    field_simp [hsqrt_ne, pow_ne_zero n hrn.ne', Real.exp_ne_zero 1, h1r_ne]

/-- **Bell-number asymptotic formula**: specializing `generalMixedBell_isEquivalent` to `k = 1`. -/
theorem bell_isEquivalent :
    (fun n : ℕ ↦ (n.bell : ℝ)) ~[Filter.atTop] fun n : ℕ ↦
      (1 / Real.sqrt (1 + Real.lambertW (n : ℝ))) *
        ((n : ℝ) / (Real.exp 1 * Real.lambertW (n : ℝ))) ^ n *
        Real.exp (Real.exp (Real.lambertW (n : ℝ)) - 1) := by
  simpa using generalMixedBell_isEquivalent (k := 1) le_rfl

/-! ### 2. Bell-shift ratio lemma and exponential dominance -/

/-- Saddle-point exponent `bellSaddleExponent x = x * (W₀(x) - 1) + exp (W₀(x))`. -/
noncomputable def bellSaddleExponent (x : ℝ) : ℝ :=
  x * (Real.lambertW x - 1) + Real.exp (Real.lambertW x)

/-- Unfolding formula for `bellSaddleExponent`. -/
theorem bellSaddleExponent_def :
    bellSaddleExponent = fun x : ℝ ↦
      x * (Real.lambertW x - 1) + Real.exp (Real.lambertW x) := by
  rfl

/-- Pointwise evaluation formula for `bellSaddleExponent`. -/
@[simp]
theorem bellSaddleExponent_apply (x : ℝ) :
    bellSaddleExponent x = x * (Real.lambertW x - 1) + Real.exp (Real.lambertW x) := by
  rfl

/-- Exponential identity for the Bell saddle-point main factor at integer arguments `n ≥ 1`. -/
theorem exp_bellSaddleExponent_sub_one {n : ℕ} (hn : 1 ≤ n) :
    Real.exp (bellSaddleExponent n - 1) =
      ((n : ℝ) / (Real.exp 1 * Real.lambertW n)) ^ n *
        Real.exp (Real.exp (Real.lambertW n) - 1) := by
  have hW_pos : 0 < Real.lambertW n := Real.lambertW_pos (Nat.cast_pos.mpr hn)
  have hexp_W : Real.exp (Real.lambertW n) = (n : ℝ) / Real.lambertW n :=
    Real.exp_lambertW (by linarith [Real.exp_pos (-1)]) hW_pos.ne'
  rw [bellSaddleExponent_apply,
    show (n : ℝ) * (Real.lambertW n - 1) + Real.exp (Real.lambertW n) - 1 =
      (n : ℝ) * (Real.lambertW n - 1) + (Real.exp (Real.lambertW n) - 1) by ring,
    Real.exp_add, Real.exp_nat_mul]
  congr 1; rw [Real.exp_sub, hexp_W, div_div, mul_comm (Real.lambertW n)]

/-- Derivative identity `d/dx bellSaddleExponent(x) = W₀(x)` for `x > 0`. -/
theorem hasDerivAt_bellSaddleExponent {x : ℝ} (hx : 0 < x) :
    HasDerivAt bellSaddleExponent (Real.lambertW x) x := by
  have hx' : -Real.exp (-1) < x := by linarith [Real.exp_pos (-1)]
  have hW_pos : 0 < Real.lambertW x := Real.lambertW_pos hx
  have hW_deriv := Real.hasDerivAt_lambertW_of_ne_zero hx' hx.ne'
  have hexp_W : Real.exp (Real.lambertW x) = x / Real.lambertW x :=
    Real.exp_lambertW hx'.le hW_pos.ne'
  have hsum : (1 * (Real.lambertW x - 1) + x * (Real.lambertW x / (x * (1 + Real.lambertW x)))) +
      Real.exp (Real.lambertW x) * (Real.lambertW x / (x * (1 + Real.lambertW x))) =
      Real.lambertW x := by
    rw [hexp_W]; field_simp [hx.ne', hW_pos.ne', (by linarith : 1 + Real.lambertW x ≠ 0)]; ring
  rw [← hsum]
  exact (((hasDerivAt_id x).mul (hW_deriv.sub_const 1)).add
    ((Real.hasDerivAt_exp (Real.lambertW x)).comp x hW_deriv)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)

private lemma lambertW_succ_sub_le {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ Real.lambertW ((n + 1 : ℕ) : ℝ) - Real.lambertW (n : ℝ) ∧
      Real.lambertW ((n + 1 : ℕ) : ℝ) - Real.lambertW (n : ℝ) ≤ (n : ℝ)⁻¹ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlt : (n : ℝ) < ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hsub : Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ) ⊆ Set.Ici (-Real.exp (-1)) := fun x hx ↦
    Set.mem_Ici.mpr (by linarith [Real.exp_pos (-1), hx.1, hn_pos])
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.lambertW _ hlt
    (Real.continuousOn_lambertW.mono hsub) fun x hx ↦
      Real.hasDerivAt_lambertW_of_ne_zero (by linarith [Real.exp_pos (-1), hx.1, hn_pos])
        (by linarith [hx.1, hn_pos])
  have hc_pos : 0 < c := hn_pos.trans hc.1
  have hWc_pos : 0 < Real.lambertW c := Real.lambertW_pos hc_pos
  rw [show ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 by push_cast; ring, div_one] at hslope
  rw [← hslope]
  refine ⟨by positivity, ?_⟩
  have h1 : Real.lambertW c / (1 + Real.lambertW c) ≤ 1 :=
    (div_le_one (by linarith)).mpr (by linarith)
  calc
    Real.lambertW c / (c * (1 + Real.lambertW c))
      = (Real.lambertW c / (1 + Real.lambertW c)) * c⁻¹ := by
          rw [mul_comm c, ← div_div, div_eq_mul_inv]
    _ ≤ 1 * c⁻¹ := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hc_pos.le)
    _ ≤ (n : ℝ)⁻¹ := by rw [one_mul]; exact inv_anti₀ hn_pos hc.1.le

private lemma bellSaddleExponent_succ_sub {n : ℕ} (hn : 1 ≤ n) :
    Real.lambertW n ≤ bellSaddleExponent (n + 1 : ℕ) - bellSaddleExponent n ∧
      bellSaddleExponent (n + 1 : ℕ) - bellSaddleExponent n ≤
        Real.lambertW ((n + 1 : ℕ) : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlt : (n : ℝ) < ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hW_cont : ContinuousOn Real.lambertW (Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ)) :=
    Real.continuousOn_lambertW.mono fun x hx ↦
      Set.mem_Ici.mpr (by linarith [Real.exp_pos (-1), hx.1, hn_pos])
  have hcont : ContinuousOn bellSaddleExponent (Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ)) := by
    rw [bellSaddleExponent_def]
    exact (continuousOn_id.mul (hW_cont.sub continuousOn_const)).add
      (Real.continuous_exp.comp_continuousOn hW_cont)
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope bellSaddleExponent _ hlt hcont
    fun x hx ↦ hasDerivAt_bellSaddleExponent (hn_pos.trans hx.1)
  rw [show ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 by push_cast; ring, div_one] at hslope
  rw [← hslope]
  exact ⟨Real.lambertW_monoOn (Set.mem_Ici.mpr (by linarith [Real.exp_pos (-1), hn_pos]))
      (Set.mem_Ici.mpr (by linarith [Real.exp_pos (-1), hn_pos, hc.1])) hc.1.le,
    Real.lambertW_monoOn (Set.mem_Ici.mpr (by linarith [Real.exp_pos (-1), hn_pos, hc.1]))
      (Set.mem_Ici.mpr (by linarith [Real.exp_pos (-1), hn_pos, hc.1, hc.2])) hc.2.le⟩

private lemma bell_succ_isEquivalent :
    (fun n : ℕ ↦ ((n + 1).bell : ℝ)) ~[Filter.atTop] fun n : ℕ ↦
      ((n : ℝ) / Real.lambertW n) * (n.bell : ℝ) := by
  let g : ℕ → ℝ := fun n ↦
    (1 / Real.sqrt (1 + Real.lambertW (n : ℝ))) * Real.exp (bellSaddleExponent n - 1)
  have hB : (fun n : ℕ ↦ (n.bell : ℝ)) ~[Filter.atTop] g :=
    bell_isEquivalent.congr_right (Filter.eventually_ge_atTop 1 |>.mono fun n hn ↦ by
      dsimp only [g]; rw [exp_bellSaddleExponent_sub_one hn, mul_assoc])
  have hexp_diff : Filter.Tendsto
      (fun n : ℕ ↦ bellSaddleExponent (n + 1 : ℕ) - bellSaddleExponent n - Real.lambertW n)
      Filter.atTop (𝓝 0) :=
    squeeze_zero'
      (Filter.eventually_ge_atTop 1 |>.mono fun n hn ↦
        sub_nonneg.mpr (bellSaddleExponent_succ_sub hn).1)
      (Filter.eventually_ge_atTop 1 |>.mono fun n hn ↦ by
        dsimp only [Function.comp_apply]
        linarith [(bellSaddleExponent_succ_sub hn).2, (lambertW_succ_sub_le hn).2])
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  have hexp_ratio : Filter.Tendsto
      (fun n : ℕ ↦ Real.exp (bellSaddleExponent (n + 1 : ℕ) - 1) /
        (((n : ℝ) / Real.lambertW n) * Real.exp (bellSaddleExponent n - 1)))
      Filter.atTop (𝓝 1) := by
    have ht := (Real.continuous_exp.tendsto 0).comp hexp_diff
    rw [Real.exp_zero] at ht
    refine ht.congr' (Filter.eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hW_pos : 0 < Real.lambertW n := Real.lambertW_pos hn_pos
    have hexp_W : Real.exp (Real.lambertW n) = (n : ℝ) / Real.lambertW n :=
      Real.exp_lambertW (by linarith [Real.exp_pos (-1)]) hW_pos.ne'
    simp only [Function.comp_apply]; simp_rw [Real.exp_sub]; rw [hexp_W]
    field_simp [(Real.exp_pos _).ne', hn_pos.ne', hW_pos.ne']
  have hsqrt_ratio : Filter.Tendsto
      (fun n : ℕ ↦ Real.sqrt (1 + Real.lambertW (n : ℝ)) /
        Real.sqrt (1 + Real.lambertW ((n + 1 : ℕ) : ℝ))) Filter.atTop (𝓝 1) := by
    have hsub : Filter.Tendsto
        (fun n : ℕ ↦ (Real.lambertW ((n + 1 : ℕ) : ℝ) - Real.lambertW (n : ℝ)) /
          (1 + Real.lambertW ((n + 1 : ℕ) : ℝ))) Filter.atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun n ↦ ?_) ?_
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      · by_cases hn0 : n = 0
        · subst hn0
          rw [Nat.cast_zero, Real.lambertW_zero, sub_zero, Nat.zero_add, Nat.cast_one]
          exact div_nonneg (Real.lambertW_nonneg zero_le_one)
            (by linarith [Real.lambertW_nonneg zero_le_one])
        · exact div_nonneg (lambertW_succ_sub_le (Nat.pos_of_ne_zero hn0)).1
            (by linarith [Real.lambertW_nonneg (Nat.cast_nonneg (α := ℝ) (n + 1))])
      · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        exact (div_le_self (lambertW_succ_sub_le hn).1
          (by linarith [Real.lambertW_nonneg (Nat.cast_nonneg (α := ℝ) (n + 1))])).trans
          (lambertW_succ_sub_le hn).2
    have h1 : Filter.Tendsto
        (fun n : ℕ ↦ (1 + Real.lambertW (n : ℝ)) / (1 + Real.lambertW ((n + 1 : ℕ) : ℝ)))
        Filter.atTop (𝓝 1) := by
      have h1' := (tendsto_const_nhds (x := (1 : ℝ))).sub hsub
      rw [sub_zero] at h1'
      refine h1'.congr' (Eventually.of_forall fun n ↦ ?_)
      have hpos : 0 < 1 + Real.lambertW ((n + 1 : ℕ) : ℝ) := by
        linarith [Real.lambertW_nonneg (Nat.cast_nonneg (α := ℝ) (n + 1))]
      dsimp only; field_simp [hpos.ne']; ring
    have hs := (Real.continuous_sqrt.tendsto 1).comp h1
    rw [Real.sqrt_one] at hs
    refine hs.congr' (Eventually.of_forall fun n ↦ ?_)
    simp only [Function.comp_apply]
    exact Real.sqrt_div (by linarith [Real.lambertW_nonneg (Nat.cast_nonneg (α := ℝ) n)]) _
  have hg_equiv : (fun n : ℕ ↦ g (n + 1)) ~[Filter.atTop]
      fun n : ℕ ↦ ((n : ℝ) / Real.lambertW n) * g n := by
    refine Asymptotics.isEquivalent_of_tendsto_one ?_
    have ht := hsqrt_ratio.mul hexp_ratio
    rw [mul_one] at ht
    refine ht.congr' (Filter.eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hW_pos : 0 < Real.lambertW n := Real.lambertW_pos hn_pos
    have hs1 : Real.sqrt (1 + Real.lambertW (n : ℝ)) ≠ 0 :=
      (Real.sqrt_pos.mpr (by linarith)).ne'
    have hs2 : Real.sqrt (1 + Real.lambertW ((n + 1 : ℕ) : ℝ)) ≠ 0 :=
      (Real.sqrt_pos.mpr
        (by linarith [Real.lambertW_nonneg (Nat.cast_nonneg (α := ℝ) (n + 1))])).ne'
    dsimp only [g, Pi.div_apply]; push_cast
    field_simp [hs1, hs2, hn_pos.ne', hW_pos.ne', (Real.exp_pos _).ne']
  have hmul := (Asymptotics.IsEquivalent.refl (u := fun n : ℕ ↦ (n : ℝ) / Real.lambertW n)).mul
    hB.symm
  exact ((hB.comp_tendsto (Filter.tendsto_add_atTop_nat 1)).trans hg_equiv).trans
    (hmul.congr_right (Eventually.of_forall fun _ ↦ rfl))

private lemma div_lambertW_succ_isEquivalent :
    (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) / Real.lambertW ((n + 1 : ℕ) : ℝ)) ~[Filter.atTop]
      fun n : ℕ ↦ (n : ℝ) / Real.lambertW (n : ℝ) := by
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have h1 : Filter.Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) / (n : ℝ)) Filter.atTop (𝓝 1) := by
    simpa using (tendsto_natCast_div_add_atTop (1 : ℝ)).inv₀ one_ne_zero |>.congr fun n ↦ by
      rw [inv_div]
  have hsub : Filter.Tendsto
      (fun n : ℕ ↦ (Real.lambertW ((n + 1 : ℕ) : ℝ) - Real.lambertW (n : ℝ)) /
        Real.lambertW ((n + 1 : ℕ) : ℝ)) Filter.atTop (𝓝 0) := by
    refine squeeze_zero'
      (Filter.eventually_ge_atTop 1 |>.mono fun n hn ↦
        div_nonneg (lambertW_succ_sub_le hn).1
          (Real.lambertW_nonneg (Nat.cast_nonneg (α := ℝ) (n + 1))))
      ?_ (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    filter_upwards [Filter.eventually_ge_atTop 1,
      (Real.tendsto_lambertW_atTop.comp tendsto_natCast_atTop_atTop).eventually
        (Filter.eventually_ge_atTop (1 : ℝ))] with n hn hW1
    dsimp only [Function.comp_apply] at hW1
    have hW2 : 1 ≤ Real.lambertW ((n + 1 : ℕ) : ℝ) :=
      hW1.trans (Real.lambertW_monoOn (Set.mem_Ici.mpr (by linarith [Real.exp_pos (-1)]))
        (Set.mem_Ici.mpr (by linarith [Real.exp_pos (-1)])) (by push_cast; linarith))
    exact (div_le_self (lambertW_succ_sub_le hn).1 hW2).trans (lambertW_succ_sub_le hn).2
  have h2 : Filter.Tendsto
      (fun n : ℕ ↦ Real.lambertW (n : ℝ) / Real.lambertW ((n + 1 : ℕ) : ℝ))
      Filter.atTop (𝓝 1) := by
    have hsub' := (tendsto_const_nhds (x := (1 : ℝ))).sub hsub
    rw [sub_zero] at hsub'
    refine hsub'.congr' (Filter.eventually_ge_atTop 1 |>.mono fun n _ ↦ ?_)
    have hW_pos : 0 < Real.lambertW ((n + 1 : ℕ) : ℝ) := Real.lambertW_pos (by positivity)
    field_simp [hW_pos.ne']; ring
  have hmul := h1.mul h2
  rw [mul_one] at hmul
  refine hmul.congr' (Filter.eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hW_pos : 0 < Real.lambertW (n : ℝ) := Real.lambertW_pos hn_pos
  have hW1_pos : 0 < Real.lambertW ((n + 1 : ℕ) : ℝ) := Real.lambertW_pos (by positivity)
  simp only [Pi.div_apply]; field_simp [hn_pos.ne', hW_pos.ne', hW1_pos.ne']

private lemma tendsto_div_lambertW_atTop :
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.lambertW (n : ℝ)) Filter.atTop Filter.atTop := by
  refine (Real.tendsto_exp_atTop.comp
    (Real.tendsto_lambertW_atTop.comp tendsto_natCast_atTop_atTop)).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hW_pos : 0 < Real.lambertW (n : ℝ) := Real.lambertW_pos (Nat.cast_pos.mpr hn)
  exact Real.exp_lambertW (by linarith [Real.exp_pos (-1)]) hW_pos.ne'

/-- **Bell-shift ratio lemma**: for every fixed `i : ℕ`,
`((n + i).bell : ℝ) ~[atTop] ((n : ℝ) / Real.lambertW n) ^ i * (n.bell : ℝ)`. -/
theorem bell_add_isEquivalent (i : ℕ) :
    (fun n : ℕ ↦ ((n + i).bell : ℝ)) ~[Filter.atTop] fun n : ℕ ↦
      ((n : ℝ) / Real.lambertW n) ^ i * (n.bell : ℝ) := by
  induction i with
  | zero => simp [Asymptotics.IsEquivalent.refl]
  | succ i ih =>
    have hshift : (fun n : ℕ ↦ ((n + (i + 1)).bell : ℝ)) ~[Filter.atTop] fun n ↦
        (((n + 1 : ℕ) : ℝ) / Real.lambertW ((n + 1 : ℕ) : ℝ)) ^ i * ((n + 1).bell : ℝ) :=
      (ih.comp_tendsto (Filter.tendsto_add_atTop_nat 1)).congr_left
        (Eventually.of_forall fun n ↦ by simp [Nat.add_assoc, Nat.add_comm 1 i])
    exact (hshift.trans ((div_lambertW_succ_isEquivalent.pow i).mul
      bell_succ_isEquivalent)).congr_right (Eventually.of_forall fun n ↦ by
        simp only [Pi.mul_apply, Pi.pow_apply]; rw [pow_succ, mul_assoc])

/-- **Exponential dominance of Bell numbers**: `c ^ n = o(n.bell)` for every `c : ℝ`. -/
theorem pow_isLittleO_bell (c : ℝ) :
    (fun n : ℕ ↦ c ^ n) =o[Filter.atTop] fun n : ℕ ↦ (n.bell : ℝ) := by
  have hlim : Filter.Tendsto
      (fun n : ℕ ↦ (((n : ℝ) / Real.lambertW (n : ℝ)) * (n.bell : ℝ)) / (n.bell : ℝ))
      Filter.atTop Filter.atTop :=
    tendsto_div_lambertW_atTop.congr' (Filter.eventually_ge_atTop 1 |>.mono fun n _ ↦ by
      field_simp [(Nat.cast_pos.mpr (nat_bell_pos n) : (0 : ℝ) < (n.bell : ℝ)).ne'])
  have hratio : Filter.Tendsto (fun n : ℕ ↦ ((n + 1).bell : ℝ) / (n.bell : ℝ))
      Filter.atTop Filter.atTop :=
    (bell_succ_isEquivalent.symm.div
      (Asymptotics.IsEquivalent.refl (u := fun n ↦ (n.bell : ℝ)))).tendsto_atTop hlim
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (hratio.eventually (Filter.eventually_ge_atTop (2 * (|c| + 1))))
  have hstep : ∀ m : ℕ, (2 * (|c| + 1)) ^ m * (N.bell : ℝ) ≤ ((N + m).bell : ℝ) := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      have hbn : (0 : ℝ) < ((N + m).bell : ℝ) := Nat.cast_pos.mpr (nat_bell_pos (N + m))
      have hle := (le_div_iff₀ hbn).mp (hN (N + m) (Nat.le_add_right N m))
      calc
        (2 * (|c| + 1)) ^ (m + 1) * (N.bell : ℝ)
          = (2 * (|c| + 1)) * ((2 * (|c| + 1)) ^ m * (N.bell : ℝ)) := by rw [pow_succ']; ring
        _ ≤ (2 * (|c| + 1)) * ((N + m).bell : ℝ) := by gcongr
        _ ≤ ((N + m + 1).bell : ℝ) := hle
  rw [Asymptotics.isLittleO_iff_tendsto']
  · refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hgeom : Filter.Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n - N)) Filter.atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_sub_atTop_nat N)
    have hbound : Filter.Tendsto
        (fun n : ℕ ↦ (|c| ^ N / (N.bell : ℝ)) * (1 / 2 : ℝ) ^ (n - N))
        Filter.atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_apply] using hgeom.const_mul (|c| ^ N / (N.bell : ℝ))
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hbound
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_sub_cancel_left]
    have hbn : (0 : ℝ) < ((N + m).bell : ℝ) := Nat.cast_pos.mpr (nat_bell_pos (N + m))
    have hNb : (0 : ℝ) < (N.bell : ℝ) := Nat.cast_pos.mpr (nat_bell_pos N)
    rw [norm_div, norm_pow, Real.norm_eq_abs, Real.norm_of_nonneg hbn.le, pow_add]
    have hle_pow : |c| ^ m ≤ (1 / 2 : ℝ) ^ m * (2 * (|c| + 1)) ^ m :=
      (show |c| ^ m = (1 / 2 : ℝ) ^ m * (2 * |c|) ^ m by rw [← mul_pow]; congr 1; ring) ▸
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg zero_le_two (abs_nonneg c))
          (show 2 * |c| ≤ 2 * (|c| + 1) by linarith) m) (by positivity)
    calc
      |c| ^ N * |c| ^ m / ((N + m).bell : ℝ)
        ≤ |c| ^ N * ((1 / 2 : ℝ) ^ m * (2 * (|c| + 1)) ^ m) /
            ((2 * (|c| + 1)) ^ m * (N.bell : ℝ)) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hle_pow (by positivity))
            (mul_pos (pow_pos (by positivity) m) hNb) (hstep m)
      _ = (|c| ^ N / (N.bell : ℝ)) * (1 / 2 : ℝ) ^ m := by
          field_simp [(pow_pos (by positivity : (0 : ℝ) < 2 * (|c| + 1)) m).ne', hNb.ne']
  · exact Eventually.of_forall fun n h ↦ absurd h (Nat.cast_ne_zero.mpr (nat_bell_pos n).ne')

/-! ### 3. Order-k mixed Bell expansion, Case-1 disproof, and sharp repairs (Part 2) -/

private lemma iterate_derivative_rBellSeries_zero (i : ℕ) :
    (PowerSeries.derivative (R := ℚ))^[i] (PowerSeries.rBellSeries 0 (1 : ℚ)) =
      PowerSeries.mk fun n ↦ (1 / (n.factorial : ℚ)) * ((n + i).bell : ℚ) := by
  induction i with
  | zero => ext n; simp [PowerSeries.coeff_rBellSeries, div_eq_inv_mul]
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih]
    ext n
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
      Nat.factorial_succ, show n + (i + 1) = n + 1 + i by omega]
    have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have h1 : ((n : ℚ) + 1) ≠ 0 := by positivity
    push_cast; field_simp [hn0, h1]

private lemma derivative_rBellSeries_zero_one :
    PowerSeries.derivative (R := ℚ) (PowerSeries.rBellSeries 0 (1 : ℚ)) =
      PowerSeries.exp ℚ * PowerSeries.rBellSeries 0 (1 : ℚ) := by
  have h0 := (iterate_derivative_rBellSeries_zero 0).symm
  simp only [Function.iterate_zero, id_eq] at h0
  rw [← Function.iterate_one (PowerSeries.derivative (R := ℚ)),
    iterate_derivative_rBellSeries_zero 1, ← h0]
  ext n
  have hexp : PowerSeries.exp ℚ = PowerSeries.mk fun j ↦ (1 / (j.factorial : ℚ)) * (1 : ℚ) := by
    ext j; simp [PowerSeries.coeff_exp]
  rw [hexp, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    PowerSeries.coeff_mk]
  have hsum : ∑ j ∈ Finset.range (n + 1),
      PowerSeries.coeff j (PowerSeries.mk fun k ↦ (1 / (k.factorial : ℚ)) * (1 : ℚ)) *
        PowerSeries.coeff (n - j) (PowerSeries.mk fun k ↦ (1 / (k.factorial : ℚ)) *
          ((k + 0).bell : ℚ)) =
      (1 / (n.factorial : ℚ)) *
        ∑ j ∈ Finset.range (n + 1), (n.choose j : ℚ) * ((n - j).bell : ℚ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, add_zero]
    have hch : (n.choose j : ℚ) * (j.factorial : ℚ) * ((n - j).factorial : ℚ) =
        (n.factorial : ℚ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjn
    have hj0 : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hnj0 : ((n - j).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - j))
    have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp [hj0, hnj0, hn0]; linear_combination -((n - j).bell : ℚ) * hch
  rw [hsum]; congr 1
  have hbell : ∑ j ∈ Finset.range (n + 1), n.choose j * (n - j).bell = (n + 1).bell := by
    have h := (Nat.bell_succ n).symm; rwa [← Nat.range_succ_eq_Iic] at h
  exact_mod_cast hbell.symm

private lemma exp_pow_mul_rBellSeries_zero_one (m : ℕ) :
    PowerSeries.exp ℚ ^ m * PowerSeries.rBellSeries 0 (1 : ℚ) =
      ∑ i ∈ Finset.range (m + 1),
        (Nat.signedStirlingFirst m i : ℚ) •
          ((PowerSeries.derivative (R := ℚ))^[i] (PowerSeries.rBellSeries 0 (1 : ℚ))) := by
  let D := PowerSeries.derivative (R := ℚ)
  let F := PowerSeries.rBellSeries 0 (1 : ℚ)
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep : PowerSeries.exp ℚ ^ (m + 1) * F =
        D (PowerSeries.exp ℚ ^ m * F) - (m : ℚ) • (PowerSeries.exp ℚ ^ m * F) := by
      have hD_pow : D (PowerSeries.exp ℚ ^ m) = (m : ℚ) • PowerSeries.exp ℚ ^ m := by
        cases m with
        | zero => simp [D]
        | succ k =>
          rw [PowerSeries.derivative_pow, PowerSeries.derivative_exp, Nat.add_sub_cancel]
          simp only [Algebra.smul_def, map_add, map_one, map_natCast, Nat.cast_add, Nat.cast_one]
          rw [pow_succ (PowerSeries.exp ℚ) k]; ring
      have hleib : D (PowerSeries.exp ℚ ^ m * F) =
          D (PowerSeries.exp ℚ ^ m) * F + PowerSeries.exp ℚ ^ m * D F := by
        dsimp only [D]; rw [PowerSeries.derivative.leibniz]; simp only [smul_eq_mul]; ring
      rw [hleib, hD_pow, derivative_rBellSeries_zero_one, smul_mul_assoc, pow_succ']
      dsimp only [F]; ring
    rw [hstep, ih, map_sum, Finset.smul_sum]
    dsimp only [D, F]
    simp_rw [Derivation.map_smul, smul_smul, ← Function.iterate_succ_apply']
    have hsum1 :
        ∑ i ∈ Finset.range (m + 1), (Nat.signedStirlingFirst m i : ℚ) • (D^[i + 1] F) =
          ∑ j ∈ Finset.range (m + 2),
            (if j = 0 then (0 : ℚ) else (Nat.signedStirlingFirst m (j - 1) : ℚ)) • (D^[j] F) := by
      symm; rw [Finset.sum_range_succ']
      have h0 : (if (0 : ℕ) = 0 then (0 : ℚ) else Nat.signedStirlingFirst m (0 - 1)) = 0 := rfl
      rw [h0, zero_smul, add_zero]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero j)), Nat.add_sub_cancel]
    have hsum2 :
        ∑ i ∈ Finset.range (m + 1), ((m : ℚ) * (Nat.signedStirlingFirst m i : ℚ)) • (D^[i] F) =
          ∑ j ∈ Finset.range (m + 2),
            ((m : ℚ) * (Nat.signedStirlingFirst m j : ℚ)) • (D^[j] F) := by
      symm
      rw [Finset.sum_range_succ, Nat.signedStirlingFirst_eq_zero_of_lt (Nat.lt_succ_self m),
        Int.cast_zero, mul_zero, zero_smul, add_zero]
    rw [hsum1, hsum2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← sub_smul]; congr 1
    cases j with
    | zero => cases m <;> simp
    | succ j =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      exact_mod_cast (Nat.signedStirlingFirst_succ_succ m j).symm

/-- Exact Bell-shift integer expansion of `extMixedBellOrder n k`:
`(extMixedBellOrder n k : ℤ) = ((n + k).bell : ℤ) +
  ∑ i ∈ Finset.range k, c k i * ((n + i).bell : ℤ)`. -/
theorem extMixedBellOrder_eq_bell_add_sum (n k : ℕ) :
    (extMixedBellOrder n k : ℤ) = ((n + k).bell : ℤ) +
      ∑ i ∈ Finset.range k,
        (∑ m ∈ Finset.range (k + 1),
          (-1 : ℤ) ^ (k - m) * (k.choose m : ℤ) * Nat.signedStirlingFirst m i) *
        ((n + i).bell : ℤ) := by
  let D := PowerSeries.derivative (R := ℚ)
  let F := PowerSeries.rBellSeries 0 (1 : ℚ)
  let c : ℕ → ℤ := fun i ↦ ∑ m ∈ Finset.range (k + 1),
    (-1 : ℤ) ^ (k - m) * (k.choose m : ℤ) * Nat.signedStirlingFirst m i
  have hexp_pow : (PowerSeries.exp ℚ - 1) ^ k * F =
      ∑ i ∈ Finset.range (k + 1), (c i : ℚ) • (D^[i] F) := by
    have hbin : (PowerSeries.exp ℚ - 1 : ℚ⟦X⟧) ^ k =
        ∑ m ∈ Finset.range (k + 1),
          ((-1 : ℚ) ^ (k - m) * (k.choose m : ℚ)) • (PowerSeries.exp ℚ) ^ m := by
      rw [sub_eq_add_neg, add_pow]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hC : PowerSeries.C ((-1 : ℚ) ^ (k - m) * (k.choose m : ℚ)) =
          (-1 : ℚ⟦X⟧) ^ (k - m) * (k.choose m : ℚ⟦X⟧) := by simp
      rw [PowerSeries.smul_eq_C_mul, hC]; ring
    rw [hbin, Finset.sum_mul]
    have hinner :
        ∑ m ∈ Finset.range (k + 1),
            ((-1 : ℚ) ^ (k - m) * (k.choose m : ℚ)) • PowerSeries.exp ℚ ^ m * F =
          ∑ m ∈ Finset.range (k + 1), ∑ i ∈ Finset.range (k + 1),
            ((-1 : ℚ) ^ (k - m) * (k.choose m : ℚ) * (Nat.signedStirlingFirst m i : ℚ)) •
              (D^[i] F) := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      rw [smul_mul_assoc, exp_pow_mul_rBellSeries_zero_one m, Finset.smul_sum]
      refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hmk)) fun i hi hmi ↦ ?_).trans
        (Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul])
      have hlt : m < i := by simp only [Finset.mem_range, not_lt] at hi hmi; omega
      rw [Nat.signedStirlingFirst_eq_zero_of_lt hlt, Int.cast_zero, zero_smul, smul_zero]
    rw [hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_smul]; congr 1; dsimp only [c]; push_cast; rfl
  have hlhs : (PowerSeries.exp ℚ - 1) ^ k * F =
      PowerSeries.mk fun m ↦ (1 / (m.factorial : ℚ)) * (extMixedBellOrder m k : ℚ) := by
    have h := powerSeries_extMixedBellOrder (R := ℚ) k 1
    rw [PowerSeries.subst_exp_C_mul_exp_sub_one_eq_rBellSeries_zero] at h
    simpa [F, extMixedBellPoly_one] using h
  rw [hlhs] at hexp_pow
  have hcoeff := congrArg (PowerSeries.coeff n) hexp_pow
  rw [PowerSeries.coeff_mk, map_sum] at hcoeff
  dsimp only [D, F] at hcoeff
  simp_rw [map_smul, iterate_derivative_rBellSeries_zero, PowerSeries.coeff_mk,
    smul_eq_mul] at hcoeff
  have hq : (extMixedBellOrder n k : ℚ) =
      ∑ i ∈ Finset.range (k + 1), (c i : ℚ) * ((n + i).bell : ℚ) := by
    apply mul_left_cancel₀ (one_div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)))
    rw [hcoeff, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hck : c k = 1 := by
    dsimp only [c]
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, Nat.choose_self, Nat.cast_one,
      one_mul, Nat.signedStirlingFirst_self, Finset.sum_eq_zero fun m hm ↦ by
        rw [Nat.signedStirlingFirst_eq_zero_of_lt (Finset.mem_range.mp hm), mul_zero], zero_add]
  have hz : (extMixedBellOrder n k : ℤ) =
      ∑ i ∈ Finset.range (k + 1), c i * ((n + i).bell : ℤ) := by exact_mod_cast hq
  rw [hz, Finset.sum_range_succ, hck, one_mul, add_comm]

/-- **Extended order-`k` mixed Bell asymptotics**:
`(extMixedBellOrder n k : ℝ) ~[atTop] ((n : ℝ) / Real.lambertW n) ^ k * (n.bell : ℝ)`. -/
theorem extMixedBellOrder_isEquivalent (k : ℕ) :
    (fun n : ℕ ↦ (extMixedBellOrder n k : ℝ)) ~[Filter.atTop] fun n : ℕ ↦
      ((n : ℝ) / Real.lambertW n) ^ k * (n.bell : ℝ) := by
  let c : ℕ → ℤ := fun i ↦ ∑ m ∈ Finset.range (k + 1),
    (-1 : ℤ) ^ (k - m) * (k.choose m : ℤ) * Nat.signedStirlingFirst m i
  have htail :
      (fun n : ℕ ↦ ∑ i ∈ Finset.range k, (c i : ℝ) * ((n + i).bell : ℝ)) =o[Filter.atTop]
        fun n : ℕ ↦ ((n : ℝ) / Real.lambertW n) ^ k * (n.bell : ℝ) := by
    refine IsLittleO.fun_sum fun i hi ↦ ?_
    have hik : i < k := Finset.mem_range.mp hi
    have hi_o : (fun n : ℕ ↦ ((n : ℝ) / Real.lambertW n) ^ i * (n.bell : ℝ)) =o[Filter.atTop]
        fun n : ℕ ↦ ((n : ℝ) / Real.lambertW n) ^ k * (n.bell : ℝ) := by
      rw [Asymptotics.isLittleO_iff_tendsto']
      · refine (tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by omega : k - i ≠ 0)).comp
          tendsto_div_lambertW_atTop)).congr'
            (Filter.eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_)
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        have hW_pos : 0 < Real.lambertW (n : ℝ) := Real.lambertW_pos hn_pos
        have hbn : (0 : ℝ) < (n.bell : ℝ) := Nat.cast_pos.mpr (nat_bell_pos n)
        simp only [Function.comp_apply]
        nth_rw 2 [show k = i + (k - i) by omega]; rw [pow_add]
        field_simp [(div_pos hn_pos hW_pos).ne', hbn.ne']
      · filter_upwards [Filter.eventually_ge_atTop 1] with n hn h0
        have hW_pos : 0 < Real.lambertW (n : ℝ) := Real.lambertW_pos (Nat.cast_pos.mpr hn)
        have hbn : (0 : ℝ) < (n.bell : ℝ) := Nat.cast_pos.mpr (nat_bell_pos n)
        exact absurd h0 (by positivity)
    exact ((bell_add_isEquivalent i).isBigO.trans_isLittleO hi_o).const_mul_left (c i : ℝ)
  refine ((bell_add_isEquivalent k).add_isLittleO htail).congr_left
    (Eventually.of_forall fun n ↦ ?_)
  simpa [c] using (congrArg (Int.cast (R := ℝ)) (extMixedBellOrder_eq_bell_add_sum n k)).symm

/-- **Distinguished-block partition asymptotics**:
`(distinguishedPartitionCount n k : ℝ) ~[atTop]
  (k.factorial : ℝ)⁻¹ * ((n : ℝ) / Real.lambertW n) ^ k * (n.bell : ℝ)`. -/
theorem distinguishedPartitionCount_isEquivalent (k : ℕ) :
    (fun n : ℕ ↦ (distinguishedPartitionCount n k : ℝ)) ~[Filter.atTop] fun n : ℕ ↦
      (k.factorial : ℝ)⁻¹ * ((n : ℝ) / Real.lambertW n) ^ k * (n.bell : ℝ) := by
  have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  refine (((Asymptotics.IsEquivalent.refl (u := fun _ : ℕ ↦ (k.factorial : ℝ)⁻¹)).mul
    (extMixedBellOrder_isEquivalent k)).congr_left (Eventually.of_forall fun n ↦ ?_)).congr_right
    (Eventually.of_forall fun n ↦ by simp only [Pi.mul_apply]; ring)
  have h := congrArg (Nat.cast (R := ℝ)) (extMixedBellOrder_eq_factorial_mul_distinguished n k)
  push_cast at h; simp only [Pi.mul_apply]; rw [h]; field_simp [hk_ne]

/-- **Sharp asymptotic for order-`k` mixed Bell numbers**: for every `k : ℕ`,
`(mixedBellOrder n k : ℝ) ~[atTop]
  ((n : ℝ) / Real.lambertW n) ^ k * (n.bell : ℝ)` (without `1 / k!`). -/
theorem mixedBellOrder_isEquivalent (k : ℕ) :
    (fun n : ℕ ↦ (mixedBellOrder n k : ℝ)) ~[Filter.atTop] fun n : ℕ ↦
      ((n : ℝ) / Real.lambertW n) ^ k * (n.bell : ℝ) := by
  have hpow_le : (fun n : ℕ ↦ ((k.factorial * n.stirlingSecond k : ℕ) : ℝ)) =O[Filter.atTop]
      fun n : ℕ ↦ (k : ℝ) ^ n := by
    refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun n ↦ ?_)
    rw [one_mul, Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg _) _)]
    exact_mod_cast Nat.factorial_mul_stirlingSecond_le_pow n k
  have hbell_O : (fun n : ℕ ↦ (n.bell : ℝ)) =O[Filter.atTop]
      fun n : ℕ ↦ ((n : ℝ) / Real.lambertW n) ^ k * (n.bell : ℝ) := by
    refine Asymptotics.IsBigO.of_bound 1 (Filter.eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_)
    have hdiv_ge : 1 ≤ (n : ℝ) / Real.lambertW n :=
      (Real.one_lt_div_lambertW (Nat.cast_pos.mpr hn)).le
    rw [one_mul, Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (mul_nonneg (pow_nonneg (by linarith) _) (Nat.cast_nonneg _))]
    exact le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_pow₀ hdiv_ge)
  have hrem_o := (hpow_le.trans_isLittleO (pow_isLittleO_bell (k : ℝ))).trans_isBigO hbell_O
  refine ((extMixedBellOrder_isEquivalent k).add_isLittleO hrem_o.neg_left).congr_left
    (Eventually.of_forall fun n ↦ ?_)
  have h := congrArg (Nat.cast (R := ℝ)) (mixedBellOrder_add_factorial_mul_stirlingSecond n k)
  push_cast at h; simp only [Pi.add_apply, Nat.cast_mul]; linarith

/-- **Case-1 disproof of the `1 / k!` order-`k` mixed Bell asymptotic**: the literal formula
with `1 / k!` is false for every `k ≥ 2` (since the ratio tends to `k! ≠ 1`). -/
theorem mixedBellOrder_asymptotic_literal_false {k : ℕ} (hk : 2 ≤ k) :
    ¬ ((fun n : ℕ ↦ (mixedBellOrder n k : ℝ)) ~[Filter.atTop] fun n : ℕ ↦
      (k.factorial : ℝ)⁻¹ * ((n : ℝ) / Real.lambertW n) ^ k * (n.bell : ℝ)) := by
  intro hlit
  have hpos : ∀ᶠ n : ℕ in Filter.atTop,
      0 < ((n : ℝ) / Real.lambertW n) ^ k * (n.bell : ℝ) :=
    Filter.eventually_ge_atTop 1 |>.mono fun n hn ↦ by
      have hW_pos : 0 < Real.lambertW (n : ℝ) := Real.lambertW_pos (Nat.cast_pos.mpr hn)
      have hbn : (0 : ℝ) < (n.bell : ℝ) := Nat.cast_pos.mpr (nat_bell_pos n)
      positivity
  have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have ht1 := (Asymptotics.isEquivalent_iff_tendsto_one (hpos.mono fun n hn ↦ by
    rw [mul_assoc]
    exact (mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos k)))
      hn).ne')).mp ((mixedBellOrder_isEquivalent k).symm.trans hlit)
  have ht_const : Filter.Tendsto (fun n : ℕ ↦
      (((n : ℝ) / Real.lambertW n) ^ k * (n.bell : ℝ)) /
        ((k.factorial : ℝ)⁻¹ * ((n : ℝ) / Real.lambertW n) ^ k * (n.bell : ℝ)))
      Filter.atTop (𝓝 (k.factorial : ℝ)) :=
    tendsto_const_nhds.congr' (hpos.mono fun n hn ↦ by
      dsimp only
      rw [mul_assoc (k.factorial : ℝ)⁻¹]
      exact (eq_div_iff (mul_ne_zero (inv_ne_zero hk0) hn.ne')).mpr
        (by rw [← mul_assoc, mul_inv_cancel₀ hk0, one_mul]))
  have hfac_eq : (k.factorial : ℝ) = 1 := tendsto_nhds_unique ht_const ht1
  have h2_le : (2 : ℝ) ≤ (k.factorial : ℝ) := by
    exact_mod_cast (Nat.factorial_two.symm.le.trans (Nat.factorial_le hk))
  linarith

/-- Concrete Case-1 disproof witness at `k = 2`. -/
theorem mixedBellOrder_asymptotic_literal_false_two :
    ¬ ((fun n : ℕ ↦ (mixedBellOrder n 2 : ℝ)) ~[Filter.atTop] fun n : ℕ ↦
      ((2 : ℕ).factorial : ℝ)⁻¹ * ((n : ℝ) / Real.lambertW n) ^ 2 * (n.bell : ℝ)) :=
  mixedBellOrder_asymptotic_literal_false le_rfl

/-! ### 4. Universal pole-subtraction and singularity transfer at log 2 (Parts 3–4) -/

private lemma log_two_pos : 0 < Real.log 2 := Real.log_pos one_lt_two

private lemma log_two_lt_one : Real.log 2 < 1 :=
  (Real.log_lt_iff_lt_exp zero_lt_two).mpr (by linarith [Real.exp_one_gt_d9])

private lemma complex_exp_log_two : Complex.exp (Real.log 2 : ℂ) = 2 := by
  rw [← Complex.ofReal_exp, Real.exp_log zero_lt_two]; norm_num

private lemma norm_log_two_ℂ : ‖(Real.log 2 : ℂ)‖ = Real.log 2 := by
  rw [Complex.norm_real, Real.norm_of_nonneg log_two_pos.le]

private lemma dslope_exp_ne_zero_of_ball {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) (3 / 2)) :
    dslope Complex.exp (Real.log 2 : ℂ) z ≠ 0 := by
  let ρ : ℂ := (Real.log 2 : ℂ)
  change dslope Complex.exp ρ z ≠ 0
  by_cases hzr : z = ρ
  · rw [hzr, dslope_same, Complex.deriv_exp, complex_exp_log_two]; norm_num
  · intro hQ
    have hdiff := sub_smul_dslope Complex.exp ρ z
    rw [hQ, smul_zero] at hdiff
    have hexp1 : Complex.exp (z - ρ) = 1 := by
      rw [Complex.exp_sub, sub_eq_zero.mp hdiff.symm, div_self (Complex.exp_ne_zero ρ)]
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hexp1
    have hm0 : m ≠ 0 := fun h0 ↦ by
      subst h0; simp only [Int.cast_zero, zero_mul] at hm; exact hzr (sub_eq_zero.mp hm)
    have hnorm_ge : 2 * Real.pi ≤ ‖z - ρ‖ := by
      rw [hm, norm_mul, norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
      have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by
        have : 1 ≤ m.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hm0)
        simpa [← Int.cast_abs] using (by exact_mod_cast this : (1 : ℝ) ≤ (m.natAbs : ℝ))
      nlinarith [Real.pi_pos]
    have hz' : ‖z‖ < 3 / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have hnorm_lt : ‖z - ρ‖ < 2 * Real.pi :=
      (norm_sub_le z ρ).trans_lt
        (by rw [norm_log_two_ℂ]; linarith [log_two_lt_one, Real.pi_gt_three])
    exact not_lt_of_ge hnorm_ge hnorm_lt

/-- **Universal double-`dslope` pole-subtraction lemma at `ρ = Real.log 2`**: for any entire
function `A : ℂ → ℂ`, subtracting `(A ρ / (2 * ρ)) * (1 - z / ρ)⁻¹` from `A z / (2 - exp z)`
leaves a function `H z` holomorphic on `Metric.ball 0 (3 / 2)`. -/
theorem two_sub_exp_pole_decomposition {A : ℂ → ℂ} (hA : Differentiable ℂ A) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (Metric.ball (0 : ℂ) (3 / 2)) ∧
      ∀ z : ℂ, ‖z‖ < Real.log 2 →
        A z / (2 - Complex.exp z) =
          (A (Real.log 2 : ℂ) / (2 * (Real.log 2 : ℂ))) *
            (1 - z / (Real.log 2 : ℂ))⁻¹ + H z := by
  let ρ : ℂ := (Real.log 2 : ℂ)
  change ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (Metric.ball (0 : ℂ) (3 / 2)) ∧
      ∀ z : ℂ, ‖z‖ < Real.log 2 →
        A z / (2 - Complex.exp z) = (A ρ / (2 * ρ)) * (1 - z / ρ)⁻¹ + H z
  let Q : ℂ → ℂ := dslope Complex.exp ρ
  let N : ℂ → ℂ := fun z ↦ A ρ * Q z - 2 * A z
  let H : ℂ → ℂ := fun z ↦ dslope N ρ z / (2 * Q z)
  have hQ_diff : Differentiable ℂ Q := by
    rw [← differentiableOn_univ]
    exact (Complex.differentiableOn_dslope Filter.univ_mem).mpr
      Complex.differentiable_exp.differentiableOn
  have hdN_diff : Differentiable ℂ (dslope N ρ) := by
    rw [← differentiableOn_univ]
    exact (Complex.differentiableOn_dslope Filter.univ_mem).mpr
      ((hQ_diff.const_mul (A ρ)).sub (hA.const_mul 2)).differentiableOn
  refine ⟨H, hdN_diff.differentiableOn.div (hQ_diff.differentiableOn.const_mul 2) fun z hz ↦
    mul_ne_zero two_ne_zero (dslope_exp_ne_zero_of_ball hz), fun z hz ↦ ?_⟩
  have hQz : Q z ≠ 0 := dslope_exp_ne_zero_of_ball
    (by rw [Metric.mem_ball, dist_zero_right]; exact hz.trans (log_two_lt_one.trans (by norm_num)))
  have hρ_ne : ρ ≠ 0 := Complex.ofReal_ne_zero.mpr log_two_pos.ne'
  have hzρ : z ≠ ρ := fun heq ↦ by
    have hnorm : ‖z‖ = Real.log 2 := by rw [heq]; exact norm_log_two_ℂ
    linarith
  have hsub_ne : z - ρ ≠ 0 := sub_ne_zero.mpr hzρ
  have h2exp : 2 - Complex.exp z = -(z - ρ) * Q z := by
    have hd := sub_smul_dslope Complex.exp ρ z
    rw [smul_eq_mul, complex_exp_log_two] at hd; linear_combination hd
  have hNρ : N ρ = 0 := by
    dsimp only [N, Q]; rw [dslope_same, Complex.deriv_exp, complex_exp_log_two]; ring
  have hH_mul : H z = (A ρ * Q z - 2 * A z) / ((z - ρ) * (2 * Q z)) := by
    have hd := sub_smul_dslope_of_zero hNρ z
    rw [smul_eq_mul] at hd
    dsimp only [N] at hd
    change dslope (fun w ↦ A ρ * Q w - 2 * A w) ρ z / (2 * Q z) = _
    rw [← hd]
    field_simp [hsub_ne, hQz]
  have h1sub_eq : (1 - z / ρ)⁻¹ = -ρ / (z - ρ) := by field_simp [hρ_ne, hsub_ne]; ring
  rw [hH_mul, h2exp, h1sub_eq]; field_simp [hρ_ne, hsub_ne, hQz]; ring

private lemma differentiableOn_ball_hasFPowerSeries {H : ℂ → ℂ}
    (hH : DifferentiableOn ℂ H (Metric.ball (0 : ℂ) (3 / 2))) :
    ∃ h : ℂ⟦X⟧, h.OnOpenDisc 1 ∧
      ∀ z : ℂ, ‖z‖ < 1 → HasSum (fun n : ℕ ↦ PowerSeries.coeff n h * z ^ n) (H z) := by
  have hball := (hH.mono (Metric.closedBall_subset_ball (by norm_num))).hasFPowerSeriesOnBall
    (R := (1 : ℝ≥0)) zero_lt_one
  let p := cauchyPowerSeries H 0 ((1 : ℝ≥0) : ℝ)
  let h : ℂ⟦X⟧ := PowerSeries.mk fun n ↦ p.coeff n
  have hbnd : BddAbove (Set.range fun n : ℕ ↦ ‖PowerSeries.coeff n h‖) := by
    let C : ℝ := (2 * Real.pi)⁻¹ * ∫ θ : ℝ in 0..2 * Real.pi, ‖H (circleMap 0 1 θ)‖
    refine ⟨C, ?_⟩; rintro _ ⟨n, rfl⟩
    dsimp only [h]; rw [PowerSeries.coeff_mk]
    calc
      ‖p.coeff n‖ = ‖p n fun _ ↦ (1 : ℂ)‖ := rfl
      _ ≤ ‖p n‖ * ∏ _i : Fin n, ‖(1 : ℂ)‖ := (p n).le_opNorm _
      _ = ‖p n‖ := by simp
      _ ≤ ((2 * Real.pi)⁻¹ * ∫ θ : ℝ in 0..2 * Real.pi, ‖H (circleMap 0 1 θ)‖) *
            |(1 : ℝ)|⁻¹ ^ n := by
          simpa [p, NNReal.coe_one] using norm_cauchyPowerSeries_le H 0 ((1 : ℝ≥0) : ℝ) n
      _ = C := by simp [C]
  refine ⟨h, PowerSeries.onOpenDisc_of_bddAbove_norm_coeff hbnd, fun z hz ↦ ?_⟩
  have hmem : z ∈ Metric.eball (0 : ℂ) ((1 : ℝ≥0) : ℝ≥0∞) := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_lt_coe, ← NNReal.coe_lt_coe, coe_nnNorm,
      NNReal.coe_one]; exact hz
  have hsum := hball.hasSum hmem
  simp only [zero_add] at hsum
  refine hsum.congr_fun fun n ↦ ?_
  dsimp only [h]; rw [PowerSeries.coeff_mk]
  have hscale : (p n fun _ ↦ z) = z ^ n • (p n fun _ ↦ (1 : ℂ)) := by simp
  rw [hscale, smul_eq_mul, mul_comm]; rfl

private lemma complex_coeff_eq_of_hasSum_eq {c₁ c₂ : ℕ → ℂ} {g : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (h₁ : ∀ z : ℂ, ‖z‖ < r → HasSum (fun n : ℕ ↦ c₁ n * z ^ n) (g z))
    (h₂ : ∀ z : ℂ, ‖z‖ < r → HasSum (fun n : ℕ ↦ c₂ n * z ^ n) (g z)) :
    ∀ n : ℕ, c₁ n = c₂ n := by
  let d : ℕ → ℂ := fun n ↦ c₁ n - c₂ n
  have hd_sum : ∀ z : ℂ, ‖z‖ < r → HasSum (fun n : ℕ ↦ d n * z ^ n) 0 := fun z hz ↦ by
    have h := (h₁ z hz).sub (h₂ z hz); rw [sub_self] at h
    exact h.congr_fun fun n ↦ by dsimp only [d]; ring
  let s : ℝ := r / 2
  have hs_pos : 0 < s := half_pos hr
  have hs_lt : s < r := half_lt_self hr
  have hs_sum : Summable (fun n : ℕ ↦ d n * (s : ℂ) ^ n) :=
    (hd_sum (s : ℂ) (by simpa [Real.norm_of_nonneg hs_pos.le] using hs_lt)).summable
  have ht0 : Filter.Tendsto (fun n ↦ ‖d n * (s : ℂ) ^ n‖) Filter.atTop (𝓝 0) := by
    simpa using hs_sum.tendsto_atTop_zero.norm
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (ht0.eventually (gt_mem_nhds zero_lt_one))
  let C : ℝ := max 1 (Finset.sup' (Finset.range (N + 1)) ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
    fun n ↦ ‖d n * (s : ℂ) ^ n‖)
  have hC : ∀ n : ℕ, ‖d n‖ * s ^ n ≤ C := fun n ↦ by
    rw [← show ‖d n * (s : ℂ) ^ n‖ = ‖d n‖ * s ^ n by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]]
    by_cases hn : n < N
    · exact (Finset.le_sup' (fun m ↦ ‖d m * (s : ℂ) ^ m‖)
        (Finset.mem_range.mpr (hn.trans (Nat.lt_succ_self N)))).trans (le_max_right _ _)
    · exact (hN n (Nat.le_of_not_lt hn)).le.trans (le_max_left _ _)
  let p := FormalMultilinearSeries.ofScalars ℂ d
  let s₀ : ℝ≥0 := ⟨s, hs_pos.le⟩
  have hs₀ : (s₀ : ℝ) = s := rfl
  have hp_rad : (s₀ : ℝ≥0∞) ≤ p.radius :=
    p.le_radius_of_bound C fun n ↦ by simpa [p, hs₀] using hC n
  have hp_ball := p.hasFPowerSeriesOnBall
    ((ENNReal.coe_pos.mpr (show (0 : ℝ≥0) < s₀ from hs_pos)).trans_le hp_rad)
  have hp_eq : ∀ᶠ z in 𝓝 (0 : ℂ), p.sum z = 0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hs_pos] with z hz
    have hz_norm : ‖z‖ < s := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have hze : z ∈ Metric.eball (0 : ℂ) p.radius := by
      rw [Metric.mem_eball, edist_zero_right]
      refine lt_of_lt_of_le ?_ hp_rad
      rw [eNorm_lt_coe, ← NNReal.coe_lt_coe, coe_nnNorm, hs₀]; exact hz_norm
    have hsum_p := hp_ball.hasSum hze
    simp only [zero_add] at hsum_p
    exact (hsum_p.congr_fun fun n ↦ by
      simp [p, smul_eq_mul, mul_comm]).unique (hd_sum z (hz_norm.trans hs_lt))
  have hd0 : d = 0 := (FormalMultilinearSeries.ofScalars_series_eq_zero (E := ℂ)).mp
    (hp_ball.hasFPowerSeriesAt.eq_zero_of_eventually hp_eq)
  exact fun n ↦ sub_eq_zero.mp (congrFun hd0 n)

/-- **Universal singularity transfer at `ρ = Real.log 2`**: if `A : ℂ → ℂ` is entire with
`A (Real.log 2) = c ≠ 0` (`c : ℝ`) and `∑ aₙ zⁿ / n! = A(z) / (2 - e^z)` on `‖z‖ < Real.log 2`,
then `aₙ ~ c * n! / (2 * (Real.log 2) ^ (n + 1))`. -/
theorem isEquivalent_of_hasSum_div_two_sub_exp {a : ℕ → ℝ} {A : ℂ → ℂ} {c : ℝ}
    (hc : c ≠ 0) (hA : Differentiable ℂ A) (hAρ : A (Real.log 2 : ℂ) = (c : ℂ))
    (hsum : ∀ z : ℂ, ‖z‖ < Real.log 2 →
      HasSum (fun n : ℕ ↦ (a n : ℂ) * z ^ n / (n.factorial : ℂ))
        (A z / (2 - Complex.exp z))) :
    a ~[Filter.atTop] fun n : ℕ ↦
      c * (n.factorial : ℝ) / (2 * (Real.log 2) ^ (n + 1)) := by
  let ρ : ℂ := (Real.log 2 : ℂ)
  have hρ_ne : ρ ≠ 0 := Complex.ofReal_ne_zero.mpr log_two_pos.ne'
  obtain ⟨H, hH_diff, hdecomp⟩ := two_sub_exp_pole_decomposition hA
  obtain ⟨h, hh_disc, hh_sum⟩ := differentiableOn_ball_hasFPowerSeries hH_diff
  let α : ℂ := A ρ / (2 * ρ)
  have hα_ne : α ≠ 0 := by
    dsimp only [α]; rw [hAρ]
    exact div_ne_zero (Complex.ofReal_ne_zero.mpr hc) (mul_ne_zero two_ne_zero hρ_ne)
  have hcoeff : ∀ n : ℕ,
      (a n : ℂ) / (n.factorial : ℂ) =
        α * ((n + 0).choose 0 : ℂ) * (ρ ^ n)⁻¹ + PowerSeries.coeff n h := by
    refine complex_coeff_eq_of_hasSum_eq (g := fun z ↦ A z / (2 - Complex.exp z))
      log_two_pos (fun z hz ↦ (hsum z hz).congr_fun fun n ↦ by ring) fun z hz ↦ ?_
    have hgeom : HasSum (fun n : ℕ ↦ (z / ρ) ^ n) (1 - z / ρ)⁻¹ :=
      hasSum_geometric_of_norm_lt_one (by
        rw [norm_div, norm_log_two_ℂ]; exact (div_lt_one log_two_pos).mpr hz)
    have hadd := ((hgeom.mul_left α).congr_fun fun n ↦ by rw [div_pow]).add
      (hh_sum z (hz.trans log_two_lt_one))
    rw [← hdecomp z hz] at hadd
    exact hadd.congr_fun fun n ↦ by
      simp only [Nat.add_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]; ring
  have heqv_C := PowerSeries.isEquivalent_of_eq_choose_mul_inv_pow_add_coeff_complex 0
    hα_ne hρ_ne hh_disc (by rw [norm_log_two_ℂ]; exact log_two_lt_one) hcoeff
  have heqv_R : (fun n : ℕ ↦ a n / (n.factorial : ℝ)) ~[Filter.atTop]
      fun n : ℕ ↦ c / (2 * (Real.log 2) ^ (n + 1)) := by
    refine Asymptotics.isEquivalent_of_tendsto_one ?_
    have hlim_C := (Asymptotics.isEquivalent_iff_tendsto_one (Eventually.of_forall fun n ↦ by
      simp only [Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, mul_one]
      exact mul_ne_zero hα_ne (inv_ne_zero (pow_ne_zero n hρ_ne)))).mp heqv_C
    have hre := Complex.continuous_re.continuousAt.tendsto.comp hlim_C
    rw [Complex.one_re] at hre
    refine hre.congr' (Eventually.of_forall fun n ↦ ?_)
    simp only [Function.comp_apply, Pi.div_apply, Nat.factorial_zero, Nat.cast_one, div_one,
      pow_zero, mul_one]
    have hq : ((a n : ℂ) / (n.factorial : ℂ)) / (α * (ρ ^ n)⁻¹) =
        (((a n / (n.factorial : ℝ)) / (c / (2 * (Real.log 2) ^ (n + 1))) : ℝ) : ℂ) := by
      dsimp only [α, ρ]; rw [hAρ]; push_cast; rw [pow_succ]
      field_simp [log_two_pos.ne', Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n),
        Complex.ofReal_ne_zero.mpr hc]
    rw [hq, Complex.ofReal_re]
  refine ((heqv_R.mul
      (Asymptotics.IsEquivalent.refl (u := fun n : ℕ ↦ (n.factorial : ℝ)))).congr_left
    (Eventually.of_forall fun n ↦ by
      simp only [Pi.mul_apply]
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)])).congr_right
    (Eventually.of_forall fun n ↦ by simp only [Pi.mul_apply]; ring)

/-- **Classical Fubini (ordered Bell) asymptotics**:
`(Nat.orderedBell n : ℝ) ~[atTop] (n.factorial : ℝ) / (2 * (Real.log 2) ^ (n + 1))`. -/
theorem orderedBell_isEquivalent :
    (fun n : ℕ ↦ (Nat.orderedBell n : ℝ)) ~[Filter.atTop] fun n : ℕ ↦
      (n.factorial : ℝ) / (2 * (Real.log 2) ^ (n + 1)) := by
  have heqv := isEquivalent_of_hasSum_div_two_sub_exp (a := fun n ↦ (Nat.orderedBell n : ℝ))
    (A := fun _ ↦ (1 : ℂ)) (c := 1) one_ne_zero (differentiable_const _) rfl fun z hz ↦ by
    have h1 : ‖(1 : ℂ)‖ * (Real.exp ‖z‖ - 1) < 1 := by
      rw [norm_one, one_mul]; linarith [Real.exp_strictMono hz, Real.exp_log zero_lt_two]
    have hF := complex_hasSum_fubiniPoly h1
    simp_rw [fubiniPoly_one_right] at hF
    rw [one_mul, show (1 : ℂ) - (Complex.exp z - 1) = 2 - Complex.exp z by ring, ← one_div] at hF
    exact hF.congr_fun fun n ↦ by push_cast; ring
  simpa only [one_mul] using heqv

/-- **Total mixed Bell asymptotic comparison with ordered Bell numbers**:
`(totalMixedBell n : ℝ) ~[atTop] (Real.exp 1 - 1) * (Nat.orderedBell n : ℝ)`. -/
theorem totalMixedBell_isEquivalent_orderedBell :
    (fun n : ℕ ↦ (totalMixedBell n : ℝ)) ~[Filter.atTop] fun n : ℕ ↦
      (Real.exp 1 - 1) * (Nat.orderedBell n : ℝ) := by
  have hc : Real.exp 1 - 1 ≠ 0 := by linarith [Real.one_lt_exp_iff.mpr zero_lt_one]
  let A : ℂ → ℂ := fun z ↦ (Complex.exp (Complex.exp z - 1) - 1) * (Complex.exp z - 1)
  have hA : Differentiable ℂ A :=
    (((Complex.differentiable_exp.comp (Complex.differentiable_exp.sub_const 1)).sub_const 1)).mul
      (Complex.differentiable_exp.sub_const 1)
  have hAρ : A (Real.log 2 : ℂ) = ((Real.exp 1 - 1 : ℝ) : ℂ) := by
    dsimp only [A]
    rw [complex_exp_log_two, show (2 : ℂ) - 1 = 1 by ring, mul_one, Complex.ofReal_sub,
      Complex.ofReal_exp, Complex.ofReal_one]
  have heqv := isEquivalent_of_hasSum_div_two_sub_exp (a := fun n ↦ (totalMixedBell n : ℝ))
    (A := A) (c := Real.exp 1 - 1) hc hA hAρ fun z hz ↦
      (complex_hasSum_totalMixedBell_div_factorial hz).trans_eq
        (congrArg nhds (by dsimp only [A]; ring))
  exact heqv.trans ((((Asymptotics.IsEquivalent.refl (u := fun _ : ℕ ↦ Real.exp 1 - 1)).mul
    orderedBell_isEquivalent.symm).congr_left (Eventually.of_forall fun n ↦ by
      simp only [Pi.mul_apply]; ring)).congr_right (Eventually.of_forall fun _ ↦ rfl))

/-- **Total mixed Bell factorial–log asymptotics**:
`(totalMixedBell n : ℝ) ~[atTop]
  (Real.exp 1 - 1) * (n.factorial : ℝ) / (2 * (Real.log 2) ^ (n + 1))`. -/
theorem totalMixedBell_isEquivalent :
    (fun n : ℕ ↦ (totalMixedBell n : ℝ)) ~[Filter.atTop] fun n : ℕ ↦
      (Real.exp 1 - 1) * (n.factorial : ℝ) / (2 * (Real.log 2) ^ (n + 1)) :=
  totalMixedBell_isEquivalent_orderedBell.trans
    (((Asymptotics.IsEquivalent.refl (u := fun _ : ℕ ↦ Real.exp 1 - 1)).mul
      orderedBell_isEquivalent).congr_right (Eventually.of_forall fun n ↦ by
        simp only [Pi.mul_apply]; ring))

/-- **Mixed Fubini asymptotics**:
`(mixedFubini n m : ℝ) ~[atTop]
  (n.factorial : ℝ) / (2 * (m.factorial : ℝ) * (Real.log 2) ^ (n + 1))`. -/
theorem mixedFubini_isEquivalent (m : ℕ) :
    (fun n : ℕ ↦ (mixedFubini n m : ℝ)) ~[Filter.atTop] fun n : ℕ ↦
      (n.factorial : ℝ) / (2 * (m.factorial : ℝ) * (Real.log 2) ^ (n + 1)) := by
  have hm0 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  let A : ℂ → ℂ := fun z ↦ (Complex.exp z - 1) ^ m / (m.factorial : ℂ)
  have hA : Differentiable ℂ A :=
    ((Complex.differentiable_exp.sub_const 1).pow m).div_const (m.factorial : ℂ)
  have hAρ : A (Real.log 2 : ℂ) = (((m.factorial : ℝ)⁻¹ : ℝ) : ℂ) := by
    dsimp only [A]
    rw [complex_exp_log_two, show (2 : ℂ) - 1 = 1 by ring, one_pow, one_div, Complex.ofReal_inv,
      Complex.ofReal_natCast]
  have heqv := isEquivalent_of_hasSum_div_two_sub_exp (a := fun n ↦ (mixedFubini n m : ℝ))
    (A := A) (c := (m.factorial : ℝ)⁻¹) (inv_ne_zero hm0) hA hAρ fun z hz ↦
      (complex_hasSum_mixedFubini_div_factorial m hz).trans_eq
        (congrArg nhds (by dsimp only [A]; rw [div_div]))
  exact heqv.congr_right (Eventually.of_forall fun n ↦ by dsimp only; field_simp [hm0])

/-- **Mixed Fubini limiting ratio with ordered Bell numbers**:
`Filter.Tendsto (fun n : ℕ ↦ (mixedFubini n m : ℝ) / (Nat.orderedBell n : ℝ))
  Filter.atTop (𝓝 (m.factorial : ℝ)⁻¹)`. -/
theorem tendsto_mixedFubini_div_orderedBell (m : ℕ) :
    Filter.Tendsto (fun n : ℕ ↦ (mixedFubini n m : ℝ) / (Nat.orderedBell n : ℝ))
      Filter.atTop (𝓝 (m.factorial : ℝ)⁻¹) := by
  have hm0 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have heqv : (fun n : ℕ ↦ (mixedFubini n m : ℝ)) ~[Filter.atTop]
      fun n : ℕ ↦ (m.factorial : ℝ)⁻¹ * (Nat.orderedBell n : ℝ) :=
    (mixedFubini_isEquivalent m).trans
      ((((Asymptotics.IsEquivalent.refl (u := fun _ : ℕ ↦ (m.factorial : ℝ)⁻¹)).mul
        orderedBell_isEquivalent.symm).congr_left (Eventually.of_forall fun n ↦ by
          simp only [Pi.mul_apply]; field_simp [hm0])).congr_right
        (Eventually.of_forall fun _ ↦ rfl))
  have ht1 := (Asymptotics.isEquivalent_iff_tendsto_one (Eventually.of_forall fun n ↦ by
    have hob : 0 < (Nat.orderedBell n : ℝ) := Nat.cast_pos.mpr (Nat.orderedBell_pos n)
    positivity)).mp heqv
  have hscaled := ht1.const_mul (m.factorial : ℝ)⁻¹
  rw [mul_one] at hscaled
  exact hscaled.congr' (Eventually.of_forall fun n ↦ by
    simp only [Pi.div_apply]
    field_simp [hm0, (Nat.cast_pos.mpr (Nat.orderedBell_pos n)).ne'])

end Papers.arxiv_2608_30097

end
