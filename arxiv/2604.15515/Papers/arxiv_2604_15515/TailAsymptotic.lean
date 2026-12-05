module

/- Source paper attribution (adapted work):
   Creator: Nikola Veselinov.
   Title: "Extremal densities for forbidden configurations in S-smooth numbers",
   arXiv:2604.15515 (v1, https://arxiv.org/abs/2604.15515v1).
   Copyright © 2026 Nikola Veselinov.
   Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
   Provided without warranties (see Section 5 of CC BY 4.0).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   No endorsement by the original author is implied. -/

public import Papers.arxiv_2604_15515.NonPeriodicRational
public import Papers.arxiv_2604_15515.ReciprocalTail
public import Papers.arxiv_2604_15515.SimplexCounting

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-!
# Sharp Tail Asymptotic and Counterexample to the Literal Error Bound

This module resolves Proposition 4.3 of Nikola Veselinov,
*"Extremal densities for forbidden configurations in $S$-smooth numbers"* (`arXiv:2604.15515v1`,
Section 4):
* For every finite set of distinct primes $S$ with $|S| \ge 2$, the sharp repaired asymptotic
  $$T_S(X) - \frac{(\log X)^{|S|-1}}{(|S|-1)!\,X \prod_{p \in S} \log p}
    = o_S\!\left(\frac{(\log X)^{|S|-1}}{X}\right)$$
  holds as $X \to \infty$ (`reciprocalTail_isLittleO`), proved via uniform Weyl equidistribution
  in the two-prime base case and induction on $|S|$ using `reciprocalTail_recursion`.
* The paper's literal error claim $O_S((\log X)^{|S|-2}/X)$ is false for every pair of distinct
  primes $S = \{p, q\}$ (`not_isBigO_reciprocalTail_pair`), and in particular for $S = \{2, 3\}$
  (`not_isBigO_reciprocalTail_two_three`), proved under standard Lean axioms by Kronecker density,
  Parseval/Bessel's inequality, Cesàro averaging, and Dirichlet's Diophantine approximation.

## Main declarations

- `reciprocalTail_isLittleO`: sharp repaired asymptotic for $T_S(X)$ when $|S| \ge 2$
- `not_isBigO_reciprocalTail_pair`: disproof of the literal $O_S((\log X)^{|S|-2}/X)$ error bound
  for any two distinct primes $S = \{p, q\}$
- `not_isBigO_reciprocalTail_two_three`: specialization of the disproof to $S = \{2, 3\}$
- `two_three_satisfies_tail_hypotheses`: non-vacuity witness showing $S = \{2, 3\}$ satisfies all
  standing hypotheses

## Source correspondence

Corresponds to `main.tex` (`arXiv:2604.15515v1`, Section 4):
- Sharp repaired statement: `reciprocalTail_isLittleO`
- Counterexample to the literal $O_S((\log X)^{|S|-2}/X)$ error bound:
  `not_isBigO_reciprocalTail_pair`, `not_isBigO_reciprocalTail_two_three`,
  `two_three_satisfies_tail_hypotheses`

## Formalization Notes

In `main.tex`, partial summation
with $\Psi_S(t) = \kappa_S (\log t)^{|S|} + O_S((\log t)^{|S|-1})$ produces an error term of
size $O_S((\log X)^{|S|-1}/X)$ rather than $O_S((\log X)^{|S|-2}/X)$. For every pair of distinct
primes $S = \{p, q\}$ (e.g., $S = \{2, 3\}$), the literal $O_S(1/X)$ bound fails; the sharp
repaired conclusion is $o_S((\log X)^{|S|-1}/X)$.
-/

public section

namespace Papers.arxiv_2604_15515

/-! ### Shared Diophantine, Kronecker, and Exponential-Sum Helpers -/

section Helpers

private noncomputable def unitExp (n : ℤ) (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ))

private lemma unitExp_add (n : ℤ) (x y : ℝ) : unitExp n (x + y) = unitExp n x * unitExp n y := by
  simp only [unitExp, Complex.ofReal_add, mul_add, Complex.exp_add]

private lemma unitExp_periodic (n : ℤ) : Function.Periodic (unitExp n) 1 := fun x ↦ by
  rw [unitExp_add]
  have h1 : unitExp n (1 : ℝ) = 1 := by
    simp only [unitExp, Complex.ofReal_one, mul_one]
    rw [show (2 : ℂ) * ↑Real.pi * Complex.I * ↑n = (n : ℂ) * (2 * ↑Real.pi * Complex.I) by ring,
      Complex.exp_int_mul_two_pi_mul_I]
  rw [h1, mul_one]

private lemma unitExp_norm (n : ℤ) (x : ℝ) : ‖unitExp n x‖ = 1 := by
  simp only [unitExp]
  rw [show (2 : ℂ) * ↑Real.pi * Complex.I * ↑n * ↑x =
      (((2 * Real.pi * (n : ℝ) * x : ℝ) : ℂ) * Complex.I) by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma unitExp_nat_mul (n : ℤ) (k : ℕ) (x : ℝ) :
    unitExp n ((k : ℝ) * x) = (unitExp n x) ^ k := by
  simp only [unitExp, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

private lemma continuous_unitExp (n : ℤ) : Continuous (unitExp n) := by
  change Continuous fun x : ℝ ↦ Complex.exp (2 * ↑Real.pi * Complex.I * ↑n * ↑x); fun_prop

private lemma unitExp_ne_one_of_irrational {γ : ℝ} (hγ : Irrational γ) {n : ℤ} (hn : n ≠ 0) :
    unitExp n γ ≠ 1 := by
  intro h1; simp only [unitExp, Complex.exp_eq_one_iff] at h1; obtain ⟨k, hk⟩ := h1
  have hpi : (2 : ℂ) * ↑Real.pi * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hre : (n : ℝ) * γ = (k : ℝ) := by
    simpa using congrArg Complex.re (mul_right_cancel₀ hpi (by linear_combination hk :
      ((n : ℂ) * (γ : ℂ)) * (2 * ↑Real.pi * Complex.I) = (k : ℂ) * (2 * ↑Real.pi * Complex.I)))
  refine hγ ⟨(k : ℚ) / (n : ℚ), ?_⟩
  push_cast; rw [div_eq_iff (Int.cast_ne_zero.mpr hn)]; linarith

private lemma norm_geom_sum_unit_le {z : ℂ} (hz1 : ‖z‖ = 1) (hzne : z ≠ 1) (N : ℕ) :
    ‖∑ k ∈ Finset.range N, z ^ k‖ ≤ 2 / ‖z - 1‖ := by
  rw [geom_sum_eq hzne N, norm_div]
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
  calc ‖z ^ N - 1‖ ≤ ‖z ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by rw [norm_pow, hz1, one_pow, norm_one]; norm_num

private lemma norm_exp_two_pi_I_sub_one_le (x : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)) - 1‖ ≤ 2 * Real.pi * |x| := by
  set t : ℝ := 2 * Real.pi * x
  rw [show (2 : ℂ) * ↑Real.pi * Complex.I * (x : ℂ) = (t : ℂ) * Complex.I by
    dsimp only [t]; push_cast; ring]
  have hsq : ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ ^ 2 = (2 * Real.sin (t / 2)) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    have hcos : Real.cos t = 2 * Real.cos (t / 2) ^ 2 - 1 := by
      simpa [show 2 * (t / 2) = t by ring] using Real.cos_two_mul (t / 2)
    have hsin : Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by
      simpa [show 2 * (t / 2) = t by ring] using Real.sin_two_mul (t / 2)
    have := Real.sin_sq_add_cos_sq (t / 2); rw [hcos, hsin]; nlinarith
  rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq_eq_abs, abs_mul,
    abs_of_pos (two_pos : (0 : ℝ) < 2)]
  calc 2 * |Real.sin (t / 2)| ≤ 2 * |t / 2| :=
        mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by norm_num)
    _ = |t| := by rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]; ring
    _ = 2 * Real.pi * |x| := by
        dsimp only [t]; rw [abs_mul, abs_of_pos (mul_pos two_pos Real.pi_pos)]

private lemma one_div_ceil_add_two_lt {x : ℝ} (hx : 0 < x) :
    1 / (((⌈x⁻¹⌉₊ + 1 : ℕ) : ℝ) + 1) < x := by
  have h2 : x⁻¹ < (((⌈x⁻¹⌉₊ + 1 : ℕ) : ℝ) + 1) := by have := Nat.le_ceil x⁻¹; push_cast; linarith
  rw [div_lt_iff₀ (by positivity)]
  have h3 := mul_lt_mul_of_pos_left h2 hx; rw [mul_inv_cancel₀ hx.ne'] at h3; linarith

private lemma exists_large_dirichlet_approx {γ : ℝ} (hγ : Irrational γ) (D : ℕ) :
    ∃ n : ℕ, D < n ∧ ∃ m : ℤ, |(n : ℝ) * γ - (m : ℝ)| < 1 / (n : ℝ) := by
  have hne : ∀ j : ℕ, 0 < j → 0 < |(j : ℝ) * γ - (round ((j : ℝ) * γ) : ℝ)| := fun j hj ↦ by
    refine abs_pos.mpr (sub_ne_zero.mpr fun heq ↦ hγ ⟨(round ((j : ℝ) * γ) : ℚ) / (j : ℚ), ?_⟩)
    push_cast; rw [div_eq_iff (Nat.cast_ne_zero.mpr hj.ne')]; linarith
  have hδ : ∃ δ > 0, ∀ j ∈ Finset.Icc 1 D, δ ≤ |(j : ℝ) * γ - (round ((j : ℝ) * γ) : ℝ)| := by
    by_cases hD : D = 0
    · subst hD; exact ⟨1, zero_lt_one, by simp⟩
    · have hneS : (Finset.Icc 1 D).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
      exact ⟨(Finset.Icc 1 D).inf' hneS (fun j ↦ |(j : ℝ) * γ - (round ((j : ℝ) * γ) : ℝ)|),
        (Finset.lt_inf'_iff hneS).mpr fun j hj ↦ hne j (Finset.mem_Icc.mp hj).1,
        fun j hj ↦ Finset.inf'_le _ hj⟩
  obtain ⟨δ, hδ_pos, hδ_le⟩ := hδ; set K : ℕ := ⌈δ⁻¹⌉₊ + 1
  obtain ⟨n, hn_pos, hn_le, happrox⟩ := Real.exists_nat_abs_mul_sub_round_le γ (Nat.succ_pos _)
  have hDn : D < n := by
    by_contra hle; have := lt_of_le_of_lt happrox (one_div_ceil_add_two_lt hδ_pos)
    linarith [hδ_le n (Finset.mem_Icc.mpr ⟨hn_pos, not_lt.mp hle⟩)]
  exact ⟨n, hDn, round ((n : ℝ) * γ), lt_of_le_of_lt happrox (one_div_lt_one_div_of_lt
    (Nat.cast_pos.mpr hn_pos) (by have : (n : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hn_le; linarith))⟩

private lemma exists_finset_dirichlet_approx {γ : ℝ} (hγ : Irrational γ) (L : ℕ) :
    ∃ J : Finset ℕ, J.card = L ∧
      ∀ n ∈ J, 0 < n ∧ ∃ m : ℤ, |(n : ℝ) * γ - (m : ℝ)| < 1 / (n : ℝ) := by
  induction L with
  | zero => exact ⟨∅, rfl, by simp⟩
  | succ L ih =>
    obtain ⟨J, hcard, hJ⟩ := ih
    obtain ⟨n, hDn, m, hm⟩ := exists_large_dirichlet_approx hγ (J.sup id)
    have hn_not : n ∉ J := fun hnJ ↦ by
      have : n ≤ J.sup id := Finset.le_sup (f := id) hnJ; omega
    refine ⟨insert n J, by rw [Finset.card_insert_of_notMem hn_not, hcard], fun k hk ↦ ?_⟩
    rcases Finset.mem_insert.mp hk with rfl | hkJ
    · exact ⟨Nat.zero_lt_of_lt hDn, m, hm⟩
    · exact hJ k hkJ

private lemma dense_fract_nat_mul_of_irrational {γ : ℝ} (hγ : Irrational γ)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ m : ℕ, |Int.fract ((m : ℝ) * γ) - x| < δ := by
  set ε : ℝ := min δ (min x (1 - x))
  have hε_pos : 0 < ε := lt_min hδ (lt_min hx.1 (sub_pos.mpr hx.2))
  set K : ℕ := ⌈ε⁻¹⌉₊ + 1
  obtain ⟨k, hk_pos, _, happrox⟩ := Real.exists_nat_abs_mul_sub_round_le γ (Nat.succ_pos _)
  set r : ℤ := round ((k : ℝ) * γ); set d : ℝ := (k : ℝ) * γ - (r : ℝ)
  have hd_lt : |d| < ε := lt_of_le_of_lt happrox (one_div_ceil_add_two_lt hε_pos)
  have hd_ne : d ≠ 0 := fun hd0 ↦ hγ ⟨(r : ℚ) / (k : ℚ), by
    push_cast; rw [div_eq_iff (Nat.cast_ne_zero.mpr hk_pos.ne')]; linarith⟩
  rcases lt_or_gt_of_ne hd_ne with hd_neg | hd_pos
  · set e : ℝ := -d; have he_pos : 0 < e := neg_pos.mpr hd_neg
    have he_lt : e < ε := by rwa [abs_of_neg hd_neg] at hd_lt
    have he_1mx : e < 1 - x := lt_of_lt_of_le he_lt ((min_le_right _ _).trans (min_le_right _ _))
    have he_δ : e < δ := lt_of_lt_of_le he_lt (min_le_left _ _)
    set j : ℕ := ⌊(1 - x) / e⌋₊
    have hj1 : 1 ≤ j := Nat.le_floor (by push_cast; exact ((one_lt_div he_pos).mpr he_1mx).le)
    have hle : (j : ℝ) * e ≤ 1 - x :=
      (le_div_iff₀ he_pos).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr hx.2.le) he_pos.le))
    have hgt : 1 - x < ((j : ℝ) + 1) * e := (div_lt_iff₀ he_pos).mp (Nat.lt_floor_add_one _)
    have hpos : 0 < (j : ℝ) * e := mul_pos (by exact_mod_cast hj1) he_pos
    refine ⟨j * k, ?_⟩
    have hfr : Int.fract (((j * k : ℕ) : ℝ) * γ) = 1 - (j : ℝ) * e := by
      rw [show ((j * k : ℕ) : ℝ) * γ = (1 - (j : ℝ) * e) + (((j : ℤ) * r - 1 : ℤ) : ℝ) by
            push_cast; dsimp only [e, d]; ring, Int.fract_add_intCast, Int.fract_eq_self]
      exact ⟨by linarith [hx.1], by linarith⟩
    rw [hfr, abs_of_nonneg (by linarith)]; linarith
  · have hd_δ : d < δ := lt_of_lt_of_le (by rwa [abs_of_pos hd_pos] at hd_lt) (min_le_left _ _)
    set j : ℕ := ⌊x / d⌋₊
    have hle : (j : ℝ) * d ≤ x :=
      (le_div_iff₀ hd_pos).mp (Nat.floor_le (div_nonneg hx.1.le hd_pos.le))
    have hgt : x < ((j : ℝ) + 1) * d := (div_lt_iff₀ hd_pos).mp (Nat.lt_floor_add_one _)
    refine ⟨j * k, ?_⟩
    have hfr : Int.fract (((j * k : ℕ) : ℝ) * γ) = (j : ℝ) * d := by
      rw [show ((j * k : ℕ) : ℝ) * γ = (j : ℝ) * d + (((j : ℤ) * r : ℤ) : ℝ) by
            push_cast; dsimp only [d]; ring, Int.fract_add_intCast, Int.fract_eq_self]
      exact ⟨mul_nonneg (Nat.cast_nonneg j) hd_pos.le, by linarith [hx.2]⟩
    rw [hfr, abs_of_nonpos (by linarith)]; linarith

private lemma intervalIntegral_unitExp_eq_zero {n : ℤ} (hn : n ≠ 0) :
    (∫ x in (0 : ℝ)..1, unitExp n x) = 0 := by
  have hc : (2 : ℂ) * ↑Real.pi * Complex.I * (n : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero) (Int.cast_ne_zero.mpr hn)
  change (∫ x in (0 : ℝ)..1,
    Complex.exp ((2 * ↑Real.pi * Complex.I * (n : ℂ)) * (x : ℂ))) = 0
  rw [integral_exp_mul_complex hc,
    show (2 : ℂ) * ↑Real.pi * Complex.I * (n : ℂ) * ((1 : ℝ) : ℂ) =
      (n : ℂ) * (2 * ↑Real.pi * Complex.I) by simp; ring,
    Complex.exp_int_mul_two_pi_mul_I]; simp

private lemma intervalIntegral_range_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (N : ℕ) {f : ℕ → ℝ → E}
    (hf : ∀ k < N, IntervalIntegrable (f k) MeasureTheory.volume 0 1) :
    (∫ x in (0 : ℝ)..1, ∑ k ∈ Finset.range N, f k x) =
      ∑ k ∈ Finset.range N, ∫ x in (0 : ℝ)..1, f k x := by
  have hint : ∀ M ≤ N, IntervalIntegrable (fun x ↦ ∑ k ∈ Finset.range M, f k x)
      MeasureTheory.volume 0 1 := fun M ↦ by
    induction M with
    | zero => intro _; simp
    | succ M ih =>
      intro _; simp_rw [Finset.sum_range_succ]; exact (ih (by omega)).add (hf M (by omega))
  induction N with
  | zero => simp
  | succ N ih =>
    simp_rw [Finset.sum_range_succ]
    rw [intervalIntegral.integral_add (hint N (Nat.le_succ N)) (hf N (Nat.lt_succ_self N)),
      ih (fun k hk ↦ hf k (Nat.lt_succ_of_lt hk)) (fun M hM ↦ hint M (Nat.le_succ_of_le hM))]

private lemma continuousAt_range_sum (N : ℕ) {f : ℕ → ℝ → ℝ} {x : ℝ}
    (hf : ∀ k < N, ContinuousAt (f k) x) :
    ContinuousAt (fun y ↦ ∑ k ∈ Finset.range N, f k y) x := by
  induction N with
  | zero => simpa using continuousAt_const
  | succ N ih =>
    simp_rw [Finset.sum_range_succ]
    exact (ih fun k hk ↦ hf k (Nat.lt_succ_of_lt hk)).add (hf N (Nat.lt_succ_self N))

private lemma prime_pow_le_of_le_floor_logb' {p a : ℕ} (hp : p.Prime) {X : ℝ} (hX : 1 ≤ X)
    (ha : a ≤ ⌊Real.logb (p : ℝ) X⌋₊) : (p : ℝ) ^ a ≤ X := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  calc (p : ℝ) ^ a = (p : ℝ) ^ (a : ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ (p : ℝ) ^ Real.logb (p : ℝ) X := Real.rpow_le_rpow_of_exponent_le hp1.le
        ((Nat.cast_le.mpr ha).trans (Nat.floor_le (Real.logb_nonneg hp1 hX)))
    _ = X := Real.rpow_logb (zero_lt_one.trans hp1) hp1.ne' (zero_lt_one.trans_le hX)

private lemma mul_zpow_neg_floor_logb_le' {p : ℕ} (hp : p.Prime) {X : ℝ} (hX : 1 ≤ X) :
    X * (p : ℝ) ^ (-(⌊Real.logb (p : ℝ) X⌋₊ : ℤ)) ≤ (p : ℝ) := by
  set A := ⌊Real.logb (p : ℝ) X⌋₊
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp_pos : (0 : ℝ) < (p : ℝ) := zero_lt_one.trans hp1
  have hX_lt : X < (p : ℝ) ^ (A + 1) := by
    calc X = (p : ℝ) ^ Real.logb (p : ℝ) X :=
          (Real.rpow_logb hp_pos hp1.ne' (zero_lt_one.trans_le hX)).symm
      _ < (p : ℝ) ^ ((A + 1 : ℕ) : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hp1
          (by push_cast; exact Nat.lt_floor_add_one _)
      _ = (p : ℝ) ^ (A + 1) := Real.rpow_natCast _ _
  rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, div_le_iff₀ (pow_pos hp_pos A), ← pow_succ']
  exact hX_lt.le

private lemma mul_reciprocalTail_pair_eq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {X : ℝ} (hX : 1 ≤ X) :
    X * reciprocalTail ({p, q} : Finset ℕ) X =
      (∑ a ∈ Finset.range (⌊Real.logb (p : ℝ) X⌋₊ + 1),
        (q : ℝ) ^ Int.fract (Real.logb (q : ℝ) X - (a : ℝ) * Real.logb (q : ℝ) (p : ℝ)) /
          ((q : ℝ) - 1)) +
      X * (((p : ℝ) ^ (-(⌊Real.logb (p : ℝ) X⌋₊ : ℤ)) / ((p : ℝ) - 1)) *
        smoothReciprocalProd {q}) := by
  have hS : ∀ r ∈ ({p, q} : Finset ℕ), r.Prime := fun r hr ↦ by
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact hp
    · rw [Finset.mem_singleton.mp hr]; exact hq
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq.one_lt
  have hp_pos : (0 : ℝ) < (p : ℝ) := zero_lt_one.trans hp1
  have hq_pos : (0 : ℝ) < (q : ℝ) := zero_lt_one.trans hq1
  have hX_pos : 0 < X := zero_lt_one.trans_le hX
  have hrec := reciprocalTail_recursion hS (Finset.mem_insert_self p {q}) hX
  dsimp only at hrec; rw [Finset.erase_insert (Finset.notMem_singleton.mpr hpq)] at hrec
  rw [hrec, mul_add, Finset.mul_sum]; congr 1
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have ha_le : a ≤ ⌊Real.logb (p : ℝ) X⌋₊ := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  have hpa_pos : (0 : ℝ) < (p : ℝ) ^ a := pow_pos hp_pos a
  have hY1 : 1 ≤ X / (p : ℝ) ^ a :=
    (one_le_div hpa_pos).mpr (prime_pow_le_of_le_floor_logb' hp hX ha_le)
  rw [← mul_assoc, ← div_eq_mul_inv, reciprocalTail_singleton hq hY1, ← mul_div_assoc]; congr 1
  set Y : ℝ := X / (p : ℝ) ^ a
  have hlogY : Real.logb (q : ℝ) Y = Real.logb (q : ℝ) X - (a : ℝ) * Real.logb (q : ℝ) (p : ℝ) := by
    dsimp only [Y]; rw [Real.logb_div hX_pos.ne' hpa_pos.ne', Real.logb_pow]
  have hfl := Int.natCast_floor_eq_floor (Real.logb_nonneg hq1 hY1)
  calc Y * (q : ℝ) ^ (-(⌊Real.logb (q : ℝ) Y⌋₊ : ℤ))
      = (q : ℝ) ^ Real.logb (q : ℝ) Y * (q : ℝ) ^ (-(⌊Real.logb (q : ℝ) Y⌋₊ : ℤ)) := by
        rw [Real.rpow_logb hq_pos hq1.ne' (zero_lt_one.trans_le hY1)]
    _ = (q : ℝ) ^ Int.fract (Real.logb (q : ℝ) X - (a : ℝ) * Real.logb (q : ℝ) (p : ℝ)) := by
        rw [← Real.rpow_intCast, ← Real.rpow_add hq_pos, Int.cast_neg, hfl, ← sub_eq_add_neg,
          ← Int.fract, hlogY]

end Helpers

/-! ### Disproof of the Literal Proposition 4.3 Error Bound -/

section Counterexample

private lemma intervalIntegrable_of_bounded_measurable {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {h : ℝ → E} (hm : Measurable h) {C : ℝ} (hb : ∀ x, ‖h x‖ ≤ C) :
    IntervalIntegrable h MeasureTheory.volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  exact (MeasureTheory.integrableOn_const (hs := by simp) (C := C)).mono'
    hm.aestronglyMeasurable (Filter.Eventually.of_forall hb)

private lemma sum_sq_norm_fourierCoeff_le {G : ℝ → ℝ} (hGm : Measurable G)
    {C : ℝ} (hGb : ∀ x, |G x| ≤ C) (J : Finset ℕ) :
    (∑ n ∈ J, ‖∫ x in (0 : ℝ)..1, (G x : ℂ) * unitExp (-(n : ℤ)) x‖ ^ 2) ≤
      ∫ x in (0 : ℝ)..1, (G x) ^ 2 := by
  have hL2 : MeasureTheory.MemLp (fun x : ℝ ↦ (G x : ℂ)) 2
      (MeasureTheory.volume.restrict (Set.Ioc 0 1)) :=
    MeasureTheory.MemLp.of_bound
      (Complex.continuous_ofReal.measurable.comp hGm).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hGb x)
  have hle := sum_le_hasSum (J.image (fun n : ℕ ↦ (n : ℤ))) (fun _ _ ↦ sq_nonneg _)
    (hasSum_sq_fourierCoeffOn (zero_lt_one : (0 : ℝ) < 1) hL2)
  rw [Finset.sum_image (fun _ _ _ _ h ↦ Nat.cast_injective h)] at hle
  have hcoeff : ∀ n : ℕ, fourierCoeffOn (zero_lt_one : (0 : ℝ) < 1) (fun x : ℝ ↦ (G x : ℂ)) n =
      ∫ x in (0 : ℝ)..1, (G x : ℂ) * unitExp (-(n : ℤ)) x := fun n ↦ by
    rw [fourierCoeffOn_eq_integral]; simp only [sub_zero, div_one, one_smul, smul_eq_mul]
    congr 1; ext x; rw [fourier_coe_apply, sub_zero, Complex.ofReal_one, div_one, mul_comm]; rfl
  simp_rw [hcoeff] at hle
  simpa only [sub_zero, inv_one, one_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs] using hle

private lemma continuousAt_fract_of_pos {y : ℝ} (hy : 0 < Int.fract y) :
    ContinuousAt Int.fract y := by
  have hlo : (⌊y⌋ : ℝ) < y := by linarith [Int.fract_add_floor y]
  have heq : Int.fract =ᶠ[nhds y] fun t : ℝ ↦ t - (⌊y⌋ : ℝ) := by
    filter_upwards [Ioo_mem_nhds hlo (Int.lt_floor_add_one y)] with t ht
    rw [Int.fract, Int.floor_eq_iff.mpr ⟨ht.1.le, ht.2⟩]
  exact (continuousAt_id.sub continuousAt_const).congr heq.symm

private lemma intervalIntegral_fract_kernel {q : ℕ} (hq : q.Prime) {n : ℕ} (hn : 0 < n) :
    (∫ y in (0 : ℝ)..1,
      (((q : ℝ) ^ Int.fract y / ((q : ℝ) - 1) - 1 / Real.log (q : ℝ) : ℝ) : ℂ) *
        unitExp (-(n : ℤ)) y) =
      1 / ((Real.log (q : ℝ) : ℂ) - 2 * Real.pi * Complex.I * (n : ℂ)) := by
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq.one_lt
  have hq_pos : (0 : ℝ) < (q : ℝ) := zero_lt_one.trans hq1
  have hq_sub_ne : ((q : ℂ) - 1) ≠ 0 := by
    have h : ((q : ℝ) - 1) ≠ 0 := (sub_pos.mpr hq1).ne'; exact_mod_cast h
  have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos hq1
  set α : ℂ := (Real.log (q : ℝ) : ℂ) - 2 * Real.pi * Complex.I * (n : ℂ)
  have hα_ne : α ≠ 0 := fun h0 ↦ by
    have hre : α.re = Real.log (q : ℝ) := by
      dsimp only [α]; simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.mul_im,
        Complex.re_ofNat, Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.natCast_re,
        Complex.natCast_im, Complex.im_ofNat]; ring
    rw [h0, Complex.zero_re] at hre; linarith
  have hcongr : (∫ y in (0 : ℝ)..1,
      (((q : ℝ) ^ Int.fract y / ((q : ℝ) - 1) - 1 / Real.log (q : ℝ) : ℝ) : ℂ) *
        unitExp (-(n : ℤ)) y) =
      ∫ y in (0 : ℝ)..1, (((q : ℂ) - 1)⁻¹ * Complex.exp (α * (y : ℂ)) -
        ((Real.log (q : ℝ) : ℂ))⁻¹ * unitExp (-(n : ℤ)) y) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    refine MeasureTheory.integral_congr_ae ?_
    have h1_ae : ∀ᵐ y ∂MeasureTheory.volume, y ≠ (1 : ℝ) := by rw [MeasureTheory.ae_iff]; simp
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc,
      MeasureTheory.ae_restrict_of_ae h1_ae] with y hy hy1
    rw [Int.fract_eq_self.mpr ⟨hy.1.le, lt_of_le_of_ne hy.2 hy1⟩]
    have hpow : (((q : ℝ) ^ y : ℝ) : ℂ) = Complex.exp ((Real.log (q : ℝ) : ℂ) * (y : ℂ)) := by
      rw [Real.rpow_def_of_pos hq_pos, Complex.ofReal_exp, Complex.ofReal_mul]
    simp only [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_one, hpow, unitExp]
    have hexp : Complex.exp ((Real.log (q : ℝ) : ℂ) * (y : ℂ)) *
        Complex.exp (2 * ↑Real.pi * Complex.I * ↑(-(n : ℤ)) * (y : ℂ)) =
        Complex.exp (α * (y : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; dsimp only [α]; push_cast; ring
    rw [sub_mul, div_eq_inv_mul, mul_assoc, hexp, one_div]; push_cast; rfl
  rw [hcongr, intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (((continuous_unitExp _).intervalIntegrable 0 1).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral_unitExp_eq_zero (by omega), mul_zero, sub_zero, integral_exp_mul_complex hα_ne]
  have hexp1 : Complex.exp (α * ((1 : ℝ) : ℂ)) = (q : ℂ) := by
    dsimp only [α]
    rw [Complex.ofReal_one, mul_one, sub_eq_add_neg, Complex.exp_add, ← Complex.ofReal_exp,
      Real.exp_log hq_pos, Complex.ofReal_natCast, show -(2 * ↑Real.pi * Complex.I * (n : ℂ)) =
        ((-(n : ℤ) : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hexp1, Complex.ofReal_zero, mul_zero, Complex.exp_zero]; field_simp [hq_sub_ne, hα_ne]

private lemma prime_pow_mul_reciprocalTail_pair {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (A : ℕ) :
    (p : ℝ) ^ A * reciprocalTail ({p, q} : Finset ℕ) ((p : ℝ) ^ A) =
      (∑ k ∈ Finset.range (A + 1),
        (q : ℝ) ^ Int.fract ((k : ℝ) * Real.logb (q : ℝ) (p : ℝ)) / ((q : ℝ) - 1)) +
      (1 / ((p : ℝ) - 1)) * smoothReciprocalProd {q} := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hfl : ⌊Real.logb (p : ℝ) ((p : ℝ) ^ A)⌋₊ = A := by
    rw [Real.logb_pow, Real.logb_self_eq_one hp1, mul_one, Nat.floor_natCast]
  rw [mul_reciprocalTail_pair_eq hp hq hpq (one_le_pow₀ hp1.le (n := A)), hfl]; congr 1
  · have hcongr : ∀ a ∈ Finset.range (A + 1),
        (q : ℝ) ^ Int.fract (Real.logb (q : ℝ) ((p : ℝ) ^ A) -
            (a : ℝ) * Real.logb (q : ℝ) (p : ℝ)) / ((q : ℝ) - 1) =
          (q : ℝ) ^ Int.fract (((A - a : ℕ) : ℝ) * Real.logb (q : ℝ) (p : ℝ)) /
            ((q : ℝ) - 1) := fun a ha ↦ by
      rw [Real.logb_pow, Nat.cast_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)), sub_mul]
    rw [Finset.sum_congr rfl hcongr]
    simpa [Nat.add_sub_cancel] using Finset.sum_range_reflect (fun k : ℕ ↦
      (q : ℝ) ^ Int.fract ((k : ℝ) * Real.logb (q : ℝ) (p : ℝ)) / ((q : ℝ) - 1)) (A + 1)
  · rw [← mul_assoc, ← mul_div_assoc, zpow_neg, zpow_natCast,
      mul_inv_cancel₀ (pow_ne_zero A (zero_lt_one.trans hp1).ne')]

/-- Disproof of the literal $O_S((\log X)^{|S|-2}/X)$ error bound for the reciprocal tail
$T_S(X)$ when $S = \{p, q\}$ consists of two distinct primes. -/
theorem not_isBigO_reciprocalTail_pair {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    ¬ ((fun X : ℝ ↦
          reciprocalTail ({p, q} : Finset ℕ) X -
            (Real.log X) ^ (({p, q} : Finset ℕ).card - 1) /
              (((({p, q} : Finset ℕ).card - 1).factorial : ℝ) * X *
                ∏ r ∈ ({p, q} : Finset ℕ), Real.log (r : ℝ)))
        =O[Filter.atTop]
        fun X : ℝ ↦ (Real.log X) ^ (({p, q} : Finset ℕ).card - 2) / X) := by
  intro hO
  have hcard : ({p, q} : Finset ℕ).card = 2 := Finset.card_pair hpq
  have hprod : (∏ r ∈ ({p, q} : Finset ℕ), Real.log (r : ℝ)) =
      Real.log (p : ℝ) * Real.log (q : ℝ) := Finset.prod_pair hpq
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq.one_lt
  have hp_pos : (0 : ℝ) < (p : ℝ) := zero_lt_one.trans hp1
  have hq_pos : (0 : ℝ) < (q : ℝ) := zero_lt_one.trans hq1
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos hp1
  have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos hq1
  set γ : ℝ := Real.logb (q : ℝ) (p : ℝ)
  have hγ : Irrational γ := irrational_logb_prime hq hp hpq.symm
  let f : ℝ → ℝ := fun x ↦ (q : ℝ) ^ Int.fract x / ((q : ℝ) - 1) - 1 / Real.log (q : ℝ)
  have hf_per : Function.Periodic f 1 := fun x ↦ by simp [f, Int.fract_add_one]
  have hf_fract : ∀ x t : ℝ, f (Int.fract x + t) = f (x + t) := fun x t ↦ by
    rw [show x + t = (Int.fract x + t) + (⌊x⌋ : ℝ) by linarith [Int.fract_add_floor x]]
    simp [f, Int.fract_add_intCast]
  set Bf : ℝ := (q : ℝ) / ((q : ℝ) - 1) + 1 / Real.log (q : ℝ)
  have hq_fr_le : ∀ x : ℝ, (q : ℝ) ^ Int.fract x / ((q : ℝ) - 1) ≤ (q : ℝ) / ((q : ℝ) - 1) :=
    fun x ↦ div_le_div_of_nonneg_right
      ((Real.rpow_le_rpow_of_exponent_le hq1.le (Int.fract_lt_one x).le).trans_eq (Real.rpow_one _))
      (sub_pos.mpr hq1).le
  have hf_bdd : ∀ x : ℝ, |f x| ≤ Bf := fun x ↦ by
    have h1 : |(q : ℝ) ^ Int.fract x / ((q : ℝ) - 1)| ≤ (q : ℝ) / ((q : ℝ) - 1) := by
      rw [abs_of_nonneg (div_nonneg (Real.rpow_nonneg hq_pos.le _) (sub_pos.mpr hq1).le)]
      exact hq_fr_le x
    have h2 : |1 / Real.log (q : ℝ)| = 1 / Real.log (q : ℝ) :=
      abs_of_nonneg (div_nonneg zero_le_one hlogq_pos.le)
    exact (abs_sub _ _).trans (by dsimp only [Bf]; linarith)
  have hf_meas : Measurable f :=
    ((measurable_const.pow measurable_fract).div_const _).sub measurable_const
  obtain ⟨C, hC_ev⟩ := Asymptotics.isBigO_iff.mp hO
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp hC_ev
  obtain ⟨A₀, hA₀⟩ : ∃ A₀ : ℕ, ∀ A ≥ A₀, X₀ ≤ (p : ℝ) ^ A :=
    Filter.eventually_atTop.mp ((tendsto_pow_atTop_atTop_of_one_lt hp1).eventually_ge_atTop X₀)
  let S : ℕ → ℝ := fun N ↦ ∑ k ∈ Finset.range N, f ((k : ℝ) * γ)
  set R : ℝ := (1 / ((p : ℝ) - 1)) * smoothReciprocalProd {q}
  have hS_large : ∀ A ≥ A₀, |S A| ≤ C + R + (q : ℝ) / ((q : ℝ) - 1) := fun A hA ↦ by
    have hspec := hX₀ ((p : ℝ) ^ A) (hA₀ A hA); rw [hcard, hprod] at hspec
    simp only [Nat.reduceSub, Nat.factorial_one, Nat.cast_one, one_mul, pow_one, pow_zero,
      Real.norm_eq_abs] at hspec
    have hpA_pos : (0 : ℝ) < (p : ℝ) ^ A := pow_pos hp_pos A
    set E : ℝ := (p : ℝ) ^ A * reciprocalTail ({p, q} : Finset ℕ) ((p : ℝ) ^ A) -
        (A : ℝ) / Real.log (q : ℝ)
    have hE_le : |E| ≤ C := by
      have hE_eq : E = (p : ℝ) ^ A * (reciprocalTail ({p, q} : Finset ℕ) ((p : ℝ) ^ A) -
          Real.log ((p : ℝ) ^ A) / ((p : ℝ) ^ A * (Real.log (p : ℝ) * Real.log (q : ℝ)))) := by
        dsimp only [E]; rw [mul_sub, Real.log_pow]; congr 1
        field_simp [hpA_pos.ne', hlogp_pos.ne', hlogq_pos.ne']
      rw [hE_eq, abs_mul, abs_of_pos hpA_pos]
      exact (mul_le_mul_of_nonneg_left hspec hpA_pos.le).trans_eq <| by
        rw [abs_of_pos (one_div_pos.mpr hpA_pos)]; field_simp [hpA_pos.ne']
    have hid := prime_pow_mul_reciprocalTail_pair hp hq hpq A
    have hSA_eq : S A = E - R - (q : ℝ) ^ Int.fract ((A : ℝ) * γ) / ((q : ℝ) - 1) := by
      have hsplit := Finset.sum_range_succ
        (fun k : ℕ ↦ (q : ℝ) ^ Int.fract ((k : ℝ) * γ) / ((q : ℝ) - 1)) A
      have hS_exp : S A = (∑ k ∈ Finset.range A, (q : ℝ) ^ Int.fract ((k : ℝ) * γ) /
          ((q : ℝ) - 1)) - (A : ℝ) / Real.log (q : ℝ) := by
        dsimp only [S, f]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one_div]
      dsimp only [E, R]; linarith
    have hR_nn : 0 ≤ R := mul_nonneg (div_nonneg zero_le_one (sub_pos.mpr hp1).le)
      (smoothReciprocalProd_pos fun r hr ↦ by rw [Finset.mem_singleton.mp hr]; exact hq).le
    have hlast_nn : 0 ≤ (q : ℝ) ^ Int.fract ((A : ℝ) * γ) / ((q : ℝ) - 1) :=
      div_nonneg (Real.rpow_nonneg hq_pos.le _) (sub_pos.mpr hq1).le
    rw [hSA_eq]
    have h1 := abs_sub (E - R) ((q : ℝ) ^ Int.fract ((A : ℝ) * γ) / ((q : ℝ) - 1))
    have h2 := abs_sub E R
    rw [abs_of_nonneg hR_nn] at h2; rw [abs_of_nonneg hlast_nn] at h1
    linarith [hq_fr_le ((A : ℝ) * γ)]
  let M : ℝ := max (∑ k ∈ Finset.range A₀, |S k|) (C + R + (q : ℝ) / ((q : ℝ) - 1))
  have hM_nn : 0 ≤ M := (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).trans (le_max_left _ _)
  have hS_bdd : ∀ N : ℕ, |S N| ≤ M := fun N ↦ by
    by_cases hN : A₀ ≤ N
    · exact (hS_large N hN).trans (le_max_right _ _)
    · exact (Finset.single_le_sum (f := fun k ↦ |S k|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_range.mpr (not_le.mp hN))).trans (le_max_left _ _)
  let g : ℕ → ℝ → ℝ := fun N x ↦ ∑ k ∈ Finset.range N, f (x + (k : ℝ) * γ)
  have hg_meas : ∀ N, Measurable (g N) := fun N ↦
    Finset.measurable_sum _ fun _ _ ↦ hf_meas.comp (measurable_id.add measurable_const)
  have hg_bdd : ∀ N x, |g N x| ≤ (N : ℝ) * Bf := fun N x ↦
    (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun _ _ ↦ hf_bdd _).trans <| by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hg_orbit : ∀ N m : ℕ, |g N (Int.fract ((m : ℝ) * γ))| ≤ 2 * M := fun N m ↦ by
    have heq : g N (Int.fract ((m : ℝ) * γ)) = S (m + N) - S m := by
      dsimp only [g, S]
      have hsh : (∑ k ∈ Finset.range N, f (Int.fract ((m : ℝ) * γ) + (k : ℝ) * γ)) =
          ∑ k ∈ Finset.range N, f (((m + k : ℕ) : ℝ) * γ) :=
        Finset.sum_congr rfl fun k _ ↦ by rw [hf_fract]; push_cast; ring_nf
      rw [hsh, Finset.sum_range_add, add_sub_cancel_left]
    rw [heq]; linarith [abs_sub (S (m + N)) (S m), hS_bdd (m + N), hS_bdd m]
  have hg_L2 : ∀ N : ℕ, (∫ x in (0 : ℝ)..1, (g N x) ^ 2) ≤ 4 * M ^ 2 := fun N ↦ by
    let bad : Set ℝ := ((Finset.range N).image (fun k : ℕ ↦ Int.fract (-(k : ℝ) * γ)) : Set ℝ)
    have hpt : ∀ x ∈ Set.Ioo (0 : ℝ) 1, x ∉ bad → |g N x| ≤ 2 * M := fun x hx hnot ↦ by
      have hcont : ContinuousAt (g N) x :=
        continuousAt_range_sum N (f := fun k y ↦ f (y + (k : ℝ) * γ)) fun k hk ↦ by
          have hpos : 0 < Int.fract (x + (k : ℝ) * γ) :=
            lt_of_le_of_ne (Int.fract_nonneg _) fun h0 ↦ by
              have hz : x + (k : ℝ) * γ = (⌊x + (k : ℝ) * γ⌋ : ℝ) := by
                linarith [Int.fract_add_floor (x + (k : ℝ) * γ)]
              have hx_eq : x = Int.fract (-(k : ℝ) * γ) := by
                calc x = Int.fract x := (Int.fract_eq_self.mpr ⟨hx.1.le, hx.2⟩).symm
                  _ = Int.fract (-(k : ℝ) * γ + (⌊x + (k : ℝ) * γ⌋ : ℝ)) := by congr 1; linarith
                  _ = Int.fract (-(k : ℝ) * γ) := Int.fract_add_intCast _ _
              exact hnot (Finset.mem_coe.mpr
                (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, hx_eq.symm⟩))
          exact ContinuousAt.comp (f := fun y : ℝ ↦ y + (k : ℝ) * γ)
            (((ContinuousAt.rpow continuousAt_const (continuousAt_fract_of_pos hpos)
              (Or.inl hq_pos.ne')).div_const _).sub continuousAt_const)
            (continuousAt_id.add continuousAt_const)
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont ε hε
      obtain ⟨m, hm⟩ := dense_fract_nat_mul_of_irrational hγ hx hδ_pos
      have hclose : |g N (Int.fract ((m : ℝ) * γ)) - g N x| < ε := by
        simpa [Real.dist_eq] using hδ (by simpa [Real.dist_eq] using hm)
      have h2 := abs_sub (g N (Int.fract ((m : ℝ) * γ)))
        (g N (Int.fract ((m : ℝ) * γ)) - g N x)
      rw [sub_sub_cancel] at h2; linarith [hg_orbit N m]
    have hsq_ae : ∀ᵐ x ∂MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1),
        (g N x) ^ 2 ≤ 4 * M ^ 2 := by
      have hae : ∀ᵐ x ∂MeasureTheory.volume, x ∉ (bad ∪ {1} : Set ℝ) := by
        rw [MeasureTheory.ae_iff, show {a : ℝ | ¬ a ∉ (bad ∪ {1} : Set ℝ)} = bad ∪ {1} from
          Set.ext fun _ ↦ not_not]
        exact ((Finset.finite_toSet _).union (Set.finite_singleton 1)).measure_zero _
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc,
        MeasureTheory.ae_restrict_of_ae hae] with x hx hnot
      have habs := hpt x ⟨hx.1, lt_of_le_of_ne hx.2 fun h ↦ hnot (Or.inr h)⟩
        fun h ↦ hnot (Or.inl h)
      have hsq : (g N x) ^ 2 ≤ (2 * M) ^ 2 :=
        sq_le_sq.mpr (by rwa [abs_of_nonneg (by linarith : 0 ≤ 2 * M)])
      linarith
    have hint_g2 : MeasureTheory.IntegrableOn (fun x ↦ (g N x) ^ 2) (Set.Ioc 0 1)
        MeasureTheory.volume := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      refine intervalIntegrable_of_bounded_measurable ((hg_meas N).pow_const 2)
        (C := ((N : ℝ) * Bf) ^ 2) fun x ↦ ?_
      have hnn : 0 ≤ (N : ℝ) * Bf := (abs_nonneg (g N 0)).trans (hg_bdd N 0)
      rw [Real.norm_eq_abs, abs_sq]
      exact sq_le_sq.mpr (by simpa [abs_of_nonneg hnn] using hg_bdd N x)
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact (MeasureTheory.integral_mono_ae hint_g2
      (MeasureTheory.integrableOn_const (hs := by simp)) hsq_ae).trans_eq (by simp)
  have hc_eval : ∀ (N n : ℕ), 0 < n →
      (∫ x in (0 : ℝ)..1, (g N x : ℂ) * unitExp (-(n : ℤ)) x) =
        (((unitExp (n : ℤ) γ) ^ N - 1) / (unitExp (n : ℤ) γ - 1)) /
          ((Real.log (q : ℝ) : ℂ) - 2 * Real.pi * Complex.I * (n : ℂ)) := fun N n hn ↦ by
    have hshift : ∀ k : ℕ, (∫ x in (0 : ℝ)..1, (f (x + (k : ℝ) * γ) : ℂ) * unitExp (-(n : ℤ)) x) =
        (unitExp (n : ℤ) γ) ^ k /
          ((Real.log (q : ℝ) : ℂ) - 2 * Real.pi * Complex.I * (n : ℂ)) := fun k ↦ by
      have hfac : ∀ x : ℝ, (f (x + (k : ℝ) * γ) : ℂ) * unitExp (-(n : ℤ)) x =
          (unitExp (n : ℤ) γ) ^ k *
            ((f (x + (k : ℝ) * γ) : ℂ) * unitExp (-(n : ℤ)) (x + (k : ℝ) * γ)) := fun x ↦ by
        rw [← unitExp_nat_mul, unitExp_add]
        have hc : unitExp (n : ℤ) ((k : ℝ) * γ) * unitExp (-(n : ℤ)) ((k : ℝ) * γ) = 1 := by
          simp only [unitExp, ← Complex.exp_add]
          rw [show (2 : ℂ) * ↑Real.pi * Complex.I * ↑(n : ℤ) * ↑((k : ℝ) * γ) +
              2 * ↑Real.pi * Complex.I * ↑(-(n : ℤ)) * ↑((k : ℝ) * γ) = 0 by push_cast; ring,
            Complex.exp_zero]
        linear_combination ((f (x + (k : ℝ) * γ) : ℂ) * unitExp (-(n : ℤ)) x) * hc.symm
      simp_rw [hfac]; rw [intervalIntegral.integral_const_mul]
      let F : ℝ → ℂ := fun y ↦ (f y : ℂ) * unitExp (-(n : ℤ)) y
      have hF_per : Function.Periodic F 1 := fun y ↦ by
        dsimp only [F]; rw [hf_per y, unitExp_periodic (-(n : ℤ)) y]
      have hcomp : (∫ x in (0 : ℝ)..1, F (x + (k : ℝ) * γ)) = ∫ y in (0 : ℝ)..1, F y := by
        rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm (1 : ℝ)]
        simpa using hF_per.intervalIntegral_add_eq ((k : ℝ) * γ) 0
      change (unitExp (n : ℤ) γ) ^ k * (∫ x in (0 : ℝ)..1, F (x + (k : ℝ) * γ)) = _
      rw [hcomp]; dsimp only [F, f]; rw [intervalIntegral_fract_kernel hq hn, mul_one_div]
    rw [show (fun x : ℝ ↦ (g N x : ℂ) * unitExp (-(n : ℤ)) x) =
          fun x : ℝ ↦ ∑ k ∈ Finset.range N, (f (x + (k : ℝ) * γ) : ℂ) * unitExp (-(n : ℤ)) x from
        funext fun x ↦ by dsimp only [g]; rw [Complex.ofReal_sum, Finset.sum_mul],
      intervalIntegral_range_sum N
        (f := fun k x ↦ (f (x + (k : ℝ) * γ) : ℂ) * unitExp (-(n : ℤ)) x) fun k _ ↦
        intervalIntegrable_of_bounded_measurable
          ((Complex.continuous_ofReal.measurable.comp
            (hf_meas.comp (measurable_id.add measurable_const))).mul
            (continuous_unitExp _).measurable) (C := Bf) fun x ↦ by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, unitExp_norm, mul_one]
              exact hf_bdd _,
      Finset.sum_congr rfl fun k _ ↦ hshift k, ← Finset.sum_div,
      geom_sum_eq (unitExp_ne_one_of_irrational hγ (by omega)) N]
  let D : ℕ → ℝ := fun n ↦
    ((Real.log (q : ℝ)) ^ 2 + (2 * Real.pi * (n : ℝ)) ^ 2) * ‖unitExp (n : ℤ) γ - 1‖ ^ 2
  have hJ_bound : ∀ J : Finset ℕ, (∀ n ∈ J, 0 < n) → (∑ n ∈ J, 1 / D n) ≤ 4 * M ^ 2 :=
    fun J hJ_pos ↦ by
    have hden_pos : ∀ n ∈ J, 0 < ‖unitExp (n : ℤ) γ - 1‖ := fun n hn ↦
      norm_pos_iff.mpr (sub_ne_zero.mpr (unitExp_ne_one_of_irrational hγ
        (by have := hJ_pos n hn; omega)))
    set K : ℕ := ⌈∑ n ∈ J, 4 / ‖unitExp (n : ℤ) γ - 1‖⌉₊ + 1
    have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
    have hcesaro : ∀ n ∈ J,
        1 ≤ (K : ℝ)⁻¹ * ∑ N ∈ Finset.range K, ‖(unitExp (n : ℤ) γ) ^ N - 1‖ ^ 2 := fun n hn ↦ by
      set z : ℂ := unitExp (n : ℤ) γ; have hz1 : ‖z‖ = 1 := unitExp_norm (n : ℤ) γ
      have hzne : z ≠ 1 := unitExp_ne_one_of_irrational hγ (by have := hJ_pos n hn; omega)
      have hterm : ∀ N : ℕ, ‖z ^ N - 1‖ ^ 2 = 2 - 2 * (z ^ N).re := fun N ↦ by
        rw [Complex.sq_norm, Complex.normSq_apply]
        have hnsq : (z ^ N).re * (z ^ N).re + (z ^ N).im * (z ^ N).im = 1 := by
          rw [← Complex.normSq_apply, ← Complex.sq_norm, norm_pow, hz1, one_pow, one_pow]
        simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
        linarith
      have hsum_eq : (∑ N ∈ Finset.range K, ‖z ^ N - 1‖ ^ 2) =
          2 * (K : ℝ) - 2 * (∑ N ∈ Finset.range K, z ^ N).re := by
        simp_rw [hterm]; rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul, ← Finset.mul_sum, Complex.re_sum]; ring
      have hre_le : (∑ N ∈ Finset.range K, z ^ N).re ≤ 2 / ‖z - 1‖ :=
        (Complex.re_le_norm _).trans (norm_geom_sum_unit_le hz1 hzne K)
      have h4 : 4 / ‖z - 1‖ ≤ (K : ℝ) := by
        have h1 : 4 / ‖z - 1‖ ≤ ∑ m ∈ J, 4 / ‖unitExp (m : ℤ) γ - 1‖ :=
          Finset.single_le_sum (fun m hm ↦ div_nonneg (by norm_num) (hden_pos m hm).le) hn
        have := Nat.le_ceil (∑ m ∈ J, 4 / ‖unitExp (m : ℤ) γ - 1‖)
        dsimp only [K]; push_cast; linarith
      have h2x : 2 * (2 / ‖z - 1‖) = 4 / ‖z - 1‖ := by ring
      rw [hsum_eq, inv_mul_eq_div, one_le_div hK_pos]; linarith
    have hbessel_N : ∀ N : ℕ,
        (∑ n ∈ J, ‖(unitExp (n : ℤ) γ) ^ N - 1‖ ^ 2 / D n) ≤ 4 * M ^ 2 := fun N ↦ by
      have hb := (sum_sq_norm_fourierCoeff_le (hg_meas N) (hg_bdd N) J).trans (hg_L2 N)
      have hrew : (∑ n ∈ J, ‖∫ x in (0 : ℝ)..1, (g N x : ℂ) * unitExp (-(n : ℤ)) x‖ ^ 2) =
          ∑ n ∈ J, ‖(unitExp (n : ℤ) γ) ^ N - 1‖ ^ 2 / D n := Finset.sum_congr rfl fun n hn ↦ by
        rw [hc_eval N n (hJ_pos n hn), norm_div, norm_div, div_pow, div_pow]
        have hden : ‖(Real.log (q : ℝ) : ℂ) - 2 * Real.pi * Complex.I * (n : ℂ)‖ ^ 2 =
            (Real.log (q : ℝ)) ^ 2 + (2 * Real.pi * (n : ℝ)) ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.re_ofNat,
            Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im,
            Complex.sub_im, Complex.mul_im, Complex.im_ofNat]; ring
        dsimp only [D]; rw [hden, div_div, mul_comm (‖unitExp (n : ℤ) γ - 1‖ ^ 2)]
      rwa [hrew] at hb
    have havg : (K : ℝ)⁻¹ * ∑ N ∈ Finset.range K, ∑ n ∈ J,
          ‖(unitExp (n : ℤ) γ) ^ N - 1‖ ^ 2 / D n ≤ 4 * M ^ 2 :=
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun N _ ↦ hbessel_N N)
        (inv_nonneg.mpr hK_pos.le)).trans_eq <| by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, inv_mul_cancel_left₀ hK_pos.ne']
    rw [Finset.sum_comm, Finset.mul_sum] at havg
    refine le_trans (Finset.sum_le_sum fun n hn ↦ ?_) havg
    rw [← Finset.sum_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hcesaro n hn) (by dsimp only [D]; positivity)
  set c₀ : ℝ := 1 / (((Real.log (q : ℝ)) ^ 2 + (2 * Real.pi) ^ 2) * (2 * Real.pi) ^ 2)
  have hc₀_pos : 0 < c₀ := by positivity
  set L : ℕ := ⌈4 * M ^ 2 / c₀⌉₊ + 1
  have hL_gt : 4 * M ^ 2 < (L : ℝ) * c₀ := (div_lt_iff₀ hc₀_pos).mp <| by
    have := Nat.le_ceil (4 * M ^ 2 / c₀); dsimp only [L]; push_cast; linarith
  obtain ⟨J, hJ_card, hJ_spec⟩ := exists_finset_dirichlet_approx hγ L
  have hJ_lower : (L : ℝ) * c₀ ≤ ∑ n ∈ J, 1 / D n := by
    calc (L : ℝ) * c₀ = ∑ _n ∈ J, c₀ := by rw [Finset.sum_const, hJ_card, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun n hn ↦ by
        obtain ⟨hn_pos, m, hm⟩ := hJ_spec n hn
        have hn_real_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
        have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
        have hshift : unitExp (n : ℤ) γ =
            Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * γ - (m : ℝ) : ℝ) : ℂ)) := by
          simp only [unitExp]
          rw [show (2 : ℂ) * ↑Real.pi * Complex.I * ↑(n : ℤ) * ↑γ =
              2 * ↑Real.pi * Complex.I * (((n : ℝ) * γ - (m : ℝ) : ℝ) : ℂ) +
                (m : ℂ) * (2 * ↑Real.pi * Complex.I) by push_cast; ring,
            Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
        have hnorm_sq : ‖unitExp (n : ℤ) γ - 1‖ ^ 2 ≤ (2 * Real.pi) ^ 2 / (n : ℝ) ^ 2 := by
          rw [← div_pow]; refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2; rw [hshift]
          exact (norm_exp_two_pi_I_sub_one_le _).trans <|
            (mul_le_mul_of_nonneg_left hm.le (by positivity)).trans_eq (by ring)
        have hcoeff_le : (Real.log (q : ℝ)) ^ 2 + (2 * Real.pi * (n : ℝ)) ^ 2 ≤
            ((Real.log (q : ℝ)) ^ 2 + (2 * Real.pi) ^ 2) * (n : ℝ) ^ 2 := by
          have := mul_le_mul_of_nonneg_left (one_le_pow₀ hn_ge1 (n := 2))
            (sq_nonneg (Real.log (q : ℝ))); nlinarith
        have hD_pos : 0 < D n := mul_pos (by positivity)
          (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr
            (unitExp_ne_one_of_irrational hγ (by omega)))))
        refine one_div_le_one_div_of_le hD_pos ?_
        calc D n ≤ (((Real.log (q : ℝ)) ^ 2 + (2 * Real.pi) ^ 2) * (n : ℝ) ^ 2) *
                ((2 * Real.pi) ^ 2 / (n : ℝ) ^ 2) :=
              mul_le_mul hcoeff_le hnorm_sq (sq_nonneg _) (by positivity)
          _ = ((Real.log (q : ℝ)) ^ 2 + (2 * Real.pi) ^ 2) * (2 * Real.pi) ^ 2 := by
              field_simp [hn_real_pos.ne']
  linarith [hJ_bound J fun n hn ↦ (hJ_spec n hn).1]

/-- Explicit counterexample to the literal $O_S((\log X)^{|S|-2}/X)$ error bound for the
reciprocal tail $T_S(X)$ when $S = \{2, 3\}$. -/
theorem not_isBigO_reciprocalTail_two_three :
    ¬ ((fun X : ℝ ↦
          reciprocalTail ({2, 3} : Finset ℕ) X -
            (Real.log X) ^ (({2, 3} : Finset ℕ).card - 1) /
              (((({2, 3} : Finset ℕ).card - 1).factorial : ℝ) * X *
                ∏ p ∈ ({2, 3} : Finset ℕ), Real.log (p : ℝ)))
        =O[Filter.atTop]
        fun X : ℝ ↦ (Real.log X) ^ (({2, 3} : Finset ℕ).card - 2) / X) :=
  not_isBigO_reciprocalTail_pair Nat.prime_two Nat.prime_three (by decide)

/-- Non-vacuity witness: the set $S = \{2, 3\}$ consists of primes and satisfies $|S| \ge 2$. -/
theorem two_three_satisfies_tail_hypotheses :
    (∀ p ∈ ({2, 3} : Finset ℕ), p.Prime) ∧ 2 ≤ ({2, 3} : Finset ℕ).card :=
  ⟨by simp [Nat.prime_two, Nat.prime_three], by decide⟩

end Counterexample

/-! ### Uniform Weyl Equidistribution on `AddCircle 1` -/

section UniformWeyl

private noncomputable def weylErr (γ : ℝ) (F : C(AddCircle (1 : ℝ), ℂ)) (N : ℕ) (α : ℝ) : ℂ :=
  ((N : ℂ)⁻¹ * ∑ a ∈ Finset.range N, F ((α - (a : ℝ) * γ : ℝ) : AddCircle (1 : ℝ))) -
    ∫ t in (0 : ℝ)..1, F (t : AddCircle (1 : ℝ))

private lemma intervalIntegrable_addCircle (F : C(AddCircle (1 : ℝ), ℂ)) :
    IntervalIntegrable (fun t : ℝ ↦ F (t : AddCircle (1 : ℝ))) MeasureTheory.volume 0 1 :=
  (F.continuous.comp QuotientAddGroup.continuous_mk).intervalIntegrable 0 1

private lemma uniform_weyl_fourier_span {γ : ℝ} (hγ : Irrational γ)
    {P : C(AddCircle (1 : ℝ), ℂ)}
    (hP : P ∈ Submodule.span ℂ (Set.range (@fourier (1 : ℝ)))) :
    ∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ α : ℝ, ‖weylErr γ P N α‖ ≤ ε := by
  induction hP using Submodule.span_induction with
  | mem f hf =>
    rcases hf with ⟨n, rfl⟩; intro ε hε
    by_cases hn : n = 0
    · subst hn; refine ⟨1, fun N hN α ↦ ?_⟩
      have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp [weylErr, inv_mul_cancel₀ hN_ne, hε.le]
    · set z : ℂ := unitExp (-n) γ; have hz1 : ‖z‖ = 1 := unitExp_norm (-n) γ
      have hzne : z ≠ 1 := unitExp_ne_one_of_irrational hγ (neg_ne_zero.mpr hn)
      have hz_pos : 0 < ‖z - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzne)
      refine ⟨⌈2 / (ε * ‖z - 1‖)⌉₊ + 1, fun N hN α ↦ ?_⟩
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      have hint : (∫ t in (0 : ℝ)..1, fourier (T := (1 : ℝ)) n (t : AddCircle (1 : ℝ))) = 0 := by
        rw [show (fun t : ℝ ↦ fourier (T := (1 : ℝ)) n (t : AddCircle (1 : ℝ))) = unitExp n from
          funext fun t ↦ by rw [fourier_coe_apply, Complex.ofReal_one, div_one]; rfl,
          intervalIntegral_unitExp_eq_zero hn]
      have hterm : ∀ a : ℕ,
          fourier (T := (1 : ℝ)) n ((α - (a : ℝ) * γ : ℝ) : AddCircle (1 : ℝ)) =
            unitExp n α * z ^ a := fun a ↦ by
        rw [fourier_coe_apply, Complex.ofReal_one, div_one]
        change unitExp n (α - (a : ℝ) * γ) = unitExp n α * (unitExp (-n) γ) ^ a
        rw [← unitExp_nat_mul, sub_eq_add_neg, unitExp_add]; congr 1
        simp only [unitExp, Complex.ofReal_neg, Complex.ofReal_mul, Int.cast_neg]; congr 1; ring
      dsimp only [weylErr]; rw [hint, sub_zero]; simp_rw [hterm]
      rw [← Finset.mul_sum, norm_mul, norm_mul, norm_inv, Complex.norm_natCast,
        unitExp_norm, one_mul]
      refine (mul_le_mul_of_nonneg_left (norm_geom_sum_unit_le hz1 hzne N)
        (inv_nonneg.mpr hN_pos.le)).trans ?_
      have h1 : 2 / (ε * ‖z - 1‖) ≤ (N : ℝ) := by
        have := Nat.le_ceil (2 / (ε * ‖z - 1‖))
        have : (⌈2 / (ε * ‖z - 1‖)⌉₊ : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hN
        linarith
      rw [inv_mul_eq_div, div_le_iff₀ hN_pos, div_le_iff₀ hz_pos]
      linarith [(div_le_iff₀ (mul_pos hε hz_pos)).mp h1]
  | zero => intro ε hε; exact ⟨1, fun _ _ _ ↦ by simp [weylErr, hε.le]⟩
  | add f g _ _ ihf ihg =>
    intro ε hε
    obtain ⟨Nf, hNf⟩ := ihf (ε / 2) (half_pos hε); obtain ⟨Ng, hNg⟩ := ihg (ε / 2) (half_pos hε)
    refine ⟨max Nf Ng, fun N hN α ↦ ?_⟩
    have hsplit : weylErr γ (f + g) N α = weylErr γ f N α + weylErr γ g N α := by
      dsimp only [weylErr]; simp only [ContinuousMap.add_apply, Finset.sum_add_distrib, mul_add]
      rw [intervalIntegral.integral_add (intervalIntegrable_addCircle f)
        (intervalIntegrable_addCircle g)]; ring
    rw [hsplit]
    exact (norm_add_le _ _).trans <| (add_le_add (hNf N ((le_max_left _ _).trans hN) α)
      (hNg N ((le_max_right _ _).trans hN) α)).trans_eq (add_halves ε)
  | smul c f _ ihf =>
    intro ε hε
    by_cases hc : c = 0
    · subst hc; exact ⟨1, fun _ _ _ ↦ by simp [weylErr, hε.le]⟩
    · have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
      obtain ⟨Nf, hNf⟩ := ihf (ε / ‖c‖) (div_pos hε hc_pos)
      refine ⟨Nf, fun N hN α ↦ ?_⟩
      have hsc : weylErr γ (c • f) N α = c * weylErr γ f N α := by
        dsimp only [weylErr]
        simp only [ContinuousMap.smul_apply, smul_eq_mul, ← Finset.mul_sum,
          intervalIntegral.integral_const_mul]; ring
      rw [hsc, norm_mul]
      exact (mul_le_mul_of_nonneg_left (hNf N hN α) hc_pos.le).trans_eq
        (mul_div_cancel₀ ε hc_pos.ne')

private lemma uniform_weyl_continuous {γ : ℝ} (hγ : Irrational γ)
    (F : C(AddCircle (1 : ℝ), ℂ)) :
    ∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ α : ℝ, ‖weylErr γ F N α‖ ≤ ε := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩; intro ε hε
  have htop : F ∈ closure (Submodule.span ℂ (Set.range (@fourier (1 : ℝ))) :
      Set C(AddCircle (1 : ℝ), ℂ)) := by
    rw [← Submodule.topologicalClosure_coe, span_fourier_closure_eq_top]; trivial
  obtain ⟨P, hP_mem, hdist⟩ := Metric.mem_closure_iff.mp htop (ε / 3) (by positivity)
  have hFP : ∀ x : AddCircle (1 : ℝ), ‖F x - P x‖ ≤ ε / 3 := fun x ↦ by
    have h1 := ContinuousMap.dist_apply_le_dist (f := F) (g := P) x
    rw [dist_eq_norm] at h1; exact h1.trans hdist.le
  obtain ⟨N₀, hN₀⟩ := uniform_weyl_fourier_span hγ hP_mem (ε / 3) (by positivity)
  refine ⟨max N₀ 1, fun N hN α ↦ ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  set A1 : ℂ := (N : ℂ)⁻¹ * ∑ a ∈ Finset.range N,
      (F ((α - (a : ℝ) * γ : ℝ) : AddCircle (1 : ℝ)) -
        P ((α - (a : ℝ) * γ : ℝ) : AddCircle (1 : ℝ)))
  set A3 : ℂ := ∫ t in (0 : ℝ)..1, (P (t : AddCircle (1 : ℝ)) - F (t : AddCircle (1 : ℝ)))
  have h1 : ‖A1‖ ≤ ε / 3 := by
    dsimp only [A1]; rw [norm_mul, norm_inv, Complex.norm_natCast]
    calc (N : ℝ)⁻¹ * ‖∑ a ∈ Finset.range N, _‖
        ≤ (N : ℝ)⁻¹ * ∑ a ∈ Finset.range N, ‖_‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hN_pos.le)
      _ ≤ (N : ℝ)⁻¹ * ∑ _a ∈ Finset.range N, (ε / 3) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ ↦ hFP _) (inv_nonneg.mpr hN_pos.le)
      _ = ε / 3 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, inv_mul_cancel_left₀ hN_pos.ne']
  have h2 : ‖weylErr γ P N α‖ ≤ ε / 3 := hN₀ N ((le_max_left _ _).trans hN) α
  have h3 : ‖A3‖ ≤ ε / 3 := by
    dsimp only [A3]
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / 3) (a := (0 : ℝ))
      (b := 1) (f := fun t : ℝ ↦ P (t : AddCircle (1 : ℝ)) - F (t : AddCircle (1 : ℝ)))
      fun t _ ↦ by rw [norm_sub_rev]; exact hFP _
  have hsplit : weylErr γ F N α = A1 + weylErr γ P N α + A3 := by
    dsimp only [weylErr, A1, A3]
    rw [Finset.sum_sub_distrib, mul_sub, intervalIntegral.integral_sub
      (intervalIntegrable_addCircle P) (intervalIntegrable_addCircle F)]; ring
  rw [hsplit]
  have htri : ‖A1 + weylErr γ P N α + A3‖ ≤ ‖A1‖ + ‖weylErr γ P N α‖ + ‖A3‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  linarith

private lemma uniform_weyl_periodic_real {γ : ℝ} (hγ : Irrational γ) {w : ℝ → ℝ}
    (hw_cont : Continuous w) (hw_ends : w 0 = w 1) :
    ∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ α : ℝ,
      |((N : ℝ)⁻¹ * ∑ a ∈ Finset.range N, w (Int.fract (α - (a : ℝ) * γ))) -
        ∫ t in (0 : ℝ)..1, w t| ≤ ε := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let wMap : C(AddCircle (1 : ℝ), ℂ) :=
    ⟨AddCircle.liftIco (1 : ℝ) 0 (fun t ↦ (w t : ℂ)),
      AddCircle.liftIco_zero_continuous (by simp [hw_ends])
        ((Complex.continuous_ofReal.comp hw_cont).continuousOn)⟩
  have hw_coe : ∀ x : ℝ, wMap (x : AddCircle (1 : ℝ)) = (w (Int.fract x) : ℂ) := fun x ↦ by
    have hfr : ((Int.fract x : ℝ) : AddCircle (1 : ℝ)) = (x : AddCircle (1 : ℝ)) := by
      symm; rw [QuotientAddGroup.eq]; refine ⟨-⌊x⌋, ?_⟩
      simp only [zsmul_eq_mul, mul_one, Int.cast_neg]; linarith [Int.fract_add_floor x]
    rw [← hfr]
    change AddCircle.liftIco (1 : ℝ) 0 (fun t ↦ (w t : ℂ))
      ((Int.fract x : ℝ) : AddCircle (1 : ℝ)) = _
    exact AddCircle.liftIco_zero_coe_apply ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩
  have hw_int : (∫ t in (0 : ℝ)..1, wMap (t : AddCircle (1 : ℝ))) =
      ((∫ t in (0 : ℝ)..1, w t : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal,
      intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    refine MeasureTheory.integral_congr_ae ?_
    have h1_ae : ∀ᵐ t ∂MeasureTheory.volume, t ≠ (1 : ℝ) := by rw [MeasureTheory.ae_iff]; simp
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc,
      MeasureTheory.ae_restrict_of_ae h1_ae] with t ht ht1
    rw [hw_coe, Int.fract_eq_self.mpr ⟨ht.1.le, lt_of_le_of_ne ht.2 ht1⟩]
  intro ε hε; obtain ⟨N₀, hN₀⟩ := uniform_weyl_continuous hγ wMap ε hε
  refine ⟨N₀, fun N hN α ↦ ?_⟩
  have h := hN₀ N hN α; dsimp only [weylErr] at h; rw [hw_int] at h; simp_rw [hw_coe] at h
  rwa [← Complex.ofReal_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
    ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h

private lemma intervalIntegral_rpow_unit {q : ℕ} (hq : q.Prime) :
    (∫ t in (0 : ℝ)..1, (q : ℝ) ^ t) = ((q : ℝ) - 1) / Real.log (q : ℝ) := by
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq.one_lt
  have hq_pos : (0 : ℝ) < (q : ℝ) := zero_lt_one.trans hq1
  have hlog_pos : 0 < Real.log (q : ℝ) := Real.log_pos hq1
  rw [show (fun t : ℝ ↦ (q : ℝ) ^ t) = fun t : ℝ ↦ Real.exp (Real.log (q : ℝ) * t) from
    funext fun t ↦ Real.rpow_def_of_pos hq_pos t]
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun y : ℝ ↦ Real.exp (Real.log (q : ℝ) * y) / Real.log (q : ℝ))
        (Real.exp (Real.log (q : ℝ) * t)) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ Real.log (q : ℝ) * y) (Real.log (q : ℝ)) t := by
      simpa using (hasDerivAt_id t).const_mul (Real.log (q : ℝ))
    have h2 := h1.exp.div_const (Real.log (q : ℝ))
    rwa [mul_div_cancel_right₀ _ hlog_pos.ne'] at h2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) 0 1),
    mul_one, mul_zero, Real.exp_log hq_pos, Real.exp_zero, sub_div]

private lemma uniform_weyl_rpow_fract {q : ℕ} (hq : q.Prime) {γ : ℝ} (hγ : Irrational γ) :
    ∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ α : ℝ,
      |((N : ℝ)⁻¹ * ∑ a ∈ Finset.range N, (q : ℝ) ^ Int.fract (α - (a : ℝ) * γ)) -
        ((q : ℝ) - 1) / Real.log (q : ℝ)| ≤ ε := by
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq.one_lt
  have hq_pos : (0 : ℝ) < (q : ℝ) := zero_lt_one.trans hq1
  have hq_cont : Continuous (fun t : ℝ ↦ (q : ℝ) ^ t) :=
    continuous_const.rpow continuous_id fun _ ↦ Or.inl hq_pos.ne'
  intro ε hε; set δ : ℝ := min (1 / 4) (ε / (2 * (q : ℝ)))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_half : δ < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hδq_le : δ * (q : ℝ) ≤ ε / 2 :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hq_pos.le).trans_eq (by field_simp [hq_pos.ne'])
  let uRaw : ℝ → ℝ := fun t ↦ min ((q : ℝ) ^ t) (1 + (q : ℝ) * (1 - t) / δ)
  let vRaw : ℝ → ℝ := fun t ↦ max ((q : ℝ) ^ t) ((q : ℝ) * (1 - t / δ))
  have hu_cont : Continuous uRaw := hq_cont.min (by fun_prop)
  have hv_cont : Continuous vRaw := hq_cont.max (by fun_prop)
  have hu_ends : uRaw 0 = uRaw 1 := by
    dsimp only [uRaw]
    have h0 : (1 : ℝ) ≤ 1 + (q : ℝ) * (1 - 0) / δ := by
      linarith [div_nonneg (mul_nonneg hq_pos.le (by norm_num : (0 : ℝ) ≤ 1 - 0)) hδ_pos.le]
    rw [Real.rpow_zero, Real.rpow_one, min_eq_left h0, sub_self, mul_zero, zero_div, add_zero,
      min_eq_right hq1.le]
  have hv_ends : vRaw 0 = vRaw 1 := by
    dsimp only [vRaw]
    have h1 : (q : ℝ) * (1 - 1 / δ) ≤ (q : ℝ) := by
      have : 1 ≤ 1 / δ := (one_le_div hδ_pos).mpr (by linarith); nlinarith
    rw [Real.rpow_zero, Real.rpow_one, zero_div, sub_zero, mul_one, max_eq_right hq1.le,
      max_eq_left h1]
  have hq_int : IntervalIntegrable (fun t : ℝ ↦ (q : ℝ) ^ t) MeasureTheory.volume 0 1 :=
    hq_cont.intervalIntegrable 0 1
  have hu_int_diff : (∫ t in (0 : ℝ)..1, ((q : ℝ) ^ t - uRaw t)) ≤ ε / 2 := by
    have hsub1 : IntervalIntegrable (fun t : ℝ ↦ (q : ℝ) ^ t - uRaw t)
        MeasureTheory.volume 0 (1 - δ) := (hq_cont.sub hu_cont).intervalIntegrable 0 (1 - δ)
    have hsub2 : IntervalIntegrable (fun t : ℝ ↦ (q : ℝ) ^ t - uRaw t)
        MeasureTheory.volume (1 - δ) 1 := (hq_cont.sub hu_cont).intervalIntegrable (1 - δ) 1
    rw [← intervalIntegral.integral_add_adjacent_intervals hsub1 hsub2]
    have hleft : (∫ t in (0 : ℝ)..(1 - δ), ((q : ℝ) ^ t - uRaw t)) = 0 := by
      rw [intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ 1 - δ)]
      exact MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by
        have hqt : (q : ℝ) ^ t ≤ (q : ℝ) :=
          (Real.rpow_le_rpow_of_exponent_le hq1.le (by linarith [ht.2])).trans_eq (Real.rpow_one _)
        have : 1 ≤ (1 - t) / δ := (one_le_div hδ_pos).mpr (by linarith [ht.2])
        have hge : (q : ℝ) ≤ 1 + (q : ℝ) * (1 - t) / δ := by rw [mul_div_assoc]; nlinarith
        dsimp only [uRaw]; rw [min_eq_left (hqt.trans hge), sub_self]
    rw [hleft, zero_add]
    refine (?_ : (∫ t in (1 - δ)..1, ((q : ℝ) ^ t - uRaw t)) ≤ δ * (q : ℝ)).trans hδq_le
    simpa [sub_sub_cancel] using intervalIntegral.integral_mono_on (by linarith : 1 - δ ≤ 1)
      hsub2 (intervalIntegrable_const (c := (q : ℝ))) fun t ht ↦ by
        have hu_nn : 0 ≤ uRaw t := le_min (Real.rpow_nonneg hq_pos.le _)
          (add_nonneg zero_le_one (div_nonneg (mul_nonneg hq_pos.le (by linarith [ht.2]))
            hδ_pos.le))
        have := (Real.rpow_le_rpow_of_exponent_le hq1.le ht.2).trans_eq (Real.rpow_one _)
        linarith
  have hv_int_diff : (∫ t in (0 : ℝ)..1, (vRaw t - (q : ℝ) ^ t)) ≤ ε / 2 := by
    have hsub1 : IntervalIntegrable (fun t : ℝ ↦ vRaw t - (q : ℝ) ^ t)
        MeasureTheory.volume 0 δ := (hv_cont.sub hq_cont).intervalIntegrable 0 δ
    have hsub2 : IntervalIntegrable (fun t : ℝ ↦ vRaw t - (q : ℝ) ^ t)
        MeasureTheory.volume δ 1 := (hv_cont.sub hq_cont).intervalIntegrable δ 1
    rw [← intervalIntegral.integral_add_adjacent_intervals hsub1 hsub2]
    have hright : (∫ t in δ..1, (vRaw t - (q : ℝ) ^ t)) = 0 := by
      rw [intervalIntegral.integral_of_le (by linarith : δ ≤ 1)]
      exact MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by
        have hnp : (q : ℝ) * (1 - t / δ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hq_pos.le
          (sub_nonpos.mpr ((one_le_div hδ_pos).mpr ht.1.le))
        dsimp only [vRaw]; rw [max_eq_left (hnp.trans (Real.rpow_nonneg hq_pos.le _)), sub_self]
    rw [hright, add_zero]
    refine (?_ : (∫ t in (0 : ℝ)..δ, (vRaw t - (q : ℝ) ^ t)) ≤ δ * (q : ℝ)).trans hδq_le
    simpa using intervalIntegral.integral_mono_on hδ_pos.le hsub1
      (intervalIntegrable_const (c := (q : ℝ))) fun t ht ↦ by
        have hv_le : vRaw t ≤ (q : ℝ) := max_le
          ((Real.rpow_le_rpow_of_exponent_le hq1.le (by linarith [ht.2])).trans_eq
            (Real.rpow_one _))
          (by have : 0 ≤ t / δ := div_nonneg ht.1 hδ_pos.le; nlinarith)
        linarith [Real.rpow_nonneg hq_pos.le t]
  obtain ⟨Nu, hNu⟩ := uniform_weyl_periodic_real hγ hu_cont hu_ends (ε / 2) (half_pos hε)
  obtain ⟨Nv, hNv⟩ := uniform_weyl_periodic_real hγ hv_cont hv_ends (ε / 2) (half_pos hε)
  refine ⟨max (max Nu Nv) 1, fun N hN α ↦ ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hu_avg : (N : ℝ)⁻¹ * ∑ a ∈ Finset.range N, uRaw (Int.fract (α - (a : ℝ) * γ)) ≤
      (N : ℝ)⁻¹ * ∑ a ∈ Finset.range N, (q : ℝ) ^ Int.fract (α - (a : ℝ) * γ) :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ ↦ min_le_left _ _)
      (inv_nonneg.mpr hN_pos.le)
  have hv_avg : (N : ℝ)⁻¹ * ∑ a ∈ Finset.range N, (q : ℝ) ^ Int.fract (α - (a : ℝ) * γ) ≤
      (N : ℝ)⁻¹ * ∑ a ∈ Finset.range N, vRaw (Int.fract (α - (a : ℝ) * γ)) :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ ↦ le_max_left _ _)
      (inv_nonneg.mpr hN_pos.le)
  rw [intervalIntegral.integral_sub hq_int (hu_cont.intervalIntegrable 0 1),
    intervalIntegral_rpow_unit hq] at hu_int_diff
  rw [intervalIntegral.integral_sub (hv_cont.intervalIntegrable 0 1) hq_int,
    intervalIntegral_rpow_unit hq] at hv_int_diff
  have hu_ap := abs_le.mp (hNu N ((le_max_left _ _).trans ((le_max_left _ _).trans hN)) α)
  have hv_ap := abs_le.mp (hNv N ((le_max_right _ _).trans ((le_max_left _ _).trans hN)) α)
  rw [abs_le]; constructor <;> linarith

end UniformWeyl

/-! ### Sharp Repaired Proposition 4.3 (`reciprocalTail_isLittleO`) -/

section RepairedAsymptotic

private lemma riemann_sum_pow_error {U L : ℝ} (hL : 0 < L) (hU : 0 ≤ U) (m : ℕ) :
    |(∑ a ∈ Finset.range (⌊U / L⌋₊ + 1), (U - (a : ℝ) * L) ^ m) -
      U ^ (m + 1) / (((m + 1 : ℕ) : ℝ) * L)| ≤ U ^ m + L ^ m := by
  set A : ℕ := ⌊U / L⌋₊
  have hAL_le : (A : ℝ) * L ≤ U := (le_div_iff₀ hL).mp (Nat.floor_le (div_nonneg hU hL.le))
  have hU_lt : U < ((A : ℝ) + 1) * L := (div_lt_iff₀ hL).mp (Nat.lt_floor_add_one (U / L))
  have hmL_pos : 0 < ((m + 1 : ℕ) : ℝ) * L := mul_pos (by positivity) hL
  have hstep : ∀ x : ℝ, 0 ≤ x →
      ((m + 1 : ℕ) : ℝ) * L * x ^ m ≤ (x + L) ^ (m + 1) - x ^ (m + 1) ∧
      (x + L) ^ (m + 1) - x ^ (m + 1) ≤ ((m + 1 : ℕ) : ℝ) * L * (x + L) ^ m := fun x hx ↦ by
    have hgeom : (x + L) ^ (m + 1) - x ^ (m + 1) =
        (∑ i ∈ Finset.range (m + 1), (x + L) ^ i * x ^ (m - i)) * L := by
      simpa [show (x + L) - x = L by ring] using (geom_sum₂_mul (x + L) x (m + 1)).symm
    rw [hgeom]; constructor
    · have : ((m + 1 : ℕ) : ℝ) * x ^ m ≤
          ∑ i ∈ Finset.range (m + 1), (x + L) ^ i * x ^ (m - i) := by
        calc ((m + 1 : ℕ) : ℝ) * x ^ m = ∑ _i ∈ Finset.range (m + 1), x ^ m := by simp
          _ ≤ _ := Finset.sum_le_sum fun i hi ↦ by
              rw [show x ^ m = x ^ i * x ^ (m - i) by
                rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]]
              exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx (by linarith) i)
                (pow_nonneg hx _)
      nlinarith
    · have : (∑ i ∈ Finset.range (m + 1), (x + L) ^ i * x ^ (m - i)) ≤
          ((m + 1 : ℕ) : ℝ) * (x + L) ^ m := by
        calc _ ≤ ∑ _i ∈ Finset.range (m + 1), (x + L) ^ m := Finset.sum_le_sum fun i hi ↦ by
              rw [show (x + L) ^ m = (x + L) ^ i * (x + L) ^ (m - i) by
                rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]]
              exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx (by linarith) _)
                (pow_nonneg (by linarith) _)
          _ = ((m + 1 : ℕ) : ℝ) * (x + L) ^ m := by simp
      nlinarith
  have htele : (∑ a ∈ Finset.range A,
        ((U - (a : ℝ) * L) ^ (m + 1) - (U - ((a + 1 : ℕ) : ℝ) * L) ^ (m + 1))) =
      U ^ (m + 1) - (U - (A : ℝ) * L) ^ (m + 1) := by
    simpa using Finset.sum_range_sub' (fun a : ℕ ↦ (U - (a : ℝ) * L) ^ (m + 1)) A
  have hx_nn : ∀ a ∈ Finset.range A, 0 ≤ U - ((a + 1 : ℕ) : ℝ) * L := fun a ha ↦ by
    have := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.mem_range.mp ha)) hL.le; linarith
  have hadd : ∀ a : ℕ, (U - ((a + 1 : ℕ) : ℝ) * L) + L = U - (a : ℝ) * L := fun a ↦ by
    push_cast; ring
  have hupper : (∑ a ∈ Finset.range (A + 1), (U - (a : ℝ) * L) ^ m) ≤
      U ^ (m + 1) / (((m + 1 : ℕ) : ℝ) * L) + U ^ m := by
    have hsum_succ : (∑ a ∈ Finset.range (A + 1), (U - (a : ℝ) * L) ^ m) =
        U ^ m + ∑ a ∈ Finset.range A, (U - ((a + 1 : ℕ) : ℝ) * L) ^ m := by
      rw [Finset.sum_range_succ']; simp [add_comm]
    have hle_tele : ((m + 1 : ℕ) : ℝ) * L *
        ∑ a ∈ Finset.range A, (U - ((a + 1 : ℕ) : ℝ) * L) ^ m ≤ U ^ (m + 1) := by
      rw [Finset.mul_sum]
      calc _ ≤ ∑ a ∈ Finset.range A,
                ((U - (a : ℝ) * L) ^ (m + 1) - (U - ((a + 1 : ℕ) : ℝ) * L) ^ (m + 1)) :=
              Finset.sum_le_sum fun a ha ↦ by
                have hs := (hstep _ (hx_nn a ha)).1; rwa [hadd a] at hs
        _ = U ^ (m + 1) - (U - (A : ℝ) * L) ^ (m + 1) := htele
        _ ≤ U ^ (m + 1) := sub_le_self _ (pow_nonneg (by linarith) _)
    linarith [(le_div_iff₀' hmL_pos).mpr hle_tele]
  have hlower : U ^ (m + 1) / (((m + 1 : ℕ) : ℝ) * L) - L ^ m ≤
      ∑ a ∈ Finset.range (A + 1), (U - (a : ℝ) * L) ^ m := by
    have hge_tele : U ^ (m + 1) - (U - (A : ℝ) * L) ^ (m + 1) ≤
        ((m + 1 : ℕ) : ℝ) * L * ∑ a ∈ Finset.range A, (U - (a : ℝ) * L) ^ m := by
      rw [← htele, Finset.mul_sum]
      exact Finset.sum_le_sum fun a ha ↦ by
        have hs := (hstep _ (hx_nn a ha)).2; rwa [hadd a] at hs
    have hrem : (U - (A : ℝ) * L) ^ (m + 1) ≤ L ^ (m + 1) :=
      pow_le_pow_left₀ (by linarith) (by linarith) (m + 1)
    have hsum_le : (∑ a ∈ Finset.range A, (U - (a : ℝ) * L) ^ m) ≤
        ∑ a ∈ Finset.range (A + 1), (U - (a : ℝ) * L) ^ m := by
      rw [Finset.sum_range_succ]; exact le_add_of_nonneg_right (pow_nonneg (by linarith) _)
    have hdiv : (U ^ (m + 1) - L ^ (m + 1)) / (((m + 1 : ℕ) : ℝ) * L) ≤
        ∑ a ∈ Finset.range (A + 1), (U - (a : ℝ) * L) ^ m :=
      (div_le_iff₀' hmL_pos).mpr (by linarith [mul_le_mul_of_nonneg_left hsum_le hmL_pos.le])
    have hLm : L ^ (m + 1) / (((m + 1 : ℕ) : ℝ) * L) ≤ L ^ m := by
      rw [pow_succ, mul_div_mul_right _ _ hL.ne']
      exact div_le_self (pow_nonneg hL.le m) (by exact_mod_cast Nat.succ_pos m)
    rw [sub_div] at hdiv; linarith
  rw [abs_le]; exact ⟨by linarith [pow_nonneg hU m], by linarith [pow_nonneg hL.le m]⟩

private lemma reciprocalTail_pair_isLittleO_aux {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) :
    ∀ ε > 0, ∀ᶠ X : ℝ in Filter.atTop,
      |X * reciprocalTail ({p, q} : Finset ℕ) X -
        Real.log X / (Real.log (p : ℝ) * Real.log (q : ℝ))| ≤ ε * Real.log X := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq.one_lt
  have hp_pos : (0 : ℝ) < (p : ℝ) := zero_lt_one.trans hp1
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos hp1
  have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos hq1
  have hq_sub_pos : (0 : ℝ) < (q : ℝ) - 1 := sub_pos.mpr hq1
  set γ : ℝ := Real.logb (q : ℝ) (p : ℝ)
  set B : ℝ := ((p : ℝ) / ((p : ℝ) - 1)) * smoothReciprocalProd {q}
  intro ε hε; set ε' : ℝ := ε * ((q : ℝ) - 1) * Real.log (p : ℝ) / 4
  obtain ⟨N₀, hN₀⟩ := uniform_weyl_rpow_fract hq (irrational_logb_prime hq hp hpq.symm)
    ε' (by positivity)
  set U₀ : ℝ := max (max (Real.log (p : ℝ)) (((N₀ : ℝ) + 1) * Real.log (p : ℝ)))
    (max (4 / (ε * Real.log (q : ℝ))) (4 * B / ε))
  filter_upwards [Filter.eventually_ge_atTop (Real.exp (max U₀ 1))] with X hX
  have hX1 : 1 ≤ X := (Real.one_le_exp (zero_le_one.trans (le_max_right _ _))).trans hX
  have hX_pos : 0 < X := zero_lt_one.trans_le hX1
  have hlogX_ge_U₀ : U₀ ≤ Real.log X := (le_max_left _ _).trans <| by
    rw [← Real.log_exp (max U₀ 1)]; exact Real.log_le_log (Real.exp_pos _) hX
  set A : ℕ := ⌊Real.logb (p : ℝ) X⌋₊
  have hA_le : (A : ℝ) ≤ Real.log X / Real.log (p : ℝ) := by
    have h := Nat.floor_le (Real.logb_nonneg hp1 hX1); rwa [Real.logb] at h
  have hA_gt : Real.log X / Real.log (p : ℝ) < (A : ℝ) + 1 := by
    have h := Nat.lt_floor_add_one (Real.logb (p : ℝ) X); rwa [Real.logb] at h
  have hA1_ge_N₀ : N₀ ≤ A + 1 := by
    have h2 : (N₀ : ℝ) + 1 ≤ Real.log X / Real.log (p : ℝ) :=
      (le_div_iff₀ hlogp_pos).mpr (((le_max_right _ _).trans (le_max_left _ _)).trans hlogX_ge_U₀)
    have h3 : (N₀ : ℝ) ≤ ((A + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast h3
  set avg : ℝ := ((A + 1 : ℕ) : ℝ)⁻¹ *
      ∑ a ∈ Finset.range (A + 1), (q : ℝ) ^ Int.fract (Real.logb (q : ℝ) X - (a : ℝ) * γ)
  set rem : ℝ := X * (((p : ℝ) ^ (-(A : ℤ)) / ((p : ℝ) - 1)) * smoothReciprocalProd {q})
  have hXT : X * reciprocalTail ({p, q} : Finset ℕ) X =
      (((A + 1 : ℕ) : ℝ) / ((q : ℝ) - 1)) * avg + rem := by
    rw [mul_reciprocalTail_pair_eq hp hq hpq hX1, ← Finset.sum_div]
    dsimp only [avg, rem, A, γ]; congr 1
    rw [div_mul_eq_mul_div, mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))]
  have havg_err := hN₀ (A + 1) hA1_ge_N₀ (Real.logb (q : ℝ) X)
  have hsp_nn : 0 ≤ smoothReciprocalProd {q} :=
    (smoothReciprocalProd_pos fun r hr ↦ by rw [Finset.mem_singleton.mp hr]; exact hq).le
  have hrem_nn : 0 ≤ rem :=
    mul_nonneg hX_pos.le (mul_nonneg (div_nonneg (zpow_nonneg hp_pos.le _) (sub_pos.mpr hp1).le)
      hsp_nn)
  have hrem_le : rem ≤ B := by
    dsimp only [rem, B]; rw [← mul_assoc, ← mul_div_assoc]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_zpow_neg_floor_logb_le' hp hX1) (sub_pos.mpr hp1).le) hsp_nn
  set T1 : ℝ := (((A + 1 : ℕ) : ℝ) / ((q : ℝ) - 1)) * (avg - ((q : ℝ) - 1) / Real.log (q : ℝ))
  set T2 : ℝ := (((A + 1 : ℕ) : ℝ) - Real.log X / Real.log (p : ℝ)) / Real.log (q : ℝ)
  have hdecomp : X * reciprocalTail ({p, q} : Finset ℕ) X -
      Real.log X / (Real.log (p : ℝ) * Real.log (q : ℝ)) = T1 + T2 + rem := by
    rw [hXT]; dsimp only [T1, T2]
    field_simp [hq_sub_pos.ne', hlogp_pos.ne', hlogq_pos.ne']; ring
  have hA1_le_2 : ((A + 1 : ℕ) : ℝ) ≤ 2 * (Real.log X / Real.log (p : ℝ)) := by
    have : 1 ≤ Real.log X / Real.log (p : ℝ) :=
      (one_le_div hlogp_pos).mpr (((le_max_left _ _).trans (le_max_left _ _)).trans hlogX_ge_U₀)
    push_cast; linarith
  have ht1 : |T1| ≤ (ε / 2) * Real.log X := by
    dsimp only [T1]; rw [abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hq_sub_pos.le)]
    have hlogX_nn : 0 ≤ Real.log X := Real.log_nonneg hX1
    calc _ ≤ (2 * (Real.log X / Real.log (p : ℝ)) / ((q : ℝ) - 1)) * ε' :=
          mul_le_mul (div_le_div_of_nonneg_right hA1_le_2 hq_sub_pos.le) havg_err
            (abs_nonneg _) (div_nonneg (by positivity) hq_sub_pos.le)
      _ = (ε / 2) * Real.log X := by
          dsimp only [ε']; field_simp [hq_sub_pos.ne', hlogp_pos.ne']; ring
  have ht2 : |T2| ≤ (ε / 4) * Real.log X := by
    dsimp only [T2]; rw [abs_div, abs_of_pos hlogq_pos]
    have hdiff : |((A + 1 : ℕ) : ℝ) - Real.log X / Real.log (p : ℝ)| ≤ 1 := by
      push_cast; rw [abs_le]; constructor <;> linarith
    have hinv : 1 / Real.log (q : ℝ) ≤ (ε / 4) * Real.log X := by
      have h4 := (div_le_iff₀ (mul_pos hε hlogq_pos)).mp
        (((le_max_left _ _).trans (le_max_right _ _)).trans hlogX_ge_U₀)
      rw [div_le_iff₀ hlogq_pos]; linarith
    exact (div_le_div_of_nonneg_right hdiff hlogq_pos.le).trans hinv
  have ht3 : |rem| ≤ (ε / 4) * Real.log X := by
    rw [abs_of_nonneg hrem_nn]
    linarith [(div_le_iff₀ hε).mp (((le_max_right _ _).trans (le_max_right _ _)).trans hlogX_ge_U₀)]
  rw [hdecomp]
  linarith [(abs_add_le (T1 + T2) rem).trans (add_le_add (abs_add_le T1 T2) le_rfl)]

private lemma reciprocalTail_ind_aux :
    ∀ n : ℕ, ∀ S : Finset ℕ, S.card = n + 2 → (∀ p ∈ S, p.Prime) →
      ∀ ε > 0, ∀ᶠ X : ℝ in Filter.atTop,
        |X * reciprocalTail S X -
          (Real.log X) ^ (n + 1) /
            ((((n + 1).factorial : ℝ) * ∏ p ∈ S, Real.log (p : ℝ)))| ≤
          ε * (Real.log X) ^ (n + 1) := by
  intro n; induction n with
  | zero =>
    intro S hcard hS ε hε; obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp hcard
    filter_upwards [reciprocalTail_pair_isLittleO_aux (hS p (Finset.mem_insert_self p {q}))
      (hS q (Finset.mem_insert_of_mem (Finset.mem_singleton_self q))) hpq ε hε] with X hX
    simpa [Finset.prod_pair hpq] using hX
  | succ k ih =>
    intro S hcard hS ε hε
    obtain ⟨p, hpS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    have hp : p.Prime := hS p hpS; have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    have hp_pos : (0 : ℝ) < (p : ℝ) := zero_lt_one.trans hp1
    set L : ℝ := Real.log (p : ℝ); have hL_pos : 0 < L := Real.log_pos hp1
    let S' : Finset ℕ := S.erase p
    have hS'_card : S'.card = k + 2 := by rw [Finset.card_erase_of_mem hpS, hcard]; omega
    have hS'_prime : ∀ q ∈ S', q.Prime := fun q hq ↦ hS q (Finset.mem_of_mem_erase hq)
    set cS' : ℝ := (((k + 1).factorial : ℝ) * ∏ q ∈ S', Real.log (q : ℝ))⁻¹
    have hprod_S : (∏ q ∈ S, Real.log (q : ℝ)) = L * ∏ q ∈ S', Real.log (q : ℝ) := by
      rw [← Finset.mul_prod_erase S _ hpS]
    have hprod_S'_pos : 0 < ∏ q ∈ S', Real.log (q : ℝ) :=
      Finset.prod_pos fun q hq ↦ Real.log_pos (by exact_mod_cast (hS'_prime q hq).one_lt)
    have hcS'_pos : 0 < cS' := by dsimp only [cS']; positivity
    have hcS_rel : ((((k + 2).factorial : ℝ) * ∏ q ∈ S, Real.log (q : ℝ)))⁻¹ =
        cS' / (((k + 2 : ℕ) : ℝ) * L) := by
      dsimp only [cS']
      rw [hprod_S, Nat.factorial_succ, Nat.cast_mul, div_eq_mul_inv, mul_inv, mul_inv, mul_inv]
      ring
    set δ : ℝ := ε * (((k + 2 : ℕ) : ℝ) * L) / 4; have hδ_pos : 0 < δ := by positivity
    obtain ⟨Y₁, hY₁⟩ := Filter.eventually_atTop.mp (ih S' hS'_card hS'_prime δ hδ_pos)
    set Y₀ : ℝ := max Y₁ (Real.exp 1)
    have hY₀_ge1 : 1 ≤ Y₀ := (Real.one_le_exp zero_le_one).trans (le_max_right _ _)
    have hlogY₀_ge1 : 1 ≤ Real.log Y₀ := by
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (le_max_right _ _)
    have hY_big : ∀ Y : ℝ, Y₀ ≤ Y →
        |Y * reciprocalTail S' Y - cS' * (Real.log Y) ^ (k + 1)| ≤
          δ * (Real.log Y) ^ (k + 1) := fun Y hY ↦ by
      simpa only [cS', div_eq_mul_inv, mul_comm ((Real.log Y) ^ (k + 1))] using
        hY₁ Y ((le_max_left _ _).trans hY)
    set M_Y : ℝ := Y₀ * smoothReciprocalProd S' + cS' * (Real.log Y₀) ^ (k + 1)
    have hM_Y_nn : 0 ≤ M_Y := add_nonneg
      (mul_nonneg (zero_le_one.trans hY₀_ge1) (smoothReciprocalProd_pos hS'_prime).le)
      (mul_nonneg hcS'_pos.le (pow_nonneg (zero_le_one.trans hlogY₀_ge1) _))
    have hY_small : ∀ Y : ℝ, 1 ≤ Y → Y < Y₀ →
        |Y * reciprocalTail S' Y - cS' * (Real.log Y) ^ (k + 1)| ≤ M_Y := fun Y hY1 hYlt ↦ by
      have h1 := mul_nonneg (zero_le_one.trans hY1) (reciprocalTail_nonneg S' Y)
      have h2 := mul_le_mul hYlt.le (reciprocalTail_le_smoothReciprocalProd hS'_prime Y)
        (reciprocalTail_nonneg _ _) (zero_le_one.trans hY₀_ge1)
      have h3 := mul_nonneg hcS'_pos.le (pow_nonneg (Real.log_nonneg hY1) (k + 1))
      have h4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.log_nonneg hY1)
        (Real.log_le_log (zero_lt_one.trans_le hY1) hYlt.le) (k + 1)) hcS'_pos.le
      rw [abs_le]; constructor <;> linarith
    set K₀ : ℕ := ⌊Real.log Y₀ / L⌋₊ + 1
    set B : ℝ := ((p : ℝ) / ((p : ℝ) - 1)) * smoothReciprocalProd S'
    have hB_pos : 0 < B := mul_pos (div_pos hp_pos (sub_pos.mpr hp1))
      (smoothReciprocalProd_pos hS'_prime)
    set C_err : ℝ := (δ + cS') + ((K₀ : ℝ) * M_Y + (δ + cS') * L ^ (k + 1) + B)
    set U₀ : ℝ := max 1 (4 * C_err / ε)
    filter_upwards [Filter.eventually_ge_atTop (Real.exp U₀)] with X hX
    have hX1 : 1 ≤ X := (Real.one_le_exp (zero_le_one.trans (le_max_left _ _))).trans hX
    have hX_pos : 0 < X := zero_lt_one.trans_le hX1
    set U : ℝ := Real.log X
    have hU_ge : U₀ ≤ U := by rw [← Real.log_exp U₀]; exact Real.log_le_log (Real.exp_pos _) hX
    have hU_ge1 : 1 ≤ U := (le_max_left _ _).trans hU_ge
    have hU_pos : 0 < U := zero_lt_one.trans_le hU_ge1
    set A : ℕ := ⌊Real.logb (p : ℝ) X⌋₊
    have hAL_le : (A : ℝ) * L ≤ U :=
      (le_div_iff₀ hL_pos).mp (Nat.floor_le (div_nonneg hU_pos.le hL_pos.le))
    have hrec := reciprocalTail_recursion hS hpS hX1; dsimp only at hrec
    set rem : ℝ := X * (((p : ℝ) ^ (-(A : ℤ)) / ((p : ℝ) - 1)) * smoothReciprocalProd S')
    have hrem_nn : 0 ≤ rem := mul_nonneg hX_pos.le
      (mul_nonneg (div_nonneg (zpow_nonneg hp_pos.le _) (sub_pos.mpr hp1).le)
        (smoothReciprocalProd_pos hS'_prime).le)
    have hrem_le : rem ≤ B := by
      dsimp only [rem, B]; rw [← mul_assoc, ← mul_div_assoc]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (mul_zpow_neg_floor_logb_le' hp hX1) (sub_pos.mpr hp1).le)
        (smoothReciprocalProd_pos hS'_prime).le
    have hlog_div : ∀ a ∈ Finset.range (A + 1), Real.log (X / (p : ℝ) ^ a) = U - (a : ℝ) * L :=
      fun a _ ↦ by rw [Real.log_div hX_pos.ne' (pow_ne_zero a hp_pos.ne'), Real.log_pow]
    set T1 : ℝ := ∑ a ∈ Finset.range (A + 1),
      ((X / (p : ℝ) ^ a) * reciprocalTail S' (X / (p : ℝ) ^ a) -
        cS' * (U - (a : ℝ) * L) ^ (k + 1))
    set T2 : ℝ := cS' * ((∑ a ∈ Finset.range (A + 1), (U - (a : ℝ) * L) ^ (k + 1)) -
      U ^ (k + 2) / (((k + 2 : ℕ) : ℝ) * L))
    have hdecomp : X * reciprocalTail S X -
        U ^ (k + 2) / ((((k + 2).factorial : ℝ) * ∏ q ∈ S, Real.log (q : ℝ))) =
        T1 + T2 + rem := by
      have hterm_eq : ∀ a ∈ Finset.range (A + 1),
          X * (((p : ℝ) ^ a)⁻¹ * reciprocalTail S' (X / (p : ℝ) ^ a)) =
            (X / (p : ℝ) ^ a) * reciprocalTail S' (X / (p : ℝ) ^ a) := fun _ _ ↦ by
        rw [div_eq_mul_inv, mul_assoc]
      have hmain : U ^ (k + 2) / ((((k + 2).factorial : ℝ) * ∏ q ∈ S, Real.log (q : ℝ))) =
          cS' * (U ^ (k + 2) / (((k + 2 : ℕ) : ℝ) * L)) := by rw [div_eq_mul_inv, hcS_rel]; ring
      dsimp only [T1, T2]
      rw [hrec, mul_add, Finset.mul_sum, Finset.sum_congr rfl hterm_eq, hmain,
        Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
    let smallSet : Finset ℕ := (Finset.range (A + 1)).filter fun a ↦ X / (p : ℝ) ^ a < Y₀
    have hsmall_card : smallSet.card ≤ K₀ := by
      have hsub : smallSet ⊆ (Finset.range K₀).image (fun j : ℕ ↦ A - j) := fun a ha ↦ by
        rw [Finset.mem_filter, Finset.mem_range] at ha
        have ha_le : a ≤ A := Nat.lt_succ_iff.mp ha.1
        have hY1 : 1 ≤ X / (p : ℝ) ^ a :=
          (one_le_div (pow_pos hp_pos a)).mpr (prime_pow_le_of_le_floor_logb' hp hX1 ha_le)
        have hlog_lt : U - (a : ℝ) * L < Real.log Y₀ := by
          rw [← hlog_div a (Finset.mem_range.mpr ha.1)]
          exact Real.log_lt_log (zero_lt_one.trans_le hY1) ha.2
        have hdiff_le : A - a ≤ ⌊Real.log Y₀ / L⌋₊ :=
          Nat.le_floor ((lt_div_iff₀ hL_pos).mpr (by rw [Nat.cast_sub ha_le, sub_mul]; linarith)).le
        exact Finset.mem_image.mpr ⟨A - a, Finset.mem_range.mpr (by omega), Nat.sub_sub_self ha_le⟩
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq (Finset.card_range K₀))
    have hsum1 : |T1| ≤
        δ * (∑ a ∈ Finset.range (A + 1), (U - (a : ℝ) * L) ^ (k + 1)) + (K₀ : ℝ) * M_Y := by
      dsimp only [T1]
      calc |∑ a ∈ Finset.range (A + 1), _|
          ≤ ∑ a ∈ Finset.range (A + 1), |_| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ a ∈ Finset.range (A + 1),
              (δ * (U - (a : ℝ) * L) ^ (k + 1) + if X / (p : ℝ) ^ a < Y₀ then M_Y else 0) :=
            Finset.sum_le_sum fun a ha ↦ by
              have hY1 : 1 ≤ X / (p : ℝ) ^ a := (one_le_div (pow_pos hp_pos a)).mpr
                (prime_pow_le_of_le_floor_logb' hp hX1
                  (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)))
              have hlog_eq := hlog_div a ha
              have hUaL_nn : 0 ≤ U - (a : ℝ) * L := by rw [← hlog_eq]; exact Real.log_nonneg hY1
              split_ifs with hlt
              · have h1 := hY_small _ hY1 hlt; rw [hlog_eq] at h1
                linarith [mul_nonneg hδ_pos.le (pow_nonneg hUaL_nn (k + 1))]
              · have h1 := hY_big _ (not_lt.mp hlt); rw [hlog_eq] at h1; linarith
        _ = δ * (∑ a ∈ Finset.range (A + 1), (U - (a : ℝ) * L) ^ (k + 1)) +
              (smallSet.card : ℝ) * M_Y := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite, Finset.sum_const_zero,
              add_zero, Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hsmall_card) hM_Y_nn]
    have hriem := riemann_sum_pow_error hL_pos hU_pos.le (k + 1)
    change |∑ a ∈ Finset.range (A + 1), (U - (a : ℝ) * L) ^ (k + 1) -
        U ^ (k + 2) / (((k + 2 : ℕ) : ℝ) * L)| ≤ U ^ (k + 1) + L ^ (k + 1) at hriem
    have hriem_upper : (∑ a ∈ Finset.range (A + 1), (U - (a : ℝ) * L) ^ (k + 1)) ≤
        U ^ (k + 2) / (((k + 2 : ℕ) : ℝ) * L) + U ^ (k + 1) + L ^ (k + 1) := by
      linarith [(abs_le.mp hriem).2]
    have hδ_main : δ * (U ^ (k + 2) / (((k + 2 : ℕ) : ℝ) * L)) = (ε / 4) * U ^ (k + 2) := by
      dsimp only [δ]; field_simp [hL_pos.ne']
    have hterm2 : |T2| ≤ cS' * (U ^ (k + 1) + L ^ (k + 1)) := by
      dsimp only [T2]; rw [abs_mul, abs_of_pos hcS'_pos]
      exact mul_le_mul_of_nonneg_left hriem hcS'_pos.le
    have hCerr_bound : (δ + cS') * U ^ (k + 1) +
        ((K₀ : ℝ) * M_Y + (δ + cS') * L ^ (k + 1) + B) ≤ (ε / 4) * U ^ (k + 2) := by
      have hU_pow : (1 : ℝ) ≤ U ^ (k + 1) := one_le_pow₀ hU_ge1
      have hnn : 0 ≤ (K₀ : ℝ) * M_Y + (δ + cS') * L ^ (k + 1) + B := by
        have := mul_nonneg (Nat.cast_nonneg K₀) hM_Y_nn
        have := mul_nonneg (add_pos hδ_pos hcS'_pos).le (pow_nonneg hL_pos.le (k + 1)); linarith
      have h2 : C_err ≤ (ε / 4) * U := by
        linarith [(div_le_iff₀ hε).mp ((le_max_right _ _).trans hU_ge)]
      have h3 : C_err * U ^ (k + 1) ≤ (ε / 4) * U ^ (k + 2) := by
        have hmul := mul_le_mul_of_nonneg_right h2 (pow_nonneg hU_pos.le (k + 1))
        rw [mul_assoc, show U * U ^ (k + 1) = U ^ (k + 2) by ring] at hmul; exact hmul
      dsimp only [C_err] at h3; nlinarith
    change |X * reciprocalTail S X -
        U ^ (k + 2) / ((((k + 2).factorial : ℝ) * ∏ q ∈ S, Real.log (q : ℝ)))| ≤ ε * U ^ (k + 2)
    rw [hdecomp]
    have htri : |T1 + T2 + rem| ≤ |T1| + |T2| + |rem| :=
      (abs_add_le (T1 + T2) rem).trans (add_le_add (abs_add_le T1 T2) le_rfl)
    have hsum1' := mul_le_mul_of_nonneg_left hriem_upper hδ_pos.le
    have hεU : 0 ≤ ε * U ^ (k + 2) := mul_nonneg hε.le (pow_nonneg hU_pos.le _)
    rw [abs_of_nonneg hrem_nn] at htri; linarith

/-- Sharp asymptotic for the reciprocal tail of $S$-smooth numbers: for every finite set of
distinct primes `S` with `2 ≤ S.card`,
$$T_S(X) - \frac{(\log X)^{|S|-1}}{(|S|-1)!\,X \prod_{p \in S} \log p}
  = o_S\!\left(\frac{(\log X)^{|S|-1}}{X}\right)$$
as $X \to \infty$. -/
theorem reciprocalTail_isLittleO {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (hcard : 2 ≤ S.card) :
    (fun X : ℝ ↦
      reciprocalTail S X -
        (Real.log X) ^ (S.card - 1) /
          (((S.card - 1).factorial : ℝ) * X * ∏ p ∈ S, Real.log (p : ℝ)))
      =o[Filter.atTop]
    fun X : ℝ ↦ (Real.log X) ^ (S.card - 1) / X := by
  rw [Asymptotics.isLittleO_iff]; intro ε hε
  set n : ℕ := S.card - 2; have hn_card : S.card = n + 2 := by omega
  have hn1 : S.card - 1 = n + 1 := by omega
  filter_upwards [reciprocalTail_ind_aux n S hn_card hS ε hε,
    Filter.eventually_ge_atTop (Real.exp 1)] with X hX_err hX_e
  have hX1 : 1 ≤ X := (Real.one_le_exp zero_le_one).trans hX_e
  have hX_pos : 0 < X := zero_lt_one.trans_le hX1
  rw [hn1, Real.norm_eq_abs,
    Real.norm_of_nonneg (div_nonneg (pow_nonneg (Real.log_nonneg hX1) _) hX_pos.le)]
  have hmul : X * reciprocalTail S X -
      (Real.log X) ^ (n + 1) / (((n + 1).factorial : ℝ) * ∏ p ∈ S, Real.log (p : ℝ)) =
      X * (reciprocalTail S X -
        (Real.log X) ^ (n + 1) / (((n + 1).factorial : ℝ) * X * ∏ p ∈ S, Real.log (p : ℝ))) := by
    rw [mul_sub]; congr 1; field_simp [hX_pos.ne']
  rw [hmul, abs_mul, abs_of_pos hX_pos] at hX_err
  rw [← mul_div_assoc]; exact (le_div_iff₀' hX_pos).mpr hX_err

end RepairedAsymptotic

end Papers.arxiv_2604_15515
