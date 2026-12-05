module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seonbin Kim, "Polychromatic blocks and
   explicit lower bounds for multicolour van der Waerden numbers", arXiv:2610.32000v1,
   https://arxiv.org/abs/2610.32000v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_32000.CubicWeil
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Int.Interval
public import Mathlib.NumberTheory.DirichletCharacter.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.NumberTheory.DirichletCharacter.GaussSum

/-!
# Sharp Pólya–Vinogradov and Burgess Character Sum Bounds

Analytic character-sum bounds for the cubic-block criterion in Seonbin Kim, *Polychromatic blocks
and explicit lower bounds for multicolour van der Waerden numbers*:
1. Sharp Pólya–Vinogradov bound `< \sqrt{q}\log q` for primes $q \ge 7$ and nontrivial $\chi$.
2. Burgess short-interval bound `o(H)` for cubic characters when $H \ge q^{1/4+\delta}$.

## Main declarations
- `Papers.«arxiv-2610.32000».norm_sum_Ioc_mulChar_lt_sqrt_mul_log`,
  `Papers.«arxiv-2610.32000».norm_sum_Ico_mulChar_lt_sqrt_mul_log`,
  `Papers.«arxiv-2610.32000».norm_sum_fin_mulChar_lt_sqrt_mul_log`
- `Papers.«arxiv-2610.32000».burgessMult`, `Papers.«arxiv-2610.32000».burgessMult_def`,
  `Papers.«arxiv-2610.32000».sum_burgessMult_eq`,
  `Papers.«arxiv-2610.32000».sum_sq_burgessMult_le`
- `Papers.«arxiv-2610.32000».burgess_cubic_short_interval`,
  `Papers.«arxiv-2610.32000».burgess_cubic_fin`

## Source correspondence
`main.tex` (`\label{prop:cubic}`, part (a)).
-/

@[expose] public section

open Filter Finset
open scoped BigOperators Topology

namespace Papers.arxiv_2610_32000

section PolyaVinogradovSharp

private lemma norm_mulChar_le_one {q : ℕ} [NeZero q] (ψ : MulChar (ZMod q) ℂ) (y : ZMod q) :
    ‖ψ y‖ ≤ 1 := by
  by_cases hy : IsUnit y
  · exact (Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow, ← hy.unit_spec,
      ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one])
      Fintype.card_ne_zero).le
  · simp [MulChar.map_nonunit ψ hy]

private lemma norm_sum_Ioc_stdAddChar_le_inv_sin {d : ℕ} [NeZero d] {a : ℕ}
    (ha1 : 1 ≤ a) (had : a ≤ d - 1) (A B : ℤ) :
    ‖∑ n ∈ Ioc A B, ZMod.stdAddChar ((n : ZMod d) * (a : ZMod d))‖ ≤
      (Real.sin (Real.pi * a / d))⁻¹ := by
  let e := @ZMod.stdAddChar d; have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hsin : 0 < Real.sin (Real.pi * a / d) := Real.sin_pos_of_pos_of_lt_pi (by positivity)
    (by rw [div_lt_iff₀ hd_pos]; have : (a : ℝ) < d := by exact_mod_cast (by omega : a < d)
        nlinarith [Real.pi_pos])
  by_cases hAB : B ≤ A
  · rw [Ioc_eq_empty_of_le hAB, sum_empty, norm_zero]; positivity
  · push Not at hAB
    have hre : ∑ n ∈ Ioc A B, e ((n : ZMod d) * a) = e (((A + 1 : ℤ) : ZMod d) * a) *
        ∑ k ∈ range (B - A).toNat, (e (a : ZMod d)) ^ k := by
      rw [mul_sum]; symm; refine sum_nbij (fun k : ℕ ↦ A + 1 + (k : ℤ))
        (fun _ hk ↦ by simp only [mem_range] at hk; simp only [mem_Ioc]; omega)
        (fun _ _ _ _ h ↦ by dsimp at h; omega) (fun n hn ↦ by
          simp only [mem_coe, mem_Ioc] at hn
          exact ⟨(n - (A + 1)).toNat, by simp; omega, by dsimp; omega⟩)
        fun k _ ↦ by rw [show (((A + 1 + (k : ℤ) : ℤ) : ZMod d) * a) =
          ((A + 1 : ℤ) : ZMod d) * a + k • a by rw [nsmul_eq_mul]; push_cast; ring,
          AddChar.map_add_eq_mul, AddChar.map_nsmul_eq_pow]
    have hea : e (a : ZMod d) ≠ 1 := fun h1 ↦ by
      rw [← e.map_zero_eq_one] at h1
      have := Nat.le_of_dvd (by omega)
        ((ZMod.natCast_eq_zero_iff a d).mp (ZMod.injective_stdAddChar h1)); omega
    have hden : ‖e (a : ZMod d) - 1‖ = 2 * Real.sin (Real.pi * a / d) := by
      let α : ℝ := Real.pi * a / d
      have ha := Complex.exp_mul_I (α : ℂ); have hb := Complex.exp_mul_I (-(α : ℂ))
      rw [Complex.cos_neg, Complex.sin_neg] at hb
      have hfac : e (a : ZMod d) - 1 =
          Complex.exp ((α : ℂ) * Complex.I) * (2 * (Real.sin α : ℂ) * Complex.I) := by
        rw [← Int.cast_natCast a, ZMod.stdAddChar_coe, show 2 * (Real.sin α : ℂ) * Complex.I =
            Complex.exp ((α : ℂ) * Complex.I) - Complex.exp (-(α : ℂ) * Complex.I) by
          rw [ha, hb, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring, mul_sub,
          ← Complex.exp_add, ← Complex.exp_add,
          show (α : ℂ) * Complex.I + -(α : ℂ) * Complex.I = 0 by ring, Complex.exp_zero]
        congr 2; simp only [α]; push_cast; ring
      rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul,
        Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
        abs_of_pos hsin]
    have hnrm (x : ZMod d) : ‖e x‖ = 1 := by rw [ZMod.stdAddChar_apply]; exact Circle.norm_coe _
    rw [hre, norm_mul, hnrm, one_mul, geom_sum_eq hea, norm_div, hden]
    exact (div_le_div_of_nonneg_right ((norm_sub_le _ _).trans_eq (by
      rw [norm_pow, hnrm, one_pow, norm_one, one_add_one_eq_two])) (by positivity)).trans_eq
      (by field_simp)

private lemma sum_Icc_inv_le_one_add_log {M : ℕ} (hM : 1 ≤ M) :
    ∑ a ∈ Icc 1 M, (a : ℝ)⁻¹ ≤ 1 + Real.log M := by
  induction M with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk; · simp
    · rw [sum_Icc_succ_top (by omega)]
      have hkp : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
      have hk1p : (0 : ℝ) < (k + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
      have hlog := Real.log_le_sub_one_of_pos (div_pos hkp hk1p)
      rw [Real.log_div hkp.ne' hk1p.ne'] at hlog
      linarith [ih (by omega), show (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -(((k + 1 : ℕ) : ℝ)⁻¹) by
        push_cast; field_simp; ring]

private lemma three_div_pi_mul_le_sin {x : ℝ} (hx0 : 0 ≤ x) (hx6 : x ≤ Real.pi / 6) :
    3 / Real.pi * x ≤ Real.sin x := by
  let t : ℝ := 6 * x / Real.pi
  have hc := strictConcaveOn_sin_Icc.concaveOn.2 (⟨le_rfl, Real.pi_pos.le⟩ : (0 : ℝ) ∈ Set.Icc 0 _)
    (⟨by positivity, by linarith [Real.pi_pos]⟩ : Real.pi / 6 ∈ Set.Icc 0 Real.pi)
    (sub_nonneg.mpr ((div_le_one Real.pi_pos).mpr (by linarith)))
    (by positivity [Real.pi_pos]) (by ring : (1 - t) + t = 1)
  rw [show (1 - t) • (0 : ℝ) + t • (Real.pi / 6) = x by
      simp only [smul_eq_mul, mul_zero, zero_add, t]; field_simp [Real.pi_ne_zero],
    smul_eq_mul, smul_eq_mul, Real.sin_zero, mul_zero, zero_add, Real.sin_pi_div_six] at hc
  linarith [show t * (1 / 2 : ℝ) = 3 / Real.pi * x by
    simp only [t]; field_simp [Real.pi_ne_zero]; ring]

private lemma sum_Icc_inv_sin_lt_mul_log {q : ℕ} [Fact q.Prime] (hq : 7 ≤ q) :
    ∑ a ∈ Icc 1 (q - 1), (Real.sin (Real.pi * a / q))⁻¹ < (q : ℝ) * Real.log q := by
  let f : ℕ → ℝ := fun a ↦ (Real.sin (Real.pi * a / q))⁻¹; let m := q / 6
  have hq_prime : q.Prime := Fact.out; have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hodd : q % 2 = 1 := hq_prime.eq_two_or_odd.resolve_left (by omega)
  have hm1 : 1 ≤ m := by omega
  have hsym : ∑ a ∈ Icc (q / 2 + 1) (q - 1), f a = ∑ b ∈ Icc 1 (q / 2), f b := sum_nbij (q - ·)
    (fun _ ha ↦ by simp only [mem_Icc] at ha ⊢; omega)
    (fun _ h₁ _ h₂ h ↦ by simp only [mem_coe, mem_Icc] at h₁ h₂; dsimp at h; omega)
    (fun b hb ↦ by
      simp only [mem_coe, mem_Icc] at hb; exact ⟨q - b, by simp; omega, by dsimp; omega⟩)
    fun a ha ↦ by simp only [mem_Icc] at ha; simp only [f, show Real.pi * ((q - a : ℕ) : ℝ) / q =
      Real.pi - Real.pi * a / q by rw [Nat.cast_sub (by omega)]; field_simp, Real.sin_pi_sub]
  have hlow : ∑ a ∈ Icc 1 m, f a ≤ ((q : ℝ) / 3) * ∑ a ∈ Icc 1 m, (a : ℝ)⁻¹ := by
    rw [mul_sum]; refine sum_le_sum fun a ha ↦ ?_; simp only [mem_Icc] at ha
    have : (0 : ℝ) < a := Nat.cast_pos.mpr ha.1
    have : (6 : ℝ) * a ≤ q := by exact_mod_cast (by omega : 6 * a ≤ q)
    have hsin : 3 * (a : ℝ) / q ≤ Real.sin (Real.pi * a / q) := by
      linarith [three_div_pi_mul_le_sin (x := Real.pi * a / q) (by positivity)
        (by rw [div_le_div_iff₀ hq_pos (by norm_num)]; nlinarith [Real.pi_pos]),
        show 3 / Real.pi * (Real.pi * a / q) = 3 * (a : ℝ) / q by field_simp [Real.pi_ne_zero]]
    exact (inv_anti₀ (by positivity : 0 < 3 * (a : ℝ) / q) hsin).trans_eq (by rw [inv_div]; ring)
  have hmid : ∑ a ∈ Icc (m + 1) (q / 2), f a ≤ 2 * ((q / 2 - m : ℕ) : ℝ) := by
    refine (sum_le_sum (g := fun _ ↦ (2 : ℝ)) fun a ha ↦ ?_).trans_eq (by
      simp [sum_const, Nat.card_Icc, show q / 2 + 1 - (m + 1) = q / 2 - m by omega]; ring)
    simp only [mem_Icc] at ha
    have : (q : ℝ) ≤ 6 * a := by exact_mod_cast (by omega : q ≤ 6 * a)
    have : (2 : ℝ) * a ≤ q := by exact_mod_cast (by omega : 2 * a ≤ q)
    have hsin := Real.sin_le_sin_of_le_of_le_pi_div_two (x := Real.pi / 6) (y := Real.pi * a / q)
      (by linarith [Real.pi_pos]) (by rw [div_le_div_iff₀ hq_pos two_pos]; nlinarith [Real.pi_pos])
      (by rw [div_le_div_iff₀ (by norm_num) hq_pos]; nlinarith [Real.pi_pos])
    rw [Real.sin_pi_div_six] at hsin; exact (inv_anti₀ (by norm_num) hsin).trans_eq (by norm_num)
  have hmain : ∑ a ∈ Icc 1 (q - 1), f a ≤
      2 * (((q : ℝ) / 3) * ∑ a ∈ Icc 1 m, (a : ℝ)⁻¹ + 2 * ((q / 2 - m : ℕ) : ℝ)) := by
    rw [show Icc 1 (q - 1) = Icc 1 (q / 2) ∪ Icc (q / 2 + 1) (q - 1) by ext; simp; omega,
      sum_union (disjoint_left.mpr fun _ ↦ by simp; omega), hsym,
      show Icc 1 (q / 2) = Icc 1 m ∪ Icc (m + 1) (q / 2) by ext; simp; omega,
      sum_union (disjoint_left.mpr fun _ ↦ by simp; omega)]; linarith
  have hlog2 := Real.log_two_gt_d9; have hlog3 := Real.log_three_gt_d9
  have hlog5 := Real.log_five_gt_d9
  by_cases hq17 : q < 17
  · rcases (by omega : q = 7 ∨ q = 8 ∨ q = 9 ∨ q = 10 ∨ q = 11 ∨ q = 12 ∨ q = 13 ∨
        q = 14 ∨ q = 15 ∨ q = 16) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h67 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6 / 7)
      rw [Real.log_div (by norm_num) (by norm_num), show (6 : ℝ) = 2 * 3 by norm_num,
        Real.log_mul two_ne_zero (by norm_num)] at h67
      dsimp only [f] at hmain; rw [show m = 1 from rfl] at hmain; norm_num at hmain ⊢; linarith
    all_goals try exact absurd hq_prime (by decide)
    · have h10 := Real.log_le_log (by norm_num) (by norm_num : (10 : ℝ) ≤ 11)
      rw [Real.log_ten_eq] at h10; dsimp only [f] at hmain
      rw [show m = 1 from rfl] at hmain; norm_num at hmain ⊢; linarith
    · have hs2 : ∑ a ∈ Icc (1 : ℕ) 2, (a : ℝ)⁻¹ = 3 / 2 := by
        rw [sum_Icc_succ_top (by norm_num), Icc_self, sum_singleton]; norm_num
      have h12 := Real.log_le_log (by norm_num) (by norm_num : (12 : ℝ) ≤ 13)
      rw [show (12 : ℝ) = 2 * (2 * 3) by norm_num, Real.log_mul two_ne_zero (by norm_num),
        Real.log_mul two_ne_zero (by norm_num)] at h12
      dsimp only [f] at hmain; rw [show m = 2 from rfl, hs2] at hmain; norm_num at hmain ⊢; linarith
  · push Not at hq17
    have hlog_m := Real.log_le_log (Nat.cast_pos.mpr hm1) (by
      rw [le_div_iff₀ (by norm_num)]; exact_mod_cast (by omega : m * 6 ≤ q) : (m : ℝ) ≤ q / 6)
    rw [Real.log_div hq_pos.ne' (by norm_num), show (6 : ℝ) = 2 * 3 by norm_num,
      Real.log_mul two_ne_zero (by norm_num)] at hlog_m
    have hgap : ((q / 2 - m : ℕ) : ℝ) ≤ ((q : ℝ) + 1) / 3 := by
      rw [le_div_iff₀ (by norm_num)]; exact_mod_cast (by omega : (q / 2 - m) * 3 ≤ q + 1)
    have hlog16 := Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 16 ≤ q) :
      (16 : ℝ) ≤ q)
    rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, Real.log_pow] at hlog16; norm_num at hlog16
    have hsum_m := sum_Icc_inv_le_one_add_log hm1; have : (17 : ℝ) ≤ q := by exact_mod_cast hq17
    nlinarith [show 0.1 < Real.log q / 3 + 2 / 3 * (Real.log 2 + Real.log 3) - 2 by linarith]

/-- **Sharp Pólya–Vinogradov inequality** for nontrivial characters modulo a prime $q \ge 7$:
for all $A, B \in \mathbb{Z}$, $\left\|\sum_{A < n \le B} \chi(n)\right\| < \sqrt{q}\,\log q$. -/
theorem norm_sum_Ioc_mulChar_lt_sqrt_mul_log {q : ℕ} [Fact q.Prime] (hq : 7 ≤ q)
    {χ : MulChar (ZMod q) ℂ} (hχ : χ ≠ 1) (A B : ℤ) :
    ‖∑ n ∈ Ioc A B, χ (n : ZMod q)‖ < Real.sqrt q * Real.log q := by
  have hq_prime : q.Prime := Fact.out; have _ : NeZero q := ⟨hq_prime.ne_zero⟩
  have hprim : DirichletCharacter.IsPrimitive (χ : DirichletCharacter ℂ q) := by
    rw [DirichletCharacter.isPrimitive_def]
    rcases hq_prime.eq_one_or_self_of_dvd (DirichletCharacter.conductor χ)
        (DirichletCharacter.conductor_dvd_level χ) with h1 | hq'
    exacts [absurd (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h1) hχ, hq']
  let e : AddChar (ZMod q) ℂ := ZMod.stdAddChar; let G := gaussSum (χ⁻¹ : DirichletCharacter ℂ q) e
  have hg_norm : ‖G‖ = Real.sqrt q := hprim.inv.norm_gaussSum (ZMod.isPrimitive_stdAddChar q)
  have hident : (∑ n ∈ Ioc A B, χ (n : ZMod q)) * G = ∑ a ∈ Icc 1 (q - 1),
      χ⁻¹ (a : ZMod q) * ∑ n ∈ Ioc A B, e ((n : ZMod q) * (a : ZMod q)) := by
    have hpt (n : ℤ) : χ (n : ZMod q) * G = ∑ x : ZMod q, χ⁻¹ x * e ((n : ZMod q) * x) := by
      have hgs := gaussSum_mulShift_of_isPrimitive e hprim.inv (n : ZMod q)
      rw [inv_inv] at hgs; simpa [G, gaussSum, AddChar.mulShift_apply] using hgs.symm
    rw [sum_mul]; simp_rw [hpt]; rw [sum_comm]
    have h1 : (∑ x : ZMod q, ∑ n ∈ Ioc A B, χ⁻¹ x * e ((n : ZMod q) * x)) =
        ∑ a ∈ range q, χ⁻¹ (a : ZMod q) * ∑ n ∈ Ioc A B, e ((n : ZMod q) * (a : ZMod q)) := by
      simp_rw [← mul_sum]; exact sum_nbij ZMod.val (fun x _ ↦ mem_range.mpr (ZMod.val_lt x))
        (fun _ _ _ _ h ↦ ZMod.val_injective q h) (fun a ha ↦ ⟨(a : ZMod q),
          mem_coe.mpr (mem_univ _), ZMod.val_natCast_of_lt (mem_range.mp (mem_coe.mp ha))⟩)
        fun x _ ↦ by rw [ZMod.natCast_zmod_val]
    rw [h1, show range q = insert 0 (Icc 1 (q - 1)) by ext; simp; omega, sum_insert (by simp),
      Nat.cast_zero, DirichletCharacter.map_zero' χ⁻¹ (by omega), zero_mul, zero_add]
  refine lt_of_mul_lt_mul_right ?_ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hq_prime.pos)).le
  calc ‖∑ n ∈ Ioc A B, χ (n : ZMod q)‖ * Real.sqrt q
    _ = ‖∑ a ∈ Icc 1 (q - 1), χ⁻¹ (a : ZMod q) * ∑ n ∈ Ioc A B, e ((n : ZMod q) * a)‖ := by
        rw [← hg_norm, ← norm_mul, hident]
    _ ≤ ∑ a ∈ Icc 1 (q - 1), (Real.sin (Real.pi * a / q))⁻¹ := (norm_sum_le _ _).trans
        (sum_le_sum fun a ha ↦ by
          have ha' := mem_Icc.mp ha; rw [norm_mul]
          simpa using mul_le_mul (norm_mulChar_le_one χ⁻¹ a)
            (norm_sum_Ioc_stdAddChar_le_inv_sin ha'.1 ha'.2 A B) (norm_nonneg _) zero_le_one)
    _ < Real.sqrt q * Real.log q * Real.sqrt q := (sum_Icc_inv_sin_lt_mul_log hq).trans_eq (by
        nth_rw 1 [← Real.mul_self_sqrt (Nat.cast_nonneg q)]; ring)

/-- Half-open interval variant of `norm_sum_Ioc_mulChar_lt_sqrt_mul_log`. -/
theorem norm_sum_Ico_mulChar_lt_sqrt_mul_log {q : ℕ} [Fact q.Prime] (hq : 7 ≤ q)
    {χ : MulChar (ZMod q) ℂ} (hχ : χ ≠ 1) (A B : ℤ) :
    ‖∑ n ∈ Ico A B, χ (n : ZMod q)‖ < Real.sqrt q * Real.log q := by
  rw [show Ico A B = Ioc (A - 1) (B - 1) from by ext n; simp only [mem_Ico, mem_Ioc]; omega]
  exact norm_sum_Ioc_mulChar_lt_sqrt_mul_log hq hχ (A - 1) (B - 1)

private lemma sum_fin_eq_sum_Ico {q : ℕ} [NeZero q] (χ : MulChar (ZMod q) ℂ)
    (u : ZMod q) (k : ℕ) :
    ∑ i : Fin k, χ (u + (i.1 : ZMod q)) = ∑ n ∈ Ico (u.val : ℤ) ((u.val : ℤ) + k), χ (n : ZMod q) :=
  sum_nbij (fun i : Fin k ↦ (u.val : ℤ) + i.1) (fun _ _ ↦ by simp)
    (fun _ _ _ _ h ↦ Fin.ext (by dsimp at h; omega)) (fun n hn ↦ by
      simp only [mem_coe, mem_Ico] at hn
      exact ⟨⟨(n - u.val).toNat, by omega⟩, mem_univ _, by dsimp; omega⟩)
    fun i _ ↦ by push_cast; rw [ZMod.natCast_zmod_val]

/-- Cyclic-window variant of `norm_sum_Ioc_mulChar_lt_sqrt_mul_log`. -/
theorem norm_sum_fin_mulChar_lt_sqrt_mul_log {q : ℕ} [Fact q.Prime] (hq : 7 ≤ q)
    {χ : MulChar (ZMod q) ℂ} (hχ : χ ≠ 1) (u : ZMod q) (k : ℕ) :
    ‖∑ i : Fin k, χ (u + (i.1 : ZMod q))‖ < Real.sqrt q * Real.log q := by
  have _ : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  rw [sum_fin_eq_sum_Ico]; exact norm_sum_Ico_mulChar_lt_sqrt_mul_log hq hχ _ _

end PolyaVinogradovSharp

section LatticeCounting

/-- Multiplicity $\nu(y)$ of pairs $(a, x) \in [1, A] \times [0, N)$ satisfying
$(M + x) a^{-1} = y$ in $\mathbb{Z}/q\mathbb{Z}$. -/
def burgessMult {q : ℕ} (M : ℤ) (A N : ℕ) (y : ZMod q) : ℕ :=
  ((Icc 1 A ×ˢ range N).filter fun p ↦ ((M + p.2 : ℤ) : ZMod q) * (p.1 : ZMod q)⁻¹ = y).card

/-- Definitional formula for `burgessMult`. -/
theorem burgessMult_def {q : ℕ} (M : ℤ) (A N : ℕ) (y : ZMod q) :
    burgessMult (q := q) M A N y = ((Icc 1 A ×ˢ range N).filter
      fun p ↦ ((M + p.2 : ℤ) : ZMod q) * (p.1 : ZMod q)⁻¹ = y).card := rfl

/-- The sum of multiplicities `burgessMult M A N y` over `y : ZMod q` equals `A * N`. -/
theorem sum_burgessMult_eq {q : ℕ} [NeZero q] (M : ℤ) (A N : ℕ) :
    ∑ y : ZMod q, burgessMult (q := q) M A N y = A * N := by
  simp only [burgessMult_def]
  rw [← card_eq_sum_card_fiberwise (t := (univ : Finset (ZMod q))) fun _ _ ↦ mem_univ _,
    card_product, Nat.card_Icc, Nat.add_sub_cancel, card_range]

private lemma zmod_natCast_ne_zero_of_pos_of_lt {q a : ℕ} [Fact q.Prime]
    (ha : 1 ≤ a) (haq : a < q) : (a : ZMod q) ≠ 0 := fun h0 ↦
  absurd (Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff a q).mp h0)) (by omega)

private lemma burgessMult_fst_injOn {q : ℕ} [Fact q.Prime] (M : ℤ) {A N : ℕ}
    (hAq : A < q) (hNq : N < q) (y : ZMod q) :
    ((Icc 1 A ×ˢ range N).filter
      fun p ↦ ((M + p.2 : ℤ) : ZMod q) * (p.1 : ZMod q)⁻¹ = y : Set (ℕ × ℕ)).InjOn Prod.fst := by
  intro p₁ hp₁ p₂ hp₂ hfst
  simp only [mem_coe, mem_filter, mem_product, mem_Icc, mem_range] at hp₁ hp₂
  have ha := zmod_natCast_ne_zero_of_pos_of_lt hp₁.1.1.1 (hp₁.1.1.2.trans_lt hAq)
  have h12 : ((M + p₁.2 : ℤ) : ZMod q) = ((M + p₂.2 : ℤ) : ZMod q) := by
    rw [← mul_one ((M + p₁.2 : ℤ) : ZMod q), ← inv_mul_cancel₀ ha, ← mul_assoc, hp₁.2,
      ← hp₂.2, ← hfst, mul_assoc, inv_mul_cancel₀ ha, mul_one]
  have hv := congrArg ZMod.val (add_left_cancel (by push_cast at h12; exact h12) :
    (p₁.2 : ZMod q) = p₂.2)
  rw [ZMod.val_natCast_of_lt (hp₁.1.2.trans hNq), ZMod.val_natCast_of_lt (hp₂.1.2.trans hNq)] at hv
  exact Prod.ext hfst hv

private lemma burgessMult_pair_of_ge_two {q : ℕ} [Fact q.Prime] (M : ℤ) {A N : ℕ}
    (hAN : A ≤ N) (hNq : N < q) (h2AN : 2 * A * N < q) {y : ZMod q}
    (hy0 : y ≠ 0) (hy2 : 2 ≤ burgessMult (q := q) M A N y) :
    ∃ (q₀ : ℕ) (s : ℤ) (pAbs : ℕ),
      q₀ ∈ Icc 1 A ∧ s ∈ ({-1, 1} : Finset ℤ) ∧ pAbs ∈ Icc 1 N ∧
        y = ((s * (pAbs : ℤ) : ℤ) : ZMod q) * (q₀ : ZMod q)⁻¹ ∧
        ((burgessMult (q := q) M A N y - 1 : ℕ) : ℝ) ^ 2 ≤ ((A : ℝ) / q₀) * ((N : ℝ) / pAbs) := by
  classical
  have hAq : A < q := lt_of_le_of_lt hAN hNq
  let S := (Icc 1 A ×ˢ range N).filter fun p ↦ ((M + p.2 : ℤ) : ZMod q) * (p.1 : ZMod q)⁻¹ = y
  have hy2' : 2 ≤ S.card := by simpa [S, burgessMult_def] using hy2
  obtain ⟨p₀, hp₀, ha₀⟩ := S.exists_min_image Prod.fst (card_pos.mp (by omega))
  obtain ⟨p₁, hp₁_er⟩ : (S.erase p₀).Nonempty := by rw [← card_pos, card_erase_of_mem hp₀]; omega
  have hp₁ : p₁ ∈ S := (mem_erase.mp hp₁_er).2
  have hrel (p : ℕ × ℕ) (hp : p ∈ S) : (p.2 : ZMod q) - p₀.2 = y * ((p.1 - p₀.1 : ℕ) : ZMod q) := by
    have hm (x : ℕ × ℕ) (hx : x ∈ S) : ((M + x.2 : ℤ) : ZMod q) = y * x.1 := by
      have hx' := mem_filter.mp hx; simp only [mem_product, mem_Icc] at hx'
      rw [← hx'.2, mul_assoc, inv_mul_cancel₀
        (zmod_natCast_ne_zero_of_pos_of_lt hx'.1.1.1 (hx'.1.1.2.trans_lt hAq)), mul_one]
    rw [Nat.cast_sub (ha₀ p hp), mul_sub, ← congrArg₂ (· - ·) (hm p hp) (hm p₀ hp₀)]
    push_cast; ring
  have hmem_bd (p : ℕ × ℕ) (hp_er : p ∈ S.erase p₀) :
      1 ≤ p.1 - p₀.1 ∧ p.1 - p₀.1 < A ∧ |((p.2 : ℤ) - p₀.2)| < N := by
    obtain ⟨hne, hp⟩ := mem_erase.mp hp_er; have hp' := (mem_filter.mp hp).1
    have hp0' := (mem_filter.mp hp₀).1; simp only [mem_product, mem_Icc, mem_range] at hp' hp0'
    have := ha₀ p hp; have : p.1 ≠ p₀.1 := fun h ↦ hne (burgessMult_fst_injOn M hAq hNq y hp hp₀ h)
    exact ⟨by omega, by omega, by rw [abs_lt]; constructor <;> omega⟩
  let b₁ := p₁.1 - p₀.1; let z₁ : ℤ := (p₁.2 : ℤ) - p₀.2
  obtain ⟨hb₁_pos, hb₁_lt, hz₁_lt⟩ := hmem_bd p₁ hp₁_er
  let g := Nat.gcd b₁ z₁.natAbs; let q₀ := b₁ / g; let pInt : ℤ := z₁ / g
  have hg_pos := Nat.gcd_pos_of_pos_left z₁.natAbs hb₁_pos
  have hg_le : g ≤ b₁ := Nat.le_of_dvd hb₁_pos (Nat.gcd_dvd_left _ _)
  have hq₀_pos := Nat.div_pos hg_le hg_pos
  have hq₀_le : q₀ ≤ A := (Nat.div_le_self _ _).trans hb₁_lt.le
  have hq₀_mul : q₀ * g = b₁ := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hpInt_mul : pInt * g = z₁ :=
    Int.ediv_mul_cancel (Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _))
  have hy_eq : y = ((pInt : ℤ) : ZMod q) * (q₀ : ZMod q)⁻¹ := by
    have hg_ne := zmod_natCast_ne_zero_of_pos_of_lt hg_pos (hg_le.trans_lt (hb₁_lt.trans hAq))
    have hq0_ne := zmod_natCast_ne_zero_of_pos_of_lt hq₀_pos (hq₀_le.trans_lt hAq)
    have hmul : ((pInt : ℤ) : ZMod q) * g = y * q₀ * g := by
      rw [← Int.cast_natCast g, ← Int.cast_mul, hpInt_mul]; dsimp only [z₁]
      rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, hrel p₁ hp₁,
        congrArg (y * ·) (congrArg Nat.cast hq₀_mul.symm)]; push_cast; ring
    rw [mul_right_cancel₀ hg_ne hmul, mul_assoc, mul_inv_cancel₀ hq0_ne, mul_one]
  let pAbs := pInt.natAbs; let s : ℤ := if 0 < pInt then 1 else -1
  have hpAbs_pos : 0 < pAbs := Int.natAbs_pos.mpr fun h0 ↦ hy0 (by rw [hy_eq, h0]; simp)
  have hdiv_abs : pAbs * g = z₁.natAbs := by
    simpa [pAbs, Int.natAbs_mul] using congrArg Int.natAbs hpInt_mul
  have hpAbs_lt : pAbs < N := by
    have : pAbs ≤ z₁.natAbs := (mul_one pAbs).symm.trans_le
      ((Nat.mul_le_mul_left pAbs hg_pos).trans_eq hdiv_abs)
    have : (z₁.natAbs : ℤ) < N := by rwa [← Int.abs_eq_natAbs]
    omega
  have hpInt_eq : pInt = s * pAbs := by dsimp [s, pAbs]; split_ifs <;> omega
  have hcop : Nat.Coprime q₀ pAbs := by
    rw [Nat.eq_div_of_mul_eq_left hg_pos.ne' hdiv_abs]
    exact Nat.coprime_div_gcd_div_gcd (m := b₁) (n := z₁.natAbs) hg_pos
  let φ : ℕ × ℕ → ℕ := fun p ↦ (p.1 - p₀.1) / q₀
  have hstep (p : ℕ × ℕ) (hp_er : p ∈ S.erase p₀) :
      φ p ∈ Icc 1 (min (A / q₀) (N / pAbs)) ∧ φ p * q₀ = p.1 - p₀.1 := by
    obtain ⟨hb_pos, hb_lt, hz_lt⟩ := hmem_bd p hp_er
    let b := p.1 - p₀.1; let z : ℤ := (p.2 : ℤ) - p₀.2
    have heq_Z : (b₁ : ℤ) * z = (b : ℤ) * z₁ := by
      have hd : (q : ℤ) ∣ (b₁ : ℤ) * z - (b : ℤ) * z₁ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp
        (by dsimp [b₁, b, z₁, z]; push_cast; rw [hrel p (mem_erase.mp hp_er).2, hrel p₁ hp₁]; ring)
      have hsm : |(b₁ : ℤ) * z - (b : ℤ) * z₁| < q := by
        have htri : |(b₁ : ℤ) * z - (b : ℤ) * z₁| ≤ (b₁ : ℤ) * |z| + (b : ℤ) * |z₁| := by
          simpa [abs_mul] using abs_sub ((b₁ : ℤ) * z) ((b : ℤ) * z₁)
        nlinarith [(by exact_mod_cast hb₁_lt : (b₁ : ℤ) < A),
          (by exact_mod_cast hb_lt : (b : ℤ) < A), (by exact_mod_cast h2AN : 2 * (A : ℤ) * N < q),
          show (0 : ℤ) ≤ A by omega, abs_nonneg z, abs_nonneg z₁]
      by_contra hne
      refine absurd (Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr hne)) ?_) (not_le_of_gt hsm)
      rcases abs_choice ((b₁ : ℤ) * z - (b : ℤ) * z₁) with h | h <;> rw [h]
      exacts [hd, dvd_neg.mpr hd]
    have heq_red : (q₀ : ℤ) * z = (b : ℤ) * pInt :=
      mul_right_cancel₀ (by exact_mod_cast hg_pos.ne' : (g : ℤ) ≠ 0) (by
        rw [mul_assoc, mul_comm z g, ← mul_assoc, show (q₀ : ℤ) * g = b₁ by exact_mod_cast hq₀_mul,
          heq_Z, mul_assoc, ← hpInt_mul])
    have hq₀_dvd : q₀ ∣ b := Int.natCast_dvd_natCast.mp
      ((Int.isCoprime_iff_nat_coprime.mpr (by simpa [pAbs] using hcop)).dvd_of_dvd_mul_right
        ⟨z, by linarith⟩)
    have hm_mul : φ p * q₀ = b := Nat.div_mul_cancel hq₀_dvd
    have hz_m : z = (φ p : ℤ) * pInt :=
      mul_left_cancel₀ (by exact_mod_cast hq₀_pos.ne' : (q₀ : ℤ) ≠ 0)
        (by rw [heq_red, ← hm_mul]; push_cast; ring)
    have hm_N : φ p ≤ N / pAbs := by
      rw [Nat.le_div_iff_mul_le hpAbs_pos]
      have hnat : φ p * pAbs = z.natAbs := by
        simpa [pAbs, Int.natAbs_mul] using (congrArg Int.natAbs hz_m).symm
      have : (z.natAbs : ℤ) < N := by rwa [← Int.abs_eq_natAbs]
      omega
    exact ⟨mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hb_pos hq₀_dvd) hq₀_pos,
      le_min ((Nat.le_div_iff_mul_le hq₀_pos).mpr (hm_mul ▸ hb_lt.le)) hm_N⟩, hm_mul⟩
  have hsub1 : S.card - 1 ≤ min (A / q₀) (N / pAbs) := by
    have hinj : (S.erase p₀ : Set (ℕ × ℕ)).InjOn φ := fun p' hp₁_e p'' hp₂_e hφ ↦ by
      have h1 := mem_erase.mp hp₁_e; have h2 := mem_erase.mp hp₂_e
      have := ha₀ p' h1.2; have := ha₀ p'' h2.2
      have hm₁ := (hstep p' hp₁_e).2; have hm₂ := (hstep p'' hp₂_e).2
      rw [hφ, hm₂] at hm₁; exact burgessMult_fst_injOn M hAq hNq y h1.2 h2.2 (by omega)
    rw [← card_erase_of_mem hp₀, ← card_image_of_injOn hinj]
    exact (card_le_card (image_subset_iff.mpr fun p hp ↦ (hstep p hp).1)).trans_eq (by simp)
  have hdiv (K d : ℕ) (hd : 0 < d) (hm : S.card - 1 ≤ K / d) :
      ((burgessMult (q := q) M A N y - 1 : ℕ) : ℝ) ≤ (K : ℝ) / d := by
    rw [burgessMult_def, le_div_iff₀ (by exact_mod_cast hd)]
    exact_mod_cast (Nat.mul_le_mul_right d hm).trans (Nat.div_mul_le_self K d)
  refine ⟨q₀, s, pAbs, mem_Icc.mpr ⟨hq₀_pos, hq₀_le⟩, by dsimp [s]; split_ifs <;> simp,
    mem_Icc.mpr ⟨hpAbs_pos, hpAbs_lt.le⟩, hy_eq.trans (by rw [hpInt_eq]), ?_⟩
  rw [sq]; exact mul_le_mul (hdiv A q₀ hq₀_pos (hsub1.trans (min_le_left _ _)))
    (hdiv N pAbs hpAbs_pos (hsub1.trans (min_le_right _ _))) (Nat.cast_nonneg _) (by positivity)

/-- **Congruence second-moment bound** for `burgessMult`: for prime `q`, `1 ≤ A ≤ N < q`, and
`2 * A * N < q`, `∑ y : ZMod q, (burgessMult M A N y : ℝ) ^ 2 ≤ 10 * A * N * (1 + log q) ^ 2`. -/
theorem sum_sq_burgessMult_le {q : ℕ} [Fact q.Prime] (M : ℤ) {A N : ℕ}
    (hA : 1 ≤ A) (hAN : A ≤ N) (hNq : N < q) (h2AN : 2 * A * N < q) :
    ∑ y : ZMod q, ((burgessMult (q := q) M A N y : ℝ) ^ 2) ≤
      10 * (A : ℝ) * (N : ℝ) * (1 + Real.log q) ^ 2 := by
  classical
  let ν := burgessMult (q := q) M A N; have hAq : A < q := lt_of_le_of_lt hAN hNq
  let low := (univ : Finset (ZMod q)).filter fun y ↦ y ≠ 0 ∧ ν y ≤ 1
  let high := (univ : Finset (ZMod q)).filter fun y ↦ y ≠ 0 ∧ 2 ≤ ν y
  have hsum_split : ∑ y : ZMod q, ((ν y : ℝ) ^ 2) =
      (ν 0 : ℝ) ^ 2 + ∑ y ∈ low, ((ν y : ℝ) ^ 2) + ∑ y ∈ high, ((ν y : ℝ) ^ 2) := by
    have hpart : (univ : Finset (ZMod q)) = insert 0 (low ∪ high) := by
      ext y; simp only [mem_univ, mem_insert, mem_union, mem_filter, true_and, true_iff, low, high]
      by_cases hy : y = 0; · exact Or.inl hy
      · rcases le_or_gt (ν y) 1 with h | h
        exacts [Or.inr (Or.inl ⟨hy, h⟩), Or.inr (Or.inr ⟨hy, h⟩)]
    rw [hpart, sum_insert (by simp [low, high]), sum_union (disjoint_left.mpr fun _ h₁ h₂ ↦ by
      simp only [mem_filter, low, high] at h₁ h₂; omega), add_assoc]
  have h0_bd : (ν 0 : ℝ) ^ 2 ≤ (A : ℝ) * N := by
    have himg : ((Icc 1 A ×ˢ range N).filter
        fun p ↦ ((M + p.2 : ℤ) : ZMod q) * (p.1 : ZMod q)⁻¹ = 0).card ≤ A := by
      rw [← card_image_of_injOn (burgessMult_fst_injOn M hAq hNq 0)]
      exact (card_le_card (image_subset_iff.mpr fun p hp ↦
        (mem_product.mp (mem_filter.mp hp).1).1)).trans_eq (by simp)
    have hle : (ν 0 : ℝ) ≤ A := by exact_mod_cast himg
    have : (A : ℝ) ≤ N := by exact_mod_cast hAN
    nlinarith [show (0 : ℝ) ≤ ν 0 by positivity]
  have hlow_bd : ∑ y ∈ low, ((ν y : ℝ) ^ 2) ≤ (A : ℝ) * N := by
    refine (sum_le_sum fun y hy ↦ ?_ : _ ≤ ∑ y ∈ low, (ν y : ℝ)).trans
      ((sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ by positivity).trans_eq
        (by exact_mod_cast sum_burgessMult_eq (q := q) M A N))
    have : (ν y : ℝ) ≤ 1 := by exact_mod_cast (mem_filter.mp hy).2.2
    nlinarith [show (0 : ℝ) ≤ ν y by positivity]
  let P := Icc 1 A ×ˢ (({-1, 1} : Finset ℤ) ×ˢ Icc 1 N)
  have hhigh_ex : ∀ y : ZMod q, ∃ t : ℕ × ℤ × ℕ, y ∈ high → t ∈ P ∧
      y = ((t.2.1 * (t.2.2 : ℤ) : ℤ) : ZMod q) * (t.1 : ZMod q)⁻¹ ∧
        ((ν y : ℝ) ^ 2) ≤ 4 * (((A : ℝ) / t.1) * ((N : ℝ) / t.2.2)) := by
    intro y; by_cases hy : y ∈ high
    · have hy' := (mem_filter.mp hy).2
      obtain ⟨q₀, s, pAbs, hq₀, hs, hpAbs, heq, hsq⟩ :=
        burgessMult_pair_of_ge_two M hAN hNq h2AN hy'.1 hy'.2
      refine ⟨⟨q₀, s, pAbs⟩, fun _ ↦ ⟨mem_product.mpr ⟨hq₀, mem_product.mpr ⟨hs, hpAbs⟩⟩, heq, ?_⟩⟩
      have h2n : (ν y : ℝ) ≤ 2 * ((ν y - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : ν y ≤ 2 * (ν y - 1))
      exact ((pow_le_pow_left₀ (Nat.cast_nonneg _) h2n 2).trans_eq (by ring)).trans
        (mul_le_mul_of_nonneg_left hsq (by norm_num))
    · exact ⟨(1, 1, 1), fun h ↦ absurd h hy⟩
  choose t ht using hhigh_ex
  have hhigh_bd : ∑ y ∈ high, ((ν y : ℝ) ^ 2) ≤ 8 * (A : ℝ) * N * (1 + Real.log q) ^ 2 := by
    have hinj : (high : Set (ZMod q)).InjOn t := fun y₁ hy₁ y₂ hy₂ heq ↦ by
      rw [(ht y₁ hy₁).2.1, (ht y₂ hy₂).2.1, heq]
    have hsum1 : ∑ y ∈ high, ((ν y : ℝ) ^ 2) ≤
        ∑ p ∈ P, 4 * (((A : ℝ) / p.1) * ((N : ℝ) / p.2.2)) := by
      refine (sum_le_sum fun y hy ↦ (ht y hy).2.2).trans ?_
      rw [← sum_image (f := fun p : ℕ × ℤ × ℕ ↦ 4 * (((A : ℝ) / p.1) * ((N : ℝ) / p.2.2))) hinj]
      exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr fun y hy ↦ (ht y hy).1)
        fun _ _ _ ↦ by positivity
    have hP_sum : (∑ p ∈ P, 4 * (((A : ℝ) / p.1) * ((N : ℝ) / p.2.2))) =
        8 * (A : ℝ) * N * ((∑ q₀ ∈ Icc 1 A, (q₀ : ℝ)⁻¹) * (∑ pAbs ∈ Icc 1 N, (pAbs : ℝ)⁻¹)) := by
      simp only [P, sum_product, sum_insert (by decide : (-1 : ℤ) ∉ ({1} : Finset ℤ)),
        sum_singleton]
      have hconst (q₀ : ℕ) : 2 * (∑ pAbs ∈ Icc 1 N, 4 * (((A : ℝ) / q₀) * ((N : ℝ) / pAbs))) =
          (q₀ : ℝ)⁻¹ * (8 * (A : ℝ) * N * ∑ pAbs ∈ Icc 1 N, (pAbs : ℝ)⁻¹) := by
        simp_rw [mul_sum]; refine sum_congr rfl fun _ _ ↦ ?_; ring
      simp_rw [← two_mul, hconst, ← sum_mul]; ring
    have hsum_inv (K : ℕ) (hK1 : 1 ≤ K) (hKq : K ≤ q) :
        ∑ k ∈ Icc 1 K, (k : ℝ)⁻¹ ≤ 1 + Real.log q :=
      (sum_Icc_inv_le_one_add_log hK1).trans (by gcongr)
    have hq1 : 0 ≤ 1 + Real.log q := by
      linarith [Real.log_nonneg (by exact_mod_cast (Fact.out : q.Prime).one_le : (1 : ℝ) ≤ q)]
    have hinv_A := hsum_inv A hA hAq.le; have hinv_N := hsum_inv N (hA.trans hAN) hNq.le
    have hinv_nn : 0 ≤ ∑ pAbs ∈ Icc 1 N, (pAbs : ℝ)⁻¹ := sum_nonneg fun _ _ ↦ by positivity
    exact (hsum1.trans_eq hP_sum).trans (by
      nlinarith [mul_le_mul hinv_A hinv_N hinv_nn hq1, show (0 : ℝ) ≤ 8 * A * N by positivity])
  have hlogq_ge1 : 1 ≤ (1 + Real.log q) ^ 2 := by
    nlinarith [Real.log_nonneg (by exact_mod_cast (Fact.out : q.Prime).one_le : (1 : ℝ) ≤ q)]
  nlinarith [show (0 : ℝ) ≤ (A : ℝ) * N by positivity]

end LatticeCounting

section MomentBound

private noncomputable def shiftCharSum {q : ℕ} (χ : MulChar (ZMod q) ℂ) (B : ℕ) (y : ZMod q) : ℂ :=
  ∑ b ∈ Icc 1 B, χ (y + (b : ZMod q))

private lemma mulChar_pow_three_eq_one {q : ℕ} [Fact q.Prime] {χ : MulChar (ZMod q) ℂ}
    (hχ : orderOf χ = 3) {z : ZMod q} (hz : z ≠ 0) : χ z ^ 3 = 1 := by
  rw [← MulChar.pow_apply' χ (by decide : 3 ≠ 0) z, ← hχ, pow_orderOf_eq_one χ,
    MulChar.one_apply (isUnit_iff_ne_zero.mpr hz)]

private lemma mulChar_star_eq_sq {q : ℕ} [Fact q.Prime] {χ : MulChar (ZMod q) ℂ}
    (hχ : orderOf χ = 3) (z : ZMod q) : star (χ z) = χ (z ^ 2) := by
  by_cases hz : z = 0
  · simp [hz, DirichletCharacter.map_zero' χ (Fact.out : q.Prime).ne_one]
  · have h3 := mulChar_pow_three_eq_one hχ hz
    have hn : ‖χ z‖ = 1 := Complex.norm_eq_one_of_pow_eq_one h3 (by decide)
    refine mul_right_cancel₀ (show χ z ≠ 0 from fun h0 ↦ by simp [h0] at hn) ?_
    rw [Complex.star_def, Complex.conj_mul', hn, ← map_mul, show z ^ 2 * z = z ^ 3 by ring,
      map_pow, h3]; norm_num

private lemma shiftCharSum_moment_eq {q : ℕ} [Fact q.Prime] {χ : MulChar (ZMod q) ℂ}
    (hχ : orderOf χ = 3) (B r : ℕ) :
    ((∑ y : ZMod q, ‖shiftCharSum χ B y‖ ^ (2 * r) : ℝ) : ℂ) =
      ∑ v ∈ Fintype.piFinset (fun _ : Fin (2 * r) ↦ Icc 1 B),
        ∑ y : ZMod q, χ (∏ i : Fin (2 * r), (y + (v i : ZMod q)) ^ (if i.1 < r then 1 else 2)) := by
  let wt : Fin (2 * r) → ℕ := fun i ↦ if i.1 < r then 1 else 2
  let eFin : (Fin r → ℕ) × (Fin r → ℕ) → Fin (2 * r) → ℕ := fun ⟨b, c⟩ i ↦
    if hi : i.1 < r then b ⟨i.1, hi⟩ else c ⟨i.1 - r, by omega⟩
  have hexp (y : ZMod q) : ((‖shiftCharSum χ B y‖ ^ (2 * r) : ℝ) : ℂ) =
      ∑ v ∈ Fintype.piFinset (fun _ : Fin (2 * r) ↦ Icc 1 B),
        χ (∏ i : Fin (2 * r), (y + (v i : ZMod q)) ^ wt i) := by
    have hconj : (starRingEnd ℂ (shiftCharSum χ B y)) ^ r =
        ∑ c ∈ Fintype.piFinset (fun _ : Fin r ↦ Icc 1 B),
          ∏ j : Fin r, χ ((y + (c j : ZMod q)) ^ 2) := by
      rw [shiftCharSum, map_sum]
      simp_rw [show ∀ z : ℂ, starRingEnd ℂ z = star z from fun _ ↦ rfl, mulChar_star_eq_sq hχ]
      exact sum_pow' _ _ r
    rw [pow_mul, Complex.ofReal_pow, Complex.ofReal_pow, ← Complex.mul_conj', mul_pow,
      hconj, shiftCharSum, sum_pow' _ _ r, sum_mul_sum, ← sum_product']
    refine sum_nbij eFin (fun ⟨b, c⟩ hbc ↦ Fintype.mem_piFinset.mpr fun i ↦ by
        simp only [mem_product, Fintype.mem_piFinset] at hbc; dsimp [eFin]; split_ifs
        exacts [hbc.1 _, hbc.2 _])
      (fun ⟨b₁, c₁⟩ _ ⟨b₂, c₂⟩ _ h ↦ by ext i <;>
        [simpa [eFin, i.isLt] using congrFun h ⟨i.1, by omega⟩;
          simpa [eFin, show ¬ r + i.1 < r by omega] using congrFun h ⟨r + i.1, by omega⟩])
      (fun v hv ↦ ⟨(fun i ↦ v ⟨i.1, by omega⟩, fun j ↦ v ⟨r + j.1, by omega⟩),
        mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ Fintype.mem_piFinset.mp hv _,
          Fintype.mem_piFinset.mpr fun j ↦ Fintype.mem_piFinset.mp hv _⟩, funext fun i ↦ by
          dsimp [eFin]; split_ifs <;> [rfl; exact congrArg v (Fin.ext (by dsimp; omega))]⟩)
      fun ⟨b, c⟩ _ ↦ by
        rw [map_prod, ← Equiv.prod_comp (finCongr (show r + r = 2 * r by ring)), Fin.prod_univ_add]
        exact congrArg₂ (· * ·) (prod_congr rfl fun i _ ↦ by simp [eFin, wt, i.isLt])
          (prod_congr rfl fun j _ ↦ by simp [eFin, wt])
  simp_rw [Complex.ofReal_sum, hexp]; exact sum_comm

private lemma norm_sum_shiftTuple_nonDiag_le {q : ℕ} [Fact q.Prime] {χ : MulChar (ZMod q) ℂ}
    (hχ : orderOf χ = 3) {B r : ℕ} (hBq : B < q)
    {v : Fin (2 * r) → ℕ} (hvPi : v ∈ Fintype.piFinset fun _ : Fin (2 * r) ↦ Icc 1 B)
    (hnd : ¬ ∀ b ∈ univ.image v,
      (∑ i ∈ univ.filter (fun i ↦ v i = b), (if i.1 < r then 1 else 2)) % 3 = 0) :
    ‖∑ y : ZMod q, χ (∏ i : Fin (2 * r), (y + (v i : ZMod q)) ^ (if i.1 < r then 1 else 2))‖ ≤
      (6 * r : ℝ) * Real.sqrt q := by
  classical
  let wt : Fin (2 * r) → ℕ := fun i ↦ if i.1 < r then 1 else 2; let U := univ.image v
  let eRaw : ℕ → ℕ := fun b ↦ ∑ i ∈ univ.filter (fun i ↦ v i = b), wt i
  let A := U.filter (eRaw · % 3 ≠ 0)
  let bad : Finset (ZMod q) := Finset.image (fun b : ℕ ↦ -(b : ZMod q)) U
  let pV : ZMod q → ZMod q := fun y ↦ ∏ i : Fin (2 * r), (y + v i) ^ wt i
  let pA : ZMod q → ZMod q := fun y ↦ ∏ b ∈ A, (y + b) ^ (eRaw b % 3)
  have hA_ne : A.Nonempty := by
    by_contra hAE; exact hnd fun b hb ↦ by by_contra h0; exact hAE ⟨b, mem_filter.mpr ⟨hb, h0⟩⟩
  have hU_card : U.card ≤ 2 * r := card_image_le.trans_eq (by simp)
  have hgood (y : ZMod q) (hy : y ∉ bad) : χ (pV y) = χ (pA y) := by
    have hnz (b : ℕ) (hb : b ∈ U) : y + b ≠ 0 := fun h ↦
      hy (mem_image.mpr ⟨b, hb, neg_eq_iff_add_eq_zero.mpr (by rw [add_comm, h])⟩)
    have hfib : pV y = ∏ b ∈ U, (y + b) ^ eRaw b := by
      dsimp only [pV]; rw [← prod_fiberwise_of_maps_to (s := univ) (t := U) (g := v)
        (fun i _ ↦ mem_image_of_mem _ (mem_univ i))]
      exact prod_congr rfl fun b _ ↦ by
        rw [prod_congr rfl fun i hi ↦ by rw [(mem_filter.mp hi).2], prod_pow_eq_pow_sum]
    rw [hfib, map_prod, show χ (pA y) = ∏ b ∈ A, χ ((y + b) ^ (eRaw b % 3)) from map_prod χ _ A,
      prod_congr rfl fun b hb ↦ ?_, ← prod_filter (p := fun b ↦ eRaw b % 3 ≠ 0)]
    have hmod : χ ((y + b) ^ eRaw b) = χ (y + b) ^ (eRaw b % 3) := by
      rw [map_pow]; conv_lhs => rw [← Nat.div_add_mod (eRaw b) 3]
      rw [pow_add, pow_mul, mulChar_pow_three_eq_one hχ (hnz b hb), one_pow, one_mul]
    rw [hmod]; by_cases hne : eRaw b % 3 = 0 <;> simp [hne, map_pow]
  have hdiff : ‖(∑ y : ZMod q, χ (pV y)) - ∑ y : ZMod q, χ (pA y)‖ ≤ 4 * r := by
    rw [← sum_sub_distrib, ← sum_subset (subset_univ bad) fun y _ hy ↦ by rw [hgood y hy, sub_self]]
    have h1 : ∑ y ∈ bad, ‖χ (pV y) - χ (pA y)‖ ≤ (bad.card : ℝ) * 2 :=
      (sum_le_sum (g := fun _ ↦ (2 : ℝ)) fun y _ ↦ (norm_sub_le _ _).trans (by
        linarith [norm_mulChar_le_one χ (pV y), norm_mulChar_le_one χ (pA y)])).trans_eq (by simp)
    have hbad_card : (bad.card : ℝ) ≤ 2 * r := by
      exact_mod_cast (show bad.card ≤ 2 * r from card_image_le.trans hU_card)
    exact (norm_sum_le _ _).trans (h1.trans (by linarith))
  have hval (i : Fin (2 * r)) : (v i : ZMod q).val = v i :=
    ZMod.val_natCast_of_lt ((mem_Icc.mp (Fintype.mem_piFinset.mp hvPi i)).2.trans_lt hBq)
  have hinjA : (A : Set ℕ).InjOn (Nat.cast : ℕ → ZMod q) := fun b₁ hb₁ b₂ hb₂ heq ↦ by
    obtain ⟨i₁, _, rfl⟩ := mem_image.mp (mem_filter.mp hb₁).1
    obtain ⟨i₂, _, rfl⟩ := mem_image.mp (mem_filter.mp hb₂).1
    simpa [hval i₁, hval i₂] using congrArg ZMod.val heq
  let A' := A.image (Nat.cast : ℕ → ZMod q); let e' : ZMod q → ℕ := fun a ↦ eRaw a.val % 3
  have hprod_eq (y : ZMod q) : pA y = ∏ a ∈ A', (y + a) ^ e' a := by
    dsimp only [pA]; rw [prod_image hinjA]; exact prod_congr rfl fun b hb ↦ by
      obtain ⟨i, _, rfl⟩ := mem_image.mp (mem_filter.mp hb).1; simp [e', hval i]
  have hweil : ‖∑ y : ZMod q, χ (pA y)‖ ≤ ((A'.card : ℝ) - 1) * Real.sqrt q := by
    simp_rw [hprod_eq]; refine norm_sum_mulChar_prod_pow_add_le hχ (hA_ne.image _) e' fun a ha ↦ ?_
    obtain ⟨b, hb, rfl⟩ := mem_image.mp ha; obtain ⟨i, _, rfl⟩ := mem_image.mp (mem_filter.mp hb).1
    have hne : e' (v i : ZMod q) ≠ 0 := by simpa [e', hval i] using (mem_filter.mp hb).2
    have hlt3 : e' (v i : ZMod q) < 3 := Nat.mod_lt _ (by decide); omega
  have hA'_le : (A'.card : ℝ) ≤ 2 * r := by
    exact_mod_cast (card_image_le.trans (card_filter_le _ _)).trans hU_card
  have hsqrt1 : 1 ≤ Real.sqrt q :=
    Real.one_le_sqrt.mpr (by exact_mod_cast (Fact.out : q.Prime).one_le)
  have htri := (norm_add_le ((∑ y : ZMod q, χ (pV y)) - ∑ y : ZMod q, χ (pA y))
    (∑ y : ZMod q, χ (pA y))).trans (add_le_add hdiff hweil)
  rw [sub_add_cancel] at htri; nlinarith

private lemma card_diag_tuples_le (B r : ℕ) (hr : 2 ≤ r) :
    ((Fintype.piFinset (fun _ : Fin (2 * r) ↦ Icc 1 B)).filter
      fun v ↦ ∀ b ∈ univ.image v,
        (∑ i ∈ univ.filter (fun i ↦ v i = b), (if i.1 < r then 1 else 2)) % 3 = 0).card ≤
      r ^ (2 * r) * B ^ r := by
  classical
  let wt : Fin (2 * r) → ℕ := fun i ↦ if i.1 < r then 1 else 2
  let P_src := Fintype.piFinset (fun _ : Fin r ↦ Icc 1 B) ×ˢ (univ : Finset (Fin (2 * r) → Fin r))
  refine (card_le_card (t := P_src.image fun q i ↦ q.1 (q.2 i)) fun v hv ↦ ?_).trans
    (card_image_le.trans_eq (by simp [P_src, card_product, Fintype.piFinset, card_pi, mul_comm]))
  obtain ⟨hvPi, hvDiag⟩ := mem_filter.mp hv; let U := univ.image v
  have hU_ge2 (b : ℕ) (hb : b ∈ U) : 2 ≤ (univ.filter (fun i ↦ v i = b)).card := by
    have hpos : 1 ≤ ∑ i ∈ univ.filter (fun i ↦ v i = b), wt i := by
      obtain ⟨i₀, _, rfl⟩ := mem_image.mp hb
      exact (show 1 ≤ wt i₀ by dsimp [wt]; split_ifs <;> omega).trans
        (single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_filter.mpr ⟨mem_univ _, rfl⟩))
    have hsum_le : ∑ i ∈ univ.filter (fun i ↦ v i = b), wt i ≤
        2 * (univ.filter (fun i ↦ v i = b)).card := (sum_le_sum (fun i _ ↦ by
      dsimp [wt]; split_ifs <;> omega) : _ ≤ ∑ _i ∈ univ.filter (v · = b), 2).trans_eq (by
        simp [mul_comm])
    have hmod := hvDiag b hb; dsimp only [wt] at hpos hsum_le; omega
  have hU_card : U.card ≤ r := by
    have h2U := (by simp [mul_comm] : 2 * U.card = ∑ _b ∈ U, 2).trans_le (sum_le_sum hU_ge2)
    have htot : ∑ b ∈ U, (univ.filter (fun i ↦ v i = b)).card = 2 * r := by
      rw [← card_eq_sum_card_fiberwise (fun i _ ↦ mem_image_of_mem _ (mem_univ i))]; simp
    omega
  let eU := U.equivFin
  let p : Fin r → ℕ := fun j ↦ if hj : j.1 < U.card then (eU.symm ⟨j.1, hj⟩).1 else v ⟨0, by omega⟩
  refine mem_image.mpr ⟨(p, fun i ↦ Fin.castLE hU_card (eU ⟨v i, mem_image_of_mem _ (mem_univ i)⟩)),
    mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun j ↦ ?_, mem_univ _⟩, funext fun i ↦ ?_⟩
  · dsimp only [p]; split_ifs with hj
    · obtain ⟨i₀, _, hi₀⟩ := mem_image.mp (eU.symm ⟨j.1, hj⟩).2
      rw [← hi₀]; exact Fintype.mem_piFinset.mp hvPi i₀
    · exact Fintype.mem_piFinset.mp hvPi ⟨0, by omega⟩
  · have hlt := (eU ⟨v i, mem_image_of_mem _ (mem_univ i)⟩).isLt
    simp only [p, Fin.val_castLE, dite_eq_left hlt]
    exact congrArg Subtype.val (eU.symm_apply_apply _)

private lemma sum_norm_shiftCharSum_pow_le {q : ℕ} [Fact q.Prime] {χ : MulChar (ZMod q) ℂ}
    (hχ : orderOf χ = 3) {B r : ℕ} (hBq : B < q) (hr : 2 ≤ r) :
    ∑ y : ZMod q, ‖shiftCharSum χ B y‖ ^ (2 * r) ≤
      (6 * r : ℝ) * (B : ℝ) ^ (2 * r) * Real.sqrt q +
        (r : ℝ) ^ (2 * r) * (q : ℝ) * (B : ℝ) ^ r := by
  classical
  let wt : Fin (2 * r) → ℕ := fun i ↦ if i.1 < r then 1 else 2
  let Pi := Fintype.piFinset fun _ : Fin (2 * r) ↦ Icc 1 B
  let isDiag : (Fin (2 * r) → ℕ) → Prop := fun v ↦
    ∀ b ∈ univ.image v, (∑ i ∈ univ.filter (fun i ↦ v i = b), wt i) % 3 = 0
  have hnorm_sum : ∑ y : ZMod q, ‖shiftCharSum χ B y‖ ^ (2 * r) ≤
      ∑ v ∈ Pi, ‖∑ y : ZMod q, χ (∏ i : Fin (2 * r), (y + (v i : ZMod q)) ^ wt i)‖ := by
    rw [← Real.norm_of_nonneg (sum_nonneg fun _ _ ↦ by positivity), ← Complex.norm_real,
      shiftCharSum_moment_eq hχ B r]; exact norm_sum_le _ _
  have hpi_split := (sum_filter_add_sum_filter_not Pi isDiag
    (fun v ↦ ‖∑ y : ZMod q, χ (∏ i : Fin (2 * r), (y + (v i : ZMod q)) ^ wt i)‖)).symm
  have hnonDiag : ∑ v ∈ Pi.filter (fun v ↦ ¬ isDiag v),
      ‖∑ y : ZMod q, χ (∏ i : Fin (2 * r), (y + (v i : ZMod q)) ^ wt i)‖ ≤
      (6 * r : ℝ) * (B : ℝ) ^ (2 * r) * Real.sqrt q :=
    ((sum_le_sum fun v hv ↦ norm_sum_shiftTuple_nonDiag_le hχ hBq (mem_filter.mp hv).1
      (mem_filter.mp hv).2).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun _ _ _ ↦ by positivity)).trans_eq (by simp; ring)
  have hcard : ((Pi.filter isDiag).card : ℝ) ≤ (r : ℝ) ^ (2 * r) * (B : ℝ) ^ r := by
    exact_mod_cast card_diag_tuples_le B r hr
  have hdiag : ∑ v ∈ Pi.filter isDiag,
      ‖∑ y : ZMod q, χ (∏ i : Fin (2 * r), (y + (v i : ZMod q)) ^ wt i)‖ ≤
      ((Pi.filter isDiag).card : ℝ) * q := (sum_le_sum (g := fun _ ↦ (q : ℝ)) fun _ _ ↦
    (norm_sum_le _ _).trans ((sum_le_sum fun _ _ ↦ norm_mulChar_le_one χ _).trans_eq
      (by simp [ZMod.card]))).trans_eq (by simp)
  linarith [mul_le_mul_of_nonneg_right hcard (by positivity : (0 : ℝ) ≤ q)]

end MomentBound

section BurgessMain

private lemma norm_sum_Ico_sub_shifted_le {q : ℕ} [Fact q.Prime]
    (χ : MulChar (ZMod q) ℂ) (M : ℤ) (H d : ℕ) :
    ‖(∑ n ∈ Ico M (M + H), χ (n : ZMod q)) -
      (∑ x ∈ range H, χ ((M + x + d : ℤ) : ZMod q))‖ ≤ 2 * (d : ℝ) := by
  let f : ℕ → ℂ := fun y ↦ χ ((M + y : ℤ) : ZMod q)
  have hle (a b : ℕ) : ‖∑ x ∈ Ico a b, f x‖ ≤ ((b - a : ℕ) : ℝ) :=
    (norm_sum_le _ _).trans ((sum_le_sum fun _ _ ↦ norm_mulChar_le_one χ _).trans_eq (by simp))
  have h1 : ∑ n ∈ Ico M (M + H), χ (n : ZMod q) = ∑ y ∈ Ico 0 H, f y := sum_nbij
    (fun n ↦ (n - M).toNat) (fun _ h ↦ by simp only [mem_Ico] at h ⊢; omega)
    (fun _ h₁ _ h₂ h ↦ by simp only [mem_coe, mem_Ico] at h₁ h₂; dsimp at h; omega)
    (fun y h ↦ ⟨M + y, by simp only [mem_coe, mem_Ico] at h ⊢; omega, by dsimp; omega⟩)
    fun n h ↦ by simp only [mem_Ico] at h; dsimp [f]; rw [show M + (n - M).toNat = n by omega]
  have h2 : ∑ x ∈ range H, χ ((M + x + d : ℤ) : ZMod q) = ∑ y ∈ Ico d (H + d), f y := sum_nbij
    (· + d) (fun _ hx ↦ by simp only [mem_range] at hx; simp; omega)
    (fun _ _ _ _ h ↦ by dsimp at h; omega)
    (fun y hy ↦ ⟨y - d, by simp only [mem_coe, mem_Ico, mem_range] at hy ⊢; omega,
      by simp only [mem_coe, mem_Ico] at hy; dsimp; omega⟩)
    fun x _ ↦ by dsimp [f]; push_cast; congr 1; ring
  rw [h1, h2]; by_cases hHd : H ≤ d
  · have : (H : ℝ) ≤ d := by exact_mod_cast hHd
    linarith [norm_sub_le (∑ y ∈ Ico 0 H, f y) (∑ y ∈ Ico d (H + d), f y),
      (hle 0 H).trans_eq (by simp : ((H - 0 : ℕ) : ℝ) = H),
      (hle d (H + d)).trans_eq (by simp : ((H + d - d : ℕ) : ℝ) = H)]
  · push Not at hHd
    rw [← sum_Ico_consecutive f (Nat.zero_le d) hHd.le,
      ← sum_Ico_consecutive f hHd.le (Nat.le_add_right H d),
      add_comm (∑ y ∈ Ico 0 d, f y), add_sub_add_left_eq_sub]
    linarith [norm_sub_le (∑ y ∈ Ico 0 d, f y) (∑ y ∈ Ico H (H + d), f y),
      (hle 0 d).trans_eq (by simp : ((d - 0 : ℕ) : ℝ) = d),
      (hle H (H + d)).trans_eq (by simp : ((H + d - H : ℕ) : ℝ) = d)]

private lemma holder_pow_two_mul {ι : Type*} (s : Finset ι) {ν f : ι → ℝ}
    (hν : ∀ i, 0 ≤ ν i) (hf : ∀ i, 0 ≤ f i) {r : ℕ} (hr : 2 ≤ r) :
    (∑ i ∈ s, ν i * f i) ^ (2 * r) ≤
      (∑ i ∈ s, ν i) ^ (2 * r - 2) * (∑ i ∈ s, ν i ^ 2) * (∑ i ∈ s, f i ^ (2 * r)) := by
  have hs := sum_nonneg (s := s) fun i _ ↦ mul_nonneg (hν i) (hf i)
  have hνs := sum_nonneg (s := s) fun i _ ↦ hν i
  have hνf := sum_nonneg (s := s) fun i _ ↦ mul_nonneg (hν i) (Real.rpow_nonneg (hf i) (r : ℝ))
  have hrp := Real.rpow_le_rpow hs (Real.inner_le_weight_mul_Lp_of_nonneg s
    (by exact_mod_cast (by omega : 1 ≤ r) : (1 : ℝ) ≤ r) ν f hν hf) (by positivity : (0 : ℝ) ≤ r)
  rw [Real.rpow_natCast, Real.mul_rpow (Real.rpow_nonneg hνs _) (Real.rpow_nonneg hνf _),
    ← Real.rpow_mul hνs, ← Real.rpow_mul hνf, show (1 - (r : ℝ)⁻¹) * r = ((r - 1 : ℕ) : ℝ) by
      rw [Nat.cast_sub (by omega), Nat.cast_one]; field_simp,
    show (r : ℝ)⁻¹ * r = 1 by field_simp, Real.rpow_one, Real.rpow_natCast] at hrp
  have h2 := pow_le_pow_left₀ (pow_nonneg hs r) hrp 2
  rw [← pow_mul, mul_comm r 2, mul_pow, ← pow_mul, show (r - 1) * 2 = 2 * r - 2 by omega] at h2
  have hcs : (∑ i ∈ s, ν i * f i ^ (r : ℝ)) ^ 2 ≤
      (∑ i ∈ s, ν i ^ 2) * (∑ i ∈ s, f i ^ (2 * r)) := by
    have h1 := sum_mul_sq_le_sq_mul_sq s ν (fun i ↦ f i ^ r)
    have hL : (∑ i ∈ s, ν i * f i ^ (r : ℝ)) = ∑ i ∈ s, ν i * f i ^ r :=
      sum_congr rfl fun i _ ↦ by rw [Real.rpow_natCast]
    have hR : (∑ i ∈ s, (f i ^ r) ^ 2) = ∑ i ∈ s, f i ^ (2 * r) :=
      sum_congr rfl fun i _ ↦ by rw [← pow_mul, mul_comm r 2]
    rw [← hL, hR] at h1; exact h1
  exact h2.trans ((mul_le_mul_of_nonneg_left hcs (pow_nonneg hνs _)).trans_eq (by ring))

private lemma burgess_step_bound {q A B H r : ℕ} [Fact q.Prime]
    {χ : MulChar (ZMod q) ℂ} (hχ : orderOf χ = 3) (M : ℤ)
    (hA1 : 1 ≤ A) (hAH : A ≤ H) (hHq : H < q) (h2AH : 2 * A * H < q)
    (hBq : B < q) (hBr : (q : ℝ) ^ (1 / (2 * r : ℝ)) ≤ B) (hr2 : 2 ≤ r) {ε : ℝ} (hε : 0 ≤ ε)
    (hbd : 10 * (2 * r : ℝ) ^ (2 * r) * (1 + Real.log q) ^ 2 * Real.sqrt q ≤
      ε ^ (2 * r) * ((A : ℝ) * H)) :
    ‖∑ n ∈ Ico M (M + H), χ (n : ZMod q)‖ ≤ ε * H + 2 * ((A : ℝ) * B) := by
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).pos
  have hA_pos : (0 : ℝ) < A := by exact_mod_cast (by omega : 0 < A)
  have hB_pos : (0 : ℝ) < B := lt_of_lt_of_le zero_lt_one
    ((Real.one_le_rpow (by exact_mod_cast (Fact.out : q.Prime).one_le) (by positivity)).trans hBr)
  let S0 : ℂ := ∑ n ∈ Ico M (M + H), χ (n : ZMod q)
  let S1 : ℂ := ∑ a ∈ Icc 1 A, ∑ b ∈ Icc 1 B, ∑ x ∈ range H, χ ((M + x + a * b : ℤ) : ZMod q)
  let T : ℝ := ∑ y : ZMod q, (burgessMult (q := q) M A H y : ℝ) * ‖shiftCharSum χ B y‖
  have hdiff : ‖(∑ _a ∈ Icc 1 A, ∑ _b ∈ Icc 1 B, S0) - S1‖ ≤ 2 * (A : ℝ) ^ 2 * (B : ℝ) ^ 2 := by
    dsimp only [S1]; simp_rw [← sum_sub_distrib]
    refine ((norm_sum_le _ _).trans (sum_le_sum fun _ _ ↦ norm_sum_le _ _)).trans
      ((sum_le_sum (g := fun _ ↦ ∑ _b ∈ Icc 1 B, (2 * (A : ℝ) * B)) fun a ha ↦ sum_le_sum
        fun b hb ↦ (norm_sum_Ico_sub_shifted_le χ M H (a * b)).trans (by
          have : (a : ℝ) ≤ A := by exact_mod_cast (mem_Icc.mp ha).2
          have : (b : ℝ) ≤ B := by exact_mod_cast (mem_Icc.mp hb).2
          push_cast; nlinarith)).trans_eq (by simp; ring))
  have hswap : S1 = ∑ p ∈ Icc 1 A ×ˢ range H, χ (p.1 : ZMod q) *
      shiftCharSum χ B (((M + p.2 : ℤ) : ZMod q) * (p.1 : ZMod q)⁻¹) := by
    dsimp only [S1]; rw [sum_product]; refine sum_congr rfl fun a ha ↦ ?_
    rw [sum_comm]; refine sum_congr rfl fun x _ ↦ ?_
    have ha_ne := zmod_natCast_ne_zero_of_pos_of_lt (mem_Icc.mp ha).1
      ((mem_Icc.mp ha).2.trans_lt (hAH.trans_lt hHq))
    rw [shiftCharSum, mul_sum]; refine sum_congr rfl fun b _ ↦ ?_; rw [← map_mul]; congr 1
    rw [show ((M + x + a * b : ℤ) : ZMod q) = ((M + x : ℤ) : ZMod q) + (a : ZMod q) * b by
      push_cast; ring, mul_add, mul_comm ((M + x : ℤ) : ZMod q), ← mul_assoc,
      mul_inv_cancel₀ ha_ne, one_mul]
  have hfactor : ‖S1‖ ≤ T := by
    have hnorm1 : ‖S1‖ ≤ ∑ p ∈ Icc 1 A ×ˢ range H,
        ‖shiftCharSum χ B (((M + p.2 : ℤ) : ZMod q) * (p.1 : ZMod q)⁻¹)‖ := by
      rw [hswap]
      refine (norm_sum_le _ _).trans (sum_le_sum fun p _ ↦ ?_)
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (norm_mulChar_le_one χ _)
    refine hnorm1.trans_eq ?_
    rw [← sum_fiberwise_of_maps_to (t := (univ : Finset (ZMod q)))
      (g := fun p : ℕ × ℕ ↦ ((M + p.2 : ℤ) : ZMod q) * (p.1 : ZMod q)⁻¹) (fun _ _ ↦ mem_univ _)]
    exact sum_congr rfl fun y _ ↦ by
      rw [sum_congr rfl fun p hp ↦ by rw [(mem_filter.mp hp).2]]; simp [burgessMult_def]
  have hT_bd : ∑ y : ZMod q, ‖shiftCharSum χ B y‖ ^ (2 * r) ≤
      (2 * r : ℝ) ^ (2 * r) * (B : ℝ) ^ (2 * r) * Real.sqrt q := by
    have hsqrt_Br : Real.sqrt q ≤ (B : ℝ) ^ r := by
      have hp := Real.rpow_le_rpow (Real.rpow_nonneg hq_pos.le _) hBr (Nat.cast_nonneg r)
      rwa [← Real.rpow_mul hq_pos.le, show (1 / (2 * r : ℝ)) * r = 1 / 2 by field_simp,
        ← Real.sqrt_eq_rpow, Real.rpow_natCast] at hp
    have hqBr : (q : ℝ) * (B : ℝ) ^ r ≤ (B : ℝ) ^ (2 * r) * Real.sqrt q := by
      calc (q : ℝ) * (B : ℝ) ^ r
        _ = (Real.sqrt q * Real.sqrt q) * (B : ℝ) ^ r := by rw [Real.mul_self_sqrt hq_pos.le]
        _ ≤ (Real.sqrt q * (B : ℝ) ^ r) * (B : ℝ) ^ r := by gcongr
        _ = (B : ℝ) ^ (2 * r) * Real.sqrt q := by
          rw [mul_assoc, ← pow_add, show r + r = 2 * r by omega]; ring
    have hrp : (6 * r : ℝ) + (r : ℝ) ^ (2 * r) ≤ (2 * r : ℝ) ^ (2 * r) := by
      have : (16 : ℝ) ≤ 2 ^ (2 * r) := by exact_mod_cast
        ((by decide : 16 ≤ 2 ^ 4).trans (Nat.pow_le_pow_right (by decide) (by omega)))
      have : (r : ℝ) ≤ (r : ℝ) ^ (2 * r) := by exact_mod_cast Nat.le_self_pow (by omega) r
      rw [mul_pow]; nlinarith [show (1 : ℝ) ≤ r by exact_mod_cast (by omega : 1 ≤ r)]
    exact (by linarith [sum_norm_shiftCharSum_pow_le hχ hBq hr2,
        mul_le_mul_of_nonneg_left hqBr (by positivity : 0 ≤ (r : ℝ) ^ (2 * r))] :
      _ ≤ ((6 * r : ℝ) + (r : ℝ) ^ (2 * r)) * (B : ℝ) ^ (2 * r) * Real.sqrt q).trans (by gcongr)
  have hho := holder_pow_two_mul (univ : Finset (ZMod q))
    (ν := fun y ↦ (burgessMult (q := q) M A H y : ℝ)) (f := fun y ↦ ‖shiftCharSum χ B y‖)
    (fun _ ↦ Nat.cast_nonneg _) (fun _ ↦ norm_nonneg _) hr2
  have hnu1 : ∑ y : ZMod q, (burgessMult (q := q) M A H y : ℝ) = (A : ℝ) * H := by
    exact_mod_cast sum_burgessMult_eq (q := q) M A H
  have hnu2 := sum_sq_burgessMult_le M hA1 hAH hHq h2AH
  have hsum_pow : T ^ (2 * r) ≤ ((A : ℝ) * B * (ε * H)) ^ (2 * r) := by
    have hexp : ((A : ℝ) * H) ^ (2 * r - 2) * ((A : ℝ) * H) = ((A : ℝ) * H) ^ (2 * r - 1) := by
      rw [← pow_succ, show 2 * r - 2 + 1 = 2 * r - 1 by omega]
    have hp : ((A : ℝ) * H) ^ (2 * r - 1) * ((A : ℝ) * H) =
        (A : ℝ) ^ (2 * r) * (H : ℝ) ^ (2 * r) := by
      rw [← pow_succ, show 2 * r - 1 + 1 = 2 * r by omega, mul_pow]
    have hstep1 : ((A : ℝ) * H) ^ (2 * r - 2) *
          (10 * (A : ℝ) * H * (1 + Real.log q) ^ 2) *
          ((2 * r : ℝ) ^ (2 * r) * (B : ℝ) ^ (2 * r) * Real.sqrt q) =
        ((A : ℝ) * H) ^ (2 * r - 1) * (B : ℝ) ^ (2 * r) *
          (10 * (2 * r : ℝ) ^ (2 * r) * (1 + Real.log q) ^ 2 * Real.sqrt q) := by
      linear_combination (10 * (1 + Real.log q) ^ 2 *
        ((2 * r : ℝ) ^ (2 * r) * (B : ℝ) ^ (2 * r) * Real.sqrt q)) * hexp
    calc T ^ (2 * r)
      _ ≤ ((A : ℝ) * H) ^ (2 * r - 1) * (B : ℝ) ^ (2 * r) *
          (10 * (2 * r : ℝ) ^ (2 * r) * (1 + Real.log q) ^ 2 * Real.sqrt q) :=
        (hho.trans (by rw [hnu1]; gcongr)).trans_eq hstep1
      _ ≤ ((A : ℝ) * H) ^ (2 * r - 1) * (B : ℝ) ^ (2 * r) * (ε ^ (2 * r) * ((A : ℝ) * H)) := by
        gcongr
      _ = ((A : ℝ) * B * (ε * H)) ^ (2 * r) := by
        simp_rw [mul_pow]; linear_combination (B : ℝ) ^ (2 * r) * ε ^ (2 * r) * hp
  have hsum_le := le_of_pow_le_pow_left₀ (by omega : 2 * r ≠ 0) (by positivity) hsum_pow
  have htri : (A : ℝ) * B * ‖S0‖ ≤ 2 * (A : ℝ) ^ 2 * (B : ℝ) ^ 2 + T := by
    have : (A : ℝ) * B * ‖S0‖ = ‖∑ _a ∈ Icc 1 A, ∑ _b ∈ Icc 1 B, S0‖ := by simp; ring
    rw [this]; simpa only [sub_add_cancel] using (norm_add_le _ S1).trans (add_le_add hdiff hfactor)
  refine le_of_mul_le_mul_left ?_ (mul_pos hA_pos hB_pos)
  linarith [show (A : ℝ) * B * (ε * H + 2 * ((A : ℝ) * B)) =
    (A : ℝ) * B * (ε * H) + 2 * (A : ℝ) ^ 2 * (B : ℝ) ^ 2 by ring]

/-- **Burgess's short-interval bound for cubic characters**: for every $\delta > 0$ and $\eta > 0$,
there exists $q_0$ such that for every prime $q \ge q_0$, cubic character $\chi$ modulo $q$
($\mathrm{orderOf}(\chi) = 3$), integer $M$, and natural number $H \ge q^{1/4 + \delta}$,
$$\left\|\sum_{M \le n < M + H} \chi(n)\right\| \le \eta H.$$ -/
theorem burgess_cubic_short_interval {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∃ q₀ : ℕ, ∀ {q : ℕ} [Fact q.Prime], q₀ ≤ q → ∀ {χ : MulChar (ZMod q) ℂ},
      orderOf χ = 3 → ∀ (M : ℤ) (H : ℕ), (q : ℝ) ^ ((1 : ℝ) / 4 + δ) ≤ H →
        ‖∑ n ∈ Ico M (M + H), χ (n : ZMod q)‖ ≤ η * H := by
  let δ' := min δ (1 / 8); let η₁ := min η 1; let r : ℕ := ⌈1 / δ'⌉₊ + 1
  have hδ'_pos : 0 < δ' := lt_min hδ (by norm_num); have hη₁_pos : 0 < η₁ := lt_min hη one_pos
  have hr_ge : 2 ≤ r := by have := Nat.one_le_ceil_iff.mpr (by positivity : 0 < 1 / δ'); omega
  have h2r_lt : 1 / (2 * r : ℝ) < δ' / 2 := by
    have h1r : 1 / (r : ℝ) < δ' := by
      rw [div_lt_iff₀ (by positivity), mul_comm, ← div_lt_iff₀ hδ'_pos]
      exact (Nat.le_ceil _).trans_lt (by exact_mod_cast Nat.lt_succ_self _)
    linarith [show 1 / (2 * r : ℝ) = (1 / (r : ℝ)) / 2 by ring]
  let Cr : ℝ := 40 * (2 * r : ℝ) ^ (2 * r) * (32 / η₁) / (η₁ / 2) ^ (2 * r)
  have hev_log (c p : ℝ) (hp : 0 < p) :
      ∀ᶠ x : ℝ in atTop, c * ((Real.log x) ^ (2 : ℝ) / x ^ p) < 1 := by
    have h0 := (tendsto_const_nhds (x := c)).mul
      (isLittleO_log_rpow_rpow_atTop 2 hp).tendsto_div_nhds_zero
    rw [mul_zero] at h0; exact (tendsto_order.mp h0).2 1 one_pos
  obtain ⟨Q₀, hQ₀⟩ := eventually_atTop.mp ((eventually_ge_atTop (10 : ℝ)).and
    (((tendsto_order.mp (isLittleO_log_rpow_atTop (r := 1 / 2)
        (by norm_num)).tendsto_div_nhds_zero).2 η hη).and
      ((eventually_atTop.mpr ((tendsto_atTop_atTop.mp (Tendsto.const_mul_atTop
        (by positivity : 0 < η₁ / 16) (tendsto_rpow_atTop (by linarith :
          0 < (1 : ℝ) / 4 + δ' - 1 / (2 * r : ℝ))))) 2)).and
        ((hev_log (η₁ / (4 * η ^ 2)) (1 / (2 * r : ℝ)) (by positivity)).and
          ((hev_log Cr δ' hδ'_pos).mono fun _ h ↦ h.le)))))
  refine ⟨⌈Q₀⌉₊, fun {q} _ hq {χ} hχ M H hH ↦ ?_⟩
  obtain ⟨hq10, hq2, hq4, hq5, hq6⟩ := hQ₀ q ((Nat.le_ceil Q₀).trans (by exact_mod_cast hq))
  have hq_pos : (0 : ℝ) < q := by linarith
  have hq_ge1 : (1 : ℝ) ≤ q := by linarith
  have hχ_ne1 : χ ≠ 1 := fun h1 ↦ by simp [h1] at hχ
  by_cases hbig : Real.sqrt q * Real.log q ≤ η * H
  · exact (norm_sum_Ico_mulChar_lt_sqrt_mul_log (by exact_mod_cast (by linarith : (7 : ℝ) ≤ q))
      hχ_ne1 M (M + H)).le.trans hbig
  · push Not at hbig
    have hH_pos_R : (0 : ℝ) < H :=
      lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (Real.one_le_rpow hq_ge1 (by positivity))) hH
    have hH_lt_R : (H : ℝ) < Real.sqrt q * Real.log q / η := (lt_div_iff₀ hη).mpr (by linarith)
    have hH_lt_q : H < q := by
      have h2 := mul_lt_mul_of_pos_left ((div_lt_iff₀ (Real.sqrt_pos.mpr hq_pos)).mp
        (by rwa [← Real.sqrt_eq_rpow] at hq2)) (Real.sqrt_pos.mpr hq_pos)
      rw [mul_left_comm, Real.mul_self_sqrt hq_pos.le, mul_comm η (q : ℝ)] at h2
      exact_mod_cast hH_lt_R.trans ((div_lt_iff₀ hη).mpr
        (show Real.sqrt q * Real.log q < (q : ℝ) * η by linarith))
    let B := ⌈(q : ℝ) ^ (1 / (2 * r : ℝ))⌉₊
    have hB_pos_R : (1 : ℝ) ≤ B := (Real.one_le_rpow hq_ge1 (by positivity)).trans (Nat.le_ceil _)
    have hB_le_2rpow : (B : ℝ) ≤ 2 * (q : ℝ) ^ (1 / (2 * r : ℝ)) := by
      have := Real.one_le_rpow hq_ge1 (by positivity : (0 : ℝ) ≤ 1 / (2 * r : ℝ))
      linarith [Nat.ceil_lt_add_one (Real.rpow_nonneg hq_pos.le (1 / (2 * r : ℝ)))]
    have hB_lt_q : B < q := by
      have hrp : (q : ℝ) ^ (1 / (2 * r : ℝ)) ≤ Real.sqrt q := by
        rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hq_ge1
          ((div_le_div_iff₀ (by positivity) two_pos).mpr
            (by linarith [show (2 : ℝ) ≤ r by exact_mod_cast hr_ge]))
      exact_mod_cast (hB_le_2rpow.trans (by linarith)).trans_lt
        (by nlinarith [Real.mul_self_sqrt hq_pos.le, Real.sqrt_nonneg q] : 2 * Real.sqrt q < q)
    let u := (η₁ / 8) * (H : ℝ) / (B : ℝ); let A := ⌊u⌋₊
    have hH_rpow_δ' : (q : ℝ) ^ ((1 : ℝ) / 4 + δ') ≤ H :=
      (Real.rpow_le_rpow_of_exponent_le hq_ge1 (by linarith [min_le_left δ (1 / 8)])).trans hH
    have hu_ge2 : 2 ≤ u := by
      have := div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hH_rpow_δ'
        (by positivity : (0 : ℝ) ≤ η₁ / 8)) (by positivity) hB_le_2rpow
      linarith [show (η₁ / 8) * (q : ℝ) ^ ((1 : ℝ) / 4 + δ') / (2 * (q : ℝ) ^ (1 / (2 * r : ℝ))) =
        (η₁ / 16) * (q : ℝ) ^ ((1 : ℝ) / 4 + δ' - 1 / (2 * r : ℝ)) by
          rw [Real.rpow_sub hq_pos]; ring]
    have hA_ge1 : 1 ≤ A := by have h2 : 2 ≤ A := Nat.le_floor (by norm_num; exact hu_ge2); omega
    have hA_ge_half : (η₁ / 16) * (H : ℝ) / (B : ℝ) ≤ A := by
      rw [show (η₁ / 16) * (H : ℝ) / (B : ℝ) = u / 2 by dsimp [u]; ring]
      linarith [Nat.lt_floor_add_one u]
    have hA_le_H : A ≤ H := by exact_mod_cast (Nat.floor_le (by positivity)).trans (show u ≤ H by
      dsimp [u]; rw [div_le_iff₀ (by positivity)]; nlinarith [min_le_right η 1, hB_pos_R, hH_pos_R])
    have h2AH_lt_q : 2 * A * H < q := by
      have hH2 : (H : ℝ) ^ 2 < (q : ℝ) * (Real.log q) ^ 2 / η ^ 2 := by
        simpa [div_pow, mul_pow, Real.sq_sqrt hq_pos.le] using
          pow_lt_pow_left₀ hH_lt_R hH_pos_R.le (by decide : 2 ≠ 0)
      exact_mod_cast (calc 2 * (A : ℝ) * H
        _ ≤ (η₁ / 4) * (H : ℝ) ^ 2 / B := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (Nat.floor_le (by positivity)) zero_le_two) hH_pos_R.le).trans_eq (by dsimp [u]; ring)
        _ < (η₁ / 4) * ((q : ℝ) * (Real.log q) ^ 2 / η ^ 2) / B :=
          div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hH2 (div_pos hη₁_pos (by norm_num)))
            (by positivity)
        _ ≤ (η₁ / 4) * ((q : ℝ) * (Real.log q) ^ 2 / η ^ 2) / (q : ℝ) ^ (1 / (2 * r : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (Nat.le_ceil _)
        _ = (q : ℝ) * ((η₁ / (4 * η ^ 2)) *
            ((Real.log q) ^ (2 : ℝ) / (q : ℝ) ^ (1 / (2 * r : ℝ)))) :=
          by norm_cast; ring
        _ < q := by simpa using mul_lt_mul_of_pos_left hq5 hq_pos)
    have hAB_le : (A : ℝ) * B ≤ (η₁ / 8) * H :=
      (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity))
        (zero_le_one.trans hB_pos_R)).trans_eq (div_mul_cancel₀ _ (by positivity))
    have hAH_lb : (η₁ / 32) * (q : ℝ) ^ ((1 : ℝ) / 2 + δ') ≤ (A : ℝ) * H := by
      have hH2 : (q : ℝ) ^ ((1 : ℝ) / 2 + 2 * δ') ≤ (H : ℝ) ^ 2 := by
        have hp2 := pow_le_pow_left₀ (Real.rpow_nonneg hq_pos.le _) hH_rpow_δ' 2
        rw [← Real.rpow_natCast ((q : ℝ) ^ ((1 : ℝ) / 4 + δ')) 2,
          ← Real.rpow_mul hq_pos.le,
          show ((1 : ℝ) / 4 + δ') * (2 : ℕ) = (1 : ℝ) / 2 + 2 * δ' by push_cast; ring] at hp2
        exact hp2
      calc (η₁ / 32) * (q : ℝ) ^ ((1 : ℝ) / 2 + δ')
        _ ≤ (η₁ / 16) * (q : ℝ) ^ ((1 : ℝ) / 2 + 2 * δ') / (2 * (q : ℝ) ^ (1 / (2 * r : ℝ))) := by
          have : (q : ℝ) ^ ((1 : ℝ) / 2 + δ') ≤
              (q : ℝ) ^ ((1 : ℝ) / 2 + 2 * δ') / (q : ℝ) ^ (1 / (2 * r : ℝ)) := by
            rw [← Real.rpow_sub hq_pos]; exact Real.rpow_le_rpow_of_exponent_le hq_ge1 (by linarith)
          exact (mul_le_mul_of_nonneg_left this (by positivity)).trans_eq (by ring)
        _ ≤ (η₁ / 16) * (H : ℝ) ^ 2 / B := div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left hH2 (by positivity : (0 : ℝ) ≤ η₁ / 16))
          (by positivity) hB_le_2rpow
        _ ≤ (A : ℝ) * H := (le_of_eq (by ring)).trans
          (mul_le_mul_of_nonneg_right hA_ge_half hH_pos_R.le)
    have hbd : 10 * (2 * r : ℝ) ^ (2 * r) * (1 + Real.log q) ^ 2 * Real.sqrt q ≤
        (η₁ / 2) ^ (2 * r) * ((A : ℝ) * H) := by
      have hrsub : (q : ℝ) ^ ((1 : ℝ) / 2 + δ') / (q : ℝ) ^ δ' = Real.sqrt q := by
        rw [← Real.rpow_sub hq_pos, add_sub_cancel_right, Real.sqrt_eq_rpow]
      have hid6 : Cr * ((Real.log q) ^ (2 : ℝ) / (q : ℝ) ^ δ') *
            ((η₁ / 2) ^ (2 * r) * ((η₁ / 32) * (q : ℝ) ^ ((1 : ℝ) / 2 + δ'))) =
          40 * (2 * r : ℝ) ^ (2 * r) * (Real.log q) ^ 2 * Real.sqrt q := by
        dsimp [Cr]; rw [Real.rpow_two (Real.log q), ← hrsub]; field_simp [hη₁_pos.ne']
      have hlog_ge : (1 : ℝ) ≤ Real.log q := by
        have h := Real.log_le_log (Real.exp_pos 1)
          (Real.exp_one_lt_three.le.trans (by linarith : (3 : ℝ) ≤ q))
        simpa [Real.log_exp] using h
      have hlog1 : 1 + Real.log q ≤ 2 * Real.log q := by linarith
      calc 10 * (2 * r : ℝ) ^ (2 * r) * (1 + Real.log q) ^ 2 * Real.sqrt q
        _ ≤ 10 * (2 * r : ℝ) ^ (2 * r) * (2 * Real.log q) ^ 2 * Real.sqrt q := by gcongr
        _ = 40 * (2 * r : ℝ) ^ (2 * r) * (Real.log q) ^ 2 * Real.sqrt q := by ring
        _ ≤ (η₁ / 2) ^ (2 * r) * ((η₁ / 32) * (q : ℝ) ^ ((1 : ℝ) / 2 + δ')) := by
          rw [← hid6]; simpa only [one_mul] using mul_le_mul_of_nonneg_right hq6 (by positivity)
        _ ≤ (η₁ / 2) ^ (2 * r) * ((A : ℝ) * H) := by gcongr
    have hstep := burgess_step_bound hχ M hA_ge1 hA_le_H hH_lt_q h2AH_lt_q
      hB_lt_q (Nat.le_ceil _) hr_ge (by positivity) hbd
    exact (hstep.trans (by nlinarith [hη₁_pos, hH_pos_R] : _ ≤ η₁ * H)).trans
      (mul_le_mul_of_nonneg_right (min_le_left _ _) hH_pos_R.le)

/-- Cyclic-window corollary of `burgess_cubic_short_interval`. -/
theorem burgess_cubic_fin {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∃ q₀ : ℕ, ∀ {q : ℕ} [Fact q.Prime], q₀ ≤ q → ∀ {χ : MulChar (ZMod q) ℂ},
      orderOf χ = 3 → ∀ (u : ZMod q) (k : ℕ), (q : ℝ) ^ ((1 : ℝ) / 4 + δ) ≤ k →
        ‖∑ i : Fin k, χ (u + (i.1 : ZMod q))‖ ≤ η * k := by
  obtain ⟨q₀, hq₀⟩ := burgess_cubic_short_interval hδ hη
  exact ⟨q₀, fun {q} _ hq {χ} hχ u k hk ↦ by rw [sum_fin_eq_sum_Ico]; exact hq₀ hq hχ _ k hk⟩

end BurgessMain

end Papers.arxiv_2610_32000
