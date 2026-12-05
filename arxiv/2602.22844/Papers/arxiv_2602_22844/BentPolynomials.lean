module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Ruzhansky, Sergo A. Episkoposian,
   Rafik Yeghoyan, "Compactness and Spectral Properties of Multiplier Operators in the Walsh
   System", arXiv:2602.22844, https://arxiv.org/abs/2602.22844. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_22844.HausdorffYoung

import Mathlib.Analysis.MeanInequalities

/-!
# Bent Walsh Polynomials and Refutation of `ℓ^{p'} → L^p` Synthesis

This module establishes XOR character multiplicativity of the Walsh–Paley system, constructs
Rudin–Shapiro / bent Walsh polynomials of constant pointwise modulus `2^k` and `L^p` norm `2^k`
(`1 ≤ p ≤ ∞`), and refutes the `ℓ^{p'} → L^p` synthesis inequality (`\label{lem:synthesis}`) for
every `1 < p < 2`.

## Main declarations

* `Papers.«arxiv-2602.22844».walshFun_mul_eq_xor`,
  `Papers.«arxiv-2602.22844».walshC_mul_walshC`: pointwise character multiplicativity
  `W_n(x) W_m(x) = W_{n ⊕ m}(x)` with respect to bitwise XOR.
* `Papers.«arxiv-2602.22844».bentSign`, `Papers.«arxiv-2602.22844».bentPoly`,
  `Papers.«arxiv-2602.22844».norm_bentPoly`: quadratic bent signs `(-1)^{∑ b_{2i} b_{2i+1}}` and
  shifted bent Walsh polynomials of constant modulus `2^k` and `L^p` norm `2^k` (`1 ≤ p ≤ ∞`).
* `Papers.«arxiv-2602.22844».not_walsh_synthesis_finset_bound`,
  `Papers.«arxiv-2602.22844».not_walsh_synthesis_holderConjugate`,
  `Papers.«arxiv-2602.22844».exists_memℓp_not_summable_walshLp`: refutations of
  `\label{lem:synthesis}` for every `1 < p < 2`.

## Source correspondence

Addresses Lemma 2.4 (`\label{lem:synthesis}`) in Section 2.3 (`\label{subsec:HYsynthesis}`) of
`Compactness_Walsh_System.tex` (`arXiv:2602.22844`), formalizing counterexamples on
`Lp ℂ p unitIntervalVolume` to the literal statement of `\label{lem:synthesis}`; see
`README.md#formalization-notes`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2602_22844

section BentPolynomials

theorem testBit_eq_div_two_pow_mod_two (n i : ℕ) :
    n.testBit i = decide ((n / 2 ^ i) % 2 = 1) := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm 1, Nat.and_one_is_mod]
  have hmod : (n / 2 ^ i) % 2 < 2 := Nat.mod_lt _ (by omega)
  interval_cases (n / 2 ^ i) % 2 <;> rfl

theorem div_two_pow_mod_two_of_lt {s q m i : ℕ} (_hm : m < 2 ^ s) (hi : i < s) :
    ((q * 2 ^ s + m) / 2 ^ i) % 2 = (m / 2 ^ i) % 2 := by
  have hpow : q * 2 ^ s + m = 2 ^ i * (2 * (q * 2 ^ (s - 1 - i))) + m := by
    have hs : 2 ^ s = 2 ^ i * (2 ^ (s - 1 - i) * 2) := by
      rw [← mul_assoc, ← pow_add, ← pow_succ]
      congr 1; omega
    rw [hs]; ring
  rw [hpow, Nat.mul_add_div (Nat.two_pow_pos i), Nat.mul_add_mod]

theorem div_two_pow_add_of_lt {s q m j : ℕ} (hm : m < 2 ^ s) :
    (q * 2 ^ s + m) / 2 ^ (s + j) = q / 2 ^ j := by
  rw [pow_add, ← Nat.div_div_eq_div_mul, mul_comm q (2 ^ s),
    Nat.mul_add_div (Nat.two_pow_pos s), Nat.div_eq_of_lt hm, add_zero]

theorem log_two_eq_of_Ico {d n : ℕ} (hn0 : n ≠ 0) (hle : 2 ^ d ≤ n)
    (hlt : n < 2 ^ (d + 1)) : Nat.log 2 n = d := by
  have h1 : ¬ Nat.log 2 n < d := by
    rw [Nat.log_lt_iff_lt_pow (by omega) hn0]; omega
  have h2 : Nat.log 2 n < d + 1 := (Nat.log_lt_iff_lt_pow (by omega) hn0).mpr hlt
  omega

theorem Ico_of_log_two_eq {d n : ℕ} (hd : d ≠ 0) (hlog : Nat.log 2 n = d) :
    2 ^ d ≤ n ∧ n < 2 ^ (d + 1) := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hlog; exact hd hlog.symm
  have h1 : ¬ n < 2 ^ d := by rw [← Nat.log_lt_iff_lt_pow (by omega) hn0]; omega
  have h2 : n < 2 ^ (d + 1) := (Nat.log_lt_iff_lt_pow (by omega) hn0).mp (by omega)
  exact ⟨by omega, h2⟩

theorem not_forall_pow_le_of_one_lt {r C : ℝ} (hr : 1 < r)
    (h : ∀ k : ℕ, r ^ k ≤ C) : False := by
  let η : ℝ := r - 1
  have hη : 0 < η := sub_pos.mpr hr
  have hbern : ∀ k : ℕ, 1 + (k : ℝ) * η ≤ r ^ k := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Nat.cast_add, Nat.cast_one]
      have hr_eq : r = 1 + η := by dsimp only [η]; ring
      rw [hr_eq] at ih ⊢
      have hnn : 0 ≤ (k : ℝ) * η ^ 2 := by positivity
      nlinarith
  obtain ⟨k, hk⟩ := exists_nat_gt (C / η)
  linarith [hbern k, h k, (div_lt_iff₀ hη).mp hk]

private theorem two_rpow_div_two_rpow_pow (a b : ℝ) (k : ℕ) :
    ((2 : ℝ) ^ a) ^ k / ((2 : ℝ) ^ b) ^ k = ((2 : ℝ) ^ (a - b)) ^ k := by
  rw [← div_pow, ← Real.rpow_sub two_pos]

theorem coeFn_finsetSum_smul_walshLp {ι : Type*} (p : ℝ≥0∞) (s : Finset ι)
    (c : ι → ℂ) (idx : ι → ℕ) :
    (⇑(∑ i ∈ s, c i • walshLp p (idx i)) : ℝ → ℂ) =ᵐ[unitIntervalVolume]
      fun x ↦ ∑ i ∈ s, c i * walshC (idx i) x := by
  have h1 := Lp.coeFn_fun_finsetSum s (fun i ↦ c i • walshLp p (idx i))
  have h2 : ∀ i ∈ s,
      (⇑(c i • walshLp p (idx i)) : ℝ → ℂ) =ᵐ[unitIntervalVolume]
        fun x ↦ c i * walshC (idx i) x := fun i _ ↦ by
    filter_upwards [Lp.coeFn_smul (c i) (walshLp p (idx i)), coeFn_walshLp p (idx i)]
      with x hx1 hx2
    rw [hx1, Pi.smul_apply, hx2, smul_eq_mul]
  filter_upwards [h1, (ae_ball_iff (Finset.countable_toSet s)).mpr h2] with x hx1 hx2
  rw [hx1]; exact Finset.sum_congr rfl fun i hi ↦ hx2 i hi

/-- **Walsh XOR multiplicativity**: for all `n, m : ℕ` and `x : ℝ`,
`walshFun n x * walshFun m x = walshFun (n ^^^ m) x`. -/
theorem walshFun_mul_eq_xor (n m : ℕ) (x : ℝ) :
    walshFun n x * walshFun m x = walshFun (n ^^^ m) x := by
  let M : ℕ := max n m + 1
  have hn : n < 2 ^ M :=
    lt_of_le_of_lt (le_trans (le_max_left n m) (Nat.le_succ _)) Nat.lt_two_pow_self
  have hm : m < 2 ^ M :=
    lt_of_le_of_lt (le_trans (le_max_right n m) (Nat.le_succ _)) Nat.lt_two_pow_self
  have hxor : n ^^^ m < 2 ^ M := Nat.xor_lt_two_pow hn hm
  rw [walshFun_eq_prod_range hn, walshFun_eq_prod_range hm, walshFun_eq_prod_range hxor,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hbit := Nat.testBit_xor n m i
  rw [testBit_eq_div_two_pow_mod_two, testBit_eq_div_two_pow_mod_two,
    testBit_eq_div_two_pow_mod_two] at hbit
  have hb1 : (n / 2 ^ i) % 2 < 2 := Nat.mod_lt _ (by omega)
  have hb2 : (m / 2 ^ i) % 2 < 2 := Nat.mod_lt _ (by omega)
  have hb3 : ((n ^^^ m) / 2 ^ i) % 2 < 2 := Nat.mod_lt _ (by omega)
  interval_cases (n / 2 ^ i) % 2 <;> interval_cases (m / 2 ^ i) % 2 <;>
    interval_cases ((n ^^^ m) / 2 ^ i) % 2 <;> simp at hbit
  all_goals simp only [pow_zero, pow_one, mul_one, one_mul]
  rw [← sq, rademacherFun_sq]

/-- Complex Walsh XOR multiplicativity: `walshC n x * walshC m x = walshC (n ^^^ m) x`. -/
theorem walshC_mul_walshC (n m : ℕ) (x : ℝ) :
    walshC n x * walshC m x = walshC (n ^^^ m) x := by
  rw [walshC_def, walshC_def, walshC_def, ← Complex.ofReal_mul, walshFun_mul_eq_xor]

/-- Shifted Walsh factorization: if `m < 2 ^ s`, adding `2 ^ s` multiplies `walshFun m` by
`rademacherFun (s + 1)`. -/
theorem walshFun_two_pow_add {s m : ℕ} (hm : m < 2 ^ s) (x : ℝ) :
    walshFun (2 ^ s + m) x = rademacherFun (s + 1) x * walshFun m x := by
  have hlt : 2 ^ s + m < 2 ^ (s + 1) := by rw [pow_succ]; omega
  rw [walshFun_eq_prod_range hlt, Finset.prod_range_succ, walshFun_eq_prod_range hm]
  have htop : (2 ^ s + m) / 2 ^ s = 1 := by simpa using div_two_pow_add_of_lt (q := 1) (j := 0) hm
  have hlow : ∏ i ∈ Finset.range s, rademacherFun (i + 1) x ^ (((2 ^ s + m) / 2 ^ i) % 2) =
      ∏ i ∈ Finset.range s, rademacherFun (i + 1) x ^ ((m / 2 ^ i) % 2) := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    simpa using congrArg (fun e ↦ rademacherFun (i + 1) x ^ e)
      (div_two_pow_mod_two_of_lt (q := 1) hm hi)
  rw [htop, hlow]; simp [mul_comm]

/-- Quadratic bent sign `∏_{i < k} (-1)^{b_{2i}(n) b_{2i+1}(n)}` in `{ -1, 1 }`. -/
def bentSign (k n : ℕ) : ℝ :=
  ∏ i ∈ Finset.range k,
    if (n / 2 ^ (2 * i)) % 2 = 1 ∧ (n / 2 ^ (2 * i + 1)) % 2 = 1 then -1 else 1

/-- Unfolding lemma for `bentSign`. -/
theorem bentSign_def (k n : ℕ) :
    bentSign k n = ∏ i ∈ Finset.range k,
      if (n / 2 ^ (2 * i)) % 2 = 1 ∧ (n / 2 ^ (2 * i + 1)) % 2 = 1 then -1 else 1 := by
  rw [bentSign]

@[simp]
theorem abs_bentSign (k n : ℕ) : |bentSign k n| = 1 := by
  rw [bentSign_def, Finset.abs_prod]
  exact Finset.prod_eq_one fun _ _ ↦ by split_ifs <;> norm_num

@[simp]
theorem bentSign_sq (k n : ℕ) : bentSign k n ^ 2 = 1 := by
  rw [← sq_abs, abs_bentSign, one_pow]

theorem norm_bentSign_complex (k n : ℕ) : ‖(bentSign k n : ℂ)‖ = 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_bentSign]

private theorem bentSign_succ_shift (k q m : ℕ) (hm : m < 2 ^ (2 * k)) :
    bentSign (k + 1) (q * 2 ^ (2 * k) + m) =
      bentSign k m * (if q % 2 = 1 ∧ (q / 2) % 2 = 1 then -1 else 1) := by
  rw [bentSign_def, Finset.prod_range_succ, bentSign_def]
  congr 1
  · refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    rw [div_two_pow_mod_two_of_lt hm (by omega), div_two_pow_mod_two_of_lt hm (by omega)]
  · have h0 : (q * 2 ^ (2 * k) + m) / 2 ^ (2 * k) = q := by
      simpa using div_two_pow_add_of_lt (q := q) (j := 0) hm
    have h1 : (q * 2 ^ (2 * k) + m) / 2 ^ (2 * k + 1) = q / 2 := by
      simpa using div_two_pow_add_of_lt (q := q) (j := 1) hm
    rw [h0, h1]

private theorem walshFun_four_shift {s q m : ℕ} (hq : q < 4) (hm : m < 2 ^ s) (x : ℝ) :
    walshFun (q * 2 ^ s + m) x = walshFun m x *
      (rademacherFun (s + 1) x ^ (q % 2) * rademacherFun (s + 2) x ^ ((q / 2) % 2)) := by
  have hlt : q * 2 ^ s + m < 2 ^ (s + 2) := by
    have hq_le : q * 2 ^ s ≤ 3 * 2 ^ s := Nat.mul_le_mul_right (2 ^ s) (by omega)
    have hpow : 2 ^ (s + 2) = 4 * 2 ^ s := by ring
    omega
  rw [walshFun_eq_prod_range hlt, Finset.prod_range_succ, Finset.prod_range_succ,
    walshFun_eq_prod_range hm]
  have hlow : ∏ i ∈ Finset.range s, rademacherFun (i + 1) x ^ (((q * 2 ^ s + m) / 2 ^ i) % 2) =
      ∏ i ∈ Finset.range s, rademacherFun (i + 1) x ^ ((m / 2 ^ i) % 2) := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    rw [div_two_pow_mod_two_of_lt hm hi]
  have h0 : (q * 2 ^ s + m) / 2 ^ s = q := by
    simpa using div_two_pow_add_of_lt (q := q) (j := 0) hm
  have h1 : (q * 2 ^ s + m) / 2 ^ (s + 1) = q / 2 := by
    simpa using div_two_pow_add_of_lt (q := q) (j := 1) hm
  rw [hlow, h0, h1, mul_assoc]

/-- **Product factorization of bent Walsh polynomials**: the `2^{2k}`-term bent Walsh sum factors
into `k` four-term Rademacher blocks of constant modulus `2`. -/
theorem sum_bentSign_mul_walshFun (k : ℕ) (x : ℝ) :
    ∑ n ∈ Finset.range (2 ^ (2 * k)), bentSign k n * walshFun n x =
      ∏ i ∈ Finset.range k,
        (1 + rademacherFun (2 * i + 1) x + rademacherFun (2 * i + 2) x -
          rademacherFun (2 * i + 1) x * rademacherFun (2 * i + 2) x) := by
  induction k with
  | zero => simp [bentSign_def]
  | succ k ih =>
    let N : ℕ := 2 ^ (2 * k)
    have hpow : 2 ^ (2 * (k + 1)) = N + N + N + N := by dsimp only [N]; ring
    rw [hpow, Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add,
      Finset.prod_range_succ, ← ih]
    have h0 : ∑ m ∈ Finset.range N, bentSign (k + 1) m * walshFun m x =
        ∑ m ∈ Finset.range N, bentSign k m * walshFun m x :=
      Finset.sum_congr rfl fun m hm ↦ by
        have hb := bentSign_succ_shift k 0 m (Finset.mem_range.mp hm)
        simpa using congrArg (· * walshFun m x) hb
    have h1 : ∑ m ∈ Finset.range N, bentSign (k + 1) (N + m) * walshFun (N + m) x =
        (∑ m ∈ Finset.range N, bentSign k m * walshFun m x) * rademacherFun (2 * k + 1) x := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hb := bentSign_succ_shift k 1 m (Finset.mem_range.mp hm)
      have hw := walshFun_four_shift (q := 1) (by omega) (Finset.mem_range.mp hm) x
      simp only [one_mul] at hb hw
      rw [hb, hw]; norm_num; ring
    have h2 : ∑ m ∈ Finset.range N, bentSign (k + 1) (N + N + m) * walshFun (N + N + m) x =
        (∑ m ∈ Finset.range N, bentSign k m * walshFun m x) * rademacherFun (2 * k + 2) x := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [show N + N + m = 2 * N + m by ring,
        bentSign_succ_shift k 2 m (Finset.mem_range.mp hm),
        walshFun_four_shift (q := 2) (by omega) (Finset.mem_range.mp hm) x]
      norm_num; ring
    have h3 : ∑ m ∈ Finset.range N, bentSign (k + 1) (N + N + N + m) *
          walshFun (N + N + N + m) x =
        -(∑ m ∈ Finset.range N, bentSign k m * walshFun m x) *
          (rademacherFun (2 * k + 1) x * rademacherFun (2 * k + 2) x) := by
      rw [← Finset.sum_neg_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [show N + N + N + m = 3 * N + m by ring,
        bentSign_succ_shift k 3 m (Finset.mem_range.mp hm),
        walshFun_four_shift (q := 3) (by omega) (Finset.mem_range.mp hm) x]
      norm_num; ring
    rw [h0, h1, h2, h3]; ring

/-- **Constant modulus of bent Walsh polynomials**: for every `k : ℕ` and every `x : ℝ`,
`|∑_{n < 2^{2k}} bentSign k n * walshFun n x| = 2^k`. -/
theorem abs_sum_bentSign_mul_walshFun (k : ℕ) (x : ℝ) :
    |∑ n ∈ Finset.range (2 ^ (2 * k)), bentSign k n * walshFun n x| = (2 : ℝ) ^ k := by
  rw [sum_bentSign_mul_walshFun, Finset.abs_prod]
  have hfac : ∀ i ∈ Finset.range k,
      |1 + rademacherFun (2 * i + 1) x + rademacherFun (2 * i + 2) x -
        rademacherFun (2 * i + 1) x * rademacherFun (2 * i + 2) x| = 2 := by
    intro i _
    rcases sq_eq_one_iff.mp (rademacherFun_sq (2 * i + 1) x) with hu | hu <;>
      rcases sq_eq_one_iff.mp (rademacherFun_sq (2 * i + 2) x) with hv | hv <;>
      rw [hu, hv] <;> norm_num
  rw [Finset.prod_congr rfl hfac, Finset.prod_const, Finset.card_range]

/-- Shifted bent Walsh polynomial in `Lp ℂ p unitIntervalVolume`, supported on the dyadic frequency
block `[2^{2k+1}, 2^{2k+1} + 2^{2k})`. -/
noncomputable def bentPoly (p : ℝ≥0∞) (k : ℕ) : Lp ℂ p unitIntervalVolume :=
  ∑ m ∈ Finset.range (2 ^ (2 * k)), (bentSign k m : ℂ) • walshLp p (2 ^ (2 * k + 1) + m)

/-- Unfolding lemma for `bentPoly`. -/
theorem bentPoly_def (p : ℝ≥0∞) (k : ℕ) :
    bentPoly p k =
      ∑ m ∈ Finset.range (2 ^ (2 * k)), (bentSign k m : ℂ) • walshLp p (2 ^ (2 * k + 1) + m) := by
  rw [bentPoly]

theorem coeFn_bentPoly (p : ℝ≥0∞) (k : ℕ) :
    (⇑(bentPoly p k) : ℝ → ℂ) =ᵐ[unitIntervalVolume] fun x ↦
      ∑ m ∈ Finset.range (2 ^ (2 * k)),
        (bentSign k m : ℂ) * walshC (2 ^ (2 * k + 1) + m) x := by
  rw [bentPoly_def]
  exact coeFn_finsetSum_smul_walshLp p (Finset.range (2 ^ (2 * k)))
    (fun m ↦ (bentSign k m : ℂ)) (fun m ↦ 2 ^ (2 * k + 1) + m)

/-- Almost everywhere on `(0, 1)`, `bentPoly p k` has pointwise norm `2^k`. -/
theorem ae_norm_bentPoly (p : ℝ≥0∞) (k : ℕ) :
    ∀ᵐ x ∂unitIntervalVolume, ‖bentPoly p k x‖ = (2 : ℝ) ^ k := by
  filter_upwards [coeFn_bentPoly p k] with x hx
  rw [hx]
  have hpt : ∑ m ∈ Finset.range (2 ^ (2 * k)),
      (bentSign k m : ℂ) * walshC (2 ^ (2 * k + 1) + m) x =
      ((rademacherFun (2 * k + 2) x *
        ∑ m ∈ Finset.range (2 ^ (2 * k)), bentSign k m * walshFun m x : ℝ) : ℂ) := by
    push_cast; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm' : m < 2 ^ (2 * k + 1) :=
      lt_trans (Finset.mem_range.mp hm) (Nat.pow_lt_pow_right (by omega) (by omega))
    rw [walshC_def, walshFun_two_pow_add hm' x]; push_cast; ring
  rw [hpt, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_rademacherFun, one_mul,
    abs_sum_bentSign_mul_walshFun]

/-- For every `1 ≤ p ≤ ∞` and `k : ℕ`, `‖bentPoly p k‖_{L^p[0, 1]} = 2^k`. -/
@[simp]
theorem norm_bentPoly (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ) :
    ‖bentPoly p k‖ = (2 : ℝ) ^ k := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  rw [Lp.norm_def]
  have hconst : eLpNorm (bentPoly p k) p unitIntervalVolume = ENNReal.ofReal ((2 : ℝ) ^ k) := by
    calc eLpNorm (bentPoly p k) p unitIntervalVolume
        = eLpNorm (fun _ : ℝ ↦ (2 : ℝ) ^ k) p unitIntervalVolume := by
          refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) aestronglyMeasurable_const ?_
          filter_upwards [ae_norm_bentPoly p k] with x hx
          rw [hx, Real.norm_of_nonneg (by positivity)]
      _ = ENNReal.ofReal ((2 : ℝ) ^ k) := by
          rw [eLpNorm_const (c := (2 : ℝ) ^ k) hp0 (NeZero.ne unitIntervalVolume), measure_univ,
            ENNReal.one_rpow, mul_one, ← ofReal_norm, Real.norm_of_nonneg (by positivity)]
  rw [hconst, ENNReal.toReal_ofReal (by positivity)]

end BentPolynomials

section DisproofSynthesis

theorem log_two_bentBlock {k m : ℕ} (hm : m < 2 ^ (2 * k)) :
    Nat.log 2 (2 ^ (2 * k + 1) + m) = 2 * k + 1 := by
  have hpos : 0 < 2 ^ (2 * k + 1) := Nat.two_pow_pos _
  have hlt : 2 ^ (2 * k + 1) + m < 2 ^ (2 * k + 2) := by
    have hstep : 2 ^ (2 * k) < 2 ^ (2 * k + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
    have hpow : 2 ^ (2 * k + 2) = 2 ^ (2 * k + 1) + 2 ^ (2 * k + 1) := by ring
    omega
  exact log_two_eq_of_Ico (by omega) (by omega) hlt

/-- The dyadic frequency blocks `[2^{2k+1}, 2^{2k+1} + 2^{2k})` are pairwise disjoint across
`k : ℕ`. -/
theorem pairwise_disjoint_bentBlock :
    Pairwise fun k₁ k₂ : ℕ ↦
      Disjoint (Set.Ico (2 ^ (2 * k₁ + 1)) (2 ^ (2 * k₁ + 1) + 2 ^ (2 * k₁)))
        (Set.Ico (2 ^ (2 * k₂ + 1)) (2 ^ (2 * k₂ + 1) + 2 ^ (2 * k₂))) := by
  intro k₁ k₂ hk
  rw [Set.disjoint_left]
  intro n hn₁ hn₂
  rw [Set.mem_Ico] at hn₁ hn₂
  have h1 := log_two_bentBlock (k := k₁) (m := n - 2 ^ (2 * k₁ + 1)) (by omega)
  have h2 := log_two_bentBlock (k := k₂) (m := n - 2 ^ (2 * k₂ + 1)) (by omega)
  rw [Nat.add_sub_of_le hn₁.1] at h1
  rw [Nat.add_sub_of_le hn₂.1] at h2
  omega

/-- **Refutation of Lemma 2.4 (`\label{lem:synthesis}`, finite-polynomial form)**: for every
`1 < p < 2`, there is no constant `C > 0` bounding `‖∑_{n < N} c_n W_n‖_{L^p[0, 1]}` by
`C * (∑_{n < N} ‖c_n‖^{p'})^{1/p'}` (`p' = p / (p - 1)`). -/
theorem not_walsh_synthesis_finset_bound {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (c : ℕ → ℂ),
      ‖∑ n ∈ Finset.range N, c n • walshLp (ENNReal.ofReal p) n‖ ≤
        C * (∑ n ∈ Finset.range N, ‖c n‖ ^ (p / (p - 1))) ^ ((p - 1) / p) := by
  have _ : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp1.le
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp1
  rintro ⟨C, _hC, hbound⟩
  have hpow_le : ∀ k : ℕ, ((2 : ℝ) ^ ((2 - p) / p)) ^ k ≤ C := by
    intro k
    let B : ℕ := 2 ^ (2 * k + 1)
    let L : ℕ := 2 ^ (2 * k)
    let c : ℕ → ℂ := fun n ↦ if B ≤ n then (bentSign k (n - B) : ℂ) else 0
    have hb := hbound (B + L) c
    have hlhs : ∑ n ∈ Finset.range (B + L), c n • walshLp (ENNReal.ofReal p) n =
        bentPoly (ENNReal.ofReal p) k := by
      rw [Finset.sum_range_add, bentPoly_def]
      have hzero : ∑ n ∈ Finset.range B, c n • walshLp (ENNReal.ofReal p) n = 0 :=
        Finset.sum_eq_zero fun n hn ↦ by
          have hnot : ¬ B ≤ n := by have := Finset.mem_range.mp hn; omega
          simp [c, hnot]
      rw [hzero, zero_add]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hle : B ≤ B + m := Nat.le_add_right B m
      dsimp only [c, B] at hle ⊢
      simp [hle]
    have hrhs_sum : ∑ n ∈ Finset.range (B + L), ‖c n‖ ^ (p / (p - 1)) = (2 : ℝ) ^ (2 * k) := by
      rw [Finset.sum_range_add]
      have hq0 : p / (p - 1) ≠ 0 := (div_pos hp0 hp1_pos).ne'
      have hzero : ∑ n ∈ Finset.range B, ‖c n‖ ^ (p / (p - 1)) = 0 :=
        Finset.sum_eq_zero fun n hn ↦ by
          have hnot : ¬ B ≤ n := by have := Finset.mem_range.mp hn; omega
          simp [c, hnot, Real.zero_rpow hq0]
      have hone : ∑ m ∈ Finset.range L, ‖c (B + m)‖ ^ (p / (p - 1)) = (2 : ℝ) ^ (2 * k) := by
        have hterm : ∀ m ∈ Finset.range L, ‖c (B + m)‖ ^ (p / (p - 1)) = 1 := fun m _ ↦ by
          have hle : B ≤ B + m := Nat.le_add_right B m
          simp [c, hle]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          mul_one]
        dsimp only [L]; push_cast; rfl
      rw [hzero, zero_add, hone]
    rw [hlhs, norm_bentPoly, hrhs_sum] at hb
    have hrpow : ((2 : ℝ) ^ (2 * k)) ^ ((p - 1) / p) =
        ((2 : ℝ) ^ (2 * (p - 1) / p)) ^ k := by
      rw [← Real.rpow_natCast 2 (2 * k), ← Real.rpow_mul zero_le_two,
        ← Real.rpow_natCast _ k, ← Real.rpow_mul zero_le_two]
      congr 1; push_cast; ring
    rw [hrpow] at hb
    have hden_pos : 0 < ((2 : ℝ) ^ (2 * (p - 1) / p)) ^ k := by positivity
    have hquot : (2 : ℝ) ^ k / ((2 : ℝ) ^ (2 * (p - 1) / p)) ^ k =
        ((2 : ℝ) ^ ((2 - p) / p)) ^ k := by
      have h1 : (2 : ℝ) ^ k = ((2 : ℝ) ^ (1 : ℝ)) ^ k := by simp
      rw [h1, two_rpow_div_two_rpow_pow]
      congr 2; field_simp [hp0.ne']; ring
    rw [← hquot, div_le_iff₀ hden_pos]
    linarith
  exact not_forall_pow_le_of_one_lt
    (Real.one_lt_rpow one_lt_two (div_pos (sub_pos.mpr hp2) hp0)) hpow_le

/-- **Refutation of Lemma 2.4 (`\label{lem:synthesis}`, `ℓ^{p'}` series form)**: for every
`1 < p < 2` and `p' = p / (p - 1)`, there is no constant `C > 0` such that every `c ∈ ℓ^{p'}`
has a convergent Walsh series in `L^p[0, 1]` satisfying `‖∑' n, c_n W_n‖_{L^p} ≤ C * ‖c‖_{ℓ^{p'}}`.
-/
theorem not_walsh_synthesis_holderConjugate {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) :
    have _ : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp1.le
    ¬ ∃ C : ℝ, 0 < C ∧
      ∀ c : lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal (p / (p - 1))),
        Summable (fun n : ℕ ↦ c n • walshLp (ENNReal.ofReal p) n) ∧
          ‖∑' n : ℕ, c n • walshLp (ENNReal.ofReal p) n‖ ≤ C * ‖c‖ := by
  dsimp only
  let _ : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp1.le
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp1
  have hq_pos : 0 < p / (p - 1) := div_pos hp0 hp1_pos
  let q : ℝ≥0∞ := ENNReal.ofReal (p / (p - 1))
  have hqr : q.toReal = p / (p - 1) := ENNReal.toReal_ofReal hq_pos.le
  have hqr_pos : 0 < q.toReal := hqr ▸ hq_pos
  rintro ⟨C, hC, hlp⟩
  refine not_walsh_synthesis_finset_bound hp1 hp2 ⟨C, hC, fun N c₀ ↦ ?_⟩
  let f : ℕ → ℂ := fun n ↦ if n ∈ Finset.range N then c₀ n else 0
  have hf_mem : ∀ {n}, n ∈ Finset.range N → f n = c₀ n := fun hn ↦ by
    dsimp only [f]; rw [ite_eq_left_iff]; exact fun h ↦ (h hn).elim
  have hf_nmem : ∀ {n}, n ∉ Finset.range N → f n = 0 := fun hn ↦ by
    dsimp only [f]; rw [ite_eq_right_iff]; exact fun h ↦ (hn h).elim
  have hf_sum : Summable fun n : ℕ ↦ ‖f n‖ ^ q.toReal :=
    summable_of_ne_finset_zero (s := Finset.range N) fun n hn ↦ by
      rw [hf_nmem hn, norm_zero, Real.zero_rpow hqr_pos.ne']
  let c : lp (fun _ : ℕ ↦ ℂ) q := ⟨f, (memℓp_gen_iff hqr_pos).mpr hf_sum⟩
  have htsum_lp : ∑' n : ℕ, c n • walshLp (ENNReal.ofReal p) n =
      ∑ n ∈ Finset.range N, c₀ n • walshLp (ENNReal.ofReal p) n := by
    rw [tsum_eq_sum (s := Finset.range N)]
    · exact Finset.sum_congr rfl fun n hn ↦ by
        change f n • walshLp (ENNReal.ofReal p) n = _; rw [hf_mem hn]
    · intro n hn; change f n • walshLp (ENNReal.ofReal p) n = 0; rw [hf_nmem hn, zero_smul]
  have hc_norm : ‖c‖ = (∑ n ∈ Finset.range N, ‖c₀ n‖ ^ (p / (p - 1))) ^ ((p - 1) / p) := by
    rw [lp.norm_eq_tsum_rpow hqr_pos, hqr]
    have hts : ∑' n : ℕ, ‖c n‖ ^ (p / (p - 1)) =
        ∑ n ∈ Finset.range N, ‖c₀ n‖ ^ (p / (p - 1)) := by
      rw [tsum_eq_sum (s := Finset.range N)]
      · exact Finset.sum_congr rfl fun n hn ↦ by
          change ‖f n‖ ^ (p / (p - 1)) = _; rw [hf_mem hn]
      · intro n hn; change ‖f n‖ ^ (p / (p - 1)) = 0
        rw [hf_nmem hn, norm_zero, Real.zero_rpow hq_pos.ne']
    rw [hts, one_div_div]
  have hb := (hlp c).2
  rwa [htsum_lp, hc_norm] at hb

private noncomputable def divergentSynthesisSeq (n : ℕ) : ℂ :=
  let d := Nat.log 2 n
  if d % 2 = 1 ∧ n - 2 ^ d < 2 ^ (d - 1) then
    ((((2 : ℝ) ^ ((d - 1) / 2))⁻¹ * bentSign ((d - 1) / 2) (n - 2 ^ d) : ℝ) : ℂ)
  else 0

private theorem divergentSynthesisSeq_block {k m : ℕ} (hm : m < 2 ^ (2 * k)) :
    divergentSynthesisSeq (2 ^ (2 * k + 1) + m) =
      ((((2 : ℝ) ^ k)⁻¹ * bentSign k m : ℝ) : ℂ) := by
  dsimp only [divergentSynthesisSeq]
  rw [log_two_bentBlock hm]
  have hmod : (2 * k + 1) % 2 = 1 := by omega
  have hsub : 2 ^ (2 * k + 1) + m - 2 ^ (2 * k + 1) = m := Nat.add_sub_cancel_left _ _
  simp [hmod, hsub, hm]

/-- **Divergence of Walsh synthesis in `L^p[0, 1]` for `1 < p < 2`**: for every `1 < p < 2`, there
exists a single sequence `c ∈ ℓ^{p'}` (`p' = p / (p - 1)`) whose Walsh terms `c_n W_n` are not
summable in `L^p[0, 1]`. -/
theorem exists_memℓp_not_summable_walshLp {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) :
    have _ : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp1.le
    ∃ c : lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal (p / (p - 1))),
      ¬ Summable (fun n : ℕ ↦ c n • walshLp (ENNReal.ofReal p) n) := by
  dsimp only
  let _ : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp1.le
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp1
  let q_real : ℝ := p / (p - 1)
  have hq_pos : 0 < q_real := div_pos hp0 hp1_pos
  have hq_gt_two : 2 < q_real := by dsimp only [q_real]; rw [lt_div_iff₀ hp1_pos]; linarith
  let q : ℝ≥0∞ := ENNReal.ofReal q_real
  have hqr : q.toReal = q_real := ENNReal.toReal_ofReal hq_pos.le
  have hqr_pos : 0 < q.toReal := hqr ▸ hq_pos
  let r : ℝ := (2 : ℝ) ^ (2 - q_real)
  have hr_sum : Summable (fun k : ℕ ↦ r ^ k) :=
    summable_geometric_of_lt_one (by positivity)
      (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
  have hc_sum : Summable (fun n : ℕ ↦ ‖divergentSynthesisSeq n‖ ^ q.toReal) := by
    rw [hqr]
    refine summable_of_sum_le (fun _ ↦ by positivity) (c := ∑' k : ℕ, r ^ k) fun S ↦ ?_
    let K : ℕ := S.sup id + 1
    let blk : ℕ → Finset ℕ := fun k ↦
      (Finset.range (2 ^ (2 * k))).image (fun m ↦ 2 ^ (2 * k + 1) + m)
    let U : Finset ℕ := (Finset.range K).biUnion blk
    have hsub : ∑ n ∈ S, ‖divergentSynthesisSeq n‖ ^ q_real ≤
        ∑ n ∈ U, ‖divergentSynthesisSeq n‖ ^ q_real := by
      have hS_eq : ∑ n ∈ S, ‖divergentSynthesisSeq n‖ ^ q_real =
          ∑ n ∈ S ∩ U, ‖divergentSynthesisSeq n‖ ^ q_real := by
        symm
        refine Finset.sum_subset Finset.inter_subset_left fun n hn hnot ↦ ?_
        by_contra hne
        have hcn0 : divergentSynthesisSeq n ≠ 0 := fun h0 ↦ by
          rw [h0, norm_zero, Real.zero_rpow hq_pos.ne'] at hne; exact hne rfl
        have hnU : n ∈ U := by
          dsimp only [divergentSynthesisSeq] at hcn0
          set d := Nat.log 2 n
          by_cases hcond : d % 2 = 1 ∧ n - 2 ^ d < 2 ^ (d - 1)
          · obtain ⟨hd_odd, hm_lt⟩ := hcond
            obtain ⟨hd_le, _⟩ := Ico_of_log_two_eq (d := d) (by omega) rfl
            let k := (d - 1) / 2
            have hd_eq : d = 2 * k + 1 := by omega
            have hd1 : d - 1 = 2 * k := by omega
            have hm_lt' : n - 2 ^ (2 * k + 1) < 2 ^ (2 * k) := by
              rw [← hd_eq, ← hd1]; exact hm_lt
            rw [hd_eq] at hd_le
            have hn_le : n ≤ S.sup id := Finset.le_sup (f := id) hn
            have h2k : 2 * k + 1 < 2 ^ (2 * k + 1) := Nat.lt_two_pow_self
            have hk_lt : k < K := by dsimp only [K]; omega
            refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hk_lt, ?_⟩
            refine Finset.mem_image.mpr ⟨n - 2 ^ (2 * k + 1), Finset.mem_range.mpr hm_lt', ?_⟩
            omega
          · simp [hcond] at hcn0
        exact hnot (Finset.mem_inter.mpr ⟨hn, hnU⟩)
      rw [hS_eq]
      exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
        fun _ _ _ ↦ by positivity
    refine hsub.trans ?_
    have hdisj : (Finset.range K : Set ℕ).PairwiseDisjoint blk := by
      intro k₁ _ k₂ _ hk
      change Disjoint (blk k₁) (blk k₂)
      rw [Finset.disjoint_left]
      intro n hn₁ hn₂
      rcases Finset.mem_image.mp hn₁ with ⟨m₁, hm₁, rfl⟩
      rcases Finset.mem_image.mp hn₂ with ⟨m₂, hm₂, heq⟩
      rw [Finset.mem_range] at hm₁ hm₂
      have h1 : 2 ^ (2 * k₁ + 1) + m₁ ∈
          Set.Ico (2 ^ (2 * k₁ + 1)) (2 ^ (2 * k₁ + 1) + 2 ^ (2 * k₁)) := ⟨by omega, by omega⟩
      have h2 : 2 ^ (2 * k₁ + 1) + m₁ ∈
          Set.Ico (2 ^ (2 * k₂ + 1)) (2 ^ (2 * k₂ + 1) + 2 ^ (2 * k₂)) := by
        rw [← heq]; exact ⟨by omega, by omega⟩
      exact (Set.disjoint_left.mp (pairwise_disjoint_bentBlock hk)) h1 h2
    rw [Finset.sum_biUnion hdisj]
    have hblk_eq : ∀ k ∈ Finset.range K,
        ∑ n ∈ blk k, ‖divergentSynthesisSeq n‖ ^ q_real = r ^ k := by
      intro k _
      dsimp only [blk]
      rw [Finset.sum_image (fun a _ b _ h ↦ Nat.add_left_cancel h)]
      have hterm : ∀ m ∈ Finset.range (2 ^ (2 * k)),
          ‖divergentSynthesisSeq (2 ^ (2 * k + 1) + m)‖ ^ q_real =
            (((2 : ℝ) ^ k)⁻¹) ^ q_real := fun m hm ↦ by
        rw [divergentSynthesisSeq_block (Finset.mem_range.mp hm), Complex.norm_real,
          Real.norm_eq_abs, abs_mul, abs_bentSign, mul_one, abs_of_nonneg (by positivity)]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      dsimp only [r]
      have h1 : ((2 ^ (2 * k) : ℕ) : ℝ) = ((2 : ℝ) ^ (2 : ℝ)) ^ k := by
        push_cast; rw [pow_mul]; norm_num
      have h2 : (((2 : ℝ) ^ k)⁻¹) ^ q_real = (((2 : ℝ) ^ q_real) ^ k)⁻¹ := by
        rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast 2 k,
          ← Real.rpow_mul zero_le_two, mul_comm (k : ℝ) q_real, Real.rpow_mul zero_le_two,
          Real.rpow_natCast]
      rw [h1, h2, ← div_eq_mul_inv, two_rpow_div_two_rpow_pow]
    rw [Finset.sum_congr rfl hblk_eq]
    exact hr_sum.sum_le_tsum (Finset.range K) (fun _ _ ↦ by positivity)
  refine ⟨⟨divergentSynthesisSeq, (memℓp_gen_iff hqr_pos).mpr hc_sum⟩, fun hsumm ↦ ?_⟩
  obtain ⟨s, hs⟩ := (summable_iff_vanishing_norm.mp hsumm) 1 zero_lt_one
  let k : ℕ := s.sup id + 1
  have hk_gt : s.sup id < k := by dsimp only [k]; omega
  let t : Finset ℕ := (Finset.range (2 ^ (2 * k))).image (fun m ↦ 2 ^ (2 * k + 1) + m)
  have hdisj : Disjoint t s := by
    rw [Finset.disjoint_left]
    intro n hnt hns
    rcases Finset.mem_image.mp hnt with ⟨m, _, rfl⟩
    have hle : 2 ^ (2 * k + 1) + m ≤ s.sup id := Finset.le_sup (f := id) hns
    have hpow : 2 * k + 1 < 2 ^ (2 * k + 1) := Nat.lt_two_pow_self
    omega
  have hlt := hs t hdisj
  have hsum_t : ∑ n ∈ t, divergentSynthesisSeq n • walshLp (ENNReal.ofReal p) n =
      ((2 : ℂ) ^ k)⁻¹ • bentPoly (ENNReal.ofReal p) k := by
    dsimp only [t]
    rw [Finset.sum_image (fun a _ b _ h ↦ Nat.add_left_cancel h), bentPoly_def, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [divergentSynthesisSeq_block (Finset.mem_range.mp hm)]
    push_cast; rw [smul_smul]
  change ‖∑ n ∈ t, divergentSynthesisSeq n • walshLp (ENNReal.ofReal p) n‖ < 1 at hlt
  have hnorm_inv : ‖((2 : ℂ) ^ k)⁻¹‖ = ((2 : ℝ) ^ k)⁻¹ := by simp
  rw [hsum_t, norm_smul, norm_bentPoly, hnorm_inv, inv_mul_cancel₀ (by positivity)] at hlt
  linarith

end DisproofSynthesis

end Papers.arxiv_2602_22844

end
