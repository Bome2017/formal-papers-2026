module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Wright, "$(a,a)$-Carmichael numbers
   and greatest common divisors of $p-a$", arXiv:2607.02738 (v2),
   https://arxiv.org/abs/2607.02738. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_02738.Defs
public import Papers.arxiv_2607_02738.PrimePools
public import Papers.arxiv_2607_02738.SmoothModuli

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 7 Auxiliary Prime $P \equiv a \pmod{L_1 L_2 k_1 k_2 \nu}$ and Cofactor $k_3$

This module formalizes Section 7 (*"Bounding $P$"*) of Thomas Wright, *"$(a,a)$-Carmichael numbers
and greatest common divisors of $p-a$"* (`arXiv:2607.02738v2`), building on
`Papers.arxiv_2607_02738.PrimePools` and `Papers.arxiv_2607_02738.SmoothModuli` under standard
Lean axioms.

It defines the base modulus `baseModulus` ($M = L_1 L_2 k_1 k_2 \nu$), the smallest prime
`constructedPrimeP` ($P > a$ with $P \equiv a \pmod{M}$), and the positive cofactor `constructedK₃`
($k_3 = (P - a) / M \ge 1$), verifies unconditional coprimality `isCoprime_shift_baseModulus`,
proves Lemma 7 (`eventually_constructedPrimeP_spec`) using Chebyshev's $\theta$ lower bound to
handle $a > 0$, and provides explicit counterexamples for the omitted $\gcd(k_1 k_2, a) = 1$ and
$P > a$ requirements.

## Main declarations

- `Papers.arxiv_2607_02738.baseModulus` (`baseModulus_def`, `baseModulus_pos`),
  `Papers.arxiv_2607_02738.constructedPrimeP` (`constructedPrimeP_def`),
  `Papers.arxiv_2607_02738.constructedK₃` (`constructedK₃_def`):
  base modulus $L_1 L_2 k_1 k_2 \nu$, auxiliary prime $P > a$, and cofactor $k_3 \ge 1$.
- `Papers.arxiv_2607_02738.isCoprime_shift_baseModulus`: coprimality `(a, baseModulus) = 1`.
- `Papers.arxiv_2607_02738.not_prime_mul_three_add_three`,
  `Papers.arxiv_2607_02738.isLeast_prime_modEq_two`: Section 7 counterexamples when
  $\gcd(k_1 k_2, a) = 1$ or $P > a$ is omitted.
- `Papers.arxiv_2607_02738.eventually_constructedPrimeP_spec`: Section 7 Lemma 7 proving
  primality, congruence, `1 ≤ k₃`, `k₃ ≤ z ^ (2 * A * log z)`, and the upper bound on `P`.

## Source correspondence

`aa_carm_with_fixed_GCD_7_final_copy.tex` (`arXiv:2607.02738v2`):
- Section 7 (*"Bounding $P$"*, lines 455--477): `baseModulus`, `constructedPrimeP`, `constructedK₃`,
  `isCoprime_shift_baseModulus`, `not_prime_mul_three_add_three`, `isLeast_prime_modEq_two`, and
  `eventually_constructedPrimeP_spec`.

## Formalization notes

- Section 7 (lines 457--462) chooses `P` as the smallest prime `≡ a (mod L₁ * L₂ * k₁ * k₂ * ν)`
  without enforcing `gcd(k₁ * k₂, a) = 1` or `k₃ ≥ 1` (`P > a`); at `a = 3, ν = 2, k₁ = 3`,
  `3 ∣ M * k₃ + 3 > 3` has no prime for `k₃ ≥ 1` (`not_prime_mul_three_add_three`), and at
  `a = 2`, `P = 2` is the least prime `≡ 2 (mod M)` giving `k₃ = 0` (`isLeast_prime_modEq_two`).
-/

public section

namespace Papers.arxiv_2607_02738

/-! ### 1. Base Modulus $M$, Auxiliary Prime $P$, and Cofactor $k_3$ -/

/-- The modulus $L_1 L_2 k_1 k_2 \nu$ used to define $P \equiv a \pmod{L_1 L_2 k_1 k_2 \nu}$. -/
noncomputable def baseModulus (A : ℝ) (z ν : ℕ) (a : ℤ) : ℕ :=
  modulusL₁ A z * modulusL₂ A z * constructedK₁ A z ν a * constructedK₂ A z ν a * ν

/-- Definitional equality for `baseModulus`. -/
theorem baseModulus_def (A : ℝ) (z ν : ℕ) (a : ℤ) :
    baseModulus A z ν a =
      modulusL₁ A z * modulusL₂ A z * constructedK₁ A z ν a * constructedK₂ A z ν a * ν := by rfl

/-- The smallest prime $P > a$ satisfying $P \equiv a \pmod{L_1 L_2 k_1 k_2 \nu}$ (totalized to `0`
via `sInf` on `ℕ` when no such prime exists). -/
noncomputable def constructedPrimeP (A : ℝ) (z ν : ℕ) (a : ℤ) : ℕ :=
  sInf {P : ℕ | P.Prime ∧ (P : ℤ) ≡ a [ZMOD (baseModulus A z ν a : ℤ)] ∧ a < (P : ℤ)}

/-- Definitional equality for `constructedPrimeP`. -/
theorem constructedPrimeP_def (A : ℝ) (z ν : ℕ) (a : ℤ) :
    constructedPrimeP A z ν a =
      sInf {P : ℕ | P.Prime ∧ (P : ℤ) ≡ a [ZMOD (baseModulus A z ν a : ℤ)] ∧ a < (P : ℤ)} := by
  rfl

/-- The cofactor $k_3 = (P - a) / (L_1 L_2 k_1 k_2 \nu) \ge 1$. -/
noncomputable def constructedK₃ (A : ℝ) (z ν : ℕ) (a : ℤ) : ℕ :=
  (((constructedPrimeP A z ν a : ℤ) - a) / (baseModulus A z ν a : ℤ)).toNat

/-- Definitional equality for `constructedK₃`. -/
theorem constructedK₃_def (A : ℝ) (z ν : ℕ) (a : ℤ) :
    constructedK₃ A z ν a =
      (((constructedPrimeP A z ν a : ℤ) - a) / (baseModulus A z ν a : ℤ)).toNat := by rfl

/-! ### 2. Section 7 Counterexamples -/

/-- Divisibility obstruction when `a = 3` and `3 ∣ M`: any integer of the form `M * k₃ + 3` with
`0 < M`, `3 ∣ M`, and `1 ≤ k₃` is a multiple of `3` strictly exceeding `3`, hence composite. -/
theorem not_prime_mul_three_add_three {M k₃ : ℕ} (hM : 0 < M) (h3 : 3 ∣ M) (hk₃ : 1 ≤ k₃) :
    ¬ (M * k₃ + 3).Prime := by
  intro hp
  have hdvd : 3 ∣ M * k₃ + 3 := dvd_add (dvd_mul_of_dvd_left h3 k₃) (dvd_refl 3)
  have hgt : 3 < M * k₃ + 3 := by
    have : 3 ≤ M := Nat.le_of_dvd hM h3
    nlinarith
  rcases hp.eq_one_or_self_of_dvd 3 hdvd with h1 | hself
  · omega
  · omega

/-- Degeneracy when `a = 2` without the lower bound `a < p`: for every `M : ℕ`, `2` is the
smallest prime `p` satisfying `(p : ℤ) ≡ 2 [ZMOD (M : ℤ)]`, yielding zero cofactor `(2 - 2) / M`. -/
theorem isLeast_prime_modEq_two (M : ℕ) :
    IsLeast {P : ℕ | P.Prime ∧ (P : ℤ) ≡ 2 [ZMOD (M : ℤ)]} 2 :=
  ⟨⟨Nat.prime_two, Int.ModEq.refl 2⟩, fun _ hp ↦ hp.1.two_le⟩

/-! ### 3. Coprimality, Log Bounds, and Section 7 Lemma 7 -/

private lemma one_lt_log_of_three_le {z : ℕ} (hz : 3 ≤ z) : 1 < Real.log (z : ℝ) := by
  rw [Real.lt_log_iff_exp_lt (by positivity)]
  have h3 : (2.7182818286 : ℝ) < (3 : ℝ) := by norm_num
  exact (Real.exp_one_lt_d9.trans h3).trans_le (by exact_mod_cast hz)

/-- `0 < baseModulus A z ν a` whenever `1 ≤ ν`. -/
theorem baseModulus_pos {A : ℝ} {z ν : ℕ} {a : ℤ} (hν : 1 ≤ ν) :
    0 < baseModulus A z ν a := by
  rw [baseModulus_def]
  have hL1 := modulusL₁_pos A z; have hL2 := modulusL₂_pos A z
  have hk1 := one_le_constructedK₁ A z ν a; have hk2 := one_le_constructedK₂ A z ν a
  positivity

/-- For `3 ≤ z`, `0 ≤ A`, `a ≠ 0`, `Nat.Coprime a.natAbs ν`, and
`(a.natAbs : ℝ) < (z / 6) ^ log z`, `IsCoprime a (baseModulus A z ν a)`. -/
theorem isCoprime_shift_baseModulus {A : ℝ} {z ν : ℕ} {a : ℤ}
    (hz : 3 ≤ z) (hA : 0 ≤ A) (ha : a ≠ 0) (haν : Nat.Coprime a.natAbs ν)
    (ha_lt : (a.natAbs : ℝ) < ((z : ℝ) / 6) ^ (Real.log (z : ℝ))) :
    IsCoprime a (baseModulus A z ν a : ℤ) := by
  rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_def, baseModulus_def]
  have hL_cop : Nat.Coprime a.natAbs (modulusL₁ A z * modulusL₂ A z) := by
    rw [Nat.coprime_iff_gcd_eq_one]; by_contra hne
    obtain ⟨r, hr, hrdvd⟩ := Nat.exists_prime_and_dvd hne
    have hr_le : (r : ℝ) ≤ (a.natAbs : ℝ) := by
      exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.mpr ha) (hrdvd.trans (Nat.gcd_dvd_left _ _))
    have hr_ge := rpow_div_six_le_of_prime_dvd_modulusL_mul hz hA hr
      (hrdvd.trans (Nat.gcd_dvd_right _ _))
    linarith
  have hnat : Nat.Coprime a.natAbs
      (modulusL₁ A z * modulusL₂ A z * constructedK₁ A z ν a * constructedK₂ A z ν a * ν) :=
    (((hL_cop.mul_right (coprime_constructedK₁_shift A z ν a).symm).mul_right
      (coprime_constructedK₂_shift A z ν a).symm).mul_right haν)
  simpa only [← Int.natCast_mul, Int.natAbs_natCast] using hnat.gcd_eq_one

private lemma modulusL₁_le_baseModulus {A : ℝ} {z ν : ℕ} {a : ℤ} (hν : 1 ≤ ν) :
    modulusL₁ A z ≤ baseModulus A z ν a := by
  rw [baseModulus_def]
  have hL2 := modulusL₂_pos A z; have hk1 := one_le_constructedK₁ A z ν a
  have hk2 := one_le_constructedK₂ A z ν a
  exact Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
    (modulusL₁_pos A z) hL2) hk1) hk2) hν)
    (dvd_trans (dvd_mul_right _ _) (dvd_trans (dvd_mul_right _ _)
      (dvd_trans (dvd_mul_right _ _) (dvd_mul_right _ _))))

private lemma tendsto_log_div_self_natCast :
    Filter.Tendsto (fun z : ℕ ↦ Real.log (z : ℝ) / (z : ℝ)) Filter.atTop (nhds 0) := by
  have h : Filter.Tendsto (fun x : ℝ ↦ x ^ (1 : ℝ) / (Real.log x) ^ (1 : ℝ))
      Filter.atTop Filter.atTop := by
    refine ((tendsto_exp_mul_div_rpow_atTop 1 1 one_pos).comp Real.tendsto_log_atTop).congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
    simp only [Function.comp_apply, Real.rpow_def_of_pos hx, mul_one, one_mul]
  refine (h.inv_tendsto_atTop.comp tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with z _
  simp only [Function.comp_apply, Pi.inv_apply, inv_div, Real.rpow_one]

private lemma tendsto_log_sq_div_natCast :
    Filter.Tendsto (fun z : ℕ ↦ (Real.log (z : ℝ)) ^ 2 / (z : ℝ)) Filter.atTop (nhds 0) := by
  have h : Filter.Tendsto (fun x : ℝ ↦ x ^ (1 : ℝ) / (Real.log x) ^ (2 : ℝ))
      Filter.atTop Filter.atTop := by
    refine ((tendsto_exp_mul_div_rpow_atTop 2 1 one_pos).comp Real.tendsto_log_atTop).congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
    simp only [Function.comp_apply, Real.rpow_def_of_pos hx, mul_one, one_mul]
  refine (h.inv_tendsto_atTop.comp tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with z _
  simp only [Function.comp_apply, Pi.inv_apply, inv_div, Real.rpow_one, Real.rpow_two]

private lemma tendsto_log_log_div_log_nat :
    Filter.Tendsto (fun z : ℕ ↦ Real.log (Real.log (z : ℝ)) / Real.log (z : ℝ))
      Filter.atTop (nhds 0) := by
  have h : Filter.Tendsto (fun x : ℝ ↦ x ^ (1 : ℝ) / (Real.log x) ^ (1 : ℝ))
      Filter.atTop Filter.atTop := by
    refine ((tendsto_exp_mul_div_rpow_atTop 1 1 one_pos).comp Real.tendsto_log_atTop).congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
    simp only [Function.comp_apply, Real.rpow_def_of_pos hx, mul_one, one_mul]
  refine (h.inv_tendsto_atTop.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with z _
  simp only [Function.comp_apply, Pi.inv_apply, inv_div, Real.rpow_one]

private lemma tendsto_inv_log_nat :
    Filter.Tendsto (fun z : ℕ ↦ (Real.log (z : ℝ))⁻¹) Filter.atTop (nhds 0) :=
  tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

private lemma eventually_log_baseModulus_le {A : ℝ} {ν : ℕ} {a : ℤ}
    (hA : 2 ≤ A) (hν : 1 ≤ ν) (ha : a ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ z : ℕ in Filter.atTop,
      (baseModulus A z ν a : ℝ) ≤
        Real.exp ((2 + δ) * (z : ℝ) ^ (Real.log (z : ℝ) - 2 * Real.log (Real.log (z : ℝ))) *
          ((Real.log (z : ℝ)) ^ 2 + 2 * A * Real.log (Real.log (z : ℝ)))) := by
  set C_m : ℝ := 21 * (a.natAbs : ℝ) ^ 3 * (ν : ℝ) ^ 4
  have hC_m : 0 < C_m := by have := Int.natAbs_pos.mpr ha; positivity
  have h_small : Filter.Tendsto (fun z : ℕ ↦
      (Real.log C_m + 3 * A * Real.log (z : ℝ) +
        6 * A * Real.log (Real.log (z : ℝ))) / (z : ℝ)) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun z : ℕ ↦ Real.log C_m / (z : ℝ)) Filter.atTop (nhds 0) := by
      have hm := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (Real.log C_m)
      rw [mul_zero] at hm
      exact hm.congr' (by filter_upwards with z; simp [Function.comp_apply]; ring)
    have h2 : Filter.Tendsto (fun z : ℕ ↦ 3 * A * Real.log (z : ℝ) / (z : ℝ))
        Filter.atTop (nhds 0) := by
      have hm := tendsto_log_div_self_natCast.const_mul (3 * A)
      rw [mul_zero] at hm; exact hm.congr' (by filter_upwards with z; ring)
    have h3 : Filter.Tendsto (fun z : ℕ ↦ 6 * A * Real.log (Real.log (z : ℝ)) / (z : ℝ))
        Filter.atTop (nhds 0) := by
      have hm := tendsto_log_div_self_natCast.const_mul (6 * A)
      rw [mul_zero] at hm
      refine squeeze_zero_norm' ?_ hm
      filter_upwards [Filter.eventually_ge_atTop 3] with z hz3
      have hlog1 : 1 < Real.log (z : ℝ) := one_lt_log_of_three_le hz3
      have hll_pos : 0 < Real.log (Real.log (z : ℝ)) := Real.log_pos hlog1
      have hll_le : Real.log (Real.log (z : ℝ)) ≤ Real.log (z : ℝ) :=
        (Real.log_le_sub_one_of_pos (zero_lt_one.trans hlog1)).trans (by linarith)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      calc 6 * A * Real.log (Real.log (z : ℝ)) / (z : ℝ)
          ≤ 6 * A * Real.log (z : ℝ) / (z : ℝ) := by gcongr
        _ = 6 * A * (Real.log (z : ℝ) / (z : ℝ)) := by ring
    have hsum := (h1.add h2).add h3; rw [add_zero, add_zero] at hsum
    exact hsum.congr' (by filter_upwards with z; ring)
  have hbase_ge : ∀ᶠ z : ℕ in Filter.atTop,
      (z : ℝ) ≤ (z : ℝ) ^ (Real.log (z : ℝ) - 2 * Real.log (Real.log (z : ℝ))) := by
    have hratio : Filter.Tendsto (fun z : ℕ ↦ 2 * Real.log (Real.log (z : ℝ)) / Real.log (z : ℝ))
        Filter.atTop (nhds 0) := by
      have hm := tendsto_log_log_div_log_nat.const_mul 2
      rw [mul_zero] at hm; exact hm.congr' (by filter_upwards with z; ring)
    have hlog4 : ∀ᶠ z : ℕ in Filter.atTop, 4 ≤ Real.log (z : ℝ) :=
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
        (Filter.eventually_ge_atTop 4)
    filter_upwards [hratio.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      hlog4, Filter.eventually_ge_atTop 3] with z hrat hl4 _
    have hlog_pos : 0 < Real.log (z : ℝ) := by linarith
    have h2ll : 2 * Real.log (Real.log (z : ℝ)) ≤ (1 / 2 : ℝ) * Real.log (z : ℝ) := by
      rwa [div_le_iff₀ hlog_pos] at hrat
    exact (Real.rpow_one (z : ℝ)).symm.le.trans (Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast (by omega : 1 ≤ z)) (by linarith))
  filter_upwards [h_small.eventually (Iic_mem_nhds hδ), hbase_ge, Filter.eventually_ge_atTop 3]
    with z hsm hzg hz3
  have hz_pos : (0 : ℝ) < (z : ℝ) := by positivity
  have hlog1 : 1 < Real.log (z : ℝ) := one_lt_log_of_three_le hz3
  have hlog_pos : 0 < Real.log (z : ℝ) := zero_lt_one.trans hlog1
  have hll_pos : 0 < Real.log (Real.log (z : ℝ)) := Real.log_pos hlog1
  set E := (z : ℝ) ^ (Real.log (z : ℝ) - 2 * Real.log (Real.log (z : ℝ)))
  set F := (Real.log (z : ℝ)) ^ 2 + 2 * A * Real.log (Real.log (z : ℝ))
  have hE_pos : 0 < E := Real.rpow_pos_of_pos hz_pos _
  have hF1 : 1 ≤ F := by dsimp [F]; nlinarith
  have hEF : (z : ℝ) ≤ E * F := hzg.trans (le_mul_of_one_le_right hE_pos.le hF1)
  have hA0 : 0 ≤ A := by linarith
  have hKprod : ((constructedK₁ A z ν a : ℝ) * (constructedK₂ A z ν a : ℝ) * (ν : ℝ)) ≤
      C_m * (z : ℝ) ^ (3 * A) * (Real.log (z : ℝ)) ^ (6 * A) := by
    have hk1 := constructedK₁_le hz3 hA0 hν ha
    have hk2 := constructedK₂_le hz3 hA0 hν ha
    have hk2' : (constructedK₂ A z ν a : ℝ) ≤
        7 * ((a.natAbs : ℝ) ^ 2) * ((ν : ℝ) ^ 2) * (z : ℝ) ^ (2 * A) *
          (Real.log (z : ℝ)) ^ (4 * A) := by
      simpa [show (2 : ℝ) * (2 * A) = 4 * A by ring] using hk2
    have h1 : (constructedK₁ A z ν a : ℝ) * (constructedK₂ A z ν a : ℝ) * (ν : ℝ) ≤
        (3 * (a.natAbs : ℝ) * (ν : ℝ) * (z : ℝ) ^ A * (Real.log (z : ℝ)) ^ (2 * A)) *
        (7 * ((a.natAbs : ℝ) ^ 2) * ((ν : ℝ) ^ 2) * (z : ℝ) ^ (2 * A) *
          (Real.log (z : ℝ)) ^ (4 * A)) * (ν : ℝ) := by gcongr
    refine h1.trans_eq ?_
    rw [show (3 : ℝ) * A = A + 2 * A by ring, Real.rpow_add hz_pos,
      show (6 : ℝ) * A = 2 * A + 4 * A by ring, Real.rpow_add hlog_pos]
    dsimp [C_m]; ring
  have hlog_K : Real.log ((constructedK₁ A z ν a : ℝ) * (constructedK₂ A z ν a : ℝ) * (ν : ℝ)) ≤
      δ * (E * F) := by
    have hk1 := one_le_constructedK₁ A z ν a; have hk2 := one_le_constructedK₂ A z ν a
    have hK_pos : 0 < (constructedK₁ A z ν a : ℝ) * (constructedK₂ A z ν a : ℝ) * (ν : ℝ) := by
      positivity
    have h1 := Real.log_le_log hK_pos hKprod
    rw [Real.log_mul (mul_pos hC_m (Real.rpow_pos_of_pos hz_pos _)).ne'
        (Real.rpow_pos_of_pos hlog_pos _).ne',
      Real.log_mul hC_m.ne' (Real.rpow_pos_of_pos hz_pos _).ne',
      Real.log_rpow hz_pos, Real.log_rpow hlog_pos] at h1
    have h2 : Real.log C_m + 3 * A * Real.log (z : ℝ) + 6 * A * Real.log (Real.log (z : ℝ)) ≤
        δ * (z : ℝ) := by rwa [div_le_iff₀ hz_pos] at hsm
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left hEF hδ.le))
  have hM_pos : (0 : ℝ) < (baseModulus A z ν a : ℝ) := by exact_mod_cast baseModulus_pos hν
  rw [← Real.exp_log hM_pos]
  refine Real.exp_le_exp.mpr ?_
  have hM_cast : (baseModulus A z ν a : ℝ) = ((modulusL₁ A z : ℝ) * (modulusL₂ A z : ℝ)) *
      ((constructedK₁ A z ν a : ℝ) * (constructedK₂ A z ν a : ℝ) * (ν : ℝ)) := by
    rw [baseModulus_def]; push_cast; ring
  have hL1_pos : (0 : ℝ) < (modulusL₁ A z : ℝ) := by exact_mod_cast modulusL₁_pos A z
  have hL2_pos : (0 : ℝ) < (modulusL₂ A z : ℝ) := by exact_mod_cast modulusL₂_pos A z
  have hk1 := one_le_constructedK₁ A z ν a; have hk2 := one_le_constructedK₂ A z ν a
  rw [hM_cast, Real.log_mul (mul_pos hL1_pos hL2_pos).ne' (by positivity),
    Real.log_mul hL1_pos.ne' hL2_pos.ne']
  have hL1 := log_modulusL₁_le hz3 hA0
  have hL2 := log_modulusL₂_le hz3 hA0
  have hlin : Real.log (modulusL₁ A z : ℝ) + Real.log (modulusL₂ A z : ℝ) +
      Real.log ((constructedK₁ A z ν a : ℝ) * (constructedK₂ A z ν a : ℝ) * (ν : ℝ)) ≤
      E * F + E * F + δ * (E * F) := by linarith
  exact hlin.trans_eq (by ring)

private lemma eventually_aux_prime_r_bound {A : ℝ} {l₀ ν : ℕ} {a : ℤ}
    (hA : 2 ≤ A) (hHB : HeathBrownWeakBoundAt A l₀) (hν : 1 ≤ ν) (ha : a ≠ 0)
    {ε X₀ : ℝ} (hε : 0 < ε) (hX₀ : 2 ≤ X₀) :
    ∀ᶠ z : ℕ in Filter.atTop,
      ((z : ℝ) / 6) ^ (Real.log (z : ℝ)) ≤ (modulusL₁ A z : ℝ) ∧
        (3 * Real.log (baseModulus A z ν a : ℝ) + X₀ + 2) *
          (Real.log ((3 * Real.log (baseModulus A z ν a : ℝ) + X₀ + 2) *
            (baseModulus A z ν a : ℝ))) ^ A + 1 ≤
          (z : ℝ) ^ (2 * A * Real.log (z : ℝ)) ∧
        (3 * Real.log (baseModulus A z ν a : ℝ) + X₀ + 2) *
          (Real.log ((3 * Real.log (baseModulus A z ν a : ℝ) + X₀ + 2) *
            (baseModulus A z ν a : ℝ))) ^ A ≤
          Real.exp ((ε / 2) * (z : ℝ) ^ (Real.log (z : ℝ) - 2 * Real.log (Real.log (z : ℝ))) *
            ((Real.log (z : ℝ)) ^ 2 + 2 * A * Real.log (Real.log (z : ℝ)))) := by
  have hev_L1_ge : ∀ᶠ z : ℕ in Filter.atTop,
      ((z : ℝ) / 6) ^ (Real.log (z : ℝ)) ≤ (modulusL₁ A z : ℝ) := by
    filter_upwards [eventually_card_primeSetQ_eq hA hHB,
      eventually_subsetTargetCard_bounds (by norm_num : (0 : ℝ) < 1 / 2),
      Filter.eventually_ge_atTop 12] with z hQc hW _
    have hcard_pos : (0 : ℝ) < ((primeSetQ₁ A z).card : ℝ) := by
      rw [hQc.1]; exact lt_of_lt_of_le (Real.rpow_pos_of_pos (by positivity) _) hW.1
    obtain ⟨q, hq⟩ := Finset.card_pos.mp (by exact_mod_cast hcard_pos : 0 < (primeSetQ₁ A z).card)
    have hq_lb := (qbound_primeSetQ₁ (by omega) (by linarith) hq).1
    have hq_dvd : q ∣ modulusL₁ A z := by rw [modulusL₁_def]; exact Finset.dvd_prod_of_mem _ hq
    exact hq_lb.trans (by exact_mod_cast Nat.le_of_dvd (modulusL₁_pos A z) hq_dvd)
  have hev_L_large : ∀ᶠ z : ℕ in Filter.atTop,
      2 * Real.log (X₀ + 5) + 4 ≤ Real.log (baseModulus A z ν a : ℝ) := by
    have hB : Filter.Tendsto (fun z : ℕ ↦ ((z : ℝ) / 6) ^ (Real.log (z : ℝ)))
        Filter.atTop Filter.atTop := by
      have hz6 : Filter.Tendsto (fun z : ℕ ↦ (z : ℝ) / 6) Filter.atTop Filter.atTop :=
        tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num)
      refine Filter.tendsto_atTop.mpr fun B ↦ ?_
      filter_upwards [hz6.eventually (Filter.eventually_ge_atTop (max B 1)),
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
          (Filter.eventually_ge_atTop 1)] with z hz6' hl1
      have h1 : (1 : ℝ) ≤ (z : ℝ) / 6 := (le_max_right B 1).trans hz6'
      exact (le_max_left B 1).trans (hz6'.trans (by
        calc (z : ℝ) / 6 = ((z : ℝ) / 6) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ ((z : ℝ) / 6) ^ (Real.log (z : ℝ)) := Real.rpow_le_rpow_of_exponent_le h1 hl1))
    filter_upwards [hev_L1_ge,
      hB.eventually (Filter.eventually_ge_atTop (Real.exp (2 * Real.log (X₀ + 5) + 4)))]
      with z hL1 hexp
    have hM_ge : Real.exp (2 * Real.log (X₀ + 5) + 4) ≤ (baseModulus A z ν a : ℝ) :=
      hexp.trans (hL1.trans (by exact_mod_cast modulusL₁_le_baseModulus hν))
    have hlog := Real.log_le_log (Real.exp_pos _) hM_ge
    rwa [Real.log_exp] at hlog
  have hlog_ge : ∀ᶠ z : ℕ in Filter.atTop,
      (2 + ε / 4) * ((Real.log (z : ℝ)) ^ 2 + 2 * A * Real.log (Real.log (z : ℝ))) ≤
        (z : ℝ) ^ (2 * Real.log (Real.log (z : ℝ))) := by
    have hsmall : Filter.Tendsto (fun z : ℕ ↦
        (2 + ε / 4) * (1 + 2 * A) * (Real.log (z : ℝ)) ^ 2 / (z : ℝ))
        Filter.atTop (nhds 0) := by
      have hm := tendsto_log_sq_div_natCast.const_mul ((2 + ε / 4) * (1 + 2 * A))
      rw [mul_zero] at hm; exact hm.congr' (by filter_upwards with z; ring)
    have hlog4 : ∀ᶠ z : ℕ in Filter.atTop, 4 ≤ Real.log (z : ℝ) :=
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
        (Filter.eventually_ge_atTop 4)
    filter_upwards [hsmall.eventually (Iic_mem_nhds one_pos),
      hlog4, Filter.eventually_ge_atTop 3] with z hsm hl4 hz3
    have hz_pos : (0 : ℝ) < (z : ℝ) := by positivity
    have hlog1 : 1 < Real.log (z : ℝ) := one_lt_log_of_three_le hz3
    have hll_pos : 0 < Real.log (Real.log (z : ℝ)) := Real.log_pos hlog1
    have hll_le : Real.log (Real.log (z : ℝ)) ≤ Real.log (z : ℝ) :=
      (Real.log_le_sub_one_of_pos (zero_lt_one.trans hlog1)).trans (by linarith)
    have hsq : Real.log (Real.log (z : ℝ)) ≤ (Real.log (z : ℝ)) ^ 2 := by nlinarith
    have h_in : (Real.log (z : ℝ)) ^ 2 + 2 * A * Real.log (Real.log (z : ℝ)) ≤
        (1 + 2 * A) * (Real.log (z : ℝ)) ^ 2 := by nlinarith
    have h1 : (2 + ε / 4) * ((Real.log (z : ℝ)) ^ 2 + 2 * A * Real.log (Real.log (z : ℝ))) ≤
        (2 + ε / 4) * (1 + 2 * A) * (Real.log (z : ℝ)) ^ 2 :=
      (mul_le_mul_of_nonneg_left h_in (by positivity)).trans_eq (by ring)
    have h2 : (2 + ε / 4) * (1 + 2 * A) * (Real.log (z : ℝ)) ^ 2 ≤ (z : ℝ) := by
      have h' := (div_le_iff₀ hz_pos).mp hsm; linarith
    have hll1 : 1 ≤ 2 * Real.log (Real.log (z : ℝ)) := by
      have he4 : Real.exp 1 < 4 := by
        have := Real.exp_one_lt_d9; linarith
      have : 1 < Real.log (Real.log (z : ℝ)) := by
        rw [Real.lt_log_iff_exp_lt (by linarith)]; exact he4.trans_le hl4
      linarith
    have hz_le : (z : ℝ) ≤ (z : ℝ) ^ (2 * Real.log (Real.log (z : ℝ))) :=
      (Real.rpow_one (z : ℝ)).symm.le.trans (Real.rpow_le_rpow_of_exponent_le
        (by exact_mod_cast (by omega : 1 ≤ z)) hll1)
    exact (h1.trans h2).trans hz_le
  have hpow_z_small : ∀ᶠ z : ℕ in Filter.atTop,
      (2 : ℝ) ^ A * (X₀ + 5) * (z : ℝ) ^ ((A + 1) * Real.log (z : ℝ)) + 1 ≤
        (z : ℝ) ^ (2 * A * Real.log (z : ℝ)) := by
    have hratio : Filter.Tendsto (fun z : ℕ ↦
        Real.log ((2 : ℝ) ^ A * (X₀ + 5) + 1) / (Real.log (z : ℝ)) ^ 2)
        Filter.atTop (nhds 0) := by
      have hm := (tendsto_inv_log_nat.pow 2).const_mul (Real.log ((2 : ℝ) ^ A * (X₀ + 5) + 1))
      rw [zero_pow two_ne_zero, mul_zero] at hm
      exact hm.congr' (by filter_upwards with z; ring)
    filter_upwards [hratio.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
      Filter.eventually_ge_atTop 12] with z hr hz12
    have hz_pos : (0 : ℝ) < (z : ℝ) := by positivity
    have hlog1 : 1 < Real.log (z : ℝ) := one_lt_log_of_three_le (by omega)
    have hz1 : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (by omega : 1 ≤ z)
    have hC_pos : 0 < (2 : ℝ) ^ A * (X₀ + 5) + 1 := by positivity
    have hmul : Real.log ((2 : ℝ) ^ A * (X₀ + 5) + 1) ≤ (1 / 4 : ℝ) * (Real.log (z : ℝ)) ^ 2 := by
      rwa [div_le_iff₀ (sq_pos_of_pos (zero_lt_one.trans hlog1))] at hr
    have h1z : (1 : ℝ) ≤ (z : ℝ) ^ ((A + 1) * Real.log (z : ℝ)) :=
      Real.one_le_rpow hz1 (by positivity)
    have hlhs : (2 : ℝ) ^ A * (X₀ + 5) * (z : ℝ) ^ ((A + 1) * Real.log (z : ℝ)) + 1 ≤
        ((2 : ℝ) ^ A * (X₀ + 5) + 1) * (z : ℝ) ^ ((A + 1) * Real.log (z : ℝ)) := by nlinarith
    refine hlhs.trans ((Real.log_le_log_iff (by positivity) (by positivity)).mp ?_)
    rw [Real.log_mul hC_pos.ne' (by positivity), Real.log_rpow hz_pos, Real.log_rpow hz_pos]
    have hgap : (A + 1) + 1 / 4 ≤ 2 * A := by linarith
    have hdiff : (A + 1) * (Real.log (z : ℝ)) ^ 2 + (1 / 4 : ℝ) * (Real.log (z : ℝ)) ^ 2 ≤
        2 * A * (Real.log (z : ℝ)) ^ 2 := by nlinarith [sq_nonneg (Real.log (z : ℝ))]
    nlinarith [show Real.log (z : ℝ) * ((A + 1) * Real.log (z : ℝ)) =
      (A + 1) * (Real.log (z : ℝ)) ^ 2 by ring,
      show Real.log (z : ℝ) * (2 * A * Real.log (z : ℝ)) =
      2 * A * (Real.log (z : ℝ)) ^ 2 by ring]
  have hlog_pow_small : ∀ᶠ z : ℕ in Filter.atTop,
      2 * A * (Real.log (z : ℝ)) ^ 2 ≤
        (ε / 2) * (z : ℝ) ^ (Real.log (z : ℝ) - 2 * Real.log (Real.log (z : ℝ))) *
          ((Real.log (z : ℝ)) ^ 2 + 2 * A * Real.log (Real.log (z : ℝ))) := by
    have hratio : Filter.Tendsto
        (fun z : ℕ ↦ 2 * A * (Real.log (z : ℝ)) ^ 2 / (z : ℝ)) Filter.atTop (nhds 0) := by
      have hm := tendsto_log_sq_div_natCast.const_mul (2 * A)
      rw [mul_zero] at hm; exact hm.congr' (by filter_upwards with z; ring)
    have hratio2 : Filter.Tendsto (fun z : ℕ ↦ 2 * Real.log (Real.log (z : ℝ)) / Real.log (z : ℝ))
        Filter.atTop (nhds 0) := by
      have hm := tendsto_log_log_div_log_nat.const_mul 2
      rw [mul_zero] at hm; exact hm.congr' (by filter_upwards with z; ring)
    filter_upwards [hratio.eventually (Iic_mem_nhds (by positivity : 0 < ε / 2)),
      hratio2.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      Filter.eventually_ge_atTop 60] with z hr1 hr2 hz60
    have hz_pos : (0 : ℝ) < (z : ℝ) := by positivity
    have hlog1 : 1 < Real.log (z : ℝ) := one_lt_log_of_three_le (by omega)
    have hlog4 : 4 ≤ Real.log (z : ℝ) := by
      rw [Real.le_log_iff_exp_le hz_pos]
      have he4 : Real.exp 4 < 60 := by
        have : Real.exp 1 < 2.72 := Real.exp_one_lt_d9.trans (by norm_num)
        calc Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
          _ < (2.72 : ℝ) ^ 4 := pow_lt_pow_left₀ this (Real.exp_pos 1).le (by norm_num)
          _ < 60 := by norm_num
      exact he4.le.trans (by exact_mod_cast hz60)
    have hll_pos : 0 < Real.log (Real.log (z : ℝ)) := Real.log_pos hlog1
    have h2ll : 2 * Real.log (Real.log (z : ℝ)) ≤ (1 / 2 : ℝ) * Real.log (z : ℝ) := by
      rwa [div_le_iff₀ (zero_lt_one.trans hlog1)] at hr2
    have hz_le_E : (z : ℝ) ≤ (z : ℝ) ^ (Real.log (z : ℝ) - 2 * Real.log (Real.log (z : ℝ))) :=
      (Real.rpow_one (z : ℝ)).symm.le.trans (Real.rpow_le_rpow_of_exponent_le
        (by exact_mod_cast (by omega : 1 ≤ z)) (by linarith))
    have hF1 : 1 ≤ (Real.log (z : ℝ)) ^ 2 + 2 * A * Real.log (Real.log (z : ℝ)) := by nlinarith
    have h1 : 2 * A * (Real.log (z : ℝ)) ^ 2 ≤ (ε / 2) * (z : ℝ) := by
      rwa [div_le_iff₀ hz_pos] at hr1
    calc 2 * A * (Real.log (z : ℝ)) ^ 2 ≤ (ε / 2) * (z : ℝ) := h1
      _ ≤ (ε / 2) * ((z : ℝ) ^ (Real.log (z : ℝ) - 2 * Real.log (Real.log (z : ℝ))) * 1) := by
          gcongr; linarith
      _ ≤ (ε / 2) * (z : ℝ) ^ (Real.log (z : ℝ) - 2 * Real.log (Real.log (z : ℝ))) *
            ((Real.log (z : ℝ)) ^ 2 + 2 * A * Real.log (Real.log (z : ℝ))) := by
          rw [mul_assoc]; gcongr
  filter_upwards [eventually_log_baseModulus_le hA hν ha (by positivity : 0 < ε / 4),
    hev_L1_ge, hev_L_large, hlog_ge, hpow_z_small, hlog_pow_small,
    Filter.eventually_ge_atTop 12] with z hM_le hL1 hL_lg hlg hzsm hlp hz12
  refine ⟨hL1, ?_⟩
  have hz_pos : (0 : ℝ) < (z : ℝ) := by positivity
  have hlog1 : 1 < Real.log (z : ℝ) := one_lt_log_of_three_le (by omega)
  have hll_pos : 0 < Real.log (Real.log (z : ℝ)) := Real.log_pos hlog1
  have hM_pos : (0 : ℝ) < (baseModulus A z ν a : ℝ) := by exact_mod_cast baseModulus_pos hν
  have hM_ge3 : 3 ≤ baseModulus A z ν a := by
    have h12 : (2 : ℝ) ≤ (z : ℝ) / 6 := by
      have : (12 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz12
      linarith
    have h2_lt : (2 : ℝ) < ((z : ℝ) / 6) ^ (Real.log (z : ℝ)) := by
      calc (2 : ℝ) = 2 ^ (1 : ℝ) := (Real.rpow_one 2).symm
        _ < 2 ^ (Real.log (z : ℝ)) := Real.rpow_lt_rpow_of_exponent_lt one_lt_two hlog1
        _ ≤ ((z : ℝ) / 6) ^ (Real.log (z : ℝ)) :=
            Real.rpow_le_rpow (by norm_num) h12 (by linarith)
    exact (by exact_mod_cast (by linarith : (2 : ℝ) < (modulusL₁ A z : ℝ)) :
      3 ≤ modulusL₁ A z).trans (modulusL₁_le_baseModulus hν)
  have hlogM_gt1 : 1 < Real.log (baseModulus A z ν a : ℝ) := one_lt_log_of_three_le hM_ge3
  have hlogM_le : Real.log (baseModulus A z ν a : ℝ) ≤
      (2 + ε / 4) * (z : ℝ) ^ (Real.log (z : ℝ) - 2 * Real.log (Real.log (z : ℝ))) *
        ((Real.log (z : ℝ)) ^ 2 + 2 * A * Real.log (Real.log (z : ℝ))) := by
    simpa using Real.log_le_log hM_pos hM_le
  have hlogM_z : Real.log (baseModulus A z ν a : ℝ) ≤ (z : ℝ) ^ (Real.log (z : ℝ)) := by
    calc Real.log (baseModulus A z ν a : ℝ)
        ≤ (z : ℝ) ^ (Real.log (z : ℝ) - 2 * Real.log (Real.log (z : ℝ))) *
            ((2 + ε / 4) * ((Real.log (z : ℝ)) ^ 2 + 2 * A * Real.log (Real.log (z : ℝ)))) := by
            linarith [hlogM_le]
      _ ≤ (z : ℝ) ^ (Real.log (z : ℝ) - 2 * Real.log (Real.log (z : ℝ))) *
            (z : ℝ) ^ (2 * Real.log (Real.log (z : ℝ))) := by gcongr
      _ = (z : ℝ) ^ (Real.log (z : ℝ)) := by
            rw [← Real.rpow_add hz_pos]; congr 1; ring
  set L_m : ℝ := Real.log (baseModulus A z ν a : ℝ)
  set R_m : ℝ := 3 * L_m + X₀ + 2
  have hL_ge1 : (1 : ℝ) ≤ L_m := hlogM_gt1.le
  have hL_ne : L_m ≠ 0 := (zero_lt_one.trans hlogM_gt1).ne'
  have hlog_R_le : Real.log R_m ≤ L_m := by
    have hsub : Real.log R_m ≤ Real.log ((X₀ + 5) * L_m) :=
      Real.log_le_log (by positivity) (by dsimp [R_m]; nlinarith)
    rw [Real.log_mul (by positivity) hL_ne] at hsub
    have hlog_Lm : Real.log L_m ≤ L_m / 2 := by
      have h := Real.log_le_sub_one_of_pos (by linarith : 0 < L_m / 2)
      rw [Real.log_div hL_ne two_ne_zero] at h
      linarith [Real.log_two_lt_d9]
    linarith [hL_lg]
  have hRM_ge1 : 1 ≤ R_m * (baseModulus A z ν a : ℝ) := by
    have hR1 : 1 ≤ R_m := by dsimp [R_m]; linarith
    have hM1 : (1 : ℝ) ≤ (baseModulus A z ν a : ℝ) := by exact_mod_cast baseModulus_pos hν
    nlinarith
  have hlog_RM_le : (Real.log (R_m * (baseModulus A z ν a : ℝ))) ^ A ≤
      (2 : ℝ) ^ A * (z : ℝ) ^ (A * Real.log (z : ℝ)) := by
    have h1 : Real.log (R_m * (baseModulus A z ν a : ℝ)) ≤ 2 * L_m := by
      rw [Real.log_mul (by positivity) hM_pos.ne']; linarith
    have h2 : 2 * L_m ≤ 2 * (z : ℝ) ^ (Real.log (z : ℝ)) := by linarith
    calc (Real.log (R_m * (baseModulus A z ν a : ℝ))) ^ A
        ≤ (2 * (z : ℝ) ^ (Real.log (z : ℝ))) ^ A :=
          Real.rpow_le_rpow (Real.log_nonneg hRM_ge1) (h1.trans h2) (by linarith)
      _ = (2 : ℝ) ^ A * (z : ℝ) ^ (A * Real.log (z : ℝ)) := by
          rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hz_pos.le]
          congr 2; ring
  have hR_le_z : R_m ≤ (X₀ + 5) * (z : ℝ) ^ (Real.log (z : ℝ)) := by
    have h1 : R_m ≤ (X₀ + 5) * L_m := by dsimp [R_m]; nlinarith
    exact h1.trans (mul_le_mul_of_nonneg_left hlogM_z (by positivity))
  have hprod_z : R_m * (Real.log (R_m * (baseModulus A z ν a : ℝ))) ^ A ≤
      (2 : ℝ) ^ A * (X₀ + 5) * (z : ℝ) ^ ((A + 1) * Real.log (z : ℝ)) := by
    have hlogRM_nn : 0 ≤ (Real.log (R_m * (baseModulus A z ν a : ℝ))) ^ A :=
      Real.rpow_nonneg (Real.log_nonneg hRM_ge1) _
    calc R_m * (Real.log (R_m * (baseModulus A z ν a : ℝ))) ^ A
        ≤ ((X₀ + 5) * (z : ℝ) ^ (Real.log (z : ℝ))) *
            ((2 : ℝ) ^ A * (z : ℝ) ^ (A * Real.log (z : ℝ))) :=
          mul_le_mul hR_le_z hlog_RM_le hlogRM_nn (by positivity)
      _ = (2 : ℝ) ^ A * (X₀ + 5) *
            ((z : ℝ) ^ (Real.log (z : ℝ)) * (z : ℝ) ^ (A * Real.log (z : ℝ))) := by ring
      _ = _ := by rw [← Real.rpow_add hz_pos]; congr 2; ring
  have hbound1 : R_m * (Real.log (R_m * (baseModulus A z ν a : ℝ))) ^ A + 1 ≤
      (z : ℝ) ^ (2 * A * Real.log (z : ℝ)) := by linarith [hzsm, hprod_z]
  have hbound2 : R_m * (Real.log (R_m * (baseModulus A z ν a : ℝ))) ^ A ≤
      Real.exp ((ε / 2) * (z : ℝ) ^ (Real.log (z : ℝ) - 2 * Real.log (Real.log (z : ℝ))) *
        ((Real.log (z : ℝ)) ^ 2 + 2 * A * Real.log (Real.log (z : ℝ)))) := by
    calc R_m * (Real.log (R_m * (baseModulus A z ν a : ℝ))) ^ A
        ≤ (z : ℝ) ^ (2 * A * Real.log (z : ℝ)) := by linarith
      _ = Real.exp (2 * A * (Real.log (z : ℝ)) ^ 2) := by
          rw [Real.rpow_def_of_pos hz_pos]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr hlp
  exact ⟨hbound1, hbound2⟩

private lemma exists_theta_ge_half_self :
    ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x → x / 2 ≤ Chebyshev.theta x := by
  refine ⟨100 ^ 4, by norm_num, fun x hx ↦ ?_⟩
  set t : ℝ := √(√x)
  have hx0 : 0 ≤ x := by linarith
  have hsqrt_x : √x = t ^ 2 := (Real.sq_sqrt (Real.sqrt_nonneg x)).symm
  have hx_eq : x = t ^ 4 := by
    calc x = (√x) ^ 2 := (Real.sq_sqrt hx0).symm
      _ = (t ^ 2) ^ 2 := by rw [hsqrt_x]
      _ = t ^ 4 := by ring
  have h10000 : (10000 : ℝ) ≤ √x := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10000)]
    exact Real.sqrt_le_sqrt (by linarith)
  have ht100 : (100 : ℝ) ≤ t := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 100)]
    exact Real.sqrt_le_sqrt (by linarith)
  have ht_pos : 0 < t := by linarith
  have hlog_x : Real.log x ≤ 4 * t := by
    have h1 : Real.log x = Real.log (√x) + Real.log (√x) := by
      rw [← Real.log_mul (by linarith) (by linarith), Real.mul_self_sqrt hx0]
    have h2 : Real.log (√x) = Real.log t + Real.log t := by
      rw [← Real.log_mul ht_pos.ne' ht_pos.ne', Real.mul_self_sqrt (Real.sqrt_nonneg x)]
    linarith [Real.log_le_sub_one_of_pos ht_pos]
  have hlog_x2 : Real.log (x + 2) ≤ 1 + 4 * t := by
    have hx2 : x + 2 ≤ 2 * x := by linarith
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
    calc Real.log (x + 2) ≤ Real.log (2 * x) := Real.log_le_log (by linarith) hx2
      _ = Real.log 2 + Real.log x := Real.log_mul two_ne_zero (by linarith)
      _ ≤ 1 + 4 * t := by linarith
  have ht3_le : t ^ 3 ≤ x / 100 := by
    have hmul : 100 * t ^ 3 ≤ t * t ^ 3 :=
      mul_le_mul_of_nonneg_right ht100 (by positivity)
    rw [hx_eq]
    linarith
  have ht_le : t ≤ x / 100 := by
    have ht_le3 : t ≤ t ^ 3 := by nlinarith
    linarith
  have hlog2_lb : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hmul_log2 : (x - 1) * (0.69 : ℝ) ≤ (x - 1) * Real.log 2 :=
    mul_le_mul_of_nonneg_left hlog2_lb.le (by linarith)
  have hsqrt_log : 2 * √x * Real.log x ≤ 8 * t ^ 3 := by
    rw [hsqrt_x]
    nlinarith [sq_nonneg t]
  linarith [Chebyshev.theta_ge' (by linarith : 1 ≤ x)]

/-- Eventual existence, primality, congruence `(constructedPrimeP A z ν a : ℤ) ≡ a [ZMOD
baseModulus A z ν a]`, lower bound `a < constructedPrimeP A z ν a`, cofactor lower bound
`1 ≤ constructedK₃ A z ν a`, decomposition
`(constructedPrimeP A z ν a : ℤ) = baseModulus A z ν a * constructedK₃ A z ν a + a`, and
asymptotic upper bounds on `constructedK₃ A z ν a` and `constructedPrimeP A z ν a`. -/
theorem eventually_constructedPrimeP_spec {A : ℝ} {l₀ ν : ℕ} {a : ℤ}
    (hA : 2 ≤ A) (hHB : HeathBrownWeakBoundAt A l₀) (hν : 1 ≤ ν)
    (ha : a ≠ 0) (haν : Nat.Coprime a.natAbs ν) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z : ℕ in Filter.atTop,
      (constructedPrimeP A z ν a).Prime ∧
        (constructedPrimeP A z ν a : ℤ) ≡ a [ZMOD (baseModulus A z ν a : ℤ)] ∧
        a < (constructedPrimeP A z ν a : ℤ) ∧
        1 ≤ constructedK₃ A z ν a ∧
        (constructedPrimeP A z ν a : ℤ) =
          (baseModulus A z ν a : ℤ) * (constructedK₃ A z ν a : ℤ) + a ∧
        ((constructedK₃ A z ν a : ℝ) ≤ (z : ℝ) ^ (2 * A * Real.log (z : ℝ))) ∧
        (constructedPrimeP A z ν a : ℝ) ≤
          Real.exp ((2 + ε) * (z : ℝ) ^ (Real.log (z : ℝ) - 2 * Real.log (Real.log (z : ℝ))) *
            ((Real.log (z : ℝ)) ^ 2 + 2 * A * Real.log (Real.log (z : ℝ)))) := by
  have hev_a : ∀ᶠ z : ℕ in Filter.atTop,
      ((a.natAbs : ℝ) + (l₀ : ℝ) + 1) < ((z : ℝ) / 6) ^ (Real.log (z : ℝ)) := by
    have hlog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hz6 : Filter.Tendsto (fun z : ℕ ↦ (z : ℝ) / 6) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num)
    have hrp : Filter.Tendsto (fun z : ℕ ↦ ((z : ℝ) / 6) ^ (Real.log (z : ℝ)))
        Filter.atTop Filter.atTop := by
      refine Filter.tendsto_atTop.mpr fun B ↦ ?_
      filter_upwards [hz6.eventually (Filter.eventually_ge_atTop (max B 1)),
        hlog.eventually (Filter.eventually_ge_atTop 1)] with z hz6' hl1
      have h1 : (1 : ℝ) ≤ (z : ℝ) / 6 := (le_max_right B 1).trans hz6'
      exact (le_max_left B 1).trans (hz6'.trans (by
        calc (z : ℝ) / 6 = ((z : ℝ) / 6) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ ((z : ℝ) / 6) ^ (Real.log (z : ℝ)) := Real.rpow_le_rpow_of_exponent_le h1 hl1))
    exact hrp.eventually (Filter.eventually_gt_atTop _)
  obtain ⟨X₀, hX₀, htheta⟩ := exists_theta_ge_half_self
  filter_upwards [hev_a, eventually_log_baseModulus_le hA hν ha (by positivity : 0 < ε / 4),
    eventually_aux_prime_r_bound hA hHB hν ha hε hX₀,
    Filter.eventually_ge_atTop 12] with z ha_lt hM_le hAux hz12
  classical
  obtain ⟨hL1, hbound1, hbound2⟩ := hAux
  set M := baseModulus A z ν a
  have hM_pos : 0 < M := baseModulus_pos hν
  have hL1_le_M : modulusL₁ A z ≤ M := modulusL₁_le_baseModulus hν
  have hl_le : l₀ ≤ M := by
    have h1 : (l₀ : ℝ) ≤ (modulusL₁ A z : ℝ) := by
      have h0a : (0 : ℝ) ≤ (a.natAbs : ℝ) := by positivity
      linarith [ha_lt, hL1]
    exact (by exact_mod_cast h1 : l₀ ≤ modulusL₁ A z).trans hL1_le_M
  have ha_lt' : (a.natAbs : ℝ) < ((z : ℝ) / 6) ^ (Real.log (z : ℝ)) := by
    have : (0 : ℝ) ≤ (l₀ : ℝ) := by positivity
    linarith
  have hcop : IsCoprime a (M : ℤ) :=
    isCoprime_shift_baseModulus (by omega) (by linarith) ha haν ha_lt'
  have ha_M : a.natAbs < M := by
    have h1 : (a.natAbs : ℝ) < (modulusL₁ A z : ℝ) := by
      have : (0 : ℝ) ≤ (l₀ : ℝ) := by positivity
      linarith
    exact (by exact_mod_cast h1 : a.natAbs < modulusL₁ A z).trans_le hL1_le_M
  set R_m : ℝ := 3 * Real.log (M : ℝ) + X₀ + 2
  have hex_ub : ∃ p : ℕ, p.Prime ∧ (p : ℤ) ≡ a [ZMOD (M : ℤ)] ∧ a < (p : ℤ) ∧
      (p : ℝ) < R_m * (M : ℝ) * (Real.log (R_m * (M : ℝ))) ^ A := by
    rcases le_or_gt a 0 with ha0 | ha_pos
    · obtain ⟨p, hp, hmod, hlt⟩ := heathBrownWeakBoundAt_iff.mp hHB M hl_le a hcop
      have ha_p : a < (p : ℤ) := lt_of_le_of_lt ha0 (by exact_mod_cast hp.pos)
      have hM3 : 3 ≤ M := by
        have h12 : (2 : ℝ) ≤ (z : ℝ) / 6 := by
          have : (12 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz12
          linarith
        have hlog1 : 1 < Real.log (z : ℝ) := one_lt_log_of_three_le (by omega)
        have h2_lt : (2 : ℝ) < ((z : ℝ) / 6) ^ (Real.log (z : ℝ)) := by
          calc (2 : ℝ) = 2 ^ (1 : ℝ) := (Real.rpow_one 2).symm
            _ < 2 ^ (Real.log (z : ℝ)) := Real.rpow_lt_rpow_of_exponent_lt one_lt_two hlog1
            _ ≤ ((z : ℝ) / 6) ^ (Real.log (z : ℝ)) :=
                Real.rpow_le_rpow (by norm_num) h12 (by linarith)
        exact (by exact_mod_cast (by linarith : (2 : ℝ) < (modulusL₁ A z : ℝ)) :
          3 ≤ modulusL₁ A z).trans hL1_le_M
      have hlogM_gt1 : 1 < Real.log (M : ℝ) := one_lt_log_of_three_le hM3
      have hRM_ge1 : (1 : ℝ) ≤ R_m := by dsimp [R_m]; linarith
      have hlog_mono : (Real.log (M : ℝ)) ^ A ≤ (Real.log (R_m * (M : ℝ))) ^ A := by
        refine Real.rpow_le_rpow (by positivity) (Real.log_le_log (by positivity) ?_) (by linarith)
        exact le_mul_of_one_le_left (by positivity) hRM_ge1
      have hmul_le : (M : ℝ) * (Real.log (M : ℝ)) ^ A ≤
          R_m * (M : ℝ) * (Real.log (R_m * (M : ℝ))) ^ A := by
        calc (M : ℝ) * (Real.log (M : ℝ)) ^ A
            ≤ (R_m * (M : ℝ)) * (Real.log (M : ℝ)) ^ A :=
              mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) hRM_ge1)
                (by positivity)
          _ ≤ R_m * (M : ℝ) * (Real.log (R_m * (M : ℝ))) ^ A :=
              mul_le_mul_of_nonneg_left hlog_mono (by positivity)
      exact ⟨p, hp, hmod, ha_p, hlt.trans_le hmul_le⟩
    · have hX : X₀ ≤ R_m := by
        have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_pos
        have hlogM_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg hM_ge1
        dsimp [R_m]; linarith
      have hr_ex : ∃ r : ℕ, r.Prime ∧ 3 ≤ r ∧ (r : ℝ) ≤ R_m ∧ ¬ r ∣ M := by
        by_contra hnone; push Not at hnone
        set S := (Finset.Icc 0 ⌊R_m⌋₊).filter fun r ↦ r.Prime ∧ 3 ≤ r
        have hprod_le : ∏ r ∈ S, r ≤ M := by
          have hdvd_prod : (∏ r ∈ S, (r : ℤ)) ∣ (M : ℤ) :=
            Finset.prod_dvd_of_coprime
              (fun x hx y hy hxy ↦ Nat.isCoprime_iff_coprime.mpr
                ((Nat.coprime_primes (Finset.mem_filter.mp hx).2.1
                  (Finset.mem_filter.mp hy).2.1).mpr hxy))
              fun r hr ↦ by
                have hmem := Finset.mem_filter.mp hr
                exact Int.ofNat_dvd.mpr (hnone r hmem.2.1 hmem.2.2
                  ((Nat.cast_le.mpr (Finset.mem_Icc.mp hmem.1).2).trans
                    (Nat.floor_le (by linarith [hX₀, hX]))))
          rw [← Nat.cast_prod] at hdvd_prod
          exact Nat.le_of_dvd hM_pos (Int.ofNat_dvd.mp hdvd_prod)
        have hth : Chebyshev.theta R_m ≤ Real.log 2 + Real.log (M : ℝ) := by
          have h2_le : 2 ≤ ⌊R_m⌋₊ := Nat.le_floor (by norm_num; linarith [hX₀, hX])
          have hsplit : ((Finset.Icc 0 ⌊R_m⌋₊).filter Nat.Prime) = insert 2 S := by
            ext q; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc,
              Nat.zero_le, true_and, S]
            constructor
            · rintro ⟨hq1, hq2⟩
              rcases eq_or_lt_of_le hq2.two_le with rfl | h2q
              · exact Or.inl rfl
              · exact Or.inr ⟨hq1, hq2, by omega⟩
            · rintro (rfl | ⟨hq1, hq2, _⟩)
              · exact ⟨h2_le, Nat.prime_two⟩
              · exact ⟨hq1, hq2⟩
          have h2n : 2 ∉ S := fun h ↦ by have := (Finset.mem_filter.mp h).2.2; omega
          rw [Chebyshev.theta_eq_sum_Icc, hsplit, Finset.sum_insert h2n, Nat.cast_ofNat]
          have hsumS : ∑ r ∈ S, Real.log (r : ℝ) = Real.log ((∏ r ∈ S, r : ℕ) : ℝ) := by
            rw [Nat.cast_prod, Real.log_prod]
            intro r hr; exact (Nat.cast_pos.mpr (Finset.mem_filter.mp hr).2.1.pos).ne'
          rw [hsumS]
          have hlogS : Real.log ((∏ r ∈ S, r : ℕ) : ℝ) ≤ Real.log (M : ℝ) :=
            Real.log_le_log (Nat.cast_pos.mpr (Finset.prod_pos fun r hr ↦
              (Finset.mem_filter.mp hr).2.1.pos)) (by exact_mod_cast hprod_le)
          linarith
        have hhalf := htheta R_m hX
        have h2lt := Real.log_two_lt_d9
        have : R_m / 2 ≤ Real.log (M : ℝ) + 1 := by linarith
        dsimp [R_m] at this; linarith
      obtain ⟨r, hr_prime, hr3, hr_le, hr_ndvd⟩ := hr_ex
      have hcop_rM : Nat.Coprime r M := (hr_prime.coprime_iff_not_dvd).2 hr_ndvd
      set a_mod : ℕ := Int.toNat (a % (M : ℤ))
      have ha_mod_eq : (a_mod : ℤ) = a % (M : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg a (by exact_mod_cast hM_pos.ne'))
      set c_r : ℕ := if (a % (r : ℤ) = 1) then 2 else 1
      have hcr_cop : Nat.Coprime c_r r := by
        dsimp [c_r]; split_ifs
        · exact (hr_prime.coprime_iff_not_dvd.mpr fun h2 ↦ by
            have := Nat.le_of_dvd (by decide) h2; omega).symm
        · exact Nat.coprime_one_left r
      have hcr_ne : ¬ ((c_r : ℤ) ≡ a [ZMOD (r : ℤ)]) := by
        dsimp [c_r]; split_ifs with h1
        · intro h2
          have h2a : (2 : ℤ) ≡ a [ZMOD (r : ℤ)] := by simpa using h2
          have ha1 : a ≡ 1 [ZMOD (r : ℤ)] := by
            rw [Int.ModEq, h1, Int.emod_eq_of_lt zero_le_one (by exact_mod_cast (by omega : 1 < r))]
          obtain ⟨q, hq⟩ := (h2a.trans ha1).dvd
          have hr1 : (r : ℤ) ∣ 1 := ⟨-q, by linarith⟩
          have : (r : ℤ) ≤ 1 := Int.le_of_dvd one_pos hr1
          omega
        · intro h2; apply h1
          have h1a : a ≡ 1 [ZMOD (r : ℤ)] := by simpa using h2.symm
          have hmod := h1a.eq
          rwa [Int.emod_eq_of_lt zero_le_one (by exact_mod_cast (by omega : 1 < r))] at hmod
      set bN : ℕ := (Nat.chineseRemainder hcop_rM c_r a_mod).1
      have hb_r_nat : bN ≡ c_r [MOD r] := (Nat.chineseRemainder hcop_rM c_r a_mod).2.1
      have hb_r : (bN : ℤ) ≡ (c_r : ℤ) [ZMOD (r : ℤ)] := Int.natCast_modEq_iff.mpr hb_r_nat
      have hb_M : (bN : ℤ) ≡ a [ZMOD (M : ℤ)] := by
        have h1 : (bN : ℤ) ≡ (a_mod : ℤ) [ZMOD (M : ℤ)] :=
          Int.natCast_modEq_iff.mpr (Nat.chineseRemainder hcop_rM c_r a_mod).2.2
        rw [ha_mod_eq] at h1
        exact h1.trans (Int.mod_modEq a (M : ℤ))
      have hb_cop : IsCoprime (bN : ℤ) ((r * M : ℕ) : ℤ) := by
        push_cast; refine IsCoprime.mul_right ?_ ?_
        · exact Nat.isCoprime_iff_coprime.mpr
            (by rw [Nat.coprime_iff_gcd_eq_one, hb_r_nat.gcd_eq]; exact hcr_cop.gcd_eq_one)
        · obtain ⟨u, v, huv⟩ := hcop
          obtain ⟨t, ht⟩ := hb_M.symm.dvd
          refine ⟨u, v - u * t, ?_⟩
          linear_combination huv + u * ht
      have hl_rM : l₀ ≤ r * M := hl_le.trans (Nat.le_mul_of_pos_left M hr_prime.pos)
      obtain ⟨p, hp, hmod_p, hlt_p⟩ :=
        heathBrownWeakBoundAt_iff.mp hHB (r * M) hl_rM (bN : ℤ) hb_cop
      have hmod_M : (p : ℤ) ≡ a [ZMOD (M : ℤ)] :=
        (hmod_p.of_dvd (by push_cast; exact dvd_mul_left (M : ℤ) (r : ℤ))).trans hb_M
      have hmod_r : (p : ℤ) ≡ (c_r : ℤ) [ZMOD (r : ℤ)] :=
        (hmod_p.of_dvd (by push_cast; exact dvd_mul_right (r : ℤ) (M : ℤ))).trans hb_r
      have hp_ne_a : (p : ℤ) ≠ a := fun hpa ↦ by
        rw [hpa] at hmod_r; exact hcr_ne hmod_r.symm
      have ha_p : a < (p : ℤ) := by
        obtain ⟨q, hq⟩ := hmod_M.symm.dvd
        have hp_eq : (p : ℤ) = a + (M : ℤ) * q := by linarith
        rcases le_or_gt q 0 with hq0 | hq1
        · exfalso
          rcases eq_or_lt_of_le hq0 with rfl | hqn
          · exact hp_ne_a (by linarith)
          · have hqle1 : q ≤ -1 := by omega
            have hM_le : (M : ℤ) * q ≤ -(M : ℤ) := by nlinarith
            have h1 : (p : ℤ) ≤ a - (M : ℤ) := by linarith
            have ha_M_Z : a < (M : ℤ) := by
              have : (a.natAbs : ℤ) < (M : ℤ) := by exact_mod_cast ha_M
              linarith [le_trans (le_abs_self a) (by rw [Int.abs_eq_natAbs])]
            linarith [show (0 : ℤ) < (p : ℤ) by exact_mod_cast hp.pos]
        · have : 1 ≤ q := by omega
          have : (M : ℤ) ≤ (M : ℤ) * q := le_mul_of_one_le_right (by positivity) this
          linarith
      have hrM_le : ((r * M : ℕ) : ℝ) * (Real.log ((r * M : ℕ) : ℝ)) ^ A ≤
          R_m * (M : ℝ) * (Real.log (R_m * (M : ℝ))) ^ A := by
        push_cast
        have h1 : (r : ℝ) * (M : ℝ) ≤ R_m * (M : ℝ) :=
          mul_le_mul_of_nonneg_right hr_le (by positivity)
        have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_prime.one_le
        have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_pos
        have hrM1 : (1 : ℝ) ≤ (r : ℝ) * (M : ℝ) := one_le_mul_of_one_le_of_one_le hr1 hM1
        have hlog_mono : (Real.log ((r : ℝ) * (M : ℝ))) ^ A ≤ (Real.log (R_m * (M : ℝ))) ^ A :=
          Real.rpow_le_rpow (Real.log_nonneg hrM1)
            (Real.log_le_log (by positivity) h1) (by linarith)
        have hlog_rm_nn : 0 ≤ (Real.log ((r : ℝ) * (M : ℝ))) ^ A :=
          Real.rpow_nonneg (Real.log_nonneg hrM1) _
        exact mul_le_mul h1 hlog_mono hlog_rm_nn (by positivity)
      exact ⟨p, hp, hmod_M, ha_p, hlt_p.trans_le hrM_le⟩
  obtain ⟨p_ub, hp_ub, hmod_ub, ha_ub, hlt_ub⟩ := hex_ub
  have hP_mem : constructedPrimeP A z ν a ∈
      {P : ℕ | P.Prime ∧ (P : ℤ) ≡ a [ZMOD (M : ℤ)] ∧ a < (P : ℤ)} :=
    constructedPrimeP_def A z ν a ▸ Nat.sInf_mem ⟨p_ub, hp_ub, hmod_ub, ha_ub⟩
  have hP_le_ub : constructedPrimeP A z ν a ≤ p_ub :=
    constructedPrimeP_def A z ν a ▸ Nat.sInf_le ⟨hp_ub, hmod_ub, ha_ub⟩
  obtain ⟨hP_prime, hP_mod, ha_P⟩ := hP_mem
  have hP_ub :
      (constructedPrimeP A z ν a : ℝ) < R_m * (M : ℝ) * (Real.log (R_m * (M : ℝ))) ^ A :=
    (Nat.cast_le.mpr hP_le_ub).trans_lt hlt_ub
  obtain ⟨q_int, hq_int⟩ := hP_mod.symm.dvd
  have hk3_Z : 1 ≤ q_int := by
    by_contra hle; have hle0 : q_int ≤ 0 := by omega
    have hM_nn : (0 : ℤ) ≤ (M : ℤ) := by positivity
    have hmul : (M : ℤ) * q_int ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hM_nn hle0
    linarith [show (constructedPrimeP A z ν a : ℤ) = a + (M : ℤ) * q_int by linarith]
  have hk3_val : (constructedK₃ A z ν a : ℤ) = q_int := by
    rw [constructedK₃_def, show baseModulus A z ν a = M from rfl]
    have hsub : (constructedPrimeP A z ν a : ℤ) - a = (M : ℤ) * q_int := by linarith
    rw [hsub, Int.mul_ediv_cancel_left q_int (by exact_mod_cast hM_pos.ne')]
    exact Int.toNat_of_nonneg (by omega)
  have hk3_ge1 : 1 ≤ constructedK₃ A z ν a := by omega
  have hP_eq : (constructedPrimeP A z ν a : ℤ) =
      (M : ℤ) * (constructedK₃ A z ν a : ℤ) + a := by
    have h1 : (constructedPrimeP A z ν a : ℤ) = a + (M : ℤ) * q_int := by linarith
    rw [← hk3_val] at h1; linarith
  have hk3_lt : (constructedK₃ A z ν a : ℝ) ≤ R_m * (Real.log (R_m * (M : ℝ))) ^ A + 1 := by
    have ha_neg_le : -(a : ℝ) ≤ (a.natAbs : ℝ) := by
      have h2' := abs_le.mp (le_of_eq (Int.abs_eq_natAbs a))
      linarith [show -(a.natAbs : ℝ) ≤ (a : ℝ) by simpa using (Int.cast_le (R := ℝ)).mpr h2'.1]
    have ha_M_real : (a.natAbs : ℝ) < (M : ℝ) := by exact_mod_cast ha_M
    have hP_eqR : (constructedPrimeP A z ν a : ℝ) =
        (M : ℝ) * (constructedK₃ A z ν a : ℝ) + (a : ℝ) := by exact_mod_cast hP_eq
    have hmul : (M : ℝ) * (constructedK₃ A z ν a : ℝ) <
        (M : ℝ) * (R_m * (Real.log (R_m * (M : ℝ))) ^ A + 1) := by
      calc (M : ℝ) * (constructedK₃ A z ν a : ℝ)
          = (constructedPrimeP A z ν a : ℝ) - (a : ℝ) := by linarith
        _ < R_m * (M : ℝ) * (Real.log (R_m * (M : ℝ))) ^ A + (a.natAbs : ℝ) := by linarith
        _ < R_m * (M : ℝ) * (Real.log (R_m * (M : ℝ))) ^ A + (M : ℝ) := by linarith
        _ = (M : ℝ) * (R_m * (Real.log (R_m * (M : ℝ))) ^ A + 1) := by ring
    exact (lt_of_mul_lt_mul_left hmul (by positivity)).le
  have hk3_z : (constructedK₃ A z ν a : ℝ) ≤ (z : ℝ) ^ (2 * A * Real.log (z : ℝ)) :=
    hk3_lt.trans hbound1
  refine ⟨hP_prime, hP_mod, ha_P, hk3_ge1, hP_eq, hk3_z, ?_⟩
  have hlog1 : 1 < Real.log (z : ℝ) := one_lt_log_of_three_le (by omega)
  have hll_pos : 0 < Real.log (Real.log (z : ℝ)) := Real.log_pos hlog1
  have hA0 : 0 ≤ A := by linarith
  set E := (z : ℝ) ^ (Real.log (z : ℝ) - 2 * Real.log (Real.log (z : ℝ)))
  set F := (Real.log (z : ℝ)) ^ 2 + 2 * A * Real.log (Real.log (z : ℝ))
  have hEF_nn : 0 ≤ E * F := by dsimp [E, F]; positivity
  have hR_ge1 : 1 ≤ R_m := by
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_pos
    have hln : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg hM1
    dsimp [R_m]; linarith
  have hRM1 : 1 ≤ R_m * (M : ℝ) := by
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_pos
    exact one_le_mul_of_one_le_of_one_le hR_ge1 hM1
  have hlogRM_nn : 0 ≤ (Real.log (R_m * (M : ℝ))) ^ A := Real.rpow_nonneg (Real.log_nonneg hRM1) _
  have hP_le' : (constructedPrimeP A z ν a : ℝ) ≤
      (M : ℝ) * (R_m * (Real.log (R_m * (M : ℝ))) ^ A) := by linarith
  calc (constructedPrimeP A z ν a : ℝ)
      ≤ (M : ℝ) * (R_m * (Real.log (R_m * (M : ℝ))) ^ A) := hP_le'
    _ ≤ Real.exp ((2 + ε / 4) * E * F) * Real.exp ((ε / 2) * E * F) :=
        mul_le_mul hM_le hbound2 (mul_nonneg (zero_le_one.trans hR_ge1) hlogRM_nn) (by positivity)
    _ ≤ Real.exp ((2 + ε) * E * F) := by
        rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
        nlinarith [hε, hEF_nn]

end Papers.arxiv_2607_02738
