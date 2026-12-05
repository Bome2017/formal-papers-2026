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

public import PaperLib.GroupTheory.FiniteAbelian.VanEmdeBoas
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2607_02738.AuxiliaryPrime
public import Papers.arxiv_2607_02738.Defs
public import Papers.arxiv_2607_02738.PrimePools

import PaperLib.NumberTheory.ArithmeticFunction.Carmichael
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Constructing $(a, a)$-Carmichael Factor Families and Lemma 8–9 Bounds

This module formalizes the full modulus $M' = L_1 L_2 k_1 k_2 k_3 \nu$, Theorem 2,
the squarefree factor families $F_i(z, X)$, Section 8 Lemma 8, and Section 8
Lemma 9 of Thomas Wright, *"$(a,a)$-Carmichael numbers and greatest common divisors
of $p-a$"* (`arXiv:2607.02738v2`), combining `CommGroup.davenportConstant`,
`ZMod.units_davenportConstant_le`, and `CommGroup.choose_div_choose_le_card_oneProdSubseqFinsets`
from `PaperLib.GroupTheory.FiniteAbelian.VanEmdeBoas` with the shifted-prime pools and auxiliary
prime $P$ from `Papers.arxiv_2607_02738.PrimePools` and `Papers.arxiv_2607_02738.AuxiliaryPrime`
under standard Lean axioms. The final products $P n_1 n_2$, target threshold $X(z)$, Theorems 3 and
4, and Theorem 1 are completed in
`Papers.arxiv_2607_02738.CarmichaelProducts` and `Papers.arxiv_2607_02738.AsymptoticTheorem`.

## Main declarations

- `Papers.arxiv_2607_02738.fullModulus` (`fullModulus_def`, `fullModulus_pos`),
  `Papers.arxiv_2607_02738.carmichaelFactorFamily` (`carmichaelFactorFamily_def`,
  `mem_carmichaelFactorFamily_iff`), and
  `Papers.arxiv_2607_02738.carmichaelFactorFamily_zero_eq_empty`:
  the full construction modulus $M' = L_1 L_2 k_1 k_2 k_3 \nu$, the squarefree product family
  $F_i(z, X)$, and the `a = 0` emptiness counterexample.
- `Papers.arxiv_2607_02738.theorem_2_van_emde_boas_kruyswijk` and
  `Papers.arxiv_2607_02738.not_units_davenportConstant_three_lt`:
  Theorem 2 and the cyclic sharpness witness refuting strict `<` at `L = 3`.
- `Papers.arxiv_2607_02738.eventually_davenportConstant_fullModulus_lt_exp`:
  Section 8 Lemma 8, proving $s(L_1 L_2 k_1 k_2 k_3 \nu) < e^z$ eventually.
- `Papers.arxiv_2607_02738.eventually_coprime_constructedPrimeSet_fullModulus`,
  `Papers.arxiv_2607_02738.card_carmichaelFactorFamily_ge_div_choose`,
  `Papers.arxiv_2607_02738.pow_div_le_card_carmichaelFactorFamily`, and
  `Papers.arxiv_2607_02738.eventually_card_carmichaelFactorFamily_ge`:
  coprimality of $\mathcal{P}_{k_i}$ with $M'$, generalized multiplicity-$t$ lower bounds for
  $|F_i(z, X)|$, and Section 8 Lemma 9.

## Source correspondence

`aa_carm_with_fixed_GCD_7_final_copy.tex` (`arXiv:2607.02738v2`):
- Section 8 (*"Constructing a Carmichael Number"*, lines 479--549):
  - Theorem 2 (`\label{veb}`, lines 482--486):
    `theorem_2_van_emde_boas_kruyswijk` (wrapping `ZMod.units_davenportConstant_le`,
    `ZMod.units_davenportConstant_lt_of_carmichael_lt_totient`, and
    `CommGroup.choose_div_choose_le_card_oneProdSubseqFinsets`).
  - Lemma 8 (`\label{sbounds}`, lines 488--498): `eventually_davenportConstant_fullModulus_lt_exp`.
  - Definition of $F_i(z, X)$ and Lemma 9 (`\label{ni}`, lines 500--549): `carmichaelFactorFamily`,
    `card_carmichaelFactorFamily_ge_div_choose`, `pow_div_le_card_carmichaelFactorFamily`,
    `eventually_card_carmichaelFactorFamily_ge`, `carmichaelFactorFamily_zero_eq_empty`.

## Formalization notes

- Theorem 2 (`\label{veb}`, line 484) asserts strict `<` for every $L$, whereas equality holds
  whenever $(\mathbb{Z}/L\mathbb{Z})^\times$ is cyclic (`not_units_davenportConstant_three_lt`).
- Section 8 Lemma 9 (`\label{ni}`, lines 508--515) requires `a ≠ 0`
  (`carmichaelFactorFamily_zero_eq_empty`); for `a = 0` and `(0, ν) = 1`, `ν = 1`, and the main
  theorem holds unconditionally via `n = 2p` (`fixedGcdCarmichaelCount_zero_shift_lower_bound` in
  `Defs.lean`).
- In the proof of Lemma 9 (`\label{ni}`, lines 531--535), the paper takes squarefree products
  `n_i = ∏_{p ∈ I} p` of nonempty subsets `I ⊆ P_{k_i}` whose product in `(ZMod M')ˣ` is `1`; for
  different subsets `I₁ ≠ I₂`, their products `∏ p ∈ I₁, p ≠ ∏ p ∈ I₂, p` are distinct by unique
  prime factorization, so `I ↦ ∏ p ∈ I, p` embeds the bounded unit-product-$1$ subsets into
  `F_i(z, X)`.
-/

public section

namespace Papers.arxiv_2607_02738

/-! ### 1. Full Construction Modulus and Squarefree Product Families $F_i(z, X)$ -/

/-- The full construction modulus $M' = L_1 L_2 k_1 k_2 k_3 \nu$. -/
noncomputable def fullModulus (A : ℝ) (z ν : ℕ) (a : ℤ) : ℕ :=
  baseModulus A z ν a * constructedK₃ A z ν a

/-- Definitional equality for `fullModulus`. -/
theorem fullModulus_def (A : ℝ) (z ν : ℕ) (a : ℤ) :
    fullModulus A z ν a = baseModulus A z ν a * constructedK₃ A z ν a := by rfl

/-- `0 < fullModulus A z ν a` whenever `1 ≤ ν` and `1 ≤ constructedK₃ A z ν a`. -/
theorem fullModulus_pos {A : ℝ} {z ν : ℕ} {a : ℤ}
    (hν : 1 ≤ ν) (hk₃ : 1 ≤ constructedK₃ A z ν a) :
    0 < fullModulus A z ν a := by
  rw [fullModulus_def]
  exact Nat.mul_pos (baseModulus_pos hν) hk₃

/-- The prime-factor product family $F_i(z, X)$ (`i = 1` selects `constructedPrimeSetP₁`, else
`constructedPrimeSetP₂`) of squarefree integers `1 < n ≤ X` whose prime factors all lie in
`constructedPrimeSetPᵢ A z ν a` and satisfying `n ≡ 1 [MOD fullModulus A z ν a]`. -/
noncomputable def carmichaelFactorFamily (i : ℕ) (A : ℝ) (z ν : ℕ) (a : ℤ) (X : ℝ) : Finset ℕ :=
  let Pset := if i = 1 then constructedPrimeSetP₁ A z ν a else constructedPrimeSetP₂ A z ν a
  ((Pset.powerset.image fun I ↦ ∏ p ∈ I, p).filter fun n : ℕ ↦
    1 < n ∧ (n : ℝ) ≤ X ∧ Squarefree n ∧ n ≡ 1 [MOD fullModulus A z ν a])

/-- Definitional equality for `carmichaelFactorFamily`. -/
theorem carmichaelFactorFamily_def (i : ℕ) (A : ℝ) (z ν : ℕ) (a : ℤ) (X : ℝ) :
    carmichaelFactorFamily i A z ν a X =
      let Pset := if i = 1 then constructedPrimeSetP₁ A z ν a else constructedPrimeSetP₂ A z ν a
      ((Pset.powerset.image fun I ↦ ∏ p ∈ I, p).filter fun n : ℕ ↦
        1 < n ∧ (n : ℝ) ≤ X ∧ Squarefree n ∧ n ≡ 1 [MOD fullModulus A z ν a]) := by rfl

/-- Membership characterization for `carmichaelFactorFamily`. -/
theorem mem_carmichaelFactorFamily_iff {i z ν : ℕ} {A X : ℝ} {a : ℤ} {n : ℕ} :
    n ∈ carmichaelFactorFamily i A z ν a X ↔
      1 < n ∧ (n : ℝ) ≤ X ∧ Squarefree n ∧ n ≡ 1 [MOD fullModulus A z ν a] ∧
        ∀ p : ℕ, p.Prime → p ∣ n →
          p ∈ (if i = 1 then constructedPrimeSetP₁ A z ν a else constructedPrimeSetP₂ A z ν a) := by
  classical
  rw [carmichaelFactorFamily_def]
  set Pset := if i = 1 then constructedPrimeSetP₁ A z ν a else constructedPrimeSetP₂ A z ν a
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨hmem, hn1, hnX, hsq, hmod⟩
    rw [Finset.mem_image] at hmem
    obtain ⟨I, hI, rfl⟩ := hmem
    rw [Finset.mem_powerset] at hI
    refine ⟨hn1, hnX, hsq, hmod, fun p hp hpd ↦ ?_⟩
    have hPprime : ∀ q ∈ I, q.Prime := fun q hq ↦ by
      have hqm := hI hq
      dsimp [Pset] at hqm; split_ifs at hqm
      · rw [constructedPrimeSetP₁_def, primePool₁_def] at hqm
        exact prime_of_mem_shiftedPrimePool hqm
      · rw [constructedPrimeSetP₂_def, primePool₂_def] at hqm
        exact prime_of_mem_shiftedPrimePool hqm
    obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff _).mp hpd
    have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp (hPprime q hq)).mp hpq
    exact heq ▸ hI hq
  · rintro ⟨hn1, hnX, hsq, hmod, hpf⟩
    refine ⟨Finset.mem_image.mpr ⟨n.primeFactors, Finset.mem_powerset.mpr ?_, ?_⟩,
      hn1, hnX, hsq, hmod⟩
    · intro p hp
      obtain ⟨hp_p, hpd, _⟩ := Nat.mem_primeFactors.mp hp
      exact hpf p hp_p hpd
    · exact Nat.prod_primeFactors_of_squarefree hsq

/-- Emptiness at `a = 0`: whenever `2 ≤ z`, `carmichaelFactorFamily i A z ν 0 X = ∅`
unconditionally. -/
theorem carmichaelFactorFamily_zero_eq_empty {i : ℕ} {A : ℝ} {z ν : ℕ} {X : ℝ}
    (hz : 2 ≤ z) :
    carmichaelFactorFamily i A z ν 0 X = ∅ := by
  classical
  rw [Finset.eq_empty_iff_forall_notMem]
  intro n hn
  obtain ⟨hn1, _, _, _, hpf⟩ := mem_carmichaelFactorFamily_iff.mp hn
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
  have hmem := hpf p hp hpd
  split_ifs at hmem
  · rw [constructedPrimeSetP₁_def, primePool₁_def] at hmem
    exact absurd hmem (by rw [shiftedPrimePool_zero_eq_empty hz]; simp)
  · rw [constructedPrimeSetP₂_def, primePool₂_def] at hmem
    exact absurd hmem (by rw [shiftedPrimePool_zero_eq_empty hz]; simp)

/-! ### 2. Asymptotic Helpers and Lemma 8: $s(L_1 L_2 k_1 k_2 k_3 \nu) < e^z$ -/

private lemma one_lt_log_of_three_le {z : ℕ} (hz : 3 ≤ z) : 1 < Real.log (z : ℝ) := by
  rw [Real.lt_log_iff_exp_lt (by positivity)]
  have h3 : (2.7182818286 : ℝ) < (3 : ℝ) := by norm_num
  exact (Real.exp_one_lt_d9.trans h3).trans_le (by exact_mod_cast hz)

private lemma tendsto_rpow_mul_exp_neg_mul_nat (s b : ℝ) (hb : 0 < b) :
    Filter.Tendsto (fun z : ℕ ↦ (z : ℝ) ^ s * Real.exp (-b * (z : ℝ))) Filter.atTop (nhds 0) :=
  (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s b hb).comp tendsto_natCast_atTop_atTop

private lemma tendsto_rpow_log_mul_exp_neg_mul_nat (c s b : ℝ) (hb : 0 < b) :
    Filter.Tendsto
      (fun z : ℕ ↦ (z : ℝ) ^ c * (Real.log (z : ℝ)) ^ s * Real.exp (-b * (z : ℝ)))
      Filter.atTop (nhds 0) := by
  have hs0 : 0 ≤ max s 0 := le_max_right s 0
  have hev : ∀ᶠ z : ℕ in Filter.atTop,
      ‖(z : ℝ) ^ c * (Real.log (z : ℝ)) ^ s * Real.exp (-b * (z : ℝ))‖ ≤
        (z : ℝ) ^ (c + max s 0) * Real.exp (-b * (z : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop 3] with z hz3
    have hz_pos : (0 : ℝ) < (z : ℝ) := by positivity
    have hlog1 : 1 < Real.log (z : ℝ) := one_lt_log_of_three_le hz3
    have hlog_le : Real.log (z : ℝ) ≤ (z : ℝ) :=
      (Real.log_le_sub_one_of_pos hz_pos).trans (by linarith)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hls : (Real.log (z : ℝ)) ^ s ≤ (Real.log (z : ℝ)) ^ (max s 0) :=
      Real.rpow_le_rpow_of_exponent_le hlog1.le (le_max_left s 0)
    have hpow : (Real.log (z : ℝ)) ^ (max s 0) ≤ (z : ℝ) ^ (max s 0) :=
      Real.rpow_le_rpow (zero_lt_one.trans hlog1).le hlog_le hs0
    calc (z : ℝ) ^ c * (Real.log (z : ℝ)) ^ s * Real.exp (-b * (z : ℝ))
        ≤ (z : ℝ) ^ c * (z : ℝ) ^ (max s 0) * Real.exp (-b * (z : ℝ)) := by
          gcongr; exact hls.trans hpow
      _ = (z : ℝ) ^ (c + max s 0) * Real.exp (-b * (z : ℝ)) := by rw [← Real.rpow_add hz_pos]
  exact squeeze_zero_norm' hev (tendsto_rpow_mul_exp_neg_mul_nat (c + max s 0) b hb)

private lemma carmichael_two_pow_add_dvd {e₁ e₂ : ℕ} (he₁ : 1 ≤ e₁) :
    ArithmeticFunction.carmichael (2 ^ (e₁ + e₂)) ∣
      ArithmeticFunction.carmichael (2 ^ e₁) * 2 ^ e₂ := by
  rcases le_or_gt e₁ 2 with h12 | h13 <;>
    rcases le_or_gt (e₁ + e₂) 2 with hs2 | hs3
  · rw [ArithmeticFunction.carmichael_two_pow_of_le_two h12,
      ArithmeticFunction.carmichael_two_pow_of_le_two hs2, ← pow_add]
    exact Nat.pow_dvd_pow 2 (by omega)
  · rw [ArithmeticFunction.carmichael_two_pow_of_le_two h12,
      ArithmeticFunction.carmichael_two_pow_of_ne_two (by omega), ← pow_add]
    exact Nat.pow_dvd_pow 2 (by omega)
  · omega
  · rw [ArithmeticFunction.carmichael_two_pow_of_ne_two (by omega),
      ArithmeticFunction.carmichael_two_pow_of_ne_two (by omega), ← pow_add]
    exact Nat.pow_dvd_pow 2 (by omega)

private lemma carmichael_mul_le (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    ArithmeticFunction.carmichael (a * b) ≤ ArithmeticFunction.carmichael a * b := by
  have hab : a * b ≠ 0 := (Nat.mul_pos ha hb).ne'
  have : NeZero (a * b) := ⟨hab⟩
  set S := (a * b).primeFactors
  set S₁ := S.filter fun p ↦ p ∣ a
  set S₂ := S.filter fun p ↦ ¬ p ∣ a
  have hS_prime : ∀ p ∈ S, p.Prime := fun p hp ↦ Nat.prime_of_mem_primeFactors hp
  have hS_split : S₁ ∪ S₂ = S := Finset.filter_union_filter_not_eq (fun p ↦ p ∣ a) S
  let L₁ : ℕ := S₁.lcm fun p ↦ ArithmeticFunction.carmichael (p ^ (a * b).factorization p)
  let L₂ : ℕ := S₂.lcm fun p ↦ ArithmeticFunction.carmichael (p ^ (a * b).factorization p)
  have hca_eq : ArithmeticFunction.carmichael (a * b) = Nat.lcm L₁ L₂ := by
    have hcf := ArithmeticFunction.carmichael_factorization (a * b)
    change ArithmeticFunction.carmichael (a * b) =
      S.lcm (fun p ↦ ArithmeticFunction.carmichael (p ^ (a * b).factorization p)) at hcf
    rw [hcf, ← hS_split, Finset.lcm_union]; rfl
  let b₁ : ℕ := ∏ p ∈ S₁, p ^ b.factorization p
  let b₂ : ℕ := ∏ p ∈ S₂, p ^ b.factorization p
  have hb₁_pos : 0 < b₁ :=
    Finset.prod_pos fun p hp ↦ pow_pos (hS_prime p (Finset.mem_filter.mp hp).1).pos _
  have hb₂_pos : 0 < b₂ :=
    Finset.prod_pos fun p hp ↦ pow_pos (hS_prime p (Finset.mem_filter.mp hp).1).pos _
  have hb_eq : b₁ * b₂ = b := by
    have hsub : b.primeFactors ⊆ S := Nat.primeFactors_mono (dvd_mul_left b a) hab
    have hsupp : b.factorization.support = b.primeFactors := Nat.support_factorization b
    have hb_prod : b = ∏ p ∈ S, p ^ b.factorization p := by
      have h1 : ∏ p ∈ b.primeFactors, p ^ b.factorization p = b := by
        rw [← hsupp]; exact Nat.prod_factorization_pow_eq_self hb.ne'
      have hsub_eq : ∏ p ∈ b.primeFactors, p ^ b.factorization p =
          ∏ p ∈ S, p ^ b.factorization p :=
        Finset.prod_subset hsub fun p _ hpnb ↦ by
          have hz : b.factorization p = 0 := by
            rw [← Finsupp.notMem_support_iff, hsupp]; exact hpnb
          rw [hz, pow_zero]
      exact h1.symm.trans hsub_eq
    rw [hb_prod]
    exact Finset.prod_filter_mul_prod_filter_not S (fun p ↦ p ∣ a)
      (fun p ↦ p ^ b.factorization p)
  have hca_pos : 0 < ArithmeticFunction.carmichael a := by
    have : NeZero a := ⟨ha.ne'⟩
    rw [ArithmeticFunction.carmichael_eq_exponent ha.ne']
    exact Nat.pos_of_ne_zero (Monoid.exponent_ne_zero_of_finite (G := (ZMod a)ˣ))
  have hL₁_dvd : L₁ ∣ ArithmeticFunction.carmichael a * b₁ := by
    refine Finset.lcm_dvd fun p hp ↦ ?_
    obtain ⟨hpS, hpa⟩ := Finset.mem_filter.mp hp
    have hpp := hS_prime p hpS
    have ha_fac : 1 ≤ a.factorization p := hpp.factorization_pos_of_dvd ha.ne' hpa
    rw [Nat.factorization_mul ha.ne' hb.ne', Finsupp.coe_add, Pi.add_apply]
    have hprime_dvd : ArithmeticFunction.carmichael (p ^ (a.factorization p + b.factorization p)) ∣
        ArithmeticFunction.carmichael (p ^ a.factorization p) * p ^ b.factorization p := by
      rcases eq_or_ne p 2 with rfl | hp2
      · exact carmichael_two_pow_add_dvd ha_fac
      · rw [ArithmeticFunction.carmichael_pow_of_prime_ne_two _ hpp hp2,
          ArithmeticFunction.carmichael_pow_of_prime_ne_two _ hpp hp2,
          Nat.totient_prime_pow hpp (by omega), Nat.totient_prime_pow hpp ha_fac]
        have heq : (p ^ (a.factorization p + b.factorization p - 1) * (p - 1)) =
            (p ^ (a.factorization p - 1) * (p - 1)) * p ^ b.factorization p := by
          rw [show a.factorization p + b.factorization p - 1 =
            (a.factorization p - 1) + b.factorization p by omega, pow_add]; ring
        rw [heq]
    have hca_p : ArithmeticFunction.carmichael (p ^ a.factorization p) ∣
        ArithmeticFunction.carmichael a :=
      ArithmeticFunction.carmichael_dvd (Nat.ordProj_dvd a p)
    have hpb_dvd : p ^ b.factorization p ∣ b₁ := Finset.dvd_prod_of_mem _ hp
    exact hprime_dvd.trans (mul_dvd_mul hca_p hpb_dvd)
  have hL₂_le : L₂ ≤ b₂ := by
    have hcop_b₂ : Set.Pairwise (S₂ : Set ℕ) (Nat.Coprime.onFun fun p ↦ p ^ b.factorization p) := by
      intro p hp q hq hpq
      have hpp := hS_prime p (Finset.mem_filter.mp hp).1
      have hqp := hS_prime q (Finset.mem_filter.mp hq).1
      exact ((Nat.coprime_primes hpp hqp).mpr hpq).pow _ _
    have hL₂_eq : L₂ = ArithmeticFunction.carmichael b₂ := by
      have h_eq : L₂ = S₂.lcm fun p ↦ ArithmeticFunction.carmichael (p ^ b.factorization p) := by
        refine Finset.lcm_congr rfl fun p hp ↦ ?_
        have hpa : ¬ p ∣ a := (Finset.mem_filter.mp hp).2
        rw [Nat.factorization_mul ha.ne' hb.ne', Finsupp.coe_add, Pi.add_apply,
          Nat.factorization_eq_zero_of_not_dvd hpa, zero_add]
      have hcf := ArithmeticFunction.carmichael_finsetProd hcop_b₂
      change ArithmeticFunction.carmichael b₂ =
        S₂.lcm (fun p ↦ ArithmeticFunction.carmichael (p ^ b.factorization p)) at hcf
      exact h_eq.trans hcf.symm
    rw [hL₂_eq]
    exact (Nat.le_of_dvd (Nat.totient_pos.mpr hb₂_pos)
      (ArithmeticFunction.carmichael_dvd_totient b₂)).trans (Nat.totient_le b₂)
  have hL₁_le : L₁ ≤ ArithmeticFunction.carmichael a * b₁ :=
    Nat.le_of_dvd (Nat.mul_pos hca_pos hb₁_pos) hL₁_dvd
  have hL₁_pos : 0 < L₁ := by
    by_contra h0; simp only [not_lt, Nat.le_zero] at h0
    have h := hca_eq; rw [h0, Nat.lcm_zero_left] at h
    have hcapos : 0 < ArithmeticFunction.carmichael (a * b) := by
      rw [ArithmeticFunction.carmichael_eq_exponent hab]
      exact Nat.pos_of_ne_zero (Monoid.exponent_ne_zero_of_finite (G := (ZMod (a * b))ˣ))
    omega
  have hL₂_pos : 0 < L₂ := by
    by_contra h0; simp only [not_lt, Nat.le_zero] at h0
    have h := hca_eq; rw [h0, Nat.lcm_zero_right] at h
    have hcapos : 0 < ArithmeticFunction.carmichael (a * b) := by
      rw [ArithmeticFunction.carmichael_eq_exponent hab]
      exact Nat.pos_of_ne_zero (Monoid.exponent_ne_zero_of_finite (G := (ZMod (a * b))ˣ))
    omega
  calc ArithmeticFunction.carmichael (a * b)
      = Nat.lcm L₁ L₂ := hca_eq
    _ ≤ L₁ * L₂ := Nat.le_of_dvd (Nat.mul_pos hL₁_pos hL₂_pos) (Nat.lcm_dvd_mul L₁ L₂)
    _ ≤ (ArithmeticFunction.carmichael a * b₁) * b₂ := Nat.mul_le_mul hL₁_le hL₂_le
    _ = ArithmeticFunction.carmichael a * b := by rw [mul_assoc, hb_eq]

/-- Van Emde Boas--Kruyswijk / Meshulam upper bound on `s(L) = davenportConstant (ZMod L)ˣ`
(with `≤` universally for `[NeZero L]`, and strict `<` when `carmichael L < totient L`, i.e.,
`(ZMod L)ˣ` is non-cyclic) together with the subsequence counting lower bound for `s(L) < t < v`. -/
theorem theorem_2_van_emde_boas_kruyswijk (L : ℕ) [NeZero L] :
    (CommGroup.davenportConstant (ZMod L)ˣ : ℝ) ≤
        (ArithmeticFunction.carmichael L : ℝ) *
          (1 + Real.log ((Nat.totient L : ℝ) / (ArithmeticFunction.carmichael L : ℝ))) ∧
      (ArithmeticFunction.carmichael L < Nat.totient L →
        (CommGroup.davenportConstant (ZMod L)ˣ : ℝ) <
          (ArithmeticFunction.carmichael L : ℝ) *
            (1 + Real.log ((Nat.totient L : ℝ) / (ArithmeticFunction.carmichael L : ℝ)))) ∧
      ∀ {v t : ℕ} (g : Fin v → (ZMod L)ˣ),
        CommGroup.davenportConstant (ZMod L)ˣ < t → t < v →
          (v.choose t : ℝ) / (v.choose (CommGroup.davenportConstant (ZMod L)ˣ) : ℝ) ≤
            ((CommGroup.oneProdSubseqFinsets g t
              (CommGroup.davenportConstant (ZMod L)ˣ)).card : ℝ) :=
  ⟨ZMod.units_davenportConstant_le L,
    fun hlt ↦ ZMod.units_davenportConstant_lt_of_carmichael_lt_totient L hlt,
    fun g hst htv ↦ CommGroup.choose_div_choose_le_card_oneProdSubseqFinsets g hst.le htv.le⟩

/-- Sharpness witness for cyclic `(ZMod L)ˣ`: at `L = 3`, strict inequality
`davenportConstant (ZMod 3)ˣ < carmichael 3 * (1 + log (totient 3 / carmichael 3))` fails because
equality holds (`davenportConstant (ZMod 3)ˣ = 2 = carmichael 3 * (1 + log 1)`). -/
theorem not_units_davenportConstant_three_lt :
    ¬ ((CommGroup.davenportConstant (ZMod 3)ˣ : ℝ) <
      (ArithmeticFunction.carmichael 3 : ℝ) *
        (1 + Real.log ((Nat.totient 3 : ℝ) / (ArithmeticFunction.carmichael 3 : ℝ)))) :=
  not_lt_of_ge ZMod.units_davenportConstant_three_eq.ge

/-- Asymptotic upper bound on the unit Davenport constant of `fullModulus A z ν a`: assuming
`2 ≤ A`, `HeathBrownWeakBoundAt A l₀`, `1 ≤ ν`, `a ≠ 0`, and `Nat.Coprime a.natAbs ν`, eventually
`CommGroup.davenportConstant (ZMod (fullModulus A z ν a))ˣ < Real.exp z`. -/
theorem eventually_davenportConstant_fullModulus_lt_exp {A : ℝ} {l₀ ν : ℕ} {a : ℤ}
    (hA : 2 ≤ A) (hHB : HeathBrownWeakBoundAt A l₀) (hν : 1 ≤ ν)
    (ha : a ≠ 0) (haν : Nat.Coprime a.natAbs ν) :
    ∀ᶠ z : ℕ in Filter.atTop,
      (CommGroup.davenportConstant (ZMod (fullModulus A z ν a))ˣ : ℝ) < Real.exp (z : ℝ) := by
  have hev_log_sq : ∀ᶠ z : ℕ in Filter.atTop,
      2 * A * (Real.log (z : ℝ)) ^ 2 ≤ (1 / 60 : ℝ) * (z : ℝ) := by
    have hsm : Filter.Tendsto (fun z : ℕ ↦ 2 * A * ((Real.log (z : ℝ)) ^ 2 / (z : ℝ)))
        Filter.atTop (nhds 0) := by
      have h : Filter.Tendsto (fun x : ℝ ↦ x ^ (1 : ℝ) / (Real.log x) ^ (2 : ℝ))
          Filter.atTop Filter.atTop := by
        refine ((tendsto_exp_mul_div_rpow_atTop 2 1 one_pos).comp Real.tendsto_log_atTop).congr' ?_
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
        simp only [Function.comp_apply, Real.rpow_def_of_pos hx, mul_one, one_mul]
      have hm := (h.inv_tendsto_atTop.comp tendsto_natCast_atTop_atTop).const_mul (2 * A)
      rw [mul_zero] at hm
      refine hm.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with z _
      simp only [Function.comp_apply, Pi.inv_apply, inv_div, Real.rpow_one, Real.rpow_two]
    filter_upwards [hsm.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 60)),
      Filter.eventually_ge_atTop 1] with z hz hz1
    have hz_pos : (0 : ℝ) < (z : ℝ) := by positivity
    rw [← mul_div_assoc, div_le_iff₀ hz_pos] at hz
    exact hz
  have hpoly_small : ∀ᶠ z : ℕ in Filter.atTop,
      21 * (a.natAbs : ℝ) ^ 3 * (ν : ℝ) ^ 4 * (z : ℝ) ^ (3 * A) *
        (Real.log (z : ℝ)) ^ (6 * A) * Real.exp (-(1 / 60 : ℝ) * (z : ℝ)) ≤ 1 := by
    have hm := (tendsto_rpow_log_mul_exp_neg_mul_nat (3 * A) (6 * A) (1 / 60)
      (by norm_num)).const_mul (21 * (a.natAbs : ℝ) ^ 3 * (ν : ℝ) ^ 4)
    rw [mul_zero] at hm
    exact (hm.congr' (by filter_upwards with z; ring)).eventually (Iic_mem_nhds one_pos)
  have hlogM_small : ∀ᶠ z : ℕ in Filter.atTop,
      (3 * (z : ℝ) ^ ((3 / 2 : ℝ) * Real.log (z : ℝ)) +
        Real.log (21 * (a.natAbs : ℝ) ^ 3 * (ν : ℝ) ^ 4 * (z : ℝ) ^ (5 * A) *
          (Real.log (z : ℝ)) ^ (6 * A) + 1) + 1) * Real.exp (-(1 / 6 : ℝ) * (z : ℝ)) < 1 := by
    have h1 : Filter.Tendsto (fun z : ℕ ↦ 3 * (z : ℝ) ^ ((3 / 2 : ℝ) * Real.log (z : ℝ)) *
        Real.exp (-(1 / 6 : ℝ) * (z : ℝ))) Filter.atTop (nhds 0) := by
      have hev : ∀ᶠ z : ℕ in Filter.atTop,
          ‖3 * (z : ℝ) ^ ((3 / 2 : ℝ) * Real.log (z : ℝ)) *
            Real.exp (-(1 / 6 : ℝ) * (z : ℝ))‖ ≤
            3 * Real.exp ((3 / 2 : ℝ) * (Real.log (z : ℝ)) ^ 2 - (1 / 6 : ℝ) * (z : ℝ)) := by
        filter_upwards [Filter.eventually_ge_atTop 3] with z hz3
        have hz_pos : (0 : ℝ) < (z : ℝ) := by positivity
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.rpow_def_of_pos hz_pos,
          mul_assoc, ← Real.exp_add]
        refine le_of_eq (congrArg (3 * ·) (congrArg Real.exp (by ring)))
      have hsm : Filter.Tendsto (fun z : ℕ ↦ (Real.log (z : ℝ)) ^ 2 / (z : ℝ))
          Filter.atTop (nhds 0) := by
        have h : Filter.Tendsto (fun x : ℝ ↦ x ^ (1 : ℝ) / (Real.log x) ^ (2 : ℝ))
            Filter.atTop Filter.atTop := by
          refine ((tendsto_exp_mul_div_rpow_atTop 2 1 one_pos).comp
            Real.tendsto_log_atTop).congr' ?_
          filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
          simp only [Function.comp_apply, Real.rpow_def_of_pos hx, mul_one, one_mul]
        refine (h.inv_tendsto_atTop.comp tendsto_natCast_atTop_atTop).congr' ?_
        filter_upwards [Filter.eventually_ge_atTop 1] with z _
        simp only [Function.comp_apply, Pi.inv_apply, inv_div, Real.rpow_one, Real.rpow_two]
      have h_lin : Filter.Tendsto (fun z : ℕ ↦
          3 * Real.exp ((3 / 2 : ℝ) * (Real.log (z : ℝ)) ^ 2 - (1 / 6 : ℝ) * (z : ℝ)))
          Filter.atTop (nhds 0) := by
        have h_exp : Filter.Tendsto (fun z : ℕ ↦
            (3 / 2 : ℝ) * (Real.log (z : ℝ)) ^ 2 - (1 / 6 : ℝ) * (z : ℝ))
            Filter.atTop Filter.atBot := by
          rw [Filter.tendsto_atBot]
          intro b
          filter_upwards [hsm.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 18)),
            tendsto_natCast_atTop_atTop.eventually (Filter.eventually_ge_atTop (max 1 (-12 * b)))]
            with z hz_r hz_b
          have hz_pos : (0 : ℝ) < (z : ℝ) := by
            have : (1 : ℝ) ≤ (z : ℝ) := (le_max_left _ _).trans hz_b
            positivity
          have h1' : (3 / 2 : ℝ) * (Real.log (z : ℝ)) ^ 2 ≤ (1 / 12 : ℝ) * (z : ℝ) := by
            have := (div_le_iff₀ hz_pos).mp hz_r; linarith
          linarith [(le_max_right _ _).trans hz_b]
        have h0 := (Real.tendsto_exp_atBot.comp h_exp).const_mul 3
        rwa [mul_zero] at h0
      exact squeeze_zero_norm' hev h_lin
    have h2 : Filter.Tendsto (fun z : ℕ ↦
        (Real.log (21 * (a.natAbs : ℝ) ^ 3 * (ν : ℝ) ^ 4 * (z : ℝ) ^ (5 * A) *
          (Real.log (z : ℝ)) ^ (6 * A) + 1) + 1) * Real.exp (-(1 / 6 : ℝ) * (z : ℝ)))
        Filter.atTop (nhds 0) := by
      set K₀ : ℝ := 21 * (a.natAbs : ℝ) ^ 3 * (ν : ℝ) ^ 4 + 1
      have hK₀ : (1 : ℝ) ≤ K₀ := by
        have : (0 : ℝ) ≤ 21 * (a.natAbs : ℝ) ^ 3 * (ν : ℝ) ^ 4 := by positivity
        dsimp [K₀]; linarith
      have hev : ∀ᶠ z : ℕ in Filter.atTop,
          ‖(Real.log (21 * (a.natAbs : ℝ) ^ 3 * (ν : ℝ) ^ 4 * (z : ℝ) ^ (5 * A) *
              (Real.log (z : ℝ)) ^ (6 * A) + 1) + 1) *
            Real.exp (-(1 / 6 : ℝ) * (z : ℝ))‖ ≤
            ((Real.log K₀ + 1) + (11 * A + 1) * (z : ℝ)) * Real.exp (-(1 / 6 : ℝ) * (z : ℝ)) := by
        filter_upwards [Filter.eventually_ge_atTop 3] with z hz3
        have hz_pos : (0 : ℝ) < (z : ℝ) := by positivity
        have hz1 : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (by omega : 1 ≤ z)
        have hlog1 : 1 < Real.log (z : ℝ) := one_lt_log_of_three_le hz3
        have hlog_le_z : Real.log (z : ℝ) ≤ (z : ℝ) :=
          (Real.log_le_sub_one_of_pos hz_pos).trans (by linarith)
        have h1_le_pow : 1 ≤ (z : ℝ) ^ (5 * A) * (Real.log (z : ℝ)) ^ (6 * A) := by
          have h1a : 1 ≤ (z : ℝ) ^ (5 * A) := Real.one_le_rpow hz1 (by linarith)
          have h1b : 1 ≤ (Real.log (z : ℝ)) ^ (6 * A) := Real.one_le_rpow hlog1.le (by linarith)
          nlinarith
        have harg_ge1 : 1 ≤ 21 * (a.natAbs : ℝ) ^ 3 * (ν : ℝ) ^ 4 * (z : ℝ) ^ (5 * A) *
            (Real.log (z : ℝ)) ^ (6 * A) + 1 := by
          have : 0 ≤ 21 * (a.natAbs : ℝ) ^ 3 * (ν : ℝ) ^ 4 * (z : ℝ) ^ (5 * A) *
              (Real.log (z : ℝ)) ^ (6 * A) := by positivity
          linarith
        have harg_le : 21 * (a.natAbs : ℝ) ^ 3 * (ν : ℝ) ^ 4 * (z : ℝ) ^ (5 * A) *
            (Real.log (z : ℝ)) ^ (6 * A) + 1 ≤
            K₀ * (z : ℝ) ^ (11 * A) := by
          have hll_le : (Real.log (z : ℝ)) ^ (6 * A) ≤ (z : ℝ) ^ (6 * A) :=
            Real.rpow_le_rpow (zero_lt_one.trans hlog1).le hlog_le_z (by linarith)
          have hpow_le : (z : ℝ) ^ (5 * A) * (Real.log (z : ℝ)) ^ (6 * A) ≤ (z : ℝ) ^ (11 * A) := by
            have h11 : (z : ℝ) ^ (5 * A) * (z : ℝ) ^ (6 * A) = (z : ℝ) ^ (11 * A) := by
              rw [← Real.rpow_add hz_pos]
              congr 1; ring
            calc (z : ℝ) ^ (5 * A) * (Real.log (z : ℝ)) ^ (6 * A)
                ≤ (z : ℝ) ^ (5 * A) * (z : ℝ) ^ (6 * A) := by gcongr
              _ = (z : ℝ) ^ (11 * A) := h11
          have h1_le_11 : 1 ≤ (z : ℝ) ^ (11 * A) := Real.one_le_rpow hz1 (by linarith)
          dsimp [K₀]
          nlinarith [show (0 : ℝ) ≤ 21 * (a.natAbs : ℝ) ^ 3 * (ν : ℝ) ^ 4 by positivity]
        have hlog_bound : Real.log (21 * (a.natAbs : ℝ) ^ 3 * (ν : ℝ) ^ 4 * (z : ℝ) ^ (5 * A) *
            (Real.log (z : ℝ)) ^ (6 * A) + 1) ≤ Real.log K₀ + 11 * A * (z : ℝ) := by
          calc Real.log (21 * (a.natAbs : ℝ) ^ 3 * (ν : ℝ) ^ 4 * (z : ℝ) ^ (5 * A) *
                  (Real.log (z : ℝ)) ^ (6 * A) + 1)
              ≤ Real.log (K₀ * (z : ℝ) ^ (11 * A)) := Real.log_le_log (by positivity) harg_le
            _ = Real.log K₀ + 11 * A * Real.log (z : ℝ) := by
                rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hz_pos]
            _ ≤ Real.log K₀ + 11 * A * (z : ℝ) := by gcongr
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
          (add_nonneg (Real.log_nonneg harg_ge1) zero_le_one) (Real.exp_pos _).le)]
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        have hAz : 0 ≤ (z : ℝ) := by positivity
        linarith only [hlog_bound, hAz]
      have h_lin : Filter.Tendsto (fun z : ℕ ↦
          ((Real.log K₀ + 1) + (11 * A + 1) * (z : ℝ)) * Real.exp (-(1 / 6 : ℝ) * (z : ℝ)))
          Filter.atTop (nhds 0) := by
        have ha1 := (tendsto_rpow_mul_exp_neg_mul_nat 0 (1 / 6) (by norm_num)).const_mul
          (Real.log K₀ + 1)
        have ha2 := (tendsto_rpow_mul_exp_neg_mul_nat 1 (1 / 6) (by norm_num)).const_mul
          (11 * A + 1)
        rw [mul_zero] at ha1 ha2
        have hadd := ha1.add ha2; rw [add_zero] at hadd
        refine hadd.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop 1] with z _
        simp only [Real.rpow_zero, Real.rpow_one]; ring
      exact squeeze_zero_norm' hev h_lin
    have hsum := h1.add h2; rw [add_zero] at hsum
    refine (hsum.congr' ?_).eventually (Iio_mem_nhds one_pos)
    filter_upwards with z; ring
  filter_upwards [eventually_carmichael_modulusL_mul_le (A := A) (by linarith),
    eventually_log_modulusL_le (A := A) (by linarith),
    eventually_constructedPrimeP_spec hA hHB hν ha haν (by norm_num : (0 : ℝ) < 1),
    hev_log_sq, hpoly_small, hlogM_small,
    Filter.eventually_ge_atTop 12] with z hcL hlogL hP h2sq hpoly hlogM hz12
  obtain ⟨_, _, _, hk3_1, _, hk3_le, _⟩ := hP
  have hz_pos : (0 : ℝ) < (z : ℝ) := by positivity
  have hlog1 : 1 < Real.log (z : ℝ) := one_lt_log_of_three_le (by omega)
  have hlog_pos : 0 < Real.log (z : ℝ) := zero_lt_one.trans hlog1
  set M' := fullModulus A z ν a
  have hM'_pos : 0 < M' := fullModulus_pos hν hk3_1
  have : NeZero M' := ⟨hM'_pos.ne'⟩
  have hM'_eq : M' = (modulusL₁ A z * modulusL₂ A z) *
      (constructedK₁ A z ν a * constructedK₂ A z ν a * ν * constructedK₃ A z ν a) := by
    dsimp [M']; rw [fullModulus_def, baseModulus_def]; ring
  have hA0 : 0 ≤ A := by linarith
  have hk1_le : (constructedK₁ A z ν a : ℝ) ≤
      3 * (a.natAbs : ℝ) * (ν : ℝ) * (z : ℝ) ^ A * (Real.log (z : ℝ)) ^ (2 * A) :=
    constructedK₁_le (by omega) hA0 hν ha
  have hk2_le : (constructedK₂ A z ν a : ℝ) ≤
      7 * ((a.natAbs : ℝ) ^ 2) * ((ν : ℝ) ^ 2) * (z : ℝ) ^ (2 * A) *
        (Real.log (z : ℝ)) ^ (4 * A) := by
    simpa [show (2 : ℝ) * (2 * A) = 4 * A by ring] using
      constructedK₂_le (by omega) hA0 hν ha
  have hk12ν_le : ((constructedK₁ A z ν a * constructedK₂ A z ν a * ν : ℕ) : ℝ) ≤
      21 * (a.natAbs : ℝ) ^ 3 * (ν : ℝ) ^ 4 * (z : ℝ) ^ (3 * A) *
        (Real.log (z : ℝ)) ^ (6 * A) := by
    push_cast
    have h1 : (constructedK₁ A z ν a : ℝ) * (constructedK₂ A z ν a : ℝ) * (ν : ℝ) ≤
        (3 * (a.natAbs : ℝ) * (ν : ℝ) * (z : ℝ) ^ A * (Real.log (z : ℝ)) ^ (2 * A)) *
        (7 * ((a.natAbs : ℝ) ^ 2) * ((ν : ℝ) ^ 2) * (z : ℝ) ^ (2 * A) *
          (Real.log (z : ℝ)) ^ (4 * A)) * (ν : ℝ) := by gcongr
    refine h1.trans_eq ?_
    rw [show (3 : ℝ) * A = A + 2 * A by ring, Real.rpow_add hz_pos,
      show (6 : ℝ) * A = 2 * A + 4 * A by ring, Real.rpow_add hlog_pos]; ring
  have hk3_exp : (constructedK₃ A z ν a : ℝ) ≤ Real.exp ((1 / 60 : ℝ) * (z : ℝ)) := by
    refine hk3_le.trans ?_
    rw [Real.rpow_def_of_pos hz_pos]
    exact Real.exp_le_exp.mpr (by linarith only [h2sq, show Real.log (z : ℝ) * (2 * A *
      Real.log (z : ℝ)) = 2 * A * (Real.log (z : ℝ)) ^ 2 by ring])
  have hcarm_le : (ArithmeticFunction.carmichael M' : ℝ) ≤
      Real.exp ((5 / 6 : ℝ) * (z : ℝ)) := by
    have hL12_pos : 0 < modulusL₁ A z * modulusL₂ A z :=
      Nat.mul_pos (modulusL₁_pos A z) (modulusL₂_pos A z)
    have hk1 := one_le_constructedK₁ A z ν a
    have hk2 := one_le_constructedK₂ A z ν a
    have hK_pos :
        0 < constructedK₁ A z ν a * constructedK₂ A z ν a * ν * constructedK₃ A z ν a := by
      positivity
    have hcm : ArithmeticFunction.carmichael M' ≤
        ArithmeticFunction.carmichael (modulusL₁ A z * modulusL₂ A z) *
          (constructedK₁ A z ν a * constructedK₂ A z ν a * ν * constructedK₃ A z ν a) := by
      rw [hM'_eq]; exact carmichael_mul_le _ _ hL12_pos hK_pos
    have hcm_R : (ArithmeticFunction.carmichael M' : ℝ) ≤
        (ArithmeticFunction.carmichael (modulusL₁ A z * modulusL₂ A z) : ℝ) *
          ((constructedK₁ A z ν a * constructedK₂ A z ν a * ν : ℕ) : ℝ) *
          (constructedK₃ A z ν a : ℝ) := by
      have := (Nat.cast_le (α := ℝ)).mpr hcm
      push_cast at this ⊢; linarith
    calc (ArithmeticFunction.carmichael M' : ℝ)
        ≤ Real.exp ((4 / 5 : ℝ) * (z : ℝ)) *
            (21 * (a.natAbs : ℝ) ^ 3 * (ν : ℝ) ^ 4 * (z : ℝ) ^ (3 * A) *
              (Real.log (z : ℝ)) ^ (6 * A)) *
            Real.exp ((1 / 60 : ℝ) * (z : ℝ)) := by
          refine hcm_R.trans (mul_le_mul (mul_le_mul hcL hk12ν_le (by positivity) (by positivity))
            hk3_exp (by positivity) (by positivity))
      _ = (21 * (a.natAbs : ℝ) ^ 3 * (ν : ℝ) ^ 4 * (z : ℝ) ^ (3 * A) *
              (Real.log (z : ℝ)) ^ (6 * A) * Real.exp (-(1 / 60 : ℝ) * (z : ℝ))) *
            Real.exp ((5 / 6 : ℝ) * (z : ℝ)) := by
          have hexp_eq : Real.exp ((4 / 5 : ℝ) * (z : ℝ)) * Real.exp ((1 / 60 : ℝ) * (z : ℝ)) =
              Real.exp (-(1 / 60 : ℝ) * (z : ℝ)) * Real.exp ((5 / 6 : ℝ) * (z : ℝ)) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          calc Real.exp ((4 / 5 : ℝ) * (z : ℝ)) *
                  (21 * (a.natAbs : ℝ) ^ 3 * (ν : ℝ) ^ 4 * (z : ℝ) ^ (3 * A) *
                    (Real.log (z : ℝ)) ^ (6 * A)) *
                  Real.exp ((1 / 60 : ℝ) * (z : ℝ))
              = (21 * (a.natAbs : ℝ) ^ 3 * (ν : ℝ) ^ 4 * (z : ℝ) ^ (3 * A) *
                    (Real.log (z : ℝ)) ^ (6 * A)) *
                  (Real.exp ((4 / 5 : ℝ) * (z : ℝ)) * Real.exp ((1 / 60 : ℝ) * (z : ℝ))) := by ring
            _ = (21 * (a.natAbs : ℝ) ^ 3 * (ν : ℝ) ^ 4 * (z : ℝ) ^ (3 * A) *
                    (Real.log (z : ℝ)) ^ (6 * A)) *
                  (Real.exp (-(1 / 60 : ℝ) * (z : ℝ)) * Real.exp ((5 / 6 : ℝ) * (z : ℝ))) := by
                  rw [hexp_eq]
            _ = _ := by ring
      _ ≤ 1 * Real.exp ((5 / 6 : ℝ) * (z : ℝ)) :=
          mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le
      _ = Real.exp ((5 / 6 : ℝ) * (z : ℝ)) := one_mul _
  have hlogM_le : 1 + Real.log ((M'.totient : ℝ) / (ArithmeticFunction.carmichael M' : ℝ)) <
      Real.exp ((1 / 6 : ℝ) * (z : ℝ)) := by
    have hca_pos : 0 < ArithmeticFunction.carmichael M' := by
      rw [ArithmeticFunction.carmichael_eq_exponent hM'_pos.ne']
      exact Nat.pos_of_ne_zero (Monoid.exponent_ne_zero_of_finite (G := (ZMod M')ˣ))
    have htot_le : (M'.totient : ℝ) / (ArithmeticFunction.carmichael M' : ℝ) ≤ (M' : ℝ) := by
      rw [div_le_iff₀ (by exact_mod_cast hca_pos)]
      have h1 : (M'.totient : ℝ) ≤ (M' : ℝ) := by exact_mod_cast Nat.totient_le M'
      have h2 : (1 : ℝ) ≤ (ArithmeticFunction.carmichael M' : ℝ) := by exact_mod_cast hca_pos
      exact h1.trans (le_mul_of_one_le_right (by positivity) h2)
    have hM'_le_log : Real.log (M' : ℝ) ≤ 3 * (z : ℝ) ^ ((3 / 2 : ℝ) * Real.log (z : ℝ)) +
        Real.log (21 * (a.natAbs : ℝ) ^ 3 * (ν : ℝ) ^ 4 * (z : ℝ) ^ (5 * A) *
          (Real.log (z : ℝ)) ^ (6 * A) + 1) := by
      have hL1_pos : (0 : ℝ) < (modulusL₁ A z : ℝ) := by exact_mod_cast modulusL₁_pos A z
      have hL2_pos : (0 : ℝ) < (modulusL₂ A z : ℝ) := by exact_mod_cast modulusL₂_pos A z
      have hk1 := one_le_constructedK₁ A z ν a
      have hk2 := one_le_constructedK₂ A z ν a
      have hK_pos : (0 : ℝ) < ((constructedK₁ A z ν a * constructedK₂ A z ν a * ν : ℕ) : ℝ) := by
        push_cast; positivity
      have hM'_cast : (M' : ℝ) = (modulusL₁ A z : ℝ) * (modulusL₂ A z : ℝ) *
          ((constructedK₁ A z ν a * constructedK₂ A z ν a * ν : ℕ) : ℝ) *
          (constructedK₃ A z ν a : ℝ) := by
        rw [hM'_eq]; push_cast; ring
      rw [hM'_cast, Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_mul hL1_pos.ne' hL2_pos.ne']
      have hk3_log : Real.log (constructedK₃ A z ν a : ℝ) ≤
          Real.log ((z : ℝ) ^ (2 * A * Real.log (z : ℝ))) :=
        Real.log_le_log (by exact_mod_cast hk3_1) hk3_le
      have hk3_z_pow : Real.log ((z : ℝ) ^ (2 * A * Real.log (z : ℝ))) ≤
          (z : ℝ) ^ ((3 / 2 : ℝ) * Real.log (z : ℝ)) := by
        rw [Real.log_rpow hz_pos]
        have h1 : Real.log (z : ℝ) * (2 * A * Real.log (z : ℝ)) ≤ (1 / 60 : ℝ) * (z : ℝ) := by
          linarith only [h2sq, show Real.log (z : ℝ) * (2 * A * Real.log (z : ℝ)) =
            2 * A * (Real.log (z : ℝ)) ^ 2 by ring]
        have hz_le : (z : ℝ) ≤ (z : ℝ) ^ ((3 / 2 : ℝ) * Real.log (z : ℝ)) :=
          (Real.rpow_one (z : ℝ)).symm.le.trans (Real.rpow_le_rpow_of_exponent_le
            (by exact_mod_cast (by omega : 1 ≤ z)) (by linarith))
        linarith
      have hK_log : Real.log ((constructedK₁ A z ν a * constructedK₂ A z ν a * ν : ℕ) : ℝ) ≤
          Real.log (21 * (a.natAbs : ℝ) ^ 3 * (ν : ℝ) ^ 4 * (z : ℝ) ^ (5 * A) *
            (Real.log (z : ℝ)) ^ (6 * A) + 1) := by
        refine Real.log_le_log hK_pos (hk12ν_le.trans ?_)
        have h35 : (z : ℝ) ^ (3 * A) ≤ (z : ℝ) ^ (5 * A) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ z)) (by linarith)
        have hnn : 0 ≤ 21 * (a.natAbs : ℝ) ^ 3 * (ν : ℝ) ^ 4 := by positivity
        have hrnn : 0 ≤ (Real.log (z : ℝ)) ^ (6 * A) := by positivity
        nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h35 hnn) hrnn]
      linarith [hlogL.1, hlogL.2]
    have hlog_mono : Real.log ((M'.totient : ℝ) / (ArithmeticFunction.carmichael M' : ℝ)) ≤
        Real.log (M' : ℝ) :=
      Real.log_le_log (div_pos (by exact_mod_cast Nat.totient_pos.mpr hM'_pos)
        (by exact_mod_cast hca_pos)) htot_le
    calc 1 + Real.log ((M'.totient : ℝ) / (ArithmeticFunction.carmichael M' : ℝ))
        ≤ 3 * (z : ℝ) ^ ((3 / 2 : ℝ) * Real.log (z : ℝ)) +
            Real.log (21 * (a.natAbs : ℝ) ^ 3 * (ν : ℝ) ^ 4 * (z : ℝ) ^ (5 * A) *
              (Real.log (z : ℝ)) ^ (6 * A) + 1) + 1 := by linarith
      _ < Real.exp ((1 / 6 : ℝ) * (z : ℝ)) := by
          have hexp_pos : 0 < Real.exp ((1 / 6 : ℝ) * (z : ℝ)) := Real.exp_pos _
          have h1 := mul_lt_mul_of_pos_right hlogM hexp_pos
          rw [one_mul, mul_assoc, ← Real.exp_add,
            show -(1 / 6 : ℝ) * (z : ℝ) + (1 / 6 : ℝ) * (z : ℝ) = 0 by ring,
            Real.exp_zero, mul_one] at h1
          exact h1
  have hs_le := ZMod.units_davenportConstant_le M'
  have hca_posR : (0 : ℝ) < (ArithmeticFunction.carmichael M' : ℝ) := by
    rw [ArithmeticFunction.carmichael_eq_exponent hM'_pos.ne']
    exact_mod_cast Nat.pos_of_ne_zero (Monoid.exponent_ne_zero_of_finite (G := (ZMod M')ˣ))
  calc (CommGroup.davenportConstant (ZMod M')ˣ : ℝ)
      ≤ (ArithmeticFunction.carmichael M' : ℝ) *
          (1 + Real.log ((M'.totient : ℝ) / (ArithmeticFunction.carmichael M' : ℝ))) := hs_le
    _ < (ArithmeticFunction.carmichael M' : ℝ) * Real.exp ((1 / 6 : ℝ) * (z : ℝ)) :=
        mul_lt_mul_of_pos_left hlogM_le hca_posR
    _ ≤ Real.exp ((5 / 6 : ℝ) * (z : ℝ)) * Real.exp ((1 / 6 : ℝ) * (z : ℝ)) :=
        mul_le_mul_of_nonneg_right hcarm_le (Real.exp_pos _).le
    _ = Real.exp (z : ℝ) := by rw [← Real.exp_add]; congr 1; ring

/-! ### 3. Section 8 Lemma 9: Cardinality Lower Bound on $F_i(z, X_i)$ -/

private lemma eventually_rpow_half_lt_rpow_div_six (K C : ℝ) :
    ∀ᶠ z : ℕ in Filter.atTop,
      K * (z : ℝ) ^ (Real.log (z : ℝ) * C + K) <
        ((z : ℝ) / 6) ^ ((z : ℝ) * Real.log (z : ℝ)) / 2 := by
  have hbig : ∀ᶠ z : ℕ in Filter.atTop,
      Real.log (z : ℝ) * |C| + |K| + 3 ≤ (z : ℝ) * Real.log (z : ℝ) / 2 := by
    filter_upwards [Filter.eventually_ge_atTop (Nat.ceil (4 * |C| + 4 * |K| + 20))] with z hz
    have h1 : 4 * |C| + 4 * |K| + 20 ≤ (z : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hz)
    have hz3 : 3 ≤ z := by
      have : (20 : ℝ) ≤ (z : ℝ) := by linarith [abs_nonneg C, abs_nonneg K]
      exact_mod_cast (by linarith : (3 : ℝ) ≤ (z : ℝ))
    have hlog1 : 1 < Real.log (z : ℝ) := one_lt_log_of_three_le hz3
    nlinarith [abs_nonneg C, abs_nonneg K]
  filter_upwards [Filter.eventually_ge_atTop 12,
    tendsto_natCast_atTop_atTop.eventually (Filter.eventually_ge_atTop (max (2 * |K| + 2)
      (12 * 6 ^ 2))), hbig] with z hz12 hz_max hz_exp
  have hz_pos : (0 : ℝ) < (z : ℝ) := by positivity
  have hz1 : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (by omega : 1 ≤ z)
  have hlog1 : 1 < Real.log (z : ℝ) := one_lt_log_of_three_le (by omega)
  have ha_z : 2 * |K| + 2 ≤ (z : ℝ) := (le_max_left _ _).trans hz_max
  have hz_div6_sq : (z : ℝ) ≤ ((z : ℝ) / 6) ^ 2 := by
    have h36 : (12 * 6 ^ 2 : ℝ) ≤ (z : ℝ) := (le_max_right _ _).trans hz_max
    have h36' : (36 : ℝ) ≤ (z : ℝ) := by linarith
    nlinarith
  have hpow_ge : (z : ℝ) ^ ((z : ℝ) * Real.log (z : ℝ) / 2) ≤
      ((z : ℝ) / 6) ^ ((z : ℝ) * Real.log (z : ℝ)) := by
    calc (z : ℝ) ^ ((z : ℝ) * Real.log (z : ℝ) / 2)
        ≤ (((z : ℝ) / 6) ^ (2 : ℝ)) ^ ((z : ℝ) * Real.log (z : ℝ) / 2) := by
          refine Real.rpow_le_rpow hz_pos.le ?_ (by positivity)
          simpa [Real.rpow_two] using hz_div6_sq
      _ = ((z : ℝ) / 6) ^ ((z : ℝ) * Real.log (z : ℝ)) := by
          rw [← Real.rpow_mul (by positivity)]
          congr 1; ring
  have h1_half : 2 * (z : ℝ) ^ (Real.log (z : ℝ) * |C| + |K| + 2) ≤
      (z : ℝ) ^ (Real.log (z : ℝ) * |C| + |K| + 3) := by
    have hadd : (z : ℝ) ^ (Real.log (z : ℝ) * |C| + |K| + 3) =
        (z : ℝ) ^ (Real.log (z : ℝ) * |C| + |K| + 2) * (z : ℝ) := by
      rw [show Real.log (z : ℝ) * |C| + |K| + 3 =
        (Real.log (z : ℝ) * |C| + |K| + 2) + 1 by ring, Real.rpow_add hz_pos, Real.rpow_one]
    rw [hadd]
    have h2z : (2 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (by omega : 2 ≤ z)
    have hpnn : 0 ≤ (z : ℝ) ^ (Real.log (z : ℝ) * |C| + |K| + 2) := by positivity
    exact (mul_le_mul_of_nonneg_right h2z hpnn).trans_eq (mul_comm _ _)
  have h_mono := Real.rpow_le_rpow_of_exponent_le hz1 hz_exp
  have hpow_le : (z : ℝ) ^ (Real.log (z : ℝ) * |C| + |K| + 2) ≤
      ((z : ℝ) / 6) ^ ((z : ℝ) * Real.log (z : ℝ)) / 2 := by linarith
  have h1 : K * (z : ℝ) ^ (Real.log (z : ℝ) * C + K) ≤
      |K| * (z : ℝ) ^ (Real.log (z : ℝ) * |C| + |K|) := by
    refine mul_le_mul (le_abs_self K)
      (Real.rpow_le_rpow_of_exponent_le hz1 ?_)
      (by positivity) (abs_nonneg K)
    have hlog0 : 0 ≤ Real.log (z : ℝ) := hlog1.le.trans' zero_le_one
    have hc := mul_le_mul_of_nonneg_left (le_abs_self C) hlog0
    linarith [le_abs_self K]
  have h2 : |K| * (z : ℝ) ^ (Real.log (z : ℝ) * |C| + |K|) <
      (z : ℝ) ^ (Real.log (z : ℝ) * |C| + |K| + 2) := by
    have hadd2 : (z : ℝ) ^ (Real.log (z : ℝ) * |C| + |K| + 2) =
        (z : ℝ) ^ (Real.log (z : ℝ) * |C| + |K|) * (z : ℝ) ^ (2 : ℝ) := by
      rw [show Real.log (z : ℝ) * |C| + |K| + 2 =
        (Real.log (z : ℝ) * |C| + |K|) + 2 by ring, Real.rpow_add hz_pos]
    rw [hadd2]
    have hp_pos : 0 < (z : ℝ) ^ (Real.log (z : ℝ) * |C| + |K|) := by positivity
    have hsq : |K| < (z : ℝ) ^ (2 : ℝ) := by
      have : |K| < (z : ℝ) := by linarith [abs_nonneg K]
      have hzz : (z : ℝ) ≤ (z : ℝ) ^ (2 : ℝ) := by
        rw [Real.rpow_two]
        have hz1' : 1 ≤ (z : ℝ) := hz1
        nlinarith only [hz1']
      exact this.trans_le hzz
    exact (mul_lt_mul_of_pos_right hsq hp_pos).trans_eq (mul_comm _ _)
  exact (h1.trans_lt h2).trans_le hpow_le

/-- Eventual coprimality of every prime in `constructedPrimeSetPᵢ A z ν a` with
`fullModulus A z ν a`. -/
theorem eventually_coprime_constructedPrimeSet_fullModulus (i : ℕ) {A : ℝ} {l₀ ν : ℕ}
    {a : ℤ} (hA : 2 ≤ A) (hHB : HeathBrownWeakBoundAt A l₀) (hν : 1 ≤ ν)
    (ha : a ≠ 0) (haν : Nat.Coprime a.natAbs ν) :
    ∀ᶠ z : ℕ in Filter.atTop,
      ∀ p ∈ (if i = 1 then constructedPrimeSetP₁ A z ν a else constructedPrimeSetP₂ A z ν a),
        Nat.Coprime p (fullModulus A z ν a) := by
  have hev_elem : ∀ᶠ z : ℕ in Filter.atTop,
      ∀ p ∈ (if i = 1 then constructedPrimeSetP₁ A z ν a else constructedPrimeSetP₂ A z ν a),
        ((z : ℝ) / 6) ^ ((z : ℝ) * Real.log (z : ℝ)) / 2 ≤ (p : ℝ) := by
    by_cases hi : i = 1
    · filter_upwards [eventually_constructedPrimeSetP₁_element_bounds (A := A) (ν := ν) (a := a)
        (by linarith) hν ha (by norm_num : (0 : ℝ) < 1)] with z hz p hp
      rw [ite_eq_left hi] at hp; exact (hz p hp).1
    · filter_upwards [eventually_constructedPrimeSetP₂_element_bounds (A := A) (ν := ν) (a := a)
        (by linarith) hν ha (by norm_num : (0 : ℝ) < 1)] with z hz p hp
      rw [ite_eq_right hi] at hp; exact (hz p hp).1
  set Kbig : ℝ := max (21 * (a.natAbs : ℝ) ^ 3 * (ν : ℝ) ^ 4 + 2) (6 * A + 3)
  filter_upwards [hev_elem,
    eventually_constructedPrimeP_spec hA hHB hν ha haν (by norm_num : (0 : ℝ) < 1),
    eventually_rpow_half_lt_rpow_div_six Kbig (2 * A + 2),
    Filter.eventually_ge_atTop 12] with z hp_lb hP hK_lt hz12
  obtain ⟨_, _, _, hk3_1, _, hk3_le, _⟩ := hP
  have hz_pos : (0 : ℝ) < (z : ℝ) := by positivity
  have hz1 : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (by omega : 1 ≤ z)
  have hlog1 : 1 < Real.log (z : ℝ) := one_lt_log_of_three_le (by omega)
  have hlog_le_z : Real.log (z : ℝ) ≤ (z : ℝ) :=
    (Real.log_le_sub_one_of_pos hz_pos).trans (by linarith)
  have hA0 : 0 ≤ A := by linarith
  have hk1_le : (constructedK₁ A z ν a : ℝ) ≤
      3 * (a.natAbs : ℝ) * (ν : ℝ) * (z : ℝ) ^ A * (Real.log (z : ℝ)) ^ (2 * A) :=
    constructedK₁_le (by omega) hA0 hν ha
  have hk2_le : (constructedK₂ A z ν a : ℝ) ≤
      7 * ((a.natAbs : ℝ) ^ 2) * ((ν : ℝ) ^ 2) * (z : ℝ) ^ (2 * A) *
        (Real.log (z : ℝ)) ^ (4 * A) := by
    simpa [show (2 : ℝ) * (2 * A) = 4 * A by ring] using
      constructedK₂_le (by omega) hA0 hν ha
  have h_bound_all : ∀ {x : ℝ},
      x ≤ max (21 * (a.natAbs : ℝ) ^ 3 * (ν : ℝ) ^ 4 + 2) 1 *
          (z : ℝ) ^ (Real.log (z : ℝ) * (2 * A + 2) + (6 * A + 3)) →
      x < ((z : ℝ) / 6) ^ ((z : ℝ) * Real.log (z : ℝ)) / 2 := by
    intro x hx
    have hK1 : max (21 * (a.natAbs : ℝ) ^ 3 * (ν : ℝ) ^ 4 + 2) 1 ≤ Kbig := by
      have : (1 : ℝ) ≤ 21 * (a.natAbs : ℝ) ^ 3 * (ν : ℝ) ^ 4 + 2 := by
        have : (0 : ℝ) ≤ 21 * (a.natAbs : ℝ) ^ 3 * (ν : ℝ) ^ 4 := by positivity
        linarith
      dsimp [Kbig]; exact max_le (le_max_left _ _) (this.trans (le_max_left _ _))
    have hK2 : (6 * A + 3 : ℝ) ≤ Kbig := by dsimp [Kbig]; exact le_max_right _ _
    have hKbig0 : 0 ≤ Kbig := by
      have : (0 : ℝ) ≤ 6 * A + 3 := by linarith
      exact this.trans hK2
    have h1 : max (21 * (a.natAbs : ℝ) ^ 3 * (ν : ℝ) ^ 4 + 2) 1 *
        (z : ℝ) ^ (Real.log (z : ℝ) * (2 * A + 2) + (6 * A + 3)) ≤
        Kbig * (z : ℝ) ^ (Real.log (z : ℝ) * (2 * A + 2) + Kbig) :=
      mul_le_mul hK1 (Real.rpow_le_rpow_of_exponent_le hz1 (by linarith))
        (by positivity) hKbig0
    exact hx.trans_lt (h1.trans_lt hK_lt)
  have h1a : (1 : ℝ) ≤ (a.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr ha
  have h1ν : (1 : ℝ) ≤ (ν : ℝ) := by exact_mod_cast hν
  have hk1_lt : (constructedK₁ A z ν a : ℝ) <
      ((z : ℝ) / 6) ^ ((z : ℝ) * Real.log (z : ℝ)) / 2 := by
    refine h_bound_all (hk1_le.trans ?_)
    have hll : (Real.log (z : ℝ)) ^ (2 * A) ≤ (z : ℝ) ^ (2 * A) :=
      Real.rpow_le_rpow (zero_lt_one.trans hlog1).le hlog_le_z (by linarith)
    have hc : 3 * (a.natAbs : ℝ) * (ν : ℝ) ≤
        max (21 * (a.natAbs : ℝ) ^ 3 * (ν : ℝ) ^ 4 + 2) 1 := by
      have ha3 : (a.natAbs : ℝ) ≤ (a.natAbs : ℝ) ^ 3 :=
        le_self_pow₀ h1a (by norm_num : 3 ≠ 0)
      have hν4 : (ν : ℝ) ≤ (ν : ℝ) ^ 4 :=
        le_self_pow₀ h1ν (by norm_num : 4 ≠ 0)
      have hm : (a.natAbs : ℝ) * (ν : ℝ) ≤ (a.natAbs : ℝ) ^ 3 * (ν : ℝ) ^ 4 :=
        mul_le_mul ha3 hν4 (by positivity) (by positivity)
      have h3 : 3 * (a.natAbs : ℝ) * (ν : ℝ) ≤
          21 * (a.natAbs : ℝ) ^ 3 * (ν : ℝ) ^ 4 + 2 := by
        rw [mul_assoc (3 : ℝ), mul_assoc (21 : ℝ)]
        linarith [hm, show 0 ≤ (a.natAbs : ℝ) ^ 3 * (ν : ℝ) ^ 4 by positivity]
      exact h3.trans (le_max_left _ _)
    have hexp_3A : 3 * A ≤ Real.log (z : ℝ) * (2 * A + 2) + (6 * A + 3) := by
      have : 0 ≤ Real.log (z : ℝ) * (2 * A + 2) := by positivity
      linarith
    have hp : (z : ℝ) ^ A * (Real.log (z : ℝ)) ^ (2 * A) ≤
        (z : ℝ) ^ (Real.log (z : ℝ) * (2 * A + 2) + (6 * A + 3)) := by
      calc (z : ℝ) ^ A * (Real.log (z : ℝ)) ^ (2 * A)
          ≤ (z : ℝ) ^ A * (z : ℝ) ^ (2 * A) := by gcongr
        _ = (z : ℝ) ^ (3 * A) := by rw [← Real.rpow_add hz_pos, show A + 2 * A = 3 * A by ring]
        _ ≤ (z : ℝ) ^ (Real.log (z : ℝ) * (2 * A + 2) + (6 * A + 3)) :=
            Real.rpow_le_rpow_of_exponent_le hz1 hexp_3A
    rw [mul_assoc (3 * (a.natAbs : ℝ) * (ν : ℝ))]
    exact mul_le_mul hc hp (by positivity) (by positivity)
  have hk2_lt : (constructedK₂ A z ν a : ℝ) <
      ((z : ℝ) / 6) ^ ((z : ℝ) * Real.log (z : ℝ)) / 2 := by
    refine h_bound_all (hk2_le.trans ?_)
    have hll : (Real.log (z : ℝ)) ^ (4 * A) ≤ (z : ℝ) ^ (4 * A) :=
      Real.rpow_le_rpow (zero_lt_one.trans hlog1).le hlog_le_z (by linarith)
    have hc : 7 * ((a.natAbs : ℝ) ^ 2) * ((ν : ℝ) ^ 2) ≤
        max (21 * (a.natAbs : ℝ) ^ 3 * (ν : ℝ) ^ 4 + 2) 1 := by
      have ha23 : (a.natAbs : ℝ) ^ 2 ≤ (a.natAbs : ℝ) ^ 3 :=
        pow_le_pow_right₀ h1a (by omega)
      have hν24 : (ν : ℝ) ^ 2 ≤ (ν : ℝ) ^ 4 :=
        pow_le_pow_right₀ h1ν (by omega)
      have hm : (a.natAbs : ℝ) ^ 2 * (ν : ℝ) ^ 2 ≤ (a.natAbs : ℝ) ^ 3 * (ν : ℝ) ^ 4 :=
        mul_le_mul ha23 hν24 (by positivity) (by positivity)
      have h7 : 7 * ((a.natAbs : ℝ) ^ 2) * ((ν : ℝ) ^ 2) ≤
          21 * (a.natAbs : ℝ) ^ 3 * (ν : ℝ) ^ 4 + 2 := by
        rw [mul_assoc (7 : ℝ), mul_assoc (21 : ℝ)]
        linarith [hm, show 0 ≤ (a.natAbs : ℝ) ^ 3 * (ν : ℝ) ^ 4 by positivity]
      exact h7.trans (le_max_left _ _)
    have hexp_6A : 6 * A ≤ Real.log (z : ℝ) * (2 * A + 2) + (6 * A + 3) := by
      have : 0 ≤ Real.log (z : ℝ) * (2 * A + 2) := by positivity
      linarith
    have hp : (z : ℝ) ^ (2 * A) * (Real.log (z : ℝ)) ^ (4 * A) ≤
        (z : ℝ) ^ (Real.log (z : ℝ) * (2 * A + 2) + (6 * A + 3)) := by
      calc (z : ℝ) ^ (2 * A) * (Real.log (z : ℝ)) ^ (4 * A)
          ≤ (z : ℝ) ^ (2 * A) * (z : ℝ) ^ (4 * A) := by gcongr
        _ = (z : ℝ) ^ (6 * A) := by rw [← Real.rpow_add hz_pos, show 2 * A + 4 * A = 6 * A by ring]
        _ ≤ (z : ℝ) ^ (Real.log (z : ℝ) * (2 * A + 2) + (6 * A + 3)) :=
            Real.rpow_le_rpow_of_exponent_le hz1 hexp_6A
    rw [mul_assoc (7 * ((a.natAbs : ℝ) ^ 2) * ((ν : ℝ) ^ 2))]
    exact mul_le_mul hc hp (by positivity) (by positivity)
  have hν_lt : (ν : ℝ) < ((z : ℝ) / 6) ^ ((z : ℝ) * Real.log (z : ℝ)) / 2 := by
    refine h_bound_all ?_
    have hc : (ν : ℝ) ≤ max (21 * (a.natAbs : ℝ) ^ 3 * (ν : ℝ) ^ 4 + 2) 1 := by
      have hν4 : (ν : ℝ) ≤ (ν : ℝ) ^ 4 := le_self_pow₀ h1ν (by norm_num : 4 ≠ 0)
      have ha3 : (1 : ℝ) ≤ (a.natAbs : ℝ) ^ 3 := one_le_pow₀ h1a
      have hm : (ν : ℝ) ≤ (a.natAbs : ℝ) ^ 3 * (ν : ℝ) ^ 4 :=
        calc (ν : ℝ) = 1 * (ν : ℝ) := (one_mul _).symm
          _ ≤ (a.natAbs : ℝ) ^ 3 * (ν : ℝ) ^ 4 := mul_le_mul ha3 hν4 (by positivity) (by positivity)
      exact (show (ν : ℝ) ≤ 21 * (a.natAbs : ℝ) ^ 3 * (ν : ℝ) ^ 4 + 2 by linarith).trans
        (le_max_left _ _)
    have hexp_0 : 0 ≤ Real.log (z : ℝ) * (2 * A + 2) + (6 * A + 3) := by positivity
    have hp : (1 : ℝ) ≤ (z : ℝ) ^ (Real.log (z : ℝ) * (2 * A + 2) + (6 * A + 3)) :=
      Real.one_le_rpow hz1 hexp_0
    calc (ν : ℝ) = (ν : ℝ) * 1 := (mul_one _).symm
      _ ≤ max (21 * (a.natAbs : ℝ) ^ 3 * (ν : ℝ) ^ 4 + 2) 1 *
          (z : ℝ) ^ (Real.log (z : ℝ) * (2 * A + 2) + (6 * A + 3)) :=
          mul_le_mul hc hp zero_le_one (by positivity)
  have hk3_lt : (constructedK₃ A z ν a : ℝ) <
      ((z : ℝ) / 6) ^ ((z : ℝ) * Real.log (z : ℝ)) / 2 := by
    refine h_bound_all (hk3_le.trans ?_)
    have h1 : (1 : ℝ) ≤ max (21 * (a.natAbs : ℝ) ^ 3 * (ν : ℝ) ^ 4 + 2) 1 := le_max_right _ _
    have hexp_k3 : 2 * A * Real.log (z : ℝ) ≤ Real.log (z : ℝ) * (2 * A + 2) + (6 * A + 3) := by
      have : 0 ≤ 2 * Real.log (z : ℝ) := by positivity
      linarith
    have hp : (z : ℝ) ^ (2 * A * Real.log (z : ℝ)) ≤
        (z : ℝ) ^ (Real.log (z : ℝ) * (2 * A + 2) + (6 * A + 3)) :=
      Real.rpow_le_rpow_of_exponent_le hz1 hexp_k3
    calc (z : ℝ) ^ (2 * A * Real.log (z : ℝ))
        = 1 * (z : ℝ) ^ (2 * A * Real.log (z : ℝ)) := (one_mul _).symm
      _ ≤ max (21 * (a.natAbs : ℝ) ^ 3 * (ν : ℝ) ^ 4 + 2) 1 *
            (z : ℝ) ^ (Real.log (z : ℝ) * (2 * A + 2) + (6 * A + 3)) :=
          mul_le_mul h1 hp (by positivity) (by positivity)
  have hQ_lt : 2 * (z : ℝ) ^ (Real.log (z : ℝ)) * (Real.log (z : ℝ)) ^ (2 * A) <
      ((z : ℝ) / 6) ^ ((z : ℝ) * Real.log (z : ℝ)) / 2 := by
    refine h_bound_all ?_
    have hc : (2 : ℝ) ≤ max (21 * (a.natAbs : ℝ) ^ 3 * (ν : ℝ) ^ 4 + 2) 1 := by
      have : (0 : ℝ) ≤ 21 * (a.natAbs : ℝ) ^ 3 * (ν : ℝ) ^ 4 := by positivity
      exact (le_add_of_nonneg_left this).trans (le_max_left _ _)
    have hll : (Real.log (z : ℝ)) ^ (2 * A) ≤ (z : ℝ) ^ (2 * A) :=
      Real.rpow_le_rpow (zero_lt_one.trans hlog1).le hlog_le_z (by linarith)
    have hexp_Q : Real.log (z : ℝ) + 2 * A ≤ Real.log (z : ℝ) * (2 * A + 2) + (6 * A + 3) := by
      have : 0 ≤ Real.log (z : ℝ) * (2 * A + 1) := by positivity
      linarith
    have hp : (z : ℝ) ^ (Real.log (z : ℝ)) * (Real.log (z : ℝ)) ^ (2 * A) ≤
        (z : ℝ) ^ (Real.log (z : ℝ) * (2 * A + 2) + (6 * A + 3)) := by
      calc (z : ℝ) ^ (Real.log (z : ℝ)) * (Real.log (z : ℝ)) ^ (2 * A)
          ≤ (z : ℝ) ^ (Real.log (z : ℝ)) * (z : ℝ) ^ (2 * A) := by gcongr
        _ = (z : ℝ) ^ (Real.log (z : ℝ) + 2 * A) := by rw [← Real.rpow_add hz_pos]
        _ ≤ (z : ℝ) ^ (Real.log (z : ℝ) * (2 * A + 2) + (6 * A + 3)) :=
            Real.rpow_le_rpow_of_exponent_le hz1 hexp_Q
    rw [mul_assoc (2 : ℝ)]
    exact mul_le_mul hc hp (by positivity) (by positivity)
  intro p hp
  have hp_prime : p.Prime := by
    by_cases hi : i = 1
    · rw [ite_eq_left hi, constructedPrimeSetP₁_def, primePool₁_def] at hp
      exact prime_of_mem_shiftedPrimePool hp
    · rw [ite_eq_right hi, constructedPrimeSetP₂_def, primePool₂_def] at hp
      exact prime_of_mem_shiftedPrimePool hp
  have hp_gt : ((z : ℝ) / 6) ^ ((z : ℝ) * Real.log (z : ℝ)) / 2 ≤ (p : ℝ) := hp_lb p hp
  rw [hp_prime.coprime_iff_not_dvd]
  intro hpdvd
  rw [fullModulus_def, baseModulus_def] at hpdvd
  have hdiv : p ∣ modulusL₁ A z ∨ p ∣ modulusL₂ A z ∨ p ∣ constructedK₁ A z ν a ∨
      p ∣ constructedK₂ A z ν a ∨ p ∣ ν ∨ p ∣ constructedK₃ A z ν a := by
    have h1 := hp_prime.dvd_mul.mp hpdvd
    rcases h1 with h1 | hk3
    · have h2 := hp_prime.dvd_mul.mp h1
      rcases h2 with h2 | hνd
      · have h3 := hp_prime.dvd_mul.mp h2
        rcases h3 with h3 | hk2
        · have h4 := hp_prime.dvd_mul.mp h3
          rcases h4 with h4 | hk1
          · exact hp_prime.dvd_mul.mp h4 |> Or.imp_right Or.inl
          · exact Or.inr (Or.inr (Or.inl hk1))
        · exact Or.inr (Or.inr (Or.inr (Or.inl hk2)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hνd))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hk3))))
  rcases hdiv with hL1 | hL2 | hk1d | hk2d | hνd | hk3d
  · have hpmem : p ∈ primeSetQ₁ A z := by
      rw [← primeFactors_modulusL₁ A z]
      exact Nat.mem_primeFactors.mpr ⟨hp_prime, hL1, (modulusL₁_pos A z).ne'⟩
    have hpb := (qbound_primeSetQ₁ (by omega) hA0 hpmem).2
    linarith
  · have hpmem : p ∈ primeSetQ₂ A z := by
      rw [← primeFactors_modulusL₂ A z]
      exact Nat.mem_primeFactors.mpr ⟨hp_prime, hL2, (modulusL₂_pos A z).ne'⟩
    have hpb := (qbound_primeSetQ₂ (by omega) hA0 hpmem).2
    linarith
  · have hle : (p : ℝ) ≤ (constructedK₁ A z ν a : ℝ) :=
      Nat.cast_le.mpr (Nat.le_of_dvd (one_le_constructedK₁ A z ν a) hk1d)
    linarith
  · have hle : (p : ℝ) ≤ (constructedK₂ A z ν a : ℝ) :=
      Nat.cast_le.mpr (Nat.le_of_dvd (one_le_constructedK₂ A z ν a) hk2d)
    linarith
  · have hle : (p : ℝ) ≤ (ν : ℝ) := Nat.cast_le.mpr (Nat.le_of_dvd hν hνd)
    linarith
  · have hle : (p : ℝ) ≤ (constructedK₃ A z ν a : ℝ) :=
      Nat.cast_le.mpr (Nat.le_of_dvd hk3_1 hk3d)
    linarith

/-- Generalized cardinality lower bound for `carmichaelFactorFamily`: given any multiplicity `t`
with `CommGroup.davenportConstant (ZMod M')ˣ < t < Pset.card` and a uniform upper bound `B ≥ 1`
on primes in `Pset` satisfying `B ^ t ≤ X`, the cardinality of `F_i(z, X)` is at least
`Pset.card.choose t / Pset.card.choose (CommGroup.davenportConstant (ZMod M')ˣ)`. -/
theorem card_carmichaelFactorFamily_ge_div_choose (i : ℕ) {A B X : ℝ} {z ν t : ℕ} {a : ℤ}
    (hM'_pos : 0 < fullModulus A z ν a)
    (hcop : ∀ p ∈ (if i = 1 then constructedPrimeSetP₁ A z ν a
      else constructedPrimeSetP₂ A z ν a), Nat.Coprime p (fullModulus A z ν a))
    (hs_lt_t : CommGroup.davenportConstant (ZMod (fullModulus A z ν a))ˣ < t)
    (ht_lt_v : t < (if i = 1 then constructedPrimeSetP₁ A z ν a
      else constructedPrimeSetP₂ A z ν a).card)
    (hbnds : ∀ p ∈ (if i = 1 then constructedPrimeSetP₁ A z ν a
      else constructedPrimeSetP₂ A z ν a), (p : ℝ) ≤ B)
    (hB1 : 1 ≤ B) (hBX : B ^ t ≤ X) :
    (((if i = 1 then constructedPrimeSetP₁ A z ν a
        else constructedPrimeSetP₂ A z ν a).card.choose t : ℝ) /
      ((if i = 1 then constructedPrimeSetP₁ A z ν a
        else constructedPrimeSetP₂ A z ν a).card.choose
          (CommGroup.davenportConstant (ZMod (fullModulus A z ν a))ˣ) : ℝ)) ≤
      ((carmichaelFactorFamily i A z ν a X).card : ℝ) := by
  classical
  set Pset := if i = 1 then constructedPrimeSetP₁ A z ν a else constructedPrimeSetP₂ A z ν a
  set M' := fullModulus A z ν a
  have : NeZero M' := ⟨hM'_pos.ne'⟩
  have hP_prime : ∀ p ∈ Pset, p.Prime := fun p hp ↦ by
    by_cases hi : i = 1
    · rw [show Pset = constructedPrimeSetP₁ A z ν a from ite_eq_left hi,
        constructedPrimeSetP₁_def, primePool₁_def] at hp
      exact prime_of_mem_shiftedPrimePool hp
    · rw [show Pset = constructedPrimeSetP₂ A z ν a from ite_eq_right hi,
        constructedPrimeSetP₂_def, primePool₂_def] at hp
      exact prime_of_mem_shiftedPrimePool hp
  set v : ℕ := Pset.card
  set s : ℕ := CommGroup.davenportConstant (ZMod M')ˣ
  let enum : Fin v ≃ Pset := (Finset.equivFin Pset).symm
  let g : Fin v → (ZMod M')ˣ := fun k ↦
    ZMod.unitOfCoprime (enum k).1 (hcop (enum k).1 (enum k).2)
  have h_agp := CommGroup.choose_div_choose_le_card_oneProdSubseqFinsets g hs_lt_t.le ht_lt_v.le
  let Bset := CommGroup.oneProdSubseqFinsets g t s
  let Φ : Finset (Fin v) → ℕ := fun I ↦ ∏ k ∈ I, (enum k).1
  have hΦ_inj : Set.InjOn Φ (Bset : Set (Finset (Fin v))) := by
    intro I₁ _ I₂ _ hEq
    have himg1 : (I₁.image fun k ↦ (enum k).1) = (Φ I₁).primeFactors := by
      refine (Nat.primeFactors_prod fun p hp ↦ ?_).symm.trans ?_
      · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hp; exact hP_prime _ (enum k).2
      · rw [Finset.prod_image (fun x _ y _ h ↦ enum.injective (Subtype.ext h))]
    have himg2 : (I₂.image fun k ↦ (enum k).1) = (Φ I₂).primeFactors := by
      refine (Nat.primeFactors_prod fun p hp ↦ ?_).symm.trans ?_
      · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hp; exact hP_prime _ (enum k).2
      · rw [Finset.prod_image (fun x _ y _ h ↦ enum.injective (Subtype.ext h))]
    have himg_eq : I₁.image (fun k ↦ (enum k).1) = I₂.image (fun k ↦ (enum k).1) := by
      rw [himg1, himg2, hEq]
    ext k
    have hk_inj : ∀ x y : Fin v, (enum x).1 = (enum y).1 → x = y :=
      fun x y h ↦ enum.injective (Subtype.ext h)
    constructor
    · intro hk
      have hmem : (enum k).1 ∈ I₂.image (fun j ↦ (enum j).1) := by
        rw [← himg_eq]; exact Finset.mem_image_of_mem _ hk
      obtain ⟨j, hj, hjk⟩ := Finset.mem_image.mp hmem
      exact (hk_inj k j hjk.symm) ▸ hj
    · intro hk
      have hmem : (enum k).1 ∈ I₁.image (fun j ↦ (enum j).1) := by
        rw [himg_eq]; exact Finset.mem_image_of_mem _ hk
      obtain ⟨j, hj, hjk⟩ := Finset.mem_image.mp hmem
      exact (hk_inj k j hjk.symm) ▸ hj
  have hΦ_maps : ∀ I ∈ Bset, Φ I ∈ carmichaelFactorFamily i A z ν a X := by
    intro I hI
    obtain ⟨hlo, hhi, hprod1⟩ := CommGroup.mem_oneProdSubseqFinsets_iff.mp hI
    have hne : I.Nonempty := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hlo)
    have hI_primes : ∀ p ∈ I.image (fun k ↦ (enum k).1), p.Prime := by
      intro p hp
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hp
      exact hP_prime _ (enum k).2
    have hΦ_eq_img : Φ I = ∏ p ∈ I.image (fun k ↦ (enum k).1), p := by
      dsimp [Φ]
      exact (Finset.prod_image (f := fun p : ℕ ↦ p)
        (fun x _ y _ h ↦ enum.injective (Subtype.ext h))).symm
    have hΦ_gt1 : 1 < Φ I := by
      obtain ⟨k₀, hk₀⟩ := hne
      have hk₀_prime := hP_prime _ (enum k₀).2
      have hdvd : (enum k₀).1 ∣ Φ I := Finset.dvd_prod_of_mem _ hk₀
      have hΦ_pos : 0 < Φ I := Finset.prod_pos fun k _ ↦ (hP_prime _ (enum k).2).pos
      exact lt_of_lt_of_le hk₀_prime.one_lt (Nat.le_of_dvd hΦ_pos hdvd)
    have hΦ_sq : Squarefree (Φ I) := by
      rw [hΦ_eq_img]
      refine Finset.squarefree_prod_of_pairwise_isCoprime ?_ ?_
      · intro p hp q hq hpq
        exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hI_primes p hp)
          (hI_primes q hq)).mpr hpq)
      · intro p hp
        exact (hI_primes p hp).squarefree
    have hΦ_mod : Φ I ≡ 1 [MOD M'] := by
      have hcast : ((Φ I : ℕ) : ZMod M') = (1 : ZMod M') := by
        dsimp [Φ]; push_cast
        have hunit : (∏ k ∈ I, ((g k : (ZMod M')ˣ) : ZMod M')) = (1 : ZMod M') := by
          have : (∏ k ∈ I, ((g k : (ZMod M')ˣ) : ZMod M')) =
              (((∏ k ∈ I, g k : (ZMod M')ˣ) : (ZMod M')ˣ) : ZMod M') := by
            push_cast; rfl
          rw [this, hprod1, Units.val_one]
        simpa [g, ZMod.coe_unitOfCoprime] using hunit
      simpa [Nat.ModEq] using (ZMod.natCast_eq_natCast_iff (Φ I) 1 M').mp (by simpa using hcast)
    have hΦ_le_X : (Φ I : ℝ) ≤ X := by
      have hp_ub : ∀ k ∈ I, ((enum k).1 : ℝ) ≤ B := fun k _ ↦ hbnds _ (enum k).2
      have hprod_le : (Φ I : ℝ) ≤ B ^ I.card := by
        dsimp [Φ]; push_cast
        calc ∏ k ∈ I, ((enum k).1 : ℝ)
            ≤ ∏ _k ∈ I, B := by gcongr with k hk; exact hp_ub k hk
          _ = B ^ I.card := Finset.prod_const _
      exact hprod_le.trans ((pow_le_pow_right₀ hB1 hhi).trans hBX)
    refine mem_carmichaelFactorFamily_iff.mpr ⟨hΦ_gt1, hΦ_le_X, hΦ_sq, hΦ_mod, fun p hp hpd ↦ ?_⟩
    rw [hΦ_eq_img] at hpd
    obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff _).mp hpd
    have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp (hI_primes q hq)).mp hpq
    subst heq
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hq
    exact (enum k).2
  have hB_le_F : (Bset.card : ℝ) ≤ ((carmichaelFactorFamily i A z ν a X).card : ℝ) := by
    exact_mod_cast Finset.card_le_card_of_injOn Φ (fun I hI ↦ hΦ_maps I hI) hΦ_inj
  exact h_agp.trans hB_le_F

/-- Explicit `(v ^ (t - s) / t ^ t)` lower bound for `carmichaelFactorFamily i A z ν a X`
matching `card_carmichaelFactorFamily_ge_div_choose`. -/
theorem pow_div_le_card_carmichaelFactorFamily (i : ℕ) {A B X : ℝ} {z ν t : ℕ} {a : ℤ}
    (hM'_pos : 0 < fullModulus A z ν a)
    (hcop : ∀ p ∈ (if i = 1 then constructedPrimeSetP₁ A z ν a
      else constructedPrimeSetP₂ A z ν a), Nat.Coprime p (fullModulus A z ν a))
    (hs_lt_t : CommGroup.davenportConstant (ZMod (fullModulus A z ν a))ˣ < t)
    (ht_lt_v : t < (if i = 1 then constructedPrimeSetP₁ A z ν a
      else constructedPrimeSetP₂ A z ν a).card)
    (hbnds : ∀ p ∈ (if i = 1 then constructedPrimeSetP₁ A z ν a
      else constructedPrimeSetP₂ A z ν a), (p : ℝ) ≤ B)
    (hB1 : 1 ≤ B) (hBX : B ^ t ≤ X) :
    (((if i = 1 then constructedPrimeSetP₁ A z ν a
        else constructedPrimeSetP₂ A z ν a).card : ℝ) ^
      (t - CommGroup.davenportConstant (ZMod (fullModulus A z ν a))ˣ)) / (t : ℝ) ^ t ≤
      ((carmichaelFactorFamily i A z ν a X).card : ℝ) := by
  set Pset := if i = 1 then constructedPrimeSetP₁ A z ν a else constructedPrimeSetP₂ A z ν a
  set v : ℕ := Pset.card
  set s : ℕ := CommGroup.davenportConstant (ZMod (fullModulus A z ν a))ˣ
  have hv_pos : (0 : ℝ) < (v : ℝ) := by
    have : 0 < v := lt_of_le_of_lt (Nat.zero_le _) (lt_of_le_of_lt hs_lt_t.le ht_lt_v)
    exact_mod_cast this
  have hchoose_num : ((v : ℝ) / (t : ℝ)) ^ t ≤ (v.choose t : ℝ) :=
    rpow_div_le_choose ht_lt_v.le
  have hchoose_den : (v.choose s : ℝ) ≤ (v : ℝ) ^ s := by
    have h1 := Nat.choose_le_pow_div (α := ℝ) s v
    have hfac : (1 : ℝ) ≤ (Nat.factorial s : ℝ) := by exact_mod_cast Nat.factorial_pos s
    exact h1.trans (div_le_self (pow_nonneg (Nat.cast_nonneg _) _) hfac)
  have hdiv_ge : (v : ℝ) ^ (t - s) / (t : ℝ) ^ t ≤ (v.choose t : ℝ) / (v.choose s : ℝ) := by
    have hcs_pos : (0 : ℝ) < (v.choose s : ℝ) := by
      exact_mod_cast Nat.choose_pos (hs_lt_t.trans ht_lt_v).le
    have hvs_pos : (0 : ℝ) < (v : ℝ) ^ s := pow_pos hv_pos s
    calc (v : ℝ) ^ (t - s) / (t : ℝ) ^ t
        = ((v : ℝ) ^ t / (v : ℝ) ^ s) / (t : ℝ) ^ t := by
          congr 1; rw [pow_sub₀ _ hv_pos.ne' hs_lt_t.le]; ring
      _ = ((v : ℝ) / (t : ℝ)) ^ t / (v : ℝ) ^ s := by rw [div_pow]; ring
      _ ≤ (v.choose t : ℝ) / (v : ℝ) ^ s :=
          div_le_div_of_nonneg_right hchoose_num hvs_pos.le
      _ ≤ (v.choose t : ℝ) / (v.choose s : ℝ) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) hcs_pos hchoose_den
  exact hdiv_ge.trans (card_carmichaelFactorFamily_ge_div_choose i hM'_pos hcop hs_lt_t ht_lt_v
    hbnds hB1 hBX)

/-- Conditional asymptotic lower bound on `(carmichaelFactorFamily i A z ν a X).card`: for
any `i : ℕ` (`i = 1` selecting `constructedPrimeSetP₁`, `i ≠ 1` selecting
`constructedPrimeSetP₂`), assuming `2 ≤ A`, `HeathBrownWeakBoundAt A l₀`, `1 ≤ ν`, `a ≠ 0`,
`Nat.Coprime a.natAbs ν`, `OppositeParity a ν`, and `0 < ε`, eventually
`z ^ (z ^ (z + 1) * (log z - (2 + ε) * log (log z))) ≤ (carmichaelFactorFamily i A z ν a X).card`
where `X = z ^ (z ^ (z + 1) * (log z + (2 * A + ε) * log (log z) / log z))`. -/
theorem eventually_card_carmichaelFactorFamily_ge (i : ℕ) {A : ℝ} {l₀ ν : ℕ} {a : ℤ}
    (hA : 2 ≤ A) (hHB : HeathBrownWeakBoundAt A l₀) (hν : 1 ≤ ν)
    (ha : a ≠ 0) (haν : Nat.Coprime a.natAbs ν) (hpar : OppositeParity a ν)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z : ℕ in Filter.atTop,
      (z : ℝ) ^ ((z : ℝ) ^ (z + 1) * (Real.log (z : ℝ) - (2 + ε) * Real.log (Real.log (z : ℝ)))) ≤
        ((carmichaelFactorFamily i A z ν a
          ((z : ℝ) ^ ((z : ℝ) ^ (z + 1) * (Real.log (z : ℝ) +
            (2 * A + ε) * Real.log (Real.log (z : ℝ)) / Real.log (z : ℝ))))).card : ℝ) := by
  classical
  have ha_par : a % 2 ≠ (ν : ℤ) % 2 := by
    rcases oppositeParity_iff.mp hpar with ⟨hea, hoν⟩ | ⟨hoa, heν⟩
    · have h1 : a % 2 = 0 := by rw [Int.even_iff] at hea; exact hea
      have h2 : (ν : ℤ) % 2 = 1 := by exact_mod_cast Nat.odd_iff.mp hoν
      omega
    · have h1 : a % 2 = 1 := by rw [Int.odd_iff] at hoa; exact hoa
      have h2 : (ν : ℤ) % 2 = 0 := by exact_mod_cast Nat.even_iff.mp heν
      omega
  have hε₁ : (0 : ℝ) < ε / 4 := by positivity
  have hpool_card : ∀ᶠ z : ℕ in Filter.atTop,
      (z : ℝ) ^ ((z : ℝ) * Real.log (z : ℝ) -
          (2 + ε / 4) * (z : ℝ) * Real.log (Real.log (z : ℝ))) ≤
        (((if i = 1 then constructedPrimeSetP₁ A z ν a
           else constructedPrimeSetP₂ A z ν a).card : ℝ)) := by
    by_cases hi : i = 1
    · filter_upwards [eventually_card_constructedPrimeSetP₁_ge
        hA hHB hν ha haν ha_par hε₁] with z hz
      rw [ite_eq_left hi]; exact hz.2
    · filter_upwards [eventually_card_constructedPrimeSetP₂_ge
        hA hHB hν ha haν ha_par hε₁] with z hz
      rw [ite_eq_right hi]; exact hz.2
  have hpool_bnds : ∀ᶠ z : ℕ in Filter.atTop,
      ∀ p ∈ (if i = 1 then constructedPrimeSetP₁ A z ν a else constructedPrimeSetP₂ A z ν a),
        ((z : ℝ) / 6) ^ ((z : ℝ) * Real.log (z : ℝ)) / 2 ≤ (p : ℝ) ∧
          (p : ℝ) ≤ (z : ℝ) ^ ((z : ℝ) * Real.log (z : ℝ) +
            (2 * A + ε) * (z : ℝ) * Real.log (Real.log (z : ℝ)) / Real.log (z : ℝ)) := by
    by_cases hi : i = 1
    · filter_upwards [eventually_constructedPrimeSetP₁_element_bounds (A := A) (ν := ν) (a := a)
        (by linarith) hν ha hε] with z hz
      rw [ite_eq_left hi]; exact hz
    · filter_upwards [eventually_constructedPrimeSetP₂_element_bounds (A := A) (ν := ν) (a := a)
        (by linarith) hν ha hε] with z hz
      rw [ite_eq_right hi]; exact hz
  have hz_asymp : ∀ᶠ z : ℕ in Filter.atTop,
      Real.exp (z : ℝ) + 2 < (z : ℝ) ^ z ∧
        1 ≤ (ε / 4) * Real.log (Real.log (z : ℝ)) ∧
        (Real.exp (z : ℝ) + 1) * (z : ℝ) * Real.log (z : ℝ) ≤
          (ε / 2) * (z : ℝ) ^ (z + 1) * Real.log (Real.log (z : ℝ)) ∧
        (z : ℝ) ^ z <
          (z : ℝ) ^ ((z : ℝ) * Real.log (z : ℝ) -
            (2 + ε / 4) * (z : ℝ) * Real.log (Real.log (z : ℝ))) ∧
        (2 + ε / 4) * Real.log (Real.log (z : ℝ)) < Real.log (z : ℝ) := by
    have ht_llog : Filter.Tendsto (fun z : ℕ ↦ Real.log (Real.log (z : ℝ)))
        Filter.atTop Filter.atTop :=
      (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).comp tendsto_natCast_atTop_atTop
    have ht_exp_z : ∀ᶠ z : ℕ in Filter.atTop, Real.exp (z : ℝ) + 2 < (z : ℝ) ^ z := by
      filter_upwards [Filter.eventually_ge_atTop 10] with z hz10
      have he : Real.exp 1 < (3 : ℝ) := Real.exp_one_lt_d9.trans (by norm_num)
      have hz6 : (6 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (by omega : 6 ≤ z)
      have hexp_eq : Real.exp (z : ℝ) = (Real.exp 1) ^ z := by
        rw [← Real.exp_nat_mul, mul_one]
      have hpow1 : (Real.exp 1) ^ z ≤ (3 : ℝ) ^ z := pow_le_pow_left₀ (Real.exp_pos _).le he.le z
      have hpow2 : (6 : ℝ) ^ z ≤ (z : ℝ) ^ z := pow_le_pow_left₀ (by norm_num) hz6 z
      have h6_eq : (6 : ℝ) ^ z = (2 : ℝ) ^ z * (3 : ℝ) ^ z := by
        rw [← mul_pow]; norm_num
      have h210 : (2 : ℝ) ^ 10 ≤ (2 : ℝ) ^ z := pow_le_pow_right₀ (by norm_num) hz10
      have h2_big : (1024 : ℝ) ≤ (2 : ℝ) ^ z := by norm_num at h210 ⊢; exact h210
      have h3z : (1 : ℝ) ≤ (3 : ℝ) ^ z := one_le_pow₀ (by norm_num)
      nlinarith
    have ht_llog_over_log : Filter.Tendsto
        (fun z : ℕ ↦ Real.log (Real.log (z : ℝ)) / Real.log (z : ℝ)) Filter.atTop (nhds 0) := by
      have h : Filter.Tendsto (fun y : ℝ ↦ Real.log y / y) Filter.atTop (nhds 0) := by
        have h1 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
        simpa using h1
      exact h.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have h_diff_pos : ∀ᶠ z : ℕ in Filter.atTop,
        (2 + ε / 4) * Real.log (Real.log (z : ℝ)) < Real.log (z : ℝ) := by
      have hm := ht_llog_over_log.const_mul (2 + ε / 4)
      rw [mul_zero] at hm
      filter_upwards [hm.eventually (Iio_mem_nhds one_pos),
        Filter.eventually_ge_atTop 3] with z hz hz3
      have hlog_pos : 0 < Real.log (z : ℝ) := zero_lt_one.trans (one_lt_log_of_three_le hz3)
      rwa [← mul_div_assoc, div_lt_one hlog_pos] at hz
    have h_z_vs_llog : ∀ᶠ z : ℕ in Filter.atTop,
        1 ≤ (ε / 4) * Real.log (Real.log (z : ℝ)) := by
      filter_upwards [ht_llog.eventually (Filter.eventually_ge_atTop (4 / ε))] with z hz
      have h1 : 4 / ε * (ε / 4) ≤ Real.log (Real.log (z : ℝ)) * (ε / 4) :=
        mul_le_mul_of_nonneg_right hz (by positivity)
      have h2 : 4 / ε * (ε / 4) = 1 := by field_simp [hε.ne']
      linarith
    have h_exp_prod : ∀ᶠ z : ℕ in Filter.atTop,
        (Real.exp (z : ℝ) + 1) * (z : ℝ) * Real.log (z : ℝ) ≤
          (ε / 2) * (z : ℝ) ^ (z + 1) * Real.log (Real.log (z : ℝ)) := by
      have ht_small : Filter.Tendsto (fun z : ℕ ↦
          (Real.exp (z : ℝ) + 1) * Real.log (z : ℝ) /
            ((z : ℝ) ^ z * Real.log (Real.log (z : ℝ)))) Filter.atTop (nhds 0) := by
        have hev : ∀ᶠ z : ℕ in Filter.atTop,
            ‖(Real.exp (z : ℝ) + 1) * Real.log (z : ℝ) /
              ((z : ℝ) ^ z * Real.log (Real.log (z : ℝ)))‖ ≤
              (2 : ℝ) * (1 / 2 : ℝ) ^ z * (z : ℝ) := by
          filter_upwards [Filter.eventually_ge_atTop 6,
            ht_llog.eventually (Filter.eventually_ge_atTop 1)] with z hz6 hll
          have hz_pos : (0 : ℝ) < (z : ℝ) := by positivity
          have hlog1 : 1 < Real.log (z : ℝ) := one_lt_log_of_three_le (by omega)
          have hlog0 : 0 ≤ Real.log (z : ℝ) := zero_le_one.trans hlog1.le
          have hlog_le : Real.log (z : ℝ) ≤ (z : ℝ) :=
            (Real.log_le_sub_one_of_pos hz_pos).trans (by linarith)
          have hexp1 : 1 ≤ Real.exp (z : ℝ) := Real.one_le_exp (by positivity)
          have hratio_pow : Real.exp (z : ℝ) / (z : ℝ) ^ z ≤ (1 / 2 : ℝ) ^ z := by
            have hexp_eq : Real.exp (z : ℝ) = (Real.exp 1) ^ z := by
              rw [← Real.exp_nat_mul, mul_one]
            rw [hexp_eq, ← div_pow]
            refine pow_le_pow_left₀ (by positivity) ?_ z
            have h1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
            have hz6' : (6 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz6
            rw [div_le_iff₀ hz_pos]; linarith
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          calc (Real.exp (z : ℝ) + 1) * Real.log (z : ℝ) /
                  ((z : ℝ) ^ z * Real.log (Real.log (z : ℝ)))
              ≤ (2 * Real.exp (z : ℝ)) * (z : ℝ) / ((z : ℝ) ^ z * 1) := by
                refine div_le_div₀ (by positivity) ?_ (by positivity)
                  (mul_le_mul_of_nonneg_left hll (by positivity))
                exact mul_le_mul (by linarith) hlog_le hlog0 (by positivity)
            _ = 2 * (Real.exp (z : ℝ) / (z : ℝ) ^ z) * (z : ℝ) := by ring
            _ ≤ 2 * (1 / 2 : ℝ) ^ z * (z : ℝ) := by gcongr
        have ht_pow : Filter.Tendsto (fun z : ℕ ↦ 2 * ((1 / 2 : ℝ) ^ z * (z : ℝ)))
            Filter.atTop (nhds 0) := by
          have h0 : Filter.Tendsto (fun z : ℕ ↦ (z : ℝ) * (1 / 2 : ℝ) ^ z)
              Filter.atTop (nhds 0) := by
            have h1 : Filter.Tendsto (fun x : ℝ ↦ x * Real.exp (-(Real.log 2) * x))
                Filter.atTop (nhds 0) := by
              simpa [Real.rpow_one] using
                tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (Real.log 2)
                  (Real.log_pos (by norm_num))
            refine (h1.comp tendsto_natCast_atTop_atTop).congr' ?_
            filter_upwards with z
            simp only [Function.comp_apply, neg_mul, Real.exp_neg]
            rw [mul_comm (Real.log 2) (z : ℝ), Real.exp_nat_mul,
              Real.exp_log (by norm_num : (0 : ℝ) < 2), ← inv_pow, one_div]
          have hm := h0.const_mul 2
          rw [mul_zero] at hm
          exact hm.congr' (by filter_upwards with z; ring)
        refine squeeze_zero_norm' hev (ht_pow.congr' (by filter_upwards with z; ring))
      filter_upwards [ht_small.eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < ε / 2)),
        ht_llog.eventually (Filter.eventually_gt_atTop 0),
        Filter.eventually_ge_atTop 3] with z hz hll hz3
      have hz_pos : (0 : ℝ) < (z : ℝ) := by positivity
      rw [div_le_iff₀ (by positivity)] at hz
      have hzpow : (z : ℝ) ^ (z + 1) = (z : ℝ) ^ z * (z : ℝ) := by rw [pow_succ]
      rw [hzpow]
      calc (Real.exp (z : ℝ) + 1) * (z : ℝ) * Real.log (z : ℝ)
          = ((Real.exp (z : ℝ) + 1) * Real.log (z : ℝ)) * (z : ℝ) := by ring
        _ ≤ ((ε / 2) * ((z : ℝ) ^ z * Real.log (Real.log (z : ℝ)))) * (z : ℝ) :=
            mul_le_mul_of_nonneg_right hz hz_pos.le
        _ = (ε / 2) * ((z : ℝ) ^ z * (z : ℝ)) * Real.log (Real.log (z : ℝ)) := by ring
    have h_tz_lt : ∀ᶠ z : ℕ in Filter.atTop,
        (z : ℝ) ^ z <
          (z : ℝ) ^ ((z : ℝ) * Real.log (z : ℝ) -
            (2 + ε / 4) * (z : ℝ) * Real.log (Real.log (z : ℝ))) := by
      filter_upwards [ht_llog_over_log.eventually (Iio_mem_nhds
        (by positivity : (0 : ℝ) < (1 / (2 * (2 + ε / 4))))),
        ht_llog.eventually (Filter.eventually_gt_atTop 0),
        Filter.eventually_ge_atTop 8] with z hz hll hz8
      have hz_pos : (0 : ℝ) < (z : ℝ) := by positivity
      have hz1 : (1 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 1 < z)
      have hlog1 : 1 < Real.log (z : ℝ) := one_lt_log_of_three_le (by omega)
      have hlog2 : 2 < Real.log (z : ℝ) := by
        rw [Real.lt_log_iff_exp_lt hz_pos]
        have h1 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        have he : Real.exp 1 < (2.72 : ℝ) := Real.exp_one_lt_d9.trans (by norm_num)
        have h2 : Real.exp 2 < 8 := by nlinarith [Real.exp_pos (1 : ℝ)]
        exact h2.trans_le (by exact_mod_cast hz8)
      have hlt : (2 + ε / 4) * Real.log (Real.log (z : ℝ)) < Real.log (z : ℝ) / 2 := by
        have hlog_pos := zero_lt_one.trans hlog1
        rw [div_lt_iff₀ hlog_pos] at hz
        have hdiv : (1 : ℝ) / (2 * (2 + ε / 4)) * Real.log (z : ℝ) * (2 + ε / 4) =
            Real.log (z : ℝ) / 2 := by
          have hc : 2 + ε / 4 ≠ 0 := by positivity
          field_simp [hc]
        have hmul := mul_lt_mul_of_pos_right hz (by positivity : 0 < 2 + ε / 4)
        linarith
      have hexp_lt : (z : ℝ) < (z : ℝ) * Real.log (z : ℝ) -
          (2 + ε / 4) * (z : ℝ) * Real.log (Real.log (z : ℝ)) := by
        nlinarith [show (2 : ℝ) < Real.log (z : ℝ) from hlog2]
      rw [← Real.rpow_natCast (z : ℝ) z]
      exact Real.rpow_lt_rpow_of_exponent_lt hz1 hexp_lt
    filter_upwards [ht_exp_z, h_z_vs_llog, h_exp_prod, h_tz_lt, h_diff_pos] with z h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  filter_upwards [eventually_davenportConstant_fullModulus_lt_exp hA hHB hν ha haν,
    eventually_coprime_constructedPrimeSet_fullModulus i hA hHB hν ha haν,
    eventually_constructedPrimeP_spec hA hHB hν ha haν (by norm_num : (0 : ℝ) < 1),
    hpool_card, hpool_bnds, hz_asymp, Filter.eventually_ge_atTop 12]
    with z hs_exp hcop hP hcard hbnds hasymp hz12
  obtain ⟨_, _, _, hk3_1, _, _, _⟩ := hP
  obtain ⟨hexp_lt, hz_llog, hexp_prod, htz_lt, hdiff⟩ := hasymp
  set Pset := if i = 1 then constructedPrimeSetP₁ A z ν a else constructedPrimeSetP₂ A z ν a
  set M' := fullModulus A z ν a
  have hM'_pos : 0 < M' := fullModulus_pos hν hk3_1
  have : NeZero M' := ⟨hM'_pos.ne'⟩
  have hz_pos : (0 : ℝ) < (z : ℝ) := by positivity
  have hz1 : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (by omega : 1 ≤ z)
  have hlog1 : 1 < Real.log (z : ℝ) := one_lt_log_of_three_le (by omega)
  have hlog_pos : 0 < Real.log (z : ℝ) := zero_lt_one.trans hlog1
  set t : ℕ := z ^ z
  set s : ℕ := CommGroup.davenportConstant (ZMod M')ˣ
  have hs_lt_exp : (s : ℝ) < Real.exp (z : ℝ) := hs_exp
  have hs_lt_t : s < t := by
    have : (s : ℝ) < (t : ℝ) := by
      dsimp [t]; push_cast; linarith
    exact_mod_cast this
  have hs1 : 1 ≤ s := CommGroup.davenportConstant_pos (ZMod M')ˣ
  set v : ℕ := Pset.card
  have ht_lt_v : t < v := by
    have : (t : ℝ) < (v : ℝ) := by
      calc (t : ℝ) = (z : ℝ) ^ z := by dsimp [t]; push_cast; rfl
        _ < (z : ℝ) ^ ((z : ℝ) * Real.log (z : ℝ) -
              (2 + ε / 4) * (z : ℝ) * Real.log (Real.log (z : ℝ))) := htz_lt
        _ ≤ (v : ℝ) := hcard
    exact_mod_cast this
  set B : ℝ := (z : ℝ) ^ ((z : ℝ) * Real.log (z : ℝ) +
    (2 * A + ε) * (z : ℝ) * Real.log (Real.log (z : ℝ)) / Real.log (z : ℝ))
  let Xmax : ℝ := (z : ℝ) ^ ((z : ℝ) ^ (z + 1) * (Real.log (z : ℝ) +
    (2 * A + ε) * Real.log (Real.log (z : ℝ)) / Real.log (z : ℝ)))
  have hB1 : 1 ≤ B := by
    refine Real.one_le_rpow hz1 ?_
    have hll_nn : 0 ≤ Real.log (Real.log (z : ℝ)) := Real.log_nonneg hlog1.le
    positivity
  have hBX : B ^ t ≤ Xmax := by
    dsimp [B, t, Xmax]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hz_pos.le]
    refine le_of_eq (congrArg ((z : ℝ) ^ ·) ?_)
    have hzp : (z : ℝ) ^ (z + 1) = (z : ℝ) ^ z * (z : ℝ) := by rw [pow_succ]
    rw [hzp]; push_cast; field_simp [hlog_pos.ne']
  have hpow_le_F : (v : ℝ) ^ (t - s) / (t : ℝ) ^ t ≤
      ((carmichaelFactorFamily i A z ν a Xmax).card : ℝ) :=
    pow_div_le_card_carmichaelFactorFamily i hM'_pos hcop hs_lt_t ht_lt_v
      (fun p hp ↦ (hbnds p hp).2) hB1 hBX
  have hlog_final :
      (z : ℝ) ^ ((z : ℝ) ^ (z + 1) * (Real.log (z : ℝ) - (2 + ε) * Real.log (Real.log (z : ℝ)))) ≤
        (v : ℝ) ^ (t - s) / (t : ℝ) ^ t := by
    set E_v : ℝ := (z : ℝ) * Real.log (z : ℝ) - (2 + ε / 4) * (z : ℝ) * Real.log (Real.log (z : ℝ))
    have hE_v_pos : 0 ≤ E_v := by
      dsimp [E_v]
      have : 0 < Real.log (z : ℝ) - (2 + ε / 4) * Real.log (Real.log (z : ℝ)) := by linarith
      nlinarith
    have hbase_v : (z : ℝ) ^ E_v ≤ (v : ℝ) := hcard
    have hv_pow_ge : (z : ℝ) ^ (E_v * ((t - s : ℕ) : ℝ)) ≤ (v : ℝ) ^ (t - s) := by
      rw [← Real.rpow_natCast (v : ℝ) (t - s), Real.rpow_mul hz_pos.le]
      exact Real.rpow_le_rpow (by positivity) hbase_v (Nat.cast_nonneg _)
    have hts_cast : ((t - s : ℕ) : ℝ) = (z : ℝ) ^ z - (s : ℝ) := by
      rw [Nat.cast_sub hs_lt_t.le]; dsimp [t]; push_cast; rfl
    have ht_pow_eq : (t : ℝ) ^ t = (z : ℝ) ^ ((z : ℝ) ^ (z + 1)) := by
      dsimp [t]; push_cast
      rw [← Real.rpow_natCast (z : ℝ) z, ← Real.rpow_natCast _ (z ^ z : ℕ),
        ← Real.rpow_mul hz_pos.le]
      congr 1; rw [pow_succ]; push_cast; ring
    have h_diff_eq : (z : ℝ) ^ (E_v * ((t - s : ℕ) : ℝ)) / (t : ℝ) ^ t =
        (z : ℝ) ^ (E_v * ((z : ℝ) ^ z - (s : ℝ)) - (z : ℝ) ^ (z + 1)) := by
      rw [hts_cast, ht_pow_eq, ← Real.rpow_sub hz_pos]
    have hv_div_ge : (z : ℝ) ^ (E_v * ((z : ℝ) ^ z - (s : ℝ)) - (z : ℝ) ^ (z + 1)) ≤
        (v : ℝ) ^ (t - s) / (t : ℝ) ^ t := by
      rw [← h_diff_eq]
      exact div_le_div_of_nonneg_right hv_pow_ge (pow_nonneg (Nat.cast_nonneg _) _)
    refine (Real.rpow_le_rpow_of_exponent_le hz1 ?_).trans hv_div_ge
    have hz_pow_succ : (z : ℝ) ^ (z + 1) = (z : ℝ) ^ z * (z : ℝ) := by rw [pow_succ]
    have hEs : E_v * (s : ℝ) ≤ (ε / 2) * (z : ℝ) ^ (z + 1) * Real.log (Real.log (z : ℝ)) := by
      have hEv_le : E_v ≤ (z : ℝ) * Real.log (z : ℝ) := by
        dsimp [E_v]
        have hll_nn : 0 ≤ Real.log (Real.log (z : ℝ)) := Real.log_nonneg hlog1.le
        have : 0 ≤ (2 + ε / 4) * (z : ℝ) * Real.log (Real.log (z : ℝ)) := by positivity
        linarith
      have hs_le_exp1 : (s : ℝ) ≤ Real.exp (z : ℝ) + 1 := by linarith
      calc E_v * (s : ℝ)
          ≤ ((z : ℝ) * Real.log (z : ℝ)) * (Real.exp (z : ℝ) + 1) :=
            mul_le_mul hEv_le hs_le_exp1 (Nat.cast_nonneg _) (by positivity)
        _ = (Real.exp (z : ℝ) + 1) * (z : ℝ) * Real.log (z : ℝ) := by ring
        _ ≤ (ε / 2) * (z : ℝ) ^ (z + 1) * Real.log (Real.log (z : ℝ)) := hexp_prod
    have hEz : E_v * (z : ℝ) ^ z =
        (z : ℝ) ^ (z + 1) * Real.log (z : ℝ) -
          (2 + ε / 4) * (z : ℝ) ^ (z + 1) * Real.log (Real.log (z : ℝ)) := by
      dsimp [E_v]; rw [hz_pow_succ]; ring
    have hz1_le : (z : ℝ) ^ (z + 1) ≤
        (ε / 4) * (z : ℝ) ^ (z + 1) * Real.log (Real.log (z : ℝ)) := by
      calc (z : ℝ) ^ (z + 1)
          = (z : ℝ) ^ (z + 1) * 1 := (mul_one _).symm
        _ ≤ (z : ℝ) ^ (z + 1) * ((ε / 4) * Real.log (Real.log (z : ℝ))) :=
            mul_le_mul_of_nonneg_left hz_llog (by positivity)
        _ = (ε / 4) * (z : ℝ) ^ (z + 1) * Real.log (Real.log (z : ℝ)) := by ring
    have hmul_eq : E_v * ((z : ℝ) ^ z - (s : ℝ)) = E_v * (z : ℝ) ^ z - E_v * (s : ℝ) := by ring
    linarith only [hmul_eq, hEz, hEs, hz1_le]
  exact hlog_final.trans hpow_le_F

end Papers.arxiv_2607_02738

end





