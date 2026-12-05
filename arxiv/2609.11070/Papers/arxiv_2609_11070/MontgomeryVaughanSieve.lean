module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Robles, "Effective estimates for
   exponential sums with multiplicative coefficients", arXiv:2609.11070v1,
   https://arxiv.org/abs/2609.11070v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Totient
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Squarefree.Basic

import PaperLib.NumberTheory.Sieve.Basic
import PaperLib.NumberTheory.Sieve.LinearFormSieve
import PaperLib.NumberTheory.Sieve.TwoStepPrime
import PaperLib.NumberTheory.Sieve.VaughanCharacterSum
import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# First-Power Prime-Pair Sieve and Totient Harmonic Sums

Arithmetic and sieve prerequisites under standard Lean axioms for the Montgomery–Vaughan minor-arc
estimate in Nicolas Robles, *Effective estimates for exponential sums with multiplicative
coefficients* (`arXiv:2609.11070`):

- Elementary reciprocal totient and squarefree divisor bounds (`div_totient_two_mul_le`,
  `div_totient_eq_sum_sqfree_inv_totient`, `sum_Icc_inv_mul_totient_le`,
  `sum_Ioc_inv_mul_totient_le`, `sum_sqfree_inv_totient_le`).
- Unconditional first-power Selberg upper-bound sieve estimate for prime pairs $(p, p + h)$ up to
  $2 P$ (`prime_pair_count_first_pow_le`), sifting all odd primes up to $z$ so that primes dividing
  $h$ contribute $1 / (p - 1)$ to the Selberg sum and leave only the first power of
  $2 h / \varphi(2 h)$, together with disjoint-subinterval aggregation
  (`sum_disjoint_prime_pairs_le`).

## Main declarations

- `Papers.«arxiv-2609.11070».div_totient_two_mul_le`
- `Papers.«arxiv-2609.11070».div_totient_eq_sum_sqfree_inv_totient`
- `Papers.«arxiv-2609.11070».sum_Icc_inv_mul_totient_le`
- `Papers.«arxiv-2609.11070».sum_Ioc_inv_mul_totient_le`
- `Papers.«arxiv-2609.11070».sum_sqfree_inv_totient_le`
- `Papers.«arxiv-2609.11070».sum_disjoint_prime_pairs_le`

## Source correspondence

`mv_bachman_exp_sum.tex`:
- `\label{prop:MV}`, `\label{eq:MV-input}` (shifted prime-pair sifting and totient moments):
  `sum_disjoint_prime_pairs_le`, `div_totient_eq_sum_sqfree_inv_totient`,
  `sum_sqfree_inv_totient_le`.

-/

public section

namespace Papers.arxiv_2609_11070

open scoped Finset

/-- Subadditivity of nonnegative real sums over finite indexed unions. -/
theorem sum_biUnion_le_of_nonneg {ι α : Type*} [DecidableEq α] (s : Finset ι)
    (t : ι → Finset α) (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have hunion := Finset.sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := f)
    have hinter : 0 ≤ ∑ x ∈ t i ∩ s.biUnion t, f x := Finset.sum_nonneg fun x _ ↦ hf x
    linarith

private lemma squarefree_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    Squarefree (∏ p ∈ S, p) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert q U hqU ih =>
    have hq := hS q (Finset.mem_insert_self q U)
    have hU : ∀ p ∈ U, p.Prime := fun p hp ↦ hS p (Finset.mem_insert_of_mem hp)
    have hcop : q.Coprime (∏ p ∈ U, p) := Nat.Coprime.prod_right fun p hp ↦
      hq.coprime_iff_not_dvd.mpr fun hd ↦
        hqU ((((hU p hp).dvd_iff_eq hq.ne_one).mp hd).symm ▸ hp)
    rw [Finset.prod_insert hqU]
    exact (Nat.squarefree_mul hcop).mpr ⟨hq.squarefree, ih hU⟩

private lemma totient_prod_primes {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) :
    (∏ p ∈ T, p).totient = ∏ p ∈ T, (p - 1) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert q U hqU ih =>
    have hq := hT q (Finset.mem_insert_self q U)
    have hU : ∀ p ∈ U, p.Prime := fun p hp ↦ hT p (Finset.mem_insert_of_mem hp)
    have hcop : q.Coprime (∏ p ∈ U, p) := Nat.Coprime.prod_right fun p hp ↦
      hq.coprime_iff_not_dvd.mpr fun hd ↦
        hqU ((((hU p hp).dvd_iff_eq hq.ne_one).mp hd).symm ▸ hp)
    rw [Finset.prod_insert hqU, Finset.prod_insert hqU, Nat.totient_mul hcop,
      Nat.totient_prime hq, ih hU]

/-- Doubling bound $\frac{2h}{\varphi(2h)} \le 2 \frac{h}{\varphi(h)}$ for every $h \ge 1$. -/
theorem div_totient_two_mul_le {h : ℕ} (hh : 1 ≤ h) :
    (((2 * h : ℕ) : ℝ) / (2 * h).totient) ≤ 2 * ((h : ℝ) / h.totient) := by
  rw [Nat.div_totient_eq_prod_primeFactors (by omega : 2 * h ≠ 0),
    Nat.div_totient_eq_prod_primeFactors (by omega : h ≠ 0)]
  have hsub : (2 * h).primeFactors ⊆ insert 2 h.primeFactors := fun p hp ↦ by
    have hpr := Nat.prime_of_mem_primeFactors hp
    rcases hpr.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hp) with hd2 | hdh
    · exact Finset.mem_insert.mpr
        (Or.inl ((Nat.prime_dvd_prime_iff_eq hpr Nat.prime_two).mp hd2))
    · exact Finset.mem_insert.mpr (Or.inr (Nat.mem_primeFactors.mpr ⟨hpr, hdh, by omega⟩))
  have h1le : ∀ p ∈ insert 2 h.primeFactors, 1 ≤ (p : ℝ) / ((p : ℝ) - 1) := fun p hp ↦ by
    have hp2 : 2 ≤ p := by
      rcases Finset.mem_insert.mp hp with rfl | hmem
      · omega
      · exact (Nat.prime_of_mem_primeFactors hmem).two_le
    have hp2' : (2 : ℝ) ≤ p := by exact_mod_cast hp2
    exact (one_le_div (by linarith)).mpr (by linarith)
  refine (Finset.prod_le_prod_of_subset_of_one_le₀ hsub
    (fun p hp ↦ zero_le_one.trans (h1le p (hsub hp))) (fun p hp _ ↦ h1le p hp)).trans ?_
  by_cases h2 : 2 ∈ h.primeFactors
  · rw [Finset.insert_eq_of_mem h2]
    have hnn : 0 ≤ ∏ p ∈ h.primeFactors, (p : ℝ) / ((p : ℝ) - 1) :=
      Finset.prod_nonneg fun p hp ↦ zero_le_one.trans (h1le p (Finset.mem_insert_of_mem hp))
    linarith
  · rw [Finset.prod_insert h2]
    norm_num

/-- Exact squarefree-divisor expansion $\frac{h}{\varphi(h)} = \sum_{d \mid h,\, \mu^2(d) = 1}
\frac{1}{\varphi(d)}$ for $h \ge 1$. -/
theorem div_totient_eq_sum_sqfree_inv_totient [DecidablePred (Squarefree : ℕ → Prop)]
    {h : ℕ} (hh : 1 ≤ h) :
    (h : ℝ) / h.totient = ∑ d ∈ h.divisors.filter Squarefree, 1 / (d.totient : ℝ) := by
  rw [Nat.div_totient_eq_prod_primeFactors (by omega : h ≠ 0)]
  have hfac : ∀ p ∈ h.primeFactors, (p : ℝ) / ((p : ℝ) - 1) = 1 + 1 / ((p : ℝ) - 1) :=
    fun p hp ↦ by
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      field_simp [show (p : ℝ) - 1 ≠ 0 by linarith]; ring
  rw [Finset.prod_congr rfl hfac, Finset.prod_one_add]
  have hinj : Set.InjOn (fun T : Finset ℕ ↦ ∏ p ∈ T, p) h.primeFactors.powerset :=
    fun T₁ hT₁ T₂ hT₂ heq ↦ by
      dsimp only at heq
      have h₁ : ∀ p ∈ T₁, p.Prime :=
        fun p hp ↦ Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hT₁ hp)
      have h₂ : ∀ p ∈ T₂, p.Prime :=
        fun p hp ↦ Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hT₂ hp)
      ext q; refine ⟨fun hq₁ ↦ ?_, fun hq₂ ↦ ?_⟩
      · obtain ⟨r, hr₂, hqr⟩ := ((h₁ q hq₁).prime.dvd_finsetProd_iff id).mp
          (heq ▸ Finset.dvd_prod_of_mem (fun p ↦ p) hq₁)
        exact (((h₂ r hr₂).dvd_iff_eq (h₁ q hq₁).ne_one).mp hqr).symm ▸ hr₂
      · obtain ⟨r, hr₁, hqr⟩ := ((h₂ q hq₂).prime.dvd_finsetProd_iff id).mp
          (heq.symm ▸ Finset.dvd_prod_of_mem (fun p ↦ p) hq₂)
        exact (((h₁ r hr₁).dvd_iff_eq (h₂ q hq₂).ne_one).mp hqr).symm ▸ hr₁
  have hterm : ∀ T ∈ h.primeFactors.powerset,
      (∏ p ∈ T, (1 / ((p : ℝ) - 1))) = 1 / ((∏ p ∈ T, p).totient : ℝ) := fun T hT ↦ by
    have hTp : ∀ p ∈ T, p.Prime :=
      fun p hp ↦ Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hT hp)
    rw [totient_prod_primes hTp, Nat.cast_prod, one_div, ← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun p hp ↦ by
      rw [one_div, Nat.cast_sub (hTp p hp).one_le, Nat.cast_one]
  have himg : h.primeFactors.powerset.image (fun T : Finset ℕ ↦ ∏ p ∈ T, p) =
      h.divisors.filter Squarefree := by
    ext d
    simp only [Finset.mem_image, Finset.mem_powerset, Finset.mem_filter, Nat.mem_divisors]
    refine ⟨fun ⟨T, hTS, hd_eq⟩ ↦ ?_, fun ⟨⟨hdh, _⟩, hsq⟩ ↦
      ⟨d.primeFactors, Nat.primeFactors_mono hdh (by omega),
        Nat.prod_primeFactors_of_squarefree hsq⟩⟩
    subst hd_eq
    exact ⟨⟨(Finset.prod_dvd_prod_of_subset _ _ id hTS).trans (Nat.prod_primeFactors_dvd h),
      by omega⟩, squarefree_prod_primes fun p hp ↦ Nat.prime_of_mem_primeFactors (hTS hp)⟩
  rw [Finset.sum_congr rfl hterm,
    ← Finset.sum_image (f := fun d : ℕ ↦ 1 / (d.totient : ℝ)) hinj, himg]

private lemma div_totient_le_two_mul_sqrt {d : ℕ} (hd : 1 ≤ d) :
    (d : ℝ) / d.totient ≤ 2 * Real.sqrt d := by
  classical
  rw [Nat.div_totient_eq_prod_primeFactors (by omega : d ≠ 0)]
  have hprod_le : (∏ p ∈ d.primeFactors, (p : ℝ)) ≤ d := by
    rw [← Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd hd (Nat.prod_primeFactors_dvd d)
  have hsqrt_prod : ∏ p ∈ d.primeFactors, Real.sqrt p ≤ Real.sqrt d := by
    have hsq_eq : (∏ p ∈ d.primeFactors, Real.sqrt p) =
        Real.sqrt (∏ p ∈ d.primeFactors, (p : ℝ)) := by
      induction d.primeFactors using Finset.induction_on with
      | empty => simp
      | insert q U hqU ih =>
        rw [Finset.prod_insert hqU, Finset.prod_insert hqU, ih,
          ← Real.sqrt_mul (Nat.cast_nonneg q)]
    rw [hsq_eq]
    exact Real.sqrt_le_sqrt hprod_le
  have hp_odd : ∀ p : ℕ, 3 ≤ p → (p : ℝ) / ((p : ℝ) - 1) ≤ Real.sqrt p := fun p hp3 ↦ by
    have hp3' : (3 : ℝ) ≤ p := by exact_mod_cast hp3
    have hsq : ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 ≤ (Real.sqrt p) ^ 2 := by
      rw [Real.sq_sqrt (by linarith), div_pow,
        div_le_iff₀ (sq_pos_of_pos (by linarith : (0 : ℝ) < (p : ℝ) - 1))]
      nlinarith
    exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Real.sqrt_nonneg p) hsq
  by_cases h2 : 2 ∈ d.primeFactors
  · rw [← Finset.insert_erase h2, Finset.prod_insert (Finset.notMem_erase 2 _)]
    have h2_val : (2 : ℝ) / ((2 : ℝ) - 1) ≤ 2 * Real.sqrt 2 := by
      have : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
      linarith
    have her : (∏ p ∈ d.primeFactors.erase 2, (p : ℝ) / ((p : ℝ) - 1)) ≤
        ∏ p ∈ d.primeFactors.erase 2, Real.sqrt p :=
      Finset.prod_le_prod₀ (fun p hp ↦ by
        have hp2 : (2 : ℝ) ≤ p := by
          exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2).two_le
        exact div_nonneg (by linarith) (by linarith))
        (fun p hp ↦ by
          obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hp
          have hpr := Nat.prime_of_mem_primeFactors hmem
          exact hp_odd p (by have := hpr.two_le; omega))
    calc ((2 : ℝ) / ((2 : ℝ) - 1)) *
          (∏ p ∈ d.primeFactors.erase 2, (p : ℝ) / ((p : ℝ) - 1))
        ≤ (2 * Real.sqrt 2) * (∏ p ∈ d.primeFactors.erase 2, Real.sqrt p) :=
          mul_le_mul h2_val her
            (Finset.prod_nonneg fun p hp ↦ by
              have hp2 : (2 : ℝ) ≤ p := by
                exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2).two_le
              exact div_nonneg (by linarith) (by linarith))
            (by positivity)
      _ = 2 * ∏ p ∈ insert 2 (d.primeFactors.erase 2), Real.sqrt p := by
          rw [Finset.prod_insert (Finset.notMem_erase 2 _), mul_assoc]; norm_num
      _ ≤ 2 * Real.sqrt d := by
          rw [Finset.insert_erase h2]
          exact mul_le_mul_of_nonneg_left hsqrt_prod two_pos.le
  · have hall : (∏ p ∈ d.primeFactors, (p : ℝ) / ((p : ℝ) - 1)) ≤
        ∏ p ∈ d.primeFactors, Real.sqrt p :=
      Finset.prod_le_prod₀ (fun p hp ↦ by
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
        exact div_nonneg (by linarith) (by linarith))
        (fun p hp ↦ by
          have hpr := Nat.prime_of_mem_primeFactors hp
          have hne : p ≠ 2 := fun heq ↦ h2 (heq ▸ hp)
          exact hp_odd p (by have := hpr.two_le; omega))
    exact hall.trans (hsqrt_prod.trans (by linarith [Real.sqrt_nonneg d]))

/-- Convergent partial-sum bound $\sum_{d=1}^N \frac{1}{d \varphi(d)} \le 6$. -/
theorem sum_Icc_inv_mul_totient_le (N : ℕ) :
    ∑ d ∈ Finset.Icc 1 N, 1 / ((d : ℝ) * d.totient) ≤ 6 := by
  calc ∑ d ∈ Finset.Icc 1 N, 1 / ((d : ℝ) * d.totient)
      ≤ ∑ d ∈ Finset.Icc 1 N, 2 * (1 / ((d : ℝ) * Real.sqrt d)) :=
        Finset.sum_le_sum fun d hd ↦ by
          have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
          have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
          have h1 := div_totient_le_two_mul_sqrt hd1
          rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.totient_pos.mpr hd1))] at h1
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
          calc (d : ℝ) * Real.sqrt d
              = Real.sqrt d * (d : ℝ) := mul_comm _ _
            _ ≤ Real.sqrt d * (2 * Real.sqrt d * (d.totient : ℝ)) :=
                mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
            _ = 2 * ((d : ℝ) * d.totient) := by
                rw [show Real.sqrt d * (2 * Real.sqrt d * (d.totient : ℝ)) =
                  2 * ((Real.sqrt d * Real.sqrt d) * d.totient) by ring,
                  Real.mul_self_sqrt hd_pos.le]
    _ = 2 * ∑ d ∈ Finset.Icc 1 N, 1 / ((d : ℝ) * Real.sqrt d) := (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * 3 := mul_le_mul_of_nonneg_left (Real.sum_Icc_one_inv_mul_sqrt_le N) two_pos.le
    _ = 6 := by norm_num

/-- Tail bound $\sum_{Z < d \le N} \frac{1}{d \varphi(d)} \le \frac{4}{\sqrt{Z}}$ for $Z \ge 1$. -/
theorem sum_Ioc_inv_mul_totient_le {Z N : ℕ} (hZ : 1 ≤ Z) :
    ∑ d ∈ Finset.Ioc Z N, 1 / ((d : ℝ) * d.totient) ≤ 4 / Real.sqrt Z := by
  have hstep_inv : ∀ d : ℕ, 2 ≤ d →
      1 / ((d : ℝ) * Real.sqrt d) ≤
        2 * (1 / Real.sqrt ((d - 1 : ℕ) : ℝ) - 1 / Real.sqrt d) := fun d hd2 ↦ by
    set a : ℝ := Real.sqrt ((d - 1 : ℕ) : ℝ)
    set b : ℝ := Real.sqrt d
    have ha_pos : 0 < a := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < d - 1))
    have hb_pos : 0 < b := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < d))
    have hab_le : a ≤ b := Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le d 1)
    have hsq_diff : b ^ 2 - a ^ 2 = 1 := by
      dsimp [a, b]
      rw [Real.sq_sqrt (Nat.cast_nonneg d), Real.sq_sqrt (Nat.cast_nonneg _),
        Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
      ring
    have hdiff : b - a = 1 / (b + a) := by
      rw [eq_div_iff (by positivity)]; nlinarith [hsq_diff]
    rw [div_sub_div _ _ ha_pos.ne' hb_pos.ne', one_mul, mul_one, hdiff,
      show (1 / (b + a)) / (a * b) = 1 / ((b + a) * a * b) by field_simp,
      mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hb2 : b ^ 2 = (d : ℝ) := Real.sq_sqrt (Nat.cast_nonneg d)
    have hab_mul : (b + a) * a ≤ 2 * b ^ 2 := by nlinarith [hab_le, ha_pos, hb_pos]
    calc 1 * ((b + a) * a * b) ≤ (2 * b ^ 2) * b := by
          rw [one_mul]; exact mul_le_mul_of_nonneg_right hab_mul hb_pos.le
      _ = 2 * ((d : ℝ) * Real.sqrt d) := by rw [hb2]; dsimp [b]; ring
  have htel : ∀ M : ℕ,
      ∑ d ∈ Finset.Ioc Z M, 1 / ((d : ℝ) * Real.sqrt d) ≤
        2 * (1 / Real.sqrt Z - 1 / Real.sqrt (max Z M : ℕ)) := fun M ↦ by
    induction M with
    | zero => simp [Nat.zero_le Z]
    | succ m ih =>
      rcases lt_or_ge m Z with hlt | hge
      · have heq : m + 1 ≤ Z := by omega
        rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty, Nat.max_eq_left heq, sub_self,
          mul_zero]
      · rw [Nat.max_eq_right hge] at ih
        rw [Finset.sum_Ioc_succ_top hge, Nat.max_eq_right (by omega : Z ≤ m + 1)]
        have hst := hstep_inv (m + 1) (by omega)
        simp only [Nat.add_sub_cancel] at hst
        linarith
  calc ∑ d ∈ Finset.Ioc Z N, 1 / ((d : ℝ) * d.totient)
      ≤ 2 * ∑ d ∈ Finset.Ioc Z N, 1 / ((d : ℝ) * Real.sqrt d) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun d hd ↦ ?_
        have hd1 : 1 ≤ d := by have := (Finset.mem_Ioc.mp hd).1; omega
        have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
        have h1 := div_totient_le_two_mul_sqrt hd1
        rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.totient_pos.mpr hd1))] at h1
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        calc (d : ℝ) * Real.sqrt d
            = Real.sqrt d * (d : ℝ) := mul_comm _ _
          _ ≤ Real.sqrt d * (2 * Real.sqrt d * (d.totient : ℝ)) :=
              mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
          _ = 2 * ((d : ℝ) * d.totient) := by
              rw [show Real.sqrt d * (2 * Real.sqrt d * (d.totient : ℝ)) =
                2 * ((Real.sqrt d * Real.sqrt d) * d.totient) by ring,
                Real.mul_self_sqrt hd_pos.le]
    _ ≤ 2 * (2 * (1 / Real.sqrt Z - 1 / Real.sqrt (max Z N : ℕ))) :=
        mul_le_mul_of_nonneg_left (htel N) two_pos.le
    _ ≤ 4 / Real.sqrt Z := by
        have hnn : 0 ≤ 1 / Real.sqrt (max Z N : ℕ) := by positivity
        linarith only [hnn, show 4 / Real.sqrt Z = 4 * (1 / Real.sqrt Z) by ring]

/-- Logarithmic upper bound $\sum_{1 \le d \le Z,\, \mu^2(d)=1} \frac{1}{\varphi(d)} \le
6 (\log Z + 1)$ for $Z \ge 1$. -/
theorem sum_sqfree_inv_totient_le [DecidablePred (Squarefree : ℕ → Prop)]
    {Z : ℕ} (hZ : 1 ≤ Z) :
    ∑ d ∈ (Finset.Icc 1 Z).filter Squarefree, 1 / (d.totient : ℝ) ≤
      6 * (Real.log (Z : ℝ) + 1) := by
  calc ∑ d ∈ (Finset.Icc 1 Z).filter Squarefree, 1 / (d.totient : ℝ)
      ≤ ∑ d ∈ Finset.Icc 1 Z, ∑ a ∈ d.divisors,
          (1 / ((a : ℝ) * a.totient)) * ((d / a : ℕ) : ℝ)⁻¹ := by
        refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ ↦ by positivity).trans (Finset.sum_le_sum fun d hd ↦ ?_)
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
        have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
        calc 1 / (d.totient : ℝ) = (1 / (d : ℝ)) * ((d : ℝ) / d.totient) := by
              field_simp [hd_pos.ne']
          _ = (1 / (d : ℝ)) * ∑ a ∈ d.divisors.filter Squarefree, 1 / (a.totient : ℝ) := by
              rw [div_totient_eq_sum_sqfree_inv_totient hd1]
          _ ≤ (1 / (d : ℝ)) * ∑ a ∈ d.divisors, 1 / (a.totient : ℝ) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity) (by positivity)
          _ = ∑ a ∈ d.divisors, (1 / ((a : ℝ) * a.totient)) * ((d / a : ℕ) : ℝ)⁻¹ := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun a ha ↦ ?_
              have hd_eq : (d : ℝ) = (a : ℝ) * ((d / a : ℕ) : ℝ) := by
                exact_mod_cast (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ha)).symm
              rw [hd_eq]; ring
    _ = ∑ a ∈ Finset.Icc 1 Z, ∑ b ∈ Finset.Icc 1 (Z / a),
          (1 / ((a : ℝ) * a.totient)) * (b : ℝ)⁻¹ :=
        Nat.sum_Icc_sum_divisors Z (fun a b ↦ (1 / ((a : ℝ) * a.totient)) * (b : ℝ)⁻¹)
    _ ≤ (∑ a ∈ Finset.Icc 1 Z, 1 / ((a : ℝ) * a.totient)) *
          (∑ b ∈ Finset.Icc 1 Z, (b : ℝ)⁻¹) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun a _ ↦ ?_
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.Icc_subset_Icc_right (Nat.div_le_self Z a)) fun _ _ _ ↦ by positivity)
          (by positivity)
    _ ≤ 6 * (Real.log (Z : ℝ) + 1) :=
        mul_le_mul (sum_Icc_inv_mul_totient_le Z) (Nat.sum_Icc_inv_le_log_add_one hZ)
          (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)

/-! ### First-power two-step prime-pair sieve on odd primes -/

private lemma odd_two_step_sol_prime {h p : ℕ} (hp : p.Prime) (_hp3 : 3 ≤ p) :
    Int.linearFormSolutionCount 2 (Fin.cons 1 (fun _ ↦ 1)) (Fin.cons 0 (fun _ ↦ (h : ℤ))) p =
      if p ∣ h then 1 else 2 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let a₂ : Fin 2 → ℤ := Fin.cons 1 (fun _ ↦ 1)
  let b₀ : Fin 2 → ℤ := Fin.cons 0 (fun _ ↦ (h : ℤ))
  change Int.linearFormSolutionCount 2 a₂ b₀ p = if p ∣ h then 1 else 2
  rw [Int.linearFormSolutionCount_eq_card_zmod]
  have hflt : (Finset.univ.filter fun x : ZMod p ↦
        ∏ i : Fin 2, ((a₂ i : ZMod p) * x + (b₀ i : ZMod p)) = 0) =
      Finset.univ.filter (fun x : ZMod p ↦ x = 0 ∨ x = -(h : ZMod p)) := by
    ext x
    simp only [a₂, b₀, Finset.mem_filter, Finset.mem_univ, true_and, Fin.prod_univ_two,
      Fin.cons_zero, Fin.cons_one, Int.cast_one, one_mul, Int.cast_zero, add_zero,
      Int.cast_natCast]
    refine ⟨fun hx ↦ ?_, ?_⟩
    · have hval : ((x.val * (x.val + h) : ℕ) : ZMod p) = 0 := by
        simpa [Nat.cast_mul, Nat.cast_add, ZMod.natCast_zmod_val] using hx
      have hdvd : p ∣ x.val * (x.val + h) := (ZMod.natCast_eq_zero_iff _ p).mp hval
      rcases hp.dvd_mul.mp hdvd with hx0 | hxh
      · exact Or.inl (by
          simpa [ZMod.natCast_zmod_val] using (ZMod.natCast_eq_zero_iff x.val p).mpr hx0)
      · refine Or.inr (eq_neg_of_add_eq_zero_left ?_)
        simpa [Nat.cast_add, ZMod.natCast_zmod_val] using
          (ZMod.natCast_eq_zero_iff (x.val + h) p).mpr hxh
    · rintro (rfl | rfl) <;> simp
  rw [hflt]
  by_cases hdvd : p ∣ h
  · rw [ite_eq_left_iff.mpr (fun h0 ↦ (h0 hdvd).elim)]
    have hz0 : (h : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff h p).mpr hdvd
    have heq : (Finset.univ.filter fun x : ZMod p ↦ x = 0 ∨ x = -(h : ZMod p)) = {0} := by
      ext x; simp [hz0]
    rw [heq, Finset.card_singleton]
  · rw [ite_eq_right_iff.mpr (fun h0 ↦ (hdvd h0).elim)]
    have hzne : (h : ZMod p) ≠ 0 := fun h0 ↦ hdvd ((ZMod.natCast_eq_zero_iff h p).mp h0)
    have hneg_ne : (0 : ZMod p) ≠ -(h : ZMod p) := Ne.symm (neg_ne_zero.mpr hzne)
    have heq : (Finset.univ.filter fun x : ZMod p ↦ x = 0 ∨ x = -(h : ZMod p)) =
        {0, -(h : ZMod p)} := by
      ext x; simp
    rw [heq, Finset.card_pair hneg_ne]

private lemma odd_two_step_sol_sqfree {h d : ℕ} (hd_sq : Squarefree d)
    (hd_odd : ∀ p ∈ d.primeFactors, 3 ≤ p) :
    Int.linearFormSolutionCount 2 (Fin.cons 1 (fun _ ↦ 1)) (Fin.cons 0 (fun _ ↦ (h : ℤ))) d =
      ∏ p ∈ d.primeFactors, (if p ∣ h then 1 else 2) := by
  classical
  let a₂ : Fin 2 → ℤ := Fin.cons 1 (fun _ ↦ 1)
  let b₀ : Fin 2 → ℤ := Fin.cons 0 (fun _ ↦ (h : ℤ))
  conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hd_sq]
  have hpf : ∀ p ∈ d.primeFactors, p.Prime ∧ 3 ≤ p :=
    fun p hp ↦ ⟨Nat.prime_of_mem_primeFactors hp, hd_odd p hp⟩
  clear hd_sq hd_odd
  generalize d.primeFactors = S at hpf ⊢
  induction S using Finset.induction_on with
  | empty => simp [Int.linearFormSolutionCount_one]
  | insert q U hqU ih =>
    have hq_mem : q ∈ insert q U := Finset.mem_insert_self q U
    have hU_sub : U ⊆ insert q U := Finset.subset_insert q U
    obtain ⟨hq_pr, hq3⟩ := hpf q hq_mem
    have hU : ∀ p ∈ U, p.Prime ∧ 3 ≤ p := fun p hp ↦ hpf p (hU_sub hp)
    have hcop : q.Coprime (∏ p ∈ U, p) := Nat.Coprime.prod_right fun p hp ↦
      hq_pr.coprime_iff_not_dvd.mpr fun hd ↦
        hqU ((((hU p hp).1.dvd_iff_eq hq_pr.ne_one).mp hd).symm ▸ hp)
    rw [Finset.prod_insert hqU, Finset.prod_insert hqU,
      Int.linearFormSolutionCount_mul_of_coprime 2 a₂ b₀ hcop, odd_two_step_sol_prime hq_pr hq3,
      ih hU]

private lemma prime_mem_of_dvd_prod_pow {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) (f : ℕ → ℕ)
    {p : ℕ} (hp : p.Prime) (hdvd : p ∣ ∏ q ∈ S, q ^ f q) : p ∈ S := by
  rcases (hp.prime.dvd_finsetProd_iff (fun q ↦ q ^ f q)).mp hdvd with ⟨q, hqS, hpq⟩
  exact (((hS q hqS).dvd_iff_eq hp.ne_one).mp (hp.dvd_of_dvd_pow hpq)).symm ▸ hqS

private lemma prime_pair_count_first_pow_le {P h : ℕ} (hP : 16 ≤ P) (hh : 1 ≤ h) :
    (((Finset.Ioc 0 (2 * P)).filter (fun p : ℕ ↦ p.Prime ∧ (p + h).Prime)).card : ℝ) ≤
      (2 : ℝ) ^ 18 * (((2 * h : ℕ) : ℝ) / (2 * h).totient) *
        ((P : ℝ) / (Real.log (2 * (P : ℝ))) ^ 2) := by
  classical
  set y : ℝ := 2 * (P : ℝ)
  have hy32 : (32 : ℝ) ≤ y := by dsimp [y]; exact_mod_cast (by omega : 32 ≤ 2 * P)
  have hy_pos : 0 < y := by linarith
  have hlogy_gt2 : (2 : ℝ) < Real.log y := by
    have h1 := Real.log_le_log (by positivity)
      (show (2 : ℝ) ^ (5 : ℕ) ≤ y by norm_num; linarith)
    rw [Real.log_pow] at h1; push_cast at h1; linarith [Real.log_two_gt_d9]
  have hlogy_pos : 0 < Real.log y := by linarith
  let E₀ : ℕ := 2 * h
  have hE₀_pos : 1 ≤ E₀ := by omega
  have hphi1 : 1 ≤ (E₀ : ℝ) / E₀.totient :=
    (one_le_div (by exact_mod_cast Nat.totient_pos.mpr hE₀_pos)).mpr
      (by exact_mod_cast Nat.totient_le E₀)
  let R : ℝ := y ^ (1 / 4 : ℝ)
  have hR2 : 2 ≤ R := by
    have h1 := Real.rpow_le_rpow (by positivity)
      (show (2 : ℝ) ^ (4 : ℕ) ≤ y by norm_num; linarith) (by positivity : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h1; norm_num at h1; exact h1
  let z : ℕ := ⌊R⌋₊
  have hz1 : 1 ≤ z := Nat.floor_pos.mpr (by linarith)
  have hz_le_R : (z : ℝ) ≤ R := Nat.floor_le (by positivity)
  let z₀ : ℕ := ⌊Real.sqrt z⌋₊
  have hz₀_sq : z₀ * z₀ ≤ z := by
    have hm : (z₀ : ℝ) * z₀ ≤ Real.sqrt z * Real.sqrt z :=
      mul_le_mul (Nat.floor_le (Real.sqrt_nonneg z)) (Nat.floor_le (Real.sqrt_nonneg z))
        (Nat.cast_nonneg z₀) (Real.sqrt_nonneg z)
    rw [Real.mul_self_sqrt (Nat.cast_nonneg z)] at hm
    exact_mod_cast hm
  have hlog_z₀ : Real.log y / 8 ≤ Real.log ((z₀ : ℝ) + 1) := by
    have hm := _root_.mul_self_lt_mul_self (Real.sqrt_nonneg z)
      (Nat.lt_floor_add_one (Real.sqrt z))
    rw [Real.mul_self_sqrt (Nat.cast_nonneg z), ← sq] at hm
    have hz_lt_sq : z < (z₀ + 1) ^ 2 := by exact_mod_cast hm
    have hz1_le : (z : ℝ) + 1 ≤ ((z₀ : ℝ) + 1) ^ 2 := by exact_mod_cast hz_lt_sq
    have hlog_R := Real.log_lt_log (by positivity) ((Nat.lt_floor_add_one R).trans_le hz1_le)
    dsimp only [R] at hlog_R; rw [Real.log_rpow hy_pos, Real.log_pow, Nat.cast_ofNat] at hlog_R
    linarith only [hlog_R]
  let S_odd : Finset ℕ := (Finset.Icc 3 z).filter Nat.Prime
  let P_s : ℕ := ∏ p ∈ S_odd, p
  have hP_sq : Squarefree P_s := squarefree_prod_primes fun _ hp ↦ (Finset.mem_filter.mp hp).2
  have hp_mem_S : ∀ {p : ℕ}, p.Prime → p ∣ P_s → p ∈ S_odd := fun {p} hp hpP ↦ by
    obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff id).mp hpP
    exact (((Finset.mem_filter.mp hq).2.dvd_iff_eq hp.ne_one).mp hpq).symm ▸ hq
  let a₂ : Fin 2 → ℤ := Fin.cons 1 (fun _ ↦ 1)
  let b₀ : Fin 2 → ℤ := Fin.cons 0 (fun _ ↦ (h : ℤ))
  have hpos_s : ∀ p : ℕ, p.Prime → p ∣ P_s → 0 < Int.linearFormSolutionCount 2 a₂ b₀ p :=
    fun p hp hpP ↦ by
      have hmem := hp_mem_S hp hpP
      rw [odd_two_step_sol_prime hp (Finset.mem_Icc.mp (Finset.mem_filter.mp hmem).1).1]
      split_ifs <;> omega
  have hlt_s : ∀ p : ℕ, p.Prime → p ∣ P_s → Int.linearFormSolutionCount 2 a₂ b₀ p < p :=
    fun p hp hpP ↦ by
      have hmem := hp_mem_S hp hpP
      have hp3 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmem).1).1
      rw [odd_two_step_sol_prime hp hp3]
      split_ifs <;> omega
  let s_all := Int.linearFormsBoundingSieve 2 a₂ b₀ y P_s hP_sq hpos_s hlt_s
  have hS_pos : 0 < s_all.selbergSum z := lt_of_lt_of_le zero_lt_one (s_all.one_le_selbergSum hz1)
  have hsel_terms : ∀ {l : ℕ}, l ∣ P_s →
      s_all.selbergTerms l =
        ∏ p ∈ l.primeFactors,
          (if p ∣ h then (1 / (p : ℝ)) * (1 - 1 / (p : ℝ))⁻¹
            else (2 / (p : ℝ)) * (1 - 2 / (p : ℝ))⁻¹) := fun {l} hl ↦ by
    have hl_sq : Squarefree l := hP_sq.squarefree_of_dvd hl
    have hl_odd : ∀ p ∈ l.primeFactors, 3 ≤ p := fun p hp ↦
      (Finset.mem_Icc.mp (Finset.mem_filter.mp
        (hp_mem_S (Nat.prime_of_mem_primeFactors hp)
          ((Nat.dvd_of_mem_primeFactors hp).trans hl))).1).1
    rw [BoundingSieve.selbergTerms_apply, Int.linearFormsBoundingSieve_nu, Int.linearFormNu_apply,
      ite_eq_right_iff.mpr (hl_sq.ne_zero · |>.elim), odd_two_step_sol_sqfree hl_sq hl_odd,
      Nat.cast_prod, show (l : ℝ) = ∏ p ∈ l.primeFactors, (p : ℝ) by
        simpa [Nat.cast_prod] using
          (congrArg (Nat.cast : ℕ → ℝ) (Nat.prod_primeFactors_of_squarefree hl_sq)).symm,
      ← Finset.prod_div_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hpr := Nat.prime_of_mem_primeFactors hp
    rw [Int.linearFormNu_apply, ite_eq_right_iff.mpr (hpr.ne_zero · |>.elim),
      odd_two_step_sol_prime hpr (hl_odd p hp)]
    split_ifs <;> simp
  have hS₂_lb : Real.log ((z₀ : ℝ) + 1) ≤
      ((E₀ : ℝ) / E₀.totient) *
        ∑ d₂ ∈ (Finset.Icc 1 z₀).filter (·.Coprime E₀), (d₂ : ℝ)⁻¹ := by
    let U_E := (Finset.Icc 1 z₀).filter (fun u : ℕ ↦ u.primeFactors ⊆ E₀.primeFactors)
    let S₂ := (Finset.Icc 1 z₀).filter (·.Coprime E₀)
    have hsub_n : Finset.Icc 1 z₀ ⊆ (U_E ×ˢ S₂).image (fun p : ℕ × ℕ ↦ p.1 * p.2) :=
      fun n hn ↦ by
        obtain ⟨hn1, hnz⟩ := Finset.mem_Icc.mp hn
        have hn0 : n ≠ 0 := by omega
        let u : ℕ := ∏ p ∈ n.primeFactors ∩ E₀.primeFactors, p ^ n.factorization p
        let d₂ : ℕ := ∏ p ∈ n.primeFactors \ E₀.primeFactors, p ^ n.factorization p
        have hud : u * d₂ = n := by
          dsimp [u, d₂]
          rw [mul_comm, ← Finset.prod_union (Finset.disjoint_sdiff_inter _ _),
            Finset.sdiff_union_inter]
          simpa [Finsupp.prod, Nat.support_factorization] using
            Nat.prod_factorization_pow_eq_self hn0
        have hu1 : 1 ≤ u := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hud; omega
        have hd1 : 1 ≤ d₂ := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hud; omega
        have hu_pf : u.primeFactors ⊆ E₀.primeFactors := fun p hp ↦ (Finset.mem_inter.mp
          (prime_mem_of_dvd_prod_pow
            (fun _ hq ↦ Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hq).1)
            n.factorization (Nat.prime_of_mem_primeFactors hp)
            (Nat.dvd_of_mem_primeFactors hp))).2
        have hd_cop : d₂.Coprime E₀ := Nat.Coprime.prod_left fun p hp ↦ by
          obtain ⟨hpn, hpE⟩ := Finset.mem_sdiff.mp hp
          have hpr := Nat.prime_of_mem_primeFactors hpn
          exact (hpr.coprime_iff_not_dvd.mpr fun hd ↦
            hpE (Nat.mem_primeFactors.mpr ⟨hpr, hd, by omega⟩)).pow_left _
        exact Finset.mem_image.mpr ⟨(u, d₂), Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
            ⟨hu1, (Nat.le_mul_of_pos_right u hd1).trans (hud ▸ hnz)⟩, hu_pf⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
            ⟨hd1, (Nat.le_mul_of_pos_left d₂ hu1).trans (hud ▸ hnz)⟩, hd_cop⟩⟩, hud⟩
    calc Real.log ((z₀ : ℝ) + 1)
        ≤ ∑ n ∈ Finset.Icc 1 z₀, (n : ℝ)⁻¹ := Nat.log_one_add_le_sum_Icc_inv z₀
      _ ≤ ∑ x ∈ U_E ×ˢ S₂, ((x.1 * x.2 : ℕ) : ℝ)⁻¹ :=
          (Finset.sum_le_sum_of_subset_of_nonneg hsub_n fun _ _ _ ↦ by positivity).trans
            (Finset.sum_image_le_of_nonneg fun _ _ ↦ by positivity)
      _ = (∑ u ∈ U_E, (u : ℝ)⁻¹) * (∑ d₂ ∈ S₂, (d₂ : ℝ)⁻¹) := by
          rw [Finset.sum_product, Finset.sum_mul]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun d₂ _ ↦ by push_cast; rw [mul_inv]
      _ ≤ ((E₀ : ℝ) / E₀.totient) * (∑ d₂ ∈ S₂, (d₂ : ℝ)⁻¹) := by
          refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ ↦ by positivity)
          refine (Finset.sum_inv_primeFactors_subset_le
            (fun p hp ↦ Nat.prime_of_mem_primeFactors hp) z₀).trans_eq ?_
          rw [Nat.div_totient_eq_prod_primeFactors (by omega : E₀ ≠ 0)]
          refine Finset.prod_congr rfl fun p hp ↦ ?_
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
          field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]
  have hprod_sel : (∑ d₁ ∈ Finset.Icc 1 z₀, (d₁ : ℝ)⁻¹) *
        (∑ d₂ ∈ (Finset.Icc 1 z₀).filter (·.Coprime E₀), (d₂ : ℝ)⁻¹) ≤
      2 * s_all.selbergSum z := by
    let S₁ := Finset.Icc 1 z₀
    let S₂ := (Finset.Icc 1 z₀).filter (·.Coprime E₀)
    let L_odd : ℕ → ℕ := fun m ↦ ∏ p ∈ m.primeFactors.filter (3 ≤ ·), p
    have hpair_prod : (∑ d₁ ∈ S₁, (d₁ : ℝ)⁻¹) * (∑ d₂ ∈ S₂, (d₂ : ℝ)⁻¹) =
        ∑ x ∈ S₁ ×ˢ S₂, ((x.1 * x.2 : ℕ) : ℝ)⁻¹ := by
      rw [Finset.sum_product, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun d₂ _ ↦ by push_cast; rw [mul_inv]
    rw [hpair_prod]
    have hmaps : ∀ x ∈ S₁ ×ˢ S₂, L_odd (x.1 * x.2) ∈ P_s.divisors.filter (· ≤ z) :=
      fun x hx ↦ by
        obtain ⟨hx₁, hx₂⟩ := Finset.mem_product.mp hx
        obtain ⟨hd₁_1, hd₁_z⟩ := Finset.mem_Icc.mp hx₁
        obtain ⟨hd₂_1, hd₂_z⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hx₂).1
        have hm1 : 1 ≤ x.1 * x.2 := Nat.mul_pos hd₁_1 hd₂_1
        have hmz : x.1 * x.2 ≤ z := (Nat.mul_le_mul hd₁_z hd₂_z).trans hz₀_sq
        have hL_dvd_m : L_odd (x.1 * x.2) ∣ x.1 * x.2 :=
          (Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _)).trans
            (Nat.prod_primeFactors_dvd _)
        have hsub_S : (x.1 * x.2).primeFactors.filter (3 ≤ ·) ⊆ S_odd := fun p hp ↦ by
          obtain ⟨hpm, hp3⟩ := Finset.mem_filter.mp hp
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
            ⟨hp3, (Nat.le_of_dvd hm1 (Nat.dvd_of_mem_primeFactors hpm)).trans hmz⟩,
            Nat.prime_of_mem_primeFactors hpm⟩
        exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
          ⟨Finset.prod_dvd_prod_of_subset _ _ id hsub_S, hP_sq.ne_zero⟩,
          (Nat.le_of_dvd hm1 hL_dvd_m).trans hmz⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, BoundingSieve.selbergSum_def,
      Int.linearFormsBoundingSieve_prodPrimes, Finset.mul_sum]
    refine Finset.sum_le_sum fun l hl ↦ ?_
    have hl_dvd : l ∣ P_s := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hl).1
    have hl_odd : ∀ p ∈ l.primeFactors, p.Prime ∧ 3 ≤ p := fun p hp ↦
      ⟨Nat.prime_of_mem_primeFactors hp, (Finset.mem_Icc.mp (Finset.mem_filter.mp
        (hp_mem_S (Nat.prime_of_mem_primeFactors hp)
          ((Nat.dvd_of_mem_primeFactors hp).trans hl_dvd))).1).1⟩
    let T₁ := l.primeFactors.filter (· ∣ h)
    let T₂ := l.primeFactors.filter (¬ · ∣ h)
    have hT_part : l.primeFactors = T₁ ∪ T₂ := by
      ext p; simp only [T₁, T₂, Finset.mem_filter, Finset.mem_union]; tauto
    have hT_disj : Disjoint T₁ T₂ := Finset.disjoint_left.mpr fun _ h1 h2 ↦
      (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    let l₁ := ∏ p ∈ T₁, p
    let l₂ := ∏ p ∈ T₂, p
    let W₁ := (Finset.Icc 1 z).filter (fun w : ℕ ↦ w.primeFactors ⊆ T₁)
    let W₂ := (Finset.Icc 1 z).filter (fun w : ℕ ↦ w.primeFactors ⊆ T₂)
    let B := Finset.range (z + 1) ×ˢ W₁ ×ˢ W₂
    let fib := (S₁ ×ˢ S₂).filter (fun x ↦ L_odd (x.1 * x.2) = l)
    let G : ℕ × ℕ → (ℕ × ℕ × ℕ) × ℕ := fun x ↦
      let m := x.1 * x.2
      (((m.factorization 2, (∏ p ∈ T₁, p ^ m.factorization p) / l₁,
          (∏ p ∈ T₂, p ^ m.factorization p) / l₂)), x.2)
    let f_wt : (ℕ × ℕ × ℕ) × ℕ → ℝ := fun y ↦
      (((2 ^ y.1.1 * (l₁ * y.1.2.1) * (l₂ * y.1.2.2) : ℕ) : ℝ))⁻¹
    have hfib_prop : ∀ x ∈ fib,
        2 ^ (x.1 * x.2).factorization 2 *
          (l₁ * ((∏ p ∈ T₁, p ^ (x.1 * x.2).factorization p) / l₁)) *
          (l₂ * ((∏ p ∈ T₂, p ^ (x.1 * x.2).factorization p) / l₂)) = x.1 * x.2 ∧
        G x ∈ B.biUnion (fun b ↦ (l₂ * b.2.2).divisors.image (fun d₂ ↦ (b, d₂))) := by
      intro x hx
      obtain ⟨hx_prod, hLx⟩ := Finset.mem_filter.mp hx
      obtain ⟨hx₁, hx₂⟩ := Finset.mem_product.mp hx_prod
      obtain ⟨hd₁_1, hd₁_z⟩ := Finset.mem_Icc.mp hx₁
      have hx₂_flt := Finset.mem_filter.mp hx₂
      obtain ⟨hd₂_1, hd₂_z⟩ := Finset.mem_Icc.mp hx₂_flt.1
      have hd₂_cop : x.2.Coprime E₀ := hx₂_flt.2
      set m := x.1 * x.2
      have hm1 : 1 ≤ m := Nat.mul_pos hd₁_1 hd₂_1
      have hmz : m ≤ z := (Nat.mul_le_mul hd₁_z hd₂_z).trans hz₀_sq
      have hm0 : m ≠ 0 := by omega
      have hodd_pf : m.primeFactors.filter (3 ≤ ·) = l.primeFactors := by
        have hsq_m : Squarefree (L_odd m) := squarefree_prod_primes
          fun p hp ↦ Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
        have hpf_eq : (L_odd m).primeFactors = m.primeFactors.filter (3 ≤ ·) := by
          ext p
          refine ⟨fun hp ↦ ?_, fun hp ↦ Nat.mem_primeFactors.mpr
            ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1,
             Finset.dvd_prod_of_mem id hp, hsq_m.ne_zero⟩⟩
          obtain ⟨q, hq, hpq⟩ :=
            ((Nat.prime_of_mem_primeFactors hp).prime.dvd_finsetProd_iff id).mp
              (Nat.dvd_of_mem_primeFactors hp)
          exact (((Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).dvd_iff_eq
            (Nat.prime_of_mem_primeFactors hp).ne_one).mp hpq).symm ▸ hq
        rw [← hpf_eq, hLx]
      have hl₁_dvd : l₁ ∣ ∏ p ∈ T₁, p ^ m.factorization p :=
        Finset.prod_dvd_prod_of_dvd id (fun p ↦ p ^ m.factorization p) fun p hp ↦ by
          have hpl : p ∈ l.primeFactors := Finset.filter_subset _ _ hp
          rw [← hodd_pf] at hpl
          have hpm := (Finset.mem_filter.mp hpl).1
          exact dvd_pow_self p ((Nat.prime_of_mem_primeFactors hpm).factorization_pos_of_dvd
            hm0 (Nat.dvd_of_mem_primeFactors hpm)).ne'
      have hl₂_dvd : l₂ ∣ ∏ p ∈ T₂, p ^ m.factorization p :=
        Finset.prod_dvd_prod_of_dvd id (fun p ↦ p ^ m.factorization p) fun p hp ↦ by
          have hpl : p ∈ l.primeFactors := Finset.filter_subset _ _ hp
          rw [← hodd_pf] at hpl
          have hpm := (Finset.mem_filter.mp hpl).1
          exact dvd_pow_self p ((Nat.prime_of_mem_primeFactors hpm).factorization_pos_of_dvd
            hm0 (Nat.dvd_of_mem_primeFactors hpm)).ne'
      set v₁ := ∏ p ∈ T₁, p ^ m.factorization p
      set v₂ := ∏ p ∈ T₂, p ^ m.factorization p
      have hv₁_eq : l₁ * (v₁ / l₁) = v₁ := Nat.mul_div_cancel' hl₁_dvd
      have hv₂_eq : l₂ * (v₂ / l₂) = v₂ := Nat.mul_div_cancel' hl₂_dvd
      have hm_decomp : 2 ^ m.factorization 2 * v₁ * v₂ = m := by
        have hv₁₂ : v₁ * v₂ = ∏ p ∈ m.primeFactors.filter (3 ≤ ·), p ^ m.factorization p := by
          rw [hodd_pf, hT_part, Finset.prod_union hT_disj]
        rw [mul_assoc, hv₁₂]
        by_cases h2m : 2 ∈ m.primeFactors
        · have hunion : insert 2 (m.primeFactors.filter (3 ≤ ·)) = m.primeFactors := by
            ext p; simp only [Finset.mem_insert, Finset.mem_filter]
            refine ⟨fun h ↦ h.elim (fun hp2 ↦ hp2 ▸ h2m) (·.1), fun hpm ↦ ?_⟩
            have hp2 := (Nat.prime_of_mem_primeFactors hpm).two_le
            by_cases hp_eq : p = 2
            · exact Or.inl hp_eq
            · exact Or.inr ⟨hpm, by omega⟩
          rw [(Finset.prod_insert (f := fun p : ℕ ↦ p ^ m.factorization p)
            (by simp : 2 ∉ m.primeFactors.filter (3 ≤ ·))).symm, hunion]
          simpa [Finsupp.prod, Nat.support_factorization] using
            Nat.prod_factorization_pow_eq_self hm0
        · have hf2 : m.factorization 2 = 0 := by
            rwa [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at h2m
          have hflt_eq : m.primeFactors.filter (3 ≤ ·) = m.primeFactors := by
            ext p; simp only [Finset.mem_filter, and_iff_left_iff_imp]; intro hpm
            have hp2 := (Nat.prime_of_mem_primeFactors hpm).two_le
            have hne : p ≠ 2 := fun heq ↦ h2m (heq ▸ hpm); omega
          rw [hf2, pow_zero, one_mul, hflt_eq]
          simpa [Finsupp.prod, Nat.support_factorization] using
            Nat.prod_factorization_pow_eq_self hm0
      have ha_le : m.factorization 2 < z + 1 := by
        have hlt := Nat.lt_pow_self (by decide : 1 < 2) (n := m.factorization 2)
        have hle := (Nat.le_of_dvd hm1 (Nat.ordProj_dvd m 2)).trans hmz
        omega
      have hv₁_pos : 1 ≤ v₁ := Nat.pos_of_ne_zero fun h0 ↦ by
        rw [h0, mul_zero, zero_mul] at hm_decomp; omega
      have hv₂_pos : 1 ≤ v₂ := Nat.pos_of_ne_zero fun h0 ↦ by
        rw [h0, mul_zero] at hm_decomp; omega
      have hw₁_mem : v₁ / l₁ ∈ W₁ := Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hv₁_eq; omega,
          (Nat.div_le_self v₁ l₁).trans
            ((Nat.le_mul_of_pos_left v₁ (one_le_pow₀ (by decide : (1 : ℕ) ≤ 2))).trans
              ((Nat.le_mul_of_pos_right _ hv₂_pos).trans (hm_decomp ▸ hmz)))⟩,
         fun p hp ↦ prime_mem_of_dvd_prod_pow
          (fun q hq ↦ (hl_odd q (Finset.filter_subset _ _ hq)).1) m.factorization
          (Nat.prime_of_mem_primeFactors hp)
          ((Nat.dvd_of_mem_primeFactors hp).trans (Nat.div_dvd_of_dvd hl₁_dvd))⟩
      have hw₂_mem : v₂ / l₂ ∈ W₂ := Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hv₂_eq; omega,
          (Nat.div_le_self v₂ l₂).trans ((Nat.le_mul_of_pos_left v₂
            (Nat.mul_pos (one_le_pow₀ (by decide : (1 : ℕ) ≤ 2)) hv₁_pos)).trans
              (hm_decomp ▸ hmz))⟩,
         fun p hp ↦ prime_mem_of_dvd_prod_pow
          (fun q hq ↦ (hl_odd q (Finset.filter_subset _ _ hq)).1) m.factorization
          (Nat.prime_of_mem_primeFactors hp)
          ((Nat.dvd_of_mem_primeFactors hp).trans (Nat.div_dvd_of_dvd hl₂_dvd))⟩
      have hd₂_dvd : x.2 ∣ v₂ := by
        have hcop_2v₁ : x.2.Coprime (2 ^ m.factorization 2 * v₁) :=
          Nat.Coprime.mul_right ((hd₂_cop.of_dvd_right (dvd_mul_right 2 h)).pow_right _)
            (Nat.Coprime.prod_right fun p hp ↦
              (hd₂_cop.of_dvd_right
                ((Finset.mem_filter.mp hp).2.trans (dvd_mul_left h 2))).pow_right _)
        have hdvd_m : x.2 ∣ (2 ^ m.factorization 2 * v₁) * v₂ := by
          rw [hm_decomp]; exact dvd_mul_left x.2 x.1
        exact hcop_2v₁.dvd_of_dvd_mul_left hdvd_m
      refine ⟨by rw [hv₁_eq, hv₂_eq, hm_decomp], Finset.mem_biUnion.mpr
        ⟨(m.factorization 2, v₁ / l₁, v₂ / l₂),
         Finset.mem_product.mpr ⟨Finset.mem_range.mpr ha_le,
           Finset.mem_product.mpr ⟨hw₁_mem, hw₂_mem⟩⟩,
         Finset.mem_image.mpr ⟨x.2, Nat.mem_divisors.mpr
           ⟨hv₂_eq.symm ▸ hd₂_dvd, by rw [hv₂_eq]; omega⟩, rfl⟩⟩⟩
    have hinj_G : Set.InjOn G fib := fun x hx y hy hxy ↦ by
      have hx_eq := (hfib_prop x hx).1
      have hy_eq := (hfib_prop y hy).1
      have hd₂_eq : x.2 = y.2 := by simpa [G] using congrArg Prod.snd hxy
      have hb_eq : (G x).1 = (G y).1 := congrArg Prod.fst hxy
      have hm_eq : x.1 * x.2 = y.1 * y.2 := by
        rw [← hx_eq, ← hy_eq]
        change 2 ^ (G x).1.1 * (l₁ * (G x).1.2.1) * (l₂ * (G x).1.2.2) =
          2 ^ (G y).1.1 * (l₁ * (G y).1.2.1) * (l₂ * (G y).1.2.2)
        rw [hb_eq]
      have hy₂_pos : 0 < y.2 := (Finset.mem_Icc.mp
        (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hy).1).2).1).1
      exact Prod.ext (Nat.eq_of_mul_eq_mul_right hy₂_pos (hd₂_eq ▸ hm_eq)) hd₂_eq
    have hfib_sum : ∑ x ∈ fib, ((x.1 * x.2 : ℕ) : ℝ)⁻¹ ≤
        (∑ a ∈ Finset.range (z + 1), ((2 : ℝ) ^ a)⁻¹) *
          (∑ w₁ ∈ W₁, ((l₁ * w₁ : ℕ) : ℝ)⁻¹) *
          (∑ w₂ ∈ W₂, ((l₂ * w₂).divisors.card : ℝ) / ((l₂ * w₂ : ℕ) : ℝ)) := by
      calc ∑ x ∈ fib, ((x.1 * x.2 : ℕ) : ℝ)⁻¹
          = ∑ x ∈ fib, f_wt (G x) := Finset.sum_congr rfl fun x hx ↦ by
              dsimp [f_wt, G]; rw [(hfib_prop x hx).1]
        _ = ∑ y ∈ fib.image G, f_wt y := (Finset.sum_image hinj_G).symm
        _ ≤ ∑ y ∈ B.biUnion (fun b ↦ (l₂ * b.2.2).divisors.image (fun d₂ ↦ (b, d₂))),
              f_wt y :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun y hy ↦ by
                obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy; exact (hfib_prop x hx).2)
              (fun _ _ _ ↦ by dsimp [f_wt]; positivity)
        _ ≤ ∑ b ∈ B, ∑ y ∈ (l₂ * b.2.2).divisors.image (fun d₂ ↦ (b, d₂)), f_wt y :=
            sum_biUnion_le_of_nonneg B _ f_wt (fun _ ↦ by dsimp [f_wt]; positivity)
        _ ≤ ∑ b ∈ B, ∑ _d₂ ∈ (l₂ * b.2.2).divisors,
              (((2 ^ b.1 * (l₁ * b.2.1) * (l₂ * b.2.2) : ℕ) : ℝ))⁻¹ :=
            Finset.sum_le_sum fun b _ ↦ Finset.sum_image_le_of_nonneg fun _ _ ↦ by positivity
        _ = ∑ b ∈ B, (((2 : ℝ) ^ b.1)⁻¹ * ((l₁ * b.2.1 : ℕ) : ℝ)⁻¹) *
              (((l₂ * b.2.2).divisors.card : ℝ) / ((l₂ * b.2.2 : ℕ) : ℝ)) :=
            Finset.sum_congr rfl fun b _ ↦ by
              rw [Finset.sum_const, nsmul_eq_mul]; push_cast; ring
        _ = (∑ a ∈ Finset.range (z + 1), ((2 : ℝ) ^ a)⁻¹) *
              (∑ w₁ ∈ W₁, ((l₁ * w₁ : ℕ) : ℝ)⁻¹) *
              (∑ w₂ ∈ W₂, ((l₂ * w₂).divisors.card : ℝ) / ((l₂ * w₂ : ℕ) : ℝ)) := by
            dsimp [B]
            rw [Finset.sum_product, Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.sum_product, Finset.mul_sum]
            have hinner : ∀ w₁ : ℕ,
                ∑ w₂ ∈ W₂, (((2 : ℝ) ^ a)⁻¹ * ((l₁ * w₁ : ℕ) : ℝ)⁻¹) *
                    (((l₂ * w₂).divisors.card : ℝ) / ((l₂ * w₂ : ℕ) : ℝ)) =
                  (((2 : ℝ) ^ a)⁻¹ * ((l₁ * w₁ : ℕ) : ℝ)⁻¹) *
                    ∑ w₂ ∈ W₂, ((l₂ * w₂).divisors.card : ℝ) / ((l₂ * w₂ : ℕ) : ℝ) :=
              fun w₁ ↦ (Finset.mul_sum W₂ _ _).symm
            simp_rw [hinner, ← Finset.sum_mul, ← Finset.mul_sum]
    have h2_geom : ∑ a ∈ Finset.range (z + 1), ((2 : ℝ) ^ a)⁻¹ ≤ 2 := by
      simp_rw [← inv_pow]
      rw [geom_sum_eq (by norm_num),
        show ((2 : ℝ)⁻¹ ^ (z + 1) - 1) / ((2 : ℝ)⁻¹ - 1) =
          2 * (1 - (2 : ℝ)⁻¹ ^ (z + 1)) by ring]
      have : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (z + 1) := by positivity
      linarith
    have hW₁_bd : ∑ w₁ ∈ W₁, ((l₁ * w₁ : ℕ) : ℝ)⁻¹ ≤
        ∏ p ∈ T₁, ((1 / (p : ℝ)) * (1 - 1 / (p : ℝ))⁻¹) := by
      have h1 : ∑ w₁ ∈ W₁, ((l₁ * w₁ : ℕ) : ℝ)⁻¹ = (l₁ : ℝ)⁻¹ * ∑ w₁ ∈ W₁, (w₁ : ℝ)⁻¹ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; rw [mul_inv]
      rw [h1]
      refine (mul_le_mul_of_nonneg_left
        (Finset.sum_inv_primeFactors_subset_le
          (fun p hp ↦ (hl_odd p (Finset.filter_subset _ _ hp)).1) z)
          (by positivity)).trans_eq ?_
      dsimp [l₁]
      rw [Nat.cast_prod, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
      simp [one_div]
    have hW₂_bd : ∑ w₂ ∈ W₂, ((l₂ * w₂).divisors.card : ℝ) / ((l₂ * w₂ : ℕ) : ℝ) ≤
        ∏ p ∈ T₂, ((2 / (p : ℝ)) * (1 - 2 / (p : ℝ))⁻¹) :=
      Nat.sum_divisors_card_div_mul_primeFactors_subset_le
        (fun p hp ↦ hl_odd p (Finset.filter_subset _ _ hp)) z
    refine hfib_sum.trans ?_
    rw [hsel_terms hl_dvd, hT_part, Finset.prod_union hT_disj]
    have hT₁_eq : (∏ p ∈ T₁, (if p ∣ h then (1 / (p : ℝ)) * (1 - 1 / (p : ℝ))⁻¹
          else (2 / (p : ℝ)) * (1 - 2 / (p : ℝ))⁻¹)) =
        ∏ p ∈ T₁, ((1 / (p : ℝ)) * (1 - 1 / (p : ℝ))⁻¹) :=
      Finset.prod_congr rfl fun p hp ↦
        ite_eq_left_iff.mpr fun h0 ↦ (h0 (Finset.mem_filter.mp hp).2).elim
    have hT₂_eq : (∏ p ∈ T₂, (if p ∣ h then (1 / (p : ℝ)) * (1 - 1 / (p : ℝ))⁻¹
          else (2 / (p : ℝ)) * (1 - 2 / (p : ℝ))⁻¹)) =
        ∏ p ∈ T₂, ((2 / (p : ℝ)) * (1 - 2 / (p : ℝ))⁻¹) :=
      Finset.prod_congr rfl fun p hp ↦
        ite_eq_right_iff.mpr fun h0 ↦ ((Finset.mem_filter.mp hp).2 h0).elim
    rw [hT₁_eq, hT₂_eq]
    calc (∑ a ∈ Finset.range (z + 1), ((2 : ℝ) ^ a)⁻¹) *
          (∑ w₁ ∈ W₁, ((l₁ * w₁ : ℕ) : ℝ)⁻¹) *
          (∑ w₂ ∈ W₂, ((l₂ * w₂).divisors.card : ℝ) / ((l₂ * w₂ : ℕ) : ℝ))
        ≤ 2 * (∏ p ∈ T₁, ((1 / (p : ℝ)) * (1 - 1 / (p : ℝ))⁻¹)) *
            (∏ p ∈ T₂, ((2 / (p : ℝ)) * (1 - 2 / (p : ℝ))⁻¹)) :=
          mul_le_mul
            (mul_le_mul h2_geom hW₁_bd
              (Finset.sum_nonneg fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)) two_pos.le)
            hW₂_bd
            (Finset.sum_nonneg fun _ _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
            (mul_nonneg two_pos.le (Finset.prod_nonneg fun p hp ↦ by
              have hp3 : (3 : ℝ) ≤ p := by
                exact_mod_cast (hl_odd p (Finset.filter_subset _ _ hp)).2
              exact mul_nonneg (by positivity) (inv_nonneg.mpr (by
                have : 1 / (p : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
                linarith))))
      _ = 2 * ((∏ p ∈ T₁, ((1 / (p : ℝ)) * (1 - 1 / (p : ℝ))⁻¹)) *
            (∏ p ∈ T₂, ((2 / (p : ℝ)) * (1 - 2 / (p : ℝ))⁻¹))) := mul_assoc _ _ _
  have hsel_lb : (Real.log ((z₀ : ℝ) + 1)) ^ 2 ≤
      2 * ((E₀ : ℝ) / E₀.totient) * s_all.selbergSum z := by
    have hS₁_lb := Nat.log_one_add_le_sum_Icc_inv z₀
    have hlog_nn : 0 ≤ Real.log ((z₀ : ℝ) + 1) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) z₀])
    calc (Real.log ((z₀ : ℝ) + 1)) ^ 2
        ≤ (∑ d₁ ∈ Finset.Icc 1 z₀, (d₁ : ℝ)⁻¹) *
            (((E₀ : ℝ) / E₀.totient) *
              ∑ d₂ ∈ (Finset.Icc 1 z₀).filter (·.Coprime E₀), (d₂ : ℝ)⁻¹) := by
          rw [sq]
          exact mul_le_mul hS₁_lb hS₂_lb hlog_nn (Finset.sum_nonneg fun _ _ ↦ by positivity)
      _ = ((E₀ : ℝ) / E₀.totient) *
            ((∑ d₁ ∈ Finset.Icc 1 z₀, (d₁ : ℝ)⁻¹) *
              (∑ d₂ ∈ (Finset.Icc 1 z₀).filter (·.Coprime E₀), (d₂ : ℝ)⁻¹)) := by ring
      _ ≤ 2 * ((E₀ : ℝ) / E₀.totient) * s_all.selbergSum z := by
          have hm := mul_le_mul_of_nonneg_left hprod_sel
            (by positivity : 0 ≤ (E₀ : ℝ) / E₀.totient)
          linarith
  have hmain : y / s_all.selbergSum z ≤
      128 * ((E₀ : ℝ) / E₀.totient) * (y / (Real.log y) ^ 2) := by
    rw [div_le_iff₀ hS_pos]
    have h1 : (Real.log y) ^ 2 / 64 ≤ 2 * ((E₀ : ℝ) / E₀.totient) * s_all.selbergSum z :=
      ((show (Real.log y) ^ 2 / 64 = (Real.log y / 8) ^ 2 by ring).trans_le
        (pow_le_pow_left₀ (by positivity) hlog_z₀ 2)).trans hsel_lb
    calc y = (64 * y / (Real.log y) ^ 2) * ((Real.log y) ^ 2 / 64) := by
          field_simp [hlogy_pos.ne']
      _ ≤ (64 * y / (Real.log y) ^ 2) *
            (2 * ((E₀ : ℝ) / E₀.totient) * s_all.selbergSum z) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 128 * ((E₀ : ℝ) / E₀.totient) * (y / (Real.log y) ^ 2) * s_all.selbergSum z := by
          ring
  have hrem_le : (∑ d₁ ∈ P_s.divisors.filter (· ≤ z), ∑ d₂ ∈ P_s.divisors.filter (· ≤ z),
      (Int.linearFormSolutionCount 2 a₂ b₀ (d₁.lcm d₂) : ℝ)) ≤
      (z : ℝ) ^ 2 * (1 + Real.log (2 * (z : ℝ))) ^ 3 := by
    have hpt : ∀ d₁ ∈ P_s.divisors.filter (· ≤ z), ∀ d₂ ∈ P_s.divisors.filter (· ≤ z),
        (Int.linearFormSolutionCount 2 a₂ b₀ (d₁.lcm d₂) : ℝ) ≤
          (d₁.divisors.card : ℝ) * d₂.divisors.card := fun d₁ hd₁ d₂ hd₂ ↦ by
      have hdvd : d₁.lcm d₂ ∣ P_s := Nat.lcm_dvd
        (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd₁).1)
        (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd₂).1)
      have hl_sq : Squarefree (d₁.lcm d₂) := hP_sq.squarefree_of_dvd hdvd
      have hl_odd : ∀ p ∈ (d₁.lcm d₂).primeFactors, 3 ≤ p := fun p hp ↦
        (Finset.mem_Icc.mp (Finset.mem_filter.mp
          (hp_mem_S (Nat.prime_of_mem_primeFactors hp)
            ((Nat.dvd_of_mem_primeFactors hp).trans hdvd))).1).1
      have hsol_le : Int.linearFormSolutionCount 2 a₂ b₀ (d₁.lcm d₂) ≤
          (d₁.lcm d₂).divisors.card := by
        rw [odd_two_step_sol_sqfree hl_sq hl_odd, Nat.card_divisors hl_sq.ne_zero]
        refine Finset.prod_le_prod fun p _ ↦ ?_
        have he1 : (d₁.lcm d₂).factorization p = 1 :=
          le_antisymm (hl_sq.natFactorization_le_one p)
            ((Nat.prime_of_mem_primeFactors (by assumption)).factorization_pos_of_dvd hl_sq.ne_zero
              (Nat.dvd_of_mem_primeFactors (by assumption)))
        rw [he1]; split_ifs <;> omega
      have hd1_ne : d₁ ≠ 0 := (Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd₁).1).ne'
      have hd2_ne : d₂ ≠ 0 := (Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd₂).1).ne'
      exact_mod_cast hsol_le.trans ((Finset.card_le_card (Nat.divisors_subset_of_dvd
        (mul_ne_zero hd1_ne hd2_ne) (Nat.lcm_dvd_mul d₁ d₂))).trans
        (Nat.card_divisors_mul_le d₁ d₂))
    have hsum_d : (∑ d ∈ P_s.divisors.filter (· ≤ z), (d.divisors.card : ℝ)) ≤
        (z : ℝ) * (1 + Real.log (2 * (z : ℝ))) :=
      (Finset.sum_le_sum_of_subset_of_nonneg
        (fun d hd ↦ Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd).1,
          (Finset.mem_filter.mp hd).2⟩) fun _ _ _ ↦ by positivity).trans
        (Nat.sum_Icc_card_divisors_le hz1)
    have h1log : 1 ≤ 1 + Real.log (2 * (z : ℝ)) := by
      linarith [Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * z) : (1 : ℝ) ≤ 2 * z)]
    calc (∑ d₁ ∈ P_s.divisors.filter (· ≤ z), ∑ d₂ ∈ P_s.divisors.filter (· ≤ z),
            (Int.linearFormSolutionCount 2 a₂ b₀ (d₁.lcm d₂) : ℝ))
        ≤ (∑ d ∈ P_s.divisors.filter (· ≤ z), (d.divisors.card : ℝ)) ^ 2 := by
          refine (Finset.sum_le_sum fun d₁ hd₁ ↦ Finset.sum_le_sum (hpt d₁ hd₁)).trans_eq ?_
          rw [sq, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
      _ ≤ ((z : ℝ) * (1 + Real.log (2 * (z : ℝ)))) ^ 2 :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ by positivity) hsum_d 2
      _ ≤ (z : ℝ) ^ 2 * (1 + Real.log (2 * (z : ℝ))) ^ 3 := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1log (by decide)) (sq_nonneg _)
  have hsift := Int.linearFormsSiftedCount_le_div_selbergSum_add 2 a₂ b₀ y P_s
    hP_sq hpos_s hlt_s hz1
  rw [max_eq_left hy_pos.le] at hsift
  have hcard_le :
      ((Finset.Ioc 0 (2 * P)).filter (fun p : ℕ ↦ p.Prime ∧ (p + h).Prime)).card ≤
        Int.linearFormsPrimeCount 2 a₂ b₀ y := by
    have heq_two :
        ((Finset.Ioc 0 (2 * P)).filter (fun p : ℕ ↦ p.Prime ∧ (p + h).Prime)).card =
          Nat.twoStepPrimeCount 1 (h : ℤ) y := by
      rw [Nat.twoStepPrimeCount_def, show ⌊y⌋₊ = 2 * P by
        dsimp [y]
        rw [show (2 : ℝ) * P = ((2 * P : ℕ) : ℝ) by push_cast; rfl, Nat.floor_natCast]]
      congr 1; ext p
      simp only [Finset.mem_filter, Finset.mem_Ioc, Nat.isTwoStepPrime_iff]
      refine ⟨fun ⟨hI, hp1, hp2⟩ ↦ ⟨hI, hp1, by omega, ?_⟩,
        fun ⟨hI, hp1, _, hp2⟩ ↦ ⟨hI, hp1, ?_⟩⟩
      · have heq : (((1 : ℕ) : ℤ) * (p : ℤ) + (h : ℤ)).natAbs = p + h := by omega
        rwa [heq]
      · have heq : (((1 : ℕ) : ℤ) * (p : ℤ) + (h : ℤ)).natAbs = p + h := by omega
        rwa [← heq]
    rw [heq_two]
    exact Nat.twoStepPrimeCount_le_linearFormsPrimeCount 1 (h : ℤ) y
  have hp_le_z : ∀ p : ℕ, p.Prime → p ∣ P_s → p ≤ z := fun p hp hpP ↦
    (Finset.mem_Icc.mp (Finset.mem_filter.mp (hp_mem_S hp hpP)).1).2
  have hred :
      (((Finset.Ioc 0 (2 * P)).filter (fun p : ℕ ↦ p.Prime ∧ (p + h).Prime)).card : ℝ) ≤
        2 * (z : ℝ) + (Int.linearFormsSiftedCount 2 a₂ b₀ y P_s : ℝ) := by
    exact_mod_cast hcard_le.trans (Int.linearFormsPrimeCount_le_mul_add_siftedCount_of_dvd_le 2
      (Fin.forall_fin_two.mpr ⟨one_ne_zero, one_ne_zero⟩) y hp_le_z)
  have herr : 2 * (z : ℝ) + (z : ℝ) ^ 2 * (1 + Real.log (2 * (z : ℝ))) ^ 3 ≤
      38400 * ((E₀ : ℝ) / E₀.totient) * (y / (Real.log y) ^ 2) := by
    have hz_sq_sqrt : (z : ℝ) ^ 2 ≤ Real.sqrt y :=
      (pow_le_pow_left₀ (Nat.cast_nonneg z) hz_le_R 2).trans_eq <| by
        dsimp only [R]; rw [← Real.rpow_natCast, ← Real.rpow_mul hy_pos.le, Real.sqrt_eq_rpow]
        norm_num
    have hz_sqrt : (z : ℝ) ≤ Real.sqrt y :=
      (le_self_pow₀ (by exact_mod_cast hz1 : (1 : ℝ) ≤ z) (by decide)).trans hz_sq_sqrt
    have hlog_2z : 1 + Real.log (2 * (z : ℝ)) ≤ 2 * Real.log y := by
      rw [Real.log_mul two_ne_zero (by exact_mod_cast (by omega : z ≠ 0))]
      have hlogz : Real.log z ≤ Real.log y / 4 :=
        (Real.log_le_log (by exact_mod_cast hz1) hz_le_R).trans_eq <| by
          dsimp only [R]; rw [Real.log_rpow hy_pos]; ring
      linarith [Real.log_two_lt_d9, hlogy_gt2]
    have h1log_nn : 0 ≤ 1 + Real.log (2 * (z : ℝ)) := by
      linarith [Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * z) : (1 : ℝ) ≤ 2 * z)]
    have hpoly : 2 * (z : ℝ) + (z : ℝ) ^ 2 * (1 + Real.log (2 * (z : ℝ))) ^ 3 ≤
        10 * Real.sqrt y * (Real.log y) ^ 3 := by
      have ht2 := mul_le_mul hz_sq_sqrt
        ((pow_le_pow_left₀ h1log_nn hlog_2z 3).trans_eq
          (by ring : (2 * Real.log y) ^ 3 = 8 * (Real.log y) ^ 3))
        (pow_nonneg h1log_nn 3) (Real.sqrt_nonneg y)
      have ht1 : 2 * (z : ℝ) ≤ 2 * Real.sqrt y * (Real.log y) ^ 3 :=
        (by linarith only [hz_sqrt] : 2 * (z : ℝ) ≤ 2 * Real.sqrt y * 1).trans
          (mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith : 1 ≤ Real.log y))
            (by positivity))
      linarith only [ht1, ht2]
    have hexp5 : (Real.log y) ^ 5 ≤ 3840 * Real.sqrt y := by
      have h1 := Real.pow_div_factorial_le_exp (Real.log y / 2) (by positivity) 5
      rw [show Real.exp (Real.log y / 2) = Real.sqrt y by
          rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hy_pos]; congr 1; ring,
        div_pow, show (5 : ℕ).factorial = 120 by decide, Nat.cast_ofNat] at h1
      linarith [(div_le_iff₀ (by norm_num)).mp ((div_le_iff₀ (by norm_num)).mp h1)]
    have hy_bd : 10 * Real.sqrt y * (Real.log y) ^ 3 ≤ 38400 * (y / (Real.log y) ^ 2) := by
      rw [mul_div_assoc', le_div_iff₀ (pow_pos hlogy_pos 2)]
      calc 10 * Real.sqrt y * (Real.log y) ^ 3 * (Real.log y) ^ 2
          = 10 * Real.sqrt y * (Real.log y) ^ 5 := by ring
        _ ≤ 10 * Real.sqrt y * (3840 * Real.sqrt y) :=
            mul_le_mul_of_nonneg_left hexp5 (by positivity)
        _ = 38400 * (Real.sqrt y * Real.sqrt y) := by ring
        _ = 38400 * y := by rw [Real.mul_self_sqrt hy_pos.le]
    exact (hpoly.trans hy_bd).trans (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hphi1 (by norm_num : (0 : ℝ) ≤ 38400)) (by positivity))
  have hsum_c : (2 : ℝ) * (128 + 38400) ≤ (2 : ℝ) ^ 18 := by norm_num
  have hfac_nn : 0 ≤ ((E₀ : ℝ) / E₀.totient) * ((P : ℝ) / (Real.log (2 * (P : ℝ))) ^ 2) := by
    positivity
  have hy_div : y / (Real.log y) ^ 2 = 2 * ((P : ℝ) / (Real.log (2 * (P : ℝ))) ^ 2) := by
    dsimp [y]; ring
  rw [hy_div] at hmain herr
  change _ ≤ _ at hsift
  nlinarith only [hred, hsift, hmain, hrem_le, herr, hsum_c, hfac_nn]

/-- Across any pairwise disjoint family of prime sets $S_i \subseteq (P, 2P]$ ($P \ge 16$), the
total number of ordered prime pairs $(p_1, p_2) \in S_i \times S_i$ with $p_1 - p_2 = h$ ($h \ge 1$)
is at most $2^{18} \frac{2h}{\varphi(2h)} \frac{P}{(\log(2P))^2}$. -/
theorem sum_disjoint_prime_pairs_le {P h : ℕ} (hP : 16 ≤ P) (hh : 1 ≤ h)
    {I : Finset ℕ} {S : ℕ → Finset ℕ}
    (hsub : ∀ i ∈ I, S i ⊆ (Finset.Ioc P (2 * P)).filter Nat.Prime)
    (hdisj : (I : Set ℕ).PairwiseDisjoint S) :
    (∑ i ∈ I, (((S i ×ˢ S i).filter (fun q : ℕ × ℕ ↦ q.2 + h = q.1)).card : ℝ)) ≤
      (2 : ℝ) ^ 18 * (((2 * h : ℕ) : ℝ) / (2 * h).totient) *
        ((P : ℝ) / (Real.log (2 * (P : ℝ))) ^ 2) := by
  classical
  let F : ℕ → Finset (ℕ × ℕ) := fun i ↦ (S i ×ˢ S i).filter (fun q : ℕ × ℕ ↦ q.2 + h = q.1)
  have hdisj_F : (I : Set ℕ).PairwiseDisjoint F := fun i hi j hj hij ↦
    Finset.disjoint_left.mpr fun q hqi hqj ↦
      Finset.disjoint_left.mp (hdisj hi hj hij)
        (Finset.mem_product.mp (Finset.mem_filter.mp hqi).1).1
        (Finset.mem_product.mp (Finset.mem_filter.mp hqj).1).1
  have hcard_eq : (∑ i ∈ I, ((F i).card : ℝ)) = ((I.biUnion F).card : ℝ) := by
    exact_mod_cast (Finset.card_biUnion hdisj_F).symm
  rw [hcard_eq]
  refine (Nat.cast_le.mpr ?_).trans (prime_pair_count_first_pow_le hP hh)
  refine Finset.card_le_card_of_injOn Prod.snd (fun q hq ↦ ?_) (fun q₁ hq₁ q₂ hq₂ heq ↦ ?_)
  · obtain ⟨i, hi, hqi⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨hprod, hsum⟩ := Finset.mem_filter.mp hqi
    obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hprod
    have hp1 := hsub i hi hq1
    have hp2 := hsub i hi hq2
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
      ⟨(Nat.zero_le P).trans_lt (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp2).1).1,
       (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp2).1).2⟩,
      (Finset.mem_filter.mp hp2).2, hsum.symm ▸ (Finset.mem_filter.mp hp1).2⟩
  · obtain ⟨i₁, _, hq₁'⟩ := Finset.mem_biUnion.mp hq₁
    obtain ⟨i₂, _, hq₂'⟩ := Finset.mem_biUnion.mp hq₂
    have hs1 := (Finset.mem_filter.mp hq₁').2
    have hs2 := (Finset.mem_filter.mp hq₂').2
    exact Prod.ext (by omega) heq

end Papers.arxiv_2609_11070
