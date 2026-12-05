module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Bathie, "Separating Words with
   Automata in the Half-adversarial Case", arXiv:2608.28385, https://arxiv.org/abs/2608.28385.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Prime.Defs
public import Papers.arxiv_2608_28385.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Primorial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Number-Theoretic Lemmas: Small Separating Primes and Prime Products

This module proves Fact 2.5 and the length-separation corollary from
Section 2.2 of Gabriel Bathie, *"Separating Words with Automata in the Half-adversarial Case"*
(`arXiv:2608.28385`, `main.tex` L204–209), together with the
dyadic prime-product lower bound used in the unconditional proof of Chase's theorem.

## Main results

* `Papers.arxiv_2608_28385.fact_modp`: **Fact 2.5** (`\label{fact:modp}`, L204–207):
  for any distinct `i, j ≤ n` (`n ≥ 2`), there exists a prime `p = O(log₂ n)` with `i % p ≠ j % p`.
* `Papers.arxiv_2608_28385.sep_of_length_ne`: words of different lengths bounded by `n ≥ 2`
  are separated by a DFA of size `O(log₂ n)` (`main.tex` §2.2, L208).
* `Papers.arxiv_2608_28385.prod_primes_Ioc_ge_exp`: for sufficiently large `L`, the product of
  primes in `(L, 8 * L]` exceeds `exp L`.
-/

public section

namespace Papers.arxiv_2608_28385

private theorem log_le_four_mul_sqrt_sqrt {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 4 * Real.sqrt (Real.sqrt x) := by
  set s := Real.sqrt (Real.sqrt x)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hx)
  have hs4 : s ^ 4 = x := by
    have h1 : s ^ 2 = Real.sqrt x := Real.sq_sqrt (Real.sqrt_nonneg x)
    calc s ^ 4 = (s ^ 2) ^ 2 := by ring
      _ = (Real.sqrt x) ^ 2 := by rw [h1]
      _ = x := Real.sq_sqrt (le_of_lt hx)
  have hlog : Real.log x = 4 * Real.log s := by
    rw [← hs4, Real.log_pow]
    norm_num
  have hle : Real.log s ≤ s - 1 := Real.log_le_sub_one_of_pos hs_pos
  linarith

private theorem log_primorial_eq_theta (n : ℕ) :
    Real.log (primorial n : ℝ) = Chebyshev.theta (n : ℝ) := by
  rw [primorial_eq_prod_primesLE, Nat.cast_prod, Real.log_prod,
    Chebyshev.theta_eq_sum_primesLE_log]
  intro p hp
  have hp_prime : p.Prime := (Nat.mem_primesLE.mp hp).2
  exact Nat.cast_ne_zero.mpr hp_prime.ne_zero

/-- Chebyshev's lower bound gives `θ(N) ≥ (2 / 5) * N` for all `N ≥ 32 ^ 4`. -/
private theorem theta_ge_two_fifths {N : ℕ} (hN : 32 ^ 4 ≤ N) :
    (2 : ℝ) / 5 * (N : ℝ) ≤ Chebyshev.theta (N : ℝ) := by
  have hge := Chebyshev.theta_ge N
  have hN_real : (32 : ℝ) ^ 4 ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  set s := Real.sqrt (Real.sqrt (N : ℝ))
  have hs_ge : (32 : ℝ) ≤ s := by
    have h1 : (32 : ℝ) ^ 2 ≤ Real.sqrt (N : ℝ) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 32 ^ 2)]
      apply Real.sqrt_le_sqrt
      linarith
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 32)]
    exact Real.sqrt_le_sqrt h1
  have hs2 : s ^ 2 = Real.sqrt (N : ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hs4 : s ^ 4 = (N : ℝ) := by
    calc s ^ 4 = (s ^ 2) ^ 2 := by ring
      _ = (Real.sqrt (N : ℝ)) ^ 2 := by rw [hs2]
      _ = (N : ℝ) := Real.sq_sqrt (le_of_lt hN_pos)
  have hlogN : Real.log (N : ℝ) ≤ 4 * s := log_le_four_mul_sqrt_sqrt hN_pos
  have hlogN1 : Real.log ((N : ℝ) + 1) ≤ Real.log 2 + 4 * s := by
    have h1 : Real.log ((N : ℝ) + 1) ≤ Real.log (2 * (N : ℝ)) :=
      Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul (by norm_num) (ne_of_gt hN_pos)] at h1
    linarith
  have hlog2 : (69 : ℝ) / 100 < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hlog2_ub : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hsqrt_mul : 2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ≤ 8 * s ^ 3 := by
    rw [← hs2]
    nlinarith [Real.sqrt_nonneg (N : ℝ)]
  have herr : Real.log ((N : ℝ) + 1) + 2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ≤
      (29 : ℝ) / 100 * (N : ℝ) := by
    have hcomb : Real.log ((N : ℝ) + 1) + 2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ≤
        (Real.log 2 + 4 * s) + 8 * s ^ 3 := by linarith
    have hcube : 9 * s ^ 3 ≤ (29 : ℝ) / 100 * s ^ 4 := by
      have : (9 : ℝ) ≤ (29 : ℝ) / 100 * s := by linarith
      nlinarith [sq_nonneg s]
    have hlin : Real.log 2 + 4 * s ≤ s ^ 3 := by
      nlinarith [sq_nonneg s]
    have hbound : (Real.log 2 + 4 * s) + 8 * s ^ 3 ≤ (29 : ℝ) / 100 * (N : ℝ) := by
      rw [← hs4]
      linarith
    linarith
  nlinarith

/-- If elements of a finite set of natural numbers are pairwise coprime and each divides `d`,
then their product divides `d`. -/
theorem prod_dvd_of_pairwise_coprime {s : Finset ℕ} {d : ℕ}
    (hcop : (s : Set ℕ).Pairwise Nat.Coprime) (hdvd : ∀ p ∈ s, p ∣ d) :
    s.prod id ∣ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have hcop_t : (t : Set ℕ).Pairwise Nat.Coprime :=
      hcop.mono (Finset.coe_subset.mpr (Finset.subset_insert a t))
    have ht_dvd : t.prod id ∣ d := ih hcop_t fun p hp => hdvd p (Finset.mem_insert_of_mem hp)
    have ha_dvd : a ∣ d := hdvd a (Finset.mem_insert_self a t)
    have ha_cop : Nat.Coprime a (t.prod id) :=
      Nat.Coprime.prod_right fun p hp =>
        hcop (Finset.mem_coe.mpr (Finset.mem_insert_self a t))
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hp))
          (fun h => ha (h ▸ hp))
    exact ha_cop.mul_dvd_of_dvd_of_dvd ha_dvd ht_dvd

/-- Explicit version of **Fact 2.5** (`main.tex` `\label{fact:modp}`, L204–207) with concrete
constant `C = 32 ^ 4 + 4`. -/
theorem exists_prime_mod_ne {n i j : ℕ} (hn : 2 ≤ n) (hi : i ≤ n) (hj : j ≤ n) (hne : i ≠ j) :
    ∃ p : ℕ, p.Prime ∧ (p : ℝ) ≤ ((32 ^ 4 + 4 : ℕ) : ℝ) * Real.logb 2 n ∧ i % p ≠ j % p := by
  let P : ℕ := max (32 ^ 4) (Nat.ceil (3 * Real.logb 2 n) + 1)
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlogb_ge1 : (1 : ℝ) ≤ Real.logb 2 n := by
    rw [Real.logb, one_le_div hlog2_pos]
    exact Real.log_le_log (by norm_num) hn_ge2
  have hP_ge : 32 ^ 4 ≤ P := le_max_left _ _
  have hP_le : (P : ℝ) ≤ ((32 ^ 4 + 4 : ℕ) : ℝ) * Real.logb 2 n := by
    have hceil : (Nat.ceil (3 * Real.logb 2 n) : ℝ) < 3 * Real.logb 2 n + 1 :=
      Nat.ceil_lt_add_one (by linarith)
    have h1 : (P : ℝ) ≤ max ((32 ^ 4 : ℕ) : ℝ) ((Nat.ceil (3 * Real.logb 2 n) + 1 : ℕ) : ℝ) := by
      exact_mod_cast le_rfl
    have h2 : ((32 ^ 4 : ℕ) : ℝ) ≤ ((32 ^ 4 + 4 : ℕ) : ℝ) * Real.logb 2 n := by
      push_cast
      nlinarith
    have h3 : ((Nat.ceil (3 * Real.logb 2 n) + 1 : ℕ) : ℝ) ≤
        ((32 ^ 4 + 4 : ℕ) : ℝ) * Real.logb 2 n := by
      push_cast
      nlinarith
    exact le_trans h1 (max_le h2 h3)
  have htheta : Real.log (n : ℝ) < Chebyshev.theta (P : ℝ) := by
    have hth := theta_ge_two_fifths hP_ge
    have hP_gt : 3 * Real.logb 2 n < (P : ℝ) := by
      have hceil_le : 3 * Real.logb 2 n ≤ (Nat.ceil (3 * Real.logb 2 n) : ℝ) :=
        Nat.le_ceil _
      have hle_P : ((Nat.ceil (3 * Real.logb 2 n) + 1 : ℕ) : ℝ) ≤ (P : ℝ) := by
        exact_mod_cast le_max_right (32 ^ 4) (Nat.ceil (3 * Real.logb 2 n) + 1)
      push_cast at hle_P
      linarith
    have hlog2_lt : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9
      linarith
    have hlogb_eq : Real.log (n : ℝ) = Real.log 2 * Real.logb 2 n := by
      rw [Real.logb, mul_div_cancel₀ _ (ne_of_gt hlog2_pos)]
    nlinarith
  have hprim_gt : n < primorial P := by
    rw [← log_primorial_eq_theta] at htheta
    have hcast : (n : ℝ) < (primorial P : ℝ) := by
      by_contra hle
      push Not at hle
      have := Real.log_le_log (by exact_mod_cast primorial_pos P) hle
      linarith
    exact_mod_cast hcast
  let d : ℕ := if i < j then j - i else i - j
  have hd_pos : 0 < d := by
    dsimp [d]
    split_ifs <;> omega
  have hd_le : d ≤ n := by
    dsimp [d]
    split_ifs <;> omega
  have hnot_dvd : ¬ primorial P ∣ d := by
    intro hdvd
    have hle := Nat.le_of_dvd hd_pos hdvd
    omega
  have hex_p : ∃ p ∈ Nat.primesLE P, ¬ p ∣ d := by
    by_contra hall
    push Not at hall
    apply hnot_dvd
    rw [primorial_eq_prod_primesLE]
    have hcop : (Nat.primesLE P : Set ℕ).Pairwise (fun a b => Nat.Coprime a b) := by
      intro a ha b hb hab
      have hap : a.Prime := (Nat.mem_primesLE.mp ha).2
      have hbp : b.Prime := (Nat.mem_primesLE.mp hb).2
      exact (Nat.coprime_primes hap hbp).mpr hab
    exact prod_dvd_of_pairwise_coprime hcop hall
  obtain ⟨p, hp_mem, hp_ndvd⟩ := hex_p
  have hp_le : p ≤ P := (Nat.mem_primesLE.mp hp_mem).1
  have hp_prime : p.Prime := (Nat.mem_primesLE.mp hp_mem).2
  refine ⟨p, hp_prime, le_trans (by exact_mod_cast hp_le) hP_le, ?_⟩
  intro hmod
  apply hp_ndvd
  have hmeq : i ≡ j [MOD p] := hmod
  dsimp [d]
  split_ifs with hlt
  · exact (Nat.modEq_iff_dvd' (le_of_lt hlt)).mp hmeq
  · exact (Nat.modEq_iff_dvd' (by omega)).mp hmeq.symm

/-- **Fact 2.5** (`main.tex` `\label{fact:modp}`, L204–207, citing Shallit 1996 Example 6):
there exists a constant `C > 0` such that for any `n ≥ 2` and distinct integers `0 ≤ i, j ≤ n`,
there is a prime `p ≤ C * log₂ n` with `i % p ≠ j % p`. -/
theorem fact_modp :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ i j : ℕ, i ≤ n → j ≤ n → i ≠ j →
      ∃ p : ℕ, p.Prime ∧ (p : ℝ) ≤ C * Real.logb 2 n ∧ i % p ≠ j % p :=
  ⟨((32 ^ 4 + 4 : ℕ) : ℝ), by positivity, fun _ hn _ _ hi hj hne =>
    exists_prime_mod_ne hn hi hj hne⟩

/-- Counting-length-modulo-`p` DFA with `p` states (`Fin p`). -/
def lengthModDFA (α : Type*) (p : ℕ) (hp : 0 < p) (target : Fin p) : DFA α (Fin p) where
  step q _ := ⟨(q.val + 1) % p, Nat.mod_lt _ hp⟩
  start := ⟨0, hp⟩
  accept := {target}

theorem lengthModDFA_eval {α : Type*} (p : ℕ) (hp : 0 < p) (target : Fin p) (u : List α) :
    (lengthModDFA α p hp target).eval u = ⟨u.length % p, Nat.mod_lt _ hp⟩ := by
  induction u using List.reverseRecOn with
  | nil =>
    apply Fin.ext
    simp [lengthModDFA]
  | append_singleton xs x ih =>
    rw [DFA.eval_append_singleton, ih]
    apply Fin.ext
    simp [lengthModDFA, Nat.add_mod]

/-- **Section 2.2 length separation** (`main.tex` L208): words of different lengths bounded by
`n ≥ 2` can be separated by a DFA with at most `(32 ^ 4 + 4) * log₂ n` states. -/
theorem sep_of_length_ne {α : Type*} {n : ℕ} (hn : 2 ≤ n) {u v : List α}
    (hu : u.length ≤ n) (hv : v.length ≤ n) (hne : u.length ≠ v.length) :
    (sep u v : ℝ) ≤ ((32 ^ 4 + 4 : ℕ) : ℝ) * Real.logb 2 n := by
  obtain ⟨p, hp_prime, hp_le, hmod⟩ := exists_prime_mod_ne hn hu hv hne
  have hp_pos : 0 < p := hp_prime.pos
  let target : Fin p := ⟨u.length % p, Nat.mod_lt _ hp_pos⟩
  let M := lengthModDFA α p hp_pos target
  have hne_eval : M.eval u ≠ M.eval v := by
    rw [lengthModDFA_eval, lengthModDFA_eval]
    intro heq
    exact hmod (congrArg Fin.val heq)
  have hsep : sep u v ≤ p := by
    simpa [Fintype.card_fin] using sep_le_of_eval_ne hne_eval
  exact le_trans (by exact_mod_cast hsep) hp_le

/-- Product of primes in `(L, 8 * L]` exceeds `exp L` for all `L ≥ 32 ^ 4`. -/
theorem prod_primes_Ioc_ge_exp {L : ℕ} (hL : 32 ^ 4 ≤ L) :
    Real.exp (L : ℝ) ≤ ((((Finset.Ioc L (8 * L)).filter Nat.Prime).prod id : ℕ) : ℝ) := by
  have h8L : 32 ^ 4 ≤ 8 * L := by omega
  have hth8 : (2 : ℝ) / 5 * ((8 * L : ℕ) : ℝ) ≤ Chebyshev.theta ((8 * L : ℕ) : ℝ) :=
    theta_ge_two_fifths h8L
  have hprim_le : Real.log (primorial L : ℝ) ≤ (L : ℝ) * Real.log 4 := by
    have h1 : (primorial L : ℝ) ≤ (4 : ℝ) ^ L := by
      exact_mod_cast primorial_le_four_pow L
    have h2 := Real.log_le_log (by exact_mod_cast primorial_pos L) h1
    rwa [Real.log_pow] at h2
  have hlog4 : Real.log 4 < (7 : ℝ) / 5 := by
    have h2 : Real.log 2 < (7 : ℝ) / 10 := by
      have := Real.log_two_lt_d9
      linarith
    have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    linarith
  have hdiff : (L : ℝ) ≤ Chebyshev.theta ((8 * L : ℕ) : ℝ) - Chebyshev.theta (L : ℝ) := by
    rw [log_primorial_eq_theta] at hprim_le
    push_cast at hth8 ⊢
    have hL_nonneg : (0 : ℝ) ≤ (L : ℝ) := by positivity
    nlinarith
  let P : ℕ := ((Finset.Ioc L (8 * L)).filter Nat.Prime).prod id
  have hsplit : primorial (8 * L) = primorial L * P := by
    have hadd := primorial_add L (7 * L)
    rw [show L + 7 * L = 8 * L by omega] at hadd
    rw [hadd]
    congr 1
    apply Finset.prod_congr
    · ext p
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Ioc]
      exact and_congr_left' (by omega)
    · intro p _
      rfl
  have hprod_pos : (0 : ℝ) < (P : ℝ) := by
    have hpos : 0 < P :=
      Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos
    exact_mod_cast hpos
  have hlog_eq : Real.log (P : ℝ) =
      Chebyshev.theta ((8 * L : ℕ) : ℝ) - Chebyshev.theta (L : ℝ) := by
    rw [← log_primorial_eq_theta, ← log_primorial_eq_theta, hsplit, Nat.cast_mul,
      Real.log_mul (by exact_mod_cast (primorial_pos L).ne') (ne_of_gt hprod_pos)]
    ring
  rw [← hlog_eq] at hdiff
  calc Real.exp (L : ℝ)
      ≤ Real.exp (Real.log (P : ℝ)) := Real.exp_le_exp.mpr hdiff
    _ = (P : ℝ) := Real.exp_log hprod_pos

end Papers.arxiv_2608_28385
