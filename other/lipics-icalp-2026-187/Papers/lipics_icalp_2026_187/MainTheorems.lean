module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedikt Pago ${ }^{\text {® }}$, "Optimal
   Lower Bounds for Symmetric Modular Circuits", lipics-icalp-2026-187, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2026.187. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_icalp_2026_187.BlockPeriodicityLowerBound
public import Papers.lipics_icalp_2026_187.BlockUpperBound
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Positivity

/-!
# Main Asymptotic Theorems and Source-Note Witnesses (Theorems 1–2, Corollary 3)

Combines the depth-2 symmetric upper bound (`theorem_20_sym_depth2_upper_bound`), the nested
block-symmetric depth-`2h` upper bound (`theorem_24_block_upper_bound`), rigidification
(`lemma_25_rigidify`), and the periodicity lower bounds (`corollary_11_sym_size_lower_bound`,
`corollary_15_block_size_lower_bound`) to derive the main optimal size bounds of the paper
without assuming circuit rigidity:
- `theorem_1_sym_optimal_bounds` (**Theorem 1**): `Sym_n`-symmetric `MOD_m`-circuits computing
  `AND_n` require size `exp(Ω(n^{1/r} log n))`, matching the depth-2 upper bound
  `exp(O(n^{1/r} log n))`.
- `theorem_2_block_optimal_bounds` (**Theorem 2**): `Aut(T_n^k)`-symmetric `MOD_m`-circuits
  computing `AND_n` require size `exp(Ω(k_max^{1/r} log k_max))`, matching the depth-`2h` upper
  bound `exp(O(k_max^{1/r} log k_max))`.
- `corollary_3_balanced_block_optimal` (**Corollary 3**): balanced `k_i = n^{1/h}` yields optimal
  size `exp(Θ(n^{1/(h r)} log n))` at depth `2h`.
- `nonvacuity_sym_m6` and source-note edge-case witnesses.
-/

namespace Papers.lipics_icalp_2026_187

open scoped BigOperators

public section

private lemma two_le_of_two_le_primeFactors {m : ℕ} (hr : 2 ≤ m.primeFactors.card) : 2 ≤ m := by
  by_contra hlt
  have h1 : m = 0 ∨ m = 1 := by omega
  rcases h1 with rfl | rfl <;> simp at hr

private lemma choose_ge_div_pow {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ((n : ℝ) / (k : ℝ)) ^ k ≤ (n.choose k : ℝ) := by
  have hk_pos : (0 : ℝ) < k := by positivity
  have hstep : ∀ i ∈ Finset.range k,
      ((n : ℝ) / (k : ℝ)) ≤ (((n - i : ℕ) : ℝ) / ((k - i : ℕ) : ℝ)) := by
    intro i hi
    have hi_lt : i < k := Finset.mem_range.1 hi
    have hki_nat : 0 < k - i := Nat.sub_pos_of_lt hi_lt
    have hki_pos : (0 : ℝ) < ((k - i : ℕ) : ℝ) := by positivity
    rw [div_le_div_iff₀ hk_pos hki_pos]
    have hnat : n * (k - i) ≤ (n - i) * k := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_sub_right_distrib, mul_comm n i]
      exact Nat.sub_le_sub_left (Nat.mul_le_mul_left i hkn) (n * k)
    exact_mod_cast hnat
  have hprod :
      (∏ _i ∈ Finset.range k, ((n : ℝ) / (k : ℝ))) ≤
      ∏ i ∈ Finset.range k, (((n - i : ℕ) : ℝ) / ((k - i : ℕ) : ℝ)) := by
    suffices ∀ s : Finset ℕ, (∀ i ∈ s, i < k) →
        (∏ _i ∈ s, ((n : ℝ) / (k : ℝ))) ≤
          ∏ i ∈ s, (((n - i : ℕ) : ℝ) / ((k - i : ℕ) : ℝ)) from
      this (Finset.range k) fun _ hi => Finset.mem_range.1 hi
    intro s hs
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s has ih =>
      rw [Finset.prod_cons, Finset.prod_cons]
      exact mul_le_mul (hstep a (Finset.mem_range.2 (hs a (Finset.mem_cons_self a s))))
        (ih fun i hi => hs i (Finset.mem_cons_of_mem hi))
        (Finset.prod_nonneg fun _ _ => by positivity) (by positivity)
  have hlhs : (∏ _i ∈ Finset.range k, ((n : ℝ) / (k : ℝ))) = ((n : ℝ) / (k : ℝ)) ^ k := by
    rw [Finset.prod_const, Finset.card_range]
  have hrhs :
      (∏ i ∈ Finset.range k, (((n - i : ℕ) : ℝ) / ((k - i : ℕ) : ℝ))) = (n.choose k : ℝ) := by
    rw [Finset.prod_div_distrib]
    have hnum : (∏ i ∈ Finset.range k, ((n - i : ℕ) : ℝ)) = ((n.descFactorial k : ℕ) : ℝ) := by
      rw [Nat.descFactorial_eq_prod_range]
      push_cast
      rfl
    have hden : (∏ i ∈ Finset.range k, ((k - i : ℕ) : ℝ)) = ((k.factorial : ℕ) : ℝ) := by
      have hk_eq : k.factorial = ∏ i ∈ Finset.range k, (k - i) := by
        rw [← Nat.descFactorial_self, Nat.descFactorial_eq_prod_range]
      rw [hk_eq]
      push_cast
      rfl
    rw [hnum, hden]
    have hmul : (n.choose k : ℝ) * (k.factorial : ℝ) = (n.descFactorial k : ℝ) := by
      exact_mod_cast (mul_comm (n.choose k) k.factorial).trans
        (Nat.descFactorial_eq_factorial_mul_choose n k).symm
    rw [← hmul, mul_div_cancel_right₀ _ (by positivity)]
  rw [← hlhs, ← hrhs]
  exact hprod

private lemma exists_k_choose_exp_lower {m n : ℕ} (hm : 0 < m) (hr : 2 ≤ m.primeFactors.card)
    (hn : max 9 (2 * m * 2 ^ m.primeFactors.card) ≤ n) :
    let r := m.primeFactors.card
    let c := (1 / 2 : ℝ) * ((1 / (4 * (m : ℝ) * (2 : ℝ) ^ r)) ^ (1 / (r : ℝ)))
    ∃ k : ℕ, 1 ≤ k ∧ 4 * k ≤ n ∧ choosePeriod m (k - 1) < n ∧
      Real.exp (c * (n : ℝ) ^ (1 / (r : ℝ)) * Real.log n) ≤ (n.choose k : ℝ) := by
  intro r c
  have hm2 : 2 ≤ m := two_le_of_two_le_primeFactors hr
  have hr1 : 1 ≤ r := by omega
  let M := n / (2 * m)
  let K := minRootUpper M r hr1
  let k := K - 1
  have hM_ge : 2 ^ r ≤ M := by
    have h1 : 2 * m * 2 ^ r ≤ n := (le_max_right _ _).trans hn
    exact (Nat.le_div_iff_mul_le (by omega)).2 (by rw [mul_comm]; exact h1)
  have h2r_ge4 : 4 ≤ 2 ^ r := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hr
  have hM_pos : 1 ≤ M := by omega
  have hK_gt2 : 2 < K := by
    by_contra hle
    have hK_pow : K ^ r ≤ 2 ^ r := Nat.pow_le_pow_left (by omega) r
    have hlt := lt_pow_minRootUpper (n := M) hr1
    change M < K ^ r at hlt
    omega
  have hk2 : 2 ≤ k := by dsimp only [k]; omega
  have hk1 : 1 ≤ k := by omega
  have hk_pow_le : k ^ r ≤ M := pred_minRootUpper_pow_le hr1
  have hk_le_pow : k ≤ k ^ r := Nat.le_self_pow (by omega) k
  have hk4 : 4 * k ≤ n := by
    calc 4 * k ≤ (2 * m) * k := Nat.mul_le_mul_right k (by omega)
      _ ≤ (2 * m) * k ^ r := Nat.mul_le_mul_left (2 * m) hk_le_pow
      _ ≤ (2 * m) * M := Nat.mul_le_mul_left (2 * m) hk_pow_le
      _ ≤ n := Nat.mul_div_le n (2 * m)
  have hn_ge16 : 16 ≤ n := by
    have : 2 * m * 2 ^ r ≤ n := (le_max_right _ _).trans hn
    nlinarith
  have hper : choosePeriod m (k - 1) < n := by
    have hk_sub1 : 1 ≤ k - 1 := by omega
    have hkm_pow : (k - 1) ^ r ≤ k ^ r := Nat.pow_le_pow_left (Nat.sub_le k 1) r
    calc choosePeriod m (k - 1)
        ≤ m * (k - 1) ^ r := choosePeriod_le_mul_pow hk_sub1
      _ ≤ m * k ^ r := Nat.mul_le_mul_left m hkm_pow
      _ ≤ m * M := Nat.mul_le_mul_left m hk_pow_le
      _ ≤ n / 2 := by
          have h2 : 2 * (m * M) ≤ n := by
            calc 2 * (m * M) = (2 * m) * M := by ring
              _ ≤ n := Nat.mul_div_le n (2 * m)
          exact (Nat.le_div_iff_mul_le (by omega)).2 (by rw [mul_comm]; exact h2)
      _ < n := Nat.div_lt_self (by omega) (by omega)
  have hn_pos : (0 : ℝ) < n := by positivity
  have hk_pos_r : (0 : ℝ) < k := by positivity
  have hr_pos : (0 : ℝ) < r := by positivity
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hkn : k ≤ n := by omega
  have hk_le_nr : (k : ℝ) ≤ (n : ℝ) ^ (1 / (r : ℝ)) := by
    have hk_pow_n : (k : ℝ) ^ (r : ℝ) ≤ (n : ℝ) := by
      rw [Real.rpow_natCast]
      have : k ^ r ≤ n := hk_pow_le.trans (Nat.div_le_self n (2 * m))
      exact_mod_cast this
    calc (k : ℝ) = ((k : ℝ) ^ (r : ℝ)) ^ (1 / (r : ℝ)) := by
          rw [← Real.rpow_mul hk_pos_r.le, mul_one_div_cancel hr_pos.ne', Real.rpow_one]
      _ ≤ (n : ℝ) ^ (1 / (r : ℝ)) := Real.rpow_le_rpow (by positivity) hk_pow_n (by positivity)
  have hlog_ge : (1 / 2 : ℝ) * Real.log n ≤ Real.log ((n : ℝ) / (k : ℝ)) := by
    have hdiv_ge : (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) / (k : ℝ) := by
      have h12 : (1 / (r : ℝ) : ℝ) ≤ 1 / 2 := by
        have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
        exact one_div_le_one_div_of_le (by norm_num) hr2
      have hnr_le : (n : ℝ) ^ (1 / (r : ℝ)) ≤ (n : ℝ) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hn_ge1 h12
      have hk_le_sqrt : (k : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := hk_le_nr.trans hnr_le
      have hsq : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) = (n : ℝ) := by
        rw [← Real.rpow_add hn_pos]
        norm_num
      rw [le_div_iff₀ hk_pos_r]
      conv_rhs => rw [← hsq]
      exact mul_le_mul_of_nonneg_left hk_le_sqrt (by positivity)
    calc (1 / 2 : ℝ) * Real.log n
        = Real.log ((n : ℝ) ^ (1 / 2 : ℝ)) := by rw [Real.log_rpow hn_pos]
      _ ≤ Real.log ((n : ℝ) / (k : ℝ)) :=
          Real.log_le_log (Real.rpow_pos_of_pos hn_pos _) hdiv_ge
  have hk_ge_nr :
      ((1 / (4 * (m : ℝ) * (2 : ℝ) ^ r)) ^ (1 / (r : ℝ))) * (n : ℝ) ^ (1 / (r : ℝ)) ≤ (k : ℝ) := by
    have hn_lt_nat : n < 4 * m * 2 ^ r * k ^ r := by
      have h1 : n < (2 * m) * (M + 1) := by
        have hlt := Nat.lt_div_mul_add (a := n) (b := 2 * m) (by omega)
        calc n < M * (2 * m) + 2 * m := hlt
          _ = (2 * m) * (M + 1) := by ring
      have h2 : M + 1 ≤ 2 * M := by omega
      have h3 : M < (k + 1) ^ r := by
        have hlt := lt_pow_minRootUpper (n := M) hr1
        have heq : K = k + 1 := by dsimp only [k]; omega
        rwa [← heq]
      have h4 : (k + 1) ^ r ≤ (2 * k) ^ r := Nat.pow_le_pow_left (by omega) r
      have h5 : (2 * k) ^ r = 2 ^ r * k ^ r := Nat.mul_pow 2 k r
      have hM_lt : M < 2 ^ r * k ^ r := lt_of_lt_of_le h3 (h4.trans h5.le)
      calc n < (2 * m) * (M + 1) := h1
        _ ≤ (2 * m) * (2 * M) := Nat.mul_le_mul_left _ h2
        _ ≤ (2 * m) * (2 * (2 ^ r * k ^ r)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 hM_lt.le)
        _ = 4 * m * 2 ^ r * k ^ r := by ring
    have hn_le_r : (n : ℝ) ≤ (4 * (m : ℝ) * (2 : ℝ) ^ r) * (k : ℝ) ^ (r : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast hn_lt_nat.le
    have hdiv_r : (1 / (4 * (m : ℝ) * (2 : ℝ) ^ r)) * (n : ℝ) ≤ (k : ℝ) ^ (r : ℝ) := by
      have hden_pos : (0 : ℝ) < 4 * (m : ℝ) * (2 : ℝ) ^ r := by positivity
      calc (1 / (4 * (m : ℝ) * (2 : ℝ) ^ r)) * (n : ℝ)
          ≤ (1 / (4 * (m : ℝ) * (2 : ℝ) ^ r)) *
              ((4 * (m : ℝ) * (2 : ℝ) ^ r) * (k : ℝ) ^ (r : ℝ)) :=
            mul_le_mul_of_nonneg_left hn_le_r (one_div_nonneg.2 hden_pos.le)
        _ = (k : ℝ) ^ (r : ℝ) := by field_simp
    calc ((1 / (4 * (m : ℝ) * (2 : ℝ) ^ r)) ^ (1 / (r : ℝ))) * (n : ℝ) ^ (1 / (r : ℝ))
        = ((1 / (4 * (m : ℝ) * (2 : ℝ) ^ r)) * (n : ℝ)) ^ (1 / (r : ℝ)) := by
            rw [← Real.mul_rpow (by positivity) hn_pos.le]
      _ ≤ ((k : ℝ) ^ (r : ℝ)) ^ (1 / (r : ℝ)) :=
            Real.rpow_le_rpow (by positivity) hdiv_r (by positivity)
      _ = (k : ℝ) := by
            rw [← Real.rpow_mul hk_pos_r.le, mul_one_div_cancel hr_pos.ne', Real.rpow_one]
  have hlogn_pos : 0 ≤ Real.log n := (Real.log_pos (by exact_mod_cast (show 1 < n by omega))).le
  have hexp_le :
      Real.exp (c * (n : ℝ) ^ (1 / (r : ℝ)) * Real.log n) ≤ ((n : ℝ) / (k : ℝ)) ^ k := by
    have hdiv_pos : (0 : ℝ) < (n : ℝ) / (k : ℝ) := div_pos hn_pos hk_pos_r
    rw [← Real.rpow_natCast ((n : ℝ) / (k : ℝ)) k, Real.rpow_def_of_pos hdiv_pos]
    apply Real.exp_le_exp.2
    calc c * (n : ℝ) ^ (1 / (r : ℝ)) * Real.log n
        = (((1 / (4 * (m : ℝ) * (2 : ℝ) ^ r)) ^ (1 / (r : ℝ))) * (n : ℝ) ^ (1 / (r : ℝ))) *
            ((1 / 2 : ℝ) * Real.log n) := by dsimp only [c]; ring
      _ ≤ (k : ℝ) * Real.log ((n : ℝ) / (k : ℝ)) :=
            mul_le_mul hk_ge_nr hlog_ge (by positivity) hk_pos_r.le
      _ = Real.log ((n : ℝ) / (k : ℝ)) * (k : ℝ) := mul_comm _ _
  exact ⟨k, hk1, hk4, hper, hexp_le.trans (choose_ge_div_pow hk1 hkn)⟩

/-- **Theorem 1 (Optimal Bounds for Symmetric Modular Circuits)**:
For every modulus `m > 0` with `r = |m.primeFactors| ≥ 2` distinct prime factors:
1. *(Upper bound)* There exists `c_up > 0` depending only on `m` such that every `n ≥ 2` admits a
   `Sym_n`-symmetric depth-2 `MOD_m`-circuit computing `AND_n` of gate count and total size at
   most `exp(c_up * n^{1/r} * log n)`.
2. *(Lower bound, general non-rigid circuits)* There exist `c_lo > 0` and `N₀ : ℕ` depending only
   on `m` such that for every `n ≥ N₀` and EVERY `Sym_n`-symmetric `MOD_m`-circuit `C` computing
   `AND_n` (without assuming rigidity), `exp(c_lo * n^{1/r} * log n) ≤ C.numGates ≤ C.size`. -/
theorem theorem_1_sym_optimal_bounds {m : ℕ} (hm : 0 < m) (hr : 2 ≤ m.primeFactors.card) :
    let r := m.primeFactors.card
    (∃ c_up : ℝ, 0 < c_up ∧ ∀ n : ℕ, ∃ C : ModCircuit m (Fin n),
      C.depth ≤ 2 ∧ C.IsSymmetric ⊤ ∧ C.Computes andFn ∧
      (2 ≤ n →
        (C.numGates : ℝ) ≤ Real.exp (c_up * (n : ℝ) ^ (1 / (r : ℝ)) * Real.log n) ∧
        (C.size : ℝ) ≤ Real.exp (c_up * (n : ℝ) ^ (1 / (r : ℝ)) * Real.log n))) ∧
    (∃ c_lo : ℝ, 0 < c_lo ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∀ C : ModCircuit m (Fin n), C.IsSymmetric ⊤ → C.Computes andFn →
        Real.exp (c_lo * (n : ℝ) ^ (1 / (r : ℝ)) * Real.log n) ≤ (C.numGates : ℝ) ∧
        Real.exp (c_lo * (n : ℝ) ^ (1 / (r : ℝ)) * Real.log n) ≤ (C.size : ℝ)) := by
  intro r
  refine ⟨theorem_20_sym_depth2_upper_bound hm hr, ?_⟩
  let c_lo := (1 / 2 : ℝ) * ((1 / (4 * (m : ℝ) * (2 : ℝ) ^ r)) ^ (1 / (r : ℝ)))
  refine ⟨c_lo, by positivity, max 9 (2 * m * 2 ^ r), fun n hn C hsym hcomp => ?_⟩
  obtain ⟨C', hrig', hsym', heval', hng', _, _⟩ := lemma_25_rigidify C hsym
  have hcomp' : C'.Computes (andFn : (Fin n → Bool) → Bool) := fun x =>
    (heval' x).trans (hcomp x)
  obtain ⟨k, hk1, hk4, hper, hexp⟩ := exists_k_choose_exp_lower hm hr hn
  have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
  have hlb : n.choose k ≤ C'.numGates := by
    simpa only [Fintype.card_fin] using
      corollary_11_sym_size_lower_bound hm (by rw [Fintype.card_fin]; omega) hk1
        (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega)
        C' hsym' hrig' hcomp'
  have hle_ng : Real.exp (c_lo * (n : ℝ) ^ (1 / (r : ℝ)) * Real.log n) ≤ (C.numGates : ℝ) :=
    hexp.trans (by exact_mod_cast hlb.trans hng')
  have hle_sz : (C.numGates : ℝ) ≤ (C.size : ℝ) := by
    change (C.numGates : ℝ) ≤ ((C.numGates + C.numWires : ℕ) : ℝ)
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) C.numWires]
  exact ⟨hle_ng, hle_ng.trans hle_sz⟩

/-- **Theorem 2 (Optimal Bounds for Nested Block-Symmetric Modular Circuits)**:
For fixed `m > 0` with `r = |m.primeFactors| ≥ 2` and tree height `h ≥ 1`:
1. *(Upper bound)* There exists `c_up > 0` depending only on `m` and `h` such that every branching
   tuple `k : Fin h → ℕ` (`∀ i, 0 < k i`) admits an `Aut(T_n^k)`-symmetric `MOD_m`-circuit of
   depth `≤ 2h` computing `AND_n` of gate count and size at most
   `exp(c_up * kMax^{1/r} * log kMax)`.
2. *(Lower bound, general non-rigid circuits)* There exist `c_lo > 0` and `N₀ : ℕ` depending only
   on `m` such that whenever `∀ i, 8 < k i` and `N₀ ≤ kMax`, EVERY `Aut(T_n^k)`-symmetric
   `MOD_m`-circuit `C` computing `AND_n` (without assuming rigidity) satisfies
   `exp(c_lo * kMax^{1/r} * log kMax) ≤ C.numGates ≤ C.size`. -/
theorem theorem_2_block_optimal_bounds {m h : ℕ} (hm : 0 < m) (hr : 2 ≤ m.primeFactors.card)
    (hh : 1 ≤ h) :
    let r := m.primeFactors.card
    (∃ c_up : ℝ, 0 < c_up ∧ ∀ (k : Fin h → ℕ), (∀ i, 0 < k i) →
      let kMax := (Finset.univ : Finset (Fin h)).sup k
      ∃ C : ModCircuit m (TreeLeaves k),
        C.depth ≤ 2 * h ∧ C.IsSymmetric (treeAut k) ∧ C.Computes andFn ∧
        (2 ≤ kMax →
          (C.numGates : ℝ) ≤ Real.exp (c_up * (kMax : ℝ) ^ (1 / (r : ℝ)) * Real.log kMax) ∧
          (C.size : ℝ) ≤ Real.exp (c_up * (kMax : ℝ) ^ (1 / (r : ℝ)) * Real.log kMax))) ∧
    (∃ c_lo : ℝ, 0 < c_lo ∧ ∃ N₀ : ℕ, ∀ (k : Fin h → ℕ), (∀ i, 8 < k i) →
      let kMax := (Finset.univ : Finset (Fin h)).sup k
      N₀ ≤ kMax → ∀ C : ModCircuit m (TreeLeaves k),
        C.IsSymmetric (treeAut k) → C.Computes andFn →
          Real.exp (c_lo * (kMax : ℝ) ^ (1 / (r : ℝ)) * Real.log kMax) ≤ (C.numGates : ℝ) ∧
          Real.exp (c_lo * (kMax : ℝ) ^ (1 / (r : ℝ)) * Real.log kMax) ≤ (C.size : ℝ)) := by
  intro r
  refine ⟨theorem_24_block_upper_bound hm hr hh, ?_⟩
  let c_lo := (1 / 2 : ℝ) * ((1 / (4 * (m : ℝ) * (2 : ℝ) ^ r)) ^ (1 / (r : ℝ)))
  refine ⟨c_lo, by positivity, max 9 (2 * m * 2 ^ r), fun k hk8 hkMax C hsym hcomp => ?_⟩
  let kMax := (Finset.univ : Finset (Fin h)).sup k
  have hk : ∀ i, 0 < k i := fun i => Nat.lt_trans (by omega) (hk8 i)
  obtain ⟨C', hrig', hsym', heval', hng', _, _⟩ := lemma_25_rigidify C hsym
  have hcomp' : C'.Computes (andFn : (TreeLeaves k → Bool) → Bool) := fun x =>
    (heval' x).trans (hcomp x)
  have hne : (Finset.univ : Finset (Fin h)).Nonempty := ⟨⟨0, hh⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin h)) hne k
  have hk_max_eq : kMax = k i₀ := hi₀
  let B₀ : TreeBlock k := ⟨i₀, fun j => ⟨0, hk j.1⟩⟩
  have hB₀_eq : k B₀.level = kMax := hk_max_eq.symm
  obtain ⟨kB, hkB1, hkB4, hper, hexp⟩ := exists_k_choose_exp_lower hm hr hkMax
  have hlb : kMax.choose kB ≤ C'.numGates := by
    rw [← hB₀_eq]
    exact corollary_15_block_size_lower_bound hk hm B₀ hk8 hkB1
      (by rw [hB₀_eq]; exact hkB4) (by rw [hB₀_eq]; exact hper.le) C' hsym' hrig' hcomp'
  have hle_ng :
      Real.exp (c_lo * (kMax : ℝ) ^ (1 / (r : ℝ)) * Real.log kMax) ≤ (C.numGates : ℝ) :=
    hexp.trans (by exact_mod_cast hlb.trans hng')
  have hle_sz : (C.numGates : ℝ) ≤ (C.size : ℝ) := by
    change (C.numGates : ℝ) ≤ ((C.numGates + C.numWires : ℕ) : ℝ)
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) C.numWires]
  exact ⟨hle_ng, hle_ng.trans hle_sz⟩

/-- **Corollary 3 (Optimal Balanced Block Size)**:
For fixed `m > 0` with `r = |m.primeFactors| ≥ 2` and depth parameter `h ≥ 1`:
1. *(Balanced upper bound)* Choosing uniform branching `k := fun _ : Fin h => b` (`n = b ^ h`
   leaves) gives depth-`2h` `Aut(T_n^k)`-symmetric `MOD_m`-circuits computing `AND_n` of size
   `≤ exp(c_up * n^{1/(h r)} * log n)` for all `b ≥ 2`.
2. *(Balanced lower bound)* For all `b ≥ N₀`, every `Aut(T_n^k)`-symmetric `MOD_m`-circuit
   computing `AND_n` satisfies `exp(c_lo * n^{1/(h r)} * log n) ≤ C.numGates ≤ C.size`.
3. *(Minimax optimality of balanced `k`)* For arbitrary `k : Fin h → ℕ` (`∀ i, 0 < k i`),
   `n := Fintype.card (TreeLeaves k) ≤ kMax ^ h`, hence `n^{1/(h r)} ≤ kMax^{1/r}`. -/
theorem corollary_3_balanced_block_optimal {m h : ℕ} (hm : 0 < m)
    (hr : 2 ≤ m.primeFactors.card) (hh : 1 ≤ h) :
    let r := m.primeFactors.card
    (∃ c_up : ℝ, 0 < c_up ∧ ∀ b : ℕ, 2 ≤ b →
      let k : Fin h → ℕ := fun _ => b
      let n := Fintype.card (TreeLeaves k)
      ∃ C : ModCircuit m (TreeLeaves k),
        C.depth ≤ 2 * h ∧ C.IsSymmetric (treeAut k) ∧ C.Computes andFn ∧
        (C.size : ℝ) ≤ Real.exp (c_up * (n : ℝ) ^ (1 / ((h : ℝ) * r)) * Real.log n)) ∧
    (∃ c_lo : ℝ, 0 < c_lo ∧ ∃ N₀ : ℕ, ∀ b : ℕ, N₀ ≤ b →
      let k : Fin h → ℕ := fun _ => b
      let n := Fintype.card (TreeLeaves k)
      ∀ C : ModCircuit m (TreeLeaves k), C.IsSymmetric (treeAut k) → C.Computes andFn →
        Real.exp (c_lo * (n : ℝ) ^ (1 / ((h : ℝ) * r)) * Real.log n) ≤ (C.numGates : ℝ)) ∧
    (∀ k : Fin h → ℕ, (∀ i, 0 < k i) →
      let n := Fintype.card (TreeLeaves k)
      let kMax := (Finset.univ : Finset (Fin h)).sup k
      (n : ℝ) ^ (1 / ((h : ℝ) * r)) ≤ (kMax : ℝ) ^ (1 / (r : ℝ))) := by
  intro r
  obtain ⟨⟨c_up, hc_up_pos, h_up⟩, ⟨c_lo, hc_lo_pos, N₀, h_lo⟩⟩ :=
    theorem_2_block_optimal_bounds hm hr hh
  have hh_pos : (0 : ℝ) < h := by positivity
  have hr_pos : (0 : ℝ) < r := by positivity
  refine ⟨⟨c_up, hc_up_pos, fun b hb2 => ?_⟩,
    ⟨c_lo / (h : ℝ), div_pos hc_lo_pos hh_pos, max 9 N₀, fun b hbN C hsym hcomp => ?_⟩,
    fun k hk => ?_⟩
  · let k : Fin h → ℕ := fun _ => b
    have hk : ∀ i, 0 < k i := fun _ => Nat.lt_of_lt_of_le (by decide) hb2
    have hkMax_eq : (Finset.univ : Finset (Fin h)).sup k = b := by
      apply le_antisymm
      · exact Finset.sup_le fun _ _ => le_rfl
      · exact Finset.le_sup (f := k) (Finset.mem_univ (⟨0, hh⟩ : Fin h))
    obtain ⟨C, hdep, hsym, hcomp, hbound⟩ := h_up k hk
    refine ⟨C, hdep, hsym, hcomp, ?_⟩
    have hsz := (hbound (by rw [hkMax_eq]; exact hb2)).2
    have hn_eq : Fintype.card (TreeLeaves k) = b ^ h := by
      rw [card_treeLeaves]; simp [k]
    have hb_pos : (0 : ℝ) < b := by positivity
    have hb_rpow : (b : ℝ) ^ (1 / (r : ℝ)) =
        ((Fintype.card (TreeLeaves k) : ℝ)) ^ (1 / ((h : ℝ) * r)) := by
      rw [hn_eq]
      push_cast
      rw [← Real.rpow_natCast (b : ℝ) h, ← Real.rpow_mul hb_pos.le]
      congr 1
      field_simp
    have hlog_le : Real.log b ≤ Real.log (Fintype.card (TreeLeaves k)) := by
      rw [hn_eq]
      apply Real.log_le_log hb_pos
      have : b ≤ b ^ h := Nat.le_self_pow (by omega) b
      exact_mod_cast this
    rw [hkMax_eq] at hsz
    refine hsz.trans (Real.exp_le_exp.2 ?_)
    rw [hb_rpow]
    gcongr
  · let k : Fin h → ℕ := fun _ => b
    have hk8 : ∀ i, 8 < k i := fun _ => lt_of_lt_of_le (by omega) ((le_max_left 9 N₀).trans hbN)
    have hkMax_eq : (Finset.univ : Finset (Fin h)).sup k = b := by
      apply le_antisymm
      · exact Finset.sup_le fun _ _ => le_rfl
      · exact Finset.le_sup (f := k) (Finset.mem_univ (⟨0, hh⟩ : Fin h))
    have hng := (h_lo k hk8 (by rw [hkMax_eq]; exact (le_max_right 9 N₀).trans hbN)
      C hsym hcomp).1
    have hn_eq : Fintype.card (TreeLeaves k) = b ^ h := by
      rw [card_treeLeaves]; simp [k]
    have hb_nat : 0 < b := lt_of_lt_of_le (by decide) ((le_max_left 9 N₀).trans hbN)
    have hb_pos : (0 : ℝ) < b := by positivity
    have hb_rpow : (b : ℝ) ^ (1 / (r : ℝ)) =
        ((Fintype.card (TreeLeaves k) : ℝ)) ^ (1 / ((h : ℝ) * r)) := by
      rw [hn_eq]
      push_cast
      rw [← Real.rpow_natCast (b : ℝ) h, ← Real.rpow_mul hb_pos.le]
      congr 1
      field_simp
    have hlog_eq : Real.log (Fintype.card (TreeLeaves k)) = (h : ℝ) * Real.log b := by
      rw [hn_eq]
      push_cast
      rw [Real.log_pow]
    rw [hkMax_eq] at hng
    refine le_trans (Real.exp_le_exp.2 ?_) hng
    rw [hb_rpow, hlog_eq]
    have hce : (c_lo / (h : ℝ)) *
        ((Fintype.card (TreeLeaves k) : ℝ) ^ (1 / ((h : ℝ) * r))) * ((h : ℝ) * Real.log b) =
        c_lo * ((Fintype.card (TreeLeaves k) : ℝ) ^ (1 / ((h : ℝ) * r))) * Real.log b := by
      field_simp
    exact hce.le
  · let kMax := (Finset.univ : Finset (Fin h)).sup k
    have hn_le : Fintype.card (TreeLeaves k) ≤ kMax ^ h := by
      rw [card_treeLeaves]
      calc ∏ i : Fin h, k i
          ≤ ∏ _i : Fin h, kMax :=
            Finset.prod_le_prod fun i _ => Finset.le_sup (f := k) (Finset.mem_univ i)
        _ = kMax ^ h := by simp
    have hnr : ((Fintype.card (TreeLeaves k) : ℝ)) ≤ (kMax : ℝ) ^ (h : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast hn_le
    calc ((Fintype.card (TreeLeaves k) : ℝ)) ^ (1 / ((h : ℝ) * r))
        ≤ ((kMax : ℝ) ^ (h : ℝ)) ^ (1 / ((h : ℝ) * r)) :=
          Real.rpow_le_rpow (by positivity) hnr (by positivity)
      _ = (kMax : ℝ) ^ (1 / (r : ℝ)) := by
          rw [← Real.rpow_mul (Nat.cast_nonneg _)]
          congr 1
          field_simp

/-- Concrete non-vacuity witness for **Theorem 1** at `m = 6` (`r = 2` distinct prime factors). -/
theorem nonvacuity_sym_m6 :
    ∃ c_up c_lo : ℝ, 0 < c_up ∧ 0 < c_lo ∧ ∃ N₀ : ℕ,
      (∀ n : ℕ, ∃ C : ModCircuit 6 (Fin n),
        C.depth ≤ 2 ∧ C.IsSymmetric ⊤ ∧ C.Computes andFn ∧
        (2 ≤ n →
          (C.size : ℝ) ≤ Real.exp (c_up * (n : ℝ) ^ (1 / (2 : ℝ)) * Real.log n))) ∧
      (∀ n : ℕ, N₀ ≤ n → ∀ C : ModCircuit 6 (Fin n),
        C.IsSymmetric ⊤ → C.Computes andFn →
          Real.exp (c_lo * (n : ℝ) ^ (1 / (2 : ℝ)) * Real.log n) ≤ (C.numGates : ℝ)) := by
  have hm6 : (0 : ℕ) < 6 := by decide
  have hpf6 : (6 : ℕ).primeFactors = {2, 3} := by
    have h6 : (6 : ℕ) = 2 * 3 := by norm_num
    rw [h6, Nat.primeFactors_mul (by decide) (by decide),
      Nat.Prime.primeFactors (by decide), Nat.Prime.primeFactors (by decide)]
    rfl
  have hr2 : (6 : ℕ).primeFactors.card = 2 := by
    rw [hpf6, Finset.card_pair (by decide)]
  have hr_ge2 : 2 ≤ (6 : ℕ).primeFactors.card := by omega
  obtain ⟨⟨c_up, hc_up, h_up⟩, ⟨c_lo, hc_lo, N₀, h_lo⟩⟩ :=
    theorem_1_sym_optimal_bounds hm6 hr_ge2
  refine ⟨c_up, c_lo, hc_up, hc_lo, N₀, fun n => ?_, fun n hn C hsym hcomp => ?_⟩
  · obtain ⟨C, hd, hs, hc, hb⟩ := h_up n
    exact ⟨C, hd, hs, hc, fun hn2 => by simpa [hr2] using (hb hn2).2⟩
  · simpa [hr2] using (h_lo n hn C hsym hcomp).1

/-- Source-note edge-case witness for **Theorem 8**: at `x = 0` (`m = 2`), `n ↦ n.choose 0 % 2`
is constantly `1`, which has period `1 < choosePeriod 2 0 = 2`. Hence `1 ≤ x` is necessary for
minimality of `choosePeriod m x`. -/
theorem sourceNote_theorem8_x_zero_counterexample :
    IsPeriodic (fun n => n.choose 0 % 2) 1 ∧ 1 < choosePeriod 2 0 := by
  refine ⟨⟨by decide, fun n => by simp⟩, ?_⟩
  have hcp : choosePeriod 2 0 = 2 := choosePeriod_zero 2
  omega

/-- Source-note edge-case witness for **Theorem 10**: at `n = 1` (`m = 6`, `s = 0`), a single
input gate computes `AND_1` with all supports of size `0 ≤ s`, showing `hn2 : 2 ≤ n` and strict
periodicity `choosePeriod m s < n` are genuinely required (`choosePeriod 6 0 = 6 ≥ 1`). -/
theorem sourceNote_theorem10_n_one_counterexample :
    ∃ C : ModCircuit 6 (Fin 1), C.IsSymmetric ⊤ ∧ C.IsRigid ∧
      C.Computes (andFn : (Fin 1 → Bool) → Bool) ∧ 1 ≤ choosePeriod 6 0 := by
  let C1 : ModCircuit 6 (Fin 1) :=
    { numGates := 1
      label := fun _ => GateLabel.input 0
      wireMult := fun _ _ => 0
      rank := fun _ => 0
      outputGate := 0
      rank_lt_of_wire := fun _ _ hw => by simp at hw
      input_no_wires := fun _ _ _ _ => rfl
      input_unique := fun x => ⟨0, by simp [Fin.eq_zero x], fun g _ => Fin.eq_zero g⟩ }
  refine ⟨C1, ?_, ?_, ?_, ?_⟩
  · intro π _
    refine ⟨1, ?_⟩
    apply Equiv.Perm.ext
    intro x
    exact (Fin.eq_zero (C1.actionHom 1 x)).trans (Fin.eq_zero (π x)).symm
  · intro σ₁ σ₂ _
    apply Subtype.ext
    apply Equiv.Perm.ext
    intro g
    simp [Fin.eq_zero (σ₁.1 g), Fin.eq_zero (σ₂.1 g)]
  · intro x
    change C1.evalGate x 0 = andFn x
    rw [C1.evalGate_input x rfl]
    rw [Bool.eq_iff_iff, andFn_eq_true_iff, hammingWeight_eq_card]
    constructor
    · intro hx0
      rw [Finset.card_eq_iff_eq_univ, Finset.eq_univ_iff_forall]
      intro i
      rw [Finset.mem_filter, Fin.eq_zero i]
      exact ⟨Finset.mem_univ _, hx0⟩
    · intro hcard
      rw [Finset.card_eq_iff_eq_univ, Finset.eq_univ_iff_forall] at hcard
      have h0 := (Finset.mem_filter.1 (hcard 0)).2
      exact h0
  · exact choosePeriod_pos (by decide) 0

end

end Papers.lipics_icalp_2026_187
