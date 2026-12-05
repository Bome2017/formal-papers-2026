module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaël Champagne Gareau, Daniel Lemire,
   "Converting an Integer to a Decimal String in Under Two Nanoseconds", arXiv:2604.26019,
   https://arxiv.org/abs/2604.26019, DOI: https://doi.org/10.1002/spe.70079. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_26019.FloorDivision

/-!
# Formalization Counterexamples and Sharp Repairs

This module formalizes compiling counterexamples refuting unguarded claims and typos, together with
sharp domain repairs, for Jaël Champagne Gareau and Daniel Lemire, *Converting an Integer to a
Decimal String in Under Two Nanoseconds* (`main.tex`).

## Main declarations

- **Unguarded constant-finder loop counterexamples**:
  - `Nat.exists_mulDiv_loop_test_div_ne_five`, `Nat.mulDiv_loop_test_passes_and_fails_of_lt`.
- **AVX-512 IFMA ceiling-multiplier counterexamples**:
  - `Nat.ceil_two_pow_52_div_ten_pow_violates_upper_bound`, `Nat.exists_ifma_ceil_failure_k8`,
    `Nat.exists_ifma_ceil_failure_k1`, `Nat.exists_ifma_ceil_failure_range`.
- **Multiplier upper bound `c < m` at `d = 1` vs. `2 ≤ d`**:
  - `Nat.not_exists_lt_mulDiv_coeff_of_divisor_one`, `Nat.mulDiv_coeff_lt_of_two_le`.

## Source correspondence

Corresponds to `main.tex`:
- Section 2, *Division by Constants* (`line 320`):
  `Nat.not_exists_lt_mulDiv_coeff_of_divisor_one`, `Nat.mulDiv_coeff_lt_of_two_le`.
- Section 2, `\label{fig:formula}` (`lines 330–345`):
  `Nat.exists_mulDiv_loop_test_div_ne_five`, `Nat.mulDiv_loop_test_passes_and_fails_of_lt`.
- Section 4, `\label{theorem:main}` (`lines 571–661`) and Section 5.2, `\label{sec:simdalgo}`
  (`line 789`):
  `Nat.ceil_two_pow_52_div_ten_pow_violates_upper_bound`, `Nat.exists_ifma_ceil_failure_k8`,
  `Nat.exists_ifma_ceil_failure_k1`, `Nat.exists_ifma_ceil_failure_range`.

## Formalization notes

- `\label{fig:formula}` (`main.tex` lines 330–345): `find(N, d)` omits the domain condition
  `d ≤ N + 1`. Whenever `2 ≤ N` and `N + 1 < d`, the first iteration `L = 1`,
  `c = (2 ^ 1 + d - 1) / d = 1` passes both the signed loop test (`ra = -1`) and the truncated
  natural test (`ra = 0`), yet fails `N / d = (c * N) / 2 ^ 1` (witnessed concretely at
  `N = 2, d = 5` and proved for all `2 ≤ N`, `N + 1 < d`). Requiring `d ≤ N + 1` repairs the
  algorithm (`Nat.div_eq_mul_div_of_mul_lt`, `Nat.mulDivFind`).
- Section 5.2 (`main.tex` line 789): states the IFMA constants as
  $c_k = \lceil 2^{52} / 10^k \rceil$ rather than $\lfloor 2^{52} / 10^k \rfloor$ (used in lines
  810–813 and 846–875). Because $5 \mid 10^k$ while $5 \nmid 2^{52}$, the ceiling constant satisfies
  $2^{52} < c_k \cdot 10^k$ and $1 / 10^k < c_k / 2^{52}$ for every $k \ge 1$, violating the strict
  upper bound of the multiplicative remainder theorem and failing digit extraction at
  $n = 10^k - 1$ for every $1 \le k \le 8$ (in particular $k = 1$ and $k = 8$).
- Section 2 (`main.tex` line 320): claims "We can require that $c \in [0, m)$." For $d = 1$ and
  any $m > 0$, the lower bound $1 / 1 \le c / m$ (equivalently $m \le c \cdot 1$) precludes
  $c < m$. Under the sharp repair $2 \le d$ (with $0 < m$ and $d \le N + 1$), the upper bound alone
  forces $c < m$.
-/

@[expose] public section

namespace Papers.arxiv_2604_26019

namespace Nat

section LoopTestCounterexamples

/-- Counterexample at `N = 2`, `d = 5` showing the necessity of `d ≤ N + 1` in the constant-finder
loop test: at `L = 1` and `c = (2 ^ L + d - 1) / d = 1`, both the signed test (`ra = -1`) and the
truncated natural test (`ra = 0`) pass, yet at `n = 2 ≤ N` one has `n / d ≠ (c * n) / 2 ^ L`. -/
theorem exists_mulDiv_loop_test_div_ne_five :
    ∃ N d L c n : ℕ, d = 5 ∧ 0 < d ∧ N + 1 < d ∧ L = 1 ∧ c = (2 ^ L + d - 1) / d ∧ n ≤ N ∧
      (c * d : ℤ) * ((N : ℤ) - (((N + 1) % d : ℕ) : ℤ)) <
        (2 ^ L : ℤ) * ((N : ℤ) - (((N + 1) % d : ℕ) : ℤ) + 1) ∧
      c * d * (N - (N + 1) % d) < 2 ^ L * (N - (N + 1) % d + 1) ∧
      n / d ≠ (c * n) / 2 ^ L :=
  ⟨2, 5, 1, 1, 2, rfl, by decide, by decide, rfl, by decide, by decide, by decide, by decide,
    by decide⟩

/-- General refutation of the unguarded constant-finder loop test: for every `N, d : ℕ` with
`2 ≤ N` and `N + 1 < d`, setting `L = 1` and `c = (2 ^ L + d - 1) / d` yields `c = 1`, passes both
the signed and truncated natural loop tests, yet fails `N / d = (c * N) / 2 ^ L`. -/
theorem mulDiv_loop_test_passes_and_fails_of_lt {N d : ℕ} (hN : 2 ≤ N) (hd : N + 1 < d) :
    let L : ℕ := 1
    let c : ℕ := (2 ^ L + d - 1) / d
    c = 1 ∧
      (c * d : ℤ) * ((N : ℤ) - (((N + 1) % d : ℕ) : ℤ)) <
        (2 ^ L : ℤ) * ((N : ℤ) - (((N + 1) % d : ℕ) : ℤ) + 1) ∧
      c * d * (N - (N + 1) % d) < 2 ^ L * (N - (N + 1) % d + 1) ∧
      N / d ≠ (c * N) / 2 ^ L := by
  intro L c
  have hd_ge : 4 ≤ d := by omega
  have hc_eq : c = 1 := by
    change (2 ^ 1 + d - 1) / d = 1
    have hnum : 2 ^ 1 + d - 1 = d + 1 := by omega
    rw [hnum]
    have hge : 1 ≤ (d + 1) / d := Nat.div_pos (by omega) (by omega)
    have hlt : (d + 1) / d < 2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
    omega
  have hmod : (N + 1) % d = N + 1 := Nat.mod_eq_of_lt hd
  refine ⟨hc_eq, ?_, ?_, ?_⟩
  · rw [hc_eq, hmod]
    push_cast
    have hsub : (N : ℤ) - ((N : ℤ) + 1) = -1 := by ring
    rw [hsub]
    change (1 * (d : ℤ)) * (-1) < (2 ^ 1 : ℤ) * (-1 + 1)
    omega
  · rw [hc_eq, hmod]
    have hsub : N - (N + 1) = 0 := by omega
    rw [hsub]
    change 1 * d * 0 < 2 ^ 1 * (0 + 1)
    omega
  · rw [hc_eq]
    have hdiv_zero : N / d = 0 := Nat.div_eq_of_lt (by omega)
    have hdiv_pos : 1 ≤ 1 * N / 2 ^ 1 := by
      rw [Nat.one_mul, Nat.pow_one]
      exact Nat.div_pos hN (by decide)
    rw [hdiv_zero]
    exact Nat.ne_of_lt hdiv_pos

end LoopTestCounterexamples

section IfmaCeilingCounterexamples

/-- For every `k ≥ 1`, the ceiling multiplier `c = (2 ^ 52 + 10 ^ k - 1) / 10 ^ k` satisfies
`2 ^ 52 < c * 10 ^ k` and `(1 : ℝ) / (10 : ℝ) ^ k < (c : ℝ) / ((2 ^ 52 : ℕ) : ℝ)`, violating the
strict upper bound `< 1 / d ^ k` of the multiplicative remainder theorem. -/
theorem ceil_two_pow_52_div_ten_pow_violates_upper_bound {k : ℕ} (hk : 1 ≤ k) :
    let c : ℕ := (2 ^ 52 + 10 ^ k - 1) / 10 ^ k
    2 ^ 52 < c * 10 ^ k ∧ (1 : ℝ) / (10 : ℝ) ^ k < (c : ℝ) / ((2 ^ 52 : ℕ) : ℝ) := by
  intro c
  have hpow_pos : 0 < 10 ^ k := Nat.pow_pos (by decide)
  have hle : 2 ^ 52 ≤ c * 10 ^ k := by
    have hdiv : 10 ^ k * c + (2 ^ 52 + 10 ^ k - 1) % 10 ^ k = 2 ^ 52 + 10 ^ k - 1 :=
      Nat.div_add_mod (2 ^ 52 + 10 ^ k - 1) (10 ^ k)
    have hmod : (2 ^ 52 + 10 ^ k - 1) % 10 ^ k ≤ 10 ^ k - 1 :=
      Nat.le_sub_one_of_lt (Nat.mod_lt _ hpow_pos)
    have hsum : 2 ^ 52 + (10 ^ k - 1) ≤ c * 10 ^ k + (10 ^ k - 1) := by
      calc
        2 ^ 52 + (10 ^ k - 1) = 2 ^ 52 + 10 ^ k - 1 := (Nat.add_sub_assoc hpow_pos _).symm
        _ = 10 ^ k * c + (2 ^ 52 + 10 ^ k - 1) % 10 ^ k := hdiv.symm
        _ ≤ 10 ^ k * c + (10 ^ k - 1) := Nat.add_le_add_left hmod _
        _ = c * 10 ^ k + (10 ^ k - 1) := by rw [Nat.mul_comm]
    exact Nat.le_of_add_le_add_right hsum
  have hne : 2 ^ 52 ≠ c * 10 ^ k := by
    intro heq
    have hpow_eq : 10 ^ k = 10 * 10 ^ (k - 1) := by
      rw [Nat.mul_comm, ← Nat.pow_add_one, Nat.sub_add_cancel hk]
    have hdvd_pow : 5 ∣ 10 ^ k := by
      rw [hpow_eq]
      exact dvd_mul_of_dvd_left (by decide) _
    have hdvd : 5 ∣ 2 ^ 52 := heq ▸ dvd_mul_of_dvd_right hdvd_pow c
    exact (by decide : ¬ 5 ∣ 2 ^ 52) hdvd
  have hlt : 2 ^ 52 < c * 10 ^ k := lt_of_le_of_ne hle hne
  refine ⟨hlt, ?_⟩
  rw [div_lt_div_iff₀ (pow_pos (by norm_num) k) (Nat.cast_pos.mpr (by norm_num)), one_mul]
  exact_mod_cast hlt

/-- Explicit IFMA digit-extraction failure at `k = 8` for the ceiling constant
`c = (2 ^ 52 + 10 ^ 8 - 1) / 10 ^ 8 = 45035997` and `n = 10 ^ 8 - 1 < 10 ^ 8`. -/
theorem exists_ifma_ceil_failure_k8 :
    ∃ c n : ℕ, c = (2 ^ 52 + 10 ^ 8 - 1) / 10 ^ 8 ∧ c = 45035997 ∧ n < 10 ^ 8 ∧
      (n / 10 ^ (8 - 1)) % 10 ≠ (c * n + c) % 2 ^ 52 * 10 / 2 ^ 52 := by
  refine ⟨45035997, 10 ^ 8 - 1, by norm_num, rfl, by norm_num, ?_⟩
  intro h
  norm_num at h

/-- Explicit IFMA digit-extraction failure at `k = 1` for the ceiling constant
`c = (2 ^ 52 + 10 ^ 1 - 1) / 10 ^ 1 = 450359962737050` and `n = 9 < 10 ^ 8`. -/
theorem exists_ifma_ceil_failure_k1 :
    ∃ c n : ℕ, c = (2 ^ 52 + 10 ^ 1 - 1) / 10 ^ 1 ∧ c = 450359962737050 ∧ n < 10 ^ 8 ∧
      (n / 10 ^ (1 - 1)) % 10 ≠ (c * n + c) % 2 ^ 52 * 10 / 2 ^ 52 := by
  refine ⟨450359962737050, 9, by norm_num, rfl, by norm_num, ?_⟩
  intro h
  norm_num at h

/-- For every `1 ≤ k ≤ 8`, the ceiling multiplier `c = (2 ^ 52 + 10 ^ k - 1) / 10 ^ k` fails the
IFMA digit-extraction formula at `n = 10 ^ k - 1 < 10 ^ 8`. -/
theorem exists_ifma_ceil_failure_range {k : ℕ} (hk1 : 1 ≤ k) (hk8 : k ≤ 8) :
    let c : ℕ := (2 ^ 52 + 10 ^ k - 1) / 10 ^ k
    ∃ n < 10 ^ 8, (n / 10 ^ (k - 1)) % 10 ≠ (c * n + c) % 2 ^ 52 * 10 / 2 ^ 52 := by
  intro c
  have hpow_pos : 0 < 10 ^ k := Nat.pow_pos (by decide)
  have hpow_le : 10 ^ k ≤ 10 ^ 8 := Nat.pow_le_pow_right (by decide) hk8
  refine ⟨10 ^ k - 1, by omega, ?_⟩
  set p : ℕ := 10 ^ (k - 1)
  have hp_pos : 0 < p := Nat.pow_pos (by decide)
  have hpow_eq : 10 ^ k = 10 * p := by
    dsimp [p]
    rw [Nat.mul_comm, ← Nat.pow_add_one, Nat.sub_add_cancel hk1]
  have hdiv_lhs : (10 ^ k - 1) / p = 9 := by
    rw [hpow_eq]
    have hge : 9 ≤ (10 * p - 1) / p :=
      (Nat.le_div_iff_mul_le hp_pos).mpr (by omega)
    have hlt : (10 * p - 1) / p < 10 :=
      (Nat.div_lt_iff_lt_mul hp_pos).mpr (by omega)
    omega
  have hlhs : ((10 ^ k - 1) / p) % 10 = 9 := by
    rw [hdiv_lhs]
  have hsucc : c * (10 ^ k - 1) + c = c * 10 ^ k := by
    calc
      c * (10 ^ k - 1) + c = c * (10 ^ k - 1 + 1) := by ring
      _ = c * 10 ^ k := by rw [Nat.sub_add_cancel hpow_pos]
  have hgt : 2 ^ 52 < c * 10 ^ k :=
    (ceil_two_pow_52_div_ten_pow_violates_upper_bound hk1).1
  have hle : c * 10 ^ k ≤ 2 ^ 52 + 10 ^ k - 1 := by
    calc
      c * 10 ^ k = 10 ^ k * ((2 ^ 52 + 10 ^ k - 1) / 10 ^ k) := by rw [Nat.mul_comm]
      _ ≤ 2 ^ 52 + 10 ^ k - 1 := Nat.mul_div_le _ _
  have hle2 : c * 10 ^ k < 2 ^ 52 + 10 ^ 8 := by
    calc
      c * 10 ^ k ≤ 2 ^ 52 + 10 ^ k - 1 := hle
      _ < 2 ^ 52 + 10 ^ k := Nat.sub_lt (Nat.add_pos_right _ hpow_pos) (by decide)
      _ ≤ 2 ^ 52 + 10 ^ 8 := Nat.add_le_add_left hpow_le _
  have hrem_lt : c * 10 ^ k - 2 ^ 52 < 10 ^ 8 :=
    Nat.sub_lt_left_of_lt_add hgt.le hle2
  have hmod : (c * 10 ^ k) % 2 ^ 52 = c * 10 ^ k - 2 ^ 52 := by
    have hsplit : c * 10 ^ k = 2 ^ 52 + (c * 10 ^ k - 2 ^ 52) := (Nat.add_sub_of_le hgt.le).symm
    conv_lhs => rw [hsplit, Nat.add_mod_left]
    exact Nat.mod_eq_of_lt (lt_trans hrem_lt (by norm_num))
  have hrhs_lt : (c * (10 ^ k - 1) + c) % 2 ^ 52 * 10 < 2 ^ 52 := by
    rw [hsucc, hmod]
    calc
      (c * 10 ^ k - 2 ^ 52) * 10 < 10 ^ 8 * 10 := Nat.mul_lt_mul_of_pos_right hrem_lt (by decide)
      _ < 2 ^ 52 := by norm_num
  have hrhs : (c * (10 ^ k - 1) + c) % 2 ^ 52 * 10 / 2 ^ 52 = 0 :=
    Nat.div_eq_of_lt hrhs_lt
  rw [hlhs, hrhs]
  decide

end IfmaCeilingCounterexamples

section MultiplierBoundRepair

/-- Counterexample showing `c < m` is impossible when `d = 1`: for every `m > 0`, no natural
number `c < m` satisfies `(1 : ℝ) / ((1 : ℕ) : ℝ) ≤ (c : ℝ) / (m : ℝ)` and `m ≤ c * 1`. -/
theorem not_exists_lt_mulDiv_coeff_of_divisor_one {m : ℕ} (hm : 0 < m) :
    ¬ ∃ c < m, (1 : ℝ) / ((1 : ℕ) : ℝ) ≤ (c : ℝ) / (m : ℝ) ∧ m ≤ c * 1 := by
  rintro ⟨c, hcm, hreal, _⟩
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hmcR : (m : ℝ) ≤ (c : ℝ) := by
    have hdiv := (le_div_iff₀ hmR).mp hreal
    simpa using hdiv
  have hmc : m ≤ c := Nat.cast_le.mp hmcR
  omega

/-- Sharp repair of the `c < m` bound: whenever `2 ≤ d`, `0 < m`, `d ≤ N + 1`, and
`(c : ℝ) / (m : ℝ) < (1 + 1 / ((N : ℝ) - Real.floorRem ((N + 1 : ℕ) : ℝ) (d : ℝ))) * (1 / (d : ℝ))`,
one necessarily has `c < m`. -/
theorem mulDiv_coeff_lt_of_two_le {d N c m : ℕ}
    (hd : 2 ≤ d) (hm : 0 < m) (hN : d ≤ N + 1)
    (hhi : (c : ℝ) / (m : ℝ) <
      (1 + 1 / ((N : ℝ) - Real.floorRem ((N + 1 : ℕ) : ℝ) (d : ℝ))) * (1 / (d : ℝ))) :
    c < m := by
  have hd_pos : 0 < d := lt_of_lt_of_le (by decide) hd
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  have hdQ : 2 ≤ d * ((N + 1) / d) :=
    le_trans hd (Nat.le_mul_of_pos_right d (Nat.div_pos hN hd_pos))
  have hdiv_mod : d * ((N + 1) / d) + (N + 1) % d = N + 1 := Nat.div_add_mod (N + 1) d
  have hmod_le : (N + 1) % d ≤ N := by omega
  set ra : ℕ := N - (N + 1) % d
  have hra_pos : 0 < ra := by omega
  have hraR : (0 : ℝ) < (ra : ℝ) := Nat.cast_pos.mpr hra_pos
  have hra_cast : (N : ℝ) - Real.floorRem ((N + 1 : ℕ) : ℝ) (d : ℝ) = (ra : ℝ) := by
    rw [Real.floorRem_natCast, ← Nat.cast_sub hmod_le]
  rw [hra_cast] at hhi
  have hrhs_le : (1 + 1 / (ra : ℝ)) * (1 / (d : ℝ)) ≤ 1 := by
    have hra_mul : ra + 1 ≤ d * ra := by
      calc
        ra + 1 ≤ ra + ra := Nat.add_le_add_left hra_pos ra
        _ = 2 * ra := (Nat.two_mul ra).symm
        _ ≤ d * ra := Nat.mul_le_mul_right ra hd
    have hra_mulR : (ra : ℝ) + 1 ≤ (d : ℝ) * (ra : ℝ) := by exact_mod_cast hra_mul
    have hprod_pos : (0 : ℝ) < (d : ℝ) * (ra : ℝ) := mul_pos hdR hraR
    have hfrac : (1 + 1 / (ra : ℝ)) * (1 / (d : ℝ)) = ((ra : ℝ) + 1) / ((d : ℝ) * (ra : ℝ)) := by
      have hra_ne : (ra : ℝ) ≠ 0 := hraR.ne'
      have hd_ne : (d : ℝ) ≠ 0 := hdR.ne'
      field_simp
    rw [hfrac, div_le_one hprod_pos]
    exact hra_mulR
  have hcmR : (c : ℝ) < (m : ℝ) := (div_lt_one hmR).mp (lt_of_lt_of_le hhi hrhs_le)
  exact Nat.cast_lt.mp hcmR

end MultiplierBoundRepair

end Nat

end Papers.arxiv_2604_26019
