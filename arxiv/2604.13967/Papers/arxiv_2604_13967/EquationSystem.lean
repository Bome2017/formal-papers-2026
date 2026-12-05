module

public import Papers.arxiv_2604_13967.FiberPairCount
public import Papers.arxiv_2604_13967.OffDiagCharSum

/-!
# Section 2.3: Power-Sum System Solution Counts $n_3, n_4, N_4$ (Lemmas 4 and 5)

This module combines the fiber pair-count formula from `Papers.arxiv_2604_13967.FiberPairCount`
with the off-diagonal rational-invariant character sums from
`Papers.arxiv_2604_13967.OffDiagCharSum` to establish the explicit formulas for the number of
solutions $n_3, n_4, N_4$ to the power-sum equation systems at the Niho exponent $d = 3q - 2$ over
$\mathbb{F}_{q^2}$ ($q = 2^m$, $m \ge 1$) in Lemma 4 and Lemma 5
of Haode Yan and Kangquan Li, *A class of locally differentially $4$-uniform power functions with
Niho exponents* (`arXiv:2604.13967v1`).

## Main declarations

- `Papers.arxiv_2604_13967.sameDiffPairs_eq_of_even`,
  `Papers.arxiv_2604_13967.sameDiffPairs_int_eq_of_even`,
  `Papers.arxiv_2604_13967.sameDiffPairs_eq_of_odd`,
  `Papers.arxiv_2604_13967.sameDiffPairs_int_eq_of_odd`:
  second moment $\sum_{b \in F} \delta_F(1, b)^2 = 4q^2 - (\tau_m + 2)q + 1$ (even $m$) and
  $4q^2 - (\tau_m + 2)q + 5$ (odd $m$).
- `Papers.arxiv_2604_13967.systemN4_niho_of_even`,
  `Papers.arxiv_2604_13967.systemN4_niho_int_of_even`,
  `Papers.arxiv_2604_13967.systemN4_niho_of_odd`,
  `Papers.arxiv_2604_13967.systemN4_niho_int_of_odd`,
  `Papers.arxiv_2604_13967.lemma5_systemN4`: **Lemma 5**.
- `Papers.arxiv_2604_13967.systemN4Units_niho_of_even`,
  `Papers.arxiv_2604_13967.systemN4Units_niho_int_of_even`,
  `Papers.arxiv_2604_13967.systemNr_four_niho_of_even`,
  `Papers.arxiv_2604_13967.systemN4Units_niho_of_odd`,
  `Papers.arxiv_2604_13967.systemN4Units_niho_int_of_odd`,
  `Papers.arxiv_2604_13967.systemNr_four_niho_of_odd`,
  `Papers.arxiv_2604_13967.lemma4_systemN3_and_systemN4Units`: **Lemma 4**.

## Source correspondence

- `locally4.tex`, Section 2.3 (lines 446–498):
  - Lemma 4 (`\label{xiaeqn}`, lines 456–471)
  - Lemma 5 (`\label{N4}`, lines 473–498)

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_13967

section EquationSystemCounts

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {q m : ℕ}

/-- When $q = 2^m$, $q \cdot \tau_m = \mathrm{tauIntSeq}(m)$ in $\mathbb{Q}$. -/
theorem q_mul_tauSeq_eq_tauIntSeq (hq : q = 2 ^ m) :
    (q : ℚ) * tauSeq m = (tauIntSeq m : ℚ) := by
  have h := two_pow_mul_tauSeq_eq_intCast m
  have hq_cast : (q : ℚ) = (2 : ℚ) ^ m := by exact_mod_cast hq
  rwa [← hq_cast] at h

/-- For even $m \ge 1$ ($q = 2^m$, $|F| = q^2$), the pair count
$\mathrm{sameDiffPairs}\ F\ q = \sum_{b \in F} \delta_F(1, b)^2$ equals
$4q^2 - (\tau_m + 2)q + 1$ in $\mathbb{Q}$ (Section 3, line 606). -/
theorem sameDiffPairs_eq_of_even (hq : q = 2 ^ m) (hm : 1 ≤ m) (heven : Even m)
    (hcard : Fintype.card F = q ^ 2) :
    (sameDiffPairs F q : ℚ) = 4 * (q : ℚ) ^ 2 - (tauSeq m + 2) * (q : ℚ) + 1 := by
  have hC := sameDiffPairs_eq_offDiagXiFinset_charSum (F := F) hq hm hcard
  rw [diffTableCount_nihoPowerFun_one_one hq hm heven hcard,
    card_offDiagXiFinset_of_even hq hm heven hcard,
    sum_offDiagXiFinset_v2Xi_eq_v1Xi hq hm hcard,
    sum_offDiagXiFinset_v1Xi_of_even hq hm heven hcard,
    sum_offDiagXiFinset_v1Xi_add_v2Xi_of_even hq hm heven hcard] at hC
  have hC' : ((sameDiffPairs F q : ℚ) : ℂ) =
      ((4 * (q : ℚ) ^ 2 - (tauSeq m + 2) * (q : ℚ) + 1 : ℚ) : ℂ) := by
    push_cast
    linear_combination hC
  exact_mod_cast hC'

/-- Integer form of `sameDiffPairs_eq_of_even`: for even $m \ge 1$,
$\mathrm{sameDiffPairs}\ F\ q = 4q^2 - (\mathrm{tauIntSeq}(m) + 2q) + 1$ in $\mathbb{Z}$. -/
theorem sameDiffPairs_int_eq_of_even (hq : q = 2 ^ m) (hm : 1 ≤ m) (heven : Even m)
    (hcard : Fintype.card F = q ^ 2) :
    (sameDiffPairs F q : ℤ) = 4 * (q : ℤ) ^ 2 - (tauIntSeq m + 2 * (q : ℤ)) + 1 := by
  have hQ := sameDiffPairs_eq_of_even (F := F) hq hm heven hcard
  have htau := q_mul_tauSeq_eq_tauIntSeq hq
  have hQ' : ((sameDiffPairs F q : ℤ) : ℚ) =
      ((4 * (q : ℤ) ^ 2 - (tauIntSeq m + 2 * (q : ℤ)) + 1 : ℤ) : ℚ) := by
    push_cast
    linear_combination hQ - htau
  exact_mod_cast hQ'

/-- For odd $m \ge 1$ ($q = 2^m$, $|F| = q^2$), the pair count
$\mathrm{sameDiffPairs}\ F\ q = \sum_{b \in F} \delta_F(1, b)^2$ equals
$4q^2 - (\tau_m + 2)q + 5$ in $\mathbb{Q}$. -/
theorem sameDiffPairs_eq_of_odd (hq : q = 2 ^ m) (hm : 1 ≤ m) (hodd : Odd m)
    (hcard : Fintype.card F = q ^ 2) :
    (sameDiffPairs F q : ℚ) = 4 * (q : ℚ) ^ 2 - (tauSeq m + 2) * (q : ℚ) + 5 := by
  have hC := sameDiffPairs_eq_offDiagXiFinset_charSum (F := F) hq hm hcard
  rw [diffTableCount_nihoPowerFun_one_one_of_odd hq hm hodd hcard,
    card_offDiagXiFinset_of_odd hq hm hodd hcard,
    sum_offDiagXiFinset_v2Xi_eq_v1Xi hq hm hcard,
    sum_offDiagXiFinset_v1Xi_of_odd hq hm hodd hcard,
    sum_offDiagXiFinset_v1Xi_add_v2Xi_of_odd hq hm hodd hcard] at hC
  have hC' : ((sameDiffPairs F q : ℚ) : ℂ) =
      ((4 * (q : ℚ) ^ 2 - (tauSeq m + 2) * (q : ℚ) + 5 : ℚ) : ℂ) := by
    push_cast at hC ⊢
    linear_combination hC
  exact_mod_cast hC'

/-- Integer form of `sameDiffPairs_eq_of_odd`: for odd $m \ge 1$,
$\mathrm{sameDiffPairs}\ F\ q = 4q^2 - (\mathrm{tauIntSeq}(m) + 2q) + 5$ in $\mathbb{Z}$. -/
theorem sameDiffPairs_int_eq_of_odd (hq : q = 2 ^ m) (hm : 1 ≤ m) (hodd : Odd m)
    (hcard : Fintype.card F = q ^ 2) :
    (sameDiffPairs F q : ℤ) = 4 * (q : ℤ) ^ 2 - (tauIntSeq m + 2 * (q : ℤ)) + 5 := by
  have hQ := sameDiffPairs_eq_of_odd (F := F) hq hm hodd hcard
  have htau := q_mul_tauSeq_eq_tauIntSeq hq
  have hQ' : ((sameDiffPairs F q : ℤ) : ℚ) =
      ((4 * (q : ℤ) ^ 2 - (tauIntSeq m + 2 * (q : ℤ)) + 5 : ℤ) : ℚ) := by
    push_cast
    linear_combination hQ - htau
  exact_mod_cast hQ'

/-- **Lemma 5 (even $m$)** (`\label{N4}`, `locally4.tex`
lines 473–488): for $q = 2^m$ with $m \ge 1$ even and $|F| = q^2$, the number of solutions
$N_4$ in $F^4$ to $x_1 + x_2 + x_3 + x_4 = 0$ and $x_1^d + x_2^d + x_3^d + x_4^d = 0$ at
$d = 3q - 2$ is $N_4 = 1 + (5q^2 - (\tau_m + 2)q + 2)(q^2 - 1)$. -/
theorem systemN4_niho_of_even (hq : q = 2 ^ m) (hm : 1 ≤ m) (heven : Even m)
    (hcard : Fintype.card F = q ^ 2) :
    (systemN4 F (3 * q - 2) : ℚ) =
      1 + (5 * (q : ℚ) ^ 2 - (tauSeq m + 2) * (q : ℚ) + 2) * ((q : ℚ) ^ 2 - 1) := by
  have : CharP F 2 := charP_two_of_card_eq hq hm hcard
  have hq2 : 2 ≤ q := two_le_of_card_eq_sq hcard
  have hq_sq : 1 ≤ q ^ 2 := by nlinarith
  have hN4 := systemN4_niho_eq_add_mul_sameDiffPairs (F := F) q
  rw [hcard] at hN4
  have hN4_rat : (systemN4 F (3 * q - 2) : ℚ) =
      ((q : ℚ) ^ 2) ^ 2 + ((q : ℚ) ^ 2 - 1) * (sameDiffPairs F q : ℚ) := by
    have hcast : (systemN4 F (3 * q - 2) : ℚ) =
        (((q ^ 2) ^ 2 + (q ^ 2 - 1) * sameDiffPairs F q : ℕ) : ℚ) := by
      exact_mod_cast hN4
    rw [hcast, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hq_sq]
    push_cast
    rfl
  rw [hN4_rat, sameDiffPairs_eq_of_even hq hm heven hcard]
  ring

/-- Integer form of Lemma 5 for even $m \ge 1$. -/
theorem systemN4_niho_int_of_even (hq : q = 2 ^ m) (hm : 1 ≤ m) (heven : Even m)
    (hcard : Fintype.card F = q ^ 2) :
    (systemN4 F (3 * q - 2) : ℤ) =
      1 + (5 * (q : ℤ) ^ 2 - (tauIntSeq m + 2 * (q : ℤ)) + 2) * ((q : ℤ) ^ 2 - 1) := by
  have hQ := systemN4_niho_of_even (F := F) hq hm heven hcard
  have htau := q_mul_tauSeq_eq_tauIntSeq hq
  have hQ' : ((systemN4 F (3 * q - 2) : ℤ) : ℚ) =
      ((1 + (5 * (q : ℤ) ^ 2 - (tauIntSeq m + 2 * (q : ℤ)) + 2) * ((q : ℤ) ^ 2 - 1) : ℤ) : ℚ) := by
    push_cast
    linear_combination hQ - ((q : ℚ) ^ 2 - 1) * htau
  exact_mod_cast hQ'

/-- **Lemma 5 (odd $m$)** (`\label{N4}`, `locally4.tex`
lines 473–488): for $q = 2^m$ with $m \ge 1$ odd and $|F| = q^2$, the number of solutions
$N_4$ in $F^4$ to $x_1 + x_2 + x_3 + x_4 = 0$ and $x_1^d + x_2^d + x_3^d + x_4^d = 0$ at
$d = 3q - 2$ is $N_4 = 1 + (5q^2 - (\tau_m + 2)q + 6)(q^2 - 1)$. -/
theorem systemN4_niho_of_odd (hq : q = 2 ^ m) (hm : 1 ≤ m) (hodd : Odd m)
    (hcard : Fintype.card F = q ^ 2) :
    (systemN4 F (3 * q - 2) : ℚ) =
      1 + (5 * (q : ℚ) ^ 2 - (tauSeq m + 2) * (q : ℚ) + 6) * ((q : ℚ) ^ 2 - 1) := by
  have : CharP F 2 := charP_two_of_card_eq hq hm hcard
  have hq2 : 2 ≤ q := two_le_of_card_eq_sq hcard
  have hq_sq : 1 ≤ q ^ 2 := by nlinarith
  have hN4 := systemN4_niho_eq_add_mul_sameDiffPairs (F := F) q
  rw [hcard] at hN4
  have hN4_rat : (systemN4 F (3 * q - 2) : ℚ) =
      ((q : ℚ) ^ 2) ^ 2 + ((q : ℚ) ^ 2 - 1) * (sameDiffPairs F q : ℚ) := by
    have hcast : (systemN4 F (3 * q - 2) : ℚ) =
        (((q ^ 2) ^ 2 + (q ^ 2 - 1) * sameDiffPairs F q : ℕ) : ℚ) := by
      exact_mod_cast hN4
    rw [hcast, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hq_sq]
    push_cast
    rfl
  rw [hN4_rat, sameDiffPairs_eq_of_odd hq hm hodd hcard]
  ring

/-- Integer form of Lemma 5 for odd $m \ge 1$. -/
theorem systemN4_niho_int_of_odd (hq : q = 2 ^ m) (hm : 1 ≤ m) (hodd : Odd m)
    (hcard : Fintype.card F = q ^ 2) :
    (systemN4 F (3 * q - 2) : ℤ) =
      1 + (5 * (q : ℤ) ^ 2 - (tauIntSeq m + 2 * (q : ℤ)) + 6) * ((q : ℤ) ^ 2 - 1) := by
  have hQ := systemN4_niho_of_odd (F := F) hq hm hodd hcard
  have htau := q_mul_tauSeq_eq_tauIntSeq hq
  have hQ' : ((systemN4 F (3 * q - 2) : ℤ) : ℚ) =
      ((1 + (5 * (q : ℤ) ^ 2 - (tauIntSeq m + 2 * (q : ℤ)) + 6) * ((q : ℤ) ^ 2 - 1) : ℤ) : ℚ) := by
    push_cast
    linear_combination hQ - ((q : ℚ) ^ 2 - 1) * htau
  exact_mod_cast hQ'

/-- **Lemma 5** (`\label{N4}`, `locally4.tex` lines 473–488):
combined parity statement for $N_4$. -/
theorem lemma5_systemN4 (hq : q = 2 ^ m) (hm : 1 ≤ m) (hcard : Fintype.card F = q ^ 2) :
    (Even m →
      (systemN4 F (3 * q - 2) : ℚ) =
        1 + (5 * (q : ℚ) ^ 2 - (tauSeq m + 2) * (q : ℚ) + 2) * ((q : ℚ) ^ 2 - 1)) ∧
    (Odd m →
      (systemN4 F (3 * q - 2) : ℚ) =
        1 + (5 * (q : ℚ) ^ 2 - (tauSeq m + 2) * (q : ℚ) + 6) * ((q : ℚ) ^ 2 - 1)) :=
  ⟨fun heven ↦ systemN4_niho_of_even hq hm heven hcard,
   fun hodd ↦ systemN4_niho_of_odd hq hm hodd hcard⟩

/-- **Lemma 4 ($n_4$, even $m$)** (`\label{xiaeqn}`, `locally4.tex`
lines 464–471): for $q = 2^m$ with $m \ge 1$ even and $|F| = q^2$, the number of solutions
$n_4$ in $(F^*)^4$ to $x_1 + x_2 + x_3 + x_4 = 0$ and $x_1^d + x_2^d + x_3^d + x_4^d = 0$ at
$d = 3q - 2$ is $n_4 = (5q^2 - (\tau_m + 6)q + 4)(q^2 - 1)$. -/
theorem systemN4Units_niho_of_even (hq : q = 2 ^ m) (hm : 1 ≤ m) (heven : Even m)
    (hcard : Fintype.card F = q ^ 2) :
    (systemN4Units F (3 * q - 2) : ℚ) =
      (5 * (q : ℚ) ^ 2 - (tauSeq m + 6) * (q : ℚ) + 4) * ((q : ℚ) ^ 2 - 1) := by
  have : CharP F 2 := charP_two_of_card_eq hq hm hcard
  have hq2 : 2 ≤ q := two_le_of_card_eq_sq hcard
  have hq_sq : 1 ≤ q ^ 2 := by nlinarith
  have hdecomp := systemN4_eq_add_systemN3_add_systemN4Units (F := F) (d := 3 * q - 2) (by omega)
  rw [hcard, systemN3_niho_of_even hq hm heven hcard] at hdecomp
  have hdecomp_rat : (systemN4 F (3 * q - 2) : ℚ) =
      1 + 6 * ((q : ℚ) ^ 2 - 1) + 4 * (((q : ℚ) - 2) * ((q : ℚ) ^ 2 - 1)) +
        (systemN4Units F (3 * q - 2) : ℚ) := by
    have hcast : (systemN4 F (3 * q - 2) : ℚ) =
        ((1 + 6 * (q ^ 2 - 1) + 4 * ((q - 2) * (q ^ 2 - 1)) +
          systemN4Units F (3 * q - 2) : ℕ) : ℚ) := by
      exact_mod_cast hdecomp
    rw [hcast]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat,
      Nat.cast_sub hq_sq, Nat.cast_sub hq2, Nat.cast_pow]
  have hN4 := systemN4_niho_of_even (F := F) hq hm heven hcard
  linear_combination hN4 - hdecomp_rat

/-- Integer form of Lemma 4 ($n_4$) for even $m \ge 1$. -/
theorem systemN4Units_niho_int_of_even (hq : q = 2 ^ m) (hm : 1 ≤ m) (heven : Even m)
    (hcard : Fintype.card F = q ^ 2) :
    (systemN4Units F (3 * q - 2) : ℤ) =
      (5 * (q : ℤ) ^ 2 - (tauIntSeq m + 6 * (q : ℤ)) + 4) * ((q : ℤ) ^ 2 - 1) := by
  have hQ := systemN4Units_niho_of_even (F := F) hq hm heven hcard
  have htau := q_mul_tauSeq_eq_tauIntSeq hq
  have hQ' : ((systemN4Units F (3 * q - 2) : ℤ) : ℚ) =
      (((5 * (q : ℤ) ^ 2 - (tauIntSeq m + 6 * (q : ℤ)) + 4) * ((q : ℤ) ^ 2 - 1) : ℤ) : ℚ) := by
    push_cast
    linear_combination hQ - ((q : ℚ) ^ 2 - 1) * htau
  exact_mod_cast hQ'

/-- `Fin 4 → F` version of Lemma 4 ($n_4$, even $m$). -/
theorem systemNr_four_niho_of_even (hq : q = 2 ^ m) (hm : 1 ≤ m) (heven : Even m)
    (hcard : Fintype.card F = q ^ 2) :
    (systemNr F (3 * q - 2) 4 : ℚ) =
      (5 * (q : ℚ) ^ 2 - (tauSeq m + 6) * (q : ℚ) + 4) * ((q : ℚ) ^ 2 - 1) := by
  rw [systemNr_four_eq, systemN4Units_niho_of_even hq hm heven hcard]

/-- **Lemma 4 ($n_4$, odd $m$)** (`\label{xiaeqn}`, `locally4.tex`
lines 464–471): for $q = 2^m$ with $m \ge 1$ odd and $|F| = q^2$, the number of solutions
$n_4$ in $(F^*)^4$ to $x_1 + x_2 + x_3 + x_4 = 0$ and $x_1^d + x_2^d + x_3^d + x_4^d = 0$ at
$d = 3q - 2$ is $n_4 = (5q^2 - (\tau_m + 6)q)(q^2 - 1)$. -/
theorem systemN4Units_niho_of_odd (hq : q = 2 ^ m) (hm : 1 ≤ m) (hodd : Odd m)
    (hcard : Fintype.card F = q ^ 2) :
    (systemN4Units F (3 * q - 2) : ℚ) =
      (5 * (q : ℚ) ^ 2 - (tauSeq m + 6) * (q : ℚ)) * ((q : ℚ) ^ 2 - 1) := by
  have : CharP F 2 := charP_two_of_card_eq hq hm hcard
  have hq2 : 2 ≤ q := two_le_of_card_eq_sq hcard
  have hq_sq : 1 ≤ q ^ 2 := by nlinarith
  have hdecomp := systemN4_eq_add_systemN3_add_systemN4Units (F := F) (d := 3 * q - 2) (by omega)
  rw [hcard, systemN3_niho_of_odd hq hm hodd hcard] at hdecomp
  have hdecomp_rat : (systemN4 F (3 * q - 2) : ℚ) =
      1 + 6 * ((q : ℚ) ^ 2 - 1) + 4 * ((q : ℚ) * ((q : ℚ) ^ 2 - 1)) +
        (systemN4Units F (3 * q - 2) : ℚ) := by
    have hcast : (systemN4 F (3 * q - 2) : ℚ) =
        ((1 + 6 * (q ^ 2 - 1) + 4 * (q * (q ^ 2 - 1)) +
          systemN4Units F (3 * q - 2) : ℕ) : ℚ) := by
      exact_mod_cast hdecomp
    rw [hcast]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat,
      Nat.cast_sub hq_sq, Nat.cast_pow]
  have hN4 := systemN4_niho_of_odd (F := F) hq hm hodd hcard
  linear_combination hN4 - hdecomp_rat

/-- Integer form of Lemma 4 ($n_4$) for odd $m \ge 1$. -/
theorem systemN4Units_niho_int_of_odd (hq : q = 2 ^ m) (hm : 1 ≤ m) (hodd : Odd m)
    (hcard : Fintype.card F = q ^ 2) :
    (systemN4Units F (3 * q - 2) : ℤ) =
      (5 * (q : ℤ) ^ 2 - (tauIntSeq m + 6 * (q : ℤ))) * ((q : ℤ) ^ 2 - 1) := by
  have hQ := systemN4Units_niho_of_odd (F := F) hq hm hodd hcard
  have htau := q_mul_tauSeq_eq_tauIntSeq hq
  have hQ' : ((systemN4Units F (3 * q - 2) : ℤ) : ℚ) =
      (((5 * (q : ℤ) ^ 2 - (tauIntSeq m + 6 * (q : ℤ))) * ((q : ℤ) ^ 2 - 1) : ℤ) : ℚ) := by
    push_cast
    linear_combination hQ - ((q : ℚ) ^ 2 - 1) * htau
  exact_mod_cast hQ'

/-- `Fin 4 → F` version of Lemma 4 ($n_4$, odd $m$). -/
theorem systemNr_four_niho_of_odd (hq : q = 2 ^ m) (hm : 1 ≤ m) (hodd : Odd m)
    (hcard : Fintype.card F = q ^ 2) :
    (systemNr F (3 * q - 2) 4 : ℚ) =
      (5 * (q : ℚ) ^ 2 - (tauSeq m + 6) * (q : ℚ)) * ((q : ℚ) ^ 2 - 1) := by
  rw [systemNr_four_eq, systemN4Units_niho_of_odd hq hm hodd hcard]

/-- **Lemma 4** (`\label{xiaeqn}`, `locally4.tex` lines 456–471):
complete statement giving both $n_3$ and $n_4$ for even and odd $m \ge 1$. -/
theorem lemma4_systemN3_and_systemN4Units (hq : q = 2 ^ m) (hm : 1 ≤ m)
    (hcard : Fintype.card F = q ^ 2) :
    (Even m →
      systemN3 F (3 * q - 2) = (q - 2) * (q ^ 2 - 1) ∧
      (systemN4Units F (3 * q - 2) : ℚ) =
        (5 * (q : ℚ) ^ 2 - (tauSeq m + 6) * (q : ℚ) + 4) * ((q : ℚ) ^ 2 - 1)) ∧
    (Odd m →
      systemN3 F (3 * q - 2) = q * (q ^ 2 - 1) ∧
      (systemN4Units F (3 * q - 2) : ℚ) =
        (5 * (q : ℚ) ^ 2 - (tauSeq m + 6) * (q : ℚ)) * ((q : ℚ) ^ 2 - 1)) :=
  ⟨fun heven ↦
    ⟨systemN3_niho_of_even hq hm heven hcard,
     systemN4Units_niho_of_even hq hm heven hcard⟩,
   fun hodd ↦
    ⟨systemN3_niho_of_odd hq hm hodd hcard,
     systemN4Units_niho_of_odd hq hm hodd hcard⟩⟩

end EquationSystemCounts

end Papers.arxiv_2604_13967

end
