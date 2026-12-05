module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ricky Cipollini, "Optimality of Wouter van
   Doorn's Upper Bound for the Mayer-Erdős Farey Problem", arXiv:2607.23302,
   https://arxiv.org/abs/2607.23302. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_23302.Defs

/-!
# Van Doorn's Upper Bound for the Mayer–Erdős Farey Problem

This module formalizes Section 5 (*The upper bound*) of Ricky Cipollini's preprint *Optimality of
Wouter van Doorn's Upper Bound for the Mayer--Erdős Farey Problem* (`arXiv:2607.23302`),
constructing Wouter van Doorn's badly ordered pair in $\mathcal{F}_n$ for $n \ge 4$ and bounding the
number of intervening Farey fractions via a partition by $e = q - 2p$:

- **Van Doorn's badly ordered pair**: `vanDoornLeft` ($L = (2m - 1)/(4m)$) and `vanDoornRight`
  ($R = 2m/(4m - 1)$) with $m = \lfloor n / 4 \rfloor$, exact reduced numerators and denominators,
  membership in `Rat.fareyFinset n`, and `vanDoorn_isBadlyOrdered` for $n \ge 4$.
- **Slope-deviation partition**: exact characterization and cardinality counts for the four regimes
  $e = 0$ (uniquely $1/2$), $e = 1$ (reduced fractions $p / (2p + 1)$ with
  $m \le p \le \lfloor (n - 1) / 2 \rfloor$), $e \ge 2$ (empty for $n \ge 8$, and at most $2/7$ for
  $4 \le n \le 7$), and $e < 0$ (at most two fractions with $e = -1$).
- **Upper bound on $f(n)$**: two-sided bounds on `interveningFareyCount n L R` yielding
  $|(N : \mathbb{R}) - n / 4| \le 6$ for $n \ge 4$ and the uniform upper bound
  `minBadlyOrderedCount_upper_bound` for all $n \in \mathbb{N}$ (noting `minBadlyOrderedCount n`
  vanishes for $n < 4$).

## Main declarations

- `Papers.arxiv_2607_23302.vanDoornLeft`, `Papers.arxiv_2607_23302.vanDoornRight`
- `Papers.arxiv_2607_23302.vanDoornLeft_num_den`,
  `Papers.arxiv_2607_23302.vanDoornRight_num_den`,
  `Papers.arxiv_2607_23302.vanDoornLeft_mem_fareyFinset`,
  `Papers.arxiv_2607_23302.vanDoornRight_mem_fareyFinset`,
  `Papers.arxiv_2607_23302.vanDoorn_isBadlyOrdered`
- `Papers.arxiv_2607_23302.interveningFareyCount_vanDoorn_le`,
  `Papers.arxiv_2607_23302.div_four_le_interveningFareyCount_vanDoorn`,
  `Papers.arxiv_2607_23302.abs_interveningFareyCount_vanDoorn_sub_le`
- `Papers.arxiv_2607_23302.minBadlyOrderedCount_le_div_add`,
  `Papers.arxiv_2607_23302.minBadlyOrderedCount_upper_bound`

## Source correspondence

- `Erdos1005.tex`:
  - Section 5 (`The upper bound`): `vanDoornLeft`, `vanDoornRight`, `vanDoornLeft_num_den`,
    `vanDoornRight_num_den`, `vanDoornLeft_mem_fareyFinset`, `vanDoornRight_mem_fareyFinset`,
    `vanDoorn_isBadlyOrdered`, the `e = q - 2p` partition lemmas,
    `interveningFareyCount_vanDoorn_le`, `div_four_le_interveningFareyCount_vanDoorn`,
    `abs_interveningFareyCount_vanDoorn_sub_le`, `minBadlyOrderedCount_le_div_add`, and
    `minBadlyOrderedCount_upper_bound`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_23302

/-! ### Van Doorn's Badly Ordered Pair -/

/-- The left endpoint $L = (2m - 1) / (4m)$ of van Doorn's badly ordered pair, where
$m = \lfloor n / 4 \rfloor$. -/
def vanDoornLeft (n : ℕ) : ℚ :=
  (2 * ((n / 4 : ℕ) : ℚ) - 1) / (4 * ((n / 4 : ℕ) : ℚ))

/-- Definitional unfolding of `vanDoornLeft`. -/
lemma vanDoornLeft_def (n : ℕ) :
    vanDoornLeft n = (2 * ((n / 4 : ℕ) : ℚ) - 1) / (4 * ((n / 4 : ℕ) : ℚ)) :=
  rfl

/-- The right endpoint $R = (2m) / (4m - 1)$ of van Doorn's badly ordered pair, where
$m = \lfloor n / 4 \rfloor$. -/
def vanDoornRight (n : ℕ) : ℚ :=
  (2 * ((n / 4 : ℕ) : ℚ)) / (4 * ((n / 4 : ℕ) : ℚ) - 1)

/-- Definitional unfolding of `vanDoornRight`. -/
lemma vanDoornRight_def (n : ℕ) :
    vanDoornRight n = (2 * ((n / 4 : ℕ) : ℚ)) / (4 * ((n / 4 : ℕ) : ℚ) - 1) :=
  rfl

private lemma coprime_two_mul_sub_one_four_mul {m : ℕ} (hm : 1 ≤ m) :
    Nat.Coprime (2 * m - 1) (4 * m) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  set g := Nat.gcd (2 * m - 1) (4 * m)
  have hg1 : g ∣ 2 * m - 1 := Nat.gcd_dvd_left _ _
  have hg2 : g ∣ 4 * m := Nat.gcd_dvd_right _ _
  have h4m : 2 * (2 * m - 1) + 2 = 4 * m := by omega
  have hg_dvd_two : g ∣ 2 := (Nat.dvd_add_right (hg1.mul_left 2)).mp (h4m ▸ hg2)
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ (by omega)
  have hg_le : g ≤ 2 := Nat.le_of_dvd (by decide) hg_dvd_two
  rcases (by omega : g = 1 ∨ g = 2) with h1 | h2
  · exact h1
  · exfalso
    rw [h2] at hg1
    obtain ⟨k, hk⟩ := hg1
    omega

private lemma coprime_two_mul_four_mul_sub_one {m : ℕ} (hm : 1 ≤ m) :
    Nat.Coprime (2 * m) (4 * m - 1) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  set g := Nat.gcd (2 * m) (4 * m - 1)
  have hg1 : g ∣ 2 * m := Nat.gcd_dvd_left _ _
  have hg2 : g ∣ 4 * m - 1 := Nat.gcd_dvd_right _ _
  have h4m : (4 * m - 1) + 1 = 2 * (2 * m) := by omega
  exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_right hg2).mp (h4m ▸ hg1.mul_left 2))

private lemma coprime_self_two_mul_add_one (p : ℕ) : Nat.Coprime p (2 * p + 1) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  exact Nat.eq_one_of_dvd_one
    ((Nat.dvd_add_right ((Nat.gcd_dvd_left p (2 * p + 1)).mul_left 2)).mp
      (Nat.gcd_dvd_right p (2 * p + 1)))

private lemma num_natCast_div_eq_of_coprime {p q : ℕ} (hq : 1 ≤ q) (hcop : Nat.Coprime p q) :
    ((p : ℚ) / (q : ℚ)).num = (p : ℤ) := by
  have hnum : (((p : ℤ) : ℚ) / ((q : ℤ) : ℚ)).num = (p : ℤ) :=
    Rat.num_div_eq_of_coprime (by exact_mod_cast hq) (by simpa using hcop)
  simpa using hnum

private lemma den_natCast_div_eq_of_coprime {p q : ℕ} (hq : 1 ≤ q) (hcop : Nat.Coprime p q) :
    ((p : ℚ) / (q : ℚ)).den = q := by
  have hden : ((((p : ℤ) : ℚ) / ((q : ℤ) : ℚ)).den : ℤ) = (q : ℤ) :=
    Rat.den_div_eq_of_coprime (by exact_mod_cast hq) (by simpa using hcop)
  exact Int.ofNat_inj.mp (by simpa using hden)

/-- For `n ≥ 4`, the reduced numerator and denominator of `vanDoornLeft n` are `2 * (n / 4) - 1`
and `4 * (n / 4)`. -/
theorem vanDoornLeft_num_den {n : ℕ} (hn : 4 ≤ n) :
    (vanDoornLeft n).num = 2 * ((n / 4 : ℕ) : ℤ) - 1 ∧ (vanDoornLeft n).den = 4 * (n / 4) := by
  set m := n / 4
  have hm : 1 ≤ m := by omega
  have hcop : Nat.Coprime (2 * m - 1) (4 * m) := coprime_two_mul_sub_one_four_mul hm
  have hcast : vanDoornLeft n = (((2 * m - 1 : ℕ) : ℚ) / ((4 * m : ℕ) : ℚ)) := by
    rw [vanDoornLeft_def]
    have h2m : 1 ≤ 2 * m := by omega
    rw [Nat.cast_sub h2m]
    push_cast
    rfl
  rw [hcast]
  refine ⟨?_, den_natCast_div_eq_of_coprime (by omega) hcop⟩
  rw [num_natCast_div_eq_of_coprime (by omega) hcop]
  have h2m : 1 ≤ 2 * m := by omega
  omega

/-- For `n ≥ 4`, the reduced numerator and denominator of `vanDoornRight n` are `2 * (n / 4)` and
`4 * (n / 4) - 1`. -/
theorem vanDoornRight_num_den {n : ℕ} (hn : 4 ≤ n) :
    (vanDoornRight n).num = 2 * ((n / 4 : ℕ) : ℤ) ∧ (vanDoornRight n).den = 4 * (n / 4) - 1 := by
  set m := n / 4
  have hm : 1 ≤ m := by omega
  have hcop : Nat.Coprime (2 * m) (4 * m - 1) := coprime_two_mul_four_mul_sub_one hm
  have hcast : vanDoornRight n = (((2 * m : ℕ) : ℚ) / ((4 * m - 1 : ℕ) : ℚ)) := by
    rw [vanDoornRight_def]
    have h4m : 1 ≤ 4 * m := by omega
    rw [Nat.cast_sub h4m]
    push_cast
    rfl
  rw [hcast]
  refine ⟨?_, den_natCast_div_eq_of_coprime (by omega) hcop⟩
  rw [num_natCast_div_eq_of_coprime (by omega) hcop]
  push_cast
  rfl

/-- For `n ≥ 4`, `vanDoornLeft n` lies in `Rat.fareyFinset n`. -/
theorem vanDoornLeft_mem_fareyFinset {n : ℕ} (hn : 4 ≤ n) :
    vanDoornLeft n ∈ Rat.fareyFinset n := by
  rw [Rat.mem_fareyFinset]
  have hm : 1 ≤ n / 4 := by omega
  have hmQ : (1 : ℚ) ≤ ((n / 4 : ℕ) : ℚ) := by exact_mod_cast hm
  have hden := (vanDoornLeft_num_den hn).2
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [vanDoornLeft_def]
    exact div_nonneg (by linarith) (by linarith)
  · rw [vanDoornLeft_def, div_le_one (by linarith)]
    linarith
  · rw [hden]
    omega

/-- For `n ≥ 4`, `vanDoornRight n` lies in `Rat.fareyFinset n`. -/
theorem vanDoornRight_mem_fareyFinset {n : ℕ} (hn : 4 ≤ n) :
    vanDoornRight n ∈ Rat.fareyFinset n := by
  rw [Rat.mem_fareyFinset]
  have hm : 1 ≤ n / 4 := by omega
  have hmQ : (1 : ℚ) ≤ ((n / 4 : ℕ) : ℚ) := by exact_mod_cast hm
  have hden := (vanDoornRight_num_den hn).2
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [vanDoornRight_def]
    exact div_nonneg (by linarith) (by linarith)
  · rw [vanDoornRight_def, div_le_one (by linarith)]
    linarith
  · rw [hden]
    omega

/-- For `n ≥ 4`, `vanDoornLeft n < vanDoornRight n`. -/
theorem vanDoorn_lt {n : ℕ} (hn : 4 ≤ n) : vanDoornLeft n < vanDoornRight n := by
  have hm : 1 ≤ n / 4 := by omega
  have hmQ : (1 : ℚ) ≤ ((n / 4 : ℕ) : ℚ) := by exact_mod_cast hm
  rw [vanDoornLeft_def, vanDoornRight_def, div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- For every `n ≥ 4`, `(vanDoornLeft n, vanDoornRight n)` is a badly ordered pair. -/
theorem vanDoorn_isBadlyOrdered {n : ℕ} (hn : 4 ≤ n) :
    IsBadlyOrdered (vanDoornLeft n) (vanDoornRight n) := by
  rw [isBadlyOrdered_def]
  have hL := vanDoornLeft_num_den hn
  have hR := vanDoornRight_num_den hn
  exact ⟨vanDoorn_lt hn, by omega, by omega⟩

/-! ### Slope-Deviation Partition and Counting Analysis -/

private lemma vanDoorn_cross_bounds {n : ℕ} (hn : 4 ≤ n) {r : ℚ}
    (hr : r ∈ Rat.fareyFinset n) (hL : vanDoornLeft n < r) (hR : r < vanDoornRight n) :
    0 < r.num ∧
      (2 * ((n / 4 : ℕ) : ℤ) - 1) * (r.den : ℤ) < 4 * ((n / 4 : ℕ) : ℤ) * r.num ∧
      (4 * ((n / 4 : ℕ) : ℤ) - 1) * r.num < 2 * ((n / 4 : ℕ) : ℤ) * (r.den : ℤ) ∧
      (r.den : ℤ) ≤ 4 * ((n / 4 : ℕ) : ℤ) + 3 := by
  have hm : 1 ≤ n / 4 := by omega
  have hmQ : (1 : ℚ) ≤ ((n / 4 : ℕ) : ℚ) := by exact_mod_cast hm
  have hL_pos : 0 < vanDoornLeft n := by
    rw [vanDoornLeft_def]
    exact div_pos (by linarith) (by linarith)
  have hr_pos : 0 < r := hL_pos.trans hL
  have hr_num_pos : 0 < r.num := Rat.num_pos.mpr hr_pos
  have hd_posQ : (0 : ℚ) < (r.den : ℚ) := Nat.cast_pos.mpr r.pos
  have hL_cross : (2 * ((n / 4 : ℕ) : ℤ) - 1) * (r.den : ℤ) < 4 * ((n / 4 : ℕ) : ℤ) * r.num := by
    rw [vanDoornLeft_def, ← Rat.num_div_den r, div_lt_div_iff₀ (by linarith) hd_posQ] at hL
    rw [← Int.cast_lt (R := ℚ)]
    simp only [Int.cast_mul, Int.cast_sub, Int.cast_ofNat, Int.cast_natCast, Int.cast_one]
    linarith
  have hR_cross : (4 * ((n / 4 : ℕ) : ℤ) - 1) * r.num < 2 * ((n / 4 : ℕ) : ℤ) * (r.den : ℤ) := by
    rw [vanDoornRight_def, ← Rat.num_div_den r, div_lt_div_iff₀ hd_posQ (by linarith)] at hR
    rw [← Int.cast_lt (R := ℚ)]
    simp only [Int.cast_mul, Int.cast_sub, Int.cast_ofNat, Int.cast_natCast, Int.cast_one]
    linarith
  have hden_le : r.den ≤ n := (Rat.mem_fareyFinset.mp hr).2
  exact ⟨hr_num_pos, hL_cross, hR_cross, by omega⟩

/-- For `n ≥ 4`, `1 / 2` is the unique Farey fraction in `Rat.fareyFinset n` strictly between
`vanDoornLeft n` and `vanDoornRight n` with `q - 2p = 0`. -/
theorem vanDoorn_filter_slopeError_eq_zero {n : ℕ} (hn : 4 ≤ n) :
    ((Rat.fareyFinset n).filter fun r ↦
      vanDoornLeft n < r ∧ r < vanDoornRight n ∧ (r.den : ℤ) - 2 * r.num = 0) = {1 / 2} := by
  ext r
  simp only [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨hr, hL, hR, he⟩
    have hnum_pos := (vanDoorn_cross_bounds hn hr hL hR).1
    have hnum_ne : (r.num : ℚ) ≠ 0 := by exact_mod_cast hnum_pos.ne'
    have hden_eq : (r.den : ℚ) = 2 * (r.num : ℚ) := by
      have : (r.den : ℤ) = 2 * r.num := by omega
      exact_mod_cast this
    rw [← Rat.num_div_den r, hden_eq]
    field_simp
  · rintro rfl
    have hm : 1 ≤ n / 4 := by omega
    have hmQ : (1 : ℚ) ≤ ((n / 4 : ℕ) : ℚ) := by exact_mod_cast hm
    have h12_eq : (1 / 2 : ℚ) = ((1 : ℕ) : ℚ) / ((2 : ℕ) : ℚ) := by norm_num
    have hnum12 : (1 / 2 : ℚ).num = 1 := by
      rw [h12_eq]
      exact num_natCast_div_eq_of_coprime (by decide) (by decide)
    have hden12 : (1 / 2 : ℚ).den = 2 := by
      rw [h12_eq]
      exact den_natCast_div_eq_of_coprime (by decide) (by decide)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Rat.mem_fareyFinset]
      refine ⟨⟨by norm_num, by norm_num⟩, by omega⟩
    · rw [vanDoornLeft_def, div_lt_div_iff₀ (by linarith) (by norm_num)]
      linarith
    · rw [vanDoornRight_def, div_lt_div_iff₀ (by norm_num) (by linarith)]
      linarith
    · omega

/-- For `n ≥ 4`, the `q - 2p = 0` piece contributes exactly `1` fraction. -/
theorem vanDoorn_card_slopeError_eq_zero {n : ℕ} (hn : 4 ≤ n) :
    ((Rat.fareyFinset n).filter fun r ↦
      vanDoornLeft n < r ∧ r < vanDoornRight n ∧ (r.den : ℤ) - 2 * r.num = 0).card = 1 := by
  rw [vanDoorn_filter_slopeError_eq_zero hn, Finset.card_singleton]

/-- For `n ≥ 4`, the `q - 2p = 1` piece consists exactly of the reduced fractions `p / (2p + 1)`
with `n / 4 ≤ p ≤ (n - 1) / 2`, so its cardinality equals `(n - 1) / 2 - n / 4 + 1`. -/
theorem vanDoorn_card_slopeError_eq_one {n : ℕ} (hn : 4 ≤ n) :
    ((Rat.fareyFinset n).filter fun r ↦
      vanDoornLeft n < r ∧ r < vanDoornRight n ∧ (r.den : ℤ) - 2 * r.num = 1).card =
      (n - 1) / 2 - n / 4 + 1 := by
  let g : ℕ → ℚ := fun p ↦ (p : ℚ) / ((2 * p + 1 : ℕ) : ℚ)
  have hset : ((Rat.fareyFinset n).filter fun r ↦
      vanDoornLeft n < r ∧ r < vanDoornRight n ∧ (r.den : ℤ) - 2 * r.num = 1) =
      (Finset.Icc (n / 4) ((n - 1) / 2)).image g := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨hr, hL, hR, he⟩
      rcases vanDoorn_cross_bounds hn hr hL hR with ⟨hnum_pos, hL_cross, _, _⟩
      have hden_le : r.den ≤ n := (Rat.mem_fareyFinset.mp hr).2
      set p := r.num.natAbs
      have hp_cast : (p : ℤ) = r.num := Int.natAbs_of_nonneg hnum_pos.le
      have hden_eq : r.den = 2 * p + 1 := by omega
      have hp_upper : p ≤ (n - 1) / 2 := by omega
      have hL_p : (2 * ((n / 4 : ℕ) : ℤ) - 1) * (2 * (p : ℤ) + 1) <
          4 * ((n / 4 : ℕ) : ℤ) * (p : ℤ) := by
        simpa [hp_cast, hden_eq] using hL_cross
      have hp_lower : n / 4 ≤ p := by
        have hdiff : 2 * ((n / 4 : ℕ) : ℤ) - 1 < 2 * (p : ℤ) := by nlinarith
        omega
      refine ⟨p, ⟨hp_lower, hp_upper⟩, ?_⟩
      change (p : ℚ) / ((2 * p + 1 : ℕ) : ℚ) = r
      have hpQ : (p : ℚ) = (r.num : ℚ) := by exact_mod_cast hp_cast
      have hdenQ : ((2 * p + 1 : ℕ) : ℚ) = (r.den : ℚ) := by exact_mod_cast hden_eq.symm
      rw [hpQ, hdenQ, Rat.num_div_den]
    · rintro ⟨p, ⟨hp_lo, hp_hi⟩, rfl⟩
      have hm : 1 ≤ n / 4 := by omega
      have hmQ : (1 : ℚ) ≤ ((n / 4 : ℕ) : ℚ) := by exact_mod_cast hm
      have hp_pos : 1 ≤ p := hm.trans hp_lo
      have hcop := coprime_self_two_mul_add_one p
      have hnum : (g p).num = (p : ℤ) := num_natCast_div_eq_of_coprime (by omega) hcop
      have hden : (g p).den = 2 * p + 1 := den_natCast_div_eq_of_coprime (by omega) hcop
      have hpQ : ((n / 4 : ℕ) : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp_lo
      have hp1Q : (1 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp_pos
      have hq_posQ : (0 : ℚ) < ((2 * p + 1 : ℕ) : ℚ) := by positivity
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [Rat.mem_fareyFinset]
        refine ⟨⟨by dsimp [g]; positivity, ?_⟩, ?_⟩
        · dsimp [g]
          rw [div_le_one hq_posQ]
          exact_mod_cast (by omega : p ≤ 2 * p + 1)
        · rw [hden]
          omega
      · dsimp [g]
        rw [vanDoornLeft_def, div_lt_div_iff₀ (by linarith) hq_posQ]
        push_cast
        nlinarith
      · dsimp [g]
        rw [vanDoornRight_def, div_lt_div_iff₀ hq_posQ (by linarith)]
        push_cast
        nlinarith
      · omega
  have hinj : Function.Injective g := by
    intro p₁ p₂ h
    have hq₁ : ((2 * p₁ + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hq₂ : ((2 * p₂ + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hmul : (p₁ : ℚ) * ((2 * p₂ + 1 : ℕ) : ℚ) = (p₂ : ℚ) * ((2 * p₁ + 1 : ℕ) : ℚ) := by
      dsimp [g] at h
      exact (div_eq_div_iff hq₁ hq₂).mp h
    have hnat : p₁ * (2 * p₂ + 1) = p₂ * (2 * p₁ + 1) := by exact_mod_cast hmul
    nlinarith
  rw [hset, Finset.card_image_of_injective _ hinj, Nat.card_Icc]
  have hle : n / 4 ≤ (n - 1) / 2 := by omega
  omega

/-- For `n ≥ 8`, no Farey fraction in `Rat.fareyFinset n` strictly between `vanDoornLeft n` and
`vanDoornRight n` has `q - 2p ≥ 2`. -/
theorem vanDoorn_filter_slopeError_ge_two_of_eight_le {n : ℕ} (hn : 8 ≤ n) :
    ((Rat.fareyFinset n).filter fun r ↦
      vanDoornLeft n < r ∧ r < vanDoornRight n ∧ 2 ≤ (r.den : ℤ) - 2 * r.num) = ∅ := by
  have hn4 : 4 ≤ n := by omega
  ext r
  simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
  intro hr hL hR he
  rcases vanDoorn_cross_bounds hn4 hr hL hR with ⟨hnum_pos, hL_cross, _, hden_le⟩
  set e : ℤ := (r.den : ℤ) - 2 * r.num
  have hmZ : (2 : ℤ) ≤ ((n / 4 : ℕ) : ℤ) := by
    have : 2 ≤ n / 4 := by omega
    exact_mod_cast this
  have hlow : (2 * ((n / 4 : ℕ) : ℤ) - 1) * e < 2 * r.num := by
    have hq : (r.den : ℤ) = 2 * r.num + e := by omega
    rw [hq] at hL_cross
    linarith
  have hup : 2 * r.num ≤ 4 * ((n / 4 : ℕ) : ℤ) + 3 - e := by omega
  have he_lt : 2 * ((n / 4 : ℕ) : ℤ) * (e - 2) < 3 := by linarith
  have he2 : e = 2 := by nlinarith
  rw [he2] at hlow hup
  have h2num : 2 * r.num = 4 * ((n / 4 : ℕ) : ℤ) := by omega
  have hcop : Nat.Coprime r.num.natAbs r.den := r.reduced
  have h2dvd_num : 2 ∣ r.num.natAbs := by omega
  have h2dvd_den : 2 ∣ r.den := by omega
  have h2dvd_gcd : 2 ∣ Nat.gcd r.num.natAbs r.den := Nat.dvd_gcd h2dvd_num h2dvd_den
  rw [Nat.coprime_iff_gcd_eq_one.mp hcop] at h2dvd_gcd
  omega

/-- For `n ≥ 4`, at most `1` Farey fraction in `Rat.fareyFinset n` strictly between
`vanDoornLeft n` and `vanDoornRight n` satisfies `q - 2p ≥ 2` (and only `2 / 7` for `4 ≤ n ≤ 7`).
-/
theorem vanDoorn_card_slopeError_ge_two_le {n : ℕ} (hn : 4 ≤ n) :
    ((Rat.fareyFinset n).filter fun r ↦
      vanDoornLeft n < r ∧ r < vanDoornRight n ∧ 2 ≤ (r.den : ℤ) - 2 * r.num).card ≤ 1 := by
  by_cases hn8 : 8 ≤ n
  · rw [vanDoorn_filter_slopeError_ge_two_of_eight_le hn8]
    simp
  · have hm : n / 4 = 1 := by omega
    have hmZ : ((n / 4 : ℕ) : ℤ) = 1 := by exact_mod_cast hm
    have hsub : ((Rat.fareyFinset n).filter fun r ↦
        vanDoornLeft n < r ∧ r < vanDoornRight n ∧ 2 ≤ (r.den : ℤ) - 2 * r.num) ⊆ {2 / 7} := by
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_singleton] at hr ⊢
      rcases hr with ⟨hr, hL, hR, he⟩
      rcases vanDoorn_cross_bounds hn hr hL hR with ⟨hnum_pos, hL_cross, _, hden_le⟩
      set e : ℤ := (r.den : ℤ) - 2 * r.num
      have hlow : (2 * ((n / 4 : ℕ) : ℤ) - 1) * e < 2 * r.num := by
        have hq : (r.den : ℤ) = 2 * r.num + e := by omega
        rw [hq] at hL_cross
        linarith
      have hup : 2 * r.num ≤ 4 * ((n / 4 : ℕ) : ℤ) + 3 - e := by omega
      rw [hmZ] at hlow hup
      have he_le3 : e ≤ 3 := by omega
      rcases (by omega : e = 2 ∨ e = 3) with he2 | he3
      · exfalso
        have h2num : r.num = 2 := by omega
        have hden : r.den = 6 := by omega
        have hcop : Nat.Coprime r.num.natAbs r.den := r.reduced
        have h2gcd : 2 ∣ Nat.gcd r.num.natAbs r.den := Nat.dvd_gcd (by omega) (by omega)
        rw [Nat.coprime_iff_gcd_eq_one.mp hcop] at h2gcd
        omega
      · have hnum2 : r.num = 2 := by omega
        have hden7 : r.den = 7 := by omega
        rw [← Rat.num_div_den r, hnum2, hden7]
        norm_num
    exact (Finset.card_le_card hsub).trans (by simp)

/-- For every `n ≥ 4`, at most `2` Farey fractions in `Rat.fareyFinset n` strictly between
`vanDoornLeft n` and `vanDoornRight n` satisfy `q - 2p < 0`. -/
theorem vanDoorn_card_slopeError_lt_zero_le {n : ℕ} (hn : 4 ≤ n) :
    ((Rat.fareyFinset n).filter fun r ↦
      vanDoornLeft n < r ∧ r < vanDoornRight n ∧ (r.den : ℤ) - 2 * r.num < 0).card ≤ 2 := by
  set m := n / 4
  have hm : 1 ≤ m := by omega
  have hmZ : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  let rA : ℚ := (2 * (m : ℚ) + 1) / (4 * (m : ℚ) + 1)
  let rB : ℚ := (2 * (m : ℚ) + 2) / (4 * (m : ℚ) + 3)
  have hsub : ((Rat.fareyFinset n).filter fun r ↦
      vanDoornLeft n < r ∧ r < vanDoornRight n ∧ (r.den : ℤ) - 2 * r.num < 0) ⊆ {rA, rB} := by
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hr ⊢
    rcases hr with ⟨hr, hL, hR, he⟩
    rcases vanDoorn_cross_bounds hn hr hL hR with ⟨hnum_pos, _, hR_cross, hden_le⟩
    set s : ℤ := 2 * r.num - (r.den : ℤ)
    have hs_pos : 1 ≤ s := by omega
    have hlow : 2 * (m : ℤ) * s < r.num := by
      have hq : (r.den : ℤ) = 2 * r.num - s := by omega
      rw [hq] at hR_cross
      linarith
    have hup : 2 * r.num - s ≤ 4 * (m : ℤ) + 3 := by omega
    have hs_bound : (4 * (m : ℤ) - 1) * s ≤ 4 * (m : ℤ) + 1 := by nlinarith
    have hs1 : s = 1 := by nlinarith
    rw [hs1] at hlow hup
    have hp_range : r.num = 2 * (m : ℤ) + 1 ∨ r.num = 2 * (m : ℤ) + 2 := by omega
    rcases hp_range with hp1 | hp2
    · left
      have hden : (r.den : ℤ) = 4 * (m : ℤ) + 1 := by omega
      rw [← Rat.num_div_den r]
      have hnumQ : (r.num : ℚ) = 2 * (m : ℚ) + 1 := by exact_mod_cast hp1
      have hdenQ : (r.den : ℚ) = 4 * (m : ℚ) + 1 := by exact_mod_cast hden
      rw [hnumQ, hdenQ]
    · right
      have hden : (r.den : ℤ) = 4 * (m : ℤ) + 3 := by omega
      rw [← Rat.num_div_den r]
      have hnumQ : (r.num : ℚ) = 2 * (m : ℚ) + 2 := by exact_mod_cast hp2
      have hdenQ : (r.den : ℚ) = 4 * (m : ℚ) + 3 := by exact_mod_cast hden
      rw [hnumQ, hdenQ]
  exact (Finset.card_le_card hsub).trans (Finset.card_le_two)

private lemma interveningFareyCount_vanDoorn_eq_sum (n : ℕ) :
    interveningFareyCount n (vanDoornLeft n) (vanDoornRight n) =
      ((Rat.fareyFinset n).filter fun r ↦
        vanDoornLeft n < r ∧ r < vanDoornRight n ∧ (r.den : ℤ) - 2 * r.num = 0).card +
      ((Rat.fareyFinset n).filter fun r ↦
        vanDoornLeft n < r ∧ r < vanDoornRight n ∧ (r.den : ℤ) - 2 * r.num = 1).card +
      ((Rat.fareyFinset n).filter fun r ↦
        vanDoornLeft n < r ∧ r < vanDoornRight n ∧ 2 ≤ (r.den : ℤ) - 2 * r.num).card +
      ((Rat.fareyFinset n).filter fun r ↦
        vanDoornLeft n < r ∧ r < vanDoornRight n ∧ (r.den : ℤ) - 2 * r.num < 0).card := by
  rw [interveningFareyCount_def]
  set S := (Rat.fareyFinset n).filter fun r ↦ vanDoornLeft n < r ∧ r < vanDoornRight n
  have h1 : S.card =
      (S.filter fun r ↦ 0 ≤ (r.den : ℤ) - 2 * r.num).card +
      (S.filter fun r ↦ (r.den : ℤ) - 2 * r.num < 0).card := by
    have hsplit := S.card_filter_add_card_filter_not (fun r : ℚ ↦ 0 ≤ (r.den : ℤ) - 2 * r.num)
    have hnot : (S.filter fun r ↦ ¬ (0 ≤ (r.den : ℤ) - 2 * r.num)) =
        (S.filter fun r ↦ (r.den : ℤ) - 2 * r.num < 0) := by
      ext r; simp [not_le]
    rw [← hnot]
    exact hsplit.symm
  have h2 : (S.filter fun r ↦ 0 ≤ (r.den : ℤ) - 2 * r.num).card =
      (S.filter fun r ↦ (r.den : ℤ) - 2 * r.num = 0).card +
      (S.filter fun r ↦ 1 ≤ (r.den : ℤ) - 2 * r.num).card := by
    set Snn := S.filter fun r ↦ 0 ≤ (r.den : ℤ) - 2 * r.num
    have hsplit := Snn.card_filter_add_card_filter_not (fun r : ℚ ↦ (r.den : ℤ) - 2 * r.num = 0)
    have hA : Snn.filter (fun r ↦ (r.den : ℤ) - 2 * r.num = 0) =
        S.filter (fun r ↦ (r.den : ℤ) - 2 * r.num = 0) := by
      ext r
      simp only [Snn, Finset.mem_filter]
      exact ⟨fun ⟨⟨hr, _⟩, h⟩ ↦ ⟨hr, h⟩, fun ⟨hr, h⟩ ↦ ⟨⟨hr, by omega⟩, h⟩⟩
    have hB : Snn.filter (fun r ↦ ¬ ((r.den : ℤ) - 2 * r.num = 0)) =
        S.filter (fun r ↦ 1 ≤ (r.den : ℤ) - 2 * r.num) := by
      ext r
      simp only [Snn, Finset.mem_filter]
      exact ⟨fun ⟨⟨hr, h0⟩, hne⟩ ↦ ⟨hr, by omega⟩, fun ⟨hr, h1⟩ ↦ ⟨⟨hr, by omega⟩, by omega⟩⟩
    rw [hA, hB] at hsplit
    exact hsplit.symm
  have h3 : (S.filter fun r ↦ 1 ≤ (r.den : ℤ) - 2 * r.num).card =
      (S.filter fun r ↦ (r.den : ℤ) - 2 * r.num = 1).card +
      (S.filter fun r ↦ 2 ≤ (r.den : ℤ) - 2 * r.num).card := by
    set Spos := S.filter fun r ↦ 1 ≤ (r.den : ℤ) - 2 * r.num
    have hsplit := Spos.card_filter_add_card_filter_not (fun r : ℚ ↦ (r.den : ℤ) - 2 * r.num = 1)
    have hA : Spos.filter (fun r ↦ (r.den : ℤ) - 2 * r.num = 1) =
        S.filter (fun r ↦ (r.den : ℤ) - 2 * r.num = 1) := by
      ext r
      simp only [Spos, Finset.mem_filter]
      exact ⟨fun ⟨⟨hr, _⟩, h⟩ ↦ ⟨hr, h⟩, fun ⟨hr, h⟩ ↦ ⟨⟨hr, by omega⟩, h⟩⟩
    have hB : Spos.filter (fun r ↦ ¬ ((r.den : ℤ) - 2 * r.num = 1)) =
        S.filter (fun r ↦ 2 ≤ (r.den : ℤ) - 2 * r.num) := by
      ext r
      simp only [Spos, Finset.mem_filter]
      exact ⟨fun ⟨⟨hr, h1⟩, hne⟩ ↦ ⟨hr, by omega⟩, fun ⟨hr, h2⟩ ↦ ⟨⟨hr, by omega⟩, by omega⟩⟩
    rw [hA, hB] at hsplit
    exact hsplit.symm
  have hf0 : (S.filter fun r ↦ (r.den : ℤ) - 2 * r.num = 0) =
      ((Rat.fareyFinset n).filter fun r ↦
        vanDoornLeft n < r ∧ r < vanDoornRight n ∧ (r.den : ℤ) - 2 * r.num = 0) := by
    ext r; simp [S, and_assoc]
  have hf1 : (S.filter fun r ↦ (r.den : ℤ) - 2 * r.num = 1) =
      ((Rat.fareyFinset n).filter fun r ↦
        vanDoornLeft n < r ∧ r < vanDoornRight n ∧ (r.den : ℤ) - 2 * r.num = 1) := by
    ext r; simp [S, and_assoc]
  have hf2 : (S.filter fun r ↦ 2 ≤ (r.den : ℤ) - 2 * r.num) =
      ((Rat.fareyFinset n).filter fun r ↦
        vanDoornLeft n < r ∧ r < vanDoornRight n ∧ 2 ≤ (r.den : ℤ) - 2 * r.num) := by
    ext r; simp [S, and_assoc]
  have hf3 : (S.filter fun r ↦ (r.den : ℤ) - 2 * r.num < 0) =
      ((Rat.fareyFinset n).filter fun r ↦
        vanDoornLeft n < r ∧ r < vanDoornRight n ∧ (r.den : ℤ) - 2 * r.num < 0) := by
    ext r; simp [S, and_assoc]
  rw [← hf0, ← hf1, ← hf2, ← hf3]
  omega

/-! ### Bounds on Intervening Farey Counts and `minBadlyOrderedCount` -/

/-- Upper bound on the number of order-`n` Farey fractions strictly between `vanDoornLeft n` and
`vanDoornRight n`: for every `n ≥ 4`, the count is at most `n / 4 + 6`. -/
theorem interveningFareyCount_vanDoorn_le {n : ℕ} (hn : 4 ≤ n) :
    interveningFareyCount n (vanDoornLeft n) (vanDoornRight n) ≤ n / 4 + 6 := by
  rw [interveningFareyCount_vanDoorn_eq_sum]
  have hc0 := vanDoorn_card_slopeError_eq_zero hn
  have hc1 := vanDoorn_card_slopeError_eq_one hn
  have hc2 := vanDoorn_card_slopeError_ge_two_le hn
  have hc3 := vanDoorn_card_slopeError_lt_zero_le hn
  omega

/-- Lower bound on the number of order-`n` Farey fractions strictly between `vanDoornLeft n` and
`vanDoornRight n`: for every `n ≥ 4`, the count is at least `n / 4`. -/
theorem div_four_le_interveningFareyCount_vanDoorn {n : ℕ} (hn : 4 ≤ n) :
    n / 4 ≤ interveningFareyCount n (vanDoornLeft n) (vanDoornRight n) := by
  rw [interveningFareyCount_vanDoorn_eq_sum]
  have hc0 := vanDoorn_card_slopeError_eq_zero hn
  have hc1 := vanDoorn_card_slopeError_eq_one hn
  omega

/-- Quantitative asymptotic approximation for van Doorn's construction: for every `n ≥ 4`, the
intervening Farey count differs from `n / 4` by at most `6`. -/
theorem abs_interveningFareyCount_vanDoorn_sub_le {n : ℕ} (hn : 4 ≤ n) :
    |(interveningFareyCount n (vanDoornLeft n) (vanDoornRight n) : ℝ) - (n : ℝ) / 4| ≤ 6 := by
  have hsum := interveningFareyCount_vanDoorn_eq_sum n
  have hc0 := vanDoorn_card_slopeError_eq_zero hn
  have hc1 := vanDoorn_card_slopeError_eq_one hn
  have hup := interveningFareyCount_vanDoorn_le hn
  have hlo : n / 4 + 1 ≤ interveningFareyCount n (vanDoornLeft n) (vanDoornRight n) := by omega
  have hm_lo : 4 * (n / 4) ≤ n := Nat.mul_div_le n 4
  have hm_hi : n < 4 * (n / 4 + 1) := by omega
  have hm_loR : ((n / 4 : ℕ) : ℝ) ≤ (n : ℝ) / 4 := by
    have : (4 : ℝ) * ((n / 4 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm_lo
    linarith
  have hm_hiR : (n : ℝ) / 4 < ((n / 4 : ℕ) : ℝ) + 1 := by
    have : (n : ℝ) < (4 : ℝ) * (((n / 4 : ℕ) : ℝ) + 1) := by exact_mod_cast hm_hi
    linarith
  have hloR : ((n / 4 : ℕ) : ℝ) + 1 ≤
      (interveningFareyCount n (vanDoornLeft n) (vanDoornRight n) : ℝ) := by
    exact_mod_cast hlo
  have hupR : (interveningFareyCount n (vanDoornLeft n) (vanDoornRight n) : ℝ) ≤
      ((n / 4 : ℕ) : ℝ) + 6 := by
    exact_mod_cast hup
  rw [abs_sub_le_iff]
  constructor <;> linarith

/-- For `n < 4`, `Rat.fareyFinset n` contains no badly ordered pairs, so `minBadlyOrderedCount n`
is zero. -/
theorem minBadlyOrderedCount_eq_zero_of_lt_four {n : ℕ} (hn : n < 4) :
    minBadlyOrderedCount n = 0 := by
  have hempty : badlyOrderedCounts n = ∅ := by
    rw [badlyOrderedCounts_def]
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro r₁ hr₁ r₂ hr₂ hbad _
    rw [isBadlyOrdered_def] at hbad
    have hr₁_mem := Rat.mem_fareyFinset.mp hr₁
    have hr₂_mem := Rat.mem_fareyFinset.mp hr₂
    have hn₁ : 0 ≤ r₁.num := Rat.num_nonneg.mpr hr₁_mem.1.1
    have hnum_pos : 1 ≤ r₁.num := by
      by_contra! hle
      have h0 : r₁.num = 0 := by omega
      have hr₁_zero : r₁ = 0 := by rw [← r₁.num_div_den, h0]; simp
      have hden1 : r₁.den = 1 := by simp [hr₁_zero]
      have := r₂.pos
      omega
    have hnum2 : 2 ≤ r₂.num := by omega
    have hr₂_le : r₂.num ≤ (r₂.den : ℤ) := by
      have hle1 : (r₂.num : ℚ) / (r₂.den : ℚ) ≤ 1 := by simpa [Rat.num_div_den] using hr₂_mem.1.2
      have hd_pos : (0 : ℚ) < (r₂.den : ℚ) := Nat.cast_pos.mpr r₂.pos
      exact_mod_cast (div_le_one hd_pos).mp hle1
    have hden2 : r₂.den = 2 := by omega
    have hnum2_eq : r₂.num = 2 := by omega
    have hr₂_one : r₂ = 1 := by rw [← r₂.num_div_den, hnum2_eq, hden2]; norm_num
    have hden1 : r₂.den = 1 := by simp [hr₂_one]
    omega
  rw [minBadlyOrderedCount_def, hempty, Nat.sInf_empty]

/-- Explicit upper bound on `minBadlyOrderedCount n` for all `n ≥ 4`:
`f(n) ≤ n / 4 + 6`. -/
theorem minBadlyOrderedCount_le_div_add {n : ℕ} (hn : 4 ≤ n) :
    (minBadlyOrderedCount n : ℝ) ≤ (n : ℝ) / 4 + 6 := by
  have hmin : minBadlyOrderedCount n ≤
      interveningFareyCount n (vanDoornLeft n) (vanDoornRight n) :=
    minBadlyOrderedCount_le_of_isBadlyOrdered
      (vanDoornLeft_mem_fareyFinset hn) (vanDoornRight_mem_fareyFinset hn)
      (vanDoorn_isBadlyOrdered hn)
  have hle : minBadlyOrderedCount n ≤ n / 4 + 6 := hmin.trans (interveningFareyCount_vanDoorn_le hn)
  have hm_lo : ((n / 4 : ℕ) : ℝ) ≤ (n : ℝ) / 4 := by
    have : (4 : ℝ) * ((n / 4 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.mul_div_le n 4
    linarith
  have hleR : (minBadlyOrderedCount n : ℝ) ≤ ((n / 4 : ℕ) : ℝ) + 6 := by exact_mod_cast hle
  linarith

/-- Uniform upper bound for the Mayer–Erdős Farey problem: there exists `C ≥ 0` such that
`f(n) ≤ n / 4 + C` for all `n : ℕ`. -/
theorem minBadlyOrderedCount_upper_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, (minBadlyOrderedCount n : ℝ) ≤ (n : ℝ) / 4 + C := by
  refine ⟨6, by norm_num, fun n ↦ ?_⟩
  by_cases hn : 4 ≤ n
  · exact minBadlyOrderedCount_le_div_add hn
  · have hlt : n < 4 := Nat.lt_of_not_le hn
    rw [minBadlyOrderedCount_eq_zero_of_lt_four hlt]
    simp only [Nat.cast_zero]
    positivity

end Papers.arxiv_2607_23302
