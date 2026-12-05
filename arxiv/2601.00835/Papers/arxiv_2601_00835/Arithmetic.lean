module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Rybalov, "On the Diophantine
   problem related to power circuits", arXiv:2601.00835v4, https://arxiv.org/abs/2601.00835v4,
   DOI: https://doi.org/10.46298/jgcc.2026.18.1.17270. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Arithmetic Characterizations for Power Circuits (`arXiv:2601.00835v4`)

Number-theoretic and real-logarithmic characterizations for Alexander Rybalov, *On the Diophantine
problem related to power circuits* (`Rybalov.tex`, Section 2,
lines 140–265), under standard Lean axioms. Over $\mathbb{N}_{>0}$ (`ℕ+`) with $+$, $1$, $\le$,
and $(x, y) \mapsto x \cdot 2^y$, we establish existential characterizations of divisibility,
order, $\lfloor \log_2 x \rfloor$ for $x > 1$, squaring, and multiplication on $\mathbb{N}_{>1}$.

## Main declarations

- **Power-circuit operation**: `Papers.arxiv_2601_00835.powerCircuitOp`,
  `Papers.arxiv_2601_00835.powerCircuitOp_def`, `Papers.arxiv_2601_00835.coe_powerCircuitOp`,
  `Papers.arxiv_2601_00835.one_powerCircuitOp`.
- **Mersenne & power-circuit divisibility**:
  `Papers.arxiv_2601_00835.dvd_iff_two_pow_sub_one_dvd`,
  `Papers.arxiv_2601_00835.intCast_dvd_iff_two_pow_sub_one_dvd`,
  `Papers.arxiv_2601_00835.dvd_iff_exists_powerCircuitOp_eq`.
- **Order witnesses on `ℕ+`**: `Papers.arxiv_2601_00835.pnat_lt_iff_exists_add_eq`,
  `Papers.arxiv_2601_00835.pnat_le_iff_exists_add_eq_add_one`.
- **Binary logarithm floor $\lfloor \log_2 x \rfloor$ & $x = 2$ boundary**:
  `Papers.arxiv_2601_00835.floor_logb_two_natCast`,
  `Papers.arxiv_2601_00835.floor_logb_two_pos`, `Papers.arxiv_2601_00835.floor_logb_two_two`,
  `Papers.arxiv_2601_00835.powerCircuitOp_le_and_lt_iff`,
  `Papers.arxiv_2601_00835.eq_floor_logb_two_iff`, `Papers.arxiv_2601_00835.floorLogTwoGtOne`,
  `Papers.arxiv_2601_00835.floorLogTwoGtOne_def`,
  `Papers.arxiv_2601_00835.coe_floorLogTwoGtOne`,
  `Papers.arxiv_2601_00835.intCast_floorLogTwoGtOne`,
  `Papers.arxiv_2601_00835.coe_floorLogTwoGtOne_eq_log`,
  `Papers.arxiv_2601_00835.eq_floorLogTwoGtOne_iff`,
  `Papers.arxiv_2601_00835.floorLogTwoGtOne_two`,
  `Papers.arxiv_2601_00835.not_one_lt_floorLogTwoGtOne_two`.
- **Squaring & multiplication characterizations**:
  `Papers.arxiv_2601_00835.MemMultipleConsecSet`,
  `Papers.arxiv_2601_00835.memMultipleConsecSet_def`,
  `Papers.arxiv_2601_00835.memMultipleConsecSet_iff`,
  `Papers.arxiv_2601_00835.memMultipleConsecSet_iff_exists_mul`,
  `Papers.arxiv_2601_00835.MemSqCandidateSet`,
  `Papers.arxiv_2601_00835.memSqCandidateSet_def`,
  `Papers.arxiv_2601_00835.memSqCandidateSet_iff`,
  `Papers.arxiv_2601_00835.MemSqCandidateSet.eq_sq_or`,
  `Papers.arxiv_2601_00835.memSqCandidateSet_sq`, `Papers.arxiv_2601_00835.SqFilterPred`,
  `Papers.arxiv_2601_00835.sqFilterPred_def`, `Papers.arxiv_2601_00835.sqFilterPred_iff`,
  `Papers.arxiv_2601_00835.sqFilterPred_sq`,
  `Papers.arxiv_2601_00835.not_sqFilterPred_two_mul_sq_add`,
  `Papers.arxiv_2601_00835.not_sqFilterPred_three_mul_sq_add`,
  `Papers.arxiv_2601_00835.memSqCandidateSet_and_sqFilterPred_iff`,
  `Papers.arxiv_2601_00835.sq_characterization_iff`,
  `Papers.arxiv_2601_00835.mul_characterization_iff`.

## Source correspondence

- Power-circuit operation $(x, y) \mapsto x \cdot 2^y$ on $\mathbb{N}_{>0}$ (`lines 64, 84, 95,
  140`):
  `Papers.arxiv_2601_00835.powerCircuitOp`, `Papers.arxiv_2601_00835.coe_powerCircuitOp`,
  `Papers.arxiv_2601_00835.one_powerCircuitOp`.
- Lemma 2.3 (`lines 157–173`):
  `Papers.arxiv_2601_00835.dvd_iff_two_pow_sub_one_dvd`,
  `Papers.arxiv_2601_00835.intCast_dvd_iff_two_pow_sub_one_dvd`.
- Lemma 2.4 (`lines 176–185`):
  `Papers.arxiv_2601_00835.dvd_iff_exists_powerCircuitOp_eq`.
- Lemma 2.5 (`lines 191–197`):
  `Papers.arxiv_2601_00835.pnat_lt_iff_exists_add_eq`,
  `Papers.arxiv_2601_00835.pnat_le_iff_exists_add_eq_add_one`.
- Lemma 2.6 (`lines 201–210`, with $\mathbb{N}_{>0}$ codomain; see `README.md#formalization-notes`):
  `Papers.arxiv_2601_00835.floor_logb_two_natCast`,
  `Papers.arxiv_2601_00835.floor_logb_two_pos`,
  `Papers.arxiv_2601_00835.eq_floor_logb_two_iff`,
  `Papers.arxiv_2601_00835.powerCircuitOp_le_and_lt_iff`,
  `Papers.arxiv_2601_00835.floorLogTwoGtOne`,
  `Papers.arxiv_2601_00835.eq_floorLogTwoGtOne_iff`.
- Lemma 2.7 (`lines 212–254`):
  `Papers.arxiv_2601_00835.MemMultipleConsecSet`,
  `Papers.arxiv_2601_00835.memMultipleConsecSet_iff_exists_mul`,
  `Papers.arxiv_2601_00835.MemSqCandidateSet`,
  `Papers.arxiv_2601_00835.MemSqCandidateSet.eq_sq_or`,
  `Papers.arxiv_2601_00835.memSqCandidateSet_sq`,
  `Papers.arxiv_2601_00835.SqFilterPred`,
  `Papers.arxiv_2601_00835.memSqCandidateSet_and_sqFilterPred_iff`,
  `Papers.arxiv_2601_00835.sq_characterization_iff`.
- Lemma 2.8 (`lines 256–265`):
  `Papers.arxiv_2601_00835.mul_characterization_iff`.
-/

public section

namespace Papers.arxiv_2601_00835

open PNat

/-! ### 1. The Power-Circuit Operation on `ℕ+` -/

/-- The power-circuit operation $(x, y) \mapsto x \cdot 2^y$ on $\mathbb{N}_{>0}$. -/
def powerCircuitOp (x y : ℕ+) : ℕ+ :=
  ⟨(x : ℕ) * 2 ^ (y : ℕ), Nat.mul_pos x.pos (Nat.two_pow_pos (y : ℕ))⟩

theorem powerCircuitOp_def (x y : ℕ+) :
    powerCircuitOp x y = ⟨(x : ℕ) * 2 ^ (y : ℕ), Nat.mul_pos x.pos (Nat.two_pow_pos (y : ℕ))⟩ := by
  rfl

/-- Coercion of `powerCircuitOp` to `ℕ`. -/
@[simp, grind =]
theorem coe_powerCircuitOp (x y : ℕ+) :
    ((powerCircuitOp x y : ℕ+) : ℕ) = (x : ℕ) * 2 ^ (y : ℕ) := by rfl

/-- Evaluating `powerCircuitOp` at base `1` yields $2^y$. -/
@[grind =]
theorem one_powerCircuitOp (y : ℕ+) : ((powerCircuitOp 1 y : ℕ+) : ℕ) = 2 ^ (y : ℕ) := by
  simp [powerCircuitOp_def]

/-! ### 2. Mersenne Divisibility and Power-Circuit Divisibility Witness -/

/-- For all natural numbers $n$ and $m$, $m \mid n$ if and only if $2^m - 1 \mid 2^n - 1$. -/
theorem dvd_iff_two_pow_sub_one_dvd (n m : ℕ) : m ∣ n ↔ 2 ^ m - 1 ∣ 2 ^ n - 1 := by
  rw [← Nat.gcd_eq_left_iff_dvd, ← Nat.gcd_eq_left_iff_dvd, Nat.pow_sub_one_gcd_pow_sub_one]
  refine ⟨fun h ↦ by rw [h], fun h ↦ ?_⟩
  have hpow : 2 ^ m.gcd n = 2 ^ m := by
    have hm1 : 1 ≤ 2 ^ m.gcd n := Nat.one_le_two_pow
    have hm2 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    omega
  exact Nat.pow_right_injective (by decide : 2 ≤ 2) hpow

/-- Integer-cast Mersenne divisibility: $(m : \mathbb{Z}) \mid (n : \mathbb{Z})$ iff
$2^m - 1 \mid 2^n - 1$ in $\mathbb{Z}$. -/
theorem intCast_dvd_iff_two_pow_sub_one_dvd (n m : ℕ) :
    (m : ℤ) ∣ (n : ℤ) ↔ (2 : ℤ) ^ m - 1 ∣ (2 : ℤ) ^ n - 1 := by
  have hcast (a : ℕ) : ((2 ^ a - 1 : ℕ) : ℤ) = (2 : ℤ) ^ a - 1 := by
    rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  rw [← hcast m, ← hcast n, Int.ofNat_dvd, Int.ofNat_dvd]
  exact dvd_iff_two_pow_sub_one_dvd n m

/-- Divisibility on $\mathbb{N}_{>0}$ is witnessed in the power-circuit signature:
$x \mid y$ iff $2^y + z = z \cdot 2^x + 1$ for some $z \in \mathbb{N}_{>0}$. -/
theorem dvd_iff_exists_powerCircuitOp_eq (x y : ℕ+) :
    (x : ℕ) ∣ (y : ℕ) ↔
      ∃ z : ℕ+, powerCircuitOp 1 y + z = powerCircuitOp z x + 1 := by
  rw [dvd_iff_two_pow_sub_one_dvd]
  have hx : 2 ≤ 2 ^ (x : ℕ) := Nat.pow_le_pow_right (by decide : 0 < 2) x.pos
  have hy : 2 ≤ 2 ^ (y : ℕ) := Nat.pow_le_pow_right (by decide : 0 < 2) y.pos
  have hmul (a : ℕ) : (2 ^ (x : ℕ) - 1) * a + a = a * 2 ^ (x : ℕ) := by
    calc (2 ^ (x : ℕ) - 1) * a + a = (2 ^ (x : ℕ) - 1 + 1) * a := by ring
    _ = a * 2 ^ (x : ℕ) := by rw [Nat.sub_add_cancel (by omega), Nat.mul_comm]
  constructor
  · rintro ⟨k, hk⟩
    have hk0 : 0 < k := by rcases Nat.eq_zero_or_pos k with rfl | hkpos <;> omega
    let z : ℕ+ := ⟨k, hk0⟩
    refine ⟨z, ?_⟩
    rw [← coe_inj, add_coe, add_coe, one_powerCircuitOp, coe_powerCircuitOp, one_coe,
      show (z : ℕ) = k from rfl]
    have hk_mul := hmul k
    omega
  · rintro ⟨z, hz⟩
    rw [← coe_inj, add_coe, add_coe, one_powerCircuitOp, coe_powerCircuitOp, one_coe] at hz
    have hz_mul := hmul (z : ℕ)
    exact ⟨(z : ℕ), by omega⟩

/-! ### 3. Strict and Non-Strict Order Witnesses on `ℕ+` -/

/-- Strict inequality on $\mathbb{N}_{>0}$: $x < y$ iff $x + z = y$ for some
$z \in \mathbb{N}_{>0}$. -/
theorem pnat_lt_iff_exists_add_eq (x y : ℕ+) : x < y ↔ ∃ z : ℕ+, x + z = y :=
  ⟨fun h ↦ ⟨y - x, add_sub_of_lt h⟩, fun ⟨z, hz⟩ ↦ hz ▸ lt_add_right x z⟩

/-- Non-strict inequality on $\mathbb{N}_{>0}$: $x \le y$ iff $x + z = y + 1$ for some
$z \in \mathbb{N}_{>0}$. -/
theorem pnat_le_iff_exists_add_eq_add_one (x y : ℕ+) : x ≤ y ↔ ∃ z : ℕ+, x + z = y + 1 := by
  rw [← lt_add_one_iff, pnat_lt_iff_exists_add_eq]

/-! ### 4. Real Binary Logarithm Floor $\lfloor \log_2 x \rfloor$ and Codomain Boundary -/

/-- For every natural number $x \ge 1$, $\lfloor \log_2 x \rfloor = \mathrm{Nat.log}\,2\,x$. -/
theorem floor_logb_two_natCast (x : ℕ) (hx : 1 ≤ x) :
    ⌊Real.logb 2 (x : ℝ)⌋ = (Nat.log 2 x : ℤ) := by
  have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  rw [Int.floor_eq_iff, Int.cast_natCast]
  refine ⟨?_, ?_⟩
  · rw [Real.le_logb_iff_rpow_le (by norm_num) hx_pos, Real.rpow_natCast]
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  · rw [Real.logb_lt_iff_lt_rpow (by norm_num) hx_pos, ← Nat.cast_add_one, Real.rpow_natCast]
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide) x

/-- For every natural number $x \ge 2$, $\lfloor \log_2 x \rfloor > 0$. -/
theorem floor_logb_two_pos {x : ℕ} (hx : 2 ≤ x) : 0 < ⌊Real.logb 2 (x : ℝ)⌋ := by
  rw [floor_logb_two_natCast x (by omega)]; exact_mod_cast Nat.log_pos (by decide) hx

/-- At $x = 2$, $\lfloor \log_2 2 \rfloor = 1$. -/
theorem floor_logb_two_two : ⌊Real.logb 2 (2 : ℝ)⌋ = 1 := by
  rw [Real.logb_self_eq_one (by norm_num), Int.floor_one]

/-- Over all $x, y \in \mathbb{N}_{>0}$, $2^y \le x < 2^{y + 1}$ holds iff $1 < x$ and
$y = \lfloor \log_2 x \rfloor$. -/
theorem powerCircuitOp_le_and_lt_iff (x y : ℕ+) :
    (powerCircuitOp 1 y ≤ x ∧ x < powerCircuitOp 1 (y + 1)) ↔
      1 < x ∧ ((y : ℕ) : ℤ) = ⌊Real.logb 2 ((x : ℕ) : ℝ)⌋ := by
  rw [← coe_le_coe, ← coe_lt_coe, one_powerCircuitOp, one_powerCircuitOp, add_coe, one_coe,
    floor_logb_two_natCast (x : ℕ) x.pos, Nat.cast_inj]
  constructor
  · rintro ⟨hle, hlt⟩
    have hx1 : 1 < x := by
      rw [← coe_lt_coe, one_coe]
      have hy2 : 2 ≤ 2 ^ (y : ℕ) := Nat.pow_le_pow_right (by decide : 0 < 2) y.pos
      omega
    refine ⟨hx1, le_antisymm ((Nat.le_log_iff_pow_le (by decide) x.ne_zero).mpr hle) ?_⟩
    exact Nat.le_of_lt_succ ((Nat.log_lt_iff_lt_pow (by decide) x.ne_zero).mpr hlt)
  · rintro ⟨-, hy_eq⟩
    rw [hy_eq]
    exact ⟨Nat.pow_log_le_self 2 x.ne_zero, Nat.lt_pow_succ_log_self (by decide) (x : ℕ)⟩

/-- For $x, y \in \mathbb{N}_{>0}$ with $1 < x$, $y = \lfloor \log_2 x \rfloor$ iff
$2^y \le x < 2^{y + 1}$. -/
theorem eq_floor_logb_two_iff {x : ℕ+} (hx : 1 < x) (y : ℕ+) :
    ((y : ℕ) : ℤ) = ⌊Real.logb 2 ((x : ℕ) : ℝ)⌋ ↔
      powerCircuitOp 1 y ≤ x ∧ x < powerCircuitOp 1 (y + 1) := by
  rw [powerCircuitOp_le_and_lt_iff, and_iff_right hx]

/-- The integer binary logarithm $x \mapsto \lfloor \log_2 x \rfloor$ from $\mathbb{N}_{>1}$ into
$\mathbb{N}_{>0}$. -/
noncomputable def floorLogTwoGtOne (x : {x : ℕ+ // 1 < x}) : ℕ+ :=
  ⟨⌊Real.logb 2 ((x.1 : ℕ) : ℝ)⌋.toNat, Int.lt_toNat.mpr (floor_logb_two_pos x.2)⟩

theorem floorLogTwoGtOne_def (x : {x : ℕ+ // 1 < x}) :
    floorLogTwoGtOne x =
      ⟨⌊Real.logb 2 ((x.1 : ℕ) : ℝ)⌋.toNat, Int.lt_toNat.mpr (floor_logb_two_pos x.2)⟩ := by
  rfl

@[simp, grind =]
theorem coe_floorLogTwoGtOne (x : {x : ℕ+ // 1 < x}) :
    ((floorLogTwoGtOne x : ℕ+) : ℕ) = ⌊Real.logb 2 ((x.1 : ℕ) : ℝ)⌋.toNat := by rfl

/-- Integer cast of `floorLogTwoGtOne` equals $\lfloor \log_2 x \rfloor$. -/
theorem intCast_floorLogTwoGtOne (x : {x : ℕ+ // 1 < x}) :
    ((floorLogTwoGtOne x : ℕ) : ℤ) = ⌊Real.logb 2 ((x.1 : ℕ) : ℝ)⌋ := by
  rw [coe_floorLogTwoGtOne]
  have hpos : 0 < ⌊Real.logb 2 ((x.1 : ℕ) : ℝ)⌋ := floor_logb_two_pos (x := (x.1 : ℕ)) x.2
  omega

/-- Natural-number value of `floorLogTwoGtOne` agrees with `Nat.log 2`. -/
theorem coe_floorLogTwoGtOne_eq_log (x : {x : ℕ+ // 1 < x}) :
    ((floorLogTwoGtOne x : ℕ+) : ℕ) = Nat.log 2 (x.1 : ℕ) := by
  zify; rw [intCast_floorLogTwoGtOne, floor_logb_two_natCast (x.1 : ℕ) x.1.pos]

/-- Power-circuit characterization of the graph of `floorLogTwoGtOne`. -/
theorem eq_floorLogTwoGtOne_iff (x : {x : ℕ+ // 1 < x}) (y : ℕ+) :
    y = floorLogTwoGtOne x ↔
      powerCircuitOp 1 y ≤ x.1 ∧ x.1 < powerCircuitOp 1 (y + 1) := by
  rw [← coe_inj, ← Nat.cast_inj (R := ℤ), intCast_floorLogTwoGtOne, eq_floor_logb_two_iff x.2]

/-- Evaluating `floorLogTwoGtOne` at $2 \in \mathbb{N}_{>1}$ gives $1 \in \mathbb{N}_{>0}$. -/
@[simp, grind =]
theorem floorLogTwoGtOne_two : floorLogTwoGtOne ⟨2, by decide⟩ = 1 := by
  rw [← coe_inj, coe_floorLogTwoGtOne]
  change ⌊Real.logb 2 (2 : ℝ)⌋.toNat = 1
  rw [floor_logb_two_two]; rfl

/-- Counterexample witnessing that $x \mapsto \lfloor \log_2 x \rfloor$ on $\mathbb{N}_{>1}$ does
not land in $\mathbb{N}_{>1}$: at $x = 2 > 1$, its value is $1 \ngtr 1$. -/
theorem not_one_lt_floorLogTwoGtOne_two : ¬ (1 < floorLogTwoGtOne ⟨2, by decide⟩) := by simp

/-! ### 5. Squaring and Multiplication Characterizations over `ℕ+` -/

/-- Membership in $S(x) = \{ w \in \mathbb{N}_{>0} : x \mid w \wedge (x + 1) \mid w \}$. -/
def MemMultipleConsecSet (x w : ℕ+) : Prop :=
  (x : ℕ) ∣ (w : ℕ) ∧ (x : ℕ) + 1 ∣ (w : ℕ)

theorem memMultipleConsecSet_def (x w : ℕ+) :
    MemMultipleConsecSet x w = ((x : ℕ) ∣ (w : ℕ) ∧ (x : ℕ) + 1 ∣ (w : ℕ)) := by rfl

@[simp, grind =]
theorem memMultipleConsecSet_iff (x w : ℕ+) :
    MemMultipleConsecSet x w ↔ (x : ℕ) ∣ (w : ℕ) ∧ (x : ℕ) + 1 ∣ (w : ℕ) := Iff.rfl

/-- An element $w \in \mathbb{N}_{>0}$ belongs to $S(x)$ iff $w = k x (x + 1)$ for some
$k \in \mathbb{N}$. -/
theorem memMultipleConsecSet_iff_exists_mul (x w : ℕ+) :
    MemMultipleConsecSet x w ↔ ∃ k : ℕ, (w : ℕ) = k * (x : ℕ) * ((x : ℕ) + 1) := by
  rw [memMultipleConsecSet_iff]
  have hcop : Nat.Coprime (x : ℕ) ((x : ℕ) + 1) := by simp
  refine ⟨fun ⟨hxw, hx1w⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
  · obtain ⟨k, hk⟩ := hcop.mul_dvd_of_dvd_of_dvd hxw hx1w; exact ⟨k, by rw [hk]; ring⟩
  · rw [hk]; exact ⟨⟨k * ((x : ℕ) + 1), by ring⟩, ⟨k * (x : ℕ), by ring⟩⟩

/-- Candidate set $S'(x)$ for $x^2$ over $\mathbb{N}_{>1}$: elements $y > 1$ with $x > 1$,
$y + x \in S(x)$, and $\lfloor \log_2 y \rfloor \le 2 \lfloor \log_2 x \rfloor + 1$. -/
def MemSqCandidateSet (x y : ℕ+) : Prop :=
  MemMultipleConsecSet x (y + x) ∧ 1 < x ∧ 1 < y ∧
    ⌊Real.logb 2 ((y : ℕ) : ℝ)⌋ ≤ 2 * ⌊Real.logb 2 ((x : ℕ) : ℝ)⌋ + 1

theorem memSqCandidateSet_def (x y : ℕ+) :
    MemSqCandidateSet x y =
      (MemMultipleConsecSet x (y + x) ∧ 1 < x ∧ 1 < y ∧
        ⌊Real.logb 2 ((y : ℕ) : ℝ)⌋ ≤ 2 * ⌊Real.logb 2 ((x : ℕ) : ℝ)⌋ + 1) := by rfl

@[simp, grind =]
theorem memSqCandidateSet_iff (x y : ℕ+) :
    MemSqCandidateSet x y ↔
      MemMultipleConsecSet x (y + x) ∧ 1 < x ∧ 1 < y ∧
        ⌊Real.logb 2 ((y : ℕ) : ℝ)⌋ ≤ 2 * ⌊Real.logb 2 ((x : ℕ) : ℝ)⌋ + 1 := Iff.rfl

/-- Every element $y$ in $S'(x)$ belongs to $\{x^2, 2x^2 + x, 3x^2 + 2x\}$. -/
theorem MemSqCandidateSet.eq_sq_or {x y : ℕ+} (h : MemSqCandidateSet x y) :
    y = x * x ∨ y = 2 * x * x + x ∨ y = 3 * x * x + 2 * x := by
  rcases h with ⟨hmult, -, -, hlog⟩
  rw [memMultipleConsecSet_iff_exists_mul, add_coe] at hmult
  obtain ⟨k, hk⟩ := hmult
  have hxpos : 0 < (x : ℕ) := x.pos
  have hypos : 0 < (y : ℕ) := y.pos
  rcases k with _ | _ | _ | _ | k
  · simp at hk
  · left; apply PNat.eq; simp only [mul_coe]; nlinarith
  · right; left; apply PNat.eq; simp only [add_coe, mul_coe, val_ofNat]; nlinarith
  · right; right; apply PNat.eq; simp only [add_coe, mul_coe, val_ofNat]; nlinarith
  · exfalso
    rw [floor_logb_two_natCast (y : ℕ) y.pos,
      floor_logb_two_natCast (x : ℕ) x.pos] at hlog
    have hlog_nat : Nat.log 2 (y : ℕ) ≤ 2 * Nat.log 2 (x : ℕ) + 1 := by omega
    set l := Nat.log 2 (x : ℕ)
    have h2l : 2 ^ l ≤ (x : ℕ) := Nat.pow_log_le_self 2 x.ne_zero
    have hpow_le : 2 ^ (2 * l + 2) ≤ (y : ℕ) := by
      calc 2 ^ (2 * l + 2) = 2 ^ (l + l) * 2 ^ 2 := by rw [← pow_add, two_mul]
      _ = 4 * 2 ^ l * 2 ^ l := by rw [pow_add]; ring
      _ ≤ 4 * (x : ℕ) * (x : ℕ) := by nlinarith [Nat.mul_le_mul h2l h2l]
      _ ≤ (y : ℕ) := by nlinarith
    have hge_log := (Nat.le_log_iff_pow_le (by decide) y.ne_zero).mpr hpow_le
    omega

/-- For every $x \in \mathbb{N}_{>0}$ with $1 < x$, the square $x^2$ belongs to $S'(x)$. -/
theorem memSqCandidateSet_sq {x : ℕ+} (hx : 1 < x) : MemSqCandidateSet x (x * x) := by
  refine ⟨?_, hx, ?_, ?_⟩
  · rw [memMultipleConsecSet_iff_exists_mul, add_coe, mul_coe]; exact ⟨1, by ring⟩
  · rw [← coe_lt_coe, mul_coe, one_coe]; have hx2 : 2 ≤ (x : ℕ) := hx; nlinarith
  · rw [floor_logb_two_natCast ((x * x : ℕ+) : ℕ) (x * x).pos,
      floor_logb_two_natCast (x : ℕ) x.pos]
    set l := Nat.log 2 (x : ℕ)
    have hlt_x : (x : ℕ) < 2 ^ (l + 1) := Nat.lt_pow_succ_log_self (by decide) (x : ℕ)
    have hlt_sq : ((x * x : ℕ+) : ℕ) < 2 ^ (2 * l + 2) := by
      rw [mul_coe]
      calc (x : ℕ) * (x : ℕ) < 2 ^ (l + 1) * 2 ^ (l + 1) := Nat.mul_lt_mul_of_lt_of_lt hlt_x hlt_x
      _ = 2 ^ (2 * l + 2) := by rw [← pow_add]; ring_nf
    have hlog_lt := (Nat.log_lt_iff_lt_pow (by decide) (x * x).ne_zero).mpr hlt_sq
    omega

/-- Divisibility filter $P(x, y) := (x + 2 \mid y + 2x) \wedge (x + 3 \mid y + 3x)$. -/
def SqFilterPred (x y : ℕ+) : Prop :=
  ((x : ℕ) + 2 ∣ (y : ℕ) + 2 * (x : ℕ)) ∧ ((x : ℕ) + 3 ∣ (y : ℕ) + 3 * (x : ℕ))

theorem sqFilterPred_def (x y : ℕ+) :
    SqFilterPred x y =
      (((x : ℕ) + 2 ∣ (y : ℕ) + 2 * (x : ℕ)) ∧ ((x : ℕ) + 3 ∣ (y : ℕ) + 3 * (x : ℕ))) := by rfl

@[simp, grind =]
theorem sqFilterPred_iff (x y : ℕ+) :
    SqFilterPred x y ↔
      ((x : ℕ) + 2 ∣ (y : ℕ) + 2 * (x : ℕ)) ∧ ((x : ℕ) + 3 ∣ (y : ℕ) + 3 * (x : ℕ)) := Iff.rfl

/-- Every square $y = x^2$ satisfies `SqFilterPred x (x * x)`. -/
theorem sqFilterPred_sq (x : ℕ+) : SqFilterPred x (x * x) := by
  rw [sqFilterPred_iff, mul_coe]; exact ⟨⟨(x : ℕ), by ring⟩, ⟨(x : ℕ), by ring⟩⟩

/-- For every $x \in \mathbb{N}_{>0}$, $2x^2 + x$ is rejected by `SqFilterPred`. -/
theorem not_sqFilterPred_two_mul_sq_add (x : ℕ+) : ¬ SqFilterPred x (2 * x * x + x) := by
  rintro ⟨hdvd2, -⟩
  simp only [add_coe, mul_coe, val_ofNat] at hdvd2
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero x.ne_zero
  rw [hm] at hdvd2
  have hrew : 2 * (m + 1) * (m + 1) + (m + 1) + 2 * (m + 1) = (m + 1 + 2) * (2 * m + 1) + 2 := by
    ring
  rw [hrew, Nat.dvd_add_right ⟨2 * m + 1, rfl⟩] at hdvd2
  exact absurd (Nat.le_of_dvd (by decide) hdvd2) (by omega)

/-- For every $x \in \mathbb{N}_{>0}$, $3x^2 + 2x$ is rejected by `SqFilterPred`. -/
theorem not_sqFilterPred_three_mul_sq_add (x : ℕ+) : ¬ SqFilterPred x (3 * x * x + 2 * x) := by
  rintro ⟨hdvd2, hdvd3⟩
  simp only [add_coe, mul_coe, val_ofNat] at hdvd2 hdvd3
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero x.ne_zero
  rw [hm] at hdvd2 hdvd3
  have hrew :
      3 * (m + 1) * (m + 1) + 2 * (m + 1) + 2 * (m + 1) = (m + 1 + 2) * (3 * m + 1) + 4 := by
    ring
  rw [hrew, Nat.dvd_add_right ⟨3 * m + 1, rfl⟩] at hdvd2
  have hle : m + 1 + 2 ≤ 4 := Nat.le_of_dvd (by decide) hdvd2
  rcases Nat.eq_or_lt_of_le (by omega : m ≤ 1) with rfl | hm0
  · norm_num at hdvd3
  · obtain rfl : m = 0 := by omega
    norm_num at hdvd2

/-- Combining `MemSqCandidateSet` and `SqFilterPred` isolates squaring on $\mathbb{N}_{>1}$. -/
theorem memSqCandidateSet_and_sqFilterPred_iff (x y : ℕ+) :
    MemSqCandidateSet x y ∧ SqFilterPred x y ↔ 1 < x ∧ y = x * x := by
  refine ⟨fun ⟨hcand, hfilt⟩ ↦ ?_, fun ⟨hx, hy⟩ ↦ hy ▸ ⟨memSqCandidateSet_sq hx, sqFilterPred_sq x⟩⟩
  rcases hcand.eq_sq_or with rfl | rfl | rfl
  · exact ⟨hcand.2.1, rfl⟩
  · exact (not_sqFilterPred_two_mul_sq_add x hfilt).elim
  · exact (not_sqFilterPred_three_mul_sq_add x hfilt).elim

/-- Existential power-circuit characterization of squaring $y = x^2$ with $x > 1$ over all
$x, y \in \mathbb{N}_{>0}$. -/
theorem sq_characterization_iff (x y : ℕ+) :
    (∃ lx ly : ℕ+,
      (powerCircuitOp 1 lx ≤ x ∧ x < powerCircuitOp 1 (lx + 1)) ∧
      (powerCircuitOp 1 ly ≤ y ∧ y < powerCircuitOp 1 (ly + 1)) ∧
      ly ≤ lx + lx + 1 ∧ MemMultipleConsecSet x (y + x) ∧ SqFilterPred x y) ↔
      1 < x ∧ y = x * x := by
  rw [← memSqCandidateSet_and_sqFilterPred_iff]
  constructor
  · rintro ⟨lx, ly, hlx, hly, hle, hmult, hfilt⟩
    rw [powerCircuitOp_le_and_lt_iff] at hlx hly
    rcases hlx with ⟨hx, hlx_eq⟩
    rcases hly with ⟨hy, hly_eq⟩
    have hle_coe : (ly : ℕ) ≤ (lx : ℕ) + (lx : ℕ) + 1 := by exact_mod_cast hle
    exact ⟨⟨hmult, hx, hy, by omega⟩, hfilt⟩
  · rintro ⟨⟨hmult, hx, hy, hlog⟩, hfilt⟩
    refine ⟨floorLogTwoGtOne ⟨x, hx⟩, floorLogTwoGtOne ⟨y, hy⟩, ?_, ?_, ?_, hmult, hfilt⟩
    · rw [← eq_floorLogTwoGtOne_iff ⟨x, hx⟩]
    · rw [← eq_floorLogTwoGtOne_iff ⟨y, hy⟩]
    · rw [← coe_le_coe, add_coe, add_coe, one_coe]
      have hlx : ((floorLogTwoGtOne ⟨x, hx⟩ : ℕ) : ℤ) = ⌊Real.logb 2 ((x : ℕ) : ℝ)⌋ :=
        intCast_floorLogTwoGtOne ⟨x, hx⟩
      have hly : ((floorLogTwoGtOne ⟨y, hy⟩ : ℕ) : ℤ) = ⌊Real.logb 2 ((y : ℕ) : ℝ)⌋ :=
        intCast_floorLogTwoGtOne ⟨y, hy⟩
      omega

/-- Polarization characterization of multiplication $z = x y$ with $x, y > 1$ over all
$x, y, z \in \mathbb{N}_{>0}$ via three squaring witnesses and $z + z + x^2 + y^2 = (x + y)^2$. -/
theorem mul_characterization_iff (x y z : ℕ+) :
    (∃ sx sy sxy : ℕ+,
      (1 < x ∧ sx = x * x) ∧ (1 < y ∧ sy = y * y) ∧
      (1 < x + y ∧ sxy = (x + y) * (x + y)) ∧ z + z + sx + sy = sxy) ↔
      1 < x ∧ 1 < y ∧ z = x * y := by
  constructor
  · rintro ⟨sx, sy, sxy, ⟨hx, rfl⟩, ⟨hy, rfl⟩, ⟨-, rfl⟩, hpol⟩
    refine ⟨hx, hy, PNat.eq ?_⟩
    have hcoe := congrArg PNat.val hpol
    simp only [add_coe, mul_coe] at hcoe
    nlinarith
  · rintro ⟨hx, hy, rfl⟩
    have hxy1 : 1 < x + y := by
      rw [← coe_lt_coe, add_coe, one_coe]
      have hx0 : 1 ≤ (x : ℕ) := x.pos
      have hy0 : 1 ≤ (y : ℕ) := y.pos
      omega
    refine ⟨x * x, y * y, (x + y) * (x + y), ⟨hx, rfl⟩, ⟨hy, rfl⟩, ⟨hxy1, rfl⟩, PNat.eq ?_⟩
    simp only [add_coe, mul_coe]; ring

end Papers.arxiv_2601_00835

end
