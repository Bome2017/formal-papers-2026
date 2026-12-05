module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ma\l{}gorzata Nowak-K\k{e}pczyk, "Stack
   Constructions and Equality Cases for Laffey's Bound for Maximal Commutative Matrix Algebras",
   arXiv:2605.01387 (v4), https://arxiv.org/abs/2605.01387v4. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4 (licensed
   under Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2605_01387/README.md.
-/

public import Papers.arxiv_2605_01387.LocalBounds
public import Papers.arxiv_2605_01387.StandardBricks

import Mathlib.Tactic.FinCases

/-!
# The Outer-Pair Envelope and Arithmetic Stacking Criterion

Formalizes Section 6 of Ma\l{}gorzata
Nowak-K\k{e}pczyk's preprint *Stack Constructions and Equality Cases for Laffey's Bound for
Maximal Commutative Matrix Algebras* (`arXiv:2605.01387v4`,
`Stack_simplified.tex`, lines 2082--2433):

1. **Continuous outer-pair envelope**: `betaRatio`, `gammaOuter`, the
   exact `ℤ`-cast bridge `laffeyExpr_cast_int_eq`, and `laffeyProfile_eq_sub_floor_sup`.
2. **Balanced and nearly balanced envelope theorem**: exact rational
   difference identities, monotone diagonalization, interval maximality
   (`gammaOuter_balanced_max`, `gammaOuter_nearlyBalanced_max`), interval coverage for `n ≥ 14`
   (`exists_outerEnvelope_interval`), and `laffeyProfile_balanced_reduction`.
3. **Envelope ties**: `laffeyExpr_eq_laffeyProfile_of_floor_eq`.
4. **Sharp stacking criterion**: fractional-part function
   `phiFrac`, `isSharpType_iff_floor_betaRatio`, `isSharpType_stack_iff`, periodicity at
   `minBrickB0`, and `IsSharpType.stack_exact`.

All proofs use standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2605_01387

/-! ### 1. Outer-Pair Parameters and `L_3(n)` Envelope -/

section OuterFunctions

/-- The asymptotic saving slope $\beta_{a,c} = (a - 1)(c - 1) / (ac + 1)$. -/
def betaRatio (a c : ℕ) : ℚ :=
  ((a : ℚ) - 1) * ((c : ℚ) - 1) / ((a : ℚ) * c + 1)

theorem betaRatio_def (a c : ℕ) :
    betaRatio a c = ((a : ℚ) - 1) * ((c : ℚ) - 1) / ((a : ℚ) * c + 1) := by rfl

theorem betaRatio_comm (a c : ℕ) : betaRatio a c = betaRatio c a := by
  rw [betaRatio_def, betaRatio_def, mul_comm ((a : ℚ) - 1), mul_comm (a : ℚ)]

@[simp] theorem betaRatio_one_left (c : ℕ) : betaRatio 1 c = 0 := by
  simp [betaRatio_def]

@[simp] theorem betaRatio_one_right (a : ℕ) : betaRatio a 1 = 0 := by
  simp [betaRatio_def]

theorem one_sub_betaRatio (a c : ℕ) :
    1 - betaRatio a c = ((a : ℚ) + c) / ((a : ℚ) * c + 1) := by
  rw [betaRatio_def]
  have hden : (a : ℚ) * c + 1 ≠ 0 := by positivity
  field_simp; ring

theorem betaRatio_nonneg {a c : ℕ} (ha : 1 ≤ a) (hc : 1 ≤ c) : 0 ≤ betaRatio a c := by
  rw [betaRatio_def]
  have ha' : (0 : ℚ) ≤ (a : ℚ) - 1 := sub_nonneg.mpr (by exact_mod_cast ha)
  have hc' : (0 : ℚ) ≤ (c : ℚ) - 1 := sub_nonneg.mpr (by exact_mod_cast hc)
  positivity

theorem betaRatio_lt_one {a c : ℕ} (ha : 1 ≤ a) (hc : 1 ≤ c) : betaRatio a c < 1 := by
  rw [← sub_pos, one_sub_betaRatio]
  have hnum : (0 : ℚ) < (a : ℚ) + c := by exact_mod_cast Nat.add_pos_left ha c
  positivity

/-- **Equation.** The continuous outer-pair saving
$\gamma_{a,c}(n) = \beta_{a,c}\bigl(n - (a + 1)(c + 1)\bigr)$. -/
def gammaOuter (a c n : ℕ) : ℚ :=
  betaRatio a c * ((n : ℚ) - ((a : ℚ) + 1) * ((c : ℚ) + 1))

theorem gammaOuter_def (a c n : ℕ) :
    gammaOuter a c n = betaRatio a c * ((n : ℚ) - ((a : ℚ) + 1) * ((c : ℚ) + 1)) := by rfl

theorem gammaOuter_comm (a c n : ℕ) : gammaOuter a c n = gammaOuter c a n := by
  rw [gammaOuter_def, gammaOuter_def, betaRatio_comm, mul_comm ((a : ℚ) + 1)]

@[simp] theorem gammaOuter_one_left (c n : ℕ) : gammaOuter 1 c n = 0 := by
  simp [gammaOuter_def]

@[simp] theorem gammaOuter_one_right (a n : ℕ) : gammaOuter a 1 n = 0 := by
  simp [gammaOuter_def]

theorem gammaOuter_two_two_pos {n : ℕ} (hn : 14 ≤ n) : 0 < gammaOuter 2 2 n := by
  rw [gammaOuter_def, betaRatio_def]
  have hn' : (14 : ℚ) ≤ n := by exact_mod_cast hn
  norm_num; linarith

/-- Fractional part $\phi_{a,c}(b) = \{\beta_{a,c} b\}$ governing sharp stacking. -/
def phiFrac (a c b : ℕ) : ℚ :=
  Int.fract (betaRatio a c * b)

theorem phiFrac_def (a c b : ℕ) : phiFrac a c b = Int.fract (betaRatio a c * b) := by rfl

theorem phiFrac_nonneg (a c b : ℕ) : 0 ≤ phiFrac a c b :=
  Int.fract_nonneg _

theorem phiFrac_lt_one (a c b : ℕ) : phiFrac a c b < 1 :=
  Int.fract_lt_one _

/-- Exact `ℤ`-identity linking Laffey's expression `laffeyExpr a b c` to `⌊gammaOuter a c n⌋`. -/
theorem laffeyExpr_cast_int_eq {a b c n : ℕ} (ha : 1 ≤ a) (hc : 1 ≤ c) (hsum : a + b + c = n) :
    (Subalgebra.laffeyExpr a b c : ℤ) = (n : ℤ) - ⌊gammaOuter a c n⌋ := by
  rw [Subalgebra.laffeyExpr_eq_ceil]
  have hpos : (0 : ℚ) ≤ (b * (a + c) : ℚ) / (a * c + 1) := by positivity
  have hceil : (Nat.ceil ((b * (a + c) : ℚ) / (a * c + 1)) : ℤ) =
      ⌈(b * (a + c) : ℚ) / (a * c + 1)⌉ := Int.natCast_ceil_eq_ceil hpos
  have hid : (b * (a + c) : ℚ) / (a * c + 1) =
      (((n : ℤ) - (1 + (a : ℤ) * c) : ℤ) : ℚ) + (-gammaOuter a c n) := by
    rw [gammaOuter_def, betaRatio_def]
    have hsum' : (n : ℚ) = a + b + c := by exact_mod_cast hsum.symm
    have hden : (a : ℚ) * c + 1 ≠ 0 := by positivity
    push_cast; rw [hsum']; field_simp; ring
  push_cast
  rw [hceil, hid, Int.ceil_intCast_add, Int.ceil_neg]
  ring

theorem laffeyProfile_le_sub_floor_gammaOuter {n a c : ℕ} (ha : 1 ≤ a) (hc : 1 ≤ c)
    (hac : a + c < n) :
    (Subalgebra.laffeyProfile n : ℤ) ≤ (n : ℤ) - ⌊gammaOuter a c n⌋ := by
  have hle : Subalgebra.laffeyProfile n ≤ Subalgebra.laffeyExpr a (n - a - c) c :=
    Subalgebra.laffeyProfile_le ha (by omega) hc (by omega)
  have hle_z : (Subalgebra.laffeyProfile n : ℤ) ≤
      (Subalgebra.laffeyExpr a (n - a - c) c : ℤ) := by exact_mod_cast hle
  rwa [laffeyExpr_cast_int_eq (n := n) ha hc (by omega)] at hle_z

theorem exists_outerPair_attaining_laffeyProfile {n : ℕ} (hn : 3 ≤ n) :
    ∃ a c : ℕ, 1 ≤ a ∧ 1 ≤ c ∧ a + c < n ∧
      (Subalgebra.laffeyProfile n : ℤ) = (n : ℤ) - ⌊gammaOuter a c n⌋ ∧
      Subalgebra.laffeyExpr a (n - a - c) c = Subalgebra.laffeyProfile n := by
  obtain ⟨a, b, c, ha, hb, hc, hsum, hat⟩ := Subalgebra.exists_attaining_laffeyProfile hn
  have hb_eq : b = n - a - c := by omega
  subst hb_eq
  refine ⟨a, c, ha, hc, by omega, ?_, hat⟩
  rw [← hat, laffeyExpr_cast_int_eq ha hc hsum]

/-- **Equation.**
$L_3(n) = n - \max_{a,c \ge 1,\; a+c < n} \lfloor \gamma_{a,c}(n) \rfloor$. -/
theorem laffeyProfile_eq_sub_floor_sup {n : ℕ} (hn : 3 ≤ n) :
    Subalgebra.laffeyProfile n =
      ((n : ℤ) - sSup { m : ℤ | ∃ a c : ℕ, 1 ≤ a ∧ 1 ≤ c ∧ a + c < n ∧
        m = ⌊gammaOuter a c n⌋ }).toNat := by
  let S : Set ℤ := { m : ℤ | ∃ a c : ℕ, 1 ≤ a ∧ 1 ≤ c ∧ a + c < n ∧ m = ⌊gammaOuter a c n⌋ }
  have hne : S.Nonempty := ⟨⌊gammaOuter 1 1 n⌋, 1, 1, le_rfl, le_rfl, by omega, rfl⟩
  have hub : ∀ m ∈ S, m ≤ (n : ℤ) - (Subalgebra.laffeyProfile n : ℤ) := by
    rintro m ⟨a, c, ha, hc, hac, rfl⟩
    have h := laffeyProfile_le_sub_floor_gammaOuter ha hc hac
    omega
  have hbdd : BddAbove S := ⟨(n : ℤ) - (Subalgebra.laffeyProfile n : ℤ), hub⟩
  obtain ⟨a, c, ha, hc, hac, hprof, -⟩ := exists_outerPair_attaining_laffeyProfile hn
  have hmem : ⌊gammaOuter a c n⌋ ∈ S := ⟨a, c, ha, hc, hac, rfl⟩
  have hsup_le : sSup S ≤ (n : ℤ) - (Subalgebra.laffeyProfile n : ℤ) := csSup_le hne hub
  have hle_sup : (n : ℤ) - (Subalgebra.laffeyProfile n : ℤ) ≤ sSup S := by
    have := le_csSup hbdd hmem; omega
  have hsup_eq : sSup S = (n : ℤ) - (Subalgebra.laffeyProfile n : ℤ) := le_antisymm hsup_le hle_sup
  change Subalgebra.laffeyProfile n = ((n : ℤ) - sSup S).toNat
  rw [hsup_eq]
  omega

end OuterFunctions

/-! ### 2. Outer-Pair Envelope -/

section OuterEnvelopeTheorem

/-- Upper step threshold $N_+(a, c) = a^2 c + ac + 2a + c + 1$. -/
def outerThresholdPlus (a c : ℕ) : ℕ :=
  a ^ 2 * c + a * c + 2 * a + c + 1

theorem outerThresholdPlus_def (a c : ℕ) :
    outerThresholdPlus a c = a ^ 2 * c + a * c + 2 * a + c + 1 := by rfl

/-- Lower step threshold $N_-(a, c) = a c^2 - ac + a + 2c - 1$. -/
def outerThresholdMinus (a c : ℕ) : ℕ :=
  a * c ^ 2 - a * c + a + 2 * c - 1

theorem outerThresholdMinus_def (a c : ℕ) :
    outerThresholdMinus a c = a * c ^ 2 - a * c + a + 2 * c - 1 := by rfl

theorem outerThresholdMinus_cast_int {a c : ℕ} (hc : 1 ≤ c) :
    (outerThresholdMinus a c : ℤ) = (a : ℤ) * c ^ 2 - a * c + a + 2 * c - 1 := by
  rw [outerThresholdMinus_def]
  have h1 : a * c ≤ a * c ^ 2 := by
    rw [sq, ← mul_assoc]; exact Nat.le_mul_of_pos_right _ hc
  have h2 : 1 ≤ a * c ^ 2 - a * c + a + 2 * c := by omega
  zify [h1, h2]

theorem outerThresholdMinus_cast_rat {a c : ℕ} (hc : 1 ≤ c) :
    (outerThresholdMinus a c : ℚ) = (a : ℚ) * c ^ 2 - a * c + a + 2 * c - 1 := by
  exact_mod_cast outerThresholdMinus_cast_int hc

theorem outerThresholdMinus_sub_outerThresholdPlus {a c : ℕ} (hc : 1 ≤ c) :
    (outerThresholdMinus a c : ℤ) - outerThresholdPlus a c =
      ((a : ℤ) * c + 1) * ((c : ℤ) - a - 2) := by
  rw [outerThresholdMinus_cast_int hc, outerThresholdPlus_def]
  push_cast; ring

theorem outerThresholdPlus_le_outerThresholdMinus {a c : ℕ} (hac : a + 2 ≤ c) :
    outerThresholdPlus a c ≤ outerThresholdMinus a c := by
  have h := outerThresholdMinus_sub_outerThresholdPlus (a := a) (c := c) (by omega)
  have hdiff : (0 : ℤ) ≤ ((a : ℤ) * c + 1) * ((c : ℤ) - a - 2) :=
    mul_nonneg (by positivity) (by omega)
  omega

theorem gammaOuter_succ_left (a c n : ℕ) :
    gammaOuter (a + 1) c n - gammaOuter a c n =
      ((c : ℚ) ^ 2 - 1) * ((n : ℚ) - outerThresholdPlus a c) /
        (((a : ℚ) * c + 1) * ((a : ℚ) * c + c + 1)) := by
  rw [gammaOuter_def, gammaOuter_def, betaRatio_def, betaRatio_def, outerThresholdPlus_def]
  push_cast
  have h1 : (a : ℚ) * c + 1 ≠ 0 := by positivity
  have h2 : ((a : ℚ) + 1) * c + 1 ≠ 0 := by positivity
  have h3 : (a : ℚ) * c + c + 1 ≠ 0 := by positivity
  field_simp; ring

theorem gammaOuter_pred_right {a c : ℕ} (hc : 1 ≤ c) (n : ℕ) :
    gammaOuter a (c - 1) n - gammaOuter a c n =
      ((a : ℚ) ^ 2 - 1) * ((outerThresholdMinus a c : ℚ) - n) /
        (((a : ℚ) * c + 1) * ((a : ℚ) * c - a + 1)) := by
  obtain ⟨c', rfl⟩ := Nat.exists_eq_add_of_le' hc
  rw [Nat.add_sub_cancel, gammaOuter_comm a c' n, gammaOuter_comm a (c' + 1) n,
    ← neg_sub (gammaOuter (c' + 1) a n) (gammaOuter c' a n), gammaOuter_succ_left]
  rw [outerThresholdPlus_def, outerThresholdMinus_cast_rat hc]
  push_cast
  rw [show (a : ℚ) * (c' + 1) + 1 = (c' : ℚ) * a + a + 1 by ring,
    show (a : ℚ) * (c' + 1) - a + 1 = (c' : ℚ) * a + 1 by ring]
  have h1 : (c' : ℚ) * a + 1 ≠ 0 := by positivity
  have h2 : (c' : ℚ) * a + a + 1 ≠ 0 := by positivity
  field_simp; ring

/-- **Equation.** -/
theorem gammaOuter_balanced_near_diff (k n : ℕ) :
    gammaOuter k (k + 1) n - gammaOuter k k n =
      ((k : ℚ) ^ 2 - 1) * ((n : ℚ) - (k ^ 3 + k ^ 2 + 3 * k + 1)) /
        (((k : ℚ) ^ 2 + 1) * ((k : ℚ) ^ 2 + k + 1)) := by
  rw [gammaOuter_comm k (k + 1) n, gammaOuter_succ_left, outerThresholdPlus_def]
  push_cast
  have h1 : (k : ℚ) * k + 1 ≠ 0 := by positivity
  have h2 : (k : ℚ) * k + k + 1 ≠ 0 := by positivity
  have h3 : (k : ℚ) ^ 2 + 1 ≠ 0 := by positivity
  have h4 : (k : ℚ) ^ 2 + k + 1 ≠ 0 := by positivity
  field_simp; ring

/-- **Equation.** -/
theorem gammaOuter_near_next_diff (k n : ℕ) :
    gammaOuter (k + 1) (k + 1) n - gammaOuter k (k + 1) n =
      (k : ℚ) * (k + 2) * ((n : ℚ) - (k ^ 3 + 2 * k ^ 2 + 4 * k + 2)) /
        (((k : ℚ) ^ 2 + k + 1) * ((k : ℚ) ^ 2 + 2 * k + 2)) := by
  rw [gammaOuter_succ_left, outerThresholdPlus_def]
  push_cast
  have h1 : (k : ℚ) * (k + 1) + 1 ≠ 0 := by positivity
  have h2 : (k : ℚ) * (k + 1) + (k + 1) + 1 ≠ 0 := by positivity
  have h3 : (k : ℚ) ^ 2 + k + 1 ≠ 0 := by positivity
  have h4 : (k : ℚ) ^ 2 + 2 * k + 2 ≠ 0 := by positivity
  field_simp; ring

/-- Monotone reduction toward balanced or nearly balanced outer pairs `(k, k)` or `(k, k + 1)`. -/
theorem exists_balanced_or_nearlyBalanced_ge_gammaOuter {a c n : ℕ}
    (ha : 2 ≤ a) (hac : a ≤ c) (hsum : a + c < n) :
    ∃ k : ℕ, 2 ≤ k ∧
      ((2 * k < n ∧ gammaOuter a c n ≤ gammaOuter k k n) ∨
        (2 * k + 1 < n ∧ gammaOuter a c n ≤ gammaOuter k (k + 1) n)) := by
  suffices ∀ d a' c' : ℕ, 2 ≤ a' → a' ≤ c' → c' - a' = d → a' + c' < n →
      ∃ k : ℕ, 2 ≤ k ∧
        ((2 * k < n ∧ gammaOuter a' c' n ≤ gammaOuter k k n) ∨
          (2 * k + 1 < n ∧ gammaOuter a' c' n ≤ gammaOuter k (k + 1) n)) by
    exact this (c - a) a c ha hac rfl hsum
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro a' c' ha' hac' hd hsum'
    rcases le_or_gt d 1 with hd1 | hd2
    · interval_cases d
      · have hca : c' = a' := by omega
        exact ⟨a', ha', Or.inl ⟨by omega, by rw [hca]⟩⟩
      · have hca : c' = a' + 1 := by omega
        exact ⟨a', ha', Or.inr ⟨by omega, by rw [hca]⟩⟩
    · have hca2 : a' + 2 ≤ c' := by omega
      have hmin_ge : a' + c' + 1 ≤ outerThresholdMinus a' c' := by
        have hid : (outerThresholdMinus a' c' : ℤ) - (a' + c' + 1 : ℤ) =
            (a' : ℤ) * c' * (c' - 1) + c' - 2 := by
          rw [outerThresholdMinus_cast_int (by omega)]; ring
        have hpos : (0 : ℤ) ≤ (a' : ℤ) * c' * (c' - 1) + c' - 2 := by
          have hc1 : (1 : ℤ) ≤ c' := by exact_mod_cast (by omega : 1 ≤ c')
          have h1 : (0 : ℤ) ≤ (a' : ℤ) * c' * (c' - 1) :=
            mul_nonneg (by positivity) (sub_nonneg.mpr hc1)
          omega
        omega
      by_cases hn : n ≤ outerThresholdMinus a' c'
      · have hstep : gammaOuter a' c' n ≤ gammaOuter a' (c' - 1) n := by
          rw [← sub_nonneg, gammaOuter_pred_right (by omega) n]
          have ha2 : (0 : ℚ) ≤ (a' : ℚ) ^ 2 - 1 := by
            have : (2 : ℚ) ≤ a' := by exact_mod_cast ha'
            nlinarith
          have hnum : (0 : ℚ) ≤ (outerThresholdMinus a' c' : ℚ) - n := by
            exact sub_nonneg.mpr (by exact_mod_cast hn)
          have hden : (0 : ℚ) < ((a' : ℚ) * c' + 1) * ((a' : ℚ) * c' - a' + 1) := by
            have hc1 : (1 : ℚ) ≤ c' := by exact_mod_cast (by omega : 1 ≤ c')
            have : (0 : ℚ) < (a' : ℚ) * c' - a' + 1 := by nlinarith
            positivity
          exact div_nonneg (mul_nonneg ha2 hnum) hden.le
        obtain ⟨k, hk, hres⟩ :=
          ih (d - 1) (by omega) a' (c' - 1) ha' (by omega) (by omega) (by omega)
        exact ⟨k, hk, hres.imp (fun ⟨hlt, hle⟩ ↦ ⟨hlt, hstep.trans hle⟩)
          (fun ⟨hlt, hle⟩ ↦ ⟨hlt, hstep.trans hle⟩)⟩
      · have hplus_le : outerThresholdPlus a' c' ≤ n :=
          (outerThresholdPlus_le_outerThresholdMinus hca2).trans (by omega)
        have hstep : gammaOuter a' c' n ≤ gammaOuter (a' + 1) c' n := by
          rw [← sub_nonneg, gammaOuter_succ_left a' c' n]
          have hc2 : (0 : ℚ) ≤ (c' : ℚ) ^ 2 - 1 := by
            have : (2 : ℚ) ≤ c' := by exact_mod_cast (by omega : 2 ≤ c')
            nlinarith
          have hnum : (0 : ℚ) ≤ (n : ℚ) - outerThresholdPlus a' c' :=
            sub_nonneg.mpr (by exact_mod_cast hplus_le)
          have hden : (0 : ℚ) < ((a' : ℚ) * c' + 1) * ((a' : ℚ) * c' + c' + 1) := by positivity
          exact div_nonneg (mul_nonneg hc2 hnum) hden.le
        obtain ⟨k, hk, hres⟩ :=
          ih (d - 1) (by omega) (a' + 1) c' (by omega) (by omega) (by omega) (by omega)
        exact ⟨k, hk, hres.imp (fun ⟨hlt, hle⟩ ↦ ⟨hlt, hstep.trans hle⟩)
          (fun ⟨hlt, hle⟩ ↦ ⟨hlt, hstep.trans hle⟩)⟩

private def chainPair (m : ℕ) : ℕ × ℕ :=
  (m / 2, (m + 1) / 2)

private def chainThreshold (m : ℕ) : ℕ :=
  let k := m / 2
  if m % 2 = 0 then k ^ 3 + k ^ 2 + 3 * k + 1 else k ^ 3 + 2 * k ^ 2 + 4 * k + 2

private lemma chainThreshold_even (k : ℕ) :
    chainThreshold (2 * k) = k ^ 3 + k ^ 2 + 3 * k + 1 := by
  simp [chainThreshold]

private lemma chainThreshold_odd (k : ℕ) :
    chainThreshold (2 * k + 1) = k ^ 3 + 2 * k ^ 2 + 4 * k + 2 := by
  simp [chainThreshold, Nat.add_div]

private lemma chainThreshold_mono : Monotone chainThreshold := by
  refine monotone_nat_of_le_succ fun m ↦ ?_
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · rw [chainThreshold_even, chainThreshold_odd]; nlinarith
  · rw [chainThreshold_odd, show 2 * k + 1 + 1 = 2 * (k + 1) by ring, chainThreshold_even]
    nlinarith

private lemma chainThreshold_pred_even {k : ℕ} (hk : 1 ≤ k) :
    chainThreshold (2 * k - 1) = k ^ 3 - k ^ 2 + 3 * k - 1 := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [show 2 * (k' + 1) - 1 = 2 * k' + 1 by omega, chainThreshold_odd]
  have hge1 : (k' + 1) ^ 2 ≤ (k' + 1) ^ 3 := by nlinarith
  have hge2 : 1 ≤ (k' + 1) ^ 3 - (k' + 1) ^ 2 + 3 * (k' + 1) := by omega
  zify [hge1, hge2]; ring

private lemma gammaOuter_chainPair_succ_le {m n : ℕ} (hm : 4 ≤ m) (hn : n ≤ chainThreshold m) :
    gammaOuter (chainPair (m + 1)).1 (chainPair (m + 1)).2 n ≤
      gammaOuter (chainPair m).1 (chainPair m).2 n := by
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · have hk : 2 ≤ k := by omega
    rw [chainThreshold_even] at hn
    simp only [chainPair, Nat.mul_div_right k (by decide : 0 < 2),
      show (2 * k + 1) / 2 = k by omega, show (2 * k + 1 + 1) / 2 = k + 1 by omega]
    rw [← sub_nonpos, gammaOuter_balanced_near_diff]
    have hk2 : (0 : ℚ) ≤ (k : ℚ) ^ 2 - 1 := by
      have : (2 : ℚ) ≤ k := by exact_mod_cast hk
      nlinarith
    have hnum : (n : ℚ) - (k ^ 3 + k ^ 2 + 3 * k + 1) ≤ 0 := by
      have : (n : ℚ) ≤ k ^ 3 + k ^ 2 + 3 * k + 1 := by exact_mod_cast hn
      linarith
    have hden : (0 : ℚ) < ((k : ℚ) ^ 2 + 1) * ((k : ℚ) ^ 2 + k + 1) := by positivity
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hk2 hnum) hden.le
  · have hk : 1 ≤ k := by omega
    rw [chainThreshold_odd] at hn
    simp only [chainPair, show (2 * k + 1) / 2 = k by omega,
      show (2 * k + 1 + 1) / 2 = k + 1 by omega, show (2 * k + 1 + 1 + 1) / 2 = k + 1 by omega]
    rw [← sub_nonpos, gammaOuter_near_next_diff]
    have hk2 : (0 : ℚ) ≤ (k : ℚ) * (k + 2) := by positivity
    have hnum : (n : ℚ) - (k ^ 3 + 2 * k ^ 2 + 4 * k + 2) ≤ 0 := by
      have : (n : ℚ) ≤ k ^ 3 + 2 * k ^ 2 + 4 * k + 2 := by exact_mod_cast hn
      linarith
    have hden : (0 : ℚ) < ((k : ℚ) ^ 2 + k + 1) * ((k : ℚ) ^ 2 + 2 * k + 2) := by positivity
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hk2 hnum) hden.le

private lemma gammaOuter_chainPair_le_succ {m n : ℕ} (hm : 4 ≤ m) (hn : chainThreshold m ≤ n) :
    gammaOuter (chainPair m).1 (chainPair m).2 n ≤
      gammaOuter (chainPair (m + 1)).1 (chainPair (m + 1)).2 n := by
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · have hk : 2 ≤ k := by omega
    rw [chainThreshold_even] at hn
    simp only [chainPair, Nat.mul_div_right k (by decide : 0 < 2),
      show (2 * k + 1) / 2 = k by omega, show (2 * k + 1 + 1) / 2 = k + 1 by omega]
    rw [← sub_nonneg, gammaOuter_balanced_near_diff]
    have hk2 : (0 : ℚ) ≤ (k : ℚ) ^ 2 - 1 := by
      have : (2 : ℚ) ≤ k := by exact_mod_cast hk
      nlinarith
    have hnum : 0 ≤ (n : ℚ) - (k ^ 3 + k ^ 2 + 3 * k + 1) := by
      have : (k : ℚ) ^ 3 + k ^ 2 + 3 * k + 1 ≤ n := by exact_mod_cast hn
      linarith
    have hden : (0 : ℚ) < ((k : ℚ) ^ 2 + 1) * ((k : ℚ) ^ 2 + k + 1) := by positivity
    exact div_nonneg (mul_nonneg hk2 hnum) hden.le
  · have hk : 1 ≤ k := by omega
    rw [chainThreshold_odd] at hn
    simp only [chainPair, show (2 * k + 1) / 2 = k by omega,
      show (2 * k + 1 + 1) / 2 = k + 1 by omega, show (2 * k + 1 + 1 + 1) / 2 = k + 1 by omega]
    rw [← sub_nonneg, gammaOuter_near_next_diff]
    have hk2 : (0 : ℚ) ≤ (k : ℚ) * (k + 2) := by positivity
    have hnum : 0 ≤ (n : ℚ) - (k ^ 3 + 2 * k ^ 2 + 4 * k + 2) := by
      have : (k : ℚ) ^ 3 + 2 * k ^ 2 + 4 * k + 2 ≤ n := by exact_mod_cast hn
      linarith
    have hden : (0 : ℚ) < ((k : ℚ) ^ 2 + k + 1) * ((k : ℚ) ^ 2 + 2 * k + 2) := by positivity
    exact div_nonneg (mul_nonneg hk2 hnum) hden.le

private lemma gammaOuter_chainPair_max {m j n : ℕ} (hm : 4 ≤ m) (hj : 4 ≤ j)
    (hlo : chainThreshold (m - 1) ≤ n) (hhi : n ≤ chainThreshold m) :
    gammaOuter (chainPair j).1 (chainPair j).2 n ≤
      gammaOuter (chainPair m).1 (chainPair m).2 n := by
  rcases le_total j m with hjm | hmj
  · suffices ∀ d i : ℕ, 4 ≤ i → i + d = m →
        gammaOuter (chainPair i).1 (chainPair i).2 n ≤
          gammaOuter (chainPair m).1 (chainPair m).2 n from
      this (m - j) j hj (by omega)
    intro d
    induction d with
    | zero => intro i _ hi; subst hi; exact le_rfl
    | succ d ihd =>
      intro i hi hsum
      exact (gammaOuter_chainPair_le_succ hi
        ((chainThreshold_mono (by omega)).trans hlo)).trans
        (ihd (i + 1) (by omega) (by omega))
  · suffices ∀ d i : ℕ, m + d = i →
        gammaOuter (chainPair i).1 (chainPair i).2 n ≤
          gammaOuter (chainPair m).1 (chainPair m).2 n from
      this (j - m) j (by omega)
    intro d
    induction d with
    | zero => intro i hi; subst hi; exact le_rfl
    | succ d ihd =>
      intro i hsum
      have hstep : gammaOuter (chainPair (m + d + 1)).1 (chainPair (m + d + 1)).2 n ≤
          gammaOuter (chainPair (m + d)).1 (chainPair (m + d)).2 n :=
        gammaOuter_chainPair_succ_le (by omega) (hhi.trans (chainThreshold_mono (by omega)))
      have : i = m + d + 1 := by omega
      rw [this]
      exact hstep.trans (ihd (m + d) rfl)

private lemma gammaOuter_chainPair_nonneg {m n : ℕ} (hm : 4 ≤ m)
    (hlo : chainThreshold (m - 1) ≤ n) :
    0 ≤ gammaOuter (chainPair m).1 (chainPair m).2 n := by
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · have hk : 2 ≤ k := by omega
    rw [chainThreshold_pred_even (by omega)] at hlo
    have hprod : (k + 1) * (k + 1) ≤ n := by
      have hz1 : k ^ 2 ≤ k ^ 3 := by nlinarith
      have hz2 : 1 ≤ k ^ 3 - k ^ 2 + 3 * k := by omega
      have hlo_z := hlo
      zify [hz1, hz2] at hlo_z
      have hk_z : (2 : ℤ) ≤ k := by exact_mod_cast hk
      have hlin : (k : ℤ) ^ 3 - k ^ 2 + 3 * k - 1 - ((k : ℤ) + 1) * (k + 1) =
          k * (k - 1) ^ 2 - 2 := by ring
      have hsq : (2 : ℤ) ≤ k * (k - 1) ^ 2 := by nlinarith
      zify; linarith
    simp only [chainPair, Nat.mul_div_right k (by decide : 0 < 2),
      show (2 * k + 1) / 2 = k by omega, gammaOuter_def]
    refine mul_nonneg (betaRatio_nonneg (by omega) (by omega)) (sub_nonneg.mpr ?_)
    exact_mod_cast hprod
  · have hk : 2 ≤ k := by omega
    rw [show 2 * k + 1 - 1 = 2 * k by omega, chainThreshold_even] at hlo
    have hprod : (k + 1) * (k + 2) ≤ n := by
      have : k ^ 3 ≥ 8 := by nlinarith
      nlinarith
    simp only [chainPair, show (2 * k + 1) / 2 = k by omega,
      show (2 * k + 1 + 1) / 2 = k + 1 by omega, gammaOuter_def]
    refine mul_nonneg (betaRatio_nonneg (by omega) (by omega)) (sub_nonneg.mpr ?_)
    exact_mod_cast hprod

private lemma gammaOuter_le_chainPair {m n a c : ℕ} (hm : 4 ≤ m)
    (hlo : chainThreshold (m - 1) ≤ n) (hhi : n ≤ chainThreshold m)
    (ha : 1 ≤ a) (hc : 1 ≤ c) (hac : a + c < n) :
    gammaOuter a c n ≤ gammaOuter (chainPair m).1 (chainPair m).2 n := by
  by_cases h1 : a = 1 ∨ c = 1
  · rcases h1 with rfl | rfl
    · simpa using gammaOuter_chainPair_nonneg hm hlo
    · simpa using gammaOuter_chainPair_nonneg hm hlo
  · have ha2 : 2 ≤ a := by omega
    have hc2 : 2 ≤ c := by omega
    have hsymm : ∀ a' c' : ℕ, 2 ≤ a' → a' ≤ c' → a' + c' < n →
        gammaOuter a' c' n ≤ gammaOuter (chainPair m).1 (chainPair m).2 n := by
      intro a' c' ha' hac' hsum'
      obtain ⟨k, hk, hres⟩ := exists_balanced_or_nearlyBalanced_ge_gammaOuter ha' hac' hsum'
      rcases hres with ⟨_, hle⟩ | ⟨_, hle⟩
      · refine hle.trans ?_
        have hcp : (k, k) = chainPair (2 * k) := by
          simp [chainPair, show (2 * k + 1) / 2 = k by omega]
        rw [show gammaOuter k k n = gammaOuter (chainPair (2 * k)).1 (chainPair (2 * k)).2 n by
          simp [← hcp]]
        exact gammaOuter_chainPair_max hm (by omega) hlo hhi
      · refine hle.trans ?_
        have hcp : (k, k + 1) = chainPair (2 * k + 1) := by
          simp [chainPair, show (2 * k + 1) / 2 = k by omega,
            show (2 * k + 1 + 1) / 2 = k + 1 by omega]
        rw [show gammaOuter k (k + 1) n =
          gammaOuter (chainPair (2 * k + 1)).1 (chainPair (2 * k + 1)).2 n by simp [← hcp]]
        exact gammaOuter_chainPair_max hm (by omega) hlo hhi
    rcases le_total a c with hac' | hca'
    · exact hsymm a c ha2 hac' hac
    · rw [gammaOuter_comm]; exact hsymm c a hc2 hca' (by omega)

private lemma laffeyProfile_eq_laffeyExpr_of_gammaOuter_max {a₀ c₀ n : ℕ}
    (ha₀ : 1 ≤ a₀) (hc₀ : 1 ≤ c₀) (hac₀ : a₀ + c₀ < n)
    (hmax : ∀ a c : ℕ, 1 ≤ a → 1 ≤ c → a + c < n → gammaOuter a c n ≤ gammaOuter a₀ c₀ n) :
    Subalgebra.laffeyProfile n = Subalgebra.laffeyExpr a₀ (n - a₀ - c₀) c₀ := by
  have hub : Subalgebra.laffeyProfile n ≤ Subalgebra.laffeyExpr a₀ (n - a₀ - c₀) c₀ :=
    Subalgebra.laffeyProfile_le ha₀ (by omega) hc₀ (by omega)
  have hlb : Subalgebra.laffeyExpr a₀ (n - a₀ - c₀) c₀ ≤ Subalgebra.laffeyProfile n := by
    refine Subalgebra.le_laffeyProfile (by omega) fun a b c ha hb hc hsum ↦ ?_
    have hfl : ⌊gammaOuter a c n⌋ ≤ ⌊gammaOuter a₀ c₀ n⌋ :=
      Int.floor_mono (hmax a c ha hc (by omega))
    have h1 := laffeyExpr_cast_int_eq (n := n) ha₀ hc₀ (by omega : a₀ + (n - a₀ - c₀) + c₀ = n)
    have h2 := laffeyExpr_cast_int_eq (n := n) ha hc hsum
    omega
  omega

/-- **Theorem (`\label{thm:outer-envelope}`, balanced interval).**
For $k \ge 2$ and $k^3 - k^2 + 3k - 1 \le n \le k^3 + k^2 + 3k + 1$, the balanced pair $(k, k)$
maximizes $\gamma_{a,c}(n)$ over all $a, c \ge 1$ with $a + c < n$, and attains $L_3(n)$. -/
theorem gammaOuter_balanced_max {k n : ℕ} (hk : 2 ≤ k)
    (hlo : k ^ 3 - k ^ 2 + 3 * k - 1 ≤ n) (hhi : n ≤ k ^ 3 + k ^ 2 + 3 * k + 1) :
    2 * k < n ∧
      (∀ a c : ℕ, 1 ≤ a → 1 ≤ c → a + c < n → gammaOuter a c n ≤ gammaOuter k k n) ∧
      Subalgebra.laffeyProfile n = Subalgebra.laffeyExpr k (n - 2 * k) k := by
  have h2k : 2 * k < n := by
    have hk_z : (2 : ℤ) ≤ k := by exact_mod_cast hk
    have h1 : k ^ 2 ≤ k ^ 3 := by nlinarith
    have h2 : 1 ≤ k ^ 3 - k ^ 2 + 3 * k := by omega
    have hlo_z := hlo
    zify [h1, h2] at hlo_z
    have : (2 : ℤ) * k < k ^ 3 - k ^ 2 + 3 * k - 1 := by nlinarith
    omega
  have hmax : ∀ a c : ℕ, 1 ≤ a → 1 ≤ c → a + c < n → gammaOuter a c n ≤ gammaOuter k k n := by
    intro a c ha hc hac
    have hlo' : chainThreshold (2 * k - 1) ≤ n := by
      rwa [chainThreshold_pred_even (by omega)]
    have hhi' : n ≤ chainThreshold (2 * k) := by
      rwa [chainThreshold_even]
    have h := gammaOuter_le_chainPair (m := 2 * k) (by omega) hlo' hhi' ha hc hac
    have hcp : (k, k) = chainPair (2 * k) := by
      simp [chainPair, show (2 * k + 1) / 2 = k by omega]
    simpa [← hcp] using h
  have hprof := laffeyProfile_eq_laffeyExpr_of_gammaOuter_max (by omega) (by omega)
    (by omega : k + k < n) hmax
  rw [show n - k - k = n - 2 * k by omega] at hprof
  exact ⟨h2k, hmax, hprof⟩

/-- **Theorem (`\label{thm:outer-envelope}`, nearly balanced interval).**
For $k \ge 2$ and $k^3 + k^2 + 3k + 1 \le n \le k^3 + 2k^2 + 4k + 2$, the nearly balanced pair
$(k, k + 1)$ maximizes $\gamma_{a,c}(n)$ over all $a, c \ge 1$ with $a + c < n$, and attains
$L_3(n)$. -/
theorem gammaOuter_nearlyBalanced_max {k n : ℕ} (hk : 2 ≤ k)
    (hlo : k ^ 3 + k ^ 2 + 3 * k + 1 ≤ n) (hhi : n ≤ k ^ 3 + 2 * k ^ 2 + 4 * k + 2) :
    2 * k + 1 < n ∧
      (∀ a c : ℕ, 1 ≤ a → 1 ≤ c → a + c < n → gammaOuter a c n ≤ gammaOuter k (k + 1) n) ∧
      Subalgebra.laffeyProfile n = Subalgebra.laffeyExpr k (n - (2 * k + 1)) (k + 1) := by
  have h2k1 : 2 * k + 1 < n := by nlinarith
  have hmax : ∀ a c : ℕ, 1 ≤ a → 1 ≤ c → a + c < n →
      gammaOuter a c n ≤ gammaOuter k (k + 1) n := by
    intro a c ha hc hac
    have hlo' : chainThreshold (2 * k + 1 - 1) ≤ n := by
      rw [show 2 * k + 1 - 1 = 2 * k by omega, chainThreshold_even]; exact hlo
    have hhi' : n ≤ chainThreshold (2 * k + 1) := by
      rw [chainThreshold_odd]; exact hhi
    have h := gammaOuter_le_chainPair (m := 2 * k + 1) (by omega) hlo' hhi' ha hc hac
    have hcp : (k, k + 1) = chainPair (2 * k + 1) := by
      simp [chainPair, show (2 * k + 1) / 2 = k by omega,
        show (2 * k + 1 + 1) / 2 = k + 1 by omega]
    simpa [← hcp] using h
  have hprof := laffeyProfile_eq_laffeyExpr_of_gammaOuter_max (by omega) (by omega)
    (by omega : k + (k + 1) < n) hmax
  rw [show n - k - (k + 1) = n - (2 * k + 1) by omega] at hprof
  exact ⟨h2k1, hmax, hprof⟩

theorem gammaOuter_balanced_endpoint (k : ℕ) :
    gammaOuter k k (k ^ 3 + k ^ 2 + 3 * k + 1) =
      gammaOuter k (k + 1) (k ^ 3 + k ^ 2 + 3 * k + 1) := by
  have h := gammaOuter_balanced_near_diff k (k ^ 3 + k ^ 2 + 3 * k + 1)
  push_cast at h
  have h0 : ((k : ℚ) ^ 3 + k ^ 2 + 3 * k + 1) - (k ^ 3 + k ^ 2 + 3 * k + 1) = 0 := by ring
  rw [h0, mul_zero, zero_div] at h
  exact (sub_eq_zero.mp h).symm

theorem gammaOuter_nearlyBalanced_endpoint (k : ℕ) :
    gammaOuter k (k + 1) (k ^ 3 + 2 * k ^ 2 + 4 * k + 2) =
      gammaOuter (k + 1) (k + 1) (k ^ 3 + 2 * k ^ 2 + 4 * k + 2) := by
  have h := gammaOuter_near_next_diff k (k ^ 3 + 2 * k ^ 2 + 4 * k + 2)
  push_cast at h
  have h0 : ((k : ℚ) ^ 3 + 2 * k ^ 2 + 4 * k + 2) - (k ^ 3 + 2 * k ^ 2 + 4 * k + 2) = 0 := by
    ring
  rw [h0, mul_zero, zero_div] at h
  exact (sub_eq_zero.mp h).symm

/-- Every `n ≥ 14` (indeed every `n ≥ 9`) lies in a balanced or nearly balanced interval. -/
theorem exists_outerEnvelope_interval {n : ℕ} (hn : 14 ≤ n) :
    ∃ k : ℕ, 2 ≤ k ∧
      ((k ^ 3 - k ^ 2 + 3 * k - 1 ≤ n ∧ n ≤ k ^ 3 + k ^ 2 + 3 * k + 1) ∨
        (k ^ 3 + k ^ 2 + 3 * k + 1 ≤ n ∧ n ≤ k ^ 3 + 2 * k ^ 2 + 4 * k + 2)) := by
  suffices ∀ m : ℕ, 9 ≤ m →
      ∃ k : ℕ, 2 ≤ k ∧
        ((k ^ 3 - k ^ 2 + 3 * k - 1 ≤ m ∧ m ≤ k ^ 3 + k ^ 2 + 3 * k + 1) ∨
          (k ^ 3 + k ^ 2 + 3 * k + 1 ≤ m ∧ m ≤ k ^ 3 + 2 * k ^ 2 + 4 * k + 2)) from
    this n (by omega)
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact ⟨2, le_rfl, Or.inl ⟨by decide, by decide⟩⟩
  | succ m hm ih =>
    obtain ⟨k, hk, ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩⟩ := ih
    · rcases lt_or_eq_of_le hhi with hlt | heq
      · exact ⟨k, hk, Or.inl ⟨by omega, by omega⟩⟩
      · exact ⟨k, hk, Or.inr ⟨by omega, by nlinarith⟩⟩
    · rcases lt_or_eq_of_le hhi with hlt | heq
      · exact ⟨k, hk, Or.inr ⟨by omega, by omega⟩⟩
      · have hnext : (k + 1) ^ 3 - (k + 1) ^ 2 + 3 * (k + 1) - 1 =
            k ^ 3 + 2 * k ^ 2 + 4 * k + 2 := by
          have h1 : (k + 1) ^ 2 ≤ (k + 1) ^ 3 := by nlinarith
          have h2 : 1 ≤ (k + 1) ^ 3 - (k + 1) ^ 2 + 3 * (k + 1) := by omega
          zify [h1, h2]; ring
        refine ⟨k + 1, by omega, Or.inl ⟨by omega, ?_⟩⟩
        rw [← heq] at *; nlinarith

/-- Finite set of admissible balanced and nearly balanced outer pairs `(k, k)` and `(k, k + 1)`
with `k ≥ 2` and `a + c < n`. -/
def balancedNearOuterPairs (n : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 2 n).biUnion fun k ↦ {(k, k), (k, k + 1)}).filter (fun p ↦ p.1 + p.2 < n)

theorem balancedNearOuterPairs_def (n : ℕ) :
    balancedNearOuterPairs n =
      ((Finset.Icc 2 n).biUnion fun k ↦ {(k, k), (k, k + 1)}).filter (fun p ↦ p.1 + p.2 < n) := by
  rfl

@[simp, grind =] theorem mem_balancedNearOuterPairs_iff {n : ℕ} {p : ℕ × ℕ} :
    p ∈ balancedNearOuterPairs n ↔
      ∃ k : ℕ, 2 ≤ k ∧ (p = (k, k) ∨ p = (k, k + 1)) ∧ p.1 + p.2 < n := by
  rw [balancedNearOuterPairs_def, Finset.mem_filter, Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨k, hk, hp⟩, hlt⟩
    rw [Finset.mem_Icc] at hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    exact ⟨k, hk.1, hp, hlt⟩
  · rintro ⟨k, hk, hp, hlt⟩
    have hkn : k ≤ n := by rcases hp with rfl | rfl <;> omega
    refine ⟨⟨k, Finset.mem_Icc.mpr ⟨hk, hkn⟩, ?_⟩, hlt⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact hp

theorem balancedNearOuterPairs_nonempty {n : ℕ} (hn : 5 ≤ n) :
    (balancedNearOuterPairs n).Nonempty :=
  ⟨(2, 2), mem_balancedNearOuterPairs_iff.mpr ⟨2, le_rfl, Or.inl rfl, by omega⟩⟩

private lemma balancedNearOuterPairs_sup'_eq {n a₀ c₀ : ℕ}
    (hne : (balancedNearOuterPairs n).Nonempty)
    (hmem : (a₀, c₀) ∈ balancedNearOuterPairs n)
    (hmax : ∀ a c : ℕ, 1 ≤ a → 1 ≤ c → a + c < n → gammaOuter a c n ≤ gammaOuter a₀ c₀ n) :
    (balancedNearOuterPairs n).sup' hne (fun p ↦ gammaOuter p.1 p.2 n) = gammaOuter a₀ c₀ n := by
  have h2 : gammaOuter a₀ c₀ n ≤
    (balancedNearOuterPairs n).sup' hne (fun p ↦ gammaOuter p.1 p.2 n) :=
    Finset.le_sup' (s := balancedNearOuterPairs n) (fun p ↦ gammaOuter p.1 p.2 n) hmem
  refine le_antisymm (Finset.sup'_le hne _ fun p hp ↦ ?_) h2
  obtain ⟨k', hk', hp', hlt'⟩ := mem_balancedNearOuterPairs_iff.mp hp
  exact hmax p.1 p.2 (by rcases hp' with rfl | rfl <;> omega)
    (by rcases hp' with rfl | rfl <;> omega) hlt'

/-- **Equation.**
For every $n \ge 14$, $L_3(n) = n - \lfloor \max_{k \ge 2 \text{ admissible}} \{ \gamma_{k,k}(n),
\gamma_{k,k+1}(n) \} \rfloor$. -/
theorem laffeyProfile_balanced_reduction {n : ℕ} (hn : 14 ≤ n) :
    Subalgebra.laffeyProfile n =
      ((n : ℤ) -
        ⌊(balancedNearOuterPairs n).sup' (balancedNearOuterPairs_nonempty (by omega))
          (fun p ↦ gammaOuter p.1 p.2 n)⌋).toNat := by
  obtain ⟨k, hk, ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩⟩ := exists_outerEnvelope_interval hn
  · obtain ⟨_, hmax, hprof⟩ := gammaOuter_balanced_max hk hlo hhi
    have hmem : (k, k) ∈ balancedNearOuterPairs n :=
      mem_balancedNearOuterPairs_iff.mpr ⟨k, hk, Or.inl rfl, by dsimp; omega⟩
    rw [balancedNearOuterPairs_sup'_eq (balancedNearOuterPairs_nonempty (by omega)) hmem hmax,
      hprof]
    have hcast := laffeyExpr_cast_int_eq (a := k) (b := n - 2 * k) (c := k) (n := n)
      (by omega) (by omega) (by omega)
    rw [← hcast, Int.toNat_natCast]
  · obtain ⟨_, hmax, hprof⟩ := gammaOuter_nearlyBalanced_max hk hlo hhi
    have hmem : (k, k + 1) ∈ balancedNearOuterPairs n :=
      mem_balancedNearOuterPairs_iff.mpr ⟨k, hk, Or.inr rfl, by dsimp; omega⟩
    rw [balancedNearOuterPairs_sup'_eq (balancedNearOuterPairs_nonempty (by omega)) hmem hmax,
      hprof]
    have hcast := laffeyExpr_cast_int_eq (a := k) (b := n - (2 * k + 1)) (c := k + 1) (n := n)
      (by omega) (by omega) (by omega)
    rw [← hcast, Int.toNat_natCast]

end OuterEnvelopeTheorem

/-! ### 3. Continuous and Discrete Ties -/

section EnvelopeTies

/-- **Remark.** Any outer pair `(a, c)` having the same floored
$\gamma_{a,c}(n)$ as a profile-attaining pair `(a', c')` also attains `laffeyProfile n`. -/
theorem laffeyExpr_eq_laffeyProfile_of_floor_eq {a c a' c' n : ℕ}
    (ha : 1 ≤ a) (hc : 1 ≤ c) (hac : a + c < n)
    (ha' : 1 ≤ a') (hc' : 1 ≤ c') (hac' : a' + c' < n)
    (hfl : ⌊gammaOuter a c n⌋ = ⌊gammaOuter a' c' n⌋)
    (hprof : Subalgebra.laffeyExpr a' (n - a' - c') c' = Subalgebra.laffeyProfile n) :
    Subalgebra.laffeyExpr a (n - a - c) c = Subalgebra.laffeyProfile n := by
  have h1 := laffeyExpr_cast_int_eq (n := n) ha hc (by omega : a + (n - a - c) + c = n)
  have h2 := laffeyExpr_cast_int_eq (n := n) ha' hc' (by omega : a' + (n - a' - c') + c' = n)
  omega

/-- Concrete tie witness at `n = 16`: `gammaOuter 2 3 16 < gammaOuter 2 2 16`, yet both outer
pairs have floor `1` and attain `laffeyProfile 16 = 15`. -/
theorem envelope_tie_sixteen_witness :
    gammaOuter 2 3 16 < gammaOuter 2 2 16 ∧
      ⌊gammaOuter 2 3 16⌋ = ⌊gammaOuter 2 2 16⌋ ∧
      Subalgebra.laffeyExpr 2 (16 - 2 - 3) 3 = Subalgebra.laffeyProfile 16 := by
  have hlt : gammaOuter 2 3 16 < gammaOuter 2 2 16 := by
    rw [gammaOuter_def, gammaOuter_def, betaRatio_def, betaRatio_def]; norm_num
  have hfl22 : ⌊gammaOuter 2 2 16⌋ = 1 := by
    rw [gammaOuter_def, betaRatio_def]; norm_num
  have hfl23 : ⌊gammaOuter 2 3 16⌋ = 1 := by
    rw [gammaOuter_def, betaRatio_def]; norm_num
  have h22_prof : Subalgebra.laffeyProfile 16 = Subalgebra.laffeyExpr 2 (16 - 2 * 2) 2 :=
    (gammaOuter_balanced_max (k := 2) (n := 16) le_rfl (by decide) (by decide)).2.2
  have h22_prof' : Subalgebra.laffeyExpr 2 (16 - 2 - 2) 2 = Subalgebra.laffeyProfile 16 := by
    rw [h22_prof]
  exact ⟨hlt, by rw [hfl22, hfl23], laffeyExpr_eq_laffeyProfile_of_floor_eq (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by rw [hfl22, hfl23]) h22_prof'⟩

end EnvelopeTies

/-! ### 4. Arithmetic Propagation and Sharp Stacking -/

section SharpStacking

private lemma mul_add_div_eq_sub_betaRatio (a b c : ℕ) :
    (b * (a + c) : ℚ) / (a * c + 1) = (b : ℤ) + (-(betaRatio a c * b)) := by
  have h1 := one_sub_betaRatio a c
  have : ((b : ℕ) : ℚ) * (a + c) / (a * c + 1) = b * (((a : ℚ) + c) / (a * c + 1)) := by ring
  rw [this, ← h1]
  push_cast; ring

/-- Floor characterization of sharp realizable types in terms of `betaRatio`. -/
theorem isSharpType_iff_floor_betaRatio {K : Type*} [Field K] {a b c d : ℕ}
    (ha : 1 ≤ a) (hc : 1 ≤ c) :
    IsSharpType K a b c d ↔
      IsRealizableParamType K a b c d ∧ (d : ℤ) = (b : ℤ) - ⌊betaRatio a c * b⌋ := by
  rw [isSharpType_ceil_iff]
  refine and_congr_right fun _ ↦ ?_
  have hpos : (0 : ℚ) ≤ (b * (a + c) : ℚ) / (a * c + 1) := by positivity
  have hceil : (Nat.ceil ((b * (a + c) : ℚ) / (a * c + 1)) : ℤ) =
      ⌈(b * (a + c) : ℚ) / (a * c + 1)⌉ := Int.natCast_ceil_eq_ceil hpos
  rw [← Int.ofNat_inj, hceil, mul_add_div_eq_sub_betaRatio, Int.ceil_intCast_add, Int.ceil_neg]
  rfl

/-- **Proposition.**
An `r`-fold stack of sharp realizable types `(a, b_i, c; d_i)` is sharp if and only if
$\sum_{i=1}^r \phi_{a,c}(b_i) < 1$. -/
theorem isSharpType_stack_iff {K : Type*} [Field K] {r a c : ℕ} {b d : Fin r → ℕ}
    (hr : 1 ≤ r) (ha : 1 ≤ a) (hc : 1 ≤ c)
    (h : ∀ i : Fin r, IsSharpType K a (b i) c (d i)) :
    IsSharpType K a (∑ i, b i) c (∑ i, d i) ↔ ∑ i, phiFrac a c (b i) < 1 := by
  have hreal : ∀ i : Fin r, IsRealizableParamType K a (b i) c (d i) :=
    fun i ↦ ((isSharpType_iff_floor_betaRatio ha hc).mp (h i)).1
  have hd : ∀ i : Fin r, (d i : ℤ) = (b i : ℤ) - ⌊betaRatio a c * b i⌋ :=
    fun i ↦ ((isSharpType_iff_floor_betaRatio ha hc).mp (h i)).2
  have hreal_sum := IsRealizableParamType.stack_fin hr hreal
  rw [isSharpType_iff_floor_betaRatio ha hc]
  refine ⟨fun hst ↦ ?_, fun hsum_lt ↦ ⟨hreal_sum, ?_⟩⟩
  all_goals
    have hsum_d : ((∑ i, d i : ℕ) : ℤ) = ((∑ i, b i : ℕ) : ℤ) - ∑ i, ⌊betaRatio a c * b i⌋ := by
      push_cast; simp only [hd, Finset.sum_sub_distrib]
    have hdecomp : betaRatio a c * ((∑ i, b i : ℕ) : ℚ) =
        ((∑ i, ⌊betaRatio a c * b i⌋ : ℤ) : ℚ) + ∑ i, phiFrac a c (b i) := by
      push_cast [Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [phiFrac_def, Int.floor_add_fract]
    have hfl_sum : ⌊betaRatio a c * ((∑ i, b i : ℕ) : ℚ)⌋ =
        ∑ i, ⌊betaRatio a c * b i⌋ + ⌊∑ i, phiFrac a c (b i)⌋ := by
      rw [hdecomp, Int.floor_intCast_add]
    have hphi_nn : 0 ≤ ∑ i, phiFrac a c (b i) :=
      Finset.sum_nonneg fun i _ ↦ phiFrac_nonneg a c (b i)
  · have h2 := hst.2
    rw [h2] at hsum_d
    have heq_fl : ⌊betaRatio a c * ((∑ i, b i : ℕ) : ℚ)⌋ = ∑ i, ⌊betaRatio a c * b i⌋ := by omega
    rw [hfl_sum] at heq_fl
    have hfl0 : ⌊∑ i, phiFrac a c (b i)⌋ = 0 := by omega
    exact (Int.floor_eq_zero_iff.mp hfl0).2
  · have hfl0 : ⌊∑ i, phiFrac a c (b i)⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨hphi_nn, hsum_lt⟩
    rw [hsum_d, hfl_sum, hfl0, add_zero]

/-- Binary form of `isSharpType_stack_iff`. -/
theorem IsSharpType.stack_iff {K : Type*} [Field K] {a b₁ b₂ c d₁ d₂ : ℕ}
    (ha : 1 ≤ a) (hc : 1 ≤ c)
    (h₁ : IsSharpType K a b₁ c d₁) (h₂ : IsSharpType K a b₂ c d₂) :
    IsSharpType K a (b₁ + b₂) c (d₁ + d₂) ↔ phiFrac a c b₁ + phiFrac a c b₂ < 1 := by
  let b : Fin 2 → ℕ := ![b₁, b₂]
  let d : Fin 2 → ℕ := ![d₁, d₂]
  have h : ∀ i : Fin 2, IsSharpType K a (b i) c (d i) := fun i ↦ by
    fin_cases i <;> [exact h₁; exact h₂]
  have heq := isSharpType_stack_iff (by decide : 1 ≤ 2) ha hc h
  simpa [b, d, Fin.sum_univ_two] using heq

theorem phiFrac_eq_zero_iff (a c m : ℕ) :
    phiFrac a c m = 0 ↔ minBrickB0 a c ∣ m := by
  rw [phiFrac_def, Int.fract_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩
    have hsub : (m : ℚ) * (a + c) / (a * c + 1) = (((m : ℤ) - k : ℤ) : ℚ) := by
      have h1 := mul_add_div_eq_sub_betaRatio a m c
      rw [← hk] at h1
      push_cast at h1 ⊢
      linarith
    have hnn : (0 : ℤ) ≤ (m : ℤ) - k := by
      have hpos : (0 : ℚ) ≤ (m : ℚ) * (a + c) / (a * c + 1) := by positivity
      rw [hsub] at hpos
      exact_mod_cast hpos
    obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le hnn
    have hmul : d * (a * c + 1) = m * (a + c) := by
      have hq : (m : ℚ) * (a + c) / (a * c + 1) = d := by rw [hsub, hd]; norm_cast
      have hden : (a : ℚ) * c + 1 ≠ 0 := by positivity
      have hq' : (d : ℚ) * (a * c + 1) = m * (a + c) := by rw [← hq]; field_simp
      exact_mod_cast hq'
    obtain ⟨q, hq, _⟩ := (exact_equality_iff_exists_mul a c m d).mp hmul
    exact ⟨q, by rw [hq, mul_comm]⟩
  · rintro ⟨q, rfl⟩
    refine ⟨(minBrickB0 a c * q : ℤ) - (minBrickD0 a c * q : ℤ), ?_⟩
    have hdiv : ((minBrickB0 a c * q : ℕ) : ℚ) * (a + c) / (a * c + 1) =
        ((minBrickD0 a c * q : ℕ) : ℚ) := by
      have hden : (a : ℚ) * c + 1 ≠ 0 := by positivity
      have heq : (minBrickD0 a c : ℚ) * ((a : ℚ) * c + 1) = (minBrickB0 a c : ℚ) * (a + c) := by
        exact_mod_cast minBrickD0_mul_eq a c
      push_cast; field_simp
      rw [mul_assoc, mul_comm (q : ℚ), ← mul_assoc, ← heq]; ring
    have h1 := mul_add_div_eq_sub_betaRatio a (minBrickB0 a c * q) c
    rw [hdiv] at h1
    push_cast at h1 ⊢
    linarith

@[simp] theorem phiFrac_minBrickB0 (a c : ℕ) : phiFrac a c (minBrickB0 a c) = 0 :=
  (phiFrac_eq_zero_iff a c (minBrickB0 a c)).mpr dvd_rfl

theorem minBrickB0_least_pos_period {a c m : ℕ} (hm : 0 < m) (h : phiFrac a c m = 0) :
    minBrickB0 a c ∣ m ∧ minBrickB0 a c ≤ m := by
  have hdvd : minBrickB0 a c ∣ m := (phiFrac_eq_zero_iff a c m).mp h
  exact ⟨hdvd, Nat.le_of_dvd hm hdvd⟩

theorem phiFrac_add_of_dvd (a c b m : ℕ) (hm : minBrickB0 a c ∣ m) :
    phiFrac a c (b + m) = phiFrac a c b := by
  have h0 := (phiFrac_eq_zero_iff a c m).mpr hm
  rw [phiFrac_def, Int.fract_eq_zero_iff] at h0
  obtain ⟨k, hk⟩ := h0
  rw [phiFrac_def, phiFrac_def]
  have hadd : betaRatio a c * ((b + m : ℕ) : ℚ) = betaRatio a c * b + k := by
    push_cast; rw [mul_add, ← hk]
  rw [hadd, Int.fract_add_intCast]

@[simp] theorem phiFrac_add_minBrickB0 (a c b : ℕ) :
    phiFrac a c (b + minBrickB0 a c) = phiFrac a c b :=
  phiFrac_add_of_dvd a c b (minBrickB0 a c) dvd_rfl

/-- Stacking a sharp realizable type with an exact equality type preserves sharpness. -/
theorem IsSharpType.stack_exact {K : Type*} [Field K] {a b₁ b₂ c d₁ d₂ : ℕ}
    (h₁ : IsSharpType K a b₁ c d₁) (h₂ : IsExactEqualityType K a b₂ c d₂) :
    IsSharpType K a (b₁ + b₂) c (d₁ + d₂) := by
  obtain ⟨hr₁, hd₁⟩ := (isSharpType_iff K a b₁ c d₁).mp h₁
  obtain ⟨hr₂, he₂⟩ := (isExactEqualityType_iff K a b₂ c d₂).mp h₂
  refine (isSharpType_iff K a (b₁ + b₂) c (d₁ + d₂)).mpr ⟨hr₁.stack hr₂, ?_⟩
  rw [hd₁, show ((b₁ + b₂) * (a + c) + a * c) =
      (b₁ * (a + c) + a * c) + d₂ * (a * c + 1) by rw [he₂]; ring,
    Nat.add_mul_div_right _ _ (Nat.succ_pos _)]

/-- Stacking a sharp realizable type with the standard brick `B_{a,c}` preserves sharpness. -/
theorem IsSharpType.stack_standardBrick {K : Type*} [Field K] {a b c d : ℕ}
    (ha : 1 ≤ a) (hc : 1 ≤ c) (h : IsSharpType K a b c d) :
    IsSharpType K a (b + (a * c + 1)) c (d + (a + c)) :=
  h.stack_exact (isExactEqualityType_standardBrick K ha hc)

end SharpStacking

end Papers.arxiv_2605_01387

end
